import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2689014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16108052592) (lf 57349) (lf 57349)) (lf 4094042157) (lf 7583965201) (lf 3522847)) (node (lf 112710479126669) (lf 12550840499) (lf 6376054815) (lf 3506535)) (node (lf 100615985488007) (lf 35738356244535) (lf 860201) (lf 123155906297886)) (node (lf 1466531) (lf 1035941177349128326) (lf 2023603) (lf 126456051843126))) (node (node (lf 1409392645) (lf 7449485359) (lf 8043744303020015894674) (lf 3440943)) (node (lf 10035389073414974177288) (lf 170428463505430) (lf 141302345490649) (lf 3473785)) (node (lf 120409073901723) (lf 106115691372719) (lf 1639370194860736556) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1695939) (lf 141304224768189) (lf 1736771))) (node (node (lf 1543577607) (lf 35737416622121) (lf 119311441649815) (lf 3293509)) (node (lf 12013756563) (lf 4228358203) (lf 130307497435301) (lf 105562780467216)) (node (lf 846764701413228684) (lf 12953559201) (lf 7449927727) (lf 105564391079976)) (node (lf 127004935774343) (lf 13758931085) (lf 141303419248833) (lf 2064579))) (node (node (lf 73735) (lf 106114751783057) (lf 14698569883) (lf 3359063)) (node (lf 1237015) (lf 103916399665309) (lf 9076870068535266394310) (lf 14228357148)) (node (lf 8191210140077751713934) (lf 125908377182341) (lf 141303419363565) (lf 1736884)) (node (lf 15637749897) (lf 14027448463) (lf 3514795) (lf 15302656096)))) (node (node (node (lf 1335429) (lf 7315365933) (lf 132505178595473) (lf 3211559)) (node (lf 1171471) (lf 12550824083) (lf 123710025162959) (lf 3211631)) (node (lf 819742003734659206) (lf 35738356211743) (lf 132506789388457) (lf 15771877406)) (node (lf 10773096719422698307588) (lf 5436399625) (lf 1859795) (lf 16912924726))) (node (node (lf 9463472261) (lf 91277957943850287122137102) (lf 118761551708308) (lf 3424567)) (node (lf 7674638247921714299016) (lf 12819292311) (lf 141302345441441) (lf 3219847)) (node (lf 981886983952629915) (lf 105015642808479) (lf 139104396091597) (lf 1867811)) (node (lf 30239321546759) (lf 1925339) (lf 1153060609606910140) (lf 15033172035))) (node (node (lf 9597689991) (lf 62125695672361) (lf 9076798002144061571222) (lf 3342663)) (node (lf 1946329107) (lf 12819325083) (lf 1062975421309026468) (lf 123154966773776)) (node (lf 10551960982613777399830) (lf 1597507) (lf 132507191861423) (lf 117659019165736)) (node (lf 127005875298439) (lf 5436465223) (lf 3162371) (lf 15436775526))) (node (node (lf 73733) (lf 132503030833321) (lf 53332555702301) (lf 3539287)) (node (lf 2080563207) (lf 106115557138589) (lf 9076870068535266164902) (lf 126454307012636)) (node (lf 106113677910161) (lf 1630279) (lf 132507057856689) (lf 15436513382)) (node (lf 1433773) (lf 16040845519) (lf 3522833) (lf 131956428636256)))) (node (node (node (lf 1597575) (lf 11611185293) (lf 132506252353681) (lf 3457321)) (node (lf 96217938927759) (lf 12685058213) (lf 122609976598687) (lf 3441009)) (node (lf 18790662152) (lf 4362592287) (lf 1925227) (lf 11275624488)) (node (lf 125905692598437) (lf 1477224662940811272) (lf 16577781975) (lf 117660629778496))) (node (node (lf 10000375941) (lf 16040468655) (lf 1761367) (lf 3277117)) (node (lf 1204243) (lf 12282405033) (lf 1153045214564843680) (lf 3506559)) (node (lf 51131384569877) (lf 35738356260913) (lf 130307497500845) (lf 1335403)) (node (lf 88858040197222780681601030) (lf 6241787981) (lf 7449862207) (lf 15435874371))) (node (node (lf 11208351879) (lf 62125695639569) (lf 123709622509781) (lf 3539273)) (node (lf 117108525670547) (lf 9224227824150620029082) (lf 61029808136231) (lf 86871887822876)) (node (lf 122606352326807) (lf 1630403) (lf 1974385) (lf 11275165736)) (node (lf 26940786663433) (lf 6375989319) (lf 3252619) (lf 2064596))) (node (node (lf 335881) (lf 106114751733905) (lf 6510338139) (lf 3375457)) (node (lf 5838659591) (lf 139101174472861) (lf 7584161895) (lf 92369580261406)) (node (lf 123705863938193) (lf 5839052807) (lf 9445818464107210014896) (lf 2064564)) (node (lf 1433763) (lf 6510223439) (lf 3293463) (lf 1925348)))) (node (node (node (lf 1089541) (lf 15906218125) (lf 14698586323) (lf 3244331)) (node (lf 113811198828687) (lf 846776247694688404) (lf 1585320401457348688) (lf 3252619)) (node (lf 87421711769747) (lf 4228309023) (lf 1958123) (lf 12215148598)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 16980599003) (lf 12885778496))) (node (node (lf 13221666949) (lf 16040583343) (lf 1540282755446259734) (lf 3506497)) (node (lf 10134659219) (lf 12215287976) (lf 130307497681093) (lf 10939924496)) (node (lf 103914654638235) (lf 175926223011888) (lf 1957999) (lf 2064419)) (node (lf 100617059377319) (lf 7315628109) (lf 210014103650366) (lf 1925315))) (node (node (lf 13356032135) (lf 91882494649641645491191824) (lf 1794139) (lf 3260747)) (node (lf 117110136348821) (lf 1423171021246398492) (lf 13208364209916567142438) (lf 100066027552796)) (node (lf 8191075032088930599054) (lf 1459208065340948484) (lf 13577312605488510992464) (lf 12215287862)) (node (lf 10920940892388331929608) (lf 100949364644900102929432590) (lf 3326211) (lf 14362173526))) (node (node (lf 1155085) (lf 7084346957107568115856) (lf 6510338079) (lf 3539297)) (node (lf 84023517546408279781031942) (lf 139100905906333) (lf 7047274537) (lf 10603749406)) (node (lf 303139) (lf 118211393151111) (lf 9445818463007429755056) (lf 14228570166)) (node (lf 1925307) (lf 7583965261) (lf 3490073) (lf 15772467302))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2064491) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 62128917192721) (lf 3178789)) (node (lf 95118293049477) (lf 12148170899) (lf 105784551419033653416149022) (lf 3309933)) (node (lf 118208171532423) (lf 35738356244511) (lf 132506789404901) (lf 15302115358)) (node (lf 1859747) (lf 5436399685) (lf 2056419) (lf 12214689846))) (node (node (lf 2483200005) (lf 4228243495) (lf 117112149942421) (lf 3178801)) (node (lf 10035389090457605734408) (lf 170427993604118) (lf 141302345490641) (lf 3506553)) (node (lf 120409073868947) (lf 106115691372703) (lf 139104396091621) (lf 1736867)) (node (lf 1368103) (lf 1794255) (lf 139105067180221) (lf 1736899))) (node (node (lf 4764803079) (lf 35737416622097) (lf 135804250415255) (lf 3342661)) (node (lf 14161240211) (lf 4094124059) (lf 1062977070778040516) (lf 13087408144)) (node (lf 846764701413179532) (lf 17248559281) (lf 110620845065368920025317422) (lf 11274838056)) (node (lf 100617059360903) (lf 15906480269) (lf 141304157569216) (lf 14363033686))) (node (node (lf 2751537159) (lf 132504104607919) (lf 16846119067) (lf 3424599)) (node (lf 2080563219) (lf 139100906021045) (lf 9076870068535266394278) (lf 117658213859356)) (node (lf 88521357631633) (lf 954875284410613892) (lf 132507192107217) (lf 14362771542)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 3547567) (lf 126458870415456)))) (node (node (node (lf 1597573) (lf 12685025453) (lf 132506252353741) (lf 3227943)) (node (lf 9961593097067841052678) (lf 6863008549520194945170) (lf 123710025162911) (lf 3244399)) (node (lf 1543675913) (lf 4362592311) (lf 128108541542568) (lf 131951999451166)) (node (lf 1315075282931302404) (lf 7047012361) (lf 1859763) (lf 12885450816))) (node (node (lf 10000343173) (lf 11879702695) (lf 972894631594852500) (lf 3473719)) (node (lf 7674638256168252850316) (lf 12282290327) (lf 1153045214564909264) (lf 3359103)) (node (lf 981886983818403986) (lf 864796144299327662) (lf 139104396091565) (lf 1867939)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 140754468946108) (lf 15033983072))) (node (node (lf 10134560903) (lf 62126769446957) (lf 9076770979996205891734) (lf 3424585)) (node (lf 1946329093) (lf 16845889723) (lf 1062977070777794724) (lf 15302000656)) (node (lf 10551960982613777399822) (lf 565315) (lf 131407143362735) (lf 123156577386536)) (node (lf 6715398561535624495238) (lf 6376005711) (lf 3187075) (lf 1736811))) (node (node (lf 2751602697) (lf 106114751766673) (lf 1567303803656044572) (lf 3277149)) (node (lf 3691241495) (lf 139101174472885) (lf 9076870067985174806694) (lf 131951865233436)) (node (lf 123705863954577) (lf 5839118407) (lf 132507057660081) (lf 1474667)) (node (lf 1417379) (lf 16040714383) (lf 3227925) (lf 16913268832)))) (node (node (node (lf 1335443) (lf 15906218149) (lf 1080987069898670284) (lf 3522857)) (node (lf 113810124972175) (lf 12685058197) (lf 1008928926708973774) (lf 3457393)) (node (lf 18790645768) (lf 4228341815) (lf 893035) (lf 1474595)) (node (lf 99517145063557) (lf 1477237857080344584) (lf 16577781943) (lf 123158187999296))) (node (node (lf 11074117765) (lf 12819226791) (lf 188022797295686) (lf 3350935)) (node (lf 1543675923) (lf 12953510057) (lf 9445746397715736690848) (lf 3539327)) (node (lf 10478020865789331144716) (lf 1441187619047702576) (lf 139104127393965) (lf 1925283)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 25636487262) (lf 15436636262))) (node (node (lf 13355835527) (lf 62126769446929) (lf 14564376788) (lf 3162443)) (node (lf 117110136283283) (lf 1548349) (lf 1612349146718330950) (lf 10940022812)) (node (lf 122606218076311) (lf 1728707) (lf 62129856716849) (lf 15771959336)) (node (lf 57727649128457) (lf 7449731143) (lf 3260675) (lf 123159664394326))) (node (node (lf 92918464454791) (lf 132504104607913) (lf 6510338135) (lf 3440993)) (node (lf 5838921751) (lf 103915996946589) (lf 62129454243881) (lf 12080889886)) (node (lf 123708011454621) (lf 6912794631) (lf 8892402629997261095088) (lf 105565330604086)) (node (lf 1532079) (lf 7583965263) (lf 3375385) (lf 16107995248)))) (node (node (node (lf 872488965) (lf 1433647) (lf 14295916691) (lf 3260715)) (node (lf 927837190414786694) (lf 1499191) (lf 193520556818524) (lf 3375481)) (node (lf 102815008792731) (lf 4228243487) (lf 1925347) (lf 12885426211)) (node (lf 125906229436549) (lf 1695949) (lf 16980598971) (lf 15772155968))) (node (node (lf 13221798021) (lf 16040452239) (lf 122610110881991) (lf 3522881)) (node (lf 10403094675) (lf 12886393000) (lf 130307766132933) (lf 92368640737296)) (node (lf 103914386186389) (lf 12953575601) (lf 7584211047) (lf 2064547)) (node (lf 96218610196615) (lf 14027432133) (lf 141304224686305) (lf 16107044931))) (node (node (lf 7305658333200028598407) (lf 106114751783081) (lf 6376104027) (lf 3293515)) (node (lf 117110136283269) (lf 106115557187765) (lf 131407277777063) (lf 105563585773596)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 13577312605488510992432) (lf 12886376512)) (node (lf 10920940892388331913224) (lf 14027448519) (lf 3350935) (lf 15772336214))) (node (node (lf 86321394720901) (lf 8855301943827497320616) (lf 6376087639) (lf 3359079)) (node (lf 100615985488019) (lf 7084401006900703232156) (lf 925801) (lf 13087522846)) (node (lf 319523) (lf 127007486173319) (lf 2056439) (lf 117659958689846)) (node (lf 1053944579064430754) (lf 62128917192781) (lf 3522841) (lf 131956831289446))))) (node (node (node (node (node (lf 1106053) (lf 2064619) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 132506252353743) (lf 3309861)) (node (lf 112711552966797) (lf 12550856883) (lf 123710025195735) (lf 3342701)) (node (lf 118209782210711) (lf 4362592315) (lf 128108608659625) (lf 126454441230366)) (node (lf 1351717) (lf 4765294601) (lf 2056403) (lf 15772074038))) (node (node (lf 4630683653) (lf 7449468967) (lf 119311307415701) (lf 3211569)) (node (lf 6493974569610265067656) (lf 1396149973036613654) (lf 141302345441489) (lf 3539321)) (node (lf 837756402579759250) (lf 106115691307167) (lf 132507057823949) (lf 14362632278)) (node (lf 30239724216359) (lf 1925327) (lf 141304224653501) (lf 14362001475))) (node (node (lf 2617434119) (lf 62126769446959) (lf 9076798002144061571270) (lf 3227975)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 1062977070778040484) (lf 14228258832)) (node (lf 1302559) (lf 17248559265) (lf 132507192058063) (lf 13087604776)) (node (lf 127005875364007) (lf 1062963875027648652) (lf 141304157438144) (lf 15034122336))) (node (node (lf 1140924421) (lf 132503030849681) (lf 1126021967331868826) (lf 3473751)) (node (lf 3691175955) (lf 139100906021021) (lf 8781695141208057757862) (lf 123155772080156)) (node (lf 106113677910173) (lf 1026932878448541828) (lf 141303419363537) (lf 15033860192)) (node (lf 385069) (lf 16040714439) (lf 3383707) (lf 15033262176)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 123709085556881) (lf 3309863)) (node (lf 87420906365063) (lf 103915996995749) (lf 123710025097375) (lf 3285391)) (node (lf 18790662164) (lf 35738356146207) (lf 131957033582760) (lf 16912728094)) (node (lf 99517413531813) (lf 7047094281) (lf 1728691) (lf 13087801408))) (node (node (lf 11074084997) (lf 12819243183) (lf 117112082825364) (lf 3506487)) (node (lf 7674638256168252850312) (lf 9076653868811560468630) (lf 1013431976446263456) (lf 3383707)) (node (lf 981886983952621714) (lf 864796144299262110) (lf 139104127590605) (lf 15435874339)) (node (lf 56627600613383) (lf 1679437) (lf 139105000063164) (lf 1867843))) (node (node (lf 11208302727) (lf 35737416572945) (lf 9076798002144061472918) (lf 3457353)) (node (lf 1243008891726479364) (lf 12550824091) (lf 1892455) (lf 131951059927056)) (node (lf 88521357615255) (lf 581699) (lf 1080995317913796782) (lf 15302197288)) (node (lf 8486285992611741450374) (lf 7449747535) (lf 3195139) (lf 1925332))) (node (node (lf 139273) (lf 132504104607917) (lf 1826911) (lf 3211615)) (node (lf 5838725143) (lf 106115557073053) (lf 1908841) (lf 16912711708)) (node (lf 123708011454623) (lf 6912860231) (lf 141303419314353) (lf 1925300)) (node (lf 1532077) (lf 8781650092566125265038) (lf 3277077) (lf 15436906598)))) (node (node (node (lf 1597587) (lf 12684992653) (lf 1080978823360118928) (lf 3162411)) (node (lf 96217938911367) (lf 12148056213) (lf 1843297) (lf 3482023)) (node (lf 1269787) (lf 4228341791) (lf 909419) (lf 1474723)) (node (lf 125906229469349) (lf 1477237857751449608) (lf 16577650871) (lf 15302393920))) (node (node (lf 13221601413) (lf 11745419407) (lf 188022797295638) (lf 3375425)) (node (lf 1812111379) (lf 12953493673) (lf 1153045214162190496) (lf 85771570872336)) (node (lf 10478164980977407000588) (lf 175926223028284) (lf 8855504637150434525356) (lf 16107044899)) (node (lf 88859811120682653817520134) (lf 6241755205) (lf 25636487230) (lf 1925187))) (node (node (lf 11208417415) (lf 91880723694654925561987088) (lf 15034163414) (lf 3195211)) (node (lf 99516339626117) (lf 35738222026781) (lf 1612349146718330918) (lf 92369446043676)) (node (lf 105014032031887) (lf 1859779) (lf 62129722499121) (lf 131952670539816)) (node (lf 10920940892388331929636) (lf 5302181903) (lf 3293443) (lf 15302574166))) (node (node (lf 92918464454789) (lf 132503030800529) (lf 6510338127) (lf 3490145)) (node (lf 47830836371463) (lf 139100905971885) (lf 860263) (lf 100066161770526)) (node (lf 123708011454609) (lf 98531217821735768159698950) (lf 9445818464107209818288) (lf 12214362166)) (node (lf 1925295) (lf 62128917192783) (lf 3424537) (lf 2064612)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 14698602707) (lf 3309867)) (node (lf 927837191354310790) (lf 34638307581975) (lf 193520556818512) (lf 3424633)) (node (lf 120407194837147) (lf 106115691405495) (lf 2056427) (lf 12886237248)) (node (lf 6641602578041397330052) (lf 1679555) (lf 16846119099) (lf 131954281152576))) (node (node (lf 7231862348606289805445) (lf 8781505959783715618958) (lf 122610110881943) (lf 3547567)) (node (lf 12013707411) (lf 12886376616) (lf 130307766132901) (lf 12080775184)) (node (lf 720662262378037388) (lf 12953575585) (lf 7584211023) (lf 12080971816)) (node (lf 127005338443943) (lf 15906513101) (lf 141304224686273) (lf 16107724912))) (node (node (lf 1122313) (lf 97318524493969) (lf 16846151899) (lf 3342667)) (node (lf 810733704834072708) (lf 106115557187741) (lf 128108608413863) (lf 10469531676)) (node (lf 8191210140627843104910) (lf 117111747289221) (lf 13577312605488242360368) (lf 1474627)) (node (lf 11342766245) (lf 14966989007) (lf 3449251) (lf 131955757547606))) (node (node (lf 112709673787525) (lf 8855234388183685070992) (lf 52232909938719) (lf 3424615)) (node (lf 118208171532435) (lf 9298023808194401632412) (lf 7584161833) (lf 14228373534)) (node (lf 1351843) (lf 127008023044231) (lf 2023651) (lf 123157516910646)) (node (lf 1417261) (lf 7584096337) (lf 3326235) (lf 16913317990))))) (node (node (node (node (node (lf 1204357) (lf 16913399920) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 123709085573265) (lf 3326245)) (node (lf 918828892453707908) (lf 12282388627) (lf 123710025195679) (lf 3162479)) (node (lf 118209782145159) (lf 35738356211759) (lf 132506789404841) (lf 10604077086)) (node (lf 24741763391493) (lf 7047094343) (lf 2056371) (lf 131953610063926))) (node (node (lf 4630814725) (lf 7449600047) (lf 118761551708356) (lf 3359031)) (node (lf 7674566190327676371080) (lf 12819292327) (lf 123709622460577) (lf 3187075)) (node (lf 981871590655615122) (lf 105015911309471) (lf 132507057823917) (lf 15033720928)) (node (lf 56628003282983) (lf 1794243) (lf 140754468946156) (lf 14362894422))) (node (node (lf 4764917767) (lf 35737416605737) (lf 8191327264458147414166) (lf 3293511)) (node (lf 1220629) (lf 16845873339) (lf 1044961022799544484) (lf 117657408552976)) (node (lf 10551960965571011592206) (lf 9445602264933595480224) (lf 132507192058031) (lf 14228455464)) (node (lf 127005338427527) (lf 1695823) (lf 141303352131776) (lf 1867988))) (node (node (lf 2751537157) (lf 97318390276241) (lf 53332555816989) (lf 3490135)) (node (lf 5838659603) (lf 106115557138605) (lf 9076843046387410583718) (lf 15302098972)) (node (lf 123705863954589) (lf 1026937276495052932) (lf 132507057856721) (lf 1867956)) (node (lf 10994736881380318609442) (lf 13893165199) (lf 3211535) (lf 15772418144)))) (node (node (node (lf 1335431) (lf 12684992677) (lf 132505178579089) (lf 3326247)) (node (lf 96216999387271) (lf 103915996995733) (lf 122610245099679) (lf 3342703)) (node (lf 153933104447496) (lf 4362592303) (lf 131957033566376) (lf 11274616867)) (node (lf 95119098552453) (lf 1477237857751449668) (lf 1126035161941164210) (lf 14228652096))) (node (node (lf 13221568645) (lf 11879702671) (lf 118761551593620) (lf 3522871)) (node (lf 7674638256168252833928) (lf 12953510069) (lf 1153045214564909216) (lf 3441023)) (node (lf 1286173) (lf 1581121) (lf 139104127590573) (lf 15436374118)) (node (lf 56628540203047) (lf 5436448837) (lf 140754468831420) (lf 1867971))) (node (node (lf 13355786375) (lf 62126769446953) (lf 9076798001593970114710) (lf 3490121)) (node (lf 99516339626131) (lf 16845856923) (lf 61029942616103) (lf 16912613392)) (node (lf 88521357615247) (lf 1614019) (lf 1080995317913600174) (lf 126455112319016)) (node (lf 1384489) (lf 5436465167) (lf 3227907) (lf 16107864176))) (node (node (lf 2751602697) (lf 132503030833297) (lf 53332690034775) (lf 3318163)) (node (lf 3691175943) (lf 139101174472877) (lf 7584161895) (lf 10940039198)) (node (lf 106113677893777) (lf 6912925767) (lf 9445818464107210014928) (lf 16107602032)) (node (lf 1925293) (lf 1712209) (lf 3277079) (lf 1867883)))) (node (node (node (lf 873787397950718084) (lf 15906349229) (lf 14430150867) (lf 3195179)) (node (lf 113811198697607) (lf 103915996881045) (lf 53332690051153) (lf 3539313)) (node (lf 10404369013426501148690) (lf 4228309039) (lf 1941739) (lf 12214255651)) (node (lf 125905424130181) (lf 1477237857751433224) (lf 3080296) (lf 126456722931776))) (node (node (lf 11074183301) (lf 16040452263) (lf 188022327394326) (lf 3440961)) (node (lf 1812127763) (lf 12886393012) (lf 15504023779) (lf 86871082516496)) (node (lf 88521223397525) (lf 175926223028272) (lf 9298240007368015970476) (lf 16107462768)) (node (lf 88859811120685952352403462) (lf 7315497029) (lf 25636356158) (lf 1597547))) (node (node (lf 13355901063) (lf 91882494582086001678942224) (lf 15034163412) (lf 3244363)) (node (lf 117108525670533) (lf 35738221912093) (lf 1612345848116068390) (lf 12080873500)) (node (lf 7010483411371519295630) (lf 1613893) (lf 62129454063665) (lf 16912810024)) (node (lf 10920940888539839889416) (lf 7449862223) (lf 3318163) (lf 126458199326806))) (node (node (lf 92368171745412) (lf 132504104607889) (lf 53332689936415) (lf 3514795)) (node (lf 47832447049751) (lf 139100905971869) (lf 7047274537) (lf 105563719991326)) (node (lf 1008911880453062800) (lf 127008023109831) (lf 9445818464106941382832) (lf 13087719478)) (node (lf 1532067) (lf 6510223437) (lf 3473689) (lf 15435915366)))) (node (node (node (lf 4630585349) (lf 4228259887) (lf 14430134419) (lf 3326251)) (node (lf 1187857) (lf 170428463505446) (lf 193520556802128) (lf 3449251)) (node (lf 120407194820755) (lf 106115691405471) (lf 1941613) (lf 1335363)) (node (lf 8412490009117514285188) (lf 1794253) (lf 1135045110511911098) (lf 16913006656))) (node (node (lf 1105927) (lf 1450033) (lf 135804250415303) (lf 3178821)) (node (lf 10403111059) (lf 1531963) (lf 128108474179749) (lf 100065222246416)) (node (lf 846764701413228692) (lf 17248559295) (lf 7584210991) (lf 100066832859176)) (node (lf 127005875314855) (lf 15906480325) (lf 141304224555201) (lf 2064451))) (node (node (lf 2751537159) (lf 132503030849705) (lf 14967070875) (lf 3359055)) (node (lf 954848892909928580) (lf 139101174472891) (lf 131407143297191) (lf 13087506460)) (node (lf 8191210140627843072142) (lf 125907840311429) (lf 13577312604388730732592) (lf 1597620)) (node (lf 15637815465) (lf 16040730831) (lf 3482023) (lf 16913186902))) (node (node (lf 95118293082253) (lf 12282405043) (lf 6376054863) (lf 3457383)) (node (lf 118209782145171) (lf 1564735) (lf 7584161833) (lf 117658348077086)) (node (lf 1368227) (lf 963883583311200390) (lf 2023635) (lf 15302311990)) (node (lf 3288703013) (lf 6510223377) (lf 3522845) (lf 16107044971))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10ca404c3090669 0xb4c2d6480b86de 0x17d434f8672901b 0x204618c85b6901f) (w 0x17cc2f286610871 0x1ab433048138222 0x177c33f84d6902b 0x1ab431345df8cca)) (q (w 0xa8440bc5f30ccb 0x206e23c88109033 0x79c18b81a5053d 0x174430186190312) (w 0xc2e485cf0b96 0x69611d809a8313 0x20762c0858b09c5 0x16d240fc0f30219))) (q (q (w 0xe41b248218a76 0x169c21384290a46 0x492411c4190b32 0x17ca09bc1370176) (w 0x20960888435102a 0x198c2ee86af0b6d 0x123424383aa904f 0x20ae2c284289053)) (q (w 0x10d2416c6ad0d55 0x20be07b8481104e 0x111e223857f0899 0x113614382850255) (w 0x1dbc3b885230ecd 0x1f4429187c69063 0x5b438648338f9e 0x7ea41ac7eb0f3e)))) (q (q (q (w 0x1a6a41bc31f064a 0x195241cc6ab0d5a 0x1ab4338483b8d52 0x127441fc6ab107b) (w 0x179435585b69083 0x16d426785969087 0x211e277855c908b 0x20f6219883d0cc1)) (q (w 0x1ac233ac6770ce9 0x1fc40fd45e18bc2 0x6360be818d032a 0x16a424c30b0b6d) (w 0x166c168484b8382 0x179431a8336909b 0x199431a46ab8d56 0x21461858336909f))) (q (q (w 0x17c2429c5230b5d 0x20f424e45d78bae 0x1874337865a8be3 0x10ca42ac1e70732) (w 0xbac2d543d587aa 0x216616985aa90af 0x187e0f385db0c3d 0x10ca42dc4170851)) (q (w 0xbdc2d5485d86d2 0x21862cd81fa90bf 0x2142431c53b0b71 0x177634e85dd0c6e) (w 0x5a432c5290b5d 0x1aac2db48678232 0x1a7634f869c8d57 0x1ab433d48698c6e))))) (q (q (q (q (w 0x21ae2cc84648cf7 0x15e230ec61d03cd 0x10d2436c52b04d2 0x5a330c5e50cc2) (w 0xcd237dc6ef0df6 0xc2c19a484f909e 0x21c611f833890df 0x189c439c30b053d)) (q (w 0x16742c745e58bca 0x21d623984328c4f 0x1abc331c69f0cc5 0xcda43cc43310ef) (w 0x1a7c325487b8622 0x1abc34f86288c97 0x186434c85ce8c53 0xbd40fd487d8006))) (q (q (w 0x474232487f85c6 0xb9417c81fa9103 0x564164832a9107 0x176c2ec488582be) (w 0x176e14180c48bb3 0x199a443c2850b1d 0xbfc2db46678cee 0x222e2cc858e9113)) (q (w 0x126a446c3fd0939 0xff424f483d907a 0x22461278336911f 0x193a438c8710aed) (w 0x178c2fd464f8cee 0x224e07081108bf7 0x173e2e885cf0005 0x8ce119822b068d)))) (q (q (q (w 0x4422e8c11b02b5 0x1074313489580d6 0x225e30f868e8c4f 0x15ca44cc0e10219) (w 0x178c309489b87de 0x178e2f1862e8c27 0x16d2317c1bd03f5 0x13fc1ca489d85fe)) (q (w 0x79a44fc07107fa 0xff41c7487d90fa 0x186630c81e69143 0xe62451c0710725) (w 0xb6c0fd46578cae 0x1a4e34a869285b7 0x1da452c5870531 0x1a54326402d805a))) (q (q (w 0x11b424e45f78bee 0x1c403686ba8c9b 0x22a629784c4914f 0xa455c0eb0549) (w 0x22aa2e4c5cb0b92 0x1a5430845cb8632 0x22b607084388c23 0xeaa457c0ef0221)) (q (w 0x1a7c2fa48b1823a 0x224618888908beb 0x1e1a41ec4731079 0x14742d348b381e6) (w 0x3b437a48b58a2e 0xdfe1a8837e916f 0x225a45cc21705f5 0x16dc1138543060a)))))) (q (q (q (q (q (w 0x1a408948978b66 0x22f62a9849c9177 0x131a45fc6a70c05 0x1c408848c186c2) (w 0x2316239849a9187 0x231e10b82c705f9 0x2aa464c119027d 0x1ec43348cb80fe)) (q (w 0x219e2128143027e 0x2aa2fbc5f70221 0xc8c0af48cd84de 0x23461b0842e919f) (w 0x163a469c4730e91 0x31246ac41b050e 0xa1c46bc0d10232 0x93c37548d98836))) (q (q (w 0x237620d842891b7 0x4fa417c319105d 0x2ec0ac48df823a 0x238e20b844891c3) (w 0xb3616782cd0b1d 0xb3e1cc883b0cd9 0xce204dc2350135 0xb9c16d466d849a)) (q (w 0xb9e03586c885b7 0x57c0ad83e71161 0x1312414c3511052 0x10ba41dc4c7077e) (w 0xf6c25648b186ae 0x239e20b842a91cb 0x23a624083110b6d 0x13fc475c07103b1)))) (q (q (q (w 0xdbc240843891db 0x23be04880ac8873 0x1aba478c53b0b65 0x17842db469f8d3e) (w 0x122422245e18bf2 0x239e22888e691e7 0x79c0c588bf0c29 0x10742428444917f)) (q (w 0x3fc20f844a91eb 0x201416d48f78b2a 0xbb40fd42db85d6 0xf942a742dd85ba) (w 0x23e625b84e285db 0x156a47dc53b09a5 0x1a7c33e48fd8a76 0x19fe34a867e8cfb))) (q (q (w 0x12ca34ac48b0965 0x12ba259c4050912 0x24411e469f890a 0x240640a869a91ff) (w 0x238a43bc8770869 0x46c09f48e388a2 0x145c2d488049207 0xdbc3ee49058a3a)) (q (w 0x242602784e6920f 0xe5a485c09502bd 0x10041cb490d86ae 0x24462c884ea921f) (w 0x21a489c3bd0969 0x176400149158786 0x140c2c884e68bb3 0x1bc1cb4917896e))))) (q (q (q (q (w 0x246e27e87f29233 0x1b3248ec09102bd 0x18ea366c24f049a 0x21dc474463b8c7a) (w 0x84c2d748778902 0x1b3c1288806923f 0xbbc16f81fa9243 0x249625b84e09247)) (q (w 0x249e36082510f39 0x1322300c63d0c01 0x67a494c5a70b06 0x692495c0330422) (w 0x14404d41a587d6 0x24ae0be892a8137 0x167a145c1810515 0x14642a6459f8a3a))) (q (q (w 0xe061a883808a9b 0xd8a210c3530841 0xd3c1b24363869e 0xd9e1a7836686cb) (w 0x7320e5c17f0395 0x14642a741cd82fe 0x14d628b85348a9f 0x67a29bc5170a6d)) (q (w 0x5f40ce419f82fa 0x6860be81a0833b 0xbb2463c5a3118d 0x144c29042ed8a32) (w 0x6d60bd81b48a43 0x6da0d8c17b0361 0x5ec0d941b782f6 0xd661a583588367)))) (q (q (q (w 0x150a1bac34d06e9 0x5e40c545438a2a 0x10e607684388317 0x208a414c1671051) (w 0x11fc1ea4823874e 0x219e1a7886687ab 0xa0c4c1790311 0x173400145d58baa)) (q (w 0xe2e980028b9b 0x79a2e9c61503cd 0x186c0f346158c2e 0x8a6310822883cf) (w 0xe6230bc6530731 0x19641cc461b8caa 0x194e32d83988c43 0xf621ccc65d0731))) (q (q (w 0x17e21ecc6ad0cbe 0x18f42ff45f98cee 0x17a631e85e88bff 0x174a31ec6a70d0d) (w 0x1a9c30b45d38d4e 0x173635485cc8c2f 0x186a30ac6a90c29 0x1a642f5461b8d52)) (q (w 0x182e34c860a8bd7 0xa322c6990c89 0x1a340f340038d1a 0x1886346862083cf) (w 0x191a320c66f0c81 0x19bc2ea46478cde 0x194e33786528bab 0x17f2303c6330c0d))))))) (q (q (q (q (q (q (w 0x18cc30745fd8c66 0x18ce3dc80168c1f 0x5a1d0c3a1002d 0xd3c00b435386a6) (w 0x19563db8016869f 0x5a1a4c349002d 0xd5400b435186a2 0xe761ce801686ab)) (q (w 0x5a1d3c3a7002d 0x1ebc00b46598e8a 0x19763d180168cb7 0x5a32fc78d002d) (w 0x1ef400b466f8f82 0x1a1e3d380168cef 0x5a346c777002d 0x1eac00b46998f66))) (q (q (w 0x1aa63af80168d4f 0x5a356c6c3002d 0x541d540178dbe 0x1b0e39083aa802b) (w 0xeaa005c00b0755 0x1ccc36140118022 0x18ce39986328757 0xd2232ac7310ca9)) (q (w 0x60c1aa43498e3e 0x1966388865886ab 0x197232dc72b0cb5 0x1c7432f465d8e46) (w 0x19be39d866e8cbf 0x1a1a33bc7370ced 0x1c6434646878e4a 0x1a6639786988d1b)))) (q (q (q (w 0x1aa2353c7270d4d 0x1ae435646a98e2a 0x5e36980168d5b 0x219a35cc39f1045) (w 0x164c27346c382c6 0xa82390c1bf0dbf 0x9a417d47338bc6 0x16bc2d385790b36)) (q (w 0x16aa3a2c5090a46 0xcd23afc535042e 0xdbc3b4477790d2 0x1dbc29d87688f1b) (w 0x1d7e3af85a68f47 0x138a3d3c4050955 0xd5c21647ab837e 0x1ece1b4889e8f5f))) (q (q (w 0xe5a3dbc92b0285 0x84c29a47b987fa 0x16ac10688608f7b 0x6b443e420d8b5e) (w 0x9840fd47c1834e 0x3942e7482384d6 0x219e0d584d490c3 0xe6243ec4710b6d)) (q (w 0x19721fac3f507f6 0x1614225492d819e 0x24c60658112925f 0x24ce088829d03b1) (w 0x156a49ac24f0671 0x220249bc5130a2a 0x24e62cc848f083a 0x107c49dc0fd0189))))) (q (q (q (q (w 0x24f606781190506 0x24ce30985fb1265 0x17be07c80030bdd 0x1a0e32986830a41) (w 0xa8249fc0ef0bb1 0x1844350494181ca 0x2516238849a9287 0x18c24a3c59b0b55)) (q (w 0x57a0f3c2d903ce 0x24ac14c42d9811a 0x17b2318c0d90286 0x33407780038006) (w 0x4440ed89410046 0x17ec2f189330226 0x31c21445ed8c26 0x17b603885ec9293))) (q (q (w 0x21a4a2c4671289 0x3ac08840878782 0x1b040b186da9297 0xa6401d8364929b) (w 0x16bc2168587077e 0x253e20b80d90b56 0x254607280c90219 0xd224a9c1ab09ad)) (q (w 0x1e2a4aac0d301b6 0x36421449578616 0x256e06485d492b3 0x2c00880150cbd) (w 0x257e03d80ae92bb 0x29216cc10305b1 0x1dfa4b0c08d00fe 0x25963ca8963855e)))) (q (q (q (w 0x44218ac3150b6d 0x21824b3c05f01d2 0x31c216486181de 0xe5c089835712d3) (w 0x17ec20b807107fa 0x165c351864f0d4a 0x25ae3e387d509fa 0x1ade0b781650d6d)) (q (w 0x3ac4b6c3190541 0x444065893e92df 0xd9249fc11312a2 0x50c21683c1006a) (w 0x8842da497181b2 0x8842dc4973843e 0x9fc15d421f843e 0x1140eb49758532))) (q (q (w 0x184c2fd805f0222 0x25e61bc801092ef 0x96612c85d30c45 0x23fa4bdc313053d) (w 0x74415148ff8652 0x7462fd85e30222 0x18724bec0250225 0xc066497f8602)) (q (w 0x26060c289748007 0x134a4c1c04709ad 0x25f21ebc3d107ae 0xba4376497d80ce) (w 0x1144c142e985d6 0x26162fd86a49307 0x1c40eb49878222 0x262e43f82989313)))))) (q (q (q (q (q (w 0x11aa4c6c3f10cad 0x18842e7866b0192 0x16f43c5498f8cae 0x16aa4c8c7bf0f76) (w 0x265614c89938b0e 0x14542d9499785d6 0x266e18285b69333 0x4444c2c9850b2d)) (q (w 0x267e20b842c933b 0xc0c19a82c30295 0x52e4b385cf0c32 0x16ca161c0710729) (w 0xc0e23a849d079a 0x12724b3c0b30005 0xe6423b814b079e 0xd3a0a5c5d90bde))) (q (q (w 0xffc1cb43cf8076 0xfc443e885488ef 0x11e44cd8311075a 0x1c0c1b28071072e) (w 0x267c0b1803b06ae 0xbdc06c86310532 0x1eb439487ef039e 0x26860e282ac8c63)) (q (w 0x44c05980cb0295 0x1eb439487ef00e2 0x180c1f886168297 0x11c4bb818b072a) (w 0x230c0a5800100be 0x18c4373846708d2 0x1804416864f0cea 0x1a6c351863b0bf6)))) (q (q (q (w 0x91c2cb86cb0d4a 0x1eb43f7824d0482 0x1e520a5c77f04fe 0x1dfc0a58631855e) (w 0xbdc0b189708297 0x25fc19a49a3882e 0x44c06581310baa 0x1c0c4d186e700e2)) (q (w 0x230c07580e501de 0x1b2c352863b0bf6 0x93412082470b2e 0x4c63d687290fde) (w 0xe642e78067127d 0x254418180ef0cae 0x17ec41686751186 0x165c352869b0d46))) (q (q (w 0x253c373846708d2 0x4c43ca82eb0b7a 0x1eb439487ef0296 0x52e02f88ae8263) (w 0x1fcc3fa81310f8d 0x25f41ac413192d6 0xda403883f70726 0x22be3e38417089e)) (q (w 0x17624a7c0e11185 0x25f4059818b12ee 0xe4c30381110226 0x22bc1b4864300e2) (w 0x1ca42ca894f089e 0x1f1c20b85fb0f5a 0x25de01181d692a3 0x19c3f681130356))))) (q (q (q (q (w 0x39445785d50b22 0x52c3d6872901c2 0x187c30e864303a2 0x17ec30987290fde) (w 0x1b9c4d18702915f 0x74416a80eb0fea 0x1dfc4578301066a 0x91c12087c712a2)) (q (w 0x1a9431d824d0d96 0x11b42cb86a30c9e 0x1a8c33a849b093e 0x164422748af8b2e) (w 0x6ac32d87ed06fa 0x8c37381d7127a 0x640338113127e 0x52c3d687290bb2))) (q (q (w 0x3ac38180e501c2 0x11c41fb839892a3 0x105c3d687ef12a2 0x7441e5846d0f8e) (w 0x184c33a849b093e 0x165c35286a30bf6 0x196a0e8c8af12ca 0x22be00580150022)) (q (w 0x267a098c13103a1 0x1a842cb41d186ae 0x36c33746118c22 0x25f64c2810c92a3) (w 0xb6a4bfc64f0d45 0xab216dc2eb0e76 0x31c4c049a38392 0x10b24d2c11303b6)))) (q (q (q (w 0x25d24d3c41701b2 0x5f41e747b78f6e 0x21a64348596879f 0x41415649a98672) (w 0x17ec30989a49357 0x1e6c4ae49a5839e 0x26b623a85b692bb 0x26be04984090155)) (q (w 0x68c0ea8205117d 0x4144d282ad00ce 0x1dfc381859504fe 0xb041858311061e) (w 0x18ec309833705fe 0x26a42cb82d30d4a 0x1ca43f781310f2a 0xabc2f6877e917f))) (q (q (w 0x150a2f6c7ad0e52 0x16d40d589a58d1e 0x1c449981d9127e 0x17ec3d687290bda) (w 0xc0c0fd821b0c26 0x16bc2d5852b0b36 0x1fcc2de87f10e56 0x1fd417582af0efe)) (q (w 0x19d434d882d0d4a 0x4c445f85970d46 0x1872098c50112d6 0x25d22f6c241048e) (w 0x138a45fc0d905ee 0x1a1a499c547038a 0x1f6c00a800b0022 0x4c609887d4927f)))))))) (q (q (q (q (q (q (q (w 0xcd24b5c0d30851 0x68c0eb49b18c76 0x26d64cd88549367 0xa824dbc59b0b59) (w 0xcdc31a89b98cca 0x26f62cc85aa9377 0xc6407585e10221 0x26fe0d581d68bc3)) (q (w 0x16ca4e0c8190221 0x205c2e549c38a72 0x8dc0fd48178222 0x160c2cd84e709c2) (w 0x27162d785ab0a56 0x26e240bc0eb102d 0x206a4e3c5f30632 0x166c2d449c98c52))) (q (q (w 0x273623c870c9397 0xe4a4e7c54709d1 0x441e749d186ae 0x2756005836493a7) (w 0x19944ebc30b0541 0x11d4238865293b3 0x11d4238865693b7 0x277e2f1829e93bb)) (q (w 0x7ea209c3db0825 0x113a136c26d04c6 0x278e07089e186d2 0x2796227858909cd) (w 0x279e06c80db002d 0x3644f381030da1 0x54008867693d3 0x34c1a849eb9002)))) (q (q (q (w 0x26e618489b893db 0xeaa4f3c0d313cd 0xd541a881811116 0x138411b81ca93df) (w 0xc2c4dd49f189ce 0x126c41f85b29377 0x27ce0408142907f 0x27d613280910155)) (q (w 0x27de495858d0531 0x153a4fcc0eb0dfd 0x1b423b49fb87be 0xe3c1e8849c88ef) (w 0x18408849fd87e2 0x3ac18482a093ff 0x280e1df83649403 0xe5c1c7806106e9))) (q (q (w 0xf5e1eb849c940b 0x134a503c05d03c5 0xf5c504c3cd0792 0x2b401480aa87af) (w 0x282e05f812c8053 0x1272506c6750d45 0x16ec2d34a0f87fe 0x284e29185a69423)) (q (w 0x132a50ac3db06fd 0x1344844a178a3e 0x286623c86f09213 0x67a50dc4f50e9d) (w 0x16b20cfc03b097e 0x6642624a1d8a5e 0x164447c4a1f8a4e 0x288e27d87549443))))) (q (q (q (q (w 0x1962512c4b70989 0x112a513c0fb0202 0x34c32c4a29882e 0x3cc21a4a2b81b6) (w 0x39c07885d8945b 0xf62517c399086a 0x205429e836b07aa 0xf561918a1886d7)) (q (w 0x243a1ecc45110b5 0x19f42da490f80da 0x28660838a288cfb 0x5460a881530279) (w 0x163a0a9c0f3086d 0xe42144a29896e 0x25542144a31884e 0x11cc18588269467))) (q (q (w 0x28de1a68152946b 0x54c334c7330cd1 0xd34185873381e6 0x28ee11d815e9473) (w 0x13ec3df899110ad 0x205434d832f0b2e 0x11443d2834d02a6 0x118c3d089550852)) (q (w 0x28f63ba875d08c2 0xd2c1a684fb1141 0x165c450c6a30c9e 0x264415a874309fa) (w 0x1d743df82eb0b56 0x28f43d4832f08c6 0x28fe27d8596947b 0x25543ae4a419142)))) (q (q (q (w 0x16b4169886e9487 0x291e29187ac948b 0x1eb43d885471441 0x13b40d1884510fe) (w 0x165c14f87a50eba 0x20b434e830b10ea 0x18d431b8665102a 0x1c7c1a685ad148a)) (q (w 0x1eec52388458f6a 0x28863df84631482 0x118c2dd8a470b4d 0x1e84519875c9493) (w 0x54c48085969467 0x1e94525c4fb1203 0x1eec51987a108a2 0x1efc230834d1492))) (q (q (w 0x12c2510ca210f52 0x1dd2526c5bb0822 0x288651e878b1442 0xa6251eca410f75) (w 0x293e3d6875d0336 0x294616282f70255 0xd3443a8473104d 0x122447248278616)) (q (w 0x294e4bf839291cb 0xe4a52ac1950f59 0xd2e1a5834d0a02 0x1d0a52bc5910895) (w 0xd344a94a598a02 0x296e17885aa92a7 0x26442cb88a10f51 0x13042d785010b7e)))))) (q (q (q (q (q (w 0x1eb43df832f085a 0x25fc2cb48a18f42 0x297603885010696 0x16bc52fc4c10859) (w 0xd2406188a094c3 0x255415a87430336 0x1eb43df82eb0f42 0xd241b0842c9143)) (q (w 0x228414c858d0506 0x1eb43d082eb12aa 0x20540a948a18f7e 0x29963d28a638d36) (w 0xaea450c8a10eb9 0x292a533c29914aa 0x11443d04a4b869a 0x14ec33e84d294d3))) (q (q (w 0x16443d884ef0cfb 0x1e942458a690892 0x28ca535c34d1496 0x1ccc3d24a3394d2) (w 0x30c1a6830b1466 0x1cce450878b0eea 0x1e2c19a82d314cd 0x12dc27a87b09467)) (q (w 0x29043dd8523098a 0x165c2768a59032a 0xc2c51986370d3a 0x1dd439987a90f5a) (w 0x2ec3df88a10f16 0x1eb2399c75d0182 0x2286521842d06c2 0x290c5278a510eb9)))) (q (q (q (w 0x22861a488a10b1a 0x28ce14c81930575 0x1efc51088a10f41 0x255451947338e66) (w 0x288620b8a309143 0x19a60798669146d 0x28ce22483e30895 0x19f24a9c4f912a5)) (q (w 0xc2c410467d869a 0x111402b8448946f 0x293e1f4854e9487 0x1312528c103089d) (w 0xd8c2634a678a46 0x112e02a844a94db 0x29be1f7846d0955 0x29c6291852906c9))) (q (q (w 0x1d0a539c06d0221 0x1d7427e8a75856a 0x205434d85971322 0x209c3c5834d10ea) (w 0x178c4eb4a778eea 0x1ec253dc77514f3 0x65427a81e30382 0x17411f81d30e86)) (q (w 0x17e431a8111066e 0x13b4150862d0cca 0x165c3ae830b0f5a 0x1dd43998a7b0d4a) (w 0x29ee520899083a7 0x242c0fd41d383a6 0x242e3da871f106e 0x4453ec379089d))))) (q (q (q (q (w 0x269c422835b0af6 0x4743d6875d0a46 0x105c07087b50dba 0x166c231812a8dbb) (w 0x29fc291884494ff 0x1e842e386dd025e 0x12542e280eb0df2 0x1e940e98a7b065e)) (q (w 0x1ccc006877514ee 0xd6c4d346dd8f5a 0x211453f87ad0eba 0x171c3d08529001a) (w 0x117c24880110b8a 0x1be453d832f0dba 0x1ccc3da81d301d6 0x29dc3d284950eea))) (q (q (w 0x17162c285aa83a7 0x29d236ec69b0b2d 0x1d72422c75d14ba 0x29043dd886505ee) (w 0x1ed422783790022 0x40c53f85850af6 0x118c006859b025a 0x155c43287ba9483)) (q (w 0xcdc2cb849d05a6 0x18ec34e8675066a 0x4435986af0d62 0x290423684911092) (w 0x166c231812d0616 0x21143c5800d0f6a 0x1ac616285aa8aaf 0x291c51e4a418256)))) (q (q (q (w 0x74c3df85570b4e 0x1e920e9c7330eea 0x1e2c0e98557904e 0x1eea0e9c775108a) (w 0x28e43ba48279496 0x16fc42b875c908b 0x74c3d488450f16 0x2116399800d14fe)) (q (w 0x19a62df89570cd1 0xbc44abc8530f59 0x19a451c878b104e 0x74c3d48775108a) (w 0x113c1de89788cd3 0x4b424581030962 0x15ec2c2859b08c6 0xbc42d785ab001a))) (q (q (w 0x4b62df87b502e6 0x117e22f848b024d 0x211653f85bf1481 0x242c4bcc2ef0b55) (w 0x16fc081816d0242 0x1ac635881249217 0x29fc2df88451216 0x4b6096800d08be)) (q (w 0xde4008852d0f59 0xb1453484470b5a 0x29fc093812b0206 0x21163da800d08be) (w 0x1eec3d884ef0cf9 0xc245218a490b22 0x117c09086f914d2 0x1e2c4228461001a))))))) (q (q (q (q (q (q (w 0x29ac3dd4309825a 0x21142308a490616 0x494081812d0f16 0x1e92096c00d0612) (w 0x1ea4334830994d2 0x25643ae445f83a6 0x19f63d287a1082e 0x21162bd85851485)) (q (w 0x19f2485c1390b55 0x19a43d2812d08be 0x1dd439981d30f52 0x74e48985ae825b) (w 0x1ec41be81c1122d 0x117e27d84f50f76 0xc22096c12d0f7d 0x209a184c7751472))) (q (q (w 0x114417587a510a6 0x1eb43d0875d0b7e 0x1dd4184878b0f7e 0x131429187be8613) (w 0x19a652e8743032a 0x109c25c8a110f7d 0x19a42c185890f42 0x1c41a544b98612)) (q (w 0x1d0c4a986810c9e 0x12e428185090f62 0x272a1a5c7ad0eea 0x86429b44b98a46) (w 0x19f625b84c68cd3 0x165a340c48510d5 0x1e84214841714ca 0x1eec27d8309069a)))) (q (q (q (w 0x215a184c7750696 0xc2c53547338b7e 0x43407080eb0df2 0x209c15a878a904f) (w 0x20540a987a5082e 0x1d0c352869b0bf6 0x13ec1a68a5d0b2e 0x1eec18487a1018e)) (q (w 0xc263ae87750696 0x169a1a5ca4306a1 0xef4413c4270b0a 0x3cc4eb49138776) (w 0x272e10b853692a7 0x16d251cc24f0ab9 0x21042dc4a418616 0x2926239880a9083))) (q (q (w 0x1424525ca5d0e85 0x255c175875c94cb 0x1e2c2a887bf1322 0x1eb41b084ca8f17) (w 0x1a74523859709da 0x1efc18583350c6e 0x64c19788a105a6 0x1dd43c58a5d0e86)) (q (w 0x13b42cb48a18f42 0x13b446087ac92af 0x2912534c7a10b2e 0x161c3ba878b148e) (w 0x29a4352863b0f7e 0x1d0c0c988a10b16 0x295414c419394ba 0x20242cb82d314b2))))) (q (q (q (q (w 0x26e43ba86350d36 0x31449d80e10df2 0x25540c983490506 0x105c3c58775025a) (w 0x160c522412d8f42 0x29743a18195098a 0x1efc3d6852314ca 0x1e2c3ba86a50c76)) (q (w 0x1eb422f8a4a8327 0x155c09681930b2e 0xc243d4878b0eea 0xc243d48a3d0eba) (w 0x64e2a48570825b 0x1122184c1cb09c5 0xfbc258445f883a 0x16ec429455788da))) (q (q (w 0x1e2e2ca82ac8eeb 0x292a404c60b036d 0x2286096875d0562 0x4400580150cb9) (w 0x234425493b8f9a 0x20409e484b86fa 0x26e6118854e92ab 0x28f61dc845b0731)) (q (w 0x672443c593110d 0x130c1078a458076 0x292e17b86da948f 0x134c26b82250361) (w 0x135e25b87208363 0x26de0fd8883136d 0x295620d80d30bb5 0x1a02470c0b911c1)))) (q (q (q (w 0x28740fd4681883a 0x2876194832710fe 0x1fea52cc2c90255 0xa82532c4f509f6) (w 0x29ae3328a6981e6 0x27ae400800b13d5 0x1d40c7826703c5 0x14c629884c8831f)) (q (w 0x10d226bc50509ad 0x20b44744a7588e6 0x12741c3843294ef 0x5e40bd8988870f) (w 0x21de076887682f3 0x5e247cc1c511f1 0x140438741798c22 0x1c3a53fc2b114f7))) (q (q (w 0x29fe53f82b102f2 0x2892540c06b0225 0x1ca439681950a46 0x21ca394c4ed09ea) (w 0x19fc26a417b82f6 0x1ca439a462b8c56 0x199436e467f89f6 0x19fe33f8a7a8dbb)) (q (w 0x5ec332869b0b2e 0x1c3a0bdca7f0e2e 0x5ec38d8179056a 0x66445441798cfe) (w 0x19fe039884a82f7 0xc2c314c6290b69 0x1c5e1df83628e1f 0x273a38dc94303ad)))))) (q (q (q (q (q (w 0x5e439c4729837a 0x1cb61f2837e82f3 0x1ce6390873589c6 0x212e1e182190a69) (w 0x23ba4e7c5850859 0xf7425a4a7b84ba 0x29fe188833487bb 0x23e2541c3b108d5)) (q (w 0xfbc24e48f98b26 0x13840de8a4e950b 0xddc2a584e0949f 0x14a42058578950f) (w 0x5e60bc87129513 0x2862334c3c30cd1 0x40c33f47138b2a 0x25560b889548cff))) (q (q (w 0x1ca250cc5131479 0x2e44f447298a0e 0x1a0e289868293d3 0x13a21b5c47f06d5) (w 0x25aa23fc4e50afa 0xfcc1b544e58836 0x13a627b87ec86d7 0x256e0bc80cb12b5)) (q (w 0x16bc4ca858514bd 0x36417b896b8b56 0x274e00a89d2947b 0x1614216803b1405) (w 0xbdc42f89950b5e 0x140450d403b81b2 0x297e42581429437 0x17c0eb4a8b8b5e)))) (q (q (q (w 0xefc2d74a8d835a 0x2a461f78394951f 0x2a4e1b780e7086d 0xa7a54ac453095d) (w 0x88426a4a978582 0x2a661b784d289ab 0x22ba54dc0f3021d 0xbd42d748af8fe2)) (q (w 0x36c4f64a9d8a56 0x2a7e0ff818a93db 0x10d2550c4fb0fe5 0x2a9607b8aa38902) (w 0x109a1eec3dd095d 0x13c2234aa788a2 0x11ec2d9404b8096 0x2aae0b581589553))) (q (q (w 0x10d2551c0ed1545 0x2a23ec0ed08fa 0x169a556c40d080e 0x10b2557c75f0a5e) (w 0x3b40884ab18b12 0x12741d8849a9567 0x225e0bc8896956b 0x17223e0c1790f81)) (q (w 0x5e42e645c982f2 0x17660bc85d88b9b 0x17522e7c1790b9d 0x5e430e45d582f2) (w 0x187e0bc861e8c3b 0x174a30cc1790c31 0x5e430a45d382f2 0x17be0bc85ee8c2b))))) (q (q (q (q (w 0x21524dac1791369 0x5e42f6485582f2 0x9660bc82588bdb 0x263a0f3c17903cd) (w 0x5e4001498f82f2 0x259e0bc89668007 0x28ba430c17910c1 0x18340d9417982f2)) (q (w 0x18843354a2f8baa 0x1872335ca830c43 0x2d40a44a838baa 0x173c34541498166) (w 0x21d41e983710a86 0x1414271468b9016 0x226a55bc4b7037e 0x26c4359489b847e))) (q (q (w 0x2ae61fe855c9363 0x5400580110d4d 0xc042f64abb8fce 0x112255ec3350672) (w 0x2afe20f859501fe 0x50a560c5870b4d 0x18ba561c219042e 0x1184095462f82fe)) (q (w 0x7cc17d4ac58186 0xdf42734ac783d2 0x2b2e2c881c11593 0x13aa566c2210a85) (w 0x14742d44acf837e 0x164c55b4ad18a2e 0x2b56027837e95a7 0x29423d5c5930f55)))) (q (q (q (w 0x6ac14f4a5186fa 0x22ae0d588aa95af 0x16a256cc82d1041 0x1474402876d05d6) (w 0x16f440245a98a2e 0x2b760d581d895b7 0x147420b85950b1d 0x22b256fc27f0a36)) (q (w 0x164c27582ad06d2 0xd0e1a185a8915b 0x29162628a450985 0x10442b785bb1009) (w 0x9ec28b851915c3 0xd0c0fa81ef04f2 0x1a9430988ea95c7 0x26ea572c5010b2e))) (q (q (w 0x58c09540f781ee 0x3dc384815f02c2 0x124c006805500a2 0x1e1419581cb0fb6) (w 0x138423f85930b22 0xea41d281f90a32 0x9e4571823f0a36 0xd0c3cd81f503de)) (q (w 0x72e07989ba81ef 0xe9601c80bb06a1 0x1e143cd823f0395 0xdf418441cb8686) (w 0x14640e587db0b22 0x3de07b851b03ea 0x68c3a9823f15c9 0x146c07b859309c6))))))))) (q (q (q (q (q (q (q (q (w 0x14742d640f78a32 0xb4c48241cb8a2e 0xd0c3cd823f0672 0xea628187f08613) (w 0x7d40f7827b01ee 0x63426240f78686 0x145c0fc81f50fe2 0x14643d5418d8a36)) (q (w 0x277c35241f98a36 0x6360c6876c8927 0x14143f8470981ee 0x2a9a07bc0f70e12) (w 0x164c5674709882e 0x202a3d5c51b0a32 0x173c4ee4905902a 0x178c0d588729377))) (q (q (w 0x2b843f349df8d4a 0x9ec13c85170a32 0xd0c0c681f503de 0x2cc01185ee84f3) (w 0x76c0888113035a 0x13dc0388add03b2 0x184c31d887b0862 0x1a943da823f0bf6)) (q (w 0x6343a984f70b2e 0x3dc3fc83430f36 0x2a9c52487da954f 0x9e42cb869b102a) (w 0x1d4c07b87f909ee 0x38415640f7831a 0x1c40ed427985fe 0x1db456f87cc954f)))) (q (q (q (w 0x1ec0534ae18f0a 0x1a9431d830895c7 0x15b407b84ed0b2e 0x7d40f781df04f6) (w 0x165a07bc34301ee 0x16422541df93be 0xc2602c838083df 0x109a1a1c84f14d1)) (q (w 0x21e4478444b86ca 0x14c1c0456d86de 0x21e60348860909f 0x1e6a0cec0370339) (w 0x2b6c3cd4a698b52 0x259a534ca691002 0x190c1ac4adb804a 0x11442564ae58bb2))) (q (q (w 0x3ec46b4ae78916 0xcd246bc41b050e 0x145c28e8305101a 0xe5c1da849e901b) (w 0x175c07c4ae987ee 0xe4c2f6830b06e6 0xd5c53f8339066a 0x20342d6842d05a6)) (q (w 0x29243ed87cd082e 0x18ec28b85110a3a 0x2cc063869b102a 0x1a942fd81110226) (w 0x14042cb86a30c9e 0x1f9c534875300e2 0x3e640088050b76 0x200407c83a90ff1))))) (q (q (q (q (w 0x11c01289ba81f3 0xfbc1618397093a 0x2cc57480f90ae6 0x193c33a81110226) (w 0x165c35286a30bf6 0x16ec3f380710a02 0x1ed428b85110a32 0x1d4c402880101ee)) (q (w 0x63207bc805116a 0x189207cc7f10a12 0x95c03480610b9a 0x3dc07c88008753) (w 0x3e618285b481ef 0x18ec19c82d30395 0x93c27e85970d4a 0x72e40280f70ea6))) (q (q (w 0x1572288c5bf0b51 0xe5a28cc3cb0a7a 0x144440245a980e2 0x72e3f381cb0f36) (w 0x16b42e382db0ed9 0x145c0fa851d116a 0x201407b84950aa2 0x3c42ec41cb8396)) (q (w 0xda43d545d781ce 0x3dc47884330ff2 0x20b440a81cb0ea7 0xc2c3c285970d36) (w 0x13bc0fc87f88f57 0xc2c3c287ab09da 0x1e6a0fcc1cb01ee 0xc2c57045118a22)))) (q (q (q (w 0x1ed64ab818c8f57 0x1e1441688150ea5 0x72c3da869b14d6 0x7e6402851103f2) (w 0x1ed43a9c8430d35 0x1f6c28887ab0396 0x7e640287e703f2 0x14462ae82030ab1)) (q (w 0x6360e584ed0319 0x1a6c3d5c82d11e1 0x1a8c33a888c8f6b 0x3dc0c685970fe3) (w 0x1d4c2cb41f983f2 0x200640a8a2c8ea7 0x72e0e582b10ed9 0x22d42df89530f35))) (q (q (w 0x1a942f181cb0f0a 0x72e3f388050b2e 0x18ca406c2450c39 0x18ce2ca8abf1486) (w 0x20b42c88a370ff1 0xcd414786350b1e 0x18cc3c2830b0eda 0x288421482d30f36)) (q (w 0x114420b85ad0b7e 0x72c3ed87cd116a 0x3dc28d85170a3a 0x1f9c40281f908da) (w 0x72c23981f88397 0xb4c2e38ad083f3 0x1544197830b066a 0x16b207bc0f7092a)))))) (q (q (q (q (q (w 0x1e1407b879b05b6 0x14740fc87db15be 0x1a9431d851703ea 0x72c40287cd0b2e) (w 0x182207bc18d0eda 0xf441c7418d8c2a 0x6340d941cb8796 0xc3c182861c831b)) (q (w 0x7e606b88d083eb 0x165a147c3cd10a9 0x205453a43cb8eee 0xf4c2d943cd8d36) (w 0xbdc3db43d38866 0x146e1758a4a8a2f 0x75c0ed821d036d 0x18ce03581da8a3b))) (q (q (w 0x1ffa0dbc1e5036d 0x93c0ec41e58ab2 0x75c54f81d88edb 0x16d426882a48eef) (w 0x1e6e26885b28f0b 0x15ec10682330559 0x3dc2df85ab068e 0x1f3612789368f6f)) (q (w 0x139a3edc8090c31 0x744bb47e78392 0x7401181da8ff3 0x7401189b2900b) (w 0x1ede4c987b69013 0x1322421c3130b6d 0x23402d488d8a5e 0x23464b18766916b)))) (q (q (q (w 0x1e7a49bc2d50669 0x3dc3ad871d1316 0x16ec2de879292a7 0xdc4031839292c7) (w 0x1e4c157876492ef 0x1dba4c9c77d1317 0x18124d9c7650b76 0x160c26149bb8c82)) (q (w 0x12dc28184c2945b 0x1da4418876f146f 0x3dc0fd4a498ece 0x20de07b883683f7) (w 0xb72441c0f71105 0x3dc41442dd81ee 0x248e07b89229053 0x2a43fc0f710fd))) (q (q (w 0x3dc106400b81ee 0x208e07b8822841b 0x52008c0f70021 0x3dc4e2401581ee) (w 0x275607b89d4938b 0x2872136c0f704d9 0x3dc4db4a1d81ee 0x292e07b8aac936f)) (q (w 0x18ba4e9c0f713a5 0x2c35440f781ee 0x29a6127855e8c5f 0x1a32556c3070c39) (w 0x19ba568c00b002a 0x4434c4adf802a 0x1ad2570c00b002a 0x25364a6816902ca))))) (q (q (q (q (w 0x18ba575c369086d 0x1312317c0150022 0x1962576c1910a4e 0x19f2577c00b002a) (w 0x4456f467d8a0a 0xdc421b4adf8016 0x4c004868c95e3 0x7ec041868c95e7)) (q (w 0x50c09f811b0232 0x65433e408395e6 0x2bd604880a495e7 0x2bde12f826903f5) (w 0x20e38c88830105 0x1fc57cc11b03f5 0x2bee4418143027e 0x2bc257ec16d0de9))) (q (q (w 0xc9c0fd40f581ea 0x25402d4af18652 0x2b0c2d64aff8376 0x2c0643f85aa9587) (w 0x2b7a581c3ef072d 0x2bba56fc407081a 0x445684aef8022 0xc7618e81fa95a3)) (q (w 0x240e441890303f5 0x1df2582c0b90d51 0xabc3be4afd95fa 0x40407d865e960f) (w 0xc76190831c9613 0x1d9c41885090ae1 0x14fc2da4b0b8ede 0x135c1768ab6961b)))) (q (q (q (w 0x12343174ab78b26 0x7040414b0f890e 0x158c23f4083837a 0x16ec20284b09623) (w 0x2bc42e881fa9627 0x17042dd879e8ba3 0x2bc44418ac2962b 0x160c2c582ad0652)) (q (w 0xbb41948a3a9587 0x28b251dc72109c6 0x28b650985090a46 0xd1a1d8c3b1071d) (w 0x1cd42734b1784da 0x22a60c888a88e6b 0x54a58cc54709c5 0x123458945df8bbe))) (q (q (w 0x2c761de84b09637 0x10d258fc5490ae9 0x28d60798473146a 0x284a4b0c07312c1) (w 0x14242624b218b76 0x14bc0fd4b238a46 0x131c38b84c4964b 0x2ca629c84e2964f)) (q (w 0xe438b4b2b8b6a 0x258238bc4c7098a 0x33c36c496184ce 0x140d04b2d8d1a) (w 0x1b5c178875a8343 0x18b42fc881e965f 0x91419b4b318542 0x2cd6157871c9667))))))) (q (q (q (q (q (q (w 0x2c6259bc4b71645 0x160c2cd81fb01ee 0x285e1ab8a169673 0xab259dc403093d) (w 0x102c25a4b3d8652 0x4f608e813c967f 0x99e133825d03f5 0xe3a5a0c5510b8d)) (q (w 0xdfc2754b4387de 0xc061808aac968b 0x2ab659085831645 0x8325a3c2d30285) (w 0x2c640fd425b84b6 0x2bc4156858b050a 0x102c4e94b498b26 0x1d145168599080a))) (q (q (w 0xe52556cb21155a 0x220c4e24b4b87fe 0x3b408647298e52 0x5f45918736938b) (w 0xfa41f58884969b 0xffc48c48858a96 0x229649588a4969f 0xd1a5a8c16d0de1)) (q (w 0x299c3954b539246 0x2d56276817d0306 0x2cda48dc91b0e99 0x9841064b37832a) (w 0x55c243844c84c3 0x18ac151444d82be 0x13f45aa87368547 0x2d5641b8b168c57)))) (q (q (q (w 0x2bf212dc25b068d 0x9b257ec0f301da 0x14a42bc44b98972 0x3dc2a584e296af) (w 0x16642cd895d03f6 0x7ea5acc71d0af6 0x24cc2d78b5b8a56 0x2d762d585830b36)) (q (w 0x15c2477c26511dd 0x2d7e58c85718456 0x16b22b8c2370ae1 0x24cc0fd4b618b32) (w 0x57a5b1c5830b36 0x140c5124b6595e2 0x2d9e29685a6944b 0x1d7a02fc05f0221))) (q (q (w 0x2cf25b4c5a7077a 0x83c2644b3d838a 0x2db62d8855c96d7 0x164c57889a1136d) (w 0x2cf62c98b3c96df 0xb4406184610841 0x762061c285110e 0x8ec5a2406380c6)) (q (w 0x21a04cc099012a 0x11445104087806a 0x11862dd8a888843 0x2b9a3e6c4fd0f99) (w 0x60c5a64a2182ce 0x24ce2c989329513 0x2b725a2c4ef11f9 0x16444f24add89ee))))) (q (q (q (q (w 0x26611a809893cb 0x2d620d7c1af09a9 0x6fc04144d58b06 0x225e4cc88968107) (w 0x1ca2561c57d1585 0x28f401d47298a0e 0x25860b189608077 0x2a6a51ec1831585)) (q (w 0x166c5ad4ac380e2 0x220c5a6c5ab0b5e 0x1abc331887496b3 0x2d6e0ca8b228cc7) (w 0x28ea5b8c06d0225 0xab251dc1bf0b26 0x156a5b9c57b0b0e 0x24742e842098412))) (q (q (w 0xc2c59845d195e2 0xa8a598c0f3123b 0x2dd60d5853b09e6 0x2a3c2b7854710fd) (w 0x130c0cd83630816 0x16ec28184b7144a 0x59c258456f8a46 0x50c45285ac96ef)) (q (w 0x13a43a648a594be 0x1d2c27b87e289d3 0x1d2c27e87e896f3 0x2df6280874c96f7) (w 0x1c42511c5011445 0x15ec58c462b8c56 0x12dc5238a2496ff 0xab417f85b8948f)))) (q (q (q (w 0x139c23f858b0a72 0x21d421a836901c2 0x11cc2c98815105a 0x2e0e1128a2e9703) (w 0x251e43f894703f5 0x16aa5c2c4f50fd9 0x9e40864b878b06 0xe342f84279866a)) (q (w 0xe1a2f8c4730716 0x17cc2fd88150cf2 0xe1e23985f10226 0xaf25c4c4070959) (w 0x34446e4b8b865e 0x2e362a3857691bb 0x44a130c261068d 0x1c42808b8f930a))) (q (q (w 0x21d61c488749723 0xd1a5c9cb910e79 0x2e561788b5904c6 0x7ea5cbc5010b2d) (w 0x2e5c39e4b99838a 0x1ec06b81429737 0x2e7e049815e973b 0xd6c2644ba1891a)) (q (w 0x3742144ba38a5a 0x8340e28b72974b 0x2dca5d3c3470b56 0x2e9e2d58ba702fe) (w 0x2cf42c580990899 0xc8c5d382f11246 0x10c407080ed0de6 0x2e9e38a85bf0b26)))))) (q (q (q (q (q (w 0xbb25d4c22d03f5 0x161c2718721167a 0x6fc2c985ab170e 0x6fc2c987389757) (w 0x16b401a89ce8e73 0x59c06b8a5f0286 0x44c11f8a06975b 0x92c0fa4a078672)) (q (w 0x2ec61c38596975f 0x1d945d88b810d35 0x65c4604bb1837e 0x1aa43b38197896e) (w 0x2e4a5d9c10101f6 0x104435e4bb19762 0x6fc5a4886d16e2 0x21b644c85bb0e2a))) (q (q (w 0x55c1df813b0859 0x2b04390823b1052 0x2cf42c5858d103a 0x59c17c888315e2) (w 0x83c0fd413b837e 0x2b1c13c8a07050a 0x164c5d582d30276 0x28ea09dc715037e)) (q (w 0x5ac53d813b0946 0x2dc435286bd0c76 0x1dbc55b8ad5147e 0xf9425b886d1766) (w 0x1dba09dcad309ae 0x10dc0708b49147e 0x17cc2fc88150d46 0x135c45483690276)))) (q (q (q (w 0x6fc2188767096e 0x135a09dc7610e2a 0x17cc3b3881515d6 0x4ec37980ed138a) (w 0x4ee5d88b930eb6 0x8a2107c37b0021 0xcda114c2450a7e 0x128e16a82d7101a)) (q (w 0x18ec156827905fe 0x20362fd810d01c2 0x20a616a82d70c39 0x21b619a8baf0671) (w 0x1d9a55bc3bb06c9 0x2e4c09d8ad38a0a 0x4ee3ac8b930566 0x1d6a575c1011679))) (q (q (w 0x247609d80f3123a 0x3cc35285fb0219 0x26f25d7c13b1757 0x15142a389d31246) (w 0xd6c2de82731616 0x29243b784b71646 0x1c542668a3f0ece 0x24743b08baf137b)) (q (w 0x274e06886a8923b 0x1cf2585c0f313b1 0x2e6c35285fb1586 0x232209dc13b123a) (w 0x101c49d48c981a2 0x2ebe2398800923b 0xf6c20a8a4b06c9 0x160c5954bb18776))))) (q (q (q (q (w 0x2b5423f4b2b8af6 0x2c4c2b5856303c6 0x13aa2b1c5070962 0x2ec407b89d507be) (w 0x2a2c25882f90776 0x158c0d0837e8777 0x141c2588b111626 0x16641dd842c8343)) (q (w 0x2da417285830b0a 0xdfa172c4b11516 0x15c51d43bb8022 0x141425b84d70e72) (w 0x158e27d855887bf 0x139c27183e50775 0x166421680f706b6 0x12dc2bd85850b36))) (q (q (w 0x40450a43bb8a0a 0x97c2a38b490aee 0x2d743948b5905f2 0x15ae0df85930a0e) (w 0x160c2c389c31159 0x2ac414288ac8e53 0xe6c1df82fb0a9e 0x169c3af8217158e)) (q (w 0x1ca217dc7290b56 0x1ca640a882d1112 0x293226bc85d09ad 0x2754216485d82d6) (w 0x2072444c5850b32 0xd3a2b3cac10ace 0xd6c1d58011002a 0xd4c21648ad86c2)))) (q (q (q (w 0x4400589d5002a 0x7145ac49c38756 0x28ee0df8b80942b 0x28ea50ac17f1429) (w 0x2ac43904a3b8a0e 0xe5c1ca835706d2 0xe4c1ab8ab08e43 0x176401f83710e72)) (q (w 0x10c439083f90732 0x16b41b289ce8e43 0x2eb452f8143010a 0x2160b388831206) (w 0x38451e809902bd 0xd3421949038222 0x1841b88812869b 0x220c2b085ac947b))) (q (q (w 0x16142c48b1909c6 0x297c22a842894bf 0x1afc0b180829517 0x10a4507857f14be) (w 0x1c64283849508aa 0x21f4187868a8107 0x11cc1f881791552 0x297e31f83588d17)) (q (w 0x50c03d81190cb9 0x11544584ac1827e 0xf7c3b348b18f72 0x2b1e03686bd02d6) (w 0x11ec5638ad30e41 0x1dac063843108da 0x1dbc06580c90eba 0x14cc57847218c9e)))))))) (q (q (q (q (q (q (q (w 0x135c3af85a705f6 0x20b41b587210e52 0x13ec34d86a3102a 0x1c5406381bf147e) (w 0x1d843ad88770de6 0x4ec15e876f0dae 0x2ab43b342fb8eb2 0xb9217dc2fb057a)) (q (w 0xb960b3859307be 0x5443afc58d1679 0x169c1df83c3085a 0x2c3c26b8729010a) (w 0x1a6c40a82e508da 0x1c5421881bf147e 0x23aa172c76f0ec2 0xb9415e4aad8346))) (q (q (w 0x1bcc3ac813b018e 0xb9617d875b10ee 0xb942b5c56b0579 0x1d6438a843105f6) (w 0xb963ad88770de6 0x1dbc17dc7f1147d 0x1d143b347f188e6 0x28ec338849d07de)) (q (w 0x1d643f882bd08e6 0x1d923a2c2e50eca 0x1d142b582e50fe2 0x1bcc3ac87150862) (w 0x1d9a172c75b10ee 0x20541b5872109ae 0x28fc27d869b0d46 0x1d843b788770de6)))) (q (q (q (w 0x256c078805e86d7 0xce419b82d703ea 0x93c352863b0bf6 0x1dac1b5873d1736) (w 0x10ba02fc76f0eba 0x101c206811d13aa 0x24453d815d094a 0x59c02e806d0d7a)) (q (w 0xf7c04283291206 0x1c540df81670b26 0x5445b74329818e 0xf041df858d03d2) (w 0x135c2178429010a 0xca423684a1161e 0x1a9434d85fb102a 0x1c540638431147e))) (q (q (w 0x1d843b788770de6 0x171c15e805f0dae 0xb943ad87590276 0x263c0788a3c80bf) (w 0x231455a894507e2 0x32c2398671093a 0x21451d82bc810b 0x1d643ae876b0276)) (q (w 0xb9402f85511366 0x6fc2838a8a810b 0x164c09d80c70862 0x21436b82bd0b76) (w 0x1c543b082e500be 0x2e9c088405f8eb2 0x1c424086f302da 0x2e9c0b686f2810b))))) (q (q (q (q (w 0x1cf4042843501da 0x3b623982fa810b 0x17ec40a80850eca 0xacc5cd86a50d36) (w 0xb963b7805f0eb2 0x205435285fb0109 0x2161598b9b0d36 0x10d407883f1131d)) (q (w 0x126c55a849d128a 0x11cc3ae876b0196 0x16ac50a87288653 0x11cc19486d705e2) (w 0x205433a80850eca 0xacc5cd869b0d46 0x1d6402f82e50b7a 0x3cc53a405f8276))) (q (q (w 0xb964ec869a810b 0xa194c0f3147e 0xa6c15b41a98352 0xbfc53542b780be) (w 0x2a94379816d04b6 0x1c544de869b102a 0x1a6a1b5c7610b7e 0xeec3b343df94d6)) (q (w 0xfbc2b1851f0b4e 0x10c423685b10962 0xdac17783df0ec2 0x2a94379880102da) (w 0x1a6c35088150d26 0x1dbc06385bf147e 0x28fc5d7869a86d7 0xdae3b7836b0eca)))) (q (q (q (w 0x3dc5088b210341 0x18bc17782df0b32 0x1bcc0b68b1b04b6 0x29ac552846d05fe) (w 0x1c5421888151002 0x141c13984610b7a 0x96e4de87608343 0x1a6c5d781a10ec9)) (q (w 0xadc15c836b04b6 0x17e09d805f0536 0x17b209dc4ff0b51 0x1ebc1c941a1860a) (w 0x9ce07988b684b7 0xade51f8a0d111d 0xdae01a802f014d 0x10d2103c2070d05))) (q (q (w 0x58c57d447b88f6 0x12744a2898c8903 0x94c35d44d7956a 0xa1445c456b849e) (w 0x2dcc15685ab0b4e 0x1c8604680a68d07 0x2692394c3110795 0x14ac5aa47458c3e)) (q (w 0x1ebe2d585af0b36 0x11342d680991649 0x164c1568b73050a 0x140c5234099896e) (w 0x5943d742858a46 0xd4c06e842c889b 0xeac00a800b0022 0xe523f8c52d115a)))))) (q (q (q (q (q (w 0x166445645f78bee 0x372447ca13145a 0x102c4e1800b002a 0xd0425a83dd0d72) (w 0x161421348b785e2 0x13240ce842c9173 0x248c1368b1e833b 0x1c455942df85be)) (q (w 0x240e1758852918b 0x9342ba84090d91 0x5b43d7498d847e 0x2c00a83ab0df6) (w 0x67c21647af8022 0x269642b8585132e 0x7ea4d9c9231699 0x166c4548af70326))) (q (q (w 0x64e28485230b06 0x223a225ca310895 0xdbc2ef49bd8326 0x1ccc3b749c38356) (w 0x16140ce49d58b32 0x169c17782eb0b06 0x27ac456852d0b5e 0x2fc09549d593aa)) (q (w 0x1dba4ecc15f02ba 0x241c2ef49eb85d6 0x265a2efc4310356 0x241e2d5858514c2) (w 0x152c0e3837b09d5 0x177c1578786942b 0x34c1d08a150ff6 0x288c3b7890701b6)))) (q (q (q (w 0x14bc2bd859b03f6 0x27ac2d785ab170e 0x372483c7550e6e 0x161422549eb8172) (w 0x16bc2d58529145b 0xd0425a48b7916e 0x28ee2d58b690683 0x109c4898341151d)) (q (w 0x22dc51d85850896 0x22de3668aa68683 0x16bc2d584bb1171 0x22b43f888268977) (w 0x441d583528fe3 0x23740fc858516ce 0x1fc645687f1084e 0x17da413ca9d128d))) (q (q (w 0x11322abc8130aae 0x3cc088444d85e2 0x20a455e45f780e2 0x2376234849e9027) (w 0x90419b491387ee 0x204e40983070483 0x17da49bc305126d 0x17de2cb86a50bf6)) (q (w 0x28ee4688b7d0e9a 0x17b410d88291351 0x25141f88653104e 0x19d44cd8ab5093a) (w 0x165c34d86a3105a 0x11cc3738a3b0f2a 0x1d343b38b7d0076 0x1f843f7872b0f5a))))) (q (q (q (q (w 0x90618782409477 0x1d0442982eb0e79 0x2d0a523ca3b147b 0x9b41ab85750f1a) (w 0xbbc1428715033a 0x160c429852305d6 0x1e36509859b0b0a 0x15d413283ff0d81)) (q (w 0x1d6c413849d07de 0x16cc29c878d0e3a 0x1a6c41684730a46 0x165c35186750c9e) (w 0x1c5416f862e8f1b 0x14043c642df85d6 0x2b23c6ca3b148e 0xa5c2164a47847e))) (q (q (w 0x2a142ba42979252 0x26a4351823f0cea 0x2d7c50d49298b2e 0x22b42a4892909da) (w 0x1c4439e8827052e 0x16142c1857b0a46 0x214c1698a130b32 0x14e44944a6188e6)) (q (w 0x165c34d882d0b66 0xa143b484f71253 0x11cc42982d30a46 0x11cc494428594c2) (w 0x209c2a28b5e9253 0x24a4276862b1436 0xb4c1428297115a 0x15ec2c185850b32)))) (q (q (q (w 0xa162918a1310a6 0x20f41b484e11435 0x14e434e859709da 0x11cc24d883f0ce6) (w 0x28ec142878c907b 0x28ec4818764850b 0x9940fd478d850a 0x18ec4c6833884cb)) (q (w 0x152428085970d4a 0x1d9443f8297115a 0x148c50985850b32 0x1e4c3a587271476) (w 0x214c16982850f1a 0x32c4c742859476 0x1e36079814b021a 0x20fe3b7803b0dd5))) (q (q (w 0x243228dc51b165d 0xbec3aa490387fa 0x25245c8490d88e6 0x22cc088492988aa) (w 0x1c435285fb055e 0x1dbc459ca230b2e 0x11cc17d8285121a 0x22e645c85aa931b)) (q (w 0xa144c680ed0f39 0xa8e0d582a2931b 0x2ad44a283030ca5 0x1a6c351882d0cea) (w 0xf2c2cb824703ea 0x140451dc4731352 0xb4c3b7803b0dd6 0xa143aa87ff0f76))))))) (q (q (q (q (q (q (w 0x13f44d447bb931a 0xa144868a61849e 0x1eee3dd82d3131a 0x10c42d585851251) (w 0x1eee14287bb0eaa 0x16645158a1515dd 0x16ac4b589470af6 0x1eea494c4b70e22)) (q (w 0xbac3b240ed81da 0x2dec4d447bb81da 0x1eec3c9824f05a6 0x3b43a582850fd2) (w 0x5a417381108f77 0x263607687e085cf 0x1f8c35086931689 0x2aec3538a150b2e))) (q (q (w 0x166406980db128e 0x147c297852d0af6 0x16bc2d58b8712d6 0x14ec1514a158e4e) (w 0x285650a87648547 0xb9c1a382ff0541 0x178c0798aa50e02 0x1a6c40a86a50bf6)) (q (w 0x285411f89930b2e 0x1fa45bd874b131a 0x3b43c987bb050a 0x1eec5bd8a1485cf) (w 0xa143f482e7049e 0x3b64c680ed0e96 0xb9e06c83451149 0xce419a824b0601)))) (q (q (q (w 0x21d449881788603 0x2ad424e830302f3 0x10c446987bb928a 0x1a942fd87510e86) (w 0x19d434d882d102a 0x6c09948758d46 0x17fc2fd80cb0226 0x22961fd88dc8037)) (q (w 0x234e4b889f70285 0x1eea235c62108d5 0x1d7c57d462188e6 0x253406387970852) (w 0x2e4440584550d82 0x1c7424a8431141e 0x3cc3b980e10db6 0x16f43ca475f886a))) (q (q (w 0x18823ddc49501da 0x11a424c48dd8ffe 0x19c498449987f6 0xc0c3c688d09263) (w 0x1fbc3ca849b128a 0x17ec1a688dd0932 0x1a6c41688150d4a 0x246c2cb86a30cea)) (q (w 0x20b4181449988e6 0x1a8c33a869b0f1b 0xb9e17882e691a3 0xb9c02f87ab0fd9) (w 0x1a6c3f987950dce 0x1eec24c891b0b2e 0x11cc24a80ed0e9a 0x12663e687fe85cf))))) (q (q (q (q (w 0x145a3ddc24d0c65 0x25144da451781b2 0x18ec41686750482 0x1a6c35188d105ae) (w 0x11cc2cb8a3b0d4a 0xc0c1e486628f9b 0xf4a181c473093a 0xc0c3388815105a)) (q (w 0x2df43e6430388e6 0x2014123889687a7 0xc0c5c8868b1016 0x127441686a50c26) (w 0x10d407386a30cea 0x165c34d881508e6 0x6143dd86ca8cc7 0xbdc28b897502c6))) (q (q (w 0x1a94309876701b2 0x21dc381832f0b2e 0x1fbc3d683d30dce 0xb9e5be874d05ce) (w 0x91e16b82470671 0x19cc34e8b7d0b2d 0xb9e23982e7156a 0x3b43a085bd1219)) (q (w 0x11cc48243d3892a 0x11f43af86f68ce7 0x126c24e86210cd6 0x26443cc847311a2) (w 0x125407685510b7a 0x205435285fb07a6 0x1a8c33a869b105a 0x89c2a1447d8b2e)))) (q (q (q (w 0x22cc02f42278b66 0x171c1fe880b0ff6 0x11f43518675093a 0x205424a80ed07a6) (w 0x11f623985970d36 0x19d423e84731569 0xf4c28085970d46 0x132c25b850c87a7)) (q (w 0xd5c28f81850992 0x1bc48c855f03b6 0x172431f406f84a2 0x1d042de875488fb) (w 0x157e14d82ba8a87 0x126a2d9c1851449 0x21d2237c46f08ce 0x2ad441689990f9a))) (q (q (w 0x20541a686a30cea 0x11cc1e985970d36 0x140c0e4847e8c43 0x7e440586590e9e) (w 0x236424a843108aa 0x10cc29c80e106d2 0x1bc439f8aa9086a 0xc0c43b80850cd6)) (q (w 0xb9c3a887550daa 0x20541a6882d07a6 0xd3455a866283f3 0x20b44cc86a30cea) (w 0xd362cb869b102a 0x2564219c5850b59 0xd340fc443585ee 0x126c34d8ab50c42)))))) (q (q (q (q (q (w 0x1a8c33a849d07a6 0x12540768b410b2e 0x7e623983d3065e 0x20f42338469131d) (w 0x3c4079873f0b26 0x286c06584b7104a 0x1d443a183870be2 0xb9c0fc86d50606)) (q (w 0x17a1a6c1f90a02 0x10c450d8455086a 0xb9c24a8523069a 0x441a941f983f2) (w 0x3b40fc85c685cf 0x11cc1e9832f092a 0xd3610f882883f3 0xc0441483071665))) (q (q (w 0xac43ad43078ca6 0xac43b743878ee6 0x14540f243d38f0e 0x20a418041e58a26) (w 0xe3c00f83588603 0x28342cb401f872a 0x17c64528306886b 0x127c2ac83b908d5)) (q (w 0x1a8434986a30cea 0x3cc1e685968c43 0x198e2128480879b 0x1a2e2cb89050d35) (w 0x1d7e239805f0ed2 0x1a2a3ddc2b50ee5 0xad40fc468b88e6 0x11bc0bc47cd8ebe)))) (q (q (q (w 0x205435285fb0606 0x19d455a849d0d36 0x20a0bcc5970d46 0x5e436c803b01b2) (w 0x1d7c0fc84310f0e 0x1bd434587810f06 0x165c351867510ee 0xff41e687cd0ee6)) (q (w 0x165c3518675093a 0x5e606c84808107 0x1d7c15884730105 0xac4096408383f2) (w 0x20e0fc875f0106 0x17c3b4830389ea 0x11be27d8786879b 0x1272345c2b50f29))) (q (q (w 0x17cc3388111071a 0x3cc0418473175e 0x17ce1e681f90f76 0x28d43c08b370efd) (w 0xf340fc83030be6 0x13ec15a879c8607 0x17cc51a846e8ebf 0x1e5a041c0830606)) (q (w 0x97c5c6430389ea 0x13d43b445f3904e 0x15f40ee82ac8f77 0xac41e641dd8b16) (w 0x2222041c1f90106 0x4342bb80c70a92 0x16142258afd094e 0x2b820fcc26308c2))))) (q (q (q (q (w 0x1ebc5778ad11156 0xbfc11c8577080a 0x166423081f9068e 0xf36175885704c6) (w 0x1d043b989c30f2d 0x1d9c41383cd0897 0x165c35285e30bf6 0x13a40418963050a)) (q (w 0xf3619782ba850b 0x20c3f04285850a 0x142c395828488c3 0x129e18583ca850b) (w 0x2de43be81df12c5 0x20c3f180ed0e96 0x13a64e1870483bf 0x6743d7cb1b1159))) (q (q (w 0x13a43ad82ef02da 0x1a6c40a8aa5147a 0x16642c185af0b2e 0x148c50885851436) (w 0x1d640ef85bb050a 0x13a4175844a89d3 0x148c50d85bb0b5e 0x129a225c1df050a)) (q (w 0x148c2dd85af05a6 0x1f361ab88a289d3 0xa1450d84e90eb1 0x228a274c44b03be) (w 0x1cfc3c0880b86de 0x165c351864f094e 0x112c274829706ae 0x284416985851436)))) (q (q (q (w 0x148c0ef85bb0b5e 0x31c5c841df850a 0xe4c1ab842f050b 0x1a8c327845500e2) (w 0x1d2c218859706de 0x256c0d0444b8106 0x18ec08983cb0672 0x6862cb86a50bf6)) (q (w 0x20c3f18b790895 0x22b420282de8897 0x16ec177819d06b6 0x16142c187750a46) (w 0x1d9c3ad8b210b32 0x77c31882df8896 0x18c61b787cc89d3 0x2c8451e8585052e))) (q (q (w 0x193c27485230eea 0x16ec16f85970d46 0xb7a274ca1b0896 0x77c2748797055e) (w 0x6765b5819c85bf 0x2c6c0d081670dd1 0x1fdc382807112ee 0xd5c45686310f62)) (q (w 0x1664474873d033a 0x2c8416985830b0a 0x193c3b385230eea 0x165c34d86a3105a) (w 0x67616f8a1b0896 0x4441ac80f108f9 0xb0c1d786e71262 0xdbc0388a931016)))))))))) (q (q (q (q (w 0x205435285fb14ba 0x165c351864f0d36 0x16ec01d874d0fda 0x11f650d844b033a) (w 0x2dcc2a4822b0ae9 0x1bc4513882715e2 0x682274ca9d0e22 0x1fdc374807112ee)) (q (w 0x101427486310f62 0x23a41ab8361115a 0xb4c2c28599052e 0x11f429187751642) (w 0x1a6c351882d0c9e 0xb7c0ce803b0b2e 0x112c2dd81df1436 0x77e5a88740833b))) (q (q (w 0x19ec14bc53b1531 0x11f651f869b05bf 0x11f4274c90713a9 0x11f43ce46319446) (w 0x1da451186310f9b 0x18c6225819d0ece 0x1f362df87cd0f2d 0x112c0ce8a230c62)) (q (w 0x177c07982a28c63 0x288c157874d0efe 0xbfc0ae45df833a 0x16d423681df0de2) (w 0x14ec2b68439012e 0x1c445778a2b128e 0xd5c14a84c6812f 0x25c1758b871016)))) (q (w 0x14bc27480d30256 0x14342ef896b0a5a 0x16bc2cc859b0076 0x1a6c416881505d6) (w 0x1ccc2cb86a30c9e 0x674511844b0c62 0x12f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2435096330065307287556),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1950091625946628101),(15,12102523335812707876934),(20,7674638256168252850309),(22,92370050818182),(29,1153060607123431581),(37,999917878961578119),(47,139103724535895),(49,10920940892388331929607),(55,500950148459636122885829694159596789506065),(65,139102515896407),(66,188022998622263),(67,108313439338637),(75,5192923325715799841053267072835648),(76,189338179076926420246002289105428228091618214102139030),(77,113260906021007),(97,5071174397523272421231499501068471),(118,9445872499604613038167),(122,188022327074823),(123,1040433780048076967),(124,210014103412795),(150,1491011),(152,1026920227353051177),(155,837758051981418645),(157,1477242805553758249),(158,8080394567646874599564),(164,10551960982613777358867),(165,153935319212039),(168,8227964015537009361036),(169,188022327394359),(188,626462041856801968191643558033),(189,9335097462319832539309),(196,51509734935509093791482097238045409284),(197,160531650748420),(198,262474118076930293647676858374),(199,8560068465856640852101),(201,633901773933556344464017268898),(203,8560329707623531487365),(206,9335137995265362165847),(207,1049447026616762533),(208,2150192929464922794645070855340038),(210,131401304367238),(212,163424709428498567262059511812),(215,13208337187765825708079),(216,886453928013460628651850924038),(217,10847144907794660253702),(218,10847144912192706764806),(219,10847144912193042309126),(229,1477237858758156356),(230,1035923583082487942),(232,118211795386437),(233,77380587521266241387331744),(238,8375677594009993519254),(242,1657456611449176144),(243,3910984495092619116572),(247,9076770979996205637767),(250,1819512527936544812),(252,1716586590825197469356715399695737595958149972370620416087),(253,102266259734690),(259,4021795574921199894565),(260,111225344864159680141066285),(262,9445872479810987868322),(263,1040451374381850759),(271,210013029539887),(275,115465919294318281243607103),(276,126941380316464785496784910),(281,9445602263833211363488),(288,175926222905385),(291,1441187617906696221),(300,277330607695589446404865884176),(301,99139776467212285183049736),(304,633901771793504325789705044113),(306,8892168410377017901201),(307,837766848812695697),(310,1085473625552068770),(313,100066162040855),(316,6491064393946224564979733361033236),(322,1220649),(325,837769598330101906),(327,2251609936497483573855380341899308),(331,1612350795985772631),(337,4169432591648145350678),(347,7584096348),(353,1477237857751449641),(358,1108009767241474203),(359,12950091770787864870978),(364,67103315944335515105501319),(365,106115557138606),(366,869298643609600157),(367,1860048775491149911),(370,207262304362518),(371,65894242622850079749456004),(372,106115557138460),(374,131957435981998),(381,7584096350),(384,1000352269977598010409148071965),(385,126456722956352),(387,53171412006152339592386521244270780445),(388,126457663250599),(394,210013029621791),(398,869299743725289634),(404,62128245973047),(416,633901773084934052332917235892),(417,391848905870377015),(420,80273342496835),(421,4990022473165680938140083596443780),(422,1000371008069493576934296526877),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(428,178125984538628),(433,116561924366468),(434,125358017388676),(435,125358554259588),(437,7674732831760427630725),(442,12027736550504854511622),(447,117661570228358),(448,126457663250566),(451,105564458188854),(460,15053020595190753755202),(462,923326993851793540),(464,932334193106534532),(466,7342691439533838475398),(467,986377388634980484),(468,2271793298505211346592742542278665),(469,119860593524899),(472,12101532537847171039300),(477,5132071145447509533574677539397780),(485,57178967228476),(486,12215189569),(487,108312969494662),(489,131952737648694),(490,58337718276893112024162344),(491,13209454081026391023695),(492,123709488275604),(494,1153045214162182304),(495,207263780814903),(506,123314603042287727034376258),(521,1080987069898653895),(528,123709488275589),(537,139104060334268),(538,2891880),(540,188023401275423),(547,999917878962077846),(549,9335088452370926207063),(550,77380587593311188155621533),(559,9076798003793396162710),(560,1139536065084432471),(565,32039965719552235623956508),(567,131953610006582),(571,1477237858892283921),(573,188022595969046),(574,62129387135063),(575,1071984270166769830),(576,76470978287233507569860753),(585,207262103035942),(588,1657456611448856617),(593,1000352269977598010409617956893),(595,57178967212087),(601,77380144799408473029337248),(604,633901773564567400001813487778),(605,77380587557302185970278588),(618,5132071145749814730407088525484096),(619,119696643127111072944242717),(626,118761551470739),(648,13577312605488242360365),(651,626466576509298219007717146781),(652,13577312602189103489072),(653,139100905013276),(654,6004321182859828938078344638955526),(656,200118431744044),(664,8449626711987856973988),(666,1080994217999302828),(667,1135039063399170220),(673,9482765956958927716392),(678,131957436235950),(679,131957436039342),(683,633893308094894549421185482760),(687,12886278199),(689,1657386792662171728),(691,633901773564607953290590052518),(693,756683909819277361),(694,62129319952471),(695,626470506182461410584500281506),(696,9445818463007429484711),(719,138555311210682),(724,1477237857751433257),(729,1085497268072390693),(738,140754468626620),(740,1751936540138848260),(741,170427993604127),(742,1769950938648330244),(743,1787965337157812228),(744,4503148070054836992469201363058833),(745,1751958533056086060),(746,1823994134176776196),(747,1842020080779714564),(748,1842008532686258180),(749,7748447747163028619411),(750,207262304362544),(752,51680737746952),(753,3547447),(754,227053513662502),(756,3547409),(757,3252501),(758,14905446628855839596585),(759,212945636025492529259076435972),(760,479170744036687511012086748975743252226077),(761,5192923329041046992427079574036642),(762,3449113),(763,57180443566121),(764,3514649),(765,3547417),(766,3350811),(767,3547421),(768,3547423),(771,3350821),(773,3252519),(775,3350823),(776,2433128),(777,3547433),(778,1769972931565568044),(779,14352044320389790793794),(780,1783483730447679532),(781,14499618272979467206722),(782,1819512527466643500),(783,1842030525603495980),(784,513164586893543195965136305232919537401884),(787,9076816018191838306482),(788,20871757886),(789,139099496538217),(791,119860593524916),(792,76473044552264889645326400),(793,10920940892388331913233),(797,3547457),(798,3187055),(800,3318085),(802,3252551),(803,3318087),(805,3449161),(806,193529012559952),(807,3514697),(809,14942340130748496445506),(810,80273342496875),(811,14610298737421724516418),(812,756685010740740136),(813,125354124558468),(814,116558031536260),(815,864771401797632064),(816,227055460081686),(817,5131986960083491167657412187627665),(818,3383607),(819,3514711),(820,138554573168781),(821,262471399174585426130516852764),(822,1441187618913329169),(823,138548264091780),(825,227056064143447),(826,3514721),(827,1080944183911415920),(829,3383655),(830,1040457421158686884),(831,8523364128893101547655),(832,1139534415481462938),(833,42540427923871566583874687742927667350),(835,963850593599782998),(837,125356473655360),(838,819735405523927094),(841,3481969),(842,77379554463065167451390111),(844,1035908187637710950),(846,3449209),(847,9445746396066469306528),(851,1008886589873487968),(852,98965845491844),(853,51681409089584),(854,657604719426961424),(856,77380587633824342945783954),(859,869283249304879120),(860,9445872508950864920789),(865,4401810305995681375456423547379846),(870,1080943079768596521),(878,2547816),(879,8560329705973257527462),(893,711649014467035166),(900,123709488275652),(903,170981440626743),(905,7969961830873688367239),(907,8560320698774942154901),(909,13909313428480787251208),(912,62870046294216368882516103),(916,57178967212063),(918,131406002446470),(921,1139548159779283125),(922,74357498236005668575559814),(924,70126220951341721758015622),(930,277332120402588641210264829996),(937,6980091966),(943,1080963427713491008),(950,89464680084053315413131272),(954,1139543212245655740),(955,89471284018418509091504132),(962,115463853218432584549589014),(965,7932955736241568268438),(966,227072774250575),(973,1720431688813174823),(977,131956831846511),(979,9445818456959444779215),(981,227056735281246),(983,5132046386042113360223675480277151),(985,1477290086768582697),(986,207265525981278),(987,42540427871878387165366139501594017942),(988,12101573076292473487368),(989,15436513385),(990,1080994217999302821),(992,2150190453584585897409895756611588),(998,636377653606249193590368165952),(1005,262474118076966323544475885574),(1011,74357498236005667501957255),(1016,633901773121796015282944852148),(1020,10920940888539839766533),(1024,227055460081719),(1026,10920940892388331790341),(1028,10921224649951181709317),(1029,12101532543345400250409),(1030,589436190510778459326159636648509812482068),(1031,2892057),(1032,210013029589023),(1033,122113314174702019078856733),(1034,3383639),(1035,30239120154632),(1036,154485544902678),(1037,210013230915615),(1038,1071984270166614182),(1039,153937466810388),(1040,210014305050686),(1041,869296994543485073),(1043,9445872508948314439842),(1044,14905446628856040898589),(1045,138003206545556),(1046,3383679),(1047,5838921759),(1048,15906275440),(1049,15906537584),(1050,1134995623226376222),(1051,869299742987010207),(1052,3137913),(1053,1044961022799618212),(1055,9445872508400705601564),(1056,495449291633590334),(1057,210013029621815),(1058,1130525566757953671),(1059,13577312605488175251504),(1060,210013029670967),(1061,131957302001805),(1062,9334908288592877338778),(1063,126457663250575),(1064,175926222970928),(1065,1153060609002873020),(1066,262470492037476332793191841836),(1067,1153060609606557877),(1068,140754468945981),(1069,118761685950612),(1070,9335137992517187002513),(1071,1153060609606459549),(1072,1787965339640979460),(1073,1720437186975481918),(1074,1153060609002676412),(1075,13208364209916567019561),(1076,2629736),(1077,1139532766213980314),(1078,14906410425567597305916),(1079,175926223011895),(1080,792359005287501339999246753852),(1081,170428664832038),(1083,5839003679),(1084,1787965339640979465),(1085,175926222913567),(1086,210013231210558),(1087,1139514621721690274),(1088,9224371956382669463709),(1089,1139514621251829917),(1090,591805161882311353947127013526),(1091,9224412492627606724791),(1093,9335160511064878760114),(1094,9335083949869669654692),(1095,77380587593330982787858601),(1096,1441214007527940127),(1097,18791718920),(1098,153934379532305),(1100,18791718932),(1101,8892402629997260054577),(1102,25637150830),(1103,1477242806694625321),(1104,67),(1105,1477237857080344617),(1106,1585329197751574557),(1107,11275468809),(1108,9335097462319832473769),(1110,1031444175731146949),(1111,125358956986572),(1112,6653185011820738078370788583153672),(1114,59847953106111429574983815),(1115,89469365737213464821440548),(1116,9445872495206566756540),(1117,18790645765),(1118,12987016795678822875185),(1119,76472417268391341102235805),(1120,8560320698775009263749),(1121,18790817814),(1122,153937466695711),(1123,1130533811484336284),(1124,7859159740101816459411),(1125,62870636653085369849487502),(1126,72845455256526777146785932),(1127,67102504256071074493677710),(1129,564565040150818899974614655124),(1130,9224480046622218576019),(1131,959367336615452819),(1133,8855139752659871146012),(1135,8080520668986331078804),(1136,8191075032088595030158),(1137,9076811516241478590614),(1138,8302007728900203405472),(1139,1013428127954141332),(1140,210012559908895),(1141,1333122667527872550),(1142,1333127615330197542),(1143,72845455265533977341075592),(1144,210014305050718),(1145,74357239914028594649227462),(1146,9076811514592278274246),(1147,972895730301067411),(1148,8781695141208258961583),(1149,1612350795985772614),(1150,13577312604388730921008),(1151,71937838568131166416920721),(1152,57180443689015),(1153,12101951383609444933640),(1156,9076843046387410083975),(1157,9445872513894774448283),(1159,1477242807164370961),(1160,8781690634858913120422),(1161,193520556679197),(1162,1067447680156934276),(1163,8892371100950437871782),(1166,8302016734450324963473),(1167,1153060605445644453),(1168,1135039057156775977),(1169,1139516821281816738),(1170,9076870068535266418886),(1171,8855301925678172479529),(1172,348491185248211343915331765843455202623528),(1173,125355601207437),(1174,7822234725107067043972),(1175,9261373529272213880982),(1176,153934379589637),(1177,8892375605650314944687),(1178,1441214007528095785),(1179,175926223003677),(1180,1139531116677685405),(1181,119860996194508),(1182,968373436358566035),(1183,981902380337037398),(1184,170428463505427),(1185,3088681),(1186,193520556793885),(1187,9445872475962495828130),(1188,118761551708181),(1189,153935319130120),(1191,18791718953),(1192,9298118379386046660742),(1193,7084351460706658451520),(1194,8301958157414907936913),(1195,3080425),(1196,972894631594729629),(1197,1823994134915096582),(1198,981897982156210240),(1199,62870636594536924620849285),(1200,6383334645262242160775),(1201,1157564208629153856),(1202,125356472795190),(1203,2435096331165020241924),(1204,117112082825237),(1205,77380587539278989488464020),(1206,170427993546774),(1207,20804198431),(1208,68916630976868551216070813),(1209,25635987503),(1210,7084396500551491420308),(1211,12101532534548031938567),(1212,1153060609606557869),(1213,170428262178854),(1214,6979502100),(1215,3088713),(1216,7084396500551491289125),(1217,1612345848115683335),(1218,2302056),(1219,25300221960),(1220,1333122667058085924),(1221,123157584019520),(1223,2150165702038093121384051967574020),(1225,123151745286198),(1226,9445872479811256221844),(1227,9445872482560035291284),(1228,25636462686),(1229,210013029670971),(1230,6979502088),(1231,118211795779732),(1232,74357461157846294518423702),(1233,74357461157846294518218887),(1234,5192923326622494205771390410621076),(1235,968391031027835037),(1236,57178967212080),(1237,74356870862035935812698271),(1238,210013231112254),(1239,72845418376549429549342860),(1240,210560839303228),(1241,9445872508949119746210),(1242,63472786966907651102848931733105393708),(1243,9335115446478148223133),(1244,131957436039345),(1245,2662693),(1246,633901773933556344464419922082),(1247,89464348038150891455676424),(1248,34088551628808),(1250,153937466613780),(1251,154485074944022),(1252,170980568129567),(1253,1135039063399170237),(1254,138549069095007),(1255,138003005079700),(1256,1477288986652753928),(1257,7859123709654858776708),(1259,170428664832022),(1260,549711270910478344857154977934),(1261,14942340134597927993410),(1262,14610298741271156064322),(1263,1697913688730034217),(1264,9076798001593969721415),(1265,9076798001593969074199),(1266,70126220933327874010955926),(1267,959366236432547868),(1268,64987621932496274090868764),(1269,810733704968315012),(1270,7859209291242790887558),(1271,5132058759699407531524040141357188),(1272,609136625549358428175966994566),(1273,7564011834922329342097),(1274,72845455265533977341075596),(1276,963857187447693335),(1277,131957436063918),(1278,12987985065750416711748),(1279,18790662151),(1280,170428664832031),(1281,130307430326404),(1282,812187197062890234389511913540),(1283,6491064389714467633450172342042644),(1284,1612345848116158543),(1285,981886983952621719),(1287,193520556818449),(1288,1139548160853377249),(1289,1153060609606951141),(1291,1044961018638082117),(1292,15053034108739421585474),(1293,15436415081),(1294,626473226191597407327640371359),(1295,8892375604550803300525),(1296,8302003224201131188381),(1297,16107503721),(1298,1085497268072390820),(1299,6752265023136403062824),(1300,9224480049372071608498),(1301,7859128219301800099880),(1302,1130528865292820684),(1303,252559716987521837668862312452),(1304,118761551708293),(1305,9076770979996205965462),(1306,53332152950839),(1307,1085497268072390852),(1308,111225344864159681416273961),(1311,3080305),(1312,210014103412791),(1313,9076798002144061571207),(1314,71335183677961894102401192),(1315,7674566190327676338225),(1316,107764220035174),(1317,1013429776952729733),(1318,9335137992517187010705),(1319,4990067043843388858169645962961063),(1320,74357461301979076927676551),(1321,1697914238821498888),(1322,959366236768223379),(1323,8523368657784919343254),(1324,981889732597473426),(1325,1153060609606557853),(1326,548905),(1327,213310356627460),(1328,62126769537065),(1329,207263780880439),(1330,16108011625),(1331,9335137996365948010660),(1332,111225344855152482161532969),(1333,227054990114871),(1334,70126147164364328817426564),(1335,1153045214161264721),(1336,1139543212782297220),(1337,18790662161),(1339,227054990139423),(1340,238048629940246),(1341,62870599741582824055120008),(1342,74357129229057803783684231),(1343,175926223011871),(1344,153934379515921),(1345,262463237744553761983627837444),(1347,74357498236005668643004591),(1348,1139536611148849264),(1350,10920940922624901677063),(1351,1153060606586691772),(1352,1477295583722520584),(1353,188023401275411),(1354,9445746397715602505888),(1355,1396149423549374502),(1357,1261055728110698504),(1358,1153060609002479789),(1359,160531986292740),(1360,16107995241),(1361,22951944223),(1362,188022327271455),(1363,1333122667527872548),(1364,210014103625815),(1365,68010268423848631332905102),(1366,1333157305902301225),(1367,9445872513900076433581),(1368,124808865546388),(1369,153937466613768),(1370,193520556818509),(1371,125358352932996),(1372,13577312605488242499632),(1373,1008926177124515936),(1375,999917878961954963),(1376,524943402074197386377844367494),(1377,1261055728110870548),(1378,116010960257179),(1380,74357498236005668642668679),(1381,8560329705974398263431),(1382,13503521126143398363185),(1383,74357719596934552016576681),(1386,117661570228361),(1387,1396172513494884393),(1388,227056735281214),(1389,2545947935142031040518),(1390,10920936392637465042952),(1391,1135030815786934417),(1393,62870046285209169761992837),(1394,2804215883863232135172),(1395,8302003224201131196575),(1396,12987985065750416695304),(1397,8523220018653901873287),(1398,8892375604550803234985),(1399,981897982156013608),(1400,860288145685758111),(1401,1040457421158785193),(1402,53199193144132843315757192),(1403,1085469776657326242),(1404,6420241645857945133211),(1407,59848285192545700758487175),(1408,9445872513896116764834),(1409,1477295583722504200),(1410,810730956054904964),(1411,1008912431550562358),(1412,7084373970457585549376),(1413,227054990139447),(1414,210014304714799),(1417,9335137992517187395744),(1418,141303419248704),(1419,633898145016045481903791554720),(1420,74357830281905344559308966),(1421,9335137992516180377759),(1422,9445800442560935207072),(1424,1139548160853319905),(1425,9335137994716478775460),(1427,8560320698774942154884),(1428,9076843046387410321519),(1429,14094443003379419758654),(1430,55012803184930330922893340),(1432,47833118334996),(1434,100617461981248),(1435,9335137995816191828137),(1436,5132071149981424160061994871103650),(1437,1585329197751697425),(1438,8523220018653901873302),(1439,9445818456959042035872),(1442,1657386792527913008),(1443,720662261975318589),(1444,4888635188480499354405059534512278),(1445,12101532540045724098568),(1447,12101532540045590077457),(1449,633901771793504319193440600224),(1451,77380587593332631719747760),(1453,9335137994716478873769),(1454,5192923330552536312854937295315106),(1456,139104060399804),(1457,5132071149981424160061995609325730),(1458,549700692145365843807275499662),(1459,1153060609606852813),(1462,111225344837133135849709616),(1464,18790645777),(1465,1130507972356915350),(1466,508963386433019926),(1467,9445746397715199418525),(1470,15302197353),(1471,75868987556423631027691686),(1473,274853518764904977228000968708),(1474,15436906601),(1475,140754468757692),(1476,8302034751047723122833),(1477,12080971841),(1479,6979485704),(1480,335892),(1481,12080971796),(1482,633901773564405268764215738525),(1483,3080233),(1484,8523233532201361793186),(1486,7859159740101682143365),(1487,67103020796430335752716433),(1488,68009715161141307633746065),(1489,9335083949870810767524),(1490,65289853518020263967604868),(1492,860289795288826018),(1493,207263780757524),(1495,227055661408311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689014,get4 s2689014 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689014 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c56182af0f01 0x25c3a787ed12d6 0xbac2cb86a50bf6 0x25e318819d1446) (w 0x1bdc0efc16b0961 0x1b042b6843908da 0x193c16183ef0802 0x165c34d86a3102a)) (q (w 0x1d043cb879d06de 0x112c0ce8a23012e 0x112c0ce8a230f9a 0x19ec14b8754812f) (w 0x1dba21cc69b052f 0x11f60ce8a2308fa 0xd64274c5d70c85 0x81a2efc9310222))) (q (q (w 0x14ec5a281db1552 0x177c375824f07e6 0x1c440582c3075e 0x193c349843914ba) (w 0x1a842fd8613105a 0x165c352869b0d46 0x288c23e803b06de 0x2b92103c097033a)) (q (w 0x76c1fc81ad004e 0x1c440582c311da 0x174221cc36f1526 0x12841a988b70202) (w 0x10bc1088033030a 0x23240a18975085a 0x1bac17b80d902ce 0xd5c1d7876f0bbe)))) (q (q (q (w 0x1e1c038880b0586 0xdbc19787370e16 0x193c35286130bf6 0x277c53b8a5d0d46) (w 0x288c2cb869b052e 0x11f4127843888fb 0x2054327829714ba 0x1a9434d86a30c26)) (q (w 0x6741038a230b2e 0x1fb4103c0970896 0x29a450b85a8852f 0x25dc4ad88288873) (w 0x177c5c883390482 0xfe45c588bf0dd2 0x1c40ed81850872 0x184c3278693052e))) (q (q (w 0x1a8c350863b0bf6 0x1fec12785970d4a 0x81c3a787b10fee 0x288c2868097065e) (w 0x29bc2ae4097833a 0x14ec35086930f6a 0x11b43d5419d8b2e 0xa5e08082ac840f)) (q (w 0x1d9a21cc2b50e29 0x298a225c0970d16 0x178c079830b0f0a 0x11f634d882d0d4a) (w 0x11f43bf82b10ecd 0x2e1422580970b2e 0x4344ad83008897 0x2a244de8b208bbf))))) (q (q (q (q (w 0x1d92318c5bb0aa2 0x1e160418793056a 0x11f43d8c2b10ef9 0x20c3c285970eca) (w 0xacc3ac47b589ea 0x24041c382b50f9b 0x18c4532809706de 0xe1e04b844b0f6a)) (q (w 0x18342e6895b1175 0xb7c1e945cd8c12 0x18c42cb869b08fa 0xe1c04b844b0f6a) (w 0x112c3da863114ca 0xe1e3f682df812e 0xf4e07982b10f01 0x25c16f82b50ed1))) (q (q (w 0xac44eb87808897 0x1a942f1876907a6 0x25c22587970b2e 0x18c453243d385be) (w 0xb7c3f183d3070e 0x18ca04bc083012e 0x17c04b42df84a2 0xc1416a83ca870f)) (q (w 0x112e585869a87a7 0x11f62d687bd0531 0xd1a319c8c30e81 0xbac399826303f2) (w 0x29ac17f86330b76 0x1a942fd869b0106 0xa6c2dd88270b2e 0x7e61c3846101e6)))) (q (q (q (w 0x3cc0fc89a50c65 0x2a742cb86a50bf6 0x25941c384610b76 0x265c38e41f9870e) (w 0x16ec1c381f902fa 0x112c2cb41f988c2 0x68407881108897 0x18ce03882d30343)) (q (w 0x141bf840510e1 0x284455882d31406 0x2d8c4998b5d08fe 0x151c2c985bb0862) (w 0x29cc35d47b5838a 0x1bc459e88ff01c2 0x253c15647bd838a 0x1a942fd83cb05fe))) (q (q (w 0x15a416987bd0b2e 0x1a942fd8a110b56 0x151c2c985bb0b2e 0x1d322b4c877038a) (w 0x10b41b483571146 0x15a42c1858509d6 0x209c2a381c50f6a 0x1a8c32786a50c76)) (q (w 0x25c2c98a9d0b2e 0x16ec0fc83cd04fe 0x25d22b4c38708c2 0x1cc438886d30c66) (w 0x7e4197856902fa 0xec2cb86a50bf6 0x7e61c384610b76 0x17ec4b28ac30e99)))))) (q (q (q (q (q (w 0x15a61c385970d4a 0x18ce3788a271679 0x14a4275820f06a1 0x16ac2d78b870b32) (w 0x209c2a381c50526 0x2e44388420f8b26 0x36c2b483cd041e 0x16ec0fc80c701a6)) (q (w 0x7e62308387012e 0x161429a8a8f0859 0x265c39985af0426 0xaec107c5bf05d6) (w 0xa6c0fc8461070e 0x31c5d585968427 0x247c4a342138426 0x38459e887f12a6))) (q (q (w 0x25c55986f71186 0x1c438e86a50bf6 0x10b21e6c59704fe 0x2441b5815d158a) (w 0x3ec539865f0d82 0x2bc459e80e10202 0x1c7417a82e310fe 0x124016436b84fe)) (q (w 0x1b0411f80af0156 0x61449582df03b6 0x2acc37b836b12ea 0x129425084a90a2e) (w 0x1e743b98071079a 0xe1c04b820f0e82 0x165c35286130bf6 0x228410981f908c2)))) (q (q (q (w 0xabc5c8873e805b 0x1245c887408093 0x84c0168049818e 0x2a9a016c8a1070e) (w 0x22ec2ea420f849e 0x17ec0d0421392b6 0x1b9c0d0c5970d4a 0x1a84349849900e2)) (q (w 0xdae17b82d30b2e 0x1fca1e6c1a10db1 0x184c03881db049e 0x25d40c285970d4a) (w 0x7e41c3874d06d6 0x12a6016832f1142 0x164c13f81c91019 0x207c073873f0426))) (q (q (w 0x1d5436a803f021a 0x31c2fd87511456 0x31c5c8851781b2 0x7e401684a90f6b) (w 0x1a941c380971142 0x22840fc402d8b2e 0x1614399879483f3 0xe1c01684610852)) (q (w 0x12a406385688953 0x15a61df85ac8953 0x16142c6836b08fa 0xe1c214842f0e9a) (w 0x1ed425481f9005a 0xe1c2cb86a5012e 0xb63d681f90952 0x209a0fcc1c9052d))))) (q (q (q (q (w 0xe1a14bc1f703e6 0x1c721b5c02d0d16 0xa440f1447d856a 0x101423f8ad50953) (w 0x209c2f98af70a8e 0x2a7414b80f70a0e 0x1ce438c45f38b76 0x138a345c00f0306)) (q (w 0x151c2d58b870af6 0xdaa2f9c8270be6 0x39c109436b8896 0xdac158877e8e73) (w 0x20a2016c02d070e 0x18721b5c10d0e72 0xac409687830426 0x3c407382d7048a))) (q (q (w 0x4341e983cb066e 0x165c35285fb0c76 0x3dc39585f287a7 0x2df402f8a9d052e) (w 0x25c2188aa10b76 0xb601684ed08c2 0x11862d684c10531 0x10a421785850b1a)) (q (w 0xb421882eb08aa 0x17ce04183870f26 0x1a942fd8ac31325 0x1fa42f980c7147e) (w 0x20c3a580ed12c6 0x157e197855e81db 0x2cf428e887f1301 0x32407080f10b9a)))) (q (q (q (w 0xcbc2668b910222 0x165c35286130bf6 0x17ce13f80710a02 0x22fc2d684c1085d) (w 0x16142f986e505ee 0x1c042af877d0852 0x10c422a80711566 0x1c9c3d48097005a)) (q (w 0x1a942fd832f070e 0x1d2c28080ed0b2e 0x20c3a582850106 0x1a6c58587b081db) (w 0x2cdc3f484fb0b2e 0x20c0768785070e 0x17da041c097005a 0xbac3a080ed8a02))) (q (q (w 0x1cae016838712d6 0x20c39585bf0575 0x2614561472b8536 0x2b0a39cc7410a02) (w 0x165c49486a50bf6 0x16bc511852d0a5e 0x1ce42df82eb0eea 0x20c1c3872b018e)) (q (w 0x2cf2395c097005a 0x17ec55986f71126 0x1c413f85970d4a 0x21fc3a087730a02) (w 0x25c016896b05d6 0x132239cc3870e56 0xa4432f878586c2 0x2acc37b8b3d0202))))))) (q (q (q (q (q (q (w 0x16942d0887f11aa 0x25c2c9802d096e 0x40432f47a984fe 0x5ac58480988f63) (w 0x4bc55986f715e2 0x1ec459e40998862 0x2a8c37b81791192 0x68c04c86db02e2)) (q (w 0x66c16f81d70d82 0x1ea414c81850332 0x1a6c2fd8613102a 0x1c413f85970d4a) (w 0x1d043b98a230f3a 0xe1c39c85bf0b76 0x1cac04b802d0106 0x12639583870092))) (q (q (w 0x1cac0248b350e31 0x15c45bf4049870e 0x12dc59085030a46 0x5e62af80488133) (w 0x3c403083710aad 0x9e42b5895b02d6 0x71419c886d0de2 0x1d5443b859304fe)) (q (w 0x1d443a186d50e7e 0x165c35285fb0c76 0xbdc16983cc84f3 0x24d437542df870e) (w 0x297424c80710342 0x1a8431d869304f2 0x26451185970d4a 0xb4c0bc8097005a)))) (q (q (q (w 0x1241c3887f05ee 0x66c3c240998106 0x21dc13f863284f3 0x2bac36843718e7e) (w 0x9fc46a81a1002e 0x1c446282df0b26 0x9e41b88a5d0932 0x1a9435085fb0d26)) (q (w 0x16942d08a230b2e 0xbdc43f80990b76 0x1241c384b705a6 0x5e404b802d0106) (w 0x23544d183528133 0x166c1938887144e 0x164c13f81fb0de2 0x12dc39f837110ee))) (q (q (w 0x19da16fc097005a 0x1bac15688c90202 0x9fc2f98af102d6 0x68c3c3870b0b26) (w 0x2acc0ed81d7049e 0xb7c52e88b700e2 0x165c35285fb0c26 0x288c0c281990336)) (q (w 0x5e404c877512ea 0x20c024832f070e 0xe1a04cc097005a 0x1d0c28b41798526) (w 0x2e4451185970d4a 0x26406381790eea 0xb40418049070e 0x2a7c19c4099812e))))) (q (q (q (q (w 0x84c169851d0c0a 0x3c407982990b9a 0x24c408880c70192 0x18ec2fd86131722) (w 0x165c03886d30d4a 0x1c7c3158711117e 0x133404c818102fa 0x25c024832f070e)) (q (w 0x165c12785dc8093 0x2ac02e8b028133 0x9740b580910952 0x3dc0438a730d82) (w 0xd5c17182f710fe 0x207411881e282f3 0x8c607b81fb1212 0x160414182810cbe))) (q (q (w 0x2a940bc86f685bf 0x1a8c2fd88150c9e 0x3cc51f86a50d36 0x22a415884610ee6) (w 0xad457984b70a0a 0x2eac51f417988fa 0x108c2c785930ee6 0x135416f8179018e)) (q (w 0x18c423e879d0ebe 0xad457988a9032e 0x141425b81951746 0xb40418049070e) (w 0xc2c1a14179812e 0x27fa193c2d305bf 0x281c436895b01e2 0x28fc352863b0bf6)))) (q (q (q (w 0xc9c36c87830f0e 0xb4c17182f701ee 0x65425b85051152 0x8c41a740f1825a) (w 0x8c62c082830502 0xac41dd80f108c1 0x20c31881790862 0xe1c0ca8af30462)) (q (w 0x12428281971152 0x3c604b802d096e 0x281a118c0c71661 0xc3c31d85fb06d6) (w 0x13ec51f83d30d4a 0x8c436c87830f0e 0xfc0e082b1025a 0x31c06980d9069e))) (q (q (w 0x2bcc0cb863101e2 0x1241c38505032a 0x5e404b802d0106 0x2a24194868a8107) (w 0x141421881790106 0xb604b802d0092 0x2152024c5d30c45 0xc2c39f4083860a)) (q (w 0x3c65478534812f 0x5e63ff83fd03c9 0x79620b84510889 0x2492118c69d147d) (w 0x238c3e543278a8a 0x10843e543298b2a 0xca408380ff0caa 0x1c22194c7830fb2)))))) (q (q (q (q (q (w 0x1f2c3f78343915a 0x1f641948489090a 0x1fdc59b87fe8653 0x140427a84fb0ea2) (w 0x75c2d987f686d7 0xab41b481a309a6 0x1d440828071089e 0xbfc15885230e0e)) (q (w 0x16d40bc846d08f2 0x19ec41686931332 0x1a9434d86a10c26 0x1fbc20b836b0b2e) (w 0x165428a88030f96 0x1dac3f2827f0fb2 0x2e22194c7830652 0x9bc0fd4371891a))) (q (q (w 0xb1409c8124870f 0x16ac09cc14d017e 0xe8c35c8414829b 0x2c843e343bb873e) (w 0xe7c1d184150776 0x12bc0b583bb8b32 0x7dc09243cd8956 0x111c006838083ef)) (q (w 0x16ac1628139024a 0x12bc48586808273 0x53422f43d38b32 0x16641d181390b22) (w 0xf4c34083cd095e 0x1e3c01687908273 0x11941718136829b 0xb420c84290ec6)))) (q (q (q (w 0x21dc3e141378b32 0x16642d581370dfa 0xf341dd8175029a 0x4de09c84af0956) (w 0x1d8209cc8570ec1 0x278c1ca43bb90be 0x1a8c2fd864f0222 0x3a42ec43cd8d4a)) (q (w 0xeea1e9c39901c6 0x284c3e743bb8b32 0x1d8a211c7c709f6 0x217c1dd802d08a2) (w 0x1f521ddc1370b32 0x13ec3ee84619642 0x12a601687608933 0xb7c3bc44d58ec6))) (q (q (w 0xb4c03587470562 0x5ac36285990b56 0x13f44194517805a 0x1de415887470342) (w 0xb4c2d3851705be 0x16ac01687a10f96 0x21dc37e8a950b32 0x5341dd802d0dc2)) (q (w 0x6862cc84d50e66 0xe7c1d184610829 0x177c3bd42df8b32 0x44411e80610372) (w 0x38411f85390e92 0x57c19c855914d2 0xbfc31d85fb0d26 0x28fc1e586a50d42))))) (q (q (q (q (w 0xb7c42e80910fba 0x16ac16984b107de 0x1f643d285a70a3e 0x6e62cc84990436) (w 0x1d24158830b0ef5 0x1a9431d8339049a 0x5ac36385970796 0x1c9443f82d30372)) (q (w 0x6e62cc84990b56 0x12640dc87290dfd 0x16ac16981a10dc6 0x166426a8733029a) (w 0x2cf418441a18776 0x16ac13f887f0f16 0x1654082844f0ec2 0xc4437e830b0ef2))) (q (q (w 0x108c1e5872305fe 0x4e43c741b990b2 0x68420e84510372 0x4e609b85990746) (w 0x163a0d0c2390655 0x7da0dcc1810306 0x16415641f78026 0x9362cc86b080b3)) (q (w 0xb7e18e89a103f5 0x304227838112f2 0x93400680bf0246 0xe8c0b6817303ee) (w 0x10742cc85950d02 0x16ba0fbc5bf090a 0xe0416f852b05de 0x2fc09180c1089e)))) (q (q (q (w 0xe8c20a824d001a 0x2fe20e8595073e 0x48c06082df0701 0x1eda060c3a3001a) (w 0xc740608125058a 0x16541cf8441155e 0x12c405f8a4d0b32 0x12142df8681026e)) (q (w 0x113c07f86b0817f 0x16543408599017e 0x2fe2df8485083a 0x306048882316a5) (w 0x26c0d285670f15 0x14c1c080c1082a 0xc8c082815f089e 0x16541cf83a30242))) (q (q (w 0x296c05f409b883a 0x12c434085990136 0x16640dc84850b7e 0x26e0fb841d0b2a) (w 0x197205fc8570ec5 0x166405f40c1805a 0x215c254809b0b7e 0x12a204dc5bf0b32)) (q (w 0x10845d240bf855e 0xeaa091c41708a2 0xbc40b98a8f07ba 0x1c8c22887090246) (w 0x48e2df80130e4a 0x1d8c2df84510681 0x49605f82af0f8e 0xd2a0d2c2af0ec1)))))))) (q (q (q (q (q (q (q (w 0x1fc424481e5157e 0x165420b84510842 0x6942df809b0ec6 0x26c1578123024a) (w 0x5fc5cc409b817e 0xe0205fc4b709d6 0x16d2091c3db0022 0xd3c38441259072)) (q (w 0x24ec00880150756 0x4da0d2c40d1496 0x15ec4974137890a 0x11d429e85b883ef) (w 0x41c07f834e849b 0x44400e810c858b 0xbbe2e385ae85bf 0xc760f681f304f9))) (q (q (w 0x2ce21a0c8ad084d 0x3641ec434b8a0e 0x105610e829e8777 0x108e1a883530889) (w 0x19bc34c8b370cb1 0x1aa427a85010cee 0x1ba230c597147e 0x121c09c406f8802)) (q (w 0x187c34285208273 0x126601687c48803 0x139a254c1310e91 0x1bca28bc17f0306) (w 0x267228ec759102e 0x1964315852180e2 0x14d629d86988a57 0x14f60c1817f1221)))) (q (q (q (w 0x6e22abc5231449 0xc2c34641b9882e 0xd9645683648abf 0x60c0bf800f0e69) (w 0xec61da83b08acf 0xed639280c10e75 0x120a2b5c2011369 0x4942cb42cf859e)) (q (w 0x60c0be84c4824b 0x28241b6838e8907 0x168629684c88ae3 0x13222d2c41d0755) (w 0x16ce0c1817d0a46 0x20ea2e6c3db0701 0x7d22eec18302fa 0xee4398871f13b6))) (q (q (w 0x16c455c85590496 0x1a4c15b82fb07fa 0x92e27d85970d42 0x2cb408688790225) (w 0x1c5414c82b1018e 0x60432986571052 0x1c7c0be800f0012 0x14d21dcc2d30e62)) (q (w 0x18841b485390a7a 0x11d41dc84690762 0x1c4439d80c10d0e 0x193c19b824f048a) (w 0x1a8c22d863b0bf6 0x165c17d82b70d4a 0x2400984fb0796 0xff4398871f001e))))) (q (q (q (q (w 0xddc2d289ee8773 0x3c004801309d6 0x1bba234c18302fe 0xc2c188868d1356) (w 0x3c00481810026 0xee229ac2ff02fe 0x12412a424b8496 0xee63d586988093)) (q (w 0x113c28280e10a55 0x164423482ed0a2e 0x2e8c23681f10aa2 0x105c39d818302fa) (w 0x2417d84730d0e 0x1432234c00f0026 0x158c28f84830872 0x15442cb86a10d26))) (q (q (w 0x13c4125871d07fa 0x4c23486990a76 0x16d2125c00f0012 0x92c32d44398626) (w 0x1c8c00780130012 0xeac0fb8b668497 0x122c24481090702 0x11a609b800f0026)) (q (w 0x22e2241c16d0d29 0x672078c5af01e2 0xb4c14c80df08a2 0x1c9c0be81811352) (w 0x13bc06086870496 0x67600780130012 0x22b423484070955 0x114438480f1026e)))) (q (q (q (w 0x7ac14c82b101be 0x5f400481810026 0xf2c158855e88d3 0x1c4423482d309e3) (w 0x674129824f0d5a 0x1c9c2a884cd09de 0x3c06086870496 0x2caa0cec0090026)) (q (w 0x18dc416869d12ae 0x6e429a83350c6a 0x1a1c2c8817f0e46 0x3c00980090182) (w 0x22b41bb84e68373 0x1c2407881370976 0xb4c14c80df08a2 0x67439785910372))) (q (q (w 0x5f40c081eb0aa2 0x92c393818302fe 0x4c00480c10d0e 0xa1414c40df801e) (w 0x1c7423e82db0cb2 0x7c40be818101be 0x37e00780130012 0x3942ea84a30669)) (q (w 0x1a3402080690616 0x18ec2fd82b10226 0x2e444be86a50e22 0x1cc438f84fb08c2) (w 0x196c00780130012 0x5f40c08299018e 0x1c9c06f85bf0cbe 0x4c00780170496)))))) (q (q (q (q (q (w 0x13c438840f18012 0x1a6427789a9049e 0x197c07882d30372 0x92c39380df0b7e) (w 0x1cec0048013001e 0x1c9c1dd872281bf 0x241da80df0496 0x3c354800f0026)) (q (w 0x174206fc0130012 0x13ac34c40f1820a 0xa9429c853b0346 0x384082868d0b6a) (w 0xd4c1a88355089e 0x164434c417f81be 0xbea0cec8210307 0xd4422781b988da))) (q (q (w 0x2aea0f5c0df06a6 0x11b424585b9117a 0x7c40ce844e83e3 0xa8407080eb0df6) (w 0x178c4168675066e 0x1a9434d86a30c76 0xd441d3830b147e 0x37c1a9839d0742)) (q (w 0x1a6429c8ace833b 0xd441aa88630b72 0x8c435741f181be 0x1aac127865903e2) (w 0x2aec228865c83e3 0x108c08286fb08f2 0xd441d3846d089e 0x37c1a9839d0742)))) (q (q (q (w 0x92e0ce868d0b2a 0x113c24581eb1575 0x7c418886fb020a 0xe841a883a70496) (w 0x165406f8353073a 0x19720cec19d0d1a 0x2cec12a41eb8e12 0x14343128a19039e)) (q (w 0x80c26186150c3e 0x2ae42ac88af0a3e 0x19541aa855107fa 0xe841a783a70692) (w 0x19d429d80df073a 0x165c35086930d46 0x7c623a869909de 0xd3c0f881eb1575))) (q (q (w 0xe741d383a1033a 0x1a342c883170626 0xee20f8c0df0b2a 0x165c34d81f10b22) (w 0x7c62c8869909de 0x622125c98708c1 0x23b40eb8249004e 0x92c14e80ef01ca)) (q (w 0x178c1a486550626 0x1c43dc86a50c26 0x62623086a30c9e 0x6744ae82af0d51) (w 0x37c1ce83a70742 0x10aa0c4c1890d1a 0x2e44063865d08a2 0x141432c81891576))))) (q (q (q (q (w 0xe841a9834f09da 0x62606f839d074e 0x139c27082370a9d 0x9240c4865a8493) (w 0x7c42a8835506a2 0x1a320c4c0df0742 0xad44ae424b855e 0xe9c1ce83a1033a)) (q (w 0x81c227425581be 0xa8c2cb80e10d36 0x37c0f8835306a2 0x1a6412a865909e6) (w 0x6744ae824b0312 0x37c1ce83a70742 0xd3c0f541898d52 0x13b436e419d81be))) (q (q (w 0x1a642c884e102fe 0x11e429c853b0df6 0xd542db85b508da 0x67455d818906a2) (w 0x37c1d383a1073a 0x13bc124869882ff 0xd441aa855109da 0x13bc0c180df0742)) (q (w 0x1a6c416817e8307 0x19ba0bfc1830b2e 0x5fc49f80c18182 0x37c1d3839d0742) (w 0x6262448a428307 0x520cec4851485 0x12dc1bb858f08c6 0x44456d811283d7)))) (q (q (q (w 0x131c28189ca83e3 0x66c13c82af12ea 0x81e25b82b106c2 0x92614888c70991) (w 0x92e52a841b0599 0x180c30681b70315 0x3cc07385c90baa 0x44c08880450046)) (q (w 0x13fc03888eb03b6 0x160c2b440e7849e 0x9561bb8326836f 0x5bc05783e10149) (w 0xa8e29284c2853b 0x1e2a152c1e90a9d 0x23540df81fb0596 0x164407f8933050e))) (q (q (w 0x13841f4844485b7 0xfa422343138b22 0x1c44df432787ca 0x1a405885ce8743) (w 0x161c06243a780c2 0x1840228110818b 0x11b403883cc876b 0x16441bb88f28773)) (q (w 0xcb6159832c87c3 0xe141c1864d0799 0x2a9a1c1c6a30cea 0xebc1ac442b8a02) (w 0xebe242845e86b3 0x119222fc48f1159 0xebc24280bb0af6 0x27ac06e841710b6))))))) (q (q (q (q (q (q (w 0x107422884291462 0x127440788c28177 0x27611d809c88d3 0x2d5a23eca310d51) (w 0x1406e44a3881e 0x1e8c1fe8a388977 0x13be3b484f90ede 0x16a447583b503e1)) (q (w 0xff427f875d00e2 0x184c2fd873d049e 0x13c6348864b0d2e 0x13ba27fc7b3088d) (w 0x1d6c39e855109e2 0x165408288e289df 0x143608e862e89e3 0x12e226ac4d50ee1))) (q (q (w 0x10a225cc2631246 0x1aa41a083af0172 0xf8439e8acb032e 0x1d9c2808591096e) (w 0x13b420b84510f76 0x112422e858e8a57 0x105c21480b9017a 0x95205ec4b70b22)) (q (w 0x149451b42558b22 0x9543178525915a 0x2b2c0cb86a9017a 0x13ec25b873d0ede) (w 0x1d9c27687bb0a02 0x14741c688408a6b 0x68c29c84790632 0x245c27086f30eb2)))) (q (q (q (w 0x13b422080fd01fe 0x13ec3b784b70b22 0xab40f6832c8a3b 0x6fc499828705b6) (w 0x1c540a285e10eb2 0x31423242878b22 0x1094456848f023e 0x1bcc52480c5882e)) (q (w 0x65c3548255050e 0x47e25b876f1596 0xd2c2d385bd0eb5 0x20b43b888311092) (w 0x47c1c6849d0ce2 0x1d6428e859109ea 0x65c3548aed05b6 0x140439e84ed1596))) (q (q (w 0x1eec25b84fb0ede 0x11e429a87150ece 0x13d452480c50de6 0x65c354851d04aa) (w 0x140439e84ed1596 0x1eec25b84fb0ede 0x1d9208fc5350ece 0x2c1208fc11f0a56)) (q (w 0xebc0ce84291462 0x164420b83e10682 0x153c0f9828a850f 0x117427587130b1e) (w 0x105c0f78a4306fa 0x105c05e847d0b22 0x7be20b8341096e 0x14141fe84690e79))))) (q (q (q (q (w 0x384222831308da 0x1d940f78a3306ee 0x12dc2c88417050e 0xe0c3dc41ef8ede) (w 0x28fc351864f113e 0x47c20b873d00e2 0x7bc22887650b22 0x293c27342878ede)) (q (w 0x141425b85910876 0xc4e23c82fa8517 0x189c317432d8ede 0x3dc00f8289075a) (w 0x14e42e484e30c7e 0xe542b1806900c2 0x1a8c350864f0d26 0x1dbc1fe811f0eba))) (q (q (w 0x19f40c883690162 0xddc06284c30a3e 0x3f420b8591089e 0x1d94145832d0de6) (w 0x2b2c0cb86a908a2 0xa1c28284b703de 0x31207bc11f0b2e 0x206c37940c581fa)) (q (w 0x11443b28a49018a 0x20b412a8551099a 0xb6c3ac85970d36 0x2bb456581970d52) (w 0x1c5425b80f70a06 0x22b452441ef823e 0x154426681ef017a 0x2b2c0cb86a904aa)))) (q (q (q (w 0x65e25b80f70a06 0x154425b88311489 0x7be0cb80f70a06 0xc54143c21f10a9) (w 0x19d44fe8ae903b6 0x11e4309882d0c9e 0x1bcc352869b0d46 0x114406285970eca)) (q (w 0x61422c80bd00e2 0x130c5128357115a 0x1d740f781fd0a4e 0x95425b811f0ed6) (w 0x65c39e80f70a06 0x15442668a48817b 0x7fc4b98618818b 0x75c3ac84390c8a))) (q (q (w 0x72429c837503b2 0x245c27083c90346 0xdf403883930b52 0xd5c1b086a9007e) (w 0x184c416864f018a 0x165c352869b0d46 0x164426684310ed6 0x1cf405e8503096e)) (q (w 0x2f608f80f7032e 0x2a0a062c79b0ff1 0x7643fc81ff043e 0x165422740f783ae) (w 0xfac04e4197820a 0x76e03085ce813b 0xa261e681ef80d2 0x44a145c435093d)))))) (q (q (q (q (q (w 0x8603280a10042 0x2862d685610b55 0xb6e23c83110b71 0xcb624784910c5d) (w 0x12e21c1c0fd0d51 0x11e424e438d8b7a 0xfae2de89b28793 0x16da12ac50304a9)) (q (w 0x58c0784227844e 0x109603a895e81e3 0x10ee25b85051595 0x295a222c3190eb1) (w 0x10ec39e446986fa 0x10ee3dd87670a02 0xa1a23ec5cf09ad 0x804416831510fa))) (q (q (w 0x1aac2cb83cb0d36 0x19aa143c4790622 0x44405985d90196 0x1cf225cc3990226) (w 0x1d6425c80710566 0x1dac3ae87530632 0x165c35285fb007e 0x5bc2de8b94807f)) (q (w 0x21f436b877105fe 0x1a6c416803f08ce 0x1d6c23c87150b2e 0x1d743b583f1050e) (w 0x126c21d83fd0ede 0x11e450786bd156a 0xfac3b8403f8792 0x35c4e9443b8e2a)))) (q (q (q (w 0xe0e08183828a3b 0x1d9a28fc4790935 0x105c213852b86b6 0x14f6440862e8a6b) (w 0x40c223884506f2 0x147401f86f3065a 0x19d429a885b082e 0x157e08f85970d46)) (q (w 0x195a25dc00d0975 0x244c034856190c2 0x1dac3ae862f078e 0x109c1d284648ad3) (w 0x15ec2ca87590ad2 0x105c38a84470892 0x1a8c33a89450a6a 0x165c35285fb0226))) (q (q (w 0x47c36b897d01c2 0x216c2af84bb018e 0x38c034847c874b 0xe94236832d0de6) (w 0x1b5c4be81130082 0x1a8c2fd86750abe 0x1dac3ae85970d4a 0x14d442d80c7023e)) (q (w 0x1214244862e874b 0x157e2ca875888cb 0x25f407080eb11c6 0x161e063811f0ad3) (w 0x169608f80c712f9 0x1b435e816b11c9 0x169407084470226 0x1bcc2cb86a50bf6))))) (q (q (q (q (w 0x18bc063811f0b0e 0xe943b2846510b6 0x1d9409780bb0a6a 0x15a437940bb874a) (w 0x20822b4c11f1442 0x40c3b786f30632 0xda435e84470822 0x193c1cb838f00da)) (q (w 0x165c34d86a3105a 0x1d641ab856907de 0x16442ca84270ed2 0x2ec36b851d1486) (w 0x14d41d2876508ca 0x105c08f885b018e 0x2bfc57c81588177 0x58c081808d12c2))) (q (q (w 0x244192815e874b 0xb4c253875b05ba 0x47c38a899f0d86 0x105c0cb87590176) (w 0x17ec44c851d02c6 0x47c232c5970d4a 0x1bcc1d2c715074a 0x11dc35e86750792)) (q (w 0xe3c1b4839700ba 0x1a8c32785a90e7a 0x47c22887650b2e 0x27f42b045358176) (w 0x1b5c4a2897d1226 0xda40cb87590a6a 0x1d741cb838f00d2 0x1bcc32784170ed6)))) (q (q (q (w 0x165c35186750792 0x2ec2288765023e 0x2bc169820c8a6b 0x171c209886d14f6) (w 0x1d6c38a876b0ede 0x141c0df81e2841b 0x9d405785cd0ac3 0x1584209420d841a)) (q (w 0x4840a782670152 0x1da41bb862f10d6 0xdc159820d0362 0x267c25d80dd0062) (w 0x1dc40588759032e 0x182c2e786bd10c2 0x1740368069070a 0x1cf402089dd13b6))) (q (q (w 0x25f44898113093a 0x1dac3ae812f1722 0x17ec31d84170e2a 0x1bcc34d867b0d4a) (w 0x165c35186750792 0x2ec2288765023e 0x14d201bc53506ae 0x14340ac40dd83a2)) (q (w 0xe94081808d06f2 0x1af40b180dd0a3a 0xf24379805d00da 0x47c2cb86a30cea) (w 0x1b5c05d84510eca 0x1a942fd8113006e 0xde5c9811f0b2e 0x9b441b807f135d))))))))) (q (q (q (q (q (q (q (q (w 0x57c1f6811b0342 0x1654221843f02b2 0x29a06ec09302c6 0xe0c087807b00ba) (w 0xe1a090c16301c2 0x1ec014814f93ea 0x46408d83790d52 0x3740908159089e)) (q (w 0x17ec20b87150126 0x2ec08f85970d4a 0x4840ac41a182c6 0x1fc09e412182c6) (w 0x234048851d03f6 0x474440859d0242 0x1c540b181a10c5e 0x165c35285fb082e))) (q (q (w 0xff43b783ef023e 0x1d9401b83ff0d7a 0x1582090c0bb08a2 0x24c35483810066) (w 0x9d405780ad011a 0x141c0c78b488067 0x1aa41c080af837e 0x63e38a808d0126)) (q (w 0x20a40fa821f066d 0x4d4099849705ae 0x1d6c0c780a900f2 0x1d640cb803302d2) (w 0x173c43080b1016e 0x10402e806904ea 0x195c329873d01c2 0x25145c8897d0226)))) (q (q (q (w 0x1dac3ae81210dae 0x17fc2fd863b082e 0x19d434d882d0d4a 0xfbc08f85970d46) (w 0xff43b783f107ee 0x1d9401b83ff0d7a 0x1f32019c0bb08a2 0x25f43ad873d01d6)) (q (w 0xcc37982871722 0x1d7401b83f707e2 0x11443b2811f0ed6 0x25b43ac40338176) (w 0xa1c39e875b0566 0xf2455a88c307e2 0x178c3b5875d08f2 0x1a8c33a86a50bf6))) (q (q (w 0x195a01bc0e10b2e 0x3244a2811103b6 0xfdc1f884250dae 0x643b5875d07de) (w 0x127414489dc8083 0x1a8c33a80c91226 0x4f414e862e816f 0x10405b86d700f6)) (q (w 0x1dac3ae827102d2 0x1a942fd80c7082e 0x3842cb86a30cea 0x1bcc1c180750886) (w 0x1d9408f8033006e 0xcda020c0bb08a2 0xb942cb40b78402 0x1af402082b88243))))) (q (q (q (q (w 0x1d64090875b14e6 0x110401b86f3032e 0x1a942fd841701c2 0x47c22887650b2e) (w 0x24c28640418176 0xf2a099c15f02b6 0x3c43ad807f168e 0xbfc4a087590646)) (q (w 0x1b5c2f187150266 0x444030875d0006 0x10453986bd05be 0x165c35285fb018e) (w 0x2b8a09ac033023e 0x51c35483ef0112 0x1bcc23c803f0792 0x1a8c33a8601026a))) (q (q (w 0x2d405886d700ba 0x444030875d0006 0x17ec53986bd05be 0x11443b285970d4a) (w 0x2d601980bb023e 0x1d6c23c83110291 0x2d40b1816f0de6 0x18043ae86d70006)) (q (w 0x1af4088806105be 0x165c35285fb14e6 0x47c22887650066 0x277426b40b58176) (w 0x32448985cf026b 0xb7c0888061016a 0x1a942fd876b0eba 0xcc2cb86a30cea)))) (q (q (q (w 0x2ec08f84510eca 0x11c0e88392816b 0x1d744ee813d8b9e 0x2ba405980c70ed6) (w 0x193c33a80b50216 0x1d9401985970d46 0x51e05d811f08a2 0x1dac3ae813d09ad)) (q (w 0x2ec2288765023e 0x2cc06380cb028e 0x193c33a80b50216 0x47c01985970d46) (w 0xe5402381f0827b 0x195a0a3c3ff08ee 0x4cc1f882ff10fa 0x1bcc1ca85eb02c6))) (q (q (w 0x40748047019a 0x2cc085876b0eba 0x37429e40018dae 0x16543ac80eb0de6) (w 0xda43b7844f0af6 0xe5c1c987b907de 0x51c35e800103e2 0x42c574813d0dae)) (q (w 0x193c33a8041016a 0x1a6c35185fb105a 0x1d7401985970d4a 0x1d9408f84170e2a) (w 0x267a000c0bb08a2 0xce00080c70a56 0x7bc020c11f171d 0x1d943b5875d13ba)))))) (q (q (q (q (q (w 0x41d680bb08a2 0x33608f8434816b 0x38c33a81ef0269 0x1bcc2cb897d0d46) (w 0xeb408f876b0eba 0x11443b280410002 0x135a06ec0330176 0x1d7405a81ef019a)) (q (w 0x11443b280410ed6 0x4d205ac0330176 0xeb43b5875d019a 0x2ec22887650002) (w 0x47c0d8876881c7 0x22c114413386d2 0x1a0c2f3882905fe 0x11d44ed861b10da))) (q (q (w 0x1dbc2e382fb0ee2 0x6fc0da86a9015e 0x1d6c09984cd06fa 0x25142ca81970566) (w 0x18ec33d86750eb2 0x1a8c34e80e101ca 0x165c4be86a50d36 0x2d405880e30c16)) (q (w 0x10403080dd028a 0x1d740978b910e7a 0x47c20b87150ed6 0xeb405d84510eca) (w 0x22e019809f0002 0xfa057c0bd0ecd 0x1d9408f86f3086a 0x13ba01fc0bb08a2)))) (q (q (q (w 0x46c3b7882304ce 0x1c840528159081e 0x14c027803f02c6 0x1c5422080af0702) (w 0xe6c05d84510eca 0x404586d70102 0x1da4410876e807f 0x103c0a780aa80a7)) (q (w 0x57c08d82ff00a6 0x1c54081808d02b2 0x20b423281630102 0xcc08f85970d36) (w 0xfc000808b0dae 0x113c075855e8003 0x105c379803712fa 0x2ec2288765023e))) (q (q (w 0x2019c03f0066 0x11da000c033015e 0x165c351864f03a2 0x1af40368041018e) (w 0x11443b2811f0002 0xc8421d40018176 0x1b5c5b98a5a8067 0x12e407b89450346)) (q (w 0x2e4446180e90166 0x16f4159873d00e2 0xc5435286130bf6 0x1dac143875b0066) (w 0xfc417d876f0eba 0x20b41e4851f156a 0x11143b885970d36 0x11b421e80cd0ea6))))) (q (q (q (q (w 0x11443b2811f0002 0x78425140378176 0x1dc447785bd0572 0xfe0b482770876) (w 0x21f42dc82250ad5 0xc2c25385e5066e 0x1d743ac803f0eb6 0x1a9431d846d0ed6)) (q (w 0xeb42cb869b105a 0x194c1a6403f8ede 0x21f435583cb0cd6 0x1062cb869b105a) (w 0x14e32988290cd5 0x22b426581dd0985 0x1dc429487670a12 0x14c19c85ed0e7a))) (q (q (w 0x123c352863b0ca6 0xff401f876f0922 0x266c50786bd07de 0xbfc2cb869b105a) (w 0xeb41f88041061e 0x33401b86f3065a 0x47c000846d087a 0x1dac05d84510eca)) (q (w 0xf12020c75b0eba 0x20429489f50cc6 0x251436b877102c6 0x8dc5b940538e2a) (w 0x14a44d985750b4e 0x9dc01987710b7a 0x1c5401f80530082 0x10f40668a0f0d7a)))) (q (q (q (w 0x1bcc196811f08da 0xfc41f78001006e 0x11443b283fd0ede 0x11443b2849b0176) (w 0x4066846d0176 0x423680cd093a 0x605d84510eca 0x2ea2019c361133d)) (q (w 0x8e42a740378592 0x12dc28288a8807f 0xd41e083628083 0x14e0d18b28806b) (w 0x1f61ae807d0789 0x2c9a045c2ab0bb5 0xab2057c4b70332 0x71447c80b58472))) (q (q (w 0x1cb436f40bb8b26 0x2f620f800d096e 0x12dc0618291164d 0x107c20d8585000e) (w 0xa9c05e84e28187 0x2f625b85930186 0xf94061c0ff06fd 0x3436f84e3055a)) (q (w 0x9fc05e858f0596 0x1c5a066c593096e 0x33404580d3052a 0x12dc2c980bd059a) (w 0xa6406980ae8117 0x7ec0cc84c5042e 0x1c13f84b7038a 0xfa057c08b0026))))))) (q (q (q (q (q (q (w 0x7ec14a84c50a4e 0x9fc05c80bb055a 0x1b7c1f2808b0026 0x164c25b80af09c6) (w 0x131410b8298817b 0x30c05d40cd8332 0xf9405e80cd03f6 0x22c05786df09c6)) (q (w 0x12dc2c9800d0026 0x2d8c050408b84fe 0xdec05d854f10fe 0x72436f84e300ae) (w 0x12dc0bd827f0b26 0x1cda050c08b0cba 0x1cec0be80df0aae 0x152c1bf86de815f))) (q (q (w 0xa6443f81c511f2 0x284002819b0e2e 0x2bc3e8827f096e 0x66438b80cc8143) (w 0x4205ec27f096e 0x163c20c88ad0546 0xdfc02b82ad0596 0x287c0fd827f09be)) (q (w 0x2842b384b71266 0x19ba061c5450b26 0xd3a066c1c90336 0x33206ec4c71182) (w 0x139c0e480dd0a46 0x159c25b808b0186 0xf3c26185930142 0x30c27381c901ba)))) (q (q (q (w 0x2842b3808b096e 0x66c06e40c38b26 0x138c27081c906a2 0x2842b3808b096e) (w 0x60c33b40cd8b26 0x3de06e819b01c7 0x1b7c02b80bb05d9 0x9fc25b80f70392)) (q (w 0x164c05085670116 0x28606680c3019a 0x1c4280871b08c1 0x19641a889170346) (w 0x3dc0c281950336 0x12dc050808b01ba 0x14045298b968177 0xac432c40c380e2))) (q (q (w 0x131c1b483570186 0x2ec004817d0a2e 0x2ee2c984b70116 0x3362c9837d0fcd) (w 0x2c17185450a6d 0xf3c1af8299098a 0x37625b834f0072 0x374263819b0cb9)) (q (w 0x71405e81fb0c4e 0x164c27384e10a2e 0x33405d808b04fe 0x14da06ec4b70142) (w 0x163c0e28b190b46 0x2c313841d03f6 0x131438b835f0532 0x2f41a8819b098e))))) (q (q (q (q (w 0x2ec045827f0b26 0x3741bb84b7019a 0x1774536408b8142 0x2ec045800902fa) (w 0x22e25b80a1019a 0x222a050c0df0e6d 0xd7c2d040bb883a 0x140c3e740bd8016)) (q (w 0x66c05e40cd8116 0x3764538110817b 0x8140c589bb06b1 0xccc21582c3004e) (w 0x1a8c31d86130c9e 0x93c06185970d4a 0xabc3c5878f05fe 0x1f4208fc27f01fe))) (q (q (w 0x18fc30b8459017a 0xb0c1ac83f907e6 0x30c2cb86a30c9e 0xd4400c87a1096e) (w 0xca40668747023e 0xa6c218837d06ee 0x140c050850509da 0x33604584dd06d2)) (q (w 0xd6432185d7086d 0x193c21582c3004e 0x1a6c3518613102a 0x93c06185970d4a) (w 0x47c157878e823f 0x1d1c3e187a106d2 0x334045850509da 0x4742438aaa819b)))) (q (q (q (w 0x4f606187488267 0x22c28180cd0f9d 0x3340168806819b 0x140c3ee808b0a06) (w 0xb43ab41458116 0x51c52e811e828f 0x22c1b4850509da 0x21b208fc145019a)) (q (w 0x1904303818b040a 0xb0c01383590c86 0x18ec309864f154e 0x93c2cb86a50d46) (w 0x47c3a487d9027a 0x22c1b4850509da 0x5343cf411f828a 0x47e157811f027b))) (q (q (w 0x7ac0a2c35b0859 0xcc1a880ff14aa 0x47c1be841713da 0x28413f8593019a) (w 0x512066c08b0a06 0xabc177411f882e 0x167c09482f90a5e 0x541f48491017e)) (q (w 0x113c2318451023e 0x3fc52a824b11ee 0x163c066808b0a06 0x164c25b827f082e) (w 0x4a60bf8676823f 0x13ac3c583e9007d 0x164c08381c9089e 0x51e06d8032828b)))))) (q (q (q (q (q (w 0x51c09480d3023d 0x9fc25b8417028a 0x47e066808b0a06 0x4a60cc82f50531) (w 0x7ec05f81c50169 0x140c050827f0b26 0x167a05ac0cd0116 0x92c23180b50252)) (q (w 0x2354069827f14aa 0x3720a2c4b70b26 0x1a942cb40dd8bf6 0xfbc2d440dd81ba) (w 0xd5c22a81710962 0x170c22e842d09ca 0x34c20d82fd0b3e 0x51e351864f058e))) (q (q (w 0x5262cc8ba30029 0x53e3a488e90c65 0x7ec003827f028e 0x1a6c41680a1058e) (w 0x1e4455186f6828f 0x165c34d8815028e 0x2840fd854b0292 0x37406682ab09d6)) (q (w 0x51407080fb055e 0x13b42818505023e 0x164c46a82c70116 0x2a20a3c291096e) (w 0x7a4105821513f6 0x2740038077028e 0x12dc2c982ab09d6 0x3ec06e800d019a)))) (q (q (q (w 0x140c282814501c2 0x10b2003c08b09da 0x1c006c299097e 0x34c045841b04fe) (w 0x167c1d1854e800f 0x9e41a781c909d6 0xa6417982170492 0x164c0f481ed0332)) (q (w 0x140c050827f096e 0x27600380cd0116 0xfbc1cb8071029d 0x5c4258882d0c9e) (w 0xbf434d86a301ba 0x12fc22a82990b2e 0x10b4214820706ae 0x167c070839f08ba))) (q (q (w 0x141427680b503f6 0x9fc2c7811f0142 0x170c3cf8593096e 0x3207dc08b0a06) (w 0x163c04580fb058e 0x2742c984b704fe 0x164c25b827f0b1e 0x152c456842c801b)) (q (w 0x166c09480bf03f6 0x140c050800d0b32 0x9fc2c780cd0116 0x2dda006c593096e) (w 0x255406e409d82a2 0x10bc22a809d1416 0x170c4e58669077a 0xb9a04ec0e105fa))))) (q (q (q (q (w 0x132404e80bd1746 0x106445680a10522 0x37643b87de813b 0x205406e8aa30f21) (w 0x1c2a06ec5970d36 0x37437886f7041e 0x16b42cb86a50c26 0x66c25e83530202)) (q (w 0x152c04e8299030a 0x164c05f80b503f6 0x1414276827f096e 0x33404585030142) (w 0x342c28007023e 0x1bfc016870c813b 0x18744ad89c4817f 0x1d443a486d501ea))) (q (q (w 0x1d5207ac339049e 0x3d407dc7dd118a 0xf2c19c830d03fe 0x205435285fb0c76) (w 0xb8445085970d36 0xafc0c2829905a6 0x406127842a81eb 0x3ec08088770e91)) (q (w 0x165c35285fb0c26 0x1414276827f01ea 0x27408f808b0a06 0x3d608f80bf027a) (w 0x228440380e70ead 0x1a9430985fb099a 0x7e207dc02d0b2e 0x1db43ee41018b26)))) (q (q (q (w 0x68c3cf80fb0e92 0xe6c05e8593055a 0xf0c01e805d0832 0x184c08f85050336) (w 0xd4c13c85970d4a 0x34003827f0202 0xd6c25b85030142 0x153a006c08b09da)) (q (w 0xe6c281803d83e6 0x33425b859309d6 0xa9404e40fb8116 0xe6c045850301f6) (w 0x12dc2c984eb055e 0x66429840fb819a 0x3415580fa827b 0x28415780f515e2))) (q (q (w 0xd6c09e808b0a06 0x3844be400d896e 0x724275803d016a 0x3406380db073a) (w 0x140c05084ed0b26 0xe6c00380cd0116 0x3625b835b027a 0x14e427682ff0249)) (q (w 0x12dc2c981c909d6 0x2fa01ec08b019a 0x13b429c81250622 0x47c06684b709d6) (w 0x72401e81010116 0x1bda05fc27f0b26 0x13b405f814d01ba 0xabc080808b023e)))))))) (q (q (q (q (w 0x27201ec27f007a 0xabc14c852f05c6 0x36c0cd8279040e 0x12dc006803d01c6) (w 0x1c045850304fe 0x13ac01f82ac800f 0xf600387d0801b 0x27606780d501c5)) (q (w 0x1324297884d03f5 0x27401c82a9024e 0x13ac2a5887f0532 0x38c0cd80bd0556) (w 0x164c05d8107020a 0x140c050827f096e 0xe601e80cd0116 0x1e843e780e70f85))) (q (q (w 0x1a9430985fb017f 0x3760a687470b2e 0x140c27684cd0072 0xabc003808b0a0a) (w 0x3fc06e4039807a 0x140c27684cd0072 0xabc003808b0a0a 0x133405f4039807a)) (q (w 0x165c35286130bf6 0x4f205fc747029a 0x2d400a82f5151e 0x115c2cd84a10912) (w 0x107c47b858f089e 0xabc01c80bf0176 0x140c28280cd000e 0x9fc01e808b09da)))) (w 0x6ec593096e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14430150836),(1,2435096330065307287556),(3,1040457422299652277),(5,119860593524869),(6,40878629220687649552298099707510833302),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1950091625946628101),(15,12102523335812707876934),(16,10331401704357599756293),(20,7674638256168252850309),(22,16980287575),(25,1031442526463230085),(26,14228693133),(27,860284847150874779),(28,1040457420286369943),(29,1153060607123431581),(30,1135034115059802293),(31,131957436039359),(32,1139537714687090857),(36,262462633281657466569179332624),(37,999917878961578119),(41,9076843046387409870887),(44,74356280566225577106915463),(47,139103724535895),(49,10920940892388331929607),(55,61151141169389175156961632587841085457),(62,8707822583874506072197),(65,2150158270771006118245676999884844),(66,188022998622263),(67,108313439338637),(69,1044962122512392373),(75,819747495520755752),(76,508963936860037161),(77,139103321989303),(78,1080963426908545158),(80,1966243),(87,15504023715),(90,69823915529300741966889110),(91,1441187619047710765),(93,9335160511064878801074),(94,76473007717344430653874309),(95,626470203950938945784628183144),(96,80273342496855),(97,4698177577),(98,7748613360534066809707533370040325),(102,1040457421360128181),(110,1040457420286369939),(111,1335409),(113,131951194325124),(118,5838921769),(120,549710363957796167558068674705),(123,4868352778273971378819967776604294),(124,210014103412795),(144,57178967171094),(145,1035947775090065607),(148,9335083925129450070164),(150,1491011),(152,1026920227353051177),(153,68010157743385838343037070),(154,119696643127111071736283165),(155,9445872500154771898583),(156,1153060607929049247),(157,1477242805553758249),(165,153935319212039),(166,139102583783488),(169,188022327394359),(188,1657456611449176161),(193,80273342496881),(196,74357239914028594649227399),(197,160531650748420),(198,262474118076930293647676858374),(201,633901773933556344464017268898),(203,8191322758108935544991),(206,74357239927539943622721671),(207,1049447026616762533),(210,8302016736099592421521),(212,163424709428498567262059511812),(215,13208337187765825708079),(217,10847144907794660253702),(219,1139535514053419196),(220,14966202465),(229,1477237858758156356),(230,1035923583082487942),(233,77380587521266241387331744),(239,9445746397715199418513),(242,9076811516241478590662),(243,3910984495092619116572),(247,218257487446025),(250,1819512527936544812),(251,1130522268155822230),(253,102266259734690),(260,111225344864159680141066285),(265,14943123743886230568966),(271,210013029539887),(275,14094960851357212065870),(280,3448945),(281,9445602263833211363488),(288,175926222905385),(291,1441187617906696221),(294,1720437186572705854),(298,1085494519158989007),(300,277330607695589446404865884176),(301,99139776467212285183049736),(304,633901771793504325789705044113),(306,8892168410377017901201),(313,100066162040855),(316,8707894651364685815941),(322,1220649),(325,57181114957904),(327,2251609936497483573855380341899308),(331,1153060609002528949),(347,7584096348),(353,1477237857751449641),(354,7932987261437885997188),(358,1108009767241474203),(359,2150173131189928875084353894891550),(364,67103315944335515105501319),(365,1720435537305149471),(366,869298643609600157),(372,106115557138460),(375,9335133494965008072892),(381,7584096350),(384,1000352269977598010409148071965),(385,126456722956352),(387,53171412006152339592386521244270780445),(388,126457663250599),(393,7584096287),(394,210013029621791),(398,1080966726785761424),(403,1076479072627450006),(404,7181353014),(416,8449590689239293116622),(417,8449622215536330580174),(420,80273342496835),(421,626473529050466815860102471842),(423,887298196832829572),(425,950348591616016516),(426,124804368744580),(428,178126320082948),(433,116561924366468),(434,8043739796121383903364),(435,125358554259588),(437,1139536611953696873),(440,8302007724499002450065),(442,12027736550504854511622),(448,126457663250566),(454,9335137994714264248482),(460,15053020595190753755202),(464,10920940922625841242148),(467,218262923657225),(468,2271793298505211346592742542278665),(469,119860593524899),(471,9076811514592278274198),(472,1477237858623922246),(474,18790801415),(476,933481146492128791766019735593),(477,1013428127954018461),(484,193520556703775),(485,57178967228476),(486,933481146750405785070810562568),(487,108312969494662),(489,262470492037476332791379714052),(490,58337718276893112024162344),(491,13209454081026391023695),(492,123709488275604),(494,1153045214162182304),(495,207263780814903),(496,8523409190731657134287),(501,1139543209829318818),(506,123314603042287727034376258),(512,4021867631414518071340),(522,1396149973036703791),(528,123709488275589),(529,609133602681357510002217107588),(533,162730942472228),(537,139104060334268),(540,210014103363639),(547,999917878962077846),(549,57180443648055),(550,77380587593311188155621533),(559,69219231389185426411004063),(564,8523368657784918950023),(565,32039965719552235623956508),(567,131953610006582),(571,1477237858892283921),(573,188022595969046),(574,7139670653093635900641845482405892),(575,1071984270166769830),(576,76470978287233507569860753),(577,77379554463065167451660447),(585,207262103035942),(588,139103254085719),(595,57178967212087),(596,8412679167448890220630),(601,77380144799408473029337248),(618,1753268),(619,119696643127111072944242717),(626,118761551470739),(628,1463717712080592900),(632,8302034750498370150559),(639,812155769124159868486388817961),(648,13577312605488242360365),(652,13577312602189103489072),(653,139100905013276),(656,6979657750),(658,72846304058987637320040653),(673,9482765956958927716392),(678,131957436235950),(679,131957436039342),(683,1139543212379906212),(689,1657386792662171728),(694,62129319952471),(695,626470506182461410584500281506),(696,13209345994635333984324),(724,1477237857751433257),(729,1139543212245418147),(738,140754468626620),(741,170427993604127),(742,126457864577158),(744,4503148070054836992469201363058833),(745,1751958533056086060),(746,1823994134176776196),(748,1842008532686258180),(753,3547447),(754,227053513662502),(756,3547409),(759,212945636025492529259076435972),(760,479170744036687511012086748975743252226077),(762,3449113),(763,57180443566121),(764,3514649),(765,3547417),(766,3350811),(775,3350823),(776,2433128),(777,3547433),(779,14352044320389790793794),(780,1783483730447679532),(781,14499618272979467206722),(782,1819512527466643500),(787,9076816018191838306482),(788,20871757886),(792,9335137994716412027049),(797,3547457),(798,3187055),(800,3318085),(803,3318087),(807,3514697),(809,14942340130748496445506),(810,80273342496875),(811,14610298737421724516418),(812,756685010740740136),(813,125354124558468),(814,116558031536260),(815,864771401797632064),(816,227055460081686),(818,3383607),(819,3514711),(820,138554573168781),(822,1441187618913329169),(823,138548264091780),(825,227056064143447),(826,3514721),(829,3383655),(831,8523364128893101547655),(835,963850593599782998),(838,819735405523927094),(841,3481969),(844,1035908187637710950),(847,9445746396066469306528),(851,1008886589873487968),(853,51681409089584),(859,869283249304879120),(865,4401810305995681375456423547379846),(870,1080943079768596521),(900,123709488275652),(903,170981440626743),(907,8560320698774942154901),(912,62870046294216368882516103),(916,57178967212063),(921,1139548159779283125),(930,277332120402588641210264829996),(937,6980091966),(954,1139543212245655740),(955,89471284018418509091504132),(965,7932955736241568268438),(966,227072774250575),(979,9445818456959444779215),(981,227056735281246),(983,5132046386042113360223675480277151),(988,12101573076292473487368),(992,2150190453584585897409895756611588),(1005,262474118076966323544475885574),(1024,227055460081719),(1026,10920940892388331790341),(1028,10921224649951181709317),(1029,12101532543345400250409),(1032,210013029589023),(1033,122113314174702019078856733),(1034,3383639),(1036,154485544902678),(1038,1071984270166614182),(1040,210014305050686),(1041,869296994543485073),(1043,9445872508948314439842),(1044,14905446628856040898589),(1045,138003206545556),(1046,3383679),(1047,5838921759),(1049,15906537584),(1050,1134995623226376222),(1051,869299742987010207),(1055,9445872508400705601564),(1057,210013029621815),(1059,13577312605488175251504),(1061,131957302001805),(1063,126457663250575),(1064,175926222970928),(1065,1153060609002873020),(1067,1153060609606557877),(1071,1153060609606459549),(1072,1787965339640979460),(1074,1153060609002676412),(1075,13208364209916567019561),(1076,2629736),(1077,1139532766213980314),(1078,14906410425567597305916),(1079,175926223011895),(1081,170428664832038),(1084,1787965339640979465),(1085,175926222913567),(1086,210013231210558),(1087,1139514621721690274),(1089,1139514621251829917),(1090,591805161882311353947127013526),(1094,9335083949869669654692),(1095,77380587593330982787858601),(1096,1441214007527940127),(1098,153934379532305),(1101,8892402629997260054577),(1102,25637150830),(1103,1477242806694625321),(1106,1585329197751574557),(1107,11275468809),(1110,1031444175731146949),(1112,6653185011820738078370788583153672),(1114,59847953106111429574983815),(1116,9445872495206566756540),(1120,8560320698775009263749),(1121,18790817814),(1124,7859159740101816459411),(1125,62870636653085369849487502),(1126,72845455256526777146785932),(1127,67102504256071074493677710),(1129,564565040150818899974614655124),(1131,959367336615452819),(1133,8855139752659871146012),(1135,8080520668986331078804),(1136,8191075032088595030158),(1137,9076811516241478590614),(1139,1013428127954141332),(1141,1333122667527872550),(1144,210014305050718),(1146,9076811514592278274246),(1149,1612350795985772614),(1150,13577312604388730921008),(1152,57180443689015),(1153,12101951383609444933640),(1156,9076843046387410083975),(1159,1477242807164370961),(1161,193520556679197),(1162,1067447680156934276),(1163,8892371100950437871782),(1166,8302016734450324963473),(1168,1135039057156775977),(1169,1139516821281816738),(1171,8855301925678172479529),(1174,7822234725107067043972),(1176,153934379589637),(1178,1441214007528095785),(1179,175926223003677),(1180,1139531116677685405),(1181,119860996194508),(1182,968373436358566035),(1183,981902380337037398),(1184,170428463505427),(1185,3088681),(1186,193520556793885),(1188,118761551708181),(1189,153935319130120),(1192,9298118379386046660742),(1193,7084351460706658451520),(1196,972894631594729629),(1197,1823994134915096582),(1201,1157564208629153856),(1203,2435096331165020241924),(1204,117112082825237),(1207,20804198431),(1208,68916630976868551216070813),(1209,25635987503),(1210,7084396500551491420308),(1213,170428262178854),(1214,6979502100),(1215,3088713),(1217,1612345848115683335),(1218,2302056),(1219,25300221960),(1220,1333122667058085924),(1221,123157584019520),(1223,2150165702038093121384051967574020),(1225,123151745286198),(1226,9445872479811256221844),(1231,118211795779732),(1235,968391031027835037),(1236,57178967212080),(1237,74356870862035935812698271),(1238,210013231112254),(1240,210560839303228),(1243,9335115446478148223133),(1244,131957436039345),(1248,34088551628808),(1251,154485074944022),(1252,170980568129567),(1254,138549069095007),(1255,138003005079700),(1256,1477288986652753928),(1260,549711270910478344857154977934),(1261,14942340134597927993410),(1262,14610298741271156064322),(1264,9076798001593969721415),(1266,70126220933327874010955926),(1267,959366236432547868),(1268,64987621932496274090868764),(1270,7859209291242790887558),(1272,609136625549358428175966994566),(1273,7564011834922329342097),(1274,72845455265533977341075596),(1276,963857187447693335),(1278,12987985065750416711748),(1279,18790662151),(1280,170428664832031),(1281,130307430326404),(1282,812187197062890234389511913540),(1287,193520556818449),(1288,1139548160853377249),(1289,1153060609606951141),(1293,15436415081),(1294,626473226191597407327640371359),(1295,8892375604550803300525),(1297,16107503721),(1300,9224480049372071608498),(1302,1130528865292820684),(1303,252559716987521837668862312452),(1304,118761551708293),(1305,9076770979996205965462),(1306,53332152950839),(1307,1085497268072390852),(1308,111225344864159681416273961),(1311,3080305),(1312,210014103412791),(1313,9076798002144061571207),(1315,7674566190327676338225),(1320,74357461301979076927676551),(1324,981889732597473426),(1326,548905),(1327,213310356627460),(1328,62126769537065),(1330,16108011625),(1331,9335137996365948010660),(1336,1139543212782297220),(1337,18790662161),(1340,238048629940246),(1342,74357129229057803783684231),(1343,175926223011871),(1344,153934379515921),(1347,74357498236005668643004591),(1348,1139536611148849264),(1350,10920940922624901677063),(1351,1153060606586691772),(1352,1477295583722520584),(1355,1396149423549374502),(1357,1261055728110698504),(1365,68010268423848631332905102),(1366,1333157305902301225),(1370,193520556818509),(1371,125358352932996),(1376,524943402074197386377844367494),(1380,74357498236005668642668679),(1382,13503521126143398363185),(1386,117661570228361),(1387,1396172513494884393),(1388,227056735281214),(1390,10920936392637465042952),(1391,1135030815786934417),(1395,8302003224201131196575),(1396,12987985065750416695304),(1399,981897982156013608),(1400,860288145685758111),(1402,53199193144132843315757192),(1408,9445872513896116764834),(1411,1008912431550562358),(1413,227054990139447),(1414,210014304714799),(1417,9335137992517187395744),(1418,141303419248704),(1419,633898145016045481903791554720),(1420,74357830281905344559308966),(1421,9335137992516180377759),(1422,9445800442560935207072),(1425,9335137994716478775460),(1439,9445818456959042035872),(1442,1657386792527913008),(1445,12101532540045724098568),(1447,12101532540045590077457),(1453,9335137994716478873769),(1456,139104060399804),(1458,549700692145365843807275499662),(1462,111225344837133135849709616),(1464,18790645777),(1465,1130507972356915350),(1466,508963386433019926),(1467,9445746397715199418525),(1470,15302197353),(1473,274853518764904977228000968708),(1474,15436906601),(1475,140754468757692),(1479,6979485704),(1480,335892),(1483,3080233),(1486,7859159740101682143365),(1487,67103020796430335752716433),(1488,68009715161141307633746065),(1495,227055661408311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689014 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f407181c90019 0xabc01c80bf0176 0x140c28280cd000e 0x9fc01e808b09da) (w 0x3606e8593096e 0xab205ec1991119 0x9fc29c84db113a 0x165c34d882d0b26)) (q (w 0x39e04584ed0072 0x1c40ec86cd124d 0x24c20380a881eb 0x3d45b886ba81f7) (w 0xac168812701f6 0x9ec063809d0062 0x14bc14c82a7016a 0x21fc07185ad0336))) (q (q (w 0x13ac0d181c50392 0x1a942fd861301ce 0x122422785850b2e 0xe405f80bb0142) (w 0x14140668007055e 0xf404584ed0a06 0x3742c984b704fe 0x714580402b801a)) (q (w 0x115c0fb832709d6 0x284006802b0b8e 0x1c1578039017e 0x13b42818505019a) (w 0x164c25b803d0116 0xab413f82bc800f 0x1c8c2b787c6801b 0x2762015c05f005a)))) (q (q (q (w 0xc618e827d045e 0x2a2201cc11b02b9 0x16cc050403d81be 0x2d624584f08117) (w 0x67205dc16b1741 0x16544d540bf883a 0xf601e8192819b 0x69206ec5bd0899)) (q (w 0x144c20040df880e 0x3d62bd834a81cf 0x1d1207dc4f91015 0x58c2e841018a2a) (w 0x49627c83a0823f 0x1052093c1631581 0x364469413d862e 0x1be0e7806e828b))) (q (q (w 0x1e020a3c4f50ff9 0x121c5bb414989ea 0x54627a86e8829f 0x38a0adc4fb100d) (w 0x14043ab417b8016 0x5fe17b814282fb 0x20dc16e807f0281 0x16ec2d7418f864a)) (q (w 0xc2c4d88a408327 0x68624584ae833b 0x1e020d2c02d0f91 0x8e42a641b18b2a) (w 0x40c1bc815f07da 0x27403d817e836b 0x5c60b8893d01c6 0x6fe3ab802d0e8d))))) (q (q (q (q (w 0x7461ca83590725 0x4320edc25310a1 0x13cc47e41dd9292 0x7ae1b088e683c3) (w 0x20420f8c17d0b2d 0x25f20fbc70d139a 0x204c2ea895b01ca 0x1a942fd89310c76)) (q (w 0x9342f841f98b2e 0x188c5c7806504ae 0x20a42e985d512b6 0x19d4428887d027a) (w 0x39431d85e3105a 0x1a8c16a82d701de 0x129c09086a50d36 0x3bc0fc830b0b2e))) (q (q (w 0x19614d812d0242 0x2b341fa83b10515 0x186c323868f06ea 0x6cc304860d0c1e) (w 0x79c54b80f9135a 0x205404286a30c9e 0x80434d882d10fa 0xa6c096812101de)) (q (w 0x178c31d8851027a 0x129c2cb86a50616 0x9bc132408580ca 0x48628082c281cb) (w 0x12720fcc07f1199 0x62c546420787e2 0x1d8400084d48317 0x87411084d88003)))) (q (q (q (w 0x8362de8b168417 0x122107c2191229 0x1262ac855d0406 0xa3a101c3e7109d) (w 0xc5455a849d0402 0x29fc16d821f10fa 0x1a8c31d882d0cea 0xc4435586a50d36)) (q (w 0xf8c275850a842b 0x8e42028b130aee 0x98c119820d127e 0xa5c294857b0b32) (w 0x1ccc4298b87104e 0xad417587250b5e 0x86615a8000842f 0x254210ec2eb0001))) (q (q (w 0xabc3c4422581a6 0x8be30881248453 0x62605f81890021 0x193c33a8ae90269) (w 0x2252119c5970d46 0x1b3c0758237938e 0x8e60b2816f0e1a 0x245a124c9851129)) (q (w 0x19441be86131012 0x19bc1178b4f0ffa 0x259c00c8023004a 0x1f7c386893d1722) (w 0x1efc07980ef01d6 0x8e12487eb0dda 0x17a40a180790145 0x248420185970d4a)))))) (q (q (q (q (q (w 0x1ac3fa8023100e 0x8e406c82e90d9e 0x1ee2011c6ed0fd6 0x4445c78967004a) (w 0x1a942fd88070f7e 0x1c42cb86a30c9e 0x165c35285fb0296 0x1d5a03cc75702fa)) (q (w 0x10c445840a380e2 0x28c351864f100e 0x3643f5817d0b2e 0xd5c4d342498dda) (w 0x28c12487df0f72 0x1a8c32788070dda 0x28e3f5817d0b2e 0x14402685650159))) (q (q (w 0x164448b89f109c2 0x2e42124c503096e 0x9241b48393004a 0x92e3ab806702fa) (w 0x61c10fc21f04b1 0x92c3fe822f15ba 0x27c14d880300ce 0x1a8c32786a50c26)) (q (w 0x20043ef882d1086 0x15440be85970d36 0x7fc10f40678eae 0x210c401822f15ba) (w 0x18f4113418780e2 0x744090863f07e2 0x61c3fe824906d2 0x20043ef806700e2)))) (q (q (q (w 0x184c2a8809f0536 0x193c34d882d0d4a 0x1d5c0be85970d46 0x19bc0cd88c080cf) (w 0x12dc281824906fa 0x87e4bd8258830f 0x8bc56e81ff035e 0x1c40c387fd0356)) (q (w 0x11cc4e687df127a 0x184c33d87f500ce 0x165c352869b0bc6 0x28c2a88277068e) (w 0x200c1978023013e 0x1fac11c82e90536 0x1d5c114817d0dda 0x19e17f8ad68047))) (q (q (w 0x27e39d883703ed 0x28e25b8503143d 0x19c3fe809f0fea 0x1a9434d85e3105a) (w 0x1e2033c8070b2e 0x1fac01180670aa2 0x8e0be87570452 0x165c17f83df0fbd)) (q (w 0x152c11e40678776 0x2040478011038e 0x1bc13c86cf0cde 0x184c3ab8145096e) (w 0x1a4c351864f0d4a 0x23240be85970d42 0x19a4403813f023a 0x208c0fd80d90286))))) (q (q (q (q (w 0x1ff403786cf00fe 0x50c39d880716ea 0x1a94309806701e6 0x1a8434986a30c9e) (w 0x51408d817d0b2e 0x1f7c417870d027e 0x3643ab82290776 0xba4376802302e6)) (q (w 0x1e458a8b1680f3 0xcbc417870d0236 0x5cc06c813f0e76 0x8c03383bb0fbe) (w 0x8a40be82e90dda 0x19e228869e8047 0x3ac03cc9c71185 0x23e3ab82290e1a))) (q (q (w 0x8a40be85f70fbd 0x2184461409f8eae 0x2e4435280cb0bf6 0x5ce0388233172e) (w 0x61e3df88030fd6 0x80c0af833f095d 0x114447184470b22 0x8940f541c78916)) (q (w 0x71c07e81030cde 0x23c04f81870fea 0x8c114817d0eae 0x1ac4c381f0811f) (w 0x1e4386406b8eae 0x23c03586cf02d2 0x20d2035c7570452 0xcbc03580eb02e6)))) (q (q (q (w 0x8c04787bf1006 0x8e3ab822902fa 0x12aa035c02d0f8d 0x28c432f40798b76) (w 0x344071408f89ca 0x21844ee409f81ae 0x5f64e4896e81a3 0x20c3c02d0f9d)) (q (w 0x3fc07141c7855e 0x2ad423540ff820e 0x6960d287d6820f 0x1f520f5c4990fa5) (w 0x3d450941f180d6 0x23240c140418082 0x40c23440f5973a 0xddc248844e8307))) (q (q (w 0x4c6098800083ef 0x89637080d51259 0x8a614180d30531 0x16b2117c82d1481) (w 0x166420c8a29051a 0x153c11d80aa8467 0x3cc4fc42399372 0x5ee008817a8477)) (q (w 0x5ea124c4a90fa5 0x5ac256417b802a 0x20a407782128497 0x5d406f84b48427) (w 0x6860b681a0849b 0x197a129c61714bd 0xa212bc0fd0206 0x229c5a5425981ca))))))) (q (q (q (q (q (q (w 0x6fc3a442638d76 0x99e0e3873e84cb 0x32c4c7886113fd 0x2e3c43c897c84db) (w 0xa2c4ee826704da 0x288c3a88743114a 0x1a942fd83fd0aa2 0x11d451f86a30cea)) (q (w 0x9545be426d88e2 0x7b412c42719436 0x235c0b180f10cb2 0x82c41441ed8e22) (w 0x4aa105c335066e 0x6c0f981d1074e 0x58441481cd022a 0x82c17f830f001a))) (q (q (w 0x185c32986570c7e 0x1d0c3a08913128a 0x18ec1e383a30ea2 0x193c34d867b0d4a) (w 0x1d3c2cb86a30cea 0x5a446741158daa 0xf9c13181ed022a 0xda41bb837907b6)) (q (w 0x193c2ca8105032e 0x105c24885970d46 0x2b40148076822b 0x15dc291850a8053) (w 0xf6c3ab85bd0aea 0x169a0b0c27707ca 0x2b40548345041e 0x1cfc1f78b730eae)))) (q (q (q (w 0x16002817d0792 0x2b4247840f0245 0x14378816902be 0xc241c0804f00ae) (w 0x80c131827702c2 0x1a8c33a864f06d2 0x7bc54840058b2e 0x1cfc0b48941015a)) (q (w 0x11e44ee83d50de2 0xbfc1c0804f0ea6 0x994489800502c2 0x178c3a887430daa) (w 0x9dc10186750d4a 0x165c351864f04c6 0x13c2e6400586d2 0x80c03f88cb014a))) (q (q (w 0x80c2e6802880ff 0x20dc08e8156814b 0x103c09183c90de2 0x13c02b80ad07de) (w 0x140b7807f014a 0x1c44101826304ee 0x1a8c33a864f06d2 0x23ec3aa40058b2e)) (q (w 0x19ec1b4874f000a 0x3d2002c5970d36 0xae2052c6d505e2 0x83411e82eb038a) (w 0x9dc0b483250122 0x99a091c54703e6 0xfac09186f102fa 0x193c13187110eaa))))) (q (q (q (q (w 0x48e3ab85970d46 0x5a4052826d0939 0x48c18983fd0de2 0x1d5c0df874906fa) (w 0x193c00282630cea 0x1d1c1b485970d46 0x186c3448226800b 0x232432c40a5892e)) (q (w 0x11e410a4123973a 0x165c3a8874302c3 0x1d5a0b7c0050e82 0xfbc01480911106) (w 0x1bc40b18711093a 0x269c0004029847e 0xe3c0f6c357038b 0xb4c4d48029092e))) (q (q (w 0x5bc37881630246 0x193c1b482630cea 0x143a085970d46 0x27b4000402986fa) (w 0x27f41fe80a48247 0x48c4cf8357071e 0x133438887510e86 0xec433a869b105a)) (q (w 0x165c351864f06d2 0xa436a846706fa 0xe4a014c2650e8e 0x27741ab83cf074e) (w 0x1d0c1698975133e 0x126c32783690ea2 0x127c3a3837d07ee 0x165c35186750052)))) (q (q (q (w 0x1c04b4029800a 0x48c01483cb0e9a 0x1d1c388837d0002 0xa613280050e82) (w 0x244c32985b10415 0xaec0f4811e814b 0x256406c84410902 0x1d2420b80a50daa)) (q (w 0xf5c0008747037e 0x1c443a8874309a6 0x19ec352863b06d2 0x165c35186750d36) (w 0x11b43ab86f10e82 0x98c014874f08e2 0x142cb86a30c9e 0xc22052c16f06d2))) (q (q (w 0x3842ca800d022a 0x82c4be82ff012e 0x119c3a38653131e 0x1d3c1b487510e86) (w 0x19ec352863b0052 0x1d240b786f10d36 0xbec3aa8ab5037e 0x29424e83f10936)) (q (w 0x1d042cb86a30cea 0x360308069000a 0x2bbc17f83e30071 0x8fc0728081066e) (w 0x58c49c80ad014e 0x1c4402e800d0daa 0x1a9431d80290406 0x1bc41b4864f04c6)))))) (q (q (q (q (q (w 0x6fc3a4875702de 0x12741f782fb0eaa 0x165c3518675014a 0x1d1a002c0050e82) (w 0x44c1ab80c7133e 0x6fc3a480050726 0x193c35285fb06d2 0x1a6a002c5970d46)) (q (w 0xeec000400d845e 0xe606c80008053 0x2bba03cc40b00f1 0xa0c00040978922) (w 0x170c2198196814b 0x1572053c4530656 0xcda06cc53f12e6 0x1a4c352863b16da))) (q (q (w 0xb43e540e58d42 0xad402f41159006 0x17dc10c81be82df 0xdbc27a890083d3) (w 0x2044fa888283e7 0x2c6c0a7893b10ca 0x5ac39184110b76 0x232c0aa818e829f)) (q (w 0x29a0c7c83704d6 0x13c11680370a66 0x55408d87210156 0xbdc0bf8141013a) (w 0x1c8c0b5818f0002 0x279201bc4a10102 0x22140e480070a1e 0x40c0da83ed0cfe)))) (q (q (q (w 0x24c229817106f2 0x128400080371276 0x57c0b585bf094a 0x5c4258808d0206) (w 0x5ac245893901be 0x103448e4037829e 0x401b8452809f 0x27604e8126806f)) (q (w 0x17ec0038a9b0ef1 0x28fc23f86a50a1e 0x1740398ad5009a 0x5fc04e80c70e42) (w 0x15b43e4805f05ee 0x5ec3e180810472 0x11b4243848b009e 0xdc1b8814f0f9e))) (q (q (w 0x7cc3e4404d82d6 0x15401f877909d6 0x4cc0ae8a1d00ae 0x5045b0808d1096) (w 0x1c8c00082f7013a 0x1f0c2cc8371029e 0x21ac2c4857f1272 0xdc256804f023a)) (q (w 0x201bc04d02d6 0x354000403f8532 0x1560678000809b 0x202fc0d30001) (w 0x36c000409d8526 0x33e1588000814f 0x2069c27f0001 0x65400040d58502))))) (q (q (q (q (w 0x37e0cc800081b7 0x208dc19b0001 0xbd4000411d85ee 0x4ce42f8000824f) (w 0x20a0c87f0001 0x24f4000414f92b2 0x5764ba800082ab 0x20b8c9710001)) (q (w 0xba4000417f89ca 0x6564ca8000831f 0x20ccc9e70001 0x215c000419b93d2) (w 0xee01d8000836b 0x2106cb070001 0x514000420f96b6 0x8561b58000828b))) (q (q (w 0x207bc0f70001 0x2f400041298252 0x1e0038000817b 0x2047c08f0001) (w 0x89400042278452 0x8e0118000844b 0x210bc2170001 0x8cc00040a38146)) (q (w 0x612480008453 0x2ac10880a5007d 0x2aac19d883714b2 0x1f7a116c0bb0126) (w 0xf740bd422f842e 0x1bf20e9c5bf03a6 0x14ec0064233805a 0x8f62e084828473)))) (q (q (q (w 0x6ac27b84930b2d 0xae01587c88493 0x1f3c27e816f0e8d 0x1f0c0f487c90056) (w 0x8742de88528057 0x7a627a859682df 0x64c2108a710e11 0x1de404d814c84b3)) (q (w 0x98e2188499005a 0x1c343ef80b50f11 0x532133c7d10fd6 0x26c3c786f7016a) (w 0xf74547836484d7 0x5b449185bf026e 0x1dcc22887090842 0x1de43bd86f50e32))) (q (q (w 0x9ae133899304d6 0x1e7c15980230fa1 0xc5c13582630f12 0x8e10d830f0636) (w 0x1c2451983af1159 0x4c2131c41708a2 0x22b43ca426b800e 0x11441f08485084e)) (q (w 0x290c0474275882e 0x164420b845104ea 0x904123808284eb 0x8743ef4083866a) (w 0x28c12487d684ef 0x40be86ff106e 0xbfc3a487250fa6 0x8be11787dc8493)))))))) (q (q (q (q (q (q (q (w 0x1dec3ee833d0492 0x8ec11b86c68493 0x8bc0b681750dfe 0x14040b9422f8ef6) (w 0x1f640b286e302e7 0x8de0be86ff0f4a 0x9dc1a3838d0fbd 0x1f4c00082370e4a)) (q (w 0x1d243ee8249045e 0x8ec3bd40018ef6 0x15c02c422f84e6 0x9c42928aee80af) (w 0x108a02cca1b16fa 0x121451884290172 0x1642c883af017e 0x105c3888a1b1446))) (q (q (w 0x3840ee40b988a2 0x2e42cb86a50bf6 0x1bc205fc451082e 0x3ac45383ef0496) (w 0xd5c0868393071e 0x1cfc2148427018e 0x111c22483690b2a 0x1a942fd8451082e)) (q (w 0x2e42cb86a30c9e 0xd043a640b9817e 0x105c05c8489090a 0x176205cc26508a2) (w 0x16451140438086 0x25e247809680b3 0x2fe2cb897f08ed 0x1660df80590e91)))) (q (q (q (w 0x1d2406b80330e99 0x9bc4db40d7837e 0xfbc05589f50a52 0xbec24e80810eaa) (w 0x140cb846d012e 0x58c32c8059011a 0x19d437888d71272 0x1c443a886a302c2)) (q (w 0x1d5c06b84170e86 0x2e43a581bf0e92 0x1d3c0038b7c8103 0x204055c1e90b2e) (w 0x11b402c83cc8103 0x19d43788a0f1272 0x1d0c3a886a302c2 0x1d5c4538595082e))) (q (q (w 0x1aec1ff81bf0e92 0x1d2c19782bb0102 0xcbc15d80ab0172 0x28fc2a1803a8103) (w 0x25c16c40ab8eae 0x1bc435d835b0d86 0x288c189890f028a 0x150c1ab8345067e)) (q (w 0x53c01d81c50b7a 0x2e43a584170e22 0x1d0417881bf0e92 0x2ac351864f0eae) (w 0x150c42940818102 0x1d5c10e832f0eaa 0x1b5413682fa8157 0x2ac05c874b0102))))) (q (q (q (q (w 0x65c39f40ab8e9a 0x1bc4032800508da 0x1d4418984fb05f6 0x7bc23684d681af) (w 0x19d43788111032e 0x1a8c0b0873f0bf6 0x165c03280050d4a 0x155a0a2c7430ea2)) (q (w 0x16429185910452 0x1d543ab8b7d1436 0x1b54055874101ae 0x6fc3a484170102) (w 0x96a02cc0b90e96 0x51408585ef008e 0x193c06380cb0192 0x20436a80650d46))) (q (q (w 0x5840df8749082e 0x2ac3a080590b2e 0x1d0c05c874b0ea2 0x166c0fe81fa828b) (w 0x50410585ad03ea 0x22d40e481c30e9e 0xe2403e86530cb2 0x103c29480b107e2)) (q (w 0x11b404b85ef093a 0x17403488a700c2 0x244c0cb810512fa 0x1bc44a281450226) (w 0x18ec2fd867b0cea 0x1a6c35181610e7e 0x165c03280050d4a 0x1d0406b875500b2)))) (q (q (q (w 0x1d0c38887510156 0x1d5c0df8749082e 0x20436a80b90e96 0x10440ef40058e8e) (w 0x1ec026814280b3 0x1861fe856280bb 0x1a4c34d882d01b1 0x2dc1e5407b8d42)) (q (w 0xa7c02282a080fb 0x25e063803e8103 0x16ba031c50100c5 0x7cc01540ab963a) (w 0x864002402b8f86 0x1205cc501016f 0x2e44c282191186 0x36605c859681af))) (q (q (w 0x1f1a0a2c16f0f8d 0x6fe3e786c500de 0x23840ac831f0255 0x13c04980bb045a) (w 0x1a4c0a281bf006e 0x1a8c35086130c9e 0x1449d80d90d4a 0x122c09c82190156)) (q (w 0x38407586fd02da 0x1c8c01580b901ae 0x1f52015c21d0b7e 0x16bc2978037805a) (w 0x8740b681d308a2 0x13e2df81b50b32 0x12340bd852d006d 0x20dc1a382610062)))))) (q (q (q (q (q (w 0x2840e98451009e 0x166410e85af0076 0x5b410c85bf036a 0x96401682168063) (w 0x8742df816d0062 0x86401680008063 0x87414d855104b2 0x2702000c02b0b7e)) (q (w 0x1bfc038822f0632 0x1401680310536 0xd3a018c02b0432 0x1144547817f0312) (w 0x28401887090842 0x6d42bd85850002 0x610e85bf0056 0x22e42d58a8f1459))) (q (q (w 0x4225814c8057 0x61c2dd80408063 0x1c8c27a84fb034a 0x3b40028031005a) (w 0x33c002403183e2 0xe3c00e8042806f 0x11c2f7401d872e 0x1a443081348083)) (q (w 0x19d4089810d1226 0xf444740438bf2 0x26c3bd403d9426 0x18a415040478002) (w 0x1b1c434866c809f 0x140439486ff02d6 0x2ae2dd885305a6 0x1416985010795)))) (q (q (q (w 0xc2c3ea803d10a6 0x11c3c885bb0ef6 0x1bfc3d789ce807b 0x14045c88729018e) (w 0x18c450980050b32 0x16ec02387910f86 0x2ac00240b985a6 0x1f0c02387910c62)) (q (w 0x2ae29181930172 0xfa05cc0db0009 0x2ac3ea40bb8246 0x2c3206bc4fb0fba) (w 0xecc07340d98046 0xcc45a2884701b7 0x3b629d8ad9061e 0x44e371802d0dc1))) (q (q (w 0x15608c8055027d 0x13dc38180070e09 0x108437e4119800a 0x2ab4156412381fe) (w 0x184c19b82ff0246 0x34c51f86a50c76 0x1412785950aa2 0x3b2091c0cf0232)) (q (w 0x1a6c30981d5040a 0xcdc16086a10d26 0x13f42cb86a50c76 0x46c04b40ed849e) (w 0x1e2c07080ff021a 0xcdc17f80ed0346 0xb4c352863b0bf6 0x9ac3828a610b2e))))) (q (q (q (q (w 0x14127813109fa 0x10c40918701019e 0x1bfa04bc55101a6 0x25e38680970466) (w 0x3b606383d90df9 0x8fc2b98549136d 0x67c2d4842b07de 0x1bf40e28357115a)) (q (w 0x4745b0815d030a 0x148c06380050dde 0x1a8c32786a50c26 0x3fe11986ff0b2e) (w 0x32446189830bdd 0x19ec07f86d11262 0x1c14352869b0bf6 0x4c413581290b2e))) (q (q (w 0xa6c06380ed0e02 0x1bfc37c832f01a6 0x2e4408c80050466 0x1c3404b870b000a) (w 0x83c32d4097819e 0x1dec0168778819f 0x121424483aa81db 0x42411e82ba81ff)) (q (w 0x11441ad80ff088e 0x299c33741098536 0x4661e7835501c6 0x16541f781090d19) (w 0xda432781e50b52 0x3fc0f480c30d46 0x1a64276835706b6 0x4642818509000a)))) (q (q (q (w 0x3fe32e80e3069e 0x16ec015809d07b1 0x3fc1b384510e76 0x1a1a015c34f01c6) (w 0x196a015c02b0182 0x20a04ec4ed0232 0x87400b871d128a 0xfc57482d3023a)) (q (w 0x31c31d864f0cea 0x2e4435286a306da 0x140388b970186 0x1cec0578b230d32) (w 0xac353865b013a 0xd5c1e7834f0302 0xd241aa865501c6 0x5c045865a802f))) (q (q (w 0x33c002402b8cde 0x19bc07183551722 0x5c015835312d2 0xae0cc8224802f) (w 0x3d2041c0a101ed 0x4dc126408b82c6 0x2861348004813b 0x12057c5090009)) (q (w 0x141c00240c18a0a 0x3d612f8004819f 0x1207bc25d0009 0x1cc002407580ea) (w 0x3fe0dd800480e7 0x12084c1bd0009 0x64400241198382 0x160f180048237))))))) (q (q (q (q (q (q (w 0xaea091c1cf0399 0x73c03b4135839e 0x1be2a8806e80ef 0x131a00bc0170cb9) (w 0x4fe05781398172 0x4b440281a903b1 0xc40f541458536 0x3d40fd40318862)) (q (w 0x122c37e40a18142 0x23409141598f86 0x5b613a879682bb 0x13e18c80eb009d) (w 0x267a0bdc4f50fc5 0x42458c417f915a 0x19ec43340cf819e 0x5400b41098d36))) (q (q (w 0x1e9a005c00b0022 0x26c3bc40118912 0x132a00ac78f0002 0x2a0c0c0af0172) (w 0x11440d04187967e 0x246048815c8323 0x11442598067030d 0x14bc08d84c480cf)) (q (w 0x2400780168237 0x6b403140098026 0x4e11a8122801f 0x18e07184571485) (w 0x13fa0aec0d50c4d 0x4a0c3c7c508ae 0x40c53e401380a2 0x64e03683a880a3)))) (q (q (q (w 0x1d6039807501c5 0x12071c1af1051 0x2b22002c0b9015e 0x1fc0cb41198232) (w 0x88c3e087da80ff 0xcdc40282c1040a 0x93c49a88eb0856 0xca20cccb910a02)) (q (w 0x2d920cfc5151482 0x102404981f90922 0x24e0048163020a 0x1312080c2210201) (w 0x124422f41a18182 0x123c03f80f08353 0x1fe0048163083a 0x1e409b80110015))) (q (q (w 0x2406e40118b76 0x37607b8af480f3 0x27e04f8033002d 0xd0a078c59114a1) (w 0x2a09bc4850912 0x2d844db8583150e 0x6b600485910b5a 0x65c2c680130f15)) (q (w 0x240fd40138406 0x6d60048836835f 0x26da0a0c0090281 0x2457841bb8012) (w 0x47e004811e837b 0xb120dfc0090901 0x2405d41c18012 0x2600480a08177))))) (q (q (q (q (w 0x4622881370021 0x286082801302bd 0x69e0d3897303b1 0x123c03f826f023d) (w 0xaac048815e80ff 0x47e25b81a08123 0x1e22083c1070935 0x10a0afc70d105e)) (q (w 0x632021c29b025a 0x80410440818102 0x1a401387b8831b 0x283c23683cc804f) (w 0x14041dc82fa8343 0x19220e1c3fd172e 0x1ff200eca05003a 0x16440d841a5834a))) (q (q (w 0x726573870c8363 0x16fc04d809d0d7d 0xd5c487409d88a2 0x1e6204ec709013a) (w 0xca44018a410002 0x11c3c841cd8a2a 0x4841b488f4839f 0x362090c3ef15be)) (q (w 0x1f4206cc69b105a 0x73c3ef4015802a 0x74e27481d0839f 0x15642ad83ef148d) (w 0x42e08581d283ab 0x74e000809b0f0d 0x98a0ecc0f1002d 0x165438484210382)))) (q (q (q (w 0x6861ff81a08383 0x10608880410725 0x28442bc859b0011 0x10840088a03156e) (w 0x13b406b85bb0e12 0x68c1b489168013 0x6141ab81d70186 0x14042918557146e)) (q (w 0x2e5c352861300e2 0x19d403681a081af 0xdcc0e841a18d46 0x186432085d503de) (w 0x1a8c32784f50c3a 0x3b43c441d783d2 0x276c103865281db 0x1fd20eec913128a))) (q (q (w 0xb3a04dc7e10136 0x73c3e941df87a6 0x5600a87c4839f 0x2e7a066c1bd0199) (w 0x45419441e38922 0x6a4028801683cb 0xce20b88ad0066 0x1f92028c1150fb1)) (q (w 0x8c2da4115839a 0x2ac3ee40238a82 0x237c4f9800a8157 0x14ec0848596839b) (w 0x7ae08e85ac8213 0x64c21c84d113a1 0x25cc0f38873027e 0x214403e89410b16)))))) (q (q (q (q (q (w 0x178c416864f007e 0x1a6c35182d30c76 0x7a403283cb0d4a 0x154440187bf09ea) (w 0x6ba0c9c0b90616 0x33c09f88ad02ba 0x164425b80a304aa 0x64c01c86ec8147)) (q (w 0x28c0a387fd00ca 0xa6c09a87df1006 0x1fc0bf40cf865e 0x1fe08280070126) (w 0x7742f786050315 0x1fc3768931048e 0x25c36781110166 0x18ec2fd86130cea))) (q (q (w 0x1a8c0b081a1018e 0x165c0388b910d4a 0x16540a387fd006e 0x1efc0678789000e) (w 0x1fe3ef84171006 0x21618588210109 0x93c04280370f11 0xbec34d80e5105a)) (q (w 0x56c403859707fa 0x1a6a03fc80300fe 0x10c40d281e90ce6 0x10c451a80ed000e) (w 0x2504109407f80fe 0x17ec428813d0542 0xf2c352863b0bc6 0x28a049c30b0b2e)))) (q (q (q (w 0x33e0ad81470a02 0x24c45c880c903ad 0x1ff401b897305aa 0xc4443d8a7f00fa) (w 0x18ec2fd882d000e 0x1a9434d878904ce 0x1bb406785970126 0x200c3df87df0052)) (q (w 0x44203ec07f0fd6 0x18b433381530716 0x2c2c34d82a10b2e 0x1f4079830b1032) (w 0x14ec006859680ff 0x54e01b80ec827f 0x56e03e843100fe 0xdbc08880250215))) (q (q (w 0x17ec03880fb1722 0x165c351864f0d4a 0x6940a3815b004b 0x10c403f80ed000e) (w 0x1e7a03ec7bf00fa 0x87a03fc07d016e 0xe401f85810342 0x1efc0b986ed031e)) (q (w 0x178c20b879f1006 0x1a6c41681a70356 0x2b7409281ff030a 0x2e5c352861300e2) (w 0x1fac58a819081f7 0x6ac2e5870d01f6 0x1a942f185510f3e 0xe40e640fb972e))))) (q (q (q (q (w 0x1bb40c786cf0d6e 0x5f40b981a10e1a 0x2e5c20b88030f7e 0x19c4a588348217) (w 0x95408587eb162a 0x17ec07d87fd0b22 0x33c0388b970d4a 0x1fc3ef807d0f3e)) (q (w 0x33e27e810880cf 0x105c0e140fb900e 0x722084c591100e 0x114409081751296) (w 0x1bc36781090fd6 0x3ec3fe859100e2 0x17ec309864f0d26 0x165c35286a30d42))) (q (q (w 0x1e7c033880709fa 0x19e03f87df00fa 0x1e7c03381c70f11 0x164367406780fa) (w 0x1fac2368b1514e6 0x17ec0af8baf0cc2 0x2dc5cb86a50d36 0x1e7c0e3878901e6)) (q (w 0x148202cc06700fa 0x1e2407980b709fa 0x19c02c8807038e 0xcda02cc07d0f3e) (w 0xc2c0ee886f01c6 0x14440ee861c80cf 0x20b429d807b0872 0x1a4c35186750d36)))) (q (q (q (w 0x28a203dc3fd0d42 0x1f605282270b46 0xa7c30683b50365 0x19942fa867503ba) (w 0x5440bd84f5042a 0xf2c31a86370c72 0xa6c096830b066a 0x18fc0f781d080ff)) (q (w 0x113c30b865706d2 0x251448980cb0192 0x10c0d482570ae2 0x1bdc33d864f0cea) (w 0x165c0be869b0d46 0x1e6418187970f26 0x4b420b807f0a36 0x15f405180110536))) (q (q (w 0xb4c0f5836106ae 0x16b410e81410436 0x6040578a670b06 0x1baa03fc0b90a46) (w 0x12542e3803b010a 0x1a6c416819f065e 0x1b92052c02d0b2e 0x1ba2071c5c70076)) (q (w 0x1bac36881830472 0xf6401484510056 0x24c50080a501c6 0x1a6c2f1882d033e) (w 0x105c01685970d4a 0x296197829b025a 0x47c03e81190105 0x13b45328591096e))))))))) (q (q (q (q (q (q (q (w 0xc0203ec4170172 0xf44122801f0c82 0x29200fc3070a32 0x20e02c807f00fa) (w 0x32423a82530039 0x1ec4a282fb0196 0xec36d88a50086 0xb43ce85c707fa)) (q (w 0x19d4327829b025a 0x2dc24a85970d46 0x165c350869302f2 0x2dc3c9401d80fa) (w 0x1241f78ae680f7 0x1b0406c86f702d6 0x14ec487804f0872 0x1c240b6879d06ae))) (q (q (w 0x7408a807b0002 0x193c34d882d005a 0x165c35086930d46 0x20c02c807f00fa) (w 0x3fc0398004803b 0x6c020400581ea 0x195c2fe81ef022e 0xc1448989450732)) (q (w 0x1a942fd81610796 0x1dcc35186750c9e 0x15c400280170162 0x1a8c35f867b0c9e) (w 0x5240f481a10d36 0x4b43c086d90efa 0xb4c10e8141006e 0xd5c1b081eb0b5a)))) (q (q (q (w 0x299c0c0857d0b06 0x4429180af0146 0x1620b80b9005a 0x9140ee882910d9) (w 0x127401d80e50db2 0x4b424a83fd0b8e 0x19d4352863b0f0e 0x77a00dc32f0d46)) (q (w 0x22b40e583f908b2 0xda41bc88f1071e 0x2e3c22381b100d2 0x43400b80e10312) (w 0x17c09b835706b6 0x10842288709018e 0x105c00d877d07b2 0x1a942fd802d025a))) (q (q (w 0x1a8c327869b105a 0x1dca020c787147e 0xdc2378041016e 0x16400e81e5000a) (w 0x7605b814c800b 0x19ec33a80670299 0x1a6c351821d0c76 0x7a42d686e30d4a)) (q (w 0x160c2c4814f09ea 0x299c3e98455034a 0xf429180af0aae 0x143d280510172) (w 0xf614d8059005a 0x4740a7858d007d 0x229400f40498072 0x127422d80490dc6))))) (q (q (q (q (w 0x12541fe82b708aa 0x18ec27d802d0f4a 0x1a8c33a864f0d4a 0x7e51f86a10d26) (w 0x129407b80950159 0x2324045804900ea 0x47401d81bf02ce 0x76c08986c70072)) (q (w 0x18ec27d87a50126 0xb43ee8a3f0d4a 0x280437f801f0fa6 0x28fc35285e30172) (w 0xf400e802d0fba 0x54c002805100b2 0xcbc09a4005800a 0xca00fc29b003b))) (q (q (w 0xe40e2803f0b02 0x1eaa019c2271272 0xa6c0968b7501a2 0xd840d481d8807b) (w 0x40c0f14049882e 0xe40aa809f039a 0x21c054817680cf 0x1dc09181550456)) (q (w 0x4c02b85cd002e 0xd840d481970142 0x6f40828595082e 0x4a44cf80d3019a) (w 0x634073401381a6 0x90453081e107f6 0x18ec12780f91472 0x1a4c34d882d0d4a)))) (q (q (q (w 0x15e29d85970d42 0x55c24782cd0255 0x1ce14d813480d3 0x4c04b407582de) (w 0xcbc02c80d7092a 0x1de0028b91018e 0x91c41481f50795 0x1a8c33a8a5d03ba)) (q (w 0x165c352863b0482 0x1dc09a407b8a02 0x165c52e832f02c2 0x1403a81e50a02) (w 0x314001407780b2 0x24c423e4003825e 0xd5c06180030db6 0x31c05980e9133e))) (q (q (w 0x297423c8b911186 0x20b435286130bf6 0x165c35186750d36 0x31c00940038a02) (w 0x1e5c00186f71722 0x35c03a84950ee6 0x4e10e85ae8007 0x5bc0f280770005)) (q (w 0xe02c800500ea 0x171c428803b11b5 0x1c2a03ac495065e 0x71401983570f72) (w 0x1841db803c8067 0x1bac29d87b9004e 0x1c409281850066 0x1a8c32786130d36)))))) (q (q (q (q (q (w 0x18ec03a851b02fa 0x1a4c0bc81730d4a 0x297428085970d42 0x1ba40f687b8804f) (w 0x13040d6403d8ff6 0xcc1ad84bf0422 0xe435b81c50286 0x18604680688067)) (q (w 0x17c0cd802b089e 0xd5c05e81b5133e 0x227c3dc816906d2 0xcc37586d10d6a) (w 0xf42c884b70342 0x1d4039851b004e 0x1c420b817d02e6 0x193c352863b14ba))) (q (q (w 0x1a8434981790d46 0x20fa013c5010b2e 0x1ec2e385950386 0x125420b832f0082) (w 0x165c350869302f2 0x70a015c0270a02 0x105c3ce87730b2a 0x71448187868067)) (q (w 0x71c36c403d838e 0x1e1c18985ee80d3 0x2cc3bb81c7076a 0x7745c888c30c0a) (w 0xcc01e80691262 0x1c401680270056 0x1a9430985fb14ba 0x5e435186750c9e)))) (q (q (q (w 0x14042cb86a10d26 0xe00280590006 0x7c3c989630025 0x226c21540138a46) (w 0x15240c284bf0b52 0x6ec01f8357115a 0x140408e81c516c2 0x75a013c1290a46)) (q (w 0x1b944988247126e 0x44406380b3004e 0x18ec52e80711722 0x193c35286130bf6) (w 0x1f8c28085970d46 0x262c069801101ae 0x1f8c01180130efa 0xc08a801101ae))) (q (q (w 0x14042cb869b105a 0x4602c802d000a 0x43c4a085530289 0x1c040758319009e) (w 0x1bc09d86c900ce 0x1fa41a2833f06ae 0x47401d81c501c6 0x178c038812f0052)) (q (w 0x193c35286130bf6 0x165c35086930d46 0x15540ea40138a02 0x1bdc0b5808d0b52) (w 0x12c1ab853b15ba 0x252c3608137011e 0x1bc228870902da 0x1c420b879d0f26))))) (q (q (q (q (w 0x193c35286130bf6 0x165c35086930d46 0x3f44f040238a02 0xd5c0d480490186) (w 0x3c2013c591082e 0x43c00b80e100c2 0x105c063805f014e 0x2f40da899f0b22)) (q (w 0x33c3f184b7004e 0x252c364870102d2 0x8c00087e900de 0x1c402c801f0026) (w 0x193c35286130bf6 0x165c35086930d46 0x4400180050a02 0x38c0e081348027))) (q (q (w 0x75c16a8934803f 0x24c43f187e90166 0x7045c881110482 0x1c40208247000e) (w 0x1a942fd863b14ba 0x1e4a011c5010b2e 0x7c01187730382 0x83404e81d2803f)) (q (w 0x1a8c3278013003e 0x1a6c4168003022a 0xb400285010b2e 0x4d2001c01100b2) (w 0x5cc37f86e300f2 0xb43d2829b02fa 0x31c41581ea8023 0xb403d8b910dc6)))) (q (q (q (w 0x7e0e3814c8027 0x1400880ed0026 0x115402c852300a2 0x7a008c4950006) (w 0x13f400381a500ae 0xc00280110fba 0x10ba009c059005a 0x5cc1ab86e30072)) (q (w 0x3b422a80710f72 0x12543d280510026 0x13f42cb86a30c9e 0xc00280110fba) (w 0x12008c059005a 0x443e9804700e6 0x4e02c802d0006 0x6142cb89430855))) (q (q (w 0x13f401c811d007e 0x66200fc02d0156 0x32431d8613001e 0x1e942cb8b910d4a) (w 0x7c37184fd049e 0x3b400380d3034a 0x73c055824f0026 0xc02880110fa6)) (q (w 0xe02c802d000a 0x1f42002c59103ed 0x133c0ce400f8006 0xcd431a8665053e) (w 0x16b418582d3094e 0x155c53387c90b06 0x154400187d11066 0xc3bc80af0172))))))) (q (q (q (q (q (q (w 0x4e51a87788023 0x4619781350021 0x134005849100c5 0x17140ca857b0a5a) (w 0x24e408e813305de 0x19200fc00302aa 0x171c00f86e109f6 0x1f3c3e58495065e)) (q (w 0xc0be86fd0fa2 0x13f404c401f8172 0xc3e187cf003e 0xc00980110ef2) (w 0xc0b787d08027 0x7e00980030f1e 0x2a0444a880512cd 0x6e40c3402384a2))) (q (q (w 0x9e3e784950206 0x11cc3c6847b020d 0x5c01387c301e6 0x52c01186c500ba) (w 0x1a9430985fb0f96 0x19d4327869b102a 0x1f3c27e85970d46 0x1bf40b28055025e)) (q (w 0x3c05b821d02fa 0x1b82007c0030f1e 0x2dc3e5800f02e6 0xc00f80130f1e) (w 0x3e0018779025a 0x4e00780030f89 0x7e38680010ded 0x3c00ac0030029)))) (q (q (q (w 0xc3e780110047 0x9e00187788023 0x2994011813f0021 0xc3e480110aa2) (w 0x13c02985ca8047 0x138c0d185e48053 0x1a6c00685910a72 0x6bc06a8952801b)) (q (w 0x1b040b5811b01ba 0xa4006801f0f3e 0x1a8c2f1864f121e 0x164427d8a3f0d4a) (w 0xd41ab80b70e2e 0x13141df8363005e 0x4400980030172 0x8c25b80c10272))) (q (q (w 0x1f0c0078015003a 0xc43e8400d8006 0x360078003001a 0x9a007c0030f85) (w 0x4601b800d801a 0x440698285007d 0x68c4c44013801a 0x34c0c280df019a)) (q (w 0xc3e4801109ee 0x1b8200ac00d000e 0x54009811d00f6 0x1a940b086130dfa) (w 0x10c419487c50b2e 0x4427b87a10536 0x3400380030f92 0x24200ac7750027))))) (q (q (q (q (w 0x19b406686c502d6 0xc4431d86fd02b2 0x165c1e586a505fe 0x4c00a82d3024e) (w 0x10c400880d309ee 0x1f3c00680070f92 0x36a009c0030fa2 0x3e442381e1031a)) (q (w 0x20b434989350482 0x1a9434d86a10c76 0x14ec00884f3049e 0x1f2400984f30b2e) (w 0x4400680070006 0x1e84012400f801e 0xc00387c909ee 0x1e008800d001e))) (q (q (w 0x3400181c70f1d 0x1e3ca8003800e 0x1c0c001817d0efd 0x3600187e10006) (w 0x1b2a007c0030fe9 0x2ea008c003017e 0x207423f80f1079e 0x14e400884ed170a)) (q (w 0x210c21c81a308da 0x67c10081e7152e 0x20b4428833512e6 0x1a9434d863b0bc6) (w 0xc1ab830b082e 0xdf4484805a8023 0x2c00b8089036e 0x28bc00280190042)))) (q (q (q (w 0xa7c07080ef0346 0x17ec2f48a791282 0x165c276830b0bc6 0xfa002c2430b22) (w 0x1384078858b079e 0x29041b4846d0a72 0x19e43598391141e 0xffc1ab84170ca2)) (q (w 0x14428400b8b22 0xffc036800b0c76 0x1b2c2768b8503d2 0x5c40b180110b2e) (w 0x55408e8939038a 0x105c098812f0072 0x19437340058006 0x165c34d882d033e))) (q (q (w 0x20414f400b8006 0x402008c30b027a 0x178c38786b3135a 0xcd410082d50022) (w 0xc3f7830b10a2 0x32c0228b828023 0x250414f82a11482 0x18e4332882d0086)) (q (w 0x13343f780110c6a 0x140058b850dce 0xc098830b001e 0x34001812d0efe) (w 0xc3ea80030f8e 0xc3f080030f2a 0x2e0988036800b 0x2c002400d8006)))))) (q (q (q (w 0x1600187e10006 0x67c042801b0f11 0x28fc27d869b105a 0xc00285510262) (w 0xc3f080030f8e 0x343f04005800e 0x4c405b80050006 0x1600187e10006)) (q (w 0x1e001806b001d 0xc3e34005800a 0x2e4400480928017 0xec1ec86e7018e) (w 0x1f542dd87ef0f5a 0xc00280010f2a 0x2600187f30f8e 0x1dfc01b828507b1))) (q (q (w 0x243ea87c70006 0x1c00187f5000a 0x13ec05287c68013 0x242a8877f0fea) (w 0x3619781350006 0x224404b80b50015 0x340048005006e 0x2c11886368017)) (q (w 0x2600187d50012 0x1e5404d80010efd 0x1400184950fea 0x70012) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h16 h28 h36 h44 h58 h59 h60 h63 h64 h92 h110 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2689014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4155,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1078 21),(R u36 Z2030 36),Z3467⟩,⟨Z288,(R u121 Z1268 121),(R u63 Z2401 63),Z3791⟩,⟨Z555,Z1554,(R u60 (R u36 Z2667 36) 60),Z3972⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1814 u100 100),(R u121 Z2938 121),Z4058⟩⟩,⟨⟨(R u1 Z40 1),(R u21 Z1133 21),Z2112,Z3539⟩,⟨(R Z375 u16 16),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2467,Z3862⟩,⟨Z660,Z1584,(R (R Z2778 u50 50) u62 62),Z3992⟩,⟨Z934,(R u101 Z1894 101),Z3188,(R Z4081 u42 42)⟩⟩,⟨⟨(R u1 Z90 1),Z1187,Z2205,Z3639⟩,⟨(R u65 Z449 65),(R u21 Z1449 21),Z2586,Z3903⟩,⟨(R Z721 u110 110),(R u92 Z1644 92),(R u63 Z2824 63),Z4019⟩,⟨Z972,(R u101 Z1938 101),Z3310,(R Z4100 u62 62)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1216,(R u101 Z2320 101),Z3716⟩,⟨Z512,Z1532,Z2641,(R Z3950 u42 42)⟩,⟨Z776,Z1758,Z2887,(R (R Z4039 u26 26) u42 42)⟩,⟨(R u92 Z1035 92),(R u101 Z1988 101),Z3337,(R Z4133 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1085 21),Z2047,Z3500⟩,⟨Z300,(R u121 Z1280 121),Z2413,Z3820⟩,⟨(R Z559 u76 76),Z1559,Z2686,Z3976⟩,⟨(R Z906 u50 50),(R u36 Z1825 36),(R u121 Z2942 121),(R Z4063 u62 62)⟩⟩,⟨⟨(R u65 Z62 65),Z1154,(R (R Z2166 u110 110) u122 122),Z3575⟩,⟨Z402,(R u92 Z1373 92),Z2480,Z3868⟩,⟨(R Z668 u69 69),Z1596,Z2793,(R Z4001 u50 50)⟩,⟨Z944,(R u101 Z1901 101),(R Z3206 u122 122),Z4085⟩⟩,⟨⟨(R u65 Z115 65),Z1195,Z2219,Z3651⟩,⟨(R u12 Z460 12),(R u85 Z1487 85),(R Z2592 u122 122),Z3909⟩,⟨(R Z747 u16 16),Z1659,Z2842,Z4024⟩,⟨Z982,(R u37 Z1959 37),Z3317,(R Z4117 u42 42)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1221,Z2344,Z3724⟩,⟨(R u12 Z517 12),Z1538,Z2645,Z3954⟩,⟨Z811,Z1765,Z2898,(R Z4043 u26 26)⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),Z3399,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1108 85),Z2057,Z3512⟩,⟨Z334,(R u92 Z1325 92),Z2426,Z3828⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u63 Z1563 63),Z2700,Z3982⟩,⟨Z922,(R (R u36 Z1840 36) u44 44),(R u121 Z3039 121),Z4069⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1159 85),Z2170,Z3602⟩,⟨Z406,(R u92 Z1422 92),(R Z2485 u110 110),Z3885⟩,⟨Z690,Z1608,Z2798,Z4007⟩,⟨Z957,(R u37 Z1907 37),(R u63 Z3231 63),Z4089⟩⟩,⟨⟨(R u65 Z126 65),Z1201,Z2250,Z3660⟩,⟨Z492,Z1496,Z2613,Z3940⟩,⟨Z757,(R u101 (R u65 Z1698 65) 101),Z2859,Z4028⟩,⟨Z995,(R u37 Z1969 37),Z3322,(R (R Z4122 u42 42) u62 62)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1225,(R u63 Z2385 63),Z3758⟩,⟨(R u12 Z521 12),Z1542,(R u36 Z2653 36),Z3963⟩,⟨Z818,(R u36 Z1774 36),Z2907,(R (R Z4048 u26 26) u62 62)⟩,⟨(R u85 Z1065 85),(R u36 Z2016 36),Z3428,(R Z4143 u50 50)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1112 85),(R u121 Z2096 121),Z3521⟩,⟨Z346,(R Z1339 u122 122),(R (R Z2456 u44 44) u64 64),Z3854⟩,⟨Z645,(R u63 Z1572 63),(R u101 (R u85 Z2742 85) 101),Z3986⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121),Z4073⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),Z3618⟩,⟨(R u65 Z434 65),(R (R u92 (R Z1444 u76 76) 92) u124 124),Z2573,Z3899⟩,⟨Z700,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2806,(R Z4013 u62 62)⟩,⟨Z967,(R u37 Z1913 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4094⟩⟩,⟨⟨(R u65 Z130 65),Z1206,Z2276,Z3666⟩,⟨Z504,(R (R Z1525 u26 26) u62 62),(R Z2619 u59 59),Z3945⟩,⟨Z772,(R (R Z1737 u42 42) u50 50),(R Z2880 u64 64),(R Z4034 u26 26)⟩,⟨(R Z1014 u28 28),Z1983,Z3327,Z4127⟩⟩,⟨⟨Z247,Z1229,(R u63 Z2392 63),Z3764⟩,⟨Z538,Z1546,(R u36 Z2657 36),Z3967⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,Z2911,(R Z4054 u42 42)⟩,⟨(R u85 Z1073 85),(R u36 Z2023 36),Z3437,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4158 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),Z2031,Z3488⟩,⟨Z290,(R u121 Z1271 121),Z2404,Z3816⟩,⟨Z556,Z1556,Z2674,(R Z3973 u50 50)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1819 36),(R u121 Z2939 121),Z4059⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1140 21),Z2152,Z3545⟩,⟨(R Z379 u16 16),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2469,Z3863⟩,⟨Z663,Z1585,Z2790,(R Z3996 u42 42)⟩,⟨Z936,(R u101 Z1895 101),Z3193,(R Z4082 u42 42)⟩⟩,⟨⟨(R u1 Z92 1),Z1190,Z2206,Z3641⟩,⟨(R u65 Z450 65),(R u21 Z1455 21),(R Z2588 u122 122),Z3905⟩,⟨(R Z723 u110 110),(R u92 Z1650 92),Z2829,Z4020⟩,⟨Z979,(R u101 Z1941 101),(R (R Z3312 u124 124) u127 127),(R Z4114 u42 42)⟩⟩,⟨⟨(R u36 Z151 36),Z1217,(R u101 Z2322 101),Z3719⟩,⟨(R u12 Z513 12),Z1533,Z2642,Z3951⟩,⟨Z805,(R Z1760 u100 100),Z2888,(R Z4040 u26 26)⟩,⟨Z1038,(R u101 Z1995 101),Z3339,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1104 85),Z2051,Z3501⟩,⟨(R Z322 u5 5),Z1282,Z2415,Z3821⟩,⟨(R u12 Z567 12),(R u63 Z1560 63),(R (R Z2697 u100 100) u124 124),Z3977⟩,⟨(R (R Z908 u26 26) u50 50),(R u36 Z1828 36),(R u121 Z2943 121),Z4065⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1156 85),(R Z2167 u122 122),Z3577⟩,⟨Z403,(R u92 Z1375 92),(R Z2482 u110 110),Z3880⟩,⟨(R Z669 u69 69),(R Z1601 u127 127),Z2794,(R Z4002 u50 50)⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),(R (R Z3207 u110 110) u122 122),Z4086⟩⟩,⟨⟨(R u65 Z116 65),Z1197,Z2220,Z3654⟩,⟨(R u12 Z470 12),(R u85 Z1488 85),(R Z2593 u122 122),(R Z3910 u50 50)⟩,⟨(R Z748 u16 16),(R u37 (R u1 Z1666 1) 37),Z2851,Z4025⟩,⟨Z983,(R u37 Z1960 37),Z3318,(R Z4118 u42 42)⟩⟩,⟨⟨(R u12 Z158 12),Z1222,(R (R Z2354 u42 42) u62 62),Z3746⟩,⟨(R u12 Z518 12),Z1539,Z2646,Z3957⟩,⟨Z812,(R u36 Z1770 36),Z2901,(R Z4044 u26 26)⟩,⟨(R u85 Z1061 85),(R u101 Z2000 101),Z3415,(R Z4139 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1109 85),(R Z2058 u100 100),Z3515⟩,⟨Z335,(R u92 Z1326 92),(R Z2429 u127 127),Z3829⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u63 Z1566 63),(R u37 (R u21 Z2710 21) 37),(R Z3983 u26 26)⟩,⟨Z923,(R (R u36 Z1842 36) u44 44),(R u121 Z3040 121),Z4070⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1166 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3613⟩,⟨(R u1 Z408 1),(R u92 Z1425 92),Z2486,Z3886⟩,⟨(R Z692 u16 16),(R (R Z1628 u28 28) u64 64),Z2799,Z4008⟩,⟨Z959,(R u37 Z1908 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4090⟩⟩,⟨⟨(R u65 Z127 65),Z1202,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3661⟩,⟨Z495,Z1500,(R (R Z2615 u49 49) u59 59),Z3942⟩,⟨Z763,(R u101 (R u65 Z1703 65) 101),Z2869,Z4029⟩,⟨Z1008,(R u37 Z1970 37),Z3323,Z4124⟩⟩,⟨⟨Z173,Z1226,(R u63 Z2388 63),Z3760⟩,⟨(R u12 Z522 12),Z1543,Z2654,(R Z3964 u26 26)⟩,⟨Z819,(R u36 Z1775 36),Z2908,Z4050⟩,⟨(R u85 Z1066 85),(R u36 Z2017 36),Z3432,(R Z4144 u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1129,(R u121 Z2100 121),Z3522⟩,⟨(R Z349 u69 69),Z1341,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3858⟩,⟨Z647,(R u63 Z1573 63),(R u101 (R u85 Z2745 85) 101),Z3987⟩,⟨Z929,(R u101 Z1889 101),(R u121 Z3138 121),Z4074⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1171 85),Z2201,Z3619⟩,⟨(R u65 Z437 65),(R (R u92 (R Z1445 u76 76) 92) u124 124),Z2579,Z3900⟩,⟨Z703,(R u92 Z1637 92),(R u63 Z2811 63),(R Z4014 u62 62)⟩,⟨Z968,(R u101 Z1932 101),Z3304,Z4095⟩⟩,⟨⟨Z139,Z1213,(R u37 Z2278 37),Z3668⟩,⟨Z505,Z1527,Z2627,Z3946⟩,⟨Z773,Z1755,(R Z2881 u64 64),(R Z4035 u26 26)⟩,⟨(R Z1015 u28 28),(R u101 Z1985 101),Z3328,Z4128⟩⟩,⟨⟨Z284,Z1230,(R u63 Z2394 63),Z3784⟩,⟨Z550,Z1547,(R u60 (R u36 Z2664 36) 60),Z3968⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,(R u121 Z2935 121),Z4055⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2025,Z3439,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4159 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),Z2045,Z3495⟩,⟨Z293,(R u121 Z1274 121),Z2409,Z3817⟩,⟨Z557,(R u63 Z1557 63),Z2677,Z3974⟩,⟨Z883,(R u36 Z1822 36),(R u121 Z2940 121),Z4060⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1142 21),Z2158,Z3546⟩,⟨Z400,(R (R Z1366 u28 28) u59 59),Z2478,Z3864⟩,⟨(R Z665 u69 69),Z1587,Z2791,Z3998⟩,⟨Z941,(R u101 Z1896 101),Z3199,Z4083⟩⟩,⟨⟨(R u1 Z102 1),Z1191,Z2217,Z3645⟩,⟨Z455,(R u85 Z1481 85),(R Z2589 u122 122),(R Z3907 u42 42)⟩,⟨Z724,(R u92 Z1651 92),Z2838,Z4021⟩,⟨Z980,(R Z1957 u110 110),(R (R Z3313 u124 124) u127 127),(R Z4115 u42 42)⟩⟩,⟨⟨(R u12 Z152 12),Z1218,(R Z2325 u110 110),Z3721⟩,⟨(R u12 Z515 12),Z1536,Z2643,Z3952⟩,⟨Z806,(R Z1761 u100 100),Z2893,(R Z4041 u26 26)⟩,⟨(R u21 Z1044 21),(R u101 Z1996 101),Z3341,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),Z2052,Z3505⟩,⟨Z331,Z1319,Z2417,Z3823⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1561,(R (R Z2698 u100 100) u124 124),(R Z3979 u62 62)⟩,⟨Z920,(R u36 Z1837 36),(R u121 Z2944 121),Z4066⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1157 85),(R (R Z2168 u110 110) u122 122),Z3578⟩,⟨Z404,Z1393,(R Z2483 u110 110),Z3881⟩,⟨(R Z670 u69 69),(R Z1603 u127 127),Z2796,Z4003⟩,⟨Z946,Z1905,(R (R Z3209 u110 110) u122 122),(R Z4087 u50 50)⟩⟩,⟨⟨(R u65 Z117 65),Z1199,Z2221,Z3656⟩,⟨(R (R Z484 u26 26) u42 42),(R u85 Z1490 85),Z2594,Z3914⟩,⟨Z751,(R u37 (R u1 Z1672 1) 37),(R Z2854 u127 127),(R Z4026 u50 50)⟩,⟨Z985,(R u37 Z1961 37),Z3319,(R Z4119 u42 42)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1223,Z2382,Z3752⟩,⟨(R u12 Z519 12),Z1540,Z2647,(R Z3959 u62 62)⟩,⟨Z813,(R u36 Z1771 36),Z2903,(R Z4045 u26 26)⟩,⟨(R u85 Z1062 85),Z2009,Z3417,(R Z4141 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1110 85),(R Z2060 u100 100),Z3517⟩,⟨Z343,(R u92 Z1328 92),Z2435,Z3830⟩,⟨Z618,(R u63 Z1569 63),(R u37 (R u21 Z2716 21) 37),(R Z3984 u26 26)⟩,⟨Z924,(R (R u36 Z1843 36) u44 44),(R u121 Z3041 121),(R Z4071 u50 50)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1167 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3614⟩,⟨(R u1 Z411 1),(R u92 Z1431 92),(R Z2487 u110 110),Z3896⟩,⟨(R Z693 u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2802,Z4009⟩,⟨Z960,(R u37 Z1910 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4092⟩⟩,⟨⟨(R u65 Z128 65),Z1203,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3663⟩,⟨Z502,Z1503,(R (R Z2616 u49 49) u59 59),Z3943⟩,⟨Z764,(R u101 (R u65 Z1704 65) 101),Z2875,Z4030⟩,⟨(R Z1011 u28 28),(R u37 Z1971 37),Z3325,(R Z4125 u50 50)⟩⟩,⟨⟨Z179,Z1227,(R u63 Z2390 63),Z3762⟩,⟨Z530,Z1544,(R u60 (R u36 Z2655 36) 60),Z3965⟩,⟨Z823,Z1791,Z2909,Z4051⟩,⟨(R u85 Z1068 85),Z2019,Z3434,(R (R Z4146 u50 50) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),(R u121 Z2102 121),Z3524⟩,⟨(R Z352 u69 69),Z1358,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3860⟩,⟨Z648,Z1580,(R u101 (R u85 Z2746 85) 101),Z3988⟩,⟨Z930,(R u101 Z1890 101),(R u121 Z3150 121),Z4075⟩⟩,⟨⟨Z87,Z1180,Z2203,Z3620⟩,⟨(R u65 Z440 65),(R (R u92 (R Z1446 u76 76) 92) u124 124),Z2580,(R Z3901 u26 26)⟩,⟨(R Z719 u110 110),(R u92 Z1638 92),(R u63 Z2814 63),(R Z4017 u26 26)⟩,⟨Z969,(R u101 Z1934 101),Z3305,Z4096⟩⟩,⟨⟨Z141,Z1214,(R u101 Z2316 101),Z3670⟩,⟨(R Z506 u76 76),Z1529,Z2630,Z3947⟩,⟨Z774,Z1756,(R Z2884 u64 64),(R Z4036 u26 26)⟩,⟨(R u92 Z1017 92),(R u101 Z1986 101),Z3333,Z4129⟩⟩,⟨⟨Z286,Z1231,Z2395,Z3787⟩,⟨Z551,Z1550,(R u60 Z2665 60),(R Z3970 u42 42)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,(R u121 Z2936 121),Z4056⟩,⟨Z1076,(R u36 Z2028 36),Z3449,(R Z4152 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4163 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),Z2046,Z3496⟩,⟨(R Z298 u69 69),(R u121 Z1277 121),Z2412,Z3818⟩,⟨Z558,Z1558,Z2680,Z3975⟩,⟨Z895,(R u36 Z1824 36),(R u121 Z2941 121),Z4061⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1144 21),(R (R Z2164 u110 110) u122 122),Z3572⟩,⟨Z401,(R u92 Z1372 92),Z2479,Z3866⟩,⟨(R Z666 u69 69),Z1591,Z2792,Z4000⟩,⟨Z943,(R u101 Z1898 101),(R (R Z3205 u110 110) u122 122),Z4084⟩⟩,⟨⟨(R u1 Z103 1),Z1193,Z2218,Z3649⟩,⟨Z459,(R u85 Z1482 85),(R Z2591 u122 122),Z3908⟩,⟨(R Z746 u16 16),Z1656,Z2839,(R Z4023 u42 42)⟩,⟨Z981,Z1958,(R (R Z3315 u124 124) u127 127),(R (R Z4116 u42 42) u50 50)⟩⟩,⟨⟨(R u12 Z155 12),Z1220,Z2333,Z3722⟩,⟨(R u12 Z516 12),Z1537,Z2644,(R Z3953 u50 50)⟩,⟨Z807,(R Z1762 u100 100),Z2897,(R (R Z4042 u26 26) u50 50)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),Z3384,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1107 85),Z2053,Z3506⟩,⟨Z332,Z1320,Z2421,Z3825⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u63 Z1562 63),(R (R Z2699 u100 100) u124 124),Z3981⟩,⟨Z921,(R (R u36 Z1839 36) u44 44),(R (R u121 Z2945 121) u122 122),(R Z4068 u42 42)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1158 85),(R (R Z2169 u110 110) u122 122),Z3579⟩,⟨Z405,(R u92 Z1421 92),(R Z2484 u110 110),Z3883⟩,⟨Z671,Z1606,Z2797,Z4004⟩,⟨Z954,(R u37 Z1906 37),(R (R Z3210 u110 110) u122 122),(R Z4088 u50 50)⟩⟩,⟨⟨(R u65 Z118 65),Z1200,Z2222,Z3658⟩,⟨Z491,(R u85 Z1493 85),Z2601,(R Z3916 u62 62)⟩,⟨Z752,(R u101 (R u65 Z1692 65) 101),(R Z2856 u127 127),Z4027⟩,⟨Z989,(R u37 Z1962 37),Z3321,(R Z4120 u42 42)⟩⟩,⟨⟨(R u36 Z160 36),Z1224,Z2383,Z3756⟩,⟨(R u12 Z520 12),Z1541,(R u60 Z2652 60),Z3962⟩,⟨Z817,(R u36 Z1773 36),Z2906,(R Z4046 u26 26)⟩,⟨(R u85 Z1064 85),Z2011,Z3427,(R Z4142 u50 50)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1111 85),(R u121 Z2093 121),Z3519⟩,⟨Z345,Z1331,Z2437,Z3832⟩,⟨(R Z644 u5 5),(R u63 Z1571 63),(R u101 (R u85 Z2736 85) 101),Z3985⟩,⟨Z925,(R (R u36 Z1844 36) u44 44),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64),Z4072⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1168 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3616⟩,⟨(R u1 Z417 1),(R (R u92 (R Z1443 u76 76) 92) u124 124),(R u121 Z2516 121),Z3897⟩,⟨Z698,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2803,Z4010⟩,⟨Z962,(R u37 Z1911 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4093⟩⟩,⟨⟨(R u65 Z129 65),Z1205,(R (R (R Z2275 u76 76) u100 100) u124 124),Z3665⟩,⟨Z503,Z1514,(R (R Z2618 u49 49) u59 59),(R Z3944 u26 26)⟩,⟨Z771,Z1712,Z2878,(R Z4032 u62 62)⟩,⟨(R Z1013 u28 28),(R u37 Z1972 37),Z3326,Z4126⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1228,Z2391,Z3763⟩,⟨Z531,Z1545,(R u60 Z2656 60),Z3966⟩,⟨(R Z829 u76 76),Z1808,Z2910,Z4052⟩,⟨(R u85 Z1069 85),(R u36 Z2022 36),Z3436,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1131 21),(R u121 Z2106 121),Z3525⟩,⟨Z353,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3861⟩,⟨Z657,Z1582,Z2753,Z3991⟩,⟨Z932,(R u101 Z1891 101),(R Z3155 u127 127),(R Z4077 u62 62)⟩⟩,⟨⟨Z88,Z1182,Z2204,Z3632⟩,⟨(R u65 Z443 65),Z1447,Z2583,Z3902⟩,⟨(R Z720 u110 110),(R u92 Z1639 92),(R u63 Z2815 63),Z4018⟩,⟨Z971,(R u101 Z1937 101),Z3306,(R Z4099 u62 62)⟩⟩,⟨⟨(R u12 Z149 12),Z1215,(R u101 Z2317 101),Z3680⟩,⟨(R Z507 u76 76),Z1530,Z2639,Z3948⟩,⟨Z775,Z1757,(R Z2885 u64 64),(R Z4037 u26 26)⟩,⟨(R u92 Z1033 92),(R u101 Z1987 101),Z3335,(R Z4131 u62 62)⟩⟩,⟨⟨Z287,(R u121 Z1265 121),(R u63 Z2399 63),Z3789⟩,⟨Z554,Z1553,(R u36 Z2666 36),Z3971⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),(R u121 Z2937 121),(R Z4057 u50 50)⟩,⟨(R u21 Z1077 21),(R u36 Z2029 36),Z3458,Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
