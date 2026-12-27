import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2512676 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 140202833862871) (lf 141838207991812) (lf 141838207991812)) (node (lf 1384489) (lf 1126035161941164210) (lf 1384489) (lf 1384489)) (node (lf 1548461) (lf 1572928) (lf 1548461) (lf 1548461)) (lf 53331750412361)) (node (node (lf 40134925950983) (lf 61029808136231) (lf 40134925950983) (lf 40134925950983)) (node (lf 16040468655) (lf 8523726910) (lf 16040468655) (lf 16040468655)) (lf 140200551866551) (lf 14698602707)) (node (node (lf 5838659603) (lf 1941613) (lf 5838659603) (lf 5838659603)) (node (lf 12684927125) (lf 3211559) (lf 12684927125) (lf 12684927125)) (lf 56630687899719) (lf 14564384969)) (node (node (lf 11342749829) (lf 140203773452463) (lf 11342749829) (lf 11342749829)) (node (lf 12416639145) (lf 3342667) (lf 12416639145) (lf 12416639145)) (lf 8560262142083443769480) (lf 1810637))) (node (node (node (lf 10000343173) (lf 53332622934048) (lf 10000343173) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 16577781975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738356244535) (lf 1884262) (lf 35738356244535) (lf 35738356244535)) (lf 62128917192781)) (node (node (lf 110512261111943) (lf 9076870068535266394278) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737416622121) (lf 140204578824383) (lf 35737416622121) (lf 35737416622121)) (lf 35738289143840) (lf 120960776290452)) (node (node (lf 118209782145159) (lf 16175177901) (lf 118209782145159) (lf 118209782145159)) (node (lf 103366039732372) (lf 3244331) (lf 103366039732372) (lf 103366039732372)) (lf 113812943986823) (lf 16846135515)) (node (node (lf 1351813) (lf 62129856716849) (lf 1351813) (lf 1351813)) (node (lf 16845889723) (lf 3309933) (lf 16845889723) (lf 16845889723)) (lf 6241787981) (lf 53332690034775))) (node (node (node (lf 2617319431) (lf 15906709669) (lf 2617319431) (lf 2617319431)) (node (lf 7315267629) (lf 2056411) (lf 7315267629) (lf 7315267629)) (node (lf 69823350956087) (lf 139652339056726) (lf 69823350956087) (lf 69823350956087)) (lf 123709085573321)) (node (node (lf 14161207443) (lf 9076870067985174806694) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 2089153) (lf 62126769446957) (lf 62126769446957)) (lf 13758963909) (lf 1761367)) (node (node (lf 6509830161) (lf 69826572574823) (lf 6509830161) (lf 6509830161)) (node (lf 4161200150) (lf 3178801) (lf 4161200150) (lf 4161200150)) (lf 127008023109831) (lf 53332555816989)) (node (node (lf 10847144912193109417990) (lf 62129655382064) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 35738222026781) (lf 3252619) (lf 35738222026781) (lf 35738222026781)) (lf 14832738501) (lf 6510338135))) (node (node (node (lf 11208302727) (lf 127558517031076) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 16846266557) (lf 1433647) (lf 1433647)) (lf 8523341883) (lf 132505178546321)) (node (node (lf 10537312389) (lf 132506789404841) (lf 10537312389) (lf 10537312389)) (node (lf 1532083) (lf 139654084690112) (lf 1532083) (lf 1532083)) (lf 13490495621) (lf 9076798002144061571222)) (node (node (lf 53330676293661) (lf 69826438291503) (lf 53330676293661) (lf 53330676293661)) (node (lf 9076626847213796245654) (lf 3162443) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8560262142083443769540) (lf 1810651)) (node (node (lf 127005875314855) (lf 2056371) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548475) (lf 85771570872336) (lf 1548475) (lf 1548475)) (lf 14966972615) (lf 69825364451415)))) (node (node (node (node (lf 1204359) (lf 140202699612375) (lf 1204359) (lf 1204359)) (node (lf 26391030841380) (lf 17114783975) (lf 26391030841380) (lf 26391030841380)) (node (lf 1548445) (lf 1638472) (lf 1548445) (lf 1548445)) (lf 62127843434569)) (node (node (lf 40134925950981) (lf 7382818854) (lf 40134925950981) (lf 40134925950981)) (node (lf 16040452263) (lf 8523595838) (lf 16040452263) (lf 16040452263)) (lf 140200551833775) (lf 14430134419)) (node (node (lf 5838921751) (lf 200118431744044) (lf 5838921751) (lf 5838921751)) (node (lf 103366442500260) (lf 3326247) (lf 103366442500260) (lf 103366442500260)) (lf 56630687948871) (lf 15101272265)) (node (node (lf 1384613) (lf 1144046262788341966) (lf 1384613) (lf 1384613)) (node (lf 12953526441) (lf 3178833) (lf 12953526441) (lf 12953526441)) (lf 8560262142083443753096) (lf 14832738461))) (node (node (node (lf 13221568645) (lf 53332622835744) (lf 13221568645) (lf 13221568645)) (node (lf 163831125229612) (lf 16577781943) (lf 163831125229612) (lf 163831125229612)) (node (lf 69823350956091) (lf 1966192) (lf 69823350956091) (lf 69823350956091)) (lf 62128917192777)) (node (node (lf 10134659219) (lf 8781695141208057757862) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 9408965512754617893054) (lf 62126769446959) (lf 62126769446959)) (lf 292768064666468384) (lf 118761350267028)) (node (node (lf 119859250954395) (lf 1941709) (lf 119859250954395) (lf 119859250954395)) (node (lf 103366442385556) (lf 3260715) (lf 103366442385556) (lf 103366442385556)) (lf 127008023060679) (lf 16846119067)) (node (node (lf 1368103) (lf 62129789829200) (lf 1368103) (lf 1368103)) (node (lf 12550824091) (lf 3342701) (lf 12550824091) (lf 12550824091)) (lf 6241755205) (lf 69825498701915))) (node (node (node (lf 2617434119) (lf 15906414757) (lf 2617434119) (lf 2617434119)) (node (lf 4094009381) (lf 2056379) (lf 4094009381) (lf 4094009381)) (lf 69823350956079) (lf 132505178595529)) (node (node (lf 7748434236364146507923) (lf 16175145191) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 1974497) (lf 62126769446953) (lf 62126769446953)) (lf 13758963909) (lf 6308945990)) (node (node (lf 6510092321) (lf 62129856897103) (lf 6510092321) (lf 6510092321)) (node (lf 7010591510958326464662) (lf 3277117) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 127008023044231) (lf 53332555702301)) (node (node (lf 100617059377319) (lf 2023651) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738221912093) (lf 3187075) (lf 35738221912093) (lf 35738221912093)) (lf 15906611405) (lf 69825498701903))) (node (node (node (lf 13355786375) (lf 129757540286628) (lf 13355786375) (lf 13355786375)) (node (lf 4228259887) (lf 137454792966332) (lf 4228259887) (lf 4228259887)) (lf 8523341879) (lf 1761491)) (node (node (lf 1286293) (lf 16175145161) (lf 1286293) (lf 1286293)) (node (lf 1466515) (lf 3195139) (lf 1466515) (lf 1466515)) (lf 1679557) (lf 9076770979996205891734)) (node (node (lf 1351717) (lf 13503584176538181550126) (lf 1351717) (lf 1351717)) (node (lf 9076653869361651826838) (lf 3244363) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7969930299079227113608) (lf 14832853149)) (node (node (lf 127004935774343) (lf 1859795) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559213) (lf 1277980) (lf 12953559213) (lf 12953559213)) (lf 16040714439) (lf 8523604055)))) (node (node (node (node (lf 9798992004) (lf 140202699579599) (lf 9798992004) (lf 9798992004)) (node (lf 26391030841352) (lf 17114783959) (lf 26391030841352) (lf 26391030841352)) (node (lf 12684992669) (lf 1753174) (lf 12684992669) (lf 12684992669)) (lf 62128917192783)) (node (node (lf 9740205138888510980100) (lf 131407143297191) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 69826371108926) (lf 16040583343) (lf 16040583343)) (lf 1581121) (lf 14161584277)) (node (node (lf 47832446984199) (lf 1974509) (lf 47832446984199) (lf 47832446984199)) (node (lf 103366442500244) (lf 3162411) (lf 103366442500244) (lf 103366442500244)) (lf 12027736546106405347334) (lf 123159866687688)) (node (node (lf 11342749829) (lf 1144046262788145326) (lf 11342749829) (lf 11342749829)) (node (lf 105565532897448) (lf 3277149) (lf 105565532897448) (lf 105565532897448)) (lf 181425459019852) (lf 1810589))) (node (node (node (lf 11074183301) (lf 53332488618016) (lf 11074183301) (lf 11074183301)) (node (lf 12483674284) (lf 16577650871) (lf 12483674284) (lf 12483674284)) (node (lf 35738356211759) (lf 2080894) (lf 35738356211759) (lf 35738356211759)) (lf 62128917192721)) (node (node (lf 10403094675) (lf 9076843046387410583718) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 2089201) (lf 35737416605737) (lf 35737416605737)) (lf 35738289045536) (lf 120960373522580)) (node (node (lf 4362346525) (lf 1941677) (lf 4362346525) (lf 4362346525)) (node (lf 1499191) (lf 3309867) (lf 1499191) (lf 1499191)) (lf 118210990497927) (lf 9224371956933029675162)) (node (node (lf 56628540203047) (lf 62129789829168) (lf 56628540203047) (lf 56628540203047)) (node (lf 16845856923) (lf 3285391) (lf 16845856923) (lf 16845856923)) (lf 7315628109) (lf 53332690001999))) (node (node (node (lf 4764917767) (lf 129757943185604) (lf 4764917767) (lf 4764917767)) (node (lf 7315365933) (lf 16846119099) (lf 7315365933) (lf 7315365933)) (lf 8523358271) (lf 123709085556937)) (node (node (lf 10537312403) (lf 15638257865) (lf 10537312403) (lf 10537312403)) (node (lf 91880723694654925561987088) (lf 1974465) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1646789) (lf 6308945942)) (node (node (lf 35736342732817) (lf 69826572574767) (lf 35736342732817) (lf 35736342732817)) (node (lf 9076653869361651925158) (lf 3350935) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 963883583378350214) (lf 1567303803656044572)) (node (node (lf 127005338443943) (lf 2023603) (lf 127005338443943) (lf 127005338443943)) (node (lf 1423171021246398492) (lf 3219847) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 7449747535) (lf 6510338127))) (node (node (node (lf 13355901063) (lf 129757942939812) (lf 13355901063) (lf 13355901063)) (node (lf 7449485359) (lf 2089087) (lf 7449485359) (lf 7449485359)) (lf 106115691405495) (lf 1794259)) (node (node (lf 1220741) (lf 16175145129) (lf 1220741) (lf 1220741)) (node (lf 12282388627) (lf 3350935) (lf 12282388627) (lf 12282388627)) (lf 1613957) (lf 9076798001593970114710)) (node (node (lf 11611218085) (lf 132507192058063) (lf 11611218085) (lf 11611218085)) (node (lf 9076653868811560468630) (lf 3260747) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8560226109437932765320) (lf 1843421)) (node (node (lf 127005875364007) (lf 1859763) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559197) (lf 1376296) (lf 12953559197) (lf 12953559197)) (lf 16040845519) (lf 123710025195735)))) (node (node (node (node (lf 2483101701) (lf 1843297) (lf 2483101701) (lf 2483101701)) (node (lf 26391030824968) (lf 17114783927) (lf 26391030824968) (lf 26391030824968)) (node (lf 1564735) (lf 1835104) (lf 1564735) (lf 1564735)) (lf 53331750395977)) (node (node (lf 92918464454791) (lf 9076870068535266394310) (lf 92918464454791) (lf 92918464454791)) (node (lf 1450033) (lf 140204578824415) (lf 1450033) (lf 1450033)) (lf 35738289143856) (lf 120960776290500)) (node (node (lf 118209782145171) (lf 16175177933) (lf 118209782145171) (lf 118209782145171)) (node (lf 101167016476820) (lf 3195179) (lf 101167016476820) (lf 101167016476820)) (lf 118211393167559) (lf 6376104027)) (node (node (lf 1417381) (lf 1974385) (lf 1417381) (lf 1417381)) (node (lf 4228358203) (lf 3318163) (lf 4228358203) (lf 4228358203)) (lf 14631420108) (lf 1826911))) (node (node (node (lf 13221666949) (lf 1892579) (lf 13221666949) (lf 13221666949)) (node (lf 4094042157) (lf 2089211) (lf 4094042157) (lf 4094042157)) (node (lf 4362592311) (lf 123155772080156) (lf 4362592311) (lf 4362592311)) (lf 101553901283135817486237712)) (node (node (lf 14161191059) (lf 9076870068535266164902) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 2089185) (lf 35737416605713) (lf 35737416605713)) (lf 35738154827808) (lf 120960776175764)) (node (node (lf 6509830173) (lf 1957999) (lf 6509830173) (lf 6509830173)) (node (lf 4161200166) (lf 3326251) (lf 4161200166) (lf 4161200166)) (lf 127007083520135) (lf 1810525)) (node (node (lf 10847144907794660253702) (lf 62129789599792) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1548349) (lf 3342703) (lf 1548349) (lf 1548349)) (lf 14832771277) (lf 69825498701911))) (node (node (node (lf 10134560903) (lf 129757943185572) (lf 10134560903) (lf 10134560903)) (node (lf 15906349229) (lf 16846266589) (lf 15906349229) (lf 15906349229)) (lf 69823216705591) (lf 132505178579145)) (node (node (lf 1220755) (lf 15638257833) (lf 1220755) (lf 1220755)) (node (lf 1499315) (lf 1843393) (lf 1499315) (lf 1499315)) (lf 13490495621) (lf 9076798002144061571270)) (node (node (lf 53328528777233) (lf 69826438291535) (lf 53328528777233) (lf 53328528777233)) (node (lf 9076653869361651925142) (lf 3227975) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 43985364631620) (lf 15101305051)) (node (node (lf 100616656707719) (lf 2056419) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559227) (lf 1179664) (lf 12953559227) (lf 12953559227)) (lf 16040730831) (lf 8523620447))) (node (node (node (lf 1122313) (lf 1892455) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 8523726942) (lf 7449600047) (lf 7449600047)) (lf 106115691372719) (lf 1728659)) (node (node (lf 1237015) (lf 15638012073) (lf 1237015) (lf 1237015)) (node (lf 12416491669) (lf 3227913) (lf 12416491669) (lf 12416491669)) (lf 1630279) (lf 15101272279)) (node (node (lf 11611218085) (lf 132507192058031) (lf 11611218085) (lf 11611218085)) (node (lf 12953526455) (lf 3293515) (lf 12953526455) (lf 12953526455)) (lf 8560262138234951729288) (lf 15101304989)) (node (node (lf 127005875298439) (lf 1728691) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581245) (lf 1490998) (lf 1581245) (lf 1581245)) (lf 1712209) (lf 123710025162959)))))
set_option maxRecDepth 65536 in
private def p2512676 : Prog := (q (q (q (q (q (q (q (q (w 0x6ca0a0c1410365 0x36a0a1c14303da 0x6da069c0d304ea 0x8a206dc285040a) (w 0x3220f6c27504fa 0xc4e13f81a500c6 0x4de01e81370355 0xc0418ac2b10619)) (q (w 0xc6609881a6862f 0x6ba18dc1110545 0x90414d431d8262 0xb9c16f431f839e) (w 0xc860458165059a 0xaf604582bd059d 0x35a167c19b0351 0x7940d44323850e))) (q (q (w 0xc9e03980d2864b 0x22a090c1210119 0x94415242cd859a 0xcae14680d88653) (w 0x33a18ec1e30639 0x4d410c432d8222 0xa5614a8280865f 0x232198c1150259)) (q (w 0x6ca199c0f90202 0x92c10a433583de 0xce05d80328497 0xbba14ac1a10529) (w 0x2dc0614337857a 0xcee03a808c8673 0x592164c2c90115 0x3dc04642db85b6)))) (q (q (q (w 0xcf6126821681ef 0x6ba19fc13d0431 0x66c0dc4341827a 0x3b407582808687) (w 0x3b607d80f681d7 0x23207bc251053d 0x6da07dc11d023e 0x68c0dd411d83fe)) (q (w 0xd1614680470347 0xc821a3c17b04c9 0x8a212bc25704b2 0x6fc1a14349841e) (w 0xd2e00d822c8687 0x4821a6c27d0185 0x53c0b041218246 0xd3e0ee81a88247))) (q (q (w 0x21a8c20f044d 0xb1404540018576 0xb16163808a8577 0x592045c2cb0115) (w 0xb740b242c785b2 0xb6616f81648597 0xaea0b2c2e102c9 0xbcc16342bb85e6)) (q (w 0x617a8000858f 0xafa162c2f50589 0xbc416b42bf85e2 0x22e176808a85af) (w 0xb62165c2ed0595 0xb5416142d985ce 0x43c02180d08587 0xb76145822c85ab))))) (q (q (q (q (w 0x4a216fc1210645 0x18406342e1822a 0x3600680c285cf 0xa8a176c24f04d9) (w 0x6240b242f183d6 0xc7c1384165830a 0x2cc09742f3841a 0xb64174824285eb)) (q (w 0xc7e0f5820885d3 0x21a191c0df0671 0x22c169401f803e 0x74418f408b81ea) (w 0x46c0fb82a481eb 0x36e0a380da85a7 0x35a0f0c1e10631 0x46415140d781be))) (q (q (w 0x7d60fa820a8233 0xc6604d809d0541 0x26e04d809d0549 0x32c06480b701c9) (w 0xaee15d82d0863f 0x63e0c782c705c5 0xb1e144814b036d 0x37e05b80df0189)) (q (w 0xb4602480470009 0xa8a171c0ff01bd 0x52c11343538216 0xd560cd81ac844f) (w 0x7cc1058175053d 0xa3405b80d686af 0xd6601e800481af 0x2a605480ad0599)))) (q (q (q (w 0x2b612f807d0451 0xa340a680490375 0x3f401d80de86b7 0x7040cd82c681bf) (w 0x7cc0f582d881fb 0x51e0a3816683d7 0x4da0f9c0370009 0xdc1ac42c78336)) (q (w 0xd7608880d086b3 0x2e0b0800b02b1 0x3120b0c0370355 0x6040fa400d801a) (w 0xd7e03980d483eb 0x59a1b0c203036d 0x114037436383ae 0xd960888128808b))) (q (q (w 0x82a00cc0190695 0x19c10b434b8316 0x66c0dd43678492 0x6be09a81ae86d3) (w 0x69a1b5c19b034d 0x6ba1b6c1c3026a 0x6fc16741af8386 0x69c00781a8859f)) (q (w 0x84e10981ac86df 0xa6a1b8c1350355 0x5e40dd437383ca 0x5c40d541798372) (w 0x14c10441718352 0x6dc00e81b88357 0x43c029812c8377 0xdde122821686eb)))))) (q (q (q (q (q (w 0xde60cd81c103c1 0x49a1bdc20f0431 0x6ec002437d8222 0xe06059826e86ff) (w 0xdaa1c1c0530251 0x6840dc436b826a 0xe1614680dc8373 0x3621c3c1dd034d)) (q (w 0x2dc063438980f2 0xe3607080630717 0xce0cf80370065 0x6460c8819502cd) (w 0x65614281a106c1 0xb9a0d0c1fb0369 0x70416342e7807a 0xd2603e8348858f))) (q (q (w 0xa8a1b0c0670679 0x7041b8411b8236 0x83c11342a38336 0xe3e0b481d4844f) (w 0xd3a1a4c28b0691 0xdaa1c8c19b037e 0x9cc117436b8382 0xac0d1422b8456)) (q (w 0x33e07380ce8347 0x83204ec09d0445 0x7c41884223839e 0x14417c422f83ee) (w 0x6fc1c34051809e 0x7e60fc829e84e7 0x82214fc27b0359 0xb9217cc20b02d2)))) (q (q (q (w 0xb961c782cb8596 0xc82113c235044d 0x56a057c18f015e 0xdbc004815b82de) (w 0xce2004c13102e2 0x54c116416f81c2 0xc461458388831f 0x512173c0e105cd)) (q (w 0xcc20a2c2db05ae 0x10c1ae42d7809a 0x3c016800485b7 0xb60cd8272801f) (w 0x9ce0ee819b06dd 0x30a198c0530695 0x24413540c384ea 0xafc164435d84de))) (q (q (w 0x44c08582cc857f 0xe601c83408217 0x9c2089c1750641 0x3cc0854095812a) (w 0x2a6054812d025e 0x8b2085c2af0619 0xb8c17f417580fe 0x91411d821c84e3)) (q (w 0xb2608682cc843b 0xdea190c2510701 0xd7a1a0c063046e 0xac4180435f8242) (w 0x5be031816e86df 0x4b2188c0b70621 0xc021bdc10d0156 0xb0c037427184e2))))) (q (q (q (q (w 0xb0e12a826c80df 0xc2a1c0c2b70601 0x5a40ab4387856a 0x17e02f833c82af) (w 0x6aa0b4c25f0451 0x17404641ab83e2 0x97e06280cb0172 0x8a2161c0ab0585)) (q (w 0x42416442ed85da 0xca608a83288593 0x4e609c80690431 0x23419d82610451) (w 0x4cc12542618506 0x92e14881668267 0x89a173c0b705cd 0x6fc13942278512))) (q (q (w 0xc46070831084e7 0x272056c28b0159 0x9fc109406d80da 0x27606282790536) (w 0x40c01d80cb03ca 0x7ee0fd8328818b 0x96a109c2770535 0xccc12f4279866e)) (q (w 0x9fe08a82a484bf 0x93c06e81070549 0xfc116822b04fa 0xa2c19a81b5027e) (w 0x44038427d83de 0xd40cf83248023 0x1c603e808c806b 0xc961078235065d)))) (q (q (q (w 0x1961078065067d 0xca607880f30599 0x6d2197c04d05f5 0x4ec0b34335807e) (w 0x8e403c827c866f 0xfe01f81a084fb 0x69a16bc0b305ad 0x6d219ec1d9033a)) (q (w 0x74c10640438086 0x2a20c3c18703a7 0x2a61ab80f505b2 0xc3a1c4c1ef0085) (w 0x27c136404d809a 0x4a405882c8861f 0x6240e940b1825e 0x62616581d4825f))) (q (q (w 0xc5a0e9c2b50601 0xd4c05441d583de 0xad61ab830c8153 0x2a602c81ef0151) (w 0x6cc0da80150289 0x62c0c2831701ee 0x824105830b03a2 0x62c185414583aa)) (q (w 0x5720eac1d30416 0xc9411a805b003e 0xc0c184801f826a 0x75418580f704d2) (w 0xb940fc81b3027e 0x82c0bf831706ae 0xbf40e981450412 0x7c417c414583e2))))))) (q (q (q (q (q (q (w 0x37c17f4145828a 0x514027804305f6 0xc040d882b1045e 0x7a40e882088087) (w 0xaf4174830e809f 0x61409680f301e2 0x82c05982f502ca 0x2a418640df85f2)) (q (w 0xbe418582ad05fa 0xbf2054c1f10086 0x2a40f8804f01be 0x1fc115404f8086) (w 0xad40c440a98466 0x2a400240df85f2 0xe4184824f05fe 0x5040fc831b006a))) (q (q (w 0x714181830d05f6 0x4fc0e782070362 0xd610480df0366 0x9dc14f80c10535) (w 0x4d411d821d042a 0x73c1568245006a 0x10c027830b0412 0x24c15f8024806b)) (q (w 0x8840428083000e 0x4fc181801f0612 0x90400a826d013e 0x39c14d81b50366) (w 0x2cc17a812d01de 0x63415c828f05fa 0x5fc01a82670696 0x81c104820b039e)))) (q (q (q (w 0x14c0f88043024a 0xdec19440078086 0x5609782d90162 0xc3200fc2d506dd) (w 0x5ba00fc01f0712 0xbfc003830101fe 0xd7c1994025803e 0xa1c05b80e10202)) (q (w 0x7c17f800702de 0x1dc0f9825e806b 0xb9c07080d3064e 0x3cc0954039807e) (w 0x82c17c80af04ae 0xbc4152814304b2 0xd4c0a08039020e 0x38406282fb004a))) (q (q (w 0xc3400f82ff000e 0x9f41844039806a 0xbfc003830b0072 0xe601a830d003e) (w 0x3dc18483350621 0x1c01a830d0072 0x14c0f8801f05fe 0xc4c1404007804a)) (q (w 0xa0c13080f90172 0x1c183401f851e 0x1a012c2b3000f 0x6c0ac40358702) (w 0x42c003401b82c6 0xe40fd830a8073 0x961848035004a 0xfe196804501a1))))) (q (q (q (q (w 0xbea021c0b306f9 0x42c17e830b05ae 0xfa027c03b008b 0x27418f403f8222) (w 0x24e09e821a810b 0xbf401c80430615 0x1c07782b3006a 0x77406680e5010a)) (q (w 0xe60038035024a 0x112021c0690125 0x1c01a81030566 0x402081a0808b) (w 0x87c04c80110582 0x90410882ec8003 0x404682930536 0x20c011802100d6))) (q (q (w 0xbfc059828b010e 0x94107830b0216 0xbf402d81dd0566 0xe4022831f00ce) (w 0x60038035024a 0xd400082b3009d 0x222000c303000e 0x23400c81ed0142)) (q (w 0xb6c18640118676 0x44002402185fe 0x4613a80bb0172 0x7c01a838d0041) (w 0x411b805f0682 0xa02011c025041e 0x85c14c80210516 0x8dc02f80630022)))) (q (q (q (w 0x9c0444011841e 0x49c02a80a705ee 0xb0401f40218252 0x8407980f1058a) (w 0xc3417d81110586 0x87c03180810616 0x5bc17f807b046e 0xec0d280050022)) (q (w 0xacc00f8023006e 0x9041a0805f00ca 0x8dc1078063042e 0xd401280070002) (w 0x6440a781588003 0x6bc19e8037000a 0x1a400381dd0386 0x41928135046a))) (q (q (w 0x9741a84001804a 0x460008304800f 0x8c2005c00b0009 0xae200fc20f00e2) (w 0xb3a010c29b051e 0x43c1c140238076 0xaf41758242804b 0xd60b58156804f)) (q (w 0xd9201cc1110541 0xaec05a403f80b2 0x11608b82a08083 0xd0a027c25105a5) (w 0x77c01140558402 0xa040e581668047 0x3aa02dc20f02a2 0x1a02fc033033e)))))) (q (q (q (q (q (w 0x91c10a400782a2 0xa240a8811c80cb 0x1c60cf816080d7 0x6a2040c1fd0371) (w 0xa24003408383b6 0x2160fb827e800f 0x83c11a80a30459 0x98c13282890296)) (q (w 0x1e1198006810f 0xa3405e804701b1 0x69c00781cc8113 0x24e047812c801f) (w 0x99204cc13d06a9 0x53c0ba409d814a 0x29406e409f8516 0x286145807d0692))) (q (q (w 0xa2c0cf82930501 0x232051c0b7041e 0x28c107807d06c2 0x85c124809c80fb) (w 0xa0404680bf0552 0xbc05080dd01b2 0x5ec05180b70056 0x83c03e822905ba)) (q (w 0x25c064402f8516 0x92a04bc067042e 0xc40aa82810266 0x25c04680a1008e) (w 0xb74114817b005e 0xa2c00180a300fa 0x59a001c0b7041e 0xa040ce833700ca)))) (q (q (q (w 0x55400e80dd01d2 0xd9c04680b7044a 0x974145820f015a 0x1fc0348004805f) (w 0x19619f80048063 0x8b4018c07f0062 0xa2c1078003005e 0x140348064805f)) (q (w 0x83c018822880cb 0x862018c28b0006 0xa040338097034a 0x3741a382a90242) (w 0x1fc16e801d0142 0xc05b820f00ca 0x1200ec0310516 0xbc04f80698272))) (q (q (w 0xc1078031003a 0x83c0018064803b 0xa2c0a981748007 0xe107801d0006) (w 0x10c0e4817302cd 0x78c025401d8132 0x72c017c13b035a 0x11c019805f00b6)) (q (w 0xd64140801d000a 0x440a981510336 0x7605b820f0516 0xbe0e5819b005d) (w 0x93417181e50041 0x5f400f804b020a 0x72c0df802f02ce 0xcc02f8345037a))))) (q (q (q (q (w 0x740018233008e 0x83c05b819b0502 0xa5c021401f8516 0xa9c04e402f8132) (w 0x6f4118838502fa 0xc6145804900fe 0x7a017c03d005d 0xc40178005006e)) (q (w 0x83c145819b0502 0x740018233016e 0x19c19140038022 0xbd2008c0fb01da) (w 0xa1402a401d81de 0x4608f8010803f 0x6ea017c0e701a1 0xdb2018c2850402))) (q (q (w 0xcaa019c19d03ae 0x6041054043816e 0x9bc0488040808f 0x23c089404184d6) (w 0xbc408c82f90416 0x4b417080850136 0xd9a025c11500a6 0x56202ac20f0466)) (q (w 0x674041405b8292 0x6600c812280bf 0xa440ec800f0351 0x19619b81a6801f) (w 0x12025c1f70095 0x66c0b880090346 0x69c00b815a8013 0x59c1b481310012)))) (q (q (q (w 0x66c0e080db050a 0x9ba004c1c1032a 0x19200bc2550632 0xdfa032c1bf0336) (w 0x66c139834f0056 0x6fc00f8201050a 0xae0ee836a803f 0xb40bc8081066d)) (q (w 0x832016c19b037e 0x16a028c30700a2 0x1a402dc1670326 0xc741b8805f04f6) (w 0x4d4038823b0076 0x4d403880048077 0x16c0cb801a80bf 0x4e413d813680b7))) (q (q (w 0x4d402d805e80cf 0x14202dc23b00ce 0x73c019803b02fe 0x19c002801b0332) (w 0x4d40d380710476 0xc1a00dc05b033a 0xc12019c01b0386 0x70401981cf0356)) (q (w 0x99c1c383010036 0xa7c12282148037 0xce09a823b0036 0x87410a80c10425) (w 0x6c11d8135048a 0xb4406b401b8066 0xa8c16381f28067 0x51c101800e8077)))))))) (q (q (q (q (q (w 0x260f08009029a 0x4a2028c18304d5 0x44019405b8126 0xce03182fc8023) (w 0x66c1bc800f028d 0x14c183400f829a 0x136029804c80bf 0x17c00080230609)) (q (w 0x17417e4023865e 0x17611e82fc80a7 0xbf2031c23705f9 0x8e417e4067847e) (w 0x1c607182fc80d3 0xbf2014c02905f9 0x38417e406180c2 0x1ce03982fc80fb))) (q (q (w 0xbf203ac07505f9 0x1e417e407b80f6 0x1de03b82fc80f3 0x1fe02e80330431) (w 0x2a028c25300a1 0x83c04381770032 0x52c1448227046a 0x66019838a8017)) (q (w 0x1a6034807502d1 0xd640d4817106c5 0x14e029833880eb 0x10a030c061018d) (w 0x12603e80770092 0x14e03e810100a5 0x9a03bc08f0129 0x93c135835d02da)))) (q (q (q (w 0x41c084810d0556 0x1cc199402783ce 0x48416880d5001a 0x2dc03e805305be) (w 0x2e414a400d850a 0xd411080ce80a7 0x9ac00a81890116 0x2ac010824100a2)) (q (w 0x4a402d812d01de 0x8340e781c7004e 0x17c0c5828f0696 0xbfc142830b0612) (w 0x9e0368328802b 0xc0418380150605 0x7040cd8008802b 0x182004c00d002a))) (q (q (w 0x3616880b700fa 0xa7418a82af0011 0xbbc009806e8013 0x9e412d802f019e) (w 0x2ac010824104d6 0xdd40fa80ef00ee 0x62c180805f004a 0x17c111830b060e)) (q (w 0xc1c185818b0602 0x87c14e830305fe 0xa7418a800901fa 0x1401e800c8027) (w 0x1f402480890086 0x1ac03a400580f2 0x360cd81bf0062 0x4a00ac07b031d))))) (q (q (q (q (w 0xab40048005001a 0x8c00e82f2800b 0xc5c147818b0166 0xab4002829d0616) (w 0x3c0db40058606 0x66c14280050382 0xc2a002c01f060e 0xac418383010662)) (q (w 0x1410081e7055a 0x59c1bc83028013 0x2400282050406 0x26025830d000b) (w 0x192006c18b0641 0xc0a007c1fd03fe 0x7dc08d40138036 0x9cc168802c8037))) (q (q (w 0x11c16c401d851a 0x7e0c380f503d6 0x240e9402180b2 0x7e02b801e8013) (w 0x232011c10306e5 0x1a403f833700a6 0xa241078055000e 0x534014815e800f)) (q (w 0x4d401d81c100ce 0xfc013812c804b 0x74c088804d0042 0xc2413b802305f6) (w 0x1740038377060e 0xc3401982b3048a 0xc140128303000a 0x94401c40078002)))) (q (q (q (w 0xc1400282b88043 0xa2418440238002 0xd6400780210376 0x8c1c881dd037e) (w 0x14186819b0602 0x3e1858001060a 0xd74166801f0081 0x62c1288017008a)) (q (w 0xc240318014802f 0x30c1ac82fb002e 0xc1c06580c5069a 0x49415b80ff00e2) (w 0xcc003830b001e 0x941818005061a 0x62003c001060a 0xbfc03e804906b2))) (q (q (w 0x1e0008305000e 0xdc005804f0611 0xa8c0e0830b060e 0xc3418180130056) (w 0x7041ad400b800a 0x66c18182ff0076 0x4601e80108027 0xc32005c00b0025)) (q (w 0x9c2009c0050036 0xc2c00683010022 0xbfc00183090012 0xc34003800b0026) (w 0x3c17f4003800a 0xc1c15b801d0566 0x83050006 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2512676 : (runProg 5 (evenMask 217) (s2512676,get4 s2512676 0) p2512676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  intro h12 h15 h28 h44 h52 h58 h59 h60 h64 h76 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u90 := (R (R (R Z3923 u12 12) u26 26) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u106 := (R (R (R Z3929 u12 12) u42 42) u76 76)
  have u114 := (R (R (R Z3932 u12 12) u50 50) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u126 := (R (R (R Z3938 u12 12) u62 62) u76 76)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2512676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2414,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z989,(R (R u121 Z2945 121) u122 122),Z989,Z989⟩,⟨(R u126 (R u90 Z1544 90) 126),(R (R Z3925 u12 12) u76 76),(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩,Z2016⟩,⟨⟨Z151,Z2613,Z151,Z151⟩,⟨(R u85 Z1159 85),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z1592,(R u121 Z2102 121)⟩,⟨⟨(R u15 Z525 15),Z2753,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1331 90),Z3500,(R u90 Z1331 90),(R u90 Z1331 90)⟩,Z1773,(R u106 Z2251 106)⟩,⟨⟨(R u90 Z923 90),Z2850,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u90 Z1422 90),Z3670,(R u90 Z1422 90),(R u90 Z1422 90)⟩,Z1869,(R u126 (R u106 Z2372 106) 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R u121 Z3039 121),Z1038,Z1038⟩,⟨Z1554,(R (R Z3933 u12 12) u76 76),Z1554,Z1554⟩,Z2025⟩,⟨⟨Z177,Z2642,Z177,Z177⟩,⟨Z1187,Z3252,Z1187,Z1187⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R u106 Z2166 106) u122 122)⟩,⟨⟨Z558,(R u114 Z2792 114),Z558,Z558⟩,⟨(R (R u90 Z1339 90) u122 122),Z3521,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,Z1798,(R u101 Z2310 101)⟩,⟨⟨(R u114 (R u90 Z929 90) 114),Z2869,(R u114 (R u90 Z929 90) 114),(R u114 (R u90 Z929 90) 114)⟩,⟨(R u85 Z1488 85),Z3816,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u37 Z1907 37),Z2383⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u114 Z2580 114),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1080 21),(R u126 (R u121 Z3137 121) 126),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1560,Z4132,Z1560,Z1560⟩,Z2042⟩,⟨⟨(R u65 Z447 65),Z2646,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1197,(R u128 (R u126 Z3294 126) 128),Z1197,Z1197⟩,(R u106 Z1749 106),Z2170⟩,⟨⟨(R u15 Z786 15),Z2811,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z3545,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩,Z1808,Z2333⟩,⟨⟨(R Z962 u17 17),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1503,Z3854,Z1503,Z1503⟩,(R u101 Z1936 101),(R u15 Z2389 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u114 Z2591 114) u122 122),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R u126 Z3193 126),Z1129,Z1129⟩,(R u15 Z1569 15),Z2056⟩,⟨⟨(R u106 Z503 106),Z2680,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u128 (R Z3315 u124 124) 128),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u114 Z1754 114),Z2219⟩,⟨⟨Z793,Z2824,Z793,Z793⟩,⟨Z1391,Z3661,Z1391,Z1391⟩,Z1865,(R u126 (R u106 Z2361 106) 126)⟩,⟨⟨Z971,(R u121 Z2941 121),Z971,Z971⟩,⟨(R u126 (R u90 Z1533 90) 126),Z3896,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,(R u101 Z1995 101),Z2394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2420,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z3036 121),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u126 (R u90 Z1545 90) 126),(R (R Z3928 u12 12) u76 76),(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩,Z2017⟩,⟨⟨Z157,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z157,Z157⟩,⟨(R u85 Z1168 85),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z1597,(R u121 Z2106 121)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z2778 u50 50) u53 53) u62 62),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u90 Z1336 90) u122 122),Z3506,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,Z1782,(R u106 Z2260 106)⟩,⟨⟨(R u114 (R u90 Z924 90) 114),(R Z2853 u117 117),(R u114 (R u90 Z924 90) 114),(R u114 (R u90 Z924 90) 114)⟩,⟨(R u90 Z1431 90),Z3689,(R u90 Z1431 90),(R u90 Z1431 90)⟩,Z1870,(R u106 Z2373 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z3040 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1557,(R (R Z3936 u12 12) u76 76),Z1557,Z1557⟩,Z2028⟩,⟨⟨(R u65 Z434 65),Z2643,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1191,Z3263,Z1191,Z1191⟩,(R (R Z1630 u64 64) u160 160),(R (R u106 Z2167 106) u122 122)⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R u126 (R u114 Z2796 114) 126),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,⟨(R (R u90 Z1340 90) u122 122),Z3522,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,Z1799,(R u101 Z2322 101)⟩,⟨⟨Z936,(R (R (R Z2880 u52 52) u64 64) u184 184),Z936,Z936⟩,⟨(R u85 Z1490 85),Z3817,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u37 Z1910 37),Z2385⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u114 Z2586 114),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1081 21),(R u126 (R u121 Z3138 121) 126),(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1562,Z2043⟩,⟨⟨Z455,(R u114 Z2674 114),Z455,Z455⟩,⟨Z1200,(R u128 (R u126 Z3304 126) 128),Z1200,Z1200⟩,(R u114 Z1750 114),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u15 Z787 15),Z2812,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1388,Z3602,Z1388,Z1388⟩,Z1811,Z2344⟩,⟨⟨Z967,(R u121 Z2936 121),Z967,Z967⟩,⟨Z1514,Z3866,Z1514,Z1514⟩,(R u101 Z1939 101),Z2390⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u114 Z2592 114) u122 122),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1131 21),(R u126 (R Z3209 u122 122) 126),(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u15 Z1572 15),(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R u114 Z2685 114),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z3319,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u114 (R u106 Z1755 106) 114),Z2220⟩,⟨⟨Z883,(R Z2832 u53 53),Z883,Z883⟩,⟨Z1392,Z3665,Z1392,Z1392⟩,Z1866,(R u106 Z2362 106)⟩,⟨⟨Z972,(R u121 Z2942 121),Z972,Z972⟩,⟨(R u90 Z1537 90),(R (R Z3918 u12 12) u76 76),(R u90 Z1537 90),(R u90 Z1537 90)⟩,(R u101 Z1996 101),(R u15 Z2401 15)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2425,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u121 Z3037 121),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u126 Z1546 126),(R (R Z3930 u12 12) u76 76),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2019⟩,⟨⟨(R Z163 u12 12),Z2639,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u85 Z1170 85),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z1606,(R u106 Z2152 106)⟩,⟨⟨Z532,(R u126 (R u114 Z2790 114) 126),Z532,Z532⟩,⟨(R (R u90 Z1337 90) u122 122),Z3517,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,(R Z1788 u33 33),(R (R Z2274 u76 76) u124 124)⟩,⟨⟨(R u114 Z925 114),(R Z2856 u117 117),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R (R Z1445 u76 76) u124 124),Z3746,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u126 (R u106 Z2374 106) 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z3041 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1558,(R (R Z3939 u12 12) u76 76),Z1558,Z1558⟩,Z2031⟩,⟨⟨(R u65 Z437 65),Z2644,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1193,(R u128 (R u126 Z3292 126) 128),Z1193,Z1193⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R u106 Z2168 106) u122 122)⟩,⟨⟨(R u15 Z780 15),(R u126 (R u114 Z2797 114) 126),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1341,Z3524,Z1341,Z1341⟩,Z1800,Z2325⟩,⟨⟨Z954,(R (R (R Z2881 u52 52) u64 64) u184 184),Z954,Z954⟩,⟨(R u85 Z1493 85),Z3823,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u37 Z1913 37),Z2387⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u114 Z2588 114) u122 122),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1085 21),(R u121 Z3150 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u15 Z1563 15),Z2048⟩,⟨⟨(R u106 Z492 106),(R u114 Z2676 114),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1203,(R u128 (R u126 Z3305 126) 128),Z1203,Z1203⟩,(R u114 (R u106 Z1752 106) 114),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨Z791,Z2815,Z791,Z791⟩,⟨Z1389,Z3613,Z1389,Z1389⟩,(R Z1813 u97 97),(R (R Z2354 u42 42) u62 62)⟩,⟨⟨Z969,(R u121 Z2938 121),Z969,Z969⟩,⟨(R (R Z1525 u26 26) u62 62),Z3868,(R (R Z1525 u26 26) u62 62),(R (R Z1525 u26 26) u62 62)⟩,(R u37 Z1961 37),(R u15 Z2391 15)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R u114 Z2593 114) u122 122),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1133 21),Z3211,(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z1580,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R u114 Z2686 114),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u121 Z1277 121),Z3328,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u114 (R u106 Z1758 106) 114),Z2222⟩,⟨⟨(R u90 Z920 90),Z2838,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1393,Z3666,Z1393,Z1393⟩,Z1867,(R u126 (R u106 Z2367 106) 126)⟩,⟨⟨Z980,(R u121 Z2943 121),Z980,Z980⟩,⟨(R u90 Z1538 90),(R (R Z3922 u12 12) u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u101 Z1998 101),Z2409⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2435,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u121 Z3038 121),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1553,(R (R Z3931 u12 12) u76 76),Z1553,Z1553⟩,Z2022⟩,⟨⟨Z173,Z2641,Z173,Z173⟩,⟨Z1182,Z3251,Z1182,Z1182⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R u106 Z2164 106) u122 122)⟩,⟨⟨Z554,(R u114 Z2791 114),Z554,Z554⟩,⟨(R (R u90 Z1338 90) u122 122),Z3519,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,Z1796,(R u37 Z2278 37)⟩,⟨⟨(R u114 (R u90 Z927 90) 114),Z2859,(R u114 (R u90 Z927 90) 114),(R u114 (R u90 Z927 90) 114)⟩,⟨(R u21 Z1449 21),Z3756,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2382⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 (R u114 Z2516 114) 121),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1078 21),(R u126 (R u121 Z3132 121) 126),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u15 Z1559 15),Z3952,(R u15 Z1559 15),(R u15 Z1559 15)⟩,Z2034⟩,⟨⟨(R u65 Z441 65),Z2645,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1196,(R u128 (R u126 Z3293 126) 128),Z1196,Z1196⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R u106 Z2169 106) u122 122)⟩,⟨⟨(R u15 Z781 15),Z2806,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z3525,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩,Z1801,Z2329⟩,⟨⟨(R Z959 u17 17),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1500,Z3825,Z1500,Z1500⟩,(R u101 Z1933 101),Z2388⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u114 Z2589 114) u122 122),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1111 85),(R u126 Z3192 126),(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z1566,Z2049⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R u114 Z2677 114),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u128 (R u126 Z3306 126) 128),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u106 Z1753 106),Z2217⟩,⟨⟨Z792,Z2823,Z792,Z792⟩,⟨Z1390,Z3645,Z1390,Z1390⟩,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u106 Z2356 106)⟩,⟨⟨Z970,(R u121 Z2939 121),Z970,Z970⟩,⟨(R u90 Z1527 90),(R (R Z3895 u12 12) u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u101 Z1987 101),(R u15 Z2392 15)⟩⟩,⟨⟨⟨Z141,Z2594,Z141,Z141⟩,⟨(R u21 Z1144 21),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z1584,(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨Z512,(R u114 Z2689 114),Z512,Z512⟩,⟨(R u90 Z1328 90),Z3353,(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z1765,(R u106 Z2250 106)⟩,⟨⟨(R u114 Z922 114),Z2839,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u90 Z1421 90),Z3668,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z1868,(R u106 Z2368 106)⟩,⟨⟨Z982,(R u121 Z2944 121),Z982,Z982⟩,⟨(R u126 (R u90 Z1539 90) 126),(R (R Z3924 u12 12) u76 76),(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩,Z2011,Z2413⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2512676 ok2512676)
