import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2735402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771828248) (lf 57349) (lf 57349)) (lf 122606218076311) (lf 34638307647519) (lf 52232641437727)) (node (node (lf 79791760533807327459983364) (lf 126455917625396) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1351717) (lf 117111747289221) (lf 16644907238)) (node (node (lf 29139004465157) (lf 16913170556) (lf 29139004465157) (lf 29139004465157)) (lf 4228259887) (lf 14027432133) (lf 140754603065566)) (node (lf 18143619768341) (lf 106115288719541) (lf 423386199232135190) (lf 3293509))) (node (node (node (lf 2483101701) (lf 10469859356) (lf 2483101701) (lf 2483101701)) (lf 35736342749213) (lf 140200551866527) (lf 122609976598687)) (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 6912598055) (lf 127007486189767) (lf 68726792429613)) (node (node (lf 117108525670533) (lf 15435874404) (lf 117108525670533) (lf 117108525670533)) (lf 16040452239) (lf 14027448519) (lf 3187075)) (node (lf 828750302635278472) (lf 4228341811) (lf 66526963769369) (lf 3277149))) (node (node (node (lf 1006706695) (lf 10604077086) (lf 1006706695) (lf 1006706695)) (lf 53330676293657) (lf 106115691421873) (lf 141302345474257)) (node (node (lf 927828394321764486) (lf 1736771) (lf 927828394321764486) (lf 927828394321764486)) (lf 2550431752) (lf 396360752573218824) (lf 7382859856)) (node (node (lf 47832447000599) (lf 17047683192) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783057) (lf 53331750395977) (lf 3277079)) (node (lf 1286173) (lf 68723839311925) (lf 68725718605853) (lf 3187075))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 106113677893785) (lf 9445602264933327044768) (lf 56631493189671)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 1794253) (lf 2072757)) (node (lf 118208171548823) (lf 32988905898004) (lf 1008921229322191048) (lf 3244331)) (node (lf 1302559) (lf 106115557138589) (lf 123709890863261) (lf 138548129792016)))) (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (lf 105014031999119) (lf 11732412989545260630046) (lf 140202833862875)) (node (node (lf 84122371432581) (lf 138550545711156) (lf 84122371432581) (lf 84122371432581)) (lf 6778429477) (lf 47834058006599) (lf 909419)) (node (node (lf 99516071190675) (lf 126458199326806) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 13758931085) (lf 140203706269886)) (node (lf 396334361072549908) (lf 136902151184567) (lf 14899929238) (lf 3293511))) (node (node (node (lf 4630814725) (lf 17046929436) (lf 4630814725) (lf 4630814725)) (lf 53328528793625) (lf 140200551768223) (lf 8265145767599913156766)) (node (node (lf 112710479093893) (lf 109964048269376) (lf 112710479093893) (lf 112710479093893)) (lf 56628540137479) (lf 127008023109831) (lf 1957999)) (node (node (lf 7822122132367603810436) (lf 16912449636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719377) (lf 14966972615) (lf 3260675)) (node (lf 10404369013426501148690) (lf 12685107355) (lf 6241869907) (lf 3318163))) (node (node (node (lf 2617434119) (lf 12080930868) (lf 2617434119) (lf 2617434119)) (lf 87046201075363972919820304) (lf 141300197744825) (lf 1153045214564941984)) (node (node (lf 2951695242168969052168) (lf 15033983072) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 483375) (lf 1044949476249747652) (lf 7248412720)) (node (lf 30238650327047) (lf 3691421747) (lf 6510223433) (lf 3211553)) (node (lf 3394471143134332141580) (lf 33538661785629) (lf 68725718491165) (lf 86871082516496))) (node (node (node (lf 1140924423) (lf 16912449571) (lf 1140924423) (lf 1140924423)) (lf 123708011454621) (lf 680003) (lf 56631426072614)) (node (node (lf 3025491222364862709779) (lf 13422649416) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7315234853) (lf 1925327) (lf 8389615707)) (node (lf 100615985488019) (lf 34638307680279) (lf 1008921229187940496) (lf 3309875)) (node (lf 52231030448159) (lf 139101174472861) (lf 139103053652125) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 7010483411371519295630) (lf 106115691372719) (lf 123710025162911)) (node (node (lf 900799099506311300) (lf 109963377180726) (lf 900799099506311300) (lf 900799099506311300)) (lf 88255274414894044026257412) (lf 47833655336967) (lf 1958123)) (node (node (lf 117110136283283) (lf 17047404630) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 8707854109071898083468) (lf 141304358969537)) (node (lf 84122774184073) (lf 1116998273120780468) (lf 53332287348809) (lf 3244363))) (node (node (node (lf 13221568645) (lf 105563719991326) (lf 13221568645) (lf 13221568645)) (lf 18143888220177) (lf 1581121) (lf 53332690051105)) (node (node (lf 9961593097067841052678) (lf 12885721152) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 819750800901554310) (lf 8486466157489704943750) (lf 13503516619794991923246)) (node (node (lf 17044108140563) (lf 138553901154406) (lf 17044108140563) (lf 17044108140563)) (lf 3288719377) (lf 14966972559) (lf 3178761)) (node (lf 102814874558611) (lf 35738222026805) (lf 4501428942933745877018) (lf 3342691))) (node (node (node (lf 10134560903) (lf 1597603) (lf 10134560903) (lf 10134560903)) (lf 123705863954589) (lf 141300197728441) (lf 6913040483)) (node (node (lf 114910844559501) (lf 1925187) (lf 114910844559501) (lf 114910844559501)) (lf 1925293) (lf 1044949476249731208) (lf 811091)) (node (lf 84022336846697872777953286) (lf 3691405331) (lf 101553310987325458780586000) (lf 3227941)) (node (lf 121506572230797) (lf 95507501207548606221221916) (lf 139103322218715) (lf 109960827043856))) (node (node (node (lf 1140924421) (lf 105565196386356) (lf 1140924421) (lf 1140924421)) (lf 123708011454609) (lf 1613893) (lf 128108608413863)) (node (node (lf 84672462880915) (lf 17047289928) (lf 84672462880915) (lf 84672462880915)) (lf 12685025453) (lf 1679437) (lf 68727731888189)) (node (lf 118208171532423) (lf 30239925518358) (lf 120960574849172) (lf 3326269)) (node (lf 3468267126628559273998) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 8191210140627843072142) (lf 140200686117039) (lf 140202699612375)) (node (node (lf 9887797121270329483268) (lf 12214632502) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 94569074278532) (lf 56630687883271) (lf 7315693613)) (node (node (lf 99516071190661) (lf 15772418144) (lf 99516071190661) (lf 99516071190661)) (lf 12819226791) (lf 7449747535) (lf 1157564759124410592)) (node (lf 6789122479188201341064) (lf 1531963) (lf 48934106505241) (lf 3178833))) (node (node (node (lf 13221666949) (lf 117658348077086) (lf 13221666949) (lf 13221666949)) (lf 53328528777233) (lf 35738289143856) (lf 436900847076180000)) (node (node (lf 96217938927759) (lf 138551351017536) (lf 96217938927759) (lf 96217938927759)) (lf 2617548809) (lf 44535120437257) (lf 1076488969238724782)) (node (node (lf 30238650343447) (lf 16913358972) (lf 30238650343447) (lf 30238650343447)) (lf 4362477585) (lf 53331750412361) (lf 3227925)) (node (lf 837756402579759250) (lf 68723570860085) (lf 122060556427418) (lf 3285391))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (lf 106113677910161) (lf 7121298999747529801888) (lf 59380406698020)) (node (node (lf 7674638247921714299016) (lf 16913031292) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532067) (lf 876635) (lf 2072825)) (node (lf 100615582834835) (lf 33538661720085) (lf 123709085556937) (lf 3309863)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 123709890928845) (lf 9664495632))) (node (node (node (lf 1677860873) (lf 14228553780) (lf 1677860873) (lf 1677860873)) (lf 417827) (lf 11953940561512599404548) (lf 1071984270166769830)) (node (node (lf 29139004465171) (lf 15436775526) (lf 29139004465171) (lf 29139004465171)) (lf 15906218125) (lf 6241755205) (lf 68727664771132)) (node (lf 7895918115861830975622) (lf 104465954168998) (lf 423386749323591750) (lf 3326271)) (node (lf 105014166282391) (lf 35738356211759) (lf 53332690001999) (lf 123155503644696))))) (node (node (node (node (node (lf 155653) (lf 138548666662936) (lf 155653) (lf 155653)) (lf 105014032031887) (lf 11732417495893935570974) (lf 12913153249393756454942)) (node (node (lf 84122371432583) (lf 12080472116) (lf 84122371432583) (lf 84122371432583)) (lf 3557138469) (lf 918844288368394372) (lf 16644907208)) (node (node (lf 10182728842672787832836) (lf 2080980) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449485359) (lf 14832771277) (lf 140754603065534)) (node (lf 13745439023113) (lf 101717107974297) (lf 122609976533143) (lf 3342661))) (node (node (node (lf 4630585349) (lf 15771861020) (lf 4630585349) (lf 4630585349)) (lf 53328528793629) (lf 105015642808479) (lf 140202699579551)) (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 3691307015) (lf 127008023060679) (lf 110016824868412175078228012)) (node (node (lf 117110136348821) (lf 876644) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715618958) (lf 14966989007) (lf 3195139)) (node (lf 828750302635262088) (lf 8254906427) (lf 66526426767385) (lf 3293533))) (node (node (node (lf 1543577607) (lf 15771877406) (lf 1543577607) (lf 1543577607)) (lf 53330676293649) (lf 106115691421857) (lf 123709890896033)) (node (node (lf 927837190414786694) (lf 1736899) (lf 927837190414786694) (lf 927837190414786694)) (lf 3221536776) (lf 128106595147973) (lf 7382859824)) (node (node (lf 30238650327059) (lf 17047715964) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766673) (lf 5436448841) (lf 3293467)) (node (lf 51129505521685) (lf 35738221912093) (lf 68725987057741) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 1335403) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863938201) (lf 9445602263833815416992) (lf 61029808136231)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 1925325) (lf 1745077)) (node (lf 100615582834823) (lf 103916265447589) (lf 941365585509941392) (lf 3260715)) (node (lf 34636831121435) (lf 139101174472885) (lf 139103322218653) (lf 17046831120)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 122606218043535) (lf 106115691405495) (lf 123710025195679)) (node (node (lf 110510650499205) (lf 17047126068) (lf 110510650499205) (lf 110510650499205)) (lf 6778298373) (lf 56630151028807) (lf 876643)) (node (node (lf 117108257235091) (lf 14362173526) (lf 117108257235091) (lf 117108257235091)) (lf 4228243471) (lf 15906611405) (lf 141304359002337)) (node (lf 396330512580509704) (lf 136901614297241) (lf 14430027926) (lf 3342663))) (node (node (node (lf 9463472261) (lf 10940039198) (lf 9463472261) (lf 9463472261)) (lf 35736342749201) (lf 7084410014100092207262) (lf 9371954918371161129118)) (node (node (lf 112711552966797) (lf 14228652096) (lf 112711552966797) (lf 112711552966797)) (lf 88859811120685952352403462) (lf 127008023044231) (lf 7449927759)) (node (node (lf 7822230218758660702340) (lf 2080868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 401455) (lf 16040714439) (lf 3293443)) (node (lf 87421711769747) (lf 12819325083) (lf 8255152219) (lf 3162467))) (node (node (node (lf 4764917767) (lf 12215148598) (lf 4764917767) (lf 4764917767)) (lf 88521357631641) (lf 106115691323553) (lf 9445746397716005126304)) (node (node (lf 97316511015053) (lf 819267) (lf 97316511015053) (lf 97316511015053)) (lf 10994736881380318609442) (lf 936859236700815496) (lf 1007715)) (node (lf 47830836371463) (lf 3959857203) (lf 53331750363153) (lf 3244321)) (node (lf 103914654638235) (lf 68723570810925) (lf 12839366271999406604316) (lf 98965710602256))) (node (node (node (lf 1677795335) (lf 16912769148) (lf 1677795335) (lf 1677795335)) (lf 106113677861009) (lf 811075) (lf 60480052314150)) (node (node (lf 10134659219) (lf 15772221512) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 1794243) (lf 8389615675)) (node (lf 118208171532435) (lf 34638307581975) (lf 6107619411) (lf 3178813)) (node (lf 52231030431767) (lf 103915996946589) (lf 9298167940976811344076) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 8191075032088930599054) (lf 106115691372703) (lf 140202833862863)) (node (node (lf 900803497552822404) (lf 14228570166) (lf 900803497552822404) (lf 900803497552822404)) (lf 99517413499013) (lf 56629748359175) (lf 1941613)) (node (node (lf 86321931657349) (lf 15033204832) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 1695823) (lf 141304358772929)) (node (lf 101715094462613) (lf 1116994424628740248) (lf 66526963769431) (lf 3260747))) (node (node (node (lf 11074117765) (lf 13087522846) (lf 11074117765) (lf 11074117765)) (lf 35736342732825) (lf 35738356260913) (lf 53332689952801)) (node (node (lf 9961593105864873598982) (lf 126456722931776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1035927981531652258) (lf 1646665) (lf 140203773452495)) (node (node (lf 30238247673875) (lf 17047535718) (lf 30238247673875) (lf 30238247673875)) (lf 4362477613) (lf 16040714383) (lf 3326221)) (node (lf 120407060603027) (lf 35738222026781) (lf 14967087323) (lf 3178861))) (node (node (node (lf 11208302727) (lf 13423108168) (lf 11208302727) (lf 11208302727)) (lf 88521357598865) (lf 106115557105825) (lf 106993846205060452603936802)) (node (node (lf 114909770817673) (lf 1925315) (lf 114909770817673) (lf 114909770817673)) (lf 1433763) (lf 647245) (lf 811059)) (node (lf 84023517438318590189256710) (lf 92484965266054652776169490) (lf 123709085573321) (lf 3326245)) (node (lf 103914386137229) (lf 95509714830349899919622172) (lf 123709890977949) (lf 14228258832))) (node (node (node (lf 1677795333) (lf 12080144436) (lf 1677795333) (lf 1677795333)) (lf 7084274890716363292816) (lf 55530505183301) (lf 131407143297191)) (node (node (lf 1220629) (lf 14363033686) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 5436448837) (lf 68726792364093)) (node (lf 118209782210711) (lf 34088551759894) (lf 1761367) (lf 3211583)) (node (lf 88521357615255) (lf 1564735) (lf 1826911) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 123155772080156) (lf 873787397950718084) (lf 873787397950718084)) (lf 8191210140077751713934) (lf 140200686117023) (lf 122610245099679)) (node (node (lf 86321394720901) (lf 126456051843126) (lf 86321394720901) (lf 86321394720901)) (lf 98967120789636) (lf 98531217785703672605851654) (lf 8389501005)) (node (node (lf 117108257235077) (lf 136354475212896) (lf 117108257235077) (lf 117108257235077)) (lf 11745419407) (lf 6375989319) (lf 1157564759124410560)) (node (lf 720660063086346376) (lf 4228358203) (lf 66526426882073) (lf 3244369))) (node (node (node (lf 13221798021) (lf 123155906297886) (lf 13221798021) (lf 13221798021)) (lf 53330676293661) (lf 35738289143840) (lf 436900847076114464)) (node (node (lf 113810124972175) (lf 17047224384) (lf 113810124972175) (lf 113810124972175)) (lf 3288653833) (lf 396360752573235268) (lf 7449976913)) (node (node (lf 47830836387863) (lf 2080875) (lf 47830836387863) (lf 47830836387863)) (lf 532529) (lf 5436465225) (lf 3277077)) (node (lf 981886983952629915) (lf 68723570860061) (lf 1810525) (lf 3309935))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (lf 123705863954577) (lf 9445602264933595545776) (lf 55531914428452)) (node (node (lf 7674638256168252850316) (lf 2080835) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1925307) (lf 12175328519692063703106) (lf 2040021)) (node (lf 118207768879251) (lf 32988906012708) (lf 114912724066449) (lf 3326247)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 139103322218709) (lf 126453501706256))) (node (node (node (lf 40133852274697) (lf 117659824472116) (lf 40133852274697) (lf 40133852274697)) (lf 811043) (lf 117111747322053) (lf 127558852591782)) (node (node (lf 15944596496389) (lf 1736811) (lf 15944596496389) (lf 15944596496389)) (lf 8707709976289488437388) (lf 7315497029) (lf 68726725247036)) (node (lf 7896026202252887867526) (lf 104465954168982) (lf 423386749323591702) (lf 3350935)) (node (lf 122606352326807) (lf 35738356211743) (lf 53332690001951) (lf 10201366552))))) (node (node (node (node (node (lf 155655) (lf 17046896664) (lf 155655) (lf 155655)) (lf 122606218076303) (lf 11732417495893935505438) (lf 12913148743045081579550)) (node (node (lf 110510650499207) (lf 15772057652) (lf 110510650499207) (lf 110510650499207)) (lf 6778363941) (lf 954875284410613892) (lf 1925227)) (node (node (lf 10182836931262867980292) (lf 123159664394326) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228243495) (lf 14027432077) (lf 140754602934462)) (node (lf 18143619768329) (lf 136901614297269) (lf 14899929286) (lf 3211591))) (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (lf 18144022437905) (lf 140200551833775) (lf 140202699514015)) (node (node (lf 112711552868493) (lf 17047142454) (lf 112711552868493) (lf 112711552868493)) (lf 6912663591) (lf 118210990497927) (lf 139104127393965)) (node (node (lf 117110136283269) (lf 1925220) (lf 117110136283269) (lf 117110136283269)) (lf 1450033) (lf 16040730831) (lf 3227907)) (node (lf 1269787) (lf 4501284810151336230938) (lf 1794139) (lf 3211615))) (node (node (node (lf 2617319431) (lf 138549069316126) (lf 2617319431) (lf 2617319431)) (lf 87045020344130017658339344) (lf 141300197744829) (lf 1153045214564942032)) (node (node (lf 927837191354310790) (lf 14362001475) (lf 927837191354310790) (lf 927837191354310790)) (lf 3221520392) (lf 110514274869385) (lf 60480387940400)) (node (lf 47830836371475) (lf 105564995961004) (lf 6510223437) (lf 3326235)) (node (lf 51131384602653) (lf 68723839311917) (lf 53332555702301) (lf 83572547584016))) (node (node (node (lf 1122313) (lf 1925283) (lf 1122313) (lf 1122313)) (lf 106113677893777) (lf 565315) (lf 60480052543558)) (node (node (lf 1812111379) (lf 13422592072) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 1695939) (lf 2039929)) (node (lf 118207768879239) (lf 846777897163456660) (lf 1008921229322190992) (lf 3309867)) (node (lf 34636831121431) (lf 106115557073053) (lf 121510330736797) (lf 85772107743256)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 122608365592727) (lf 106115691405471) (lf 123710025162959)) (node (node (lf 110511187370117) (lf 105565330604086) (lf 110511187370117) (lf 110511187370117)) (lf 55528894341157) (lf 43435608825863) (lf 1007723)) (node (node (lf 99516339626131) (lf 15772336214) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 14832738445) (lf 141304359002305)) (node (lf 396334361072549896) (lf 106115288703129) (lf 122060220711062) (lf 3162443))) (node (node (node (lf 10000343173) (lf 98966650126366) (lf 10000343173) (lf 10000343173)) (lf 53328528793617) (lf 9371810785588751483038) (lf 1843297)) (node (node (lf 918828892453707908) (lf 117660629778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005875364007) (lf 7896134315035445444742) (lf 7449927727)) (node (node (lf 7822230220957683957892) (lf 15435915366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416622097) (lf 13893165199) (lf 3326211)) (node (lf 102815008792731) (lf 104466222637210) (lf 6241869851) (lf 3228003))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 88521357631633) (lf 141300197744817) (lf 1153045214564843680)) (node (node (lf 114908697059465) (lf 1597540) (lf 114908697059465) (lf 114908697059465)) (lf 1433773) (lf 1044945627757707400) (lf 1007699)) (node (lf 47832447049751) (lf 3557187603) (lf 5436416017) (lf 3293473)) (node (lf 86322065875085) (lf 68723570810909) (lf 12839492372788972978204) (lf 100065222246416))) (node (node (node (lf 40133852209159) (lf 2080931) (lf 40133852209159) (lf 40133852209159)) (lf 123705863905425) (lf 1614019) (lf 131407277777095)) (node (node (lf 10403094675) (lf 136352864600136) (lf 10403094675) (lf 10403094675)) (lf 7315234829) (lf 1925339) (lf 2072701)) (node (lf 118209782145171) (lf 34088551858214) (lf 5839151123) (lf 3277117)) (node (lf 2287540397372235497486) (lf 139100905906333) (lf 9298167940976811344028) (lf 100065759117336)))) (node (node (node (node (lf 1597575) (lf 109961632350236) (lf 1597575) (lf 1597575)) (lf 8191210140627843104918) (lf 140200686117047) (lf 123710025097375)) (node (node (lf 900803498022609030) (lf 117659958689846) (lf 900803498022609030) (lf 900803498022609030)) (lf 810742502000967812) (lf 56630687948871) (lf 8389501029)) (node (node (lf 99516339658901) (lf 126458870415456) (lf 99516339658901) (lf 99516339658901)) (lf 11879702671) (lf 5436465223) (lf 141304224555201)) (node (lf 88520954929289) (lf 1116998273120780440) (lf 53332287348761) (lf 3293515))) (node (node (node (lf 13221601413) (lf 109961766567966) (lf 13221601413) (lf 13221601413)) (lf 53328528777241) (lf 35738356260897) (lf 53332555735073)) (node (node (lf 87420906365063) (lf 12885778496) (lf 87420906365063) (lf 87420906365063)) (lf 1035923583015338118) (lf 44535120453701) (lf 140203773452463)) (node (node (lf 47830433718291) (lf 16644923512) (lf 47830433718291) (lf 47830433718291)) (lf 401453) (lf 8781650092566125265038) (lf 3211535)) (node (lf 120409073885339) (lf 68723839311931) (lf 14832853147) (lf 3342701))) (node (node (node (lf 13355786375) (lf 1736739) (lf 13355786375) (lf 13355786375)) (lf 106113677910169) (lf 141300197728433) (lf 59930162274341)) (node (node (lf 6493974569610265067656) (lf 16644595832) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532079) (lf 745549) (lf 679987)) (node (lf 84023517546408279781031942) (lf 1482805) (lf 114912858284177) (lf 3211559)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 121510733455517) (lf 117657408552976))) (node (node (node (lf 40133852209157) (lf 13087703092) (lf 40133852209157) (lf 40133852209157)) (lf 303139) (lf 55530236715013) (lf 130857454854342)) (node (node (lf 15944596496403) (lf 15034122336) (lf 15944596496403) (lf 15944596496403)) (lf 12684992677) (lf 6241787981) (lf 68727664902236)) (node (lf 118209782145159) (lf 105015777091735) (lf 47834326425623) (lf 3244351)) (node (lf 105014166282395) (lf 35738356244535) (lf 53332690034775) (lf 14228324376)))) (node (node (node (node (lf 1089541) (lf 10469802012) (lf 1089541) (lf 1089541)) (lf 1318945) (lf 105015911309471) (lf 140202699612319)) (node (node (lf 95117487743109) (lf 12214689846) (lf 95117487743109) (lf 95117487743109)) (lf 1368103) (lf 98531217821735768159698950) (lf 8389500973)) (node (node (lf 117110136316053) (lf 138553498501216) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 7449731143) (lf 1157563659344150720)) (node (lf 828750302635278484) (lf 4094124083) (lf 66526963769417) (lf 3178845))) (node (node (node (lf 7231862348606289805445) (lf 10604019742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35736342700049) (lf 35738289045536) (lf 436900846807679008)) (node (node (lf 113810124955783) (lf 13422362691) (lf 113810124955783) (lf 113810124955783)) (lf 3288637449) (lf 396356904081195016) (lf 7449976881)) (node (node (lf 30238247673863) (lf 2081003) (lf 30238247673863) (lf 30238247673863)) (lf 401425) (lf 6510223439) (lf 3326229)) (node (lf 981886983818403986) (lf 35738221977645) (lf 68725987057755) (lf 3342703))) (node (node (node (lf 11208417415) (lf 819235) (lf 11208417415) (lf 11208417415)) (lf 123708011454623) (lf 9445602264933595545760) (lf 59380406452260)) (node (node (lf 7674638256168252850312) (lf 2080963) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1053944579064430754) (lf 1695949) (lf 2039989)) (node (lf 87421443301511) (lf 32988906012692) (lf 123709085556881) (lf 3162411)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 123709890928797) (lf 9664552976))) (node (node (node (lf 4899086345) (lf 123157382692916) (lf 4899086345) (lf 4899086345)) (lf 1351843) (lf 112713432342661) (lf 130857387475110)) (node (node (lf 29139004497941) (lf 1925332) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 7315628109) (lf 1153060608667254972)) (node (lf 7896026205551422750854) (lf 101167352037526) (lf 396364601467912214) (lf 3178821)) (node (lf 87421577519247) (lf 35738356146207) (lf 53332689936415) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 86871887822876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 122608365592731) (lf 11732417495893667069982) (lf 123710025195735)) (node (node (lf 110511187370119) (lf 136351522422836) (lf 110511187370119) (lf 110511187370119)) (lf 3557072901) (lf 1630279) (lf 893035)) (node (node (lf 86321931657363) (lf 14362116182) (lf 86321931657363) (lf 86321931657363)) (lf 3154436111) (lf 14832738501) (lf 1153061708313116862)) (node (lf 18143619751945) (lf 106115288719513) (lf 122060220711062) (lf 3227975))) (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 35736342749209) (lf 140200551833759) (lf 9371954918371161194702)) (node (node (lf 95118293049477) (lf 13087801408) (lf 95118293049477) (lf 95118293049477)) (lf 6912532487) (lf 127007083520135) (lf 130307833036972)) (node (node (lf 6641530511650192507012) (lf 16643981412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362477615) (lf 14027448463) (lf 3252619)) (node (lf 10404369013426366930962) (lf 12819341499) (lf 6376104027) (lf 3293535))) (node (node (node (lf 4764803079) (lf 17046945822) (lf 4764803079) (lf 4764803079)) (lf 87046200935750735069642768) (lf 106115691389105) (lf 1013431976714698912)) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (lf 385069) (lf 128106595147913) (lf 7382630448)) (node (lf 47832446984211) (lf 97318457409680) (lf 53331750395921) (lf 3178785)) (node (lf 51131384569877) (lf 68723839311901) (lf 68725987057693) (lf 85771570872336))) (node (node (node (lf 13745036271623) (lf 16644333688) (lf 13745036271623) (lf 13745036271623)) (lf 123705863938193) (lf 581699) (lf 60480052543526)) (node (node (lf 5570207763) (lf 126457259802696) (lf 5570207763) (lf 5570207763)) (lf 4094009381) (lf 1794255) (lf 140754200363192)) (node (lf 118209782161559) (lf 1499191) (lf 1008921229322158224) (lf 3326251)) (node (lf 52229017165847) (lf 139101174472877) (lf 139103053717661) (lf 86871619387416)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 122608365592719) (lf 140200686117051) (lf 140202833862871)) (node (node (lf 110511187435657) (lf 13087719478) (lf 110511187435657) (lf 110511187435657)) (lf 55528894275589) (lf 56630687899719) (lf 1941739)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 4058562945784431820814) (lf 15906480269) (lf 141304358969569)) (node (lf 396334361072533512) (lf 136902151184537) (lf 122060220711062) (lf 3195211))) (node (node (node (lf 11074084997) (lf 100066161770526) (lf 11074084997) (lf 11074084997)) (lf 53330676293663) (lf 9371806279240076607646) (lf 53332690051153)) (node (node (lf 17043571204103) (lf 123158187999296) (lf 17043571204103) (lf 17043571204103)) (lf 127005875298439) (lf 8486430125394151096454) (lf 7449731119)) (node (node (lf 1237015) (lf 15772467302) (lf 1237015) (lf 1237015)) (lf 4362477615) (lf 16040845519) (lf 3350935)) (node (lf 120407194837147) (lf 1548349) (lf 6376087579) (lf 3309923))) (node (node (node (lf 9597689991) (lf 1335363) (lf 9597689991) (lf 9597689991)) (lf 106113677910173) (lf 141300197744801) (lf 1153045214430625952)) (node (node (lf 114908697043081) (lf 15436636262) (lf 114908697043081) (lf 114908697043081)) (lf 1532077) (lf 1044949476249747592) (lf 1007667)) (node (lf 47832446984199) (lf 3959873587) (lf 6510223377) (lf 3178789)) (node (lf 103914386186381) (lf 68723570745373) (lf 123709890978005) (lf 105562780467216))) (node (node (node (lf 4899020807) (lf 100067638165556) (lf 4899020807) (lf 4899020807)) (lf 123708011454617) (lf 1630403) (lf 131407277777063)) (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 1053962173398220994) (lf 68727732019261)) (node (lf 100615985488007) (lf 34088551858198) (lf 121510330671253) (lf 3309885)) (node (lf 3468132018089646800910) (lf 9298023808194401697964) (lf 9298167940976811278492) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 14228357148) (lf 1335443) (lf 1335443)) (lf 8191210140627843104910) (lf 106115691307167) (lf 140202833862815)) (node (node (lf 900803498022609028) (lf 123157516910646) (lf 900803498022609028) (lf 900803498022609028)) (lf 98967590576290) (lf 47834057990151) (lf 7315693645)) (node (node (lf 117108525703317) (lf 15033262176) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 6376005711) (lf 141303956119745)) (node (lf 88520954912905) (lf 1116998273120764056) (lf 66526426882121) (lf 3342667))) (node (node (node (lf 11074183301) (lf 14228373534) (lf 11074183301) (lf 11074183301)) (lf 35736342732817) (lf 35738221944865) (lf 436900847076180048)) (node (node (lf 113809185431687) (lf 15772155968) (lf 113809185431687) (lf 113809185431687)) (lf 3288653861) (lf 44535120453641) (lf 140203773255855)) (node (node (lf 17044108140551) (lf 16912449643) (lf 17044108140551) (lf 17044108140551)) (lf 4362477613) (lf 1712209) (lf 3178773)) (node (lf 120407194820755) (lf 33539064504349) (lf 14967070875) (lf 3211631))) (node (node (node (lf 10134610055) (lf 1736867) (lf 10134610055) (lf 10134610055)) (lf 123705863954585) (lf 141300197695665) (lf 59380406698052)) (node (node (lf 7674566190327676371080) (lf 16912449603) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1925295) (lf 876621) (lf 67076786634802)) (node (lf 87421443301523) (lf 29140480991253) (lf 123709085573265) (lf 3227943)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 139103053766813) (lf 123154966773776))) (node (node (node (lf 4899020805) (lf 109963242962996) (lf 4899020805) (lf 4899020805)) (lf 319523) (lf 11953832472922519257092) (lf 130857454854310)) (node (node (lf 29138736029715) (lf 1736804) (lf 29138736029715) (lf 29138736029715)) (lf 11611185293) (lf 7315529805) (lf 68727664902204)) (node (lf 6715326495144419672198) (lf 855785096552431766) (lf 52232641372183) (lf 3277119)) (node (lf 88521357582479) (lf 35738356244511) (lf 53332690034719) (lf 117657945423896)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 18144022470681) (lf 140200551866551) (lf 140202699579599)) (node (node (lf 112709673787525) (lf 15772074038) (lf 112709673787525) (lf 112709673787525)) (lf 3691372583) (lf 118211393167559) (lf 68726792429645)) (node (node (lf 99516339626117) (lf 17047486560) (lf 99516339626117) (lf 99516339626117)) (lf 16040583343) (lf 7449862223) (lf 3162371)) (node (lf 828746454143238280) (lf 8254890043) (lf 53332287234073) (lf 3244381))) (node (node (node (lf 1105927) (lf 126454441230366) (lf 1105927) (lf 1105927)) (lf 53328528744465) (lf 35738154827808) (lf 436899747296051232)) (node (node (lf 113811198828687) (lf 13423370312) (lf 113811198828687) (lf 113811198828687)) (lf 3221536804) (lf 396360752573235208) (lf 7315529777)) (node (node (lf 47830433718279) (lf 138555109113976) (lf 47830433718279) (lf 47830433718279)) (lf 4362477585) (lf 53331750412305) (lf 3211543)) (node (lf 981886983952621714) (lf 35738221977629) (lf 53332555816989) (lf 3252619))) (node (node (node (lf 13355901063) (lf 1335396) (lf 13355901063) (lf 13355901063)) (lf 88521223381137) (lf 9445602264933595480224) (lf 1892455)) (node (node (lf 7674638256168252833928) (lf 14228717640) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 1679555) (lf 2072789)) (node (lf 100615985504407) (lf 29140413874196) (lf 123709085524113) (lf 3195179)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 139103322218701) (lf 15771762704))) (node (node (node (lf 4899151881) (lf 12080414772) (lf 4899151881) (lf 4899151881)) (lf 1368227) (lf 117111478853765) (lf 136904835915977)) (node (node (lf 29138736029701) (lf 16644735096) (lf 29138736029701) (lf 29138736029701)) (lf 3288719399) (lf 7315496973) (lf 140203773386943)) (node (lf 1253401) (lf 104465886920854) (lf 423386749323493398) (lf 3227973)) (node (lf 105014032031895) (lf 34638576148511) (lf 52232909938719) (lf 10201423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8844a2c3fb0875 0x25262ce88de928f 0x252e24785910af1 0x253644a8593112d) (w 0x253e479859311e9 0x47c14983eb06c9 0xbd417b81d492a3 0x103c20c82dc92a7)) (q (w 0x2556389864e881f 0x255e2fd85950afd 0xdc24acc61f0b09 0x15fa4adc6690da6) (w 0xa7c1b6495d891e 0x77c1d481be92bf 0x1b542bd496183ae 0x25961a4836e92c7))) (q (q (w 0x5842c44967829a 0x6ac08681d492d3 0x55c0ae801a92d7 0x183424f858692db) (w 0x25c607e835c92df 0x4ec4ab4973877e 0x22e412e884492af 0x95c0d04975923a)) (q (w 0x103420b82dc92ef 0x25ee328866492f3 0x19224bec41b0421 0x97430b897f8e26) (w 0x260e2c9863c9303 0x222c4c2c6230b11 0x262643d8987905a 0x162a4c5c42706f5)))) (q (q (q (w 0x18442c4498d8946 0x25f612a897c931f 0x188c2c6c4a50b19 0x1636307858c9323) (w 0x5424c9c261100d 0x47440b41518e7e 0x103c48149959016 0xdb24cbc85711fa)) (q (w 0x15c2183c30b060e 0xd241af430b88f6 0x237c08e88769333 0x221c08e88fe9337) (w 0x267e36f88fe933b 0x1b7c43c49a18db2 0x222c08e89029347 0x269e37089a2934b))) (q (q (w 0x136c3b287a90f29 0x129400d49a98596 0x95420d84609357 0xb2c3978766935b) (w 0x26be252858a8ecf 0x10f24d8c6d30cb5 0x188c4b449b387e6 0x26d6125819a92d3)) (q (w 0x26de08a811710f1 0x14042674995932a 0x235400d49b9899a 0x43c2b848d590ce) (w 0xb724ddc47b0bca 0x1a543fd49bd883e 0x21f41378870937f 0x26ae23789aa9383))))) (q (q (q (q (w 0x270e47a826f1155 0x2716482826f1159 0x271e131824b1075 0x66a4e4c6930df9) (w 0x3b410849cb84c6 0x1d963b282ca939b 0x19324e7c5bb0c9d 0x16e24e8c2570c2e)) (q (w 0x4540d141b38366 0x20cc00d49d384c2 0x25b441b48339056 0x212a4b6c8c310ae) (w 0x6a4eac27f06fa 0x15fa4ebc16302b2 0x275c45249d98b26 0x1b6c46f49d791ba))) (q (q (w 0x171c34a86fa93b7 0x277e36d88f293bb 0x66a4f0c5e50615 0xcec21f49e3811e) (w 0x18ee11c863a93cb 0x23da4f3c08f0341 0xcec15f49e98512 0x27b61a4835a93d7)) (q (w 0xc4422c49ef8512 0x1c4448149f18632 0xa241ad49f39156 0x27de19f843e93eb) (w 0x1bda4fcc1130345 0xa243fd49fb8d2a 0x27fe36a835c93fb 0x1c92500c22f0fcd)))) (q (q (q (w 0x280e00387610f7e 0xdb2502c6cb0cb1 0xfb416e4a078692 0xe428843dd87ba) (w 0x282601b82fa8a23 0x1cb2505c2890cb5 0xa2415f472d8e5e 0x28362a4863c8e5f)) (q (w 0x2262507c6db0fe9 0x152431f4a118d2a 0x285639788f69427 0x10fa50bc33b0879) (w 0x1a7437b4a198782 0x287636d89029437 0x118c23083e512f1 0x153c31e4a1f849e))) (q (q (w 0x1c9c39280069443 0x1c9e12782188e4b 0x2392511c1ad0429 0x1e40c64a258d2a) (w 0x28a603f84bc944f 0x1fc515c549097d 0x28be0d681da945b 0x12ea501ca030595)) (q (w 0x1d841654a318a92 0x28ce1f987088ec3 0x136a51ac6cb0cad 0xf5416e47918f22) (w 0xfac1ed82dc946f 0x28ee0d785b89473 0xcec3974a3d8c3a 0x81610280d4947f)))))) (q (q (q (q (q (w 0x29062a4854f0fa1 0xdea521c09b03bd 0x8d44074a45870a 0x1c7c0034a478482) (w 0x6ac10a471f8e42 0x29260a0857c8e43 0x1c22525c4150e05 0x4f40c64a4d8c3a)) (q (w 0x29461fd8372949f 0xdc2529c13b105d 0x1b541b84a558692 0x1b542be4a578afa) (w 0x296e34a88f694b3 0x286252ec14114ad 0x29861208a5f8676 0x63a531c4270e11))) (q (q (w 0xa241604a6581fe 0x29a60d581d894cf 0x1be2535c0a101b5 0x29be1ae8a6d8d9e) (w 0xd82538c6951255 0x1fc5334a73857a 0x29de0d580f094eb 0x1b3c1ae4a79821e)) (q (w 0x29f604480d694f7 0x240253fc1af03b1 0x2a0e36c8a818db6 0x281a542c0ed0425) (w 0x88c31c4a8787f6 0x2a2e34a86f49513 0x2a3634e83cb0ded 0x352547c2891255)))) (q (q (q (w 0x26c53e4a918636 0x2a561d483ee9527 0x203a061c31b0185 0x1b6c4554a97879a) (w 0x2a6e0af898a9533 0x21e254ec1670b11 0x2a8636e8a9f8db6 0xac251bc3df146d)) (q (w 0x11c42b842b184fe 0x2a9629086469547 0x2a9e1e38233087d 0x2aa61af86d30cb1) (w 0xb0a555c31b0189 0x1b443324aad80fe 0x28da558c57d155f 0x2ace230845d0682))) (q (q (w 0x11742318343081d 0x2ade05f8216956b 0x10b616682cf0859 0x2ae6005800902f1) (w 0xb7255dc0a103bd 0xbc41a34abd8d6a 0x118422e8317157f 0x2b0e30685849583)) (q (w 0x162a562c6070b09 0xbbc1b24ac782da 0x183c3824ac988c6 0x4ec41b4acb882a) (w 0xf5c1f282dc959b 0x2b4630b8704959f 0x2b4e02f806106f9 0x77a56ac28106c9))))) (q (q (q (q (w 0x1b443344ad785ee 0x2b6e18c82b495b3 0x2b6a56ec0530341 0x162c1be837b15a6) (w 0x1b542c04ad382ce 0x118c2088ace95b7 0x15643274adf88c2 0x2752571c5df15c3)) (q (w 0x2b4e56989d582ce 0xad24e7c537139d 0xdec13f831102c6 0x2344fc4ae586f2) (w 0x2b9e20a890293f3 0x1c02574c4870cf9 0x19bc1bc4aeb8d52 0x672337c4150e06))) (q (q (w 0x15c2576c1a1005a 0xc442304aef8b76 0xf7c51b89790623 0x118c1a1897895e3) (w 0x2e41914af388ba 0x2bc44bc834115eb 0x2bc657983df146e 0x15f257bc2ad06f1)) (q (w 0x165c4ae4af995b2 0x2bee20582dc92bb 0xde257ec1ad0759 0x10544024aff882a) (w 0xb401783649603 0x2b2e3898aca9607 0x2c163f586e30fe9 0x1302583c0550cf5)))) (q (q (q (w 0xc5c3814b098a9a 0x2c3620784611617 0x161a396c72d000d 0x1f42604b0f8c1e) (w 0xebc1f9845c9623 0x104418883789627 0x2c5638989028623 0x24f258bc2af06f9)) (q (w 0x123c3354b19882a 0x2c7605c82189637 0xde24dec4251379 0xc641be4b1f863a) (w 0x19443334b2186f6 0x2c9630785889647 0x2c9e005800902f9 0x2b52594c33d0f9d))) (q (q (w 0x1aa43844ad5875e 0x2cb62a686c89657 0x123c597c6510cd1 0x2cce17783449663) (w 0x14d259ac41506f5 0xcf43f04b378176 0x1f6e19e87da9673 0x1f4259dc33d0fa5)) (q (w 0xcf43ec4b3d867a 0x27561b389d4967f 0xf661f383d905b9 0xfc616682d507e1) (w 0x1182585cb0b07b1 0x1054188845d157e 0x2d062478578957f 0x1c025a1c41306ed))))))) (q (q (q (q (q (q (w 0xfcc382466d8cda 0x2d1e367836f168b 0x2d2601982f70531 0x30a555c0591555) (w 0x9f45a440c380b2 0xace13f82b29693 0x1ae2258c46f0961 0x11bc25746b98d22)) (q (w 0x12b623784ac895f 0x120a242c46d0909 0x9fc15a448388da 0x1a3e34786a6856b) (w 0xa5214cc27d0531 0x9f414d429584fa 0xa5e13e82968537 0x2a6a353c3811669))) (q (q (w 0x1a1c3514b4b8706 0xaae13b82aa8d47 0x11e213cc27906a5 0x119c24e435388ca) (w 0x126e233849a88f3 0x1ac223bc46508ed 0x1a2c329449d8d12 0xa4613a82908ca7)) (q (w 0x274a358c1711321 0x21b44eb4991871a 0x275e12f8a9293a7 0x2942516c59f1459) (w 0x9645794a51829a 0x2a262e38a889527 0x2bc2579c4551615 0xd9c5694af184b2)))) (q (q (q (w 0x1cae395800695a7 0x1a391c723000d 0x1d7416540078e52 0x1d763af82ca8e53) (w 0x9e2165c7630595 0x1e3426d42798ed2 0x1d8e3c784da8ebf 0x136a3b4c79309b5)) (q (w 0x1e5c26d478d8f2a 0x1e3e3d6865289b7 0x194a3c9c7b10ca5 0x1eac32947958f5e) (w 0x1ca63e087288ca7 0x194a3afc7c10ebd 0x1f0c39146538f82 0x1d763e1875c8e47))) (q (q (w 0x1ce23b1c7c30ec5 0x1efc3a847398f7e 0x1d5e3df87568ea3 0x1e1a3bfc7bf0efd) (w 0x1efc3c747878f7e 0x1e3dc80068f1f 0x1da2165c7b90595 0x1ea43a147698f72)) (q (w 0x1d363d4874c8e87 0x1e223c0c7a90f01 0x1ea43d147898f52 0x1e8e3d487a68f2f) (w 0x1e32395c7a90e55 0x1dec3bc478d8f52 0x1d4e3bd87528ef3 0x1d6a3a2c77b0e89))))) (q (q (q (q (w 0x1dec39e475b8ef6 0x1dc63bd87708e7b 0x6a399c77b0e65 0x139400d477b91a6) (w 0x11b6236801a89cb 0x6a237c46f0035 0x13ac00d44df89be 0x1e9e466801a89d7)) (q (w 0x6a3d4c8bf0035 0x229c00d47ab9186 0x1ebe46c801a8f5b 0x6a3d8c8dd0035) (w 0x223c00d47b9918e 0x1f06467801a8f7f 0x6a3e1c7f10035 0x21d400d47f19192))) (q (q (w 0x6e409801a90eb 0x13ba00cc01909dd 0x3c277481390a2 0x5600a84ee801f) (w 0x1dea277c8651025 0x9ec3c9477b90ca 0x1e5613d87948f27 0x1e3a329c27b0ca5)) (q (w 0x217c3d3478f84f6 0x1ea642987a88f4f 0x1eb23d5c8570f55 0x21ac3d747ad909a) (w 0x1ec643687b08f5f 0x1efa3dcc8590f71 0x21843e047bf9096 0x1f0e3f487c28f83)))) (q (q (q (w 0x21d23f8c85b0fe1 0x202400d48139092 0x20262208af28037 0x1eb2428c2891551) (w 0x1972429c16302b2 0x26c41ad48758512 0xf04413488f8512 0xd2c50148a7877e)) (q (w 0xd7414388bf869a 0xbc14c48c386c2 0x58c0ac846c918f 0xfec0a6836e9193) (w 0x18243098014919b 0x234e1a4835c919f 0x2cb246cc3bf087d 0x237a46ec33f0d2a))) (q (q (w 0x13ec4d44aa98b2e 0x196432d868705ca 0x21dc247888095e7 0x15b424887249617) (w 0x1e325a6c57b0afe 0x10f25a7c6010bfe 0xf1c4054b51867e 0x1e41624b538782)) (q (w 0x188c20d870496ab 0x2d5619e8b5496af 0x202420cc41908c1 0xd0c57d480987b2) (w 0x2bee231845d0682 0x27d2404c80908b9 0x284a5acc9fb0d9e 0x2d6e1208a138b3e)))))) (q (q (q (q (q (w 0xa2c5aec77d08ed 0x2d7e32c86570ebe 0xd945b0cb4903bd 0x196436586f496c7) (w 0x2d9e2a484c096cb 0x163a5b4c39b1351 0xa9c5014b6b8be6 0xa7415f4b6d8542)) (q (w 0xd0c1a082dc96df 0x2dce03280de96e3 0x1a0a5bac1330e49 0x2de633e8b778946) (w 0x2dee29e854509b5 0xdca5bec10d0f55 0x3ec0c74b7f8576 0x2e0e1528b229703))) (q (q (w 0x16fc5c2c5f70c71 0x6341b582c2970f 0x1aa42f987009713 0xa745bc86769717) (w 0xa2c1a78a0296f3 0x2de25c6c2c106da 0x2de615288f90d52 0x1b4c5c682bd0cb1)) (q (w 0xdcc1b6813d0266 0x215447b86bd16f2 0xcd419588fb1182 0x1a1c34486c296f3) (w 0x9dc13a82be971b 0x6ac0b580f084ef 0x128c33e4b8f821a 0x2e4e1a8836e9723)))) (q (q (q (w 0x104c1bd4b958266 0xb242034b9782e6 0x106c41744038806 0x10544234407914a) (w 0xdba203c4070826 0x2d410c4b998daa 0x2e763868b569737 0x11da39dc0070e75)) (q (w 0x2e7e32b86590516 0x2e863e7824d101d 0x25625d1c2a50cd1 0x643d64ba5893e) (w 0x1b225d3c00f002a 0x152426082c50caa 0xa8c1b84ba980fe 0x3c00a87b09757))) (q (q (w 0x22c06f4bad927a 0x1c343824baf8136 0x3c2aa80de9763 0xdea5d9c09b0116) (w 0x151431f4bb58702 0x1a1c34486c0976f 0x9ec32c885c9773 0x4f45ba427584ea)) (q (w 0x62a5bac37104f7 0x2dd41b48351020a 0x1ce639c82c10516 0x20c25bac07f0319) (w 0x5cc4c24bbb82e6 0x2dfe5bf818c930b 0x2ef6132824f0f91 0xdba5dfc1750f61))))) (q (q (q (q (w 0x1a5432b4bc18272 0x11ac46588d71787 0x1bdc49b4bc588ca 0xf425e3c6870d1a) (w 0xe7c394876b8ed6 0xe7c3b38b7a9793 0x1bec37a863f0dd2 0x116420a87189797)) (q (w 0x171c5b24bcd88c6 0x9940c68817057a 0x1a9c5e6812f043a 0x224c48186950702) (w 0x18b448088f71676 0x2f3e37083250b42 0x240447b89dd102d 0x1b845e783af07c2))) (q (q (w 0x3540fe81d493bb 0x1d8439c836c979f 0xe7c39cc2bd056e 0x1bec37a8b650d9e) (w 0x2f4e59586c097a3 0x188c20d8bd10c6a 0xcac11a8229106e 0x1a5447d8855066a)) (q (w 0x1ce432c4bd191ee 0x1ce636786cb0dd6 0x1b045bc851f16d1 0x215419a832b0c7a) (w 0x9c3924b6991f6 0xaec151865d031e 0xe6c5ca836d056e 0x2dec3c88767069e)))) (q (q (q (w 0x1ce44fd8b690a7a 0x2f2c2e185bd0b8e 0x23ec481869517a2 0x277448088f710aa) (w 0xcac2d08bc506aa 0xcec45586e1066a 0x101416587768e73 0x105438449dd8736)) (q (w 0x1b1c28f863c96d3 0x2de65c68b7b09b6 0x2d7e36586e916bd 0xa141e882c90939) (w 0x128c33e829d057e 0x1edc5cf865111f2 0x1d7c3b187710efa 0x1bd42de85c716f6))) (q (q (w 0x15143548b5f13f6 0x1b2436188df0a7a 0x240447b86951752 0x1b845e283550862) (w 0x1dc62d08739171a 0x1d9c5e585bd16f1 0xed41e28545061a 0x10fc21e86c90d86)) (q (w 0x23dc45586950482 0x9dc5c687711202 0x1b842d08bc50e72 0x1bd43468bc884ef) (w 0xd424147398df6 0x1a3437a40358a12 0x188631085868ee3 0xeec5afc6eb0df1)))))))) (q (q (q (q (q (q (q (w 0x9de37182768777 0x9de13b86e311e5 0x9de13b86e311fd 0x16125bcc0270cb9) (w 0x1cb43c14b9f8946 0x2ea6232802708ee 0x19625e4c4270e09 0xbfc1b94bcb8d16)) (q (w 0xc041b64bd18602 0x1dc6343877097ab 0x2d7a5ebc2e30df5 0x28d437a4bd9876a) (w 0x4125edc69f09e6 0x188c45d473b8e76 0x12c3344bdd9062 0xc0c17f8b2297bf))) (q (q (w 0x2f8e328865897c3 0x21125efc04917bd 0x13cc23b4be58c46 0x2f965f2894297cf) (w 0x195a5f4c3f306d9 0xa2c5bc4beb8ca2 0x13e427e865c96f3 0x1e8407a85cc97db)) (q (w 0x2fbe3c887690e4a 0x2f7a5f8c6e31201 0x109c4224bf38ca2 0x2fde03f84be97eb) (w 0x1bda5e5c6871795 0x1bda5fcc6a105c6 0x14e425f4a35946a 0x2ff601d846c97f7)))) (q (q (q (w 0x2ffe1da83f70875 0x2fe63508a0517f1 0xb02600c06b149d 0x543d34c03804a) (w 0x2f5a602c00f0032 0x1c743824bd785ca 0xa2c03982c4980f 0x302e15c83709813)) (q (w 0x6fa606c6e117e1 0x9f45fe4c0f849e 0x30460b9883697fb 0x10f25d3c8b7174d) (w 0x642374c1387fa 0x305e1f98702982b 0x1d9260cc6e90df1 0x1ee260dc3270666))) (q (q (w 0x243400c800f002a 0x10263bb8408983b 0x12943bbc1750b15 0x37c0fb80d8983f) (w 0x7de243858681b3 0x18e2610c1750569 0x645d64c238de6 0x188c41b4bad927a)) (q (w 0x188c41a4c259206 0x5cc4c54c2791e2 0x30a624e86c29317 0x18e2615c6950d91) (w 0x14842b04c2d8b76 0x2acc18f8a36985f 0x2bc612c8a9315e2 0x18e22a3c5470c7d))))) (q (q (q (q (w 0x1c0449e4c318b8e 0x152c3e94c338d22 0x7de09781f6986b 0x6a61bc4ab0b15) (w 0x1f4a092c123024a 0x215c47e883715e2 0x127c2528c149873 0x156c23e84d0982b)) (q (w 0x30f637486f49877 0x133261fc4a30b0d 0x4924dcc9b9090a 0xc7415841258222) (w 0x30ea620c67b0cea 0xc42644c3b8116 0x12142644c43899e 0x1c0418f86b8988b))) (q (q (w 0x1442654c478e0a 0x11f42ad84ca9893 0x5d42c34c4b8116 0xbbc06a4c4d894a) (w 0x9de36e8276989f 0x20e2628c0a303bd 0x10ac3844c538272 0xcb61968c1298ab)) (q (w 0x195a5f0cbe10879 0x1612609c4730d3e 0xaa41b84c57890e 0x1d943b0872b04f6) (w 0x37401580da98b3 0x31762fe863c98b7 0x1be262fc6190b09 0xf0437b4c618d9a)))) (q (q (q (w 0x319629584ae98c7 0x17b2633c0ef037d 0x18f22f6c5f109c2 0x19322f8c23f0a96) (w 0x15c0624c698aa6 0x12c2636c53118d7 0x4640d14c6f8a52 0xf7c5644c71811a)) (q (w 0x2022564c713081e 0x1a5451a4809882a 0x31d60b3819c98e7 0x2c1a4c7c161131d) (w 0xf046394b0780a6 0x2026386880898e7 0x68a63bc70d0e05 0x2e41084c798112))) (q (q (w 0x31f60b3858a98f7 0x2b3a63fc54f0d91 0x12ba586c3e5161a 0x5740d04c818a52) (w 0x321604182531907 0x321e355848b0cc9 0x32260ce80510345 0x18da14cc47f0531)) (q (w 0x2b644a54c8b8bf6 0x32362fd863c95b3 0x2240cc4c8f845e 0xc7c58f4c918226) (w 0xa6614c8570963f 0x287a649c05d0569 0x1cb264ac3d716e2 0x136c5a68135027e)))))) (q (q (q (q (q (w 0x19445e14c978f22 0x326e24784be9933 0x2b3a64acc951525 0x106c22e8707062e) (w 0x116264eca1f049e 0x1c1264fc25916e2 0xa045b24ca18e22 0x7ec10081d69947)) (q (w 0x16f42fa863883f7 0xf145eb843e8403 0x32961e08b5897af 0x622653c7170c91) (w 0x32ae11a8ca981fa 0x862656c2410311 0x2882657c7070642 0x1b7c4604cb1845a))) (q (q (w 0x48423f85709967 0x32ce65988d6996b 0x1a5423584650cad 0x66a465ccb31196) (w 0x18345524cb78112 0x32e60548960954b 0x1c1a65dc3910339 0x149c10c4cbd8c26)) (q (w 0xf840de4cbf8c9a 0xfa437e4cc18752 0x331630b87069987 0x1932622cc431889) (w 0x14a42c54cc78aae 0x94c4f14cc98b12 0x332e1a48bc093c7 0x1992666c4a912b1)))) (q (q (q (w 0x1c5c3734ccf8d52 0xfcc2304cd1871e 0x14dc2dd864699a7 0x335e134864a99ab) (w 0x33662c2805f0b11 0x336e1fd822f0879 0x162a66ec6ef0cad 0x5c42c74cdf80ba)) (q (w 0x338e66f867a99c3 0x26e2672c60f19b1 0x19fc25386db160e 0x1ec0c649b98012) (w 0x339e1df835c960f 0xdba510c23f1441 0xd541c84ce98d9e 0x33b62ac864699d7))) (q (q (w 0x3c2677c6170c95 0x191a678c15b0212 0x181c2dc4cf38c2a 0x33de032819a99eb) (w 0x14943834cf9825e 0x2342654cfb8a46 0x286e1e28a1a99fb 0x33fe2f082510c8d)) (q (w 0x3102680c33b0d8d 0x338e33f84a319c6 0x66a681c12f06dd 0x17ec31c4d05810e) (w 0x342625785849a0f 0xb0a685c12f06e1 0x21c0d04d0d853a 0x10e2688c1631a1f))))) (q (q (q (q (w 0x119c2be4d1387e6 0x10541bb4d1588d2 0x34660b38b249a2f 0x346e0188039033d) (w 0x236268ec05518f9 0x13843154d1f8672 0x131413580909a43 0x346c0cf819d1a3a)) (q (w 0x346e3078700898b 0xa52691c7570555 0x109c1bf4d2585ee 0x34a64b183709a4f) (w 0x5400780190f55 0x108457e4d2b91fa 0x42408c87aa9a5b 0x41c08987aa9a5f))) (q (q (w 0x178405181d69a63 0xe42b784849a67 0x13f42d384da8073 0x15be2aa8b36890b) (w 0x2d5a500c2411401 0x643e14b378e26 0x2d5e400800f002a 0x1a8a088c11101e1)) (q (w 0x2a1269ac2890782 0x174467a4a8581d6 0xeae1d581bc99eb 0x5269bc70b15a1) (w 0x1c0a69cc5530ab2 0x258c1b74d3b937a 0x18e269fc1411a7b 0x87c6544d418b26)))) (q (q (q (w 0x15c0af80c09a87 0x306061838706ee 0x26d2061c8bf06b9 0xeac10948bf82ba) (w 0x152c116863c8757 0x2eae0a78baa9a8b 0x1bea6a3c7650e56 0x14cc35c4d4985d2)) (q (w 0x35241ad4d4b8642 0x2c3422e4d498796 0x2c361c384150e26 0x353616682d507dd) (w 0x15fa6a7c5150935 0x88421d4d51890e 0x17cc2bd4d53878e 0x59c4c64d558e12))) (q (q (w 0x308661083789aaf 0x6826acc079031d 0x1b7c42a4d5b9a3a 0x35762f9870690ab) (w 0x9d642e869504e9 0x341a42ec6a90d81 0xebc4e44d5f8452 0x143c17c868e9393)) (q (w 0x35862478a2c8a1f 0x9d613a885510d1 0x193a42ac0f31545 0x105463b48698a46) (w 0x358e0ad898c9547 0x77c01ac0350ae1 0x359e30785849acb 0x1e526b4c3af1ac9))))))) (q (q (q (q (q (q (w 0x11ac3c7479588d6 0x1e4e23587928f1f 0x31b2329c46b0ca5 0x141c01c4c6d8416) (w 0x34be08e8d2e8073 0x1212699c2671a65 0x167c2f844858d0e 0xcb6115832c8be3)) (q (w 0x34d2586c2611619 0xb845fc4d3585ce 0x35ae2ce8a0c97f3 0x25a262c3870989) (w 0x159a04ac0950012 0x2f6a04bc56909ba 0x59c262456789ea 0x15a61448998898b))) (q (q (w 0x22325edc6511415 0x143c0ef4bbb9776 0x184c380450f8dfa 0x2f7c5014d6d8d66) (w 0xd6c180839b01c6 0x281c1b882bf06be 0x280e13a82a50692 0x280c15f82e306b5)) (q (w 0xd7a501c2a50692 0x232c1a48a03003e 0xb045c186891407 0xd7a5efc651054a) (w 0x1c2c3804d6f851e 0x15b409a857c9ae3 0x35d624785991ae7 0x62a6bbc48f0cc9)))) (q (q (q (w 0x24946024d798282 0x6340718ba8980b 0x15ea6bdc275031e 0x56c3d84d7d826a) (w 0x240964d7f82ca 0x1e94301412d8022 0x123c2be4d818ec6 0x11cc34b86569b07)) (q (w 0x92c0de4d858da2 0xdc20dec2190436 0x127210dc14706a2 0x46463c4d878612) (w 0x56c084819c98f3 0x362e0a08d289b13 0x152c31f4d8d8b36 0x211c2fd89109b1f))) (q (q (w 0x364e35a87089b23 0x365634a8a0513f5 0x201a6cbc5930af5 0x1f1a6ccc7c90472) (w 0x36666cc8223045a 0x2af26cdcc611b2d 0x1f4255ec67d0d22 0x15242a788eb16e2)) (q (w 0x164c2ce88e09b3b 0x21a643486489b3f 0x368617f83090d8d 0x2ada568c41b15a1) (w 0x1542c34ab78852 0x128c5624da380a2 0x4ec2ff857a9b4b 0x36a63c5849a9b4f))))) (q (q (q (q (w 0x6326d5c70b1791 0x18e26d6c13b044e 0x230a6d7c63d09ea 0x9d45b648c384ea) (w 0x2bce13a8af296db 0x1a38fc2750e3d 0x9d4391400784ea 0x1cb613a872c8e47)) (q (w 0x1caa392c2750e49 0x9d43b2472b84ea 0x1d9e13a87668ecb 0x1ca23b0c2750ec1) (w 0x9d43ae472984ea 0xb2e13a82ca8ebb 0x1ce25a6c2751699 0x9d44d4473984ea))) (q (q (w 0x306e13a8c1a9353 0x2fba5d4c2751751 0x9d439d4bef84ea 0x277613a89dc8e77) (w 0x316213dc27504f5 0x9d464b4c5984ea 0x30e13a80c2992f 0x18a213ac2751a8d)) (q (w 0x14e44d44d478b66 0x1da63b487a09b63 0x1d923d0c5b30c55 0x52c2bd4db38e56) (w 0x36de38f87309b6b 0x1fc26dcc5490d8d 0x246400c800f002a 0x36f639684da9b77)))) (q (q (q (w 0x10ec21f83f51835 0x370611d8c309b7f 0xd7a6e1c16d0b11 0x165c2bc4dc58512) (w 0x37262d188fe9b8f 0x193a6e5c0fd102d 0xe0c5904dcd84de 0x5946d1819a9643)) (q (w 0x1d7c3ce85ca9b9f 0x3526e8c5ad0f3b 0x374e0448b71013a 0x5426eac38d18e1) (w 0x17d43c841518e46 0x26f43844dd78bf2 0x376e55488f29bb3 0x15c26eecc33001d))) (q (q (w 0x132a6efc47f0236 0x378623f8571005a 0xdba574c29d15d1 0x23f26f1c3490282) (w 0xee44d44de58db6 0x210c20d893c9bcf 0xfcc58c889f12ce 0x37ae2a486369bd3)) (q (w 0x162447585f30b3a 0xd241b7812f131a 0x484087877a9bdb 0x19f44c684ab1aca) (w 0x281c1b7829d025e 0x37b42dd85c71046 0x307458c889f0692 0x112c1f986911bd2)))))) (q (q (q (q (q (w 0x23f46f289350882 0x13b427184e91b76 0x110647e86df1272 0x16245928611085d) (w 0x227c1a4836f025e 0x2c641f982db05ae 0x131c02a84ac885f 0x4bc4bb86770cfa)) (q (w 0xdbc421829d1002 0xd244b38a071bc6 0x10bc4868b19113e 0x11041f984e90d22) (w 0xa24492442f888e 0xc24394877c8883 0x1b24361802317ce 0xee439782c50cba))) (q (q (w 0xa2434a8b590796 0x112e36f88fc888f 0x19d2263c2890589 0x22124bbc67700c2) (w 0x10be2178de98dc6 0x37b63c887870935 0x23f2670c4ab19c1 0x47447e442f885e)) (q (w 0x37c637188fc9bdf 0x37ce07984411331 0x37d60d080eb0345 0x227c6fbc2a5140d) (w 0x10bc49783f31632 0x18fa217cdf1110a 0x4e41b94df98a9e 0x183c6194dfb854a)))) (q (q (q (w 0x37fe112818c9bfb 0x37d40d081650ef5 0x380e34e89a89c03 0x1dea702c7110e05) (w 0x10bc3814e078216 0xa946c64e098d22 0x5bc15a83789b1b 0x2d5c6c6889f0d4e)) (q (w 0xb5c2b98def0c52 0x1c4c38485f30cbe 0xd9427684e309d2 0xa0422a8289110a) (w 0x1c3449c869517c6 0x1a442178e05126a 0x11567048457124a 0x133a610cc210d4d))) (q (q (w 0xb0c3348065090e 0x3074610889f054a 0x14dc6ce888508aa 0x21945f186c90512) (w 0x1a0432882db05ae 0x1c3449c86950cbe 0x138c27487131b76 0x3814704845709da)) (q (w 0xc944928691085e 0x68c08d8e0088ab 0x308615282c2983b 0xdea6cec28906c1) (w 0x24f2649c3791926 0x3f4411445588aa 0x1b8449c4e0186ba 0x382e08d81a29c13))))) (q (q (q (q (w 0x24f2706c48f0975 0x10be348842f1c0a 0x36a2707c2771109 0x1c0c49e4da98e5a) (w 0x37c44424e118d22 0x24e270ac72f1c27 0x22142238e178dbe 0x12cc34283250dc6)) (q (w 0x13a427184ed180a 0x10be217868311fa 0x19da70cc29d0ced 0x11544978691085e) (w 0xa7470a8c04885f 0x13a42768325085e 0x15b436b442f89c6 0x17cc0d2821488ab))) (q (q (w 0x386e0a3857a9c2b 0x2b72158c05d0561 0xe1c63a4add80ba 0xb5c168834498eb) (w 0x42c0cf442f885e 0x41c2374e1d82b6 0x387e12f819b0226 0x2922710c5dd0c95)) (q (w 0x381a5ccc1411732 0xf0470b4e078236 0x388e1fc89a89c2f 0x389649e86230e11) (w 0x389e348860f0e11 0x1962712ce251085 0x1d9a714c2e705d6 0x133a715c3b1077a)))) (q (q (q (w 0xd345b644cf811e 0x11041ad4e2d8696 0x57c0b386289c5f 0x2b62718c4ed09d2) (w 0x36dc0404ad9891e 0x12640a78af89b6f 0x38ce120843c95f3 0x23f271ac7510ec1)) (q (w 0x5842c34e179c2e 0x38e603f82c49c6f 0x183c7138a9d0855 0x38ee4b482db05ae) (w 0xad415980610eed 0x1dde0308cde8567 0x26a266fc7670f79 0xd6421f4e3d8d5a))) (q (q (w 0x1a541448be29c7f 0x390e37489a89c83 0x682722c1170339 0x11c45774e478106) (w 0x16e02d84ae9c93 0x38061d783e91c01 0x18da725c6911495 0x2d43bd4e4d8b7a)) (q (w 0xd2c1ad4e4f81c2 0x2fe65fc8db29ca3 0x394e14283330589 0x1ac06e8e4f0e59) (w 0x10bc468806500e6 0x39560b48a789c9f 0xa9e1538499165d 0x150426084f90c7d))))))))) (q (q (q (q (q (q (q (q (w 0x396603f84c09caf 0x1c9272dc55f0c8d 0x10e272ec7610546 0x15b43924e5f8676) (w 0x1cc03587611aaa 0xff46d68bff0276 0x1c2430b8843044e 0xfcc46886850d22)) (q (w 0x3554713890c9aab 0x305c69f4d5587e6 0x1a544924c178d22 0x398622589391c4f) (w 0x1ba427a82330f39 0xf1450d86fb087e 0x24f446886851aaa 0x398436486c30a32))) (q (q (w 0x246422589391002 0x243460b889e9aab 0x305e3898dfd1c96 0x246460b8d55116d) (w 0x384a6aac801127a 0x3554709c4390782 0x112c49c8c17116e 0xcec400893d1232)) (q (w 0x24f44008c17116e 0x32946f44c179232 0x37f44928713116e 0x20042cd88fd121a) (w 0x24d42258939127a 0x1a445194d559bca 0x305c730c5f3127a 0x1bd2731c9191aaa)))) (q (q (q (w 0x24e2732c6e90b4e 0x384e731844b1c26 0x398e45b87130e01 0x17cc49e86911c26) (w 0x384e48c8d55182e 0x17cc709833b1cc5 0x1a4448c8d55182e 0x1c743814c17927a)) (q (w 0x24f434884311aab 0xfcc6f28c170c5a 0x258c1af4e138896 0x11041628185030e) (w 0x168447e86e3110a 0x379449a8801182e 0x18f42de8b7a8883 0x1de42208e638c72))) (q (q (w 0x234434283670806 0x24d460b88010b42 0x384c22589391bca 0xa9455e892e9c27) (w 0x15fc6948487053a 0xb6c43282d10282 0x1c240f086289ccf 0x15cc733889f1c26)) (q (w 0x24f427684e90d22 0x305c40085a10c5a 0x384e1f98de5126a 0x1b8c44284471249) (w 0x210c114863d0a92 0x24343848623088f 0x112c49c88fd1c26 0x24f4342869107e6))))) (q (q (q (q (w 0x24d460b88010b42 0x106c22d4e139bca 0xd246658e011086 0x2214725889f0726) (w 0x10bc49c8e090e1a 0x116e6f28801127a 0x380609a813f0e59 0x393c442818d14ca)) (q (w 0x1f7c5de8baf0dc6 0x153c5bd88eb1046 0x35ac2de85c70a6e 0x78422086390c7a) (w 0x1054384862911fa 0x1a442b98d3f113e 0x234434284ed09d2 0x116c316893d085e))) (q (q (w 0x305c2d08e33116e 0x379449a8e131002 0x188c22388fc8883 0x1a1434884150e12) (w 0x168471988b708b6 0x20046f28935182e 0x24f4220890d1c26 0x210c6658de8888f)) (q (w 0x1a44384862311fa 0x1e440398724977b 0x30040c685bd0a7a 0x4e431c863d1b5e) (w 0x2ef420d88430452 0x2434223889f172a 0x38cc45b845b0882 0x24f446886851c26)))) (q (q (q (w 0x24d460b88010b42 0x111e73084419bca 0x210c6f4c41b0e11 0x384e2f986910bf6) (w 0x227c4218ccb1c1d 0x384c38484150836 0x17cc2238e33116e 0x200449e86910882)) (q (w 0x125c2bf4441982e 0xa1c0c080f70e4a 0x1b8c442835b06ba 0x1afc2de84db0c7a) (w 0xe8437b86f90d36 0x1dd43bc875d0746 0x23f44ee84030ee6 0x1c2449c862903c2))) (q (q (w 0x1a442b98e6718ee 0x234434284ed09d2 0x20042d0862d127a 0xcac6f28935182e) (w 0x110419d88b7066a 0xe6c37b43a187e6 0x14f435f89a90746 0x18e431e8daf0b7a)) (q (w 0x24e431188430452 0xe844868c770e12 0x2344342869107e6 0x305c40085a1127a) (w 0xcd41958de5126a 0xe86220833b116e 0x1b0437b851d1bcd 0x1b3471388d10d0a)))))) (q (q (q (q (q (w 0xcd41958d970afe 0x168431b85c30b7a 0x116c6f289351002 0x110419d88b70742) (w 0xa1c16043a3982e 0x1c9435582ab088f 0x1d743b089a90eaa 0x230c37983b90d82)) (q (w 0x4d409f81850302 0x18dc2de85c30746 0xcd419588d10d0a 0x116c47e86e3110a) (w 0x34fc220833b116e 0x305c40085a10742 0x390a1d1cde5126a 0x18d437a84978dd6))) (q (q (w 0xe8c2a2853d0d7e 0xcac60b88d10d0a 0x22dc1d0845b066a 0x22121d1c4410676) (w 0x1bac37186f70772 0x16f429e86bf1352 0xe8c31c863d1b5e 0x1684468868511fa)) (q (w 0xcd41958c171002 0xcec45b83a108b6 0xe8e6f289350882 0x1de637583b90ded) (w 0x14f435f8d979352 0x18e431e8daf0b7a 0x1b8c42188850452 0x105438488fd0c46)))) (q (q (q (w 0x168446886850d22 0xcd41958c171002 0xcec45b83a108b6 0x24346f289350882) (w 0x26a26f3c93d0746 0x36bc1a785bd0a7a 0x8a45e086390c7a 0x227c5de841b1086)) (q (w 0x116c1d1890d1bce 0x24f446886850742 0x24d460b88010b42 0x22dc19a832b1bca) (w 0x2dfa1d0c4410676 0x227c42182290272 0x1c241f984150836 0xcec45b83a10be6))) (q (q (w 0x24f460b85a10882 0x20046f289350d22 0xe8e00f873a8743 0x10e2220c7131c95) (w 0x20061e2845b866e 0x2dfe36382e50d81 0x1c925dec70d1c95 0x13d43604c178922)) (q (w 0x2da26f3c69b0dea 0x37bc1d04b698d22 0x383e2a68da09bdf 0x330a709c0310ae1) (w 0x22fa661c7150bc6 0xcec68948bf8106 0x106c4b388429a27 0x32944924e2787e6))))) (q (q (q (q (w 0x221445b844b1272 0x389c3814e439be2 0x110444f87130d22 0x24646f888851c86) (w 0x1c4c71d4441927a 0x110448683a11bfa 0x1f7a220c919127a 0x92c12988231a3e)) (q (w 0x38ba48cc3a1043a 0xa746934dfd8692 0x2d2c4428925147e 0x1a443848e310742) (w 0x38c61d084410c5a 0x18a271dce17087d 0x13b434887091c62 0x1104316857309d2))) (q (q (w 0x2362718c93d07e6 0x38c445b4e4b8476 0x210c1178a169c63 0x285e22083a11696) (w 0x221419d8e170871 0x24f445b8e31142e 0x385e5ac8924942f 0x9544428459075e)) (q (w 0x2ef431489391696 0x285c5b48387082a 0xe8421784ed09d2 0x24f422085730c5a) (w 0x37404388ea8c53 0x44429b85490ef6 0x26c2dd85eb0c6e 0x83c10681d503b2)))) (q (q (q (w 0x10bc27684e3040e 0x10ac220862d0742 0x208c3ef8c330be6 0xebc1e3821d0486) (w 0x38441f98439087a 0xb6c16b871d0676 0x37bc2c986290c5a 0x379449a88b71272)) (q (w 0x354455e41118882 0x2194168829d06d6 0x24d4220859305b6 0x258c46642079bca) (w 0x442107c5fb029a 0x151a088c8850896 0x23c47542d18b86 0x18dc09785490332))) (q (q (w 0x24d42c98def1b36 0x208c2e383af1bca 0x10bc20d845907c2 0x38241d0838d04aa) (w 0x1104442893d0222 0xdb418686c68897 0x18cc4d48da10656 0x8e43ef844b0bf2)) (q (w 0xeec44f88d10d0a 0x1b3c37d869d0d36 0x208c2e386f90dd2 0xebc314844107c2) (w 0x954217841b08b2 0x44470483a1071a 0x1c22225c885127a 0x112c31c85478be6))))))) (q (q (q (q (q (q (w 0x11641f088230b8e 0x10bc348841b04aa 0x38242c983a1071a 0x24d4442893d0222) (w 0x24ba088cde50882 0xdbc103c2a5040e 0x17ec0a68d2912c6 0x379449a84410b26)) (q (w 0x112c08888428897 0x44649e8629113e 0x4443148dfd113d 0x10d4681819c8fbf) (w 0x37cc3ef83490742 0x210c48c83550722 0x24f4314889f0896 0x38ec6f288b70222))) (q (q (w 0x1f7e08888b70676 0x1c3422f83af1c5d 0x53c392442f885e 0x1b1c2a78db690cb) (w 0xe840bf88d11b72 0x385c08849198882 0xafc1438918942f 0xcac186814f0586)) (q (w 0x81c4ee821b1a52 0x164c088844b0d0a 0x227c6f289350882 0xb12103c93d0c52) (w 0x914143833d00e2 0x1d743b287490e56 0xdb40a78147053e 0xf2c1e6820706de)))) (q (q (q (w 0x23443428a170772 0x112c1a483a102fe 0x24f4314889f0222 0x91649e86910a8e) (w 0xf2c103895f0ecd 0x16f429e84db0772 0x18e431e8daf142e 0x227c1a488d10d0a)) (q (w 0x24d42c981110c52 0x9142a384411bca 0x389c12a842f1272 0xe8434887df0862) (w 0x44422588430692 0x44649e8629113e 0x199a103c2a915f1 0x3892122c305061a))) (q (q (w 0x1a4419d843f045e 0x11041f98111121a 0x112e08d819e885f 0x22da217c42f116d) (w 0xd6a217c42f1cbe 0xd2421c8a07056e 0x59c1c3837a8a8f 0x10bc088890d0742)) (q (w 0x24bc2c1867c8c53 0xdc449e82a50e12 0xb5c348812f0562 0x121c59742b1913e) (w 0x227c58c86288fbf 0x37c4442842f1bfa 0xa945c8892e885f 0x26a2314c691053a))))) (q (q (q (q (w 0xbac364453f8a7e 0x1054209862a9087 0x13a41c38a9d06ee 0xe84220862d09da) (w 0x23466f98884916f 0xa243288a030581 0x227c31489251233 0x263449782b3116e)) (q (w 0x390c34282d70567 0x37c44428111121a 0x249670383a08c53 0x131410e8c2d0ae1) (w 0x162c3bb8925033a 0xe842208387116e 0x35942dd8dea898b 0x24e41e6882304c2))) (q (q (w 0x131444f88d10dbe 0xebc220862911d6 0x37c44428e43085e 0xe84088890d11fa) (w 0x167415988ea885f 0x110434282d7085e 0x24d46f888851c86 0xace088890d1bca)) (q (w 0x4bc1b783f30561 0xd241d08167113e 0xe841598167113e 0x37c44428111121a) (w 0xace1308e448563 0x1c22217c24316a1 0x131615885f30d22 0x17cc08885891219)))) (q (q (q (w 0x131449e46298562 0xb5e16d82d70856 0xac2b881d50bdd 0x23f44928c1d0062) (w 0x1114224870d089e 0x1dec49e8ddd098a 0x5940ad8c6705ae 0x17cc314816102ce)) (q (w 0xb6c088890d0562 0xe8427684e909c6 0x1d92015c4410c5a 0x62a088c78d050a) (w 0xb0a158c06b027e 0xb5e24d8047009a 0xb6e28f85170d8d 0x36aa1d0c23d16a1))) (q (q (w 0x4ec0c4442b8c2e 0x131638587048883 0x86402c831b0569 0x94418dcd27084e) (w 0x20a4693880689c7 0x16ac36b44e9901a 0x138e30b84e289db 0x2234418842b1175)) (q (w 0xbfc155451f915e 0xb022d5c2c1058a 0x1dcc2024629809a 0x1a462f1850e8d0b) (w 0x1bda3bdc2690e2a 0x2f2445d48238dd6 0x117a442c88d1062 0x6b4108489f864a)))))) (q (q (q (q (q (w 0xf441638404916f 0x1c8c39587730ede 0x21f4215888a87a3 0x1016437882d1112) (w 0x1dbe14483bf06c1 0xf4e1e982cb0ed9 0x1cac13c476d85c6 0x1dee1f4877a84f3)) (q (w 0x23463f586e11005 0x2d8a475cb4b1075 0x23f61c6811507c2 0x225a486c33b0589) (w 0xe0c1be48eb91d6 0x24be14882be924b 0x345a49ac3b51045 0xcec5c64939870e))) (q (q (w 0x257e6918760927b 0x23f21cfc39f0dad 0xe1c59a48fd84c2 0x104413f82dc9407) (w 0xac1bd837d0816 0x2af600f8c02942f 0x2be600f80250589 0x2c66346868b0dad)) (q (w 0x1b023aac7550b55 0xd8259ac5150a3a 0x18a5b4c283077a 0xb8c15f4b91816a) (w 0xb0c18486c4977b 0x10ac41e46c58656 0x300e44c89131256 0x123c60ec78d0f29)))) (q (q (q (w 0xfa44464c2d8912 0xe1c0ce4c33901a 0x105442689bc9a07 0xcac3b04d178056) (w 0x13f43514d23866a 0x345e68b837e9aa3 0x1d826cdc3b91ca1 0xaaa6d5c3f707fa)) (q (w 0x122424784db0eb6 0x377636786f48eb7 0xd92677c71319dd 0x16415a4de5871a) (w 0x864299870880b3 0x37c612b88069bdf 0xb02314c0470c51 0x18a42be80490086))) (q (q (w 0x37ce27d86c88c53 0x136a692c0331a49 0x2ec26f9cb7b1be6 0xf241b04dfd882a) (w 0x10543824e078506 0x124403784bc9c13 0x385e152866a9c23 0x1eba712c38715fd)) (q (w 0x23ac3fc4e2782c6 0x2e4e0a38b9291d7 0xe341378ac908b9 0xac2074e2f8056) (w 0xb7601582dc881f 0x287a4bcc02b12f1 0xac1ee4a1f8056 0x28e60158a3887bb))))) (q (q (q (q (w 0x2b3a51bc02b146d 0xac56f4acf8056 0x26f601589bc95bf 0xf62549c02b1525) (w 0xac55943d98056 0x3e015800e9567 0x2ad257dc02b15f5 0xac5b84ab58056)) (q (w 0x56015801496e3 0x233a00cc02b0031 0xac5d948cf8056 0x2b260158ac89767) (w 0x2022578c02b15e1 0xac60a48098056 0x327e0158c9e982b 0x327264ac02b1929))) (q (q (w 0xac5864c9d8056 0x34ee0158d3a961b 0x376269cc02b1a71 0xac6e94dd98056) (w 0x374e1a786d68057 0x1b0436483030939 0xe7e1a7839e8607 0x542718c2e90521)) (q (w 0x1eba0a8c8cb01c6 0x38ee644819d02ae 0x324a6e9c6eb1ba5 0x206a188c4150622) (w 0x247a721c26104de 0x204a475c87d11d6 0x2d2c4144e45801e 0x1b22727c80d100e)))) (q (q (q (w 0xfe43b24e518676 0x399e71287be9cc3 0x2b565b28ad50df5 0x36023b5c7290ed5) (w 0x1eba734c9a907fe 0x93c3e34e6b8032 0x2b525d0cba104b2 0xf7c2074ad58d2a)) (q (w 0x6400a8e449cdb 0x4c13f8e669c8b 0x180a733c017001a 0x264a737c4d309aa) (w 0x10a416e499384aa 0x2f41d582189ce3 0x26c01e40bd82ba 0x39ce1e086fa8757))) (q (q (w 0x39aa73ac6cf06b5 0x1d92735c00f002a 0x1be273bc3b1077a 0x8f43e34e799cea) (w 0x39f6248857c9cf7 0x86273fc6510cb5 0x10a46574e819a96 0x3a0e2148d92995f)) (q (w 0x39f2742c6a90e0d 0x37c440d4e7d829e 0x1a5432e49c7938e 0x3a1e07781d89be3) (w 0x352744c22b0f89 0xf742874e8b8172 0x4ec6a14e8d8e16 0x264c12588309a87)))))))) (q (q (q (q (q (q (q (w 0x202673388089d1f 0x76405081ad05b9 0x622748c3dd03be 0x203a749c13b043e) (w 0xb7274ac26f04c6 0x1c0220ec423083a 0x1aa44bd4e978a56 0x43408f87c29d33)) (q (w 0x389c4514e9b8fca 0x178c6578e8c9c4f 0x39aa657c70b0c2e 0xb72735c5570aba) (w 0x2e406b4e8d8816 0x3a7e35686c69d3b 0x3a861fc832f0879 0x1fc2746c4111d19))) (q (q (w 0xb72751c16902de 0x18f2752c41d1446 0x13d425d4ea78a6e 0x57c12b819c9d53) (w 0x2cae2f98b2a9d57 0x3ac00481630251 0x3ab66a582168253 0x21fa757c0a703a9)) (q (w 0x34b416e4eb18d2a 0x1e9c0ab883c9a5b 0x45451c83649d67 0x3ade3928dd69d6b) (w 0x380a75cc6a90ced 0x8fc3f14e038d36 0x3af60ab88129d77 0x3afe2e985e10031)))) (q (q (q (w 0x1b0a650c41b1941 0x1c22760c6c90a32 0x1acc6b84ec38d6e 0x63403d87ca9d8b) (w 0x1b22763c21d04ce 0x1aa433c4ec98a6e 0x3b3635984ac9d97 0x352e10c8d4b0e11)) (q (w 0x1ec2767c4911b79 0x388a768c15d02ae 0x5bc3d74e2387ea 0x14b42654ed382d2) (w 0x3b5e18289dc9dab 0x1d343b24ed986e2 0x3b7611f8df89db7 0x36aa511c4211445))) (q (q (w 0x108c1bf4edf8e4a 0x3b8611381888847 0x2bf2771c1af03ad 0x2b3c23143d787ae) (w 0x12546de446384c2 0xaa46d94ee58932 0x3b2e2438eca9dcf 0x372774c54f0d8d)) (q (w 0xcfc63f4eeb8176 0x39861fa8e609ddb 0x3bbe35a84290e05 0x1eb2173c2e707a5) (w 0x3b82778c15702ba 0x1f45844ee18276 0x2c462a58b109de7 0x1c1277ac07d1455))))) (q (q (q (q (w 0x289a77bc7030a5e 0x8fc6ac4a27847e 0xb143ab8d229ab3 0x381c4614ef98b56) (w 0xd844e488509df7 0x2fbe29e8bee9dfb 0x19ea77fc31d0d71 0x1ad463b4f0180ba)) (q (w 0x31de1ec83e7081e 0x6400780150f51 0x3c1617e8efa9e07 0x206a65fc615197d) (w 0xa747654f078466 0x10862108e709d97 0xa244528bdf1265 0x3c262aa80d69ce3))) (q (q (w 0xfb469d86b507b9 0x3c3611d843e9e17 0x3c3e06b83150689 0x4aa788c41d06f5) (w 0x76c07681af1766 0x93435282f305f2 0xbce3958e7681db 0x63217cc9e30fb1)) (q (w 0x2e0c4404f1380d6 0x143c77783dc9707 0x3bbe1a589a887bb 0x108a78ac2630c9d) (w 0x1bc5154423855a 0x3c661978e769e2f 0x38f278dc6b314c5 0x3a045314e3d8d56)))) (q (q (q (w 0xd6a740c42702be 0x44c5214f1d8506 0x3c7e03782c29487 0x3a3a698c1171a61) (w 0x13e45d44e8f8382 0x2ade3128ab69e43 0x396a568c71315a1 0x16546af4f2384da)) (q (w 0x369e2b58da69abf 0x36da792c59b1af1 0x119c6d44db79196 0x34b651c8d2c9b53) (w 0xaa404c3671011 0x119c6f6402b801a 0x38be3898e2e9bdb 0x2f2235c46b1859))) (q (q (w 0xe0418840bd8022 0x30b61288cae8623 0x3b92657c6871c05 0x1a2471e4e0388ce) (w 0x1d6e248875a9c7b 0xf42232c4651be5 0x166464b43d18736 0x20261c38808992f)) (q (w 0x11aa015c26b0055 0x139c05e446b8d16 0x37ce2cd8d42817b 0x1d6a348c70b0d21) (w 0x2e34232475b88ce 0x35e603f8d7888cb 0x3b962a180771b79 0x3a92793c2eb0d85)))))) (q (q (q (q (q (w 0x12f220ec41d163a 0x15ba58ec4bb1dca 0x36da2b7c6250d66 0x1272772c2bf0042) (w 0x6bc10a4cdf99be 0x3cae143835e9e53 0xe60d180390995 0x1f92796c61318d1)) (q (w 0x3b0a797c23b0482 0x18e2761c6250852 0x3c22798c7251bae 0x154c6794f098176) (w 0x3cce0b787b099e7 0x3bf275ec15d1d79 0xd341af4efd8512 0x3cde02282aa9e6b))) (q (q (w 0x129c0b780851721 0x105477b4b91855e 0x17cc6fe892a9e73 0x22162f988849e77) (w 0x10fa79ec0370ae1 0x1fc0c74a7394e6 0x3d06097837a9e7f 0xcec719818907e6)) (q (w 0x1b7c4494f438b26 0x10c41cb8f431e8b 0x18e27a1c9a10dca 0x164c0c4813b110a) (w 0x24ec46d8f30910b 0x4d42f985451bfa 0x62431c863f00e6 0x164c44282b1031e)))) (q (q (q (w 0x3d1e77e88b0910b 0x2e345bd4f4990e2 0x15ac1af872d057a 0x36a42bc86d508d2) (w 0x3cec5c6c63d0a7a 0x269c2c9865f1dfa 0x3d2e3968b7a9e77 0x3cea7a6c6df106d)) (q (w 0x63c0c48073026a 0x3cee2c98f3f0562 0x3d22220c5930881 0x3d0c44285bb1e76) (w 0x3c141ec48859342 0x1f3454983af1866 0x22741c98d590562 0x232c446886f1096))) (q (q (w 0x3d0c2208885105e 0xf664d085930dca 0x21c452385e71e8d 0x2dc2220c2411156) (w 0x205c1f4845f15fa 0x221642b84130fa6 0x8742208f4d0dbe 0x110611a823f0452)) (q (w 0x20bc3e68c331525 0x1104446884b0726 0x904114823f046a 0xf664d086e507b2) (w 0x1cc09a85f51e95 0x63c0c48d410c7e 0x164c46088fb0562 0x17e424286c28883))))) (q (q (q (q (w 0xcbc21e8b8d061a 0x1cb43958a731cee 0x23ec43c88ab0882 0x63c03982b11182) (w 0x197c79f8189026a 0x9fc1be432f8b26 0x268436f832e8883 0x236c2a28f30865f)) (q (w 0x24aa425c63f1276 0x2e32523c88b10a2 0x222c46d87251bae 0x291c34384fd0b26) (w 0x1cc09a884b0cbe 0x3cfc158818f0312 0xf64197870d0b26 0x1cbc44c432f9342))) (q (q (w 0x39dc60d843d060a 0x21bc44e8a730762 0x223438688a49097 0x29ce36f88aa948f) (w 0xd2c1af4a938482 0x24ec49582891df2 0x1c340c2888b0cbe 0xcbc54985930562)) (q (w 0x258a57ec9a107b2 0x21441af86971bae 0x1c9449d892b0512 0x15ea5c6c5931a2a) (w 0x15b41a680e91c2a 0x1ec2619c593171a 0x6940ed87e30136 0x15b41a680e902de)))) (q (q (q (w 0x222c5c68c3301c2 0x62c03989030bce 0x8fc10e83e915fa 0x104c2c982b10e1a) (w 0x26841ec832f1526 0x69611a882881d3 0x1c340d280e9108d 0xcbc11483d91526)) (q (w 0xf641978241148e 0x69636f87f481d3 0x10ac48140e981d2 0x1b7c47a832f906e) (w 0x3c6421e43d98276 0x3a41ec4a478876 0x1cc395884a87b3 0x4d41ec88cb111a))) (q (q (w 0x166c0c781890086 0x1a4c42843d99342 0xa24601484b91ee 0x16aa549c33b058a) (w 0x2a4c28f45ab850e 0xf640c2813b01d2 0x3a4376813b080a 0x4ac2888d2a880b)) (q (w 0x6bc0d580ed0176 0x2840ed81df01ae 0x110478840ed87da 0x26c7878bae8257) (w 0x4ac0b781690f56 0x20dc40b85e301da 0x1f4c77082330abe 0x87447a88ab11be))))))) (q (q (q (q (q (q (w 0x26c09081de81db 0x15f428d8da88257 0xfb636a834d12c6 0xe5c07486df01d9) (w 0x1e403f806507b2 0x166c37284050316 0x3bf444c40ed9342 0x22921ecc86f0bb6)) (q (w 0x224c44b83d90e16 0x862076c0e901da 0x101630a83d98176 0x11062e885df1a55) (w 0x166c0c4813b065d 0x144626388f6865f 0x193a28fc45f064a 0x19243058d2b0aba))) (q (q (w 0x104c38a84050882 0x205c4258cc29527 0x20dc54987d30462 0x87443c812f0276) (w 0xfb44f4835e9097 0x212c0c5807f00e6 0x21e447a82b1065e 0x1b22197c65f0b36)) (q (w 0xcba1f6c2e905c2 0x3b44d080e90dbe 0x1022074c1a51e8a 0xc4c16e40ed8596) (w 0xcbe6d38c968597 0x10262ed85e3102d 0xece1d983c30ec9 0xf261db83c90ec9)))) (q (q (q (w 0xa3c6b784751361 0x15ac6c287909097 0x120a4d8c57b169a 0xd2c1ae4a938a02) (w 0x2e36087881295fb 0x5041a48c0b1331 0x3a60748f25134e 0x34aa534c10f14d1)) (q (w 0xb8421f4c038aae 0x378a605c3bd06c2 0x3a44d04c3387f6 0xdc402689d881d3) (w 0x3a40d249d9829e 0x3456238888e81d3 0x130425f84731d9d 0x3616036818c9adf))) (q (q (w 0x205a3aac7230ea9 0x1df41a9477b8ef6 0x3b3e09f8f129c2b 0x20b26c2c13f1b09) (w 0xa8c39d4ef98452 0x3c3e14182749e0b 0x3c3a71fce3f0589 0xd6c787c8cb0692)) (q (w 0x3c4e1de8daa9e23 0x99c3244f198e4a 0x19c2bf87d30be6 0x3c4c21e4f31808e) (w 0x3cc4392833b087e 0x230409d82271b5a 0x9441ee4dad91f6 0x1dec4558dad106e))))) (q (q (q (q (w 0x205c47a870b0812 0x3cc36f88571206 0x3a407b80ff01fa 0x1ac18282f287bb) (w 0x1dee1ac82c5057e 0x10fa529c14114a5 0x90419d843d0ef6 0x147a3bdc0f701fe)) (q (w 0x1c34127888500f2 0x109c3bd88ab18ee 0x240c42b88fb1182 0x2fba28fc0fd102e) (w 0x63431e8daf008e 0x17ec4ab8da71abe 0x3252442c13b0452 0xe4c45587d30e1a))) (q (q (w 0x224c0a0877b144e 0x205c44288370a3e 0x230447d88571206 0x3fc07e86ed0dbe) (w 0x267a074c3dd01d2 0x3a636c80e90b36 0x269a1eec6a914c5 0x15ac2bd451f81d2)) (q (w 0x1c7c39b81028ef7 0x52c5a648859196 0x941ad414b8e4a 0x15b470d4bef910a) (w 0x386e1268e909b5b 0x22140a8856d0af5 0x3c4e19d8e4a9d23 0xdfa28fc51f0349)))) (q (q (q (w 0x2d406b4d139a26 0x3cee1c881a29e63 0x19627a1c34108c1 0x3cc2b84f478512) (w 0x223c42a83609e93 0x3e4080872a90ab 0x1b7c48143c98792 0x3d3e1d789f49e97)) (q (w 0x3d461b0834d1751 0x31627a9c2a51a51 0xa941b84c59851a 0x3d4a7abc3491eab) (w 0xa9456c4f53829a 0x3d660a6857e95b3 0x289a7adc1411ead 0x11c443a4f5d8282))) (q (q (w 0x238e2cb88e29ebf 0x3a4a598c2a51661 0x11d432d4e938b36 0x8c4583465b8516) (w 0x3d8607e88d2960f 0x29727b1c26f12a9 0x123c52e4f65854a 0x3ac0934f67854a)) (q (w 0x77660781dc9ed3 0x3d9a607c6131d89 0xa9448c4ec58b32 0x238e2c988e29233) (w 0x2be25efc28917bd 0x306a3b6c8850eda 0xecc6df4f678f1a 0x17162e2863e8767)))))) (q (q (q (q (q (w 0x3a841d94dbf8a82 0x3dae1178d068767 0x3db65f182b71645 0x117a7b7cf37057d) (w 0x15e27b8c41b04aa 0x2212233c46708d2 0x23c26844699b5a 0x9ac1c384609ee7)) (q (w 0x2d0e0af8b429eeb 0xa427bbc30d01d9 0x1d8415f87510042 0x3de635682a51842) (w 0x52a2e2c5450b89 0x17320a5cb4d028a 0x70c1b045cd8ed2 0x3d444474769838a))) (q (q (w 0x2d9a7a8c28913ea 0x38027bdc07708ea 0x1cc5c04f7d80e6 0x3dfe0398a649703) (w 0x15f27c0c6d513e9 0x38043968f838ada 0xf0c199843e9f0b 0x15ec0258dec8787)) (q (w 0x1dc1a94f878af2 0x45c2b84f898976 0x3e36392874a9f17 0x35027c7c71f0ef9) (w 0xafa6a0c5f50b7e 0x211a7c8c663050e 0x2dea7c9c8290446 0x16fe31e86390b7e)))) (q (q (q (w 0xeca5f7cbef11a5 0x12244d843b38f1a 0x21960a388649363 0x3e0a7c4cf89097d) (w 0x11cc6eb872510ca 0x123c10384bb08ea 0x3e5607c88d29f07 0x17327cbc56b0b99)) (q (w 0x3dc3964f9989fa 0x15547754f9b81fe 0x2fbe1a48bee9dd7 0x1ff2799c1691e65) (w 0x123c5144f9d8a3e 0x3e86113843c9f3f 0x20127d1c0f31b89 0x5bc1bf4fa5934a))) (q (q (w 0x4fc24c857e9f4f 0x35f62b68d7c9f53 0x37b272dc2671cb5 0x102c1d64fab89e2) (w 0x19dc03084ac8817 0x26c42bf40618cea 0x26c611389e48ceb 0x3e9a7d6c3090555)) (q (w 0x38c4424fa7855e 0x246c2c888ec9f5f 0x37141e489f491db 0x3ec636d88869237) (w 0x1ffa7d9c6e10a3d 0x220c13b8bb502ce 0x245c49186590512 0x105434586871596))))) (q (q (q (q (w 0x227644e890b1276 0x227644e893d1169 0x2ee248bcf471245 0x183c5cf4f478a92) (w 0x112e046844a9f6b 0x199634586890cc9 0x3ede4418c631169 0x3c32653c269194d)) (q (w 0x8415f4f0d8676 0x397614f8e5c9f73 0x1c943c885c11109 0xd247884fbb9196) (w 0x26627f80989e23 0x1b0a27fc16706fd 0x9ec1b84fbd8d2a 0xd2407b80ff1cba))) (q (q (w 0x327630b8c9c9f7f 0x6e27e0c70b188d 0x7cc07783a90396 0x1384273856283e7) (w 0xcfc46c89a69f87 0x1b7c40b88ab0fa6 0x874128825d04b6 0x6227e2c5d10c92)) (q (w 0x33642574fc78272 0x1bf4167868e9f93 0x162407781f30372 0x3f142e8864909c2) (w 0x99c2b141f399ea 0x192427084e703e6 0x158a0f9c5d10c8a 0x192427084e704da)))) (q (q (q (w 0x32a267ac5d10c8a 0x23cc6ed88170276 0x269c36f88370fea 0x191467a8fc304ce) (w 0x3f142e88649043a 0x240a0f9c9a103e6 0x110e13984430e0a 0x110c13489f71155)) (q (w 0x110e1d787d3043a 0x205c2218d1f1385 0x192410e862d0396 0x16e44d387d31f8a) (w 0x19140f9855f0dbe 0x347c40b41cb8ba2 0x87431682631386 0x1b7c4d387d30c92))) (q (q (w 0x174432281f30abe 0x3bc2c488f28887 0x20dc40b81b91be6 0x22ac19f86c899eb) (w 0x110c3fa8cf504d2 0x1bf4349868f059e 0x26844d385b90396 0x7cc2af86df0fa6)) (q (w 0x192432285371f8a 0x12fa0e5c5d109c2 0x1cb20f9c18d03ee 0x110e26d8131026e) (w 0x347a347c07d0fa5 0x96c3244cf5846e 0x8f411387c89a3f 0x20c411287ce9f87)))))))))) (q (q (q (q (q (q (w 0x181c0e54fc59f86 0xf9e1f386fc9f97 0x1fd441b8df3102d 0x38226f9c6df10f2) (w 0x1b7c3d54fcd8c12 0x1a4c66188169f9f 0xa2477e8be301fa 0x1b8428f887911f2)) (q (w 0x330e36f87f50e2a 0xc946048e2d0e5d 0x23e420983af08be 0x37cc1b0835f1c0e) (w 0xd5414480fd0a3e 0x1b7c3fa88fb1182 0x3f4636c88fe9c0f 0x330c2f18e070811))) (q (q (w 0x268c36f88f71fa2 0x215a2f1c7150dc2 0x37cc7e84cc38dbe 0x178c13486e104ba) (w 0x2b2c48145e38dbe 0x178e2f186df11e6 0xb126f9c49f0b09 0xa2403f8a6705fe)) (q (w 0x37ce3068df29c0f 0x37fa634c60d18d1 0x20244814dff80f2 0x3f4e36f8d2a9fa3) (w 0x1b7c2f1826f1fa1 0x148400a84ae8bc7 0x1f459d85109fa3 0x144646f87d310f2)))) (q (q (q (w 0x176c220860d198e 0x3f4a663c26f0e2a 0x1b7c2884fd38aba 0x192443486071fa6) (w 0x9bc38a8cc71b9a 0x359c5d645118dc2 0x31a4277800f182a 0x9bc7e5851115c6)) (q (w 0x14942b045118e2a 0x175451e4c698e12 0x331e1e68f60947b 0x37360c6801f0311) (w 0xaa6154849914b9 0x372262c60f0989 0x23c43b4a5d84e2 0xf2c78e4f618f96))) (q (q (w 0x3a462348e909e3b 0x19a27e9c5bd09b5 0x2fcc0c68045008e 0x2fce0b680f08cd3) (w 0x36ca5e8cbd10879 0x37340c6834f008a 0x2e545e8836f06e6 0x36ce37187aa97a3)) (q (w 0x3f563b387b50d45 0x280c4808ca51155 0x23dc36e88790db2 0x329447b4fd79206) (w 0x27cc33788aa9fb3 0x240c36c8901194a 0xe2c47b86dd10f2 0x240465289f28cdf))))) (q (q (q (q (w 0x19bc36c88f70dce 0x19be1c586dd10f2 0x1be47edc6e9195d 0x3f6a7eec5c70776) (w 0x3f644804fdb8dd6 0x2c7c15a4fdf9156 0xe2c48189f31496 0x3f5c45581630cde)) (q (w 0x22ac71289028717 0x3294480438b8716 0x1b7443c88f70db2 0x38f4360438b8716) (w 0x389636c89008cdf 0x2e2e5588b8b0afd 0x3f5e1348acf08b9 0x23d27f0c265102d))) (q (q (w 0xf041ad4fe38dbe 0x187c30c8e449fcb 0x3fa62e984ee9fcf 0x1b644358ca510bd) (w 0x10e27f5c6dd1026 0x3fac4334fed8782 0x4c00680170f5a 0x3fae661886a90cf)) (q (w 0xfec3d889691055 0x13fe1f984ff0f7e 0x21227f4c5e11fd1 0x343d583c10dc6) (w 0x32ba7f7c013002e 0x298c3df836d05fe 0x10e421d81e71056 0x1b3c374870907e6)))) (q (q (q (w 0x1be437d8dc70afa 0x165c4278bd918c2 0x19f42438fcf10d6 0x3400980170f62) (w 0x371a17fc27f10c2 0x3aa27f8c56b0b4e 0x213c7b34ea989f2 0x1afc7c44ff390c6)) (q (w 0x10e47f988230d2a 0x3aa43c8877f1fde 0x19f42438ff1109e 0x21ac2cb827f10c2) (w 0x3400b80131f9e 0x57c6934ff590c6 0xfd41fb87bf1056 0x9fc009800d002e))) (q (q (w 0x15fc3188d809fef 0x5c0f081bd025e 0x139c431884f05b2 0x7942bf41bd8a26) (w 0x10fc0de883303d2 0x3fd41f98ff71fe6 0x14b417f8ff11d52 0x1ec433e84870a52)) (q (w 0x3fbc2cb886104fe 0x5c0098fcf10d6 0x1eb43d48513001a 0x6f6009800d002e) (w 0x21640de84ad0cf9 0x6f6009886104fe 0x315217fc22f0875 0xbfc42d860f153a)))))) (q (q (q (q (q (w 0x20cc36f886b1fde 0xb6416987b112d2 0x5c00687ab0f5a 0x1eb413f84ff0026) (w 0xb4e009800d002e 0x6f2256c60f1ae1 0x1ba47f941bd85a6 0x1a544fd86c31046)) (q (w 0x34042a1853b0f4e 0x1aa4009800d002e 0x6f47e7886b1fde 0x3400b87ad0f52) (w 0xcec7de41bd8026 0x3400b87a705a7 0x3400b87ad0026 0x13fe3548feb0026))) (q (q (w 0x1ea62b885bb0df5 0x329434a88491a5e 0x130c3d387ab1fde 0x3f3c43586770cfa) (w 0x9fc43081bd09fe 0x4c00680170f5a 0x1b8c4fa8812837b 0x15c42dd86f90d9e)) (q (w 0x21ac3d687a71fde 0x3400b80131f9e 0x130c2388c988987 0x3f3c43581bd0f4e) (w 0x215c009800d002e 0x204c6ce87a6837b 0x6f40798fef1a5e 0x5c3d68fcf10d6)))) (q (q (q (w 0x1fa44338013001a 0x2a74640858a837b 0x19543d444c382ce 0x178467644ff88e2) (w 0x1eb636d87aa8f53 0x3400b8bdf0f4d 0x7a431f484f8026 0x176457048598c6e)) (q (w 0x213c733886c90c7 0x215a3f4c1bd0fd2 0x1fa4427c8490dc6 0x219e2fe86368fd3) (w 0x2b86389860f0c99 0x2d624eac38713a9 0x1fc0f94c55879a 0x2d94724865c83e7))) (q (q (w 0x4c00b800d0f56 0xd6427f8a349903 0x1a5442787ab1902 0x5c0068cc310d6) (w 0x30f2640c0f30026 0x320442f4c3d8b7a 0x1a54428884e9903 0x330c4358c8110be)) (q (w 0x32062ee857090d7 0x3cfa661c5cf0c91 0x5cc20e4ced8b46 0x132c2f98ea6883b) (w 0x11bc2c54d9d8b0a 0x36cc4094e6790d6 0x3a9e34d86f49b67 0x1eba79fc41b02ed))))) (q (w 0x3e2c36f801b0b8e 0xd644284feb8b76 0x3fbe34a8b650df6 0x204c36f87af0f4e) (w 0x36ec3d58feb0dc6 0x137c27287b10c1e 0x3fae435846d09d6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,58337533764408135539343493),(26,990909029432852621),(28,547232368923240973745765163144),(44,126455515504783),(45,1035941177416278159),(48,8781695141207252517064),(74,109961364504713),(75,123159329702032),(76,9887945740058032709636),(94,67103020661321796974485639),(96,62266801009150399167463567),(97,2150098844208105591415719610859524),(108,62870636590030026458628232),(116,76473081297118850762317849),(118,32038858770779428822024222),(136,2150185509078721687468452836917285),(146,959366236432547868),(148,7822243731756700311687),(149,66498779238544706290983045),(150,954862087519248519),(165,982952804196371692332576399364),(168,16321605477540953281576964),(210,16979787800),(217,999920078253432979),(222,12886237208),(229,1153060607929073883),(238,36558191927280464109599749622318907532),(249,67103315484924366876311577),(251,122060219670551),(253,67405731727066671241920652),(256,4612122917624928198688),(258,552174456161016907438387986568),(259,463919145969704967),(263,3579064714899979952159),(269,47832447107091),(290,56631426015279),(314,17614035677211269650723988750433665028),(315,99512312578073),(316,163425616602537183589726994436),(317,14647012062339038109700),(328,10773348927599370608644),(330,98967590576260),(331,12081004709),(332,8117526769665295294612),(333,12080947332),(339,56631627538439),(340,3800425643783823237127),(341,10847144912193109417990),(344,396364597642297351),(345,7859182271293958594710),(346,126455515504774),(357,860289795288826018),(360,4612122915974922108945),(361,68726859538497),(363,12027736546106405347376),(365,6375989296),(366,102266259734690),(371,307041168638452088749129244700),(377,2150098845719558045365482201071620),(380,60754389189383771959099408),(383,436884902144081951),(385,1648376844091261006),(387,30239925592079),(389,990909029768831124),(392,77380661330747888502218912),(397,77077507502606249610174614),(406,35737282273297),(407,144295343788495851535017823142750097448964),(425,1459221259950268420),(453,136903426236569),(463,441397847553171511),(464,35738288857105),(465,19949194611137382822518790),(469,59243416400319521383055493),(473,2150158270771006118245676462899229),(477,68725651234845),(481,35737148063773),(484,262463237855265752723526688774),(488,10967429195439072645667085652584349700),(489,307041168638452088749129302044),(491,869299194237804701),(492,67103020796430335752716433),(494,1148539963052384367),(499,9445872506202152771757),(502,5369077797),(504,1135011022027219100),(513,1432179870104207390),(514,68009715161141307633746065),(515,106115690315806),(516,139103322218524),(517,869298094726373530),(519,1148524020670759074),(524,77380661164109754017374368),(526,4503227301542266204636248473313425),(528,1148522919883980959),(529,1040432130981879958),(533,1148557008301383839),(534,1144019871287582878),(535,53330676531217),(544,1139534415615656142),(545,2150158270771006118226982751887364),(547,29139608338437),(549,7859218300090709098629),(554,549493036447842323),(557,35738289143853),(561,633883637574105654933947916441),(562,15052980062794107363376),(563,51682952798275),(564,1906764406486337091359701582528516),(565,30226798351064124178899015),(566,887298196832829572),(567,896305396087570564),(571,1459208065542299652),(572,12027736550504854511622),(577,112163609419908),(578,15053034108739421585474),(587,309522188201359284755134529580),(589,12027736546106405347334),(590,1648378493358686254),(598,1148557009174143191),(599,1035941177416278150),(600,1035945575865442438),(609,8486470657789723353222),(610,1148557008301646014),(611,55528894365704),(615,8560226109437932413073),(621,15053020595190753755202),(623,923326993851793540),(625,77077507516117048425160854),(626,932334193106534532),(628,6125021676480437141532),(629,986377388634980484),(630,441403896880578610),(631,119860593524899),(639,64380760693730304969900069),(647,77380587498732847067537556),(648,1139534415212847257),(655,1139537711398584407),(671,17614238560735380151424580822902341649),(675,292768064666525749),(691,68726255394893),(692,55529028624404),(695,77077544328550300773507217),(710,9408852905719019782279),(725,88859811120689798562496517),(735,1010191112170181829038381989917),(738,436897547534204957),(742,307041169708493860410606764060),(753,139103321989303),(758,1135030266232471708),(760,436900845800595473),(784,968387732626989206),(788,396364601467633671),(797,3579091739247529664529),(809,213861857525859),(813,55531914469381),(818,7181492294),(820,31133566538780734719729671),(822,9445881511752878506183),(823,267426181646271479103239962668),(826,2150185510288016491508000931102724),(834,14462535618802949144606),(839,116557896818697),(840,77078356066347187910713492),(849,13429788191944442740780),(851,1148524020133961878),(856,1148536115969646727),(860,131407076245678),(866,59378996994056),(911,1751936540138848260),(912,67102393472023290916814995),(913,1769950938648330244),(914,1787965337157812228),(915,67102504287595721995239566),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,55528894365734),(921,3350797),(924,309517654212963832241597022236),(925,19949194611137382822494212),(926,3350805),(929,3318043),(930,3350811),(934,3318049),(936,3252517),(937,3350821),(938,252559717282651716904162476036),(939,3252519),(941,2150158273491089243907087965470759),(942,1769972931565568044),(943,14352044320389790793794),(944,1783483730447679532),(945,14499618272979467206722),(946,1819512527466643500),(947,1842030525603495980),(948,418863904819781661),(949,262462633392378466706752110620),(950,168797667561954888862771115236756950237190),(951,454899300049330196),(952,8389484636),(955,14429773959),(956,68726724976693),(957,423388398658183190),(959,3252549),(960,3318085),(963,3252551),(964,3318087),(966,14942340130748496445506),(967,218259904036963),(968,14610298737421724516418),(969,224307217989731),(970,222108194734179),(971,3318109),(974,262472305979671133941301526556),(976,9371954918371362455710),(977,3318111),(979,80273342496868),(980,8302034745000006516893),(981,116558031536260),(982,136898996650116),(983,1134987379439861884),(984,139647775719556),(988,963850593599782998),(991,819735405523927094),(992,1035908187637710950),(993,684627416702812184),(1005,126453501706289),(1007,109408320004134),(1012,10939588632),(1016,1008886589873487968),(1024,68723839320109),(1028,9408978994412750373017),(1033,810728206269186100),(1041,68726724984891),(1049,711649014467035166),(1057,43984559145005),(1061,454903698095767557),(1063,1335348),(1064,59380406329364),(1065,7084373967159050666048),(1066,8117526714682196795428),(1068,3579082729849251946527),(1070,16039903312),(1073,9445746392767196111008),(1074,14647106643980540108804),(1075,3579082729849252077599),(1076,1153045214430617760),(1077,163),(1082,59380406452277),(1090,1033125766064871882756),(1095,55529901097013),(1102,7181353014),(1103,9445602264933595349041),(1107,1134992872366907445),(1115,57430876234641815261855886),(1119,5866771764703707406471),(1121,262463237818372264577114210310),(1123,11544076425),(1124,7268841412844082880644),(1125,67),(1126,391848905400533023),(1127,1148541615004549255),(1128,83571205636120),(1129,32989040254996),(1130,1116972980930379896),(1132,292763116058705949),(1134,563005483657994257),(1137,1008916275814670423),(1141,8264573720276410548248),(1142,9150593976835685163095),(1150,990898033041580185),(1158,4362371080),(1163,59380809351221),(1164,477438192128548917),(1165,262473816140654823666065055750),(1170,824258248752439446),(1175,88255274414896243519307780),(1178,68726725025851),(1180,9408708772936409096342),(1182,876609),(1186,292766964819165215),(1187,292766964819157021),(1188,954873080286290009),(1189,3800466180030908219465),(1190,8265105215405815439414),(1191,1008923978503233625),(1192,828761848849604741),(1193,6383316631413488566420),(1194,9408852908468268966048),(1195,436896997308620825),(1196,140202162643142),(1197,463909248217432086),(1198,4464575988282216226838),(1199,262474118076966323544475885574),(1200,544759509646406076895413289100),(1201,423386749323337750),(1202,34088551882774),(1203,391847256133115935),(1204,140202162249881),(1205,56826191963905616159858828),(1206,954847243776589854),(1207,1013428127551529110),(1208,270245118056046617),(1209,292763116192899097),(1210,9297884160865784561694),(1211,130857454854279),(1212,869299742987010207),(1213,60480052568134),(1214,77076142159802075190575246),(1215,9408852909568585900192),(1216,1148541614803132575),(1217,4464548966684452061216),(1218,140202162446495),(1219,968372885997912094),(1220,810730402070560798),(1221,1148536114828992671),(1222,127008023060630),(1223,123709487833241),(1224,869294244422164616),(1225,869283249036443676),(1226,84122639171612),(1227,116561186119852),(1228,30240126828564),(1229,900804048113434676),(1230,1116976830227611700),(1231,16980574328),(1232,2072696),(1233,16980017204),(1234,139648245604404),(1235,2072628),(1236,262470492037476332793191841836),(1237,7933005284632488460420),(1238,77380661164109754017243289),(1239,118210990096519),(1240,35738154688537),(1241,105007722922016),(1242,5866771764703841648776),(1243,86321931657268),(1244,136904701452423),(1245,959379434061930643),(1246,1148522920622260386),(1247,83571273211928),(1248,6641553030194527731764),(1249,954851641957023808),(1250,7895931627206777421888),(1251,725163659088871452),(1252,1153060607592603709),(1253,8301741982433502462088),(1254,57429880105953286979477646),(1255,1153045210403151953),(1256,9445881507353287975065),(1257,1143998428126150710),(1258,968380035038994585),(1259,7674552683927042113669),(1260,36573585135079029607907335),(1261,16711745608),(1262,32038895686789422668677150),(1263,16711860310),(1264,959379434061930644),(1265,7416307274094698725521),(1266,4362567712),(1267,7416419867933875028113),(1268,14227513381),(1269,4362387492),(1270,32989040255012),(1271,55529364185141),(1272,7121289990348647751840),(1273,141303956013120),(1274,55529364168754),(1275,35738154696721),(1276,7416419867934143488133),(1277,68727664844860),(1278,83566440783896),(1279,45633759518740),(1280,711652310518341665),(1281,1148524020133732502),(1282,67627213692964),(1283,34088551882790),(1284,71333560125763488272449669),(1285,55531914428469),(1286,436900846807621664),(1287,16711352344),(1288,100063947628598),(1289,436899746289025049),(1290,116551789707302),(1291,869295895434592406),(1292,562985691106377760),(1293,68727664549933),(1294,2081017),(1295,77378373727307818400473245),(1296,436900846807228433),(1297,77077212197062438848536726),(1298,109959552278600),(1299,436897544044462097),(1300,396356904081195033),(1301,436897547266080776),(1302,53331213467673),(1303,66497856896837421320347788),(1304,436897547266080836),(1305,140203706269759),(1306,563009333827764284),(1307,869298644079460514),(1308,851279847053607069),(1309,999920078253449373),(1310,1148538315798208669),(1311,55529699713062),(1312,109960827248721),(1313,66497856775238581711151237),(1314,1121500773102297238),(1315,14905446628856108064800),(1316,3247018815225137127449),(1317,1153061708312879287),(1318,1148548761561579679),(1319,3246874672546250293255),(1320,391848905400434719),(1321,819741999438700567),(1322,30240126844950),(1323,3247018808627060588566),(1324,396364600662450198),(1325,14228103277),(1326,68009752068149049088393352),(1327,68723839246368),(1328,563003284097769497),(1329,1148548761762848927),(1330,3246865665346995552261),(1331,55528894283784),(1332,66498779238544706425299091),(1333,62870636653085369849487502),(1334,68725651243059),(1335,563000534983155732),(1336,17046675565),(1337,16980115520),(1338,454903698095915033),(1339,716158662482231443),(1340,959354142341644435),(1341,67623992074260),(1342,62870046267194771252543621),(1343,66499000599473590939918484),(1344,16913473660),(1345,2039932),(1346,8191075032088595030158),(1347,292764215905927199),(1348,4612122919274195181597),(1349,68727664844892),(1350,68727664451629),(1351,17046085669),(1352,53199193175658590463164552),(1353,114912388489348),(1354,9298023808193998979227),(1355,7084252354570109820981),(1356,16711680064),(1357,1148519072331456665),(1358,122060220588185),(1359,16711581748),(1360,2039860),(1361,1148557009173881015),(1362,8302025743298712887456),(1363,562985690770677785),(1364,954873080286224471),(1365,113260906135695),(1366,40135395950617),(1367,60480052420678),(1368,4058747615362071183382),(1369,633883637795502616463772221585),(1370,633902376256405123706014400657),(1371,9408771818932743168154),(1372,963857191877664901),(1373,66497856833787026402869393),(1374,2550308869),(1375,77380661164109754487013520),(1376,77380070868302694383354000),(1377,123709488226502),(1378,123709756727494),(1379,118210789040275),(1380,5172571580286572660634116523557012),(1381,1148541614467588279),(1382,954849988259815447),(1383,869298643609600157),(1384,140202833617055),(1385,1035946124144730265),(1386,6789217052029918945372),(1387,66497856833789775383339156),(1388,3800466180030908145719),(1389,423386198426673174),(1390,828754151395762311),(1391,633883637574137181230851162269),(1392,9408852905719489896608),(1393,9445872500153832251552),(1394,8486358059002946265241),(1395,116561186119863),(1396,130857386434599),(1397,140754602934383),(1398,828750302635278469),(1399,117111142907997),(1400,77378373727310567179542673),(1401,2048766033420227578026672261546020),(1402,71938096822548198350643345),(1403,1040435979876753583),(1404,3221397509),(1405,633883637721715641268445642897),(1406,32989308690452),(1407,1148524020201087142),(1408,869299743725125656),(1409,846777897163235461),(1410,10200973336),(1411,3246955735690275635217),(1412,396356903946559496),(1413,8486403092793753395252),(1414,77077322904561123455115417),(1415,1148541614467629206),(1416,436897547266064401),(1417,9445602261633180622909),(1418,141302345400513),(1419,1040432681274491015),(1420,7181320242),(1421,495452589698654246),(1422,17614096578915487627562936575818088454),(1423,131403989049519),(1424,824258249356419222),(1425,60480052568102),(1426,140202833797270),(1427,963870386419851397),(1428,105562780467249),(1429,140200484135007),(1430,59378527240209),(1431,56631627399206),(1432,463926292795433015),(1433,105564995960997),(1434,7248404551),(1435,1148541614467588255),(1436,138548129792049),(1437,14228258865),(1438,109960827043889),(1439,9664495665),(1440,3800452665933491224649),(1441,7121271975399778410649),(1442,140754602934335),(1443,9445881505698315427862),(1444,1351821),(1445,1148518522441425049),(1446,982952804196371692332576325636),(1447,122407650373614628820762655),(1448,35738288914449),(1449,810733703222796349),(1450,2416123921),(1451,981897982155882520),(1452,68726255222837),(1453,436899746289295385),(1454,1747438441694011396),(1455,68725651243067),(1456,8117414159882596360340),(1457,66497856883338167377436820),(1458,563009333827960868),(1459,436897547266064392),(1460,35737685041172),(1461,118210788769887),(1462,262474420603587145679784525828),(1463,11207573540),(1464,869296994543485073),(1465,7674638256168252833801),(1466,396356901530705942),(1467,1117020816196427975),(1468,59380406067205),(1469,15053020599039849799746),(1470,7822234725107067043972),(1471,7382630445),(1472,396334361341009925),(1473,8486312982319238406196),(1474,3579082731499056005151),(1475,3579078226246403088413),(1476,26598692568999499179171848),(1477,77380660758733005022347286),(1478,64381941429492603098791988),(1479,968373436358566035),(1480,8523301086194899755143),(1481,47832917008403),(1482,34088551653395),(1483,968380035106267295),(1484,3247018808627530489881),(1485,67102393472023290447011975),(1486,1148557007630377119),(1487,127008492937417),(1488,725166955476254736),(1489,56631426072631),(1490,140202162643145),(1491,981897982156210240),(1492,2804229396311583113222),(1493,47832447205383),(1494,139652608147660),(1495,62871559003799854209179781),(1496,1148557008100139198),(1497,539803519761609985081052635269),(1498,869299193969549462),(1499,436899747296026656),(1500,876624),(1501,7932964725840985636894),(1502,33538124857380),(1503,9371914363979785453700),(1504,279253416822431769),(1505,68726255534148),(1506,2064451),(1507,16912310332),(1508,1153061707239055519),(1509,7181475876),(1510,5111781306086673683860640257933472),(1511,31240428001224638872843214172353298568),(1512,17614055959622989180855672228494385174),(1513,1148539963521728592),(1514,247725470584791078),(1515,563000535318634528),(1516,68725651284027),(1517,56631627382837),(1518,1004420927289032734),(1519,56631627276341),(1520,3800484178484821090336),(1521,59380540940324),(1522,1135029716073283614),(1523,1459210814321369092),(1524,105007051849766),(1525,59380540940356),(1526,55531578957860),(1527,18135916674773720695455750),(1528,16912916604),(1529,968374535534575763),(1530,9408974489713611079710),(1531,396360752573235225),(1532,20771337619641134942900394858547036164),(1533,3579064710502470434824),(1534,108312969494662),(1535,562985691508899871),(1536,396347005926055943),(1537,8302016734450324963473),(1538,119860593524836),(1539,77078319276461627291467966),(1540,55528558632965),(1541,292763115857379348),(1542,1482876),(1543,1148557008704381135),(1544,968390480399360030),(1545,563005485335814217),(1546,65894390187793823386845316),(1547,119989097659022580941733892),(1548,68725651497020),(1549,1819512527936503857),(1550,262474119626695511910847709250),(1551,118210990366855),(1552,56628540211208),(1553,37782953690066077199343648),(1554,122609976639518),(1555,1004420927825969182),(1556,13503503106795475697710),(1557,68726255386672),(1558,631425892895399069224497496212),(1559,1008921229187940551),(1560,4612122919274195189789),(1561,3210026233041367851033),(1562,954842292349968457),(1563,127008022642823),(1564,77379074744119415330291728),(1565,1044947826981871749),(1566,68726725288027),(1567,1040453574143320214),(1568,1044962120432009350),(1569,1044949476249747589),(1570,8560244127685135638726),(1571,1153061707776245966),(1572,7674750867053080666247),(1573,923348437818286213),(1574,999917328266616967),(1575,52292129844532700460974216),(1576,66498484090639526938181777),(1577,7895918079571503816727),(1578,68726255165469),(1579,14899929159),(1580,9683596973179999703731512337621482112832281657348),(1581,7674638256168252850309),(1582,3579064711052628590623),(1583,140202431144134),(1584,68725651431484),(1585,563017030878896181),(1586,1076486768202145926),(1587,981886983952621719),(1588,77077286141691661699842238),(1589,927837191354376335),(1590,122607224676495),(1591,1035950524204638342),(1592,7416419879479216906373),(1593,563005483322449973),(1594,7932969247039242313876),(1595,9408979015304142626978),(1596,6789217058628868120709),(1597,57430433512784046031290513),(1598,118210789040281),(1599,59380137852945),(1600,1013427027301343380),(1601,6789122482486937452679),(1602,828749752879423623),(1603,56631426146377),(1604,828750302635262087),(1605,3579082729849721847839),(1606,3579064714900986396703),(1607,3579064714900986667039),(1608,55616491367525793297211525),(1609,1035932380249383086),(1610,77378373727300121617735825),(1611,17614177713508382658974751463701684228),(1612,68726389776452),(1613,3800425643785501351944),(1614,633902377437019262421562548381),(1615,477902286077402023408285507729),(1616,1148554809076883615),(1617,743162665241452636),(1618,68726255263797),(1619,9187491980684071280797),(1620,3246865665347264126998),(1621,3579064696205866115094),(1622,3579064702802667421716),(1623,37782953658532082238308398),(1624,436900846807277585),(1625,1015875),(1626,990909029500035205),(1627,5903647236803349586053),(1628,4462669916623847844076646281920645),(1629,614076294640315697284754096276),(1630,9445881514501254799550),(1631,77379554422519023688474774),(1632,8043649714781443809426),(1633,9445746397715938058400),(1634,9445881514501254660255),(1635,562980193548083225),(1636,14430101654),(1637,279253417023758361),(1638,140203236450511),(1639,131398552535110),(1640,1121523865665151129),(1641,9445602261634255159359),(1642,1013431972687224913),(1643,77379554490089513994952861),(1644,14899929223),(1645,436884901674221599),(1646,4612240016713468903485),(1647,33551602663459632861003820),(1648,1040453574142976135),(1649,1121523315238314166),(1650,140202833797255),(1651,292763116192899092),(1652,67624126308374),(1653,1116998273120780341),(1654,544975689233932308),(1655,77077323026172059369865375),(1656,968373436022988947),(1657,8302025738900263403679),(1658,35737684910097),(1659,720660063086346249),(1660,720660062951104521),(1661,1153061706366836926),(1662,7674750867053080682629),(1663,8302034746649542385821),(1664,7382630465),(1665,7121267459154894831764),(1666,7416311777694326096007),(1667,3579082729849721454623),(1668,8486502191234996043910),(1669,83016819294246),(1670,11207573512),(1671,7416419867933875028103),(1672,7416419880578728534151),(1673,824250001340768316),(1674,108308673822773),(1675,9408663730892821413952),(1676,1148541614467506329),(1677,1153061708313141463),(1678,968374535467376775),(1679,9445746397716004724881),(1680,9371954918370355814558),(1681,217710416314417),(1682,12080947341),(1683,1148518521434792086),(1684,3468384250457051414550),(1685,119860996194508),(1686,77075699505508196780597405),(1687,99516071190662),(1688,86321931657350),(1689,8301958157414907936913),(1690,110016271317448633482649637),(1691,1148557008301441183),(1692,1013429776953188487),(1693,9445881514498435940514),(1694,3468384250457521315862),(1695,3468384250457521315865),(1696,4464548965035184226333),(1697,3247018799279601066009),(1698,3579091737048036663313),(1699,8265145769249180598430),(1700,563000534513369133),(1701,77077507502610097900871830),(1702,1135012671898681519),(1703,12027736547755672788998),(1704,13429788191944442880044),(1705,562985691710218269),(1706,77078319276469324007080126),(1707,1040449724912951449),(1708,436897544044445713),(1709,64986552030352146263359623),(1710,1153061708312854623),(1711,436899747228540953),(1712,463924093772177433),(1713,1040449724912705683),(1714,66498779292603295183642772),(1715,140202833797318),(1716,66498779292587901819453501),(1717,544988887534608416),(1718,1153061707843379407),(1719,1182076984553959105691805419026237352963014660),(1720,1148557009174143198),(1721,396364600662237203),(1722,463918595274121235),(1723,495452590436966473),(1724,3247018810276327923732),(1725,217900419161441518918893109254),(1726,423386749323124755),(1727,1144032513120985220),(1728,262472306053458110236139733022),(1729,3800425643785635569686),(1730,3247018810274784419847),(1731,1648378493358686247),(1732,7932928713543084351635),(1733,3468384250457051414553),(1734,4464575988282216079385),(1735,3579082729848781930513),(1736,1144031963700273247),(1737,1148544913472209071),(1738,68726255222820),(1739,20771378196846996932004104412875571244),(1740,711654512695975969),(1741,68723436593188),(1742,532374972720942586811900428320),(1743,963880279541031001),(1744,5369094183),(1745,122060220211335),(1746,1040455223679312073),(1747,409875950441062425),(1748,30830486416546749686530052),(1749,14610298723676822274079),(1750,423386749323370515),(1751,436900846807654432),(1752,17614238560735380151456110419145769004),(1753,80273342496820),(1754,3468384250458863296519),(1755,21761550277852453192908804),(1756,60479649685552),(1757,1008926177124515936),(1758,262470492037476332790507159556),(1759,3579064709402958495773),(1760,4612122919274195460125),(1761,122060220588179),(1762,55528894382100),(1763,4464535452036943650886),(1764,1117009261793714201),(1765,954848886466486293),(1766,396334361072549893),(1767,8191322730618124664967),(1768,262472305979617089645590052891),(1769,563003834994483255),(1770,7416460411875863240837),(1771,119687567288493311217205314),(1772,9408911456361258516642),(1773,963886881912594521),(1774,68726725247027),(1775,990909029500002437),(1776,8117526773515532419205),(1777,391847256133115929),(1778,7121289988698641997972),(1779,68727664918605),(1780,1148548761762930847),(1781,436900847076180041),(1782,262474119257666047147497807878),(1783,77077212287150924137488534),(1784,68726255288356),(1785,123709488226505),(1786,828750302635253896),(1787,56629010030645),(1788,436899747295658001),(1789,463904850170863641),(1790,1148557008100139191),(1791,396333811316736017),(1792,15089828501747556081668),(1793,262474421489161483201370275844),(1794,1148554810150625470),(1795,454903698095988761),(1796,1153061707239137463),(1797,7859141725702904152197),(1798,3800425643785501352004),(1799,40135328849937),(1800,396364600863916039),(1801,990909025943101573),(1802,1747451636101980164),(1803,60480052314167),(1804,130857454854183),(1805,626464157218677831915835392145),(1806,7933059319581075726472),(1807,492749102924242514252317917318),(1808,77379554490085665703985309),(1809,2150158270771006118245676999958572),(1810,16711843964),(1811,76167972019532010070442038),(1812,55531914371117),(1813,15089914069593136472110),(1814,262474420603564631530274086916),(1815,631417429234187251788138356884),(1816,10773389486384832880644),(1817,436884902143983641),(1818,1319612968828518444),(1819,999917328065093785),(1820,40135395934233),(1821,623977396291208191541576237180),(1822,33551491928950896100589612),(1823,2398315446752919068680),(1824,68726389776437),(1825,869283249036984348),(1826,981897982156111924),(1827,6789122479188201316487),(1828,117107921231941),(1829,436884901540003869),(1830,4612122919274396975184),(1831,6678424000340991131676),(1832,7248412737),(1833,55529699647496),(1834,959367336615452819),(1835,3579064709402958495752),(1836,396360752573218841),(1837,8302034753246343700625),(1838,262463237744594294381683556356),(1839,4362584124),(1840,14905446628856175190060),(1841,1010196854899879905952627441696),(1842,68726725271643),(1843,968356393055731844),(1844,144295676237479092629783422816950273032236),(1845,9298172442926566744188),(1846,9408708777335999340706),(1847,1576312652513779742),(1848,1144040761403940917),(1849,563009333223759925),(1850,67623992074276),(1851,14905446628856040955950),(1852,563000534983155748),(1853,5756032705080064180249),(1854,3247018815225338454023),(1855,56631627382820),(1856,77077507502606249610174617),(1857,1148544913472086175),(1858,1153061707239112815),(1859,66497856775238581576958099),(1860,5608458752490387791896),(1861,53199193144132843315757192),(1862,869299743725289634),(1863,725165861937610782),(1864,1906764406485414754156016104947716),(1865,4464503896049669316628),(1866,1013398437112578076),(1867,1153061707239252167),(1868,131398552559686),(1869,6678405983748827086872),(1870,62870599701049876713406600),(1871,56630217932847),(1872,35737819275296),(1873,8264965591174996852832),(1874,4503148070659668846165739286274198),(1875,68727664771149),(1876,418883149025058886),(1877,8301863596116719902868),(1878,72241804224151581202047130),(1879,56825896815999337094086789),(1880,98964436000820),(1881,5645383803774993989662),(1882,55617266207344130883035289),(1883,2150175607069896720337864199553028),(1884,127558852329583),(1885,1143993476699136025),(1886,6641544022998964535348),(1887,1013431426018943123),(1888,7248404528),(1889,140201625510047),(1890,463918595274367001),(1891,4563987867900825495771967178088470),(1892,14026637360),(1893,1044962114592628775),(1894,77077839584549018143350918),(1895,396364598112100359),(1896,1144001726795407492),(1897,9297983259302731743356),(1898,7674777890300112265352),(1899,32038895686789422534418462),(1900,2150093893354938003046468040245270),(1901,1301598570319036460),(1902,436899747295600657),(1903,2150098845719631791801134055735300),(1904,3247018805876670799892),(1905,66499000473372251483439244),(1906,178277874168990781025231642630),(1907,17614360195764928077432756408097587204),(1908,60479649480721),(1909,62569327548896197049720968),(1910,59380137992209),(1911,2150158270771006118239079124811820),(1912,7084265880767993774144),(1913,48383411126289),(1914,436897547266080785),(1915,140754602811582),(1916,6641539488606366998553),(1917,262463237818372264576107577350),(1918,9445872497398072647700),(1919,131407076245671),(1920,1044962120431755399),(1921,981897982156275784),(1922,163424709834326936883669647364),(1923,8264843959344669401113),(1924,62569327476838052316414088),(1925,633902378470208070085325897885),(1926,53330676514845),(1927,2150150837085366486082543669100548),(1928,2150150837689940085365348663181316),(1929,53330676457501),(1930,9445746396615687774361),(1931,436897547266080775),(1932,17613609744135224265723275030141386756),(1933,9408879931165477626015),(1934,68723033915437),(1935,40135395950599),(1936,3431418694817707868166),(1937,8302034753246343667857),(1938,4464503909243540373512),(1939,60477233561645),(1940,67103463518288104782012566),(1941,29140413743109),(1942,9445881507353221210272),(1943,702645111263600673),(1944,62870046294216368882516103),(1945,1144014921337593988),(1946,29139474219027),(1947,10847144912193109417993),(1948,1153061706232504503),(1949,614076294640315697284754079880),(1950,990909029164556421),(1951,631407757753816320918481420422),(1952,104465954168855),(1953,77378373754333815083630737),(1954,16980033590),(1955,7181443145),(1956,120960574849045),(1957,2081021),(1958,16979836958),(1959,103910627254322),(1960,3726584616047455150086),(1961,3800452665933491003423),(1962,56628540227606),(1963,56628540252182),(1964,3468384250458058186783),(1965,463918594066391065),(1966,3579064714899308617745),(1967,108309143920693),(1968,6641516992599805034512),(1969,9408852908468268966041),(1970,3800425643784830115865),(1971,262470492037476332793661702193),(1972,6641530511650326749316),(1973,3579082729849721724959),(1974,495455339551694897),(1975,88859811120687052333809673),(1976,77380661164111953040498841),(1977,8560226109437798195345),(1978,77378373754333265394868369),(1979,33551602487808252008824862),(1980,2251609940427193382806885113397292),(1981,454916894584545285),(1982,15089828501747556081673),(1983,396345906414428165),(1984,55530907729973),(1985,144296839433687198352009781320542367268919),(1986,1012661551713521343794266554372),(1987,17614339982689639249970322231486152776),(1988,97926681133960457836109894),(1989,990909029164490905),(1990,1301576577401798660),(1991,1463706163987136516),(1992,4095641094161359568901),(1993,1144001177240477729),(1994,270246217769000979),(1995,2515281262251871046538346673750044),(1996,307042076882487434695022231580),(1997,15089733919008555704326),(1998,9334863232799689334808),(1999,3800425643785031548953),(2000,292768063861022745),(2001,81920394698802),(2002,139647976374296),(2003,1040435979809448071),(2004,3800452665933490757639),(2005,507587456404766858270768422918),(2006,10847185470978571689990),(2007,1033125767164584837124),(2008,117110068936756),(2009,139103724306519),(2010,1148544913673740489),(2011,7084360440965059412075),(2012,26390829277189),(2013,20771337599837721755763337266649415684),(2014,68726859538480),(2015,8052379075887457752606388582031381),(2016,9408979014756534567118),(2017,711647910324084761),(2018,864777999537676313),(2019,3246874672546653085716),(2020,8486502191234996043975),(2021,1153060607929049303),(2022,9445881507354026451127),(2023,139098019905668),(2024,8486484173537817460935),(2025,1010196854899879905402200621122),(2026,307042076882518952194490089516),(2027,633893309312767021187264168093),(2028,116556621684789),(2029,4612240021110173220910),(2030,309517956628949234728290336797),(2031,138552693751861),(2032,954869234680340508),(2033,16980377696),(2034,562985691106394148),(2035,9408843898519966613556),(2036,1013431426018992285),(2037,8228216214916783194244),(2038,562985691710398512),(2039,68726255484981),(2040,4464530950636675080262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735402,get4 s2735402 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735402 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc0c680651b39 0x3c0c237846d1cce 0x188c4198229141a 0x3fac3e185a10be6) (w 0x183c6dd87ad11aa 0x137c27284eb0f62 0x2840ea44e590d6 0x23560798aee8f5b)) (q (w 0x1a54144885116ca 0x21ac23687ab0f4e 0x2142236cfcf0f5e 0xa3473a4aef8d2a) (w 0x36ca146ca8d0796 0xbd456b446d88da 0x15ac732857895af 0x18363068cd89b3b))) (q (q (w 0x25fa733c60719b1 0x1b342be497f84de 0x3f3e38581ca9e07 0x3b727f5c3cf0ded) (w 0x4e45134edd8b42 0x1a9c02e8afe9fe7 0x58c3dc4ff58702 0x20c3dc4ff782b2)) (q (w 0x3dc39147b98112 0x19441228be09ff3 0x2f86007846c848b 0x34e62ac8d390032) (w 0x1924434864f0c12 0x21479848698e1e 0x3fee1e386fa9e63 0x27da7feca6d13e9)))) (q (q (q (w 0x8ac21f49f78486 0x15745d64fff8672 0x2a3c73c50018aae 0x1e32547c5c7079a) (w 0x170c31f50038912 0x2d82803c541200b 0x8cc41485dd0246 0x1b6c4a05009843a)) (q (w 0xec79e500b9206 0x37c29380d48077 0xd045674f3d84ca 0x403e1aa829aa01b) (w 0x3fb230dc61b0b11 0x1dfc23b50118676 0x40566ca892aa027 0x31025dfc16d177d))) (q (q (w 0x13344784f019e02 0xbc13b888b14ea 0x5b45df8bfd100a 0x3c0414e82af02ce) (w 0x2efe49585730cf6 0x3a5fec5a10319 0x3c062f285d51e7a 0x22ec2a5802b0fc5)) (q (w 0xdbc0628fe510b2 0xd2416682cf1286 0x16ec44582970dbe 0x211c452803b0dc6) (w 0xa040b081671afe 0x3a80bc59d025e 0x20a480cc5e50baa 0xa6c01d8bfd046a))))) (q (q (q (q (w 0x405c402827700fe 0x128c02f84a911e2 0x2efe0978573177e 0x2dde5df86e516ed) (w 0x18e43f1821d01a9 0x17cc63685bb144e 0x168409785850076 0xb341778b77005e)) (q (w 0x15cc13b829b052e 0x319c0ea4b779692 0x20a445d85d504c2 0x250c73c83cd0782) (w 0xa5c36f82cf05ea 0xdc2dd86e31116 0x20140b08d7f0076 0x2dde5a4828116ee))) (q (q (w 0x3a561c4a91585 0x2efe01d85d90b9e 0x2efc5fec6e30535 0x2dde5bb891f1586) (w 0x1b8c4148c551115 0x1b7c01d89430bba 0x1f8a5dfc92b17fa 0x2eb42d08a271e7a)) (q (w 0x59c2f285d5100a 0xf0473888291176 0x16ec0978e79079a 0x31b636f894298cf) (w 0x222c14b82ef18ce 0x2ddc5a4892b0502 0x2dde0178bbf123e 0xea633c2771009)))) (q (q (q (w 0xa6a5bbc6e316ee 0x247c5bb8d7f18ce 0x240a14dc573177e 0xf3473c4b7797fa) (w 0x2eb42f2882918cf 0x16244a185b30a52 0xec2dd86df0b16 0x2ddc371888b0502)) (q (w 0xa6e481900b0536 0xb9617582e5087d 0x240a294c06d149d 0x2e845e74a4f8dc6) (w 0x32a403c88290fc6 0x2bba5bbc12f031a 0x289c3f14ba1830e 0x17740fe891f01aa))) (q (q (w 0x3f441481df03aa 0x2ddc10e8ba10316 0x222c097829705de 0x3bc0ea4b779256) (w 0xf341b04ba181d6 0x2ddc55c4bcf81fa 0x1940bf8033006e 0x4bc0c586df1286)) (q (w 0x31aa654c9110b36 0xbbc17b80d51e7a 0x8943f18295059a 0x1946548f33108e) (w 0x10c40c4818b043a 0x166c5e78829025e 0x244436f89431116 0x14543c84c6b8502)))))) (q (q (q (q (q (w 0xb444ab87250c7a 0x247c3f180671b22 0x8741348265031a 0x211c6d388db1276) (w 0x6fa033c9110b36 0x2e840ef81bf8b6a 0xb3c17b806712a6 0x20a40978f33052a)) (q (w 0xa0436f8943179e 0x31ac07f80f701e6 0xbc5bb40679116 0x3cc0338ab90066) (w 0x5fc36f894318d6 0x19e21889110b36 0x19c14bc2f5052d 0xa6c481900b149e))) (q (q (w 0x1f8c09d8dfe80cf 0xbde1278265108e 0x148c31c80d71d75 0xb7405f82190be6) (w 0x2eb46af8847035a 0x16ec2ee85e5123e 0xdc0ea81df0b6a 0x21b47468295005e)) (q (w 0x1c6422f4a4f9a4a 0x177448f8d5f080e 0xbdc37281df0b76 0x1b7c4a18bcf1052) (w 0x2ae6177859b0502 0x16dc29190010c4d 0x2d410c821101b6 0x23c2313c847080e)))) (q (q (q (w 0x1fc48f80df0abe 0x258c0c58d9100ca 0x1f8c31381e10276 0x43c1af87b116aa) (w 0xbbc55c80f3006e 0x349414b82f7149e 0xa044458bcf1052 0x24442cd86df1286)) (q (w 0x240c03386e306ce 0x397201bc29b2016 0x3dc07f80678772 0xdc44cc89ed1e3a) (w 0x24ec44582978692 0x1b7c4a1828111b6 0xdc45286e30282 0xde14d89111206))) (q (q (w 0x222a17bc3491fc9 0xebc1e0891f2012 0x189e21c8e33087a 0x189c3be83050e51) (w 0x38e415f865d08ee 0x1bd44958c0917da 0xa041da83c51276 0xdc45d86df1286)) (q (w 0x196449546279206 0xa0431386cb0cbb 0x1b2c140865c8c4f 0x1b7c4a186270dee) (w 0x177414c46279206 0x1b7c53889428533 0x22ea313c9030c4e 0xde31380370676))))) (q (q (q (q (w 0x2792313c5c71b1d 0x240c36f8943078e 0x194140890c8cbb 0x83e1078846921b) (w 0x177414c826315ad 0x165c2c988f1123e 0xd8c5b04299822e 0x66c2b888c90722)) (q (w 0x10c443685dd0346 0x3b441074391822e 0xe4448f819b13a6 0x14fa107c1171222) (w 0x36bc19683c50b7a 0x3ffc5ff8f6b191e 0x247c4238d910fc6 0x24ec131824b04be))) (q (q (w 0xfba1c8c91111b6 0x77c1d482f50dc6 0x10c47b585bb03ae 0xc9474587e287df) (w 0xbd421f89f705ba 0x75c0ef83a9075e 0xb443f142f590da 0xbf405f89a901ae)) (q (w 0x3ff205fc8db1276 0xa4c445892b0782 0xf6c73c888a8527 0xb740d681d5075e) (w 0x17e429b80bf0526 0x2f6431f8bad0bea 0x17942ea863917ae 0xfbc42382f50b76)))) (q (q (q (w 0x1b7c4a1828110da 0x177401d40bf8066 0xe4410780bf123e 0x20a408b890d0532) (w 0x20144a186e50cba 0xa6c48886df006e 0x405205fd00b1206 0x250c14081df075e)) (q (w 0x83e0198117043a 0x39446d085f5195d 0xcec29b82bf0c6e 0x1f8c42380bb01ae) (w 0x2eb4121822f0a26 0x17942ea8bd9123e 0xcc10785bb0bba 0x87414088db005e))) (q (q (w 0x2ff436f89430532 0xa6c4888037100a 0x83e05f900b1206 0x35c17780330159) (w 0x2eb480080bb01ba 0x313a056c5d90b9e 0x1ec46928295016a 0x3b440cd810b023a)) (q (w 0x247c48680ad0076 0x88411d87e3108e 0x240c1078829046e 0x2fc10e8037100a) (w 0x75c54a81de8077 0x2fe76c836e815b 0x403c445838d0339 0xec01b88051176))))))) (q (q (q (q (q (q (w 0xa4e11c8626841f 0x2e4c2fd829f13b9 0x2eac4428dad0436 0x26641a4835b1e3a) (w 0xe1c44588a5151e 0x740178199071a 0x2014140893b041e 0x250c01d88bb006e)) (q (w 0x247c2c989030dbe 0x83e14d89112016 0x3e9408b8a8f1051 0x201448186df1286) (w 0x78476b4295806e 0x2c9c78e836f06e2 0x4bc1b3834913da 0x22941c381a28533))) (q (q (w 0x24ec807802f0532 0x22ec01b88050502 0x1b7c4a182950076 0x222a14cc9030536) (w 0x240c14c82ef8dc6 0x83e48f8295041e 0x9544148d911861 0x164c107821d04c2)) (q (w 0x244436f8943123e 0x201480589030536 0xde01d88bb006e 0xda01dc2ef1205) (w 0x306201bc903177e 0x66a107c7911f76 0xa5603282b91a16 0x10fa14cc4f306a5)))) (q (q (q (w 0xbbe1e3829b846e 0x162217ac3871ab5 0x167c5ba43918c0e 0xf6e1e08c6c8753) (w 0x32021f7c6cb19b9 0x1774323453f822e 0xb8c17083608c4f 0x21b61fd89668cbb)) (q (w 0x3e7a46dc22b16a1 0x56c2c5490d8b32 0x137427385ee92c7 0x305424f800e93a7) (w 0x29c65cf8876949f 0x16cc29185031c89 0x15742ab8e44951f 0x13842f08cb8952b))) (q (q (w 0x2b5e089819a9573 0x1c0a190c3210189 0x56c4094ac19582 0x25644454b2782ca) (w 0x155476a89d696c3 0x1b7c4444b77811a 0x21e25dfc879175b 0x37ec4164bfd8b9e)) (q (w 0x162260ac3f30836 0x2a7c4434c1982e6 0x31ae09d882c989f 0x3972636cacf08bd) (w 0x33ec3264c81869e 0x32e6014872a9953 0x1066130841908c5 0x3912231c6e9192d))))) (q (q (q (q (w 0x2a2c43f4cdd8c26 0x3496111880a9a17 0x1b226adc1af1c89 0x403457d4d5f866a) (w 0x27045704adf95be 0xa4a6c7c43110fa 0x2d4c14d42938b3a 0x377c5934dfb9016)) (q (w 0x39e67f385889ce3 0x1f2a745cfc918bd 0x5cc2c74ebb8526 0xc8629983209da3) (w 0x1b603a806d0e49 0x84c0db81ab0bdd 0x34c04188131d7a 0x140c54780cd0112))) (q (q (w 0x21ec5938588819b 0x20b4627859d1916 0x16ec29b8089019a 0x34e43e8877151e) (w 0x39120dbc2430c7d 0x222a299c5531b4a 0x90c41688711bd2 0x1f2c2c9863f1916)) (q (w 0x14942a9855510fa 0x140c2dd85371c8a 0x37a65478b9f10f6 0x1c243548eb10d81) (w 0x20b4438888b0836 0x164c31f8c8b0476 0x173c2ea887d1016 0x14dc5cf887b1bd2)))) (q (q (q (w 0x268c4448a8f0b76 0x30bc2c24de990f2 0x3b566f48503151e 0x2b0c799cbfd1c89) (w 0x3b562818ed51f3f 0xfcc20983a110e1 0x4bc0a0821910de 0x2a5429387cb160e)) (q (w 0x17742e7880b1c8a 0x21e42818a8f0c86 0x1fac2d18ed510f6 0x31a21d0cde910ee) (w 0x2d6c438888b0836 0x2a3c2dd83a110fa 0x37a443b87eb0a06 0x21f4114863e8743))) (q (q (w 0x1fac2d185bb0a6e 0xe844168de910ee 0x21ec09d818c8c87 0x1f2c03d82251586) (w 0x21dc3f585a30aae 0x190c1d0882d1bd2 0xe8628186431e66 0x21fa321c5031e65)) (q (w 0xb1458486c90caa 0x155c3e5833d00fa 0x37a443b85370c86 0x19562c2887a8c87) (w 0x26c0e88ebd0425 0x3ac43644b0784be 0x2c1c06a83251613 0x16ec29b8c8b105a)))))) (q (q (q (q (q (w 0x97c069852710fa 0x190c2b089d3012e 0x2a3c1d085031bd2 0x30bc32a89a31112) (w 0x37a42818a8f0c86 0x21ec7cf887c812f 0x21dc04b85970b3a 0x18fa04bc5031bd2)) (q (w 0x222a069c8710482 0xe862818e45174a 0x1124321cccf0e11 0x1c7408d826b0346) (w 0x317c6238b27090e 0x21fc328888b1cf2 0x140c5478565011e 0x25c44089a30dca))) (q (q (w 0x2d4c4a3444989ce 0xe8431684488cab 0x1fac43d887710f2 0xe862d085930b3a) (w 0x21dc2cb8b6110f5 0x173c72285210aa6 0xe861d0887d0a06 0x222a4e9cc5f1115)) (q (w 0xe8443c4c69988e 0x333e73c888a8743 0x21c4623845103a9 0x222c089809b13f2) (w 0x18fc2f6821d045e 0x14dc43e85650892 0x20b459385b50a42 0x21245278ccf02c2)))) (q (q (q (w 0x25c1d08a8f0a06 0x31a2224c9a30b76 0x2a3c29084490c82 0x274c7224449812e) (w 0x17b622485030aa6 0x1f2c62f85551c89 0x21f431f822d1116 0x161c0b0882d0bda)) (q (w 0x2a3c2dd85370892 0x1c22224c3a10a06 0x175443c45ed9d5a 0x1f2c40585551c8a) (w 0x14dc31f8edd046a 0x11243f585030b76 0x154c79944498742 0x1126281844910fa))) (q (q (w 0x2ff47228fd116c1 0x274e04b84490a06 0x274c2b08c2f16c1 0x352224c4490a06) (w 0x5ec3e5805116e2 0x874424817f047e 0x1b3c1e886f893a7 0xa941b983710436)) (q (w 0x274c3f58ebd003a 0x21ec439886f040e 0x20b443e81c110e2 0x6b40e88a63025e) (w 0x106c10c821701de 0x1494293821d105a 0x21f4722863f1916 0x16ec29b85dd0baa))))) (q (q (q (q (w 0x21ec43c8503151e 0x268c44483a10892 0xf4643880971102 0x8d44168e810fd5) (w 0x16ec31f8c8b043a 0x33ec72249d39016 0x2c2c03e84be96c3 0x2a542a987cb10ee)) (q (w 0x140c29b85cf1c8a 0xe84224887b10f2 0x106c2f64b0b812e 0x322c2da821d105a) (w 0x2c2c43e85ef0c7e 0x16ec29b887107a2 0xe8404b8503151e 0xf464d1844910f6))) (q (q (w 0x3e0c1928f791a01 0xfcc43b80d51002 0x149c67d8555160e 0x202c51e80cd1c8a) (w 0x8ec41687cb0fd6 0x6dc069871d043a 0x18b431f86371916 0x2a3c29b888310e6)) (q (w 0x21ec43c86e50a06 0xe845ec84310892 0x22242dd80971102 0x3361e8886f1346) (w 0x1f2c069c33f1bf5 0x21f42ee85cf152a 0x21e44d18889019a 0x149438040cd87a2)))) (q (q (q (w 0x2a3c32085cf1c8a 0x2d820dbc8790a06 0x274c41685d5084e 0x6dc43e871d1916) (w 0x14dc1e88431019a 0x1b942818a8f0b76 0x21e41d080971346 0x313c445844910f6)) (q (w 0x3362908958812f 0x39420dbc24d042d 0x3e2c40543a18d2a 0x14dc1d0887e87a3) (w 0x8cc0c443a1977e 0x4843f5880b0b46 0x15c2224c0f30236 0x153c31d46418906))) (q (q (w 0x274e0b588128c77 0x3f02547c0870995 0x349431c4b078c1e 0x2d8626e8d209617) (w 0x12ec260804708f1 0x1076126841c97fb 0x30be32680970c91 0x188c0b8841b1735)) (q (w 0x8a411f882d0f96 0x5b41be4c69843a 0x3c42db8a4e9917 0x212473889630b12) (w 0x6224b1c57108f6 0x1b6c07988870b42 0x132c11480970ae2 0x3f9c6b3847b10fa)))))))) (q (q (q (q (q (q (q (w 0x5c44168cd91116 0x1fac4d7812f00a2 0x162a4d7c877094a 0x21dc25289af02ca) (w 0x333e32a8870935f 0x64659381911c25 0x202a690c11b1c25 0x17744448713199e)) (q (w 0x20b436f8c2f10de 0x25a40ca81670322 0x333e4458b250c1e 0x152c116859d0c7d) (w 0x16ec3e58877110e 0x224046882d0db6 0x64659381610322 0x39e42f985e51615))) (q (q (w 0x2c2e2dd888b0b12 0x162a4c3c191130d 0x2204152887f0fbe 0x2c2c2ce8877131a) (w 0x261e4378191130e 0xe1c2f280d310e1 0x2b1c2d98ad3149e 0x42c4b18987153a)) (q (w 0x2344c688131112 0x21dc4d78f611346 0x8bc31c40d39092 0x16cc3158a0310e2) (w 0x2a7456384a90be6 0x7842dd89870986 0x34c2ce84b30c5a 0x162c24384bc92c7)))) (q (q (q (w 0x42c4b1857108e2 0x34c2ce80651026 0x261e02a858a92c7 0x8b42c485f30c79) (w 0x258c04487cb0a96 0x34e069859d130e 0x34c4b1cccf10f9 0x34e7d885731312)) (q (w 0x34e069819112c5 0x97c06f809703bd 0xebc5a983250136 0x64611782ff087a) (w 0x3cea4b1c6551015 0x46c0c8887d04da 0x21bc1fd84310dca 0x7b42d781a68323))) (q (q (w 0x1d0c39580af03e2 0xcb421d83c50eca 0x7040c887cb0456 0xdbc1a7835112c6) (w 0x74441887307f6 0x15246c740af90de 0x3ae436041918a6e 0x21fc34186950322)) (q (w 0x1b9414e82a51102 0x4bc05788710966 0x222c7d880d3164e 0x584416816710de) (w 0x1dac4fd887e834f 0x2c240e08883066a 0x222c20083ff0322 0x21c40d383710d9e))))) (q (q (q (q (w 0x4bc0b0882d015e 0x59c43780d3164e 0x1a8432c41919f62 0xd4472e887f050a) (w 0xdbc1b986d3069e 0x7444188730322 0x4bc593816710de 0x1bdc350887e8323)) (q (w 0xd3c1a88e5d079e 0x21cc1b783730d9e 0x27020f6c86f1106 0x7c6438826b1d76) (w 0x183c196c713185d 0x1a862fb89a88b5f 0x18fc31c83cf0a72 0x88c2e38dbf0df2))) (q (q (w 0x1b3c2d7887d0b3a 0x10040d3888b06e2 0x202c0f881ed07fe 0x7444188730322) (w 0x3ec4057887110de 0x2c9c0b38161105a 0x2be5d680d3025e 0x128c44086511745)) (q (w 0x25c43f84cb090e 0x2bc43b8e7108fe 0x34c593816710de 0x16ec24b8a8a815f) (w 0x11c427f85711c52 0x88c6b589ae8323 0x46c4ca810b09ca 0x2c9443e85731312)))) (q (q (q (w 0x69e05785890be6 0x1a545f5819117c5 0x1aac0d386df1112 0x39e4278888310e6) (w 0x2cbc1848651015e 0x2bc2c5848712f6 0x202c1118a0c8323 0x16746a287cb1c3e)) (q (w 0x220425184ab10ee 0x262406988490322 0x2c9443e858b0ae6 0x21fc05785890be6) (w 0x34e08b89ca815f 0x64640589951369 0x2be7d880af1115 0x274a0d3c1211719))) (q (q (w 0x3bc275417182e2 0x7b6527847f0b72 0x28ea0f8c29d165d 0x4bc2c443cf8baa) (w 0x13962ea8ee2892f 0x86410a80bb1ab5 0x80c04b80da8e87 0x2841f281d503be)) (q (w 0x1d0c206897916e2 0x8d4438882d1016 0x212410e82410452 0x2dc45678a2e8407) (w 0x1aa45c149638682 0x21bc3848e8310fe 0x77c56783e5083a 0x222c424841b0c46)))))) (q (q (q (q (q (w 0x16bc445441d834e 0x222c634841c9313 0x262443e8229105a 0x107605787eb043a) (w 0x28c04d81710405 0x8a44168623083a 0x262443e8c69034e 0x222c05787eb043a)) (q (w 0x8fc3e582351016 0x1fac10e898910fa 0x171c5d64203815e 0x12fa4dac80b083b) (w 0x1fac43b85a300f6 0x1ee3e58537090e 0x1ec2ac8533188d 0x30bc322852104e2))) (q (q (w 0x2bc30787130b0a 0x7b203dcc4f1116 0x16140d3857108f6 0x21242598589135e) (w 0x382479f87048a67 0x106c20a81769397 0x2f4c222844f1d0e 0x632222c5490d2a)) (q (w 0x38429481890746 0x21cc70489cb10de 0x21fa1d1c12f0fd6 0x168410183a3088a) (w 0x22240e080af0fd6 0x21f4627888b0dbe 0x69c299887700f6 0x163c2438a2c8747)))) (q (q (q (w 0x2bc3f583a3088b 0x14cc43b807b10fa 0x35ac62743a399b2 0x80c03d887d0be6) (w 0x11ec0d38570889f 0x113c4d7c877135e 0x21f44da83a31fce 0x1ee2dd888b00f6)) (q (w 0x3ec21d1c2e317a1 0x171c444444f8b42 0x16ec4d789a31016 0x222c307887d1fce) (w 0x9042f98a0c936b 0x21f4227807b10e2 0x2bc3f5888b0c1e 0x15240f9444f936a))) (q (q (w 0x1b0438e8aea936b 0x1c024e5c5370aba 0x21f438e854910ba 0x217613386468e03) (w 0x23743e589cb0e02 0x1bb444589af0d2a 0x2eb42dd844f0db6 0x1c0643f807b10e2)) (q (w 0x1d7c44086ab12f5 0x11dc43b877d173e 0x15c47b4801d0892 0x121c34a8a3508e2) (w 0x21f45928585025e 0x202c5a985c70b82 0x2bc445888310e6 0x113c36d888709e2))))) (q (q (q (q (w 0x1ec4388bad0b76 0x3172380c70110fe 0x3b1c32348dd8a72 0xe8443b85a3092e) (w 0x221c29980af0fd6 0x1ec43885bb0db6 0x26d443e43a1889e 0x28f441682270742)) (q (w 0x14cc43b85a31116 0x1ec43880af0fd6 0x16ec22786db110e 0x21c412089b48743) (w 0x21dc2d1887d00f6 0x113c36d88870a66 0x26be05787eb0b76 0x1614552812f1d8d))) (q (q (w 0xe8472289af164a 0x21dc2d187011116 0x221c05787eb0a66 0xe862dd844f0db6) (w 0xe84405841d10f9 0x28d435f8aa6883b 0x11242b884710976 0x3bc444881316a6)) (q (w 0x221c2dc8fcf10fe 0xe8440585bb0db6 0x1ec43880af0fd6 0x121c592812f19b2) (w 0x222c227841d0b0a 0x3d403687908893 0x6240c685c90b82 0x144c29584ad1112)))) (q (q (q (w 0x220c43984491c8a 0xe8440582330e02 0x1ec43880af0fd6 0x2c94097844f0b0a) (w 0x622224c41d1116 0x112443b81ed1e92 0x8cc38088490b76 0x2bc3f583a11016)) (q (w 0x33642c2807b10e2 0x222c592812f089e 0x3a6438441ed883a 0x21fc5a9843b07e6) (w 0x268c5cf88891102 0x121c0f685a310ee 0xe8440582330b0a 0x21c422786db110e))) (q (q (w 0x222c05787eb00f6 0xe8607f8ff883db 0x10760b181590f55 0xb2e1d382f10595) (w 0x3c721d3cdc90fe9 0x3cc2224ca1b0d9e 0x103445b444f8ab6 0x2062206c24d16e2)) (q (w 0x11da25dc7f701fa 0x165c26045138046 0x4c409b8ede8a67 0x10fc0c683330e03) (w 0xcce2d182270876 0x22de09881370e49 0x268e1fe83f70e51 0x4d46be86310319))))))) (q (q (q (q (q (q (w 0x22ac1e38816935f 0x274e2d18a289397 0x2c5a514c227100d 0x47c2364a2f82c6) (w 0xcec5944a3b821a 0xe1c20a8458954b 0x3c40fa837a95d7 0x112c23641f58216)) (q (w 0x2c2e1e0843a9613 0x8740fa83f3105a 0x1b8c085819d06f6 0x7d458b8b0883eb) (w 0x2c261578d1283eb 0xf1c1e081911059 0x2c260438b090323 0x64453c808d1025))) (q (q (w 0x11b20c8c3c116a6 0x29e40cd8813811a 0x202a53cc21d022e 0xce411b881d098e) (w 0x1f646528f60962f 0x12cc032808f162e 0x46c2364b178706 0x2c5c0cd8b278216)) (q (w 0x6444f2821d14f2 0x7840fa86e31612 0x3294483419182be 0xc0427b89a883eb) (w 0x2f6421f843b0df6 0x11452b4a7997ae 0x2f0c4444a57808e 0x1a941f34b0990fe)))) (q (q (q (w 0x2e04767872487cf 0x2c5e36a8e7c8d4b 0x20b2594c86b081d 0x36c2597c8370dc6) (w 0x36bc31c863d0b7a 0x190e36586429707 0x37a5c6c1ad042d 0x1c3479c4bc392c6)) (q (w 0x11062ed844097a3 0x2622edc8e311d9 0x59c7fb409985da 0x238e3088c1885db) (w 0x69a476c6091f9d 0xb3c01541a78246 0x290e12f8a428057 0x2b82202c25b0809))) (q (q (w 0x18946f74ae184de 0x2f5e3438fd497a7 0xbd255cc00b1571 0x16547ae42f582c6) (w 0x258e132896297b3 0x52a5a6c4671699 0x1fc199414b88ce 0x119e23386748667)) (q (w 0x31233ac77114f1 0x29e606f80d7062a 0x6d656781b50815 0xde260cc6871f6d) (w 0x2c6426d4c2f937a 0x4d40a08e0104f2 0x1c4c66b4279827e 0x6bc0d58be098d3))))) (q (q (q (q (w 0x2c6460e86d6999f 0x11bc63e87be9633 0x1ba42d386f8983b 0xb5435c8dd898fb) (w 0x2f5415f42d5859e 0x25c61e6897097ab 0x335e1ce839b06dd 0x23e2227c0a3089d)) (q (w 0x13e47534d138dbe 0x153c1168c8c9a4b 0x85a6adc593191b 0x2a140d581d50596) (w 0x363e36f8826950b 0x36c6182830d0cd5 0x37a625f82990979 0x37be30e824b1e51))) (q (q (w 0xd241b78b1306b9 0x330e3058cc29627 0x37ee32485030c99 0x24a2709c5d90c9d) (w 0x23456b4e29898e 0x13242838c4495af 0x35e62cc8d78988b 0x32d2738cf8f1bd1)) (q (w 0x174c2dc4e798bba 0x8fc3f04e87835e 0x2fc65f888889d33 0x389a2f6c1af0bd9) (w 0x10c52b4ead93f2 0x27b41e4899894af 0x22404187ae9d63 0x3ae611481888f5f)))) (q (q (q (w 0xbfa75dcdd70b7d 0x5946874ebd87f6 0x3b1e0ad8b249a1f 0x63a46dc3fb11b5) (w 0x401276ac1891efa 0x17d426d8edf96f6 0x1654731ce630bf2 0x21e4057887a9dc7)) (q (w 0x16842c987eb1e67 0x2e345b88c5a9e73 0x39143a180bb02e2 0x17543e586230836) (w 0x8fc41680970bca 0x212410e82290406 0x25e44580af0fd6 0x17cc3118ef90c71))) (q (q (w 0x8d404b880a82e3 0x1faa04bc0af0fd6 0x1ec04b80af1426 0x106c3218d0a812f) (w 0x222c2c2848700f6 0x21ba101cb9f1102 0x190c1f984151782 0x80c4168d0b0d9e)) (q (w 0x2e7c2c28881090e 0x3ce40b8809710ee 0x222c05787eb00f6 0x1b1a04bcbad189e) (w 0x412101c6371656 0x1cf41588ecf046a 0x30243648b7b0e5a 0x21cc4418695187a)))))) (q (q (q (q (q (w 0x1b442388b088e7b 0x16f44058f871f16 0x222444185bb0b8e 0x152429e85451e72) (w 0x1b343748f868e87 0x151429e87430dea 0x222444186c90a92 0x270419647439e72)) (q (w 0x279a196c87d10e2 0x11c44e9488984d6 0x69c43b84870ae2 0x17746728b9f0b0a) (w 0x279e05787eb0c1e 0x3ce45ad817114e1 0x3fec40589e710fa 0x5c605781ed0fd6))) (q (q (w 0x10e41f786351515 0xb0c1868513087a 0x1eec3be8d87093a 0x30f42a4878d0ebe) (w 0xcec34a88731106 0x18d65df85670a32 0xfbc4f3c75f16b9 0x2a2c37d828b0dd2)) (q (w 0x1e2a538c69516ca 0x126c2bd8c091c02 0x367473287eb007e 0x1e744ca81a70b52) (w 0x21cc44183c716a6 0x21e419d8bbf0d2a 0xc340888658834f 0x27ec21c86cb0dd2)))) (q (q (q (w 0xcec7de85191046 0x44634a8e510ace 0xc342a8821d16a1 0x184c3ae879b0c4e) (w 0xb5c72287850f0e 0x14dc0d38d9d13c2 0x21dc1e283b516a6 0xf1c3ce85a510fa)) (q (w 0x146431a8a710222 0x39442b3833b1f7a 0x220443c817110f6 0x21cc4418bbf0d2a) (w 0x278466e8646834f 0x166c3f5899504c6 0x16ec3ce85a5034e 0x146429b887714e2))) (q (q (w 0x394431a887d0ace 0x2d4c1e3833b1f7a 0x21e40b8887b0222 0x220c43986951102) (w 0x343433c41a7977e 0xb0a33cc487096e 0x2a2c18483ef0972 0x19e46ce879d1352)) (q (w 0x69c25985970d06 0x4441e383b5078a 0x1aa428c85670c6a 0x5c443d8fbd1ca2) (w 0x1a54439888310f2 0x1b9419d8bbf1102 0x3ef20b8cc4f1116 0x1dfc3948d230d5e))))) (q (q (q (q (w 0x1bac1f784770efa 0x2a2c37d82850516 0x69e269869516ca 0x15e46bd82bd05b5) (w 0x1b2c3668b090cb2 0x1a5459a84d30dda 0x1cea25ccbbf1d9e 0xa2c15e818f038e)) (q (w 0x3b543c18512838f 0x18d67678ba91af6 0x1b440e382db0af1 0x27ec31a86571be2) (w 0x21ec7678d730972 0x134c59a81a700f6 0x21e434a88731106 0x159c181407b977e))) (q (q (w 0x367439687bd09b6 0x1a5443988831ae6 0x69e5df8ecf0516 0xaf43b185670d91) (w 0x4d46be818d1cca 0x69c24d8da90f0a 0x1a5443988831d9e 0x5c4438807b177e)) (q (w 0x183c43e41a78516 0x71e5cf80971116 0x35cc6be8e651bd9 0x2d946f88bed0c6a) (w 0x220c03d8ecf034e 0x12cc5df869510e6 0x220443c81c710f6 0x21ec2cd817110e2)))) (q (q (q (w 0x21c46278881038e 0x222a03dc87902e2 0x20b4731887d15a2 0x21cc441813b1c02) (w 0x168c0c6869516f2 0x1ec43b8ced00fe 0x2efc0b88871189e 0x222c592887c834f)) (q (w 0x4bc0d3887b012e 0x21dc2d1807f031a 0x5c44388c4f00f6 0x262443e407b90f2) (w 0x26bc6b741a7812e 0x357c36284890e72 0x1fc2a48a2d1ef6 0x30f42cd88731106))) (q (q (w 0x71e5df8c4f0d2a 0x11b469f8b9110dd 0x1dac534812b0736 0x21ec2cd8883075e) (w 0x202c4388c4f034e 0x12e659a85788607 0x208c4fd89a90d9a 0x16ec2e186310606)) (q (w 0x220c19583350e72 0x30f42cd888110e6 0x1f2c5df8c4f0d2a 0x21dc114882d047e) (w 0x69c43d8235038e 0x21c443c807b043a 0x18cc6be41c782e2 0x1a540e386c90e7a))))))))) (q (q (q (q (q (q (q (q (w 0x8740d3887b0b36 0x21c4627887900f6 0x29c20e3cbbf02e2 0x15ea181ca8b08c6) (w 0x1b3437486eb04f2 0xb0c3ac8fac84f3 0x12c0c281410e56 0x1e742d48d9d0af6)) (q (w 0xc0c13c89fb038a 0x3ef436485670a32 0x1a5443988831812 0x2efc2cd8d7d038e) (w 0x8740d3887b189e 0x5c4438887900f6 0x2ad420a839284f3 0x31ac2bd430388be))) (q (q (w 0xebc4fd86cd15a2 0x1b9442487130606 0x222c3f58c4f0b36 0x9e4192833d0f96) (w 0x1ec10e81a710f6 0x2efc0b8887110f2 0x9e63f581c710fa 0x13e45a78ad11059)) (q (w 0x1bec4118a350eca 0x222c3898303075e 0xcf419583350f96 0x21cc4418849064a) (w 0x69c43d86e50d2a 0x313c43c807b043a 0x21f45df817110e2 0x69e13c87eb038e)))) (q (q (q (w 0xc0e7de8d871559 0x29c42a882310f39 0x1d7c3dd87990606 0x1b2416d85670f1a) (w 0x71c13c8e65034e 0x21cc44187eb00f6 0x222a03dcbbf0d2a 0x18bc53841a7865a)) (q (w 0x220c2f981a70a92 0x5c42b3807b10e6 0x12d46e341a7977e 0x1bec53886cd07de) (w 0x71e2b386951516 0x71c2dd89551115 0x69c3a1887d1382 0x3ef436485190a6e))) (q (q (w 0x1bb4439888310f2 0x5c44388c4f0d2a 0x1ec799807b177e 0x21bc4328370834f) (w 0x1bac1d78aeb1a46 0x1bec14582b71116 0x220c5b28a8b1bba 0x9ac192869510e6)) (q (w 0x21ec0d3833d0f96 0x21c403d8879015e 0x19620e3cbbf02e2 0x1b2c378865709fe) (w 0x171c4ca869510f2 0x8c603d8bbf038e 0x1ad414e8af51059 0xdbc207836d029a))))) (q (q (q (q (w 0x9ac4248aeb10de 0xe7405082dd1116 0x1dac0ef83990736 0x265411889fb075e) (w 0x220c42485c71016 0xcd419583251102 0x69c19e87cb04d6 0x1ec43c80af10f6)) (q (w 0x16ec5df817110e2 0x182454a40af838e 0x8c6135895512fe 0x16ec057887d1116) (w 0x69c19e87cb038e 0x1ee0b8887100f6 0x21f42e383d110f1 0x2fac23885bb0462))) (q (q (w 0x2efc03d86951116 0x1a547b68fbc815f 0xadc3ef84cc82e3 0x11cc36488771ec2) (w 0x1ba43758e3d0ace 0x21cc06380af1516 0x11c432f86e50d02 0x1a545f1828517d6)) (q (w 0x2efc03d8c4f02e2 0x16bc02a8c6e815f 0xcb426484d11382 0x21f429b854d10ee) (w 0x1f2c19e8c7f0d92 0x2fac238888b015e 0x10c462786e50d02 0x1ec32f8bbf0d2a)))) (q (q (q (w 0x21e429f887c815f 0x5c42b38e3d187a 0x2d4c1da83c51ca2 0x220c5f5811108e2) (w 0x21c403d869510e6 0x2f9a057cbbf015e 0x199a063c7650f02 0x292a0d3c6ad0542)) (q (w 0x8d439c41c78e26 0x279c27985c30c7e 0x21f4118cf39187a 0xa2c35486ab038e) (w 0x2f8c0d38171050a 0xe4c2188beb1116 0x220c54f8887072e 0x19445df869510e6))) (q (q (w 0x9e605787eb00f6 0xe5c04b8c9b10f5 0x15243f5859f0dca 0x1fc03d8c4f10f2) (w 0xc0e05787eb04f2 0x185c43d832f1059 0x1aa438385f30c1e 0x10543898c8702e2)) (q (w 0x222c1c9847508e6 0x313c37285a31612 0x2efc37688731106 0x9e405787eb0ca2) (w 0x9e6181887d00f6 0x2bc13c8a9f072d 0x35d46ce8dbc84f3 0xc0e2d182a7091e)))))) (q (q (q (q (q (w 0x25c43e87131a35 0x11cc43c830310f6 0x2bc3f588731106 0x2f8c145888b17d6) (w 0x5c435586a90d2a 0x25e03d8bbf189e 0x183c4378c150e0d 0x8c2181c713038e)) (q (w 0x8c634a88731106 0x21ec60a8d5d1b19 0x1c4c0e3830310de 0x1aac04b823110fa) (w 0x5c4142828b0d52 0x2fac4458be3034e 0x194434a8431189e 0x2efc05787eb00f6))) (q (q (w 0xf140638e50812f 0x1a545f58111076a 0x302443988830d5a 0x1ec05787eb0676) (w 0x3ef45df809710e2 0x25c438833b177e 0x4d44ae8886818f 0x21e40f6887b153e)) (q (w 0x2ab45b68e651516 0x21cc71e86e91106 0x194460480c71826 0x1fac04b88710676) (w 0x2efc34a807b015e 0x10e41f983788223 0xa94437829d04f2 0x31c05787eb155a)))) (q (q (q (w 0x1ec04b88710676 0xed40888fbc80f7 0x31c03f8e5300f6 0x1fac04b88710676) (w 0x14ca03dcbbf015e 0x2fea04bc4730ace 0x1ec43f40af8912 0x31e52c836e80f7)) (q (w 0x1c12088c4810ae1 0x324a0b8c6170e1e 0x23c70f41c7963e 0x139c2f541ed894a) (w 0x3614396423189ba 0xc0e35a832284f3 0x1c22196c7131f99 0x18f21cec58f0ce6))) (q (q (w 0x44c65b43d18a72 0x118e33a863e87df 0x360a240cdcd1c05 0x13dc37a44c98b2e) (w 0x1202266c5c30c6e 0x8a44ab813b1afa 0xfe439444818bf6 0x8c01482c48b3f)) (q (w 0x17ae34e8d5e8b5f 0x189a31ac5dd10b9 0x311a32bc61704a2 0x14b402d466789ce) (w 0x13be2778a4e80b7 0x14b60ea81ad193d 0x14142b085230179 0x2d404180dd01aa))))) (q (q (q (q (w 0x141614f8bd4817b 0x19ce4768f2d1a55 0xf34469467595c6 0x1abe51b807a8cf3) (w 0x1ea0e5c6090395 0x183400a43e387c6 0xd0c22f460d9cce 0x2c5c5d5473987be)) (q (w 0x1d0e36f88f68e7b 0x1d660f0815d1d65 0x1e9a3b1c4211255 0x3c610880b501e2) (w 0x2ec10583cf1809 0x90421f420b8146 0x1dae3128c04879f 0x85c3c2c92b147a))) (q (q (w 0x74c078820b0f37 0x28c0e7824d0136 0x3c6050885f0ec6 0x24aa067c0cf0a69) (w 0x17540e88c05156e 0xc8c068853483a3 0x17c02e892b0d6e 0x29a43d3801503fe)) (q (w 0x3c412680b903a2 0x3460d780a30136 0x372067c055019d 0xc4c06780630a42) (w 0x34410c8319063e 0x7643d381af002a 0x28c12681d114d2 0x18e05c80f10136)))) (q (q (q (w 0x18a067c5d514fd 0x85a031c0a30f0a 0x6b449584210c4a 0x28442f806305ba) (w 0x3c40678c050176 0x1e6a031c0a3049a 0x2d40e680a3049a 0x26c031810f0f4e)) (q (w 0x18e050885f0ec6 0x9340e78c7b159d 0x18e03188f6819f 0x23da068c28105f5) (w 0x179447b40f1821e 0x301451e88f6835b 0x75c49581ad039b 0x18c12680bb01e2))) (q (q (w 0x148c60241cf8356 0xb2c2d980db0a06 0x3c442f81d503ae 0x18c12681cf0426) (w 0x155c75f41cf8356 0x74e20b8ace83a3 0x74c45882410319 0x1940e889130b2a)) (q (w 0x75c48380d501b6 0x5ac5d087fb150a 0x1d64104820d01d6 0x93442f81cf025e) (w 0x1daa0e7c1ab00c6 0x2ec0e641d18b66 0x6b412681d1042e 0x93407581d71256))))))) (q (q (q (q (q (q (w 0x7360e781ab00c6 0x8542d981ad1809 0x9340d582110176 0x6b407881d6835b) (w 0x6ac031824d039a 0x1a5443a40f1839e 0x1b8c45c807b035b 0x42c23641cd8dbe)) (q (w 0x59c59288ba839f 0x16744578597115a 0x4420e8c5a30fde 0x73445842098bb2) (w 0x2e9c2e7857108e2 0x736561811b0412 0x1834275815b0721 0x77a105c84d174e))) (q (q (w 0xebc1e6880f1d2a 0x11c42848695146a 0x1b7c45c85711162 0x8362ec86e300f6) (w 0x137c109c165186d 0x734105820d0216 0x256a0e6c84d1586 0x4bc243820b854a)) (q (w 0x8363078b250b0a 0x22340e688b31176 0x22ac2cb88ad03a2 0x168c3f7859d115e) (w 0x7461a88c80839b 0x205c165c5fb1511 0x21c64142fb906e 0x55e0ab846c8627)))) (q (q (q (w 0xc7e090810f08d9 0x3282191c47117b5 0x3d5447c44178c46 0x23cc1a480e90282) (w 0x3a1a074c3551126 0x6cc4d544eb8c16 0xa2414b41b38c32 0x335c18282e6852f)) (q (w 0x15c2173c37106de 0x14262dd86f31ebe 0x358c2518a8f08d9 0xdc41828ee68a43) (w 0x11b229ac34912ca 0x182e56b819b010e 0xc2a35bc6190b11 0x343c236430b8bb2))) (q (q (w 0x11b23accc711b12 0x9543ac47639912 0xe343ac476b871a 0xb7459483ac8eb3) (w 0xf342e38a6c875b 0x12046d4478592e2 0x18f46d78515008e 0x6342fd820112ae)) (q (w 0x80611485a11b9a 0x14562368d6315a5 0x11521c0c38100f5 0x1a042684455869a) (w 0x378401684a30f37 0x11fc2ac85d90412 0x5d40b6846c805b 0x1f2e0ac846c8f77))))) (q (q (q (q (w 0x193a3efc59b11e5 0xdda2d9c64d0b66 0x293a1bbc05300a2 0x1fae0b68ac70722) (w 0x1ea405c5af16d9 0x358c15a46e38dc6 0x21262e38816905b 0x1fd2416c82d1839)) (q (w 0x13ec289485d8b42 0x2ea2289cbe31cfe 0xe2c3fa485f89f6 0x21be30e8f288717) (w 0x11b2438c6090e09 0x9e2439c12b14d2 0x142213cc0ff01ee 0xa245b2885101e6))) (q (q (w 0x21e623f846c90ef 0x1d9a43dc6db1125 0x1f4263487d878a 0x220636d88f690ff) (w 0x32944074883994a 0x2d644584887903a 0x215614488549117 0x255642a85bb1ff9)) (q (w 0x2bda4abc42515ed 0x9e476a495b8822 0x36bc2de853909b6 0x9e62c886390c7a) (w 0x3b8a4c4c72d1dc5 0x3f7a4d7c5951daa 0x1b641c2807b0db6 0x1ea1c4c87b0712)))) (q (q (q (w 0x8a41d4427784ee 0x279e47788451383 0x23cc51bc6df121d 0x29661358a7c9497) (w 0x29b64568ca5121d 0x1426144850916c9 0x32240ac808908d9 0x1172538c19d0346)) (q (w 0x1f4c1d783cd1fc2 0x27cc5aa841516b2 0x32941c588ab1206 0xe2444082890db6) (w 0x2a8436d8e2510f6 0x21ee36d88f48713 0x752440cfe31239 0x174c0074a7f837e))) (q (q (w 0x28e40ef4a858bc2 0x23bc28f88e09513 0x205c08f8b7c951f 0x1dee2fa877a952b) (w 0x44254fcb591255 0x672088c00f2032 0x2a346cb4ab782ae 0x2b5e0b2846c95a7)) (q (w 0x19b6307866d1acd 0x25fc32685e10ac5 0x21ec6688a0e95d7 0x2ad437f8aea95eb) (w 0x1c5c4358acf08ba 0x27d237fc26f071e 0x1ad437f8817079a 0x1ec1a48a1d1ada)))))) (q (q (q (q (q (w 0xe2438b86db0dba 0x20dc1f989668dff 0x28741c48ad11c0a 0x1b6c36e807b0dfe) (w 0x23cc3368a1c8dff 0x19fc36d88f70dfe 0x2bd443d8a0f0e2e 0xfe466f466d9506)) (q (w 0xdbc0e883728dff 0x1acc65e47179196 0x2b5e56b858895d7 0x220e36e888300f5) (w 0x2bd654c86d91502 0x2eac48d466d8cda 0xa241a488cb0a0a 0x232c1e580669237))) (q (q (w 0xe241b38ce280cf 0x2b5c0ad858895ef 0x18860b0862095af 0xf846c48b030ec5) (w 0x4561308991022a 0x23da3b1c69516c9 0x1b6c36e807b1fde 0x152419286c89613)) (q (w 0x23dc46f84190d2a 0x1c4436d8b091092 0xd9c671866d143a 0x2a041c7886b0712) (w 0x39b455944198db2 0x27cc55a4b09956a 0x2cec36449f3943a 0xe3c5ac83af13e6)))) (q (q (q (w 0x19b42a4886b1532 0xbea4f9ca830d2a 0x287217dc25504c2 0x276c33f86e70e22) (w 0x164417d438f871e 0x1ec47988f713e6 0x106433686dd0db6 0x283c54c8a83071e)) (q (w 0x7760ee81de85f7 0x36521c7c4a10add 0x106634a8a3509fe 0xbea27fc0f108d9) (w 0x31e455b42fb9106 0x318a2b7c253190a 0x329441e466d940a 0x1b9e65287fa8dbb))) (q (q (w 0x2a02441c5c71109 0x85a17dc6d905f6 0x1eb210bc0b90852 0x6ac10b8d2d1472) (w 0x284696410d821a 0x11ba214c21703aa 0x314a237ca851d7e 0x545f047ad8282)) (q (w 0x178475f85d3002b 0x5600c80148ba7 0xdbc38b86d30cb5 0xd4473e873a8bc3) (w 0x31fa32dc8cb0daa 0x4e44f349f38d2a 0x1c5c34e8ddc93cf 0x17a400a4a0586de))))) (q (q (q (q (w 0x26e462045d78bae 0x17a633f838906ce 0xa2452486d10cb1 0x23d447b86950b2a) (w 0x2a8424386d91202 0x23cc2f4838905f6 0x28722f4caf70db6 0x20dc6f183f302e2)) (q (w 0x2a8417d83891866 0x1b6c45588f30bd2 0x5c61c4836719c6 0x21a613485d310d1) (w 0xbec1c48cc71541 0x205c507c6d91502 0x31042508a1d10d2 0x17a40b889b90db6))) (q (q (w 0x5c633f838906ce 0x1b222f4c0ff1b89 0x2872279c87509e6 0x2f942c4467f8c1e) (w 0x26e60b888de90d3 0x20da4e0c1391381 0x28744dc89c1082e 0x2bd417d86db0712)) (q (w 0x174c33f8ca6882f 0x19fc6668a1c8cff 0x26e636d88168cff 0x22aa33fc87b0cfe) (w 0x19241f9821d1616 0x183c66685d30e0a 0x26e45508a1d0e1e 0x1b6c36c8a810cfe)))) (q (q (q (w 0x277c507841710f6 0x16640a08b74882f 0x19fe1c482fb082e 0x19fc5ac887711bd) (w 0x19fe0b88aa10d2a 0x19fe33f817111c9 0x232c3b08fbf1af1 0xd240a08371053e)) (q (w 0x19fc2cc8b748e1f 0xe2417d84170282 0x1b2427d83528cff 0x92419e854d1de6) (w 0x1e4434d86c090f7 0x21ec2a480af093a 0x1e543be8dd30ad6 0x1cac38f87490f6e))) (q (q (w 0xfd41ff83a10e4a 0xd244658de31756 0x3fc07b807f0b32 0x3852164c2c91af2) (w 0xb24387449d8ebe 0x248c1a489711e3a 0x105c17d83890cbe 0x52164c67f1542)) (q (w 0x2f2c72e44178c12 0x17a46e283b901ee 0xa245ac8a751e3a 0xbec1a488cb0592) (w 0x276a164caa10712 0x105a0b8c2c902e2 0x9c432786490aba 0x1b640b88a808593)))))))) (q (q (q (q (q (q (w 0xd2478e870e82e3 0x234c7df876085f7 0xe261a488cb1e3a 0x1b0c36484f51c79) (w 0x17a61198e7a8b33 0x27aa33fc17111f1 0xfd42cf470f854a 0x9340af8c908b3f)) (q (w 0xf861f0807a8e93 0x1d7e5d2860f188d 0x1e5634a869b1f11 0x21ee30f8e9712b1) (w 0x18da491c5031bbd 0xb2a4dcc53d0bf2 0x45c4f042cb8b26 0x188c0b587209383))) (q (q (w 0x25920b5c24f0836 0x802390c85903ce 0x8062c98d7d0276 0x62a1ecc62507b1) (w 0x188203ac07501fe 0x17ec100449f893e 0x180e63e86028403 0x1ea310c6eb08a9)) (q (w 0x17e41e849df8246 0x27ae522807a87a3 0x283e27386191d15 0xc046058eef06b9) (w 0x2a2250ec43b087e 0x46c10441238246 0x24dc36f88fa8413 0x36e410e889e948b)))) (q (q (q (w 0x1c1435485f3141a 0x215c63b870d0e06 0x23dc0a685e0913f 0x103c20d82df106e) (w 0x282a2f0c85707e6 0x1b0447b86d1096a 0x1a4c03d857b0afe 0x20dc37e86e1029a)) (q (w 0x17cc7f18ad10882 0x3bdc382889f0d52 0x1c3463b85e10e06 0x215c3768a450b2e) (w 0x12d636f89030dbe 0x1ea2f0c14d1ea9 0x3f4605438d871a 0xb8473a46e18466))) (q (q (w 0xef4172843f18c6 0x227e385890285c3 0x240a505c55d1805 0x227c3244a0d8c2e) (w 0x283412d81c10812 0x34942a184c084b7 0x3360668ae0913f 0xc3a506c1651319)) (q (w 0x3ac5924307860e 0xfae1f5807a9493 0x1ea4a8c95100f5 0xf5403d4385870a) (w 0xf7e1ef807a87ab 0x1ea08ec11d00f5 0x25ac03d436586ca 0x49e1aa812692d7))))) (q (q (q (q (w 0x1ea08fc11f00f5 0x46403d41098212 0xe0e1c1807a8233 0xe4a1cbc355072d) (w 0xd8c03d439386aa 0x26464c8807a86c7 0x1ea51cca3900f5 0x2c0c03d46a78d4e)) (q (w 0x2a265a5807a9503 0xfc254ccab300f5 0x2e3c03d43f186aa 0x2ade606807a9567) (w 0x1ea57acbb500f5 0x30e403d4125824a 0x2b26564807a95ef 0x1ea578caf100f5))) (q (q (w 0x31c403d4b0396c6 0x2c5e660807a9617 0x1ea58fccf100f5 0xd546a64b2b9a5e) (w 0x2d466c4807a9697 0x4b25a9cc7900f5 0x375403d412d86aa 0x2c86590807a96ab)) (q (w 0x1ea5adce2f00f5 0x249403d48fd91fa 0x2b5656a807a924b 0x1ea188c31100f5) (w 0x34b403d4b5d9d36 0x2db6727807a96c7 0x3e725baceb500f5 0xd5428f4b7d86aa)))) (q (q (q (w 0x2e366f2807a8a3f 0x1ea056c3550159 0xd5460c4b8f9fea 0x28ee51d807a974f) (w 0x1ea32ac3550ca9 0x1dac03d47598eb2 0x1ce639c807a8ed7 0x1ea5d6c3551975)) (q (w 0xd545474a95952a 0x45608a807a86ab 0x1ea547cb0900f5 0x43403d456f8ade) (w 0x10a6214807a821b 0x23fa03dc12300f5 0xcf416241238cfe 0x4b60968c889613))) (q (q (w 0x54c1ff84010ec9 0x1e003872b0e82 0xd820a9c1130755 0x87c67643ab8506) (w 0x17542f280148e83 0x2efe7208906976b 0x32a25e0c0ff1e55 0x2f2e30984150e26)) (q (w 0x542ec82c9157d 0xe1c3898bcb1f9a 0x271448288f31222 0x106451b42c98862) (w 0x234c07988f3120e 0x18b41648895138b 0x2afe47986e30fee 0x12b4583852b1acd)))))) (q (q (q (q (q (w 0x2f5603c8c20960f 0x328a2a9c5531a71 0x2f8658183650b76 0x1a545f083af1b29) (w 0x14642b389a897c3 0x1a541698e51061a 0x28e455d8b628a33 0x2f9e1fd843c9577)) (q (w 0x19342a98da50ccd 0x16542404bfb8c1e 0x300e37188fe8903 0x148243ec3b510f9) (w 0x38da290c4a319fa 0x85c51c4c058c46 0x3c7c39542178852 0x38d471844299cba))) (q (q (w 0x62a604c6950d3a 0x303607989df1b92 0x304e65a810f09bd 0x22ea60ac6db0059) (w 0x213460a84df1492 0x24aa426c30b183e 0x1b8c36f894318aa 0x2b2c4dd88291596)) (q (w 0x39e456588289493 0x2a7a60acc1f08da 0x305437183cd1596 0x2a7c5658942953f) (w 0x2b142a94a9f8bc6 0x29243f54ac59bc2 0xdfa524ca9f002e 0x88421d83f303e2)))) (q (q (q (w 0x20a449588471266 0x1b7c42689bb114e 0x1fac30784870946 0x1b8c6e18ac702da) (w 0x7c652488e3002e 0x307c016c02d08d9 0x1c6a3f5c6db03e2 0x1922426c64505aa)) (q (w 0x157c16a82730e36 0x181c2dc81b9109a 0x39e46ef86df001e 0x37cc471800d0db6) (w 0x6e63f581f11492 0x9ce0de8c1d0f85 0x7c460f81b908d9 0x6e46d280148373))) (q (q (w 0x11da0dccdf30fd6 0x31cc739828f09f2 0x199a0f8c6951fca 0x7c445989330e26) (w 0x1de418287650f02 0x1a544b28371051a 0x1b7c09783491262 0x24b425985890dc6)) (q (w 0x369444d86071242 0x2b0c49941f18372 0xf1c459428f974a 0x304c389881f11a6) (w 0x3cc4998ce50ebe 0x1b7c18589310dc6 0xb5643081b91136 0x7c614781f10029))))) (q (q (q (q (w 0x144236428f85aa 0x2b1407582d58996 0xc2c147898d0946 0x7c60f8855908f6) (w 0x1294147cc490b15 0xc2c075802c8ccf 0x156423d86670db6 0x250c33c8828805b)) (q (w 0xb4592875f914a 0x1b7c0dc886b1826 0x199c18580f30dc6 0x2262016c55908f6) (w 0x1aa44bd866b054a 0x13bc2c54559949a 0x37cc30681770722 0x620bbc02d0372))) (q (q (w 0xb4075896f0722 0x7fc2ac875e89df 0x49c36f800f0b72 0x16242c284870dc6) (w 0x13bc0bb86111be6 0x3cc01681f10372 0x5de306846c824f 0x6e60858ddf005a)) (q (w 0x49c65a810f02ed 0x15c2093c02d0372 0xb4093860d10f2 0x162407785b8824f) (w 0x37cc09380190c0e 0xf34537402d805a 0x37cc00a412781fa 0xb601685d90b9e)))) (q (w 0x5de2e885df149d 0x6e61b686d31745 0xfec4818d37106d 0x3d8c28f41f187e6) (w 0x72c2208553134e 0x237c4818715181e 0x7c60f888ab096a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,144294014114227627264418196650797851262980),(7,119860593524869),(10,14631420108),(12,119860593524883),(13,702641815212294172),(21,7121222419309793493125),(22,123709488275657),(26,990909029432852621),(27,2080933),(28,547232368923240973745765163144),(29,2080820),(44,126455515504783),(45,126457260597391),(48,8781695141207252517064),(49,716158662146629732),(51,309517048606315360509656973316),(54,14647043593583743614985),(58,3246955748884415168517),(61,544757999005658408721193205812),(74,109961364504713),(75,37783396429934395709267976),(76,1207024624592855044),(86,5111711971772292256281481385705525),(87,3579064714900919623688),(94,4543754980432328064379527609065607),(95,262462633392364954808224038934),(96,62266801009150399167463567),(97,2150098844208105591415719610859524),(99,3247018808627530489878),(102,9408852905719422787737),(103,3914975527847423274356054047203469),(104,8707709976289488240677),(105,8301994186211859808392),(108,62870636590030026458628232),(116,76472454251952029749911577),(118,32038858770779428822024222),(120,5866771761404971090020),(132,84122639949876),(134,5172564143276018035603335202086964),(136,8043739796118229385349),(138,7932969247588796801076),(140,84122639835188),(142,117108257234996),(143,86321663090740),(145,14228062310),(146,959348643239198748),(147,563000534513197081),(148,7822243731756700311687),(149,66498779238544706290983045),(150,64079857562056183929430069),(165,119989355981002403848904708),(168,16321605477540953281576964),(169,59243416400322270162124933),(171,716156463525970052),(181,9408807857625299656851),(184,2040039),(187,76472860120872193237770402),(200,571992680866155529791440134209),(210,16979787800),(211,6913015855),(214,68726255288373),(217,5172559208745083154613084496306308),(218,66195809909387146512580765),(219,67102393467518591576449166),(220,463909248687333414),(222,12886237208),(223,995397782834733202),(227,1076486767530934455),(229,1153061709319774427),(230,864757654881902656),(231,959350843269759108),(232,32038969437731422795522052),(233,7121303503895436451997),(238,4462669912998103529001676059066508),(246,532374972757682964120619630737),(248,626467483646474826750389379127),(249,67103315484924366876311577),(250,963839045505916981),(251,122060219670551),(253,67405731727066671241920652),(256,309521583738535051881183698969),(257,77076031200080366813184048),(258,552174456161016907438387986568),(259,463919145969704967),(260,1013427027905290373),(261,56629546901526),(262,1148541614466850871),(263,4415717708106377011541859512675432844937445380),(265,127008022667399),(267,42373645461717139747662525823989194804),(269,47832447107091),(280,1135030266232471759),(290,463926291318824992),(301,9335065927772095619217),(313,64986847011609844342243352),(314,17614035677211269650723988750433665028),(315,53332085735449),(316,20771337609746078179373908727253172249),(317,14647012062339038109700),(326,68726255165485),(327,7933036810931808010375),(328,10773348927599370608644),(329,4612231007313512865809),(330,48362678154834706887385097),(331,309517050082104427102773387286),(332,1459221260285812740),(333,292766964349378577),(339,56631627538439),(340,3800425643783823237127),(341,10847144912193109417990),(344,396364597642297351),(345,7859182271293958594710),(346,126455515504774),(356,7896075758891352981590),(357,4612231007314452406301),(360,4612122915974922108945),(361,68726859538497),(362,62871559102898836817985668),(363,12027736546106405347376),(365,6375989296),(366,102266259734690),(368,562985691106353184),(370,59927746158624),(371,2515281253486199497524266913726486),(374,824242854582845526),(375,562985690770677777),(377,2150098845719558045365482201071620),(378,7932969247039242313863),(379,562985691240636452),(380,60754389189383771959099408),(381,309517049565627119885699424281),(383,436884902144081951),(385,77077544251975361669415054),(387,33247747683392912806502438),(389,1013427027905683604),(392,77380661330747888502046772),(393,7416419867934277705863),(397,77077507502606249610174614),(399,117108525670534),(400,131402243891334),(401,108308808376373),(406,1148541614736023735),(407,144295343788495851535017823142750097448964),(409,2454434027395512092867571327639556),(425,1459221259950268420),(426,69823362190011879207272501),(433,103916265316404),(434,846777896022474804),(443,855785096552194183),(448,106115288719412),(449,101717107744820),(450,136901614297140),(452,309517048569435384261571362841),(453,136903426236440),(454,106115288473652),(455,9408879922918737567889),(456,123709756727446),(457,1116994424628510773),(459,1116998273120534581),(462,77077544396111991228653718),(463,441397847553171511),(464,14499438108649850052614),(465,144294346421231527369791077373652737662998),(467,1117009266021703753),(468,436889298177040406),(469,32988905971732),(470,77076142290417460775764122),(473,2150158270771006118245676462899229),(477,68725651234845),(481,35737148063773),(484,262463237855265752723526688774),(487,436884902009765913),(488,3579064714900919623712),(489,307041168638452088749129302044),(490,106115557187636),(491,869299194237804701),(492,77076658808251026444042385),(493,1144031407703040053),(494,1148539963052384367),(495,106115557072948),(496,106115556941876),(497,139101174472756),(499,9445872497405053116589),(501,103915459944500),(502,5369077797),(503,5903665252851260727429),(504,1135011021691519029),(513,1432179870104207390),(514,8301967182756440096913),(515,106115690315806),(516,139103322218524),(517,869298094726373530),(518,477898356109135971996419629198),(519,1148524020670759074),(523,1148541615004565708),(524,959348092879806524),(526,954863736585379972),(528,1148522919883980959),(529,1040432130981879958),(532,67294317402788548294579369273028919300),(533,1148557008301383839),(534,1144019871287582878),(535,53330676531217),(544,139103322218702),(545,2150158270771006118226982751887364),(546,8191322725116807815193),(547,29139608338437),(548,68723839246381),(549,7859218300090709098629),(551,61964864567030738534408327),(554,549493036447866899),(557,35738289143853),(561,20771155055679036032582681970187141152),(562,15052980062794107363376),(563,262473817173830138123534909444),(564,1906764406486337091359701582528516),(565,30226798351064124178899015),(566,9798992004),(567,68010231742054406217244806),(571,1459208065542299652),(572,12027736550504854511622),(576,262474421747429417079835713561),(577,112163609419908),(578,15053034108739421585474),(587,14899929111),(589,12027736546106405347334),(590,262473514794756239832709087236),(591,968387732828315801),(598,1148557009174143191),(599,1035941177416278150),(600,1035945575865442438),(602,76473081355648603488067639),(604,3984920106670586740815),(605,7895909108658213396501),(609,8486470657789723353222),(610,1148557008301646014),(611,55528894365704),(612,4464575984433589985302),(614,4612235510914550005837),(615,8560226109437932413073),(621,15053020595190753755202),(623,923326993851793540),(625,77077507516117048425160854),(626,66196547657539709675143308),(628,6125021676480437141532),(629,123709756268701),(630,441403896880578610),(633,486444290261033008),(639,5866771760304721264740),(642,30239925592100),(644,64380760693734155408089141),(647,77380587498732847067537556),(648,1139534415212847257),(649,11953954086055577944073),(650,64987179224166896399073412),(652,2535563674273484960087653168398380),(655,1139537709519003701),(656,8523364150336397279385),(660,3246955749984396582919),(662,262729560241413001934077090652983817019532),(665,4464503922990657339400),(666,17614360195764928077464281604348329988),(671,1013427027301343385),(675,292768064666525749),(681,123709689569481),(691,68726255394893),(692,55529028624404),(695,6789117975588439728180),(710,9408852905719019782279),(716,267426181756996974043675885612),(719,14352044306644888641580),(725,88859811120689798562496517),(727,4630904837),(729,1153045214363517088),(735,1010191112170181829038381989917),(738,436897547534204957),(742,307041169708493860410606764060),(745,123709890871453),(747,139103053660317),(749,1117015866312695895),(752,463918594066366495),(753,139103321989303),(756,702640711069343769),(757,8389263405),(758,631418941461512542885877375133),(760,436900845800595473),(769,105785621334696276439564318),(773,60754426100887967289737362),(781,120410952949910),(784,4612127419023585878035),(787,8302034749398522790045),(788,396364601467633671),(794,8302034749398522765457),(797,436900847075696657),(800,8117526771316441645188),(801,9408839381171007447110),(809,213861857525859),(810,47152718943753181107314717),(811,9408852904619977990301),(813,1785067468753108237505501098844164),(814,29140346839060),(818,7181492294),(820,31133566538780734719729671),(822,4612172462716843630628),(823,267426181646271479103239962668),(825,633902378470181061133354999968),(826,77380661434348274064105632),(828,562980193548083220),(831,16711843942),(834,14462535618802949144606),(839,116557896818697),(840,77078356066347187910713492),(848,17614238573113873849913672600012554271),(849,13429788191944442740780),(850,982950990770654184106749009938),(851,1148524020133707828),(855,869298643609600052),(856,1148536115969646727),(859,140202431144086),(860,131407076245678),(866,59378996994056),(878,711637464963784734),(880,292763115857354777),(881,1744948),(883,684615867199561752),(895,2251609940124150302693580440264748),(896,2150098845719631791801134525636612),(903,56629211357220),(907,3910988997042844647428),(911,1751936540138848260),(912,1967628967970217091786768424116255),(913,1769950938648330244),(914,1787965337157812228),(915,67102504287595721995239566),(916,1751958533056086060),(917,1823994134176776196),(918,1842008532686258180),(919,55528894365734),(921,3350797),(924,77378373754327766762922036),(925,19949194611137382822494212),(926,396364600863809543),(928,4464440845654886129684),(929,2072676),(930,3350811),(932,55617339926762582415908997),(934,3318049),(936,3252517),(937,3350821),(938,252559717282651716904162476036),(939,3252519),(940,7933005281333819416628),(941,2150158273491089243907087965470759),(942,1769972931565568044),(944,1783483730447679532),(945,68726255484964),(946,1819512527466643500),(947,1842030525603495980),(948,418863904819781661),(949,7933005281333752307764),(950,168797667561954888862771115236756950237190),(951,454899300049330196),(952,8389484636),(955,14429773959),(956,68726724976693),(957,436899197540294678),(959,3252549),(960,3318085),(962,563003283292266521),(963,3252551),(964,3318087),(966,14942340130748496445506),(967,218259904036963),(968,14610298737421724516418),(969,224307217989731),(970,97927603565744133803417670),(971,3318109),(973,9150621002836932591752),(974,262472305979671133941301526556),(976,9371954918371362455710),(977,3318111),(979,80273342496868),(980,8302034745000006516893),(981,116558031536260),(982,963857185367072791),(983,9297848144166682435708),(984,139647775719556),(988,7895895594564756512854),(989,118209782145156),(991,819735405523927094),(992,1035908187637710950),(993,684627416702812184),(997,824242854582861956),(1005,126453501706289),(1007,963886876610732057),(1012,10939588632),(1016,1008886589873487968),(1024,68723839320109),(1028,9408978994412750373017),(1029,2150190454491575473080290400067602),(1033,905307647540011142),(1041,68726724984891),(1046,4361215769275336959443417831604278),(1049,711649014467035166),(1057,43984559145005),(1060,954848891298914397),(1061,454903698095767557),(1063,1335348),(1064,59380406329364),(1065,7084373967159050666048),(1066,990909022788354101),(1068,3579082729849251946527),(1070,954846692007223385),(1071,4021714505176413519878),(1073,9445746392767196111008),(1074,14647106643980540108804),(1075,3579082729849252077599),(1076,1135025313664696350),(1077,163),(1078,391848905400557599),(1079,77077101530108795473338518),(1080,1153061707440677054),(1081,544757999522158235036050137222),(1082,59380406452277),(1083,7858875984734096695349),(1085,140754602877135),(1086,15089999660526313381934),(1087,454903698095996945),(1088,15033401440),(1089,309514329703673219129381273604),(1090,1033125766064871882756),(1091,864776898751143964),(1092,7416460413524660895889),(1093,864759852227330101),(1095,55529901097013),(1102,7181353014),(1103,4612235505965606707208),(1107,1134992872366907445),(1115,14647012049144898576388),(1119,5866771764703707406471),(1121,262463237818372264577114210310),(1123,11544076425),(1124,7268841412844082880644),(1125,67),(1126,391848905400533023),(1127,1148541615004549255),(1128,83571205636120),(1129,32989040254996),(1130,117111142457365),(1132,292763116058705949),(1133,35737819144209),(1134,3579064710502470123551),(1137,123709488029855),(1141,8264573720276410548248),(1142,140204712927451),(1150,990898031430934580),(1158,463918595274473497),(1163,59380809351221),(1164,477438192128548917),(1165,3911164655021236592669),(1169,7859254340435821404293),(1170,824250001542791220),(1175,88255274414896243519307780),(1178,68726725025851),(1180,9408708772936409096342),(1182,876609),(1186,292766964819165215),(1187,292766964819157021),(1188,954873080286290009),(1189,3800466180030908219465),(1190,8265105215405815439414),(1191,1008923978503233625),(1192,828757449729155124),(1193,6383316631413488566420),(1194,959335446885138485),(1195,1148544910922014895),(1196,140202162643142),(1197,1040437629144195247),(1198,4464575988282216226838),(1199,262474118076966323544475885574),(1200,544759509646406076895413289100),(1201,544751954487240799467821211788),(1202,34088551882774),(1203,391847256133115935),(1204,140202162249881),(1205,56825417196149820548546612),(1206,954847243776589854),(1207,1013428127551529110),(1208,562979093835128857),(1209,292763116192899097),(1210,9297884160865784561694),(1211,130857454854279),(1212,869299742987010207),(1213,60480052568134),(1214,77076142159802075190575246),(1215,9408852909568585900185),(1216,1148541614803132575),(1217,4464548966684452061216),(1218,140202162446495),(1219,118207567437959),(1220,20771337609743961784241661903336685572),(1221,1148536114828992671),(1222,127008023060630),(1223,123709487833241),(1224,869281050014056500),(1225,869283249036443676),(1226,84122639171612),(1227,116561186119852),(1228,30240126828564),(1229,900804048113434676),(1230,1116976830227611700),(1231,16980574328),(1232,2072696),(1233,14352044306644888551455),(1234,139648245604404),(1235,2072628),(1236,262470492037476332793191841836),(1237,7933005284632488460420),(1238,77380661164109754017243289),(1239,309517049934625056151176421396),(1240,35738154688537),(1241,105007722922016),(1242,67103315525461161569157145),(1243,86321931657268),(1244,436899747296108623),(1245,959379434061930643),(1246,1148522920622260386),(1247,83571273211928),(1248,959379434061930649),(1249,954851641957023808),(1250,963817603284262965),(1251,725163659088871452),(1252,1153060607592603709),(1253,954868684588818493),(1254,57429880105953286979477646),(1255,1153045210403151953),(1256,9445881507353287975065),(1257,544975691784421401),(1258,968380035038994585),(1259,7674552683927042113669),(1260,36573585135079029607907335),(1261,16711745608),(1262,32038895686789422668677150),(1263,117108525670452),(1264,959379434061930644),(1265,7416307274094698725521),(1266,4362567712),(1267,623982231920542016983911358489),(1268,14227513381),(1269,1121500773102043188),(1270,32989040255012),(1271,55529364185141),(1272,7121289990348647751840),(1273,563005485268467729),(1274,55529364168754),(1275,53330676514833),(1276,7416419867934143488133),(1277,68727664844860),(1278,83566440783896),(1279,45633759518740),(1280,711652310518341665),(1281,1148524020133732502),(1282,37782842987066042404225028),(1283,34088551882790),(1284,71333560125763488272449669),(1285,1013429777154580625),(1286,1040449724912705671),(1287,1148544363515273416),(1288,100063947628598),(1289,436899746289025049),(1290,116551789707302),(1291,869295895434592406),(1292,562985691106377760),(1293,68727664549933),(1294,17614096554156082120668584334258864148),(1295,77378373727307818400473245),(1296,436900846807228433),(1297,77077212197062438848536726),(1298,109959552278600),(1299,436897544044462097),(1300,5829873724570430832665),(1301,436897547266080776),(1302,53331213467673),(1303,1040432681274515591),(1304,436897547266080836),(1305,140203706269759),(1306,563009333827764284),(1307,117662039375958),(1308,851275997957562420),(1309,86321663098932),(1310,1148538315798208669),(1311,55529699713062),(1312,109960827248721),(1313,8117414155484079988869),(1314,1015915),(1315,14905446628856108064800),(1317,14362312790),(1318,1148548761561579679),(1319,8043748802220925706402),(1320,391848905400434719),(1321,819741999438700567),(1322,30240126844950),(1323,396364599655473159),(1324,62871263752303636082950277),(1325,14228103277),(1326,68009752068149049088393352),(1327,68723839246368),(1328,563003284097769497),(1329,1148548761762848927),(1330,3246865665346995552261),(1331,55528894283784),(1332,66498779238544706425299091),(1333,62870636653085369849487502),(1334,9298122889029766266933),(1335,563000534983155732),(1336,6789226065828122886289),(1337,16980115520),(1338,454903698095915033),(1339,716158662482231443),(1340,515045321926098099812703469702),(1341,67623992074260),(1342,62870046267194771252543621),(1343,4482878044082744748514611005898892),(1344,846777894210412596),(1345,2039932),(1346,1013431426018943109),(1347,292764215905927199),(1348,1148518520964980788),(1349,68727664844892),(1350,68727664451629),(1351,633902376256387097212742672436),(1352,53199193175658590463164552),(1353,114912388489348),(1354,954845043611828252),(1355,7084252354570109820981),(1356,633883637795502606018277417012),(1357,1148519072331456665),(1358,122060220588185),(1360,2039860),(1361,1148557009173881015),(1362,12886081585),(1363,562985690770677785),(1364,954873080286224471),(1365,113260906135695),(1366,40135395950617),(1367,60480052420678),(1368,4058747615362071183382),(1369,968361341596360756),(1370,633902376256405123706014400657),(1371,1015860),(1372,68009641239055924328562821),(1373,42373604926609097886983108837594243124),(1374,2550308869),(1375,8301998709598199447576),(1376,77380661164113053089005712),(1377,127008694264015),(1379,118210789040275),(1380,5172571580286572660623671028777012),(1381,1148541614467588279),(1382,954849988259815447),(1383,869298643609600157),(1384,140202833617055),(1385,20771662155538044358540889757403488302),(1386,6789068420596221313076),(1387,122060220342404),(1388,3800466180030908145719),(1389,423386198426673174),(1390,828754151395762311),(1391,633883637574137173534135525521),(1392,9408852905719489896601),(1393,9445872500153832251552),(1394,8486358059002946265241),(1395,116561186119863),(1396,130857386434599),(1397,9445881510652964102334),(1398,828750302635278469),(1399,68726255165460),(1400,77378373727300121617637428),(1401,2048766033420227578026672261546020),(1402,869299193969295412),(1403,77379074744119406673248272),(1404,3221397509),(1405,633883637721715641268445642897),(1406,32989308690452),(1407,1148524020201087142),(1408,869299743725125656),(1409,66497856883326622303944756),(1410,10200973336),(1411,1148557008637272279),(1412,2416058376),(1413,7416419867933874888756),(1414,77077322904561123455115417),(1415,1148541614467629206),(1416,436897547266064401),(1417,633883637574033531911652163604),(1418,141302345400513),(1419,8043649714779698905140),(1420,2474706541639984282934696663859250),(1421,495452589698654246),(1422,17614096578915487627562936575818088454),(1423,968358592548855860),(1424,824254949345116212),(1425,60480052568102),(1426,140202833797270),(1427,117108257235078),(1428,140200686117036),(1429,84122639843380),(1430,59378527240209),(1431,10603626526),(1432,463926292795433015),(1433,105564995960997),(1434,7248404551),(1435,1148541614467588255),(1436,138548129792049),(1437,14228258865),(1438,109960827043889),(1439,9664495665),(1440,3800452665933491224649),(1441,7121271975399778410649),(1442,140754602934335),(1443,9445881505698315427862),(1444,1351821),(1445,1135012671898640437),(1446,119989355981002403848830980),(1447,122407650373614628820762655),(1448,7932928701997742448692),(1449,6789122479187865673780),(1450,7416460400330521223220),(1451,981897982155882520),(1452,68726255222837),(1453,631417429234187241342173872180),(1454,5608481308422950846488),(1455,68725651243067),(1456,1144037465621373086),(1457,77075441242078467832651828),(1458,563009333827960868),(1459,436897547266064392),(1460,35737685041172),(1461,118210788769887),(1462,5756073231430671646748),(1463,11207573540),(1464,869296994543485073),(1465,7674638256168252833801),(1466,55617007907890002828402740),(1467,62569327638966539927036037),(1468,59380406067205),(1469,15053020599039849799746),(1470,9334737104521325355032),(1471,7382630445),(1472,396334361341009925),(1473,170158797699039872747662515200064999489568),(1474,3579082731499056005151),(1475,3579078226246403088413),(1476,26598692568999499179171848),(1477,77380660758733005022347286),(1478,7121289979352054923316),(1479,1148524020133584948),(1480,8523301086194899755143),(1481,47832917008403),(1482,34088551653395),(1483,968380035106267295),(1484,3247018808627530489881),(1485,67102393472023290447011975),(1486,1148557007630377119),(1487,127008492937417),(1488,6936696433976968110220),(1489,56631426072631),(1490,140202162643145),(1491,864759856120029237),(1492,2804229396311583113222),(1493,47832447205383),(1494,614076294640225621443714646069),(1495,62871559003799854209179781),(1496,1148557008100139198),(1497,539803519761609985081052635269),(1498,121510330744989),(1499,436899747296026656),(1500,876624),(1501,7932964725840985636894),(1502,33538124857380),(1503,963839046646939701),(1504,29140413784069),(1505,36557989103176568615828316027817656456),(1506,2064451),(1507,16912310332),(1508,1153061707239055519),(1509,9408852901320436670624),(1510,5111781306086673683860640257933472),(1511,562979092895604761),(1512,1148557007093506231),(1513,9408771827179080376470),(1514,463901001410355217),(1515,37480722248663321169739820),(1516,436896996301938705),(1517,56631627382837),(1518,1004420927289032734),(1519,56631627276341),(1520,455610297282748766945771159588),(1521,59380540940324),(1522,1135029716073283614),(1523,292764215570333727),(1524,105007051849766),(1525,59380540940356),(1526,55531578957860),(1527,18135916674773720695455750),(1528,16912449588),(1529,968374535534575763),(1530,9408974489713611079710),(1531,396360752573235225),(1532,20771337619641134942900394858547036164),(1533,9445881507353758081184),(1534,807167736469482422804719149124),(1535,562985691508899871),(1536,396347005926055943),(1537,16643981364),(1538,1148536115768320153),(1539,77078319276461627291467966),(1540,309517956960900548364993863684),(1541,292763115857379348),(1542,614065715321427015872297484296),(1543,1148557008704381135),(1544,968390480399360030),(1545,544758000149532182776164556934),(1547,119989097659022580941733892),(1549,1819512527936503857),(1550,64985740238497216365363254),(1551,118210990366855),(1552,56628540211208),(1553,37782953690066077199343648),(1554,122609976639518),(1555,1004420927825969182),(1556,13503503106795475697710),(1557,68726255386672),(1558,631425892895399069224497496212),(1559,9408668240540165521570),(1560,4612122919274195189789),(1562,954842292349968457),(1565,1044947826981871749),(1567,1040453574143320214),(1569,1044949476249747589),(1570,8560284662281073664198),(1573,923348437818286213),(1574,999917328266616967),(1576,66498484090639526938181777),(1578,68726255165469),(1579,14899929159),(1580,9683596973179999703731512337621482112832281657348),(1582,3579064711052628590623),(1583,140202431144134),(1584,68725651431484),(1585,563017030878896181),(1586,1076486768202145926),(1587,563000534513254429),(1588,77077323035185856701276317),(1590,633883637795466583818462560413),(1594,7932969247039242313876),(1598,68725852823612),(1599,59380137852945),(1602,828749752879423623),(1603,56631426146377),(1604,828750302635262087),(1605,968375087236694163),(1606,436897548205285393),(1607,3579064714900986667039),(1609,1035932380249383086),(1610,77378373727300121617735825),(1611,17614177713508382658974751463701684228),(1612,68726389776452),(1614,633902377437019262421562548381),(1615,477902286077402023408285507729),(1618,68726255263797),(1621,3579064696205866115094),(1622,3579064702802667421716),(1623,37782953658532082238308398),(1624,436900846807277585),(1625,1015875),(1626,990909029500035205),(1628,14942173484365392265222),(1631,77379554422519023688474774),(1633,9445746396066267529375),(1634,9445881514501254660255),(1635,562980193548083225),(1636,14430101654),(1637,279253417023758361),(1639,7600977380114030616710),(1641,9445602261634255159359),(1642,1013431972687224913),(1643,33539064520726),(1644,14899929223),(1645,436884901674221599),(1647,33551602663459632861003820),(1648,1040453574142976135),(1650,140202833797255),(1651,292763116192899092),(1652,67624126308374),(1653,1116998273120780341),(1654,544975689233932308),(1655,77077323026172059369865375),(1657,8302025738900263403679),(1658,35737684910097),(1659,720660063086346249),(1660,720660062951104521),(1661,1153061706366836926),(1663,8302034746649542385821),(1664,7382630465),(1665,7121267459154894831764),(1666,7416311777694326096007),(1667,3579082729849721454623),(1668,8486502191234996043910),(1672,7416419880578728534151),(1673,16980426854),(1674,108308673822773),(1675,9408663730892821413952),(1676,1148541614467506329),(1678,968374535467376775),(1679,9445746397716004724881),(1680,990909026278645893),(1681,217710416314417),(1683,1148518521434792086),(1684,3468384250457051414550),(1685,119860996194508),(1688,86321931657350),(1689,8301958157414907936913),(1690,110016271317448633482649637),(1693,9445881514498435940514),(1694,3468384250457521315862),(1695,3468384250457521315865),(1696,4464548965035184226333),(1697,3247018799279601066009),(1698,3579091737048036663313),(1699,8265145769249180598430),(1700,563000534513369133),(1701,77077507502610097900871830),(1703,12027736547755672788998),(1704,13429788191944442880044),(1705,562985691710218269),(1706,77078319276469324007080126),(1707,1040449724912951449),(1708,436897544044445713),(1709,544988887064502289),(1712,463924093772177433),(1713,1040449724912705683),(1714,66498779292603295183642772),(1715,140202833797318),(1716,66498779292587901819453501),(1717,544988887534608416),(1719,1182076984553959105691805419026237352963014660),(1720,1148557009174143198),(1721,396364600662237203),(1722,463918595274121235),(1723,495452590436966473),(1724,391853303446839316),(1726,423386749323124755),(1727,1144032513120985220),(1728,262472306053458110236139733022),(1733,3468384250457051414553),(1735,117108458356764),(1736,1144031963700273247),(1737,1148544913472209071),(1738,68726255222820),(1740,711654512695975969),(1741,68723436593188),(1742,4612172457220829274182),(1743,963880279541031001),(1744,5369094183),(1745,122060220211335),(1746,1040455223679312073),(1747,409875950441062425),(1749,14610298723676822274079),(1750,423386749323370515),(1751,436900846807654432),(1752,56629546967087),(1753,80273342496820),(1754,3468384250458863296519),(1755,21761550277852453192908804),(1756,60479649685552),(1757,1008926177124515936),(1758,262470492037476332790507159556),(1759,3579064709402958495773),(1760,4612122919274195460125),(1761,122060220588179),(1762,55528894382100),(1765,954848886466486293),(1766,396334361072549893),(1767,8191322730618124664967),(1768,262472305979617089645590052891),(1769,563003834994483255),(1771,119687567288493311217205314),(1772,9408911456361258516642),(1773,963886881912594521),(1775,990909029500002437),(1777,391847256133115929),(1779,68727664918605),(1780,97926681133956609142226948),(1781,436900847076180041),(1782,262474119257666047147497807878),(1783,77077101530108245583274134),(1784,68726255288356),(1786,828750302635253896),(1787,56629010030645),(1788,436899747295658001),(1789,1153045214564819104),(1790,1148557008100139191),(1791,396333811316736017),(1792,15089828501747556081668),(1793,262474421489161483201370275844),(1795,454903698095988761),(1796,1153061707239137463),(1797,7859141725702904152197),(1798,3800425643785501352004),(1799,40135328849937),(1800,396364600863916039),(1801,9445746392767397470368),(1803,60480052314167),(1804,130857454854183),(1805,626464157218677831915835392145),(1806,7933059319581075726472),(1808,77379554490085665703985309),(1809,2150158270771006118245676999958572),(1811,76167972019532010070442038),(1812,1134975279375450120),(1813,15089914069593136472110),(1814,262474420603564631530274086916),(1817,436884902143983641),(1820,40135395934233),(1821,623977396291208191541576237180),(1823,2398315446752919068680),(1824,68726389776437),(1825,869283249036984348),(1827,6789122479188201316487),(1828,117107921231941),(1829,436884901540003869),(1830,4612122919274396975184),(1832,7248412737),(1834,959367336615452819),(1835,3579064709402958495752),(1836,396360752573218841),(1837,8302034753246343700625),(1838,262463237744594294381683556356),(1839,4362584124),(1840,14905446628856175190060),(1842,68726725271643),(1844,144295676237479092629783422816950273032236),(1845,9298172442926566744188),(1847,1576312652513779742),(1848,2028458859877560318707880698101764),(1849,563009333223759925),(1851,14905446628856040955950),(1852,1013427027636887685),(1855,56631627382820),(1856,77077507502606249610174617),(1857,1148544913472086175),(1858,1153061707239112815),(1860,5608458752490387791896),(1862,869299743725289634),(1863,725165861937610782),(1864,1906764406485414754156016104947716),(1865,4464503896049669316628),(1866,1013398437112578076),(1868,9297807599672186118169),(1870,62870599701049876713406600),(1871,56630217932847),(1872,35737819275296),(1873,8264965591174996852832),(1874,4503148070659668846165739286274198),(1875,68727664771149),(1876,418883149025058886),(1877,8301863596116719902868),(1878,41874759087165481264996435036919005238),(1879,56825896815999337094086789),(1880,262463237633904823839481896966),(1883,2150175607069896720337864199553028),(1884,3579064684110969749524),(1885,67798659881706363606227128148241416221),(1886,436884902009823263),(1887,1013431426018943123),(1888,7248404528),(1889,140201625510047),(1890,463918595274367001),(1891,1148541614467260563),(1892,14026637360),(1893,1044962114592628775),(1894,77077839584549018143350918),(1895,396364598112100359),(1896,999917328065290399),(1897,9297983259302731743356),(1898,123615912074402259607429140),(1899,32038895686789422534418462),(1900,2150093893354938003046468040245270),(1901,1301598570319036460),(1902,544988887399997457),(1903,8275532635339816171549526231367712),(1904,3247018805876670799892),(1905,1010196854899879902102860070937),(1906,178277874168990781025231642630),(1908,60479649480721),(1909,62569327548896197049720968),(1910,59380137992209),(1912,7084265880767993774144),(1913,48383411126289),(1914,436897547266080785),(1915,140754602811582),(1917,262463237818372264576107577350),(1918,9445872497398072647700),(1919,131407076245671),(1920,4482939943200919493154118489407621),(1921,553991138517237782),(1922,163424709834326936883669647364),(1923,8264843959344669401113),(1924,62569327476838052316414088),(1925,633902378470208070085325897885),(1926,53330676514845),(1927,2150150837085366486082543669100548),(1928,2150150837689940085365348663181316),(1929,53330676457501),(1930,9445746396615687774361),(1931,436897547266080775),(1932,17613609744135224265723275030141386756),(1933,9408879931165477626015),(1934,68723033915437),(1935,40135395950599),(1936,3431418694817707868166),(1937,8302034753246343667857),(1938,4464503909243540373512),(1939,60477233561645),(1943,702645111263600673),(1944,62871558931741709610090631),(1946,29139474219027),(1947,10847144912193109417993),(1950,62569032400989367489888392),(1952,104465954168855),(1953,77378373754333815083630737),(1954,16980033590),(1955,7181443145),(1957,2081021),(1958,16979836958),(1959,103910627254322),(1960,3726584616047455150086),(1961,3800452665933491003423),(1962,56628540227606),(1963,56628540252182),(1964,3468384250458058186783),(1965,463918594066391065),(1969,9408852908468268966041),(1970,3800425643784830115865),(1971,262470492037476332793661702193),(1973,3579082729849721724959),(1975,88859811120687052333809673),(1976,77380661164111953040498841),(1977,8560226109437798195345),(1978,77378373754333265394868369),(1979,33551602487808252008824862),(1983,396345906414428165),(1984,55530907729973),(1986,1012661551713521343794266554372),(1987,17614339982689639249970322231486152776),(1990,1301576577401798660),(1992,4095641094161359568901),(1993,1144001177240477729),(1994,270246217769000979),(1995,2515281262251871046538346673750044),(1996,307042076882487434695022231580),(1997,15089733919008555704326),(2000,292768063861022745),(2001,81920394698802),(2003,1040435979809448071),(2004,3800452665933490757639),(2005,507587456404766858270768422918),(2007,1033125767164584837124),(2009,139103724306519),(2010,1148544913673740489),(2012,26390829277189),(2014,68726859538480),(2015,8052379075887457752606388582031381),(2017,711647910324084761),(2018,864777999537676313),(2019,3246874672546653085716),(2021,1153060607929049303),(2025,1010196854899879905402200621122),(2027,633893309312767021187264168093),(2028,116556621684789),(2029,4612240021110173220910),(2030,309517956628949234728290336797),(2033,16980377696),(2034,562985691106394148),(2036,1013431426018992285),(2037,563017030878732317),(2038,562985691710398512),(2040,4464530950636675080262),(2041,3579064697305511960593),(2046,563005484933021749),(2047,35738154688529),(2049,1002763471676183598563062243394),(2051,4612122915974922444832),(2056,68723839320117),(2057,1787970838340345860),(2060,995412629462950021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735402 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240a1b6cfb311f1 0xdb44e18ae30ce6 0x18b447984b511be 0x1c54218812311f2) (w 0x128c6b3890289df 0x1e422acc4ef11f2 0x3fc0c087251b5e 0x243c47188a28b73)) (q (w 0x6e22e8c91d108a 0x3a1470b41b9854a 0x2a3a0dcc1b907e6 0x29fc0ef4607871a) (w 0xa8c0a483708c1b 0x2b84281897e8c23 0x41c26f46678c1e 0x27e417644df8226))) (q (q (w 0x19ce03582c48cd7 0x139c270856114f1 0x44c3a4809b12c2 0x44e12f800b0012) (w 0x281a270ca6d120d 0x1b1c273c309061a 0x3dc42f45618656 0x194432c89991cfe)) (q (w 0x1d7e2e386f88e93 0xf0445385dd1239 0x17be28185ee8fd7 0x1f8448e8d5b1089) (w 0xcac74f484d921e 0x21e62e38a6e90bf 0x1eb444a497f879a 0x3a644014a4994a6)))) (q (q (q (w 0x18f41688dd694a7 0x3b3c7cd42d18e4a 0x369c2404a6d9daa 0x2abc2bc44818b2a) (w 0x29fe2fc86ab092a 0x26262ca8dcd1311 0x2a7e2fd85951b5d 0x31422dfce010b7d)) (q (w 0x154c3224aaf8bca 0xd6c17486c28c8b 0x2bf219bc3bd066e 0x47c0ef4ac58762) (w 0x1244b24ae38136 0x23b43224c15940e 0x52322c60f0e16 0x12b458385df0d66))) (q (q (w 0x87c17345df8c8a 0x4e44cc8fc706ba 0x177c48142e78692 0x177e38a802d1f96) (w 0x1d22583c6df11e5 0x100407b80ff18b2 0x259417382a907fe 0xd245688743106e)) (q (w 0x1b7c2cd836d134e 0x26845838a450282 0x232c0bf85df1e96 0xaa625984310dda) (w 0x1c543fa826f0ce9 0xaa61548f4b0dbe 0x17cc30a8f59106d 0x155c34784be86db))))) (q (q (q (q (w 0x123c1b6864d0a6e 0x376c47988df09de 0x1c540d2851104de 0xdb64d086df0552) (w 0x4e436f8f570245 0xfcc65f45df86da 0x9747ab8df7025e 0x1c542ef8123106e)) (q (w 0x287c6e545df8dbe 0x1fc2638dc5064a 0x1c541b388370726 0x215c372817f0692) (w 0x19d61b685df0dbe 0x240c13483e90d21 0x19d417380f31b96 0xdb42d184310dda))) (q (q (w 0x23dc36f88fb0bbe 0xaa436f88df0dbe 0xdb6207870485cf 0xe9a2efc7150c1e) (w 0x19d646f83a78dca 0x72e69581cb1205 0x72c1f385df1205 0x21ac17387150882)) (q (w 0x3b1427741cb8dbe 0x72c3fa88f311be 0x1d0a0e5c2a90dbe 0x1b7c47d84ef1232) (w 0x72e4d381cb0a22 0xaa646584290ec9 0x3d3409780f31859 0x25947a58569102e)))) (q (q (q (w 0x7c44d3891b10da 0x1bb45228b311a26 0x72c0bf81bd14e6 0xaa20f8c9a10e86) (w 0x23ca154c3f907ea 0x269a0f8c6df03e2 0x7c436f87f501d2 0xffc4b340e986ce)) (q (w 0x1fbc52f880283e3 0x1fd465286e285cf 0xf9e58087ef0ff6 0x10a65c188dd0d41) (w 0x1c7a277c34912e5 0x240209ec133027a 0x3b3433d45df9092 0x8e431f46778cee))) (q (q (w 0x178c44a467b8a9e 0x1b8c479468f8396 0x1a8637188f48d23 0x183c3898ac90e09) (w 0x464350826f1206 0x1b8c348838d001a 0x9bc5a8846c8e93 0x1a4437188f5071a)) (q (w 0x183c48147498e92 0x1a8413781a11b46 0xe34371874902ca 0xa4c41447498d22) (w 0xf844b9c8f10fc6 0x26861c68a810112 0x2b26130826b12e5 0x2daa580c6e311bd)))))) (q (q (q (q (q (w 0x11b431b848702b6 0x20c04485491456 0x1b8c3e94b5180ca 0x16745a8833d16d7) (w 0x1b8c2ef4b019602 0xe3408a86ed1602 0x4561c681149603 0x2cea430c7e910c1)) (q (w 0x1a4458086e3011e 0x358c4994b018e92 0x6ec58f47b18f62 0x2e344c683d50f82) (w 0x1d640ca81970d6e 0x21c3b587b1022a 0xa2c47b4115811a 0x1bec37582e91cba))) (q (q (w 0xf845e388490df2 0x4243718b8d075e 0xa0437688cb01c2 0x1bec3758c08832b) (w 0x1b8c5e388490df2 0x7454083af07c2 0x11b20cbc6ed071a 0xa7c0cb8195832a)) (q (w 0x65e03282c50586 0x6ee31c85f31b45 0xa2e4db83e11719 0x25244248d990375) (w 0x4540cb86e30106 0xb14140828b1842 0x3a0c6a5419780ca 0x1abc4bc89a10c46)))) (q (q (q (w 0xe340068a8107be 0x25ca0ddc16104aa 0xa2c0488055180a 0x20c0ca40558376) (w 0x4540cb81bb00aa 0xb141618c210502 0x1943a486911602 0x456371889280ab)) (q (w 0x244135871915f5 0x3a3420a83df1502 0x4544ea816715ea 0x1bb4372862d071a) (w 0x14c1be8892832b 0xe340ca81650dc6 0x2bd4208882c832b 0x4544ea816706fa))) (q (q (w 0x1540ca808d010e 0x1563a48691071a 0x1f4c59d89f311ed 0x1b8c5aa826b022b) (w 0x5940ad8db30e92 0x18ec3e941958d22 0x65e2c385f3132a 0x65a0ddc11d0946)) (q (w 0x21240dd88611356 0x67c08c811d0212 0x5fc4c881951112 0x1543a48691071a) (w 0x237c2f98dea832b 0x26dc08e88491292 0x8620cbc1950e92 0x2bdc05a80bd089a))))) (q (q (q (q (w 0x152431f8223106e 0x237c4a4862d071a 0x212414987d304d6 0x237c5958995136e) (w 0x65c5958165023a 0x2f60ca87490d22 0x224c0b38ae715e9 0x30d431f41978dc6)) (q (w 0x28120ddc21d04d6 0x1eac00e854910b2 0x5840ad8165106e 0xe340dd8199025e) (w 0x23f42ef41bb91f6 0x252446f81bb0b76 0x2f437681970dc6 0x1d243488055032a))) (q (q (w 0x31943844055956e 0x1545508c02817b 0x6561358e4680ab 0x2b5201bc0371719) (w 0x65e47a88f70bbe 0x984140838d17c1 0x2fc43718b8d11ee 0x9f45ad8197134e)) (q (w 0x269c5f886e3171a 0x17ec41b41bb871a 0x6ec01b427d91ea 0x68c017846c806f) (w 0x1c4c560402f9912 0x265a0ddc903132e 0x5c54c83df0dc6 0xdc02a857302fa)))) (q (q (q (w 0x9bc1c6819d1912 0x6ea0bec38d0ade 0x9bc01b83df071a 0xea0bec17d0dc6) (w 0x18ea0bec17d0e26 0x205c13e87d31092 0x2fc41f0805511ea 0x118413586e307c6)) (q (w 0x26b41ef884f081e 0x6ee0be8037071a 0x171c37d89b91fb9 0x2dc42298ac08517) (w 0x103c0dd838d07aa 0x6ee01b83df109e 0x8e44a085930c7d 0x2fc42e380550a9e))) (q (q (w 0x1b6c41487e307c6 0x5f448f83e11206 0x176a11cc0370376 0x16440d1808f13b6) (w 0x20a47c98c3085d3 0x36441f18bf107c2 0x15cc435838d15e2 0x9ac48f82e900aa)) (q (w 0xdc02a838d0472 0xa2a0ddc1bb02fa 0x205c357859305fa 0x232c42788ff0473) (w 0x2fc41f083af00aa 0xba6371803707c6 0x6ec17487110075 0x23fa0bec17d0d42))))))) (q (q (q (q (q (q (w 0x6ee0be817f0716 0xebc465884f0471 0xf841f18bf100aa 0x1b8c47a81bb006e) (w 0x8e638983108377 0x213c357895b0076 0xdc0be81bb04de 0x8e44814037871a)) (q (w 0xdc137865f023a 0x30247f587608077 0xdc41ff84010d9e 0x684097896d06e6) (w 0xafc03280710e4a 0x2cec152821b1842 0x240c38986070fa6 0xec44981cb17e2))) (q (q (w 0x205c59588fb007e 0x26dc08c838d1196 0x5fc3f48037023a 0xc4a01dc26f00aa) (w 0xb2c47a417d84aa 0x6ee08e899d132a 0x11641928ee50585 0x25f410c85b7162e)) (q (w 0x19ec3e980b50436 0x171c15282550836 0x224c41b896d129e 0x6ec4ce899511ea) (w 0x4742b9838d02fe 0xfc259803b00aa 0x4242368b8f1542 0x240c55b80370232)))) (q (q (q (w 0x15201dc037023a 0x224c01d899b1662 0xdc08e8b2b171e 0xdc08e88f68077) (w 0xdc08e89030076 0xe601c864e8077 0xe459d86951d91 0x240c389860711ee)) (q (w 0x224c427855917e2 0x129c043838d145e 0xdc08e88f91656 0x6ec41b40398076) (w 0x2cac08e805502fa 0xe455b838d006e 0x20dc6ad87d28073 0xe412a826b1386))) (q (q (w 0xec09180550862 0x9f201cc037023a 0x177c31b87d3190a 0x376c47a85490526) (w 0x1c4c303417d8ae6 0x5f4137884f1206 0x28bc44984b517e2 0x48c01c899b11f2)) (q (w 0x4744ca8b2b0076 0x1541c68037136e 0x2cec52d8b2c82fb 0x12d45f8817d0fa6) (w 0x15409180391336 0xec47c8a2f1126 0xdc08e838d1656 0xdc08e803b0cfe))))) (q (q (q (q (w 0x37c29380c4806f 0x9ac16683430056 0x390447b40398112 0x1b9401b81230077) (w 0x34443e540559506 0x244a091c2b313f2 0x1bea0bec89713de 0x1520ddc3cd0b8e)) (q (w 0x390449540558db6 0x17cc6b588f08473 0x229448f8a9d183e 0x2242149c0551282) (w 0x26ac45088971ad6 0x1ddc2c585f31272 0x30740b280550b12 0x9bc149817f10c2))) (q (q (w 0x30740b281a1043a 0xa4e70e817f10c2 0xb363df89d51839 0x387416682130525) (w 0xb366b588ee8527 0x264c174cd450f8d 0x234c1e688150b3a 0xb3601b821d059a)) (q (w 0x247472183cd02f9 0x9bc01b8367059a 0xb361e689ee82fb 0x5f44128927127e) (w 0x33642c585f31356 0xa4c70e80550dbe 0x6541598013006e 0x5940cf80f30342)))) (q (q (q (w 0x1566b1846c8027 0x14ec14c85751639 0x19c2b0877d14aa 0xa1c1448f0f0e3e) (w 0x15ac2b683491756 0x400c25e417d8772 0x1d9403b8027113e 0x5f44cc8505110a)) (q (w 0x15b42b58bef0772 0x3c745d588cb0d9a 0x3f6c614417d8692 0x1e3c3de82b70dae) (w 0x3c3c3b087670436 0x65614482870692 0x3a4434d85a708d5 0x1de46e988d30df2))) (q (q (w 0x2eac1dc86eb03e2 0x12dc16142998692 0x6542b0829f0656 0x3c74465848f0532) (w 0xa24143817d0692 0xc460a68d288533 0x3a189c2890cd9 0x3cf406f85b50a06)) (q (w 0x114422b81df03aa 0x3cdc162438b8136 0x2f5c3ab82890e5e 0x3dbc162438d8ec2) (w 0x1b8418080c287ab 0x62421f80430876 0x10e07e83bf031e 0x2cba1efc0251f5d)))))) (q (q (q (q (q (w 0xc746aa43e39512 0x7ea18ec5e500f6 0x2c120fdc6252032 0x18321f1c22f07c6) (w 0xb3c1f580a11742 0x2d5c3048dd8859f 0x35c18b85570aba 0x6f406a834501aa)) (q (w 0x8dc11087c881ab 0x249456e82b4868b 0x20ca207c3831642 0x103c0b1815916a6) (w 0x87411b82210f92 0x104658283831512 0x1f2403283390585 0xde414e8b530346))) (q (q (w 0x5644198951137a 0x201c20789b702c6 0xe0c5448431037a 0x232429f841c8673) (w 0x103e0ac81630036 0xe0c2078b5316d5 0x8ac21881bd089b 0x2c1410e84110672)) (q (w 0xde45488c9288a7 0xb3c04489bd15ca 0x1f5c3f889b70136 0x58c0ac84531036) (w 0xe0c5448431037a 0x2c1420883390456 0x66219cc21d07c6 0x249415a8053132a)))) (q (q (q (w 0xe0c20883391642 0x16219cc21d160a 0x185c21382190172 0xd9c2f4880709d2) (w 0xce41198227043a 0x86603d883680b3 0x8641f1c5dd106d 0x8664de84250142)) (q (w 0xce411384e3165d 0xc7447a405980b2 0xf646dd8fe30146 0x109c693886f13d6) (w 0x206c42d87d71076 0x8f410e843100b2 0xce411982270482 0x237c3288d7680b3))) (q (q (w 0x311447988f911ee 0x29c0ef85dd0d02 0x28e435485250a56 0x34761870916c6) (w 0x3610e8617023e 0x157428080950079 0x256054811f19fe 0x11f401e808b0fa5)) (q (w 0xd8c04a85530c4e 0x3c54280a903be 0x17b408f8385001a 0x5cc0b7816908da) (w 0x90402c86a10c2e 0x87419c817f047a 0x71c531400d884e 0x1a8430b8427001a))))) (q (q (q (q (w 0x89c59783390482 0x49454a400d8672 0x343718816801f 0xb4a006c3390466) (w 0x2074413803d87ba 0x16621586170466 0x10e449a8f7705a5 0xf1c19d8d95050a)) (q (w 0x1ffc5f887e50d2a 0x7841b380590ff6 0xab433b40598856 0x177473c807b0d06) (w 0xf43ec88f70136 0x3e9c30b817110d6 0x3a0c55d407b884e 0x185c48087e10bba))) (q (q (w 0x3e9c51d807b10d6 0x2c1411e842b084e 0x5cc0b4846d00b2 0x8740af84271f4e) (w 0x1aa433e407b801a 0x20f47a6884505a6 0x17403d800d044e 0x233c6ec405d80be)) (q (w 0x15c16780d50146 0xb4c3548e8900a2 0x23443f387f513be 0x10c40bc805d0ff6) (w 0x15e435807b043a 0x26dc4ab802f16e9 0x87443580570706 0x254c1b2402f801a)))) (q (q (q (w 0xdd421289bd1472 0x1acc309870880af 0x1f9a02ec1d91d7e 0x646998fc51d12) (w 0x1ad438486090c26 0x3bc02b805d1472 0xbc00b80eb02b2 0x1ec006821d0862)) (q (w 0x8cc11087e68033 0xbc51487e4805f 0x884115844c805f 0x1ec00c802f043a) (w 0x8dc5a987c880af 0xbc10e8b6d1066 0x174435805680bb 0xbc1c18a2f02b2))) (q (q (w 0x1ec00683670032 0x2a1435987088033 0x364c51c405795c6 0x1f141f3805780ae) (w 0x8ac0de87c311a2 0x3410e8431044e 0xbc0ba816d0c1e 0x17603d801902ce)) (q (w 0x47c16789bd00ad 0x1f9c41588331f86 0x5b40ba802f00ba 0x1ec00c81670c1e) (w 0x1fe200cc00d043a 0x15e500883b044e 0xf202ec16702e6 0x47c48e88f503f6)))))))) (q (q (q (q (q (q (q (w 0x244c751809b1fc6 0x15c11e82410fae 0xf45f8405f8032 0x1fd404d86df03f6) (w 0x2d7447582430f8a 0x5a402f87fb0f86 0x15c0f084271f4e 0x70400c800d06ce)) (q (w 0x301c20f81be807b 0x8c45a48d4703aa 0x28e43718b751606 0x5644d389b712ae) (w 0xf4544838310d6 0x340b8821d0862 0x201a01ec01900ba 0x206a02ec23b045e))) (q (q (w 0x2a2402e88eb0442 0xf400c836702fe 0x3cbc78387f880bf 0x6401e805f00f7) (w 0xbc02c807a8033 0x77c5e98a84807b 0x28ec0d5846d014e 0x9fc10a8ea51472)) (q (w 0x3e9c2118d270c2e 0x6c44194059884e 0x77c05082dd15c6 0x28ec51c83e303b2) (w 0x17e41582af055a 0x3f0c02f821906fd 0x87400c80591056 0xf4582800d044e)))) (q (q (q (w 0x2d5c2f287f480b3 0x90c3e283d91576 0x21bc0e087f916ba 0x23d202fc057043a) (w 0x25ac3f8811f155e 0x1f5c1ec80a11b76 0x28e402f823d0482 0x349c437827f16c6)) (q (w 0x15c2138fa70846 0x6410e803d00b2 0x26dc0ce400d801a 0x884419403d8706) (w 0x16608c81090036 0x1b8c40b8221106d 0x640068a89007a 0x2243e4400d843a))) (q (q (w 0x664038833046e 0x8ac00d80890f8d 0x68c0ac80190442 0x6610e819d1912) (w 0x6840418345102d 0x6408e80590252 0xdf200cc383043a 0xe0c00c815f00a6)) (q (w 0x6c4d281988037 0x57c1c1800d043a 0x2cac755401b8032 0x661c180190036) (w 0x644db83831d55 0x2dd421688c68037 0x6f41c18b2106f6 0x64006843102fe))))) (q (q (q (q (w 0x8ac41b403d8036 0x103c04486e30fa6 0x10c40bf81bd007a 0x6e00d80190382) (w 0x68a006c00d1205 0x644db821d0036 0x1b8c00640198706 0x6e12d87d2801b)) (q (w 0x3c9a01ec57304ed 0x17dc38489a90d52 0x14f42a286390be6 0x187c00a40538c7e) (w 0x97467740598c32 0x369c6e68c9680bf 0x1654114813b0bf6 0x20e16c81b480f7))) (q (q (w 0xfba04ac68d174d 0x93422740a784be 0x3ae090811081ab 0x11ba005c00b01e1) (w 0x177472d40ef9fd2 0x42630f8b9e81e3 0x3272088c08902a5 0x99456f41198e26)) (q (w 0x2be2c880ae824b 0x337a094c5a317ed 0x16441e841538d12 0x5e61138be682eb) (w 0x32aa01cc0090071 0x93443941b18b42 0x6f604d8f00836b 0x1952067c1d3019d)))) (q (q (q (w 0x1a2437f41bf8382 0x5e00b810c838f 0x7ea086c6871811 0x9645e141d38242) (w 0x7ee30e85ec83b3 0x2a7a10bc24d042d 0x93455d42198452 0x8c61438f0e8457)) (q (w 0x14b211bc5a11d71 0x1a5c279425b849a 0x1e465800684ff 0x2552142c6510cd1) (w 0xe8c21d42ad90ee 0x10045c142cf887a 0x3c740f283ff03d6 0xa941a48df714aa))) (q (q (w 0xc762de8b8485b3 0xce6073888318c1 0x2fe21a2c54b097d 0x381c2638d9b0092) (w 0x12603f828914ea 0xd8436986f30cb1 0x60414b436386be 0x8a446e43758ad2)) (q (w 0x1ee2ca820100f6 0xd6c7a886d50c51 0x145c63e846286fb 0x8d467643858c7e) (w 0x2be478282c28747 0x2c3ec43d19196 0x344a005c81d107a 0x24a21eeca73096a)))))) (q (q (q (q (q (w 0x18a43aa43e39646 0x63c010836087df 0x8cc07e83bf0086 0x104646b89370087) (w 0x3aba20fc1e110d1 0x7e421081ff07d6 0x2e40db411f823e 0x7e61e088d2836f)) (q (w 0x7fe0768b4f0ec9 0x13e06f804f01b5 0x1b8c17dc1f105f5 0x250c478893b108e) (w 0x24443898715114a 0x2afa1f5cb150e26 0x108638a890f079a 0x3e41ff84011e21))) (q (q (w 0xf3446989670202 0x10844a1893b108e 0xfac38a8805006e 0x106449544218e26) (w 0x45c38987151286 0x20a42ee81171ad2 0xfac402826f1206 0x34a1f5c4210e26)) (q (w 0xfac452442180ca 0x42c68143eb8e26 0x6840b1846c885b 0x564216444d9bea) (w 0x11341bb846c885b 0x68c018840e86ef 0x9bc29f81170566 0x14ec3c842b3870e)))) (q (q (q (w 0x384426087250a86 0x3cc07b857108e2 0x113e03a807f0316 0x344a0d2c1a51005) (w 0x1dc2d544538a3e 0x115e3ab814b0002 0x2bb417a810708d9 0x59c1c3826118ea)) (q (w 0x118e34a82ac820f 0xef422d446b8ff6 0x7360e688a888b7 0x32d2237c0f71e69) (w 0x17540d944a7a032 0x6ce5d284a718be 0x55a25ac6df1239 0xf044aa415782ba))) (q (q (w 0x138e231891282bb 0x1b8c7f184e9923a 0xdec21282b489e7 0x21c2368d631916) (w 0x21e0b3819f011a 0x143a212c3fb12c9 0x14061f48ef70bae 0x225a279c4f311e9)) (q (w 0x2a74243812f0416 0x36ec30f89591992 0x24143fc8915141e 0x1b4c5f487088417) (w 0xa9470b8ba30d52 0x3cc53d811c8a2f 0x4a08ec41913f6 0x261c380091a3a))))) (q (q (q (q (w 0x1e842b88d210905 0x50c179401396c2 0x1066705844c85e7 0xad2028c051130d) (w 0x5b4645837b0632 0x113627a8d808633 0x1cba293c3f90a8d 0xc261958fbd0612)) (q (w 0x266201cc09d0071 0x1a1204ec029004e 0xa343bc852d8eba 0xee411845598d2a) (w 0x6d22b7c99911a6 0xee457e4587976a 0x16d60a98de68b23 0x17562be851b0af5))) (q (q (w 0x176e2f581530d81 0x177e34d8ea90de9 0x10ea2f4c1591405 0x13245a081eb03ce) (w 0x7ae67b82c283cf 0xf1c1da8edb048d 0x2fac65c8be28bdb 0x1b0c7608153040e)) (q (w 0x10d421b87651726 0x10de34a8935078a 0x17de00280f70185 0x1c1438abd1331) (w 0xa946fb8f1d0c0f 0x5260a181490692 0x123c0dc85f315b1 0x18260f089e68373)))) (q (q (q (w 0x22ac0e585e31125 0x72c2f188a48c1b 0x183c6728d088397 0x189e1388a8e8bc7) (w 0x21c41b6841b0071 0x199c56b80150ac6 0x183c43580cd15c2 0x193e1388738819b)) (q (w 0x2f2c1bb82090029 0x10541c3826f0bd2 0x21c400a4655865a 0x331c40f466795d6) (w 0x20da334c9310ffa 0x9a4636466d8c2e 0x15ac5e08c968cef 0x5233fcb410daa))) (q (q (w 0x154a30accc30c2a 0x52324c6490b9e 0x1932342c32d1796 0x184c20b46498c92) (w 0x1a264318649082f 0x13ca346c6231d01 0x188c18d46919292 0x1a5e3958a468637)) (q (w 0x2f22350cf4711d1 0xb8c42146b58c46 0x1bd6390863e8dc3 0x1a5e4658b950d2d) (w 0x232c1fd8139059d 0x26a428d897a859f 0x1b045bf84fd17ae 0xfd41fc87090d52))))))) (q (q (q (q (q (q (w 0x169c2f988cb07e6 0x2f4c43780148dff 0x1c5604a89368e23 0x18e2276c5a909d9) (w 0x230442489cb070a 0x14e629c88668b53 0x209a37ac6f50c6d 0xb3a208c8030822)) (q (w 0x2dc00a42cf844e 0x2de02780dd0146 0x5844b283fb106d 0x321c65740dd825e) (w 0x1b34368856b18c6 0x123c6d881e707ee 0x318c35e8d768e43 0x1c8436686d11fda))) (q (q (w 0x2b345c541e783ce 0x7c4cc46bd8856 0x27604e8b670042 0x16f42e186f30cdd) (w 0x1adc26f80148cdf 0x127c3588161175a 0x14f462e46b190d6 0x1c8619f8ee88d6f)) (q (w 0x1c8239cc1731a95 0x93453187d30d52 0x7ba126c837184a 0x1b242cc862f0b5a) (w 0x63414280411aa2 0x1c0402987250f66 0x10cc1fe8dab1346 0x52020c24107e6)))) (q (q (q (w 0x7be1298def07b2 0x22ac40b823b0b51 0x16661218df8850b 0x200a2d4c23b1a81) (w 0x6222d6c8450452 0x3e54392462f9e82 0x2e1c4d48791076e 0xede11186b70b8a)) (q (w 0x1202380c6950375 0x9f411484819b5e 0x9f647a88fb106e 0x3cc6988ce7102d) (w 0x17f42e18f668e93 0x18fc21f83f70b4e 0x8bc2a482ff1ad6 0x32143a481a28bfb))) (q (q (w 0xfd417281c68e93 0x3bb4390898305b6 0x90c19f854f085e 0x14f42fc863c867f) (w 0x8ec2d485c50766 0x1de419889a88767 0xd4c34a8c2b051a 0x1e443bf878717fa)) (q (w 0x1bd435b90070b7a 0xa3604e8549045a 0x1ac23acc5f3192d 0x2d146fb46b18496) (w 0x2a8c77f89388ed7 0x124e2498f168eef 0xc6a15ac0b90569 0x274003431b82e6))))) (q (q (q (q (w 0x1e7ab8df70926 0x3d5a110c22111b1 0xe741bf4497892e 0x7bc26f8e1a873b) (w 0x109c1ce44df8bae 0x30a23d8c8350f57 0x38ac1c687bd1d82 0xe361d883bd0676)) (q (w 0x20223dec25f18a1 0x123425f47bf84d6 0x2772037c53b00de 0x1004183448d8dc2) (w 0xd2414f84e70656 0xfcc71987e6860f 0x35aa273c70914c6 0x139c2f9862300ae))) (q (q (w 0xcec6dc88930d52 0x22440b987b080af 0x5cc20f44e7987e 0x25941798546883f) (w 0x184454383fb053e 0x36ac52342f38692 0x1cc392872b1816 0x6240c78131026e)) (q (w 0x2fec06641318452 0x1b0a066c71304de 0x1ec619d8e5f1392 0x340b389b306f5) (w 0x22c1c547c18706 0xe6c1fe80528717 0x2f32029c43d07e6 0x10043b047c3864a)))) (q (q (q (w 0x29e23e5c71707fe 0x200438b40938126 0x36aa3ebc3fb127a 0x2ca438247e9878a) (w 0x19f65b7867c8fe3 0x2c3a412ce831471 0x28ec60684ab025e 0x26fc59644ab86ca)) (q (w 0x1a0c765482b867a 0x153455681290d8e 0x52416c6e5067a 0x148456b8c5f08fa) (w 0x10f223ec4a30212 0x12aa3f4c43f0fd2 0x7ba255c60f104a 0x14746804825825e))) (q (q (w 0x30941ce8d4a8a3b 0x87411783f3106e 0x20ce47a89e51cbe 0x237c0f68681099d) (w 0x39443e985370a92 0x7b642b86e51dda 0x18fc16d85a71f31 0xb12267c5491ad6)) (q (w 0x1ecc5eb8d350a26 0x268c1fe84fd0efa 0x133c1d883bd00a6 0x14e19d83bf086a) (w 0x20dc612824d1a95 0x23ec1f981ed00a6 0xefc40b81671182 0x1a3441b41ed91f2)))))) (q (q (q (q (q (w 0x10f4289c21d045e 0x237a0f6c33b03da 0xe742f98d6b1aae 0x20cc47a83f3086a) (w 0x30943d5439d82ce 0xe7421e822f106e 0x23d40b3883303da 0x3dc02041ed8676)) (q (w 0xe6c1208f7f0262 0xcec1e783bd1c66 0x309412687388083 0x23ec47c8041106e) (w 0x205c71983f31182 0x10619d83cf077e 0x38fc126c06b0e49 0x38cc0988dab01ee))) (q (q (w 0xf3c1de82411efe 0x15c0b984e68263 0x1040988837184a 0x230447d81ed0fea) (w 0x10619d88f51126 0x15e3e082770fe9 0x23d444985730082 0xa7450a40418676)) (q (w 0x144c21e83f306fe 0x2adc6ab81670676 0x224c020885d1292 0x401c214404191ea) (w 0x27941e0805683db 0x20dc117833b0ae6 0x104376871d0d6a 0x23d444986e50862)))) (q (q (q (w 0x15e77e88f68083 0x3cc6e582650a01 0x16ec02b439b8e1a 0x1fd41cd82290c72) (w 0x105465887d30f7e 0x269c6fe85f30e1a 0x59c6ab877680af 0x309402b885d1292)) (q (w 0x280a02bcdfd17a2 0x111446f439d82ce 0x1e42214c7f511ea 0x3dc392872d1dbe) (w 0x3dfc0c6818900d6 0x2eda035c31d0d6e 0x110c03544458b86 0x11147bf86b7063a))) (q (q (w 0xc6c2518ed080d7 0x30940b9824f0852 0x8a40354429906e 0x1e1440b842900d7) (w 0x15c48088c111f6 0x9dc47a839d0fea 0x23d42b9839d0fea 0xf340798a6e873b)) (q (w 0xe1c40b8849010e 0x21744a48107006e 0x22ac02b8901073a 0x10644988f50082) (w 0xcec1f98fa1106d 0x15e30684c50856 0x2794113898b106d 0x10c437283970782))))) (q (q (q (q (w 0x34643fa80571202 0x396a043c8930082 0x25bc3e98b0f01de 0xb0c46f80790b1a) (w 0x183c1bf829d155a 0x396c2dd85b081df 0x4143e980e501ce 0x23ec4d187371bfe)) (q (w 0x1ba47328c11102e 0x1fc34a851911be 0x37340c6818911ee 0xed41f980ef025e) (w 0x344f2843d078a 0xcec5538817010e 0x240430788c111f6 0x10468c87f500ae))) (q (q (w 0x2b2c45540579126 0x104449805701cb 0x10468c889280af 0x310c607868081df) (w 0x19142a9844102ee 0x370c626846d11da 0x2c9402041058c1e 0x1df426a847682ef)) (q (w 0x23dc4d185191932 0x10fc1e283b5087a 0x3419d88c111f6 0x23e21bfc173106e) (w 0x21c0bb837f173e 0x11b400e81051202 0x3bc33a83a7189a 0x15c6e188570dca)))) (q (q (q (w 0x39444980410c1e 0x237a020c8930082 0x1c2435886a91b72 0x10f446c83f3102e) (w 0x20dc21883670dca 0x10419d8cdb184a 0x134c2b486a280af 0x39740a987b501c6)) (q (w 0x281c22d83b11c56 0xfcc6fb854712ca 0x158472886a90e12 0x237c2a4809d1b72) (w 0x15c11d88170d62 0xd9c46088fb0dca 0x336c61288370862 0x23e202bc0410676))) (q (q (w 0x15c4a48497187e 0x10466d80dd184a 0x15e47a8ab70676 0x21e0b08cdb106d) (w 0x9ec13b8fbf0311 0x1aa436182eb0ec2 0xfe45c4870900e6 0x10f461283f307ea)) (q (w 0x217412083cf19b6 0x230447d80570fea 0xcec47a80410ae6 0x3765a2901080af) (w 0x1524072cc2b11ed 0x3bc30588de81df 0x41612589b71566 0x10c440b89cb1e19))))))))) (q (q (q (q (q (q (q (q (w 0x21c06e810482ef 0xcec66d8c25106e 0x9da043c04102ee 0x21c3fa82411432) (w 0xcec02b86ed0e3a 0x23d42b986e50862 0x1a4404e88de80af 0x50c7588c3f110a)) (q (w 0xa246e2829f025e 0x23dc47c8a0712ca 0x23ec5d8876b07e6 0x5fc38688f51182) (w 0xd245ce88370c22 0x10402b88ab006e 0x143c7d188f6810f 0xdc1f482610bae))) (q (q (w 0xd242828eb0820b 0x187c082881713d2 0xdc1a48611010e 0x1c3402088c111f6) (w 0x15c4558b9d106e 0x332c1f9839a810f 0x6247f987d304ee 0x1fd442e81390452)) (q (w 0x15cc5ce8837010e 0x15c45588f50082 0x3844bb846c810f 0x221452181058d52) (w 0x1a546e283af0d82 0x212447b868313de 0x23e41db87d30b76 0xb6404e828d0dea)))) (q (q (q (w 0x23ec37288df0a92 0x184478e817f1182 0x4520bbc3070692 0x42462f80150ab6) (w 0x125c47c847d0946 0x5247ab41099202 0x11c40d688f68293 0x156c0a488f90a42)) (q (w 0x17cc02c8cb10fa6 0x15cc47d81770212 0x104043890111ea 0x15c455803702fe) (w 0xa940a1860682ef 0xd243088df71eae 0x21d423885208287 0x23dc08a86950ab6))) (q (q (w 0x42402c814311f2 0x15cc47d81771292 0xd2478e817f11ea 0x240402b88ab006e) (w 0x19a02cc041010e 0x3714503896501c6 0x158447b89ef0ab2 0x1a4446f8549013a)) (q (w 0xd2402c8c250212 0x22ac47a88fb006e 0x104043890100ae 0x237c62b8a2c80af) (w 0x21743fa806b184a 0x23d4043890100ae 0x21d202cc8fb1182 0x111460081331752))))) (q (q (q (q (w 0xdd414b869515de 0x23ec02c84b311ee 0x10404389011182 0x23d402b885d0fea) (w 0x23d402b87f504ee 0xbcc41b40578ae6 0x2b5c455801d131e 0x183c46088fb019a)) (q (w 0x1ec202cc04100ae 0x13bc35483f30812 0x1c2c30684ad098a 0x1643fa804100ae) (w 0x62c1ff8fbe80cf 0x21e09c8ccb0f96 0x40440fc80f70551 0x20dc59b88ab0676))) (q (q (w 0x230447d807f010e 0x23da084c3491e3a 0x128c587812f052e 0x237c106817791f2) (w 0x15c46088fb0212 0xd2402c87f51782 0x42603389010082 0x42433a849702ed)) (q (w 0x1643fa80671202 0x183c02088c111f6 0x19e55b805980ae 0x1f5a084c1611649) (w 0x11b400e80a7025e 0x9b440b89951b9e 0x236c1fd87d31aa6 0xdc4558109106e)))) (q (q (q (w 0x16402b860f1d8e 0xdb2084c04100ce 0x2a2c2dd81df0142 0x87c40b83e111ee) (w 0x1fc0c5818d01e6 0x9c45fd8b4711be 0x37fc45587d30e26 0x23ec42b8139059e)) (q (w 0x19c02c80570c1e 0x4e608487f50082 0x205c14084ab11f1 0x2a9c1ca8e391842) (w 0x215c37284310676 0x19c02c805706ce 0x4243fa807f0082 0x5de56888aa80b3))) (q (q (w 0x23e202cc05700b2 0x16446f820d1f6a 0x10402b8139106e 0x4e619d817880b3) (w 0x9c43e98b3b17a9 0x1c4c7da8bfb11f2 0x10402b81391156 0x42402c86750fea)) (q (w 0x1ea45d280148083 0x2a9c40b84eb04a2 0x19c02b860f0676 0x42402c86750fea) (w 0x2fea033c041106e 0x19c455871304ba 0x16433a8041106e 0x1b0a020c0570212)))))) (q (q (q (q (q (w 0x514029872b1f22 0x1d941c68db50af2 0xec41fe856b0ef6 0x10f446c85cd077a) (w 0x8bc29e854513ca 0x22ac19d8f6b191e 0x230447d89010f7e 0x32343e985fb1126)) (q (w 0x23d4020894f11e6 0xcec1178a1880a7 0x1a5459a8ad280af 0x19e47b80598612) (w 0x15ec2bf86cd099a 0x230447d812f0ef6 0x15c4558a030bf6 0x253c47988f500a6))) (q (q (w 0x3e5a029c8930082 0x18202bc94b14fe 0x8ec02b88f90d06 0x298c2f986251ad6) (w 0x394410186a909fa 0x1b9446f85491b72 0x23cc47a88c111f6 0xcec2138041129e)) (q (w 0xec418681fe80af 0x16644c182e509fa 0x3bb439089f7085e 0x137a030c2430a9e) (w 0x354051855b1d3a 0x94c1ec808f03de 0x42472588168213 0xcec02b80610fa6)))) (q (q (q (w 0x23cc46088fb10ae 0x109c020894f11ea 0x224c029883702be 0x95440440579202) (w 0x224c48080571156 0x15e7ec8053106e 0x22aa030caed06ed 0x20dc0af80571406)) (q (w 0x1a8a029c89300a6 0x91442f86c30a8a 0x1ed40768453061a 0x29b41de83b11202) (w 0x9041e781311432 0x230447d833b1c66 0x3bec40b40578fea 0xe6c22f83af07d2))) (q (q (w 0xbf418b87d304b2 0x17cc35c8a211f52 0x2a8c5e8870d04fa 0x23ec28f84531bfa) (w 0x22ac20a87f51182 0x23d44a7805300ae 0x4e6449804111e6 0x39320a2ca6d1dc5)) (q (w 0x36843ad81798bea 0x188438f41ff8a92 0xd4c3be87290ca6 0x2ab4160832b050e) (w 0x17ac03f81ff14ea 0x836248848f0a92 0x1de4122c6c50bb5 0x2bc247820d0d36))))) (q (q (q (q (w 0x152403f8a2d1cb2 0x349c15a8210841b 0x12c4625846d0356 0x7ec1ec801501aa) (w 0x542588c4a84ef 0x11b4045809b1e12 0x7ec13b816f02d2 0xb0c1a18b7283f7)) (q (w 0x108c14e8acf075a 0x93c42b81ab1a4e 0x312c3388d2684ef 0x344160427d9876) (w 0x76c1d680650a16 0xc9414e8acf01be 0x6ac13b8d270846 0x28c2ad827d08da))) (q (q (w 0x2e4442b886f002a 0x105412781fb071e 0x14dc5d740d18082 0x1aa404186c716e2) (w 0x333c30e8a4d036e 0x76e1278415002a 0x2dc40fe8acf0815 0x93c06c80d70682)) (q (w 0xb743498a0881b3 0x2b3c04186c103aa 0x29340db83250d52 0x5466781db0c3a) (w 0x26c06c85370ab6 0x3440b4846d0116 0x237c0fd8b91071e 0x51411f87d3041a)))) (q (q (q (w 0x1e1441b8817049e 0x105409c890100d6 0x14c3fa80571156 0x230447d88571126) (w 0x1044a788f311ea 0x2244b6819c80a7 0x1f4c64287491a62 0x152472884cf0486)) (q (w 0x23d446088fb11be 0x205c125833b129e 0x1bfc4c14057906e 0x153c19f842f0b32) (w 0x23c3a440838486 0x92c02b80830fa6 0xecc6758837102e 0x1b94218833b19b6))) (q (q (w 0x23cc47a88c111f6 0xd241b38041129e 0x106c381405780a6 0x356c36388370d52) (w 0x23d43e98b3b0a9e 0x20e386804111e6 0x3ac40798501102d 0xfcc6d682311332)) (q (w 0x259c2fd830703e2 0x2eac47a88c111f6 0x253c47980530692 0xf72068c70d0082) (w 0x64c28040d98372 0x9ac3868c950212 0x246c47b41098836 0x36446f8109102e))))))) (q (q (q (q (q (q (w 0x20c13580d1106e 0x240402b88ab0e1a 0x14c47a88fb10ae 0x65202bc04111e6) (w 0x149c1fa85f91eae 0x94748833907be 0xbdc1d983c12022 0x2eac19d8cdb03f2)) (q (w 0x15a041c3491e3a 0x2cd2068c8f5022a 0x27b424d86f50de6 0x8c40be878716f6) (w 0x36b42bd87610ece 0xb2c3bd8f571eb2 0x5342fd830703e2 0x3661a48f1d1756))) (q (q (w 0xd245d588850add 0x45615b89ec8213 0x4245c9821b091a 0x152404e856101de) (w 0x5fc02b80d90106 0x23cc47a894f00a6 0x4e647d88c10082 0x39720b4c2871b6d)) (q (w 0xafc57c8ed71726 0x3c744cc89ed1b36 0x230447d89e90692 0x278a0c9c04111e6) (w 0x3cc4ee8965025e 0xcac4f4899913da 0x3c7409c88df0326 0x36441b80d10692)))) (q (q (q (w 0x14c0bf80570106 0x10447988f5129e 0x36f2041c8fb1182 0x9407c869b0dd2) (w 0x6ec63389b90df2 0x20c1e685c712fe 0x23d446088fb00ae 0x23cc02983491756)) (q (w 0xc0a02bc041129e 0x2dc464f8acf0172 0x904455852d0732 0x1ac0a28f1d106e) (w 0x205c14e829f1202 0x295447c84530fa6 0x3d6c5ec83f30362 0x1fd41c98de30282))) (q (q (w 0x14c1b3834900ae 0x230447d88570dca 0x1044a788f511e6 0x394427d8dd680a7) (w 0x1c942a48ad91c1a 0x308410d80211b6e 0xcec15282070e1e 0x20e0298ab680af)) (q (w 0xff418e86b71351 0x111441b83c5076a 0x3454489e5087a 0xcec47a88c111f6) (w 0x253c02980371156 0x3ba05cc0830082 0xdc45580830676 0xb42068c8f500a6))))) (q (q (q (q (w 0x86c01082430a9e 0x81c3878c2100ae 0x11b202bc33b054a 0x8ac4b585070222) (w 0x37c06b83151472 0x92c4db80a301aa 0x6bc10b40ef811e 0xc5459941118c3a)) (q (w 0x156c06f80d701de 0xe3c08880150146 0x23e419f87d3011e 0x92c06888df00ae) (w 0x2e44498cdb106e 0xcec0418285136e 0x215c0bf80371156 0x23d447988c111f6))) (q (q (w 0x15e0298041129e 0xc3418282d3125d 0xf143a9887d15f2 0x9041e78ee3135e) (w 0x205a05cc33b1c66 0x27c41d783e10516 0x26ba068c8c105fa 0x3e079800f046a)) (q (w 0x1bb41b283e1032d 0x1abc5e640d78702 0x80441b825901a2 0xafc160832500fe) (w 0x1f4c00780d70502 0xde4097829d144e 0x10543538381171e 0x22ac37688570dca)))) (q (q (q (w 0x15c3fa80830172 0x23cc47a894f00a6 0x3e47d88c10082 0x3a9a03dc21900f5) (w 0x262470186cf0c62 0x362c10d837100e6 0xa941038c211eca 0x2c62068c1410ef6)) (q (w 0x74427d8fdb0ada 0x2be439d80af053e 0x39642f58c2b0d92 0x35e403f873d155a) (w 0x35e0a0877b0a92 0x6344c482b90435 0x52077c1411d9e 0x35cc08885f91f56))) (q (q (w 0x3c941e880f31b5a 0x1dec42b82a30572 0x237c1c788170282 0x1ec41b805301ae) (w 0x230404180d111f2 0x224c5ec87d311f6 0x15c3fa894f001e 0x35e47a804111e6)) (q (w 0x35c6c5863301c9 0x20c007889301de 0x23d44a780570fea 0x23ec460804111e6) (w 0x230447d80ef046a 0x1044a788f511e6 0x224c04180570fea 0x37b47c240d7801e)))))) (q (q (q (q (q (w 0x3be29e854516f6 0x38e4339807301ca 0x1dec06880d7058a 0x23ec46080830282) (w 0x1fd44a7800f1126 0x23d402088f300ae 0xdc41a7852c81a3 0x1a6c58c40d786e6)) (q (w 0x15b46ca88230dd6 0x1c5c39d848d0a5a 0x2bc29980270cb6 0xa8c152877b0a92) (w 0x25ac236402781ae 0xe2c00a80a301aa 0x116401388df071e 0x205c1f0811108be))) (q (q (w 0x3c940c680f3046a 0xa9415b82bb11f2 0xc94195833501ae 0x20dc20d825901a2) (w 0x5045ec87d300f6 0x2e4455800f1126 0x14c02b87f50106 0x23ec42b88f5129e)) (q (w 0x3e02088f31182 0x1a647168f4f0df9 0x194432c80230d26 0x23e2011c28917b6) (w 0x3cc011850f1e16 0xa2451f8efd058a 0x205c204826311ee 0x230447d88570442)))) (q (q (q (w 0x20dc306833b0e16 0x8e4d3800f0856 0x274441b886d134d 0x3a446f88ed0aa6) (w 0x10447980231126 0x8e007860d0e16 0x3dc4f28f190879 0x1264770822701fe)) (q (w 0x224c21586bd106e 0x230447d84531eb6 0xcec385804111e6 0x8c3fa800f0c1a) (w 0x3c52011c901156e 0x269a013c8170812 0x274441b80270442 0x2aa447687f50aa6))) (q (q (w 0x183419d80230fbe 0x10447989010e16 0x9e7ec8023801e 0xc8400a809f14b1) (w 0x282c0b1841d0a5e 0xd1c50b8d3b0e0a 0x118454d83f105e2 0xe1c586841508ba)) (q (w 0x22ac4e18713065a 0x18b442b8893004e 0x1fd401186ed001e 0x31f416d8e6880a7) (w 0x8c43d18dad1cde 0xbdc29383f51cc2 0x15e1e0901110da 0x1cac03dcaf90add))))) (q (q (q (q (w 0x199c2788b4f1b5a 0xfcc3b28f5711f2 0x259c18381f1029a 0x15c45587131756) (w 0x18b401183491e3a 0x23ec460804111e6 0x14dc4e84083801e 0x2e666286a90d8e)) (q (w 0x1c4c04188370836 0xd2478e80571156 0x230447d87f500a6 0x23cc00780230c5a) (w 0x1c4c70440538082 0x13c403340d1801e 0x15ec2bf8d2b0d9a 0x369c06885f30c26))) (q (q (w 0x8c46088fb0276 0x3c196804111e6 0x1aa47de88f680cf 0x19c41b80d7998a) (w 0x9c4558713082a 0x14c00780231126 0x15c08c88aa804f 0xe4c78e8817106e)) (q (w 0xd9c1a48cc70106 0x1b94029817f004e 0x18b446088fb10ae 0x104479800f0046) (w 0x14e20a8f74804f 0x117c15b83af13d9 0x259c0a683f314aa 0xd4c2604057864a)))) (q (q (q (w 0x278c34d86bf11be 0x1c7c09787790efa 0x281c10d8a550a5a 0x3cc01282b7057a) (w 0xebc5ac88d313da 0x2eac02b88371ee2 0x23ec02988930692 0x10447980231182)) (q (w 0x9c419a832b064a 0xcec45587131676 0x342029c00f004e 0xcec45580670cda) (w 0x14c3fa800f004e 0xe4c6698de280cf 0x14c3fa80671126 0x2cec45582710e26))) (q (q (w 0x1b9401383250676 0x9e02088f3001e 0x16942dd803312c1 0x2b541b2841d02b2) (w 0x98c4db837b0a32 0xf141da83f311ee 0x279421e83af1396 0x23ec00c8a890706)) (q (w 0xcec00780231182 0x6601380371156 0x54c019ccaf0d85 0xa9428d80538bfe) (w 0x31c69e834f053e 0x5344668a511002 0xafa033c33b07f6 0xdac1b482c3052a)))))))) (q (q (q (q (q (w 0xb4c76081c68107 0xcec15288f70d2a 0x31e01b88ab07ea 0xb0c52b80710e55) (w 0x23ec73080c70436 0x22ac00c88930676 0x23cc0118027006e 0x15ea038c8c10082)) (q (w 0x394476086fb089a 0x286c34e86cd0dd2 0x1c4068c33b078a 0x95c31688fb0106) (w 0x644498067106e 0xcec17789951182 0x3c01180371156 0x1fd4013804111e6))) (q (q (w 0x3bcc68288de80e3 0x20e00e85af08da 0x6ac0418e5d03d5 0x95c46088fb042a) (w 0x25b400e87168107 0x2e4c1da8083025e 0x23ec03888010872 0x224c03388370c2e)) (q (w 0x265440b88c10032 0xdc455833b05de 0x104479800f0046 0x23da038c7f5004e) (w 0x230447d829f086e 0x95c0f580371156 0x26544608067106e 0xdc455833b05de)))) (q (q (q (w 0x20c08f896c8107 0x1c41f9843d0872 0xcec42b82ef102e 0x644498067106e) (w 0x9c3fa80371156 0x104479800f0046 0x3ee416140719182 0x3961b5808390ca)) (q (w 0x20dc4b68b9b08d9 0x2b8c05d85d281d3 0x282c1d780e913ae 0x91c00b811113ca) (w 0x18b442b8817132a 0x95c30b80371156 0x5e3e987f5106e 0x237a074c2db0c05))) (q (q (w 0x16ec6578f230912 0x1b342b58c610dee 0xf1c074857b0afe 0x1d1c3d180e5002e) (w 0x23ec2cf8e610ec2 0x20dc30b833b0c5a 0x104479802300ce 0x1c43e9800f1182)) (q (w 0x22ac1fc83f507e6 0x644498027006e 0x13d43c840178fea 0x394476086fb01ca) (w 0x286c34e80d10dd2 0x18b447d8017078a 0x6444980670676 0x9c3fa80371156))))) (q (q (q (w 0x104479800f0046 0x20c1b940179182 0x17b4123829f0e96 0x200421e8439078e) (w 0x224c0338071002e 0xdc455833b0032 0x18b446088fb0fea 0x104479800f0046)) (q (w 0x198c0194017804e 0x35cc15f83d50c02 0x1d5c39282911afa 0xff46e685190ea2) (w 0x3b3c09d8da70fd2 0xed41e2833b087a 0xb4c47b401993ca 0xed400c80ed061a))) (q (q (w 0x344f2843d078a 0x8c46088fb0676 0x224c00b804111e6 0x1e41614019804e) (w 0x189c14e87d31676 0x22ac389838115fe 0x3c42b88930032 0x3c9200cc017004e)) (q (w 0x2e22019c07315f2 0x3a424d843500fe 0x39746d68d7305b6 0xfd419d82a50546) (w 0x34473087a30f12 0x718282 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,144296839352535274296059322194644818919442),(4,7933059324530891366535),(5,662084122818347024),(6,100609676443681),(7,140202766663801),(9,42207532678107937361004285122248343689),(10,14631420108),(11,1148534461332914200),(12,1148534461332914230),(13,9335065927772095619088),(17,140201960636537),(19,1148534461332914229),(21,7121222419309793493125),(22,123709488275657),(23,711654513232584737),(25,4464503909245083918341),(26,990909029432852621),(27,12953264180),(28,7121222422059109458053),(29,116556621996085),(30,118204009971737),(32,140202162684025),(33,32039781144017959102160921),(36,20771337619643250858250628492928630788),(39,7674638256168252833927),(40,14429528199),(41,170158133044459826899299887636892321415199),(42,8523364146484884848772),(43,633883636688261053600795861023),(44,2535603289866305303236796926672949),(45,126457260597391),(46,711654509541597217),(47,9408852908468268966047),(48,57430765657760713921446034),(49,716158662146629732),(51,37782178881763590418128927),(53,309517049934629559752213127193),(54,14647043593583743614985),(55,48383813820423),(56,11419163611826253341819856443452305875814901293060),(58,3246955748884415168517),(61,2535563670040953260795149242482693),(67,17614055959619966534215695585589133316),(73,34564106562010543516398765987259793540),(74,105561505751093),(75,37783396429934395709267976),(76,1207024624592855044),(78,3579064707202727452677),(83,707149264204210309),(86,5111711971772292256281481385705525),(87,436896997912944648),(91,539804727765020336780639010951),(92,77380661308228239487082544),(94,77077507502615598076510342),(95,262462633392364954808224038934),(96,62266801009150399167463567),(97,2150098844208105591415719610859524),(99,524932822681571271567133212711),(102,1148541614467588249),(103,477901982886594815883943747725),(104,20771337607268384712042200486008569878),(105,8301994186211859808392),(106,7564070381167729320071),(107,633902377437104834112815865904),(108,170161290184081083538541464767892751114264),(110,9445881505698449727541),(117,981901830580838533),(118,32038858770779428822024222),(119,1182078346846541853054663774087393146237403140),(120,8302034749398053003409),(130,1044962116002242579),(131,968380035038945433),(132,20771337584975489112424845499961589764),(134,37782953514402599168942084),(137,37222846507322080862869729226383229061),(138,270246217769164839),(142,959350841658875964),(145,527423212379279607622431645849),(146,77378373727311666691154065),(147,563000534513197081),(148,544979540276461593),(149,66498779238544706290983045),(150,64079857562056183929430069),(152,2150175604953501723214426629464089),(158,14351864157159685283844),(161,262474421341443402777422454808),(162,2535563673064485448072870414778393),(164,309517050155981475390159052824),(165,119989355981002403848904708),(168,16321605477540953281576964),(169,4095636594410358423596),(171,87421443301508),(174,959335446885179445),(180,178279385289371811164280922118),(181,9408807857625299656851),(184,2040039),(186,436896997912944672),(187,1148541614265983040),(188,4612122917624928198736),(190,20771337587461041704478779541022801944),(200,571992680866155529791440134209),(210,10201563160),(211,6913015855),(214,68726255288373),(216,4464548944140570927126),(217,77077101642727926034350237),(218,66498779238544156535169158),(221,563009333559205917),(222,547233879785268492816664821893),(223,4611978782643293773853),(229,139654957113537),(230,900825486711267392),(231,959350843269759108),(233,631416825509016589837861486725),(236,4462645154196358469107155039518856),(238,4462669912998103529001676059066508),(243,170161290123211571504131352918879679979551),(246,170158797699025012933460976629480648081439),(247,631411082262823192958776557713),(248,391845606865674271),(249,67103315484924366876311577),(250,963839045505916981),(251,122060219670551),(252,562985691240636436),(255,20771337609744264790658001431872061479),(256,309521583738535051881183698969),(257,77076031200080366813184048),(258,552174456161016907438387986568),(260,1013427027905290373),(261,631418941535231970679567597592),(262,20771337609744264790644486783558393881),(263,4415717708106377011541859512675432844937445380),(265,127008022667399),(269,47832447107091),(272,292763116058697757),(280,262469584605147276133123006482),(283,4464548932045674561556),(284,139646366179381),(290,37782916819088230664585224),(294,14647012045845893816324),(301,32071479521656860587651390155357560972),(313,64986847011609844342243352),(314,17614035677211269650723988750433665028),(316,20771337609746078179373908727253172249),(317,14647012062339038109700),(319,55530505019440),(325,309514329519489529910640623645),(327,7933036810931808010375),(328,10773348927599370608644),(329,532378599313879956115267026998),(330,48362678154834706887385097),(332,1393940869255011140664794804555510190295973912),(333,292766964349378577),(339,56631627538439),(341,10847144912193109417990),(342,959335447355236405),(344,396364597642297351),(345,557137400099583062962833924124),(356,7896075758891352981590),(358,563005482449936413),(359,3911106096131452690457),(362,62871559102898836817985668),(363,12027736546106405347376),(366,102266259734690),(368,562985691106353184),(371,9298023787844509892632),(372,386280817165636509466852843548),(374,824242854582845526),(377,32038969482769618696396804),(378,7932969247039242313863),(379,562985691240636452),(380,60754389189383771959099408),(381,309517049565627118236297584665),(383,436884902144081951),(387,30240126918687),(388,68726255165487),(389,1013427027905683604),(392,3468384250457051414559),(393,563009333827739701),(396,8486470648993630281862),(397,9408875423715948757151),(398,4612122917624927748127),(399,117108525670534),(401,108308808376373),(406,1148541614736023735),(407,144295343788495851535017823142750097448964),(409,2454434027395512092867571327639556),(411,495431696695836717),(412,309514329334900468891244347396),(415,36573769616030566256664593),(418,3579064707203733790728),(425,1459221259950268420),(426,69823362190011879207272501),(433,4612140933120600080404),(442,309517050082104427102773452825),(443,57430765657760713921413252),(446,250090487513754119355054333988),(449,101717107744820),(450,2535541389539462979876797752508448),(452,309517048569435384261571362841),(455,9408879922918737567889),(456,123709756727446),(457,1116994424628510773),(459,1116998273120534581),(463,441397847553171511),(464,14499438108649850052614),(465,4464548955135687204884),(468,436889298177040406),(469,32988905971732),(475,1182071539703335079482556755788259152279683076),(477,68725651234845),(481,35737148063773),(484,262463237855265752723526688774),(487,436884902009765913),(489,307041168638452088749129302044),(491,869299194237804701),(492,77076658808251026444042385),(493,1144031407703040053),(495,1365185175439756402694),(496,106115556941876),(497,1134975283201105958),(499,860288144343277592),(501,77681785908953378146664606),(502,5369077797),(503,16949442013729150976692547009172799492),(504,1135011021691519029),(513,1432179870104207390),(514,8301967182756440096913),(515,106115690315806),(518,477898356109135971996419629198),(519,68008829591321131181178908),(520,76168082704487954373943349),(523,140202833862860),(524,7859141738347757772936),(526,954863736585379972),(527,1135025315879575676),(528,8301994186211859808265),(529,1040432130981879958),(530,292764215905869846),(534,7859182270744404107411),(535,53330676531217),(545,2150158270771006118226982751887364),(547,29139608338437),(548,68723839246381),(549,7859218300090709098629),(551,299483875735971895026612245580554013188118),(554,549493036447866899),(555,8052369180830731155637200048529439),(561,117106377793589),(562,15052980062794107363376),(563,262473817173830138123534909444),(564,1906764406486337091359701582528516),(565,959350291902668824),(566,9798992004),(567,29139474259987),(572,12027736550504854511622),(576,2150190462955089363180250850385945),(577,112163609419908),(578,15053034108739421585474),(582,32039485987104481519976478),(585,463924093839286279),(587,999917321688899637),(589,12027736546106405347334),(590,262473514794756239832709087236),(591,968387732828315801),(595,959379983817744517),(599,1035941177416278150),(602,123159597514848),(604,3984920106670586740815),(605,7895909108658213396501),(609,8486470657789723353222),(610,1148557008301646014),(611,55528894365704),(612,4464575984433589985302),(621,15053020595190753755202),(624,1135024766727143477),(625,1008923422908743733),(626,66196547657539709675143308),(628,1135030265694650421),(629,123709756268701),(630,53882311630898),(633,1835104),(639,5866771760304721264740),(642,30239925592100),(644,64380760693734155408089141),(648,1139534415212847257),(650,64987179224166896399073412),(651,1148539957682946103),(654,43985767292993),(655,1139537709519003701),(656,8523364150336397279385),(660,3246955749984396582919),(662,32038895686787773401235486),(665,4464503922990657339400),(666,17614360195764928077464281604348329988),(668,3579082729849184919583),(671,1013427027301343385),(675,292768064666525749),(681,123709689569481),(684,309517050082095424301565329438),(688,43984156532783),(691,68726255394893),(692,55529028624404),(695,309517049565546052343023435794),(707,64382900799801523545710726),(712,68723436593172),(719,14352044306644888641580),(724,4464548965035184496669),(725,88859811120689798562496517),(726,9297870665461944557601),(729,1153045214363517088),(730,309521885822330429057383383084),(732,9683530061420486130592402781587626420600043618310),(735,144295842370691207100172729958146370625540),(738,436897547534204957),(742,307041169708493860410606764060),(744,9297717512285737893918),(745,123709890871453),(746,396364601467985942),(749,37782916819088230664585262),(751,4612235505965606707270),(752,463918594066366495),(753,9408875429215654756552),(756,1148524020133732499),(757,8389263405),(759,9298167940976811319452),(760,436900845800595473),(763,2150098844208105591415719946510340),(766,20771641868173960392825312004312367135),(772,76169705891850805626265625),(773,60754426100887967289737362),(774,139103322144832),(776,30239925460999),(778,77379554494589265062920351),(781,120410952949910),(788,396364601467633671),(791,57430765657721123381649428),(794,8302034749398522765457),(797,436900847075696657),(800,8117526771316441645188),(801,9408839381171007447110),(804,9445746397715535306912),(807,77379554359468629777588276),(810,9408852904618971553945),(811,9408852904619977990301),(814,29140346839060),(818,7181492294),(819,9445881510652964077758),(820,76170812840640655999295541),(821,497707513132654136691491266646),(823,2535556245424434171706761261039660),(827,633893309312767016789217656989),(828,562980193548083220),(829,436899747295633425),(830,1071983718195134500),(831,144296839291688045787520327853786221944857),(834,9408852899671169228960),(836,9445881507353623863456),(839,1139534415145738326),(843,2150096368932563748957379895541764),(848,13422649441),(850,982950990770654184106749009938),(858,1153061706769293471),(859,436897547668422687),(878,711637464963784734),(880,5369208877),(881,1744948),(883,684615867199561752),(890,29319845722925071409258527),(896,563005485268508701),(904,77076548127786584186790038),(906,138551350878261),(907,3910988997042844647428),(911,1751936540138848260),(912,60479649619985),(913,1769950938648330244),(914,1787965337157812228),(915,67102504287595721995239566),(917,1823994134176776196),(918,1842008532686258180),(919,55528894365734),(921,3350797),(926,396364600863809543),(928,4464440845654886129684),(929,2072676),(930,3350811),(934,3318049),(938,252559717282651716904162476036),(939,3252519),(940,37054380540778021120238017087317155844),(941,2150158273491089243907087965470759),(942,1769972931565568044),(943,563017030140657693),(944,1783483730447679532),(945,68726255484964),(946,1819512527466643500),(947,1842030525603495980),(948,418863904819781661),(949,9445881505696973250613),(950,168797667561954888862771115236756950237190),(951,454899300049330196),(952,8389484636),(957,436899197540294678),(959,3252549),(960,3318085),(962,563003283292266521),(964,3318087),(966,14942340130748496445506),(967,218259904036963),(968,14610298737421724516418),(969,224307217989731),(970,97927603565744133803417670),(971,3318109),(973,9150621002836932591752),(974,262472305979671133941301526556),(976,9371954918371362455710),(979,80273342496868),(982,963857185367072791),(983,9297848144166682435708),(988,7895895594564756512854),(989,118209782145156),(990,66498484090637877402304657),(993,5111781306086673683860640257802289),(1005,126453501706289),(1007,963886876610732057),(1013,76170481055921719178928181),(1016,1153061707239137452),(1024,68723839320109),(1029,2150190454491575473080290400067602),(1033,905307647540011142),(1042,631411082262823192958776516631),(1045,684615867736195089),(1046,8523296548504639578129),(1061,454903698095767557),(1062,76170591740923851226185849),(1064,59380406329364),(1065,7084373967159050666048),(1066,990909022788354101),(1071,6912868399),(1073,9445746392767196111008),(1074,14647106643980540108804),(1077,163),(1080,1153061707440677054),(1084,4612122900580148682772),(1085,140754602877135),(1086,15089999660526313381934),(1087,454903698095996945),(1088,15033401440),(1090,1033125766064871882756),(1091,864776898751143964),(1092,7416460413524660895889),(1093,864759852227330101),(1095,55529901097013),(1102,7181353014),(1103,4612235505965606707208),(1107,1134992872366907445),(1115,14647012049144898576388),(1119,5866771764703707406471),(1121,262463237818372264577114210310),(1125,67),(1126,391848905400533023),(1129,32989040254996),(1130,117111142457365),(1132,292763116058705949),(1134,3579064710502470123551),(1137,123709488029855),(1158,463918595274473497),(1163,59380809351221),(1164,477438192128548917),(1165,3911164655021236592669),(1169,7859254340435821404293),(1186,292766964819165215),(1187,292766964819157021),(1190,8265105215405815439414),(1194,959335446885138485),(1198,4464575988282216226838),(1199,262474118076966323544475885574),(1200,544759509646406076895413289100),(1201,544751954487240799467821211788),(1202,34088551882774),(1203,391847256133115935),(1204,140202162249881),(1206,954847243776589854),(1208,562979093835128857),(1210,9297884160865784561694),(1213,60480052568134),(1215,563003283292266516),(1216,1148541614803132575),(1218,140202162446495),(1221,1148536114828992671),(1222,127008023060630),(1225,869283249036443676),(1228,30240126828564),(1231,16980574328),(1233,14352044306644888551455),(1236,262470492037476332793191841836),(1237,7933005284632488460420),(1240,35738154688537),(1242,67103315525461161569157145),(1243,86321931657268),(1244,436899747296108623),(1245,959379434061930643),(1248,959379434061930649),(1249,954851641957023808),(1250,963817603284262965),(1251,725163659088871452),(1253,954868684588818493),(1254,57429880105953286979477646),(1255,1153045210403151953),(1256,9445881507353287975065),(1257,544975691784421401),(1260,36573585135079029607907335),(1264,959379434061930644),(1266,4362567712),(1270,32989040255012),(1271,55529364185141),(1274,55529364168754),(1275,53330676514833),(1276,7416419867934143488133),(1278,83566440783896),(1279,45633759518740),(1283,34088551882790),(1286,1040449724912705671),(1288,100063947628598),(1289,436899746289025049),(1291,869295895434592406),(1292,562985691106377760),(1294,17614096554156082120668584334258864148),(1295,77378373727307818400473245),(1296,436900846807228433),(1297,77077212197062438848536726),(1298,109959552278600),(1301,436897547266080776),(1302,53331213467673),(1304,436897547266080836),(1305,140203706269759),(1306,563009333827764284),(1307,117662039375958),(1310,1148538315798208669),(1311,55529699713062),(1312,109960827248721),(1314,1015915),(1316,963870386418819095),(1317,14362312790),(1319,8043748802220925706402),(1320,391848905400434719),(1321,9297843639466133823521),(1322,30240126844950),(1323,396364599655473159),(1326,68009752068149049088393352),(1327,68723839246368),(1328,563003284097769497),(1330,3246865665346995552261),(1331,55528894283784),(1332,66498779238544706425299091),(1333,62870636653085369849487502),(1334,123615912074402261016772633),(1335,563000534983155732),(1336,6789226065828122886289),(1337,16980115520),(1338,454903698095915033),(1339,716158662482231443),(1340,515045321926098099812703469702),(1342,62870046267194771252543621),(1343,463924093839401039),(1348,1148518520964980788),(1350,68727664451629),(1353,114912388489348),(1355,7084252354570109820981),(1357,1148519072331456665),(1358,122060220588185),(1360,2039860),(1362,12886081585),(1364,954873080286224471),(1365,113260906135695),(1366,40135395950617),(1367,64382863906313925882445969),(1368,4058747615362071183382),(1370,633902376256405123706014400657),(1372,68009641239055924328562821),(1377,127008694264015),(1378,35738087759892),(1379,118210789040275),(1380,628933993369122287220413112417),(1381,1148541614467588279),(1383,869298643609600157),(1384,140202833617055),(1387,122060220342404),(1389,423386198426673174),(1396,130857386434599),(1397,9445881510652964102334),(1398,828750302635278469),(1399,68726255165460),(1401,2048766033420227578026672261546020),(1404,3221397509),(1411,16980295766),(1412,2416058376),(1413,7416419867933874888756),(1414,77077322904561123455115417),(1416,436897547266064401),(1417,633883637574033531911652163604),(1420,2474706541639984282934696663859250),(1421,495452589698654246),(1426,140202833797270),(1427,117108257235078),(1428,140200686117036),(1436,138548129792049),(1437,14228258865),(1438,109960827043889),(1439,9664495665),(1441,7121271975399778410649),(1445,1135012671898640437),(1446,119989355981002403848830980),(1447,122407650373614628820762655),(1452,68726255222837),(1455,68725651243067),(1456,1144037465621373086),(1458,563009333827960868),(1459,436897547266064392),(1460,35737685041172),(1464,869296994543485073),(1467,62569327638966539927036037),(1468,59380406067205),(1469,15053020599039849799746),(1470,9334737104521325355032),(1471,7382630445),(1472,396334361341009925),(1480,8523301086194899755143),(1481,47832917008403),(1482,34088551653395),(1483,968380035106267295),(1484,3247018808627530489881),(1487,127008492937417),(1490,140202162643145),(1492,2804229396311583113222),(1493,47832447205383),(1494,614076294640225621443714646069),(1495,62871559003799854209179781),(1497,539803519761609985081052635269),(1498,121510330744989),(1500,876624),(1501,7932964725840985636894),(1502,33538124857380),(1503,963839046646939701),(1504,29140413784069),(1506,2064451),(1507,16912310332),(1509,9408852901320436670624),(1510,5111781306086673683860640257933472),(1511,562979092895604761),(1518,1004420927289032734),(1519,56631627276341),(1522,1135029716073283614),(1526,55531578957860),(1527,18135916674773720695455750),(1529,968374535534575763),(1530,9408974489713611079710),(1535,562985691508899871),(1545,544758000149532182776164556934),(1546,34088551882759),(1547,119989097659022580941733892),(1549,1819512527936503857),(1552,56628540211208),(1553,37782953690066077199343648),(1555,1004420927825969182),(1556,13503503106795475697710),(1557,68726255386672),(1559,9408668240540165521570),(1578,68726255165469),(1584,68725651431484),(1588,77077323035185856701276317),(1598,68725852823612),(1599,59380137852945),(1604,828750302635262087),(1605,968375087236694163),(1607,3579064714900986667039),(1618,68726255263797),(1621,3579064696205866115094),(1622,3579064702802667421716),(1625,1015875),(1633,9445746396066267529375),(1634,9445881514501254660255),(1635,562980193548083225),(1636,14430101654),(1642,1013431972687224913),(1643,33539064520726),(1644,14899929223),(1648,1040453574142976135),(1650,140202833797255),(1651,292763116192899092),(1652,67624126308374),(1653,1116998273120780341),(1654,544975689233932308),(1657,8302025738900263403679),(1658,35737684910097),(1660,720660062951104521),(1661,1153061706366836926),(1664,7382630465),(1665,7121267459154894831764),(1667,3579082729849721454623),(1672,7416419880578728534151),(1673,16980426854),(1674,108308673822773),(1675,9408663730892821413952),(1679,9445746397716004724881),(1680,990909026278645893),(1681,217710416314417),(1685,119860996194508),(1693,9445881514498435940514),(1695,3468384250457521315865),(1697,3247018799279601066009),(1698,3579091737048036663313),(1700,563000534513369133),(1701,77077507502610097900871830),(1703,12027736547755672788998),(1708,436897544044445713),(1712,463924093772177433),(1713,1040449724912705683),(1714,66498779292603295183642772),(1717,544988887534608416),(1719,1182076984553959105691805419026237352963014660),(1720,1148557009174143198),(1722,463918595274121235),(1724,391853303446839316),(1727,1144032513120985220),(1728,262472306053458110236139733022),(1735,117108458356764),(1740,711654512695975969),(1741,68723436593188),(1742,4612172457220829274182),(1743,963880279541031001),(1744,5369094183),(1746,1040455223679312073),(1747,409875950441062425),(1749,14610298723676822274079),(1750,423386749323370515),(1751,436900846807654432),(1756,60479649685552),(1759,3579064709402958495773),(1760,4612122919274195460125),(1766,396334361072549893),(1768,262472305979617089645590052891),(1771,119687567288493311217205314),(1775,990909029500002437),(1777,391847256133115929),(1779,68727664918605),(1780,97926681133956609142226948),(1781,436900847076180041),(1784,68726255288356),(1787,56629010030645),(1789,1153045214564819104),(1791,396333811316736017),(1792,15089828501747556081668),(1799,40135328849937),(1800,396364600863916039),(1801,9445746392767397470368),(1804,130857454854183),(1808,77379554490085665703985309),(1809,2150158270771006118245676999958572),(1811,76167972019532010070442038),(1812,1134975279375450120),(1820,40135395934233),(1821,623977396291208191541576237180),(1823,2398315446752919068680),(1824,68726389776437),(1828,117107921231941),(1834,959367336615452819),(1835,3579064709402958495752),(1836,396360752573218841),(1838,262463237744594294381683556356),(1839,4362584124),(1840,14905446628856175190060),(1845,9298172442926566744188),(1848,2028458859877560318707880698101764),(1849,563009333223759925),(1851,14905446628856040955950),(1852,1013427027636887685),(1856,77077507502606249610174617),(1857,1148544913472086175),(1863,725165861937610782),(1865,4464503896049669316628),(1866,1013398437112578076),(1872,35737819275296),(1878,41874759087165481264996435036919005238),(1883,2150175607069896720337864199553028),(1885,67798659881706363606227128148241416221),(1886,436884902009823263),(1888,7248404528),(1891,1148541614467260563),(1895,396364598112100359),(1896,999917328065290399),(1897,9297983259302731743356),(1900,2150093893354938003046468040245270),(1902,544988887399997457),(1904,3247018805876670799892),(1909,62569327548896197049720968),(1912,7084265880767993774144),(1913,48383411126289),(1914,436897547266080785),(1917,262463237818372264576107577350),(1921,553991138517237782),(1924,62569327476838052316414088),(1929,53330676457501),(1933,9408879931165477626015),(1934,68723033915437),(1935,40135395950599),(1936,3431418694817707868166),(1938,4464503909243540373512),(1939,60477233561645),(1944,62871558931741709610090631),(1953,77378373754333815083630737),(1954,16980033590),(1957,2081021),(1961,3800452665933491003423),(1962,56628540227606),(1963,56628540252182),(1965,463918594066391065),(1969,9408852908468268966041),(1977,8560226109437798195345),(1979,33551602487808252008824862),(1983,396345906414428165),(1984,55530907729973),(1987,17614339982689639249970322231486152776),(1990,1301576577401798660),(1997,15089733919008555704326),(2003,1040435979809448071),(2025,1010196854899879905402200621122),(2027,633893309312767021187264168093),(2028,116556621684789),(2029,4612240021110173220910),(2030,309517956628949234728290336797),(2033,16980377696),(2034,562985691106394148),(2038,562985691710398512),(2040,4464530950636675080262),(2046,563005484933021749),(2047,35738154688529),(2051,4612122915974922444832),(2056,68723839320117),(2057,1787970838340345860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2735402 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c1618a570e55 0x34473080710107 0xcec0198141059e 0xb3c06880330e2e) (w 0x1fc2038c1410676 0x1c4c72e8dad0be6 0x5c00c80711156 0x104479862d0046)) (q (w 0x20c00788fb1182 0xffc3b287d30c9e 0x50401384011bfe 0x18b403888ab0e26) (w 0x6401988fb1182 0x23cc0078023002e 0x35a041c3f30082 0x6403888ab0e26))) (q (q (w 0x23cc3168023002e 0x3c47d88c10082 0x15fc57488f881a3 0x1c1c2f98f530622) (w 0x20c34e86c30d52 0x5041f980d1106e 0x6403888ab0e26 0x23cc3168023002e)) (q (w 0x3c47d88c10082 0xa943db8c288107 0x13439182c70d3a 0x2e5438b83730a36) (w 0xcc0418b991a7e 0x50401188c111f6 0x5c02088f30032 0x348c07a86a48067)))) (q (q (q (w 0x20e1ff821f1d26 0x185c68f85bb0775 0x205c04188370a5a 0x9c1f9845f07c2) (w 0xcd419583250e26 0x22ac0198b3b04e2 0x8c00b801900e2 0x230402088f30c5a)) (q (w 0x922013c00f11f6 0x379c3a680fb169e 0xa940a987651e4a 0x146c1a780731b9a) (w 0xdbc38b8ce906e6 0xcd40138b991a7e 0x1c4019832b067a 0x23ec00b80190282))) (q (q (w 0x3c011862d1182 0x1b0a00bc04111e6 0x125433184551fb6 0x15b415585810cc2) (w 0x13456d4019800a 0x9e081872506ba 0x60008af91185 0x663ab8019004d)) (q (w 0x11c08189ff0b01 0x641618081000a 0x3ffc0f281e90002 0xff41e0822113ca) (w 0x268c39b87311b56 0x272c1318b0a800b 0x341bd89e5083a 0x23ec21880050706))))) (q (q (q (q (w 0xfcc44987f51182 0xd1c2868a78800b 0xbc41f88f63011a 0x1174688855308da) (w 0x1a145e5838708c2 0xdc19685e9161a 0x1445589c30e26 0x3c316885703c2)) (q (w 0x2aa42cb80230dda 0x5c3ef87f511e6 0x161f988930082 0x660bb8fd91511) (w 0x11241e2800d13c9 0x22ac3898d3a804f 0x1a7436186a9004e 0x20da013c85705be))) (q (q (w 0x224c01380050032 0x10400b87df0fea 0x10f2002c00f0046 0x312006d011001a) (w 0x14341a38a7d0032 0x11747b182f107e2 0x154c1bb812d08c2 0x2c343428bcb070e)) (q (w 0xdc19684150bd2 0x215c45589c30e26 0x3200cc6ed0c5a 0x224c00c833b000a) (w 0x23cc554800f0046 0x10400b87df0fea 0x68c046896c800b 0x7e467580f3175a)))) (q (q (q (w 0x1fd2006c43106ce 0x147424d4019818e 0x159c2a840279a9e 0xa440348ec10d92) (w 0xb0c010872b021a 0x1e6400c821b057e 0x23ec2cf8e610e9e 0xfe41fa862d1182)) (q (w 0x1b2466a86fa8033 0x3400c869d078a 0xfec41b861704ae 0x165c00780230dca) (w 0x1f7c3fa88f31552 0x360028041002e 0x19e400080f904e9 0x3d8c2e98817079a))) (q (q (w 0x23e44388aeb0aa6 0x53420083ff1eae 0xfcc55488c111f6 0x141a48f1d0e26) (w 0xdc011800f11e6 0x1f7c3fa800d1156 0x20da000c041002e 0x22ac38980010172)) (q (w 0x1fd400783f3001a 0x602080170fbe 0x160430085b5169d 0x21f43b2878b004e) (w 0x1b5414f82a50546 0x5344668a510d9e 0x29dc305400d876a 0x23ec72e801d12da)))))) (q (q (q (q (q (w 0x26dc1da821d1182 0x20dc3fa84311396 0xdcc67c82c28033 0x272c4db800d0032) (w 0x404421e8439043a 0x230447d84311002 0x199a006cb930fea 0x20dc30b841b1bf6)) (q (w 0xdc6fb896711f2 0x3445589c30e26 0x3c011862d0002 0x1fd44798aa90b2e) (w 0x1402080170fbe 0x14c42868d2a8003 0x37c7b1864d0b66 0x23c2af871314ba))) (q (q (w 0xcec59d88ab1386 0x2aa43fa8001064a 0x3c31680170fbe 0xdc2000c04111e6) (w 0x228a002c35101c6 0x105445c400d97ea 0xd2478e400f9146 0x861dc8b5e8033)) (q (w 0xdf2011c15f03dd 0xf042a340278512 0x237480384428067 0xde114831d0752) (w 0x10603f80af0cfd 0x8a403f8a65006d 0x161466c80bc808f 0x4bc1f9896480d3)))) (q (q (q (w 0x20636f800080e3 0x1c638280710b11 0x10cc73085f70e55 0x1c1c3548db9066e) (w 0xd2434b8ea107e6 0x20e1208d6b0be6 0x2e645184251089 0xf1c6e085c70709)) (q (w 0x31e0df881a817b 0x3463f6811d1131 0x34406bca3312c9 0x14ac592812f0782) (w 0x2e2068c0010b0a 0x4bc068880312d2 0x16142958d71164a 0x200c1f3870881a3))) (q (q (w 0x14ac6b880d1153a 0x35c44640d18b0a 0x339406887ef0986 0x178c2958b25025e) (w 0x1c3443d40d18b0a 0x164433740df9146 0x1e1440640e391a6 0x1b7c45140e5912e)) (q (w 0x19740718a1281d3 0x12fc36481850306 0x163c3be84870f2a 0x2742a4812f027a) (w 0x209c0d8880281c7 0x24c44bd892881eb 0x16742d087f281f7 0x2f611d80bc8207))))) (q (q (q (q (w 0x27412085290105 0x163c09780d68107 0x5206bc6b30952 0x5ac51e81dd0156) (w 0xb7441383e5176a 0x234c1cc80f301fa 0x1b1c180848d0a5a 0x1c2474186a916fe)) (q (w 0x1b7c422841b0862 0x26a2055c86b0002 0x13ca086c79d1a92 0x1ad43f341118b42) (w 0x1bb41e0871d0bfa 0x15cc1b3889d0dca 0x1fe42ce87ef1196 0x47603684bc8233))) (q (q (w 0x22e208fc2e103d9 0x26ec52740b98172 0x2e9425381b31356 0x229c4a3412d90d6) (w 0x228c45c8845104e 0xf0402e89448273 0x4f6407880d100e 0x190c44d8947107d)) (q (w 0x17421d83f30df2 0x14d202ec5c7079a 0x40407c8d490776 0x22d4459834911a6) (w 0xf342e3805d111a 0x20ea02ec8cb027a 0x17444b88af018e 0x3943f6405d8272)))) (q (q (q (w 0x3961e6875e818f 0xbfc1fb83fd023d 0x20bc2ce83c1045e 0x232c44e8891111a) (w 0x4bc70c8a54823f 0x3d448e41398b12 0x25a404080b881eb 0x24c2040c589025e)) (q (w 0x20436f80df1eae 0x16142578589025e 0x1c2040c00119b2 0x15cc372811f0e3a) (w 0x1c604086ed12d2 0x22443e6859d1de9 0xfcc59489650056 0x4bc243807100d2))) (q (q (w 0x33642c4815b08da 0x1374105858500b6 0x16140bf8573095e 0x145c490402b99b2) (w 0x3ec36084631422 0xe459487090d52 0x134429b85030aca 0x11fc046868100ba)) (q (w 0x2e9436f812d1bbe 0x4bc0ad846d0056 0x16142c48cd9090e 0xae00086e512d2) (w 0xe67ab81f70a2d 0x23bc45c871d0105 0x232c37288031146 0xe448a405d8206))))))) (q (q (q (q (q (q (w 0x7dc5164039912e 0x228c49888ef1eae 0x401c86df1006 0x3743f740398056) (w 0x1c6530888c80d3 0x1dac47380831165 0x232c081806900e2 0x1dac48a4081812a)) (q (w 0x1b9438e8081112e 0x20601c86ed0056 0x37644d8e411131 0x142b0848d1185) (w 0xa946fb84930a92 0x1ff43f98149000e 0x1600c86a10206 0x20d440a805b0e4d))) (q (q (w 0x4bc07183f30b1e 0x1e3c28f571bee 0x15240f983751241 0x14035800711ce) (w 0x15cc08186a101ba 0x20427984311196 0x19a2002c02b0072 0x4b407a80c7092e)) (q (w 0x1b7c2c48585025e 0x16000802b000a 0x15245188e490de9 0x23bc45188450b3a) (w 0xae2318898800f 0x16746dc82bb1455 0x4e4354846311ca 0x25a4003802b14aa)))) (q (q (q (w 0x4bc2c284870dbe 0x2b5c08d86830b12 0x40028b9f0dca 0x1e00086df09d2) (w 0x1c35086df00b9 0xe60028001173e 0x163c09780ab12c9 0x15243048a2d090e)) (q (w 0xe436f88ef1006 0x1c07480d70d42 0x12d40028001173e 0x3a0c56740398002) (w 0x48404d825b00b7 0x5ac11f846d0f9a 0x20bc20381f319c2 0x31c035854900e2))) (q (q (w 0xe4c46588910fda 0x40c35080390dca 0x40028b9f000e 0xdd4458405d90d6) (w 0x1c62a4808303e6 0x1a40388a611151 0x1bb446586e50e3a 0x40c02e86a10072)) (q (w 0x1a60028b9f000e 0x2214360812b0209 0x15a434a8265075e 0x1a0c3fd87e516b2) (w 0x184437a83b70b76 0x641a486a10dca 0x1f142a48561013a 0x6d2038c1031056))))) (q (q (q (q (w 0x16e4358ce100b6 0x3e43b2806f0e55 0x25fc0dd83bb1fba 0x16a037c3cd0b8e) (w 0x1c43f387e5176a 0x1bc06b882b0f8a 0x6404e85490ac2 0x45cf81030d42)) (q (w 0x1df444f835280e3 0x14b4151871f0dd6 0x62c4b28a5501ee 0x121c1ba858f025e) (w 0x1fc5168e5903e6 0x2742b0807100d6 0x40c00c86a10a92 0x2392038c431173e))) (q (q (w 0x2065208b3d1856 0x205441a8bb500b6 0x1c43f9878500d6 0x1a8401c88cb00d2) (w 0x1c081805d01ae 0x13cc0028001173e 0x8a45dd858e800b 0x28b40f984870482)) (q (w 0x16b44da40078a92 0x1b7c20f88ef1006 0x40028a9d0206 0x4bc09680f48073) (w 0x2a7436f85890b0a 0x33b202dc001000a 0x13ca02ec07f1c7e 0x1fca01cc05b0072)))) (q (q (q (w 0x1c41a405b8232 0x1c7435a805b00d6 0x15cc1b3889d0dca 0x40c46580390dda) (w 0x1fea003c005153a 0x2a74235405b9c82 0x390441e40698002 0x28b42438ed1107e)) (q (w 0x2054127831a80e3 0x1d52038c071106a 0x20f41448a75009a 0x4bc03a818b01ee) (w 0x28b4243858f1da2 0x20e32f836700fe 0x11442f280a903b9 0x28f4511831f08da))) (q (q (w 0x262c1278e550e22 0x205435a817319c2 0x1ac0388083106a 0x1c20a80690f0a) (w 0xe42b98367113a 0x1454e81031196 0x1ac40340078002 0x11ac08887851022)) (q (w 0x1c4c28585025a 0xd9c44e8001153a 0x13cc01c8573000a 0x1e3be8de8800b) (w 0x3dc09b80491ce1 0x1fc6768f7f031a 0x1437180008073 0x1c636f88ee800b)))))) (q (q (q (q (q (w 0x10fc21e83fd10f9 0x237426d878d1836 0x20e803831d17fe 0x200c4b480cd0171) (w 0x3a44b283f3098a 0x40028b25025e 0x3a545528a188153 0x34840d1821d04da)) (q (w 0x34456180150b9e 0x3b1c23682090236 0x40028ce5005a 0xa1c15c80068157) (w 0x1e0ae82f70b3e 0x3e41ff801d1cb9 0x2ac418846d0cf2 0x1c3f789691d8e))) (q (q (w 0x33943728ceb012a 0x644658585090e 0x2a4015896514aa 0x140008b25025e) (w 0x2ae3898704800f 0xac4b283f3000e 0x14592812f0152 0x32940e640078002)) (q (w 0xb43f68899019a 0x2a40038001000a 0x5741fd883c8173 0x140168969039a) (w 0x5743fd40c78002 0x2ac00080c70fde 0x2a405c896507e6 0x14592812f000e)))) (q (q (q (w 0x1c4c4438826800f 0x14dc2b8864d0bba 0x4a410e80f301fa 0x11c436f818d0316) (w 0x1c4e985a300fe 0x16142438b25025e 0x43718001000a 0x1b7c23188ee800f)) (q (w 0x4016800711ca 0x1e00086e3000a 0x87c29b8635104d 0x37fc0c681290fc2) (w 0x200c2e885a300fe 0x1b9c3f740a98c5a 0x1b8c03480068157 0x3f440740698002))) (q (q (w 0x1c4c2ee86e3005e 0x87429b864d0c8e 0x1fc0c6818b0252 0x15cc05480690b46) (w 0x16142438b25025e 0x238c54e83670dbe 0xbe0028001000e 0x1b7c4778b5911c9)) (q (w 0xbc47783c1005a 0x4002802d0dbe 0xbc56588a90dc6 0x4002802d000e) (w 0x1e08b87bc800b 0x16e2017c7bb06f5 0x63c0c680f7026e 0x17cc6b540698452))))) (q (q (q (q (w 0x1b7c45c40a9800a 0x1b7c5f240b9845e 0x1400080a90172 0x31e23188b08173) (w 0x1b745ee40cd845e 0x405c8d6b019a 0x1b8c00286230be6 0x345449440b98002)) (q (w 0x45c0038571075e 0x88c3f08827176a 0x17cc36f8be51a8a 0x33630f8619002a) (w 0x334068c6df1005 0x167400280010152 0xd2414a8b66819b 0xebc015847113da))) (q (q (w 0x2ed408b8d650ae2 0x12cc002861f020e 0x874066859d0172 0x2072015c0010152) (w 0x171c6f540b988c6 0x401580b881af 0x17cc2ce80cd01ae 0x3cc557402b800a)) (q (w 0xa245ac8363075e 0x351431b87c50ff6 0xac3f387e50a92 0x334054821d01ae) (w 0x5431185f30002 0x1674002861f0c32 0x35ac36f85ac8057 0x162054c17f0002)))) (q (q (q (w 0x16f441e8b590de2 0x11c2a48a2d0c6e 0x232c350802b0152 0x5427886230be6) (w 0x12cc002861f0c32 0x13cc00086e30b3a 0x23ba015c0050c1e 0x205202cc6df1382)) (q (w 0x5942c584a510f2 0x3cc085811b08da 0x28d2054c02b0002 0x11c423d88e5144a) (w 0x186400a80010ae2 0x33601580050c3e 0x1b7c45c88a713c9 0x187c30c801500b2))) (q (q (w 0x166000802b000a 0xac4548ca511c9 0x2a9421f40d780b2 0x2a406685ef1ee6) (w 0x1bb430786e50d02 0x35c4e0847b00b2 0x1430f8619002a 0x248c23640dd8002)) (q (w 0x11ec1098d630a42 0x16406e888a81bf 0x186400a80d701be 0x37600080050c3e) (w 0x374071c3c1152d 0x186400a80d71382 0x16400080050c3e 0x34452f87ee80b3)))))))) (q (q (q (q (q (q (q (w 0xba02cc00100b2 0x3c0b383870896 0x37c49889191146 0x23bc49489370862) (w 0x5402c86df0056 0x4002861f0c32 0x423188e4801f 0x18ec3ec402f8056)) (q (w 0x2a406685ef1ee6 0x17cc5ac881d0b8e 0x1a044e0847b0c1e 0x187c30c801501be) (w 0x1663728001000a 0x270402c83cd0171 0x186400a86df005e 0x3c00080050c3e))) (q (q (w 0x16623580d0801f 0x23ba007c001001e 0x436f802b005e 0x66c04f81ce805f) (w 0x132c252858314f2 0x27046cc808f0ab6 0x188c000802f08f6 0x1430f8619002a)) (q (w 0xb542c5402f843a 0x156c09689bb01d6 0x88c23d87c50fca 0xbc3f387f3045a) (w 0x543118001001e 0xac002861f0c32 0x1c2007c0010dc6 0x23a445e8c2700d6)))) (q (q (q (w 0x183c00781110056 0x1e6a017c0050002 0x63c0978065131a 0x14dc2b880f30312) (w 0x1b9431c863d0b76 0x3c30781110be6 0x186400a802f08f6 0xbe00080050c3e)) (q (w 0x2784609855b051d 0x1f2423d85e5025a 0x8fc1148c27100e 0x186400a8623046a) (w 0xf2035c86b0c3e 0xac007806b005e 0x183c27980050002 0x3ddc8084005800a))) (q (q (w 0x14481400f9a02 0x1a412687908057 0x45c40e402f8d6e 0x157400a403d8ff6) (w 0xf2c1d540698aae 0x1c619886c680d7 0x1b6c47c803b1201 0xd4a01dc6d902e2)) (q (w 0xec4cf40298052 0x29a406781d6813f 0x21ac127810f0356 0xa407f835e8153) (w 0x118c49340cd86a6 0xec04f893f11fe 0x4600889608077 0x27e1dc83cb0ec1))))) (q (q (q (q (w 0x32c05d8bb512c5 0x287a05dc86b081a 0x21ac56740cb90d6 0x3464358ab4819f) (w 0x49206bc86b16e1 0x21ac0ec40dd90d6 0x3a643589aa81bf 0xaca07ac86b081d)) (q (w 0x21ac7eb40fb90d6 0x41643586768207 0x2e52083c86b185d 0x22e2085c1331db2) (w 0x344c498410f94e6 0xd34014811c8223 0x1e443bf8971179e 0x1fc0c540298b92))) (q (q (w 0xa1c5e7411981fa 0x172426d81191c02 0x3e9c0da41198b82 0x47635487028237) (w 0x47e1c78b910b0d 0xf4a090c5530cad 0xa7c11841258dc2 0x1f419e82c50586)) (q (w 0x1e5da8006825b 0x812096cdad0259 0x1c0eb80ad05e2 0x28c12581170bca) (w 0x4ce3898688800f 0x4e62ec855d1ec5 0x284535804f0189 0x77c0568b4b05e2)))) (q (q (q (w 0x3044e68060809f 0x57c1c384131a06 0xd6c1e4835e80c3 0x38043928eba8143) (w 0x16542e2813f026a 0x3060348562815b 0x30a062c5550029 0x22143958b691cee)) (q (w 0x51c6dc80770d5a 0x232c19d814f1842 0x30e2ca814480ef 0x3d5209ec3490bc1) (w 0x1bea03bc34900ee 0x388a0a2cb6506b2 0x13ca0a9c36f0ef6 0x1346f441658b3a))) (q (q (w 0x9ec036837102d7 0x1a843b0877f0e4a 0x3c9a036c8cb0966 0x108c067417185c6) (w 0x5cc01580bb08be 0x33e209821d0076 0x3f42d3851b0b99 0x33b46b58a131cae)) (q (w 0xec516807f1196 0x5de7a5894282e7 0x32c19284c71255 0xdc38c8829108e) (w 0x2740bb86ed198e 0x232c37288a50726 0x12cc0b286a100fe 0x46a01bc8bb0076)))))) (q (q (q (q (q (w 0x1f8c48183e90bce 0x8fc4148407108e 0x250c0b982350452 0xd9c499803b02ca) (w 0x17c406787e28197 0x152476885f30c7a 0xec0b28a2d090e 0x33c1068910819f)) (q (w 0x11c38c8829108e 0xd9c06586ed0f0a 0x1b9449988bb006e 0x12cc0b286a11196) (w 0xcec02e40378076 0xde01d80370482 0xde01b823902ed 0x32e01d80fd0745))) (q (q (w 0x1e04395816b0581 0x8437c876506b2 0xdc48f40cf9196 0x4542324037900a) (w 0x3e6c1b8877b091a 0x15840a08de31e4a 0x228c39e80af0692 0x2d9c2a488cb121e)) (q (w 0x5cc114824100fe 0x3c6c5da40af8076 0x17cc2fa8577089e 0x12cc35088cb002e) (w 0x45601d807f1456 0x16ec2b88fa7063d 0x2bc21381151bd6 0x363c36f890f0b5a)))) (q (q (q (w 0x1400b81730222 0x12cc35080cb006e 0x59403f8b6708e2 0x235450940af8076) (w 0x42c03640cb99da 0x1a8446580470712 0x82036c3490966 0x1b2085c59111aa)) (q (w 0x15242f58561013a 0x1b4106889480db 0x45625986a11196 0x4541b3820d120d) (w 0x118c06582410216 0x5c5b38471015e 0x1fc4658037000a 0xec25981650d42))) (q (q (w 0x9e407b8eb6815f 0x3dfc67690071d9e 0x28da08ac03b1196 0xec00b811b800a) (w 0x55403a416b9ac2 0x18146f540038006 0xc1a984d50b86 0x1d9c39f87a50f06)) (q (w 0x42c120806d0eba 0x217c24584710196 0x17ac231849316ce 0x11c03f8549145a) (w 0xec25986a11196 0x150431980408007 0xc24781150252 0x2bc35088cb02d6))))) (q (q (q (q (w 0x12cc01b8165002e 0x3e3412440038076 0xbec39e8bc101ee 0x1061a48cc71af2) (w 0x11e244853b0251 0x5a036c119024d 0xdc7f1891d09c6 0xe01d81650006)) (q (w 0xa609385c10051 0x1d4264856b0939 0xa644f640758076 0x51c2ea857d017e) (w 0x1584037810902fa 0x232c1a480d9013a 0x1be01d85490bd6 0xdc0b28059002d))) (q (q (w 0xd82001c03b0006 0x20da01bc6e107da 0x183200dc8170036 0x22b202cc0030dbe) (w 0x8cc00d40af8d1e 0xcec02e823d044e 0xc02c86df0076 0x118c495401b9286)) (q (w 0xd5c276401b8036 0x37a402685cb0582 0x1dfc3c787250f2e 0x168c46587610eca) (w 0x33c07b807f0076 0x168c03f889f151a 0x22da026c0f70076 0x4dc3b0895f088e)))) (q (q (q (w 0x6e00d890280b3 0x243a065c60d1201 0x46c01d40af815e 0x1456884e08213) (w 0x168c00b81090dda 0x42e001801b0076 0x2ab41a1829d1a2d 0x1c4c17e832b020a)) (q (w 0x22b43ea841500b2 0x20640978a490f5a 0x1d040c58227044a 0x164403f8ced00d6) (w 0x20e4462890b0b46 0x21a02cc03b000a 0x14ec72c40878032 0x1e2c1ab80cd08f2))) (q (q (w 0x1247cd87550f06 0x3dc01c818d0096 0x168c07f807f010e 0x4404940398076) (w 0x1f5403480a30023 0x13c455c8039044a 0x1054196866715d6 0x3cc259871304d2)) (q (w 0x1fc04388950bba 0x20e402c80ff0976 0x5c48481090216 0x168c48588c50006) (w 0xe601d801b000a 0xe445683c10665 0x42c41c805901fe 0x168c00b80030212))))))) (q (q (q (q (q (q (w 0x6c00288c51216 0x2efc08440398076 0x6c00285a3002e 0x1c9201cc03b0072) (w 0x2ab2025c7570b56 0x1d8469182491c1e 0x168c02388cb00da 0x3fb202cc74b0076)) (q (w 0x348c02c8aad060a 0xebc7c040598ec2 0x12440da857d1bd2 0x1dfc025803f027e) (w 0x3dc07f803b0b46 0x1d64710406d80fe 0x21e6b785370a86 0x12743c88c170979))) (q (q (w 0x912066c89f0127 0x24c37585430d36 0x168c023807f019a 0x169c23340938076) (w 0x25c1dc8b651352 0x212c3aa40498092 0x62c09a89290512 0x1b7c03f8d790562)) (q (w 0x32cc2d1801b002e 0x331204bc03b0072 0x352a066c7130836 0x19fc422800d0be6) (w 0x8742a1812f0276 0x11c67681290316 0x197c247807f1eb6 0x6c00b86df012e)))) (q (q (q (w 0xe46598a450b46 0xec47bb40978076 0x3d0c0814105877a 0xd9c6f1839307e6) (w 0x40e133803b0dca 0x6c00b86df1251 0xfba084c03b0b46 0x1c4c04381030ad6)) (q (w 0xa24263833b1172 0x20b43f082670212 0x12cc088807f008e 0x32cc52286df0006) (w 0x3f46c780f701fe 0x6c00b8039012e 0x1d2084c03b0b46 0xcec02e84c70302))) (q (q (w 0x19fc2f98c691172 0x11c09485370a86 0x424247807f121a 0x25c07e8d8f0bba) (w 0x1b7c0018a451966 0xe42d1801b002e 0x15343ee405d8076 0x7142e540759772)) (q (w 0x135c26c8771178e 0x4ec025879f00b2 0x35e4158818b026a 0x232c2c88ced00d6) (w 0x12e03f803b0b46 0x12cc40f882d0f8d 0x131c49040598076 0x24a035c07f0fb6))))) (q (q (q (q (w 0x1f24043cda7010e 0x9a40358ad1105a 0x12cc465807500b2 0x3f407f804700fe) (w 0x1b7c02e804b01ee 0xe401d85a3002e 0xc00d87130c5a 0x17c043883e80b3)) (q (w 0x40c44d832d00d2 0x232c496881f0bba 0x3fc2d1804700fe 0x1b7c02580f701fa) (w 0x9c4389862d0076 0x16ec02f8a4880d7 0x31f403486f90af6 0x24c2d286e90ad6))) (q (q (w 0x3441d78bc716b2 0x232c2b986e50726 0x3dc07f803b0b46 0x9c4389862d0096) (w 0x2084197880680eb 0x28c55c8010810f 0x17c32585f3010e 0x199c57584f10bb2)) (q (w 0x1d4196841500d2 0x1c4c02c827100d6 0x3cc02384b31196 0x17402580fd01fe) (w 0x168c00d80170dbe 0xc31680390076 0x1b5c70087928023 0x1ba42b58c7d0af6)))) (q (q (q (w 0x131c1ac83570126 0xec2d188cb1c72 0x16607b80ff00fe 0x232c0a080410319) (w 0x10603f803b0b46 0x1b41d287750805 0x20c41dc834b1ba2 0x1ba46d3804d019e)) (q (w 0x1fc465809309aa 0xcd407b80ff008e 0x10407e880f0656 0x12c02c833b067a) (w 0xec2d180950dbe 0xa2434a80488083 0x203c2ee804116b2 0xcec19a832b154a))) (q (q (w 0x3dc008809500b2 0x11c02580ff01fa 0xc31688cb00fe 0x168c00d80170dbe) (w 0x4602e803b0072 0x318435585df0f39 0x13245588f0318fa 0xec247866512ba)) (q (w 0x177c1dc810c802f 0x1b542b586ab0d5a 0x13245588f03002e 0xec2d1848f0cca) (w 0x844058b1a802f 0x3fc454686bb0d7e 0x4ec6c086e91b3a 0xa42a180170cfe)))))) (q (q (q (q (q (w 0x24340238e410252 0x123c6ba86651196 0x18b401c805d0022 0x4601d85a30006) (w 0x5e3fb80051009 0x201200dc0110076 0x1f9c008800315a2 0x15ac6c040298022)) (q (w 0x12dc0a8857d0afe 0x150c18282c31e3e 0x232c00780ed0a76 0xcec57c90110892) (w 0x200c01480aa8073 0xa6008801b16fa 0x13c457c8b4f0295 0x9c43338b1300ae))) (q (q (w 0x1d843b283f307d6 0x7c418389670fde 0xe4c00c814d00ce 0x232c00186e50fda) (w 0x20ac3e285730ffe 0x12cc01481e1100a 0x6c5be88030ffa 0x27a020c0110076)) (q (w 0x115c3fd8b590612 0x1a42ec864b0be6 0x1c4c138832d0cce 0x1f1400187f50ffe) (w 0x1ff401488051056 0x200c02083e706ce 0xe008801b16fa 0x11e0f484571b55)))) (q (q (q (w 0x1fbc17384492022 0xa402083670006 0x1ffc00d8b7d1006 0x440d240038022) (w 0xe008800300b6 0x440018597002d 0x448140038076 0x229200bc03b0023)) (q (w 0xa644a801b800a 0x1064a18005121d 0x126343868b122d 0x12e41c8005108d) (w 0x13645d80051159 0x24ea02cc005123d 0x228a02dc90b000a 0x5b450b405d9e8a))) (q (q (w 0x19e057890480bf 0x247a035c54f00e1 0x10403380050396 0x24ac002890680db) (w 0x1d651e812080e3 0x3d2a03fc00511e1 0x312043c03b000a 0x21c02040938ab6)) (q (w 0x25e01d8573010f 0x25c088851f160d 0x8d45c085be8147 0x2ae01d859b1956) (w 0x3c240498bb501bd 0x11b404d808b09ca 0x2e4412c8e55063e 0x211409d82368117))))) (q (q (q (q (w 0x235c0558d8f0116 0x35643f08901126e 0x2ae01d890f0b36 0x492057c9ef1251) (w 0x2bc66b859b01de 0x29543bd8cab053e 0xd245d581411782 0x166c49b88d70006)) (q (w 0x28c01d8097121e 0x8d47bf80ac818b 0x2b601d859b1956 0x1f842fd808b1089) (w 0x363c2cd8d590156 0x235c49b890f015a 0x1212055c03b1202 0x3b7463f8a6d0bf2))) (q (q (w 0x1f845298b391442 0x28c487859b11ae 0xba067c03b012e 0x16b46d385fb1b5e) (w 0x3dc067808b108a 0x2b46c780ab01fe 0x235c001811106aa 0x243c2cd8901126e)) (q (w 0x17401d80970146 0xbe05188b9018a 0x25d41348d43104d 0x2204045c7130d12) (w 0x4441aa88b9005e 0x243c2cd89010006 0x28c4a1803b012e 0x3dc1de8e5c805f)))) (q (q (q (w 0x32b40578a5507ea 0x24dc46b81411bc6 0xec2cd82411efe 0xebc08f88448157) (w 0xcec06789e50262 0x24dc0218d8f1286 0x174120859b11ae 0x243c480802f0156)) (q (w 0x44400183550146 0x3c2055c03b012e 0x3cc3f0830b082e 0x211409d8ee11bfe) (w 0x363c055888100ea 0x166c4a1802f0086 0x235c49b890f1202 0x25c08883550146))) (q (q (w 0x52017c03b0006 0x2ec7758211035e 0x3540b78085016a 0x25e1278413036a) (w 0x28e01d86df0021 0x2ae7f186df0195 0x15cc036c06d0099 0x21142d68480816b)) (q (w 0x218c30a40c5926e 0x17ec06240cb8c92 0x22c45c40c583c2 0x247401d859b0002) (w 0x24dc46b80ac8117 0xf645d98ed2815b 0xe645da85e501ae 0x230c1d783d3012e))))))))) (q (q (q (q (q (q (q (q (w 0x22e412c893711ae 0xec0008827147a 0x1c946eb8578812f 0x5c436a80730cc6) (w 0xd7c16282bf0a8a 0x197401b846f06c2 0x24dc46b80970506 0x1f841588f5b1146)) (q (w 0xec056859b1ab2 0xa8435683e2806f 0x32201bc8ef006e 0x1e411f833d0a9e) (w 0x11b404280b680e7 0x24c06b8079975e 0x2cc1cc80730fc2 0xe8439587350eca))) (q (q (w 0x3dc07f893711ae 0x211407e8827049e 0x216153892880e7 0x1e4431f84fd0d91) (w 0x61c0c1877b16f6 0x1cc1418335058a 0xec2cd893714fe 0x3fc07b87251f36)) (q (w 0x1ac058407391ae 0xa84356832b061e 0x1dcc2018a7f00e6 0x395404283a10e6a) (w 0xdc07e8827147a 0x235c00188ef1172 0x3442288a30002 0x3d6c4a1859b018a)))) (q (q (q (w 0x28c01d8041005e 0x24dc73b89e4806f 0xf3c1ac82be80d7 0x1cac03582a1064e) (w 0x3b3c7bf862f01ee 0xdc2188241072e 0x235c37280c5001a 0x3d6c451859b1286)) (q (w 0x28c01d8041005e 0x15c41918928801b 0x17744228ee101e6 0x2474045841100ea) (w 0x250c2cd8001001a 0xbc05188ef0082 0x2382000c03b0006 0x1440c400d80fe))) (q (q (w 0x170c7e9402f9052 0x1c4c12e80ca806f 0x33cc275801480d7 0x4ca039c5dd0616) (w 0x944039407f84d2 0x1c2039c83d103a 0xf044d8408598aa 0x25e27c90128117)) (q (w 0x37c404f814501fe 0xa24184869515de 0x1b3c54640a396b2 0x28c03840ad9e3a) (w 0x4001803b00b6 0x3ff427e802680b7 0x16ec4c040b18626 0x207402181271162))))) (q (q (q (q (w 0x2f14495883d00ea 0x442cd84630dda 0x10e000803b00b6 0x24ac458807f1039) (w 0x166c231808b1a86 0x24ea03ac03b0022 0x10c420809500d6 0x16c008800100ea)) (q (w 0x28c47240438076 0xc021806b91d2 0xf0405840438002 0x3ff45f6802680eb) (w 0x2984489407f8512 0xc00080430146 0x1e604980788117 0x395403c83d701ad))) (q (q (w 0x24aa058ca3d0836 0x1e1440e40b38146 0x3cc40bd80ba816f 0x2c4031809300f2) (w 0x20f400587d9147a 0x15cc061821d047e 0x2dc05988b10f0a 0xc051808b1226)) (q (w 0x402d8043002e 0x804489400b9196 0x400180a30016 0x12401d805b0086) (w 0x6001800100d6 0x27c4288b79012d 0x1a546f883090ec6 0x6943ff800316b2)))) (q (q (q (w 0x44fe87fb0002 0x45c45388d28003 0x203a001c00101e6 0x407981170cf2) (w 0x10e1298bac8017 0x5fc1ad83df06b9 0xd240a7805b8002 0x5fc4ec846880c7)) (q (w 0xd741ad80250002 0x9601d85930692 0x98413585fb05d1 0xec2c980011326) (w 0x1e60de811280d7 0x377c26585230f41 0x22e2518b9f08fe 0x10a049c2f30095))) (q (q (w 0x3cc02587e302c2 0xf6c4698ebd13ee 0x4014804d002e 0xec00285730dca) (w 0x16602c803a8087 0x2fcc07440438086 0x18ac3d085b71bbe 0x3ac1394097953a)) (q (w 0x14466483671caa 0x167404140a38c36 0x33240208097001a 0x59c465858b0dbe) (w 0x8bc1b3889d0002 0x1448f85730096 0xec00289030076 0x20e08b8902801b)))))) (q (q (q (q (q (w 0x25e01d80050002 0xff477d40b1801a 0x232c593803f0876 0x15cc1b3889d0002) (w 0xbc48183bf01e6 0x12c117800d0162 0xec002891f0ae6 0x66c0518016801b)) (q (w 0x40b3817f0496 0xec2b9804d001a 0x214020400d8086 0x240c01d85730dbe) (w 0x15cc002800d005e 0x14041400d8076 0xc0477d40178076 0x2c9c01f843b087e))) (q (q (w 0xd9c44e80011196 0x240c1df80f30ae6 0x3404b802f0476 0x142b9804d123e) (w 0xa2006c0430076 0x11b400e893b0126 0x674644815b02c2 0x15cc46586e519d6)) (q (w 0x34131803b000a 0x13c048403f8002 0x332401a8d211526 0x177429f86df00a2) (w 0x4131819b005a 0x59c01d80051206 0x238c000800d007e 0xea006c00d007e)))) (q (q (q (w 0x5c006402b8056 0x2554038400d8002 0xec2b980051206 0xec2b9802f077e) (w 0x3401d8573010e 0x3601d80051176 0x5e000808d0a29 0x27b2016c08d00a9)) (q (w 0x50c1528283177a 0x5fc49d804b0052 0xec00285730002 0xd601d80051266) (w 0xb4236808b1205 0x401a8d63141a 0xa2016c03b000a 0x24ec02589330292))) (q (q (w 0x142b9817f1286 0x401685110076 0x11c40d64035801a 0x154c036852100e2) (w 0xb431680351b4a 0x34218803b0ae6 0x5c149402d8002 0xe1c1b380090896)) (q (w 0xac0008167001a 0x2f7c4944017805a 0x2f7c038402d9262 0x142b989330052) (w 0x5844c640298076 0xd60148001002e 0xd41c3888900c1 0x5c0b08255093e))))) (q (q (q (q (w 0xea00bc00d0002 0x4c0cd401b8036 0x84c5938cc90b12 0x15cc36f80408027) (w 0x2b2400040358076 0x5c006803b000a 0x16c429c89a8807f 0x39c37786f30d3e)) (q (w 0x15a415681e903c6 0x397403881ed13de 0x295400e840107fe 0x4c0978d7f12ca) (w 0x23c4025859d007e 0x5c2b988cb1276 0x6431680010052 0x4e01d8005006a))) (q (q (w 0x2ed423680a90121 0xb34038401d81d6 0x33240cd801d005e 0x4c0b082550c36) (w 0x5c0068573006a 0xa41098b270076 0x10c405a40138002 0x4e009803b001a)) (q (w 0x15cc00ec46300e1 0x6c01580130076 0x1904690819e8027 0x33245b087a1164e) (w 0x59c1c38a9d0012 0x14000862d1206 0x4c00b800d0076 0x29406d400580b2)))) (q (q (q (w 0x12a41a18aab002a 0x2b1c18c805f1916 0xbd4048846d00d2 0x9bc1c88aed0342) (w 0x341c38017000a 0x2e5c000801302ce 0x340008013070e 0x2636f8844800b)) (q (w 0xb40888bdf0e85 0x144668a36801b 0x27e471d40138692 0x2bc00188a70496) (w 0x1c2200bc0010dbe 0x259404d83f303a6 0x6e000812f02ae 0x664014c0651c51))) (q (q (w 0xcfc35487e10036 0x23bc4a180771b72 0x5c522817f121e 0x45c125810f0676) (w 0x401d80051b1e 0x4c0048f130dbe 0x1b9402e8ceb021e 0xa6c6c740178076)) (q (w 0x2242ee87eb0fc2 0x6740d181571a42 0x2427982570006 0xcec36f80010026) (w 0x1b94675810f002e 0x1db2009c03b00ba 0x8c44f689990142 0x7c42fd84011b5a))))))) (q (q (q (q (q (q (w 0x5fc46589670b26 0xd2401d8a450002 0xd2400286111496 0x2ce433e40178862) (w 0x541c786b30942 0x24a44e0800d0512 0x28aa006ca3d0002 0x1e4c15c839f0aea)) (q (w 0x221439689990ad2 0x37dc50389651726 0x5fc465848d024a 0xd245d58a450002) (w 0x164c2a48561013a 0x3447780af0076 0x1448784311b1e 0x3600b80091286))) (q (q (w 0x243c006891b1251 0x1402e8013148a 0x17cc096400d8dbe 0x199c09c8dfb0fc2) (w 0x7c409e83f30222 0x1c4c02e8a4512ce 0x9bc09988ef0b2e 0x30200bc03b0002)) (q (w 0x274466185d919f6 0x5c00489810836 0x9bc0bb87130266 0x3427980670156) (w 0x1400080130862 0x22b41e089c4801b 0x13ec2994013800a 0x15f473984f705ae)))) (q (q (q (w 0xdc0a982b70572 0x17e47ab8a550672 0xf7c14387670f12 0xfe41fa8e61004a) (w 0xf040fc8fe5017a 0x40bf88cb0066 0x164c1a48bab0032 0x232c06c40178076)) (q (w 0x6e2c9800102fe 0xec00680950026 0x27e47788bac8057 0xec3728ceb0002) (w 0xb403788a8805b 0x164c000817f1d1e 0x5c01588310016 0xec00680950026))) (q (q (w 0x203c48d88b08017 0x25400980170016 0x1d444c400b801a 0x2212009c005112a) (w 0x1b541a684750c52 0xa244fa888f06c2 0x226400bc00102fe 0x22341e080bd0026)) (q (w 0x18b40058895129a 0xec00680051196 0x4e0ae89068017 0x2072015c005115a) (w 0x68c23680310a7e 0x38407c89c71912 0xfe41fa89ed0462 0xf040fc800302ba))))) (q (q (q (q (w 0x13cc3768033119a 0xac06383490002 0x34372809519d6 0x2262001c00b0076) (w 0x34001888d02ba 0x2fc55788248007 0x2e1a48001075e 0xd244b28c1500b5)) (q (w 0x7600e803a8057 0x2a00dc01b0075 0x20544788b3d0836 0x7c57c8b0905f2) (w 0x51c143856f01e6 0x27c05f8865025e 0x20f400c83491196 0xec2c9817f00de))) (q (q (w 0x7400d80011326 0x170c58c400b8862 0x15b42fc86eb0042 0x947ab877b0a5a) (w 0x2c031802b17de 0x64000817f1196 0xec1a48bab0b26 0x2e218801d0036)) (q (w 0xb0c2a7821b02d1 0xcac2b0829f0a0a 0xd245d5800102fe 0x232c1e6828a803f) (w 0x3c82012c03b0b26 0x37c43b185591726 0x9400582890ad2 0x5fc00d806f003e)))) (q (q (q (w 0x2eac2c984310002 0x12400e803b0692 0x5fc01e80728017 0x36b403d8b4c8037) (w 0x10040f88761029a 0xec2cb801912ce 0xae2928014803f 0x9bc495813311c9)) (q (w 0x1804029402d8002 0x12cc1f58057003e 0x7c42008f57005a 0x232c0f08967029a) (w 0x118c00e826f0032 0x14001800b09e6 0xaa00cc00d0002 0x3344e88cc30bb2))) (q (q (w 0x24ac389883d1302 0x83a00ec00104de 0x40bf88cb0e4a 0x118c00c801c803f) (w 0x34001800b09e6 0x2ee438989ce8033 0x9bc00c893b0ee2 0x34000800b09e6)) (q (w 0x3423188990006 0x29c2001c03b0022 0x292a005c38704d6 0x2ddc253400d800a) (w 0x19ac681401988fe 0x7608b8261070e 0xae00281f50019 0x44c19285bb0405)))))) (q (q (q (q (q (w 0x1ee40cc82ed00f2 0x37438c85e9082a 0x45c00686ed0dca 0xec6cf8261070e) (w 0xc00e88e10a92 0xb6000800509e6 0x1f5419e8c2b120d 0x744708549005a)) (q (w 0x34001802b115a 0x400284f31032 0x3200ec00511e6 0x18b416488ad0026) (w 0x140008003003a 0x241a009c00511e6 0x4c1e6800516b2 0x64713400d801a))) (q (q (w 0xd9c047819b02b2 0x1c82009c25f022e 0x7844fb842f020a 0xc1b3884d0fc2) (w 0x1427984310e2a 0x1c383401d8076 0x97c213802307b2 0x1ebc4a1800102be)) (q (w 0x323c35480091caa 0x4c47785491b72 0x13cc38e8593003a 0x1b7c00186e50002) (w 0xcec218803b001a 0x3d42108b08800f 0x44948e790512 0x766c786df0006)))) (q (q (q (w 0x23bc011c5971de5 0x11c400686df003a 0xec6c780010a7e 0x2abc0958482803b) (w 0x4c4948855075e 0x14fc2ee801d0fc2 0x363c08b800704c6 0x1e36f80030002)) (q (w 0x164c25980750fb1 0xec00683c113ee 0x1f4400b87d88027 0x164c1e089f70026) (w 0xec00684f3000e 0x58c00c87a68027 0x2394047819b02b2 0x45c006800300ea))) (q (q (w 0x1d200ec00104be 0xae1e0800d002e 0x74495811d1b71 0x404438e83f3103a) (w 0x164c009802b0676 0x1b7c21886e509e6 0x4e003803b001a 0x3ffc00d802311c9)) (q (w 0x14fc238815d0782 0x1c01d800d0002 0x3d4069401b8026 0x760008e79011e) (w 0xd9c46581e7008d 0x279480880ad0006 0x3401d85970782 0x22fc05384fe8047))))) (q (q (q (q (w 0x2394011883d02be 0x45c00d87d9003a 0x1b7c21887150006 0x1c000801302ba) (w 0x1e2188007110e 0x984681842d1d59 0xd9c45c88ef070e 0x308c2844013822e)) (q (w 0x22c43e7807f045a 0x342fd803b0b26 0x9841c381228037 0x57c72a860a803b) (w 0x3a3c08b88a91062 0xd14194875a8057 0x11cc0bc84c714ce 0x22c4588854b00fa))) (q (q (w 0x164c00183670f9e 0xb601d800d0092 0x23c0cd801910a5 0x6612f81171152) (w 0xaa017c29d020d 0x1b7c00981170036 0x20200dc0010006 0x1b7c009801b003a)) (q (w 0x404a00dc0010006 0x21445bc809f0b86 0x2d641848df10ec6 0x744728a250512) (w 0x4009801b0032 0x4e02486df0006 0x24a200cc02d1171 0x6e59c87e110fe)))) (q (q (q (w 0x1f434d81ff0585 0x1f6459f8c7f1dea 0x1242c9800306ce 0x1f0a00ec03b001a) (w 0x745ac8c2b075e 0x641c3806b0036 0xec00680030dca 0x6600084f30a92)) (q (w 0xc941a1802f0e5d 0x5c38c83af179a 0x22e4494838701ba 0x13cc2c980030dca) (w 0x412f803b001a 0x1b442fc84b8802f 0x39046cd86590bb6 0x164c14486950612))) (q (q (w 0x762a4803b001a 0x5c00e800b1161 0xc08b80130032 0x427980070dbe) (w 0x106468888128017 0x264a009c387085a 0x1bcc009821d1a0e 0x205440e807f055a)) (q (w 0x427985930006 0x203c01d8d8f001a 0x207200bc0070016 0x2c6c78017003a) (w 0x31c45c400b89e6 0x2c001800101f6 0x363a003c6df000e 0x2bca003c0070172)))))))) (q (q (q (q (w 0x27d426986d30696 0x24a41938289004e 0xefc11d80bd11b2 0x1c36f88cb0b52) (w 0x2e01d800d0b26 0x4c12a826b1099 0x1b7c00188b911de 0x14279800b0076)) (q (w 0x2640e440058002 0x1ccc31985fb0352 0x10541018f870e8a 0x1ba419581a709b6) (w 0x3e434d892b0d96 0x8433d8c610202 0x944588bc71372 0x171c4bf81bb01ca))) (q (q (w 0x2c0028701079a 0x1c36f80031196 0xec00684f30b26 0x27d41a98e10800b) (w 0x40407c834b0e5a 0x1e4450e89a90efe 0xf0c0ba832709b6 0x8ec38a88d91b7e)) (q (w 0x232c21885a9077e 0x13cc2c980070dbe 0x2e002803b001a 0x36841958f1f003d) (w 0x152401289b90d36 0x6ec00bc10101f2 0x1c5407185c712fe 0x1c0e086df1172)))) (w 0xec00684f30b26 0x5c00b000a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,1490997),(2,123159597088821),(3,14294622236),(4,117108592574494),(5,123159598071861),(6,704565),(7,2535563667925702033872319519490078),(8,1736825),(9,7859218305040524771481),(10,14631420108),(11,1393944955634380041205308757979686287601541141),(13,1134986279256662069),(16,68725651234869),(17,4612163440124426100767),(20,1134982430965801008),(28,11419163611826253341837187603817829263023347531797),(29,983093),(86,8389042221),(118,32038858770779428822024222),(200,571992680866155529791440134209),(221,563009333559205917),(272,292763116058697757),(319,55530505019440),(514,8301967182756440096913),(524,7859141738347757772936),(534,7859182270744404107411),(633,1835104),(756,1148524020133732499),(810,9408852904618971553945),(881,1744948),(914,1787965337157812228),(948,418863904819781661),(951,454899300049330196),(968,14610298737421724516418),(983,9297848144166682435708),(1095,55529901097013),(1125,67),(1194,959335446885138485),(1215,563003283292266516),(1266,4362567712),(1311,55529699713062),(1335,563000534983155732),(1357,1148519072331456665),(1360,2039860),(1378,35738087759892),(1427,117108257235078),(1441,7121271975399778410649),(1492,2804229396311583113222),(1507,16912310332),(1633,9445746396066267529375),(1651,292763116192899092),(1658,35737684910097),(1717,544988887534608416),(1801,9445746392767397470368),(1839,4362584124),(1845,9298172442926566744188),(1856,77077507502606249610174617),(1935,40135395950599),(2003,1040435979809448071),(2056,68723839320117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2735402 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x6600286df0035 0x35ac1118a9b0011 0xc1c384f3000e 0x1400589430002) (w 0x2c9a00ec03b0dbe 0x2d0c7408199055e 0x17cc2fd800902be 0x250c2f487af003a)) (q (w 0x3436f801904d6 0xc005838709e6 0x2f1c00b400b8002 0xf342e3897f0376) (w 0x13cc2c980050016 0x1c01d800d0dbe 0x11407c8ba8800b 0x1dbc447827f058a))) (q (q (w 0xa241df833b147e 0x22e413780128017 0x449488ef0016 0x1400386df0006) (w 0x3a040c888e48017 0x87441e892b0c2e 0xc19d89e50442 0xf34000800512aa)) (q (w 0x24aa009c0070016 0x4c00bc8b10caa 0xc00583cd12aa 0x2e0008005000e) (w 0x330c7358e130029 0x2c9c014819a8027 0x1c6c30b8e811f4e 0x240af84050026)))) (q (q (q (w 0x1f84110821d07e6 0xefc19d89e51cbe 0xc372843119ea 0x14003803b0dbe) (w 0x1ebc00d40098002 0xe1c1378419085a 0x1b7c00180091172 0x260058001000a)) (q (w 0x5fc53780210071 0x18b400183670002 0x2f1c0118597000a 0xec00686df079a) (w 0x3600380090016 0xc143c88f1f0e49 0x3c076834d0a76 0x70c1438ac519ce))) (q (q (w 0x342e085c90ed2 0x8c808833b13ca 0x2c00183671196 0x241e68bc7015a) (w 0x255400b86df000e 0x1c0028009079a 0xec00880030002 0x2a82001c6e30003)) (w 0x4447f40018002 0x30002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h42 h52 h56 h59 h63 h64 h108 h114 h122 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2735402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3935,(R u1 Z3 1),(R u1 Z3 1)⟩,Z763,Z1570,Z2400⟩,⟨⟨Z163,Z4043,Z163,Z163⟩,Z883,Z1756,(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,⟨⟨Z476,(R Z4122 u42 42),Z476,Z476⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R (R Z3258 u123 123) u125 125)⟩,⟨Z566,Z1421,(R (R Z2196 u59 59) u171 171),Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,Z780,Z1595,Z2426⟩,⟨⟨Z287,Z4062,Z287,Z287⟩,(R u20 Z943 20),Z1797,Z2771⟩,⟨⟨Z503,(R Z4141 u114 114),Z503,Z503⟩,(R u85 Z1171 85),(R u101 Z1985 101),Z3318⟩,⟨(R Z616 u108 108),(R u21 Z1458 21),Z2242,Z3746⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3975,(R u1 Z89 1),(R u1 Z89 1)⟩,Z796,Z1634,Z2475⟩,⟨⟨(R Z348 u69 69),(R Z4081 u42 42),(R Z348 u69 69),(R Z348 u69 69)⟩,(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R (R Z1844 u52 52) u164 164),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z522,(R Z4166 u63 63),Z522,Z522⟩,Z1216,Z2022,Z3427⟩,⟨Z671,Z1513,Z2339,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,Z815,Z1657,Z2610⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z545,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2058 u120 120),Z3521⟩,⟨Z724,Z1538,Z2370,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,Z767,(R Z1579 u63 63),Z2411⟩,⟨⟨Z178,Z4048,Z178,Z178⟩,(R u20 Z898 20),Z1770,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z488,Z4126,Z488,Z488⟩,(R u21 Z1142 21),(R u101 Z1938 101),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z588 u28 28) u140 140),Z1427,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3960 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z784,Z1599,Z2430⟩,⟨⟨Z291,Z4067,Z291,Z291⟩,Z956,Z1808,Z2806⟩,⟨⟨Z507,(R Z4146 u114 114),Z507,Z507⟩,(R u20 Z1188 20),(R u101 Z1995 101),Z3323⟩,⟨(R Z644 u5 5),(R u85 Z1481 85),(R u37 Z2281 37),Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,Z801,Z1639,(R Z2484 u108 108)⟩,⟨⟨(R Z378 u136 136),Z4086,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1050 21),(R Z1865 u108 108),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨Z529,(R u57 Z1239 57),(R u56 Z2028 56),Z3470⟩,⟨(R Z695 u142 142),Z1517,Z2349,Z3897⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4013,(R u20 Z147 20),(R u20 Z147 20)⟩,Z819,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z429 u137 137),Z4108,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1083 21),(R u101 Z1896 101),(R u57 Z3111 57)⟩,⟨Z550,Z1353,(R Z2063 u120 120),Z3560⟩,⟨Z734,Z1542,Z2375,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,Z771,Z1584,Z2415⟩,⟨⟨(R Z190 u84 84),Z4053,(R Z190 u84 84),(R Z190 u84 84)⟩,Z908,Z1774,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z495,(R Z4132 u63 63),Z495,Z495⟩,(R u85 Z1156 85),Z1957,Z3297⟩,⟨Z593,(R Z1442 u84 84),Z2228,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3966,(R u65 Z65 65),(R u65 Z65 65)⟩,Z788,Z1606,Z2439⟩,⟨⟨(R Z322 u5 5),(R Z4071 u114 114),(R Z322 u5 5),(R Z322 u5 5)⟩,(R Z983 u84 84),Z1817,(R Z2832 u63 63)⟩,⟨⟨Z513,Z4152,Z513,Z513⟩,(R u56 Z1192 56),(R u101 Z1999 101),Z3351⟩,⟨Z650,Z1501,(R Z2299 u173 173),Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,Z807,Z1645,(R u57 Z2490 57)⟩,⟨⟨Z395,Z4092,Z395,Z395⟩,(R u85 Z1064 85),(R Z1870 u108 108),(R u57 Z2926 57)⟩,⟨Z533,(R u57 Z1251 57),Z2033,Z3491⟩,⟨Z706,Z1521,Z2358,Z3906⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4035,(R u20 Z153 20),(R u20 Z153 20)⟩,Z823,Z1712,Z2630⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4113 u63 63),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1104 85),Z1905,Z3168⟩,⟨Z556,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2165 u105 105) u108 108),Z3604⟩,⟨(R Z749 u143 143),Z1551,Z2381,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,Z775,Z1588,Z2420⟩,⟨⟨(R Z270 u5 5),(R Z4057 u114 114),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z932 u84 84) u114 114),Z1785,(R u56 Z2766 56)⟩,⟨⟨Z499,Z4136,Z499,Z499⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R Z3311 u120 120)⟩,⟨Z612,Z1447,Z2232,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3971,(R u65 Z70 65),(R u65 Z70 65)⟩,Z792,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z334,Z4077,Z334,Z334⟩,(R u20 Z992 20),Z1831,(R Z2855 u120 120)⟩,⟨⟨Z518,Z4159,Z518,Z518⟩,(R u20 Z1199 20),Z2016,Z3415⟩,⟨(R Z665 u69 69),Z1507,(R (R Z2325 u105 105) u125 125),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,Z811,Z1653,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z402,Z4100,Z402,Z402⟩,(R u85 Z1069 85),(R u37 Z1885 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z541,Z1305,Z2048,Z3505⟩,⟨Z720,Z1530,Z2366,(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4039 u42 42),(R u20 Z158 20),(R u20 Z158 20)⟩,(R u21 (R u1 Z847 1) 21),(R Z1737 u42 42),(R Z2643 u113 113)⟩,⟨⟨Z465,(R Z4117 u42 42),Z465,Z465⟩,(R u85 Z1112 85),(R u37 Z1910 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z560,(R (R Z1389 u89 89) u123 123),(R (R Z2191 u59 59) u171 171),Z3612⟩,⟨Z756,Z1558,Z2387,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3938,(R u1 Z5 1),(R u1 Z5 1)⟩,Z764,(R Z1576 u63 63),(R Z2406 u63 63)⟩,⟨⟨Z172,Z4044,Z172,Z172⟩,(R u20 Z894 20),(R Z1761 u114 114),(R (R (R Z2699 u84 84) u114 114) u120 120)⟩,⟨⟨(R Z481 u42 42),(R (R Z4123 u42 42) u63 63),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1133 21),(R u101 Z1933 101),(R (R Z3259 u123 123) u125 125)⟩,⟨Z567,Z1423,Z2214,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,Z781,Z1596,Z2427⟩,⟨⟨Z288,Z4063,Z288,Z288⟩,(R u20 Z944 20),Z1799,Z2778⟩,⟨⟨Z504,(R Z4142 u114 114),Z504,Z504⟩,Z1180,(R u101 Z1986 101),Z3319⟩,⟨(R Z617 u108 108),(R u21 Z1462 21),Z2243,Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3976,(R u1 Z90 1),(R u1 Z90 1)⟩,Z797,Z1635,Z2476⟩,⟨⟨(R Z349 u69 69),(R Z4082 u42 42),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),Z1847,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z524,(R Z4167 u63 63),Z524,Z524⟩,Z1222,(R u56 Z2023 56),Z3447⟩,⟨Z684,Z1514,Z2343,Z3868⟩⟩,⟨⟨⟨Z139,Z4007,Z139,Z139⟩,Z816,Z1658,Z2613⟩,⟨⟨(R u1 Z408 1),Z4105,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1078 21),(R u101 Z1892 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z546,Z1325,(R Z2060 u120 120),Z3522⟩,⟨Z727,Z1539,Z2371,(R Z3917 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,Z768,Z1580,Z2412⟩,⟨⟨Z180,(R Z4049 u63 63),Z180,Z180⟩,(R u20 Z899 20),Z1771,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z489,Z4127,Z489,Z489⟩,(R u21 Z1143 21),(R u101 Z1939 101),Z3293⟩,⟨(R (R Z589 u28 28) u140 140),Z1430,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3962,(R u65 Z62 65),(R u65 Z62 65)⟩,Z785,Z1600,Z2432⟩,⟨⟨Z293,(R Z4068 u42 42),Z293,Z293⟩,Z962,Z1811,(R u56 Z2812 56)⟩,⟨⟨Z509,(R (R Z4147 u63 63) u114 114),Z509,Z509⟩,(R u56 (R u20 Z1189 20) 56),(R u101 Z1996 101),Z3325⟩,⟨Z645,(R u85 Z1487 85),(R u37 Z2284 37),Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3986,(R u1 Z103 1),(R u1 Z103 1)⟩,Z804,Z1640,Z2485⟩,⟨⟨Z382,(R Z4087 u114 114),Z382,Z382⟩,(R u21 (R Z1059 u5 5) 21),(R Z1866 u108 108),(R u57 Z2923 57)⟩,⟨Z530,(R u57 Z1242 57),Z2029,Z3471⟩,⟨Z700,Z1518,(R Z2351 u42 42),Z3901⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4014,(R u20 Z149 20),(R u20 Z149 20)⟩,Z820,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z434 65),Z4109,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1085 21),(R u101 Z1898 101),(R u57 Z3112 57)⟩,⟨Z551,Z1358,(R u57 Z2076 57),Z3598⟩,⟨Z743,Z1543,Z2376,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,Z772,Z1585,Z2416⟩,⟨⟨(R Z191 u84 84),(R Z4054 u42 42),(R Z191 u84 84),(R Z191 u84 84)⟩,Z926,Z1775,Z2753⟩,⟨⟨Z496,(R Z4133 u114 114),Z496,Z496⟩,(R u85 Z1157 85),Z1958,Z3300⟩,⟨Z594,(R Z1444 u84 84),Z2229,Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3968,(R u65 Z67 65),(R u65 Z67 65)⟩,Z789,Z1608,Z2444⟩,⟨⟨(R Z326 u5 5),Z4072,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z984 u84 84),Z1818,Z2849⟩,⟨⟨Z515,(R Z4153 u63 63),Z515,Z515⟩,(R u20 Z1193 20),(R u101 Z2000 101),Z3380⟩,⟨Z651,Z1503,(R u101 Z2304 101),Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3994,(R u65 Z117 65),(R u65 Z117 65)⟩,Z808,Z1646,Z2511⟩,⟨⟨Z397,Z4094,Z397,Z397⟩,(R u85 Z1065 85),(R u37 Z1873 37),(R u57 Z2927 57)⟩,⟨Z534,Z1256,Z2042,Z3496⟩,⟨Z714,Z1524,Z2359,(R Z3907 u42 42)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4036,(R u20 Z155 20),(R u20 Z155 20)⟩,Z824,Z1724,Z2639⟩,⟨⟨Z459,(R Z4114 u42 42),Z459,Z459⟩,(R u85 Z1106 85),(R u37 Z1906 37),Z3178⟩,⟨Z557,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2170,Z3608⟩,⟨Z751,Z1553,Z2382,Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z776,Z1589,Z2421⟩,⟨⟨Z284,Z4058,Z284,Z284⟩,(R (R Z933 u84 84) u114 114),Z1788,(R u56 Z2767 56)⟩,⟨⟨Z500,Z4138,Z500,Z500⟩,(R u85 Z1167 85),(R u37 Z1969 37),(R Z3312 u120 120)⟩,⟨(R Z613 u108 108),(R u21 Z1449 21),Z2233,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3972,(R u65 Z71 65),(R u65 Z71 65)⟩,Z793,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z335,(R Z4078 u63 63),Z335,Z335⟩,(R u20 Z995 20),(R (R Z1839 u52 52) u164 164),(R u56 Z2862 56)⟩,⟨⟨Z519,(R Z4160 u63 63),Z519,Z519⟩,(R u56 (R u20 Z1200 20) 56),(R u56 Z2017 56),Z3417⟩,⟨(R Z668 u69 69),Z1510,Z2329,Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,(R u65 Z127 65),(R u65 Z127 65)⟩,Z812,Z1654,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z403,(R Z4101 u63 63),Z403,Z403⟩,(R u85 Z1073 85),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z542,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2050,Z3506⟩,⟨Z721,Z1532,Z2367,Z3911⟩⟩,⟨⟨⟨Z159,Z4040,Z159,Z159⟩,(R u21 (R u1 Z849 1) 21),Z1749,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z470,(R Z4118 u42 42),Z470,Z470⟩,Z1128,(R u37 Z1911 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z562,(R (R Z1390 u89 89) u123 123),(R (R Z2193 u59 59) u171 171),Z3613⟩,⟨Z757,Z1559,Z2389,(R Z3932 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3939 u63 63),(R u1 Z9 1),(R u1 Z9 1)⟩,Z765,(R Z1577 u63 63),(R Z2408 u63 63)⟩,⟨⟨Z174,Z4045,Z174,Z174⟩,(R u20 Z896 20),(R Z1763 u114 114),Z2700⟩,⟨⟨(R Z484 u42 42),Z4124,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1140 21),(R u101 Z1935 101),(R (R Z3260 u123 123) u125 125)⟩,⟨Z570,Z1424,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3958,(R u1 Z43 1),(R u1 Z43 1)⟩,Z782,Z1597,Z2428⟩,⟨⟨Z289,(R Z4064 u63 63),Z289,Z289⟩,(R u20 Z945 20),Z1800,Z2799⟩,⟨⟨Z505,(R Z4143 u114 114),Z505,Z505⟩,Z1182,(R u101 Z1987 101),Z3321⟩,⟨Z618,(R Z1470 u157 157),Z2276,Z3752⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3979,(R u1 Z91 1),(R u1 Z91 1)⟩,Z798,Z1636,(R Z2482 u108 108)⟩,⟨⟨(R Z352 u69 69),Z4083,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),Z1848,(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨Z525,(R (R Z1230 u84 84) u120 120),(R u56 Z2025 56),Z3449⟩,⟨Z687,Z1515,Z2344,Z3895⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,Z817,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z411 1),(R Z4106 u114 114),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1080 21),(R u101 Z1894 101),Z3052⟩,⟨Z547,(R Z1335 u89 89),(R Z2061 u120 120),Z3524⟩,⟨Z730,Z1540,Z2373,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3945,(R u65 Z22 65),(R u65 Z22 65)⟩,Z769,Z1582,Z2413⟩,⟨⟨Z182,Z4050,Z182,Z182⟩,Z901,Z1772,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z491,Z4128,Z491,Z491⟩,(R u21 Z1144 21),(R u101 Z1940 101),Z3294⟩,⟨(R (R Z590 u28 28) u140 140),Z1432,(R (R Z2221 u108 108) u123 123),Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3964,(R u65 Z63 65),(R u65 Z63 65)⟩,Z786,Z1603,Z2435⟩,⟨⟨(R Z298 u69 69),Z4069,(R Z298 u69 69),(R Z298 u69 69)⟩,Z980,Z1813,(R u56 Z2813 56)⟩,⟨⟨Z510,Z4148,Z510,Z510⟩,Z1190,(R u101 Z1997 101),Z3327⟩,⟨Z647,(R (R Z1496 u89 89) u125 125),(R u37 Z2285 37),Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,Z805,Z1641,(R Z2486 u108 108)⟩,⟨⟨Z386,(R Z4088 u114 114),Z386,Z386⟩,(R u85 Z1060 85),(R Z1868 u108 108),(R u57 Z2924 57)⟩,⟨Z531,(R u57 Z1245 57),(R u56 Z2030 56),Z3473⟩,⟨Z702,Z1519,(R Z2354 u42 42),Z3902⟩⟩,⟨⟨⟨Z150,(R Z4016 u63 63),Z150,Z150⟩,Z821,(R u101 (R u65 Z1692 65) 101),Z2626⟩,⟨⟨(R u65 Z437 65),Z4111,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1086 21),(R u101 Z1901 101),Z3158⟩,⟨Z554,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2080 57),Z3602⟩,⟨(R Z745 u143 143),Z1546,Z2378,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3949,(R u65 Z27 65),(R u65 Z27 65)⟩,Z773,Z1586,Z2417⟩,⟨⟨(R Z192 u84 84),Z4055,(R Z192 u84 84),(R Z192 u84 84)⟩,(R Z930 u84 84),Z1782,(R u56 Z2764 56)⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,(R u85 Z1158 85),(R u37 Z1959 37),Z3306⟩,⟨Z596,(R Z1445 u84 84),Z2230,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3969,(R u65 Z68 65),(R u65 Z68 65)⟩,Z790,Z1609,Z2450⟩,⟨⟨Z331,Z4073,Z331,Z331⟩,(R Z985 u84 84),Z1819,Z2850⟩,⟨⟨Z516,Z4157,Z516,Z516⟩,(R u56 (R u20 Z1195 20) 56),Z2009,Z3384⟩,⟨Z654,Z1504,(R u101 Z2311 101),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3995 u42 42),(R u65 Z118 65),(R u65 Z118 65)⟩,Z809,Z1647,Z2560⟩,⟨⟨Z400,Z4098,Z400,Z400⟩,(R u85 Z1066 85),(R u37 Z1875 37),(R u57 Z2928 57)⟩,⟨Z538,Z1288,Z2044,Z3500⟩,⟨Z718,Z1527,Z2362,Z3908⟩⟩,⟨⟨⟨Z156,Z4037,Z156,Z156⟩,(R u21 (R u1 Z836 1) 21),Z1728,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z460,(R Z4115 u42 42),Z460,Z460⟩,(R u85 Z1107 85),(R u37 Z1907 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z558,Z1373,Z2185,Z3609⟩,⟨Z753,Z1554,Z2383,(R Z3929 u42 42)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3953 u114 114),Z35,Z35⟩,Z777,Z1591,Z2424⟩,⟨⟨Z285,Z4059,Z285,Z285⟩,Z936,Z1791,(R u56 Z2768 56)⟩,⟨⟨Z501,Z4139,Z501,Z501⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R Z3316 u120 120)⟩,⟨(R Z614 u108 108),(R u21 Z1452 21),Z2240,Z3742⟩⟩,⟨⟨⟨Z87,(R Z3973 u114 114),Z87,Z87⟩,Z794,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z344,Z4079,Z344,Z344⟩,(R u20 Z1001 20),(R (R Z1842 u52 52) u164 164),(R u56 Z2863 56)⟩,⟨⟨Z520,(R Z4161 u63 63),Z520,Z520⟩,(R u56 (R u20 Z1201 20) 56),(R u56 Z2019 56),Z3420⟩,⟨(R Z669 u69 69),Z1511,Z2332,Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4001 u114 114),(R u65 Z128 65),(R u65 Z128 65)⟩,Z813,Z1655,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z404,(R Z4102 u63 63),Z404,Z404⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z543,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2052,Z3517⟩,⟨Z722,Z1536,Z2368,Z3912⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4041,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 (R u65 Z862 65) 85),Z1751,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z471,(R Z4119 u42 42),Z471,Z471⟩,Z1129,(R u37 Z1913 37),(R Z3208 u125 125)⟩,⟨Z564,(R (R Z1391 u89 89) u123 123),(R (R Z2194 u59 59) u171 171),Z3632⟩,⟨Z761,Z1561,Z2391,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z766,(R Z1578 u63 63),Z2409⟩,⟨⟨Z176,Z4047,Z176,Z176⟩,(R u20 Z897 20),Z1765,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z486,(R Z4125 u114 114),Z486,Z486⟩,(R u21 Z1141 21),(R u101 Z1936 101),(R Z3261 u125 125)⟩,⟨Z576,Z1426,(R (R Z2218 u105 105) u108 108),Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,Z783,Z1598,Z2429⟩,⟨⟨Z290,Z4066,Z290,Z290⟩,(R u20 Z946 20),Z1801,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z506,(R Z4145 u114 114),Z506,Z506⟩,(R u20 Z1187 20),(R u101 Z1988 101),Z3322⟩,⟨(R Z643 u5 5),(R u85 Z1475 85),(R u37 Z2278 37),Z3755⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3980 u63 63),(R u1 Z92 1),(R u1 Z92 1)⟩,Z799,Z1637,(R Z2483 u108 108)⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,(R u21 Z1044 21),Z1854,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨Z528,(R (R Z1231 u84 84) u120 120),Z2026,Z3469⟩,⟨Z690,Z1516,Z2345,Z3896⟩⟩,⟨⟨⟨Z146,Z4012,Z146,Z146⟩,Z818,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z415 1),Z4107,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R (R Z3103 u108 108) u123 123)⟩,⟨Z548,Z1341,(R Z2062 u120 120),Z3525⟩,⟨Z731,Z1541,Z2374,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3946,(R u65 Z23 65),(R u65 Z23 65)⟩,Z770,Z1583,Z2414⟩,⟨⟨Z185,Z4052,Z185,Z185⟩,Z903,Z1773,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z492,Z4131,Z492,Z492⟩,(R Z1154 u151 151),(R u101 Z1941 101),Z3296⟩,⟨(R (R Z591 u28 28) u140 140),Z1439,(R (R Z2222 u105 105) u123 123),Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3965,(R u65 Z64 65),(R u65 Z64 65)⟩,Z787,Z1605,Z2437⟩,⟨⟨Z305,Z4070,Z305,Z305⟩,Z982,Z1814,(R u56 Z2816 56)⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,(R u56 Z1191 56),(R u101 Z1998 101),Z3328⟩,⟨Z648,Z1500,(R u37 Z2291 37),Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,(R u65 Z115 65),(R u65 Z115 65)⟩,Z806,Z1642,(R Z2487 u108 108)⟩,⟨⟨Z392,Z4090,Z392,Z392⟩,(R u85 Z1062 85),(R Z1869 u108 108),(R u57 Z2925 57)⟩,⟨Z532,(R u57 Z1248 57),(R u56 Z2031 56),Z3488⟩,⟨Z705,Z1520,Z2356,Z3903⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4034,(R u20 Z151 20),(R u20 Z151 20)⟩,Z822,(R u101 (R u65 Z1698 65) 101),Z2627⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),Z3167⟩,⟨Z555,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2161,Z3603⟩,⟨(R Z746 u143 143),Z1548,Z2379,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3950 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,Z774,Z1587,Z2418⟩,⟨⟨(R Z193 u84 84),Z4056,(R Z193 u84 84),(R Z193 u84 84)⟩,(R (R Z931 u84 84) u114 114),Z1783,(R u56 Z2765 56)⟩,⟨⟨Z498,Z4135,Z498,Z498⟩,(R u85 Z1159 85),(R u37 Z1960 37),Z3309⟩,⟨Z602,(R Z1446 u84 84),Z2231,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3970 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,Z791,Z1620,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z333,Z4074,Z333,Z333⟩,(R u20 Z990 20),Z1825,Z2852⟩,⟨⟨Z517,Z4158,Z517,Z517⟩,(R u56 Z1197 56),Z2011,Z3412⟩,⟨Z657,Z1506,(R u101 Z2317 101),Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3996 u42 42),(R u65 Z125 65),(R u65 Z125 65)⟩,Z810,Z1650,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z401,Z4099,Z401,Z401⟩,(R u85 Z1068 85),(R u37 Z1876 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z539,Z1296,Z2046,Z3501⟩,⟨Z719,Z1529,Z2365,Z3909⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4038,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 (R u1 Z842 1) 21),(R Z1734 u42 42),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z462,(R (R Z4116 u42 42) u114 114),Z462,Z462⟩,(R u85 Z1108 85),(R u37 Z1908 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z559,(R Z1388 u89 89),Z2188,Z3610⟩,⟨Z755,Z1556,Z2386,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,Z778,Z1592,Z2425⟩,⟨⟨Z286,Z4060,Z286,Z286⟩,(R u20 Z941 20),Z1796,Z2770⟩,⟨⟨Z502,(R Z4140 u63 63),Z502,Z502⟩,(R u85 Z1170 85),(R u37 Z1972 37),Z3317⟩,⟨(R Z615 u108 108),(R u21 Z1456 21),Z2241,Z3745⟩⟩,⟨⟨⟨Z88,Z3974,Z88,Z88⟩,Z795,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z346,Z4080,Z346,Z346⟩,(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R (R Z1843 u52 52) u164 164),(R u56 Z2875 56)⟩,⟨⟨Z521,Z4165,Z521,Z521⟩,(R u56 Z1202 56),Z2020,Z3424⟩,⟨(R Z670 u69 69),Z1512,Z2333,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4002 u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,Z814,Z1656,Z2594⟩,⟨⟨Z405,(R Z4103 u42 42),Z405,Z405⟩,Z1076,(R u101 Z1890 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z544,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2055,Z3519⟩,⟨Z723,Z1537,Z2369,Z3913⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4042 u114 114),(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 (R u65 Z868 65) 85),Z1753,Z2681⟩,⟨⟨Z473,(R Z4121 u42 42),Z473,Z473⟩,(R u21 Z1130 21),(R u37 Z1915 37),Z3257⟩,⟨Z565,(R (R Z1393 u89 89) u123 123),(R (R Z2195 u59 59) u171 171),Z3635⟩,⟨Z762,Z1565,Z2395,Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
