import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553498501216) (lf 57349) (lf 57349)) (lf 16174686353) (lf 1810525) (lf 8523849851)) (node (lf 13892722831) (lf 140750240579760) (lf 436900847076114464) (lf 3260675)) (node (lf 12550627475) (lf 5436448837) (lf 860201) (lf 3342703)) (node (lf 468396903785332744) (lf 5704933395) (lf 4169459615997977296944) (lf 14227767348))) (node (node (node (lf 1089541) (lf 16913358972) (lf 1089541) (lf 1089541)) (lf 30239992635415) (lf 8389369933) (lf 68727731888189)) (node (lf 1543675923) (lf 6778560517) (lf 15504023779) (lf 3326235)) (node (lf 14966546575) (lf 15906611405) (lf 62129722662989) (lf 125353990062096)) (node (lf 1532067) (lf 121510599237829) (lf 1007715) (lf 15435874358))) (node (node (lf 1105927) (lf 12819325083) (lf 69825498701915) (lf 9445872510601273245884)) (node (lf 1220629) (lf 56630687948871) (lf 56631493189671) (lf 3309867)) (node (lf 1859747) (lf 16040730831) (lf 139104127590573) (lf 14362632278)) (node (lf 12684992677) (lf 531472590289027094) (lf 2056403) (lf 876611))) (node (node (lf 2751537159) (lf 69823216672815) (lf 15101321423) (lf 9408965512754617893054)) (node (lf 1252047976952643590) (lf 647245) (lf 57731273498665) (lf 3293515)) (node (lf 56628003282983) (lf 6510223377) (lf 132507192058063) (lf 442408)) (node (lf 16040583343) (lf 6241869907) (lf 16443547861) (lf 131955623329876)))) (node (node (node (node (lf 548871) (lf 15772450916) (lf 548871) (lf 548871)) (lf 3557187603) (lf 68725718605909) (lf 8523833403)) (node (lf 13892968591) (lf 680003) (lf 123710025212113) (lf 3211529)) (node (lf 4093861909) (lf 7315497029) (lf 16108036324) (lf 3277179)) (node (lf 483373) (lf 14698586323) (lf 9445818464107210014928) (lf 15435874356))) (node (node (node (lf 2483134469) (lf 139654083887216) (lf 2483134469) (lf 2483134469)) (lf 531458844581576726) (lf 123709890928845) (lf 563017031415988284)) (node (lf 1812127763) (lf 125908377247941) (lf 59930162274341) (lf 3195173)) (node (lf 122058542629006) (lf 1695823) (lf 62129722466349) (lf 327715)) (node (lf 3288703013) (lf 9003002018649834406036) (lf 811059) (lf 16912449590))) (node (node (lf 2617434119) (lf 4094124085) (lf 69825364451415) (lf 69826975227999)) (node (lf 3556941829) (lf 118211393151111) (lf 4353900032388126785574) (lf 3277119)) (node (lf 29139809902597) (lf 13893165199) (lf 1957999) (lf 15302156388)) (node (lf 15906349229) (lf 8191327264458147414166) (lf 1024117) (lf 16107044931))) (node (node (lf 2751602697) (lf 17114325179) (lf 17114587355) (lf 141304358904033)) (node (lf 1761431) (lf 12175328519692063703106) (lf 860263) (lf 3195235)) (node (lf 30239724199943) (lf 123709085573265) (lf 132507191861423) (lf 14362001448)) (node (lf 26941189333009) (lf 6376087579) (lf 974935) (lf 125358687682646)))) (node (node (node (node (lf 1335429) (lf 15435915366) (lf 1335429) (lf 1335429)) (lf 33538661834773) (lf 68725987057749) (lf 16980599003)) (node (lf 2951695233922430500872) (lf 1728707) (lf 1013431976714764496) (lf 3244303)) (node (lf 6241394709) (lf 3984911095072614285324) (lf 876643) (lf 9664004112)) (node (lf 10994736881380318609442) (lf 1744981) (lf 9445818463007429755056) (lf 16912449588))) (node (node (lf 2508919334607006007301) (lf 4094124083) (lf 9298167940976811344076) (lf 141304224719037)) (node (lf 10134659219) (lf 1026937276495052932) (lf 4280131071041755185188) (lf 3211559)) (node (lf 1335331) (lf 6375989319) (lf 110016824881924623630434348) (lf 442403)) (node (lf 4094009381) (lf 1761367) (lf 2056437) (lf 14362001475))) (node (node (lf 10134560903) (lf 68723570810925) (lf 12913288357382577635406) (lf 572024230804963390)) (node (lf 10182981059645083369476) (lf 5436399685) (lf 9076870068535266394278) (lf 3293509)) (node (lf 55528894275589) (lf 1712209) (lf 69826572574799) (lf 1925283)) (node (lf 7449485359) (lf 9076798001593970114710) (lf 8389566565) (lf 17046683715))) (node (node (lf 79174032212100) (lf 17114325179) (lf 17114587343) (lf 17249050865)) (node (lf 1777815) (lf 1925325) (lf 7584161893) (lf 3178861)) (node (lf 88859811120685952352403462) (lf 132505178579089) (lf 8855513644349823500462) (lf 876584)) (node (lf 62125695672361) (lf 14832853203) (lf 8523800631) (lf 131955757547606)))) (node (node (node (node (lf 1597575) (lf 139653412798566) (lf 1597575) (lf 1597575)) (lf 522450545680990228) (lf 8389402717) (lf 9372081034554964132026)) (node (lf 936845489248256140) (lf 6778626117) (lf 1153045214430691536) (lf 3277079)) (node (lf 6241624085) (lf 14027432077) (lf 1925347) (lf 13087408144)) (node (lf 1925293) (lf 522468140014780436) (lf 958515) (lf 14227767350))) (node (node (lf 13221601413) (lf 8254873627) (lf 1135028616763703500) (lf 9445872513900345131196)) (node (lf 12013723795) (lf 5302181895) (lf 9003056068993060733092) (lf 3162411)) (node (lf 811043) (lf 7449731087) (lf 132507057823917) (lf 1597603)) (node (lf 7315234829) (lf 52232641372183) (lf 2056439) (lf 15301640259))) (node (node (lf 13355901063) (lf 16980091053) (lf 123710025162959) (lf 9445881521099734106302)) (node (lf 1237015) (lf 57179973926980) (lf 9076870067985174806694) (lf 3342663)) (node (lf 94569074278532) (lf 6510223437) (lf 110620845065368920025317422) (lf 16912769148)) (node (lf 12819226791) (lf 15101272277) (lf 7852564533) (lf 125358553464916))) (node (node (lf 1216014783430647814) (lf 2105535) (lf 53332690051105) (lf 3187075)) (node (lf 118757323341960) (lf 1794243) (lf 7047258153) (lf 3211631)) (node (lf 22542605918217) (lf 1080978823360118928) (lf 62129856946225) (lf 17046683688)) (node (lf 16174686383) (lf 14967070875) (lf 17114783975) (lf 126458870415456))))) (node (node (node (node (node (lf 155653) (lf 139653010145376) (lf 155653) (lf 155653)) (lf 1466419) (lf 53332555817045) (lf 8389615707)) (node (lf 113811198713999) (lf 1597507) (lf 53332622934048) (lf 3293443)) (node (lf 119859250946194) (lf 6241787981) (lf 132506789404901) (lf 3252619)) (node (lf 468400752277372936) (lf 6107619411) (lf 508967238012370992) (lf 14362001460))) (node (node (node (lf 1409359877) (lf 17046683755) (lf 1409359877) (lf 1409359877)) (lf 34638307581975) (lf 123709890978005) (lf 68726792364093)) (node (lf 1812111379) (lf 55531042086981) (lf 1876069) (lf 3211553)) (node (lf 104463940632718) (lf 14832738445) (lf 62129722662957) (lf 15771762704)) (node (lf 1925307) (lf 134705007239381) (lf 1007699) (lf 876598))) (node (node (lf 1543577607) (lf 12550824091) (lf 53332690001999) (lf 2089087)) (node (lf 3556941843) (lf 56630687883271) (lf 61029808136231) (lf 3326251)) (node (lf 1351717) (lf 14027448463) (lf 8855504637150434525356) (lf 15033172003)) (node (lf 11611185293) (lf 531476438915268630) (lf 1859795) (lf 1925187))) (node (node (lf 22541129293829) (lf 1432179320012849198) (lf 17114603743) (lf 141304359002353)) (node (lf 1237139) (lf 630851) (lf 7584161895) (lf 3342667)) (node (lf 30239321546759) (lf 7583965201) (lf 132507192058031) (lf 548904)) (node (lf 16040452239) (lf 8255152219) (lf 2023543) (lf 138552693194836)))) (node (node (node (node (lf 9518817198302440767492) (lf 131956697071716) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959873587) (lf 6241869909) (lf 8255135803)) (node (lf 927837190414786694) (lf 811075) (lf 123709890961617) (lf 3326217)) (node (lf 6241345557) (lf 5167947789) (lf 1925227) (lf 3309947)) (node (lf 876589) (lf 14295916691) (lf 9445818464107210014896) (lf 876596))) (node (node (node (lf 2483200005) (lf 139654889193596) (lf 2483200005) (lf 2483200005)) (lf 531454995955236886) (lf 139103322218709) (lf 563017030879117372)) (node (lf 3422740499) (lf 125908377182341) (lf 4280131071041755430980) (lf 3227941)) (node (lf 122058542596238) (lf 5436465223) (lf 68726792429645) (lf 1335336)) (node (lf 4094042157) (lf 9002984002601856041108) (lf 679987) (lf 17046683702))) (node (node (lf 4764917767) (lf 68723570860085) (lf 69825364418639) (lf 69826438225983)) (node (lf 5704425477) (lf 127008023044231) (lf 4353927054535982366758) (lf 3350935)) (node (lf 55528894308389) (lf 16040845519) (lf 69826572574823) (lf 15436374118)) (node (lf 1433647) (lf 9076798002144061571222) (lf 958565) (lf 16107724912))) (node (node (lf 9740061023700435124228) (lf 1564847) (lf 140202699579599) (lf 17249067249)) (node (lf 14429642887) (lf 1695949) (lf 7047274537) (lf 3228003)) (node (lf 56628540203047) (lf 132505178595473) (lf 140203773452495) (lf 15033172008)) (node (lf 62125695688745) (lf 8255135771) (lf 974903) (lf 126458199326806)))) (node (node (node (node (lf 1597573) (lf 15772467302) (lf 1597573) (lf 1597573)) (lf 33538661720085) (lf 6510321749) (lf 16980598971)) (node (lf 114908697059465) (lf 1859779) (lf 1153045214564942040) (lf 3178773)) (node (lf 4093911053) (lf 14027432133) (lf 1007723) (lf 9664102416)) (node (lf 1433773) (lf 51132995624981) (lf 1007733) (lf 17046683700))) (node (node (lf 9463472261) (lf 8254890043) (lf 1008927827197329612) (lf 141304224653501)) (node (lf 10403094675) (lf 1630279) (lf 9003074085041039229124) (lf 3227943)) (node (lf 303139) (lf 7449731143) (lf 110016824868412175078228012) (lf 1335350)) (node (lf 3020201997) (lf 52232641470535) (lf 2007267) (lf 14362894422))) (node (node (lf 13355786375) (lf 8389107765) (lf 123710025195735) (lf 572024230268092478)) (node (lf 14295408787) (lf 4765294601) (lf 8781695141208057757862) (lf 3342661)) (node (lf 88253503491431971867082756) (lf 6510223439) (lf 69826572574767) (lf 16107044899)) (node (lf 4228243495) (lf 123709622509781) (lf 8389566549) (lf 17047249022))) (node (node (lf 9887797121270329483268) (lf 17114325167) (lf 9371954918371161194702) (lf 17249050849)) (node (lf 1220745) (lf 1695939) (lf 62129454227497) (lf 3244397)) (node (lf 127005338427527) (lf 132506252353681) (lf 9372026984762365821102) (lf 1925160)) (node (lf 62125695639569) (lf 16846135515) (lf 7986798679) (lf 138552827412566)))) (node (node (node (node (lf 1335443) (lf 16107044971) (lf 1335443) (lf 1335443)) (lf 522446697188851732) (lf 68725718556749) (lf 2072701)) (node (lf 936845489248256136) (lf 5167947781) (lf 1859683) (lf 3326231)) (node (lf 414364153214615564) (lf 14832738501) (lf 2056427) (lf 116557896908816)) (node (lf 1433763) (lf 522464291522641940) (lf 1007735) (lf 14362001462))) (node (node (lf 11074183301) (lf 4501284810151336230938) (lf 1135030266232471756) (lf 9445872513900345000124)) (node (lf 12013756563) (lf 6912925767) (lf 9003074083391570215076) (lf 3195179)) (node (lf 1351843) (lf 4058707078566841466894) (lf 139104396091597) (lf 14227767331)) (node (lf 11879686309) (lf 531476438915366982) (lf 2023651) (lf 15302418532))) (node (node (lf 13356032135) (lf 138551150198956) (lf 140202833862871) (lf 9445881521099733975230)) (node (lf 47832446984211) (lf 57179302821896) (lf 1908841) (lf 3162443)) (node (lf 1368103) (lf 7583965261) (lf 110621361578709332567638062) (lf 17046683683)) (node (lf 11745419407) (lf 123159866687700) (lf 7852433461) (lf 126458065109076))) (node (node (lf 9731956871) (lf 1548465) (lf 53332689952801) (lf 3195139)) (node (lf 1269787) (lf 1925339) (lf 925801) (lf 3244399)) (node (lf 26940786663433) (lf 1728595) (lf 62129722499121) (lf 442420)) (node (lf 132503030849681) (lf 14698569883) (lf 17114783959) (lf 15033262176))))) (node (node (node (node (node (lf 548869) (lf 126459138850916) (lf 548869) (lf 548869)) (lf 3691421747) (lf 68725987057755) (lf 8389615675)) (node (lf 11745222791) (lf 565315) (lf 53332622835744) (lf 3326211)) (node (lf 2214813717) (lf 7315529805) (lf 15638249700) (lf 3187075)) (node (lf 468400752277356552) (lf 5839151123) (lf 508966138500743216) (lf 15033172020))) (node (node (node (lf 2483101701) (lf 17047576702) (lf 2483101701) (lf 2483101701)) (lf 279253416822489110) (lf 139103322218715) (lf 563017031416119388)) (node (lf 3422724115) (lf 55531042021381) (lf 59930162520101) (lf 3244321)) (node (lf 122056126677134) (lf 15906480269) (lf 68727060930637) (lf 138548129792016)) (node (lf 1053944579064430754) (lf 9003002018649834406084) (lf 1007667) (lf 1925174))) (node (node (lf 2617319431) (lf 16845856923) (lf 69825498701911) (lf 69827243663455)) (node (lf 5704425491) (lf 98531217821735768159698950) (lf 4353927054535982596166) (lf 3178801)) (node (lf 29140078370853) (lf 14966972615) (lf 9298240007368015970476) (lf 15033720928)) (node (lf 15906218149) (lf 135804653068487) (lf 1728691) (lf 1597547))) (node (node (lf 1140924421) (lf 1432213954964701230) (lf 140202699612375) (lf 141304359002337)) (node (lf 14429642899) (lf 647235) (lf 7584161895) (lf 3211615)) (node (lf 56628540153895) (lf 62128917192721) (lf 140203907735759) (lf 1597480)) (node (lf 8781505959783715618958) (lf 6376087635) (lf 1040503) (lf 139652204838996)))) (node (node (node (node (lf 1106053) (lf 138553766936676) (lf 1106053) (lf 1106053)) (lf 3691405331) (lf 8389369947) (lf 114248139091603012690067514)) (node (lf 26940249612297) (lf 1614019) (lf 141302345474257) (lf 3178765)) (node (lf 6241624091) (lf 7315628109) (lf 893035) (lf 3342715)) (node (lf 876591) (lf 14698602707) (lf 9445818464107209818288) (lf 1925172))) (node (node (lf 4630683653) (lf 531458844581478422) (lf 139103322218701) (lf 4612235521360850026556)) (node (lf 5570224147) (lf 954875284410613892) (lf 4280131071041755430948) (lf 3309861)) (node (lf 6509830161) (lf 6376005711) (lf 68726792429613) (lf 426019)) (node (lf 3288702989) (lf 9003002017000365523092) (lf 4501537042519412064306) (lf 14227767363))) (node (node (lf 4765048839) (lf 8389107771) (lf 12913153249393756520526) (lf 572024230805094494)) (node (lf 5704687637) (lf 963883583311200390) (lf 131407277777095) (lf 3178821)) (node (lf 55528088969221) (lf 16040714383) (lf 62129856897103) (lf 1925155)) (node (lf 3288719399) (lf 9076770979996205891734) (lf 958549) (lf 16912449603))) (node (node (lf 9731907719) (lf 17114325167) (lf 14967038159) (lf 17249067233)) (node (lf 14429642899) (lf 1679555) (lf 7047274537) (lf 3309923)) (node (lf 56628540137479) (lf 132506252353741) (lf 140203773452463) (lf 15301640232)) (node (lf 62125695688721) (lf 4501428942933745877018) (lf 8523800679) (lf 14362173526)))) (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 270245118056103956) (lf 68725987057741) (lf 17114816731)) (node (lf 792713258540826760) (lf 1613893) (lf 1153045214564942032) (lf 3211543)) (node (lf 6241394701) (lf 14832771277) (lf 1941739) (lf 9664118800)) (node (lf 1417379) (lf 51132995510293) (lf 958563) (lf 548918))) (node (node (lf 13221568645) (lf 4228341787) (lf 1135030266232520916) (lf 139104127525053)) (node (lf 12013707411) (lf 5839118407) (lf 9003074085041039229092) (lf 3309863)) (node (lf 319523) (lf 5302181903) (lf 139104396091621) (lf 548899)) (node (lf 7315234853) (lf 52232641470487) (lf 2007251) (lf 15033172035))) (node (node (lf 13355835527) (lf 8389107757) (lf 140202833862875) (lf 572022031244836926)) (node (lf 14295408773) (lf 5436399625) (lf 9076843046387410583718) (lf 3211591)) (node (lf 88255274378863047984037892) (lf 7583965263) (lf 69826438291535) (lf 16107462768)) (node (lf 7449468967) (lf 14564384981) (lf 8389566517) (lf 117661971955796))) (node (node (lf 112711552868493) (lf 1564861) (lf 1843297) (lf 17248952545)) (node (lf 1777813) (lf 1794255) (lf 860261) (lf 3309933)) (node (lf 95668720124038) (lf 1080987069898670284) (lf 1974385) (lf 16107044904)) (node (lf 11216124826914795126800) (lf 14832853147) (lf 7986798647) (lf 139652339056726)))) (node (node (node (node (lf 1597587) (lf 16108052592) (lf 1597587) (lf 1597587)) (lf 522450545680875540) (lf 6241820749) (lf 68727732019293)) (node (lf 936845489248239752) (lf 6778691653) (lf 6913040483) (lf 3244315)) (node (lf 414364152811913228) (lf 15906480325) (lf 1941613) (lf 117657408552976)) (node (lf 1532079) (lf 522468140014665748) (lf 974931) (lf 15033172022))) (node (node (lf 13221666949) (lf 12819341499) (lf 1826911) (lf 9445872513899808129212)) (node (lf 14161240211) (lf 5839052807) (lf 9003074085041038983332) (lf 3244331)) (node (lf 1368227) (lf 14027448519) (lf 139104396091565) (lf 14228414548)) (node (lf 11879686285) (lf 423386199232135190) (lf 2023635) (lf 15435874371))) (node (node (lf 1122313) (lf 1564735) (lf 15101321431) (lf 9445881521099197104318)) (node (lf 47832446984199) (lf 57179973926920) (lf 7047274597) (lf 3195211)) (node (lf 30239724216359) (lf 62128917192781) (lf 110621361574202983892762670) (lf 17046986878)) (node (lf 16040452263) (lf 1794139) (lf 16980549861) (lf 14227955796))) (node (node (lf 96216999387271) (lf 2105533) (lf 53332555735073) (lf 3227907)) (node (lf 3959644179) (lf 1053962173398220994) (lf 7584161833) (lf 3285391)) (node (lf 26940786647049) (lf 5839167571) (lf 508967238281003088) (lf 548916)) (node (lf 11879686289) (lf 16846119067) (lf 16577781975) (lf 15772418144))))) (node (node (node (node (node (lf 155655) (lf 15301697636) (lf 155655) (lf 155655)) (lf 3959857203) (lf 6510321755) (lf 8523833435)) (node (lf 13892706439) (lf 581699) (lf 53332488618016) (lf 3350935)) (node (lf 4093911067) (lf 6241755205) (lf 16108036326) (lf 3219847)) (node (lf 385069) (lf 14430150867) (lf 132507192107217) (lf 15301640244))) (node (node (node (lf 4630585349) (lf 138554572243056) (lf 4630585349) (lf 4630585349)) (lf 531458844581576742) (lf 139103053766869) (lf 563017031416119356)) (node (lf 5570207763) (lf 97926681115943859833552900) (lf 55531981545509) (lf 3178789)) (node (lf 122058542629014) (lf 8707854109071898083468) (lf 68727060930605) (lf 139647641436176)) (node (lf 1417261) (lf 8117540287063797563540) (lf 811091) (lf 16107044918))) (node (node (lf 4764803079) (lf 1548349) (lf 69825498701903) (lf 69827243532351)) (node (lf 46732801122323) (lf 127008023109831) (lf 4353927054535982596134) (lf 3211583)) (node (lf 55528357437477) (lf 16040714439) (lf 9298226494919463764140) (lf 15301640227)) (node (lf 12684992653) (lf 9076798002144061571270) (lf 9224480056518695862450) (lf 1925315))) (node (node (lf 2751537157) (lf 1564859) (lf 14967070935) (lf 17249067261)) (node (lf 1237127) (lf 876635) (lf 62129454243881) (lf 3318163)) (node (lf 56627600613383) (lf 132506252353743) (lf 140203907735727) (lf 14227767336)) (node (lf 1450033) (lf 8255168603) (lf 974951) (lf 123159664394326)))) (node (node (node (node (lf 1204357) (lf 139653278580836) (lf 1204357) (lf 1204357)) (lf 102266595197074) (lf 53332555767885) (lf 17114833147)) (node (lf 44532435656713) (lf 1630403) (lf 9445746397716005191888) (lf 3326221)) (node (lf 4093911061) (lf 7315496973) (lf 909419) (lf 10939924496)) (node (lf 876603) (lf 14430134419) (lf 9445818464106941382832) (lf 16107044916))) (node (node (lf 4630814725) (lf 4228358203) (lf 139103053717709) (lf 563013732344234044)) (node (lf 3025491222364862709779) (lf 1026932878448541828) (lf 4280113054993776934948) (lf 3326245)) (node (lf 158336117121040) (lf 7449747535) (lf 110016382146554406048989228) (lf 1335348)) (node (lf 7315267629) (lf 9003002018649834291348) (lf 2023669) (lf 14228676692))) (node (node (lf 9597689991) (lf 4094074925) (lf 12913288357932669026382) (lf 572024230805094462)) (node (lf 46732801122309) (lf 1035941177349128326) (lf 9076870068535266394310) (lf 3227973)) (node (lf 55528894341157) (lf 8781650092566125265038) (lf 62129856897071) (lf 1335403)) (node (lf 4228259887) (lf 9076798002144061472918) (lf 958517) (lf 16913031292))) (node (node (lf 9731907717) (lf 2089151) (lf 17114587351) (lf 141304224686305)) (node (lf 14429642887) (lf 1794253) (lf 7584161893) (lf 3342691)) (node (lf 88859811084653856798556166) (lf 123709085556881) (lf 140203773255855) (lf 15435874344)) (node (lf 26941055115281) (lf 14967087323) (lf 8523800663) (lf 15772336214)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 522450545680990244) (lf 6510321741) (lf 17114816699)) (node (lf 936828446616682632) (lf 5704884293) (lf 1153045214564909264) (lf 3227927)) (node (lf 6241624097) (lf 15906513101) (lf 1958123) (lf 9664225296)) (node (lf 1532077) (lf 522468140014780484) (lf 958547) (lf 1597494))) (node (node (lf 11074117765) (lf 8254906427) (lf 1135030266232520908) (lf 9445872513900345131228)) (node (lf 10403111059) (lf 6912860231) (lf 8707908163813707907236) (lf 3326247)) (node (lf 417827) (lf 7449862223) (lf 132507057823949) (lf 1335363)) (node (lf 7315365933) (lf 47834326425623) (lf 2007219) (lf 15033983072))) (node (node (lf 11208417415) (lf 16980091067) (lf 15101321435) (lf 9445881521099734106334)) (node (lf 116558232961156) (lf 5436383241) (lf 9076870068535266164902) (lf 3227975)) (node (lf 88255274414894044026257412) (lf 62128917192783) (lf 69826438291503) (lf 16912449571)) (node (lf 7449600047) (lf 15101272279) (lf 7852564565) (lf 123159530176596))) (node (node (lf 112161729912964) (lf 1564849) (lf 53332690051153) (lf 3162371)) (node (lf 1777801) (lf 1925327) (lf 7047258153) (lf 3342701)) (node (lf 26940786663461) (lf 1008921229322190992) (lf 62129856946257) (lf 16912449576)) (node (lf 11879702673) (lf 16846151899) (lf 7986667575) (lf 125359358771296)))) (node (node (node (node (lf 873787397950718084) (lf 16912449643) (lf 873787397950718084) (lf 873787397950718084)) (lf 34638307680279) (lf 8389369941) (lf 68727732019261)) (node (lf 1204243) (lf 5704818693) (lf 106993846205060452603936802) (lf 3277083)) (node (lf 414364153214566412) (lf 13758931085) (lf 68727060930661) (lf 123154966773776)) (node (lf 1925295) (lf 121510599237843) (lf 974899) (lf 15301640246))) (node (node (lf 13221798021) (lf 12685107355) (lf 53332690034775) (lf 9335178535360133824700)) (node (lf 7748434236364146507923) (lf 6912794631) (lf 1892455) (lf 3260715)) (node (lf 1466531) (lf 14966989007) (lf 139104127590605) (lf 14362001443)) (node (lf 15906250925) (lf 531476438915366934) (lf 2056419) (lf 15436636262))) (node (node (lf 22541129293831) (lf 69823216705591) (lf 140202833862863) (lf 9445881518900173848766)) (node (lf 1252030384766599174) (lf 57179973910536) (lf 7047274597) (lf 3244363)) (node (lf 25841275035655) (lf 7584096337) (lf 140203907735783) (lf 426024)) (node (lf 12819226767) (lf 6376104027) (lf 16980549845) (lf 15772319828))) (node (node (lf 11745239183) (lf 2105521) (lf 53332622934096) (lf 3252619)) (node (lf 1270064576834265106) (lf 1679437) (lf 7584161833) (lf 3309935)) (node (lf 468400752277372964) (lf 6107603027) (lf 508967238281003056) (lf 1597492)) (node (lf 16174686381) (lf 9224371956933029675162) (lf 2056315) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeea306c5130c19 0x110c1dd482d8576 0x1942418c2c1105f 0xdf41df48338c02) (w 0x18942d18396906b 0x20e613681a4906f 0x168c328426984d2 0x19b424c483b8b3a)) (q (w 0xf0c2ce83bc907b 0x19042d8863c877b 0x17ec23583c68787 0x13242d4822a8c7b) (w 0x20fe15d83bc8c83 0x12de25b85b30979 0x98425ec15d044d 0x1a9c35e81550322))) (q (q (w 0x19dc33e86790cfe 0x193a420c5f10016 0x170432b48438a96 0xf415748458b7a) (w 0x18dc1d283a90a6a 0x211e1c485df0c22 0xbf2424c5a50451 0xefa425c46108ae)) (q (w 0xe9a426c59f0b56 0xea21d3c3af0b6a 0xebe2ef86370b82 0x18da427c2050451) (w 0xf2a428c5df0c1e 0x215607488538bf6 0x7a42bc6010c51 0xf3a42cc0e301ce)))) (q (q (q (w 0x1e1a1e4c3c90b7a 0xf3e3c787910a6a 0x1f843f185350fb1 0x21762dc863690b7) (w 0x217e133826b0349 0x18ea430c49d0989 0x1b72431c60f0cce 0xf643b548658e0e)) (q (w 0x183c31d48678ece 0x21ae336849290d3 0x11bc429486d88c6 0x1e0c3c08793070e) (w 0x21be271858290a7 0x3fa438c5a7095d 0x193211cc3eb0472 0x81410d43eb8c02))) (q (q (w 0x21d622e83ca90e7 0xeec43bc5a30c99 0xe762e6839c90f3 0x21a243dc60f0c71) (w 0x179432748698cca 0x21fe34a80de90fb 0x21ca440c69501c1 0x9401188738b9e)) (q (w 0x8742cc82149107 0x87629a83c2842b 0x1b82442c5df0f01 0x64417486c10dce) (w 0x145c2b381a4910f 0x21e2444c25704b2 0x18ea19ac3350672 0x1a1c36143398bbe))))) (q (q (q (q (w 0xdf41cd46c38322 0x222e2d484ae90f3 0x2152446c6130349 0x1c0c34b485588de) (w 0x1a6e343869a8d2f 0x21e2447c51d0785 0x11741e448798b9a 0x224e30386509123)) (q (w 0x6421ffc61107fd 0x100424c46c18d82 0x225e2318496912b 0xbf244cc54b0ca9) (w 0x12641a283ef0636 0x152c262489b892e 0x1d043d98858913b 0x94c314485981d2))) (q (q (w 0x18ba450c419113f 0xaac1d548a38a3e 0x11ce1fc8472914b 0x862453c253042d) (w 0x219437c48a98b56 0xb62455c55905d2 0x183c32b48ad852a 0x22c6381867c915f)) (q (w 0x1512459c00b0d7a 0x22d625984b9038a 0xba400588b10dbd 0x22de10282169163) (w 0xeea45cc5a10959 0x89a45dc5ef088a 0x1a1c34248bd840a 0x1a1e2d384aa8d0b)))) (q (q (q (w 0x15dc32648bf872e 0x230e0a5817e9183 0x180431248c589e6 0x232630885c6918f) (w 0x104c465c0cd0731 0x13e425748cd8bb6 0x17dc1dd48cf8296 0x234e123828091a3)) (q (w 0x121a468c37d11a1 0x6fc2c448d586be 0x16242a388d78b1e 0x185e30b81a48a8f) (w 0xe5a46cc3650909 0x19f400548db853a 0x16ac1cc467d8cfe 0xa743c3467f8436))) (q (q (w 0x237e361870091bb 0xb72470c3090c49 0x642471c35f09fe 0xd7c16c48b39166) (w 0x1af635e819091cb 0x1892473c5a9044d 0x12aa474c3990b46 0x1b7c17448eb8b42)) (q (w 0x23b62d186288dbf 0x13c416c48ef872e 0x2ec10748f1853a 0x23ce2d286508177) (w 0x2a47ac40f072d 0xe6233bc6790cee 0x104c24146798826 0x185e28d861691ef)))))) (q (q (q (q (q (w 0x89247cc60f0cb1 0x8aa112c22d0b3e 0x10041d4422d840a 0x16ac11548fb8182) (w 0x16ac1e048fd8782 0x240628f862491ff 0x169431449038ba2 0xe92483c219120b)) (q (w 0xaac1d349098642 0x243606c812a9217 0x243e3b484450ef1 0x862488c5f70781) (w 0x17541298913819a 0x245e1af82dc922b 0x246629382510c4d 0x219617488650dc9))) (q (q (w 0x3641e0491b88a2 0x247e2d183ba923b 0x4ac09480e30205 0x228e2e888a29243) (w 0x12d2491c5530c99 0xe9a492c4b9063a 0xe1c1d54927852a 0x24ae2d484ac9253)) (q (w 0xc5c2c5492d8436 0x1fc04d492f8b1e 0x24ce2a5864c9263 0xf1a49ac41f0731) (w 0xaa41d2493788b2 0x24ee231865a9273 0x15ca49ec49d098d 0x155c443493f868e)))) (q (q (q (w 0x169c26449418aaa 0x25161fa81029287 0x212a4a3c43d092d 0x125a425c77f0f1a) (w 0x117424b494986ce 0xd9c22c84969297 0x22561a88894929b 0x12c24a7c51f0c4d)) (q (w 0x10041d349518a3e 0x25561b182de92a7 0x255e24e82bb0991 0xf0242bc5c910ad) (w 0x179441949599286 0xaec4a183ba92b7 0xdf42e4839892bb 0x17343f1495f883e))) (q (q (w 0x14d431c49618b92 0x1f842a587da92c7 0x22662f2889892cb 0x24d24b3c2bb0781) (w 0x17a441a49698b9a 0x25ae2a583ea906b 0xb7a4b6c4d90a0d 0x17f426c496f852a)) (q (w 0x25ce18b849892e3 0xf22342c6850015 0x17f426a497588a6 0xb7a4bbc4a10a06) (w 0xd8c2c2497980d2 0x20a40f9872692f7 0x25fe15d84ca92fb 0x16324c0c07b0135))))) (q (q (q (q (w 0x152c2bf49838a3a 0x261e24e84c8930b 0x19624abc5f312ad 0x7cc3f049898c2e) (w 0x10ac1d4498b8e36 0x96412b81a4931b 0x176c0668934931f 0x264625084ce926b)) (q (w 0xeaa4c9c54909b1 0x159c30b4035806a 0x12ea4cac65f0cb6 0x266631b89978b7e) (w 0x185c0d282710cb5 0x19742dc865e9337 0x197e14e880c8cbb 0x1862107c13f041d))) (q (q (w 0x145c2b846198a36 0xb3e14782ce8ae3 0xab2166c28f0599 0xa3415742ad851a) (w 0xac614682b0855f 0x15ca0bac13d02e9 0x14542a145738a2e 0x151628a85448a87)) (q (w 0x2ea0acc13b02b1 0x145c49f40bb8486 0x14ce28685328487 0x14ba298c50d0a61) (w 0x4d40b8452f8a1a 0x5be09a816e82e3 0xb12153c285054d 0x4cc0a942c5850e)))) (q (q (q (w 0x156e287855a82a7 0x15622aec50f0ab9 0x144424f45598a1e 0x5560998154893f) (w 0x255a0abc13302ad 0x17cc416493f89be 0x20c62f9883092af 0x26624cec5d9119d)) (q (w 0xa3444d49998bba 0x211e17c88469137 0x250219ac44b0669 0x17cc4b349418a1e) (w 0x2106099884092cf 0x2a341c6830015 0x1a04005467b8cf6 0x1a0635c81908017))) (q (q (w 0x64235cc6bb0321 0x1b6c17441918d7e 0x1afe36e82e88d77 0xba236dc6e105d1) (w 0x1bac24f42e98dc6 0x1b86377849e8dbb 0x127a371c6e9093d 0x1c24306449f8dda)) (q (w 0x1bae386860c8dd3 0x1a02306c70b0c19 0x1c1435d46818e0a 0x1aa638386a88d77) (w 0x1ae233dc7070cf5 0x1c1c35f46b98e0e 0x1b8e38386e28d7f 0x1aca355c7030d55))))))) (q (q (q (q (q (q (w 0x1c0c36746b38e06 0x1b5e38186d68d9f 0x2a36ec7030db9 0x1bf40c8400b8dfa) (w 0x1b4637386d08323 0x1b6a341c6e70d05 0x1b2c35746db8dce 0x1a8636586a08d5f)) (q (w 0x1a2a35bc6cb0d6d 0x1b2c347468b8d96 0x1b2e3e3801e8d1f 0x7a179c2f3003d) (w 0xa3400f42918522 0x1b9e3e2801e851b 0x7a141c283003d 0xa4c00f428f851e))) (q (q (w 0xbb6176801e8527 0x7a17cc2f9003d 0x1eec00f46ed8eca 0x1bf63d7801e8ddf) (w 0x7a381c7cf003d 0x1f2c00f47058fa6 0x1c263d9801e8e0f 0x7a385c797003d)) (q (w 0x1edc00f470d8f7e 0x1dfe3bf801e8ecb 0xbf200fc719003d 0x1ce417e401d803a) (w 0x4e00982fc8e33 0x1c6200cc01905f9 0x1d4436542fd8ea2 0x2ee09f80ba8d97)))) (q (q (q (w 0xa0a373c74f0dcd 0x50414942838e6e 0x1b8609c86e08527 0x1b8a24fc139093d) (w 0x4e436e46e38272 0x1b7639586ec8273 0x1bf2376c7490ddd 0x1d6438146ef8e7a)) (q (w 0x1c0e3ae87048dfb 0x1c22382c7550e0d 0x1ccc38547078e82 0x1c2e3a5870c8e13) (w 0x1dfa386c7450ec9 0x1c3c00f47198e5e 0x1c3e1778846803f 0x86a19ac5ef0669))) (q (q (w 0x52c49647398b52 0x18bc28e84ba8ecb 0xe9c1d584010b86 0x52c258477f8bc2) (w 0x52c44582168f2f 0x82410388b28f5f 0x1ece10a82190292 0x253a3d7c5d90f5d)) (q (w 0x17444a747b78baa 0x115422f80188f77 0x1f160e4863a8f7f 0xc742e087c78a86) (w 0xebc2ef83a9074e 0x81410c43af8856 0x34c06a86dc8f97 0x1f4e15d87888f9f))))) (q (q (q (q (w 0xef41c282bd0cf9 0x152c3c44847877e 0x1f1c31b488b8f1e 0x172c2e787868f8f) (w 0x253e27a8786925b 0x85a4bdc4fb12f5 0xeb24cfc14b0bb2 0x16944cf49a1852a)) (q (w 0x168431247b78f6e 0x22c24d1c5d1095a 0xb7a458c38106fe 0xd7424349a586be) (w 0x18ec0df888c934f 0x59c459488d8786 0x183c32d49a982c2 0x7f40fb81a49357))) (q (q (w 0x152c0b284c6935b 0x110444949af893a 0xd5c1ae82e89363 0x26d630383ec9367) (w 0x15fa4dbc1651279 0x5fa4dcc50d0a1e 0xba24ddc1350266 0x1ccc4d649bd8806)) (q (w 0x14ca4dfc7150f4a 0x8a24e0c6db0dea 0x100c1cb49c3841a 0x271e2208482938b) (w 0x11bc4d549c98806 0x17ec4d549cb8bf6 0x273e200888e939b 0x1f44255851d10f5)))) (q (q (q (w 0x2746142828b0f72 0x150a4e9c26f0f55 0x269a4eac6390642 0x9bc4e649a7881e) (w 0x271a4ebc66708de 0x27664d989c7880e 0x13224edc31f00ed 0x9bc32e49dd82ca)) (q (w 0x26ba4f0c43d13bf 0xc8431d49af8be2 0x27960b1822a93c7 0x209400980190e05) (w 0x27a633389aa93cf 0x15f24f5c26f0501 0x26aa4f6c50d0a1e 0x12aa4f7c66704de))) (q (q (w 0xa2c3dc87cd0a3e 0x180c4d949f1850a 0x9940c886c893e7 0x97414049f5845e) (w 0x27e6289862493ef 0xf224fdc20b0b59 0x181431449fd88da 0x1982500c24d13ff)) (q (w 0x7443274a038bf6 0xa141cb4a05839e 0x199c43d4a078512 0x1aec37885309413) (w 0x217c1404a0b8a1a 0x283e33589ea941b 0x7d60fa86810d89 0x22ba362c02d0961)))))) (q (q (q (q (q (w 0x14442564a118cc6 0x273633189cc9427 0x27e250ac1cf044d 0x4cc0c049f98a1a) (w 0x6ac3174a17826a 0x14ac15188be9433 0x287602584c89437 0x12b250fc55f102d)) (q (w 0x288e2e58a21893a 0x289619883370989 0x12ba50ec0491439 0x11bc4154a27805a) (w 0x1d744128a0c9453 0x28ae12e8226941b 0x1b12516c49d0955 0xd4c36f46c5829a))) (q (q (w 0x1ea433887a6945f 0xc1c18684b09463 0x1f3433887c89467 0x144c287864c946b) (w 0x28e62d0864c946f 0x28ee33386711051 0x28ec413866b1055 0x28f618684aa9477)) (q (w 0x261a51fc55f0cb9 0x147431b49878bce 0x290e197864c9483 0x284a522c447090a) (w 0x23ac3134a138a1a 0x29261a982dc948f 0x12c2525c03f0519 0xac0c04a4d8c46)))) (q (q (q (w 0x7400c86ec949f 0x6bc50c4a518026 0x24f62f3893c9433 0x2602529c1430309) (w 0x97432849818402 0x292e09d8a4a94ab 0x22fa52bc43d0791 0x295a52cc301060a)) (q (w 0x297606c8a5b8566 0x297e3d382010e29 0x20a2530c6fb0ab1 0x12aa531c7270402) (w 0x193a532c50d0a22 0x3fc08d4a678c12 0xeac18d843694d3 0x1584163834e94d7))) (q (q (w 0x29b6236808106d6 0x29be1808305106d 0x29c636d86f50a5d 0x1c042ac4a73836e) (w 0xb1436b86de94eb 0x29e6301862894ef 0x1c1a53dc5eb136d 0x1fbc00e80130032)) (q (w 0x29fe1c383d094fb 0x194a540c37f072d 0x2652329c6550b36 0x262232ac66b04d2) (w 0x19ac0ff81f904d2 0x26dc19984c89313 0x5942fa849d09c2 0x2a0e041809a936f))))) (q (q (q (q (w 0x18e2542c2f5086d 0x14f431c4a878c26 0x2a2e14a82da9513 0x9cc4ca4a8d8756) (w 0x111c22086da932b 0x111c22086de951f 0x27161bf89c49523 0x279e412801d13cd)) (q (w 0x1f42549c46f0fc9 0x17d44ee4a9588de 0x2a662ae857e952f 0x2a6e0ff81f90349) (w 0xb1254ec3610909 0xacc1e84a9f8daa 0x87c2d64aa181b2 0x2a9616583cc9547))) (q (q (w 0x175c208851f117d 0x7400c8704954f 0x180c3124aa9903a 0x2ab623683c69557) (w 0xa3c09f88c905f9 0x7740ba4aaf8526 0x5fa558c4d5099e 0x7842b84ab382ca)) (q (w 0xe3e1c78290956b 0x2ade29d842f10a1 0x15ca55cc07f0131 0x1abc0a94abb8682) (w 0x5ac46f855a957b 0x2afe50387ac91bf 0x8aa560c31d055d 0xcac2624ac382da)))) (q (q (q (w 0x1be42ad4ac5865e 0xa1c14282d8958f 0x2b2e23283c69593 0xb3a566c1b502a5) (w 0x13362668acf868e 0x10d621d82ef0869 0x37e005869901bd 0x26404d803300ed)) (q (w 0x4940ef808a8067 0x17b44b5408b824e 0x10ee21e83ba83bf 0x18da4b5c42b074d) (w 0x17445234ad18a6a 0x17e42af8988948f 0xf5c07488749313 0x2b4e28e84b690eb))) (q (q (w 0x121256ac66711f1 0xd942c24ad786be 0xf2c1a282ce95b3 0xadc2624adb879a) (w 0x13a43b74add8a9a 0x2b8615d82d895bf 0x221a571c4e31309 0x194419985530c12)) (q (w 0x1942572c3bb0ca6 0x4b456b4ae78c12 0x2bae20c847e95d3 0x11fa576c4fb0ee9) (w 0x175c46d4aef86be 0x2bce25084b495e3 0xf3257ac5ef1065 0xd442c64af7870e)))))))) (q (q (q (q (q (q (q (w 0x2bee1af858495f3 0x193257ec1e70afd 0xcd419d4aff8aa2 0x24ca19ac551056a) (w 0x1aac36f433b8bda 0x2c061c383a49267 0xe6a581c29d095d 0xa741ce46878d0e)) (q (w 0x2c1e300887c960b 0xf961ef83e50731 0x4d609a8137044d 0x27c63dc84ef13e1) (w 0x2c262e6841f072d 0x19cc3e886010f99 0x2c362498b0b8cda 0xea2587c6010b59))) (q (q (w 0x281a01ec3a5007a 0xa0a588c4110ba6 0x8142d640b38166 0x2c5614582891627) (w 0x4aa58bc5670cb9 0x2c66136865d03c6 0x1f42059c0d50165 0xa241cd4b1b9176)) (q (w 0x2c7e0668b1d850a 0x1312590c7ad0efa 0x15242af87bd09ba 0x16b430087d10cae) (w 0xa2414389f10f92 0x1ee42e4861b0516 0x21e6066887893e3 0x2392591c2530f95)))) (q (q (q (w 0x2396142828709f6 0x104c55f4b25946a 0x2ca63d68b278b9a 0x1ee42e584f50955) (w 0xa2c142851d0a6a 0x172c27784aa9657 0x1242596c28b050a 0x147c5964b2f87ae)) (q (w 0x198c47287c8965b 0xa24143891c9663 0x2c9e1c88b26923b 0x2cce2fc855f0cad) (w 0x2cd614482871175 0x2cde1c383d510a9 0xd442484b398f5a 0x1f441028b0e9677))) (q (q (w 0x197259ec77d0f9a 0x4c1414b3f88be 0x2d0e1b38b41803a 0x1eb42e68401140d) (w 0x2d1602e82da940f 0xb6a48ec5eb1239 0x2d1e14282870a02 0x2d1a5a4c5fd0799)) (q (w 0x2d2e3b18b4780ba 0x173c1458285119d 0x2dc5a580f8919f 0x17841d582ab0506) (w 0x2de50383870166 0x1df405b88cf0f71 0x7140ac40b78ec6 0x3645a380f8838b))))) (q (q (q (q (w 0x17ac14482870782 0x2dc3d88b478166 0x2de3b18795140e 0x15242af84c50f79) (w 0x1f44137866b0cba 0x1f241dd88bb087a 0x1ed43d8850111ca 0x2dc5a6c3d907aa)) (q (w 0xa241438a070ec6 0x2de3ca85eb0516 0xa2c14482871699 0x19cc59e4a078bd6) (w 0xeec21e84950cda 0xa2c14387b107b6 0x1ed259ec2890bd6 0xd4459e83d70826))) (q (q (w 0xa14143850105b2 0x1d8c5038abf0f5a 0x2cf65a38762940f 0x1ee45a3c8cf0ec5) (w 0x1ec41c383a90bc2 0x281c3be80b3167a 0xa2c14389dc8167 0x2c3622d8b0c93bb)) (q (w 0x1e5405b80b31641 0xc4c19f8b408167 0xf6424c8493074e 0xdb45a140b78f86) (w 0x2cf62e7877c9643 0x118c32e40b38166 0x2d36238865c9687 0x23943da4b4f8aca)))) (q (q (q (w 0x2d4e12c863896a3 0x2d562a085dd0c1e 0x26325abc2530431 0x17c43e84b598bbe) (w 0xa242ff860f0b5a 0xda424b4b5b8516 0xf2c1a283cc96bb 0xa24143891096bf)) (q (w 0x2d862ed89129223 0x2d8e1d4831b0755 0x2772535ca6b0751 0x2c825b2c5f509da) (w 0x90432d4b218f86 0x10a41d34245848a 0xf1c02c83ca96cf 0x2dae18e854296d3))) (q (q (w 0xb2607782c90791 0x12aa5b6c42d0032 0xcfc00c461f8c3e 0x2dc629a84b496df) (w 0x6202bc0570799 0x12641fc833f06da 0x2ad432d4b738926 0x100455f4ab58cae)) (q (w 0x8142ea8218957f 0x50c060877e96eb 0x8625bbc2170432 0x90441c4b798182) (w 0x25c095809b037a 0xd8402e871700f6 0xa1c56482db06a2 0x6f614287c30e6e)))))) (q (q (q (q (q (w 0x6f441cc5010ec5 0x24441dd80d9087a 0x2c6c2f58289050e 0x2cc0dec289050e) (w 0x17ac4244b1b8f2a 0x184c1fe81029093 0x2c9630d8b2487fb 0x1df458ac5eb1629)) (q (w 0x2c943e685c90c02 0x2cc43e64b258fa2 0x2c9459b87ad1622 0x2c6e3ca8b1b0f62) (w 0x2512592cb271671 0x2cac31c8637047e 0x1f342ef88e50f92 0x173c58a85ff0c02))) (q (q (w 0x2c943e880150efa 0x2c6c3ca80b31652 0x25140de87b0928b 0x1ec20dec7950166) (w 0x24740954945952a 0x40c135808507f2 0x19cc31d823f131e 0x1f0c39b842b0bbe)) (q (w 0xff40de87b50f2a 0x2b4211fc0b3002a 0x173458e491d8bba 0x2a54066877c952b) (w 0x8fe11f8a958f5a 0xa1c503843b0925 0x2dba21dc5eb0512 0x18dc24c8493063a)))) (q (q (q (w 0x2c6e2e0863a95a3 0x2c762dc85c116d1 0xf0a592c66f16e5 0x22743e8497392e6) (w 0x124c59286650f92 0xa2c3e1828716da 0xf2416587bd09d2 0x124a44ec0eb07ae)) (q (w 0x22741fa8b258ce6 0x8fc3d883d708ba 0x1ed43ca85eb0166 0x13ec3e4423f837a) (w 0x24443d8489d9592 0x1d8a593c0d901d6 0x2c8c3be4b2996ca 0x281a598c0f90182))) (q (q (w 0x2cc41ec8a07957e 0x2afe5a585c9164e 0x2c1a593c0d701f1 0x2afc3e64b318a96) (w 0x2cc0de87b5047e 0x118c24a40b38f2a 0x1eb42e68a06837b 0x126211fc79507b2)) (q (w 0x645904a078cea 0x140c59487bc957f 0x27762f589dc9643 0x2d02594c6131535) (w 0x14d45434b398032 0xd9c3e18abe950f 0x1f0c59c4abf862a 0x2d0622983fe9673))))) (q (q (q (q (w 0xb6a5a5c05d01f1 0x258a5b2c285050e 0x173c58f49638bba 0xcfc1a0865c963f) (w 0x10ec58687b096db 0x2b4405b443b8b9e 0x3041d3898d0712 0x177c31d82470432)) (q (w 0x10ec3e886010f9a 0x17fc2e782050f86 0x22a05bc5cf162a 0x3e402783430126) (w 0x2c2c05b404f824a 0x173c58a8a95047e 0x2272045c7950efa 0x2d92049c351157e))) (q (q (w 0x244427d80d91696 0x19a43e48b370f62 0x30422f8093092e 0x94c30082190fa2) (w 0x108c21487cd1672 0x2a5458a808b0856 0x173c3ca8205047e 0xa24587408b8efa)) (q (w 0x170431b40938516 0x177c1898317074a 0x8fe0608b22816f 0x2d4221dc38d16d1) (w 0x15a42c5489d8116 0x28d44b1898f03f2 0x1f0c39b820516b6 0x1e543e485350c36)))) (q (q (q (w 0x1e5254acb3d0efa 0x1f2454a8abf9642 0x10bc2138b39113a 0x277453687bc952b) (w 0x1c5c37b868b00d6 0x2b240da83610a62 0x13d42558b65095e 0xa2c1428009000a)) (q (w 0x1f2404587b505c6 0x1ee430d87950b96 0x109c59c889d152a 0x80438b4005885e) (w 0x15941a883610b1a 0x14743e88ac90cc6 0x1ee42e584ab1176 0xa2414384db157e))) (q (q (w 0x22c3da828b050a 0x198c2b285888013 0x22ec16c87d106a2 0xa1c27a8b2b05c7) (w 0x22c3da82850512 0xa2414382e28d17 0x14d404587b5050a 0x2441c868b0f72)) (q (w 0x143d888e50f92 0x109c59c808b0f6a 0x3941414005885e 0x53c46f400981d6) (w 0x12bc3028987098a 0xa1c26e80930b5a 0x1f0439a828905ca 0x2cb42e4828b050a))))))) (q (q (q (q (q (q (w 0xb8e3ca82050bd6 0x81421e866b13e1 0x1ef42fc84a30bfe 0x17ac59687c905c6) (w 0x172458a86010fa2 0x2cdc3d842e38f2a 0xb8c345c3bb05cb 0x1f442f58289050e)) (q (w 0x1e542e48b150c02 0x1a2a171c0050f9a 0x1e542f58289050e 0x1c5e06a88a48d17) (w 0xe1c2fd83cb0012 0x196a004c5e107aa 0x49a39ac43d0cd6 0x244406c87c184de))) (q (q (w 0x1a2c21e80090f62 0x2c5430087d10166 0x143e687950b92 0x3e2002c2e30f72) (w 0x143be400981d2 0xb8e16783c6800b 0x143d685cd072d 0x1614282890802)) (q (w 0x1e543be85c9047d 0x2444172423f8f9a 0x2d9402e80f901b2 0x24c3e88b110f5a) (w 0x17ac04587b5040a 0x1f342e487950efa 0x10f43e0423f847e 0x1ec448883bb01b2)))) (q (q (q (w 0x24c3e8823f07aa 0x17240598289050e 0x1df458887ad040a 0x1ed43e687950bd6) (w 0xeec4a240938116 0x22f412e87350cc2 0x17e42af84d102b6 0x17fc30084a10fa2)) (q (w 0x2c543e487bd0f72 0xa1c47284e909ea 0x17ac3be85c90512 0x22c3da87cd0f2a) (w 0x8aa049c09309b6 0x8145b040b381b2 0x1ee45a3877c847f 0x2d6c51a863685cb))) (q (q (w 0x143ca877d040a 0x1f2429a85dd0c36 0x2cf4472809305ca 0xf2a002c08b0f6a) (w 0x119c1e5408b871a 0x7142594093871a 0x16d42e181c58972 0x1a2e1a8849485cb)) (q (w 0x18da39ac66f0439 0x177430785350cc6 0x10ac2ef83a48f2b 0x10ac33288508f7b) (w 0x20e62f483ba8f83 0x8aa0e1c1c302b1 0x74377489d909a 0x22963ef80190026))))) (q (q (q (q (w 0xf241e582cb071d 0x17e4267438f8bfa 0x134c2fe82cc91bf 0xf7c17448e589a2) (w 0x9844434911861a 0xfc0ac494584be 0x27c62728adc93bb 0x28d606380cf0d09)) (q (w 0x2d02477c41111dd 0x40a536c425071a 0x13ec40a42418482 0x8f40d24a9589d2) (w 0x8f631d86370392 0x2aa640e80131551 0x189c01586851221 0x2afe10b86290432))) (q (q (w 0x2b262fd838d1595 0xeaa120c2410249 0x18044504acb81a6 0x82401780de9143) (w 0xe5410c8215040a 0x3744f2815481bf 0x1b0435e86830d56 0x2b761f386ea95a3)) (q (w 0x15c2585c1b50c5d 0x85a0f1c1e3069a 0xf022b8c2511616 0x2c2e06e822b009a) (w 0xefa586c51f1345 0x17e447c487790ee 0xc2416c4b0f8abe 0x2c56200847e9623)))) (q (q (q (w 0x2c862a4843d0cb9 0x1984591c5c107a1 0x1804222864c9657 0x2ce62fc865a965b) (w 0xf4259ec4eb098d 0xcf44724b4181b2 0xd7c5754b4789a6 0x2d46168847e9697)) (q (w 0x1cb25adc37f0b59 0x4cc09b821704a6 0x15f25b0c72d0baa 0x33410d4b658a92) (w 0x223a5b7c133026e 0x176c5b7488f848e 0x258c3a34b6f8e5a 0x1d1e27e84f70ea6))) (q (q (w 0x85a493c0c1124d 0x4cc09b8281048e 0x79c12e872d0b9e 0x2dcc4dd872896e7) (w 0x159c4c749bb826a 0x1d1c594875296e7 0x91c140872909fa 0x1d3409889bb042e)) (q (w 0x97439685cf0266 0x2d843ab8137026a 0x2b5c08b847e8263 0x1d4c222821706be) (w 0x199c33887430eb6 0x1d5c09981370ce6 0x4c439685cf16c2 0x10ac58d898c8263)))))) (q (q (q (q (q (w 0x1cc209ac5df07b2 0xcfc24c41318262 0xcac2d188ba8e63 0x17a40984743948a) (w 0x1cee5b7873a8263 0x273a3a3c4dd130d 0x17ac115474d848e 0x4c4074873e8ea7)) (q (w 0x1d6e2f588bc8eaf 0x25ca4c3c03f0559 0xf5439d4973885a 0x26361b984968e77) (w 0x4c6098873b0e7d 0x21ca39dc0c110e5 0x1d5c07c473f819a 0x30450b805d0262))) (q (q (w 0x4dc2e787290436 0x1ca428081330e5a 0x4ce145849e8263 0x1b8209bc28b0271) (w 0xa2c37141398516 0x1b863338b54893f 0x24f2371c663161d 0x804507472989ba)) (q (w 0x2de18a80b68e5b 0x24423abc5dd150d 0x109c38749118a1a 0x24f627389ae8e1f) (w 0x288a3cbc5d90f2d 0x175445049af89ba 0x26ee28689c09143 0x286a45fc5d7117d)))) (q (q (q (w 0x175c52c49c18ba6 0x23b62cb88ec939f 0x1d9250bc5f71615 0x174c53747658bb2) (w 0x288e1758a849437 0x227219ac44b0669 0x17bc43b489d8bee 0x134c2dd84d690ef)) (q (w 0x135e2708a7a89a7 0x1f2a522c5ef1659 0x106c4e047cb8b9e 0x273e18189ce9383) (w 0xcd250dc41b1435 0x52c439433586aa 0x28d44de839694b3 0xd641a980611162))) (q (q (w 0x4c406782d905b6 0x100c20782e8937b 0x52c2ec84ae946b 0x140456f4a6f893a) (w 0x2a1626e8a6e94f7 0x1ebc578874d0f2d 0x173c10c474d89ea 0x28450e88b2950f)) (q (w 0x86c10b81cf045e 0x81445e822b02fe 0x22ce09881650bea 0x22cc0bf81ab042d) (w 0x86a459c165040a 0x1410288b30046 0x13842ec88b38302 0x143c0a5849d02ca))))) (q (q (q (q (w 0x148c2ad4adf89ae 0x4c437d850f0d7a 0x2c3e09c85ac9617 0xaec06d821f0d0a) (w 0xeec1df8af5057a 0x2c6e09885f1000a 0xdf42e9829d053e 0x2ca61be85d3072e)) (q (w 0x8aa596c1510435 0xc741e14b5582ca 0x2dbe1a882dc96c3 0x89a5bdc31b130d) (w 0x131a5bec22f0462 0x7440e788e791ce 0x2e0615d84c496ff 0xdec4d04b83893a))) (q (q (w 0x2ce25c2c3bb05b2 0x294259cc60f0cce 0x16541cc4a519012 0x165439c4b878b4e) (w 0x5400680d68e73 0x1afc372844e801b 0xa6429084aa81af 0xf425c4c5a70b2e)) (q (w 0x8aa5c5c5fb071a 0xe5a5c6c0db041a 0x15725c7c41b11c2 0xcb416e4b9183aa) (w 0x55a5c9c2b511a2 0x4b42434b958352 0x1eaa5cbc41906c2 0x202a5ccc5e50bd6)))) (q (q (q (w 0x1e6a5cdc4fb09ea 0x1eea5cec5e90bd6 0x7400f48b99172 0x1c8e39180190026) (w 0x11fa398c7310925 0x7542c14b9f8822 0x167457f4ba1839a 0xf4c3de4ba38b46)) (q (w 0x24ee137893a974b 0x15f42c181af1375 0x89c02480e0974f 0x14c1e44ba98452) (w 0x3b41c7405180a2 0xc2429188869757 0x2eb609884af095a 0x2ebe30384490c99))) (q (q (w 0x4c4224844b110d 0x2ece27a82d89763 0x2ed61b783690025 0x2ede3e385410c6d) (w 0x2ee624283030905 0x1eca4a0c1311281 0x4c44d447b38262 0x19de09886769353)) (q (w 0x19ea005c1310015 0x4c4458467b8262 0x1a1609886849163 0x1a0a33ec1310cf9) (w 0x4c436046838262 0x1b0e09886c28d83 0x1a0235ec1310d79 0x4c435c46818262))))))))) (q (q (q (q (q (q (q (q (w 0x64609881908d73 0x221a423c131108d 0x4c40fa48878262 0x27d609889f483eb) (w 0x2512572c13115c9 0x4c406f49458262 0x2afe0988abe81bf 0x23ca098c13115a1)) (q (w 0x1a0c360459f8b3e 0x156433e86fa91e7 0x255c45d8333057a 0x1fa40a5876895a3) (w 0x1c961b087249777 0x2ef60aa86830d59 0x1c325dfc35f0b05 0x1ff400e80130032))) (q (q (w 0x2f0e34282e89783 0x2f161a982b505b1 0x131a5e3c165127d 0x5945e4c22b0b52) (w 0x2d8618d8b609797 0x18e41e186110865 0x2f3e0a5821a979b 0x18da5b9cb7315a9)) (q (w 0x2f4630788f90b5e 0x2f4e2f285e71031 0x40a5eac3d70931 0x3e205ec0bd07f6) (w 0xf221fdc0eb00a2 0x2ef25ebc38f059e 0x2f6610b82190056 0x2f6e0e481bf0501)))) (q (q (q (w 0x1544326832d0af9 0xe6c10984b097bb 0x2f7e2e7829d09ea 0x179422582b50775) (w 0x21fe33d887e97c3 0x2f8e2e7814f042d 0x2f96221843f0dbd 0x15625f3c5ef1361)) (q (w 0x3344834be983a2 0xc5c2484907883e 0xa5c5e14beb8642 0x2fbe0ba84d897db) (w 0x145428d85dd0c71 0x12cc4c384b497e3 0x2fce2808772930f 0x145428d85df0c71))) (q (q (w 0x2fde12987ca97eb 0x6125fcc50309a1 0x16c2674bfb8296 0x2ff628c851709a2) (w 0x60a5ffc165044d 0x8145ff4c0182ca 0x2d5a601c5e717ff 0x13ac3b94b578182)) (q (w 0x210e3008842980b 0x1e92559cab30f49 0x1dcc034818302ca 0xbc417d82f70e46) (w 0x3016602820103ce 0x2d0a603c43d15dd 0x5844bf4c098a2e 0x139c3e1850b1762))))) (q (q (q (q (w 0x152c2f386010c9a 0x302c1eb8a7c9817 0x12542008629045e 0x149c1a8843d092e) (w 0x26142c1864d0a4a 0x20942a586011086 0xbec17b82f11812 0x1dcc40e85e709ce)) (q (w 0x2efa421c7df0b9a 0x255a4c2c4e70a96 0x17ec21e87ef06fa 0x261441286590cba) (w 0x2fc441088431782 0x146c0f387df04f6 0xbec17b82f10a2e 0x2024602881d04ee))) (q (q (w 0x12d2421c27f0ee6 0x178428c85150a0e 0x50c2738ab29817 0x12fc0f388431816) (w 0x1dcc4048c05103a 0x301629388869087 0x2aca606c0d30d95 0x1dcc27081e70296)) (q (w 0x1962421c78d1086 0x97c0984ab38bf2 0x1b0c2928a74981f 0x29440348bfa9823) (w 0xbdc17884db0a06 0x16bc25a4c1385f6 0x50c0a584d11012 0x30560c1818502b6)))) (q (q (q (w 0x14540f38bf300d2 0x204c3b982010e46 0xbdc17d85191086 0x305260bc51705e2) (w 0x305628c85150a2e 0x306625a89dd0965 0x66628c85150332 0x12d42d78bfd02e9)) (q (w 0x5fc46281431012 0x1dcc28a819f02b6 0xb5c3cb419f8a32 0x18e4410851f0b0a) (w 0x52c10b824704fe 0x6643d28a51040a 0x30540cf84d10b5e 0x305c40e8bf30ee6))) (q (q (w 0x145c28d81e70b9e 0x145417d82f705e2 0x67e42188130a32 0x14225f9c0c70fbd) (w 0x16b25fec5750946 0x1b0409c8683070a 0x85c128824b0d86 0x2ec260ac17900ce)) (q (w 0x28458d822904be 0x18043e1850b070a 0x2afc12f8832982f 0x189c1868c170262) (w 0x1f0c285821310ae 0x18042e782050bd6 0x306e09b85ac982f 0x92c42086bd070a)))))) (q (q (q (q (q (w 0x5140a48c170432 0xcd43008c15030a 0x2ff44048bf11042 0x1f0c285815d02c6) (w 0x8142f5877309b6 0x9846074bfd8b9e 0x89c5c681450292 0x142c5fe817f118a)) (q (w 0x17ac3b984db0f86 0x2b460d4bfd840a 0x98412f88410d7a 0x89c0a2814900c2) (w 0x8140bf81830456 0x303e1eb894a815b 0xb7447183510ffa 0x4dc05385ac982b))) (q (q (w 0x92c36086bd0d06 0x19c439821704a2 0x5740b18c1502f2 0x2fc44108601015a) (w 0x136415985090946 0x15d45fe8a7d0bfa 0xbdc178851703ce 0x1f0c28c850b05f6)) (q (w 0x17ac3b984db1026 0x1c8a5fec5cf040a 0x2ff440e82011826 0x9ec55987a5104a) (w 0x145c28d81e704fe 0x9dc17d82f705e2 0x1dcc0cf88431026 0x2ff632385ac8e47)))) (q (q (q (w 0x2bc21e80fb024d 0x17c406d8385077e 0x305615988e29827 0x208260bc0c10f95) (w 0x18040564c1b84a6 0x2acc5f888251042 0x52c404827f04f6 0x173c3d2817f0bd6)) (q (w 0x79c3b9872302b6 0x1f0c28585170a36 0x136c421881304ee 0x36c1df40ad833e) (w 0x9fe2fc8ad4833f 0x124a056c0ad0f19 0x21fc1e044398872 0x102c20e86de8e47))) (q (q (w 0x177c31b48438cfa 0x89a5f8c5150a36 0xe1c5d2459f8b3e 0x177c1c3803c974b) (w 0x3546064c1d8856 0x307e109839c981b 0x12b2610c3830775 0x12d2611c1b1036e)) (q (w 0x1a1436c4c258bc2 0x29be14e8a6e984f 0x2562440c67b1101 0x25724acc2c301ba) (w 0x10f43f787a502ca 0x146c32c865d0bf6 0x10243124c298a2e 0x3a41e44c2b8c06))))) (q (q (q (q (w 0x30be063887e985b 0x85a02bc05b00ad 0x153c4434c318286 0x30d630086269867) (w 0x11fa61bc1430429 0x30ee1af8c39888a 0x30f62918521110d 0x208261fc055059d)) (q (w 0xec0ac4c419142 0x12bc56684aa9887 0x31161038216959b 0x311e22385550c99) (w 0x312614e84091501 0x1322625c6810de1 0xb0c3a34c4d9352 0x8342d642c382ce))) (q (q (w 0x31460848398989f 0x19f2629c1d30305 0x18fa62ac6bd02c6 0x9bc6044c578bba) (w 0xf7c3124c098cda 0x92c3134c598c06 0x10ac5f84c5b8c0a 0x31762a986bc97e3)) (q (w 0x86420082470785 0x6bc2be4c5f8732 0x103c4434c618b06 0x319615e867c98c7) (w 0x121a633c40f090d 0x31ae1ae8c69882e 0x15f246ac40111a9 0x31b629286250606)))) (q (q (q (w 0x31be196833105b1 0x60c06e80250cf9 0x7541128b8d02fe 0x1afc37c855917d2) (w 0x2fa63e1850b0dbe 0x17245c7c37d171d 0x31ce2da887498e3 0x317a63ac247182d)) (q (w 0x8142e7851506fa 0x31de3e5878c98bf 0x91c31c85af18e5 0x33462f87ef18ee) (w 0x19cc5f887df0f4a 0x2fc63c685150a36 0x31c5f08a171785 0xf643ef837d0812))) (q (q (w 0x317e10287c30a16 0x2104099825f17fd 0x31c2d68a170d06 0x17943e1850b06fa) (w 0x52c01582050b9e 0x1b7c5ff813698e7 0x2c6c5f083df128a 0x17841d4837b0b5a)) (q (w 0x52c4048c730fbe 0x173c2f287c30a16 0x30420082050c02 0xac62f87730056) (w 0x189c10b81b5061a 0x173c30086290f96 0x1e345f88821040a 0x2fc441082530f4a))))))) (q (q (q (q (q (q (w 0x1bc5eb4b1b8f1a 0xfec33a80f906f2 0x100406084930922 0xbc43a886290f96) (w 0x94c1eb85cf05ee 0x2c6c3f7845d01d2 0x2fc441086010f4a 0x18a23a8c7fd0f1a)) (q (w 0x241a424c5c91092 0x30243fe49078b9e 0x30ea3a8c751104a 0x168426347fd8802) (w 0x2fc62a5833b1637 0x296460981490261 0x1f0c285810f10e6 0x97c12e82050bd2))) (q (q (w 0x27642424c0984c2 0x142c12786c31812 0x1e343a884450f86 0x2766412826104be) (w 0x58c1c2802111e5 0x8ac1df86cb049e 0x276406c80e301ce 0x11142f487c30a16)) (q (w 0x97c3c682050ea2 0x211a010c82504c2 0x51409886bd01b6 0x1f2c10b802b0296) (w 0x11142f487c30a16 0x97c10285cf0ea2 0x1a416e46cb84c2 0x20743388c4091e7)))) (q (q (q (w 0x1b2c12380210502 0x1d4441280ad04ba 0x4443e540218f1a 0x100431f82470d97) (w 0x145428d8c3b15ae 0x11fa4ecc751088a 0xd640a488091466 0x20745f48ad10a06)) (q (w 0x134c26c85af13b2 0x204c06d82b30666 0x20840ad815d1176 0x194c5f38bff0452) (w 0x844ad88bd1076 0x146428b87a5040a 0x209422285e90f86 0x1dcc3c685cf0ea2))) (q (q (w 0x22ee2d784d88043 0x50c0a58c0b1011 0x2f4412382170866 0x145c333827f0502) (w 0x2b428a82fb05e2 0x1dcc2e7875108ea 0x2b4606e867c93b3 0x1d425f3cbbf0ea1)) (q (w 0x27cc3144be98832 0x3743428be908fe 0x1f0c2858b8d113a 0x13624f9c7510bd2) (w 0x5e440985f9182a 0x5244f9815b02ca 0x8428c8517042e 0x1e342e787a5040a))))) (q (q (q (q (w 0x75c5f349f38ea2 0x190c28589f503d6 0x94c4f94be78042 0x27d455f4be98f1a) (w 0x132c2d081d71813 0x2e3411583b90992 0x204c5ff816512b2 0x11e433085710bf2)) (q (w 0x146c5f4843d0886 0x17a43e1850b0a2e 0x1e342e782050c86 0x2fa63a880210f4a) (w 0x9445f384bd0d85 0x10141ab82e90496 0x120c2428bb913e6 0x8142f487c30a16))) (q (q (w 0x12f63a8878d0f4a 0x16840eb89191811 0x8ac1dc84c90996 0x2ffc0b28959171a) (w 0x110c33085f91026 0x20845f484bd087a 0x146c40e826f13b2 0x17a43e1850b0a2e)) (q (w 0x173c3b982050c86 0x843d287510f1a 0x2acc6148812897b 0x145c28d826f0cd6) (w 0x12f401087730bd2 0x12f60b689588043 0x27660e981d7098d 0x3e433e83d517e5)))) (q (q (q (w 0x3043e1805d00c2 0x2ea4005869893e7 0xacc02e8a8a8d33 0x17841e680f90976) (w 0x3343ef838707aa 0x1fbc06085190a2a 0x27cc6004a8b8042 0x9842ba86bd03ea)) (q (w 0x2094409850704be 0x16bc2fd85fd0332 0x1e343b9850b1516 0x1f7a0ccc0210fde) (w 0xa541ca84bb0bc2 0xd84034847f05be 0x1d4428c85150332 0x52c0a288090ee6))) (q (q (w 0x3a410b81430292 0x1e342e782050f96 0x1dcc01087ef0f4a 0x207428188088333) (w 0xacc16d88e3053a 0x204c2fe84d909a2 0x146428b815b02ca 0x209601087ef0ea2)) (q (w 0xacc28189171039 0x17f426c84d11012 0x56c409814b02f2 0x81445e8bff042e) (w 0x1d4428c85170bd6 0x1e942e780210fde 0x6663c687730332 0x52c14e87391339)))))) (q (q (q (q (q (w 0x245e14f839c8e73 0x10cc1298c571041 0x145417d82f10a36 0x2024123875108ea) (w 0x104c23f42f18296 0x20744cec35f1013 0x97414088210ce2 0x1d440cc8247015a)) (q (w 0x2b63c68205122a 0x26f41ca82d708fd 0x17f426c88730566 0x56c412881302f2) (w 0x145c05688bd17fe 0x1fbc3e185190a16 0x1d443d285eb0042 0x22ca056c78d0b9e))) (q (q (w 0x2bba285c14b093a 0x177c31f881d0802 0x145428d8bf50ce2 0x6641238c1b0ea2) (w 0x1dcc05687df0f1a 0x66614e8870815b 0x33443982f10431 0x17343c687a5040a)) (q (w 0xb3a178c7730722 0xf2c2fe82f707f6 0x1f7c1c383d50792 0x843f7843d05e2) (w 0x15409242f7815a 0xbdc0698c0d0206 0xbc43ef83d50792 0x843f782fb0346)))) (q (q (q (w 0x1fbc07480ad087a 0x33c33e40218042 0x68e0a18872815b 0x863b985010041) (w 0xbc619b832d0b05 0xe5a17bc0dd0d09 0x16b2151c2a3147a 0xccc1f542fb87c6)) (q (w 0xe6a28ac44b0776 0x17341be8517853a 0x146e2d0864e8a33 0x1d462e6840914f1) (w 0x5c228bc5cd0a2d 0x1dce0c08185039a 0x2ce23c6c04d0301 0x17a45d747a584de))) (q (q (w 0x60c0c381708f87 0x1f7e3b98b9502ae 0xa023f7c57d1035 0x18342d6481383ce) (w 0x207614b82e88c1b 0x20860c08b950305 0x221a412cb650cb9 0xa1c1f58a370666)) (q (w 0x18045c782e890e3 0x22ce2e684490896 0x21c24dec5cd0cf1 0x21c61f5895b03ae) (w 0x1adc34280db0fbd 0xaec20582e90d5e 0x12c18382b505a6 0x17a41dd8835000a))))) (q (q (q (q (w 0x2f0a3efc29f06fa 0xe6a4f9c29f056a 0xdf42e683990fbe 0x221a28cc78b0a32) (w 0x210a160c2c102c2 0x1415a87df8196 0x28f60118a4e9087 0x28400280cb10fd)) (q (w 0xdf42f483bb0096 0xac0c24a4f906a 0x14442d64a8b8046 0xccc2be4ab38a26) (w 0x12c43f4b398656 0x20d41be85e90776 0x7a435e4b65800a 0x27cc111889283d3))) (q (q (w 0x1ab414e82971042 0x17a41dd804b0d06 0x30ba5c7c83506fa 0x6ac10a4b95819e) (w 0x181c1744baf828a 0x2f9e32986510666 0x21fa5f4c1af0309 0x97c449487f800a)) (q (w 0x52c0a2884113e6 0x12c10280db10e6 0xc1c41a85e90776 0xdf42e683990736) (w 0xeec1698b8e9127 0x14016837d0bd2 0x1dec41a80a10f16 0x12c4214b8f8a32)))) (q (q (q (w 0x1e2c1be85e90776 0x2e3c1cb88350142 0x210e1be85cd0a32 0x1d9410a81b70a61) (w 0x5244494b8f8296 0x1e9a5f9c8731127 0x1af239ac79f0e6a 0x248c3288137045e)) (q (w 0x177431d85ff0b5a 0x91c39a82bb0f3e 0x86c10c814b028a 0x19cc1dd8b650412) (w 0xdf42e683990802 0x5c25fac5e9146e 0x1ae439a86b10676 0x81c12381ab039a))) (q (q (w 0x8540c281810b4a 0x52415280270436 0xeec0258a3717ea 0x10041cd88350bd2) (w 0x5c61be85cd0732 0x8144398ab31125 0xdf42f485cd02e2 0xa743a64171800a)) (q (w 0x1d3612f8ae68e6b 0x224e10281451081 0x5c642180cd02e1 0x1fec0028bf30f39) (w 0x224e0a5889297eb 0x210c0b880cd17e9 0x1024125887082e3 0xeec10482190f52)))))))) (q (q (q (q (q (q (q (w 0xe641cd83070bd2 0x207a438c37d0b9a 0xb025fac50f07d6 0x1af435987730816) (w 0x61410381cd175e 0x524013821b0302 0x20d42f483bb0096 0x17341cc839b060e)) (q (w 0x51443841cd86fa 0x7345b282090436 0x17a45fa80050b9a 0xeec0258005172a) (w 0x7362f4883506fa 0x2fd40e680cd17e5 0x142f481711086 0x1824117865082e3))) (q (q (w 0xdf44668842839b 0x7542c0417182e2 0x237a160c1eb0306 0x1ace281855f0942) (w 0xc1c002840b13e5 0x12c2e683990736 0x20d41be85e90776 0x21c636d81329087)) (q (w 0x183246fc2b50576 0x183615a88df0db6 0x18325b2c1330b59 0x52c49a840b0492) (w 0x210c104821b0432 0xe641cd8307000a 0xdf42f483bb0b9a 0x5c60b885190f46)))) (q (q (q (w 0x102e0f881eb0d79 0x31120f4c1ef03d1 0x28443f41ef8496 0x210e1dd804b0c1b) (w 0xbea0b8ca4f02e1 0x52c18389f30266 0x2acc43983990736 0x17342f4837d040a)) (q (w 0x8cc37542fb8576 0x18d425d423387c6 0x52443943e38bba 0x1a0c17d4635819e) (w 0x36c00280cd0c6a 0x2acc3ef4a4f81ba 0x5fc1698221072e 0x29943ef4b95830a))) (q (q (w 0x16b25d7c29d15e2 0x46a5f9c227046e 0x8842d6812f0472 0xb4c16888210122) (w 0x62c03c87df072e 0x55c0d881b3030e 0x1a9434e8691172a 0x1434186ad0cfa)) (q (w 0x6b4097811a80f3 0x182c35e81e90356 0x57411085ad0472 0xb4c14b89f31042) (w 0x1e43c587df072e 0x173415a82bb0266 0x17a41dd8a4f0a32 0x19f4352869d06fa))))) (q (q (q (q (w 0x1406d86830d5a 0x1e60b8883501ba 0x2461be82b5175d 0x1e20c5c5a50c49) (w 0x36c00285cd0122 0xeec527851901ba 0x5c441a837d0bd2 0xeec52785190196)) (q (w 0xdf42f48171106a 0x1e443ca878e80f3 0x1e2048c7930f0e 0x2d441dd41718826) (w 0xdf42f485cd072e 0x1b8a03cc17100f2 0x5c63c4878f04de 0x8741238c371331))) (q (q (w 0x10c16e41ab8a6a 0xa5c15e89f2835b 0x8e6023878c83d3 0xf0402480430301) (w 0x6ac3cf42398472 0xa543d487a70ce2 0x3341cc839b0802 0x19f4379451986fa)) (q (w 0x28cc1528209171e 0x52c1cc839b0436 0x14640a58239019a 0x17341be80050bd2) (w 0x182e18485848a33 0xde25d80370385 0x70e4d9860b05d1 0x183c3cf85dd0c75)))) (q (q (q (w 0x81c4d484c68c17 0x5240a285a90412 0x152410a82190f42 0x27a432e82470bf2) (w 0x144e987ab0c16 0x182e20087a9087a 0x1a4633386731005 0x1a44415866d1001)) (q (w 0x1e8c1be83990c16 0x17a42e688cd019a 0xb72305c07906fa 0x82434281e900c2) (w 0x19142a581370b5a 0x12541a8829f174e 0x1fec345857c8d3b 0x1e72345c50d0a1e))) (q (q (w 0x1a2c17486df0d3a 0x111421e800506fa 0x852345c44b0892 0x1e7234ec145049e) (w 0x1004183868b0ce6 0x17a42e683990736 0x182c03c844506fa 0x14663d480cd0a32)) (q (w 0x2444305c2090d09 0xe6c3b2821b054a 0x1c8a345c14b0732 0x1a2c15282090662) (w 0x141be839b0436 0x52c11c80cd0296 0xdf42f485cd0a32 0x36c05742a580f2)))))) (q (q (q (q (q (w 0xcdc2658132815f 0xbec174815d0b5a 0x1a1444981310dd2 0x434057800b0d06) (w 0x17a455986350492 0x81410c83e5142e 0x17341cc839b060e 0xbee439814506fa)) (q (w 0x5945ff864b0995 0x5943238b0e8a33 0xbea345c22b0452 0xa9403c8005019a) (w 0xbec0a5873e85f7 0x157c5fc42a5854a 0xb6a17dc5f90942 0xa92352c2bd00c2))) (q (q (w 0x132a152c37d126a 0x19bc3c746e982ca 0x152c5b247238f0a 0x6d40c2473f8c8a) (w 0xcb40d683c08f1b 0x1241e041ad8662 0x1ab415e80611042 0x27ce00081ad0db6)) (q (w 0x1f7a519c2a50ef5 0x1435287df818a 0x293e20983968d4b 0x1e243e985490dd1) (w 0x24ec13785f90cba 0x2ff2587c6730c1e 0x8341e0822911be 0x112c174868501b6)))) (q (q (q (w 0x27cc14f8b0f0f26 0x142f487850f16 0xe6c18383e5087a 0x27ce1be85cd0732) (w 0x270a5a8c5030965 0x9c0c049c381b6 0x2d965c68685005e 0x1e3a4f9c9f30f21)) (q (w 0x1e1c3c9878905f6 0xf040238820972b 0x1aa433d80dd02c6 0x16a4515865c975f) (w 0x59437484c90a92 0x2fe61ed80f897eb 0x16025fec41d01ad 0x1af45ca840b0f1a))) (q (q (w 0x82c0ad815d1722 0x4e435385ad1042 0xb4c342867d0cee 0xb9c1f382bd05a2) (w 0x2ebc37286f9089e 0xb4062800506fa 0x16061be83b912ce 0x55c0d981b10235)) (q (w 0x4bc0b8840b02fe 0x82c110882100d2 0xb9c1f383e90b5a 0x1b9409c86a7089e) (w 0x1a1433e86770d46 0x2fd405080dd175e 0x141be85810782 0x1a440168395087a))))) (q (q (q (q (w 0x2c3c5fc412f8f26 0xf0406c8b9300ba 0xe443c9812f0662 0x30421e837d0762) (w 0x5c62508b50825f 0x1e241e7878f0bba 0x8413441b38f0e 0x69601081a484d3)) (q (w 0x217a1f4c0211135 0x8445a444f8042 0x151e01085468b03 0x266a351c021131d) (w 0x84009478d8042 0x217e010888c8027 0x62446c0211359 0x8400e40198042))) (q (q (w 0x1efe01087be803b 0x2a6a32ac0210ca9 0x844c4489b8042 0x8f6010823c916b) (w 0x2dca4c4c0211769 0x3140f440218042 0x4bc00284490f16 0x7a62e685e913e6)) (q (w 0x1e2c1ef800517f9 0x1e44f9812f072e 0x17341be8a330bd2 0x4bc63782a50c36) (w 0x17a403c82a513e6 0x4be2e6861b1466 0xdf41cb878b0d49 0xa9451989f30b9a)))) (q (q (q (w 0x1e4097844b0c36 0x1cfc105840a8d4b 0xc04184857d0b0a 0x1a0c3c581b305d2) (w 0x28406e86850cfa 0xa5401681e90782 0x17a42e6837d0d4a 0xa9451989f3000a)) (q (w 0x4bc22584490c36 0x1e2c40e41e980f2 0x1124152800516ca 0x256403c812f0896) (w 0x17a451981e902ca 0xe5c3c587de8d4b 0x7a40b289590d4a 0xdf44f9812f0896))) (q (q (w 0xa9403c85e90b9a 0x4be30d8a33000a 0x1e220f4c20b17e5 0xa94352c7930f4a) (w 0x1e40978445087a 0x16a40eb82268f4b 0x59437484c90ab6 0x10fc221881c8ab7)) (q (w 0x25645b28079025e 0x28cc0b280050bd2 0x143c15d86e8903b 0x28cc2f487a5103a) (w 0x4bc2e6837d149e 0x1e964fc881e825f 0x1d2a40ec1b502ad 0x1d243ae875505f6))))))) (q (q (q (q (q (q (w 0x7ac2c2498f827a 0xf024cdc57d0aba 0xdf44d6c0dd057a 0x6dc2974a4f8bd2) (w 0x1d462e686250ea2 0x102c4cd881d02fd 0x88441082d70ea2 0x82c03c83e7054a)) (q (w 0x18b40da8be88443 0x20840ae86c104aa 0x82c11083c105a6 0xba435383e70b5a) (w 0x1a0c37b88b30272 0x293c342867d0cee 0x2ebc37c80790b9a 0x17a41be8005054a))) (q (q (w 0x9bc3368a3e8443 0x2fe43c987890f1e 0xbc4500840a8c5b 0x3645c9805d0c5a) (w 0x112c0d683c10cfa 0xe4406282210662 0x17a42e6837d0762 0x1e421e8005054a)) (q (w 0xb41ca8a330182 0x1e441ca85cd13f2 0x2c2414b812f054a 0x4bc152879106fa) (w 0x88630289fa835b 0x2804113854f04c9 0x132419b85a90ab6 0x1b1c15d81650dd2)))) (q (q (q (w 0x1a144598baf0df2 0x1451e841f00f2 0x5945c68959054a 0xdf42f48a33035a) (w 0x1e44152878b0b9a 0x257c097c12f054a 0x156e0098718835b 0x6b4519867913e5)) (q (w 0xa9403c85cd06fa 0xdf4578812f825e 0x35a316c41f035b 0x3141cc4679928a) (w 0x51c1308bb08ea3 0x58c11c820b044a 0x6b20a3c0dd142e 0x2c3c3c9481d8826))) (q (q (w 0x1e421e85e90f22 0x18b440e87851466 0x51c3ef42a5854a 0x18b614e812e828f) (w 0x6b400285e9028d 0xe6c03c82a50896 0x4bc519837d0c5a 0x1e60d6841d0b9a)) (q (w 0x51e009801d0e11 0x1c2a0d6c01d0df9 0xa96009801d0032 0x1e4316c29d14c9) (w 0x1d7a03cc5cd025e 0x81450b412f819a 0x7400c855a8fbf 0xdf409783988ab7))))) (q (q (q (q (w 0x1b72097c0790b9a 0x2c5a40ec013003a 0x904095427384e6 0x85a043c0e7010e) (w 0x1b0c09c42418b4a 0x4c00c81ac9167 0x1306260816e835b 0x4aa4acc2410c51)) (q (w 0x17e4138865d03c6 0x1972138c78d034a 0x2c64138495f8a92 0x27ce20f812e84e3) (w 0x1d824fdc0790ebd 0x13042d64a3380f2 0x16b425381548983 0x1a1433b86eb0d4e))) (q (q (w 0x924086824f015e 0x21cc10c839b005e 0x81400280cd083e 0xdf44fd8a330fbe) (w 0xf7c03c85e90b9a 0x8cc2d6410d825e 0x8645968685094e 0xfb2097c39b0436)) (q (w 0x177443442338c06 0x1bae06689fa894f 0xbc0d8812f1779 0x21cc10c83990736) (w 0x8143ef883501b6 0xdf437589f31466 0x43403c85e90b9a 0x2072086c00513f6)))) (q (q (q (w 0x640a3412f8032 0x1bae5ef8a46828f 0x2e344e181d302dd 0x191c13084c0903b) (w 0x4aa260c2290456 0x8c16d486984ba 0x2fb24f9c29f0736 0x1adc0b74a4f853e)) (q (w 0x2a6e1428a4e94cb 0xb6a584c5530c9d 0x2c3e15e83c10086 0x98a58bc5530afd) (w 0x2f8a5a8c6b90d8e 0x24442d6813917be 0x74c323825f0d72 0x8ac11486b10d6e))) (q (q (w 0xdf41dc82bb0982 0x1410285e90b9a 0xc0c16c44c18896 0x1a1452782e90607) (w 0x13041e089f301b6 0xdf43ef80790bd2 0x27ec2e68a33000a 0x1306086844b0892)) (q (w 0x19f435e826117cd 0x73401781b10d0a 0xe5418380df0436 0x234441a80db10f2) (w 0x1f7c10285e90982 0x4342e6800506fa 0xdf44658a3313f6 0xa0206fc9fb0b9a)))))) (q (q (q (q (q (w 0x1e43b8410d9136 0x126c26a407981be 0xe562b4858c81bf 0xb62260ca651469) (w 0x19bc48e46b7860a 0x20d647589008fbf 0x2bc243cc67d17c9 0x281458b48cb8826)) (q (w 0x23ae0d4857e91a3 0x153e2a7816b098d 0x1c62480c5251809 0x26543c6491181c6) (w 0x26561f784328f1b 0x27ce212842d0ab5 0x2f0a4fdc29515a5 0x16ec25c4a33857a))) (q (q (w 0x102444345bb8b5e 0x74c4fa4a4f8836 0x14ba5b9c22b14cb 0xdb424c4b919896) (w 0x2e561a882d89727 0x51a416c5ef1059 0x12e25d7c46908e2 0x52444944b98286)) (q (w 0x17bc28c83ba9127 0x2ed61b089788a33 0x2ef624e814b0959 0x196c5efc6e104d1) (w 0x19641a589aa97c7 0x275442f46598c1e 0x22340fb81fd0c26 0x1b0c34549ab8502)))) (q (q (q (w 0x2f9e1f7855a93ab 0x223e10a888f0ec9 0x2c4a5c0c5f31701 0x14f41344b138bb6) (w 0x2fb60e0815897d3 0x2fa63718be910f5 0x2774156825916c1 0x140c25984b5007e)) (q (w 0xfe25085dd0a6a 0x27763b584f70fed 0x13dc3a485dd16e1 0x136c09d81410e56) (w 0x1de427e882896e3 0x9fe2b6827e97e7 0x15b63c784fd0ebd 0x29ec3ba803f0ed9))) (q (q (w 0xe4428084fb09ea 0x14045764bf580f2 0x2fd45fec67117f3 0x8144894bf580f2) (w 0x2ffe27480789227 0x1a8c12c826904fd 0x13f45b8875484ff 0x3016227810c96e3)) (q (w 0x1e23abc7571135 0x15844f34c098a02 0x14f40d24c0b8abe 0x7ee0fd8930981b) (w 0x12d2498c4e11441 0x12d2510cc190382 0x31320ddcc190376 0x304e2d48209040e))))) (q (q (q (q (w 0x306260ac50315e5 0x85a60dc6370b7e 0xc5c3e34c299126 0x1844714c2f8c6e) (w 0x30ce2a68c32986f 0x60a620c145042d 0xe44ed4c4580c2 0x276e2328b8a8073)) (q (w 0x2e225c5c3d31839 0x19b449d4b8989e2 0x2e362fb8b8c9277 0x231a60ec5e507d5) (w 0x17dc4e148c78b92 0x22c614488b09387 0x2e0a596c5d91659 0x13ac6004b838be6))) (q (q (w 0x29be27c8a6e9803 0x1ba20d9c61b0365 0x175448c46e98bea 0x2be10680ae9233) (w 0x3122623c5ed188d 0x17444a84c498bae 0x26b62fb89ac92a3 0x23ba2a7c5f50a9d)) (q (w 0x17542b848ef8ba6 0x19fe2ed867e8ae3 0x167a4aec5f312b9 0x17dc25e459f8be2) (w 0xa2e14588de897b 0x240200ac015010d 0x143461e40878a1a 0x24062f68bf091bf)))) (q (q (q (w 0x2ca25f8c50f1865 0x17243144b298c02 0x5ae0b58b7e9867 0x2072151c5d70545) (w 0x13845de481d800e 0x1926324873e96ff 0x2eb20e1c2850385 0x17bc57242859426)) (q (w 0x4c62fb81308e7f 0x2e0a55fc5d5157d 0xe1405744df89be 0x241e1298906815f) (w 0x52145c5110515 0x17d40b5401585ea 0x20762fb881c82d7 0x70a572c5d916fd))) (q (q (w 0x19c5e141c39372 0x184c60649b986b6 0x300a5bfc63b0786 0x26e416d4b8384ba) (w 0x21ea4dcc4ff05b2 0x76417d49e393c6 0x2260448174975b 0x1fe25dec4710ab5)) (q (w 0x1dd2606c76b09d6 0x1ffa61ec4e309d6 0x1db2625c76b09fa 0x2062626c50109ea) (w 0x1caa62bc77909d6 0xc4c1564b7196e2 0x109422b8492855b 0x30540e08c1898bf)))))))))) (q (q (q (q (q (w 0x13d43a441c18942 0x1d54277874898e7 0x1e3c271878898ef 0x2446073891098f3) (w 0x221a447c14b111d 0x2dc4254c7b8f86 0x31fe1b4849098fb 0x3206213842f025d)) (q (w 0x1a9621e84450d49 0x217a641c27f10c5 0x214242fc28103ee 0x1f162ef860f0f8a) (w 0x21fa642c1f90501 0x13dc3b24c878472 0x322e040812a9913 0x10b44524c8d88c2))) (q (q (w 0xcfc04d4c8f884a 0x12ea648c0810256 0x324e2ef853f0552 0x2aee55d833d09b1) (w 0x26d622483831369 0x3256124824f0d81 0x320c4f4842f175d 0x1ccc3d589d30bf2)) (q (w 0x81c10c49e98bbe 0x2f3e2ec8bce992f 0x111461d811715ad 0x8ac02683bc9933) (w 0xb6a026c5f701ba 0xd0426c4c9b8566 0x327e27d857c993b 0xa32650c35b0b05)))) (q (q (q (w 0xaa417e8019003a 0xa645194ca38556 0x2982519c2df05ba 0xef443b88470666) (w 0x1b341534a618bde 0xefc0eb883a994b 0x21de2f78a6110ee 0x8140a581450261)) (q (w 0x10bc2ad4a61800a 0xe0c1df4ca7884e 0x210c43b4ca98892 0x17bc00284490706) (w 0x160c2948c5c9087 0x1b7c205835b0b0a 0x67e1c2819e8a53 0x2ee424289c7145d))) (q (q (w 0x3176087899e945f 0x32ae130815d1179 0x37433e8c5d145d 0x324102844510ee) (w 0x1ec04b48778186 0x17fc4918a60812f 0x10f431d8149033e 0x2c9412382490dba)) (q (w 0x1b9c43987cb0ce6 0x248e38487050e06 0xde403ec07d0129 0x1ef4351827b0072) (w 0x18441c4863b176e 0x126439880b70032 0x3cc49180170ce6 0xf6421585e90bbe))))) (w 0xe606a80d30182 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,118761685418120),(5,1805979735667294212),(6,14228299911),(9,119860593524869),(10,14899863687),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(16,77078356160951919157158050),(25,7674764365755724210318),(26,73752444949314401467441285),(27,9003074083391570215053),(28,628950013370514387348786700341),(30,9003002018649834406021),(31,9445872508951670333652),(38,423386197420032007),(39,8191327261155854041236),(40,999917878961578119),(43,9076770979996205637767),(60,6980034645),(62,6494042123604541374599),(67,309519165997544756919495245870),(68,113810661826694),(69,9076798003793396162710),(72,8117134914162489327668),(73,1108005919353659542),(75,936828446482432135),(86,119989023840511190087385094),(87,391843405895991315),(89,680108418610380838),(91,9445872495206566863053),(93,1466523),(94,14161494171),(107,311992929976338370547801489474),(111,9076843046385531273315),(134,9445818437715709345954),(151,119860593524776),(152,1182075622925584638699248678375628351238979588),(153,222108194734179),(154,9445872500154369015956),(155,218259904036963),(156,224307217989731),(163,119860593524790),(169,10773132750418941878276),(170,10773348923201055662084),(171,10773348927599370608644),(172,11544076420),(181,468430989786751023),(183,10847144907794660253702),(184,9003096605238333579460),(186,11678310534),(197,563013732344234035),(200,1806001728584532012),(204,4280113054992904642596),(207,531476438915145747),(209,90713400713236),(210,102266259734690),(213,633901773564567414845756317716),(214,1135026966690889852),(217,9334935268403494813748),(221,9003074085041039229105),(222,1153061707440685264),(224,73753367390112978573238461),(225,1010193228048634083570570797104),(226,9003056068993060733060),(230,572022030170824763),(239,572025879736934494),(241,131957436235919),(244,35667591764654508688728102),(247,563013729055580196),(250,33853833920188962826453008),(253,1085481871150817416),(263,12483715218),(266,32988905898004),(270,9445872508951536042172),(272,37783285817029995511898167),(274,34088551759894),(278,531454996156563478),(281,4612109407376003186714),(284,35667148993257142550298631),(286,633901773896676362166604251298),(287,46733271162933),(288,554006529867948068),(289,1144046262788087982),(290,9445881518899099820187),(308,140200551743650),(312,77380661375799826956173462),(313,1153061708514443439),(319,1148557008704086178),(321,80273342496835),(322,157909795706376601273423300837851877720100),(325,3689794720588882346055),(326,887298196832829572),(327,896305396087570564),(328,950348591616016516),(329,124804368744580),(337,3837377684775725842509),(338,1035947774888738918),(339,11953940565911115702276),(342,116562259910788),(343,125358017388676),(344,125358554259588),(352,34156139369251540314693640),(353,463926292795170823),(354,12027736550504854511622),(356,999917878962151559),(358,117661570228358),(359,126457663250566),(369,609136020754362200886062203014),(370,1044961021792911492),(372,15053020595190753755202),(374,923326993851793540),(376,508963938873499696),(377,932334193106534532),(379,123615875086332472095555588),(380,986377388634980484),(381,1148550411634647206),(382,119860593524899),(385,468425493705179204),(410,69826572378191),(412,9445872513898734330044),(413,572024230469492830),(455,69823657410009289765077124),(458,77380144848943670346776751),(462,50583239688212),(467,990910679573102740),(471,633901773527669425848832401556),(478,51682885550102),(481,1153060608667254972),(484,999917878962077846),(487,1067421288924741684),(497,76473007717346079250292900),(498,522469789684899860),(500,9445746394416664862917),(501,572025880072536158),(509,999917878961668231),(510,139105066508434),(511,9335052421375286984858),(517,14610330271413866733609),(538,138553499295956),(540,633901470742785174534197248204),(541,9076798003793396162695),(551,12819202210),(569,9371954918370892693659),(591,216060880781411),(595,9408979014206778736828),(603,1062977070777794724),(604,9003056068993060732965),(606,468430991934283783),(608,144296673199048180279921125094338419023878),(614,131407277514886),(617,1071984270166769830),(619,495452590638030889),(623,60480052568151),(645,2353021988747794063949504964796454),(650,4686036009552672604239),(651,55531042127892),(652,2576123542324983460817662684602409),(653,572022031244877886),(660,65799361937179488720926154768555393065),(663,13429734148748914294828),(664,13429788193594314162220),(665,13429788191944442740780),(673,1080994217999302828),(674,1135039063399170220),(675,633901471333153050184327495884),(679,4169432591651031146543),(684,13503521126143398363182),(685,119860593524788),(686,13503584176538181550126),(694,16106987572),(696,563000534513369133),(697,1144046262788145326),(704,623995533130310267332200071364),(719,572008833883758630),(733,1112516666678870180),(773,15089733919010300411908),(774,243207025671061508),(779,1148555905367113890),(780,1144052860663316666),(783,309522188570411273565680205885),(790,522476387627212885),(794,382836208453361669),(798,9408812373322977894598),(800,35667149065308140458000406),(804,8194407951708271570803958917775410),(809,69826371108926),(810,9408947495606255190178),(812,9445881522749001294014),(814,1153061708313116862),(815,1135032458745126981),(827,1751936540138848260),(828,17614218290707897049534109230584750124),(829,1769950938648330244),(830,1787965337157812228),(831,414377898519330836),(832,1751958533056086060),(833,1823994134176776196),(834,1842008532686258180),(835,35062833733974059618172948),(837,555361926703016223458371766580423472521238),(839,3350797),(840,141304223744096),(843,3252503),(844,2393537278867217863065048172249092),(845,3350807),(846,29140078370836),(848,3350811),(849,139100905914530),(850,9334511921791714910260),(852,3219749),(853,3252517),(855,3350821),(857,1148550411634647238),(859,490949539155984452),(860,1769972931565568044),(861,14352044320389790793794),(862,1783483730447679532),(863,14499618272979467206722),(864,1819512527466643500),(865,1842030525603495980),(866,35062833733974056664997893),(869,418867754385711137),(871,3252549),(872,3318085),(875,3252551),(877,14942340130748496445506),(878,80273342496808),(879,14610298737421724516418),(880,140204712960173),(881,1148557009375518910),(883,80273342496875),(884,4058752127206894788649),(885,309517654655852341341196943413),(886,1026900988382969956),(887,954843394345042004),(894,1134987379439861884),(897,1143994578694602878),(898,1080944183911415920),(899,963850593599782998),(900,80273342496822),(901,1035908187637710950),(902,1008886589873487968),(903,9445872508950864920789),(907,9003042551046480740485),(908,80273342496820),(913,1157564199972110388),(914,1134986279256858705),(916,60480052568102),(918,140203907317905),(920,1153045214430691535),(922,77380586962747861326274601),(924,454910295165706260),(925,81917307691044),(927,172882219891445379294602827415091591757868),(929,38387748641262869798314016),(931,56631627399206),(934,572022030170808375),(936,522468140014780435),(937,30239925518358),(939,77380587593330981109899426),(941,34088551882790),(946,3984965149811403989012),(953,727940178934492589958258294790),(959,4645206653715735568190285802274876),(966,77380661402831873436385442),(970,1148557009375502556),(971,3984965149812410720297),(978,138546250604636),(983,3837377668281373466665),(985,19275956037725488262696618095085256710),(987,4612194980714644938793),(989,563017031214735420),(990,9335065929974743187652),(991,1148541615004549255),(992,1148557009039925461),(993,69826371084375),(994,9445881522747256512685),(995,633901773896676373164203933900),(997,32989040254996),(999,117107988676648),(1001,126449676247092),(1007,9335178533710396661980),(1015,8854932610720404930640),(1022,995365344221339735),(1028,53332622876752),(1033,140750240579633),(1038,10847144930335655264275),(1040,722988418703555085364703068164),(1042,633902377326325248144136011856),(1046,572013783833829458),(1047,4353868498393568501830),(1048,463924093772251215),(1049,572025880072405054),(1050,309520072839564499570345607236),(1051,4612208495363965493316),(1052,51682885648454),(1053,69825297276990),(1054,1148541614803321040),(1055,56631157776406),(1056,1416241616446957777358985134688689933623803908),(1057,314470623664981465876488429572),(1058,1153061708313116883),(1059,119990241451739539201769476),(1060,4612100383681993433110),(1061,123710025072692),(1062,51682885394454),(1063,531458844581601302),(1064,9445881522748330311893),(1065,7969669049061636472884),(1066,140202229817554),(1067,69827377725500),(1068,10134519894),(1069,8744711522236567945300),(1070,9445872512251077689564),(1071,633901773675207330398156898449),(1072,4353927054535982620742),(1073,1148557009576755388),(1074,12950091770787864870978),(1075,119303454752808),(1076,122055858176063),(1077,1148541614937571544),(1078,140202833838296),(1079,508967237945262128),(1080,262474119626695511910847709250),(1081,30240126828564),(1082,135255031472338),(1083,1416249784221415149942065085299193484239249429),(1084,2150175607069896720337864199553028),(1085,9445881522748867313852),(1086,69827176546366),(1087,243207025469734916),(1088,3173137230899041058820),(1089,30240126607365),(1090,139104663273524),(1091,262470492037476332793191841836),(1092,9408979020804787773602),(1093,1080990362929848372),(1094,102266460979345),(1095,633901772789241148365995319316),(1096,1013428677844189334),(1097,21103644531929143198848045331077283846),(1098,1153045214161248337),(1099,1153061707440652496),(1100,572019281996005438),(1101,132503634845858),(1102,423386197419933718),(1103,563017031415988277),(1104,69827377766453),(1105,563012082607030332),(1106,981901280825409620),(1107,563013728652902436),(1108,522463190534496276),(1109,2271904730338006202848682145497134),(1110,108308875313222),(1111,9445881522749001547998),(1112,32039670540121858879045636),(1113,32040297805993102333558828),(1114,1148550411634221218),(1115,522450545815232548),(1116,309520072839564499570345345060),(1117,9039976579837755703462),(1118,531458844581601318),(1119,3984965149814021595204),(1120,38387896309805347179839569),(1121,3837377660034230853670),(1122,4169419053361002782758),(1123,69827377856604),(1124,76473634987712128990462130),(1125,55531847458898),(1126,53332018872373),(1127,55529833930793),(1128,38387896309805347112812591),(1129,140750240481341),(1130,121503618965536),(1131,9445818464106941382829),(1132,508960090515308561),(1133,522473088286892114),(1134,125350030385204),(1135,279807395833728110513388732462),(1136,4612235521359776161861),(1137,508960088904769544),(1138,71939646596776409689276550),(1139,35667370430758767011749926),(1140,4612208495363965493268),(1141,4169459615997977010213),(1142,68725651431484),(1143,563003285440069692),(1144,508962288934977606),(1145,468418346409598993),(1146,4280081520999218651204),(1147,53332622876704),(1148,9445881522749001547966),(1149,9002984002601855197205),(1150,4353823453049633685526),(1151,531472589483565078),(1152,4685981958661636603942),(1153,563017031214735452),(1154,563013731270230067),(1155,8389304373),(1156,73753219726077949579468996),(1157,8449599696438547349637),(1158,122058542530583),(1159,1144031959606616104),(1160,10134519860),(1161,522464290046140469),(1162,68725181423666),(1163,50583239294981),(1164,563017031214342189),(1165,311992929939422362203222278210),(1166,9445872513900143747292),(1167,554007631661555782),(1168,999918976795885710),(1170,9003056068993060806820),(1171,990910679572062229),(1172,9002984003701568995476),(1173,4280131071041755045924),(1174,1867893),(1175,9445818464106941358256),(1176,4280131070491999150116),(1177,10810269458237556883522),(1178,68725181661237),(1179,74357239914028594649227462),(1180,73752924596188818204934349),(1181,140204511772897),(1182,4685981958111746252841),(1183,56631627538470),(1184,314470321470415540720478142508),(1185,4353900032387120152614),(1186,2576128490155799620174094440783916),(1187,1153045214162190431),(1188,9445818456959444779215),(1189,1153045214162247888),(1190,9445818456959042117839),(1191,15301681204),(1192,4612194982366663966756),(1193,972894630654935133),(1194,508963937061052424),(1195,56631157776466),(1196,4612208486565724725284),(1197,69827377741886),(1198,468430992404308006),(1199,1153061707239112815),(1200,16913170549),(1201,9445872513900143747260),(1202,8855473099851636269140),(1203,56630687973398),(1204,68725181661204),(1205,9335065929974743072916),(1206,74357793415439894416244902),(1207,108308875313160),(1208,8781690634858913120422),(1209,9445872500154570481852),(1210,8302021240249378193558),(1211,8892371100950437871782),(1212,468418346275381265),(1213,62129655119889),(1214,9372026932528314458153),(1215,4353927054535982506022),(1216,1085481869137477767),(1217,9445818464105330507885),(1218,4685981958111477760041),(1219,73753182904656193365115084),(1220,1013429776952729733),(1221,8855391997672062066729),(1222,9445818456959444779153),(1223,734156016010969188),(1224,9076870068535266418886),(1225,9076838540037124833391),(1226,1008928926910283980),(1227,9261364533069014925476),(1228,77380587570812985120686244),(1229,7423673909982550660257605707481129),(1230,62128917299285),(1231,454896551270432809),(1232,9003002017000365129797),(1233,4612172464368527310884),(1234,508963939007627272),(1235,508960089911697440),(1236,2150190453584585897409895756611588),(1237,5192923329948036491522536790835345),(1238,47834259185671),(1239,59380540940324),(1240,572022030372397118),(1241,123314603042287727034376258),(1242,572007736318550042),(1243,463926292258414633),(1244,18777495598732707489532599266479063046),(1245,307042076661112988414421516332),(1246,53332018872340),(1247,102266460094480),(1248,563007134804648013),(1249,47832917008403),(1250,522470889196527684),(1251,69825498669088),(1252,572010485097603104),(1253,1153061709319692478),(1254,9408979020803647135934),(1255,468429892288651341),(1256,5192923329947593589485593462374467),(1257,12818825270),(1258,95043462333967464617925754119258216846227187251355670),(1259,17114833111),(1260,4353900032388126728239),(1261,1148538315932745878),(1262,125359358812256),(1263,140754603065566),(1264,140754603065439),(1265,77380661434362020106969276),(1266,4353679326865501896711),(1267,1144034165945630846),(1268,1139537713612963894),(1269,140754602655920),(1270,62129588469840),(1271,140204713099486),(1272,531486885349703759),(1273,1139534415615606836),(1274,4649056922774018572332),(1275,140750106263615),(1276,68727262240860),(1277,1044961018638082117),(1278,972895730905170070),(1279,563013731270230075),(1280,68727262117947),(1281,9408965508355497582782),(1282,572024230804594735),(1283,1085491220020134096),(1284,1148557009576886460),(1285,307042983687519092713074475052),(1286,9445876983410548113534),(1287,140203907317936),(1288,9408979023553701462238),(1289,522476387627212836),(1290,4353679326866038972454),(1291,391858251249369095),(1292,563013731270139949),(1293,68725181653069),(1294,4353900032388126400519),(1295,9408974517205159870566),(1296,9003074085041039229117),(1297,138553499295951),(1298,4353900032388126990415),(1299,35062686146509018503487493),(1300,1135029716073300092),(1301,860252403705200678),(1302,4280131071041889673284),(1303,119688342092277903646015520),(1304,141295566585910),(1305,144297005587169337887797071298041693143044),(1306,123314344747336099095494722),(1307,69826908086366),(1308,572022031244877918),(1309,141295700902000),(1310,468396903785209861),(1311,9445881516150925017278),(1312,9445872513900345000045),(1313,4686022498754260246607),(1314,572025879535558743),(1315,4612172464368527114300),(1316,468427692862652424),(1317,108312969494662),(1318,309520072507491574996653285412),(1319,2535563671855448907461402672087084),(1320,1026940575633997924),(1321,743151116342337544),(1322,860257356004376670),(1323,972895730300797023),(1324,454893802491289620),(1325,972895727079120967),(1326,972895723387936791),(1327,97314295693328),(1328,17614035657403322253988199937570127876),(1329,1144011620587798544),(1330,4649056922774018555943),(1331,572022031244574779),(1332,698225990771489792647470661644),(1333,623995532539951399431013286036),(1334,1139534415481462938),(1335,463926292661051433),(1336,2271899778577775274351287710793772),(1337,2271899778577775274351287710793789),(1338,15053047628335000698926),(1339,2150187984959095415146879673450502),(1340,563013731270484028),(1341,1884265),(1342,981902380337037398),(1343,9076798001594171441302),(1344,522468140417458244),(1345,7674777876554807648392),(1346,463926291520200745),(1347,32988906012692),(1348,77380587633871627650302125),(1349,468400752277233669),(1350,604180029024783576819063898120),(1351,122408425186410819356295234),(1352,119688342092277903713206338),(1353,1004420928631717972),(1354,16108011625),(1355,3837386691973973729321),(1356,7423673909982550660257605573017646),(1357,32039855016569794759639046),(1358,53332622442513),(1359,14462706768234515324934),(1360,9076798001593969074199),(1361,302093037177397441584343474199),(1362,74357461274957479163379847),(1363,37783101295547713162223684),(1364,1080983771162443888),(1365,563013732344234075),(1366,9076770979996205965510),(1367,42041825443638678169279933591151755396),(1368,9076843046387410583686),(1369,531488534885449778),(1370,633902378359595187678180262094),(1371,9445881522748665798861),(1372,936845491261546636),(1373,5152341178370925285346085134778534),(1374,15089670863666976956420),(1375,170161456337575601869779096912309474443270),(1376,130307430326404),(1377,4353895502396998729735),(1378,4353900032388126875727),(1379,14462814868921438027822),(1380,1148538315999994054),(1381,9002984002601856041107),(1382,5922750837791199965689772211765252),(1383,131407076188294),(1384,119989097627488584571437060),(1385,1044961020786016365),(1386,1148557009711120574),(1387,62128917299232),(1388,4169450606599229276177),(1389,74357424381469331744276614),(1390,15053110685878018891834),(1391,463926290647785513),(1392,468430991934488644),(1393,572019282331623472),(1394,486445391383273513),(1395,572022030170832955),(1396,62128917299217),(1397,68725987065936),(1398,16106987560),(1399,62128917299292),(1400,55531511914578),(1401,9003074085041173471396),(1402,572025878461734974),(1403,9076770979996407218326),(1404,9445818464107209556049),(1405,508966138500882480),(1406,797199263834407016),(1407,4686022498755535421519),(1408,9003002018649968648388),(1409,4280113054993777074212),(1410,55531511914516),(1411,69827377872958),(1412,4686022498755535159343),(1413,980486596373007170792585642030),(1414,4612194982366664163364),(1415,4353900023590960005127),(1416,490949539357368390),(1417,36876591371247083512586293),(1418,121502545199184),(1419,4685981960860726591535),(1420,1153061707238989974),(1421,4538430527368699109414),(1422,1130525566757953671),(1423,5704802357),(1424,1153061705090981983),(1425,9261373532570748764310),(1426,1139534415682830552),(1427,7969948285436699934852),(1428,38388006882171852031696951),(1429,631423777755100336306609701014),(1430,454892702778163205),(1431,1013431976714756304),(1432,572025879736934462),(1433,9445881521099398504670),(1434,69825498636355),(1435,17114521813),(1436,508966138500735047),(1437,1013431976714764369),(1438,4353927053985890770982),(1439,9445881514501254799550),(1440,9076798001593970114583),(1441,1153061708313141438),(1442,75323526398020),(1443,71939646596776409890603142),(1444,8523368657784919343254),(1445,68727060832350),(1446,1153061708312993982),(1447,1153061708514320574),(1448,3910993502292410744876),(1449,9445872513900345131181),(1450,4353895502396998885398),(1451,671105071740002354),(1452,9335065929974743187604),(1453,36876591452319024235061298),(1454,9445746397715736682641),(1455,9076770979996205965462),(1456,1153060606586691772),(1457,9002984002601856114836),(1458,67959174866354879753200827082698178566),(1459,8302007727800557535380),(1460,9076798002144061571207),(1461,1080994217999245484),(1462,1153061706366836926),(1463,114905944997896),(1464,16979877993),(1465,2555875795948240607453007583739926),(1466,562982942461566996),(1467,4645206653715735392532303786188850),(1468,671100120179580978),(1469,121510263562405),(1470,531458295094239270),(1471,633901773675301922483006193826),(1472,495453140528414807),(1473,860244157368016937),(1474,40545916528959928835857149559910826054),(1475,54432000286740),(1476,62129185644621),(1477,1139534415213011077),(1478,47832447107091),(1479,7383104138712711135507270292807700),(1480,277331515939669825596911108140),(1481,9445818456959310561485),(1482,114905944997956),(1483,8389402641),(1484,2080887),(1485,16107995241),(1486,1753207),(1487,563003286044188752),(1488,508963937866604583),(1489,572019281391935567),(1490,1139534415213011140),(1491,20605326119329653072614739004164243522),(1492,84024698282161779601981458),(1493,69823657410009289765052548),(1494,9408924972111030116527),(1495,140202699489334),(1496,2576128491667288936085707345477676),(1497,55530706485316),(1498,468427692124217361),(1500,53332622811168),(1501,1026938368556441637),(1502,1148540515157377076),(1503,508967238012510256),(1504,1008926177124515936),(1505,262470492037476332790507159556),(1506,468427693399597124),(1507,463926292795285545),(1508,35667370430758766541848598),(1509,35667370430758766541873174),(1510,633901773675279406685503455420),(1511,454892702778335252),(1512,77380661434355422500454590),(1513,17047535735),(1514,1153045214430683344),(1515,549710667369995814319500083332),(1516,19275834343267866352692088810019897350),(1517,140753394712749),(1518,38387896309805347112812623),(1519,1148557008569884834),(1520,69824827506767),(1521,633902378470293669817414828194),(1522,119687567288493311217205314),(1523,1004424226764587060),(1524,633902378470266645471005474978),(1525,1067476821644869837),(1526,12684927108),(1527,74357719596934552016502918),(1528,279808000370424893023302664236),(1529,139654083887209),(1530,16979255381),(1531,68723168157716),(1532,1966185),(1533,3837377660034230853640),(1534,17249050729),(1535,6912925781),(1536,463901001410486280),(1537,463904850171043881),(1538,9445818436616063385762),(1539,122603130593372),(1540,5839167529),(1541,8892407130847169839230),(1542,126458870440032),(1543,140752589611216),(1544,20771439051508284711458845205685714988),(1545,160630891567252740476532354771047632150532),(1546,9003096605238333579428),(1547,81917643251765),(1548,9003074085041039229100),(1549,633901773675279411084690948268),(1550,69827377872990),(1551,3394583752918373408805),(1552,531476439183843398),(1553,4280113054993776877613),(1554,8707908163813708046500),(1555,1472713363241877508),(1556,1416255228738555616688877610365054853151080454),(1557,563013732344225877),(1558,122060287959238),(1559,633901773896676373164203933905),(1560,743157714217508914),(1561,68727664771132),(1562,572025879938302012),(1563,508960088904769543),(1564,572010485164728400),(1565,572019281593335895),(1566,16106987623),(1567,126457663250575),(1568,4279914870218672152617),(1569,11544076437),(1570,468400752277372935),(1571,572024229798355023),(1572,68726255476821),(1573,131956428578912),(1574,1867881),(1575,36876591452319023630835731),(1576,4280059003001081667611),(1577,3837206520499544596488),(1578,17613609726801645310645872814238875652),(1579,139653412798569),(1580,563013732344258651),(1581,563013732343963701),(1582,3726481021160122490901),(1583,1153060607929049304),(1584,508967238012370989),(1585,17614238568165740802326436309092384812),(1586,14647106646730057334788),(1587,436895898468458528),(1588,53331683287072),(1589,62128917159968),(1590,37783433390990833404936269),(1591,57180980633668),(1592,563017029469773901),(1593,15302156393),(1594,103913848496181),(1595,131956697489513),(1596,131956831232052),(1597,21103725760611526509206193100902744108),(1598,633901772974244580691405316148),(1599,8302034753247350743185),(1600,1139532216055480360),(1601,9408979022453518598306),(1602,1153054008510218415),(1603,19608222523852640706446539721904635908),(1604,486444288650321940),(1605,999912929481638033),(1606,1013423728363749521),(1607,9335065932723455115348),(1608,7637807827212045525128),(1609,9335083949870810767524),(1610,1819512527668027438),(1611,522450546083667988),(1612,572019281593294909),(1613,109408386842632),(1614,74357461319990176701268134),(1615,62129789829200),(1616,508967238012346416),(1617,1031444175731146949),(1618,14315123807345938309124),(1619,1139532216055480372),(1620,572022029969711126),(1621,4686004449718382747689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19cc1d787311945 0x2d641c4896b0856 0x126201cc03907b2 0x10ac3398b2518fa) (w 0x251201cc03907b2 0xebe224864b1942 0x67c34581d30d85 0xe1406d8b8d1386)) (q (w 0x8142e78a591126 0x1a2e43987cb0362 0x1a2c491c0dd13c9 0x1a0c324468b840a) (w 0x8a44e18163076a 0x97c5be8a67039a 0x21cc52c81490d16 0x14a24b5c2050b9e))) (q (q (w 0x42408c867d136a 0x42612480c90186 0x8a432883b50c91 0x1a0c12f860914ce) (w 0x192610289231126 0x4221d7c177075d 0x1fec002876b1246 0x5141d74109840a)) (q (w 0x25ac19a8108875f 0x4263b587fb000a 0x270c0cf844b075d 0x267c0158649171a) (w 0x312c08487cb042e 0x173c3fd80050ed6 0x200c3ce87ff040a 0xe62f480390f0a)))) (q (q (q (w 0xbf4148828d0f79 0xdb400c8013003a 0x10ac24c87310e1e 0xe4084c66f07b2) (w 0x24ae495899e875f 0x1fdc28e89e58296 0x26825dbc91d0c6e 0x223c3d78c7d8182)) (q (w 0x8e45e14cad8bbe 0xb414c884317c2 0x1ebc10a85ab0412 0x1404002814b133e) (w 0x1ebc49382149087 0x1b0c53a49278296 0x184c29e8c0494eb 0x1a0a602c63b0786))) (q (q (w 0x1a2c657c0c30192 0x248c3fd8249192a 0x3052658ccab040a 0x267c0a187f70a6a) (w 0x8143b58cb1042e 0x173c2ef80050f3a 0xe42f483af1006 0x32c408487849963)) (q (w 0xabc3de4cb18072 0x32566578c949967 0x25ac6558caf9246 0x143cc82050ece) (w 0x1f843c085ef0fba 0x97c4ea4cb597ea 0xe1406d89c3033e 0x85c01581450c92))))) (q (q (q (q (w 0x81465587cb133e 0x143f08cb50f32 0x1e043b385cf0fba 0x32524eacbf50bde) (w 0x177460a4cb58fba 0x50c42d87d9196f 0x186c4398a591973 0x32e410b4cbb8aea)) (q (w 0x248c65d8cb5133e 0x15d43cc82051956 0x1430d876713aa 0x1e042e787e50bde) (w 0x267a4eacbf51962 0x3245964cb5840a 0x32ee12789f49973 0x2d525f4c27f17d1))) (q (q (w 0x222432e4cbd840a 0x4bc640846910c6 0x9bc5a78ab70bbe 0x258c2138a509113) (w 0x2adc30785df10c6 0x33061a88ae0997f 0x2ebe3518baf04e5 0x50426c83450599)) (q (w 0x40a661c017027a 0x214095812307f2 0xf41d480d3051a 0x140c0e04085874a) (w 0x101c51941c18a6a 0xb7424082a1056a 0x13e40348361176a 0x21405e812287f3)))) (q (q (q (w 0x7940ad822b01b2 0xcf400a8bee810b 0x16342dc85bf067e 0x113c135853d0c72) (w 0x203a240c5610502 0xee414087470eae 0x594601822b04ba 0x1d7440c87ab040a)) (q (w 0x330c5994a338ef2 0x17e43078be90abe 0x2fbe0b2895c97d3 0x9cc21e8469054a) (w 0x9bc5a786a3175e 0x52c49882a4975f 0x282465f84270a3a 0x177c53d8baf10c6))) (q (q (w 0x9bc5a78ab70b9e 0x91c6564baf9112 0xe243ca88630e92 0x1cac5b882fd084e) (w 0x2d3c55b85df175e 0x31f43cb4b7184de 0x48c239812a98fb 0x9ca239c07f1922)) (q (w 0x1cbc2ad81a508d2 0x9bc5a7825904ae 0x218c213855a84e7 0x177c55b8b4f04e6) (w 0x32fe3c7827384de 0x330e0b284e912b9 0x8612c82690041 0x50417e83890b8d)))))) (q (q (q (q (q (w 0xd943904cc5827e 0x1fdc57287f88e43 0x2f02572c7850ed6 0x1f042138275169e) (w 0x177c55b87951412 0x4244014ab78a6a 0x17045db4ab7956e 0x1e5a5dbc5df195a)) (q (w 0x14741d68cc7852a 0x91c31d83c30b82 0x177c44780c1176e 0x85c102879c976f) (w 0x32ac65788729993 0x3324657c5ef040a 0x332e2e787fb0f6a 0xa542b48af905b1))) (q (q (w 0x50c64984bb1782 0x16fc30882bb1992 0x1e142e78535123a 0x1d14351827b048e) (w 0x177c0e08c0d0ff2 0x1c7c15d88f295f3 0x15a42c6835106d6 0x2be4213842f1782)) (q (w 0x9ec35187f9181a 0x1d1429a85df0382 0x2e0c3fc45698ed6 0x332c0a18c150502) (w 0x177c2b487570f3a 0x1e1429a876b0e8a 0xeb406081aa8ad3 0x310c1d641ab8bbe)))) (q (q (q (w 0x226c1ca48f38976 0x2cca1cac2570d46 0x1a8c5bf4af988aa 0x2d3e1378b4e96ff) (w 0x3036213842f1781 0x10ac2ef803d1965 0x15344d089b89887 0x1f2c3748b8d0182)) (q (w 0x17a410281651246 0x169c5c049a18576 0x26843ce4cb392ae 0x320c3fc87fb0f6a) (w 0x177c43182470e8a 0x14fc5e0838907ba 0x200c606878510a2 0x11c413849a18ed6))) (q (q (w 0x1d14102822b01b2 0x2d32665c1650bd2 0x332c3c24ccd8a92 0x1dac32c85f90ff2) (w 0x1ffc62589a10f3a 0x200c370874517be 0x30bc1ec883c8dc3 0x268621585df0c1e)) (q (w 0x332e3ba89e51015 0x4c00e82910f79 0x11543df8ca305fa 0x14fc21583d9164a) (w 0x1b403e47bf8f82 0xf64398407d85f2 0x2b52592c42b0f83 0xeb42de84df0a92))))) (q (q (q (q (w 0x333e2ef87cb0182 0x2de2668c5bd0759 0x177c31d83a9048e 0x2dc2e08c4299a7) (w 0x30be21585df185e 0x282a621c2fd0521 0x267c4d782991846 0x127427a814b150a)) (q (w 0xd9c2308496935f 0x17a44a1851899ab 0x14660b282bb0a02 0x2222285c1650a15) (w 0x1d2c5d749438e56 0x335e1d885df17d2 0x255c0ea8a251615 0xb433e84df127e))) (q (q (w 0x8542d580a5040e 0x14745048247133e 0x52c1618a85095a 0x17a432188cf093a) (w 0x1d245d740a58b9e 0x29ec4a18cd7014a 0x32fc1d885df17d2 0x88c41d49438aea)) (q (w 0x243c4ae883f12ae 0x142a41fc3b10ef2 0x1daa585c14b1426 0x173c26e8b0b107e) (w 0x206443b8a5889bb 0x15d4002876f1022 0xd641a982e890ef 0x41408889b508fe)))) (q (q (q (w 0xac342867d145e 0x67c00287cb042e 0x17a42e78205009a 0x4b41008710945f) (w 0x100464084830902 0x177c5178247180a 0x1de448787710e56 0xd645f24baf8762)) (q (w 0x43c243867d0906 0x301420080c30192 0x32ba5f4c2470bbe 0x1d745f44cd7800a) (w 0x267c4918a1319ae 0x2ebc27b814b14b2 0x1410285e910ee 0x27543fc48778b9e))) (q (q (w 0x26ba26ec4dd10ee 0x137c2d583830aaa 0x111443bc5cf12ae 0x233c2ba861b0f56) (w 0x297c24048cf8ec2 0x10bc23f814706c2 0x91c6028401084e 0x15d42ef87a11086)) (q (w 0x1d8427b814b1426 0x1eac22285e90b9e 0x26ba467c733119e 0xa8422482e90c16) (w 0x2a1416188770612 0x275419487f915ca 0x27745db8c0d1006 0x233c3da87fb0ed6))))))) (q (q (q (q (q (q (w 0x250c2ba861b09ba 0x52409842c38b9e 0x28bc65781cd049e 0x17a41028cab033e) (w 0x1e7c22287b9100e 0xb0c3fb876d101e 0x14ec01942c39286 0xd44389858d00fe)) (q (w 0xfe60c9848507f2 0x36404280f708e5 0x56c2cf889d043e 0x1c4c03f808583ca) (w 0x158c13583f9025a 0xec45bf819d03f2 0x111451b819f0bbe 0x96401941e58e5e))) (q (q (w 0x1c4c10080810902 0x11fc2ad835106c2 0x7942008427085e 0x11142ef872f0f12) (w 0xa84033803083cb 0x1b7c33e8031829a 0x44420382b5057a 0x11fc5c28417022a)) (q (w 0x17a400281e487f3 0x250c3c9875f178e 0x796161877b0586 0x7960f282c30f09) (w 0x1e1a239c35918d1 0x1de20f2c2c303ca 0x2dc2161c72b1112 0x24aa26ec60f1666)))) (q (q (q (w 0x18ec42882470a3a 0x158e307814b0bbe 0x7c10080810065 0x182e05287f88b3f) (w 0x172c49881770e51 0x1d0e2f487428e53 0x136c3dcccc10729 0x306c3b782951946)) (q (w 0x184412c81c111e6 0x247410e85bf0b82 0x222639585350bbe 0x120426d883f0edd) (w 0xdac3b083950b22 0x120c09687110402 0x111444484011902 0x177c39582c30c86))) (q (q (w 0x328a161c1e50a6a 0x206462b82950f72 0x184412c81c111e6 0x8743ae85bf0b82) (w 0x14d42ef8795123a 0x137621e84dc8903 0x1d5c2c885031465 0x13743ae89e7072a)) (q (w 0x10bc21385350bd2 0x32fc3c944dd8902 0x120c243835109ba 0x137624084010aea) (w 0x177c43d81c116e1 0x2e0c40c47958a6a 0x1eac1ca8c0b0502 0x1c9c531836b0b1a))))) (q (q (q (q (w 0x1e543ae89e7025a 0x10bc21385350aea 0x1e4a240c4dd0902 0x30a2139c48104e6) (w 0x814491819f04be 0x137639983948903 0xd0c3cac33f1241 0x6ac651848109ba)) (q (w 0x14d451b8b350b9e 0x91c30886130b82 0x17fc328825d043a 0x9cc22285e9123a) (w 0x16343e98b948357 0x1cbc479889b052a 0x14d42ef82590382 0x184c2e085bf043a))) (q (q (w 0x19342a481ab123a 0x11142f4891d0bfe 0x2b9c44941ab84e6 0x67c24082171246) (w 0x51a1a1ca37040a 0x12062178427072a 0x5c17e812d0b3d 0xd0c240801b0022)) (q (w 0x2cd4222824704b2 0x7a240c42f084e 0x6c0088017025a 0x15242c682010eae) (w 0x12044b185ff0c9a 0xca240c4450a6a 0x120226ec099038e 0x156a240c5e90b9e)))) (q (q (q (w 0x1d5a2cfc72f072a 0x19342a4858d0e5e 0x14d42cf89630bfe 0xd44240842f084e) (w 0x6ac200848308fe 0x6ae13984450bd2 0x8742df82591831 0x6aa139c535123a)) (q (w 0x6ae0f282c30a02 0x6ac0f28569156d 0x1dbc66787608357 0x1de43af82691906) (w 0x91c2ef876d0e56 0x7960e48543063a 0x1f2c56a80c119a1 0x177c2b1879f04d2))) (q (q (w 0x15241af857c8587 0x27943a4880f0586 0x14745cd82471996 0xb0e0e48543063a) (w 0x320c3c48bc70ef5 0x1e1c3c985df0e5e 0x79649681e50586 0x1c44161c88d1571)) (q (w 0x1cac12b86a3025a 0xb0e1618712863b 0x1cbc12b86a3025a 0x91c56b8cca8903) (w 0x1a8a2b1cb9b088a 0x1cbc46c82570586 0x147449685630f1e 0x7242a18325062e)))))) (q (q (q (q (q (w 0x1e7a161c1e5088a 0x111412389e50686 0xb0c18e8481166a 0x150c18b832503ca) (w 0x2e6c2f4851d0392 0x32b43c941c9925a 0xb320f2c80f0ef2 0x142426884cf02e6)) (q (w 0xcec351876f02e7 0xb0e1d8872b0eea 0x158c65685771015 0x2e6c2228485048e) (w 0x120656b878e863b 0x91c1a18cad0f3d 0x222c0b986a28ac7 0x152416185630e5e))) (q (q (w 0x7942228b350c9a 0x16e42df85c10bfe 0x24b40e488510c6e 0x91c2f485df0762) (w 0x152c39441739736 0x6ac0b941c995c6 0x2234041803282e7 0x15a638883510587)) (q (w 0x1cac17588d9090a 0xcf428484ce8b3f 0x20e44680830066 0x1dbc2cf812d0e22) (w 0x1dd419d82590d46 0x167e22282eb0e56 0x96435182c30e25 0x1e3c397835106ca)))) (q (q (q (w 0x167c496831d090a 0x11142f4864d0a92 0x183c12385c103ca 0x16e42df85ff0c26) (w 0x2e6c2ef82eb0f8e 0x4b40418712863b 0x1cbc44582590d46 0x15242cf831d0ac6)) (q (w 0x7942228b350c9a 0x2e6c12385e9125a 0x17fc2e085bf0b72 0xbac3e3860f0c26) (w 0x20e0d581730bbe 0x5ce136856f1699 0x120c23f812d0ad1 0x9643518173121e))) (q (q (w 0xec43958c8104ae 0xa920f2c42f0802 0x156c4f380a504fe 0x1972052ca5105fa) (w 0x96435182690ade 0x1cbc65a873284db 0xc76123826d0e92 0x16a410381cb0509)) (q (w 0x20a40a5899f0d46 0x203c3ae87d10f26 0x24b412380a5063a 0x10f42228443087e) (w 0xc76238831c8ac7 0x82442680c9190d 0x267c10a85ab040a 0xc7440787930296))))) (q (q (q (q (w 0x29612385e9014a 0x267c4f285a51181 0xc765288aa90ab6 0x824426802d190d) (w 0x52c4cf82150b56 0x1a8a2b4c3430f5e 0xb0e12c82570586 0x1e3c1b287130e5e)) (q (w 0xb0c390456f86a2 0x15bc2b487491016 0xd440528b35063a 0x17a4496856308fe) (w 0x109c21781e5048e 0x2e6c2ef80830802 0x6fc4f540838356 0x218c19080a58a86))) (q (q (w 0x1c420dfc5df10f6 0x1cac2ef885f15d2 0x17fc328825d0eea 0x1de42f485df0c76) (w 0xc761d881bf121e 0xc7213bc2770135 0x1dd40df87790ffa 0x177c63e888e837f)) (q (w 0x14742e08793063b 0x218c1e1863b101e 0x9bc5ed45638bbe 0x177c2b7c87b0a86) (w 0x167c1af88288b3f 0x30c342459f88fe 0xc042d382e90472 0x1e5c50984ad0d8a)))) (q (q (q (w 0x110c2f4814b1912 0x17413b4239887e 0x15ec04081851356 0x52c1b282390e4e) (w 0x1d7441489e70f26 0x27441a8856f101e 0x296213bcb9b125a 0x26ac4e9820518ba)) (q (w 0x1d743c9812d0e4e 0x9dc243856f101e 0x109c20085df0b3e 0x2e6c0df8563085e) (w 0x120c11c848684ef 0x172c4f28c89021e 0xeb407a83a48473 0x9745ed854316c2))) (q (q (w 0xf0c22285e90ca2 0x177c31d85ff0b82 0x3d60d5808304ee 0x26fa2b1cbdb0a85) (w 0x52c0c2808f19ae 0x111451b8b350ad2 0x1c4a047c1e70bd2 0x1e3c39783651356)) (q (w 0x202c4d587208adf 0x184c2b7808f0e92 0x24b414085630c72 0xc0439f878e811f) (w 0x20ec25684ab0296 0x202c1ae873e8ac7 0x14742a181a70ac6 0x20ec2ff85a10c72)))))))) (q (q (q (q (q (q (q (w 0x28dc59a86511362 0x9740474543888a 0x24b4241847f0a86 0x100421784450bd2) (w 0x6fc5cd85df01ea 0x20e0d5808304ee 0x85c06188eb17b1 0x8143e584bd0a92)) (q (w 0x2b5c21e87610cba 0x30f40f288510a3a 0x9fc3af876f0b9e 0x1cac3ba877917be) (w 0x23e12384a30ec6 0x3d640a8bef0f4d 0x8ac21e80d91631 0x1e9c102816501ea))) (q (q (w 0x205461e85e9102a 0x20a4351827f0f1e 0xeea07ac1ab0eaa 0x277a0dfc2870512) (w 0x9de27e857d0a92 0x26cc039818f14d1 0x2c342868d0d3e 0x32406181450cee)) (q (w 0x8143e582171246 0xd941ae85cf0bd2 0x78c44684dc8017 0x1ccc38a82570cba) (w 0xd9400589d313d2 0x91c13b835108ee 0x63e21e8005087e 0x152437483b91791)))) (q (q (q (w 0x1dec5ef81650cba 0x17a40c7872f0d4a 0x147429f843d09fa 0x11cc174418f90a2) (w 0x248c06480c30d0a 0x208c2f482050f96 0x63c3c987ab0fa2 0x2b5c21f8443048e)) (q (w 0x6ac041808f01ea 0x91c002800a831f 0x2e241843f090e 0x51e399826d028d) (w 0x78e397826d0ab5 0x120c21e81470016 0x279c16187268017 0xd441b2800b0eba))) (q (q (w 0x1004213842f090e 0x6ac04780f5031e 0xdd426e400b8106 0x794428853f02e6) (w 0x4b4388888d00fe 0x1cac3bc82570d46 0x23e00580830356 0x5ce3e5811115dd)) (q (w 0x7442ae8b830cb9 0x1bfc2be85850a92 0x1a0c21e844308f6 0x1f2c00280c302e6) (w 0x85c0a485e91246 0x91c27e85cf040a 0xeea0c7c8510a3a 0x16ac42687b30096))))) (q (q (q (q (w 0x86434e850f03a2 0x11f4088857d0b0a 0x147457781e5837e 0x209213bc24710a2) (w 0x9dc21e847b13a6 0x173c0c788510a3a 0xdd20c7c4fd0bd2 0x223403f803316da)) (q (w 0x1cbc3898bdf0d46 0x214429f87c504ae 0x334a019c18f025a 0x38c07880bd07fa) (w 0x5cc21e812b0252 0x1fc22787ab040a 0x1e4c09685cf0e4e 0x1d7412b82590d46))) (q (q (w 0xf8a019c2470066 0x4c651801d0526 0x38e21784270032 0x7c13780810251) (w 0x6c00880170206 0xd7c23f843d04da 0x85c096814301c6 0x109c2008247040a)) (q (w 0x51a071c2570b9e 0x10bc2138401180e 0x78a071c08301c6 0x10bc21380e3177a) (w 0xb0c135879481c7 0x1a8c096872700fe 0x38c3ae89e704ae 0x6ac0198427085e)))) (q (q (q (w 0x23c07a800b0106 0x152457e82808017 0x33342bf40338cba 0x1dbc61e89eb03ce) (w 0x147464086590bf2 0x1de45ef887b10c6 0x23e2ef872b0eea 0x2d52019c26f0065)) (q (w 0x9c4102881501b2 0x19643d385f908e2 0x38e3aa8aa917be 0x14740198401180d) (w 0x177c307863b10f6 0x17a4071803389fa 0x14fc2a081ab011e 0x18ec213808310f6))) (q (q (w 0x32fc00585df0c1e 0x20c005808f0066 0x2b6439340338356 0x113c42f882912fa) (w 0x1d741e1851d0a82 0x2fcc2ef88d501c7 0x2bea078c08f1052 0x223430986390a3a)) (q (w 0x1d742ef8a0d03ce 0x25ba07ac12d0e4e 0x3cc1d5812986be 0x2aec04d805d01ee) (w 0x300c45e881902b6 0x16e42df85c104ba 0x15040fe86390502 0x2043d580f50326)))))) (q (q (q (q (q (w 0x10bc4f3812d0e4e 0x20a42ef80e3084e 0xcc5f980f10f26 0x6ac2f4800b011e) (w 0x28bc3b0400b8106 0x91c22287710ebe 0x91c1a187a68067 0x17a422285cf166a)) (q (w 0x1114240844515ae 0x169457f408f8066 0x101c34e82191376 0x111420b811103ca) (w 0x186c61d80e3966a 0x1e9c27e87a7048e 0x17a42e78b350686 0x212078c247088a))) (q (q (w 0x21603f86430762 0x19342be85ff1481 0x11fc20080850a92 0xd7c22285e90bbe) (w 0x1c4c0fb826b0ef6 0x1cbc2b6812d0d46 0xcc25180f10f1e 0x20c005808f04ae)) (q (w 0x168c41640338356 0x84c66b40858676 0x28dc59a834312d6 0x23e2e785e9088a) (w 0x67c0e6889319ad 0x11141a18205009a 0x1f24078c5e90b9e 0x1e9c3c787751036)))) (q (q (q (w 0x1614227881281eb 0x10041e1851d0a82 0x1cac27d835f1876 0x5ce0f389f6828f) (w 0x14742ff85850ca2 0x30ec20083c30c76 0x51c27e844506be 0x24020a3c5e90bbe)) (q (w 0x51c07a418f82ca 0xcc00580830356 0x9fc30587848017 0x177c3fb876b0e8a) (w 0x1b840d5800b1896 0xce0d5800b1006 0x306a041c14b1991 0x12fc571851d0a0e))) (q (q (w 0x5dc4bf40f58bbe 0x152c07a81479992 0x1fdc3218cb10ff2 0x1e142e785e90106) (w 0x1ffc123803304b2 0x2c3b581ab1896 0x3240b386848327 0x51434e817f0186)) (q (w 0x160c18282e91376 0x7362a58ae30f86 0x32c43fc854b028e 0x20c0c98c0d0652) (w 0x17a430d87850b9e 0x312c3b587fb0f6a 0x91c0d5800b0ffe 0x1fe2019c0330c86))))) (q (q (q (q (w 0x1b8405240839962 0x18ec43d83210356 0xcc2ef88030c1e 0xc743c241478016) (w 0xf0c31d851d0b82 0x1fdc019876b0bbe 0x64e0d5800b1896 0x82401689a90105)) (q (w 0x1ebc10a8523040e 0x1fec3da89e5133e 0x78e0a585cb118a 0x12740b087c30509) (w 0x78c12480830a96 0x172c32187b5118a 0x31ea041c14b0652 0x267c2908579040e))) (q (q (w 0x78e0f881eb13ca 0x20c0f18caf0f39 0x172c3fd87b50296 0x64c60687850652) (w 0x1ffc625876b0fee 0x20e00581470356 0x152c07a81730c9d 0x15042ff8cb10ff2)) (q (w 0x17a42ef83c30c76 0xcc0d5800b0ffe 0x32c207ac1470c86 0x64e0a386430016) (w 0x79c1408b830f39 0xca40c987f9039a 0x1ed430d80f5181a 0x1ffc625876b0ff6)))) (q (q (q (w 0x51c01981ab0016 0x2c04187850946 0x32643b88a2e8017 0x1d841d8890f0ef2) (w 0x2c33887750cce 0x4a2019c75f08ea 0x21dc421408380ba 0x3d62f48445145e)) (q (w 0x282a094cb1507f1 0x32242d283051486 0x2a0a3c24f179e 0x3d20c9c4750ce2) (w 0x1e3c5c78119000a 0x28ec3a186db0dea 0x1430d881b1016 0x11d40058ad7080e))) (q (q (w 0x12142418bb90066 0x51a07ac1931736 0x43c083847f136a 0x172c2f48569022e) (w 0x186c4058a3b0f1e 0x2e6c01984750016 0x46607a80050326 0x2bbc08b81110429)) (q (w 0x67c3bd41478296 0x28dc00285df0252 0xc434241298bd2 0x1c64020877b033e) (w 0xba409480d501a6 0x17a43c98a37066a 0x101c20b80051736 0x199c23f8111022a))))))) (q (q (q (q (q (q (w 0x4640a384750016 0xd7c0c9803301ea 0x23c3c340318232 0xc4333880f0f3e) (w 0xcc23a800b0232 0x324491867c8063 0x17a452c82050186 0x23c33387aa811f)) (q (w 0x140a58a130dbe 0x172c222843f0886 0x11143338792811f 0x28ec635808f01eb) (w 0x8e208ac61b088a 0x28ec002808f0a42 0x45423c861b088a 0xcc07a84750016))) (q (q (w 0x2c01881931736 0x199c407408f88ea 0x2c0188445011e 0xa844d2403188ea) (w 0x67c17b408f80ce 0x213402640f5837e 0x67c0df868501ea 0x105c23f404d8bd2)) (q (w 0x28dc41140f586ba 0x4661c283c0822b 0xec4333890f15ad 0x11d400586710eea) (w 0x19340eb85588253 0x140788a30828f 0x1e3c40d861b1476 0xa9a0dfcad701e3)))) (q (q (q (w 0xd7c47182d900ce 0x15740c389ba839b 0x1be40e682bb1336 0x143c35d86bf0d9a) (w 0x28ec0f1c35f174e 0x186c5fa84a3088a 0x6fc2218005087e 0x7963338822837f)) (q (w 0x6fa0f1c00503c5 0xc423a800b0326 0x31ac51d41938252 0x186c0c98bb9088a) (w 0x4a428084750016 0x3c633880f08253 0x16ac2cb82190f25 0x4440f182b50776))) (q (q (w 0x17a407a8407022e 0x2fd430d835f08fe 0x7c44a241938946 0x269401781850ee6) (w 0xe1441d868500ce 0x1b6c35a82e9010a 0x88c0f8873e810b 0x26940178b65030a)) (q (w 0xefc174804d00ce 0x1362f48335010a 0x45c2f485cf01c5 0x73415e804d0ef6) (w 0x3d420386bb0d9a 0x4540028bf50c36 0xd7c23f85e90cce 0x1284283404d866a))))) (q (q (q (q (w 0x14740a184bb096e 0x25e42c28185052a 0x64a042c1f300d2 0xc425180f1009a) (w 0x2c33380330252 0x13244cd404d88ea 0x19ec2c286f902f6 0xb6403380610612)) (q (w 0x169c1c283b311c6 0x1e4a071c443088a 0x19ec07e80af0186 0xb040f886f90d72) (w 0xc2414d85851336 0x85a057c005134a 0x8ac0ae81791976 0x1e4c2e782050452))) (q (q (w 0xaf43d585e9015e 0x2be2f489670782 0x8d410b80d10239 0x2df426482270b2a) (w 0x1a4c205899b0416 0x2d9433b867d0e02 0x3462c2800501b6 0x21fc2e780ab0435)) (q (w 0x5ec06887930c1a 0xc2c184858502fa 0x238c16c806700c2 0x78c07180af0772) (w 0x128c2228443087e 0x17a4002861b17ea 0x11ec23c8a3b03ca 0x186c333804d088a)))) (q (q (q (w 0x4a401884750016 0x19dc36640318066 0x13633887748067 0xc423a8bfd0015) (w 0x2be08b86ca8063 0x34656b835f08fe 0x2b42078c0d50e31 0x137c40840f581b6)) (q (w 0x143c3f740fd8a1e 0x75456341178a1a 0x3f426f893f0d7e 0xb6401382a681fb) (w 0x3d408c412985ba 0xa8414c8be50cfa 0x46615d84bd05b2 0x12c20bdc0c30f95))) (q (q (w 0x6aa012c025004e 0x1e72013c6710212 0x64e3b587850a32 0x1fe4018800b0d22) (w 0xdec3de41ab8062 0x10f416c8957052a 0xf6424c849306a2 0x1efa0dfc2bb0856)) (q (w 0x2fe40df41cd964a 0x2dc62f82a4837f 0x10ac3e083d90932 0x19cc0d58027037e) (w 0x3045e740278356 0x6fe1ec84908357 0x26820f1c0d505c9 0x19c401c41e58cca)))))) (q (q (q (q (q (w 0x2c33380310016 0x4240f283ae8017 0x288201cc00b0062 0x199c0e641e58c66) (w 0xe401380311962 0x32544cf400b8016 0xa745534031979e 0x52c509403989e2)) (q (w 0xd7c08b41cd900e 0x104461941179036 0x14442878b3c83ef 0x8262e5862c83fb) (w 0xe62111c5611321 0x57462a42399152 0x1814138c8bd04db 0x103436f42778b36))) (q (q (w 0x1242142c0050cfa 0xe92143c4570846 0x31fa0f1c3a703c6 0x13fc5df42a588c2) (w 0xb0e18780728583 0xeea172c3090a5d 0xbde562832d0b4e 0xc2e28f84f30afd)) (q (w 0x1344267805b02e9 0xc762128492861f 0x171a1a1c5fb1275 0xf0a09fc13f0282) (w 0xd9629e835d84b2 0xebe3c08bf50f05 0xf8e0058bf50ddd 0x6c00880170e82)))) (q (q (q (w 0xff614e8a2c87f3 0x101e159854912d9 0x105e53e8bf51149 0x11f619e8019059d) (w 0x10943398497185a 0x2c9a240c3d7085a 0x7400980e900e2 0x120422c80718032)) (q (w 0x1206212842d07ae 0x109421683d700e1 0x1376102875280e3 0x1c422c82c71859) (w 0x2662038c3d70902 0x13fc5fd87d914a6 0xc4c03487e11316 0x1c6c3c0836d062e))) (q (q (w 0x1cc45ea88a50ece 0x19cc1eb849308a6 0x120622e8492862f 0x1c633983d700e2) (w 0x120633983d70901 0x6417e80e917ad 0xf5c1b484891312 0x303a244c425085a)) (q (w 0x122403844df8ce6 0x120626f84810722 0x323c22c8b5d00e1 0x12041eb86730856) (w 0xbf41468ba480e3 0x26244528019003a 0x2dc1bc448986de 0x114c24483170212))))) (q (q (q (q (w 0x1c45ea84930e62 0x1c61eb86730902 0xc7218bc5af10b9 0xcf4616431d88a6) (w 0x17342e787808903 0x62e2cc818a8913 0x18ba26fc25513e9 0x194a28cc62b0b26)) (q (w 0x2b822a1c4470aa2 0x147c5ec456189ca 0x16c17d45638a4e 0x10a41d2405b8d66) (w 0x94462045699946 0x16dc2e28b628adf 0x4dc55183be8af3 0x75c04386bd07c2))) (q (q (w 0x20cc19d874d0aa2 0x18042e485e5183a 0xed411443e18a4e 0x4dc360820b0442) (w 0x1b7c36d8b091662 0xf8422583df128a 0xc342e486010bca 0x1014174430d8a4e)) (q (w 0xa3c14883c687c3 0x1e6c5fa87988b2b 0x2161b180848b2f 0x14ce36186f70a65) (w 0x18a42ccc603010d 0x16622cfc4191402 0x2c3eb45998c0a 0x11942ad45b797ea)))) (q (q (q (w 0x2c1d745c588d6 0x4f44b843af8f06 0x14d465b460b8282 0xe1c2ef813e8c57) (w 0x18ce1eb84968c5b 0x15f416c89fb0e91 0x18de09d835f0072 0xc0a32ccca3055d)) (q (w 0x183c3164303860e 0x1996432844c8c5b 0xaa4346c6151989 0x1a4628e84bb1946) (w 0x1a4e1d384010a31 0x1a7e0a0813b1849 0x12fc300860301f9 0xa54254869281fb))) (q (q (w 0x2b1415b82d88d27 0x1ad623682fc8d4b 0xbf2316c5fb0c59 0x198c4b146c5871a) (w 0x14d425d46cb8c1e 0x1b860a0813b0bba 0x81406380cf0d31 0xbf416789da8e23)) (q (w 0xe045d44721802e 0x2b606380ac8e4f 0x17d40b682bf0995 0x1cfe1c083988e53) (w 0xbd42368103024d 0x1d0e12e81a10036 0xe741278297110d 0x98406684130f96))))))))) (q (q (q (q (q (q (q (q (w 0x1c841ee875d04be 0x1d3c39b874305fa 0x27644434743897e 0x1d3c39b85a706fe) (w 0x86c11781b1119a 0x17d42ed82050f96 0x1d0c17f84e9019a 0x6c008870710b2)) (q (w 0xd241674743802e 0xf5c22e812b0792 0x1d0c3a24753802e 0x1c1c25f825d0ea6) (w 0x4442c80170036 0x1d4e27482dc8e87 0x1d0e3a18c030e55 0x4aa35ac4670d69))) (q (q (w 0xb3c1e287738692 0xe1c25f801715b6 0x328c48484ba8f2b 0xf24233846d0d6a) (w 0x1b74601825d0f2a 0xe1c0a0813b0bc2 0x5c00d801107aa 0x1e560968a9c8d6b)) (q (w 0x1bb43cbcb0b0e55 0x6c00884e90d6a 0x1d0c37785cf002e 0x4400d870710b2) (w 0x13a43cb46b5802e 0x16844ec82768e87 0x28046198bd90d82 0x8143a784190ae2)))) (q (q (q (w 0x1f2c06180c90d06 0x9de39b85f504a6 0x1b04336825f0eb9 0x9740f3816b0502) (w 0x174601856f1802 0x1d141ec80f90dba 0x30c064868304ee 0x65412d82530f96)) (q (w 0x68400b80110036 0x13a45ab874f0e6e 0x12f43a182050eb2 0x173c25f802709d2) (w 0x6c5aa86dc804f 0x3642fa80170022 0x9e35a8205004e 0x1ad40138bff0e79))) (q (q (w 0x96e19e82ce804f 0x4400d80270e11 0x27ba013c72f002e 0xcc451c4277887a) (w 0x179c0b286e9098e 0x13ac38480270aaa 0x5c00d80110dba 0xdc429b858c8d6b)) (q (w 0x1c1c00f87210402 0xb7441c866b00d2 0xcbc19b85a70e0a 0x3643a485490a9a) (w 0x8ac4db84cb0992 0x81435a8703056e 0x1c242f3816509d6 0x9c19486dd0e32))))) (q (q (q (q (w 0x5c008801b097e 0x19b422d8632803f 0x50409d8924804f 0x221a319c4b50a8a) (w 0x1b1455746b598de 0x4400d84d9058e 0x1b160a0813d002e 0x5c008801b0e11)) (q (w 0x4ec0ca86328e43 0x2bc38c46338282 0x1c841af8ad708fe 0x1d0e00b801b0022) (w 0x1e5e15988ad0975 0x105448147b38a7e 0x1be433086bf0bfe 0x1d2c2ae826f0bf2))) (q (q (w 0x1c843a787370232 0x15242e88c59087a 0x15f40e88743066e 0x147c1af84f10b0a) (w 0xf5438341198c86 0x4400d81190f73 0x1ef639085eb002e 0x1ef43ae84450f71)) (q (w 0x1d0c00b80110036 0x147c20c88c68f73 0x5c008801b0dda 0xb6414c891a8f7b) (w 0xe1c2fd83c70566 0x1ef43ae81190e0e 0x31642be83370f72 0x13c42e8851f0bd6)))) (q (q (q (w 0x5c008801b0dda 0x1c841af874f0e6e 0x4663ac8743087a 0x6c0088b370e0d) (w 0x1dcc16647b9802e 0x1dce1d8843d002e 0x15ac28e8ca30975 0x1a442be47bd8afa)) (q (w 0x4ac26c834d0a92 0x50409e813b0ee6 0xd362f0843d06be 0x1a3617a82ef0d19) (w 0x50409d85490f79 0x38c43c46918bc2 0xf040338061070a 0x1a4426c82b305ba))) (q (q (w 0x1b741a680d90d1a 0x4400d801f0e96 0x1cdc0a0813d002e 0x18cc26d835f0e9e) (w 0x9bc2ba81190bc2 0x1c843dc85f70e86 0xd3600f870a81c7 0x4400d80e30bf2)) (q (w 0x21c64f40e3802e 0x152c583825f04c2 0x5c008801b0e16 0x1dce3ae87590e6e) (w 0x15cc2a2879709b1 0x4fc30c82f505de 0x1c1c1c387730bfa 0x1d742208445088e)))))) (q (q (q (q (q (w 0x178431984db01c6 0x6c0ca85750232 0x4f409d80170022 0xd7c0d0819b0282) (w 0xf1a071c7430e42 0x1b14121811987aa 0x10f40cd85750bfa 0x50409d8c930bbe)) (q (w 0x1114383838701c6 0x6c00887430eba 0x4400d834d002e 0x2c3a0419b802e) (w 0x97c53341a18c5a 0x153c64f88df0487 0x1cdc385849d0a96 0x110439085f106be))) (q (q (w 0x1bb4278875d088e 0x1d0c07181a10336 0x151600b80110036 0x327c12f826111bd) (w 0x134230cc5f10c9e 0x4f430c85490a12 0x1c841af87370282 0x66c37684470882)) (q (w 0x15142fe813f0bfe 0x1d742228707070e 0x443a185750342 0x38c2ef80170036) (w 0x2e240118bc281c7 0x1cdc5788b050702 0x31bc2eb89c50e9e 0xb7c47880470e86)))) (q (q (q (w 0x6c376829d09e2 0x38c39e80170022 0x7c162419b86be 0x66c20786df0dae) (w 0x23c463782df008e 0x175c14e8079138a 0x4400d86ed09e2 0xd7c3a78737002e)) (q (w 0x66e071873d0e86 0x68626c87b30d89 0x151607184130e79 0x50409e813b0341) (w 0x152c22841a18bba 0x152437281a10e16 0x1d3c39b8ba70d7e 0x66c251874306be))) (q (q (w 0x5c00d80110e0e 0x7c54f41a18eb2 0x11c1c080230cf6 0xa5c16c8397073a) (w 0x151403c87370342 0x1cf427d85cd06be 0x9dc3ae41a181c6 0x275c3ae4277888e)) (q (w 0x9dc0d044518882 0x1e4383875908a2 0x44071873d09f6 0x6863a180170036) (w 0x1c1c0d085fd0699 0x5c00d801100f2 0x686071873d09f6 0x231c12f8261010d))))) (q (q (q (q (w 0x1d745988441088e 0x6c2fe85fb0e16 0x9de39b80170022 0xe040308a9b05b1) (w 0x136411086dd0566 0x1d2c09b8549010e 0x2514598864f1612 0x180429385250dbe)) (q (w 0x5c008801b118e 0x1d3c39b8141027a 0x17ac27d85cd0946 0xa5c29288368c5b) (w 0x1cdc316891a8d8b 0x13ec36280790e9e 0x21641e8462d8b9a 0x16d433084cd0ee7))) (q (q (w 0x9bc25d84cd8b62 0x18dc3ae82950a3a 0xcc42238c6f0afa 0xd7c0a0813b066e) (w 0x1c1c0cd8743087a 0x38c39e84fb00f2 0x18de00b801b0022 0x9bc25d84cd096d)) (q (w 0x27143ae851d052a 0x18dc316844118b2 0x173438381a104ee 0x4400d84fb00f2) (w 0xd7c0a0813b002e 0x1cf43a1843d0e42 0x6862a2819b01c6 0x133639e84fb00f1)))) (q (q (q (w 0x316448d454581c6 0x18b63a78737118e 0x147425d85b50ee5 0x4ec20882770c5a) (w 0x1c1c0cd843d0282 0xa5c14a85cd0a8a 0xb7419882b305be 0x68439080e30e7a)) (q (w 0x5c00d801109f6 0xd3213bc74306be 0x11445d385490c16 0xacc19882770eb2) (w 0x13ec16f82dd052e 0x1cf43a1835f0e6e 0x6840cd84a301c6 0x6c00885450e0e))) (q (q (w 0x104c33f40e3802e 0x68612987188337 0x2aaa13bc4190a31 0x1724474434d880a) (w 0x124a2a2c41108a3 0x18cc63b460b862a 0x108c249462d89b6 0x18de47689688c67)) (q (w 0x18a4313830d0e11 0x173c3a787370f76 0x1d643ae86010e32 0x5c00d801107c6) (w 0xf8c3ac871904a6 0x198600b801b0022 0x1d242f0868d0d21 0xbf2346c57d0a3e))))))) (q (q (q (q (q (q (w 0x6f2348c4290846 0x178431641bd8cda 0x17fc09f462d98ee 0x125c61983a3073e) (w 0x6f4200869108be 0xf8c3ac82530cda 0x4fe00d80170022 0x50409e833d1939)) (q (w 0x13642a4868c873f 0x4fc1a8839f059a 0x18b400f874b0bf2 0x1d140a0813d0aea) (w 0x1d641d8871901c6 0x5c00d801107c6 0x21d209fc4cd0cc2 0x241c39e4141870e))) (q (q (w 0x5c38385fd0282 0x1d2c3ac801b0022 0x38c3a2801f00e2 0x4409f87070e32) (w 0x2242071c0170036 0x1c2a09fc3d701d2 0x11bc1e841418bfa 0xa441478859073f)) (q (w 0x133607185fb0762 0x1dca316c41b0d89 0x19861d88291051e 0x8dc0d789f1110d) (w 0xcec2be81d30b42 0x17942a5890110de 0x2674377468d89f6 0xbcc1eb83d51782)))) (q (q (q (w 0x10f407182ed05f2 0x103c201868c8e43 0x1b9c20083a50dde 0x38c148828d0506) (w 0x2f041af847f06be 0x16bc2fe870b027e 0xbcc148828f079a 0x3a407182ed05f2)) (q (w 0x28d2346c43d0e42 0xcec23f85a113e2 0x141c259472186be 0x1104223861914a2) (w 0x6bc36187210c8e 0x152c5df857d0a3a 0x1c2c1af825f04c2 0x2f043778a950e12))) (q (q (w 0xf542d785e30bfa 0x1a341e483d107ae 0x1b9c149857501d2 0xa44147828d0506) (w 0x38c17682f905e6 0x133c0ee85728bc7 0x139c0c741dd89aa 0x138c0ee870a89ab)) (q (w 0xa3c149857509b6 0x138c0a080e305e6 0xf541e441418c86 0x169411480d909cf) (w 0x10f414787090c9e 0x38c2f2854b1132 0x18662f185fd0e16 0x1f2c1cc81b118c5))))) (q (q (q (q (w 0xa0c373871110e6 0x168c2c98a670762 0x22f40b6854f0c0e 0x168426283310e32) (w 0x152c44c87090c9e 0x17f438585e50282 0x50630c86ef0bc6 0x1bf40a080711781)) (q (w 0x17f4385854b160e 0x38c17682f905e6 0x10f433041418bc6 0x194c4c9870a82db) (w 0x3641e8843d1132 0x81445e822902b6 0xa3c14987190e12 0x17942f180e30522))) (q (q (w 0x133438141418282 0x3044a941418282 0x10142218886899b 0x121c24281d1082a) (w 0x9022a7c57d0b0a 0x176448c8251029e 0x176610289148483 0x30ca2f1c29d0dd5)) (q (w 0x221a303ca870b4a 0x1034126825511a2 0xeea30cc7bb0842 0x11fa329c38318b2) (w 0x18a2330c35f087e 0x1724301840d0342 0x50453e83e30dfa 0x38c17c82ed05e6)))) (q (q (q (w 0x7ac5d0817e8343 0x16b411886dd010e 0x50c09483b30516 0x2f942f084bb0d9e) (w 0x294428e85250886 0x240c314862508fe 0xa3414186e70526 0x13ec03c86ef0b92)) (q (w 0x29f42f483e30dfa 0xbe417682f30282 0x10641af81a101c6 0x50453e83e30dfa) (w 0x38c17c82ed05e6 0x1bb412987ba8463 0xf8c37e83a50bc2 0x8c45e083d90e32))) (q (q (w 0x13ec03c86ef0522 0xbb4179814114fa 0x8c6071828d05f2 0x1c641188401113d) (w 0x29f41f186fd0b92 0xbe417682f30282 0x30c425d423181c6 0x147428f8a510bc2)) (q (w 0xa3414982530a32 0x13ec03c86ef0b92 0x50453e83e30dfa 0x38c17c82ed05e6) (w 0x1a3638c82310b4a 0x221c23c82b51071 0x16140a781d10a9e 0xd7c20a84ad0afa)))))) (q (q (q (q (q (w 0xf642f08bc10dda 0xa0c37383a7075a 0x168c2d081a10b92 0x1bf4118861d0c0a) (w 0x1a34200871907c6 0x29f427d80790dde 0xbe417682f30282 0x2de4071828d0522)) (q (w 0x169434686210e32 0xf8c37e85c90462 0xbcc176814114fa 0x189a0a0c0e305f2) (w 0x53e361808704aa 0x6862d1859311b5 0x18044638bdd0c31 0x68431242318a3e))) (q (q (w 0x2ce40238a768343 0x100c1af88f1134a 0x267a1d6c29d081e 0x6641cb4403920a) (w 0xb1c11141998bae 0x11e62fb8b548447 0x125c211842908f9 0xd14651454f8926)) (q (w 0xe1c1c783cd07de 0xb1c49b43458bfa 0x10a45c946198bfa 0x1a3612e884e8c3b) (w 0x146236ec5010ef1 0x8a2375c2550a4e 0xa1453c472196e6 0x2cc07c47378dbe)))) (q (q (q (w 0xa9a3a1c05d02f2 0x119c65147498602 0x187e2d0861e8e9f 0x1d762088a1b090d) (w 0x180c1f681070c51 0x2f9436f84830706 0x3743bd47738832 0x1cb23cbc2bd077a)) (q (w 0x6e403947b3848e 0x3fc3d9811b0c5e 0xba43c986a10d1e 0x1e5c21f844508f6) (w 0x28045cb87130cfa 0x1dcc1af878f0832 0xec41d7879106a6 0x472039c77d0f16))) (q (q (w 0xac01486a101fe 0xa845e284af05d2 0x19ac59987888053 0x11fc21e844301fa) (w 0x17fc20c85750efa 0x1df4014807281fb 0x28c08d40298f16 0x183408e4073823e)) (q (w 0x11ec423819f0152 0xc00382c300e6 0x1dcc174868f0052 0x147c3c780fd06a6) (w 0x1684301852b0a5a 0x1e4c50086290c5e 0x17a44a78857172e 0x1e1c2e8878b0efa))))) (q (q (q (q (w 0xc542ad40038832 0x2d9a003c3ef067e 0x108c2ad40298552 0xdbc1b4855a80e7) (w 0x3ac07287188153 0x12144d38a9081cb 0x3bc076859481fb 0x18416240ed871e)) (q (w 0x13fc47889a501df 0x1aac54840ff86be 0x2e4c2ad411b9042 0x47618e894d13e6) (w 0x47e1b3836d0ab5 0x6e6249849908a6 0x1e1c3c487d30e8d 0x1d7c2758b808587))) (q (q (w 0x1c4c034875288f7 0x151c1a883730b2b 0xb0c23d85490986 0x13ac03c87810c3a) (w 0x12741d883af0ebe 0x1e041ec87890f0e 0x1e243af84eb00f2 0x1e3c28f81c88587)) (q (w 0x1e243af87870586 0x7261d883af0f22 0x1c4a161c3d90f01 0x108c2c180a903e6) (w 0xb0c24b849306a2 0x1e3c44581df087a 0x1e2427580790f02 0xb0e1d883af0f22)))) (q (q (q (w 0xd441b987d30b29 0x15245c0447b8f12 0x16442c481bb0936 0x13ac03c87810bc2) (w 0x212c24a41bb8ebe 0x147429b88c70802 0x724161847b0376 0xebc3c887890ebe)) (q (w 0x1ba43bd41bb8762 0x222c63c875f0fa6 0x6ee3c481bb0cea 0x1e0c37482b3027d) (w 0x30fa0e4c75f09d6 0x7243bd42c38692 0x7260dd87891116 0x6e44a6861d00e5))) (q (q (w 0x11ee33a807387a6 0x25e2261c3310cc9 0xdcc378871305ca 0x155c2c4868106a2) (w 0x14742ba878b0a92 0x16260348c008a8f 0x79c2cac7130ef6 0x97421e8281131a)) (q (w 0x13ac2a38b07183a 0x91c12a86750ebe 0x100431486251402 0x128c30083d70372) (w 0x72423d84890cea 0x6e63c481bb0f06 0xd9c1ca87570b21 0xf3c2ee827313e6)))))))) (q (q (q (q (q (w 0x15d433a81b90f22 0x6e639784a30392 0xf7460e84c310c1 0x16442c5811f0a92) (w 0x91c313851d0a56 0x180423a878b0efa 0x7263c485ed0f22 0x15242c5851d07f9)) (q (w 0xa0412e8b07079f 0x1e0223dc4eb0cea 0x1e1c0e4847b00e6 0x1e0c03887910cea) (w 0x13ac0dc892d0376 0x16520ddc7890ebe 0x1d7c0dd81e70402 0x24f43bd41bb8f12))) (q (q (w 0x6e43c381bb0f1e 0x1ba20dcc7890ebe 0x7c42c241bb8566 0x9c3c241c989fe) (w 0x1e242c4871288f7 0x1cbc0f388b50402 0x1d423786548403 0x1a43898371013a)) (q (w 0x1e0c2fd872f00ba 0x170432d40759812 0x89c12e885508de 0x2082261c5fb0416) (w 0x1aac5da829d053e 0x6a426186bd03ea 0x594600818102d6 0x130e28085eb0f16)))) (q (q (q (w 0x14ec45f84110f21 0xb7c1a8858d0a3a 0x24bc281878711ba 0x15d426187890abe) (w 0x80403a8c090f06 0xdb423d40758a02 0x2e5c04844c38f0a 0xdc43898bb5053a)) (q (w 0x2462808575062a 0x8d41f680a107c9 0x1a0435d8677146a 0x1a9c357816b0352) (w 0xb4c4108c010302 0x14043c5877d053e 0x5ae15b81650b9a 0x1b7c51e80a10cf9))) (q (q (w 0x89c0b589c50736 0x16a42d085a7056e 0x131c5e484cb0e52 0x15242af878902ca) (w 0x1df43c385370b1a 0x173428085eb0f16 0x157c282416b85fe 0x274192858d0b22)) (q (w 0xa745da871301ee 0x1d4048816b0946 0x80460487830986 0x1d63c9877b0a02) (w 0x1e2428283cf09ad 0x260c0d040918946 0x1e442ad841106d6 0x157c59988af0c2a))))) (q (q (w 0xa745da87130122 0x162a04ec5010b9a 0x8920b5c55f0a06 0x97430a847d1682) (w 0x197432b88450b1a 0xacc4ed41a18bf6 0x2f24265855b01b2 0x5940d085490aca)) (q (w 0x17ac29c816b0f12 0x47a0b5c5c50a02 0x2ccc3c2847b0c2a 0x5ac3c38091013a) (w 0x80403a85c50caa 0x1734397877b0a02 0x30243c187930bf6 0xeb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412278300897129758772),(2,67),(3,122610379268148),(4,118761685418120),(5,16980287575),(6,14228299911),(9,119860593524869),(10,14899863687),(12,119860593524871),(14,119860593524883),(15,1335399),(16,9408979023553701060770),(18,4280131071041754701829),(19,140202833797328),(20,8449622214436684669076),(24,262473816140654823666065154054),(25,1463706163987136516),(26,73752444949314401467441285),(27,9003074083391570215053),(28,563012082607071317),(30,9003002018649834406021),(31,9445872508951670333652),(38,141304223629352),(39,8191327261155854041236),(40,999917878961578119),(43,9076770979996205637767),(45,1148550411634647175),(56,16980386007),(57,9445818456958974992436),(58,9445818402524423946281),(60,6980034645),(62,542270936400149693301561327748),(65,887284450722644065),(66,73753330465034204296323089),(67,309519165997544756919495245870),(68,113810661826694),(69,9076798003793396162710),(71,4169432590551452295173),(73,1108005919353659542),(75,936828446482432135),(82,77380661375808077051822268),(84,1013429776952729652),(86,14647097636781151133702),(87,51130982113313),(89,680108418610380838),(91,9445872495206566863053),(93,1466523),(94,14161494171),(104,508960090515497013),(107,311992929976338370547801489474),(111,9076843046385531273315),(113,1335409),(114,118207634505780),(118,74357461301979627019059332),(119,98531217821735768159494153),(120,959348644045176884),(122,14647106643980540108804),(126,8032148673972105525225734965575712),(127,54168332993090831429806595813988139049),(132,139104395993301),(134,9445818437715709345954),(138,139645896450142),(139,131948576833633),(140,9076798001594171539654),(141,11601851327383645992954925135631111592069212209156),(142,77380587593328783966003252),(143,1085491219885858868),(148,97926828761958442332684358),(151,119860593524776),(152,1182075622925584638699248678375628351238979588),(153,222108194734179),(154,9445872500154369015956),(155,218259904036963),(156,224307217989731),(159,15101255878),(160,80273342496881),(163,7423676388583081296061343298338879),(167,556722723944830673427278498912783384920110),(169,10773132750418941878276),(170,10773348923201055662084),(171,10773348927599370608644),(172,11544076420),(182,74356870735914802328141919),(183,10847144907794660253702),(184,9003096605238333579460),(185,140750105337905),(186,11678310534),(189,32989040254995),(197,68726725247027),(199,38387564205356127059632169),(200,1806001728584532012),(201,1008876142432354391),(204,3837377681477190844452),(205,436895896656183316),(207,531476438915145747),(209,90713400713236),(210,102266259734690),(213,671091873372586025),(214,1135026966690889852),(217,9334935268403494813748),(220,1044961572487684148),(221,7342299594476929605673),(222,140202833838288),(223,1013431976714739920),(224,9335151512112766689469),(225,1010193228048634083570570797104),(226,9003056068993060733060),(228,508966136889843753),(230,8412237773999182356521),(238,628947897750361596845895565510),(239,572025879736934494),(241,73753035317187856333185220),(242,77682819061747089304993981),(244,35667591764654508688728102),(247,563013729055580196),(250,33853833920188962826453008),(251,563017030140862524),(253,1085481871150817416),(254,531483586814353446),(256,9408924942412538085417),(260,58830852235349),(263,12483715218),(266,32988905898004),(270,9445872508951536042172),(272,37783285817029995511898167),(273,74357830281905344760963279),(274,34088551759894),(278,531454996156563478),(280,314474553264290113420530589762),(281,4612109407376003186714),(284,4280059002999605207060),(286,633901773896676362166604251298),(287,46733271162933),(288,563012082606710829),(289,572022031244550199),(290,9445881518899099820187),(301,126457864577158),(308,140200551743650),(310,2150098843603716459575852614696964),(312,160630890796419660827364190261152728629252),(313,77380587606848380014993628),(315,68726725287996),(319,1148557008704086178),(321,80273342496835),(322,309517049787010576661472133124),(323,1013430327178862800),(325,3689794720588882346055),(326,887298196832829572),(327,896305396087570564),(328,950348591616016516),(329,124804368744580),(337,3837377684775725842509),(338,1013430876934627473),(339,11953940565911115702276),(342,116562259910788),(343,125358017388676),(344,125358554259588),(352,508967237542346793),(353,15436669071),(354,12027736550504854511622),(356,999917878962151559),(358,117661570228358),(359,126457663250566),(369,609136020754362200886062203014),(370,13429734148748914237484),(372,15053020595190753755202),(374,923326993851793540),(376,508963938873499696),(377,932334193106534532),(379,35667149065317488052002886),(380,986377388634980484),(381,1148550411634647206),(382,119860593524899),(385,57180846399558),(389,4612194985665198686249),(390,21104030014093391959391525982865735735),(391,9076870068535266394286),(395,1153060609405583580),(398,9445872500154771898583),(410,69826572378191),(412,9445872513898734330044),(413,572024230469492830),(417,140204511600855),(418,38386103597323469354081110995491799172),(422,563013732344275035),(430,1153060608667254957),(434,1153060609002799277),(455,69823657410009289765077124),(458,633901773564598933446817456290),(462,50583239688212),(463,9408947481311798935702),(467,990910679573102740),(470,153825576576400222196313027366290872508482),(471,16980295732),(478,51682885550102),(481,1153060608667254972),(484,999917878962077846),(496,1010196854899879905402200621122),(497,1139490979067232343),(498,522469789684899860),(500,9445746394416664862917),(501,572025880072536158),(508,16980295843),(509,999917878961668231),(510,4280131071041889673301),(511,9335052421375286984858),(513,37783211962496406251806761),(515,74357793392918043961450567),(517,14610330271413866733609),(523,9335034403677772824780),(538,138553499295956),(540,633901470742785174534197248204),(541,9076798003793396162695),(551,12819202210),(552,563009333223923732),(569,6510190624),(572,3800421122591674408982),(574,1035947775090065607),(576,999917878962168015),(580,1736821),(591,216060880781411),(595,9408979014206778736828),(603,1062977070777794724),(604,9003056068993060732965),(606,468430991934283783),(608,144296673199048180279921125094338419023878),(614,972894630654484501),(617,1071984270166769830),(618,4685981958111276490793),(622,30240126844950),(623,4649142514806572949550),(627,999917329072046230),(645,287234129485814705071961055273),(650,4686036009552672604239),(651,55531042127892),(652,68726725247036),(653,572022031244877886),(660,65799361937179488720926154768555393065),(663,13429734148748914294828),(664,13429788193594314162220),(665,307042076882518952194490089516),(673,572019281593229374),(674,563009333559468052),(679,77379738971042150021243079),(684,13503521126143398363182),(685,119860593524788),(686,13503584176538181550126),(688,508963388580823108),(689,170160459558590289102537251372722829803526),(692,4949474987839121394242693149343949),(694,16106987572),(695,4612208465124576829481),(696,563000534513369133),(697,1144046262788145326),(700,972894631259168916),(704,623995533130310267332200071364),(715,139102583947318),(716,37783470270965980770877486),(719,2535588436701749242430575113371694),(731,139103254085719),(733,1112516666678870180),(738,1148540514956050484),(748,68725181440053),(753,37782916828106975261376565),(771,563000534983155732),(773,9445746397715736699085),(779,1148555905367113890),(780,8523409190731657134287),(782,9445818456959042101453),(783,37783470284474032417439805),(789,1139543212379906212),(790,563013732679721037),(793,9445746397715938083029),(794,382836208453361669),(795,563000536660934676),(798,9408812373322977894598),(800,35667149065308140458000406),(804,95043462333976993521221961664758598871750365201711108),(809,37783285817035493674246214),(810,9408947495606255190178),(812,8043739796121383903364),(814,1153061708313116862),(815,1135032458745126981),(816,508960090381574231),(818,262472306053458114634320543810),(827,1751936540138848260),(828,17614218290707897049534109230584750124),(829,1769950938648330244),(830,1787965337157812228),(831,414377898519330836),(832,1751958533056086060),(833,1823994134176776196),(834,1842008532686258180),(835,35062833733974059618172948),(837,21103888019888355279766656068941586452),(838,860252403705225238),(840,1013431426489106595),(841,534854477731978009061391564837),(843,3252503),(844,2393537278867217863065048172249092),(845,3350807),(846,29140078370836),(847,1062977070777933987),(849,139100905914530),(850,4353900032388126859332),(852,3219749),(853,3252517),(855,3350821),(857,1148550411634647238),(858,17614380549984726189074495716402249772),(859,490949539155984452),(860,1769972931565568044),(861,14352044320389790793794),(862,1783483730447679532),(863,14499618272979467206722),(864,1819512527466643500),(865,1842030525603495980),(866,4612208498112744562765),(869,1148557009375502524),(871,3252549),(872,3318085),(875,3252551),(877,14942340130748496445506),(878,17046683753),(879,14610298737421724516418),(880,1139543212245418147),(881,1148557009375518910),(883,80273342496875),(884,4058752127206894788649),(885,68727060791341),(886,1026900988382969956),(887,954843394345042004),(894,1134987379439861884),(897,1143994578694602878),(898,1080944183911415920),(899,963850593599782998),(900,80273342496822),(901,1035908187637710950),(902,1008886589873487968),(903,9445872508950864920789),(904,2393537284609763111715074948112390),(907,9003042551046480740485),(908,80273342496820),(912,311996557122578954278853246998),(913,1157564199972110388),(914,1134986279256858705),(915,688330328327572896684830023730),(916,495453140528062471),(918,140203907317905),(920,1153045214430691535),(922,77380586962747861326274601),(923,539028040743222646325279454808432212754436),(924,454910295165706260),(925,81917307691044),(927,522468140014272531),(929,534834831580289346901387812873),(932,11953940565911451246596),(934,572022030170808375),(935,8449613206687674122437),(936,522468140014780435),(939,77380587593330981109899426),(941,34088551882790),(942,563003285440143392),(946,3984965149811403989012),(959,4645206653715735568190285802274876),(966,77380661402831873436385442),(970,6510329873),(978,138546250604636),(983,3837377668281373466665),(987,4612194980714644938793),(994,9445881522747256512685),(997,32989040254996),(999,117107988676648),(1001,126449676247092),(1007,9335178533710396661980),(1028,53332622876752),(1033,140750240579633),(1038,10847144930335655264275),(1040,722988418703555085364703068164),(1047,4353868498393568501830),(1048,463924093772251215),(1049,572025880072405054),(1050,309520072839564499570345607236),(1052,51682885648454),(1053,69825297276990),(1054,1148541614803321040),(1056,1416241616446957777358985134688689933623803908),(1058,1153061708313116883),(1060,4612100383681993433110),(1061,123710025072692),(1063,531458844581601302),(1064,9445881522748330311893),(1065,7969669049061636472884),(1067,69827377725500),(1069,8744711522236567945300),(1073,1148557009576755388),(1075,119303454752808),(1076,122055858176063),(1077,1148541614937571544),(1078,140202833838296),(1080,262474119626695511910847709250),(1081,30240126828564),(1082,135255031472338),(1086,69827176546366),(1088,3173137230899041058820),(1089,30240126607365),(1090,139104663273524),(1091,262470492037476332793191841836),(1093,1080990362929848372),(1094,102266460979345),(1097,21103644531929143198848045331077283846),(1098,1153045214161248337),(1099,1153061707440652496),(1101,132503634845858),(1104,69827377766453),(1105,563012082607030332),(1107,563013728652902436),(1109,2271904730338006202848682145497134),(1111,9445881522749001547998),(1112,32039670540121858879045636),(1113,32040297805993102333558828),(1114,1148550411634221218),(1115,522450545815232548),(1116,309520072839564499570345345060),(1117,9039976579837755703462),(1118,531458844581601318),(1119,3984965149814021595204),(1121,3837377660034230853670),(1123,69827377856604),(1124,76473634987712128990462130),(1125,55531847458898),(1126,53332018872373),(1129,140750240481341),(1131,9445818464106941382829),(1134,125350030385204),(1135,279807395833728110513388732462),(1136,4612235521359776161861),(1137,508960088904769544),(1138,71939646596776409689276550),(1139,35667370430758767011749926),(1142,68725651431484),(1143,563003285440069692),(1146,4280081520999218651204),(1147,53332622876704),(1148,9445881522749001547966),(1149,9002984002601855197205),(1150,4353823453049633685526),(1151,531472589483565078),(1152,4685981958661636603942),(1153,563017031214735452),(1155,8389304373),(1157,8449599696438547349637),(1158,122058542530583),(1160,10134519860),(1161,522464290046140469),(1163,50583239294981),(1164,563017031214342189),(1165,311992929939422362203222278210),(1166,9445872513900143747292),(1167,554007631661555782),(1169,4353823444802960957447),(1171,544758907138607916221928480809),(1172,9002984003701568995476),(1174,1867893),(1175,9445818464106941358256),(1177,10810269458237556883522),(1178,68725181661237),(1180,73752924596188818204934349),(1181,140204511772897),(1184,314470321470415540720478142508),(1186,2576128490155799620174094440783916),(1187,1153045214162190431),(1188,9445818456959444779215),(1189,1153045214162247888),(1190,9445818456959042117839),(1192,4612194982366663966756),(1194,508963937061052424),(1195,56631157776466),(1196,4612208486565724725284),(1197,69827377741886),(1198,468430992404308006),(1199,1153061707239112815),(1200,16913170549),(1201,9445872513900143747260),(1202,8855473099851636269140),(1209,9445872500154570481852),(1210,8302021240249378193558),(1211,8892371100950437871782),(1213,62129655119889),(1215,4353927054535982506022),(1216,1085481869137477767),(1218,4685981958111477760041),(1219,73753182904656193365115084),(1223,734156016010969188),(1226,1008928926910283980),(1227,9261364533069014925476),(1228,77380587570812985120686244),(1229,7423673909982550660257605707481129),(1230,62128917299285),(1231,454896551270432809),(1233,4612172464368527310884),(1234,508963939007627272),(1236,2150190453584585897409895756611588),(1238,47834259185671),(1240,572022030372397118),(1242,572007736318550042),(1244,18777495598732707489532599266479063046),(1245,307042076661112988414421516332),(1246,53332018872340),(1248,563007134804648013),(1249,47832917008403),(1250,522470889196527684),(1251,69825498669088),(1252,572010485097603104),(1253,1153061709319692478),(1254,9408979020803647135934),(1255,468429892288651341),(1257,12818825270),(1258,1144053409075953751),(1259,17114833111),(1260,4353900032388126728239),(1264,140754603065439),(1265,77380661434362020106969276),(1267,1144034165945630846),(1269,140754602655920),(1270,62129588469840),(1272,531486885349703759),(1273,1139534415615606836),(1274,4649056922774018572332),(1275,140750106263615),(1276,68727262240860),(1278,972895730905170070),(1279,563013731270230075),(1280,68727262117947),(1281,9408965508355497582782),(1282,572024230804594735),(1283,1085491220020134096),(1284,1148557009576886460),(1285,307042983687519092713074475052),(1287,140203907317936),(1288,9408979023553701462238),(1290,4353679326866038972454),(1291,391858251249369095),(1292,563013731270139949),(1294,4353900032388126400519),(1295,9408974517205159870566),(1297,138553499295951),(1298,4353900032388126990415),(1299,35062686146509018503487493),(1300,1135029716073300092),(1301,860252403705200678),(1302,4280131071041889673284),(1307,69826908086366),(1309,141295700902000),(1310,468396903785209861),(1311,9445881516150925017278),(1314,572025879535558743),(1315,4612172464368527114300),(1316,468427692862652424),(1317,108312969494662),(1318,309520072507491574996653285412),(1319,2535563671855448907461402672087084),(1320,1026940575633997924),(1322,860257356004376670),(1323,972895730300797023),(1325,972895727079120967),(1326,972895723387936791),(1328,17614035657403322253988199937570127876),(1330,4649056922774018555943),(1333,623995532539951399431013286036),(1334,1139534415481462938),(1335,463926292661051433),(1336,2271899778577775274351287710793772),(1337,2271899778577775274351287710793789),(1338,277332120402588641210264829996),(1341,1884265),(1342,981902380337037398),(1343,9076798001594171441302),(1344,522468140417458244),(1345,7674777876554807648392),(1348,77380587633871627650302125),(1349,468400752277233669),(1350,604180029024783576819063898120),(1351,122408425186410819356295234),(1353,1004420928631717972),(1355,3837386691973973729321),(1356,7423673909982550660257605573017646),(1357,32039855016569794759639046),(1360,9076798001593969074199),(1362,74357461274957479163379847),(1366,9076770979996205965510),(1368,9076843046387410583686),(1369,531488534885449778),(1370,633902378359595187678180262094),(1374,15089670863666976956420),(1375,170161456337575601869779096912309474443270),(1376,130307430326404),(1377,4353895502396998729735),(1380,1148538315999994054),(1381,9002984002601856041107),(1382,5922750837791199965689772211765252),(1383,131407076188294),(1385,1044961020786016365),(1387,62128917299232),(1390,15053110685878018891834),(1391,463926290647785513),(1397,68725987065936),(1398,16106987560),(1400,55531511914578),(1401,9003074085041173471396),(1402,572025878461734974),(1403,9076770979996407218326),(1404,77380661420846272550281435),(1405,508966138500882480),(1408,9003002018649968648388),(1409,4280113054993777074212),(1410,55531511914516),(1411,69827377872958),(1412,4686022498755535159343),(1414,4612194982366664163364),(1415,4353900023590960005127),(1416,490949539357368390),(1417,36876591371247083512586293),(1419,4685981960860726591535),(1420,1153061707238989974),(1421,4538430527368699109414),(1422,1130525566757953671),(1423,5704802357),(1424,1153061705090981983),(1425,9261373532570748764310),(1426,1153060607929000143),(1428,38388006882171852031696951),(1429,631423777755100336306609701014),(1430,454892702778163205),(1431,1013431976714756304),(1432,572025879736934462),(1433,9445881521099398504670),(1435,17114521813),(1436,508966138500735047),(1437,1013431976714764369),(1439,9445881514501254799550),(1441,1153061708313141438),(1442,75323526398020),(1443,71939646596776409890603142),(1444,8523368657784919343254),(1445,68727060832350),(1447,140754603090127),(1448,3910993502292410744876),(1449,9445872513900345131181),(1450,4353895502396998885398),(1452,9335065929974743187604),(1453,36876591452319024235061298),(1455,9076770979996205965462),(1456,1153060606586691772),(1457,9002984002601856114836),(1460,9076798002144061571207),(1461,1080994217999245484),(1462,1153061706366836926),(1463,114905944997896),(1466,562982942461566996),(1467,4645206653715735392532303786188850),(1469,121510263562405),(1470,531458295094239270),(1471,77380587606848379209236642),(1472,495453140528414807),(1475,54432000286740),(1476,62129185644621),(1477,1139534415213011077),(1478,47832447107091),(1480,277331515939669825596911108140),(1481,9445818456959310561485),(1483,8389402641),(1484,2080887),(1486,1753207),(1487,563003286044188752),(1488,508963937866604583),(1489,572019281391935567),(1490,1139534415213011140),(1491,20605326119329653072614739004164243522),(1492,84024698282161779601981458),(1493,69823657410009289765052548),(1494,9408924972111030116527),(1496,2576128491667288936085707345477676),(1497,55530706485316),(1501,1026938368556441637),(1503,508967238012510256),(1504,1008926177124515936),(1505,262470492037476332790507159556),(1508,35667370430758766541848598),(1509,35667370430758766541873174),(1510,633901773675279406685503455420),(1511,454892702778335252),(1512,77380661434355422500454590),(1513,17047535735),(1514,1153045214430683344),(1515,549710667369995814319500083332),(1516,19275834343267866352692088810019897350),(1518,38387896309805347112812623),(1519,1148557008569884834),(1520,69824827506767),(1521,633902378470293669817414828194),(1522,119687567288493311217205314),(1523,1004424226764587060),(1525,1067476821644869837),(1526,12684927108),(1527,3837386689776091324457),(1528,279808000370424893023302664236),(1530,16979255381),(1531,68723168157716),(1532,1966185),(1536,463901001410486280),(1537,463904850171043881),(1540,5839167529),(1544,20771439051508284711458845205685714988),(1545,160630891567252740476532354771047632150532),(1546,9003096605238333579428),(1547,81917643251765),(1550,69827377872990),(1551,3394583752918373408805),(1552,531476439183843398),(1553,4280113054993776877613),(1555,1472713363241877508),(1557,563013732344225877),(1559,633901773527669425848832401617),(1561,68727664771132),(1562,572025879938302012),(1563,508960088904769543),(1564,572010485164728400),(1569,65894242622850078675615876),(1570,468400752277372935),(1571,572024229798355023),(1572,68726255476821),(1574,1867881),(1575,36876591452319023630835731),(1576,4280059003001081667611),(1577,3837206520499544596488),(1581,563013732343963701),(1584,508967238012370989),(1586,14647106646730057334788),(1587,436895898468458528),(1590,37783433390990833404936269),(1591,57180980633668),(1592,563017029469773901),(1593,15302156393),(1594,103913848496181),(1596,131956831232052),(1600,1139532216055480360),(1601,9408979022453518598306),(1602,1153054008510218415),(1605,999912929481638033),(1606,1013423728363749521),(1607,9335065932723455115348),(1608,7637807827212045525128),(1610,32038969464754120205443078),(1611,522450546083667988),(1613,109408386842632),(1615,62129789829200),(1616,508967238012346416),(1617,1031444175731146949),(1618,14315123807345938309124),(1619,1139532216055480372),(1620,572022029969711126),(1621,4686004449718382747689),(1625,495453140528382039),(1626,454896551404675113),(1628,55528894382085),(1629,4649056922774018629678),(1630,4353895502397200211990),(1633,463922444504588329),(1635,7268503610982702424105),(1642,1153054010859258063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2460fc86a30ead 0x2da45af853717cd 0x56438c85bb096e 0x78c06a80d301ca) (w 0xe1c2f083d50756 0x17842b4855a813b 0x686280875e82d7 0x2d41e583f70b8d)) (q (w 0x2e42e340b18162 0xea41d583f3068a 0x17f42f083870162 0x17f411140b18942) (w 0x328c29b8170816b 0x3e00780b08173 0x171c2b9819d041d 0xb2c1fb85c509b2))) (q (q (w 0x17f41c3805716d2 0x1c5c38c405785de 0xe1c397800f00ae 0xf32007c4a10bc2) (w 0x17f438c82cb01ca 0x12ec01d80d300af 0x328c5b183a50642 0x17841c3800f0ab6)) (q (w 0xb1c556400f8942 0xf542fe8387001e 0x2c465183aa801f 0x17841c383d501a6) (w 0x2c455282f88163 0x1cbc1558ca301ca 0x272058c5fd070e 0x140c2f081710a72)))) (q (q (q (w 0x2741ea80b0813b 0x3e0078503016a 0x2763c180790f01 0x462058c3d707b2) (w 0x1c24040e5870e 0xf542194119875e 0x11d417a83150232 0x4fc3c24119875e)) (q (w 0x4661d7833d0232 0xdd4338853d1799 0x6ca0f1c3d10b5e 0x15d425f8295053a) (w 0xd441ba825b05b2 0x113c35181e30566 0x494093807b00fe 0x121c096871301d2))) (q (q (w 0x1c20083510e5e 0x156c1f883f5075e 0x1e146538781062a 0x4660d0811913e6) (w 0x6ce359805b0599 0xdd20f1c1190869 0x17f443a41f99446 0xfc43c080790f06)) (q (w 0x68418a855b0846 0x128445d8084841f 0x16140ad84a90f0e 0x1a40c1818512aa) (w 0x1c4c3c7875f03e6 0x83c1a0833d06d2 0xc540fc81a106a2 0x1a43af420f8232))))) (q (q (q (q (w 0x17f41e382b305ba 0xfc43c080790f06 0xdcc08f87130846 0x68400383510916) (w 0x19ac5994223841e 0x78e11181e2846b 0x17f41ea80e90115 0x1c19e80e48117)) (q (w 0x156a072c1e30bfa 0x1c0f180e50116 0xfcc11a408b862a 0x11fc2228793086e) (w 0x10041a8808b0f06 0x1e141078315000e 0x492045c1190446 0xf2412d805900f6))) (q (q (w 0x1c21a83d501d2 0xfd423a808b0232 0x16618a836b0ab6 0xcf421880e909cd) (w 0x11d402c837705ea 0x16608c8315000e 0x3a412d800d009d 0x341fd404f827e)) (q (w 0x47c1fa804e801b 0x1234003848b00e6 0x13e04580590f0a 0x27da006c00d04b5) (w 0x1e4c42b8b31048e 0x160c0f3800d1592 0x1b1450086eb17e2 0x1df41ee84230f02)))) (q (q (q (w 0x1724003840106a2 0x1e24027878f0342 0x123408c87910116 0x166422863c801b) (w 0x2cc412381730b05 0x1643c988571116 0x342ad847d0682 0x1c2008351091a)) (q (w 0x13c3c781a1062a 0x4643c8808b0f12 0x464027831503f2 0x3424581f8801b) (w 0x3608c8315009e 0x108c2ad826f16d9 0x1e43c08315091a 0x7e40d0800d0f06))) (q (q (w 0x13e08c8575062a 0x1d7a039c423023d 0x49c3bd80d91796 0x19742ad854907ea) (w 0x1e3c137866b16da 0x179c18a8007009e 0x1e0d0808b0f12 0x14942c181ed1761)) (q (w 0x222c50087130676 0x108c03980a90f1e 0x231c0db8c390f0a 0x1c3c9860110ae) (w 0x343c180790f02 0x17240d0808b0f12 0x1e2c3be81190f22 0x162003c40106a2)))))) (q (q (q (q (q (w 0x1e0a006c341067a 0x472027c079027e 0x1663c883af0162 0x156a039ca1d1585) (w 0x242045c46708da 0x15041ae40918ce2 0x199c2fd8be281cb 0x36452b89008233)) (q (w 0xebc3bd81651792 0x82c11d411d8bce 0x3a404583c8823f 0x78e2fd8a1082e7) (w 0x55c14f802b0735 0x7e614b88f483db 0x202205ac5030169 0x1df4505844706a6))) (q (q (w 0x2d52107c61b0aea 0x1dec162815301c2 0x19ec36c86ad0d2a 0xac02386850d06) (w 0xe041ce82df05b2 0xa8c20789cf0b56 0x12ac0da820f05c2 0xebc1d8877d1606)) (q (w 0x38627a85e5138a 0xb620a3c1470ca1 0x111c1a9864d0666 0x3842d388ca82a7) (w 0x386496878711ba 0x1c4c04bc06d012d 0x6d450589c7025a 0x127451686a5095e)))) (q (q (q (w 0xbfc189831f0f12 0xa5415780570e32 0xea41d2803d01a6 0x22141c383d5194e) (w 0x13d43be80e10f02 0x15d449683af0f0e 0x162107c61b0bca 0x13d410787850e46)) (q (w 0x1662ba861b0f0e 0x14f4107c0210785 0x17ec1ff8245034a 0x1cbc4e6823d0b6a) (w 0x183c1d781e30ace 0x14ec10741e38cc6 0x17ec39781e30ab6 0xebc2378663075e))) (q (q (w 0x1d7a0f1c0590f26 0x1e043c9866300ea 0x16602c81e3194e 0xb6416f80470589) (w 0x111c1a9847e83c7 0x1de0e38076841f 0x71e24b80070925 0x2d22111c5fb0ca9)) (q (w 0x35401a42358596 0x91613c812a806b 0x17f41678349038e 0xf541c383c90796) (w 0x6e2151c45d01d2 0x25d422c816b0a0a 0x3ac0298051046a 0x14e1ea83870546))))) (q (q (q (q (w 0x14e0298b370f25 0xacc38c80d31519 0xd4236817300a2 0xe1c2ef8ca7085e) (w 0x5ae1ea81a100ba 0xd414a8acb0e31 0xf2c15985af05b6 0xe1c045817300a2)) (q (w 0x26201ac05d07aa 0x1e3c08081211136 0x11fc2bc8577017e 0x1c6421e80d3183a) (w 0x1c4c036806f17ae 0xd41758323172e 0x6841c3872f118e 0x3a442980070802))) (q (q (w 0x1e441ea83910762 0x326c1e6403582d6 0xea41d385af052a 0x1e1401a80f3070e) (w 0x1741ea81a100a6 0x19b40e3403581d2 0x162029c45b00a3 0x1662ef842f1272)) (q (w 0x11fc38983511301 0x34c0788419172e 0x1e1402c879101f2 0x10f4045846d08ba) (w 0x3a401a83d5070e 0x89c02a886880b3 0x35406985a90e32 0x1d7c0b280f90992)))) (q (q (q (w 0x17943bd80350566 0xf240d08b370f26 0x1641e585fd0f12 0x16607483d5070e) (w 0x222c0c78a5b0dd1 0x8c43c3800f0f12 0xf543c5877d0ebe 0x1dec02c878f01d2)) (q (w 0x68459b87930bca 0x22e2fe83ca801f 0x1e2444581bb0239 0x354069877b00ae) (w 0xf541c3875f01f2 0x1e4c0d080e9006a 0x1e4402c878f166e 0x10a42ad400f801e))) (q (q (w 0x15e0d884b0806b 0x187202cc9d90c9d 0x172461a40998cea 0x3c630a8ab4817f) (w 0x22ba080c66b147d 0x183c32d823d03c2 0xd62118034823b 0x48614e851f0d0d)) (q (w 0x18bc2d080730ac5 0x138c3e580c30c52 0x94c10285eb0b92 0x5ce19582f682d7) (w 0x63e1c183851371 0xd3201bc037064d 0x2c3d641b98ba2 0x18ac3aa41bb8f9a))))))) (q (q (q (q (q (q (w 0x7863ac813b01c6 0x1d5211ec1410e09 0x107c46342a381c6 0xb361c688c88597) (w 0xc9418f8319006d 0xa7445f42cf8646 0xdfc204823285a7 0x34c06a82f285ef)) (q (w 0x108c214812e863f 0x11c02288fc864b 0x2dec31540458bee 0xb7a193c53502e2) (w 0x26b2012c2a1004a 0x1a0c11483418b56 0x263a1a2c9c301ea 0xd3607184f509d2))) (q (q (w 0x1a0c463829b0d6d 0x155c4a086c10606 0x14bc15082d886bb 0x143c36d8335065e) (w 0xa841708c108543 0x143c36186f70d82 0xcbc01281288543 0xa8446383030db6)) (q (w 0x98436086d10d06 0x3741da835d15ea 0x172403c80050a1e 0xc145884025870a) (w 0xfaa150c303118e 0x263a181caf503ae 0x1b8415140e381c6 0xdae3358b4e86bb)))) (q (q (q (w 0x67a1b9c42b191d 0x175462d419f8bee 0xf3e2f8874c86ef 0x32121c5f10485) (w 0x174c615400d88d6 0x7062ee81c087db 0x248a1f8c67116fd 0x175c1fe43f58bee)) (q (w 0xfee286853287ef 0x187a1fec5d50add 0x17f407644318b26 0x10d62878a7481db) (w 0x9ca1cac6710729 0x13e404742738ce2 0x79631881e4811f 0x7f221bc4eb0dd1))) (q (q (w 0x17cc0b941fd8bce 0x11662ea895882e7 0x2f220ccc29d0331 0x1744201447b8bea) (w 0x1ce2fa80728807 0x8c2240c4e10a15 0x13fc294423189de 0x12760028710891b)) (q (w 0x1ea2258c5f10c91 0xa3c35944c3920e 0x279c00e80190026 0x19a430a8af889af) (w 0x135c27a8a5089c3 0x138446b836706da 0x19a432184db0abe 0x185a0caca7b032a))))) (q (q (q (q (w 0x2ccc32e8c4d175a 0x19a4321834d0abe 0x1e40ca846314f6 0x8f20cac07917f2) (w 0x21c42d6434d8026 0x14043bb44d79566 0x139e102875e89c7 0x112459444ff89ae)) (q (w 0x18041be84ff0812 0x14543008c710a02 0x173400285e906fa 0x12fc03c8bf509c6) (w 0x14043b0437d8946 0x1e436e807906fa 0x313403c4195832a 0x138c03c4195832a))) (q (q (w 0x65453d807886fb 0x2fc0da88b6832b 0x53a271c5c904a2 0x53e17486010b92) (w 0x18a227fc255017d 0x1f621efc60307be 0xd64633450b97ea 0x14ce50a817e8a53)) (q (w 0x75c2bb832f0869 0x256c60e847f1282 0x14d44cb8962886b 0x252a29cc5dd0ce2) (w 0x1f6a29dc45d0c16 0x19922a3cbf50016 0x151c3f5456387ca 0xbac58e82e28a8f)))) (q (q (q (w 0x3072171c5c10b72 0x3072175c3310666 0x1d9a2b2c32f065a 0x132a2b3c7770016) (w 0xb6a2b4c1d303ae 0x18ca2b7c2dd0e92 0x594320457388ae 0x22da2bcc5e709d6)) (q (w 0x8dc56e45898b9e 0x164620981988b17 0x21ca022c0430089 0x164e2e788b7192a) (w 0xe641bf83811535 0xbec40b4595873a 0x2ea22ddc15b02ca 0xe0417489450d36))) (q (q (w 0x212a2e2c5ab06fe 0x2fa2e3c1c70132 0x215a2f9c52d1846 0x10144da8483020e) (w 0x11141814483888a 0x183613781008c17 0x1e3a01dc03b0975 0x118c0e3461795f6)) (q (w 0x14945f88b808c3f 0x18a428c85a10c06 0x14602887848c5f 0xeba318c00f0f01) (w 0x1c41d74633801e 0x17f406f46418f22 0x5940bc8789095e 0x2fc407f40df82b6)))))) (q (q (q (q (q (w 0x1b7c45886d703d2 0x5f425282c10666 0x1e2c29085230b22 0x23c4e283b10efa) (w 0x2ecc15980df00c2 0x19043c289a506be 0xebc3bd829d0bd6 0x128c3c885090b96)) (q (w 0xeb2047c4f30aea 0x1e1404788bf07ee 0xec43be878b0c82 0x1e44279829d075e) (w 0x23e3c883af0c62 0x37e3c985e50461 0x1e4a07fc5ef0a29 0x1e2c11841e98462))) (q (q (w 0x100446343338efa 0x1442488793075b 0x10f41af878507b2 0x14604783510a3e) (w 0x168c21882d11071 0x13cc28f89030a32 0x100441e81e885a3 0x185c3c283d905a2)) (q (w 0x2742c2835100a2 0x1df43c583b10bd2 0x23c28f84f30aea 0x3c20f878080a3) (w 0xb4c04780510f06 0x1e04047851f09e6 0x1460288783001e 0xe600780390f01)))) (q (q (q (w 0x1e2c058805301bd 0xe4404e808f0efa 0xe43c2405389e6 0x13cc1c8809d00a6) (w 0x3d41154039811e 0x5dc302840b0ef6 0x268c481818b029a 0x147c279877d0f16)) (q (w 0x3c3c185e900a2 0x14e04780390f02 0x2c60298419011d 0x20f443584550151) (w 0x2c43c283d903d2 0x1e0c2f480530802 0x1c4c01c8781001e 0x1df43c5805103e6))) (q (q (w 0xad45244039811e 0x17dc47f822880a3 0x23e1a9848480a7 0x1bdc174852f07d9) (w 0x37e2f08c148163 0x1d20a6c2310f0d 0xba203ac6430cd6 0x108428c417382e6)) (q (w 0x11fc18286248317 0x19c408641e9882a 0xb7c1ac85c4821b 0x50c4cc8295072e) (w 0x17ac60081810352 0x156a0d4c1650a02 0x1fc6488095059e 0x6a402e80690e26))))) (q (q (q (q (w 0x1e2c39780e9089e 0x1e043af877b0efa 0x3942ee83b10912 0x18443c48413188e) (w 0x7041f885bf0bfe 0x14d4048821d123a 0x1e4c39780e10bba 0x19c43af878100ea)) (q (w 0x28f4062888080ff 0x1ca40b2859508f6 0x163419385490f12 0x177429a8091041e) (w 0x1fc0708401000e 0x1e2c39786710a02 0x1e4c244877b0efa 0xec43af878100ea))) (q (q (w 0x29c42e28af080ff 0x1714083823281c3 0x17ac0f488f701c2 0x18043148625036e) (w 0xe72072c411041e 0x41e3ae8297021e 0x39422080e10822 0x17ac3be878b041e)) (q (w 0x6dc3bd83b10aea 0x1e4c30086290c4a 0x1e14208848900ea 0x1d7c03f87910f02) (w 0x140404e40758f0a 0x132203ac75f00ea 0xdec2d3822b1542 0x16ac393407f8b56)))) (q (q (q (w 0x58c030811a81c3 0xe742ca8297053e 0x3963bd877d0f16 0x19f40b180611041) (w 0x46e3bd877d0d56 0x47e304825f023d 0x32c082811b091a 0x1104072810f018a)) (q (w 0x1e2c209820f08fe 0xd7c01c877b0efa 0x1d7c2b684890f02 0x39603a878f0f0a) (w 0x414f82c51371 0x38426b820d0236 0x2e9c2a5864b0c8a 0x111c20886970dae))) (q (q (w 0x2724294848701fa 0x1e2c1af80e515ae 0x12243bd85eb0efa 0x15b43c080790072) (w 0x1d7c3c280750f1e 0xf7c08783e48003 0xd7c208847f090e 0x1df43c5891a81c3)) (q (w 0xe043a840e588fe 0x18450086c10d06 0xcc414f81eb05ba 0x3840728c6f05e2) (w 0x11fc03c877d0f16 0x722070c35f0822 0xd7c07080e58a4e 0x1e4c4eb87910c5a)))))))) (q (q (q (q (q (q (q (w 0x1e3c2b6809d0002 0x1e143c0848900ea 0xaec2ae40018ebe 0x1b6c36786ff0252) (w 0x2bac221843f17ca 0x1e2c2c2857d03a2 0x1d61af83910efa 0x114033819f0065)) (q (w 0xad402884430252 0x2efc0eb82248067 0x88404381eb02ba 0x4a41d9828b0772) (w 0x2d2c21f8be50d9e 0x1df43c580750066 0x1dec2e483910bd6 0xd12022c35f0ebe))) (q (q (w 0x1b0426f83110536 0x18140f586bd0226 0x121c31285190b0a 0x39402284150a4a) (w 0x17ac3be878b06be 0x1163af877b0b92 0x1e243e98549086d 0xdac13781b30cba)) (q (w 0x19ac3c1877b087a 0xacc35987d280a3 0x3861b581b280eb 0xeec2d38a970f12) (w 0x1143c7805100ea 0x1e4c3af877b0bd6 0x1163c3800f0f06 0x1e0c4f582470005)))) (q (q (q (w 0x804000866b001e 0x1e3c3af877b0f0a 0x402284a30072 0xe3c9875f0f0a) (w 0xd7c2a880e51289 0x942f980328073 0xad41a985a7077a 0xe45f788ab17c2)) (q (w 0x120c57a83cf03d2 0x1e0c222860b148a 0x1724001800f0c02 0x1dec2f5877d0f16) (w 0x41c8875f0f0a 0x431987910a02 0x110c23f40018ebe 0x6543c1400386ae))) (q (q (w 0x41ec83d70f02 0xce30a8342804b 0x171a01cc45d0f05 0x1160008675004a) (w 0x1143c081950071 0x433a8025038e 0x1e4c012861e8073 0x1e4c000866d0002)) (q (w 0x14617a80f0808b 0x1e441d780710001 0x3c609f800080eb 0x1e3c3bd85eb0665) (w 0x1baa07ec0450072 0x3f409c86c3081a 0xe0c1df821f0b5a 0x20cc1e782ff029e))))) (q (q (q (q (w 0x1df43c5843d1096 0x12fc30085c90bd6 0x1dec00085510aa6 0xe43c780f10f06) (w 0x912082c04500ea 0x1d7c042871300f6 0x71c0ca87810bc2 0x44e00080390f1e)) (q (w 0x1be03780d501f1 0xea401a82791919 0x1bc38c80d30716 0x2143af406f8002) (w 0x44c03781a98e26 0x71c0ca87810bc2 0x1be00080390f1e 0x16f41a7808909b1))) (q (q (w 0xe9c1d58007006a 0x244407380d50556 0x1784082854900de 0x3c43c181950f02) (w 0x1e041ec84a10002 0x3c43c18001032a 0x17ac3be878b029a 0x1e3c02280750ef6)) (q (w 0x1e01c856d0072 0xd60d0804f0001 0x1e0c5d8852709fd 0xd4037c781001e) (w 0x31b412f826107d6 0x1e2c00381a1160e 0x1e3c3bd85eb0efa 0x1d430085c90072)))) (q (q (q (w 0x1e2c0374007808a 0x180463680358efa 0xfac583826104be 0x222c3c785c918f2) (w 0x1dec2f580450072 0x40038c79009e 0x135a003c0750072 0x53c1da820b01fa)) (q (w 0x1e0c22482a100a6 0x1c159877d0f16 0x15442a98601097e 0xe43c7877b0bd6) (w 0x13e022895b0b92 0x174004c0250011 0xf942bb80c105ba 0x1df43c5866507da))) (q (q (w 0x1e3c2a8800108ea 0xec44ad85c90072 0x11400787810542 0x13e02780070566) (w 0xdfc17b8c5110ad 0x1e2c2938087149e 0x1142a885530efa 0xb2c2e480390f1e)) (q (w 0x30843c14053808a 0x14c3c0814f001e 0xacc3be878b0542 0x17ac2a88553000e) (w 0xe43c780450ef6 0x1dec027864b04be 0x13e01c856d008a 0xe43c7803507d5)))))) (q (q (q (q (q (w 0xd63bd85eb008a 0x31435e811b0ebd 0x2a046248527005a 0x1e2c20483ed07ca) (w 0x97c130803507d6 0x6843008c6d160e 0x1142e4877b0bd6 0x14e02780390f1e)) (q (w 0x2407685b50075 0x10f4397802510ea 0xa545ee851d0bfa 0xacc2b282dd00ba) (w 0x199463788dd0942 0x423a819500a6 0x2741f5877d0f16 0x97c13080350722))) (q (q (w 0x17ac3008c6d160e 0x1e3c02285c90ef6 0x1c0d0804f0072 0xb1c4f98b3a8013) (w 0xebc22e8025000e 0xd600080090f22 0xb6446e85dd0351 0x3c3c082b3006a)) (q (w 0xebc0d080390f1e 0xee0048791000e 0x2a453680bb0599 0x177425084910076) (w 0x117401a82d911ba 0xb1c3c089f3004a 0x1e441d7800f0bfa 0xacc00081a10012)))) (q (q (q (w 0x10dc3af4001800e 0x1e2444580070566 0x1dec01c80450002 0x93c19789448003) (w 0xc043e5883b0c9a 0x23341ce85a306fe 0x104c23f85e5019a 0xdd419f8014800f)) (q (w 0x1b404d80950632 0x574299400980f6 0x5622f8948801f 0x21aa012c3950c71) (w 0x29f201ac42308aa 0x238201cc425085a 0x185432d403b860e 0xd041fa40458bf2))) (q (q (w 0x191c361858a809f 0x2c2854053846e 0x20ec5d1894480db 0x1d61af8b9e80df) (w 0x1f8a044c0eb0469 0x14204ac7f306fa 0xb941ce405188ca 0x27620084028137)) (q (w 0xe9a054c4190805 0x39e2008623198e 0x1faa076c253017d 0x1f52078c5e90bce) (w 0xfbc24c40fd920e 0x6543f24105892e 0x41417e41138fea 0x163429b8504820b))))) (q (q (q (q (w 0x1474076411b8b1e 0xec1bf8a70829b 0x6dc0a58399073a 0x18042288c330cfe) (w 0xddc44341a18b92 0x2fc0da82148353 0x7a421a41c184a2 0x9541268483118e)) (q (w 0x106430085c910ae 0x7262db87e6838f 0x256a036c06d0fd1 0x115402241d196a2) (w 0x1d9406080e68403 0x249a073c14b1346 0xd2c269409d813a 0x147c2e888b88417))) (q (q (w 0x147c2e88834841b 0x37415e83bc843f 0x6a648c81a88467 0x8a411380490939) (w 0xe4c2f14235840a 0x13c428f821f0242 0x87e075823c8243 0x126211bc56b167d)) (q (w 0xe3a126c42b185e 0xfd4018421f843e 0x52c1028005001e 0x87e5d5821e8063) (w 0xc2145c0e913f9 0x1a4c10640318bee 0x1d9a106c51f148e 0x4c621429b853a)))) (q (q (q (w 0x7400c834c853f 0xa7e00c829e857b 0xaf2162cb891161 0x3292165c427085e) (w 0x114c09742cf8d76 0xbd6640833885a3 0x15cc04c8cd5025d 0xbde65183a48133)) (q (w 0x27c42ca42fd864a 0x18f41a388ae860f 0x2daa188c5fb08d6 0xe9401084651946) (w 0xbd4428811d0f8a 0x17ec1c383111902 0x183c00585df0ed2 0x1de208ec72b0cce))) (q (q (w 0x1a3400042f588de 0xc462f585b10cb6 0xfcc32d825d1091 0x94c3e78a6b0752) (w 0x3641888b6908ea 0x10642fd83870796 0xc4608e80010eee 0x24a415588a30ed9)) (q (w 0x5ac3b787cf043e 0x1cac3b1800104a6 0x2da408e87770832 0x19ac3ba85fb070e) (w 0x94c451416b8622 0x5ac2f080010eda 0xbd4188866b0eea 0x1de408e87770832))))))) (q (q (q (q (q (q (w 0x2f6429586de82d7 0x30c0648a170cfa 0x1f2c28c85a30c06 0x81412985711866) (w 0x400182f58b92 0x1dc43b183118eea 0xc6608e87770832 0xbd461985a31061)) (q (w 0xc9e000841904a6 0xc643358b330ede 0x4743bb87710ec6 0x170430a8a6a865f) (w 0x47423a80c1065e 0xcc65fb8000865f 0xcbe08e8777065e 0x16c432d866b0631))) (q (q (w 0xc66137832f0b5e 0xbd4619832b123d 0x11fc00085eb04a6 0x1da418c843d05eb) (w 0x4743bb841902d6 0x4763bc87710ec6 0xdf40b5c9070001 0x275c3bb431997ea)) (q (w 0xc643b4832b82d6 0x4763bc811d0ece 0xcac1c8847507b5 0x1dc43b183268633) (w 0xbd2193c3190ace 0xc9c3b7855f13c2 0x10643b887630cd6 0xc443b483190ace)))) (q (q (q (w 0x1d8c3b485670832 0x1d9c1ea83190ee2 0x4763bc811d0632 0x322a17ac9070ecd) (w 0x4743b0431188e2 0x474013876a823b 0x126c2c043198ef2 0x141c28f8b810eda)) (q (w 0x2fe411b857f0ede 0x10a419283a10746 0x1d9c2ba8497092a 0xc9e0ca85670c36) (w 0x4743b584630ef1 0x79c469862e8657 0x280411b83270ede 0xc942a48bf90dd6))) (q (q (w 0xcac24a865d0802 0x15d43bc866d0ec6 0x6542b385c90ece 0x4743b583190ed2) (w 0x4ba11bc77904de 0x122c18a800d0066 0x6543b482370cda 0xce3bc811d0ed6)) (q (w 0x116c01983d70925 0x1dac33681950ed2 0x219a019c779023a 0xc9e0198319823a) (w 0x9bc5b6832510d9 0x8dc08e876b0cda 0x1de40198767064e 0x2641c883188067))))) (q (q (q (q (w 0x1de408e876b0cda 0x2b2211bc0330eea 0x4bc270843b04b6 0xf5c013894d06da) (w 0x6543b4845b0bf6 0x1dac33682370ece 0xcc3ba8779023a 0x476254839c8067)) (q (w 0x1d8212dc51f01d9 0x97428d40af815e 0x1dbc095854b098a 0xf242fe82b30586) (w 0x179421e80e90796 0xc66019857517f2 0x2b5c23f80af0001 0xf541c3835f0632))) (q (q (w 0x29ec05a8c4c815f 0x1d9c03c87688633 0x7dc53988c6864f 0x110430084110542) (w 0x1be40a342a1888e 0xcae1a984770d7e 0x2e4a197c0790acd 0xcce4a6812f085a)) (q (w 0x2e219cc46f0f19 0x28142c140b98bc2 0x2c3ee433f8aa6 0x204c1604341903e) (w 0x1b8c47c87e10a92 0x17e439e827f0cce 0xd0c49d81c88687 0xec430785f904de)))) (q (q (q (w 0x27541a1c0790016 0x224c6558592868b 0x8cc0cf83cf0002 0xd042f48345088a) (w 0xd0c3f2861b0376 0x186c19780790016 0x8ce33883648377 0x3643f284631631)) (q (w 0xec1ad82de865f 0x135c05583c08077 0xb5c33e8569031e 0x1234636830b05aa) (w 0x154c5028b09067e 0x18042e48501031a 0x19c03085e5066a 0x6fc3fd40ab800a))) (q (q (w 0x45408b8351087a 0x15d428087dd13da 0x634210814e831b 0x2ac04388c70802) (w 0x142f283350c86 0x3d436482628157 0xb5407286bd0322 0x20e457a8303077e)) (q (w 0x2ac17383830892 0x19e00280670bca 0x32055c2530001 0x229a006c0270cda) (w 0x53e25b80010286 0x61627e81f30309 0x31120c6c0cd0001 0x55427d818f83d6)))))) (q (q (q (q (q (w 0x14e435681690fe2 0xa5c3f486db110e 0x1ec43f68595053a 0xe7414a802f0286) (w 0x9242e6839906fe 0x19fc48981b1048e 0xe41948001019a 0x1f542e685970802)) (q (w 0x124c22b8a7c8073 0x5a601c86730e62 0x12ac2d380cd0a2d 0x173403684f5053a) (w 0xf0c28e80010faa 0x2a0a0dfc0390ce6 0x21438e8369111a 0x3dc20b81a50ed2))) (q (q (w 0x18ec27d86110c26 0x8742ee85410fe2 0xf0c3a08169037e 0x6fa07bc0390ce6) (w 0x19cc1e180f70a7e 0x91c48940398072 0x1f542e680010072 0x3f404a40398b2e)) (q (w 0xb7207bc0390002 0x12da0b4c56505d6 0xb742d9815b080e 0xa540a1851d0b06) (w 0x25ec1b180850306 0x7cc0348955030a 0x224a0c2c4fb0aea 0x305c1d441a584be)))) (q (q (q (w 0x6fe1ec83890002 0x9f61ec827d0e61 0x1a140aa8163031d 0x166436d82e90d5a) (w 0x146406186030a4a 0x1fcc0c7c5710c52 0xca413e84010856 0x1fb42518029057a)) (q (w 0x15d407b83d90f62 0x173c10b802b0182 0x9f63cd87cb040a 0x8343f986730499) (w 0x15d407b83d90fd2 0x8363cd87cb0182 0x63a09ac6730269 0x8143d887ed0802))) (q (q (w 0x12fc459418f8056 0x32ac0518507023e 0x14943b48285096a 0x2fc2d686290a3a) (w 0x1fd4020860109c6 0x170c1c5866d0e0e 0x63c1d4873106f6 0x4d43f9877f0556)) (q (w 0xa413e82bd0652 0xac10684a30bc2 0x173c06082170286 0xf643f682050f96) (w 0x15d45ce879b01ee 0x178410640418002 0x1042118001037e 0xaf2020c79b01ee))))) (q (q (q (q (w 0x28e33989730e62 0x29fa09ac59b1635 0x3114341418f8bf6 0x35448541bf84da) (w 0x89c2d48a96841b 0x13ac2f482bb04fb 0x14043b342e782ca 0xc0e3ed87d50376)) (q (w 0x165a194c25308b1 0xd161d883438016 0xc743988b610cb1 0x10ac5c586a30ce6) (w 0x1e6c39983d3174a 0xd1e3d4879d0f32 0xd161a383450f51 0xe21a3cbf506f9))) (q (q (w 0xd1c3ce839100e2 0x72c13083450f52 0xd162f28b088073 0xe0411580731101) (w 0x17d413e40738b56 0x257c374427d82ca 0x8e21a5c27d04ba 0xc5443542398bb6)) (q (w 0x662013c45b004e 0xd3614e85d1149a 0xe641ce83090b89 0x1ce2d38072869f) (w 0x17ac0ea81d71179 0x644364826486af 0x7ac1ab85828323 0x32d43f4436389fa)))) (q (q (q (w 0x29f4123892f0a06 0x22d42af8469141e 0x9bc33587410202 0x2dbc08d436586d6) (w 0x1ba4234854914fa 0x2204021804b0696 0x9ec3e58a3d0142 0xdac33587b1048e)) (q (w 0x17ac2758165045a 0x1da400083650fd6 0x22040508bf68237 0x1fcc600806300be) (w 0x283c365871d03ce 0x2b7c3f4811b0e5a 0xd943f58165045a 0x43b487b10bd6))) (q (q (w 0x28f444040638f36 0x18c3f840a18f96 0x46e12987a880c7 0x8b612984190c0d) (w 0x9ee1c58389053d 0x26214fc3470acd 0xd961ec80998cea 0xcc1b281c70ed5)) (q (w 0x4ba0e3c29f0ec6 0x29ec62683190172 0xb0c122854e8173 0x1174074813f0bfa) (w 0x9161e9838710ea 0xd9c33a8947038d 0x1d8218cc2450ed2 0x2ac42b80bf061a))))))))) (q (q (q (q (q (q (q (q (w 0xcc18c87750462 0x17a414f87630ee2 0x1d82186c2450ed2 0x9143b4829f0662) (w 0x14240ee43198182 0xea42d785b30bc2 0x158413d82b30ede 0xe9c14a831305b2)) (q (w 0xd4401986430632 0x2fe43ba830d064a 0x77612287690132 0xcc3b187710461) (w 0x17a414f80990eea 0xda18cc2450ed2 0xbf42e18001029a 0xc643b685e10552))) (q (q (w 0xa7c186832505de 0xcc0ee82450ed2 0xaf40ee8286806f 0xf6404c830d006e) (w 0x2660238684806f 0xa7c5a581c70ee9 0xdc3b58033088a 0x2e605c8bf8829b)) (q (w 0x30720e3c5e115e5 0x1a0454789b103ae 0x83c37886f514e2 0x7762f286230a5e) (w 0x221a122c3570c9d 0x228411b428797ba 0x8de00080370ed6 0x2e60a680b90ed1)))) (q (q (q (w 0x184438781e50c7d 0x2e429a84a1084e 0x136c6268bf914f6 0xf5411b87770bbe) (w 0x48a05cc14d0ed2 0x3ac1e68055089e 0xc5c48e8ac080ab 0x34c08180550b72)) (q (w 0xe9401e819d0f9e 0x1cac11983f10752 0x13438785df070e 0x1dac057877507aa) (w 0x1ddc0a68769006e 0xacc5a24037846e 0xa54074828b01f2 0x11b4164831f1252))) (q (q (w 0xf5405c80371902 0x177c0a687690e56 0x201bc2370eee 0x168c038876b119a) (w 0x1da401b87670676 0x1d9c0ef83470eee 0xdb4168403d806e 0xf5c5ea8493129a)) (q (w 0x29ec19380558cea 0xdc01e8775097e 0x40038760807b 0xdc3b387630ee2) (w 0x8bc0db81dc815f 0x7dc20888c703d2 0x2e62e686011066 0xf4057c0af0ed5))))) (q (q (q (q (w 0xdc17a403d8066 0x40e409858481d7 0x1d9c0ca80550ed1 0x2be01980af006e) (w 0x21d41bd89350ebd 0xc9c2fe80750ed6 0x1d9c057877517f2 0xf601e876f006e)) (q (w 0xc9c038899d0ed5 0x1d9c057877517f2 0xf601e8777006e 0x7e42d580b30255) (w 0x76c3b08b7d110e 0x1d8c3b881cb04d6 0x179430081f7036e 0x17340198411118e))) (q (q (w 0xc3c0ad80370ece 0x2512057c4a109a2 0x2bc2a48b07020e 0x231c0fb81b70ec2) (w 0xcc3008441088e 0x1d8c3b887770822 0x1d9c2fe803d087a 0xbfc4c340af806e)) (q (w 0xd7c64f8ba70a3a 0x1104223877517f2 0x128c3b1803304e6 0x177430d8037007a) (w 0x41e1af8c9e8167 0x2bc25085490165 0x104c0c6839c8167 0x177425982950247)))) (q (q (q (w 0xdc3b380af0942 0x192c1138760829b 0x1dd416681070406 0x147429f8535025e) (w 0x56c01985e5029a 0x2cc26784d1058e 0x128401e80af0bba 0x1c43bb40af8bfa)) (q (w 0x2be057876b01d6 0x2059c0710ed5 0x2d6c35f40af815e 0x1240b786b1093e) (w 0xcdc27382270452 0x18b43008b07068a 0xf425187630ee2 0x140c3ba85cd097e))) (q (q (w 0x179401b8767015e 0x1652075c7610066 0xd7c2238ba10982 0x12405988bd046a) (w 0x1ddc3af884f117a 0xf43b1877101d6 0x1dd42e684bf0762 0x1d9c05784db0a06)) (q (w 0x1d8401985e5006e 0x2c4c1bd88748167 0x1ddc27186bd026e 0xdc3b3877100e2) (w 0x191c00087610bca 0x97c130803d0bfa 0x128c01987610166 0xe0462740eb897e)))))) (q (q (q (q (q (w 0x53636a81e2825f 0x6bc5d386b9052e 0x111c0838bbf010e 0x3ac3b5835f0882) (w 0x2cc325826104be 0x140c3ba80330ec2 0x1dc425f80af09b6 0x128c01b87670ec6)) (q (w 0x1aa057c3b1007a 0xb64011808d057e 0x14a4344839d134a 0x2e9c35c840f052e) (w 0x41c5df8087035e 0x1dc41af8441088e 0x139401b87670ec6 0x1ae2035c76f0a96))) (q (q (w 0x1b942c1857d035e 0x1dc4332844d06b6 0x152c27283b10ec6 0x10f41a88b2e811b) (w 0x2b43af40b3807a 0x1af436382630e52 0x160c2be81af0d72 0xf941f3864f0166)) (q (w 0x17b43b18771011a 0x1ac3b5854b09ca 0x1dbc2e684a3007a 0x1ae01b8767015e) (w 0x6bc28e814f07f5 0xbc414a85a90afa 0xb846378a2506aa 0x1d9c28385cd00d6)))) (q (q (q (w 0x17b401e84a3006e 0x1dbc2a584e50aea 0x90c3b0406b815e 0x4d2046c76f0a96) (w 0xd7c075c33f1742 0x1dbc2a584e50bda 0x152c2f680ea826b 0x1dac3b784e50166)) (q (w 0x2bc046806b026a 0xa5c1ac82d880d7 0x40668238811b 0x13410e8413048e) (w 0x1ac3ba80370ece 0x123c171847c8167 0x18441eb85c1078e 0x1dac33787df062e))) (q (q (w 0xf421e85350166 0x2ce057806b0eea 0x15603580550ee9 0x1654538810f0a51) (w 0xa8446382bf036e 0x1104223841103ee 0x3ae30084e90b9a 0x1ddc07580550ed5)) (q (w 0x1d8c3b8806b0166 0xf425180370ece 0x12d202ac0af0ede 0xca035c4b31496) (w 0x1114019405580aa 0x1da401e81950ed6 0xf601b876700aa 0x15601b816b0ecd))))) (q (q (q (q (w 0x4aa057c9070ebd 0x1c43b440b38586 0x4d601b8767032a 0x24ca02ac0550eee) (w 0xbc0aa837f052e 0x22f4024884e829f 0x56e32180328093 0xe0402380cf184d)) (q (w 0x2341ce89a503c6 0xd7c2ed829703f2 0x176c0568594819f 0xe74107814e82df) (w 0x19fc11c81b1119a 0x128c3b18771019a 0x1543b5803d0802 0x56c3bc80370ece))) (q (q (w 0x1afc0a6403d8ebe 0xac1098abc80ab 0x6644e2839d05d2 0x83c626852b0a5a) (w 0x1ddc20888c710ae 0xa6c2eb87630ee2 0xdc3b3803d0eda 0xb7c0238676829b)) (q (w 0x2364e7808d0d4e 0x66202bc1b700ad 0xcac0f1414f983e 0xfdc25586d50b42) (w 0x103c2eb8a0b0d7e 0x14c405686f282b7 0x168416c84ab0572 0x175c0ad815306a6)))) (q (q (q (w 0x23456640ad881e 0x1294505802b0702 0x22fc107839d15e2 0x152046c5d7138a) (w 0x168420781530656 0x17941fb84ab05a6 0xcca02ac5d7138a 0xf4626415b863a)) (q (w 0xec401b8327031b 0x1ddc1eb815a833b 0x1da401b8767015e 0x33404640af833a) (w 0x186c0cc8b05036a 0xa6c0c6814d00aa 0x2bc3b584130066 0xdc3b387630ee2))) (q (q (w 0x15d40ce803d0eda 0x19d40a6876a80ab 0x1542ba804d0066 0xd7c09a876a809b) (w 0xf43b682310eee 0xcc2f287710ec6 0xb1202ac04d0eea 0x83c58283970196)) (q (w 0x11c038876b0826 0x175c02a82d905be 0x6743b480370ece 0x1db457682310eee) (w 0x17943b88763007a 0xa6c02687750066 0xce01b803d0eda 0x3da01bc5011889))))))) (q (q (q (q (q (q (w 0x2c9201ec39117ea 0x192c4ab40478ce6 0x2a5c1a585a70226 0x118401982e7086e) (w 0x3dc18182bb09d2 0x11c3398071007a 0x1362808032808f 0x44a02ac209100d)) (q (w 0x216c5e88593034a 0x75c12e80db01ba 0x9f42bc80310a92 0x1f7415d8033086e) (w 0xf407b83730606 0x19cc30d800500e2 0x4242ba804d008e 0x18ec30880a2811b))) (q (q (w 0x28e33985df07b2 0x259403684a70fc9 0xaec01986e90902 0x1f543ee83030376) (w 0x23402685cf0146 0x11c038803d06e6 0x1204258832e8147 0x324019821708f2)) (q (w 0x142e787cb0186 0x1a8c12382050ce6 0x1f7404687e10546 0xf43ea80a30606) (w 0x34c03e40af80e2 0xaf413d888d16b2 0x83405b837900ee 0x2bc1ec824d0932)))) (q (q (q (w 0xdcc05182570d46 0x2341518071007a 0xf60008673008e 0x11e13085f10489) (w 0x18a203bc34d0f5d 0x8c04c407d91f6 0x4c2011c2df05b2 0x22dc064810b023e)) (q (w 0x215c271804716ea 0x94c10285cf0c02 0x2fd43fa408d903a 0x241c3cc40998fca) (w 0x2be27c809c8147 0xd2a05bc03d0f35 0x28402582cb08e2 0x59411580c30faa))) (q (q (w 0x1e6c10287cb1226 0x15d433385cf0f62 0x151c123806309fa 0x11fa025c74104fe) (w 0x197421e84850222 0x2861af857d0a92 0x32e12387cb0f35 0x1f54428851d0141)) (q (w 0x3c402580cb019a 0x1d0412c827f04d2 0x13f405b87e70cce 0xd7c081404b80c6) (w 0x18c333874117be 0x282428e80b70fce 0xc8433380a50bbe 0x12c2ef88631412))))) (q (q (q (q (w 0x28603184fd0aea 0x1e6c2a3826d098d 0x10cc32e80450a92 0x28244318321132a) (w 0x2eec12485dd17be 0x16742d383810292 0x26f434e867f0472 0x1d043d887ed0826)) (q (w 0x1f5402587e70cce 0x18c27e80b70142 0x11605087d5019a 0x1e2025c01f0e95) (w 0x108406b40a189fa 0x169c6198839081a 0x10dc264854d0b42 0x2962fb81650576))) (q (q (w 0x1f62ea807d16e9 0x4e2065c25304ed 0x173c2f58221014a 0x2a62052c2530a02) (w 0x5dc2d686010b32 0x1b0c5c681370e02 0x5241028a610d7a 0x84c34540d78296)) (q (w 0x200c28e80bf06ee 0xaec3fc86b3182a 0x17ac3fd80050566 0x3760a587f70286) (w 0x404335834b0ff1 0x22f412e81a51006 0x19dc366856f02f2 0xeec1e0843d01b6)))) (q (q (q (w 0x52c3fb85e101ba 0x1f5c3fd80050292 0x8142f583f50a02 0x22d419e858e81e3) (w 0x19ac359855f0366 0x3c2c941018a06 0x14043fd80050207 0x42610285eb07ea)) (q (w 0x22f40d281011005 0x2a5c2b787f902f2 0x178433b80dd0d9a 0x3c43fb85a7070a) (w 0xfd408481490296 0x141d880790fae 0x8142f587450ff6 0x11bc30640dd8a02))) (q (q (w 0x1e7406e800081e3 0x1f9c0e488010066 0x53c3d7411181e2 0x1cd414e87390726) (w 0x4d601984f70263 0x2f0209cc7390065 0x320a6c46d08ce 0x14f45a9400d87ae)) (q (w 0xe601c8b08829f 0x1e6a0adc60f13c5 0x15c056418d8686 0xa740cc87af138a) (w 0xa0c0a0814b0272 0x13dc2e585e50dce 0x4d437640578066 0xeac10281aa815b)))))) (q (q (q (q (q (w 0x1bbc2ef83d50e12 0xa441f18707015a 0x2b601986ed051a 0xfa4156858701bd) (w 0x19d42fe897709a2 0xa4c11e804b07ae 0x4e6146813d1496 0x12a0ccc03d0e11)) (q (w 0x8f409c819d8a06 0x19d429d4139851a 0xac415783d3047a 0xf6450341398272) (w 0x69611e83130636 0x1a7c2c38b470095 0xabc146813d0526 0xabc0ce823d034a))) (q (q (w 0x6ae0d2828d047a 0x6be146819d0479 0x125c1f4820b0d21 0x6bc02583d90932) (w 0x8f433a828d027a 0x6960d282af0356 0x1c1c0d281950ddd 0x1ebc01941398272)) (q (w 0x19c45b082470002 0x2ac37e41a5852a 0x31cc019899f034a 0x43848205055e) (w 0x2ae376828d047a 0x6962f285e701c5 0x2ac0d5c1e10095 0x94c47741af851a)))) (q (q (q (w 0xa5437781af0002 0x8a0d7c1390e1a 0x84417484d7014e 0x2fc20a84050656) (w 0x18040a9851d118e 0x12c00080e301be 0x8e25181a5003e 0x8f2053c4190e19)) (q (w 0xa0c37381410046 0x1c340d78a4b052a 0x13414680ab0272 0x182c36b80ee8047) (w 0x221c36f82df05b2 0xddc20a84050656 0x7040a9851d118e 0x38c06f80330c02))) (q (q (w 0x8c00f804b0002 0xa0c3738141047a 0x6940268a4b052a 0x2ac14681af0946) (w 0xa340d581390e1a 0x17240d540238156 0x8e14680ab0046 0xf54384873b1251)) (q (w 0x1bb4000814b07f2 0xcc2ef802306ba 0x2055c6fd0e7a 0x8c1ae86ed026a) (w 0x1bf4055823d0ce2 0x8f433880ad0157 0x12ea05fc0010dfa 0x30405f85350346))))) (q (q (q (q (w 0x1c1c1ea87091252 0xa4c11e80010016 0x2fe37e85df0046 0x17fc086816d14a9) (w 0x8f4338814f0b72 0x1bf417c80bf082e 0x65c05582f305da 0x1c2c36585e70e06)) (q (w 0x12ec0b88bed02b2 0xa4c11e85dd0a6a 0x1c0a06fc6fd0046 0x8f4056866300ae) (w 0x2fc37783470dfa 0x15e06f86ed0156 0x2ae2fd80e9073d 0x1bf402b81990e19))) (q (q (w 0x2b61a3834080af 0x32aa05fc45d0299 0x17ec02840df8be2 0x14e289805280a3) (w 0x9a077c5d503dd 0x183c08c402787ae 0x466151821e821b 0x12209ac5fb0671)) (q (w 0x14345c840498bd6 0x5362e9862c8273 0x2c32012c6710049 0x524530414f89de) (w 0x4862ea812082a7 0x1fa0acc0051101 0x39c04e407f8b3a 0x1be144806e81cf)))) (q (q (q (w 0x2042c5750109 0x3ac05c405780ae 0x4fc0558bc10e06 0x15c0a082830dce) (w 0xbe41768291051e 0x15a055c5e705e6 0x438486ef0bb2 0x3ae237818e8173)) (q (w 0x36407588a10e05 0x59402b828f09ba 0x3ac09f870c81d7 0x1c2c38480b9051e) (w 0x411e80330a06 0x1bbc07580008173 0x4fc5e087090156 0xbcc17c82ed051e))) (q (q (w 0x17f455840ab8946 0x2e605c828f0526 0xcc05c80ab0e15 0x17942ab80588157) (w 0x110c4fa8abe80b3 0xff42d08b8d06ae 0x59421b8cc31806 0x13a425e82bb152e)) (q (w 0x94c05740b9840a 0x1c1c1ea803300ae 0x2ac0ce81c4815f 0x8f405786ed0bc2) (w 0x2be38382930046 0x27420183d9014d 0x1114661409d80ae 0x1b9c14187090172)))))))) (q (q (q (q (q (w 0x17840e285030e16 0xcc11e82930046 0x304a053c0af00ae 0x85410c869d0292) (w 0xf641d582530182 0xa4415d80a70e1a 0x714281804b0e16 0x8f437382830bc2)) (q (w 0x15c2e482930046 0x2bc2f480330a02 0x2be0ec8174814f 0x140402b82530139) (w 0x401980a70dda 0x140c56988c6813b 0x4ec00f804b01c6 0x140403c87070156))) (q (q (w 0x15c011823d0822 0x7e376809d0dde 0x239429b85870209 0x140c05a8675096e) (w 0xf5c09d813d0096 0x1c340ca87070156 0x8c11e86ed003e 0x7e04e86ef0526)) (q (w 0x1bbc02b829d00ed 0x7c000814b09ee 0x246a00fc033013a 0x151a011c1b9118e) (w 0x1cfa025c3b10376 0x70c4d240578b9a 0xa5425d865e80ef 0x29e19f8886813b)))) (q (q (q (w 0x4a2055c45d0fa9 0x103404340b586aa 0x21e12980ed10ae 0x3bc10c802b02a9) (w 0x1aa435c824b040e 0x38e28f80e68173 0x15242d48a2b1405 0x5942fa86e9152e)) (q (w 0x3ae155892881cf 0x2afa059c0b30791 0xf3c12f824b1386 0xcd404382050c02) (w 0x1ed406e804f0ffe 0x18043ce80470ff6 0x13e1d881c91002 0x13c05c86b10119))) (q (q (w 0x1fec3da84e3008e 0x20042e4879d0c02 0x64c25183b10392 0x2ec40a3404f8002) (w 0x1c04300852b0a3e 0x1fdc3fd80ed0d86 0x180402384e3009e 0x20040c987b50bd2)) (q (w 0x21e3ce83b10392 0x13d45968151144d 0xbac2d383bd01ea 0x1af404380ff0896) (w 0x138c02787f70ff6 0x17243008047040a 0x724400879d0f6a 0x12455f40478762))))) (q (q (q (q (w 0x97c125844b1386 0x1ed41028047079e 0x20043ce86010ff6 0x11e00083b10392) (w 0x230a027c5010305 0xf74651408789ee 0x13744dc80d90622 0x50c25d879d171a)) (q (w 0x5fc16b82d50e3e 0x60c01b806906aa 0x1fdc2f080330942 0x15fc2c1851d0a3e) (w 0x1fec3da81110ffe 0x200c1d881c91002 0x73c12e8001008e 0x1e43eb81d703a6))) (q (q (w 0x17a44bf406989b6 0x74c26d80690ff2 0x13a44bf406983ae 0x75c0e987f90bd2) (w 0x7240b58800811b 0x14740e340b98762 0x5fc2bf87f70286 0x1f5c01984fd010e)) (q (w 0x23408887ff0172 0x73c0e981d700d2 0x1a600080471006 0x7ac18581d51185) (w 0x1e740ae875a810f 0x1a6019800100d2 0xb6017802d10e5 0x147c12083770321)))) (q (q (q (w 0xa141db80b4805f 0x280405286cd0a4a 0x54c33b868506ee 0xbc4fa88b70292) (w 0x1a42e487fb0f6a 0x20041fe83f509fa 0x410283b10392 0x4443ff80330142)) (q (w 0xbe06d80471006 0x181411d810b1401 0x1724129859302a6 0x92c0a9408d840a) (w 0x23405ac87316ea 0x1fec3da80db005e 0x72440083f500d2 0xcc00082050762))) (q (w 0xa1415a856e805f 0xddc50086cd0a4a 0x5240a981790cee 0x1fec3da81090296) (w 0xec40e488010b92 0x8141fa84fd00d2 0x23606184dd0142 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52),(1,508960090381541455),(2,67),(3,314468810091798112895806922805),(4,1080987067683577991),(5,16980287575),(6,140202833797327),(7,35667148849124362691092516),(9,119860593524869),(10,9445881516150522314959),(12,119860593524871),(14,119860593524883),(15,9798992004),(16,9408979023553701060770),(17,170159130188597839290940638272348404416578),(18,626473226745224938659165888674),(19,140202833797325),(20,8449622214436684669076),(22,37936842579973),(23,8523404621152740892695),(24,32040371597466399528099881),(25,40),(26,1148541614736212181),(27,26391030841351),(28,38387970114798789575049263),(29,37783433390990833002061832),(30,16980385847),(31,9445872508951670333652),(32,8301998665618942509116),(34,9408979005951112028201),(35,123153825923159),(36,34088551882759),(37,1139467887175196727),(38,105),(39,26391030841352),(40,9445881515601102069975),(41,4575346525265165926444),(42,125351507066965),(43,50583239294995),(44,4686022491058282971183),(45,1148550411634647175),(49,140202094755926),(51,314474553079705566995408035849),(52,123151745474607),(53,73753182904656193364574342),(54,139103523487844),(55,2576145826152643252826559937437740),(56,16980386007),(57,19608222563467932033285623397015142404),(58,563012082338611285),(59,1010193228048634083570570625032),(60,6980034645),(62,4949442797771026957728874957824053),(63,609133602643964089856338354214),(65,887284450722644065),(66,9003042494414315659281),(67,37783101295547710209122345),(68,1040450275608510599),(69,8523395679932775022742),(70,4543539554684282322853356460228629),(71,53332622827552),(72,1139543212245262498),(73,1108005919353659542),(74,138552828133500),(75,114358941220999),(76,1144053407936053374),(77,901254202544546668358113001492),(78,623995532982709257403785453637),(80,62128246136873),(81,116556621594677),(82,305313356751220677013869434185911323716674570403881001),(83,11602029752403206963569735448948904740186304757804),(84,4612140935320093237289),(85,1013432525932642388),(86,8322375767),(87,12819161222),(88,67793163363561775000773786327532978220),(89,8486502191785355755670),(90,2535563670040953260794049395326994),(91,139103322161238),(93,1466523),(94,14161494171),(95,122609976574048),(101,68726725287989),(103,153824911881255357140351893032896446349365),(104,508960090515497013),(107,421297714884512900121344572251008789346585912491035301279133600129061),(110,596754803393570123559224123433),(111,571987392802971689),(112,1148550411634647254),(113,534854476883373740126638612521),(114,563012081197359145),(115,5172633486054134205238603736866857),(117,73752924578173869939130501),(119,68723436593188),(120,140203907670231),(122,14647106643980540108804),(123,123709421158486),(126,963886876879142965),(128,9408924972111030304930),(129,19608263130756973679159397487015657478),(131,62129789829217),(134,9408979014206577369250),(136,1148550411634606176),(137,1144038014773264510),(138,139645896450142),(139,131948576833633),(140,8855477608954795319428),(141,138542559182901),(142,4021845122214286106644),(143,571990141984759834),(144,4612194980716322783285),(145,6510256196),(148,97926828761958442332684358),(151,36876591452319023832162323),(152,77380586976267456502734889),(153,222108194734179),(154,9445881516149850865826),(155,218259904036963),(156,33853944789819433645621292),(159,15101255878),(166,68727060734029),(167,563012082607030308),(169,2150150837085366486082543937691666),(171,10773348927599370608644),(172,387322213545590788),(173,9445881522748867059900),(180,572025879132758024),(181,1024085),(183,982956431121395484359301439494),(185,8275485593014081778220100504617026),(189,32989040254995),(194,1108011409998159889),(197,68726725124156),(198,16980295734),(200,4649056922773817245740),(202,15100207189),(205,436895896656183316),(207,51682885427219),(208,172884213855163225455654159607085907910676),(212,170161456479584663999728471862468642512942),(214,1135026966690889852),(217,9408924972111030304974),(220,563009333828001883),(222,140202833838288),(223,551275048792398485342395976227019240390660),(228,139103255052384),(230,8412237773999182356521),(232,314474552821482660866946351148),(241,98531291680774055686422596),(246,722992045481162570580858601509),(250,33853833920188962826453008),(251,563017030140862524),(253,1085481871150817416),(254,58830784634918),(256,9445881510652964200638),(263,69825498677327),(273,9408924967162288111778),(274,34088551759894),(278,68725986730004),(281,139104395952301),(282,35666484901452295575085077),(284,414377898989232148),(287,46733271162933),(301,572025879736918069),(310,2150098843603716459575852614696964),(312,160630890796419660827364190261152728629252),(317,117112150016204),(318,3837386676580274069545),(319,1148557008704086178),(323,11602029752403207004139510648018681629159356481580),(325,118761685901510),(338,1013430876934627473),(339,11953940565911115702276),(350,131956026753228),(352,508967237542346793),(357,1139542661952872654),(358,76473634987712128990503090),(359,2150183033198864486649485104529412),(370,13429734148748914237484),(373,69827377619015),(376,508963938873499696),(379,604183958291987807583545737422),(381,1148550411634647206),(387,19608465977148021932286744351505285126),(404,68725651185700),(410,69826572378191),(419,8322211925),(421,633902377325937933076073472041),(423,11601985148189886352928340442184709374491052310548),(433,4169324478868675223593),(443,68726724976693),(462,50583239688212),(470,121504558719084),(484,999917878962077846),(487,69825297080375),(496,1010196854899879905402200621122),(504,9335151512112028041378),(506,391843407506776071),(509,37480722248663321169739820),(510,562979093835259945),(511,9335052421375286984858),(540,633901470742785174534197248204),(551,12819202210),(569,6510190624),(574,1035947775090065607),(576,35062759942494163139207209),(582,8032148673972105493696688343695401),(600,11601962843360800837048674933414710841563989295108),(604,9003056068993060732965),(609,138544169795637),(614,972894630654484501),(618,4685981958111276490793),(622,30240126844950),(651,55531042127892),(652,68726725247036),(663,13429734148748914294828),(668,9335137994714465665188),(669,1153045214162247885),(673,572019281593229374),(674,563009333559468052),(675,139103657705574),(679,77379738971042150021243079),(684,13503521126143398363182),(686,13503584176538181550126),(688,508963388580823108),(689,19275956112012469938401830538656104468),(695,97926828761958441661038596),(696,563000534513369133),(697,1153045214363582677),(708,32989040255012),(713,32038969437732522441342982),(714,35062759892945772688343046),(719,2535588436701749242430575113371694),(733,631425591254541697852643811367),(738,172883050658922936315089959724831226650668),(748,68725181440053),(774,140203907670238),(780,8523409190731657134287),(782,9445818456959042101453),(789,1139543212379906212),(794,382836208453361669),(795,563000536660934676),(809,37783285817035493674246214),(814,1153061708313116862),(816,508960090381574231),(827,1751936540138848260),(828,17614218290707897049534109230584750124),(829,1769950938648330244),(830,1787965337157812228),(831,414377898519330836),(832,1751958533056086060),(833,1823994134176776196),(834,1842008532686258180),(843,3252503),(844,2393537278867217863065048172249092),(846,29140078370836),(855,3350821),(857,1148550411634647238),(858,17614380549984726189074495716402249772),(860,1769972931565568044),(862,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(869,1148557009375502524),(871,3252549),(875,3252551),(877,14942340130748496445506),(879,14610298737421724516418),(881,1148557009375518910),(884,4058752127206894788649),(903,9445872508950864920789),(912,311996557122578954278853246998),(914,1134986279256858705),(923,539028040743222646325279454808432212754436),(929,534834831580289346901387812873),(935,8449613206687674122437),(941,34088551882790),(970,6510329873),(978,138546250604636),(987,4612194980714644938793),(997,32989040254996),(1047,4353868498393568501830),(1053,69825297276990),(1056,1416241616446957777358985134688689933623803908),(1067,69827377725500),(1078,140202833838296),(1081,30240126828564),(1082,135255031472338),(1086,69827176546366),(1089,30240126607365),(1091,262470492037476332793191841836),(1097,21103644531929143198848045331077283846),(1098,1153045214161248337),(1099,1153061707440652496),(1104,69827377766453),(1114,1148550411634221218),(1115,522450545815232548),(1118,531458844581601318),(1121,3837377660034230853670),(1123,69827377856604),(1126,53332018872373),(1129,140750240481341),(1135,279807395833728110513388732462),(1137,508960088904769544),(1139,35667370430758767011749926),(1142,68725651431484),(1143,563003285440069692),(1147,53332622876704),(1152,4685981958661636603942),(1155,8389304373),(1158,122058542530583),(1163,50583239294981),(1164,563017031214342189),(1165,311992929939422362203222278210),(1172,9002984003701568995476),(1186,2576128490155799620174094440783916),(1190,9445818456959042117839),(1192,4612194982366663966756),(1195,56631157776466),(1198,468430992404308006),(1200,16913170549),(1201,9445872513900143747260),(1215,4353927054535982506022),(1218,4685981958111477760041),(1229,7423673909982550660257605707481129),(1234,508963939007627272),(1236,2150190453584585897409895756611588),(1240,572022030372397118),(1245,307042076661112988414421516332),(1246,53332018872340),(1248,563007134804648013),(1249,47832917008403),(1250,522470889196527684),(1251,69825498669088),(1253,1153061709319692478),(1254,9408979020803647135934),(1257,12818825270),(1259,17114833111),(1269,140754602655920),(1270,62129588469840),(1274,4649056922774018572332),(1276,68727262240860),(1279,563013731270230075),(1280,68727262117947),(1282,572024230804594735),(1292,563013731270139949),(1295,9408974517205159870566),(1300,1135029716073300092),(1307,69826908086366),(1309,141295700902000),(1319,2535563671855448907461402672087084),(1326,972895723387936791),(1330,4649056922774018555943),(1335,463926292661051433),(1348,77380587633871627650302125),(1349,468400752277233669),(1351,122408425186410819356295234),(1353,1004420928631717972),(1355,3837386691973973729321),(1383,131407076188294),(1391,463926290647785513),(1403,9076770979996407218326),(1408,9003002018649968648388),(1412,4686022498755535159343),(1415,4353900023590960005127),(1419,4685981960860726591535),(1422,1130525566757953671),(1423,5704802357),(1424,1153061705090981983),(1425,9261373532570748764310),(1429,631423777755100336306609701014),(1432,572025879736934462),(1435,17114521813),(1436,508966138500735047),(1437,1013431976714764369),(1441,1153061708313141438),(1445,68727060832350),(1448,3910993502292410744876),(1455,9076770979996205965462),(1456,1153060606586691772),(1457,9002984002601856114836),(1462,1153061706366836926),(1466,562982942461566996),(1467,4645206653715735392532303786188850),(1472,495453140528414807),(1475,54432000286740),(1476,62129185644621),(1478,47832447107091),(1484,2080887),(1486,1753207),(1492,84024698282161779601981458),(1496,2576128491667288936085707345477676),(1505,262470492037476332790507159556),(1510,633901773675279406685503455420),(1511,454892702778335252),(1513,17047535735),(1525,1067476821644869837),(1530,16979255381),(1531,68723168157716),(1537,463904850171043881),(1540,5839167529),(1550,69827377872990),(1563,508960088904769543),(1571,572024229798355023),(1577,3837206520499544596488),(1584,508967238012370989),(1586,14647106646730057334788),(1594,103913848496181),(1601,9408979022453518598306),(1602,1153054008510218415),(1605,999912929481638033),(1610,32038969464754120205443078),(1611,522450546083667988),(1616,508967238012346416),(1617,1031444175731146949),(1620,572022029969711126),(1625,495453140528382039),(1626,454896551404675113),(1628,55528894382085),(1629,4649056922774018629678),(1630,4353895502397200211990),(1633,463922444504588329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x67c1c282f101ad 0x2dd405a81770496 0xbc26e808d10e6 0x81401984fd07fa) (w 0x17242f487fb0f6a 0x200425f800100d2 0x4443ff83b10392 0x325a017c0471006)) (q (w 0xbc3ce408d8496 0x1ffc2d380a4805f 0xaec06e8685152e 0x27d445b814902a6) (w 0xfd456f80db07fa 0x1ed43ce82051806 0x13ac03480470ff6 0x172401787f90002))) (q (q (w 0x11e1d881c91002 0x17a40238cbd0f39 0xcc01787f90002 0x200c07887f8805f) (w 0x275c0e440478ffe 0x60402f81f480d3 0x164c061826d1186 0x2f3c007824f0492)) (q (w 0x81465c8cb50296 0x176459b87d680bf 0x296400879d0002 0x2e60a580cd0335) (w 0xaec1a5843d1985 0x2f345b0853881af 0x8e433f82470286 0x33440785350bba)))) (q (q (q (w 0x3761c880b90826 0x3b6405829d0245 0x7a078c16511cd 0x4e0098019003a) (w 0xaf200cc03d0f31 0x80200ec051004e 0x3401382bd04de 0x36006801c804f)) (q (w 0xf6430e80350025 0xd61ec8496803b 0x6c0088017003d 0xd9c21180128023) (w 0xf6401a861d0926 0x15cc4a68012802f 0x4a00dc3d30a76 0x5c30e857308c2))) (q (q (w 0xbc3f3401787b2 0x1e6403c879a805f 0x14612e8234806b 0x170458e8acf078d) (w 0x3fe2fd865b0cba 0x32034c0691001 0x220c4d2400d8cda 0x241c04a4105805a)) (q (w 0x1a648380688213 0x19f2088c19501ed 0x221c36f824902f6 0x56c23284328247) (w 0x9fc2ee810d1906 0x482086c6670022 0x2c8c32d4121853a 0xd2c12e80d90566))))) (q (q (q (q (w 0x4ee2fd8c03197a 0x11209ec2bf186d 0x5060198bf513ae 0x1d621e80751451) (w 0x205a0a3c1410985 0x1fc4664151920e 0x5942fd864300ea 0xacc073407589fa)) (q (w 0x17ec1e583c90b82 0xcc0a0807480ff 0x1d60a08151028e 0x56202bc0c700ad) (w 0x13f465e813d020a 0x104402b80a10bd6 0x51c03a80950fd6 0x1d60a080330142))) (q (q (w 0x50403a8907104d 0x36403f407580d2 0x3403a407f997a 0x1e7a006c0750222) (w 0xcc006810d0172 0xb7203ac4c30f3a 0x31e1aa80610572 0x9b41b18cbb0eb5)) (q (w 0x92427e811706be 0x21cc02b814901cf 0x334209869d047e 0x1d40198b1f0c86) (w 0x92c30281f680eb 0x1a603a80688223 0x209c3ff810d01d9 0xda03ac069001a)))) (q (q (q (w 0x13740c88159039e 0x4442b8826d0eb6 0x15c3d382050c6a 0x1f241d880330c86) (w 0x1ffc03a84111036 0x19b4013403780d2 0x3601b800d004f 0x42401980a1008a)) (q (w 0x30243f84037801a 0x4019800d006e 0xde5458916801b 0x40a034c00d0f31) (w 0x1f8a03ac5eb040a 0x1a44eb800117ee 0x64413840ed801a 0x3b420c8a010186))) (q (q (w 0x8141fe87ad0fba 0xd7c1b181050fc6 0x275c4b080010c86 0x13f403485eb0fae) (w 0x3b6019800d0fc2 0xf5c03f80270fb5 0x1f8427e80ed08b6 0x1a42f58033001a)) (q (w 0x2ce40d440278002 0x12a03fc0870a3e 0x13f43f1866701ae 0x1f5401980690fc2) (w 0x9b2025c027001a 0x5fc5458a651386 0xff4439858901de 0x180c5e140ed840a)))))) (q (q (q (q (q (w 0xac06185250207 0x32c19480030c52 0x12c1298419045a 0x1f5c3f087ad0fba) (w 0x1a410283f50b9e 0x9c00687d50066 0x40c31440038002 0xd541298bf70186)) (q (w 0xd4418281bd0802 0x5242a485830afe 0x19b4076826f1686 0x190c034820507ea) (w 0x172427e87ad0fba 0x9c3ea80030096 0x1a6019800d0fc2 0x14942bd82a705bd))) (q (q (w 0x64433b83770d9a 0x5dc0be875b171a 0x1edc3e588b70056 0x8141fa89eb048e) (w 0x1eb43ee86430f32 0x1f5402585c909fa 0x7c40f581e7004e 0xcc3f080690cda)) (q (w 0xe0008003001a 0x3640086e30ff1 0xd1c03189d70f51 0x448380030aea) (w 0xae6048062804f 0x104447782e50a31 0x4d40ff89ea8097 0x28ec008823f048e)))) (q (q (q (w 0x15d41a380630c86 0x1a600080270006 0x18d4021c04302b1 0x9b426e804f00ae) (w 0x814088805707fa 0x10443d280050c6a 0x3a027c5cd0c36 0x1bdc34086af03da)) (q (w 0x23b42d286050de2 0x10443d286290096 0x12e2e685eb0c36 0x26e208809b0a89) (w 0x1bdc04d80c5037d 0x5fc0ab86ad0d5e 0x10443d2800514ca 0x12c11785cd0c36))) (q (q (w 0x12a400781908097 0x23bc28c85a50c0a 0x104430d87a50c52 0x151204dc5eb0b9a) (w 0x2712076c411023a 0xcb4011891b0952 0x3b408788f7090e 0x270404d8a6502fe)) (q (w 0x186c3d280050096 0x104401b804f0b9a 0x1b1c062867a8047 0x6d40bf816304ca) (w 0xdc00286370a32 0x9540c381890822 0x190c1d885010046 0x9c01980030aea))))) (q (q (q (q (w 0xc2ba802b00d2 0x8436540238066 0x424085fb0fee 0xd1c400800d0fce) (w 0x173401980030022 0x106c09c400d8ff6 0x1f9a010c6290c4e 0x13403c802b814a)) (q (w 0x9c011800d0c36 0xf5c07f400d84ba 0x19a422d865d0abe 0xc0ca857500c6) (w 0x3612e800d0047 0x190c51d89cb0f51 0x12e0b580030aea 0x152415980d91655))) (q (q (w 0x594078827d044a 0x287c32e404f8bf6 0x28ec23789cd009e 0xcc00185750c86) (w 0x15c136409b8bd6 0x1e94002875b0222 0x2962e6861b0822 0x11c20880370002)) (q (w 0xc2ba8643009e 0x12c04d85eb0066 0x2ba006c46f001a 0x3201bc2fb00b6) (w 0xc2ba806304de 0x8141fe400d80f2 0x18c0088222808f 0x18c23780030aea)))) (q (q (q (w 0x340d380030aea 0x9bc011400d80f2 0x36026800d0047 0x642025c24b13fd) (w 0x18d408880a5039e 0x104450c861b0f4a 0x3432180010b9a 0x1a430d802b0066)) (q (w 0x8c026802700f2 0x4549813a801b 0x190c27585e70cd6 0x8e001800d0066) (w 0x1e6401180d70fa9 0xc33587db09d6 0xa011c00d0066 0x9e011846f0c1a))) (q (q (w 0x91c65a81010fb1 0x4445a866b13d6 0xc01180330002 0x343cc800d004e) (w 0x4a006cb370007 0xf5408c4023884e 0xae2f080ea804f 0x30c36080c70d05)) (q (w 0x8b40658a010b3e 0x1361b182530832 0x7a027c10506be 0x104c3f2401f81aa) (w 0xe74016867a80b7 0x1245d482350d2a 0x1a602b8205000a 0x1a204dc2970b89))))))) (q (q (q (q (q (q (w 0x4f418340a584ba 0x3344148819170e 0x16e5e985cf00b6 0xdfc1248297014d) (w 0x8e41ce820f0b46 0x334209869d119a 0x16c5e9800506be 0xa5c02c8886815f)) (q (w 0x2e1c2d1837f0492 0x23341078239073a 0x205420980cd0d3a 0x1e8c02d8005015e) (w 0x29a02cc00d0066 0x168c1bf80cf0492 0x1a74466820f0472 0x17941af8413019a))) (q (q (w 0xcc002800d0f56 0x16425f83b10f46 0x59c0c040598f4e 0x28140c1405b80c2) (w 0x20ac51d80dc814f 0x2be2ba8475120e 0xa540a182470a71 0x221c0af80a6818b)) (q (w 0x168c14b824900c2 0x23341ce82390b2a 0x29e22080cd0d3a 0x92432681d716a1) (w 0x233411c85a31076 0x83c05380cd0d3a 0x104c2f287a30b9e 0xcc02c80af000a)))) (q (q (q (w 0x39c4144059801a 0x334057869d047e 0x26c1ce40a78c6a 0x17ac066869d119a) (w 0x3141ce409b841e 0x1e94066823f10e6 0x29c04d811700aa 0x341d8841300ae)) (q (w 0xcc02c80050b9e 0x15e236874e80ab 0x1661b4836f0025 0x1af200dc6750035) (w 0x60a04dc24b04a2 0x4422740a783ea 0x31600883f0815f 0x92048c0110121))) (q (q (w 0xb2c17b40118022 0x961c38b5f0126 0xf2416580570749 0x33e07483870516) (w 0x10e2015c0d50055 0x1174074853b0126 0x1a6206ac07107ae 0x37610280c30192)) (q (w 0x2ca073c1f31309 0x2572075c45d04ba 0x2bc64240ed89da 0x7a078c233018a) (w 0x9ec1d4401f81a6 0x85c64a821a81a7 0x26ec0f58b1681ff 0x40e02c83788203))))) (q (q (q (q (w 0x85a084c6cf0add 0x4362d4849b0972 0x1f92087c30903c5 0x1543f0411180aa) (w 0x7ac6298b088233 0x4d62a38816823b 0x173c04684cd0095 0x14082804c8277)) (q (w 0x1362e7835f01ca 0x207a072c4050cc1 0x221a0a0c7a3007a 0x643f141018202) (w 0x2de05b87f28033 0x132a01ec03d0f55 0x20aa0a3c2bf02ce 0x5461d881130016))) (q (q (w 0xb3c36f8c6505b5 0x1784129807c82ab 0xdfc063894480fb 0x4bc2d688411752) (w 0x23404d8697026e 0x142e787cb10e6 0x81430089190bca 0x18d4090814d01be)) (q (w 0x4745d881d0818f 0x17a42e780670076 0x1fd201dc6011232 0x1543fa406380c6) (w 0x19e00187e51006 0x1fca08ec4530025 0x1f6a090c82b001a 0x173c0e6412f80aa)))) (q (q (q (w 0x55e02a87e2829b 0x1ea20adc0550f31 0x26a4053415d831a 0x2a3c04786da814f) (w 0x21ca047c473138e 0xb620afc7cb0362 0x155405841638766 0x42e085811e8163)) (q (w 0x105416c83090a31 0x10bc011416786b2 0x4a432981728047 0x173c03c85e90272) (w 0x4a636186d30576 0x14094825302cd 0x12a094c2bb0a02 0x3b20b5c5cf0832))) (q (q (w 0x8620b6c97f1642 0x5c62e782070492 0x1f5a05bc0b70fcd 0xf440141738032) (w 0xf609080b7001a 0x5d6407800d0fd1 0x1fea056c0ad0fd9 0x2c00c41418282)) (q (w 0x5ee0e480b7032a 0x24620bfc41507c1 0x2920c0c3fd0b4a 0x297437440a58802) (w 0x2dda0c1c4d5197a 0x1f6a0c3c2530b9e 0x19d400b4189920e 0x63603887a8802f)))))) (q (q (q (q (q (w 0xdfc03780390d69 0x5c428b85a31712 0x179400280cd02be 0x94c0204039853a) (w 0xf541c3808a8083 0xd8403282de80df 0x8c0748b5e80cb 0x17f4044801f0752)) (q (w 0x22e2ef83d5070e 0xba0c7c671007d 0x4b404741919142 0x152c0c18032811f) (w 0x205c56f880c825b 0x18d403941838066 0x2b7c3ec80cd137a 0x1ce019800502ca))) (q (q (w 0x1c920c4c189102d 0xc5400f847f012e 0xe9449484010646 0x119c02b88010026) (w 0x2cc21e845d08da 0x60c60185e104ba 0xe1c0748033102e 0xea463a80f080af)) (q (w 0x4204bc5df0ce2 0x2cc2dc80af0a7a 0xa2c2368b5f08fa 0x1c3c04b842f0046) (w 0xe1c02b86710bbe 0x3ac601401181d2 0xcc0ab88171002 0x1d0c053405781d2)))) (q (q (q (w 0x30406180c9028a 0xa0412387cb116e 0x1403980910f2a 0x19c42ba82050762) (w 0x300c12e816503fa 0x8fa039c0330b9e 0x3ae048809791a6 0x10f403987f70fae)) (q (w 0x2b7c12e825f0166 0x1c407480df1806 0xcc00880570ce2 0x60e09787f880e7) (w 0x4402b807100e6 0xf5c0ab880080af 0xafc084407387aa 0x51444986bd0086))) (q (q (w 0x1f2c45b80c30192 0x97c0488281048e 0x2b7c3ee87d904ba 0x4bc02a8cbd1806) (w 0x173c06f83b1000a 0x3aa084c6710066 0x29bc60187f704ba 0x19c408487f90fae)) (q (w 0x15c1eb83d500e6 0x15e019800d1732 0xf408883d50021 0x4600683b100ae) (w 0x4c46382ff0271 0x1b0c236846702fe 0x7f412e825f0166 0x5946018adf188e))))) (q (q (q (q (w 0xcc06f8047000a 0xeb202bc0e90c02 0xbfc2f083a50272 0x119c05f87f71946) (w 0x97c059845d08da 0x11c6018adf04ba 0xe1c074803301be 0x6c3fc40eb9142)) (q (w 0x4262ba88a101d6 0x2c209cc057025d 0x2fc60e87d705fe 0x2cc361843d08ba) (w 0x2b7c0fe825d04be 0x11c00281651806 0x2c6074803301be 0x15d408481390312))) (q (q (w 0x155437441098c36 0x16a09cc03305d6 0x293c0d0816f0426 0x97c35e80210272) (w 0x1fec3fc8a6f1806 0xf5c1ea88a10fae 0x1406f86010212 0x173c00880470aea)) (q (w 0x328c0c340218066 0x1174236846700ce 0x19a02dc3b10166 0x16e02d83d707aa) (w 0x2b7c06c825d02ea 0x8440c8cbd1806 0x345cc83b10022 0x2c02008c2050066)))) (q (q (q (w 0x4c08c842f0552 0x1c423684670ffe 0x202c41380b30bba 0x300c56f812d04ba) (w 0x1da010c0e90066 0x5c40bc81770d86 0x26c406e859302be 0x142a188bd0092)) (q (w 0x342024c03301be 0x12412e80b3087a 0x205c40a80710ff2 0xec407480211022) (w 0x86008800d1732 0x4b402b80eb0161 0x38c03e880480af 0x2ca033c033070e))) (q (q (w 0x1fe422e80c700a2 0x2054033812f0fb6 0x180407480571022 0x345cc83b10042) (w 0x1aa010c0110066 0x147424d807b013e 0x1c6c0ac85dd0256 0x1f6421e8107098e)) (q (w 0x152c073813d020a 0xec408c80551202 0x59456f8cbd01d2 0x1460198c0304ba) (w 0x3341cc841d0ac5 0x1ba426382b70b4e 0x5cc3ff89010a96 0x140b281fd00a2)))))))) (q (q (q (q (q (q (q (w 0xf5c01985cf0762 0x60a028c07307aa 0x5ba02bc3d507ae 0x1ffc527854b028e) (w 0x4e435e88a10fae 0x1440fe825f008e 0xf5402b81651806 0x1406f802107ae)) (q (w 0x44283800d1732 0xf1401240218066 0x17741ea80cf0166 0xec401e81210222) (w 0x9740ba805b001a 0x32f46018adf01b2 0x81400880211032 0xcc0068b990762))) (q (q (w 0x2bc2dc8a888023 0x19c405983cb04ea 0xdc407981fa8043 0x4c38a83a9018a) (w 0x10f423687950046 0x3a4338870f0042 0x24a2010c5df070e 0x2400f80f90106)) (q (w 0xb040f381f30e2a 0x177c01087a70a96 0x6343d4879d02b6 0x1e8400687ab0066) (w 0x1eaa004c0e90022 0x4400680219142 0x2cc43d340238012 0x153c059867504ba)))) (q (q (q (w 0x8c3ce813f08ba 0x443d0800d0f56 0x24051800901d2 0x56c3ce40098022) (w 0x4400483d707aa 0x2034471805e8013 0x2d8c08a85df0bc2 0x4c21e82b300ba)) (q (w 0x2d7c0378af701f2 0x2e6400280e90126 0x7c2fe8033001a 0xf5400483870112) (w 0x8e163828a8023 0x5d4012c2531969 0x4c5b185e11142 0x44074809316be))) (q (q (w 0x7c2fe80330762 0xf5400483870112 0x200401287f68023 0x4c5b185df0bc2) (w 0x3a4049887516be 0xe1c044801f0022 0x242fe803307aa 0xfc02f87d88023)) (q (w 0xcc00281190ce2 0x345cc87dd0012 0xfea012c01100aa 0x318436b88df021e) (w 0x1104325848d020e 0x124068825f088e 0x143f1802506be 0x37c00484bf0762))))) (q (q (q (q (w 0x44402a87dd0066 0x22840068b990022 0x96008800d0222 0x1c43ff818f0fed) (w 0x1ffc338813080a3 0x24019807100a2 0x352028c0250022 0x200441380558cea)) (q (w 0x5cc00485fd00a2 0x272028c011004a 0x334439839b0286 0x16d41bd85c317d6) (w 0x8c22e8875035a 0x173c03988010126 0x940b980090bfa 0xffa02bc0e90022))) (q (q (w 0xb3405d8127014a 0x2e641d8838d08ce 0xa1a02dc0e9001a 0xa541cd85a306fe) (w 0xbfc29f83fb0976 0x1762ee85cf000a 0xf4413380bd0249 0x4c1638c8b0102)) (q (w 0x1c7c02d805d017e 0x12842ee81850286 0x1fdc127824910e6 0x1c401c823f019a) (w 0x504074805100ae 0xec401e817301be 0x17f4019800d1732 0xe601280110012)))) (q (q (q (w 0xf63eb80550fc1 0x17f404980230025 0x241c01e401381d2 0x9400880090bfa) (w 0x47c35e40238072 0x94c093813701f6 0x14ec2d6827904b6 0xf5c43a801306f6)) (q (w 0x1f5c05580df0c02 0xcc2e787e50fba 0x17f425f800d0762 0x8c48380e9040a) (w 0x440128039008e 0x24019800d1732 0x1e74045815a8023 0x44004818d0f52))) (q (q (w 0x4400d80a28027 0x474013401b8026 0x1e7c00f802b0052 0xe1c07180890c32) (w 0xf5c00980090066 0x26008801b0f4e 0x4c00680110041 0x1e7400480a2801b)) (q (w 0x14040088013001a 0x243426e40098066 0x16ec01b84710692 0x57401981b30d66) (w 0x54c07f400d8012 0x1143fa4011833e 0x11141e780108027 0x2b400285cf07ea)))))) (q (q (q (q (q (w 0xcc06f82050012 0x300c2ac887c8023 0x9742ff86f9041e 0xa044b186b90802) (w 0x91c127824901e2 0x244338803301be 0x1b0404780a68037 0x32f4601804304be)) (q (w 0x50c0a2862b026a 0x1f2c45b80c30192 0x1fc402f806d0036 0x177c06f80ad000a) (w 0xcc2e780110fe6 0x5f42c9401b8012 0x40418489a500c2 0xb040838c6111be))) (q (q (w 0x97c22384410c96 0x6c1af804901a2 0xcc00280df0022 0x4d200dc009015a) (w 0x28ec41380d7001a 0x243f9815d0066 0x270c0a9400d9056 0x7e0198cbb0492)) (q (w 0x1d6c2ae81770581 0xcc1af83631806 0x2a5c14a810c8043 0x12fc15d85610a0e) (w 0x8e2ba80330b9e 0x266c2d6830902c5 0x8402980230266 0x30c33e86830df6)))) (q (q (q (w 0x10fc091801f0f96 0xd7c06883630886 0x5140a485e1001a 0xfd40188075101a) (w 0xcc2e780050fe6 0x57400d8205015a 0x4a006c009173a 0xcc00d800d0016)) (q (w 0x2e004815d173a 0x5dc33c864b1941 0x2e344e1819f1952 0x52419a84b101b6) (w 0x209c0188075028a 0xbc0568005002e 0x2405b83f502f6 0x3601985cf040a))) (q (q (w 0x15cc2148b6d0205 0x21b400b826f112e 0x340a880138cda 0x2c01780b707b2) (w 0x2e0048b9d02ba 0x1fb4450804f00c5 0x173c0238009000a 0x1940fa400d8066)) (q (w 0x3d405a802d1516 0x92c04d872101b6 0xcc0238205000a 0xcc0a58cb5001e) (w 0xee423f400f840a 0x1374297830502ce 0x12c342826d0dee 0x94c06580c30192))))) (q (q (q (q (w 0x140078bf70832 0x173c10283f5008e 0x13400688a10066 0x384408400f8066) (w 0x208c0a681171702 0x2284007850f0a22 0x360198009001a 0xbc00b80410fe1)) (q (w 0x552007c009001a 0x1d0c206842102d2 0x30406180c910ae 0x145fb825300ea) (w 0x17c019820507ea 0xbc1ec8391000a 0x3c0198009001a 0x6c00b881a8037))) (q (q (w 0x6e004800d005e 0x1d406180c90961 0xfd400285cf17ee 0x38c00fc033040a) (w 0x2401783d90066 0x100421e8b3a8043 0x844fc8a3713da 0xbc1ec85cf0036)) (q (w 0x6e0078009001a 0x20a200ac0150039 0xbc1ec80170026 0x2e74005801b001a) (w 0x173c39b40138012 0x62a00ec0050cfa 0x15bc15a801d0a4a 0x3243a186850da6)))) (q (q (q (w 0x94c03a80c10186 0xfd41c8800517ee 0x4c0718205001e 0x3401783d90066) (w 0x3e0058009173a 0x27e44f6866d1129 0x6c009800f1046 0x2e74006802f07b2)) (q (w 0x3600585cf0012 0x5c00580090321 0x4a2007c00d0f4e 0x7540b585ab07fa) (w 0xcc659895701da 0xbc3cd87a30016 0x1eac00480e10f42 0x343d3879f001e))) (q (q (w 0x2e042d483fc8027 0x5840b585490252 0x10f44e9816d0cba 0x1e7c07087a10026) (w 0x1e8c0058033173a 0x3c3d5866b0f36 0x24006802f0f4e 0x4c08d80a88027)) (q (w 0x2c30d8033005e 0x52009c00d0012 0x1eac335801307b2 0x3e00687a7001e) (w 0x149400e82cf161d 0x32c06180c911da 0x1408d822d0832 0x2d2c22180e50c36))))))) (q (q (q (q (w 0xe4400587a3001e 0x343cd802f173a 0x20bc44340138012 0xa64310807f0b4e) (w 0x53c07781b9095a 0x1edc28f808712a2 0x1401780130296 0x604006879b0f46)) (q (w 0x245ce800b001e 0x34a009c0330b9e 0x30420082a9054a 0x173c046804b0276) (w 0x16200ac5e107b2 0x1eac33688970ae6 0x21438a80150076 0xf64071879f0bc2))) (q (q (w 0x1e8c3cd800f0026 0x141c8800b001a 0x25a005c0330012 0xfc09a8c0304ba) (w 0x25401986710122 0x1b2006c0090faa 0x1f543f8800d0172 0x2404a80350066)) (q (w 0x25404c80110016 0x2c01780350006 0x2c07e800d8012 0x22843f2400f8012) (w 0xbc006800f00f2 0x36004800b0006 0x3423a817b0129 0x32007c0090016)))) (q (q (q (w 0x4e004800b01ee 0x30c42b810b1125 0x145fb825300ea 0x1e43ee820507ea) (w 0x44c01980350026 0x24006800f0006 0x192c2be400d8016 0x1a41a785c50602)) (q (w 0x104c223824f073a 0x1c11f80cd119a 0xd42e78b9d000a 0x1f543f6802f001a) (w 0x2400580030fea 0x1f944508010800b 0xcc01780050142 0x2400580350006))) (q (q (w 0x2c07b8005801a 0xc400f40078012 0x643ee80030226 0x3400280070142) (w 0xcc004800b006a 0x80330a02 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h36 h44 h60 h64 h76 h79 h92 h96 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4139,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z1228 96),Z2329,(R u57 Z3106 57)⟩,⟨(R u79 Z335 79),(R u96 (R Z1656 u80 80) 96),(R (R Z2457 u44 44) u176 176),Z3323⟩,⟨(R u79 Z656 79),(R u37 Z1906 37),(R u60 (R u36 Z2667 36) 60),Z3825⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 Z2074 57),(R Z2882 u184 184),(R Z4039 u90 90)⟩⟩,⟨⟨⟨Z35,Z4159,Z35,Z35⟩,Z1355,(R u14 Z2349 14),Z3168⟩,⟨(R u1 Z408 1),(R u36 Z1728 36),(R u121 Z2516 121),Z3449⟩,⟨(R u79 Z765 79),(R u101 Z1939 101),Z2765,Z3910⟩,⟨(R u85 Z1069 85),Z2154,(R u57 Z2923 57),(R Z4058 u91 91)⟩⟩,⟨⟨Z88,(R u85 Z1487 85),Z2385,Z3210⟩,⟨Z459,Z1782,Z2610,Z3524⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1987 101),Z2797,Z3998⟩,⟨(R u85 Z1107 85),(R (R Z2194 u44 44) u171 171),(R u121 Z2940 121),Z4091⟩⟩,⟨⟨(R u36 Z151 36),Z1571,(R u79 Z2417 79),Z3263⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 Z1873 37),Z2651,Z3668⟩,⟨Z943,(R u36 Z2029 36),Z2838,(R (R Z4018 u84 84) u91 91)⟩,⟨(R u85 Z1170 85),(R u37 Z2281 37),(R u121 Z2980 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4143,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u57 Z1245 57),Z2335,(R u57 Z3118 57)⟩,⟨(R u79 Z346 79),(R u37 (R u1 Z1677 1) 37),Z2463,Z3352⟩,⟨(R u14 Z677 14),(R u37 Z1911 37),(R (R (R Z2699 u84 84) u100 100) u124 124),Z3870⟩,⟨(R u21 Z1046 21),(R u121 Z2096 121),Z2906,(R Z4043 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4164,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1364 u28 28) u155 155),Z2366,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u1 Z417 1),Z1755,Z2560,Z3489⟩,⟨(R (R u79 Z774 79) u80 80),Z1958,Z2769,(R Z3981 u84 84)⟩,⟨(R u21 Z1077 21),Z2166,(R u57 Z2927 57),(R Z4063 u91 91)⟩⟩,⟨⟨(R u1 Z102 1),(R u14 Z1506 14),Z2394,Z3228⟩,⟨(R u14 Z476 14),Z1809,(R Z2618 u179 179),Z3610⟩,⟨Z897,(R u101 Z1997 101),Z2806,Z4002⟩,⟨(R u85 Z1111 85),Z2218,(R u60 (R u57 Z2947 57) 60),Z4095⟩⟩,⟨⟨(R u36 Z160 36),(R u96 Z1583 96),(R u79 Z2424 79),Z3298⟩,⟨(R u79 (R u76 Z545 76) 79),(R u37 (R Z1888 u5 5) 37),(R u60 (R u36 Z2655 36) 60),Z3767⟩,⟨Z953,Z2046,Z2842,(R Z4024 u84 84)⟩,⟨Z1188,(R u37 Z2291 37),(R u60 (R u57 Z3002 57) 60),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1294,Z2341,(R u121 Z3137 121)⟩,⟨(R Z376 u136 136),(R u101 (R u65 Z1703 65) 101),(R Z2483 u80 80),Z3385⟩,⟨(R u14 Z684 14),(R Z1931 u166 166),(R u37 (R u21 Z2719 21) 37),(R Z3900 u84 84)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2117,Z2911,(R Z4048 u90 90)⟩⟩,⟨⟨(R Z61 u130 130),(R u21 Z1452 21),Z2376,Z3197⟩,⟨(R u65 Z434 65),(R Z1762 u100 100),(R Z2567 u178 178),Z3500⟩,⟨Z830,(R u37 Z1969 37),Z2777,(R Z3985 u91 91)⟩,⟨(R u21 Z1081 21),Z2170,(R u121 Z2931 121),Z4083⟩⟩,⟨⟨(R u65 Z116 65),Z1518,(R Z2408 u15 15),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z483 u12 12),(R u36 Z1819 36),Z2642,Z3639⟩,⟨Z903,Z2011,Z2814,Z4008⟩,⟨(R u21 Z1133 21),Z2222,(R u57 Z2951 57),Z4101⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u79 Z1595 79),(R u79 Z2428 79),(R u96 Z3305 96)⟩,⟨(R u92 (R u76 Z601 76) 92),(R u101 Z1892 101),(R u36 Z2659 36),Z3810⟩,⟨Z962,Z2053,Z2855,(R Z4028 u84 84)⟩,⟨Z1195,(R u101 Z2307 101),(R u57 Z3012 57),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1311 u28 28) u154 154),(R u14 Z2345 14),Z3155⟩,⟨(R Z403 u80 80),(R u36 Z1724 36),(R Z2487 u80 80),Z3427⟩,⟨(R u14 Z690 14),(R u101 Z1935 101),(R u101 (R u85 Z2745 85) 101),Z3905⟩,⟨(R u85 Z1064 85),(R (R Z2140 u44 44) u170 170),(R u57 Z2918 57),(R Z4054 u91 91)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1467 21),(R Z2380 u78 78),Z3206⟩,⟨(R u65 Z446 65),(R u36 Z1772 36),Z2591,Z3517⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1974 37),Z2792,Z3992⟩,⟨(R u21 Z1086 21),Z2188,(R u121 Z2935 121),Z4087⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1541 96),Z2413,Z3259⟩,⟨Z512,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2646,Z3651⟩,⟨(R (R Z930 u84 84) u90 90),(R u36 Z2022 36),Z2829,Z4014⟩,⟨(R u85 Z1166 85),(R u76 Z2262 76),(R u57 Z2955 57),Z4116⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u96 (R u92 Z1639 92) 96),Z2439,Z3318⟩,⟨(R (R u76 Z613 76) u80 80),(R u101 Z1898 101),(R u36 Z2663 36),Z3820⟩,⟨Z992,(R Z2060 u100 100),Z2863,(R Z4033 u84 84)⟩,⟨(R u96 Z1217 96),(R u101 Z2317 101),(R u121 Z3036 121),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1235,Z2330,(R u57 Z3111 57)⟩,⟨Z336,Z1659,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3325⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1907 37),Z2674,Z3854⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2076 57),(R (R Z2884 u64 64) u184 184),(R Z4040 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1358,Z2356,Z3178⟩,⟨(R u1 Z411 1),Z1729,Z2541,Z3470⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1940 101),Z2766,Z3913⟩,⟨(R u85 Z1073 85),Z2155,(R u57 Z2924 57),(R Z4059 u91 91)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1490 85),Z2387,Z3211⟩,⟨(R u14 Z465 14),Z1785,Z2613,Z3525⟩,⟨Z883,(R u101 Z1988 101),Z2802,Z3999⟩,⟨(R u85 Z1108 85),(R (R Z2195 u44 44) u171 171),(R u121 Z2942 121),Z4092⟩⟩,⟨⟨Z153,(R (R Z1574 u15 15) u32 32),(R u79 Z2418 79),Z3292⟩,⟨(R u79 (R u76 Z539 76) 79),(R u37 Z1874 37),(R u60 Z2652 60),Z3670⟩,⟨Z944,(R u36 Z2030 36),Z2839,(R Z4020 u84 84)⟩,⟨(R u85 Z1171 85),(R u37 Z2284 37),Z2999,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4144,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1248 57),(R u14 Z2336 14),(R u57 Z3124 57)⟩,⟨(R Z349 u69 69),(R u37 (R u1 Z1678 1) 37),Z2472,Z3359⟩,⟨(R u14 Z678 14),(R u37 Z1912 37),Z2700,Z3871⟩,⟨(R u21 Z1048 21),(R u121 Z2100 121),Z2907,(R Z4044 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4167,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1365 u28 28) u155 155),Z2367,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u1 Z420 1),Z1758,(R Z2562 u178 178),Z3491⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 Z1959 37),Z2770,(R Z3982 u84 84)⟩,⟨(R u21 Z1078 21),Z2167,(R u57 Z2928 57),(R Z4064 u91 91)⟩⟩,⟨⟨(R u1 Z103 1),Z1507,Z2399,Z3231⟩,⟨(R u14 Z477 14),Z1811,(R Z2619 u179 179),Z3613⟩,⟨Z898,(R u101 Z1998 101),Z2811,Z4004⟩,⟨Z1129,Z2219,(R u60 (R u57 Z2948 57) 60),Z4096⟩⟩,⟨⟨(R Z162 u12 12),(R u96 (R u79 Z1587 79) 96),Z2425,(R u96 Z3299 96)⟩,⟨(R u76 Z547 76),(R u101 Z1889 101),(R u60 Z2656 60),Z3769⟩,⟨Z954,Z2047,Z2849,(R Z4025 u84 84)⟩,⟨Z1189,(R u37 Z2296 37),(R u60 (R u57 Z3003 57) 60),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4149,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1305,(R u14 Z2342 14),(R u121 Z3138 121)⟩,⟨Z386,(R u101 (R u65 Z1704 65) 101),(R Z2484 u80 80),Z3412⟩,⟨(R u14 Z685 14),(R u101 Z1932 101),(R u37 (R u21 Z2720 21) 37),(R Z3901 u90 90)⟩,⟨(R u85 Z1060 85),Z2124,(R u57 Z2915 57),(R Z4049 u90 90)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1456 21),(R Z2377 u78 78),Z3199⟩,⟨(R u65 Z437 65),Z1765,Z2588,Z3501⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1970 37),Z2778,(R Z3986 u91 91)⟩,⟨(R u21 Z1082 21),Z2181,(R u121 Z2932 121),Z4084⟩⟩,⟨⟨(R u65 Z118 65),(R u14 Z1519 14),Z2409,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u76 Z489 76),(R u36 Z1822 36),Z2643,Z3641⟩,⟨Z904,(R u36 Z2016 36),Z2815,Z4009⟩,⟨(R u21 Z1140 21),Z2250,(R u57 Z2952 57),Z4102⟩⟩,⟨⟨(R Z270 u5 5),(R u79 Z1599 79),Z2429,(R u96 Z3306 96)⟩,⟨(R u92 (R u76 Z605 76) 92),(R u101 Z1894 101),Z2660,Z3813⟩,⟨Z981,Z2057,Z2856,(R Z4029 u84 84)⟩,⟨Z1201,(R u101 Z2310 101),(R u57 Z3013 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4154,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1312 u28 28) u154 154),Z2346,Z3158⟩,⟨(R Z404 u80 80),(R u36 Z1725 36),Z2488,Z3430⟩,⟨(R (R u14 Z695 14) u142 142),(R u101 Z1936 101),(R u101 (R u85 Z2746 85) 101),Z3907⟩,⟨(R u85 Z1065 85),(R (R Z2141 u44 44) u170 170),(R u57 Z2919 57),(R Z4055 u91 91)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1470 u157 157),(R Z2381 u78 78),Z3207⟩,⟨(R u65 Z449 65),(R u36 Z1773 36),Z2592,Z3519⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1983 u167 167),Z2793,Z3995⟩,⟨(R u85 Z1103 85),(R (R Z2191 u44 44) u171 171),(R u121 Z2936 121),Z4088⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1551 u78 78) u90 90),Z2414,Z3260⟩,⟨Z528,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2647,Z3661⟩,⟨Z936,(R u36 Z2023 36),Z2830,Z4015⟩,⟨(R u85 Z1167 85),(R (R Z2270 u100 100) u124 124),(R u57 Z2956 57),Z4117⟩⟩,⟨⟨(R u79 Z331 79),(R u96 (R u92 Z1643 92) 96),Z2444,Z3319⟩,⟨Z618,(R u101 Z1901 101),(R u60 (R u36 Z2664 36) 60),Z3821⟩,⟨Z995,Z2064,Z2875,(R (R Z4034 u90 90) u91 91)⟩,⟨Z1218,(R u101 Z2320 101),(R u121 Z3037 121),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4141,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 Z1239 57),Z2332,(R u57 Z3112 57)⟩,⟨(R u79 Z343 79),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3327⟩,⟨(R u14 Z672 14),(R u37 Z1908 37),(R (R (R Z2697 u84 84) u100 100) u124 124),Z3866⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2080 57),(R (R Z2885 u64 64) u184 184),(R Z4041 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1362 u28 28) u155 155),Z2358,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u1 Z414 1),Z1732,Z2548,Z3471⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1941 101),Z2767,Z3916⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2164,(R u57 Z2925 57),(R Z4060 u91 91)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1493 85),Z2388,Z3225⟩,⟨(R u14 Z466 14),Z1791,(R Z2615 u179 179),Z3545⟩,⟨Z894,(R u101 Z1995 101),Z2803,Z4000⟩,⟨(R u85 Z1109 85),Z2213,(R u121 Z2944 121),Z4093⟩⟩,⟨⟨(R u36 Z154 36),(R (R Z1577 u15 15) u32 32),Z2420,Z3293⟩,⟨(R u76 Z542 76),(R u37 Z1878 37),(R u36 Z2653 36),Z3752⟩,⟨Z945,Z2031,Z2840,(R Z4021 u84 84)⟩,⟨Z1180,(R u37 Z2287 37),(R u60 (R u57 Z3000 57) 60),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1251 57),(R u14 Z2339 14),Z3129⟩,⟨Z370,(R u101 (R u65 Z1692 65) 101),Z2475,Z3372⟩,⟨(R u14 Z681 14),(R u37 Z1913 37),(R u37 (R u21 Z2710 21) 37),Z3872⟩,⟨(R u21 Z1052 21),(R u121 Z2102 121),Z2909,(R Z4045 u90 90)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1366 u28 28) u155 155),Z2369,(R Z3183 u190 190)⟩,⟨(R u1 Z421 1),(R Z1760 u100 100),(R Z2563 u178 178),Z3495⟩,⟨(R u14 Z792 14),(R u37 Z1960 37),Z2771,(R Z3983 u90 90)⟩,⟨(R u21 Z1079 21),Z2168,(R (R u57 Z2929 57) u185 185),Z4081⟩⟩,⟨⟨(R u1 Z104 1),(R u14 Z1510 14),(R Z2404 u15 15),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u14 Z478 14),(R Z1813 u100 100),Z2626,Z3632⟩,⟨Z899,(R u101 Z2000 101),Z2812,Z4006⟩,⟨(R u21 Z1130 21),Z2220,(R u60 (R u57 Z2949 57) 60),Z4099⟩⟩,⟨⟨(R u76 Z172 76),(R u96 Z1588 96),(R u79 Z2426 79),(R u96 Z3300 96)⟩,⟨(R u79 Z551 79),(R u101 Z1890 101),(R u36 Z2657 36),Z3773⟩,⟨Z956,Z2051,Z2850,(R Z4026 u84 84)⟩,⟨Z1192,(R Z2299 u173 173),(R u57 Z3010 57),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4150,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1309 u28 28) u154 154),Z2343,(R u121 Z3143 121)⟩,⟨(R Z400 u80 80),Z1712,(R Z2485 u80 80),Z3424⟩,⟨(R u14 Z686 14),(R u101 Z1933 101),(R u101 (R u85 Z2736 85) 101),(R Z3902 u91 91)⟩,⟨(R u85 Z1061 85),Z2135,(R u57 Z2916 57),(R Z4051 u91 91)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1461 21),(R Z2378 u78 78),Z3204⟩,⟨(R u65 Z440 65),(R u36 Z1770 36),Z2589,Z3505⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1971 37),Z2790,Z3989⟩,⟨(R u21 Z1083 21),Z2183,(R u121 Z2933 121),Z4085⟩⟩,⟨⟨(R u65 Z127 65),(R u14 Z1520 14),Z2411,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u76 Z500 76),(R u36 Z1825 36),Z2644,Z3644⟩,⟨Z906,(R u36 Z2017 36),Z2823,Z4010⟩,⟨(R u21 Z1142 21),(R u76 Z2253 76),(R u57 Z2953 57),Z4114⟩⟩,⟨⟨Z289,(R u96 (R u92 Z1633 92) 96),Z2435,(R u96 Z3310 96)⟩,⟨(R u92 (R u76 Z607 76) 92),(R u101 Z1895 101),(R u60 (R u36 Z2661 36) 60),Z3816⟩,⟨(R (R Z983 u84 84) u91 91),(R Z2058 u100 100),Z2859,(R Z4030 u84 84)⟩,⟨(R Z1206 u32 32),(R u101 Z2311 101),(R u57 Z3014 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4155,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1314 u28 28) u154 154),(R u14 Z2347 14),Z3166⟩,⟨(R Z405 u80 80),(R u36 Z1726 36),(R u57 Z2490 57),Z3445⟩,⟨(R (R u14 Z696 14) u142 142),(R u101 Z1937 101),Z2753,Z3908⟩,⟨(R u85 Z1066 85),(R (R Z2143 u44 44) u170 170),(R u57 Z2921 57),(R Z4056 u91 91)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1475 85),Z2382,Z3208⟩,⟨(R u65 Z450 65),(R u36 Z1774 36),Z2593,Z3521⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1985 101),Z2794,Z3996⟩,⟨(R u85 Z1105 85),(R (R Z2192 u44 44) u171 171),(R u121 Z2937 121),Z4089⟩⟩,⟨⟨Z141,Z1553,(R u79 Z2415 79),Z3261⟩,⟨Z532,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u60 Z2649 60),Z3663⟩,⟨Z941,Z2025,Z2832,Z4016⟩,⟨(R u85 Z1168 85),Z2276,(R u121 Z2977 121),Z4118⟩⟩,⟨⟨Z332,(R u96 (R u92 Z1645 92) 96),Z2450,Z3321⟩,⟨(R u14 Z624 14),(R u101 (R Z1904 u69 69) 101),(R u60 Z2665 60),Z3823⟩,⟨Z1001,(R u57 Z2067 57),(R (R Z2880 u64 64) u184 184),(R Z4036 u90 90)⟩,⟨(R u96 Z1222 96),(R u101 Z2322 101),(R u121 Z3039 121),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 Z1242 57),(R u14 Z2333 14),(R u57 Z3117 57)⟩,⟨(R u79 Z344 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3328⟩,⟨(R u14 Z674 14),(R u37 Z1910 37),(R (R (R Z2698 u84 84) u100 100) u124 124),Z3868⟩,⟨(R u21 Z1044 21),(R u121 Z2093 121),Z2888,(R Z4042 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4163,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1363 u28 28) u155 155),Z2361,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u1 Z415 1),Z1737,Z2551,Z3488⟩,⟨(R (R u79 Z773 79) u80 80),Z1957,Z2768,Z3917⟩,⟨Z1076,Z2165,(R u57 Z2926 57),(R Z4061 u91 91)⟩⟩,⟨⟨(R u1 Z92 1),Z1500,Z2390,Z3227⟩,⟨Z469,Z1808,(R Z2616 u179 179),Z3608⟩,⟨Z896,(R u101 Z1996 101),Z2804,Z4001⟩,⟨(R u85 Z1110 85),Z2217,(R u121 Z2945 121),Z4094⟩⟩,⟨⟨(R u36 Z157 36),(R u96 (R u79 Z1582 79) 96),(R u79 Z2421 79),(R u96 Z3294 96)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u37 Z1885 37),Z2654,Z3756⟩,⟨Z946,Z2045,Z2841,(R Z4023 u84 84)⟩,⟨Z1182,(R u37 Z2290 37),(R u60 (R u57 Z3001 57) 60),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4147,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1282 u90 90) u91 91),Z2340,(R u121 Z3132 121)⟩,⟨Z371,(R u101 (R u65 Z1698 65) 101),Z2482,Z3380⟩,⟨(R u14 Z683 14),(R u37 Z1915 37),(R u37 (R u21 Z2716 21) 37),Z3899⟩,⟨(R u21 Z1057 21),(R u121 Z2106 121),Z2910,(R Z4046 u90 90)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1449 21),Z2372,(R (R Z3184 u64 64) u190 190)⟩,⟨(R Z429 u137 137),(R Z1761 u100 100),(R Z2565 u178 178),Z3496⟩,⟨(R (R (R Z802 u12 12) u15 15) u32 32),(R u37 Z1961 37),Z2776,(R Z3984 u90 90)⟩,⟨(R u21 Z1080 21),Z2169,(R u121 Z2930 121),Z4082⟩⟩,⟨⟨(R u65 Z115 65),(R u14 Z1517 14),(R Z2406 u15 15),(R (R Z3233 u64 64) u191 191)⟩,⟨Z479,(R Z1814 u100 100),Z2641,Z3635⟩,⟨Z901,Z2009,Z2813,Z4007⟩,⟨(R u21 Z1131 21),Z2221,(R u60 (R u57 Z2950 57) 60),Z4100⟩⟩,⟨⟨(R u76 Z178 76),(R u96 (R u79 Z1589 79) 96),(R u79 Z2427 79),Z3304⟩,⟨(R u79 Z556 79),(R u101 Z1891 101),(R u60 Z2658 60),Z3774⟩,⟨Z959,Z2052,Z2852,(R Z4027 u84 84)⟩,⟨Z1194,(R u101 Z2304 101),(R u57 Z3011 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1310 u28 28) u154 154),(R u14 Z2344 14),(R u121 Z3144 121)⟩,⟨(R Z401 u80 80),(R u36 Z1723 36),(R Z2486 u80 80),Z3425⟩,⟨(R u14 Z687 14),(R u101 Z1934 101),(R u101 (R u85 Z2742 85) 101),Z3904⟩,⟨(R u85 Z1062 85),(R (R Z2138 u44 44) u170 170),(R u57 Z2917 57),(R Z4052 u91 91)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1462 21),(R Z2379 u78 78),Z3205⟩,⟨(R u65 Z443 65),(R u36 Z1771 36),Z2590,Z3506⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1972 37),Z2791,Z3991⟩,⟨(R u21 Z1085 21),Z2185,(R u121 Z2934 121),Z4086⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1530 96),(R u79 Z2412 79),Z3258⟩,⟨(R (R Z510 u78 78) u90 90),(R u36 Z1831 36),Z2645,Z3645⟩,⟨Z908,Z2019,Z2824,Z4013⟩,⟨(R u21 Z1144 21),(R u76 Z2256 76),(R u57 Z2954 57),Z4115⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u96 (R u92 Z1637 92) 96),Z2437,Z3317⟩,⟨(R u92 (R u76 Z611 76) 92),(R u101 Z1896 101),(R u60 Z2662 60),Z3817⟩,⟨Z990,(R Z2059 u100 100),Z2862,(R Z4032 u84 84)⟩,⟨(R u96 Z1216 96),(R u101 Z2316 101),(R u57 Z3015 57),Z4133⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1353,(R u14 Z2348 14),Z3167⟩,⟨Z406,(R u36 Z1727 36),Z2511,Z3446⟩,⟨(R (R u14 Z697 14) u142 142),(R u101 Z1938 101),Z2764,Z3909⟩,⟨(R u85 Z1068 85),Z2144,(R u57 Z2922 57),(R Z4057 u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1481 85),Z2383,Z3209⟩,⟨Z455,(R u36 Z1775 36),Z2594,Z3522⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1986 101),Z2796,Z3997⟩,⟨(R u85 Z1106 85),(R (R Z2193 u44 44) u171 171),(R u121 Z2939 121),Z4090⟩⟩,⟨⟨Z147,Z1566,Z2416,Z3262⟩,⟨(R (R Z533 u12 12) u15 15),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u36 Z2650 36),Z3665⟩,⟨Z942,(R u36 Z2028 36),Z2837,(R (R Z4017 u84 84) u90 90)⟩,⟨(R u85 Z1169 85),(R u37 Z2278 37),(R u121 Z2978 121),Z4119⟩⟩,⟨⟨(R u79 Z334 79),(R u96 (R u92 Z1650 92) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3322⟩,⟨(R (R Z644 u5 5) u15 15),Z1905,(R u36 Z2666 36),Z3824⟩,⟨(R (R Z1011 u28 28) u148 148),(R u57 Z2070 57),(R (R Z2881 u64 64) u184 184),(R Z4037 u90 90)⟩,⟨(R u96 Z1223 96),Z2325,Z3105,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
