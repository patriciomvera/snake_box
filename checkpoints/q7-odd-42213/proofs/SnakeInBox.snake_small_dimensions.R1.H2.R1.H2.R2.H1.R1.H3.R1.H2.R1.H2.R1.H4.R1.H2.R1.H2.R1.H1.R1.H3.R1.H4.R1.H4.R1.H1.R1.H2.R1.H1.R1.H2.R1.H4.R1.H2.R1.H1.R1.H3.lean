import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 57349) (lf 1053944579064430754) (lf 123709085524113) (lf 16980353213)) (node (lf 13490069641) (lf 9002857885867424645268) (lf 123709890977949) (lf 3277149)) (node (lf 14429642887) (lf 12953575613) (lf 8707908163813707907236) (lf 105564391079976)) (node (lf 55528894308389) (lf 1044949476249747652) (lf 16040911023) (lf 16913072200))) (node (node (lf 1409359877) (lf 4228243495) (lf 51132995510293) (lf 2072801)) (node (lf 7674638247921714299016) (lf 1548349) (lf 69825498701915) (lf 85771570872336)) (node (lf 10404369013426366930962) (lf 46734412161093) (lf 9076870068535266164902) (lf 116560312827956)) (node (lf 8412526040113556504708) (lf 1695939) (lf 1007699) (lf 139652339056726))) (node (node (lf 2617434119) (lf 35737416605713) (lf 51682885550102) (lf 3178789)) (node (lf 46732801122323) (lf 139101174472885) (lf 140202699579599) (lf 10469531676)) (node (lf 6375858199) (lf 125908377182341) (lf 15638257833) (lf 126456722931776)) (node (lf 26940786663461) (lf 15906480325) (lf 2056403) (lf 2064491))) (node (node (lf 40134925950983) (lf 12550840499) (lf 14832853147) (lf 3277117)) (node (lf 12147925125) (lf 8523358271) (lf 6913040483) (lf 548899)) (node (lf 12953329809) (lf 127008023060679) (lf 1941613) (lf 15436636262)) (node (lf 6789194545579406164104) (lf 8781650092566125265038) (lf 16443547829) (lf 6789194545579406164104)))) (node (node (node (lf 9518817198302440767492) (lf 7315267629) (lf 1728595) (lf 69827176546366)) (node (lf 95118293082253) (lf 3355754518) (lf 123709890928845) (lf 3178861)) (node (lf 12416376981) (lf 12953559201) (lf 1892455) (lf 117659019165736)) (node (lf 55528894275589) (lf 1044949476249731208) (lf 1958125) (lf 125358553464916))) (node (node (lf 4630814725) (lf 7449600047) (lf 522468140014665748) (lf 3162371)) (node (lf 1543675923) (lf 35738221977645) (lf 69825498701903) (lf 9664225296)) (node (lf 1286173) (lf 55531042086981) (lf 57731273498665) (lf 126455917625396)) (node (lf 6912548903) (lf 1925339) (lf 679987) (lf 15772418144))) (node (node (lf 10134560903) (lf 106114751783081) (lf 999917328870719638) (lf 3211559)) (node (lf 46732801122309) (lf 139100905971869) (lf 53332690051153) (lf 117658213859356)) (node (lf 4362346525) (lf 1630279) (lf 128108474212521) (lf 139650862661696)) (node (lf 468396903785332744) (lf 6376005711) (lf 1728691) (lf 17047715966))) (node (node (lf 9740205138888510980100) (lf 33538661720085) (lf 9224371956933029675162) (lf 3227975)) (node (lf 117108525670533) (lf 516143) (lf 1876069) (lf 14228414548)) (node (lf 303139) (lf 118211393151111) (lf 15906676941) (lf 1925315)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 16577781975) (lf 8560118009301034123400)))) (node (node (node (lf 1597573) (lf 12684992677) (lf 5839151123) (lf 17114587327)) (node (lf 9961593105863934074886) (lf 12416622761) (lf 139103053717709) (lf 3211631)) (node (lf 828750302433935496) (lf 581699) (lf 495453140528414790) (lf 11275165736)) (node (lf 125905692598437) (lf 745551) (lf 15906513073) (lf 16913170516))) (node (node (lf 13221601413) (lf 12819226791) (lf 1098999269653364884) (lf 3252619)) (node (lf 10403094675) (lf 11658630518499585654812) (lf 8523604059) (lf 123154966773776)) (node (lf 51131384569877) (lf 125907840344261) (lf 7047258185) (lf 139650057355316)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 2007267) (lf 15301697636))) (node (node (lf 11208351879) (lf 12953460905) (lf 9076798001593970114710) (lf 3195179)) (node (lf 12147925139) (lf 4362592315) (lf 53332622934096) (lf 10469859356)) (node (lf 6510092321) (lf 47833655336967) (lf 893035) (lf 14228676692)) (node (lf 101716168335525) (lf 7449862223) (lf 958517) (lf 101716168335525))) (node (node (lf 13490004103) (lf 522446697188851732) (lf 51133398294557) (lf 3195211)) (node (lf 1237015) (lf 1581121) (lf 4280113054993776934948) (lf 15436374118)) (node (lf 1351843) (lf 1646665) (lf 1957999) (lf 17047249022)) (node (lf 10994736881380318609442) (lf 12396576851988690042896) (lf 13946306040904549089338) (lf 10994736881380318609442)))) (node (node (node (lf 1335443) (lf 3288719399) (lf 14698602707) (lf 17114833089)) (node (lf 44533509398543) (lf 4094124083) (lf 8265136760400524181660) (lf 3187075)) (node (lf 101165808402568) (lf 1630403) (lf 9076870068535266394310) (lf 105565196386356)) (node (lf 125906229502117) (lf 1695949) (lf 958563) (lf 126458199326806))) (node (node (lf 1105927) (lf 1450033) (lf 1761367) (lf 3326217)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 123710025195735) (lf 139647641436176)) (node (lf 8117414157133615939732) (lf 125907571875973) (lf 15638257893) (lf 116561118134336)) (node (lf 783718705347707014) (lf 14027432133) (lf 2023651) (lf 15435915366))) (node (node (lf 13356032135) (lf 434227) (lf 6376087635) (lf 3326251)) (node (lf 117110136283283) (lf 532543) (lf 53332488618016) (lf 11275624488)) (node (lf 53330676293649) (lf 98530627489893313900199942) (lf 1941739) (lf 15033983072)) (node (lf 101716705222821) (lf 16040714439) (lf 16980549861) (lf 101716705222821))) (node (node (lf 11342520453) (lf 9002857885867424759972) (lf 51132995575837) (lf 3342667)) (node (lf 5838659591) (lf 292768064666468384) (lf 128108474179749) (lf 2064547)) (node (lf 1351717) (lf 468414498119122952) (lf 13503516619794991923246) (lf 125357748158536)) (node (lf 1925293) (lf 123709085556937) (lf 17114816731) (lf 1925293))))) (node (node (node (node (lf 548869) (lf 1417261) (lf 14027399313) (lf 9335178535360133824700)) (node (lf 13490266249) (lf 3422871575) (lf 139103053766869) (lf 3342685)) (node (lf 117657878806662) (lf 12953575601) (lf 9003056068993060733092) (lf 11274838056)) (node (lf 55528088969221) (lf 936859236700815496) (lf 17114718415) (lf 139651399532616))) (node (node (lf 2483101701) (lf 3154436111) (lf 522468140014780484) (lf 2072769)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 6510338139) (lf 10939924496)) (node (lf 120407060603027) (lf 55531042054213) (lf 9076870067985174806694) (lf 117659824472116)) (node (lf 1368103) (lf 1794255) (lf 1007667) (lf 125359358771296))) (node (node (lf 4764917767) (lf 35737416572945) (lf 423386199232135190) (lf 3227941)) (node (lf 29139004465157) (lf 139101174472861) (lf 1008928926708973774) (lf 13087506460)) (node (lf 423372451980984342) (lf 7822338331541218279556) (lf 128108608430249) (lf 12885778496)) (node (lf 22542605918217) (lf 13758931085) (lf 2056371) (lf 2064619))) (node (node (lf 40134925950981) (lf 12148170899) (lf 14967070931) (lf 3326269)) (node (lf 14295408773) (lf 516155) (lf 106993846205060452603936802) (lf 1335363)) (node (lf 15100813457) (lf 118210990497927) (lf 1639370194860933196) (lf 876611)) (node (lf 8560118009301034123428) (lf 1712209) (lf 16443416757) (lf 8560118009301034123428)))) (node (node (node (lf 1106053) (lf 4094009381) (lf 5839167571) (lf 69827176415294)) (node (lf 112710479126669) (lf 4161060886) (lf 139103322218709) (lf 3244397)) (node (lf 10805764233) (lf 12953460897) (lf 61029942616103) (lf 123156577386536)) (node (lf 88255274378863047984037892) (lf 647245) (lf 16040960209) (lf 126458065109076))) (node (node (lf 10000343173) (lf 4058562945784431820814) (lf 121510330671253) (lf 3187075)) (node (lf 1812127763) (lf 35738221977629) (lf 6510338127) (lf 13087408144)) (node (lf 51131384569883) (lf 55531042021381) (lf 7047274569) (lf 12080472116)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 549502932790951986) (lf 16913268832))) (node (node (lf 11208302727) (lf 11879702697) (lf 1108007568553951382) (lf 3309863)) (node (lf 10182836931262867980292) (lf 139100905906333) (lf 53332690051105) (lf 123155772080156)) (node (lf 6509830173) (lf 47834058006599) (lf 15638012073) (lf 13422362691)) (node (lf 468400752277372936) (lf 7449747535) (lf 9224480056518695862450) (lf 468400752277372936))) (node (node (lf 9731907719) (lf 270245118056103956) (lf 1810525) (lf 3293511)) (node (lf 117110136348821) (lf 8523341871) (lf 55531981545509) (lf 14362632278)) (node (lf 319523) (lf 127008023044231) (lf 15906676909) (lf 2064451)) (node (lf 8560118009301034107016) (lf 53331750395977) (lf 2056315) (lf 8560118009301034107016)))) (node (node (node (lf 1204359) (lf 11611185293) (lf 14430150867) (lf 9408965512754617893054)) (node (lf 113809185431687) (lf 12953526441) (lf 121510330736797) (lf 3285391)) (node (lf 87970997764232) (lf 680003) (lf 495453140528414758) (lf 15771959336)) (node (lf 99517145063557) (lf 876623) (lf 1908913) (lf 139652204838996))) (node (node (lf 11074183301) (lf 16040452263) (lf 1098995421161226388) (lf 3293443)) (node (lf 12013707411) (lf 11658617006051033448476) (lf 6376054863) (lf 126453501706256)) (node (lf 88521223397517) (lf 112713432342661) (lf 7047258153) (lf 12885450816)) (node (lf 96218610196615) (lf 7315529805) (lf 2007251) (lf 15772450916))) (node (node (lf 13355835527) (lf 11879653521) (lf 6376104027) (lf 3244331)) (node (lf 14295408787) (lf 4362592315) (lf 436900847076114464) (lf 15771861020)) (node (lf 35736342732817) (lf 56629748359175) (lf 909419) (lf 14362001475)) (node (lf 92919941079177) (lf 14027448519) (lf 7852564565) (lf 92919941079177))) (node (node (lf 110512261111943) (lf 522450545680875540) (lf 53332555767885) (lf 3244363)) (node (lf 188435) (lf 35738356260897) (lf 4280131069392286416932) (lf 1335403)) (node (lf 1368227) (lf 44535120437257) (lf 69826438291535) (lf 116561655005256)) (node (lf 1433773) (lf 123709085573321) (lf 17114833147) (lf 1433773)))) (node (node (node (lf 1597587) (lf 4228259887) (lf 14430134419) (lf 2089185)) (node (lf 114910844690577) (lf 8254890043) (lf 9298167940976811278492) (lf 3219847)) (node (lf 101165808386184) (lf 1728707) (lf 9076870068535266394278) (lf 12080144436)) (node (lf 125906229436549) (lf 1679555) (lf 958547) (lf 14362173526))) (node (node (lf 2617319431) (lf 35737416622121) (lf 51682885648454) (lf 3211535)) (node (lf 1220629) (lf 139100906021021) (lf 123710025162959) (lf 10940022812)) (node (lf 8117414157133615890572) (lf 125908377247941) (lf 128108608659657) (lf 117660629778496)) (node (lf 1035923583082487970) (lf 14832771277) (lf 2023635) (lf 15772467302))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 8255168603) (lf 3178801)) (node (lf 10537312389) (lf 8523358271) (lf 15101304993) (lf 12080930868)) (node (lf 10805813393) (lf 98531217785703672605851654) (lf 1958123) (lf 15301640259)) (node (lf 97318121808009) (lf 16040845519) (lf 16980549845) (lf 97318121808009))) (node (node (lf 13490004101) (lf 9002857885867424759956) (lf 12839366271999406604316) (lf 3178833)) (node (lf 712727) (lf 35738289045536) (lf 130307497435301) (lf 17046683683)) (node (lf 29140078370853) (lf 468418346611163144) (lf 13503584176538449985582) (lf 126457259802696)) (node (lf 1925295) (lf 14027432137) (lf 16846119099) (lf 1925295))))) (node (node (node (node (lf 155655) (lf 3288703013) (lf 15101206673) (lf 2089087)) (node (lf 7379454313395251101828) (lf 4161159206) (lf 121510733455517) (lf 3318163)) (node (lf 10805764245) (lf 106115557105825) (lf 9003074083391570215076) (lf 13087604776)) (node (lf 29140078338053) (lf 1044945627757707400) (lf 140203773452495) (lf 117661971955796))) (node (node (lf 2483200005) (lf 7449468967) (lf 522468140014780436) (lf 16980385985)) (node (lf 7674638256168252833928) (lf 35738222026781) (lf 69825498701911) (lf 98965710602256)) (node (lf 119859250954395) (lf 46734143692805) (lf 1908841) (lf 123157382692916)) (node (lf 3154452519) (lf 1925327) (lf 811091) (lf 126458870415456))) (node (node (lf 4765048839) (lf 11215841098488869093392) (lf 122609976533143) (lf 3309861)) (node (lf 46731190509573) (lf 103915996946589) (lf 1144037465621479630) (lf 109961632350236)) (node (lf 423372451980984334) (lf 8412634141899923931268) (lf 15638241481) (lf 15772155968)) (node (lf 26940786663433) (lf 1695823) (lf 1859795) (lf 17046683755))) (node (node (lf 40134926016521) (lf 12550824083) (lf 16846151899) (lf 3350935)) (node (lf 14295670933) (lf 8523341883) (lf 15504023779) (lf 1597603)) (node (lf 15101075617) (lf 127007083520135) (lf 1639370194860736556) (lf 1925187)) (node (lf 8560081976655523119240) (lf 53331750412361) (lf 17114783975) (lf 8560081976655523119240)))) (node (node (node (lf 1204357) (lf 7315234853) (lf 6107603027) (lf 69826371108926)) (node (lf 918828892453707908) (lf 106115288703145) (lf 123709890928797) (lf 3309933)) (node (lf 12416458903) (lf 1597507) (lf 56631493189671) (lf 125355600674856)) (node (lf 88255274414894044026257412) (lf 630851) (lf 16040960177) (lf 14227955796))) (node (node (lf 11074084997) (lf 11879702695) (lf 1098999269653364932) (lf 3195139)) (node (lf 3025491222364862709779) (lf 35738221912093) (lf 8523620447) (lf 116557896908816)) (node (lf 51129505521685) (lf 97926681079912863791333380) (lf 7047274537) (lf 15772057652)) (node (lf 6912598055) (lf 1679437) (lf 2023669) (lf 139653010145376))) (node (node (lf 13355786375) (lf 106114751766697) (lf 1108003719927611542) (lf 3326247)) (node (lf 10182981046450943836164) (lf 9298023808194401632412) (lf 53332689952801) (lf 125354795368476)) (node (lf 4362346513) (lf 56630151028807) (lf 1049465172316979368) (lf 13423370312)) (node (lf 468400752277356552) (lf 6375989319) (lf 958565) (lf 468400752277356552))) (node (node (lf 110510650499207) (lf 522450545680990244) (lf 53332555817045) (lf 3342663)) (node (lf 117110136283269) (lf 1040447) (lf 4280131071041755430980) (lf 15033720928)) (node (lf 417827) (lf 7896134315035445444742) (lf 16980484301) (lf 2064579)) (node (lf 483375) (lf 53331750395921) (lf 8523833435) (lf 483375)))) (node (node (node (lf 1335431) (lf 15906218149) (lf 14698586323) (lf 2089213)) (node (lf 113261375783055) (lf 105565532881064) (lf 139103053717661) (lf 3309935)) (node (lf 101165808402580) (lf 811075) (lf 468430992672604198) (lf 16912810024)) (node (lf 125906229469349) (lf 745539) (lf 1071986469257216176) (lf 123159664394326))) (node (node (lf 13221666949) (lf 16040452239) (lf 9003002017000365523092) (lf 3326211)) (node (lf 10403111059) (lf 106115557187765) (lf 8523604055) (lf 15771762704)) (node (lf 103914654638235) (lf 125908377215173) (lf 57731139051561) (lf 13087801408)) (node (lf 127005338443943) (lf 6241755205) (lf 2007219) (lf 16913301604))) (node (node (lf 11208417415) (lf 12953460881) (lf 6241869907) (lf 3260715)) (node (lf 99516339626131) (lf 69823350956091) (lf 53332622934048) (lf 16912711708)) (node (lf 53328528777233) (lf 56630687948871) (lf 876643) (lf 14362894422)) (node (lf 101716705222823) (lf 14966989007) (lf 7852564533) (lf 101716705222823))) (node (node (lf 9731907717) (lf 103916265447589) (lf 53332555767837) (lf 3260747)) (node (lf 5838659603) (lf 35738289143856) (lf 4280131071041755185188) (lf 1925283)) (node (lf 1466531) (lf 468418346611163204) (lf 69826438291503) (lf 117661166649416)) (node (lf 1417379) (lf 14027448521) (lf 16980599003) (lf 1417379)))) (node (node (node (lf 873787397950718084) (lf 3288719375) (lf 14698569875) (lf 2089153)) (node (lf 6493974569610265067656) (lf 4501284810151336230938) (lf 1826911) (lf 3277179)) (node (lf 1269787) (lf 1859779) (lf 8781695141208057757862) (lf 13087703092)) (node (lf 6641602578041397330052) (lf 1794253) (lf 958515) (lf 15772336214))) (node (node (lf 4764803079) (lf 35737416622097) (lf 51682885648406) (lf 3178773)) (node (lf 29139004465171) (lf 106115557138605) (lf 140202833862871) (lf 98966515908636)) (node (lf 6375612439) (lf 117111747289221) (lf 128108608659625) (lf 123158187999296)) (node (lf 1035923583015338118) (lf 15906513101) (lf 2023603) (lf 16913317990))) (node (node (lf 1122313) (lf 483379) (lf 14967087323) (lf 3211569)) (node (lf 12147990677) (lf 4362592303) (lf 1013431976714698912) (lf 12885426211)) (node (lf 12953329821) (lf 98531217821735768159698950) (lf 1925347) (lf 15302418532)) (node (lf 128104984289445) (lf 14966972559) (lf 16980549813) (lf 128104984289445))) (node (node (lf 110512261111941) (lf 9002839869819446395028) (lf 12839352759550854397980) (lf 3293521)) (node (lf 5838659591) (lf 35738154827808) (lf 9003074085041039229124) (lf 17046986878)) (node (lf 55528357437477) (lf 468418346611146760) (lf 17114718439) (lf 13422649416)) (node (lf 1532067) (lf 15101206733) (lf 16980598973) (lf 1532067))))) (node (node (node (node (lf 548871) (lf 4094042157) (lf 8265082710607389065360) (lf 69827176546398)) (node (lf 86321394720901) (lf 4161159190) (lf 139103053766813) (lf 3342691)) (node (lf 10134659209) (lf 12953559217) (lf 9003074085041038983332) (lf 109962437656616)) (node (lf 55528894341157) (lf 1044949476249747592) (lf 140203773452463) (lf 123159530176596))) (node (node (lf 4630683653) (lf 4228243471) (lf 522464291522641940) (lf 1843393)) (node (lf 1204243) (lf 33539064504349) (lf 6510338135) (lf 105562780467216)) (node (lf 119859250946194) (lf 55530236715013) (lf 7047274597) (lf 125356405981236)) (node (lf 2751782919) (lf 1794243) (lf 811059) (lf 15033262176))) (node (node (lf 9597689991) (lf 11215908654132681342992) (lf 1108007568553951430) (lf 3326245)) (node (lf 46732801187861) (lf 139100905971885) (lf 1843297) (lf 116558702215196)) (node (lf 1318945) (lf 8412670172895966150788) (lf 15638241449) (lf 16913006656)) (node (lf 468400752277372964) (lf 5436465223) (lf 1859763) (lf 17047576702))) (node (node (lf 9740061023700435124228) (lf 1482805) (lf 14967070875) (lf 3227973)) (node (lf 99516339626117) (lf 8523341883) (lf 8634112179769926238370) (lf 13423108168)) (node (lf 1008911880453062800) (lf 127008023109831) (lf 16980484325) (lf 1597547)) (node (lf 8560118005452542083208) (lf 44535523123217) (lf 17114783959) (lf 8560118005452542083208)))) (node (node (node (lf 1335429) (lf 11879686309) (lf 5704933395) (lf 572024230268092478)) (node (lf 1171471) (lf 12953526453) (lf 123709890863261) (lf 3342701)) (node (lf 12416376969) (lf 565315) (lf 61029808136231) (lf 126455112319016)) (node (lf 99517413531813) (lf 647235) (lf 16040730801) (lf 15772319828))) (node (node (lf 13221568645) (lf 11879702671) (lf 990909030104334484) (lf 3227907)) (node (lf 10134659219) (lf 33538661785629) (lf 6376087639) (lf 117657408552976)) (node (lf 51131384602653) (lf 117111747322053) (lf 57731273269289) (lf 16912908340)) (node (lf 6912532487) (lf 5436448837) (lf 2056437) (lf 126459138850916))) (node (node (lf 10134610055) (lf 97318390276241) (lf 1108007568553853078) (lf 3162411)) (node (lf 10537312403) (lf 1564735) (lf 53332555735073) (lf 126454307012636)) (node (lf 6509830161) (lf 56630687899719) (lf 1925227) (lf 14227767363)) (node (lf 97318121824421) (lf 7449731143) (lf 958549) (lf 97318121824421))) (node (node (lf 11342520455) (lf 522450545680990228) (lf 53332555816989) (lf 3162443)) (node (lf 7822230220957683957892) (lf 105565935583406) (lf 4280131071041755430948) (lf 15302156388)) (node (lf 811043) (lf 8486430125394151096454) (lf 139104127590573) (lf 17046683715)) (node (lf 876591) (lf 53331750363153) (lf 8523833403) (lf 876591)))) (node (node (node (lf 1597575) (lf 1433647) (lf 14295916691) (lf 17114833121)) (node (lf 113261375774854) (lf 4228358203) (lf 139103053652125) (lf 3252619)) (node (lf 101165137297544) (lf 1614019) (lf 131407277777095) (lf 139649252048936)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 1007733) (lf 125358687682646))) (node (node (lf 13221798021) (lf 8781505959783715618958) (lf 1098999269653250196) (lf 3350935)) (node (lf 12013723795) (lf 103916399665309) (lf 8523604047) (lf 16912613392)) (node (lf 121508719763613) (lf 117111478853765) (lf 7047028777) (lf 109964048269376)) (node (lf 127004935774343) (lf 7315628109) (lf 2056439) (lf 139653278580836))) (node (node (lf 13355901063) (lf 1466419) (lf 8255152219) (lf 3309867)) (node (lf 117108525670547) (lf 4362592303) (lf 53332622835744) (lf 139648446742556)) (node (lf 53330676293661) (lf 56630687883271) (lf 1007723) (lf 15033172035)) (node (lf 128104984289447) (lf 14966972615) (lf 7852433461) (lf 128104984289447))) (node (node (lf 92918464454789) (lf 6936804533563976614036) (lf 53332555702301) (lf 3293515)) (node (lf 188423) (lf 35738289143840) (lf 130307766132933) (lf 2064419)) (node (lf 1859747) (lf 360328107062231048) (lf 69826438094895) (lf 123158724870216)) (node (lf 1532077) (lf 123709085573265) (lf 16980598971) (lf 1532077)))) (node (node (node (lf 1089541) (lf 7449485359) (lf 1744981) (lf 17114603713)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 53332690034775) (lf 3342715)) (node (lf 3959660571) (lf 1613893) (lf 9076843046387410583718) (lf 109963242962996)) (node (lf 8412490009117514285188) (lf 1925325) (lf 1007715) (lf 16913186902))) (node (node (lf 1543626759) (lf 35737416605737) (lf 47834259308566) (lf 3326235)) (node (lf 46731190509587) (lf 106115557138589) (lf 140202699612375) (lf 105563585773596)) (node (lf 6375858209) (lf 125907840311429) (lf 15638257865) (lf 125357211287616)) (node (lf 1384489) (lf 14832738501) (lf 2056419) (lf 139653412798566))) (node (node (lf 22541129293831) (lf 417811) (lf 16846135515) (lf 3244337)) (node (lf 14295474325) (lf 69823350956079) (lf 1859683) (lf 12886237248)) (node (lf 15100813469) (lf 118211393167559) (lf 2056427) (lf 15435874371)) (node (lf 128104447385737) (lf 16040714383) (lf 16443547861) (lf 128104447385737))) (node (node (lf 11342585993) (lf 9002857884217955877012) (lf 123709890978005) (lf 3195229)) (node (lf 14429642899) (lf 106115691421857) (lf 9003074085041039229092) (lf 98967321215016)) (node (lf 29139809902597) (lf 114912455614661) (lf 16040911055) (lf 15772221512)) (node (lf 1925307) (lf 15101206729) (lf 16980484285) (lf 1925307))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbda2f8c5570be1 0x1f360a487cb85b2 0x9de13b85b50501 0x10f2073c0e70326) (w 0x3740ce42818816 0x168430547cf81b6 0x179c26084468fa3 0x14542d382888fa7)) (q (w 0x1f5e1a784408fab 0x140628085b10a0d 0x7c417581a50509 0x18c432086530316) (w 0x24314862f0c56 0x23404980a08a0f 0x168c14347d98756 0x10f23eec60b0fb7))) (q (q (w 0x16cc21747df8b52 0x964143442f886e 0x10923f0c0fb086f 0x179c22547e38816) (w 0x1f9e07d843e8fcb 0x112622485bb089d 0x10ca227c4bb06be 0x1fae07687e9866e)) (q (w 0x1fb639785670e4d 0x1fbe148828f0e01 0x19c23f8c0e50861 0xd8c02d47f38d36) (w 0x1fde2d284f08feb 0x13f23fcc56709f9 0xd8422647fb8a92 0x1ffe12c82708ffb)))) (q (q (q (w 0x10a2400c5a10c0d 0xcbc21644298b9e 0x1fc62f187f09007 0x63c0ca87b30401) (w 0xd8c224480582e2 0x202616d860a900f 0x1b1a405c5270f45 0x802406c6bd01ca)) (q (w 0x17443ff424d849a 0x89c11182848fff 0x89e197842e8447 0x9aa407c5610c05) (w 0x1bfa135c2730b3a 0x9ce3f787190526 0x1e4a2cec5db0e41 0x16723f7c73101ca))) (q (q (w 0x1a1433b459d8bba 0x20460f883970cae 0x364409c26304f5 0x205e1b1801c902b) (w 0x19660f886370cb1 0x13c240cc4130861 0x37c390481b8b4e 0xe1a406c80d01ba)) (q (w 0x10ba40ec3850772 0x35e197849301ae 0x205a40fc2db05f5 0x9440f548178632) (w 0x13842784821832a 0x57c0ae873c9047 0x5c40b981e6904b 0x201e25c8806904f))))) (q (q (q (q (w 0x182a414c15f0225 0x16a4213482b8bda 0x195e32b81f0905b 0x20be2a181b703d1) (w 0x20c620e812308d1 0x46a419c7d10879 0x9440f4483581ba 0x60413548378a96)) (q (w 0x20ee22f85ca9073 0x44a41ec493044d 0xd04219483f8102 0x210e16c82f49083) (w 0x45a422c2db0509 0x46a423c0f10176 0xcd4281484981b6 0x17ee2fd85ca9097))) (q (q (w 0x15e41cb87f30d21 0x21362d188088fe7 0x18ba427c151103d 0xb1c10048518d2e) (w 0x214433948538572 0x9b2428c3970012 0x1a5c339485584b2 0x2166252843a90af)) (q (w 0x80242dc2590509 0x135a15dc2bb0596 0x18dc31a42cb895a 0x18de13180b88c6b) (w 0x217621185a509d9 0x71a06ac0d51025 0xb6c42d48138302 0x21862fa85ca90bf)))) (q (q (q (w 0x175c23a80c70849 0x2196176860a90c7 0x219e0c0853509e1 0x21a639f83230e6d) (w 0x75611681d50371 0x22435c3230845 0x1092317c6310c5e 0x1c9a318c2710b52)) (q (w 0x10a2436c71f0646 0x6d4100486f8176 0x21ce1f784d890e3 0xa12329c65303e1) (w 0x19cc1cb48758b4e 0x21de15a82008ce7 0xb1616282b70401 0x9c2127c24f0401))) (q (q (w 0x9ea43cc5d7105a 0x21c09d487b8422 0x21fe2b784fe90fb 0x108a440c5a30c15) (w 0x18a4004488388e6 0x11d421246298c56 0x1352442c6d50c57 0x127426a488788ea)) (q (w 0x222e16c828a9113 0xa220eac17303a9 0xd04281488d84b2 0x224624e87e4911f) (w 0x10c2449c075013d 0x31c1374895892a 0x226616c885a912f 0x112a44dc14b09a9)))))) (q (q (q (q (q (w 0x21c449489d8826 0x227e041811a9127 0x10ca43bc2bd10ed 0x167c30748a18826) (w 0xffc1c148a38a22 0x161e2c38200914b 0x111a453c4bb088d 0x109a454c4190972)) (q (w 0x22ae2e983230fee 0x22b616087c310ed 0x144a457c5d3084d 0x15d440848b189c2) (w 0x169428a48b38ae6 0x22de272851a916b 0x9f245cc04b0231 0x22ee070811b005a))) (q (q (w 0x22f63cf84b50f91 0x22fe08c802b0229 0x9da460c46b085d 0xb413b48c381ba) (w 0x14b43bd48c58056 0x1540dc48c78a6e 0x39421942318462 0x16c42e382789193)) (q (w 0x16c42e3827c9197 0x233e2f48522919b 0x23462f184131191 0x112231ac6350011) (w 0x17a428f48d38972 0xdf246ac4e50a72 0x66c13e48d780ca 0x21ec13e48d98bc2)))) (q (q (q (w 0x236e25e87e490f7 0x2376006800b0205 0x180a46fc4e10a29 0xcd40cf48e18bd6) (w 0xe1a471c27d0866 0x10c2472c3ff0a7e 0x139428c48e78916 0x23ae017843291d3)) (q (w 0x199a472c36511c9 0xcb6196839710ae 0x199e3c083230f69 0x8c242bc2630205) (w 0x5cc0dd423182e6 0xdbe18c836e8377 0xdb2273c31d09cd 0xc5c1a3436d8632))) (q (q (w 0xd0e18b8342868f 0x6e21a2c3170689 0x5cc0de41b982e6 0x67e0b8819e837b) (w 0x6820cec1710339 0x15442b141a182e2 0x15962a885648ac7 0x1f3a0d8c16b0361)) (q (w 0xc441ac47cf82e2 0xd76188835c86b3 0x15ea1adc31106b5 0x154c2bc457b8aa6) (w 0x138e2aa84e28af3 0x6320c5c1690315 0x1cc417418d82d2 0x212e2ef884a905f))))) (q (q (q (q (w 0x224a43fc5d910fd 0x177c447489382b6 0x23262f188c8911f 0x222a433c5d510cd) (w 0x154c459488b81f6 0x1f6600b87d89167 0x220b4c1690a0d 0x18b400445078c66)) (q (w 0x18b632781f08013 0x7c2319c65103e1 0x19bc1cb41f18caa 0x194633883968c9f) (w 0xe5a32ac675072d 0x19e41cb466f8cee 0x138e34384e2872f 0x17c2338c69d0be1))) (q (q (w 0x1a6431645f18d3e 0x193e34c864e8c5b 0x2233ac69b0cfd 0x1a6c31940098d36) (w 0x194634d86508c67 0x19a2321c6970c85 0x1a4c0f846698d2e 0x1956349865483e3)) (q (w 0x19f2335c6850cd5 0x1a1428346778d0a 0x19be342866e8a0f 0x18fa323c6650c8d) (w 0x1994326463f8cca 0x18e633286388c9b 0x72331c6650cc5 0xe8400e46658ed2)))) (q (q (q (w 0xc6e18d801c8743 0x7218bc3170039 0xc3400e46798ece 0xc6618c801c861b) (w 0x7218ec31d0039 0xe9c00e439b8736 0x19f6382801c874f 0x7233fc75d0039)) (q (w 0x1d4400e46858e9a 0x1a4e39a801c8d0f 0x7234bc76d0039 0x1d5400e46998ee2) (w 0x1a763b0801c8d37 0x7234fc7590039 0x1aac00e47058e3a 0x76361801c8d57))) (q (q (w 0xeaa00dc01b0755 0x441d546c38dca 0x5e00b83aa8023 0x19921d5c6f50d85) (w 0x5dc27346658dea 0x19e6379867889cf 0xc72186c6e30619 0x5bc271431d82ee)) (q (w 0x138e36c867c82df 0x1a1233ec6ef0cfd 0x1ba4343467f8dce 0x1a1e36f86928d0b) (w 0x1a62349c6f90d2d 0x1bac34d46978dfa 0x1a6e378869c8d33 0x1c1234ec6ed0d3d))))))) (q (q (q (q (q (q (w 0x1a8c355469f8db6 0x7635d801c8d47 0x1f62355c1510595 0x169c13846c38016) (w 0x1c1616c87e08dcb 0x1c760c0881b04d9 0x1b5239ac07111c9 0x14cc3bc474d8556)) (q (w 0xcd41c447518a6e 0x1d661ff87558a8a 0x9f443d802d033d 0x1c762ea871c8ebb) (w 0x15141ff83390711 0x1d9e15582fc8ec3 0x1da616c80fb050d 0x13fc130856b0599))) (q (q (w 0x1784466827704fa 0x1f823b6c547032a 0x964137477185da 0x654131827c8fb3) (w 0x239617082f69037 0x23b61ff854b070d 0x1e0a477c2ab11c9 0x9f2478c7b70646)) (q (w 0x14c43db48f38326 0x14c43b948f58f06 0x17343da47898f12 0x23e620b831691ef) (w 0x1c9a47dc42f0fe2 0x1c9a47ec5cd0ba2 0x1e0247fc71f0a62 0xa02480c7b50a62)))) (q (q (q (w 0x241625a890381f6 0x9b2483c2ab0f99 0x2142484c1810baa 0x13c2428c40f081a) (w 0x2ec2d2827702f2 0x242e2e984290846 0x1352486c82d04dd 0xbb4143490f895a)) (q (w 0x20ae250882a9223 0x1352489c1a91161 0x11b41cb49158946 0x24661b08522922f) (w 0x245248dc25f050d 0x11b4211491588da 0x247e25084d4923b 0x7c4330492188da))) (q (q (w 0x11bc48f49238566 0x24961e1808c923f 0xbf2493c2d905f5 0x6a428a4929855a) (w 0x1832496c4e11257 0x1f72497c2ed095a 0x111c226849d01e2 0x125407584309263)) (q (w 0xd7c3e949338bba 0x24de2488802926b 0x4400b801b0d0d 0x24ee2d182849273) (w 0x109249ec1a70511 0x182a49fc60308d6 0x17bc25682e785ce 0x250e2e684f49283))))) (q (q (q (q (w 0x10c24a2c4ab09ad 0xc41a249478176 0x9742d543c38786 0x252e16e82fa9293) (w 0x1faa4a6c5e70c25 0x87c30447eb8bc6 0xc3c211494f8436 0x87c30649518626)) (q (w 0x1a242b249538436 0x8244aac5510c9e 0x86449d894e92af 0x18b432d493b8436) (w 0x19ea123c2470cb7 0x111a33dc3f10c9e 0x15924a7c5e906c2 0x155427749598412))) (q (q (w 0x25762d3851492b7 0x257e10d82190515 0x14524b0c21b0509 0x86445840438086) (w 0x13842774963843e 0x14424b2c5cd09df 0x1b524b3c3cd07a2 0x10a4b4c2c1057e)) (q (w 0x18bc32f40438082 0x25b627084ec92d7 0x25be3b586230e65 0x1a3a4b8c3b712ad) (w 0x25662a889590cb2 0x25ce2ab85530c0d 0x25d616a85ef0c15 0x25de30a86230e91)))) (q (q (q (w 0x25e63a3861d0f91 0xedc276497792ee 0x25f62f1879092f7 0x14fc4bfc3610a31) (w 0x138402149818afa 0x261620984349307 0x256a4c3c2a105ed 0xdc18b495b8aa2)) (q (w 0x262e1f7837c9313 0x19f24c6c0250391 0x263e008801b002e 0x25f24c8c4130ff9) (w 0x1be4456497d8bba 0x15f429048ad8582 0x5c44c449938bce 0x265624e84489313))) (q (q (w 0x19ca49cc7451271 0xecc42e49978946 0xd244ca4999875e 0x15442aa84ec932b) (w 0x26762f786089337 0x267e21983bf0935 0x243a4d0c01b0631 0x8fc32b490f88d6)) (q (w 0xb7c17d49a38476 0x11442e28518934b 0x269e29f83610afa 0x8c44d4c5bf0c25) (w 0x15f44c989a70a32 0x238a118c3610bd2 0x178c13180d910f6 0x25d440848e38fd6)))))) (q (q (q (q (q (w 0x269e2fb86029327 0x8c2426c84d050d 0xf3c28a42318a7e 0x6a427085291226) (w 0x26ae209894e9227 0x14fc4d6c361070d 0x10cc1df8344935f 0x3406c89b18862)) (q (w 0x26d625687c89367 0x19ba4dbc0171311 0x2472250c4a90942 0x15c4306491d881a) (w 0x26ee23584d49373 0x9e24dec3d90c25 0x9f24dfc17502e2 0x171428f49c18b86))) (q (q (w 0xdac22649c388a2 0x271e12a86b4938b 0x26861af83631341 0x1faa4e4c0d90631) (w 0xd1c1c249cb8826 0x21841d549cd903a 0x218618e831902ea 0xe1a426c2db1099)) (q (w 0x139a036c06d0806 0xbc1c044e78aba 0xd1c1c049cf870e 0x274e06c843293a3) (w 0xe0a4eac1a9038d 0x3c414549d78092 0x106c18d49d98892 0x22e045813a93b7)))) (q (q (q (w 0xf941ba83cd09ad 0x252e11e894a93bb 0x257e16c895f05f5 0x1d3a4b1c96305f5) (w 0xd24223495192a2 0x27861e0834493bf 0x25124f1c17903c9 0x259c26b494587ca)) (q (w 0x196e32d824492cf 0x279616b81ad0509 0x14424f3c1af0511 0x259c1e3c3cb078e) (w 0x258e16e896292cf 0xc4418783750e95 0x27ae25f844693d3 0x26024f6c19303d5))) (q (q (w 0xf641b749818bce 0x2d409345178a2e 0x27be19a819e824f 0x28a4f8c157110d) (w 0x38408d49f3811e 0xde24fbc07b13eb 0x1341b749f98646 0x27f62b084ec93f7)) (q (w 0xc6a4ffc4a70879 0xf5c1b74a0180e2 0x12744434a038896 0x281e2538280940b) (w 0x1c1e383852b0e1d 0x67a504c4ad110d 0x46a505c03709f2 0x27ba506c1150092))))) (q (q (q (q (w 0x233428149ef866e 0x28462f1827a941f 0x284e2b5819909fd 0x13fa435c5d310d5) (w 0x104c2264a1589ca 0x13c41068954942f 0x286e209842c9433 0x10b250ec32309e1)) (q (w 0xc8c2144a1f866a 0x114c22c84249443 0x288e16d876e88b3 0x289621680350861) (w 0x9dc13d82631311 0x28a612c85aa944f 0x1352515c3150626 0x251c1374a2d82ae))) (q (q (w 0x1c0c410875a928f 0x149429b853100ba 0xc3c188837506ee 0x3a419b842e86ef) (w 0x8140f8867081d3 0xbf416b82db05a2 0xaac0ab82f704da 0x9641ca87630dc2)) (q (w 0x185451182f68ce3 0x13b2410c6030542 0x159c3ad85cd0a62 0x288e18a830f0ac2) (w 0x1f9a517c2a10f95 0x1d5a3f3c3130622 0xb6421b4a318c42 0x112c51ac0f11467)))) (q (q (q (w 0x28e63f38752946f 0x9da51dc53309e1 0x1b0251ec291032a 0x28c3198133054a) (w 0x24403f863b0142 0x135c1f180990d52 0x1c3b186e1071e 0x23c17b82070472)) (q (w 0xbec08e8145043a 0x135204cc15105b2 0xa942d585cf08fa 0x19d4319829b04ba) (w 0x1c0c12180910c76 0x514103821d0132 0xc4c1c782f705f6 0xc5400387630dc2))) (q (q (w 0xb6408e8395071a 0x18543b5409182a2 0xc4c14d89488133 0x18843b54133862a) (w 0xa6e2f4897e843b 0xe3e121814d103d 0xe561bc85370e05 0xc320e7c1cf0a35)) (q (w 0x9ba23ec01b0022 0x19d6063863b8556 0x206a4a4c5cf04b2 0x1fc1ca481b8bc2) (w 0x1aa40b0811100ba 0xc3c188837707de 0x17a42264377851e 0xc3c0c08a3a872b)))))))) (q (q (q (q (q (q (q (w 0x672354c5d1062a 0x20c08b4a3b842a 0x254623a8950947f 0x17a43fe4a418d82) (w 0xc54188892a8ffb 0x291619a84329487 0x291e2ed84950c05 0x25624e8c9cf13a1)) (q (w 0xbdc2798133040e 0xc5418786e105f6 0x239a524c5cd071a 0x81c49148e78bb6) (w 0xbec17b893b0266 0xc4c2f585aa8267 0xf5c2264a4b862a 0x59408a4a4d8896))) (q (q (w 0xc4c188843e949f 0x225e2eb889694a3 0x294e21883bf0865 0x1f4a4cfc99f0861) (w 0x14bc5214a5586ce 0x29660a884d494af 0x10ba52dc24305f5 0x15c2254a5d8912)) (q (w 0xda42244057888e 0x29860a882fa94bf 0x159c27f4a6385b2 0x299e02a844c94cb) (w 0x7a2534c33509f9 0x18ea535c06f0526 0x177c5224a6d84b2 0x104c2ed8936948b)))) (q (q (q (w 0x29be0d1828a926f 0x2252048c4ad0121 0x104c44ac5db01be 0x25bc048876e94e3) (w 0x94453540918132 0x29d61f184d094e7 0xb6c3b186e10265 0x16dc2e080568267)) (q (w 0x29b62e88a6c94ef 0x1d4a048c0911461 0x28c6078810114a2 0xe0a528ca570e05) (w 0x1daa52bc3f90662 0x65413e40918122 0x39419a842e94f3 0x1d7c528874a94f7))) (q (q (w 0x294629c85450a8e 0x152c3af8a430e05 0x106c05c4a7d8a7e 0x29fe07f80d104c6) (w 0x201e2278807002d 0x2a062a580830711 0x11f63b2801708f9 0x1d8252fc10114bd)) (q (w 0x295c403476180f6 0x201e038810106c6 0x140a52bc4171489 0x1740894a8389ca) (w 0xc3c1888378950b 0x2a2616d82f4950f 0xa1a545ca4b0c05 0x15a546c25905b6))))) (q (q (q (q (w 0x106c3fe4a8f8832 0x1d8c370865a9523 0x17a417689308cb7 0xcd41c046e18ebe) (w 0x24c61af83f50a8a 0x2944549c1790a01 0x10cc38d80bb0ffe 0x25ba54ac41311a2)) (q (w 0x8743ab8a2b0ce2 0x127451687328ce3 0xe84518844906ee 0x1b8c338871b14fe) (w 0xdde10e87570122 0x404224849d10c9 0x174438d8a7f0742 0x24437183770b2e))) (q (q (w 0x1d9a1bbc7d30ede 0x8e44b7871b02ae 0xf4c186859514fe 0x29441bb836907b2) (w 0x1d2c54a83410856 0x1d5c04885671262 0x1b042ed846b043a 0x120c23e8413092a)) (q (w 0x55c40f43698922 0x8e430a896f0ede 0xf4c3a58a230b2a 0x8743ab835f07b2) (w 0x19c52186e086ef 0xfbc2b2868f0c72 0x2a1c27889e9041a 0xc1b8853109da)))) (q (q (q (w 0xe3418a830f000e 0x1dbc2e6821d0eae 0x29fc18646718fa6 0x1c0c354871b139e) (w 0xfd41c380710106 0x2441bb86710e96 0x1b862928a7c86ef 0xd9c03381bf0a99)) (q (w 0x27a43388a8707de 0x1a3c31c86e10e96 0x13b4278820d0aca 0x1d6c2e683770a4a) (w 0x1c001841306d2 0x1d5c1c68315061e 0x1244241847d043a 0xbda001c4950d82))) (q (q (w 0xc51c400782ae 0x1c41ea83828007 0x2102033c1010892 0xc3b5436981c6) (w 0x11741b784468007 0xdde529849b0746 0xc3a785cf0845 0xe187831308d6)) (q (w 0xe360ae80dd0271 0xc54187852709d9 0x12fc422876e8a9b 0x68c14984690e66) (w 0x11f429081eb0832 0x26bc1fa858b0b22 0x1d2c2b6808306c2 0x5e429285310bd2)))))) (q (q (q (q (q (w 0x13b42f587030ebe 0x16ac354854d09e6 0x24418a830f0626 0x1f9c3a9876b0006) (w 0x11f62b082590b9a 0x2a2a279c15105ed 0x9643b580030bb6 0x8941348a488a9b)) (q (w 0x1834472885f084e 0x15343a784ad02a2 0x8743ab830f0626 0x11f404c876f05b6) (w 0x81432d447d8b9a 0x9b435481590a9b 0xaec10b82f705ea 0x225c51586c10bde))) (q (q (w 0x8743ab87650dc6 0x1dbc16d82590ed6 0x11f415085cd0132 0x176c20989468ac3) (w 0x11f415085610e9e 0x1f9c3a9876b0006 0x11f64b785cd04b2 0x1854099c1330edd)) (q (w 0xb2406e8139028e 0x1dac00180910252 0x158623e871b0b9a 0x8743ab841f12a1) (w 0x162e07288188adb 0xb242b0838d0e65 0x1c6c3b580030122 0x162c3a78a4108fa)))) (q (q (q (w 0x173423e871b0bba 0xc10e87570eb6 0xe363f387530ed6 0x18544b781470265) (w 0x1b0405d82c90272 0x162c3a7856d084e 0x244187831304ce 0x17643f387530006)) (q (w 0x1532048c76b071a 0x56417a82190382 0x9b441082db10be 0x180c2f782a112de) (w 0x2645158a4b0ede 0x1d5c048871b04b2 0x159c2ec8003043a 0x286a048c76b071a))) (q (q (w 0x162c38d4099866a 0xc2e785d10e9e 0xe342ec87e70ea6 0xe22001c0910ed6) (w 0x1064225409187f6 0x140c51d84fc8267 0xe2210ec5b30b8a 0x34c52b438d87fe)) (q (w 0x1536038811888fb 0x158624585db0859 0x15b607285e304f9 0x16460178035022d) (w 0x1372338c39d0989 0x52447746a9893a 0x654068827c8d83 0x20c08c46e18bc2))))) (q (q (q (q (w 0x1d5e3ef82888e67 0x1d6e06880e10d09 0x1124225836b13b5 0x98413c475f8bd2) (w 0x9241264279832a 0x1d9e2f28518849b 0x146c28e85e906d9 0xedc22983968fa7)) (q (w 0x20662f489908fcf 0x208617282eb1021 0x1afa420c0370339 0xaec4d348978592) (w 0x32431a48ef8402 0x177c04c49478182 0x179c20c89ea8133 0x25be0a784d692a3))) (q (q (w 0x1224401499187de 0x3f449e818a9007 0x195c32985070c86 0xa24022843e93b7) (w 0x105c44a49e981fa 0x178c07688f293d7 0x286e0a482f691e7 0x2352511c4ad0fa1)) (q (w 0x173c3f14a2b86c2 0x28b623a889a8fc7 0x11d4518c4ad1135 0x10140b180a29473) (w 0x2006400843c9477 0x162a520c2a10f99 0x9f2521c5dd0916 0xbb43ee4a498b92)))) (q (q (q (w 0x292e2098a448fbb 0xd0a4bfc4e512fd 0x14b42894a518782 0x29f602e81c894af) (w 0x9e2471c41711c5 0x2a1e14685e1056a 0x135a545c0830225 0x149c46f4a9587c6)) (q (w 0x2a4607f8a9091bf 0x239a54bc0370685 0x177c1e14a998826 0xf0e218813b085e) (w 0x211436e4a9b8542 0x5ac30a86230df6 0x1ffa0b5c6f702da 0xc540b7416d8176))) (q (q (w 0xc56072875a82df 0x22c22c5c5e30b15 0x149c4c146dd8a4e 0x1bee2ef8a1e8def) (w 0x9e22a8c5510fcd 0xa4437042798bc2 0x1d6e29389648dc3 0x238a3f3c5e31365)) (q (w 0x5344a548b18032 0x24362eb890c91c7 0x217247dc0e511f5 0x174c4cc485d8ba6) (w 0x14742dc85209297 0x148613186e08a3b 0x1f62370c4170fcd 0xec44a547d98ba2))))))) (q (q (q (q (q (q (w 0xe1401a89cc8fcf 0x14b429987ae9297 0x26660c087fe92cb 0x21444a389170845) (w 0xde41f583e500c2 0x245e0b580c906ea 0x26ce2368473072d 0x13840c085d509e1)) (q (w 0x26de00d89b6943f 0x9c2383c8c70e0d 0x6a41444a9d8312 0x2a861df8a96953f) (w 0x79c0f5822d049d 0x25aa127c19504f2 0x9e60b582450cb6 0x196e14b82990509))) (q (q (w 0x86c4b5c8750a25 0x13e41a2421f843e 0xc6a551ca53006e 0x1724016875d00de) (w 0xd3c2884aa582e2 0x263e3d9898e8a23 0x1a5a2ccc5990dc9 0x3ba372c10101fe)) (q (w 0x2722553c0130016 0x2aa621889c981da 0x3d4555c25f0511 0x18a431e80ca955b) (w 0x8140c64aaf82d6 0x3fc06881149563 0x2ad60b2811a9567 0x78443b81b506ed)))) (q (q (q (w 0x267c18283a911ba 0x178c08d8a25022e 0x16f403c800b001e 0x64c13b82bf0582) (w 0x23cc2e487eb01ca 0x55426c4377851e 0x8ce11981e082ab 0xe9c18b849b0869)) (q (w 0x9440f044358736 0x12b425387a08fd7 0x178c552843490ef 0x20ca479c17101ca) (w 0x3ec25a883385da 0x2ade0d981e0954b 0xa3c0f48a6b11e5 0x65415f82c106ee))) (q (q (w 0xc140ed811a91e7 0x23cc04186e094d7 0xa3c535819503d2 0x2adc10048f381ca) (w 0x10d41d4806f049a 0x5d42e48263133e 0xaf416082b5057e 0x3942f1827704fa)) (q (w 0x46a126c377051e 0x9340e982b58612 0x215a15ec28f01ca 0xaf413d8a2711a2) (w 0x178c0e9811700aa 0xaf6126828f01ca 0xc5c1a2806f106d 0x17241318a530866))))) (q (q (q (q (w 0xa3c07285e304f6 0x9340ca817106ee 0x77c15a42bf857a 0x93415e82bf11e6) (w 0x1a820efc28f01ca 0x161a126c14b029e 0xad62f285230ab6 0x13c4276820d0ac9)) (q (w 0x1a8a15ec5a50b36 0x1ad400b80110036 0x36440d86e0857f 0x15402c844886ef) (w 0x1240268448886b 0x17a41b088a88b0f 0x1f6e3ed86088b37 0xdd240dc66d06b5))) (q (q (w 0xec426a48f38a62 0x5ac4594a6b89ae 0x18a60b586289167 0x2142004c16b0011) (w 0x5ac31a485182d6 0x18be0b5862e8c6b 0x195a283c16b0a0d 0x5ac32c465782d6)) (q (w 0x194e0b586528cb3 0x18ca316c16b0c59 0x5ac0f8463382d6 0x264e0b5899283e3) (w 0x268a408c16b1021 0x5ac12349a382d6 0x248e0b58922848f 0x20824acc16b12b1)))) (q (q (q (w 0x5ac4a3482182d6 0x5ae0b589da928f 0x192e283864b0361 0xfe0a1803f0289) (w 0x13120a1c2e109e5 0x14ec4bf49db88ba 0x2ade283865692ff 0x2ae633d82411021)) (q (w 0x1ada55dc07f03c1 0xe5a55ec78107de 0x83c2ca4abf928e 0x141c3224215842a) (w 0x5c34e46458316 0x2b063d4801b0022 0x268a561c635072d 0x2b1617b82fd05a2))) (q (q (w 0x78a563c18104e1 0x21c2564c1e9005a 0xdbc224487182e6 0x943224acb8ebe) (w 0x27da322c26d04de 0x61c1364acd851e 0xdac28f4acf8ba2 0x2aba568c5e9036e)) (q (w 0x175c33a4ad38152 0x2b561908ac28ceb 0x2b5e19b80e3085d 0xcdc217802b0705) (w 0x2b6e128871295b3 0x2a5c27f4add8a66 0x15742ac839f09fa 0x2b7e0d1851a952f)))))) (q (q (q (q (q (w 0x29a2570c53715b5 0x15742ac85df0a76 0x271e1f789c694d3 0x732571c5390a35) (w 0x17244644ae58302 0x394506827b144e 0x7740e74ae78bc6 0x14620e7c55d0ab6)) (q (w 0x282c0eec51b00b2 0x98c2198989039e 0x9dc13d85bd0b92 0x178c2ae855b03f2) (w 0x15742ad81dc839f 0x282e06e86d283bb 0x2ba6339866906b5 0xa12462c8c513e9))) (q (q (w 0x6a40e549f58352 0x2bb612c89f495d7 0x13f256dc52d15b5 0x15742ac83350bbe) (w 0x2bc623a84d895df 0x164c27f817913a9 0x1c4c2ae85590472 0x12b42684adb95b6)) (q (w 0x2b6c2ec87c295e7 0x34c3324adb8f66 0x6a4176828a95eb 0x1745754af781e2) (w 0xc2c08c4af98e26 0x14a457b823915f2 0x1c4c30e87c715b6 0x1cb40d4881295ef)))) (q (q (q (w 0x14a411c8af7051e 0x2b6e128871315b6 0x206a57bc54915dd 0x271c3bf481b8c6a) (w 0x1f0c52386d2938f 0x2be614d877e948f 0x1dfc4c7806515c9 0xe7c292853f0a72)) (q (w 0x13fa4c7c3a9074a 0x60428d87b30b5a 0x72c0e681a302f2 0x156411c8ae100ca) (w 0x9443898255057e 0xea42ae8adb0f76 0x2b962ad839f074a 0x2bee27f884109f9))) (q (q (w 0x2bf62ae855903f2 0x179457fcaa50f8d 0x1dfc14d879d0a36 0x1eec2ad855d15ca) (w 0x7740dc4ae595b6 0x1ecc27f85ad1603 0x68c0e381790302 0x15640fd823915ca)) (q (w 0x2b6c3dd82510e26 0x2c0428d4ae58aba 0x2b743d98afd0b5a 0x99c0fd825115ca) (w 0x156c2ae8adb0f76 0x9544c782be95bb 0xea41d2839f0472 0x1c4c56e8adb0f76))))) (q (q (q (q (w 0x24460788910857f 0xafa21ec0f50879 0x187c26142bf84a2 0x2a943e385e50c26) (w 0xea41d2855b0abe 0xc0e181879d0872 0x2312261cadb0f76 0x5945598319060e)) (q (w 0x1cb414784c30dea 0x14e454b4307857e 0xdd419187b30bc2 0x107c18387a9138e) (w 0x2b8415f872d0692 0x1eec26183610efe 0x22b40e7430795b6 0xa3c183878f062a))) (q (q (w 0x1eec0fd82bf0e5a 0xdac18141cf95b6 0x73e56d87bb039e 0x45a181c0550371) (w 0x75c0dc80550096 0x7ec2ad85230a32 0x73c56d87bb0aba 0xafc39680e5051e)) (q (w 0x16f4456827a860f 0xa3c2f180e5060e 0xc1e0fd82bf0e5a 0x109423586030f85) (w 0x102c456827b0176 0x16f42f4879d0b9e 0x15640fd855f0b5a 0x126430144c3851e)))) (q (q (q (w 0x157c3e186250bba 0xea62ac83a9073e 0xea224cc3230f65 0xafc39680dd060e) (w 0xafc39681fb115a 0x44418282768753 0x1c4c0e381790752 0x6e402a804b0a4a)) (q (w 0x148c28c81a303ae 0xafc396828f0986 0x8e42ae81fb0ab6 0x1e3c0e78adb0f76) (w 0x15445c41cf860e 0xafe0a4881e83af 0xc1e07f80d3022d 0x11021d4c6210f85))) (q (q (w 0x3ec42644c381f6 0xd405883188deb 0x1ea411c884e9173 0x23160e787450752) (w 0x44c06d80cf0631 0x201427f498f82b6 0x15640ff81fb0f66 0x220414248058aba)) (q (w 0x15862098560938f 0x122c2ed84131449 0x2b6e0718af4952f 0x291a567c2a9159d) (w 0x15642af82a10556 0x40407f8664948f 0x2b863b2895495bb 0x20163d985e11009))))))))) (q (q (q (q (q (q (q (q (w 0x1dfa572c2570ed1 0x149c29587b315de 0xa8c154865895df 0x1e40c981e695eb) (w 0x2c0e04083869603 0x2c160d4895d1089 0x287a1d4c3a90f51 0x8e45314a1f8646)) (q (w 0x23143e3861b0f52 0x282a0e7c1cf0e8a 0x33c33247a982ae 0x6a44ae8284918b) (w 0x282e24e89c692bb 0x44a583c1a9138d 0xbf24fdc44d13f6 0x1645334b09829a))) (q (q (w 0x1f0c2ee860294cf 0x2c3616d860c9617 0x452587c58b0f1d 0x56c41a4b1181be) (w 0x2c4e0358118906b 0x1092460c31f1181 0x20143894b158812 0x2c5e12e8284900b)) (q (w 0x268a58cc62d0d11 0xd5c46f4b1b8a0e 0xb544ce4b1d8356 0x29a653487b2963f) (w 0x2c8632981a70c5d 0x1412591c47309b1 0x2c962ae85590bb2 0x1922593c0450c69)))) (q (q (q (w 0xf341ba4b298c66 0x2cb62f487ba9657 0x6c2595c3c91655 0xb5432b4b299652) (w 0x29a43bf4b2f85be 0x1bd625a86f494d3 0x126629c849906f1 0x2c9415588390f65)) (q (w 0x36c01980350da6 0xbc2174b318176 0x2cd61768aec9667 0xbda44ec5e91139) (w 0x14c44024b37827a 0x1ad2402c5250a6e 0xf8c20184d702b2 0xf2c4084b398752))) (q (q (w 0x2cf6443878e9677 0x1b4a59fc6230f85 0x176457e4b3d967a 0x14640ee836c95fb) (w 0x3ec3ef876883bb 0x3ec50347df894e 0x15042f281dc940f 0x7762ae83a50ab6)) (q (w 0x1d125a0c7df0751 0x2bfe57f8b410c3a 0x45a5a0c4f30751 0xb645a04b4381c6) (w 0x7041364b418e8a 0x2d1612c82f510b6 0x184c3dd84450a45 0xa243e381a90bce))))) (q (q (q (q (w 0x157c07883031222 0x1c4c2ae81fb0ab6 0x244659f8b408607 0x148c28d83490931) (w 0x68c0d487bb0bd2 0x2bfc3ce855d0ab6 0x2d0607884368933 0x39406e87a91679)) (q (w 0x17a448c47a98752 0x156c0d181a90f76 0x8ec49149198aba 0x153c17d8887040e) (w 0x1ad259ec7130752 0xea40a38159107e 0x2cf42358b0e968f 0x246432d8b4709aa))) (q (q (w 0x1ea416c87130752 0x71453049198e5a 0xb6438983a90932 0x196c0a88b3c838b) (w 0xb6448883a9038a 0x162c2358a58838b 0x24643bf81c50f1e 0xea44888aff0f3a)) (q (w 0x81c32941c58e5a 0x54400f862f05f6 0x97412f81a5034e 0x3fc143828b0cca) (w 0xb640e280f10202 0x2bfc3ce87650a9e 0x71638983a91222 0xc8c485846b1615)))) (q (q (q (w 0x1dfc1a288d10f1e 0x1e742ac839f0abe 0x28fa24cc7b315fe 0x9dc0c9849915ba) (w 0x2bfc3ce87a9147a 0x71414889110542 0x102449f41c58e5a 0x12662ac855f0b66)) (q (w 0x1eec3d4c2d915d9 0x166443349198ffa 0x2c943d981810646 0x126448c877f0686) (w 0x7e405d8b310f9e 0x1c4c3c785d1073e 0x1d6c4b38ae08933 0x1ecc3dd818109c2))) (q (q (w 0x180c2d985d90ffa 0x1354535846b08da 0x1e742ac855f168e 0x1f0c15482a115fe) (w 0xea44888a470f1e 0x8ec4ac475b838a 0xd2429181a3038e 0x1664211891708e6)) (q (w 0x219c27a87bb0b4a 0x156c0c08323143e 0x17443b2855d0a9e 0x20ac45947cf8752) (w 0x14e43e387bb0c1a 0x134417983eb0c2a 0x1764301846b09aa 0x1d942ac855f15fa)))))) (q (q (q (q (q (w 0x1f3a179c3a90542 0xbcc3d98a1f165a 0xaa41338aff0f3a 0x291c3c787c30546) (w 0xbce38981c51222 0x2bfc3ce84990eb5 0xaac36987c30542 0x1c4c0e28911148e)) (q (w 0xc0a179c2f30efe 0x7ec17982ef04b2 0x71457f879d03fe 0x152c0f242f38e8a) (w 0x216c3ff81a302f2 0x1bc3a281cf05b2 0x18bc34585648607 0x169420784ed0933))) (q (q (w 0x288454e842708e6 0x5e459287b30646 0x1dfc1a182590ffe 0x33c33280390606) (w 0x1d941cf80bb01b6 0x1b4c3e182a90ba2 0xea4523878f0556 0xfa440843038e8a)) (q (w 0x56c23686b511c6 0x44c26a84d714d6 0x1d942a78083168e 0x86440843e98752) (w 0x29ac17d846d07ca 0x1d942a784d509ae 0xb6442d81510752 0xaa418183e90efe)))) (q (q (q (w 0x1e3c15586d30546 0x7141d48911148e 0x71451a82f30e8a 0x212a0e2cb3f0e8a) (w 0x57458842f38a8a 0xfa619187f68607 0x296a345c0db1189 0x16a443146b582b2)) (q (w 0x157c4a6475b8cea 0x127457f879d0ab6 0x12b43e382ef038a 0xea40e281ff03f6) (w 0xbbe2ec84fe83ff 0x714256861d0f8d 0x2ce20e2c1ff0752 0x165414d879d094e))) (q (q (w 0x14b429b87bb0efe 0x15742ac855b0e26 0xea40e28525039e 0xea43ef879c83ff) (w 0x13641f185948abf 0x15642ad815708ea 0xea40e28525039e 0x37451f877e8f87)) (q (w 0x1f3e0e288050522 0x1a2c3ff806f13c5 0x71429281cf0176 0x1fde064862e8d17) (w 0xa8c3ff865301e6 0xbdc0bc89e5040e 0x2d1c0f287bb05f6 0x153c2ad80830536))))) (q (q (q (q (w 0x14940e787650aba 0x10dc0208259038a 0xb6442d81a30d16 0x1b4c2af87cf0e5a) (w 0x1f4a2a7c1ff0f86 0x1dfc29587bb15a2 0x1cb442d81a30a9e 0x1b4c2af82d90f9e)) (q (w 0xe942ad81ff0f86 0x7fe0e285250aba 0x1d122a7c1790ffd 0x1eea0ffc1ff167e) (w 0x156c296853715f2 0x1a2e0e285250aba 0x102c0ff80f113fd 0xa444f646d38752))) (q (q (w 0x1e40e28525039e 0x7fc08080ff0cca 0x1b4c3ce868b0e26 0x1cb451a81fe8ecb) (w 0x14c43bf47658eca 0x6f40cb829b0f66 0x1d141498ac903d6 0x1c4c33280790eca)) (q (w 0x1e74345810101fe 0x7ec2ad81ff0da6 0x71429281cf0aba 0x14cc29b8a6883f7) (w 0x7ec3c78aef0f76 0x45a0ffc1c50a4a 0x68456d800d0206 0x20c57b882f03d6)))) (q (q (q (w 0x2bbc3dd81cf03f2 0x77c14981c50a4a 0xea4263855f0e8a 0x7ec3c781ff0e26) (w 0x4440788756801b 0x12940f480bb0346 0x5e40b0807f0ffe 0x77427f84070f8e)) (q (w 0x14c43d985df0b2a 0x77c396800d0efe 0x1e742af87450526 0x15641d2839f0ab6) (w 0xea426381cf0aba 0x2bbc3dd81ff0e26 0x71429281fb0f1e 0x7440e98306801b))) (q (q (w 0x177c27e84ff1312 0x1f4c3bf85310f66 0x1c4c0068ad10536 0x1e3c57787bb03fe) (w 0x15740e2852503f6 0x362ad83a50ab2 0xd6c01e80450395 0x108c2a884ec838b)) (q (w 0xca44bd84228397 0x237c1e7857a839f 0x74e22b85aa83a3 0x77632a868108f5) (w 0x13620fcc39108f5 0xb0444b41fb8fce 0xd6e02281c883ff 0x7221cfc6210f59))))))) (q (q (q (q (q (q (w 0xe960d48aeb1562 0x19821d4c39f0f91 0x81c0f8c2b103e2 0x14fc1ff8380880f) (w 0x11ee29f838088af 0x14722a8c0710d25 0xd2c56145599372 0x11e4561434b864a)) (q (w 0x26322adc0c508e2 0x940e6455d8042 0x17bc173455f8042 0xf3c2f6839685cf) (w 0xe022bdc60d0c16 0x5a232ac3ff0a8a 0x5a60c0825902f6 0x19862f782970c15))) (q (q (w 0x14e42be84e50ecd 0x159c2a285008ccb 0x7e61c581f88d03 0x24a2345c2a505ed) (w 0x5fc3ff46d3847e 0x18643d547138192 0x1854397472d8f5a 0xd441a547458e62)) (q (w 0xf41ad43518642 0x1cf207cc0f9087e 0x1eb21adc6210c46 0x185c39e47658c4a) (w 0x1d943a447678c32 0x3d405647658ece 0x13942be8ae2815b 0x188439245e58bca)))) (q (q (q (w 0x97c1a58ae88ecf 0x222c3b4843f0352 0xd2e20580fb0966 0x246a3bfc53909f9) (w 0x18541d4478f81ea 0x1ef23cec4b50753 0x222c0d181a90bca 0x1ecc30f87468f67)) (q (w 0x1e743da87ab117a 0x15bc0ce479d8872 0x4c409682f68f67 0x1e763ce89028f77) (w 0x17643bfc4e50efd 0x1f0e39387290fda 0x1b0a100c00d0401 0x3415d46c3801a))) (q (q (w 0xb1600682c48577 0x423e3c00d10a5 0x3400b4011801a 0x6e006801a802f) (w 0x201a3e7c00d1341 0x344774805801a 0x93e006824e900f 0x21c2417c00d136d)) (q (w 0x129c3ce400d801a 0x18543e2479d9206 0x219e008869e90a7 0x2ba2438c2d70cad) (w 0xb8c4084897895e 0x23162d38768917b 0x10fc0d483cd112d 0x102c00280f5155a))))) (q (q (q (q (w 0x12bc33948978006 0x237e19480030966 0x71410d84af1179 0x10fc145817d079a) (w 0x3f40d380f9163a 0x225c46f86690c5e 0x108c19480030656 0x1e7420585cf10d6)) (q (w 0x1cb439e40f99206 0x189430f87c8838b 0x1d221e6ca07038a 0xf34396c7470c2e) (w 0x240c25a8a07038a 0xf3600d8692838b 0x102c0ee88c5039d 0x7143ce80030b9e))) (q (q (w 0x1e764818453140e 0x4400d80170d35 0x156c1a58426912f 0x1e743c781a708f2) (w 0x102c25982d91116 0x114c0e280030b9e 0x1f0207cc90301f2 0x240c25a80f910a6)) (q (w 0x71612c89e881f3 0x152c1c6434b928e 0x1784507438d8106 0x6c00b88668ab7) (w 0x25e425387648f3b 0xd2e205834a8ecb 0x1e040ca85490ab5 0x2c9c21f455b8f6a)))) (q (q (q (w 0xb6407d888b0f1e 0x12be25984af072e 0x108c01380030eca 0x214e3f185cf0816) (w 0xca418f80bb0ab5 0x173c20584230642 0x1f8c07c88530e2a 0x1f8e29e8a828ab7)) (q (w 0x3e42ad82910e29 0x4400b83cc8ab7 0x143628681b0879b 0x214e15182a90cad) (w 0x1d942ad87050e5d 0x219e0af889e8ab7 0x12ba45ec08311d9 0xcac00187650816))) (q (q (w 0x173c20584230652 0x1c5c30b870a918b 0x17fc28248df81f2 0x17740ca8a3d119a) (w 0x185c3d145ff8522 0x2b9413e48ef8bfe 0xa4447787b7032a 0xc7c05d85dd11be)) (q (w 0x129c46284250846 0x156c3b285cf0816 0x1c9c19484ae8ab7 0x9c00187050816) (w 0x1d942ad84250846 0x1c7a462c40b0b9e 0x10fc19083490caa 0xc7c00180fb095e)))))) (q (q (q (q (q (w 0x1d942128423004e 0x1c94462840b0b9e 0x1d94382855b094e 0x195603f811a8ab7) (w 0x129c3b2c6150f55 0x17840ca87e2918b 0x3e430b87148fc7 0x23be30a86d491bf)) (q (w 0x24460b286170e8d 0x6b440882ad0f99 0x314213835115d2 0x12bc21f804504ba) (w 0xb6444587690f1e 0x23bc23c891106a3 0x114c2e7840b02be 0xc07d84b30ab6))) (q (q (w 0x244630a8746895f 0x17fc3bc49178c3e 0x227c1be83430f02 0x2ec01081cf003e) (w 0x10fc02285a7155e 0x222c3b4878f084e 0xec41da891705b2 0x102c20f81dd075a)) (q (w 0xa4407d80030b9e 0x11e41a88916808b 0x3ec46f84af008a 0x102c00184b3118a) (w 0x129c2ad84530b9e 0x1142538724808b 0xd4430b872e86a3 0xb4c4084045808a)))) (q (q (q (w 0x1da430c873c85a7 0x11425382590f56 0x12be320818a86a3 0x17c4324850d0b55) (w 0x324060834b0012 0xba417183b5084e 0x1f840ee8289087e 0x114c07c84b301f6)) (q (w 0x7141a884c70ab6 0x173c00182590816 0x13ac0c54009808a 0x18a42f886410b56) (w 0x4ac15780ad0c6a 0x9bc2138029054e 0xc00480c70ffe 0x102c02281c504b2))) (q (q (w 0x156c22980f90b9e 0x1f24253839e8013 0x121c49c40098012 0x260048902808b) (w 0x1a82056c07f0225 0x1b5a095c15f02c6 0x1bc0f041c588ea 0xc9456a434b8366)) (q (w 0x10fe10282fc86a3 0x22259c1951505 0x18843a34009954a 0x1832286c62709d7) (w 0x188438a455b9166 0xec61d883748be3 0x1ee419187e30f61 0x1c442aa85530a22))))) (q (q (q (q (w 0x144618f80f90012 0x29e22ffc0dd10cd 0x266c21387b10176 0x129c1c687a68c83) (w 0x190418f85110efa 0x3e438887c10bba 0x155c2d582570e56 0x102c2e780090aaa)) (q (w 0x19042f087b0871b 0xa441c646419336 0x2407c87110e56 0x1ec42ee84b2871b) (w 0x206c2a1832b0f82 0xc7c28887b90efa 0xa0c21d86410a26 0x3d407e85ab04ae))) (q (q (w 0x155c2e7840b0502 0x1d8c2aa85530726 0x1c44395838d0522 0x28a207cc0f90012) (w 0x15542e7840b0aae 0xe0a004c00901f2 0xed40ee40f98666 0xa0e0c8887e8503)) (q (w 0x21ca199c5810a35 0x151c27f438d82b2 0xb2446143938ace 0x1e403786928817) (w 0x12ce52884fe8877 0x144606e82c504ed 0x144e30485710a35 0x140c27f803514a1)))) (q (q (q (w 0x16e42de827d0c83 0x1204247801a8c93 0x1af416187188d43 0x1d8e11285788587) (w 0x14023c7c1970685 0x147240dc5690662 0xa4486451d8ae2 0x16b42dc850290cf)) (q (w 0xde401d851490ff 0x6f611681bc8077 0x78a28ac1eb03ce 0x2b0a445c17102e6) (w 0x2ada1aac35706aa 0xd2428e4357835e 0xa0e2df82828a3b 0x230e21382810849))) (q (q (w 0x7c2438c2d110e1 0x22cc45148c58416 0x11624b80449147 0x5a21c9c1710725) (w 0xfbc46b416982fe 0xd461878350892f 0x140a46bc45d0f39 0x1ece2ec84fd0f66)) (q (w 0x237e19c819b0a05 0x1bbc486c5d914c9 0x5c40bb86d90a66 0x281c3d649178a4a) (w 0x1c9c29986fe9233 0x24a62b8892e9237 0x240e21c88771205 0x1a2277c52909dd)))))))) (q (q (q (q (q (q (q (w 0x83c27f406982b2 0x121c301420f95f6 0x68c28e44878bea 0x24fe29c8a148a3b) (w 0x214a4a6c15705f9 0x96c40849798a0e 0x2636192850692f7 0x21f24cdc15b0221)) (q (w 0xc4492487d81b6 0x24962f4897e8063 0x2c0240dc5451035 0xa442ff497f8522) (w 0xe4e0bb83928bff 0x214246fc5e111bd 0x8244ac43138626 0x25660018aae90a3))) (q (q (w 0x2baa4d0c5d51539 0x17a44e149b78a5a 0x270e0018ad29373 0x2aa2127c827049d) (w 0x175c31849e38bc6 0xcb6187832c8c63 0x1922140c30f0501 0xc441aa430f8b5a)) (q (w 0x87e0d6821e86ab 0x15ea0e7c5d3039d 0xb2406a43118622 0x172421840d58bba) (w 0x3ac2ee849504f6 0x17641c9457b8592 0xc464b983108727 0x1fe2324c323115d)))) (q (q (q (w 0xfcc00847f98a8a 0x1d408948af87f2 0x1c34293870e93d3 0x1474306470d92ca) (w 0x1c3e2528859138e 0xd0e1bf83b90685 0x139449f821115f5 0x1edc29387be8423)) (q (w 0x1c9c293872886ff 0x202e40587a48773 0x188448286151231 0x2466064897890b3) (w 0x259637785270de1 0x27b629885270ef5 0x27b43bc852b0f5d 0x269611d89a493db))) (q (q (w 0x212e272853b1095 0x27fe2728197111d 0x283e15282ad0cad 0x285615382af0cad) (w 0x9aa28ec51d1001 0x2b1a21fc2a9087e 0x1f4438745d58baa 0xd241bc470f894a)) (q (w 0x16fc2f585129003 0x90c0e645138b6e 0x5c00d8316943f 0x28861a0833b0756) (w 0x5aa38ec31f0e39 0xc12c818102f6 0x120c248879c82d7 0x18a431e80cc9453))))) (q (q (q (q (w 0x9413640cd8006 0x104421e4629819a 0xbac0d2885a8823 0x28d623b8810887b) (w 0x24f2523c0bd0a0d 0x30c28340fd81fa 0x1dc43d6493d817a 0x24f450a4a518c42)) (q (w 0x28562ec893e927b 0x2682484c2591211 0xd561aa80c38186 0x84252cc259153d) (w 0x20ca108c5670a72 0xc9c278483381f6 0xfd41c343278306 0x120c2488ac094c3))) (q (q (w 0x29a61d5831a94cb 0x101e06684070abd 0x13622afca0f1589 0xbea53cc3eb08ee) (w 0x157c541c2d70476 0x287a54ec66f0abf 0xb543454a1f80ca 0x1a2e252883285ab)) (q (w 0x1b5a419c46b1135 0x52c35f489b8296 0x7fe0ff82c29553 0x1c02161c9bf0db5) (w 0x1a2c4bb47018c46 0x26fe03581108d17 0x1f12345c7df0d15 0x8a42bc497392e6)))) (q (q (q (w 0x37c21745798c0e 0x127c23784d4955b 0x4bc09687d8893f 0x4be31487d8825b) (w 0xe22314c0d30d2d 0x2abe19a80830a92 0x5c40b98abb0d45 0x94400c800f002a)) (q (w 0x2ade30a87309563 0x1cda55dc5bf0a45 0x1b32561c73f0a62 0x14ac39b46cd8a62) (w 0x14ac3c14ac58e82 0x14ac38f4ac78f7e 0x1a2c1ad4ac98e52 0x876071821c95a7))) (q (q (w 0x1a2e34586f50751 0x2b4a50dc2ab1435 0xfec008468b8d16 0x14c43734ad387ea) (w 0x2a406646ef8dde 0x2b560a48926819b 0x256e3d8818112b5 0x111a076c0ed11b1)) (q (w 0x154c52b4adb8826 0x15fc47445558aaa 0x23a62d984468aff 0xa7252bc1a51641) (w 0x874216411f823e 0x1d643c0421d885e 0xa763d587910f6a 0x146c28c80590371)))))) (q (q (q (q (q (w 0x1d66345873a8373 0x2b760ba81770b95 0x111a570c7cb0e91 0xc8c4b64ae386be) (w 0x13fc1098afa95d3 0x2b8e25d8ae295d7 0x115a093c1270271 0x4444b83170f9e)) (q (w 0x148a44bc0170036 0x17a42238aef8b8a 0xf4c00b836e95ef 0x23a62d688e895f3) (w 0x1c8257ec2ed086d 0x131257fc5cf0ba2 0x118e224844d08c6 0x1c7a04ac3dd0129))) (q (q (w 0x1792580c6a50102 0x10b22f2c66500b2 0x19ea332ca210912 0x1724223423d847a) (w 0x182434b4b0b8b7a 0x1a1a587c5710afa 0xb642794b118f9a 0x1a1c590c2a1163b)) (q (w 0x50e1558142964b 0xd840b981770a3d 0x1e72593c6eb0bd2 0x1c8a596c4c1097e) (w 0x12041d54b318d16 0x2cf6128888a9673 0x5f42778209038d 0x5dc0b988ce82fb)))) (q (q (q (w 0x13be2b38a148413 0x2a452b859f064d 0x1ffc5678b0f133a 0x96416d885f151a) (w 0x3c00c85d10302 0x15c437986e3002a 0x5cc0bb85e90a36 0x28740e189f8864f)) (q (w 0x167c20988450dd2 0x144c5878add0b46 0x54007801905b6 0x17a428f83490a36) (w 0x17742e6817702e6 0x138c48b83270db6 0x1a64277867d0dfa 0x3c00c81710d16))) (q (q (w 0x29c435d41c3802a 0x1a8c17d868502a6 0x17403f823913f2 0x1a2c34c88271116) (w 0xc9e00c8015001e 0x1aee20985db15b9 0x23cc59584c903b9 0x19d4191886b039e)) (q (w 0xa4434f86bb0dd2 0x168c2cf85a1064e 0x18342898b0f08b6 0x19f40e186ef05b6) (w 0x1b8c0b886fd09de 0x147c1a4867f0de6 0x1a642f4851b0ae2 0x6400786f90d16))))) (q (q (q (q (w 0x15f40b98177002a 0x1a2c34c85e90a36 0x3c0bb81730df2 0x2ce20e1c019002a) (w 0x70c37841cf891e 0x6400a800f0d0e 0xc9e1da83b08387 0x1bac1d8c68b0df1)) (q (w 0x2ec536869e88b7 0x742488a530b16 0x1be453885db10c2 0x6400786850826) (w 0x17cc35d4513802a 0x144c343451f8df2 0x144e00a8019001e 0x5400782d90d0d))) (q (q (w 0x81c4c946bb8032 0x132417b82fb134a 0x138c15e886b099e 0x1f9c33785410d1a) (w 0x19f4191837507ca 0x3c00c882b0a72 0x149437986e3002a 0x1ba431086ec8dd3)) (q (w 0x144c1a486870df2 0x1bc42f4820906ce 0x3c33f81c308b6 0x82635d8019002a) (w 0x1a5c289c6150df1 0x6400a800f0412 0x1aee24e8b0c8413 0x3c4374c2db0fb5)))) (q (q (q (w 0x145c37e86bb0892 0x1a1c10485710386 0x15f400a800f0032 0x70e22d86f10412) (w 0x1a2c104c53f164d 0x70e0e186f10df2 0xf1e1e3834d06e9 0x7222dc2391085)) (q (w 0x1a1437c8a71120e 0x1a6400a8019001e 0x5400780190d0e 0x122c24682cc8a2f) (w 0x162c13f8b250dda 0x145c36d83150bc6 0x5c40ba81f50d0a 0x3c00c869903fa))) (q (q (w 0x14b458241f5802a 0x54588801c83fb 0xb36150800f0032 0x1be218ac2d90509) (w 0x5d413f82cd0592 0x1bb20bac6db02e2 0x1be42e786170c56 0x17cc56e840903ea)) (q (w 0x7437c86990bce 0x145e00a800f0032 0xb6c0fe8995138d 0x145c34b41fd8352) (w 0xb34161810903fa 0x3c34386990386 0x37405d8019002a 0x3c58841098db6))))))) (q (q (q (q (q (q (w 0xb0c1508019002a 0x7408486d90522 0x6400a86db01ba 0x177437c401d801e) (w 0x7636d801d0213 0xec400e810902e9 0x13041d5401d8db6 0x1ea42714109897e)) (q (w 0x5400786870386 0x206c37341758032 0x14240b8852b12ca 0xc4441588a283fb) (w 0x1bf437682db0942 0x1bcc37186150c42 0x1be44298659075a 0x1bcc3ec82a30552))) (q (q (w 0x7f612c81fd13ca 0x214c28381af1131 0xa22166c6f30dc6 0x18bc0c581af0dee) (w 0x1bcc37186530c86 0x53432f82448623 0x216c17b81af0c5e 0x1b8c102831105a2)) (q (w 0xb3442a8175037e 0x27940fe80c10192 0x173c34381c304b2 0x3c1d8801d03ea) (w 0xb344218019002a 0x27940fe80c10192 0x9640fa86870386 0x6400a800f0762)))) (q (q (q (w 0x4cc1d54175803a 0xa520fec1090bce 0x2b2166c1151516 0x2bb414386d901e2) (w 0x53435187d90176 0x70c16c82f7028e 0x5400782590d0e 0x1aaa056c01d0032)) (q (w 0xe4c33e89650fce 0x20ac57688110db2 0xaa428486e305b6 0x188437689e50546) (w 0x9640e181f50df2 0x1a1c1d880ad0de6 0x7400a800f0032 0xe4e06087f68623))) (q (q (w 0x6bc3f28409084a 0x173c21b885b01e2 0xc4434b810905b2 0x194c37183c51366) (w 0x188437689e50cb2 0x9640e181f50df2 0x2b415186f30552 0x741d8869902ea)) (q (w 0x5400780190d0e 0xc442b9892e815b 0x10dc07881fd0dfa 0x1be431086ed05b2) (w 0x1a640ba81c3003a 0x3c00c86870762 0x109200ec0ad002a 0x5c417940ad881e))))) (q (q (q (q (w 0x179c28f410982ee 0x1bb44c88ab082eb 0x7414986f90c4a 0x1ccc18581e082ef) (w 0x1b6407882930106 0x5cc0b88aed050e 0x1a5a0e1c259003a 0x1b9c0e182ed02ea)) (q (w 0x5400c800f0d0a 0x12b431386ec82eb 0xbb457686d902ee 0x740ba85130dfa) (w 0x5de30e869682eb 0x740ba86eb154a 0x5d600a8019001e 0x4fe268813f09b1))) (q (q (w 0x70c0bbc2ed02ed 0x5400c800f003a 0x3c0bb801c8387 0x12620bbc0150032) (w 0xdf41d981870312 0x13841918ae9143a 0x151c0f0867d00ba 0x3dc1498b3d04a2)) (q (w 0x2bb414386d901e6 0x1b8c0b9817102ee 0x14ac0ba8259003a 0x3c2e881c30cfe) (w 0xb0a0b8c0150032 0x1be436d82c10bba 0x740b886db051e 0x5ce25584d082e3)))) (q (q (q (w 0x15a0bac48d085d 0x12e402b41778976 0x62643882fa830f 0xc720e1c0e30865) (w 0x112c02b80ff06d2 0x7d62e285b10b72 0x9b413780c90315 0x1a620fec2a304b6)) (q (w 0x284212dc0d101c2 0x1e434c42c181ca 0x90c58442c380de 0xc2e42c87c885e7) (w 0x17742e185fd04f5 0x174c1f484228623 0xec61b3857e86d3 0x1fba1f4caa30865))) (q (q (w 0x126605d81790ffe 0x1f22271c7931496 0x104c24c851391ce 0x23543df45178f26) (w 0xde40d181a90692 0x17438b85370392 0x147e08a81130526 0x5843c188730d71)) (q (w 0xc7c0bc851f028e 0xdc372843108d6 0x1e0c2ef84130866 0xbec10f88108a3f) (w 0xb6415282ad0946 0x2b843df8ac70dae 0x127435c875f02b6 0x13541e483ef07d6)))))) (q (q (q (q (q (w 0x1bf4089814709b2 0x10c4235876f0f8a 0x104c21980370dca 0x147c3a487830bbe) (w 0x1eb43c984e30932 0x1174417451f8a2e 0xd242ca844907b6 0xdf41bc823907c6)) (q (w 0x10c40bc8717039a 0x13ec18f83e914a6 0x104c21980370dca 0x138c24c87830bbe) (w 0x73628f805d0f26 0x73403f898b0d71 0x177c2098433063e 0x1e4c27184990f06))) (q (q (w 0x147c02e85170f5a 0x11741eb8a20839b 0x17a41f4c75f089a 0xdc37281cd158e) (w 0x104c37e84330862 0x126427187930bbe 0x17a420983e8839b 0xf641ed844887d3)) (q (w 0x124c242801087b3 0x17a41b388a68927 0x145e41187be89c7 0x28fa289c4130a25) (w 0xdfc411451f8522 0x104c0bc87fd0f7e 0x16c618f87b70b9a 0xe641ce84c50895)))) (q (q (q (w 0x16c44d883450b5a 0x1b9401b84130a26 0x173428b439d806e 0x11341b58628898b) (w 0xe7401b84130bd2 0xe741bf84c4873b 0x73418f87b702f2 0x73601b86e50f26)) (q (w 0x11321cec5e313a5 0x126421944c58dca 0x73420987c90bb6 0x105c1ce41cd8f26) (w 0x13541e483f0873b 0x84c01843f189b2 0x84e3ef87a08063 0x1e8424cc68b0f91))) (q (q (w 0x1b5a0e6c1cd0a27 0x1e3c3bf45178f9a 0x4ca2d8c5d909de 0x9440f145fd8972) (w 0xd8422b428d851a 0x70e19b81c288af 0x1f22314c4850861 0x18ae15586d7112a)) (q (w 0x10c20bac0df02e9 0x105e2f1841701b2 0x6a429788b50885 0xd3c07d84b50e2a) (w 0x10c401788f88887 0x12340ba8a0d0236 0x53452d44b582be 0x197e07f844c8a5f))))) (q (q (q (q (w 0x19f63e7835f0021 0x11741ea83bb0f39 0x1a1619d8a5c8cff 0x44a351c47f0f39) (w 0x8d404b46ab81b6 0x40407f869e846b 0x1b6615e86488d77 0x295a371cb310e5d)) (q (w 0x1640ea46e784ba 0x1cba0eac5190a36 0x15a446b46ef90b2 0x21fc2808057149a) (w 0x34c35d819d0d3e 0x177c219821d01c6 0xcbc3ce46f38826 0x104c27184570b36))) (q (q (w 0x24c440186a28def 0x1bdc1dc85df0132 0x19943ce46a38826 0x2bc21846658bbe) (w 0x1a7c332847f0bfa 0x177c37f8ad113fe 0x14dc2f484e509c6 0x1a8c38f8ac911fe)) (q (w 0x172a332c5250826 0x2bc059844b08ca 0xfa405b85ca8167 0x2cc218843308be) (w 0x13942f485df0826 0x2de2f483b08167 0x28841d8c5690efd 0x1a7c05980b70f3a)))) (q (q (q (w 0x139437f8ad113fe 0x1b6c38f8ac90a6e 0xe021f4c5df0a4a 0x117e4d583610cfe) (w 0x1e7424281550d79 0xf8c20183fb0d4a 0x2abc04c893108d6 0x117c394852d0dfe)) (q (w 0x14941f483350132 0xfee04189ae87d3 0xf8c201896f0d49 0x246c4d5849d07f6) (w 0xfa61f488ff0772 0xfa61f486650e49 0x1a7c1b586bb0899 0x288421943fb8bd2))) (q (q (w 0x177c20980d30166 0x2b444ff869f0167 0x14e405b84e50db6 0x2cc4e283a688bf) (w 0x1b6c1a08a210d76 0x1bca059c5e90826 0x14e42ef877f0ad6 0x14e405b845f0166)) (q (w 0x117e27487ec8167 0x1c622e5cb2d0fc9 0x1a9404e8161160a 0x6a40bc81c900ca) (w 0x14c57584ff041e 0x11240fa85870692 0x177c1f486db1596 0x117c37f80b30e52)))))))))) (q (q (q (q (w 0xd0435d85cb0e62 0xcd438f84130676 0xa84472871880a7 0x52c39786030c46) (w 0x1c9420f8431101a 0x14c25c846508ba 0x1aec2e5873108be 0xcec1a085df0826)) (q (w 0x2a3c1b740539442 0x2be4224409d92a2 0x13fc57d821507aa 0x117c52683d90b72) (w 0x104c02983a30d76 0xcec1a080b30bbe 0x7641834053866a 0x177c27f859503b6))) (q (q (w 0x297c1e9869f0fda 0x7d402984e907b2 0x14e1a086bb0892 0x1c943018157130d) (w 0x188451485f50d7a 0xb6c39785df14e2 0x104c19d85cb0e62 0x7661a086bb1442)) (q (w 0x1c640edc6230e5d 0x76627487ed03b2 0x1c6411c815705f5 0x29c431185950d7a) (w 0x1c94176872f0fda 0xf6402984bb07aa 0x1aec2e5873103b2 0xcec1a084e90826)))) (q (q (w 0x7661ef823480a7 0x1bfa0fac5df0689 0x23fc29b85670b62 0x1c8a10ac71f1592) (w 0x17a456d42358dde 0xf6616d860886df 0x10b418f8a1909d9 0x135453583cb08d6)) (w 0xfa435e814b09ae 0x1c6c2ed8a710826 0x1cbc59888fd0e4e 0x7bf))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,436884902144081949),(4,6980034645),(6,1040433780048076967),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,1573027),(24,108312969576589),(29,31435871780652443064893447),(31,423372451980984327),(33,468430992672219143),(34,9335047910077265846336),(41,70126147114825282202533940),(43,1108007568553951367),(51,7933032307332180639879),(52,653661659850430338636724617220),(54,1044945627757289607),(69,66498484090639526938181777),(72,1044947826982289544),(74,122607224619151),(76,1031445275377049801),(78,631423777459952433327421112520),(86,522468140014272531),(89,8523427204580276338740),(91,1044962122512654543),(97,454892702778236933),(102,3099179117818564100100),(106,1139511872942481555),(107,959379434061930643),(115,6936804533563372576901),(116,990909029500035205),(118,8449568153646822473861),(124,7674768883100991684741),(126,47832111587335),(132,125908377215139),(143,4501284810151336230941),(147,544759510679549847462586015892),(149,123705862881296),(150,51130847731741),(151,287227478770268138104332369926),(153,1108007568822427798),(159,53332488618047),(161,572010483352510493),(170,436899746758762513),(180,2576128482901506729126833940480006),(181,2150150837085292667578302660231172),(182,9999654948),(183,224307217989731),(184,1335399),(185,53332488618063),(186,123709353918621),(187,9076811512392852299911),(190,35062686155517867629813798),(195,9076811514592211124359),(196,14905446628855168466976),(197,10773348923201055662084),(198,10773348927599370608644),(206,810742502202318980),(207,1026915284316102788),(208,1026919682631049348),(216,10847144907794660253702),(220,74357719601440902301991080),(221,126455515512999),(222,126455716831366),(225,1098995421161267333),(226,9371648620262064889941),(229,555360098730531145942281680220536676319298),(230,139649050722388),(231,1013431426018992285),(232,110621361574201334557949990),(233,4280086028997496553522),(234,74357719601440902302081201),(235,101166278246535),(236,16040190086),(237,12953485364),(238,262472305979671133941301526556),(239,1008923427472842921),(248,32038895677780574146494492),(250,9039863975001919627396),(252,1567305453124837404),(253,31435797989182994966487072),(254,5922750836581683701641048892997672),(255,1139514613868953628),(256,102266259734690),(260,127007083225174),(263,604186074354943536044875063464),(264,76473561142190686250369192),(265,1144031961552789569),(266,76472380428956835376865332),(270,604184865318402917431044898984),(271,57181517258799),(273,3355828239),(275,990909029768831124),(280,9408879931166014644392),(281,72240106916522971331068040),(282,117659824463924),(286,17614096561584327188257083269163917359),(291,32038895664264827462058000),(294,85771571437601),(295,574473396168393918636818047112),(301,963869836059918422),(309,32988905898004),(313,101709120962600),(315,846777897163456660),(316,1176501089039917271056484411686916),(320,32040076413534073967386652),(321,9335183032362221281449),(326,8560158544446459527332),(333,8781695141208057897161),(334,9297771557680960929864),(346,631419243840446821342454792354),(349,1139514621251829917),(350,13429698115552707969092),(351,69823350833181),(352,959370087072440498),(353,963863238788849750),(354,851279847053607069),(357,69825498578976),(358,7416455907726480031892),(361,2150158270771006118245676999884844),(362,571992890763640861),(371,8523595835),(375,9335115478367811158180),(377,35738154770449),(385,959372835851313302),(387,968391030222250120),(389,139646433157205),(390,80273342496835),(391,611612505554079163135789801636),(392,1139548706783535252),(393,32039670540121858879045636),(394,4362485798),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(403,468425493705203782),(406,262473514794756239832910438404),(409,9076843046387410395302),(417,954878033323925636),(418,1026932878649892996),(419,1026937276964839556),(421,6789194548878142374023),(424,262470492295739760873408970758),(426,144296839433669864773165352837227412168722),(427,2150190453584585906418744278794244),(428,12027664488512367419398),(429,16979329088),(430,12027736550504854511622),(436,31435797966661147733557284),(438,963883583378350214),(439,1040453574143418566),(443,7859213796492960931987),(447,1144040764491153513),(454,436899746289295377),(455,69823350775825),(457,14647097636781151133702),(458,1040449725517054102),(459,15053020595190753755202),(461,923326993851793540),(462,117111143178387),(463,139654956302432),(464,932334193106534532),(466,722988418814451728636589441028),(467,986377388634980484),(468,16979574880),(469,119860593524899),(472,1099005318041018564),(476,1035953270701236276),(481,544758000333995134207485255828),(483,3837386691974577856580),(486,138553096519884),(492,69827176546369),(495,4624916806495073929905852807594036),(504,101553347930352102320373776),(509,69823399128551417539756084),(515,1182081066944954317904660119170084953718407174),(517,1139511872942538909),(520,6308945939),(523,120960574726291),(532,50583239688212),(535,120960574849172),(538,122060220457095),(539,4161183766),(541,138549807693961),(542,69822545518633),(543,292763115857379348),(545,9297915687712913547337),(548,122060220711062),(551,1013428127551529110),(555,1040455223410761924),(556,522469789684899860),(557,11878801468),(561,76775866352537745550262422),(573,1040445876622377156),(574,125908377215123),(579,9335151509363181977757),(585,995412629462950021),(587,3837359656632179826705),(588,17046683735),(591,436899197472735261),(592,122408425186410819356295234),(599,14315123785353289572356),(601,4949482416688578056022604863799428),(602,73752776990693435527897236),(609,6308945990),(610,76775866312002599587446910),(625,1040455223410835663),(627,15436906723),(629,15101067328),(631,139103724937380),(633,53330676531260),(640,1062977070777794724),(643,1823994134176776196),(646,1843264),(648,6789217066326187851933),(649,17047404670),(650,70126183868677649702387846),(651,1144000075715321916),(654,574473998380395573308752715798),(655,905323042246410388),(656,125906229469331),(663,35738288988177),(678,905324690909872263),(679,11073396756),(680,1135017616814973060),(682,58830784634918),(684,70126220825214540153864254),(685,2576121063724932449364843182899244),(686,468396903785209861),(687,14905446628854698606621),(688,1139534415213011140),(689,200118431940684),(690,200118431744044),(694,959367887847833764),(700,110621398517228527652814911),(701,1139527816062607517),(703,9076843046387611984070),(707,122060220211335),(709,120960709206197),(712,108314244595845),(716,54429382639636),(717,1040455223679312073),(718,139104663273524),(741,77076954046252389009375284),(746,454892702778335252),(754,140203236565127),(760,15100870696),(765,74357940935341590908985522),(766,1108009218089869462),(767,1013420429225042077),(788,9002997513400737833108),(789,76774648804329548205760565),(790,1751958533056086060),(791,1787965337157812228),(792,414377898519330836),(793,1769972931565568044),(794,1842008532686258180),(795,7748447747163028619411),(796,3350793),(797,4279937388216808874004),(799,3350811),(800,604184865318429938479321612437),(801,3252517),(802,19275834343267866352692088810019897350),(803,3350821),(804,454910297112125460),(805,252559716987521837668862312452),(806,3350823),(807,14352044320389790793794),(808,14499618272979467206722),(809,1783483730447679532),(810,828755250907349137),(811,1819512527466643500),(812,1842030525603495980),(813,4094124070),(815,1108003719927611539),(816,69825297096763),(817,3350845),(819,1135032463845400645),(820,3252551),(821,3318087),(823,14942340130748496445506),(824,1144037465621381325),(825,14610298737421724516418),(826,382841706011574301),(827,3318097),(828,80273342496875),(829,262470492148165809933201719312),(830,8043748802220925706402),(832,1139536613296603300),(834,1031448024021835924),(835,864771401797632064),(837,2072663),(841,138548264091780),(843,1143994578694602878),(844,963850593599782998),(845,1035908187637710950),(846,1008886589873487968),(848,1013431426018943123),(852,1013430876397371487),(853,720662262109503621),(858,436884902143926289),(861,968372886065676340),(864,69823350874141),(865,4422080338314117699579800034803847),(870,1026906483994468380),(873,292758717542432797),(876,901251784397691971129102073876),(878,60480052568102),(880,1026937826452086931),(881,14362771508),(882,1144032512986611838),(883,262463237486290336104581316612),(884,69826370871318),(890,8523538497),(893,1031445275242807497),(896,139099495727144),(898,5839003701),(899,126457260343401),(902,126459139391593),(903,8560329651540653170750),(905,46732801286149),(910,7268485594932174037033),(918,123707944058944),(922,127008694149255),(930,12080627764),(934,1134992872366907445),(936,125357748199465),(938,1031441426616492168),(939,51682885287958),(940,139102583783488),(941,436895897461628957),(942,604183654732200676539210301577),(943,8523395679379461947524),(944,125909182521477),(945,1648378493358686247),(946,17114595424),(947,139100301295668),(948,5839003698),(950,623990997887383082222459519124),(952,8523538485),(959,1099008066954502340),(964,1026937276695650388),(985,626467786025566774630070681732),(989,418870503634346005),(993,9334935305786890158132),(995,1139514621721690274),(997,4362567712),(998,4362567709),(1000,69825297276990),(1001,589329584920792348176835461254),(1002,468430990793293846),(1003,463922444504735766),(1004,4026966036),(1006,8523595798),(1007,6510272577),(1008,5838979125),(1009,1040457421158785193),(1010,1148539965200285846),(1011,468429892288651341),(1012,9002970490153102114949),(1013,7121271967703197057160),(1014,130304208306228),(1015,1143996227424780340),(1016,120960574963893),(1017,274854729019115366590001463342),(1018,64987179143083960426365063),(1020,9335151505515361149124),(1021,73753182891143743537709225),(1022,1040449725517078678),(1023,3557064724),(1024,896273505350877192),(1025,9003024534998502449353),(1026,1031448024156020871),(1027,626471413061253001856599474333),(1028,69827176415297),(1029,1035953273654026336),(1030,81919253839900),(1031,9335178535359059820653),(1032,262470492037476332793191841836),(1033,3837377660034230853670),(1034,9002970478057333629075),(1035,7933005284632488460420),(1036,1040449725718405270),(1038,1044947826982305928),(1039,69823350833184),(1040,314468809833471633322033012780),(1041,4280113056093489889316),(1042,88521222914112),(1044,1013396237888684168),(1045,69825498669118),(1046,522464290582978580),(1048,9224371956933029240979),(1049,121502545199133),(1050,828761847775764616),(1051,7416460413525734768776),(1052,454896551270359060),(1053,74357940935342691024781490),(1054,959379434061930644),(1055,905311496099233937),(1056,887308094182588581),(1058,69823350849574),(1059,101164196749333),(1060,828750302903599237),(1061,1040457422299799716),(1062,69825297129494),(1063,69825498456112),(1064,490934144717955118),(1065,14905446628856040955950),(1066,63775701377060),(1067,963869838073323654),(1068,16979255381),(1069,4161183782),(1070,3984965149814021595204),(1071,69823350874150),(1073,436895898602479645),(1074,8523825246),(1075,3136216737647807332357),(1076,8412616123095850721344),(1077,454914145604223049),(1078,8412616116498780954676),(1079,81919790981188),(1080,1819512527936544812),(1082,6644285478),(1083,139652338819167),(1084,382843355278901268),(1085,9002839869819446468756),(1086,8117414157133615865989),(1088,69825297104947),(1089,4280081520999218651204),(1090,76168082542343524180443156),(1091,436900846605959197),(1092,122602056810528),(1094,3557081110),(1095,8560320698775009263749),(1096,1148536116573552735),(1097,936835043887792261),(1098,139102516822173),(1099,557138912068617926376649146470),(1100,4362510374),(1101,1144000075715584033),(1102,1040453574143418518),(1103,905324691513933972),(1104,1098996520874180756),(1106,1013420430366113928),(1108,1108009218089869510),(1109,3837377677628094578708),(1110,106115557138606),(1111,1013429776953188485),(1112,7859218300092588294291),(1113,314470321470415540720478142508),(1115,9076870068535266418854),(1116,7342691439533838475398),(1117,9002839869819446362245),(1118,123708548628649),(1119,101165808402565),(1120,117107921231941),(1121,19275956112010958744220313305215107092),(1122,32038895677780574146437148),(1123,126457259827241),(1124,117112082825397),(1125,1022420481855627428),(1126,1022418282630906004),(1128,118211795779765),(1129,1013430327111630998),(1130,1040457422433992870),(1132,8449437547608159715461),(1133,1148541614467727510),(1134,14362534021),(1135,8560320698774204096645),(1136,9335151509363249086587),(1137,4362461201),(1138,69823350931488),(1139,1139534415078768788),(1140,134705074331846),(1141,9002970490149545255045),(1142,1013420430365892744),(1143,17114038300),(1144,9371972920119111884869),(1145,454907547729051716),(1146,1144039663100477545),(1147,16913301621),(1149,8117526758669507674244),(1150,15302295669),(1152,138553767559273),(1153,139644487000149),(1154,8523538517),(1155,4362510365),(1156,55529364168745),(1157,465521072037195040879723323460),(1158,1139538264443338916),(1159,121504558489632),(1160,17114333248),(1161,56631627472937),(1162,53332421550112),(1164,17613995112394178188941906138840055814),(1165,1026919682362122292),(1166,522470889196527684),(1167,572010485097168925),(1168,572010485097603104),(1169,32038784983802034472189980),(1170,1071983720276877513),(1171,4362469408),(1172,16040058977),(1173,468430992672604201),(1174,468430992873930793),(1175,8523726945),(1176,1031442526463713481),(1177,1139527817807437981),(1178,1148536116574019785),(1179,1139528917520589001),(1180,981897982156210240),(1181,8523227183),(1182,262463237855265752723526688774),(1183,1099008066954502308),(1184,8523620411),(1185,486445941139210276),(1186,53331616145440),(1187,15089819494550180372486),(1188,46733606690845),(1189,70126110207819738898407560),(1190,436884902009765917),(1191,1040453574143393993),(1192,140202431144134),(1193,69825296998447),(1194,4021795574921199894572),(1195,4021795574921199894577),(1196,1918587496001439842308),(1197,8412237773999182356521),(1198,468430990793490473),(1199,35737282281494),(1200,27491079413798),(1201,3837386693622905561120),(1203,3837386691975785865248),(1204,106115557138460),(1205,495453140528119846),(1206,4280131071041889673284),(1207,53332622835729),(1208,4021809092317285990449),(1209,17046528094),(1210,69825297129531),(1211,1032256),(1212,2150098845719558045365482201071620),(1213,2150158270771006118239079124811820),(1214,16443154516),(1215,1044934630695026821),(1216,1148544913740849353),(1217,468430992873545735),(1218,9003002018100078477460),(1220,108312969494662),(1222,122406875511274444941312006),(1223,60150036978055297937506438),(1224,53332622778385),(1225,21103644601263457654040081686669410348),(1227,119687567288493310613225538),(1228,55528894308372),(1229,6789108966739917545608),(1231,623995532539951397781544075412),(1232,454892702778163205),(1233,14905446628855839596585),(1234,571992889958408224),(1235,9335151509363249086651),(1236,9408947493957323702462),(1237,1040453574143418569),(1238,8560329699926614810760),(1239,1040449725382860936),(1240,73752887671172173986431108),(1241,123314344747336099095494722),(1242,139654888955999),(1243,56628070391816),(1244,70126220933327874010955926),(1245,121502545199136),(1246,77078245480477032680317118),(1247,6789122477538799657095),(1248,9261364504478491115668),(1249,1918587497101152796676),(1251,69825297104934),(1252,7859209291242790887558),(1253,968391031363379333),(1254,70126110207819738898301060),(1255,1044949476249747589),(1256,70126110207823587592184006),(1258,468430989316923428),(1259,7674750867053080666247),(1260,999917328064299046),(1261,1144037465621504206),(1262,3837359659931050475552),(1263,1108007568553951303),(1264,1067478469435760772),(1265,66498779337645340180627590),(1266,56629211316271),(1267,56628204453895),(1268,720658413684662405),(1269,139102516387987),(1270,126459139653737),(1271,7859218307238809895077),(1272,436900846606229533),(1273,7674638256168252801039),(1274,56629009989673),(1275,905324692319240325),(1276,3837377677628094857224),(1277,4990042279903893563866238705385620),(1278,8744279165676485886020),(1280,7785431311700773118084),(1281,609136020496080754009288392838),(1282,1004356048922083357),(1283,6510272597),(1284,572010484694515741),(1285,122604069830694),(1286,101165808386183),(1287,14905446628856040898589),(1289,9003056068993060610221),(1291,1108003720128938134),(1293,35738289086493),(1294,35062686146509021792247844),(1295,3837251565841264443409),(1296,1031444175731146949),(1297,69825498603582),(1298,1098999269653364869),(1299,73751743860435318383739014),(1300,9335047913926496256052),(1301,1040457422434017446),(1302,53332622876701),(1303,12684107808),(1304,69825498677277),(1305,4362510358),(1306,17614238568165740544017971682778382365),(1307,9076798001593969025077),(1308,69825498619933),(1309,1013406682913554568),(1310,1031427680908943508),(1311,905324691513852052),(1312,12684107805),(1313,1139534415213011125),(1314,1031441426750709908),(1315,122406174444905658178387972),(1316,9002961468658854166676),(1317,1031442526463664276),(1318,1108003719927685270),(1319,1013416031379701908),(1320,1144053400016183349),(1321,1098995421161300116),(1322,1148544913002610895),(1323,262463237744544753136515039236),(1324,56628405936150),(1325,292768063391268881),(1327,122060220784775),(1328,1044948926493933704),(1329,6510092336),(1330,9335061429123894853728),(1331,1108003719927357575),(1332,65894242622850078675615876),(1333,53332622811168),(1335,11207688214),(1336,139102651064477),(1337,1044941227764793479),(1338,114905475432540),(1339,138003609215111),(1340,436891499951816733),(1341,1031445275242733749),(1342,617050326306177060),(1343,118209647952019),(1344,114362699776169),(1345,35737282355232),(1346,87970997764105),(1347,1031430430090764457),(1348,69823350931504),(1350,69823350874134),(1352,127008023060627),(1353,1062977070777794597),(1354,114905475432480),(1355,1139534415213011077),(1356,1139534415213011092),(1357,544758000333995118814121066557),(1358,2150158270771006118245675523375133),(1359,56628204609558),(1360,995412079304810661),(1362,1040471),(1363,954862087519248519),(1364,864776896872185889),(1365,2550317075),(1366,120960574849181),(1369,968375087102427283),(1370,1013416031379685512),(1371,139100301541428),(1372,144294679032498808326202026140991415001134),(1373,9261373541367915528358),(1374,1135017066924613713),(1375,2150158272886700134584118252052486),(1376,1008926177124515936),(1377,1026930679089012800),(1378,1035937878343753792),(1379,1144040762612105321),(1382,905329640121565317),(1383,454899300049502253),(1384,8560329705974398263431),(1385,119860794826885),(1386,4362469405),(1387,120960574890117),(1388,8117526773515532419205),(1391,9076870068535266394151),(1393,9076811512392852299977),(1394,12013199425),(1395,959370087072440480),(1398,56629010014249),(1399,9076870067984168173734),(1400,436895898468089885),(1401,69825498677328),(1402,15089914069593136472110),(1403,8781690632659889864870),(1406,8523259926),(1407,14228553845),(1408,810723254305456144),(1409,1044949476249747601),(1410,4685941425713019625513),(1411,572013783833624617),(1413,122060220711091),(1414,69826371108929),(1417,828750302433910919),(1418,950323299224297492),(1419,4161232934),(1420,1643872141999194156),(1421,2150098845719447346883892655210500),(1422,6510092348),(1423,69826370871355),(1424,12684369985),(1425,436895898468458528),(1428,262474118076930293647676858374),(1431,14905541226988472623148),(1432,139102583685172),(1433,990909025943101573),(1434,69825901010985),(1435,427877702889340951),(1437,2251609936497483573855380341899308),(1440,10133946421),(1441,959367885767114885),(1442,4279937393165282484265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25542b285771631 0xfa627684f1041a 0x134439085610e49 0x2cc41da83af0652) (w 0x271a194c31f0e5e 0x2a0437f8b070ec6 0xf8c1e586510d22 0x263a1dac72b0e36)) (q (w 0x100c1c186bb06c6 0x7fc3528b0110fa 0x51c0a8814f0d7a 0x134426b846b08ea) (w 0x17b430686db076a 0x1cbc59882ed0c16 0xed643683230ece 0x18342b083df0e49))) (q (q (w 0xbb430585ed0b3e 0x1bfa22fc72f1662 0xed43904465960e 0x13a4397831f08be) (w 0xb9c395871b07d2 0x182c2f6859f0c1a 0x13443b343b585da 0xca427683b3076e)) (q (w 0x182c2cf872f076a 0x10c4f3432985da 0x185416587308767 0x1a940a782ca876b) (w 0xe1c39283e30806 0x246c29288bd0106 0x18543988b3106c2 0x162430142cb8772)))) (q (q (q (w 0x1a940ac83b4876f 0x188c38c83e30806 0x2c321dac6210e4a 0x188439283b9895a) (w 0x185439886230e32 0x159c1da85950ae2 0x1ca21dac5250596 0x1bfc107852d09ca)) (q (w 0x56417d420f8a4a 0x56416d8ab682b3 0xfa640f8ab682b3 0x94c35281590ecd) (w 0x1c641da8239041e 0xb2c2ec85670c46 0x2644988a2882b3 0x54439240999662))) (q (q (w 0xf2c1dc420f8c42 0x29ac26b89531572 0xdc4395871b12ea 0x1854398892107d2) (w 0x1c843108725041e 0x185439884ad0132 0x1c6204cc6210e4a 0x1cc204cc0990c46)) (q (w 0xd84224420f9462 0xed603d8a008597 0x19c21f4c4ad0e61 0x564194445f8732) (w 0x26604c872711fa 0x56623987e715e5 0x2adc2568099156d 0x9421340998ece))))) (q (q (q (q (w 0x156a0c6c18d064a 0xc84441432992ea 0x2de29c80b68ab7 0x17bc38c82df0cb1) (w 0xf3c30686070c46 0x12a41f2868f06ea 0x1cac38d89550aca 0x8340ac80990e3e)) (q (w 0x14c448e8a1d09da 0x182a0acc0990e3e 0xdd426482df8af2 0x1a44065800506ba) (w 0x19cc328863d0cd2 0xf3c1ba40058c9e 0x12a41f2860709db 0x841ae83788ac3))) (q (q (w 0x19cc00286690002 0x21ac32484750ac2 0x167c2d284e10ab6 0x1c6c436891d02b2) (w 0x14c459884390e56 0x26438f88fd0e4e 0x25540a5891e8003 0x25b41e384f1041a)) (q (w 0xfec1d6872909c2 0x34c406831f068a 0x28a4218842d144a 0x4390859d0826) (w 0x26438f85310e36 0x1d9c47e8b310e4e 0xf942684005956e 0x26439741598952)))) (q (q (q (w 0x139429e8ad0868b 0xe561b58394878f 0x2cca1fdc0e311d5 0x172c10744f181c6) (w 0x1cbc53884910d7a 0x292107c46b0826 0xfa212ac16104aa 0x11ac0a584d50c2a)) (q (w 0x2a5c35e8a250e4a 0x104c3978a710bb6 0x1439743e98d76 0x104c1f485e7149a) (w 0x20cc406400589d2 0x177c5108433085a 0x293420f80050e4e 0x127446d87250bce))) (q (q (w 0xfa420987e5097e 0x1ca42a38464800b 0xf7c21680b300a6 0x18341f48413041e) (w 0x176c30585ed0b3e 0x1439882ed0e5e 0x20a2029c72f0ece 0x1d9c39740b381be)) (q (w 0x1cc402984ad041f 0x22e42344005800a 0x254c17d4053885a 0x81c17d43df965e) (w 0x28c0ad808c87d3 0x150c4e6408d8142 0xbe2050c08306c2 0xbe619482ad0482)))))) (q (q (q (q (q (w 0x1e44194c6210f0d 0x127444087688867 0xb843c083ff09ba 0x123430d87c90d16) (w 0x1a2c3d586d502be 0x26f2219c0090866 0x20ea1b6c36d07ae 0x10742fd43d7883a)) (q (w 0x11962f08a12883b 0x17840cd833f0a09 0x14162488602867f 0x21722b0c14d0d61) (w 0x14fc1c245658646 0x2422bbc319062e 0x2a842774579865e 0x20422c4c5670efe))) (q (q (w 0xb1216ac2d514f2 0x28f43b6851b036a 0x17840ca8641061e 0xb162a0829109ca) (w 0xbbe2b3854505dd 0x20522cec48b14c9 0x56c43e45a58bc6 0x15fe29c857e8b63)) (q (w 0x197a0c3c419030d 0x176c28245cb8836 0x8462ec82108a0b 0x225a2fdc53113f1) (w 0x14a40be43ab8756 0xda6191836882fb 0x8f210ec5df0439 0x29344fd41ef83de)))) (q (q (q (w 0x7f62eb81fc847b 0x25a0f7c1ef1571 0x25e052809f045e 0x27e3c0852b0f79) (w 0x8be3de85270f69 0x654543800d0519 0xec2006c4e508ca 0x8b40dc428d8662)) (q (w 0xc2a0dcc5950a36 0x1f22185c9050c36 0x14cc38a43b18c36 0x14ac36745298f6a) (w 0x1c143a346518d8a 0x1f8c0ca84b28cb3 0x1c52259c4e50bc2 0x7aa32fc7810a6e))) (q (q (w 0xb1427f802f0b1a 0x17843f181950966 0x36148800d09ca 0x2dc2cd83310755) (w 0x1d1a162c50908ae 0xfac59144338866 0x71e4b081c68967 0x140e29d83390a05)) (q (w 0x14ee07f81010d39 0xa5e14c8297050d 0xa662f384bd00ad 0x66c0ca83430371) (w 0x24fc27285e90a32 0x6e62f085390efe 0x1e620a9c15314b5 0x3fc05c43438d16))))) (q (q (q (q (w 0x19f41b183190246 0x1e44185879e8247 0x16360b186548a33 0x1aaa32ac66706f9) (w 0x292c3c8466580f6 0x1f52338c5cf11ee 0x215233fc52d0352 0x2acc28c468f8ba2)) (q (w 0x20c085843b06ee 0x25fc2c981e08a33 0x1d1c16c8a6f0326 0x90c15f83b08d3f) (w 0x1adc078869f0e2a 0x1b540b2874702c6 0x1a7e070811b02be 0x1f2215ac36d0569))) (q (q (w 0x344349436d954a 0xebc19646a381c2 0xc2c50387aa865b 0x2ec06e88848d4b) (w 0x154603d85508d57 0x1da415082570581 0x1aee35287910f9a 0x1bbe36a87470522)) (q (w 0xa440ef85191569 0x1bce35287910dde 0x1bcc3778a4f03bd 0x77e35287910522) (w 0x3ec3eb85810f79 0x1c40238781046e 0x212023c4a70096 0xbfc023869308fa)))) (q (q (q (w 0x9ec07688ad060a 0x1a944be87910eba 0x58408b8a4f0f56 0x2af42694047822a) (w 0x1a4c235807101db 0x172413183fb0fe2 0x51c0b084a7008e 0x25f43c88115022e)) (q (w 0x77c52787ab0d4a 0x3ee30e836c808f 0x8de1fd85c91175 0x55635b8abd02a9) (w 0x1a943c88a4115cd 0x24f43ff42ff8daa 0x1a4a1b6c5d110aa 0x2c0a1fdc07500d6))) (q (q (w 0xcc52246ef86c2 0xd941e68693082a 0x15441c4838507ea 0xa3419a884b08fa) (w 0x1ef435287910bbe 0x14a432f87150a5a 0x24a449240338a4a 0x13944c087c9051b)) (q (w 0xcc3cf82c50f56 0x1c5429687bd0a52 0x3fc34940338cbe 0x1aec3cf43658202) (w 0xc413f452986ca 0x13c3498857073a 0x8e42028a3b014a 0x54c17d82a10d6e))))))) (q (q (q (q (q (q (w 0x43c3ef87ab0f9a 0x25f438a8529021a 0x1e7c35281df0f22 0x4a416c814906ca) (w 0x1f242c185948063 0x13ec55283cd09f2 0xe74342847f04fe 0xfec37088fb04c6)) (q (w 0x1014089808100d6 0xa8435b823902c6 0x5243e6815305f6 0x1c543c886f905b2) (w 0xa3c3a386a512fa 0x105423f87f0821f 0x1e7c55283b082a7 0x1ada1cec4890b16))) (q (q (w 0xbfc3c08163143e 0x5e44f787150066 0x15b443d81df0e8e 0x178c37c84b501f6) (w 0x1fc42e480e5085e 0x43a0efc58b0f3e 0x162c3cf80e50062 0x77c148828f0e8e)) (q (w 0x1f2422187bc8063 0xf6c2c981d50866 0x24c26e8a3b0c36 0x14bc35b83fb07ee) (w 0x23ec01886d502be 0x54c1ce83cd0df2 0x1fc42e285bb082e 0xcc38a858b0f3e)))) (q (q (q (w 0xa3c3a382d90522 0xec2018c7ab03be 0x9fc0a382a111ca 0x13c446e80370226) (w 0x77c14787470062 0x1fc42c5842f0b92 0xc63d585e301ca 0x1d1c30d86f50f91)) (q (w 0x2762049c7ab051e 0x1f24087cb050692 0x12ec3de861b0352 0x24c3cf841309c6) (w 0x1d1c38a803305b2 0xe741e6828f0522 0x1eaa049c7ab02a6 0xbfc3a341538c36))) (q (q (w 0x8dc1b2879f01f6 0x178c07281150236 0x24c3d58031091a 0x1d1c1c786b683ab) (w 0x1f240ea816502c6 0x54e3d5871502a6 0x136c08a85190235 0x1eac018809302a6)) (q (w 0xddc21d403181ca 0x394148889f0236 0x2c7407d87468127 0x8dc15083650f3e) (w 0x39408a811b15ce 0xa5a0a9c0310bc6 0x20443f281d581e2 0xfac24e84a3136a))))) (q (q (q (q (w 0xc7c26c84d513ba 0x162c468841308d6 0xbec3cf823f0476 0xb640a88b1d0fbe) (w 0x1c54019876b0f82 0xc414787470126 0x1ada0efc78102a6 0x272c1b286b5107e)) (q (w 0x77c16c87df0f3e 0x1c540a9828f0e8e 0x24e01880e50126 0x3cc07b81830a0d) (w 0x1b5414588230abe 0x6a435a86b702b6 0x1ed43de871505b2 0x292c40c851f063e))) (q (q (w 0x1dac3e088d10ce2 0x54e0a3803101ca 0x45c51f88b10aa1 0xcc0a941df81ca) (w 0x1d1c01887df0f3e 0x24c0ef8291051e 0x12743f289b482a7 0x162c209846b09aa)) (q (w 0xa3c3a387df0f3e 0x77e04981470062 0x16941fd86b50d6d 0x1c540188b1d0542) (w 0x3940ef811705b2 0x21422e8586846f 0x2344209802f133e 0x574023879f0b16)))) (q (q (q (w 0xc426385e302c2 0x11e07281170126 0x77c02382370e8d 0x10ec08b404782a6) (w 0x77e072829106ee 0x11a11bcabd09ad 0x289a023c15303be 0xbdc46881010542)) (q (w 0x178c07287df0f3e 0x51c3a382d90062 0x4360498047021a 0x11ac19b8abd09b1) (w 0x1e7c2c588d106ca 0xc4086816101f6 0xc60498047028e 0x108c3de85a913e9))) (q (q (w 0x12ac33d83af0462 0x245426c84d5093a 0x1e7c3b587c102a2 0x1c5435a87810d4a) (w 0x20d436a40478b9e 0x11c35b84750102 0x1e0438a82d90a5e 0x147a049c0310f22)) (q (w 0x1e7c06e80e706ca 0x39e01887910d4a 0x152c35b824f0f69 0x12ac0f783ed0fce) (w 0x11d415289f109b2 0xbec15080e70daa 0x54416c8b1d122a 0xc43c8876b0f82)))))) (q (q (q (q (q (w 0x24e04987810106 0x64c0ca80a1045d 0xb6417d823903d6 0x1494019808302a2) (w 0x1a943cf87810126 0x27a049c0310f22 0x1be42928901001a 0x208c0d8400d8062)) (q (w 0xa5c32d817901ee 0x374159827703da 0x26cc36a864d0cc6 0x199c48589dd08ea) (w 0x99c3b587c10f6a 0x6fc01887910b9e 0x2861508371001a 0xe421484ab06a1))) (q (q (w 0x1a4c207847513e2 0x37407086ab0daa 0x2842908a3d0176 0xbec17b82070542) (w 0x1f040a882d9122a 0x28601887910b9e 0xda427a89dd12e1 0x173c3b587b50cce)) (q (w 0x17943de40e786e2 0x98c14286930352 0x17840cd827b04ae 0xa8413b817901ce) (w 0xb6448a8b1d05f6 0x284019871502a2 0x1d1c01887910126 0x29e4255866e81cf)))) (q (q (q (w 0x10340a8855f13e2 0x39c06e86ab0daa 0x1f0404980a10e2a 0xc43c885cf0ed6) (w 0x27c449140938e8e 0x8fc11d8b1d12ea 0x1f04050881f0e2a 0x544018879104ce)) (q (w 0x24c3e484ad0e8e 0x3740ad81388143 0x135c36a846b157a 0xc43c889f109aa) (w 0x3ee103892281cf 0xbec4af82f7052e 0x2bda086c2d902a2 0x1ef425d835f03b2))) (q (q (w 0x68c0d480971126 0x1adc1458401010e 0x17fc0af87150a5e 0x1f04094810d0f56) (w 0x1ec08080f104ce 0x1a943cf82d906ca 0x295a04bc0310f22 0xa94145828704be)) (q (w 0x1f0438a87cd0da6 0x4e60a482d90ed6 0x24c0a9c9b513e1 0x4e4148869f0f56) (w 0x7c03d80970daa 0x1a943cf80f106ca 0x25e17880310f22 0x273c0f5858f0535))))) (q (q (q (q (w 0x14520d8c54b0a2a 0x23342a581b106c2 0x147c08083650326 0x1e44352879f0522) (w 0x29d20d8c0830062 0x152c3d5838708ea 0x37436a808311da 0x1a4c1b18449093a)) (q (w 0x1e7c070836501a2 0x77e01887910d4a 0x6c204dc09b02cd 0xa4405041b183be) (w 0x27020efc1b10f02 0xbc44bb41ed8b5e 0x184c25e87ab03be 0x1a943cf85e70c0a))) (q (q (w 0x1a7a0f7c0310f22 0x24c1b287ab00f2 0x1e7c30883010fca 0xa4401887910d4a) (w 0x16cc52441ef83de 0x22b418282328463 0x46c34f87ab03be 0x7bc21d8693022e)) (q (w 0xa44118827703da 0x8ce233812483df 0x2acc3f2829f026a 0x1e7c0f780ff0c6e) (w 0x9dc01887910d4a 0x112a0f7c2910462 0xa7c09a85ad0466 0x10ec131863704fa)))) (q (q (q (w 0x1e44352879f022e 0xa4411882770062 0x26d44438968826b 0x42c34f87ab03be) (w 0x1e7c0a3813506ca 0x9dc01887910d4a 0x2acc21d41358522 0x1e7c0f781350236)) (q (w 0xa4401887910d4a 0x2af42908654826b 0x3402e807f0876 0xc43c881b10f02) (w 0x2af457886d483bf 0x2840a3816102ba 0x1e440d887810522 0x77c08840a18062))) (q (q (w 0x1e7c1b282910142 0x64c01887910d4a 0x11e442841df826a 0x207c47182a509ea) (w 0x57c36a87cd06d2 0x1d1c35b87c9028e 0x293c2c688db022a 0x199c20d81df0f56)) (q (w 0x6541b286930f6a 0x1e7c09a81790326 0x342e782910d4a 0xc43c881b10f02) (w 0x4040378116801b 0x1a943cf8291001a 0xa62006c0310f22 0x2ec352879f162a)))))))) (q (q (q (q (q (q (q (w 0x3407080d10d26 0x1eac01887910b9e 0x12dc18941358142 0x109419083250fa2) (w 0x4d43e482e10852 0x173c01c80bb0f82 0xc43c881b10f02 0x3407080d10d26)) (q (w 0x2843d581650e8e 0x15d450787cc826b 0xe5425b87bd0cde 0x168420487d10c12) (w 0x77e170876b0f82 0x127421a854703cd 0x6541e387bd05f2 0xb840ef86490f6a))) (q (q (w 0x1e7c1b280bb0ed6 0x1e040a3843b0d4a 0x38406886930362 0x1adc0b287470522) (w 0x11e405087ab02c6 0x37436a813508e2 0xec40188791001a 0x24a050c0a10f56)) (q (w 0x103c1a841358c3a 0x28408c41b1881a 0x38406883650876 0x1a943cf8291001a) (w 0x1092006c0310f22 0xdea050c4290362 0x16841f3860f079e 0x1adc21280a105da)))) (q (q (q (w 0x161c1fd80bb093a 0x1e0408c811500ba 0x3401985cf0f82 0x40401c80130f92) (w 0xc43c886a50f3e 0x7be080854c8363 0x8ce1a688d50f79 0x191c33483a506b9)) (q (w 0xc9411989b30ce6 0x125c1bd86670646 0x1f042368473157a 0x1e04352879f0ed6) (w 0x14bc28642338d6e 0x1adc11987ab05da 0x1741fd804d0096 0x99c0f781b10232))) (q (q (w 0x1f2400680330e2a 0x1e7c08080390026 0x6c601887910d4a 0x2632119cb050f79) (w 0x2134213855f01e6 0x1b5425b81df0292 0x1f0408980bb01ba 0xfec08080390ed6)) (q (w 0x173c16d852f0d6e 0x1a943cf800d0e2a 0xe2c00980310f22 0x2a720efc7810722) (w 0x1b5423c84710292 0x44c05d80dd0142 0x14bc35b83fb03be 0x1c543b587c10f02))))) (q (q (q (q (w 0x1e7c08080390026 0xa3c3a382db0d4a 0x173c0d887c9001a 0x2bba009c0310f22) (w 0x15c43de87fd0bd2 0x271c30681a30352 0x4c1b18449093a 0x6c4147874705b6)) (q (w 0x1c54352879f0202 0x1f2400680310f22 0x17a41b08aee8027 0x15c43de81b18ffa) (w 0x271c30681a30352 0xd241b0823283bf 0x25c0ef849d0892 0x1c5401986a50f3e))) (q (q (w 0xb6c0188791001a 0x1ed42b4833e83bf 0xf34089805d0bf6 0x112c09980e10b8a) (w 0x1ef42f4875f06ce 0x1be42248349160a 0xcc38a86a50f3e 0x8ce0188791001a)) (q (w 0x1742fd85390f69 0x146c27287b4849f 0x17a42b8824f0bf6 0x93e02e86a50f3e) (w 0xd2429185c50899 0x1ef42f48113049e 0x18340d181a90ae2 0x1e7c119849d138e)))) (q (q (q (w 0x1c5400986a30d4a 0xb6c0188791001a 0x77e3e481df0f02 0x12a44d286d305a9) (w 0x213a119c9f102ae 0x230a07dcb1d01f6 0x69c258813912b2 0xf444da85a904be)) (q (w 0x2134143828b003e 0x77c07883650dd2 0x99c3b587c105b6 0x1c543e486a50f3e) (w 0xc43c885cf001a 0xb601686928273 0xd4431a81cb0f69 0x16a412f81a711b2))) (q (q (w 0xa1c14582570b4e 0x1e0417684b70962 0x3c41b28551003e 0x1eac527811b1566) (w 0x1e7c3b587c1136a 0xcc00986a30d4a 0x173c00687150f92 0x1d1c14780310f22)) (q (w 0x3c43ee41cb8272 0x1d1c14781cb022a 0x4c35187c90272 0x27c209ac1350027) (w 0x1aac36a84091122 0x173c352879f01ba 0xa3c3a380310f22 0xdcc52b81c88273)))))) (q (q (q (q (q (w 0x24740c680bf018a 0x1594321840d08b2 0x8ec42886530cde 0x1b4c2af82a507ca) (w 0x1c26c84b305f6 0x1f044f8847502ae 0x270a05fc5cf0ed6 0x248c14b865b0082)) (q (w 0x109411d823f064a 0x132417b82fb0846 0xdf20c6c5cf099a 0x19cc1a8862f00c6) (w 0x128c25580f301ee 0x1dac3e0818d021a 0x4d41478747017e 0xcc2ad82670e2a))) (q (q (w 0xc43c885cf001a 0xf8c4f98144831b 0x39c26b8239023a 0x2c740a882a105f6) (w 0x3438a86b50d6e 0x18c400845081cf 0x12ac189840906a2 0x3cc07b849d031a)) (q (w 0x43448a80e70966 0x1e7c2f387c102a2 0x1d1c05f83710d4a 0xcc0098135051e) (w 0xc43c8800d0e2a 0xfc1a8410d84ce 0xde40a8891507ca 0x4741a4849d06f6)))) (q (q (q (w 0x106c31b85cb0fca 0x43402e83fb014e 0x1d1c35a86b70272 0x179c3e08135051e) (w 0x4c38a86a50f3e 0xc43c8800d0066 0x29e30e8746807f 0x264435b807501ce)) (q (w 0x1a943cf836506e2 0xc43c88013007e 0x128c255867280eb 0x97c317855b00ea) (w 0xa1c00f81a70b52 0xfc07883650516 0x1a943cf876b0f82 0x1e442e7800d0e2a))) (q (q (w 0xb64053403f8062 0xfe3d5803f0026 0x2b340f78ab30d25 0x1e44352879f051e) (w 0x26dc3de40758062 0x1742a882431522 0x4e441f81130d6e 0x1d43a38093012e)) (q (w 0x1e7c3d5803f0f02 0xc43c887150d4a 0x4c30d8013001a 0x106c01682308027) (w 0x14ba016c44b0b0e 0x54c36a403f85b2 0x1adc0b1815b0f56 0x51c3e4881f0486))))) (q (q (q (q (w 0x1c54009861b00eb 0x1d1c0188791001a 0x11d405f80468127 0x1ad435b815b0daa) (w 0x1c54133807505b2 0xcc01887910026 0x1eaa023c00d0e8e 0xb2023c0470126)) (q (w 0xa3c0a38117140a 0x1e7c2f3815d0daa 0x11c0b287ab0d4a 0xb601887910026) (w 0x113424e836301d9 0x1a8c35584090fca 0x1b5423a8161028e 0x1a943cf85e702ba))) (q (q (w 0x11c0b287ab0b9e 0xb401887910026 0xf8c07c8abc805b 0x12fc26084d3079a) (w 0x55203ac49d088a 0xd2433f87bd06c2 0x2c2c46c409391d2 0x125c1bd86670692)) (q (w 0x1e7c3c08abd00ca 0x3401987150d4a 0x1eac0b086b7051e 0x1e44009804702ca) (w 0xc2413d40338062 0x19fc3de40979616 0xcc04b834906c2 0x41408580750126)))) (q (q (q (w 0x1e7c01680f106ca 0x340a387150d4a 0x1b5423a8161051e 0x1eac018879102ba) (w 0x36009804702ca 0x11d400689b509a9 0x5940ae87ab0daa 0x1e440098147008e)) (q (w 0x149c4b6400d8062 0x37c08d40138b9a 0xc619e842e805b 0x24fa019c3e509ad) (w 0x2c7c40840478bbe 0x8cc0ab891e80eb 0x80c3f980748127 0x13bc18f884113ba))) (q (q (w 0x269425989210f86 0x6fc284871b0e56 0x13a404c871f0e42 0x25e263820e80eb) (w 0x180a053c0db13d1 0x1437140bf8b6a 0x3b62568b0681cf 0x1c8207cc4ad1321)) (q (w 0xb5c3164105846a 0x17a429c88b68217 0x68c0d485710e52 0x16a42d0884507b2) (w 0x6a412f8844821b 0xc9431e87c30196 0x1094211864f063e 0x4274810d0ab6))))))) (q (q (q (q (q (q (w 0x1cac38d87210126 0x1c7c0ac82db1056 0x196a065caff0132 0x8fc39489230352) (w 0x269417d82f700ea 0x1c7c29b809305b6 0x1c6c390872f0132 0x84430140758e56)) (q (w 0x202458385eb0e52 0x159c23580750996 0xb6c00080cb0bb2 0x1bfc39781050e42) (w 0x76c38c872f156e 0x1cba03ac0e70e4a 0x288c39240938002 0x193c34485628133))) (q (q (w 0x24c27480990ab6 0x564390871b0e56 0x2bfc41583450e3e 0xd42049c725000a) (w 0xd42021c0a90086 0xa2c14381af04be 0x13f429584df0086 0xc7c2a385d90f86)) (q (w 0x109421187270fda 0x1c8403a872b10d6 0xc4a021c72f15fe 0xdd41bc83eb0042) (w 0x143c46a87288133 0x1fca065c1a30692 0x1cac10a852b075a 0x1c9a073c71f0e36)))) (q (q (q (w 0x39c2b280990196 0x89402083510142 0x103c14282870c12 0x1cac02185a90b42) (w 0xd1438f81590e42 0x1c940028aff1056 0x10e17680930e5e 0x1cac25682e701f5)) (q (w 0x11d43118719042e 0x1439087250e5e 0xa0c30140938086 0x176404982bb100e) (w 0x1cbc23580750db6 0x1c8402184750d7a 0x1cbc0008725000a 0x10e00287250e42))) (q (q (w 0x24e39785670001 0x24c02185470001 0x1c9403a87210e5e 0x25c3a286e3000a) (w 0x6a4296810e8003 0xf2c410400585b6 0x1f643e88607055e 0x10a42d0840d075e)) (q (w 0x11d426880c710c6 0x1e5451686c88087 0x24e311800c80eb 0x29ac26b82071675) (w 0xee44a9882b05ce 0xb840a882fb11ca 0x2660d281c6812f 0x32e0c38177002d))))) (q (q (q (q (w 0x39e272853908c9 0xe52018c4890061 0x97c37340fb8202 0x1e7c3528790820b) (w 0x6b410f822a821b 0x43e17582230aea 0x15d40d6893b0455 0x205a08ec2eb0446)) (q (w 0x4d62fc84bf1062 0x1ffa09ccabb0c25 0xd5a0a9c6530726 0x96421b82890442) (w 0x58e0788afc82ab 0x22820bbc489044d 0x21d20c3c5e3144e 0x6a433f892b0282))) (q (q (w 0x14fc1b089ce8283 0xd7c25d83e0831b 0x1e841858792835b 0x71e18f8a92835f) (w 0x26120e5ca090f05 0xac1d041db8bbe 0x7be345879483bf 0x6a107c68b0f2d)) (q (w 0x12040084211883a 0x36413f4215891e 0x1ac18d40d984c6 0x2462053c113014e) (w 0x2a34136827101ee 0x87e2eb82590006 0x217c07881a31371 0x4141454221951a)))) (q (q (q (w 0x295a082c003050e 0x61c000422381e6 0x89e4858000830f 0xc62115c4150c51) (w 0x273a10ac2150d42 0x445344231915e 0x1ce442c873a8467 0x8ce00b8232846b)) (q (w 0x2ca2127c2191651 0x99410842838546 0x11a405883168423 0x42a058c42d144a) (w 0x14c218410b85a2 0x14e2fa84830bb6 0x10da132c0df1079 0x4f626c813f027a))) (q (q (w 0x8c2033c35f00cd 0x12b404b413f8b36 0x87619a821c812f 0x1dfa075c0eb0001) (w 0x8c62ef85671442 0x27206ec0dd0001 0x204ec3a3097e 0x25ec137426384c6)) (q (w 0xbdc17e821b087e 0xa3e34587c08437 0x206214bc14b0d8d 0x63c00042998202) (w 0x9f613e8000831f 0x213dc27b0001 0x9fc00040e581ca 0x9de13b800084ff)))))) (q (q (q (q (q (w 0x2077c26701dd 0x38400040d181a2 0xa6e2ee800081c3 0x2159c5e30001) (w 0xa4400042bb8bc2 0x64e0c980008523 0x2130c2610001 0xae400042b7856e)) (q (w 0x6560ca80008573 0x20ccc1990001 0x99c14a419b8336 0x676133819c852b) (w 0x20d0c2670341 0xb24000427584ea 0xb1e16380008593 0x216ac8c90001))) (q (q (w 0x1f1c00042d791a2 0xbfe465800085f3 0x2180c8cd0001 0x1b8400043059266) (w 0xc4e4fb80008617 0x218dca7b0001 0x29fc0004321947a 0xcfe5218000867b)) (q (w 0x21a2c56d0001 0x162c000434d9396 0xd5e290800086a3 0x21aec9e30001) (w 0x99c55343739392 0xdee288800086ef 0x2187c30f0001 0x15ec000438b8816)))) (q (q (q (w 0xe4613387b2871f 0x206ac0d50001 0x99c166439d91be 0xb061608000859b) (w 0x2188c3110001 0x6e400043a38b4a 0x3600680008373 0x20f6c1ed0001)) (q (w 0x24c000425b84b6 0x36606c80008127 0x872000c0e70001 0x20b44d040e784ce) (w 0x1394281421d8656 0xb8c174865684cf 0x219c135432b8a0e 0xb940b4426b8192))) (q (q (w 0x98415b827e85cb 0x4962308124856f 0x2cba1d2c4131269 0x55c33780070da6) (w 0x22a402987bc875f 0x12e437884130196 0x40422440538b36 0x16dc21880b106c6)) (q (w 0x12e437880530b5a 0x1ef2029c4130b36 0x15c437487410c4a 0x2bc34d804f035a) (w 0x3c456c85ad0862 0x138c571835f0f7e 0x104c1d2844f07e6 0x2c649b87bc815f))))) (q (q (q (q (w 0x14e05780530755 0x14c19784570162 0xd8c4eb8a1680a7 0x34c0b88318815f) (w 0x5c41cd40b195ae 0x16b40578ad701a6 0xfe419781771006 0x5a057c0530826)) (q (w 0x5de1b1844f11a6 0xc5c50b81071149 0x2bc20980cb0162 0x14c0b880d315ae) (w 0xc5c08081768163 0x5c405885ad085a 0x14c2098ad701a6 0x5c418b40b1815e))) (q (q (w 0x32c217833700a6 0x104c05884310b5a 0x2d42344053815e 0x14c00d84b90266) (w 0x10c42d685af15c6 0x14e20980af0162 0x11fc00d80ff089d 0x77a057c0530912)) (q (w 0x2c621583830b0e 0x138c029848b0f79 0x1fa41d040b58826 0xd7c47484130162) (w 0x12ec05a8a5f02e2 0xf341ff80af00a6 0x14c245847f0912 0x1d5c28e844080a7)))) (q (q (q (w 0x2c642c86a4815f 0x276205ac2c50e7d 0x9f2065c3490a1e 0x24e2083c5ad0b7a) (w 0x4ce36f867d14c2 0xa220b8c53506d1 0x13f20bbc1a701ee 0x6b619885690a8a)) (q (w 0x77e03881010225 0xb1606d80cf0735 0x1cea197c1a910bd 0x128c337439b8126) (w 0xeae26c84d507d6 0x2154085c10b095d 0x2a7a1d8c0c909e6 0x9ea1dcc70904ae))) (q (q (w 0x1e7a1e3c2c901ba 0x8a442d43cb8c32 0xf2c3d04229844a 0xd5c161811a8797) (w 0x2c743ca43cd81ca 0x39415d86eb096a 0x1f341cd43cf8736 0x26fa1e7c3cf0d92)) (q (w 0x14bc14386af01e2 0x66c12b869905b2 0xa8413b827b0746 0xaec1e68709079e) (w 0xc821e6c39b01ca 0x51c1cd80e5145e 0xa841e743d1879a 0x28841e283aa87c3))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c47384830f2a 0x1d4c3cd86c9141e 0xfc35743e788d6 0xf9c21843ed82b6) (w 0x1dd41cd82bb05aa 0xf3c1f680e5148a 0x17241308201042e 0xf8413b827b0332)) (q (w 0xf340a383d10e12 0xaec37580e50736 0x3c40358116842f 0xb6401f82870d5e) (w 0x66c12b82630d32 0xc8413b827b0e12 0x21dc03a43218576 0x1e7c31086150f2a))) (q (q (w 0x85c3c2832101ba 0x98c13d40758542 0x44406e86c8842f 0x1d43e581470292) (w 0x782190c3570586 0xc84081805508b6 0x1d40ca83570586 0x54451d879480ab)) (q (w 0xbd417b86af0472 0x13c02482d905e6 0xad4163879e8093 0x1bac16782db0f42) (w 0x68c1dc879904c2 0x99c14382570512 0x3c434c83b90f32 0xc0408381ed04ee)))) (q (q (q (w 0x12412d827d04ae 0xaec03a80550e12 0x12412d827d04c6 0x15438480750576) (w 0x1b24164879e809f 0x1a64131827b0f9a 0x96c15d804f0336 0x15438480750092)) (q (w 0x13e03a87ca8093 0x12602481470229 0x12406e81490d91 0xcaa024c39b009e) (w 0x187439d404f81e6 0x1d606f8a4480ab 0x40e3a6848d0f55 0x11f408483b50ea9))) (q (q (w 0xeec1fa823283db 0x11f420a81ed04b7 0xad62378a3484cf 0x39e133854501cd) (w 0xe141de83d30465 0xcd42ef85490ff6 0x4241da84150b8a 0x39e07381ed08fa)) (q (w 0x7b4073825b0635 0xc62073c47d082a 0x7b61c4838100e2 0x120c14e824d09b1) (w 0xdc42748071002e 0xf8c2358075083e 0xfd420186fb0776 0x177c0e1854503da))))) (q (q (q (q (w 0xcd4073810908fa 0x126c04183908467 0xc641d3831d070a 0x7b41dd83ff0466) (w 0x1d437d81c30a8a 0x42423e80e705aa 0x26a203ac3350bbe 0x1e6c04b40e78b72)) (q (w 0x1c3403a87068213 0x7b601e86348387 0x8ce3818711012d 0x1c2a12dc5d10c75) (w 0x1c5a119c5f10466 0x1c0438a82330c2a 0x11ac51842338e2a 0xa76102885484cf))) (q (q (w 0x17a424e8419088d 0xbb414242c386c2 0xb561f482f6858f 0xbce25884b7072d) (w 0x10642d8041086d 0xc662eb83930141 0x87218dc86f04fd 0x27f4301421d8192)) (q (w 0x8ca18ec5eb0b3e 0xb8c3f042938526 0xae01588a085c7 0x7b2190c9450755) (w 0x861be83750042 0x7b63c988590f41 0x8ca02ac0550f41 0x15141a341eb83d6)))) (q (q (q (w 0x9461288232866b 0x231a0cac1950465 0x9f21abc75111aa 0x15da1bac0d104c6) (w 0x72c36242098412 0xdf636686c48397 0xe063b984750d89 0x2c4a10bc0d1042d)) (q (w 0x9241a5438982c2 0x16bc2e1827a8493 0x1be037823284f7 0x9221a5c0df0969) (w 0x68604981f30342 0x5e40c087eb0465 0x299c04987b50ffe 0x2ec2d685db0bbe))) (q (q (w 0x180a124c101022e 0x79c11943098612 0xe9e31182368723 0x29cc0e143ab828e) (w 0x50411941c38a4a 0x278427b84fb03ce 0x70c1d589b50612 0x79c57682328283)) (q (w 0xc244f084f709f6 0x5043d682ed0f56 0x1efa0a0c09302ca 0x1acc3d2877b01f2) (w 0x10d422483490282 0xe2407d87e514ee 0x10b4080811902ca 0x12741d340f98492)))))) (q (q (q (q (q (w 0x40408c81470712 0x5943d5414181f2 0x70e31181010232 0x12740e189bb0281) (w 0x5060808119028e 0x5a0e1c9b5046d 0x1eaa0f3c4910906 0x297c07c81e70386)) (q (w 0x51c1c481410fca 0x3e6080811902ca 0x16c11981a10129 0x271c07981a302d2) (w 0x24c00182ed0fba 0x1ffc4b9849d0072 0x2ec1c487d9054e 0x112424e809300ea))) (q (q (w 0xc1c40b8a170bce 0x16e0808117002a 0x216c44680c3009d 0x1fd43ec81a3055e) (w 0x96400181a1012a 0x45c05d83890072 0xc1c40b844900ea 0x13e0498101002a)) (q (w 0x1edc02785d50465 0x2ec12c805b0f8a 0x285c2f3809300ea 0x45c00a8307102e) (w 0x20dc119404f8202 0x271c583805b8346 0x13c36b86cf05da 0x179c224849d0606)))) (q (q (q (w 0x541838817142e 0x13e07d80f90202 0x25621c8a910411 0x3e63d185310eed) (w 0x1582066c0250199 0x191c0fe414182a2 0x11b423989b31022 0x70e2ec87f88343)) (q (w 0x7600e86230d25 0x152c11941e7862e 0x25c311868683fb 0x1a5c349830d0cf2) (w 0x109a104c6930c2a 0x13d415e82f704d2 0x19bc4aa868d10e2 0xc8c48e84b313ba))) (q (q (w 0x8de12c8acf0bae 0x1a4c10486210d39 0x6600c801c8413 0x27200ec2b301b1) (w 0x73c10a409d8bce 0x73e14d83c681b3 0x159210ac5d90b11 0x154c3f942498a62)) (q (w 0x8762eb821c857b 0xc72053c15b014d 0x5fc0b543098b2e 0xc36001832a82d7) (w 0x8ca0c7c18f0465 0x14f411943178a8e 0xcae2a08232863b 0x8ca1c4c5430465))))) (q (q (q (q (w 0x92c119425384a6 0x1fe03f82328497 0x8ca041c0830465 0x1dc119407980f2) (w 0x1ce039823280ef 0x8ca0c9c1930465 0x6d411941b38366 0x6de0db8232836b)) (q (w 0x8ca0c8c1910465 0x1f41194197832e 0xa46148823280fb 0x8ca0f1c1e30465) (w 0x7a411941e183c2 0x7960f2823283d3 0x67a0ddc1bf0375 0x6fc0ce419f837e))) (q (q (w 0x2160df8084833b 0x2c6a0dfc1bf0529 0xa2c14280f304ba 0x20c1c2423385b2) (w 0x1cdc03a873884bb 0x18840f742958e7e 0x2b62e780ac874f 0x9fa1d5c3ff1359)) (q (w 0x7f41c343b58566 0x1bc02743b98106 0x3c403780b2809f 0x192a059c437037e) (w 0x124c07443bb8192 0x2544242813481d3 0x2d0a09ac3a501d2 0x94c0f543bd80f2)))) (q (q (q (w 0xf365018a16878f 0xc742728197111d 0x10bc27881f4832f 0x7d622f89db0862) (w 0x2c2098293009d 0xcc42a28090809f 0x2b0433e8a608123 0xd0416b43318dda)) (q (w 0xf3e07989788683 0x160d48a0b0009 0xf46070819304ed 0xaa1e6c4130799) (w 0x65413e402b805e 0xacc148830b04c6 0x7ac0de8390805f 0xc2e03f8110837b))) (q (q (w 0x9e01480270ffd 0x2c5a014c141124d 0x50611f89a310e2 0x10e41e9c1ef0f55) (w 0x1de03b83c687c3 0x91a0e1c4e50385 0x295c40981c900be 0xabc153836d017a)) (q (w 0x24240c085d50132 0x1ffa02fc2590186 0x91e186817f0aba 0x3e00780150031) (w 0x60406384750c61 0x8040c781ea802b 0x130a00cc1b30096 0x63e1a78181894e))))))) (q (q (q (q (q (q (w 0x7820d9c3650fc9 0x6d419941e18a9e 0x6a44b541b58656 0x5c00d8208855f) (w 0x90c4db40118022 0x257406582ae802f 0x159c0dc401b85da 0xc5c0ca85008197)) (q (w 0x1d844028208855f 0x6600c81e2861b 0x78e3e48b350f79 0x11e0c8856b008d) (w 0x17642b7819109fd 0xd3e03c82088323 0x2ec185406f80de 0x30421080208617))) (q (q (w 0xf1e07986448043 0x1f6417e82050761 0x16621d8c5cf10aa 0x259c19284210316) (w 0x190c19081a113ba 0xaa415188530ca6 0x1ef411b89e50762 0xc12c87c10f02)) (q (w 0x62e0a88615001a 0x62e0c58615013d 0x7aa0d0c45503a5 0xadc1258019069e) (w 0xdd418b80dd06f6 0x74e0ca82910576 0x62c11bc6150f21 0x5ce1f281728317)))) (q (q (q (w 0x244209ec13d09a1 0x1854006418b8316 0x62e0c58764856f 0x62a024c2910091) (w 0x21220c5c61d0c36 0x5b4166432182ba 0x68c0f280f102f2 0xb6444c8239086e)) (q (w 0x54a192c08314c6 0x68c0f282a302f2 0x8e4120804105ee 0x1adc53182d91132) (w 0x2794192814702b6 0x96400180830f7a 0x7f430a87470f82 0x25dc4a488ee82a7))) (q (q (w 0x1d940c5860502a6 0x1ef20a9c2370c36 0x291c43842418686 0xaac003825b0186) (w 0x54e0a982b68187 0x13fc18f85c70635 0x74a12dc2bb0a02 0x1640de41d3801e)) (q (w 0x211c14440598722 0x7a40bc81a30ffe 0x7f412c808303d6 0x54c0c5829304a2) (w 0xa0a0a9c1530126 0x2c7410c804105aa 0x22640a882d914c6 0x97419c80948317))))) (q (q (q (q (w 0x6dc1b083890106 0x1f040c541b79456 0x54c28486150f56 0xc6e30289768507) (w 0x9f2141c61b0506 0x6d4320820104c2 0x139400081950576 0xada130c32b001e)) (q (w 0x71c214427d8506 0x30405641c784e2 0x22e0ad808a8183 0x69421b83cf1689) (w 0x9640bb889905b2 0x25644e18aaa834b 0x96404c836c8507 0x6a407982468133))) (q (q (w 0x9640bb8aed14b2 0x12cc4a2866e848f 0x25343b24325922a 0x2a414443438556) (w 0x24c3a040a984be 0x173c00181a484bf 0x1f0400682898e26 0x18144bb827d0c2a)) (q (w 0x14fc20186ee84fb 0x8de13e8236869f 0x14120c4c1410311 0x2ec1e087d90542) (w 0x176c2488a53085a 0xdee241801084fb 0x8dc20985e7146d 0x4dc015811a8763)))) (q (q (q (w 0xefc24d81870412 0xa4404e8057005e 0x179c16b835101ca 0xec4015c2b30826) (w 0x27648882370c2a 0x223416781a30271 0xd9c22880f1086e 0x8dc20985e70b0a)) (q (w 0x205c06b867c826f 0x3c1d280e9026a 0x1b543a687cc81af 0x111c06b80e98e8e) (w 0x185420985e7013a 0x1f4a04ec61d046e 0x223416781a301ce 0x3ec22580f1050e))) (q (q (w 0x8dc4d584130bce 0xcac2be813704b2 0xf5c4cf409d813a 0xdcc06b835d04c6) (w 0x15c22384e7102e 0x104c2f38075069a 0xac00782b30c2a 0xae11b809d0c2a)) (q (w 0x1e403b81670235 0x4410489890456 0xa4452a8a53005e 0x104c07d82d701ca) (w 0x27430e832b0566 0x186c11b802b1356 0x7c0d289768057 0xac20986050366)))))) (q (q (q (q (q (w 0x8dc30a87c10ba2 0x9f2015c2b70006 0x22a02bc2370be6 0x1adc235807781be) (w 0x264426a82a10e9a 0x1d1c16c815105ee 0x8dc20980570f56 0x12fc00884bd093a)) (q (w 0x82202bc02b0982 0xc1c08d808b81c6 0x1adc03f8161013b 0x1eac02782931322) (w 0x127411b80570c2a 0x76a02bc02b097a 0x12441a840d79442 0xac26084bf0022))) (q (q (w 0x15e02b800d046e 0x51c126807f0139 0x104c0728a52813b 0x1c743da40e38566) (w 0x1dc06b842f0542 0xb4a03bc01101be 0xd0c50d86d30476 0x11ac03b86d508de)) (q (w 0xc6c0a884d5128a 0x12743e089910d6e 0x4430a83ad097a 0x8dc01584c1097e) (w 0x38c02b85370006 0x130425f8011046e 0x29c436540578056 0x1d9206bc2ab0f56)))) (q (q (q (w 0x15e01584bd00ae 0x39e53882650f01 0x1e040fe80830af1 0x12fc00882370c2a) (w 0x46e02b802b0982 0x2ec41c833b0ef1 0x12441558a53085a 0x1cdc3c086c50bb6)) (q (w 0x4d449b80e8826b 0x12fc008841301ce 0x8dc02b802b0982 0x39e1b0847a80af) (w 0x15e30e80570235 0x38a08dc1511551 0x12fc008823700ae 0x482015c02b0982))) (q (q (w 0x1d6c36b40578156 0x1e4a055c7490f26 0x36c34b4121838a 0xe045184135819e) (w 0x72c3b941378d8a 0xbec10c885a8273 0x174410d885305ba 0x58601587c50cde)) (q (w 0x11cc4d9802112ee 0x12ac01587c509b2 0x1020c3c4d908a6 0xa4c3a481b385b2) (w 0xc6401c81350222 0x1b943e284a30ce6 0x56c12980a5010e 0xf9426486b900fe))))) (q (q (q (q (w 0xac0c383e307de 0x6cc4a340a58966 0x11b44d9897702c2 0x29426b84d507ca) (w 0xac3e287930966 0x188c3a140a58006 0x58625680a4826b 0x61e33783df1325)) (q (w 0x169c16f83530075 0x1084102826d0b46 0xaa421f82fd128e 0x1a541cb84d5030e) (w 0x248426b83e50cde 0x1f6201dc5d10966 0x5120c3c7ff118a 0x23c17687dd00ae))) (q (q (w 0x1fc0ad82530146 0x15e4a081290d4e 0x33c104805103c1 0x21c1b281110176) (w 0x1adc03f82550146 0xa4c128815d0c46 0x135c1f1892100ae 0xf941cb863f0076)) (q (w 0x5844b984d707de 0xc01589210966 0x1e3404b4051814a 0x1ce4311879080af) (w 0xc052805100ae 0x188c04b873680a3 0x1e0c3be874b0f02 0x2aa028c0510056)))) (q (q (q (w 0x1fe01587c90c46 0x1b52043c051095a 0xec35f808f8c46 0x1fc0438973110e) (w 0xee028802b0006 0xac3c981430d8d 0x21c3118738810f 0x4e4028803b0f22)) (q (w 0x25da01dc02b00a2 0x154c1ec405182a2 0x54401d40878aae 0x1ffc10582b08147) (w 0x8633180210fb2 0x29617582290c19 0x10407983bb030d 0x1f741148573138e))) (q (q (w 0x26cc173892f05da 0x25cc010c2e70042 0x4a401584cf0996 0x28c01d80510006) (w 0x20ac0208abe8157 0xfac088c2ed030e 0x134417380a50273 0x5640018129095a)) (q (w 0x4d43e0405180a2 0xec0558051026b 0x188c3c040518146 0x1440a887370157) (w 0x3c418540518076 0x53c3ee81870d5a 0x294173878d028e 0x54425687390526)))))))) (q (q (q (q (q (q (w 0x1443c981290076 0xac44d40518056 0xec02884ad028b 0x132c3688020829f) (w 0xc1c0812d099e 0xec02881450146 0x1b141f281388043 0x10c17380a509a2)) (q (w 0xc015814f12e6 0x14405181450042 0xec02882970076 0x6440da88068043) (w 0xee10a85d90ace 0x159c028c191100d 0xec3e440a38bb2 0x2b1c47a85e909ca))) (q (q (w 0x3c01085250056 0x4b604380968077 0x28a01dc0030076 0x2dc3a3800f008a) (w 0x2b1427285e9036a 0x8401d85251586 0x15c456f89c6808b 0x1394256892f05da)) (q (w 0x516311809e8147 0x149431180a31201 0x25dc02281450bd2 0x1fc01dc03b0042) (w 0x1fe001812c808b 0x31c0e38567013d 0x17444f6865108ea 0x28e41be409f8a4a)))) (q (q (q (w 0x96404f85250146 0xec04f85e9008a 0x15a01dc02104b2 0x17a405140458e9e) (w 0x1dcc3c4852b0f16 0x84292803b0f26 0xc04b40218056 0x27e09b87828077)) (q (w 0x18603081ab0391 0x28e36b875b12ed 0x692063ca310d7d 0x174401581378f8a) (w 0x843898003028b 0x13b20a7c003025a 0x61c088842107ca 0x10f4239892f1282))) (q (q (w 0x53c4bb81350223 0x53e09480210006 0xc09687130289 0x250409c813c828b) (w 0x25dc21e813982b2 0x154c497413d8252 0x53c0a28977027a 0x69209ec0210006)) (q (w 0x1cda0a2c7130ba2 0xc3c081450c46 0x1044bc41458efa 0x10f42e882db168a) (w 0x8409e8144829f 0x11d43688288827b 0x48423a86d10222 0x4f401080030056))))) (q (q (q (q (w 0x516043814e8223 0x51421e8a310271 0x51409a87130182 0xac08880c10146) (w 0x4f401087130006 0x27e015813d013e 0x142022c0450f25 0x3c195856709ca)) (q (w 0x28e2e180be80a3 0x6ea05fc15b107d 0x18843d240c1845a 0x4d600782008223) (w 0xe8209cc00f05f1 0x3c3af413d801e 0x48e0078122829f 0xb12053c00f014d))) (q (q (w 0x3c1a54161801e 0x6ce00788168357 0x4fa007c00f0031 0x33c037401986c2) (w 0x29a09fc119022a 0xee2053c23d0836 0x18ba0e2c3f506be 0x27420e3c0f701e6)) (q (w 0x14fc1cc857f07ea 0x4f40808a4c8397 0xb9c0b5826c827b 0x208207ac25901ea) (w 0x34c04541db87d6 0x9b449e82708117 0x78603a87b481a7 0x822100c0750f5d)))) (q (q (q (w 0x4ba039c07d00e6 0x7843c0407d84b2 0x8660208b28825f 0x1b2210dc09f0f25) (w 0x1d0a114c6d50d16 0x1f143e083d90c4a 0x1cea115c5570aa6 0x1e12116c79f0c4a)) (q (w 0x1e8211dc7870042 0x8dc3c987ad013e 0x1efc0158798847b 0x1f24015879e849b) (w 0x98e04f878a84ab 0x1cea132c5d112b5 0x1eb2138c7490056 0x1f1213ec7950056))) (q (q (w 0x1d1a144c79b0056 0xcc33742978eb2 0xce53c891f0942 0x82e3ec820b0ffd) (w 0x2022019c1570065 0xac616d8a8d166e 0xaa42e8829d1511 0x8c605b8230853b)) (q (w 0x1ef2154c49106f5 0x8b43ca42b78222 0x8b4015839e845b 0x292c3c542c584aa) (w 0xb3e3bd82410f5e 0x86616d821910bd 0xb4e3db802b0f2d 0x8840d1849d0ab1)))))) (q (q (q (q (q (w 0x216a110c2db10be 0x2c43b942dd8a16 0xa3c3cd42df8eea 0xbae11b81ec851f) (w 0x1e4a17cc68b0ee9 0xac3c187ad00a6 0x1a2c30b87a085f7 0x1e0a17dc2fb03de)) (q (w 0x1b22183c7750056 0x1e4a185c6d70056 0x2d43a04319846e 0x2b5a05ac52d0a66) (w 0xeac0e2809513b6 0x20c01582991356 0xf4c310879e8637 0x10640b187fc8677))) (q (q (w 0xeac40e827d0662 0x20c292833b06c2 0xd0c31089008687 0x3e615b834301f2) (w 0x8421a1c1b70675 0x3ec04582090d0a 0x65c0238413026a 0x13940da80b70bbe)) (q (w 0xff435440478bd2 0x3642b880110c1a 0x1b5428d85fd02be 0x2a3433a81a301e2) (w 0x964110836b10be 0x1d1c12a879105b6 0x2dc02386270c42 0x180a023c5e909ca)))) (q (q (q (w 0x215415080d7042a 0x4d439e81790bee 0x159c311819109de 0x11c3d581b50bb2) (w 0x13941a1833b0bd2 0xadc07c85250ba2 0x1bc190820881b3 0x1be09f80ff0202)) (q (w 0x3e619580830755 0x57c2468a9b00f9 0xb6c07b80f31436 0x22c54c8a3301d2) (w 0xbc420f841301f6 0x584542407d8ba2 0x1e4436a85fb02be 0x1b0431087810f6a))) (q (q (w 0xd9c1b585fd0022 0x2a3411080f10692 0x3e419585e900fa 0x3a61d4825480fb) (w 0xadc19d850d00fa 0x18d417980a480fb 0x8743f380f30c96 0x1ddc11d832311e6)) (q (w 0x1b2c1a4836114e2 0x2a3411080410f56 0xc16d885f0d82 0x36413e832b0f4e) (w 0xd6c3d540a58f4a 0x1f43d180a501b3 0xa4c037407d8676 0xadc18e804680df))))) (q (q (q (w 0x142023c07d0676 0x17645388333042a 0x217c3d586cb0346 0x6dc272831d0d82) (w 0xf4c3d285e904fa 0x11c06c804700fa 0x11a028caa5008f 0x1d343ec407d8e0a)) (q (w 0x1cb2052c0bb01be 0xf84028807d0c4e 0xe2418d4051808e 0x14243ef805080fb) (w 0x3de0c5805081b3 0x36628480d90512 0x174413680cd04dd 0x127444e8876819b))) (q (q (w 0xa8c10c82250c1a 0x21140208087019a 0x10dc0788143053a 0x96420f850900a2) (w 0x36606c82db0c0a 0x574016413f92ee 0x586552813e805b 0x3ec04582670861)) (q (w 0x176c53884130d7e 0x142402887470e76 0x3660b0813f01b2 0x188c0ae806f0f3d) (w 0x1be06c8161011e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127008962355252),(1,67),(2,7932671965476994662441),(3,436884902144081949),(4,6980034645),(6,2064436),(7,574460400068223070638363279400),(8,14631420108),(9,59380540940356),(10,3726679198785985650717),(11,463906498498666504),(12,8560329705424642711685),(13,8191322712472894103593),(14,959370085729984564),(16,7933054824773782511656),(19,4630945797),(20,123154966519856),(21,2089175),(22,959372835851313288),(23,7859213776699468972072),(24,1013427027905249413),(25,1002769819127077420071471554589),(29,69826102698049),(31,4362412049),(32,4161183751),(33,314468810091798112895806906397),(34,1144030860094898241),(35,459419944321720360),(36,1031441968183803944),(39,968391030826131496),(40,56081535901736),(41,123709488275657),(42,117656200593472),(43,7821991497737477570625),(44,70126183936239890450153512),(45,7416460413523519143975),(47,262474724126350174289821769757),(48,3837386678228132069383),(51,968387732828618887),(52,653661659850430338636724617220),(54,1044945627757289607),(55,1040448615468040220),(57,110510717607976),(58,15369674953),(59,343041184048287728553443985106322428698665),(60,9195003944),(62,1040449725718405160),(63,8523620417),(65,13490004008),(66,7379346223155702169641),(67,8523702337),(69,14295408774),(70,515044718053547153251739172996),(72,125907840344200),(73,1581108),(74,8523364146483743998084),(75,572015433302425665),(76,262474722835019529689472671750),(77,8265082702908995412124),(78,532378598981712451550950260769),(79,64987585124550677579341877),(80,287234129043011769866463117318),(81,1139540462862303411),(82,1135024214085476405),(83,4990042279903524421795541484208273),(84,2550308883),(85,13423353928),(86,50583239294995),(87,8560329651540451844118),(88,712789),(89,557137400062698579264413351989),(90,68010010358603671449108521),(91,127008962699471),(95,905309846831792273),(96,126455716831273),(97,17614319707700421430391124786143272966),(99,7084252355671836295232),(101,76473339781261803480842292),(102,25389656059914327735590918),(104,10000425012),(105,2353021977261153873514626910756870),(106,1139511871331786804),(107,67707778957690430441365557),(108,1040448624796278824),(110,10537312308),(112,10000310324),(113,118211795853364),(114,14295408692),(115,1040449725382860996),(116,8456503382),(117,117108525670452),(118,572013784034951209),(119,7822122130718134927413),(122,21103847455071264371382390970569269271),(123,477437639956799528),(124,1040455223410761768),(125,127008023134343),(126,47832111587335),(129,76170481055921719178928181),(130,3910988990995329368068),(131,1112490274037334068),(132,7895778474032449994817),(133,262473513872351464558688509956),(134,16913187028),(135,572014334193319983),(136,139103656788064),(141,105563586043937),(142,69825900986415),(143,4501284810151336230941),(144,9371900838335818244189),(145,4361238061264242288642028727337092),(146,121508518396059),(147,544759510679549847462586015892),(149,123705862881296),(150,69825498464321),(151,138552760107080),(153,574470072618604241376110510144),(154,12483674284),(155,628911625400232938881465786372),(156,139100905914420),(158,9076766473647597699204),(159,1040448620367093800),(160,14905446628855235551270),(161,572010483352510493),(162,38385830035745321546563588),(167,1040453574142902404),(169,140203169316904),(170,2150190453584585937943940529537028),(172,572010485164662857),(176,1040448617749848104),(177,10134478901),(180,2576128482901506729126833940480006),(181,262469584605138265085242023954),(182,9999654948),(183,224307217989731),(184,3726656680789190975524),(185,53332488609865),(186,123709353918621),(187,3355779079),(190,4280108551390592573478),(192,6510272582),(195,32038895664267026485182484),(196,122105418783579340856934432),(198,1040449725382860933),(199,56631359103049),(201,90718635196456),(202,125905154768936),(204,125905692565556),(205,125905155432500),(206,774709854475821097),(207,1026915284114505769),(208,522471439086608434),(210,35062759775841185582882820),(213,1099002018432221341),(214,1099004218328064201),(215,1144038014773264510),(216,8781690628810659381398),(217,968384434159108228),(219,1040457422434017320),(220,71939794170730649237487668),(221,126455515504681),(222,70126183868674899044253736),(223,105565531840553),(225,1139537714687320260),(226,118211393167400),(227,218257487486980),(229,9076838532341147705542),(230,139649050722388),(231,1139511872741154868),(232,110621361574201334557949990),(233,125904617898024),(234,10133938235),(235,101166278246535),(236,16040190086),(237,21103644608691098000441838825934151724),(238,262472305979671133941301526556),(239,968384431541878919),(240,138552760934500),(241,1144052859252678697),(242,8560081975006121230376),(243,108311694327940),(244,8560118009300832550952),(245,8560118009300698333224),(246,1144053407936053374),(247,139103255052384),(248,32038895677780574146494492),(250,5152286703870597840405918261608585),(252,1567305453124837404),(253,31435797989182994966487072),(254,15638011944),(255,1139514613868953628),(256,1035945025773289572),(260,9798992004),(261,3557138452),(263,139103523487844),(265,1144031961552789569),(266,9335092958719869878472),(267,1098981675520647220),(269,628938527542097742421432213557),(271,314468809648945633144055562258),(273,262463237744544753136515080196),(275,465521069196382937781298036788),(276,14362574876),(277,17047494763),(278,117654187327552),(279,138553902006377),(280,9335092958719668576469),(281,262463238002821688166518407172),(282,1139528367697559616),(283,2089172),(286,67707668218695688320106549),(288,15436791910),(291,3911178174616077434921),(292,486444291267928137),(293,11879702568),(294,126452293746774),(295,262474118076943804446558969862),(296,12953460776),(297,11879456808),(298,16912466006),(301,584377824689692690899568074804),(302,1044945627757707304),(303,126450682822708),(304,609136323244053498928696819752),(305,569517405656399477131512127541),(306,1026879545892315177),(309,46733271146501),(312,105561572687936),(313,101709120962600),(314,103916265316404),(315,846777896022474804),(316,1176501089039917271056484411686916),(317,1130506872912248884),(318,123153758814294),(319,9002857882567748780084),(320,32040076413534073967386652),(321,1918632535846205571076),(324,8456593494),(326,8523427204579470598241),(327,1753195),(328,12415565864),(329,12953526312),(330,864746109674258496),(331,14362869824),(332,1040449725718405255),(333,16980549684),(334,69823350874157),(340,139103053717710),(343,1062975419294580776),(344,572024227247915061),(345,16443416628),(346,2150175606465101724096830399414301),(348,139100906020916),(349,16443547700),(350,33551455035463848864268334),(351,69823350833181),(352,959370087072415796),(353,1040451924875878495),(354,69275675705408),(355,8523235366),(356,139100905775156),(357,1040453574143320214),(358,7416455896730692649013),(359,8486168862733049167944),(361,125352782102614),(362,35738289020960),(363,118211795779636),(366,499957289911304245),(367,117661972889672),(369,5838954549),(370,2576128482901691196567571035996166),(371,8523595835),(373,139102583947390),(375,1139536614974365860),(380,139102583849032),(381,1139479981400424520),(383,1022420481855488052),(384,1022418281489924148),(385,959372835851313302),(386,1139527817807241268),(387,109959619199048),(388,626471412470813048267707555908),(389,85770363387932),(390,1031448024156020882),(391,611612505554079163135789662260),(392,1139548706783264820),(393,905324690909732916),(394,4362485798),(395,15638241320),(396,14228111444),(402,122407650382620728362549280),(403,468425493705203782),(404,139102448779348),(406,262473514794769751731304177668),(407,572013781887393833),(408,574471886118063669007902376032),(410,8597137613633330126980),(413,14362083414),(414,118207835955252),(415,1139534415213010996),(416,1031442526463107124),(418,959367887646392372),(419,1026937276964839556),(422,968391031362986036),(423,127008023060625),(424,120960709206068),(426,144296839433669864773165352837227412168722),(427,7933000780483373375529),(428,12027664488512367419398),(429,16979329088),(436,3837377681477190885412),(438,32038969428721474224758790),(439,1040453574143418566),(442,1098979475155214388),(443,954848892909838389),(447,1144040764491153513),(452,128108608430120),(453,1139511871801630772),(454,436899746289295377),(455,1139527816062410804),(456,8560118003803140194344),(457,14647097636781151133702),(458,1040449725516660871),(459,15053020595190753755202),(461,117653516058676),(462,8560320698774203703348),(465,959370087072161844),(467,16980295776),(468,16979574880),(471,172881056634397473912851360449038502928413),(473,468430992672440327),(474,7859159749997756579892),(475,9335178535360335151292),(476,114362699792424),(478,959367885767090216),(481,544758000333995134207485255828),(483,19275834343267866352692088810019938310),(485,117660697215062),(486,74357424376964631934189702),(488,846777893941313576),(489,15034138720),(492,69827176546369),(496,15033172055),(504,101553347930352102320373776),(515,1182081066944954317904660119170084953718407174),(520,6308945939),(532,50583239688212),(539,4161183766),(542,69822545518633),(548,122060220711062),(559,139653010940109),(561,76775866352537745550262422),(579,9335151509363181977757),(588,17046683735),(591,436899197472735261),(601,436895898267099168),(610,76775866312002599587446910),(629,15101067328),(631,139103724937380),(643,1823994134176776196),(646,1843264),(649,17047404670),(651,1144000075715321916),(663,35738288988177),(669,1008924524165496928),(682,58830784634918),(687,14905446628854698606621),(712,108314244595845),(718,1139532216055480416),(728,990895282651799685),(741,135254360244371),(789,76774648804329548205760565),(790,1751958533056086060),(791,1787965337157812228),(793,1769972931565568044),(796,3350793),(809,1783483730447679532),(811,1819512527466643500),(812,138551350714421),(816,69825297096763),(818,905311496569012357),(821,3318087),(823,14942340130748496445506),(825,14610298737421724516418),(826,382841706011574301),(827,3318097),(832,1139536613296603300),(837,2072663),(839,4026966052),(864,69823350874141),(865,4422080338314117699579800034803847),(876,901251784397691971129102073876),(878,60480052568102),(882,1144032512986611838),(903,8560329651540653170750),(905,46732801286149),(922,127008694149255),(936,125357748199465),(940,139102583783488),(941,436895897461628957),(948,5839003698),(952,8523538485),(989,418870503634346005),(998,4362567709),(1000,69825297276990),(1004,4026966036),(1006,8523595798),(1008,5838979125),(1015,1143996227424780340),(1018,64987179143083960426365063),(1022,1040449725517078678),(1023,3557064724),(1028,69827176415297),(1029,1035953273654026336),(1031,9335178535359059820653),(1036,1040449725718405270),(1038,1044947826982305928),(1042,88521222914112),(1045,69825498669118),(1058,69823350849574),(1065,14905446628856040955950),(1066,63775701377060),(1069,4161183782),(1071,69823350874150),(1074,8523825246),(1076,8412616123095850721344),(1077,454914145604223049),(1084,382843355278901268),(1091,436900846605959197),(1092,122602056810528),(1098,139102516822173),(1100,4362510374),(1101,1144000075715584033),(1102,1040453574143418518),(1109,3837377677628094578708),(1113,314470321470415540720478142508),(1119,101165808402565),(1120,117107921231941),(1123,126457259827241),(1136,9335151509363249086587),(1138,69823350931488),(1144,9371972920119111884869),(1146,1144039663100477545),(1153,139644487000149),(1155,4362510365),(1158,1139538264443338916),(1159,121504558489632),(1161,56631627472937),(1162,53332421550112),(1166,522470889196527684),(1167,572010485097168925),(1168,572010485097603104),(1169,32038784983802034472189980),(1170,1071983720276877513),(1174,468430992873930793),(1175,8523726945),(1181,8523227183),(1183,1099008066954502308),(1184,8523620411),(1185,486445941139210276),(1186,53331616145440),(1187,15089819494550180372486),(1189,70126110207819738898407560),(1191,1040453574143393993),(1194,4021795574921199894572),(1195,4021795574921199894577),(1196,1918587496001439842308),(1201,3837386693622905561120),(1203,3837386691975785865248),(1207,53332622835729),(1209,17046528094),(1217,468430992873545735),(1227,119687567288493310613225538),(1228,55528894308372),(1229,6789108966739917545608),(1231,623995532539951397781544075412),(1234,571992889958408224),(1235,9335151509363249086651),(1237,1040453574143418569),(1239,1040449725382860936),(1240,73752887671172173986431108),(1243,56628070391816),(1251,69825297104934),(1254,70126110207819738898301060),(1256,70126110207823587592184006),(1258,468430989316923428),(1261,1144037465621504206),(1263,1108007568553951303),(1266,56629211316271),(1269,139102516387987),(1272,436900846606229533),(1284,572010484694515741),(1285,122604069830694),(1286,101165808386183),(1287,14905446628856040898589),(1291,1108003720128938134),(1293,35738289086493),(1301,1040457422434017446),(1304,69825498677277),(1318,1108003719927685270),(1320,1144053400016183349),(1327,122060220784775),(1329,6510092336),(1333,53332622811168),(1336,139102651064477),(1340,436891499951816733),(1342,617050326306177060),(1345,35737282355232),(1350,69823350874134),(1352,127008023060627),(1354,114905475432480),(1356,1139534415213011092),(1362,1040471),(1366,120960574849181),(1377,1026930679089012800),(1379,1144040762612105321),(1383,454899300049502253),(1385,119860794826885),(1386,4362469405),(1387,120960574890117),(1394,12013199425),(1398,56629010014249),(1402,15089914069593136472110),(1406,8523259926),(1409,1044949476249747601),(1422,6510092348),(1424,12684369985),(1434,69825901010985),(1440,10133946421),(1442,4279937393165282484265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2514047c2250579 0x52c42d882b08ee 0x1dd4176892f1462 0x3620c5c0510006) (w 0x23c42d41918c46 0x251453c82ed125e 0xc48f81910f02 0xa4c028804f013a)) (q (w 0x364037818b0252 0x1be284813f02c2 0x1bc03e86230f3d 0x7b2037c16101b2) (w 0x4341478235012e 0x142402882370006 0x3dc3a4407d80de 0x142403782370f8a))) (q (q (w 0x3c424e87dc811f 0x2b4c20c87fd129e 0x20c4e6881d13a2 0x841c48361036e) (w 0x1424028806f00fa 0x188c086407d811e 0x7aa047c06f00fa 0x9744e6803704a2)) (q (w 0x6dc041838906c2 0x1f4149808f0042 0x146037850900a2 0x1ef2037c68b0cb1) (w 0x63c3c0407d80a2 0xf4a047c68b00fa 0x1bc047809d8c4e 0x1e7c30a87a0811f)))) (q (q (q (w 0x1f2047c08f01b3 0x274037407d8d16 0x127c5358354813b 0x129c0c0814b0822) (w 0x27414781e10daa 0x1bc149802d00fa 0x23c04182590d16 0x2b3c00180c2805b)) (q (w 0xa84184406f84b2 0x54416c85ab05ee 0x22545568409063e 0x176c0378229092a) (w 0x107c39d879f05f6 0x13841d9879b06e2 0x23c03a82d30a4e 0xb412682590ba2))) (q (q (w 0xb601683cb00a2 0x1e6c01d406f954a 0x27ac05981e680fb 0xec3ca81ab02ea) (w 0xa8c32981c7003e 0x2a340208229019a 0x1cec16d86c1053a 0x176c3cd841f0006)) (q (w 0xb412c811d0f3e 0x188c028806f0f32 0xf4a016c06f0f3e 0x54c3c981af1206) (w 0x1be5528051005a 0x54c037807d0f41 0x1bc19d8051005a 0x23e311823480df))))) (q (q (q (q (w 0xb6016806f021a 0x55408589830a0d 0xbf416882050cae 0xc2c0ab8007017a) (w 0x1f14001825514e2 0x943df825913ca 0x9c431588550fb2 0x1744028802b0826)) (q (w 0x952003c02d0872 0x2ec003827d1532 0x104c138862b0fb2 0x1e016802b0872) (w 0xdb433981850c5d 0x1042b988b301e6 0x25043ee891f14d6 0x46c17684ad125e))) (q (q (w 0x4743a38a710d7e 0xc3a0874304b2 0x4b40038051005a 0x1cf2012c0070006) (w 0x57c1e1406f89d6 0x188405286d50206 0x33415080d700a6 0xb6c3608a8d0082)) (q (w 0xb4209841f04b2 0x1e003802500de 0x9c064817910f1 0x214c0fe850703ca) (w 0xbdc11c81a301e6 0x54444c82870082 0x20c00182d914c6 0x1efc12c89e50f8a)))) (q (q (q (w 0x1e4c028802d0056 0xb4010802b00fe 0x51c5354025800e 0x2ec4a382cd072e) (w 0x10c2b9818701e2 0x250414380411056 0xc17684ad125e 0x1c39c87430042)) (q (w 0x1d043a48259021e 0x144016802b004a 0xee406781b2804b 0x57c1ff82cd0cca) (w 0x1eac021c02d0daa 0x8e41298028813b 0x1884014c1fd03ca 0x274194821f02f2))) (q (q (w 0x1b0404380070106 0x940238259021e 0x217c0d180f10872 0x2760168a8d01e6) (w 0xde42d0850f07b1 0x141c0138023084e 0xc2e8885304d2 0x17bc0a68278814b)) (q (w 0xac413588e505ea 0x1e0410f80a50167 0x217c14e80870f22 0x10e40238259021e) (w 0x2a3407982db0082 0xa7405940bd805a 0x2a3407982db0082 0x30e31087768167)))))) (q (q (q (q (q (w 0x10442f80b3014a 0x2a34079821f05b6 0x11c12c810f010e 0x2f4194802d0872) (w 0x1bc0128007013a 0x940744007804a 0x1e0168439000e 0x8bc02180ff0619)) (q (w 0xb400380510f56 0x10415083c6804b 0xcc4243829d151a 0x1b2c2ec85670122) (w 0x14400185d11016 0x149c16d82590a4a 0x20c0168439008e 0x1fc00380250c42))) (q (q (w 0x940618780804b 0x10e403f80470a56 0x963608007005a 0x1d0417682dd125d) (w 0x943a3835b00a2 0x2c842434025800e 0x17642b386750616 0x964016843904aa)) (q (w 0x2440e2801101d2 0x2b1c03a80830f26 0x1c012827106fe 0xb4015843900a2) (w 0xbb402d885a800f 0x267a012c0830526 0x10c405c84610c46 0xf3410485ad0b7a)))) (q (q (q (w 0xa1c07883bd0606 0x131c12c805105da 0x13c04582930826 0x1c012802d0042) (w 0x10e431182548043 0x860108007005a 0x9636586250da9 0xb6178850d0f55)) (q (w 0x1e00380210c46 0x1c35f832f0d9d 0xaac02f82948043 0x843ec80070006) (w 0x107c03a80df04ca 0x10605d8371000e 0xf8c1c383350705 0x112424e845f09ae))) (q (q (w 0xac06780db0366 0x6fc08c8147022e 0x50c39c4043800e 0x1d0c013832c808f) (w 0x248426c84290952 0x5423a88870eb6 0x1040218021008e 0x2ec08c814706e2)) (q (w 0x5600381bf022e 0x1efc3e2820b048d 0x45c05d802b002a 0x10a00ac007037e) (w 0x2a541c140219032 0x45c01080ef0b22 0x1c0df8119028e 0x12741b08a911032))))) (q (q (q (q (w 0x276a00ac0150596 0xcdc56b838307aa 0x9c2010c3611356 0x7c57e87c5034a) (w 0x3c407f81010412 0xac21c8003002a 0x1d0200ac0070ba2 0x9e003807f166a)) (q (w 0x1ec03882091522 0x5c35c4041802a 0x2a4402087bf04e2 0x20403d80710412) (w 0xac21c801500ba 0xe4c4cc4015800e 0xa8c3d187870ca6 0x1e945a28a2b1032))) (q (q (w 0xb6c0b181a3034e 0xa7442f843d065e 0x5413e873d0f4e 0x1c2e884390006) (w 0x13544608378802b 0x12741a4805d028e 0x227450b8117022a 0x104c07d808b0bd2)) (q (w 0x6fc03f873702c6 0x5e00a8027000e 0x5c04f80570e71 0x2c7200bc0150006) (w 0x9c411e84130c56 0x540158439002e 0x7e40d08280802b 0x103c056816f084e)))) (q (q (q (w 0x1c4c1c981451332 0x2bd432987870d06 0x69c5a282a301ae 0x10f419782db0d82) (w 0x1e9c12c829d10be 0x10e4001827d0e7a 0x5600a80070ba2 0x82400f8a8d026d)) (q (w 0x45450680f101fe 0x1c00185d1037e 0x5e00a815f0056 0x1884003803f0d6d) (w 0x57c0df811900d6 0x36c00382090202 0x5e00a8017019e 0x4ac0bf816d0229))) (q (q (w 0x1b04170852f034a 0x2d0400385d10006 0x1c04381bf05c2 0x241c1854027802a) (w 0x5e00b8439004e 0x1ffc24e866102d1 0x22fc05d814f0fb2 0x3c40798741022a)) (q (w 0xbb40bb828715da 0x1d0c00181bf04b2 0x1c01580170e92 0x5400b84c7104a) (w 0x17bc153811e802b 0xa1c04c80f302d2 0xc12c82ed02ee 0x1d243a18027800e))))))) (q (q (q (q (q (q (w 0x5c00a86bf0056 0x1c40258356802b 0x25a00bc007009a 0x1063d287bf0f72) (w 0xe1c1ea84630bd2 0xac00183630892 0x404003852d0a4a 0x2dc2314043802e)) (q (w 0x231c3a885e906d6 0x40401580070086 0xe5410088c68087 0x1c29685330826) (w 0x57c02140478202 0x46408b804706ee 0x1ef200bc101002e 0x102021c0070a5a))) (q (q (w 0x25c3d140418006 0xe1419c82d30f62 0x10e4001804106c2 0x14b429985250056) (w 0x25a023c015000e 0x12e3bb83070efa 0x14dc21c8003008e 0x102023c007002a)) (q (w 0xac03d82091522 0xc02580070a5a 0x13600385370872 0x822027c6210f01) (w 0x12a028c07b1522 0x1340208047012a 0x14dc01584390006 0x1c0df80170a5a)))) (q (q (q (w 0x6404a4041802a 0x14b408880428033 0x14400c4043800e 0x1042638043009e) (w 0x6fc00b85370a4a 0x1d2200bc015000e 0x14cc39f802b051a 0x2d439e852d0e82)) (q (w 0x1c00a85370e6e 0x25bc35c4015802e 0x2cd43d240178056 0x78a00cc00704fa) (w 0xac00380150c46 0x10e01386ce8083 0xd1a023cb35000d 0x117c1ed8067124a))) (q (q (w 0x40414c814f08c6 0x12e1b085e90016 0x17a40e5816308c5 0x2a44104802106c2) (w 0x104015804b00a2 0x2b4c16180168043 0x1eb44d783e30806 0x12c02882090042)) (q (w 0x5e01580411522 0x1894003802b03c5 0x822010c015002e 0xffc5488735031a) (w 0x10a00bc0170042 0x104c44a80470f72 0x1c59a82628043 0x189400c8021002e))))) (q (q (q (q (w 0xac00a843903c6 0x5ec1b64019800e 0xc2c0bb824705d2 0x95410d8aed14e2) (w 0x643e282c50f7e 0x5417884390006 0x964003802b002e 0x22740fa81128033)) (q (w 0x3ec04585e9149a 0x9c36a40218826 0x5744b984310bb6 0x2274010849d13b6) (w 0xac00b8015149a 0x104c07d808b0bd2 0x131c0b180218032 0xdbc44d88888083))) (q (q (w 0x10c423582a906ce 0x10412a8a710bb6 0x3ec045802b0872 0x92020c0190826) (w 0x1224013808500ee 0x8ac00881130062 0x8425c81650c4a 0xac00b8a4d113a)) (q (w 0x3ec04585e9000e 0xbc416280190826 0x58c0208439002a 0x541788439058a) (w 0x101c06640118082 0x25040c3843701e6 0x96401382ed02ee 0x1e3400cc007087a)))) (q (q (q (w 0x54178821b013e 0x46008802b002e 0x52010c02d0029 0x4600880210c46) (w 0x14dc00b80ab0029 0x62008c0070022 0xa5a00ac003012e 0xec3d040178022)) (q (w 0x7ba00cc0110c2a 0x8a42ed80190356 0xb643b48a1b0f3e 0x5c12c8011051e) (w 0x5200bc007037e 0x56008828f083e 0x1a3c3ff80d3080d 0x129c174841102d6))) (q (q (w 0xc2e887e105c6 0x964008828f000e 0x440bb801500aa 0xbc412c841f000e) (w 0x1dc41164015802e 0x126200cc01105e2 0xf4c11680190c3e 0x4400b82f1002a)) (q (w 0xc04b808e802b 0x4340f6828f07a6 0x5e00a82370022 0x43452880110675) (w 0x5411b8017098e 0x1f41e940158022 0xbe403a820e802f 0x5429985370022)))))) (q (q (q (q (q (w 0x14cc29b812f000e 0x88a00cc007002a 0x67442d84370406 0x1c4c17689410672) (w 0xc3c281c309de 0x542968241051e 0x4400c810d05d6 0x80c0f84021800e)) (q (w 0xce40ce80f501a6 0xb9c05782db05ca 0x3f40e184ef0822 0x10f401084a50e1e) (w 0xa3c29280030ba2 0x1c00a852d0482 0x4400c810d05d6 0x4408683a704b2))) (q (q (w 0x14dc16f40218032 0x4400c8007002a 0x84107810c804b 0x6400380150a66) (w 0x2432003c0250022 0x65418b82910602 0xb6c0024011800e 0x3b200ac6cf000b)) (q (w 0x107c167801985b6 0xeba010c00701ca 0x21c48f8033141e 0x8426c83eb134a) (w 0x29c4001801502ae 0xd4415483c508d6 0xed200ac007001a 0x1b9452685bd0c02)))) (q (q (q (w 0x39420f8015039a 0x341a882a90826 0x1d2200ac0070056 0x8c40088015018e) (w 0xd0404980e509d2 0xd44241846b14e2 0x46003802b001a 0xa4401781070279)) (q (w 0x104c03a80e5032a 0x1e9200ac0070682 0x1cf43d68021800a 0x120c19f82310022) (w 0xd4415480150056 0x460038093001a 0x3ec1b385cb0411 0xa3c01d40158bd2))) (q (q (w 0x1a2c04987590676 0x3640038011001a 0x1c008800d0d16 0x96003800c8023) (w 0xb2418285c90769 0x122013c00701d6 0x1c049402d800e 0xc6125800e805f)) (q (w 0x82201dc0070521 0xd4125800f01a2 0xbfc18081390572 0x6542b3890d055e) (w 0x75a007c007062e 0xe440de806d02ce 0x6540db808300b2 0xd600381d3062e))))) (q (q (q (q (w 0x10610480790379 0x1c01d800f0019 0xe740258208801f 0x1c2a284e51522) (w 0x11e29689d48087 0x663c980190f15 0x66c0d681230989 0x9fc2db85bf0b82)) (q (w 0x37416480a30c06 0x4415d846b0242 0x145a024c0070ace 0x159c12d82a10592) (w 0x762026c0070a8a 0x2c0c046859506c6 0x17435c80910806 0x11c0e482390486))) (q (q (w 0x1340bc81990336 0x93429681a90092 0x159c0088019025a 0x1c26380430a8a) (w 0x4402240198006 0x55c019855e8093 0x9fc12b83148067 0x1c15d80dd0592)) (q (w 0x55c192855e809b 0x6a43e2804d0dae 0x18c119404d860e 0x5e402380610392) (w 0x14dc3e281a9009a 0x269c09a404f860e 0x42c0827500a3 0xaec10a80cb09de)))) (q (q (q (w 0x600385670022 0x124096804f0499 0x6600180190002 0x56c30185b7014d) (w 0x3c00c80248093 0x113200cc011046e 0xce410481b30202 0xbbc34085b90b8a)) (q (w 0x13e00382bb06ea 0x100c06881b3070d 0x90c02e86b9022e 0x1402381c90dca) (w 0x15e003852d0352 0x1663dc80970499 0x13c0bc819b00ae 0x8dc0218545004a))) (q (q (w 0xc00384c70022 0x15e2aa8096809f 0x8dc02281a9009a 0xcc367404d8022) (w 0x1343dc824d0ef6 0x159c15d893f0716 0x266c35c4033800e 0x95c10488450202)) (q (w 0x1c06e81cf01aa 0x15e0d48056809b 0x18c28380a90159 0x15c090830700c2) (w 0x90c0a0805d009a 0x6a402385550392 0x1644638237008a 0x160409c8050808b)))))))) (q (q (q (q (q (q (q (w 0x66c02282150196 0x159c01981790332 0x4400182bb004a 0x3c00c8007009e) (w 0x8dc04b87a08033 0xc00880190f36 0x1c04980348033 0xce0038273098e)) (q (w 0x4e415c80310081 0x9448682ff06ea 0xaec019830f04c2 0xc5c13981950022) (w 0x24c1384031800e 0xc40164033800e 0x5e453e8132805b 0x121c2df827f035a))) (q (q (w 0x1afc30180a301ba 0xaec235847503fe 0x24c39c85670a8a 0x4ca018c0070022) (w 0x5e40e4805d0122 0x7fc35f825b090e 0x1ce42b385450576 0xc451880070022)) (q (w 0x10c3a0852d0352 0x4411b84c70126 0xc60198025000e 0x1a9c024815b024d) (w 0x1d040d481c900ca 0xc4413f800102f2 0x28c06e84870bee 0x11d40ff86bf0c06)))) (q (q (q (w 0x1ce42b382bb08d6 0x1c04987370022 0x95c0d482c6806b 0xaec49f827f0e82) (w 0x1afc06e81ff0ace 0xa0a020c0070126 0x1840e480a100c6 0xeda022c0070352)) (q (w 0x40dc821504f6 0x1040bc80450e82 0xaec0ff86bf01ba 0x1cdc00887390ace) (w 0x1c01a80930e86 0x14dc01a81591462 0x24c39c87370b9e 0xcc0168031004a))) (q (q (w 0xe6a000c0070022 0x600c8001000e 0x4421c868b0219 0x188400640018002) (w 0x440008787001b 0x1c0064019800e 0xb6003827e801b 0x342018c00704ed)) (q (w 0x1c0704033800e 0x106003829a806b 0xaea022c0070565 0x1c1644049800e) (w 0x13e0038272809b 0x4e2028c00705ad 0x1c1134057800e 0x16e003892280b3))))) (q (q (q (q (w 0xcf202ec0070625 0x1c1a2405f800e 0x18e003834c80c3 0x2562032c00706a1) (w 0x1c1c54067800e 0x1b600387ee80d7 0xe8a037c0070581 0x1c0724075800e)) (q (w 0x76003801c80ef 0xcfa03cc007071d 0x1c06e407b800e 0x206003821680fb) (w 0x64a042c00704f5 0x1c0654087800e 0x23600383d08117 0x38a047c00704bd))) (q (q (w 0x282c00d4007800e 0xcec29682ed0037 0x6a400c80b10002 0x41d4400f801e) (w 0x2382007c00f004a 0x15c42c0860900ae 0x1242b3808b042a 0x10c16d80250022)) (q (w 0xbc39e823704fa 0x443d283d307c2 0x6006800f0002 0x182a007c1c70209) (w 0x6a008c5ed08a6 0x8dc3d040198352 0x10e1f0827c8037 0x432024c0970f0d)))) (q (q (q (w 0x7cc361405785d6 0x1fd40b381bb0182 0x72038c1df00e2 0x4940fb829f033e) (w 0x76000806500be 0x40452f83dd00e1 0x18c1fa801d0412 0xb2003c00700ee)) (q (w 0x2c1e685bd0c02 0x1c4d88051006e 0x104c03284830552 0x1e000804500ee) (w 0x92005c07303d1 0x19201bc065092a 0xde01b811b121e 0xc01b81090e75))) (q (q (w 0x1e9400f8014806f 0xb6c3d38005001e 0x71404689b0800b 0x24ec32980050076) (w 0x2b5415082ad054a 0x29c42ce86cb0f9a 0x104c03b8065004a 0xdc3ca873d0f4e)) (q (w 0x160008003008a 0x143c680490e71 0x6cc4e640058006 0x20c01d808d0102) (w 0xde0fe80158002 0xcc01a81b31295 0x40fe8083022e 0x21c0d180288067)))))) (q (q (q (q (q (w 0xcc078853b0516 0x250a014c03b0106 0x2140bc846b101e 0x1f4026806b00b2) (w 0x1eec36c40338082 0x18b402c868908f2 0x24ec10382a1054a 0xcc36582bf0f9a)) (q (w 0xa43bb8323004a 0x1e9c3d1841f0076 0x8201ac00105b6 0x17244ef4021869e) (w 0x77401683270b7a 0x22424e84b7033e 0xc242d8813b1012 0x10416d846b0022))) (q (q (w 0x40ad804d00fa 0x60c0bb80668023 0x10a40b885a9081e 0x1e9c36580110846) (w 0x173c16d852f0d62 0x401287a30646 0x3140c188aa8023 0x8fc1528653001e)) (q (w 0x4415f87cd1276 0x14bc35880210eee 0x1e9c3d18003006a 0x1dda008c00105b6) (w 0x4429885330052 0x416d87a3083e 0x7ea008c00500fe 0x26c0f5402188e6)))) (q (q (q (w 0x21c03587468053 0x45c08080ff0412 0xb6027807d0106 0x2b0c43480330049) (w 0x439f804f005a 0x23c0d181b0805b 0x271c00c857101e2 0x14cc176892f0fba)) (q (w 0x219200cc0010e7e 0xd6020846b0612 0xda410681db0fa1 0x92443584d102b2) (w 0x2474012804d006a 0x1d0c00c873710d2 0xb429985d30e7a 0xc25680010e7e))) (q (q (w 0x6600880050e7a 0x1afc39e811b1411 0x1600280110032 0x1600280170e75) (w 0x1dc10480870061 0xbc002401180ea 0x1a2c3a34005954a 0x410787b4802f)) (q (w 0x9431080048033 0x108c0988426800b 0x1edc0158018805b 0x1b7200cc0050002) (w 0x2a01ac00503a2 0x251415a400b83fa 0x68c0058307071a 0x19743488245006a))))) (q (q (q (q (w 0x298c4b182390c66 0xa8415282ad00ea 0xa24293830b0f9a 0x2e0a880050006) (w 0x1e4005862104f9 0x1a2c00280190076 0xdc478400b804a 0x24544aa82a10026)) (q (w 0x844b382d505ee 0xc310804302a2 0x15c012804109c2 0xb6400c8527046e) (w 0x4002800b0632 0xc459080428007 0xc640e6806d00f6 0x2e002803b0f42))) (q (q (w 0x21c02e804d0051 0xd841c389cd002a 0x10407c80830712 0xe412740138002) (w 0x16a41048015850a 0xa84152802d0102 0x5243e68ad505aa 0xa84046401985b2)) (q (w 0xcc18587cd0032 0x107c00988f511e2 0x1f1417880410016 0x1edc2e680030f7e) (w 0x4002803b0f42 0x182005c0050f92 0xec18c81cd15ca 0x2e00580b1000a)))) (q (q (q (w 0x1bc00882570029 0x298c16a82a1054a 0x10c0ab82d90f9a 0xa2403c830b0c42) (w 0x2c11b803b0006 0x2c015879f000a 0xc34580248007 0x2e01787488007)) (q (w 0x5a008c0050006 0xac02a802f0006 0xe00280030022 0x1b94104804b000d) (w 0x9c3d08063003a 0x14001802f0d16 0x1e0c3c981cd004a 0x18540124007800a))) (q (q (w 0xc62003c0070023 0x14c2894013800a 0x5600280070f06 0x4c00a861b000d) (w 0x3c1f58996800f 0x5cc16a84d909aa 0x11ac00f82d902a2 0xdc420980651362)) (q (w 0xc3b787c5008a 0xa007c001000a 0x3c10940139506 0x1403680050f5a) (w 0x4400380050016 0x1e00680050632 0x19ac31c80690311 0x8c01e83590cda))))))) (q (q (q (w 0x5f44db892d1226 0x173414481a9008e 0x4002800305a6 0x3620f80068017) (w 0x1ae402d81d5017d 0xfc17b82d50026 0xc2c03e82d902a2 0x1edc29980090f8a)) (q (w 0x40038003000a 0xc7c073824c801f 0x19bc121891d0016 0x19dc1f183c907e2) (w 0x55c2af84d90042 0x242e9847513e2 0x1c00283710a66 0x1dbc3e2800f0006))) (q (q (w 0x2e00080050f6e 0x5044ab81c11285 0xc9453189450966 0x1f14003800302a2) (w 0x23c448e87830ede 0x14cc2e987490016 0xc00380050f6e 0x2400d827d0002)) (w 0x3400387b70a66 0x60008003000a 0x400286210f91 0x17800d046e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h60 h62 h64 h76 h91 h108 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 (R Z1075 u69 69) 85),Z2055,(R u128 Z3200 128)⟩,⟨(R u76 Z185 76),Z1340,Z2359,Z3746⟩,⟨(R u76 Z547 76),(R u128 Z1636 128),Z2590,Z4019⟩,⟨Z898,(R Z1865 u108 108),(R u120 Z2839 120),(R Z4112 u62 62)⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1140 21),Z2135,(R u128 (R u120 Z3304 120) 128)⟩,⟨Z402,Z1500,Z2385,Z3896⟩,⟨(R Z643 u5 5),Z1723,Z2645,Z4039⟩,⟨Z934,(R u101 Z1894 101),(R u57 Z2924 57),Z4132⟩⟩,⟨⟨(R u1 Z102 1),Z1196,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3488⟩,⟨Z469,Z1539,Z2425,Z3947⟩,⟨(R u15 Z743 15),Z1758,(R u120 Z2680 120),Z4072⟩,⟨Z990,(R u101 Z1937 101),(R u121 Z2940 121),(R Z4158 u62 62)⟩⟩,⟨⟨Z151,(R u121 Z1268 121),(R u101 Z2311 101),Z3602⟩,⟨(R u76 Z499 76),(R u15 Z1563 15),(R u57 Z2490 57),Z3989⟩,⟨(R u76 Z820 76),Z1799,Z2753,Z4090⟩,⟨Z1036,Z2009,(R u121 Z2981 121),Z1036⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1080 21),Z2064,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z287,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2366,Z3810⟩,⟨(R u76 Z594 76),(R u128 Z1648 128),Z2594,Z4024⟩,⟨Z903,(R Z1870 u108 108),(R u128 (R u120 Z2887 120) 128),Z4116⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1144 21),(R (R Z2143 u44 44) u170 170),Z3317⟩,⟨(R u1 Z408 1),Z1511,Z2390,Z3904⟩,⟨Z671,Z1729,Z2651,Z4043⟩,⟨(R u27 Z945 27),(R u101 Z1901 101),(R u57 Z2928 57),Z4136⟩⟩,⟨⟨(R u65 Z116 65),Z1213,(R Z2218 u108 108),Z3500⟩,⟨Z479,Z1545,Z2437,Z3951⟩,⟨(R u15 Z780 15),Z1765,Z2689,Z4078⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1960 37),(R u121 Z2944 121),(R Z4167 u62 62)⟩⟩,⟨⟨(R Z163 u12 12),Z1305,Z2325,Z3645⟩,⟨Z503,(R u27 (R u15 Z1570 15) 27),Z2541,Z3996⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R u120 Z2791 120),Z4094⟩,⟨Z1040,Z2020,(R u121 Z3039 121),Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1107 85),(R u57 Z2080 57),(R u128 Z3247 128)⟩,⟨(R Z323 u5 5),(R u76 Z1434 76),Z2372,Z3820⟩,⟨(R u76 Z612 76),(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u59 59) u179 179),Z4028⟩,⟨Z922,(R u37 Z1879 37),(R u120 Z2901 120),(R Z4122 u62 62)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),(R Z2166 u108 108),Z3322⟩,⟨(R u65 Z437 65),(R Z1524 u62 62),(R u15 Z2398 15),Z3909⟩,⟨Z690,Z1750,(R u60 Z2661 60),Z4049⟩,⟨Z959,(R u37 Z1907 37),(R u121 Z2932 121),Z4142⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1226 120),Z2222,Z3519⟩,⟨(R u76 Z488 76),(R u27 Z1554 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3955⟩,⟨(R u15 Z787 15),Z1774,(R u37 (R u21 Z2710 21) 37),Z4082⟩,⟨Z1017,(R u37 Z1972 37),(R u60 (R u57 Z2950 57) 60),Z1017⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1312 u28 28) u154 154),Z2336,Z3663⟩,⟨Z512,Z1606,(R Z2565 u178 178),Z4004⟩,⟨(R u85 (R u65 Z862 65) 85),Z1818,Z2806,Z4102⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2034 u56 56),(R Z3129 u62 62),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1130 21),(R u121 Z2102 121),(R u128 Z3294 128)⟩,⟨Z363,(R u21 Z1452 21),Z2377,Z3866⟩,⟨(R (R u76 Z616 76) u108 108),(R u101 (R u65 Z1698 65) 101),Z2641,Z4035⟩,⟨Z927,(R u101 Z1889 101),(R u57 Z2916 57),Z4126⟩⟩,⟨⟨Z88,Z1182,Z2170,Z3359⟩,⟨Z455,Z1533,Z2409,Z3917⟩,⟨Z720,Z1754,(R u120 Z2674 120),Z4068⟩,⟨(R Z983 u91 91),(R u101 Z1932 101),(R u121 Z2936 121),Z4148⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1239 27) 57),(R u37 Z2287 37),Z3525⟩,⟨Z495,(R u27 (R u15 Z1559 15) 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3982⟩,⟨Z797,Z1787,(R u101 (R u85 Z2736 85) 101),Z4086⟩,⟨Z1026,(R u101 Z1996 101),(R u121 Z2977 121),Z1026⟩⟩,⟨⟨(R u76 Z181 76),Z1336,Z2347,Z3670⟩,⟨(R u15 Z530 15),(R (R Z1630 u64 64) u160 160),Z2583,(R Z4014 u62 62)⟩,⟨Z883,(R (R Z1842 u44 44) u164 164),(R Z2829 u56 56),Z4106⟩,⟨(R u85 Z1064 85),Z2048,(R u121 Z3143 121),(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1076,(R u120 Z2056 120),Z3209⟩,⟨(R u76 Z187 76),(R u27 Z1355 27),Z2361,Z3749⟩,⟨(R (R Z564 u79 79) u91 91),(R u128 Z1641 128),Z2591,Z4020⟩,⟨Z899,(R Z1866 u108 108),(R u120 Z2840 120),Z4113⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1141 21),(R (R Z2138 u44 44) u170 170),(R u128 (R u120 Z3305 120) 128)⟩,⟨Z404,Z1501,(R u15 Z2386 15),Z3899⟩,⟨Z651,Z1726,Z2646,Z4040⟩,⟨Z936,(R u101 Z1895 101),(R u57 Z2925 57),Z4133⟩⟩,⟨⟨(R u1 Z103 1),Z1199,(R (R Z2196 u59 59) u171 171),Z3491⟩,⟨Z476,Z1542,(R Z2430 u79 79),Z3948⟩,⟨(R (R u15 Z747 15) u143 143),Z1760,Z2683,Z4073⟩,⟨Z992,(R u101 Z1938 101),(R u121 Z2941 121),(R Z4159 u62 62)⟩⟩,⟨⟨Z157,(R u121 Z1271 121),(R u101 Z2313 101),Z3604⟩,⟨(R u76 Z500 76),(R u27 (R u15 Z1565 15) 27),Z2511,Z3991⟩,⟨(R u76 Z821 76),Z1800,(R (R Z2774 u56 56) u62 62),Z4091⟩,⟨Z1037,Z2011,(R u121 Z2982 121),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1081 21),(R u57 Z2067 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z288,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2367,Z3813⟩,⟨(R u76 Z596 76),(R u128 Z1652 128),Z2601,Z4025⟩,⟨Z906,(R u37 Z1873 37),(R u120 Z2888 120),Z4117⟩⟩,⟨⟨(R u65 Z63 65),(R Z1154 u151 151),Z2161,Z3318⟩,⟨(R u1 Z417 1),Z1512,(R u15 Z2391 15),Z3905⟩,⟨Z681,Z1732,(R u60 Z2655 60),Z4044⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u59 59) u185 185),(R Z4139 u62 62)⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1215 120),(R Z2219 u108 108),Z3505⟩,⟨(R Z480 u12 12),Z1546,Z2439,Z3952⟩,⟨(R u15 Z781 15),Z1770,(R u120 Z2692 120),Z4079⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1961 37),(R u121 Z2945 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1309 u28 28) u154 154),Z2329,Z3649⟩,⟨Z504,(R u27 Z1571 27),Z2551,Z3998⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R u120 Z2792 120),(R Z4099 u62 62)⟩,⟨Z1041,Z2022,Z3105,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1108 85),(R u121 Z2093 121),Z3263⟩,⟨Z333,(R u76 Z1437 76),Z2373,Z3823⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 (R u1 Z1677 1) 37),(R (R Z2616 u59 59) u179 179),Z4029⟩,⟨Z923,(R u37 Z1880 37),(R u128 (R u120 Z2903 120) 128),Z4123⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1168 85),(R Z2167 u108 108),Z3325⟩,⟨(R u65 Z440 65),(R Z1525 u62 62),(R u15 Z2400 15),Z3911⟩,⟨Z699,Z1751,(R u60 Z2662 60),Z4065⟩,⟨Z968,(R u37 Z1908 37),(R u121 Z2933 121),Z4143⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1227 120),(R u37 Z2278 37),Z3521⟩,⟨(R u76 Z489 76),(R u15 Z1556 15),(R (R Z2457 u44 44) u176 176),Z3956⟩,⟨Z791,Z1775,(R u37 (R u21 Z2716 21) 37),Z4083⟩,⟨Z1018,(R u101 Z1985 101),(R u57 Z2954 57),Z1018⟩⟩,⟨⟨Z177,(R (R Z1314 u28 28) u154 154),Z2340,Z3665⟩,⟨(R u27 (R u15 Z524 15) 27),Z1609,(R Z2566 u178 178),Z4007⟩,⟨(R u85 (R u65 Z868 65) 85),Z1831,Z2823,Z4103⟩,⟨(R u85 Z1060 85),Z2042,(R u121 Z3132 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1131 21),(R u121 Z2106 121),(R u128 (R u120 Z3298 120) 128)⟩,⟨Z399,(R u21 Z1456 21),Z2379,Z3868⟩,⟨(R (R u76 Z617 76) u108 108),(R u101 (R u65 Z1703 65) 101),Z2642,Z4036⟩,⟨Z929,(R u101 Z1890 101),(R u57 Z2917 57),Z4127⟩⟩,⟨⟨(R u1 Z91 1),Z1187,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3384⟩,⟨Z459,Z1536,Z2413,Z3942⟩,⟨Z723,Z1755,Z2676,Z4069⟩,⟨(R Z984 u91 91),(R u101 Z1933 101),(R u121 Z2937 121),Z4149⟩⟩,⟨⟨Z139,(R u57 Z1242 57),(R u37 Z2290 37),Z3545⟩,⟨(R u76 Z496 76),(R u27 Z1560 27),(R u128 Z2477 128),Z3984⟩,⟨(R u76 Z814 76),Z1788,(R u101 (R u85 Z2742 85) 101),Z4087⟩,⟨Z1027,(R u101 Z1998 101),(R u121 Z2978 121),Z1027⟩⟩,⟨⟨(R u76 Z182 76),Z1337,(R Z2353 u62 62),Z3689⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2586,Z4015⟩,⟨Z894,(R (R Z1843 u44 44) u164 164),(R Z2830 u56 56),Z4107⟩,⟨(R u85 Z1068 85),(R u120 Z2049 120),(R u121 Z3150 121),(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1077 21),(R u120 Z2057 120),Z3211⟩,⟨Z190,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2362,Z3756⟩,⟨(R u76 Z592 76),Z1646,Z2592,Z4021⟩,⟨Z900,(R Z1868 u108 108),Z2849,Z4114⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1142 21),(R (R Z2140 u44 44) u170 170),(R u128 Z3306 128)⟩,⟨Z405,Z1503,Z2388,Z3901⟩,⟨(R (R Z668 u69 69) u79 79),Z1727,Z2647,Z4041⟩,⟨(R u27 Z941 27),(R u101 Z1896 101),(R u57 Z2926 57),Z4134⟩⟩,⟨⟨(R u1 Z104 1),(R Z1205 u56 56),Z2214,Z3495⟩,⟨Z477,Z1543,(R Z2432 u79 79),Z3949⟩,⟨(R (R u15 Z748 15) u143 143),Z1761,(R u120 Z2685 120),Z4074⟩,⟨Z995,Z1958,(R u121 Z2942 121),Z4160⟩⟩,⟨⟨Z160,(R u121 Z1280 121),(R u101 Z2316 101),Z3613⟩,⟨(R u76 Z501 76),(R u27 Z1566 27),(R u121 Z2516 121),Z3992⟩,⟨(R u76 Z822 76),Z1801,(R (R Z2777 u56 56) u62 62),Z4092⟩,⟨Z1038,Z2016,(R u121 Z3036 121),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1083 21),(R u57 Z2070 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z298 u69 69),Z1431,Z2368,Z3816⟩,⟨(R u76 Z597 76),Z1659,Z2610,Z4026⟩,⟨Z908,(R u37 Z1874 37),(R u120 Z2889 120),Z4118⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1156 85),(R Z2164 u108 108),Z3319⟩,⟨(R Z429 u137 137),Z1514,(R u15 Z2392 15),Z3907⟩,⟨Z684,Z1735,(R u60 Z2656 60),Z4045⟩,⟨(R u27 Z954 27),Z1905,(R u121 Z2930 121),Z4140⟩⟩,⟨⟨(R u65 Z118 65),Z1219,(R Z2220 u108 108),Z3506⟩,⟨(R Z481 u12 12),Z1550,Z2444,Z3953⟩,⟨(R u15 Z785 15),Z1771,(R Z2697 u124 124),Z4080⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1969 37),(R u60 (R u57 Z2948 57) 60),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z174,(R (R Z1310 u28 28) u154 154),Z2330,Z3651⟩,⟨Z505,(R u27 (R u15 Z1572 15) 27),(R Z2562 u178 178),Z4000⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,(R u120 Z2793 120),(R Z4100 u62 62)⟩,⟨(R u21 Z1050 21),Z2026,(R u57 Z3117 57),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1109 85),(R u121 Z2096 121),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R (R Z350 u69 69) u79 79),(R (R Z1442 u91 91) u124 124),Z2374,Z3824⟩,⟨(R (R u76 Z614 76) u108 108),(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u59 59) u179 179),(R Z4032 u62 62)⟩,⟨Z924,(R u37 Z1882 37),(R u120 Z2908 120),Z4124⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1171 85),Z2168,Z3327⟩,⟨(R u65 Z443 65),Z1527,(R u15 Z2401 15),Z3913⟩,⟨Z700,Z1752,Z2663,Z4066⟩,⟨Z969,(R u37 Z1910 37),(R u121 Z2934 121),(R Z4146 u62 62)⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1228 120),(R u37 Z2281 37),Z3522⟩,⟨Z491,Z1557,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3959 u62 62)⟩,⟨Z792,Z1782,(R u37 (R u21 Z2719 21) 37),Z4084⟩,⟨Z1020,(R u101 Z1986 101),(R u57 Z2955 57),Z1020⟩⟩,⟨⟨(R u76 Z178 76),Z1325,Z2342,Z3666⟩,⟨(R u27 Z528 27),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2567 u178 178),Z4008⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1839 u44 44) u164 164),Z2824,Z4104⟩,⟨(R u85 Z1061 85),(R u120 Z2043 120),(R u121 Z3137 121),(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1132 21),(R u121 Z2109 121),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z400,(R Z1470 u157 157),Z2382,Z3870⟩,⟨Z618,(R u101 (R u65 Z1704 65) 101),Z2643,Z4037⟩,⟨Z930,(R u101 Z1891 101),(R u57 Z2918 57),Z4128⟩⟩,⟨⟨(R u1 Z92 1),Z1190,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3412⟩,⟨Z465,Z1537,Z2414,Z3944⟩,⟨(R u15 Z731 15),Z1756,Z2677,Z4070⟩,⟨(R Z988 u91 91),(R u101 Z1934 101),(R u121 Z2938 121),(R Z4152 u62 62)⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1248 27) 57),(R u101 Z2304 101),Z3546⟩,⟨(R u76 Z497 76),(R u15 Z1561 15),(R Z2483 u108 108),Z3987⟩,⟨(R u76 Z815 76),Z1791,(R u101 (R u85 Z2745 85) 101),Z4088⟩,⟨Z1028,(R u101 Z1999 101),(R u121 Z2979 121),Z1028⟩⟩,⟨⟨Z183,Z1338,(R Z2354 u62 62),Z3694⟩,⟨(R u27 Z532 27),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2588,Z4016⟩,⟨Z896,(R (R Z1844 u44 44) u164 164),(R u120 Z2837 120),Z4108⟩,⟨(R u85 Z1069 85),(R u120 Z2051 120),(R u128 Z3188 128),(R u85 Z1069 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1078 21),Z2059,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z284,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2365,Z3774⟩,⟨(R u76 Z593 76),(R u128 Z1647 128),Z2593,Z4022⟩,⟨Z901,(R Z1869 u108 108),Z2850,Z4115⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1143 21),(R (R Z2141 u44 44) u170 170),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z406,Z1506,(R u15 Z2389 15),Z3903⟩,⟨(R (R Z670 u69 69) u79 79),Z1728,(R u60 Z2649 60),Z4042⟩,⟨(R u27 Z944 27),(R u101 Z1898 101),(R u57 Z2927 57),Z4135⟩⟩,⟨⟨(R u65 Z115 65),(R Z1206 u56 56),(R Z2217 u108 108),Z3496⟩,⟨Z478,Z1544,Z2435,Z3950⟩,⟨Z777,Z1763,(R u120 Z2686 120),(R Z4077 u62 62)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1959 37),(R u121 Z2943 121),Z4161⟩⟩,⟨⟨(R Z162 u12 12),Z1288,(R u101 Z2317 101),Z3635⟩,⟨Z502,(R u15 Z1569 15),Z2537,Z3994⟩,⟨(R Z827 u79 79),Z1808,(R u120 Z2790 120),Z4093⟩,⟨Z1039,Z2018,(R u121 Z3037 121),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1103 85),(R u57 Z2074 57),(R (R Z3237 u59 59) u191 191)⟩,⟨Z300,(R u76 Z1432 76),Z2370,Z3817⟩,⟨(R u76 Z599 76),(R u37 (R u1 Z1666 1) 37),Z2613,Z4027⟩,⟨Z920,(R u37 Z1878 37),(R u120 Z2895 120),Z4119⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1158 85),(R Z2165 u108 108),Z3321⟩,⟨(R u65 Z434 65),Z1517,(R u15 Z2395 15),Z3908⟩,⟨Z687,Z1749,Z2657,(R Z4048 u62 62)⟩,⟨(R u27 Z956 27),(R u37 Z1906 37),(R u121 Z2931 121),Z4141⟩⟩,⟨⟨(R u65 Z125 65),Z1220,(R Z2221 u108 108),Z3517⟩,⟨(R u76 Z486 76),Z1553,Z2450,Z3954⟩,⟨(R u15 Z786 15),Z1773,Z2700,Z4081⟩,⟨Z1016,(R u37 Z1970 37),(R u60 (R u57 Z2949 57) 60),Z1016⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1311 u28 28) u154 154),Z2333,Z3661⟩,⟨Z510,(R (R Z1600 u79 79) u91 91),(R Z2563 u178 178),Z4002⟩,⟨(R u21 (R u1 Z849 1) 21),Z1814,Z2797,Z4101⟩,⟨(R u21 Z1052 21),Z2029,(R u57 Z3118 57),(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1129,(R u121 Z2100 121),(R u128 Z3293 128)⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1449 21),Z2375,Z3854⟩,⟨(R (R u76 Z615 76) u108 108),(R u101 (R u65 Z1692 65) 101),Z2626,Z4033⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),(R u57 Z2915 57),Z4125⟩⟩,⟨⟨(R u65 Z71 65),Z1180,(R Z2169 u108 108),Z3328⟩,⟨(R u65 Z446 65),Z1532,(R u15 Z2402 15),(R Z3916 u62 62)⟩,⟨Z713,Z1753,(R u60 Z2667 60),Z4067⟩,⟨Z972,(R u37 Z1913 37),(R u121 Z2935 121),Z4147⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R u37 Z2284 37),Z3524⟩,⟨Z492,(R u27 Z1558 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3960⟩,⟨Z793,Z1785,(R u37 (R u21 Z2720 21) 37),Z4085⟩,⟨Z1022,(R u101 Z1995 101),(R u57 Z2956 57),Z1022⟩⟩,⟨⟨Z179,Z1335,Z2344,Z3668⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2579,(R Z4013 u62 62)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1840 u44 44) u164 164),Z2826,Z4105⟩,⟨(R u85 Z1062 85),Z2046,(R u121 Z3138 121),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1133 21),Z2117,(R u128 Z3300 128)⟩,⟨Z401,(R u85 Z1481 85),Z2383,Z3872⟩,⟨(R u15 Z621 15),Z1712,Z2644,Z4038⟩,⟨Z932,(R u101 Z1892 101),(R u57 Z2923 57),(R Z4131 u62 62)⟩⟩,⟨⟨(R u1 Z99 1),Z1193,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3449⟩,⟨Z466,Z1538,Z2420,Z3946⟩,⟨(R u15 Z734 15),Z1757,(R u120 Z2679 120),Z4071⟩,⟨Z989,(R u101 Z1936 101),(R u121 Z2939 121),Z4153⟩⟩,⟨⟨Z147,(R u57 (R u27 Z1251 27) 57),(R u101 Z2310 101),Z3547⟩,⟨(R u76 Z498 76),Z1562,Z2488,Z3988⟩,⟨(R u76 Z816 76),Z1796,(R u101 (R u85 Z2746 85) 101),Z4089⟩,⟨Z1031,(R u101 Z2000 101),(R u121 Z2980 121),Z1031⟩⟩,⟨⟨(R u76 Z184 76),Z1339,Z2356,Z3743⟩,⟨(R u76 Z542 76),Z1635,Z2589,Z4017⟩,⟨Z897,Z1845,(R u120 Z2838 120),Z4109⟩,⟨(R u85 Z1073 85),(R u120 Z2054 120),(R u128 Z3199 128),(R u85 Z1073 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
