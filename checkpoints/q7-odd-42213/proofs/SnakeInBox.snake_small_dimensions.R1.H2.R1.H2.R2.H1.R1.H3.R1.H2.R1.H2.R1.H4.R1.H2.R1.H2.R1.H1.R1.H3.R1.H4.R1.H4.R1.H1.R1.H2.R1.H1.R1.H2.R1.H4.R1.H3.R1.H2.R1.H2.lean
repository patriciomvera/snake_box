import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275165736) (lf 57349) (lf 57349)) (lf 1044931881915957412) (lf 745549) (lf 1957999)) (node (node (lf 7379454313395251101828) (lf 125359358771296) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11215908654132681342992) (lf 14027399313) (lf 8523800663)) (node (lf 7822230220957683957892) (lf 9224227824150620029082) (lf 53332555702301) (lf 3244303)) (node (lf 303139) (lf 1153027620231053472) (lf 486445941139210276) (lf 3162479))) (node (node (node (lf 2483101701) (lf 13087801408) (lf 2483101701) (lf 2483101701)) (lf 1925295) (lf 6241787981) (lf 16040927441)) (node (lf 1187857) (lf 7084346957107568115856) (lf 1744981) (lf 17114816699)) (node (lf 51129237069845) (lf 95507501207548606221221916) (lf 53332690034775) (lf 3309861)) (node (lf 95119098552453) (lf 55530236715013) (lf 4353927054535982366758) (lf 109960827043856))) (node (node (node (lf 1543577607) (lf 15033172035) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 6376005711) (lf 1007715)) (node (lf 1543675923) (lf 33538661720085) (lf 14967038151) (lf 572024230804963390)) (node (lf 6375612443) (lf 4362592303) (lf 140202833862875) (lf 3277107)) (node (lf 10846892702916925472774) (lf 47834058006599) (lf 7047258185) (lf 116558702215196))) (node (node (node (lf 40134925950983) (lf 13422649416) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 1712209) (lf 2056419)) (node (lf 10182836931262867980292) (lf 16510337190) (lf 8255135771) (lf 141304291655872)) (node (lf 6509830161) (lf 35738221944865) (lf 15101321425) (lf 3244363)) (node (lf 468400752277372964) (lf 7896134315035445444742) (lf 909419) (lf 15033172003)))) (node (node (node (node (lf 286727) (lf 12080144436) (lf 286727) (lf 286727)) (lf 1044931881915941000) (lf 1695949) (lf 13503516619794991923246)) (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (lf 12953460911) (lf 5839167571) (lf 2089207)) (node (lf 1319061) (lf 4362575931) (lf 6241820701) (lf 3277077)) (node (lf 1351717) (lf 581699) (lf 8707908163813707907236) (lf 3309935))) (node (node (node (lf 4630683653) (lf 123158187999296) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 5167947789) (lf 17248919729)) (node (lf 44532435656713) (lf 3959840787) (lf 50583239802948) (lf 8255283261)) (node (lf 51129237020685) (lf 106115557138605) (lf 69825498701911) (lf 3309863)) (node (lf 125905424130181) (lf 97926681079912863791333380) (lf 9076870068535266394278) (lf 125353990062096))) (node (node (node (lf 2617434119) (lf 15435874371) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488437388) (lf 7449731143) (lf 811059)) (node (lf 3422740499) (lf 270245118056103956) (lf 15101255881) (lf 141304358756543)) (node (lf 6375612431) (lf 8523341871) (lf 140202699579599) (lf 3244351)) (node (lf 11342766215) (lf 56629748359175) (lf 15638257893) (lf 126454307012636))) (node (node (node (lf 9740205138888510980100) (lf 123159530176596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452263) (lf 53331750395921) (lf 1859763)) (node (lf 14295408787) (lf 4094124059) (lf 16846119067) (lf 3227907)) (node (lf 53330676293661) (lf 292768064666468384) (lf 6913040483) (lf 3211601)) (node (lf 468400752277356552) (lf 57729259987013) (lf 1958123) (lf 1925155)))) (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (lf 483375) (lf 1695939) (lf 16040911023)) (node (node (lf 112711552966797) (lf 139653278580836) (lf 112711552966797) (lf 112711552966797)) (lf 11879686313) (lf 5839151123) (lf 2056315)) (node (lf 10404369013426366930962) (lf 35738221977629) (lf 123709890928797) (lf 3293467)) (node (lf 55528894308389) (lf 1630403) (lf 1892455) (lf 3219847))) (node (node (node (lf 13221568645) (lf 15772155968) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 14832738501) (lf 1153052362330144944)) (node (lf 2951695242168969052172) (lf 12148170899) (lf 9003002017000365523092) (lf 8188166204)) (node (lf 3394471143134332092428) (lf 864795044787683500) (lf 8523620447) (lf 3244331)) (node (lf 125906229436549) (lf 125907571875973) (lf 9076870067985174806694) (lf 139647641436176))) (node (node (node (lf 11208302727) (lf 1925315) (lf 11208302727) (lf 11208302727)) (lf 3288719375) (lf 4058707078566841466894) (lf 2056437)) (node (lf 1220629) (lf 1098981675319574676) (lf 1843413) (lf 9445881521099733975230)) (node (lf 279240770828025870) (lf 12953575599) (lf 53332690051153) (lf 3227973)) (node (lf 15503581351) (lf 98531217785703672605851654) (lf 15638257833) (lf 11274616867))) (node (node (node (lf 13490004103) (lf 15772319828) (lf 13490004103) (lf 13490004103)) (lf 35737416622121) (lf 14027448521) (lf 16443547829)) (node (lf 12147990677) (lf 12819341499) (lf 53332555816989) (lf 3326211)) (node (lf 12953329821) (lf 141300197744829) (lf 1876069) (lf 3228003)) (node (lf 97318121824393) (lf 468414498119122952) (lf 7315693645) (lf 11274838056)))) (node (node (node (node (lf 1597587) (lf 12080472116) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 1925339) (lf 140203773452463)) (node (node (lf 3154255887) (lf 17046683755) (lf 3154255887) (lf 3154255887)) (lf 106114751733905) (lf 14698602707) (lf 8523833435)) (node (lf 119859250946194) (lf 4362575901) (lf 1008927827197329564) (lf 3178789)) (node (lf 88253503491431971867082756) (lf 46734412161093) (lf 61029808136231) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 14227767363) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 15906480269) (lf 1153051262549885104)) (node (lf 7674638256168252850316) (lf 1482805) (lf 423386199232135190) (lf 2089087)) (node (lf 8117288054694580748428) (lf 864795044384964764) (lf 69825364418639) (lf 3178801)) (node (lf 1368103) (lf 7822338331541218279556) (lf 57731273498665) (lf 105563585773596))) (node (node (node (lf 891803995215036551) (lf 117661166649416) (lf 891803995215036551) (lf 891803995215036551)) (lf 7449468967) (lf 14966972615) (lf 2056439)) (node (lf 29139004465157) (lf 12752142502) (lf 6376104027) (lf 17249067233)) (node (lf 2214830097) (lf 17114325167) (lf 436900847076114464) (lf 3227975)) (node (lf 26940786663461) (lf 127007083520135) (lf 15638012073) (lf 1597475))) (node (node (node (lf 11342585993) (lf 126458199326806) (lf 11342585993) (lf 11342585993)) (lf 26941055115281) (lf 14027432137) (lf 1040503)) (node (lf 14295670933) (lf 12819325083) (lf 53332555767885) (lf 3227913)) (node (lf 123708011454621) (lf 869299194305052832) (lf 59930162274341) (lf 3195245)) (node (lf 128104984289445) (lf 14027399365) (lf 15906676941) (lf 117659019165736))))) (node (node (node (node (node (lf 286725) (lf 15771959336) (lf 286725) (lf 286725)) (lf 8560081976655523119240) (lf 876621) (lf 69826438291535)) (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (lf 106114751783081) (lf 15101206673) (lf 7986798679)) (node (lf 5838659603) (lf 1548349) (lf 6510321693) (lf 3326223)) (node (lf 319523) (lf 1153027620096835744) (lf 128108474179749) (lf 3211631))) (node (node (node (lf 4630585349) (lf 109964048269376) (lf 4630585349) (lf 4630585349)) (lf 1925307) (lf 7315529805) (lf 16040927409)) (node (lf 26939175854089) (lf 1466419) (lf 51132995625029) (lf 16846119099)) (node (lf 33537319477269) (lf 106115557187765) (lf 69825498701915) (lf 3326245)) (node (lf 125905692598437) (lf 55531042086981) (lf 131407277777063) (lf 116557896908816))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 7449747535) (lf 1007699)) (node (lf 1812111379) (lf 32988906012708) (lf 16577650887) (lf 572024230268092478)) (node (lf 2214780943) (lf 69823350956079) (lf 140202833862871) (lf 3309875)) (node (lf 10847144907794593103878) (lf 56630151028807) (lf 7047258153) (lf 117658213859356))) (node (node (node (lf 40134925950981) (lf 15772221512) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 53331750412361) (lf 2056403)) (node (lf 10182981046450943836164) (lf 135252682358950) (lf 4501428942933745877018) (lf 3162371)) (node (lf 6510092321) (lf 292768064666468384) (lf 17248821469) (lf 3293515)) (node (lf 3837138962656239321096) (lf 8486430125394151096454) (lf 876643) (lf 15301640227)))) (node (node (node (node (lf 548871) (lf 13087703092) (lf 548871) (lf 548871)) (lf 385069) (lf 1679555) (lf 13503584176538449985582)) (node (node (lf 112710479126669) (lf 126459138850916) (lf 112710479126669) (lf 112710479126669)) (lf 11879702673) (lf 6107603027) (lf 16577781975)) (node (lf 1220745) (lf 4094124085) (lf 123709890977949) (lf 3293461)) (node (lf 29140078370853) (lf 680003) (lf 9003056068993060733092) (lf 3342703))) (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 7315628109) (lf 17248886961)) (node (lf 44533509398537) (lf 11289668610479358230546) (lf 50583239802900) (lf 8255152189)) (node (lf 51131384569877) (lf 106115557138589) (lf 6510338135) (lf 3326247)) (node (lf 99517413499013) (lf 97926681115943859833552900) (lf 8781695141208057757862) (lf 126453501706256))) (node (node (node (lf 4764917767) (lf 15436636262) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 5302181903) (lf 679987)) (node (lf 14161191059) (lf 32988905898004) (lf 1843415) (lf 140203773386943)) (node (lf 6375858209) (lf 11732696719620923932718) (lf 1008928926708973774) (lf 3277119)) (node (lf 15503532199) (lf 56630687948871) (lf 128108608659657) (lf 10469859356))) (node (node (node (lf 9731907719) (lf 125358553464916) (lf 9731907719) (lf 9731907719)) (lf 12819226767) (lf 53331750363153) (lf 1728691)) (node (lf 99516339626131) (lf 8254890043) (lf 1810525) (lf 3252619)) (node (lf 53330676293649) (lf 35738289045536) (lf 106993846205060452603936802) (lf 3293521)) (node (lf 97318121824421) (lf 40136939708425) (lf 1925347) (lf 17046683683)))) (node (node (node (node (lf 1597573) (lf 123157382692916) (lf 1597573) (lf 1597573)) (lf 876591) (lf 1794255) (lf 17114718415)) (node (node (lf 918828891648401540) (lf 15435915366) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766673) (lf 14430150867) (lf 1040507)) (node (lf 102814874558611) (lf 4362575925) (lf 123709890863261) (lf 3326235)) (node (lf 55528088969221) (lf 1728707) (lf 61029942616135) (lf 85771570872336))) (node (node (node (lf 10000375941) (lf 139650862661696) (lf 10000375941) (lf 10000375941)) (lf 7315365933) (lf 15906480325) (lf 1071986469257216176)) (node (lf 6493974569610265067656) (lf 1532083) (lf 1761367) (lf 8188035132)) (node (lf 103914386186381) (lf 864795044787683484) (lf 69825364451415) (lf 3260715)) (node (lf 810742502202318980) (lf 125908377247941) (lf 1908841) (lf 10469269532))) (node (node (node (lf 13355786375) (lf 17046683715) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 14027448519) (lf 2007267)) (node (lf 29139004465171) (lf 1098977826827436180) (lf 1745097) (lf 9445881521099197104318)) (node (lf 423372451980984334) (lf 17114341567) (lf 53332690051105) (lf 3293509)) (node (lf 15503515783) (lf 98531217821735768159698950) (lf 15638241481) (lf 12080021539))) (node (node (node (lf 9731907717) (lf 139652204838996) (lf 9731907717) (lf 9731907717)) (lf 26941189333009) (lf 15101206735) (lf 16443416757)) (node (lf 14295474325) (lf 12685107379) (lf 6241869909) (lf 3350935)) (node (lf 15100813469) (lf 106115557105825) (lf 59930162520133) (lf 3309923)) (node (lf 128104984289447) (lf 468418346611163144) (lf 7315693613) (lf 13087604776)))) (node (node (node (node (lf 106662426886276) (lf 15772057652) (lf 106662426886276) (lf 106662426886276)) (lf 1532077) (lf 1053962173398220994) (lf 9372022478413690945710)) (node (node (lf 3154239495) (lf 17047576702) (lf 3154239495) (lf 3154239495)) (lf 12953460905) (lf 14430134419) (lf 8523833403)) (node (lf 1286173) (lf 4094074925) (lf 1008927827197264028) (lf 3195173)) (node (lf 88255274378863047984037892) (lf 55530505183301) (lf 4353927054535982596166) (lf 105562780467216))) (node (node (node (lf 13221666949) (lf 14228676692) (lf 13221666949) (lf 13221666949)) (lf 11879686285) (lf 8707854109071898083468) (lf 1007735)) (node (lf 7674638256168252850312) (lf 33538661834789) (lf 531476438915366934) (lf 69826438225983)) (node (lf 8117414157133615890572) (lf 1564735) (lf 6376054863) (lf 3211569)) (node (lf 25841275035655) (lf 8412634141899923931268) (lf 7047274569) (lf 10469531676))) (node (node (node (lf 1122313) (lf 123158724870216) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 16040714439) (lf 2023651)) (node (lf 46731190509573) (lf 135252682358950) (lf 8255152219) (lf 17249067201)) (node (lf 4362346525) (lf 1144019871287689390) (lf 53332622934048) (lf 3342663)) (node (lf 22542605918217) (lf 127008023109831) (lf 1049465172316979368) (lf 13422362659))) (node (node (node (lf 13490069641) (lf 14362173526) (lf 13490069641) (lf 13490069641)) (lf 35737416605713) (lf 15101206733) (lf 974951)) (node (lf 99516339626117) (lf 16845889723) (lf 6510321749) (lf 3293449)) (node (lf 12953329809) (lf 1153027620231151792) (lf 486445941139456068) (lf 3244397)) (node (lf 128104447385737) (lf 13490495625) (lf 15906676909) (lf 123156577386536))))) (node (node (node (node (node (lf 548869) (lf 139649252048936) (lf 548869) (lf 548869)) (lf 1044928033423917192) (lf 745551) (lf 69826438291503)) (node (node (lf 9887797121271134789636) (lf 15033262176) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879702697) (lf 8265082710607389065360) (lf 17114783975)) (node (lf 5838659591) (lf 35738222026805) (lf 6241820749) (lf 3178773)) (node (lf 417827) (lf 1597507) (lf 9003074085041039229124) (lf 3244399))) (node (node (node (lf 2483134469) (lf 116561118134336) (lf 2483134469) (lf 2483134469)) (lf 128655344124076) (lf 6241755205) (lf 17248919785)) (node (lf 44533509398543) (lf 3959857203) (lf 46734814781461) (lf 1144052309766652090)) (node (lf 51129505521685) (lf 106115557187741) (lf 6510338139) (lf 3211559)) (node (lf 99517145063557) (lf 55531042021381) (lf 131407143297191) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 15301640259) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 5436465167) (lf 1007667)) (node (lf 3422724115) (lf 32988906012692) (lf 1108007568553951430) (lf 572022031244836926)) (node (lf 4228128791) (lf 8523358271) (lf 140202833862863) (lf 3178813)) (node (lf 11745435815) (lf 56630687899719) (lf 57731139051561) (lf 123155772080156))) (node (node (node (lf 40134926016521) (lf 139651399532616) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 53331750412305) (lf 2056371)) (node (lf 10537312403) (lf 4228358203) (lf 14832853147) (lf 3187075)) (node (lf 35736342732817) (lf 35738289143856) (lf 9445746397716005126304) (lf 3342667)) (node (lf 468396903785332744) (lf 1646665) (lf 1007723) (lf 15435874339)))) (node (node (node (node (lf 9518817198302440767492) (lf 109963242962996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 1794253) (lf 17114718439)) (node (node (lf 95118293049477) (lf 15301697636) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766697) (lf 5704933395) (lf 2023655)) (node (lf 10738630792) (lf 4094124061) (lf 121510733455517) (lf 3326229)) (node (lf 55528357437477) (lf 811075) (lf 9003074083391570215076) (lf 3252619))) (node (node (node (lf 10000343173) (lf 126456722931776) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 14027432133) (lf 17248690353)) (node (lf 44533509529617) (lf 1482931) (lf 46734747664404) (lf 7315628093)) (node (lf 2213753419977885646860) (lf 106115557073053) (lf 69825498701903) (lf 3162411)) (node (lf 125906229502117) (lf 125907840344261) (lf 9076843046387410583718) (lf 9664552976))) (node (node (node (lf 4765048839) (lf 1925187) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 7449862223) (lf 549504032302579762)) (node (lf 12013756563) (lf 846776247694688404) (lf 1761481) (lf 9445881521099734106334)) (node (lf 4228079639) (lf 12953575611) (lf 1144037465621479630) (lf 3350935)) (node (lf 127004935774343) (lf 56630151012359) (lf 128108608659625) (lf 15771861020))) (node (node (node (lf 92918464454791) (lf 126458065109076) (lf 92918464454791) (lf 92918464454791)) (lf 16040583343) (lf 12396576851988690042896) (lf 9224480056518695862450)) (node (lf 117110136283283) (lf 4228341811) (lf 53332555817045) (lf 3260675)) (node (lf 10625756967207516209168) (lf 35738154827808) (lf 15504023779) (lf 3318163)) (node (lf 92919941079177) (lf 44535120437257) (lf 2056427) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 125356405981236) (lf 1204359) (lf 1204359)) (lf 876603) (lf 1925327) (lf 17114718383)) (node (node (lf 918828892453707908) (lf 15772467302) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460909) (lf 14698586323) (lf 1007707)) (node (lf 120407060603027) (lf 35738221912093) (lf 121510330736797) (lf 3244321)) (node (lf 55528894341157) (lf 1859779) (lf 61029808365639) (lf 9663963152))) (node (node (node (lf 11074117765) (lf 13422362691) (lf 11074117765) (lf 11074117765)) (lf 3984766962290204639244) (lf 13758931085) (lf 1153052362329948336)) (node (lf 7674566190327676371080) (lf 1466515) (lf 52232641372183) (lf 67077457805372)) (node (lf 103914386137229) (lf 864795044787617948) (lf 6376087639) (lf 3309867)) (node (lf 1026915284316102788) (lf 125907840311429) (lf 7047274597) (lf 92369446043676))) (node (node (node (lf 11208351879) (lf 17047249022) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 14966989007) (lf 2007251)) (node (lf 46731190509587) (lf 9002857884217955877012) (lf 1843401) (lf 9445881518900173848766)) (node (lf 423372451980951566) (lf 140200686117039) (lf 53332689952801) (lf 3342661)) (node (lf 1035923583082487942) (lf 127007486189767) (lf 15638241449) (lf 12885426211))) (node (node (node (lf 11342520453) (lf 123159664394326) (lf 11342520453) (lf 11342520453)) (lf 35737416622097) (lf 123709085573265) (lf 134705476960436)) (node (lf 12147925125) (lf 12685107355) (lf 51133398294557) (lf 3178761)) (node (lf 106113677893777) (lf 141300197728433) (lf 59930162520101) (lf 3342691)) (node (lf 128104447402121) (lf 468418346611146760) (lf 7315497005) (lf 109962437656616)))) (node (node (node (node (lf 1089541) (lf 139650057355316) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 1679437) (lf 16040960233)) (node (lf 9961593105863934074886) (lf 11879653521) (lf 14698569875) (lf 8255135803)) (node (lf 33537319477275) (lf 4094074909) (lf 1008927826794610844) (lf 3227941)) (node (lf 88255274414894044026257412) (lf 55531042054213) (lf 4353927054535982596134) (lf 9664225296))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 1695823) (lf 974931)) (node (lf 7674638256168252833928) (lf 33538661834773) (lf 531472590289027094) (lf 572024230805094494)) (node (lf 2214813719) (lf 4362592315) (lf 8523604055) (lf 3244337)) (node (lf 56628003282983) (lf 8412670170696942895236) (lf 7047274537) (lf 13087506460))) (node (node (node (lf 22541129293831) (lf 125357748158536) (lf 22541129293831) (lf 22541129293831)) (lf 4058562945784431820814) (lf 13893165199) (lf 2023635)) (node (lf 46732801187861) (lf 16510337202) (lf 6376087635) (lf 141304358772929)) (node (lf 6509830173) (lf 1581121) (lf 53332622835744) (lf 3162443)) (node (lf 26940786663433) (lf 127008023044231) (lf 1925227) (lf 14227767331))) (node (node (node (lf 110512261177481) (lf 15772336214) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 14027432081) (lf 974935)) (node (lf 117110136348821) (lf 12550824091) (lf 53332555767837) (lf 3326217)) (node (lf 15100813457) (lf 1153027620231151776) (lf 486445941139456036) (lf 3309933)) (node (lf 128104984289417) (lf 8560226109437932765320) (lf 15906480301) (lf 125355600674856))))) (node (node (node (node (node (lf 155655) (lf 105565196386356) (lf 155655) (lf 155655)) (lf 1044931881915957384) (lf 12175328519692063703106) (lf 13503584176538450182222)) (node (node (lf 86321394720901) (lf 15772418144) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783057) (lf 1728595) (lf 17114783959)) (node (lf 10805747849) (lf 35738222026781) (lf 51132995575837) (lf 3227925)) (node (lf 811043) (lf 565315) (lf 9003074085041039229092) (lf 3285391))) (node (node (node (lf 2483200005) (lf 117660629778496) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 7315497029) (lf 17248919761)) (node (lf 26940249612297) (lf 3557187603) (lf 51132995510293) (lf 8255283293)) (node (lf 51131384602653) (lf 103916399665309) (lf 53332690001999) (lf 3227943)) (node (lf 125906229469349) (lf 97926090784102505085681668) (lf 9076870068535266394310) (lf 123154966773776))) (node (node (node (lf 4764852231) (lf 15302418532) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 6375989319) (lf 811091)) (node (lf 5570207763) (lf 29140413874196) (lf 1761493) (lf 141304358985919)) (node (lf 6375612439) (lf 8523341883) (lf 140202699612375) (lf 3326269)) (node (lf 96218610196615) (lf 47833655336967) (lf 7047028777) (lf 125354795368476))) (node (node (node (lf 9740061023700435124228) (lf 117661971955796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11745419407) (lf 53331750395977) (lf 1859795)) (node (lf 12147925139) (lf 4094124083) (lf 14967070875) (lf 3195139)) (node (lf 53328528777233) (lf 35738289143840) (lf 1859683) (lf 3178833)) (node (lf 468400752277372936) (lf 44535120453701) (lf 1941739) (lf 876579)))) (node (node (node (node (lf 1106053) (lf 116560312827956) (lf 1106053) (lf 1106053)) (lf 385059) (lf 1925325) (lf 16040911055)) (node (node (lf 112710479093893) (lf 15772450916) (lf 112710479093893) (lf 112710479093893)) (lf 97318390276241) (lf 6107619411) (lf 2023639)) (node (lf 3959660571) (lf 35738221977645) (lf 123709890928845) (lf 3244315)) (node (lf 29139809902597) (lf 1614019) (lf 9003074085041038983332) (lf 3187075))) (node (node (node (lf 11074084997) (lf 12885778496) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 14832771277) (lf 1153052362330144976)) (node (lf 2951695233922430500872) (lf 12550840499) (lf 50583239688212) (lf 8188166236)) (node (lf 3394471143134332141580) (lf 103915996946589) (lf 6510338127) (lf 3195179)) (node (lf 125905692565637) (lf 125908377215173) (lf 9076870068535266164902) (lf 15771762704))) (node (node (node (lf 2582715319200744800263) (lf 1597547) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 4228259887) (lf 7449731087) (lf 2023669)) (node (lf 945853788618653843) (lf 1098981675319574692) (lf 15101239497) (lf 9445881521099734106302)) (node (lf 6375858199) (lf 140200686117051) (lf 1843297) (lf 3178821)) (node (lf 11745419399) (lf 56630687883271) (lf 15638257865) (lf 139648446742556))) (node (node (node (lf 11342520455) (lf 14227955796) (lf 11342520455) (lf 11342520455)) (lf 1450033) (lf 12396644407632502292496) (lf 16443547861)) (node (lf 10537312389) (lf 4501284810151336230938) (lf 6510321755) (lf 3293443)) (node (lf 10805813393) (lf 106115691421857) (lf 1053968771944571074) (lf 3162467)) (node (lf 128104447402149) (lf 468418346611163204) (lf 1941613) (lf 105564391079976)))) (node (node (node (node (lf 1597575) (lf 126455917625396) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 1794243) (lf 140203773452495)) (node (node (lf 1140973575) (lf 139653412798566) (lf 1140973575) (lf 1140973575)) (lf 11879686289) (lf 14295916691) (lf 1007675)) (node (lf 119859250954395) (lf 4362575917) (lf 1008927827197329612) (lf 3326241)) (node (lf 55528894275589) (lf 1613893) (lf 56631493189671) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 15906611405) (lf 1153052362061512880)) (node (lf 7674638247921714299016) (lf 12550824083) (lf 531476438915366982) (lf 7248511036)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 8523604059) (lf 3326251)) (node (lf 1026919682631049348) (lf 125908377182341) (lf 57731273498697) (lf 98966515908636))) (node (node (node (lf 13356032135) (lf 116561655005256) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 14027448463) (lf 2007219)) (node (lf 46732801122323) (lf 1098981675319459988) (lf 123159665344712) (lf 9408965512754617893054)) (node (lf 1318945) (lf 17114325179) (lf 53332622934096) (lf 3211591)) (node (lf 1384489) (lf 127008023060679) (lf 128108474212521) (lf 548899))) (node (node (node (lf 13490004101) (lf 125358687682646) (lf 13490004101) (lf 13490004101)) (lf 35737416605737) (lf 14027448465) (lf 2023543)) (node (lf 14295408773) (lf 16845873339) (lf 6241869853) (lf 3211529)) (node (lf 123705863938193) (lf 141300197728417) (lf 59930430971973) (lf 3178861)) (node (lf 97318121808009) (lf 13490512069) (lf 13429720636300764741676) (lf 116559507521576)))) (node (node (node (node (lf 1409359877) (lf 12885450816) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 5436448837) (lf 16040960209)) (node (lf 113261375774854) (lf 12953460881) (lf 8043744303020015894674) (lf 17114816731)) (node (lf 33537051025429) (lf 4094009373) (lf 1826911) (lf 3260709)) (node (lf 99517413531813) (lf 46734143692805) (lf 4353900032388126785574) (lf 13087408144))) (node (node (node (lf 1105927) (lf 14362894422) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 5436465223) (lf 974899)) (node (lf 1204243) (lf 29140480991253) (lf 531476438915268630) (lf 572024230805094462)) (node (lf 4228128795) (lf 69823350956091) (lf 8523604047) (lf 3326257)) (node (lf 56627600613383) (lf 1630279) (lf 57731273269289) (lf 109961632350236))) (node (node (node (lf 40133315338247) (lf 126457259802696) (lf 40133315338247) (lf 40133315338247)) (lf 11879702695) (lf 14966972559) (lf 2023603)) (node (lf 46732801122309) (lf 16510238886) (lf 8255168603) (lf 17248821441)) (node (lf 4362346513) (lf 35738356162593) (lf 53332488618016) (lf 3195211)) (node (lf 26940786647049) (lf 8486466157489772093634) (lf 893035) (lf 14362001443))) (node (node (node (lf 13490266249) (lf 139652339056726) (lf 13490266249) (lf 13490266249)) (lf 11215841098488869093392) (lf 15101206729) (lf 8523800679)) (node (lf 117110136283269) (lf 16845856923) (lf 6510321741) (lf 3244301)) (node (lf 15101075617) (lf 9445602264933595480224) (lf 468429893160960036) (lf 3342701)) (node (lf 792726454291169416) (lf 647245) (lf 1067481769849749676) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12da44ec3c5096d 0xb8244fc3cb0a4e 0xb5a16cc2d90cbe 0xcbc166c2cd0cae) (w 0xb7207dc0fb0356 0x1a4c36041ab855a 0xb8624484ba85af 0x228611f8241026d)) (q (w 0x228e35786430951 0xd3e1a783550449 0x229631e86430d81 0x12e625f863d0971) (w 0x12e225fc32b05a1 0x194c2c7463d878a 0x7c41bc45898b12 0x197c33485a88b1f))) (q (q (w 0x22a634486cc914f 0x22ae32e86630d99 0x4e409d82f50231 0x18fc32584ba915b) (w 0x22c624484aa915f 0x166a459c6930d65 0x134c40748b58ad2 0x1e443af48b7901a)) (q (w 0x1fdc26887fa9173 0x22f626988689177 0x134442b48bf90b6 0x21d245fc8bf09aa) (w 0x2162460c85b099a 0x230426588c389aa 0x2316323857e9183 0x231e41184d31049)))) (q (q (q (w 0x1af2464c6930d79 0x1572465c4b70c86 0x135441448cd8a52 0x135444448cf9046) (w 0x1a4c35f48d190ca 0x69c447822491a7 0x16d444048d5833e 0x236633c86be91af)) (q (w 0x236e3db80f90f81 0x43246ec65f05a1 0xa3411248df81e2 0x238e14d838291c3) (w 0x1f12472c33b06d5 0x2032473c7bf09aa 0x21ca474c85701f2 0x1b02475c81d01f2))) (q (q (w 0x1db43b148ed8cf2 0x23be10b84070e6a 0xb42478c1c905bd 0x113c46548f38562) (w 0xa6c1bd444f8896 0x23d60cf82cc9197 0x1cda47bc33b05b9 0xb7239bc2170de6)) (q (w 0x72416c48f98d12 0x23f624484ac91f7 0x15fa47fc2b505b9 0x3cc40749018c92) (w 0xb4246dc8db01e2 0x8dc1124903855a 0x241e0e282d8920b 0x201a484c3570449))))) (q (q (q (q (w 0x2092485c81302fe 0x209a486c86902fe 0x822487c87502fe 0x15a42bf49118536) (w 0x5cc0b888289227 0x245e34c86c0922b 0x246632e866b05bd 0x12b248dc68905bd)) (q (w 0x1cd410b491d8c96 0x247e14d83808e6b 0x1aca490c68f05bd 0x1aca491c503063a) (w 0x9f43d149258a06 0x24a61d7858a924f 0xb0a495c6a30cd9 0x22e43c1492d863a))) (q (q (w 0x24be30488b9880e 0xdaa498c18903c1 0x24d60b18933868a 0x1cc449bc78d0dd1) (w 0x13ac2584939801a 0x3449b87609277 0x1e343b04937880e 0x24fe320857c927b)) (q (w 0x25063408529096d 0xb424a1c16b0abd 0x1bcc37849458606 0x1bce15880ce8de3) (w 0x251e25486470af5 0x23ca4a4c2b30cd9 0x6440f040eb81d6 0x252e159822491e7)))) (q (q (q (w 0x25362448681096d 0x12aa4a7c6930d5d 0xb1a4a8c4fd01ba 0x17142bf49538312) (w 0xd341be49558322 0x20ac1ce882292af 0x55c181837e92b3 0x114c2fe841a92b7)) (q (w 0x25761c886370c62 0x257e31b823d0c5d 0x8924b0c62f0bfe 0xc4c1b649638d42) (w 0x259e1ce84a892cb 0x324b4c5ef0d5d 0x12aa374c6eb0dd2 0x1aca375c2c70c96))) (q (q (w 0x1264495496b8606 0x20341ce88148933 0x25b618986b29257 0xb724b7c4270d5d) (w 0xef24b8c1d11296 0xab41674973807a 0xe941cf885c92eb 0x24e649c821692ef)) (q (w 0xb124bcc1ad12e9 0x25b64b683130c8a 0x1aba398c731042d 0x15ea4bdc4ab0c86) (w 0x1d84203497d8c82 0x25fe19182248ec3 0x260619783270449 0x1aca4c1c8310f72)))))) (q (q (q (q (q (w 0x261e25489858c86 0xb424c4c91d058d 0x224124498b847e 0x263e1cb84ac931b) (w 0x12a24c8c6450d81 0x1b8c006499389f2 0xc0c1bc46e38dca 0x265627e855a8dcb)) (q (w 0x258a4a6c5291299 0x147c2ad49638bda 0x26661db858a932f 0x266e0c885c503c9) (w 0x1aca4cec0890171 0x2686162899f8c8a 0x19b24d1c2970171 0x2d24d2c497056a))) (q (q (w 0x44c1ad49a780e6 0x26ae06884aa9353 0x12a24d6c15d0ab5 0xbf433649af92b2) (w 0x21c4d342fd85fe 0xcc617a833085ff 0x1ee24d3c27d06d9 0x190c25b49b1863a)) (q (w 0x25fe194897e9367 0xce24dac23f0669 0x1b02199c3330436 0x1aca19cc53d068a) (w 0x19242be49b78a12 0x142445849b9858e 0x27a4dec0dd1377 0x55c05e409f84ce)))) (q (q (q (w 0x12f4323859a937f 0x270e28484aa9383 0x271610c821b06b5 0x8924e3c0890275) (w 0xe041be8239064a 0xe7446284ac9393 0xe0c11b82cc9397 0xd4c2a186d0939b)) (q (w 0xcb411249cf8d1e 0xe5c2c64325864a 0x274e2b4859c93a3 0xe0a4dbc693136d) (w 0x15c16f49d582f2 0x180c30288ee93af 0x276e323859e93b3 0x7524eec56d0b51))) (q (q (w 0x19ac48c82dd04ca 0x2786144838093bf 0xe041c183510649 0x894192895693c7) (w 0x255e4f182950512 0x279630083bf0b61 0xd4c36785a305b5 0x279e0dc82de8b47)) (q (w 0xb4c16882f11369 0x27a607882cc936b 0xd341a882950449 0xb6a4f5c37d0706) (w 0xf142cf49ed83a2 0x12f24f8c56913df 0x22ca4f9c3c513b6 0xd3411249f589d6))))) (q (q (q (q (w 0x27e633c82d693ef 0xd4c16d49fb8a7a 0xbc16649fd8d12 0x18042d3402d805a) (w 0x273e36e89ce93ff 0x28061e289db096d 0x280e2e385bd10bd 0x2412502c3c50979)) (q (w 0x19f4170490584c2 0x194c33482ce85c3 0x194c33482d2940f 0x282e21c80949413) (w 0x1632378c6f10019 0x1941fa423d847a 0x283e144897e941b 0xb7a508c33b13f5))) (q (q (w 0xd444bf4a1383a6 0x168250ac3830702 0x1a0419c4a17878a 0x286e178835a9433) (w 0xb4a484c3591211 0x1b3a50ec6710362 0x9a416d4a1f8c02 0x6ac13282de9443)) (q (w 0x1a344f64a23855a 0x289634681aa93db 0x289e0d58a231435 0xb4a514c303136d) (w 0xcec16c498b9316 0x28b617b866c9457 0x6aa517c3c51059 0x120c05e4a319212)))) (q (q (q (w 0x28d62b4859e9467 0xce634086930671 0x289e1568a2705a1 0x27c2518c6891461) (w 0x14f416b49f18d06 0x28e636f89ea946f 0x28ee1a986890355 0x2ca51ec9630d9d)) (q (w 0x27fa51fc05100aa 0x3744e149ff877e 0x86410f83369483 0x290e33286ce843f) (w 0x2782522c56d0b4d 0x18544b14a4786a2 0x1d42524c6d50da2 0x24f61d48407127a))) (q (q (w 0x283e50a8a0f13d5 0x285619482950705 0x1b4e36986590da9 0x1b5601a82410369) (w 0x1a9204fc055013d 0x17a430d46a58bda 0xf7e1c883de8c37 0x15ba1f1c39107c5)) (q (w 0xe441f0456f872a 0x127e1c9849e87c3 0xeea1dcc38f0771 0xe3c1de43bb871e) (w 0x17fe2f385fe877b 0x12fa4b9c38f12e5 0x177c2fb44bf81e2 0x7060c181c08bef))))))) (q (q (q (q (q (q (w 0xaaa0e1c1830385 0xe1c1d542ab830a 0xea61c383a88757 0xf421e9c38907a5) (w 0x6040cc43d18712 0x182e2f0860a8333 0x181a1d3c387074d 0x178430446078bc2)) (q (w 0x15ae2f1856a8c13 0x6720cdc1810335 0x19bc494419d8302 0xbfe0b782fe9253) (w 0x27c24ccc66f1331 0x1a0c44e49f18b6e 0x227e341889e913b 0x25724b8c68d12e1))) (q (q (w 0x19744ef495d843a 0x113e29c844e93bf 0x168a525c5031359 0x17844ec45a38d12) (w 0x28163418a0493b3 0x32377c6ef0019 0x1bb400646e78dce 0x1bb63968216801b)) (q (w 0x85a396c72f042d 0x1d0415542178e66 0xaae3a182aa8e5f 0x101a399c75d080d) (w 0x1d8c20347418ebe 0x101e3b284068e87 0x15aa3aec7710ad5 0x1dcc2b5475f8eea)))) (q (q (q (w 0x15ae3b7856a8ec7 0x1bb23b2c78f0f01 0x1e3c39946ed8f1e 0x15ae3c7856a8e67) (w 0x1de238dc7910e35 0x1e44373476f8f22 0x1cb63c8872c8dcf 0x1be23a0c7910e81)) (q (w 0x1e3438346f98f1a 0x1c763c6871c8e0f 0x1d42393c78d0e4d 0x1e343ac47518f1a) (w 0x1d763c6875c8eb3 0x3238fc7870e3d 0x1e1c10b400d8f0e 0x1bee3b686fa842f))) (q (q (w 0x1c42385c76d0e15 0x1db43a947118eda 0x1dae3b6876a8ea7 0x1d0a377c76d0ddd) (w 0x1d3438147438eda 0x1c8e3a687228e07 0x1caa389c74d0e25 0x1d3437e472b8e9a)) (q (w 0x1c363a6870c8dfb 0x1c5a3a3c74d0e8d 0x1d3439f47178e9a 0x1d36428801a8e7f) (w 0x6a208c4110035 0xe3c00d43938726 0x1db63ec801a871f 0x6a3b8c84f0035))))) (q (q (q (q (w 0xe4400d4385870a 0xe561ca801a8723 0x6a205c40b0035 0x1fcc00d4417882e) (w 0x1dd6423801a8ee7 0x6a3bcc8370035 0x208400d47819076 0x1e3642a801a8f0f)) (q (w 0x6a3c7c83f0035 0x210c00d47919096 0x1fce405801a8fb3 0x6a3cfc79f0035) (w 0x6420d401b8f7a 0x4e009841a8033 0x1d7a00bc0170835 0x61c3b1441b830e))) (q (q (w 0x15ae0c3856a8ebf 0xb623aec1870eb9 0x1a04227476392e2 0x1ef60c889b8889f) (w 0x202e35b85ef0b19 0xb0a410c1910b01 0x217241bc1911202 0x24e241dc5c70b86)) (q (w 0x6d241fc2a7054a 0xb4c4c58843805e 0x212e188836c908f 0x72c427c68d0b59) (w 0x17e423d862e90a3 0x262c19a82d090ab 0xb4a480c6650d42 0x23e24b8c1a70562)))) (q (q (q (w 0xd141b349b99212 0x293e06e84ac949b 0x205a528c3111499 0x1ba2529c80d078a) (w 0x12ec25c8491078e 0x14ec29a874294ab 0x22441ce886494af 0x296e0d282d294b3)) (q (w 0x297643285c11121 0x297e43585c110ad 0xe4a480c6511201 0x241248cc9190392) (w 0x81c10282db06ae 0x1a2430685d1114e 0x174445343578396 0x72c2d44a618c1a))) (q (q (w 0xb0a532c60d14c7 0xa4c4fb4a678322 0xa4e1c1837d050e 0xb7a4fbc3970961) (w 0xb3a51fc68f147e 0x1b5409d40398072 0x19043574a69859a 0x122c49b4a6b8afa)) (q (w 0x6242bf4937891a 0x12a40688647059a 0x147c2624a6d895e 0x29c648e82c494df) (w 0x24e60de81bf1271 0x624539c1b903c1 0x29de298855a94eb 0x245a53cc33b06f1)))))) (q (q (q (q (q (w 0x1a6427149178a46 0x29f6292855a94f7 0x29fe0c1818103c1 0x12b2540c5730c99) (w 0x13b453e4a8381a2 0x2a1e27684a8950b 0x166a544c1c303c1 0xc541b64a8b8cf6)) (q (w 0x4c00b878c951b 0xd1c3604a8f9136 0x2a4e34d85311523 0x157a49dc0d11275) (w 0x17943584a9589f6 0x1d141904a978bbe 0x2a66297855c8e8b 0x1aba54dc3530dad))) (q (q (w 0xd041b54a9d8bca 0x2a8634b86b2953f 0x94c35f4aa3861a 0xe1c2544aa5849e) (w 0x94c3624aa78716 0x6240f24aa9849e 0xa0437687389557 0x2abe0148580955b)) (q (w 0x11b4558c7330ecd 0xe9c37887549567 0x15f255ac3870052 0xca45244ab78bc6) (w 0x2ae636d835306f6 0x193254ec5df1539 0x8ac35b4abb8ad2 0x17c41d18946957b)))) (q (q (q (w 0x2afe1848aa0928f 0x274a560c04b0b3d 0x15f2561c253049a 0x11342cd4ac58ad2) (w 0x2b02564c447158f 0x183431b4ac18092 0x2b362b4857a9597 0x2aba567c11102a5)) (q (w 0x10ac2c04aaf8326 0x178435e4ad1884a 0x1a6c4764ad38bca 0x183436948ed867e) (w 0x2b5e1eb85a695ab 0x2b0256cc60d0b9e 0x12041fe4adb8ad2 0x28d633d8a3495bb))) (q (q (w 0x14b42ae84430d79 0x2ade2ef8ab695bf 0x2b862f9822b0d61 0x1932571c33f06cd) (w 0x1ac22bac6a70aea 0xf41c7497d92fa 0x2b9e356858095cb 0x2ba6184833d06cd)) (q (w 0x542567c251159d 0xfd2575c24f04a2 0x24fc5704aed88d6 0x5c3ba4ae18be6) (w 0x2af2577c0130032 0x183436b4abd845a 0x2bce33d89d295e3 0x6aa57ac53113f1))))) (q (q (q (q (w 0x6e40f34af78d1e 0x14c43604af985c6 0x2bf636d837e95f7 0x124e24980fd0961) (w 0x18d257fc33b0d81 0xa7c3d84b01852e 0x2c161b5881e9607 0x1f3a583c69b0d7d)) (q (w 0x6e41714b098db6 0x107c21188a29617 0x1d0c3be85f6961b 0x1822588c233161f) (w 0x17bc31c4b138f16 0x2c5e27d855a962b 0x16a258cc6950d65 0x2c762e78b1b8c1a))) (q (q (w 0x1cd2571c30915c5 0xdaa58fc27104ee 0x7442d44b218686 0xa545244b238c22) (w 0x1b6c34483531572 0x4c00b878e9573 0x1822592c87d0032 0x2c9e36086c30cfe)) (q (w 0x183426286670b4d 0x1b5a333c5cf07ae 0x1a2c3334b298cc2 0x2cae0dc81e48ccf) (w 0x1e0c19f869b164d 0x138a593c74111de 0x122c2544b2d823e 0x1b1431d86c2965f)))) (q (q (q (w 0x1b6c1a78a488d87 0xa241a78a3c8d8b 0x240a51ec6db052a 0x2cc6339832b01fa) (w 0x12a2599c7890c11 0x6ec0f34b35890e 0x2ce6281855a966f 0x2cee29685230e85)) (q (w 0x2a3a543c48b150d 0x1b5a547c89b0032 0xa241124b3d88b6 0x1b3444d4b3f852a) (w 0x1e8a5a0c5e90bda 0x19941694b4388d6 0x29b41818986968b 0x3f407f801a968f))) (q (q (w 0x2d2e14580b89693 0xdb25a6c6950d5d 0x3b45a44b4f862e 0x15be2f5856e9693) (w 0x4ea01cc03905a1 0x18543674b518116 0x3f44c082d096a7 0x2d56391819881fb)) (q (w 0x2a7a4b5c69112d5 0x2b0c1b54a9f84ea 0x2b1e1e18ac696af 0x2a625accaa71071) (w 0x2b242ae4a9988c6 0xea43a9877c9593 0x8cc0148b5b8bee 0xe8c4514b5d8956)))))))) (q (q (q (q (q (q (q (w 0x10fc2cd48a38be2 0x2b265648b5f8886 0x2d5a5b0c7830c15 0xfbc41a4b578682) (w 0xb6a5b1c389070e 0x8c40cc4b65838a 0x18342e785a696cf 0x2b663438ad896d3)) (q (w 0x1672532c5d114c9 0x1a4432086d70c02 0x1ac25b5c67b0d66 0x14ac2ad4b6d8626) (w 0x1b1c17d86a496df 0x147420685188d8f 0x14763bb85f68a33 0xb425b8c6431139))) (q (q (w 0x1c43b94b7381e2 0xd3c19489cc80e3 0x147c25b49cd8dba 0x2d1e1ce8b4696eb) (w 0x2722509c68d1425 0x272636e8353148e 0x291e342860d1479 0x18e25bbc39d07e1)) (q (w 0x14c45254b798bf2 0x9a42d281d496f7 0xd3c1be4b7d80ae 0x16ec3ff4b7f942a) (w 0x14c44ca4b818fea 0x1b8c3a783a89707 0x2e1e4c581b4970b 0x155a5c4c0890179)))) (q (q (q (w 0x19cc1684b8b8a56 0x6e44ed889c971b 0x19f44fc833b05b2 0x22ca5c7c3c50b76) (w 0x6b42c34b918606 0xe745364b938bf6 0x2e5e27d88b2972b 0x15725c8c5031721)) (q (w 0x161a5ccc1630a56 0x17045a34b9b8ada 0x118c3868406973b 0x3bc039810c973f) (w 0x2e8e34082d69743 0x27f2510c26d1441 0x74430c8ba59486 0x113e2278450974f))) (q (q (w 0x1b4c3688a2112c5 0xe742bf44519212 0x2eae23f86389753 0x12ba5d6c32f12f1) (w 0x14842ad4baf873a 0x2af41b64bb189de 0x1a4c46c4bb3862e 0x136426e84aa91b3)) (q (w 0xdf417c890489bb 0x13ec5534bb58706 0x2ee62848aa6976f 0x140c5ddc52b1359) (w 0x2efe2418564977b 0x1a1430b83d50b4d 0x2f0e0d382cc9783 0x1a145e2c60d0d99))))) (q (q (q (q (w 0xe2c1c48940978f 0x23e04788ac9793 0x1b4a56bc68b15ad 0xb125e5c6130a8a) (w 0x25c25e6c0dd0622 0x13f45ac49718ce2 0x5fc0b888410f76 0x2ed41664b599072)) (q (w 0x2f3e51a8848976b 0x4325e8c4ad1071 0x58c2ad4bd380f2 0x2f5e13e836a97ab) (w 0x16125ecc16306d5 0x126c0674bdb875e 0x18d25eec0e70562 0x15b42c54bdf84c2))) (q (q (w 0xe1c1c483f097c3 0x2f9618982c297c7 0x1622238c4710c6d 0x75c2ed4be78312) (w 0x1bc03a838497d3 0x2fb627d84a897d7 0xd9a5f7cbb71081 0x2fce19d8bf182c6)) (q (w 0x20e25e8c0f917a1 0x5bc3ce4bf5976e 0x265423587bb17ef 0x55c1c3838907de) (w 0xb64159890497f3 0x72c102820705be 0x16ec2e388490fe2 0xad416f4bfb909a)))) (q (q (q (w 0x1fc40e58beb17fb 0x2ffe2dd85c71092 0xe24600c52b096d 0x301633e8c038716) (w 0xc4c1b34c07907a 0xe2c0688bd09813 0x1a344244bd1870e 0x30362e488489817)) (q (w 0x1622607c4d51069 0x131c5fa4c118bf6 0x20f426588411827 0x17ec2c24c158cfa) (w 0x1b3436986511212 0x1a3442686d90c1a 0xe2425b851f0ada 0x20f460a85c90716))) (q (q (w 0x14ac60bc8410996 0xe24609883d096e 0x305e60b8c150716 0x214c5e48c131079) (w 0x3440864bc9982e 0x2fee5ff8bfa9827 0x132c41e853d096d 0xe2c1c48bc91082)) (q (w 0x2f2660b8853182a 0x1e74256817d1825 0xcec5824bff80ca 0x43416c815716b2) (w 0x1a3c1714b058942 0x19c37d87289827 0x140ee80ab0382 0x6e412c8b050016)))))) (q (q (q (q (q (w 0x167c2cd8b6301a2 0xe245f1805b095a 0xf941c683870716 0x300c41e40058b76) (w 0x131c033c8410017 0x776002883909a2 0x20d426a84cd00cd 0x2f244248c1503ba)) (q (w 0x6e40e58bce80cf 0x3014263883c8df7 0x2f261a982d8960b 0x2d8a582cb0517e9) (w 0x1eec4258be30156 0x5f40b9881f0f3a 0x2c14420815702fe 0x2a0c08640ab906a))) (q (q (w 0x17045f180ab00b6 0x134426a8839106a 0x2c1442083870716 0xb7a055c067108a) (w 0x19cc169484b8396 0x17046074a8381f2 0x2c144208067108a 0x1eec5118980979f)) (q (w 0xb4c41c864f1772 0x15fc0c48a83059a 0xe341c3884d17a2 0x20241568067108a) (w 0x1bea033cbcf0156 0x301c42040ab8712 0x28e237dc4d1098e 0x302c5fd4a3982fe)))) (q (q (q (w 0x29425dcc5b30b76 0x19f425b4a5182b6 0xacc1368224979f 0x72c0d182df05b2) (w 0x2fe40864bd1909a 0x12a45b180d10aa2 0xe2c5f1805b095a 0x2ee437d8839070e)) (q (w 0x10b43194b63906a 0x2f8c02d8bfe97eb 0x20e41c3838b1772 0x2f8e6078bb98df6) (w 0x2f8e5f18b051081 0x2f4415a8beb0409 0x1fc40e585a905be 0x2f462b6868d17c6))) (q (q (w 0x2f8e156867105a5 0x4340ee83fb1069 0xd8a0eec67b00ce 0x1eec3ce812b04fa) (w 0x4ae0ab817302fa 0xdac3dd827d17ed 0x207c095884109fa 0xb640ab8b590676)) (q (w 0x167c06881b903ba 0xe242de84ad0952 0x20e41c683870716 0x2a095c67b0df6) (w 0x212433d8b63099a 0x69c07382d28017 0x2f4400541dd8ce2 0x21040028c0e8017))))) (q (q (q (q (w 0x2f44424867b0016 0x1754002c6fb1072 0x1fc40958c0c8017 0x2102002c0050016) (w 0xb7a005cb0509aa 0x211441a85c10156 0x25cc15682d30c9e 0x1400583bd0076)) (q (w 0x1fc2055c0670df6 0x2c41a80ab1772 0x4ae0b9810c8157 0x2ac4048a4f0f76) (w 0xc441c83870716 0x1400583bd0076 0x20e45f780670df6 0x150c36640058df6))) (q (q (w 0x19e39381c28017 0x6ca055c16306d9 0x45406743fb8482 0x1dac3944115893a) (w 0x69c5f1449d88de 0x4c00c87808df7 0x1e023cec871002e 0xb3a3ddc0e701ea)) (q (w 0x2382167c1a7055e 0x1a3416d48458506 0x238624484bc9093 0x101a4b9c6850b4d) (w 0x2522527c42b09b2 0xf40d949498d1a 0x167c12c81c0960b 0x15b442841c18b36)))) (q (q (q (w 0x35c06f86f096b3 0x2ee627d898696c7 0x2f4624b80ed0de5 0xb125f5c2f10449) (w 0x1a4c491483f907e 0x2fde18d86b297df 0x2fe623581610ab9 0x135a5fdc0f51315)) (q (w 0x2d625ffc10d00f6 0x8c435b4b598b9a 0x301618d82c31807 0x2f92603c43f07a1) (w 0x1f4c605c181030a 0x1f4437d87e2981b 0x2872607c5bd0b6a 0xd445b24a1d81ea))) (q (q (w 0x60c34189ee982b 0x275c0ea49ef830e 0x147c26285c90baa 0x288c16f833b13f2) (w 0x12243ef868f0356 0x1a4c3268487055a 0x305e0c28679030e 0x27d618189f50961)) (q (w 0x3e454182d10b06 0xab43388c170fba 0x61c349864d090e 0xb422c1c1850cf2) (w 0x27d633980f913ea 0x1f7c60bc4cd0fb5 0x27d43ee8489073a 0x160c3f1857f072e))))))) (q (q (q (q (q (q (w 0x6040c2864d090e 0x19e42d982ad030e 0x3fc52d45838d26 0x262c5184a5b8ce6) (w 0x306e0ad83669833 0x3e460c4c1d8632 0x1fac33982ad0fd2 0x1b3a60fc7dd0b06)) (q (w 0x5a459c4c218db6 0x182c3b286f49847 0x167c13e844900d2 0x19ec53f81e50b3a) (w 0xc0c185cf0fca 0x83c0c381810012 0xe2c183e50b66 0xe00185d90fa1))) (q (q (w 0xb7c07a81c90ed9 0x2615686fb03ba 0x6040048ba90fc5 0x1fac34485b3030e) (w 0x307c00187db0b06 0x61c0c08ba8841f 0x142418c89868ecb 0x19ec2cf87b307d6)) (q (w 0x172451887e5175a 0x7943b287e30ce2 0xc3ed820f0fa2 0x61c0c087e90306) (w 0x307c2c187eb0b66 0xc51d87d48007 0x23e2001c5830fd6 0x284416c420f91ca)))) (q (q (q (w 0x3d43b681c90b07 0x1f7c34487eb01ce 0x23343f048e58d1e 0xff426a815708c2) (w 0x1f6c1df807f021a 0x15fc4f7859f072e 0xc0c381810306 0x1f7c34487eb0cee)) (q (w 0x1a343f28c0f0d1e 0x233647286fb0fc6 0xb34104823917d5 0x23963f481a500ea) (w 0x2d1c104807f0fb5 0x1ecc19a85090472 0x1f744bf898105e2 0xc3f48a83059a))) (q (q (w 0x1f942da81ab1446 0x1f8c15682df0396 0x33a004c8cd0012 0xd3417c8a270caa) (w 0x240cf8a31044a 0xc3f488e50eda 0xb7c0e481ab1446 0x1db2004c8cd055a)) (q (w 0x24472c0e701ea 0xab446682df0392 0x233618c83668013 0x1f82572cae513e9) (w 0x1f74459850309a2 0x1fac19587b3136e 0x193c16883030d12 0xd45054beb855a))))) (q (q (q (q (w 0x12040b780b70c66 0x16c3ed8795021a 0x29fc0f289ef04fa 0x99c12f8beb0faa) (w 0xc0c0818304d2 0xb4c10c80090fa2 0x1a3c3ef82ad0c9e 0x160c34687e5181e)) (q (w 0x1a2434787eb0fbe 0x7444ee40b79446 0x27763468a2284cf 0x167c02d83bf00b1) (w 0x1db416c826b03ca 0x6040c180e701ea 0x16f433d80b7030e 0x243e889dd0fca))) (q (q (w 0x2fac0e788e497d7 0x2b643ef40b7816e 0x2fae33c867d0fd6 0x1af426485310fc1) (w 0x169c3f586010d26 0x2fac34683d715b2 0x1f942e187e30ada 0x303e2e387db0b7a)) (q (w 0x14a43ee84cf0fc1 0x1a4c32686bd0912 0x614300860d0fd6 0x1a8c00c4c1f830e) (w 0x6b42fc876d044a 0xebc49485850362 0x1a4432684890fba 0x2dc0c387e9030a)))) (q (q (q (w 0x16a40e98beb0ce2 0x1f8c2b685a707aa 0x1f6c34680030b86 0x1f442de87e50b8e) (w 0x14ac3f046a38012 0x147c3f588ab0db2 0x121c32684b70d26 0x169c1df86a30cda)) (q (w 0x1a340c38185183e 0x16f43f2856d17d6 0x303c3ef85c70fb6 0x1f442e187e30ce2) (w 0x1a8e15680030012 0x26b2455c4fd1359 0x303e27e8beb8a62 0x1fac6078a390fc1))) (q (q (w 0x2dc3f4897f1476 0x120c0be80ba9473 0xfac20f8ab2983f 0x12ac257855f0916) (w 0x307c3f084fd02d2 0x28e43ea827d0f2a 0x19ec2cf859d0892 0x1543ee87b30fca)) (q (w 0x239407c80f103a6 0x1f9c3eb818701a2 0x79402d8a7f04de 0x1f4435181810306) (w 0x1f5e15682df0012 0x5bc3ea88cd0f65 0x1f7a3f3c15702f6 0x28ec26687eb13f6)))))) (q (q (q (q (q (w 0x9f403287d50fb6 0x1f5c08687e70f2a 0x16c53f81ab0676 0x1a8c0c0818303ca) (w 0x1f723ebc0090fa2 0x12fc07c87b31472 0xab43f4897f1206 0x2de3eb864f016e)) (q (w 0x120431b84d50dc1 0x2dc3ea827d0f2a 0x27bc2ce87db0c02 0x1a3c34687df0fca) (w 0x61c3eb86770d12 0x60c53f826f0006 0xe00487d10d46 0xfba004c56d15b1))) (q (q (w 0x67c10040b7884e 0x180428f86d28cef 0x1f5e21983b88d47 0x19323f3c3bf14dd) (w 0x23960c381850912 0x28e634985290d79 0xb3a537c5f70d61 0x155a167c6710646)) (q (w 0xd3c4f04a7f87ce 0x27865bf8a1512fe 0x3cc164831d0f65 0x1f4c0c0818501a2) (w 0x134c3ed4a158006 0xd4c48f47db8fba 0x16a422d83e0923f 0x307e037810c96ff)))) (q (q (q (w 0xb7c03a82b50ed9 0x1a340e58c1f021a 0x27be2dd89ee8edb 0x16c3e885c703c9) (w 0x6040c1810d0eda 0x5c44f787e5184b 0xb0c18e87b30faa 0x60450a87db1816)) (q (w 0x61400187d30fba 0x27be0018c0c8fb7 0x11c250acb7f10a1 0x27ec3f544718c26) (w 0x1eca5bfc33b06a6 0x5fc0b887e116f6 0x303615982da9817 0x2dfc3f586db06f9))) (q (q (w 0x1ecc0b888e50d26 0xb0c3ea80dd0606 0x6040c289ef058e 0x1f6e3ed80030fa6) (w 0x61418e80dd0591 0x239600187d30302 0x1d925bfc3bf16b1 0x1fc26b47658b82)) (q (w 0x6141634c27821a 0x30a600187d30302 0x1932615c5290ab5 0x190c4a04c2d8d32) (w 0x99a617cadf087e 0x19f43ed42678d1a 0x28d62da8a348fb7 0x2462618c03d0771))))) (q (q (q (q (w 0x1d943f14c338936 0x1fa44ab47658baa 0x1ecc60589ef0faa 0x6040c282c3063a) (w 0x27bc3ea80030fa6 0xb741598b3e8fc7 0x1f543f483530702 0x1f8c3f5868713de)) (q (w 0x1eca3f1c7db0fbe 0x6143f18171125a 0x1f5400187d30302 0x1db43e8400393de) (w 0x1db62dd85c70fca 0x11843b2829b0c65 0x7941fa86010fa2 0x4343f2805b0b3a))) (q (q (w 0x12942f7876d184a 0x30a4068864d0d5e 0x1ae433c86930dc2 0x61c0c081850306) (w 0x6063f084fb0006 0x60e4f786db0fa9 0x55c0c087eb0006 0x6040c187ea830b)) (q (w 0x157c235879502de 0x1ecc3f084fb030a 0x132c3ee800311ca 0x305c3ed87df098e) (w 0x1d7a001c7db0fbe 0xe343ae4181871a 0x6161c6841a8307 0x1eea0c3c38d0ad5)))) (q (q (q (w 0x19cc249438d81f2 0x124e2da8af28837 0x2eb22b5c68514c9 0x1a3c478475d8ce2) (w 0x1d962ef8a4e8ebf 0x228a3b6c5b51589 0x57c54f47958a0a 0x3f633980fc8f67)) (q (w 0x2e9a3ddc6db13c1 0x1a0c4e047d18d1a 0x1f560b889c88fa7 0x2b823edc67d11c1) (w 0x1a2422847dd8452 0x1f7e3428af088a3 0x16ae2d5865b0b5d 0x28e20eec2b103b9))) (q (q (w 0x14144a345af8d02 0x1f461ac87d08fc3 0x222a3f1c5051619 0x101a3f2c5bd0b86) (w 0x15fa276c4ed09f2 0x2e023f4c5690322 0x16d43f447eb9406 0x185c2a286cc9147)) (q (w 0x782470c6510c9e 0x65c16348e59586 0x23c60018b84832f 0x1df2496c6d9177d) (w 0x1bc1c949478ed6 0x2706335802f108e 0x15a44e4c3c50b35 0xfbc24389f693c3))))))))) (q (q (q (q (q (q (q (q (w 0x223c57749ef896e 0x28e632384aa93ef 0x293e03781c90409 0x157a532c5c31009) (w 0x13cc2544a9f89d6 0x25bc2544ac3880e 0x1c140704ac58a0a 0x672570c0030dc6)) (q (w 0x9e42374aef8452 0x19cc5c38a8295e3 0xab452d4af381f2 0x11ac0b3855e94b7) (w 0x9a40ff4b0d8a06 0x2e062f4897f108a 0x105c1c7851b0961 0xeec2584b858816))) (q (q (w 0x14c4295887e970f 0x2eb659c87cc974f 0x7fc5d381c712fe 0xdbc1b983770d9e) (w 0x1bc0868b8102ae 0x197c332866b170a 0x19cc0ee81a705a6 0xc8c2638a5b01f2)) (q (w 0x121431a4bbf8656 0x25fc20784150bce 0xdcc1bb81ff038e 0x1bc0868b8102f6) (w 0xb4c33582b1170a 0x134c52d80f90ce6 0x1b3a5c0c32b0646 0x2704086836f06ee)))) (q (q (q (w 0x22cc32e84971136 0xeec28d85030962 0x17a420784190f9a 0x134c07c86730bda) (w 0xb621ddc32b0606 0x19cc48c8b85038e 0x296c1dd897f0656 0x4341b78bbf1702)) (q (w 0x13945c3436f81f2 0x125c5e88117081a 0x3e4339836f0777 0xcac19184d314b6) (w 0x19cc1dd436f977e 0x19cc4e08b848777 0xdbc03783bb01f2 0xc8c1958bbf1702))) (q (q (w 0x240c2698a5b01f2 0x240a1b7c67301f2 0x156a1ddc67301f2 0x1b6c444451b974e) (w 0x27061a889069233 0xdbc44383bb12fe 0x5740b0879286df 0x4c00c879e8777)) (q (w 0x131252dc7af002e 0x15925c0c6870a86 0x1af25c2c47b0a26 0xf425c3c6990a66) (w 0x10842ad4bbf8eb6 0xc4ec4c0b8aba 0x24e6001893893b3 0x32371c0030dc5))))) (q (q (q (q (w 0xc373400d8006 0x24de00189368dcf 0x1ba2378c0030de1 0xc37746e98006) (w 0x1cd600187348ddf 0x1cc239bc0030e6d 0xc37647318006 0x1cb6001872c8ddb)) (q (w 0x295210bc003042d 0xc5934a558006 0x23be00188ee964f 0x2ab258fc003163d) (w 0xc55a4aad8006 0x20fe001883e956b 0x23ba001c00316c5 0x18fc4c84b6388c6))) (q (q (w 0x1bc0e482068c7f 0x23bc1cd857a9323 0x305e1a28bf08737 0x167a612c6ef0e69) (w 0x9ec4774c298792 0x15746058c359566 0x30e604e8152986f 0x1fe261dc8a705bd)) (q (w 0x18ca61ec8770322 0x8dc3194c3f8c36 0x1b8c37a4c418486 0x66c37787209887) (w 0x1cd43878ace988b 0x1f62567c6ef0dd2 0x221c00c8013002e 0x31263788406988f)))) (q (q (q (w 0xc944ea4c4b887e 0x19e433d889693ab 0x19ac32e82dc989b 0xb140138c44989f) (w 0x6bc2c44c458586 0x1a4c162881c98a3 0x12da629c6b30c8a 0x315633c85390782)) (q (w 0xf141e380030309 0x31660608ae098af 0x316e29385210ec1 0x182262ec681122d) (w 0x7144a54c5f84a6 0x26824a5c2d91372 0x318e2848c6181ba 0x3122632c9090dad))) (q (q (w 0x1a344254c678732 0x31a627d8bd49097 0x31ae33980ff0961 0x170c636c29b1005) (w 0x17a423f862e98df 0x30c42c34c718bce 0x17ac2f3840f0b0a 0x31ce1a9889a9863)) (q (w 0x2f6a63ac4fb0955 0x17ac2f3866f0b96 0x226c5d38ba297b7 0x31de259833b06a6) (w 0x1f3263cc5291745 0x14c1f04c7b863a 0x31f62c4888e80a7 0xfdc0f081890322)))))) (q (q (q (q (q (w 0x17a42d485a70372 0x298a1fbc5eb0bce 0x1940f44a638d1a 0x32062e485a898ff) (w 0x169a641c19103d1 0x17ac2f485a900ae 0x321e07887cc990b 0x132c5924c899376)) (q (w 0x27e4298853d110e 0x226c20c8415081e 0xf42645c33b06a6 0x3222646c7610eb2) (w 0x197c01c4c8981a2 0x322443840398c9e 0x5842af4c8981f2 0x31b62de8c6c991f))) (q (q (w 0x1612648c531188d 0x17ac2f383af0cde 0x9bc63f88629927 0x106420a829f14b6) (w 0x17ac2c38189081e 0x13f42af4c7f8bce 0xfe463f4c9582ce 0x179c2f485850c5e)) (q (w 0x27421fcc8030bd6 0x179c0f483f50312 0x2746032846b0bd6 0x79c63fc1b905b1) (w 0x22cc44d4c9780ca 0x174c64b88629933 0x200c645826f07f2 0x106420a829f14b6)))) (q (q (q (w 0x218a1fccc6d081e 0x240a4e8c3af13a2 0x21c427d84af01a2 0x161c1cb8b0513a2) (w 0x18ac1ba8c470b0a 0x87413783f90dbe 0x296c40185eb0bce 0x103c20c8415053e)) (q (w 0x14c42ab437598da 0x31c42308c4709f6 0x103c2f485d30c5e 0xfe62f38419082a) (w 0xfe4431806515f1 0x17a42f686cf1136 0x16241cb84ae87f3 0x2c2c0f081890582))) (q (q (w 0x311c44d84fb1166 0xfe436f86db0c56 0x19c4337881b10e2 0x31b41ba864f0cae) (w 0x103c137829f14b6 0x322c2f38419082a 0x1b3a1bac88f1006 0x17a42f683f98d12)) (q (w 0x17a464583f893a3 0x206a57cc6db0bda 0x218c1ce895515ee 0x322c26384cd10e2) (w 0x2c941ba88030ad2 0x255620784150832 0x1cd2585c4cb110d 0x32241694c6d8616))))) (q (q (q (q (w 0x27d44384c71855a 0xf401c8303136e 0x12fc3e68c71036a 0xab416e864f0cba) (w 0xdd42b88c8b043a 0xe64aa8af91136 0x322c1378c7f03c1 0x200c1ba81910b72)) (q (w 0xe614d80391036 0x1b3a1bac54b0dad 0x1bc45df45b98d0a 0x2be60c8881a92ab) (w 0x320a5dfcad710c5 0x172443189f700ca 0x105420785b30b9e 0x2c142c24c718832))) (q (q (w 0x179c10e8b058b0e 0x1a342d44c7f8bd6 0xe444a85e90bd6 0x193c32b82dc992f) (w 0x64444785871937 0x325c0dc81e10312 0x200c64585e704de 0x31fa64bc5eb0536)) (q (w 0x325c637888f1936 0x31be15c8c8b0536 0x193263fc4d310e1 0x31c452d4c978922) (w 0x1054207826f053e 0x31bc01c88950832 0x1b5c44d4a5b9006 0x31c6077810c98df)))) (q (q (q (w 0x296a47fc8ff0e99 0x322c5124a5b8536 0x296c40d8039112a 0x39c07a874c8073) (w 0x322e1ce888e94b7 0x21c264dc34506c9 0x121c244866d0ce6 0x169a64ec5eb0bda)) (q (w 0x327e2f485eb0d1a 0x105425984d507c1 0x328e265887c9943 0x327c3468c851942) (w 0xe5c1ce8c7c9943 0x253463f4c7d8bce 0xefc20a887d07c2 0x21c40c48c7c929b))) (q (q (w 0x118426381e107de 0x218c37085c70c5e 0x179c44d894d07ae 0x3284443880304de) (w 0x32140dc83bf0072 0xf5e2f485eb0b52 0x1b5c4a6c33b17b1 0x17a42f683e10982)) (q (w 0xe4418826f082a 0x206c1568c9c994b 0x2f6c44785c307ee 0x19f425b848910e2) (w 0x17a42f58ad710fa 0x329456b887d0a56 0x17ac2f48c8507ae 0x3284443880304de))))))) (q (q (q (q (q (q (w 0x24d21ebc68d077e 0xf5c64f43f784de 0x118c49b8bec87af 0xfbc030806308ce) (w 0x131c438839d07e2 0x17741df84cb110e 0x218c2d98803109a 0xf5c2e4888f0b9e)) (q (w 0xc0c27d8a6c990b 0xcec4388365073a 0x206c15682dd1506 0x9bc0f081890322) (w 0x2c2c44780391062 0x17a464285b10372 0x173c431868d0bd6 0x200c1eb85b30b92))) (q (q (w 0x2bce1568af2990b 0x6441ce881b10e2 0x223c40181e907e2 0x147c29e8b40993f) (w 0xc4c161864b096e 0x3122650caf31036 0x30421084d90882 0x12a425b84bd07de)) (q (w 0x1774244839d095a 0x2be46504ca5909a 0x18c652887115e6 0xf84007803f193e) (w 0x20c41378415077e 0x223c43188030072 0x3142ba4af990fa 0xc0c284897d15c2)))) (q (q (q (w 0x12b425480d1059a 0x32745418871073a 0x644030881b055a 0x7840f381890042) (w 0x19f457c85b10372 0x17a43468c8510fa 0x200c137884d0bd6 0x173c431862b0b66)) (q (w 0xf5e1eb85c9111e 0x23542c345b18ba2 0x179c1118221111e 0x17a45314af98bd6) (w 0x321c1664a638bd6 0x16c45314c859036 0xa743d743d787ae 0x2dcc189881a8b63))) (q (q (w 0x197c32781650f9a 0x20c4137836b0606 0x9bc2d883650072 0x20c41a280391062) (w 0x1a2444d45b18072 0xc4c41845b18b62 0x11844a14b738072 0x17a414e862f0f5e)) (q (w 0x250e01c88310bce 0x17a42f685430dad 0x321c1a2889a990f 0xdb419d8163110e) (w 0x16c41378b7306ca 0x20c2643c0391062 0x1b3a64fc039068a 0xcec64f889b0db2))))) (q (q (q (q (w 0xd92650c5e90bda 0x20c41378ca10626 0x9bc5ec4ca18072 0x328444380391062) (w 0x327c1ba889a994b 0x321c6508ca50676 0x106420a85e90bda 0x40c3784c878b62)) (q (w 0xab416d4c9f880e 0x223c3388af8994b 0x329e19c883095f3 0x16c4654c2ad05bd) (w 0x15f22d8cc871036 0x218a643c22f0466 0x16d42dd888f1926 0x17b4343800a9927))) (q (q (w 0x195c16d400b8bd2 0xa9415389389957 0xb1c338881a995b 0x62406080c90b0a) (w 0xe7463e86e9111e 0xfbc0308063072e 0x1d043b4846f07e6 0x12dc56285330ec2)) (q (w 0x21c424487db18aa 0x179c2ee83c509a2 0x1a4c443884d0bd6 0xf5c44a867f0b7a) (w 0x27e2657c8871946 0x286443e4cb1868a 0x28465788629967 0x88410e80390542)))) (q (q (q (w 0xb8a657c5b11006 0x13246574cb586b6 0xc5c4774caf910e 0x1a4c6578cb2996f) (w 0x20c2657c0391062 0xfde657803907ee 0x25323f4c39d0fd1 0xb6401c883104de)) (q (w 0x120c36c862e929b 0x221a317c5e70bd2 0xfdc44d862f129a 0x88410e85b10542) (w 0x310c03442a18072 0x16c6072874c87ef 0x18be34a84f30d5d 0x3212621c62b0541))) (q (q (w 0xd9418183130632 0xe44188c8584de 0x17b419d83f8995f 0x134443843f98bd2) (w 0x1b3428f84b70912 0x1a0c2f485ed0d12 0x2254005887d078a 0xa842e9886307ae)) (q (w 0x2e4a688871886 0x32ce1eb84d50bb5 0xe441883f91909 0xa8465981f907f3) (w 0x2c4a688871886 0x9bc49a8b0a8017 0xe4005889b1062 0x21c409388b083f3)))))) (q (q (q (q (q (w 0x34407880f90f9a 0xdac1b2830305a2 0x21f401c883104de 0x20c4327834503f2) (w 0x32d4005889b0072 0x2c01c82230442 0x9bc1898c9a824f 0x2c44d80391062)) (q (w 0x18f2093c1271036 0x168437486bb0182 0xf141f881db00c2 0x174c2c68863072e) (w 0xcfc1a1888f0e62 0x6240c781910316 0xc4c16182c506ca 0x177440182ad1036))) (q (q (w 0x9bc42685eb0bce 0x225433f82a10b66 0x226c01c883107ae 0xa8c0fc887d0016) (w 0xdb2005c1270cae 0x20c413781f982be 0x2c14e87af0072 0xc4c156881a8017)) (q (w 0xe441881270016 0x1440f881d48017 0x7cc0f58586824f 0x6e42958a0083e3) (w 0x22542dd867b0016 0x179c0f842a187ae 0x22a20f8c00b0bd6 0x191c25b851f0db2)))) (q (q (q (w 0x6e42f485ed0b3e 0xf142dd867b0016 0xa8444383d7112a 0xa8643184c710fa) (w 0xf142cf86411431 0x226c33d800b0372 0x16ec01c88310542 0xa861eb889510c6)) (q (w 0x134c15084c710f9 0x22a639b878a8543 0x16224a6c05707c5 0xd92585c1f303d6) (w 0x193c32b831311ee 0x223c57c81f11036 0x16ec26a88629887 0x310a642c3d7112a))) (q (q (w 0x7cc01c883104de 0xf144314c438016 0x326e26584d510fa 0x6e46218cb3946a) (w 0x310e1eb88950016 0x122425b86bb195d 0x132c64d887d0b42 0x310c40181e10312)) (q (w 0x2c0dc826f190a 0x21c41eb88950cf6 0x1b641fc4c438542 0x9bc2de81e10312) (w 0x310c44d800b0372 0x32821fcc3d7112a 0xfe440181f10c9e 0x200c0f98af91036))))) (q (q (q (q (w 0x32cc447800b07f2 0xf5c44a800b0372 0xc4c64c41f1910e 0xcec40d89d109f6) (w 0xee42c68caf0ce2 0x784315800f0312 0x8840f9880303aa 0x9bc2f585e7081e)) (q (w 0x20c40f8800b0372 0x225443185bb0072 0xfe6150887107ae 0x191463e81890585) (w 0x13ec18986b31772 0xfe461886711036 0x7c4150887110c6 0x24f21fcc0391062))) (q (q (w 0x1a54478859f079a 0xa406b84270c82 0x26845dc86b30d6e 0x6e442685dd0626) (w 0xf5c44a867b0016 0x20c41fc83e50ae2 0xa8443884fb0072 0x24c42c343cd83e2)) (q (w 0x179c57c86711006 0x2c0dc826f0bd6 0xf3440d49318ae2 0xf361fc85d31262) (w 0x206c1cb83131771 0x16f44018af91616 0x15c41fc85d3079a 0xf5c44a800b0bce)))) (q (q (q (w 0x20c40f882a110e2 0x13ec4a143cd8072 0x7c415088710c5a 0x2aa1fcc39707fa) (w 0x20c40f8826f16e6 0x58c0f840ab8072 0xfe2316c0391062 0x28d41df8221024e)) (q (w 0xf5c44a83cd111e 0x7ce00581f30372 0x23f41fcc4cd10f9 0x344150887103e6) (w 0x7ac055881b059a 0x13ec5d741f38016 0xb3406881f310c6 0xf3444782a110e2))) (q (q (w 0x7ac055881b03e2 0x18b41b641f38016 0x20c413781f30606 0x237c3e641f38072) (w 0xe4418815702d2 0x8841eb800b024e 0x182c35d855a824f 0xb9439b878b09da)) (q (w 0x49c1b6836b04b6 0x7cc40181e1031a 0x21342ee80ab1036 0x1124150887104de) (w 0x16d451a867b13a6 0x223c01c883103e2 0x6e41eb8895079a 0x1a4c358400b8016)))))))) (q (q (q (q (q (q (q (w 0x2ae37787288073 0x1f32093c4ef13b1 0x140c3e641f18656 0xa86294855683e7) (w 0x200a1e6c33b15e9 0x13ec5ce43d795f2 0x1aee2948b8e8c5b 0x237e2bf8b670af5)) (q (w 0xc0c19581f31165 0x24c615282c283e7 0x250e29686030d79 0x27461ce84f3165d) (w 0x79257cc6ed0eed 0x1bbc58f4b0b8b32 0x2ac6558846e96cf 0x2dce0c983a50afd))) (q (q (w 0x2e3e0df83cf1469 0x223a583c33f160d 0x13643574bdb97b6 0xc2c3584c318d2a) (w 0x193c16e4c438d2e 0x2354338858c98fb 0x13e42af48d5911e 0x3266298889a990b)) (q (w 0xd9a46ac39711a9 0x111c1f74c9b8676 0xcfc39a4ca18882 0x1a2454d4caf8686) (w 0x218a54dc5e90bda 0x12245624bdb97b6 0x2c36f83809967 0x28466518a1102fe)))) (q (q (q (w 0x28444438ca71945 0x158431a4a11910e 0x179c2f486d91682 0xd9a2b0c89b0016) (w 0x15820a7c14f028e 0x221c508889b0d12 0x221e0af83668ac3 0x16cc2e385c107ad)) (q (w 0x15740b587ae87af 0x28462b084610902 0x2b2462e8271186d 0x17741a2893502c6) (w 0xf94476867d109a 0x22542e9888f0ad2 0x14a450886330b9e 0x179c2f4800b0ac2))) (q (q (w 0x302c5b14b419006 0x2e6462e827704e2 0x17741a2893502c6 0x158429488ed109a) (w 0x157423587ae9947 0x2d046518862994f 0x240a5a0c8031136 0x31dc64481f318fa)) (q (w 0x29e263ec561055a 0x158400589f903e6 0x2d0463e883083e7 0x28443194b419136) (w 0x2b2444e8c3698fb 0x229462e86411552 0xd1450c893502c6 0x23b433e884d0bba))))) (q (q (q (q (w 0x212c44a85610a52 0x2b265a0889b055a 0x7cc61bc157162d 0xdbc43885610a52) (w 0x153c5a08ac91062 0x16720f9c5611136 0x176463e4ac98c82 0x2d0600585e70bd2)) (q (w 0x302c63ec44311dd 0x1b0c62e830f1552 0x305c49a81631732 0x21342ee88ed068a) (w 0x158444d85290cfa 0x21c249ac1f31036 0x13ec63f4c5d932a 0x2c1bc83031166))) (q (q (w 0x5c45d64c7f8ac2 0x158444d8c7f02ae 0x4404388ac975b 0x1a3416c81d311fe) (w 0x13ac438889501e6 0xcdc45984fb0d76 0x1ebc0bd83790606 0x8745d6886317f2)) (q (w 0x14a400584190446 0x20c40f9889b0ac2 0x20c42b08c77126a 0x31743e64087926a) (w 0x17b419d837483e7 0x1a2420c84150bd2 0x15842a780870966 0x2ba427788ee866f)))) (q (q (q (w 0x156c605827704e2 0x58c5cc843f06d6 0x17741568c9d096e 0x14ac344867d109a) (w 0x58c60443758ac2 0xdd4426c81b0bbb 0x20c42b080871006 0x2d044314375866e)) (q (w 0x32742b58895113a 0x14ac34485eb055a 0xdd44188561010e 0x15844188337109a) (w 0xcdc2a58a9a866f 0x12cc2a78419082a 0x1672043c0870ac2 0x158219bc25504b6))) (q (q (w 0x58c2b0437597e2 0x21360df8c288ad7 0x13ec456c4c710e1 0x1584043887d17aa) (w 0x13ec43849359062 0xee25a0c4c70ab6 0x4342638bad8062 0x5ec6534c09881e)) (q (w 0x13344318c0902ae 0x6240c8888f0b1a 0x179c16282c301a2 0x21c43e85610bd6) (w 0x206c1518657126a 0x21f43478af705ba 0xde2604c803010e 0x2c0ab816703e2)))))) (q (q (q (q (q (w 0x7c62b08b410ac2 0xcac43888ab0f99 0x1ebc0bd8379098e 0x21f42b0800b03e2) (w 0xcec60441f1810e 0x18b446a8bb89683 0xdbc43884cd10c6 0x17ac2f382230442)) (q (w 0x21c43e85610a9e 0x7ca110c9351682 0x4340ab8171098e 0x23fc03a82c501a2) (w 0xb6416e81c90546 0x21f419d85610d1e 0x206c49a8b41010e 0x2fe43d741f38442))) (q (q (w 0x1334086886300f2 0x886068856102ae 0x88e3d7817b17a5 0x1574266886308d6) (w 0x88606885610442 0x226a0f8c1f11269 0x24d446ac35313f2 0x1f320f8c1f103e6)) (q (w 0x15840ab8171132a 0x77464583f49683 0x1bc3d7874d08d6 0x158402d807500f2) (w 0x24d446a8c089853 0x31cc16e4c0983e6 0x88a62ec2a30c7e 0x88e266886317f2)))) (q (q (q (w 0x223c27e8baf10c5 0x16343e68871099a 0x23fc01d80ef01ee 0xb6416e81c90cae) (w 0x1a3c2b085eb0bce 0x13140198c3298e7 0x72c04f894d0166 0x1ebc0bd807903fe)) (q (w 0x1534266886317f2 0x106420a8c7306a6 0x1a3c2b0854f0016 0x88416481890446) (w 0x21f43478c5d0ac2 0x7c440d81f3010e 0x254a0f8c9351812 0x7243af81ff0546))) (q (q (w 0x3943a6806f0016 0x12ba0f9c0d101de 0x19c44814221873e 0xde419d88d48447) (w 0x7c4181800b1682 0x21c43e88ad126a 0x106604383f883e3 0x296c04a8109147d)) (q (w 0x103c10e80f501e2 0xab4043887d0016 0x223c27d8b948e9b 0x218c3a682d10ce2) (w 0xc0c13e87af0832 0xcec2b5836706d6 0x21f434782ad0356 0x10662b08803010e))))) (q (q (q (q (w 0x31ba2b5c39d1189 0x106440d474d8a62 0xcec3a644199062 0x7c428f85e90bda) (w 0x21c43e868f0ac2 0x16c607785b08bdb 0x2f5a2eec5dd0ac1 0x17b42ee474d82d6)) (q (w 0x254220cc4191062 0x32622eecbcd0c96 0x147c2b085ed9536 0x21f445681f10832) (w 0x11ac54a4419810e 0x1d7e0ab816f0f5e 0x13344318c29021a 0x1064043887d01e2))) (q (q (w 0x11ac54f48c58ac2 0x24c3d7813b02d6 0x874086807500f2 0x158210ec561081e) (w 0x307c47f475f8ebe 0x1d418183750676 0x218c3af810d043a 0x21f434781f3099a)) (q (w 0x231440d8419010e 0x2d1c44741f39062 0x133443186330baa 0x179c2f4855f08c2) (w 0x1064043887d0016 0x1f3427e883102d2 0x206a10ec56103e6 0x7cc3e6821d0bba)))) (q (q (q (w 0x17b20f9c5611062 0x7cc2b081f10a3e 0x21e043887d115a 0x2b5c43e852b1421) (w 0x171c44a88630c66 0x179c2f488030b7a 0x21c2d9800b0bd6 0x14ac1fc41f18ac2)) (q (w 0x12043d7816b0aba 0x16ec431863308c2 0x179c2f48a63112a 0x158404385b30016) (w 0x37c37441f183e2 0x226c27d82a083e7 0x18cc31884610db6 0x16cc00585e70bd2))) (q (q (w 0x16c210ec561010e 0x21c2d9800b1322 0x20c410e887c86eb 0x2efc44a421d83e2) (w 0x17ac2f485bd0b8e 0x18ca1fcc0870b66 0xdd40868079090a 0x103c2f48171099a)) (q (w 0x153c00585e7082a 0x200c04385b30ac2 0x31ec630400b87f2 0x133443183d71036) (w 0x87400587cd09fa 0x158404381f11062 0x170c2e38bda8017 0x2c4388c93112a))))))) (q (q (q (q (q (q (w 0x200a0f8c0870b66 0x324c44a81f114c6 0x21c2d9800b10e2 0x11402681e68017) (w 0xc54657408787a2 0x12c62c41f186da 0x19f417084b7043b 0x1f6a18ac0050912)) (q (w 0x1d6407080870182 0x1420387610e1a 0xf5e01581e886eb 0xfe61b5812306c9) (w 0x179410a872f0c99 0x1d541d48ac2881f 0x12dc22488c8882b 0x178c20744198a72))) (q (q (w 0x16c62798b188ac3 0x1d6c20389d107a1 0x1ac22f4c6f10bcf 0x28ec3dc45eb8be6) (w 0xbb415545ed8f9e 0x7a412681c28e5f 0x1b741be475f83ca 0x1f3602681e48f5f)) (q (w 0x2e1a401c52b0ff5 0x1a5c537481b8cfa 0x1ccc47787771063 0x1a5c358486389e6) (w 0x79c10581c290e3 0x82e3af8aef033a 0x101c43ec72b0ebd 0x223e2f085990892)))) (q (q (q (w 0x542418c3091061 0x27419e836705d2 0x82a44ac271163e 0x1b9c37787250e42) (w 0x5e41a987ae9137 0x1f1c44088910656 0x79457781e68f5f 0x8c1f588f0915b)) (q (w 0x1a343448896918b 0x7c41b548d585be 0x1b0a0f8c8ed163e 0x112447748ff8b32) (w 0x24d61c488c915a6 0x1d7a155c6ef0555 0x1cb422687250b36 0x7940f4824d11de))) (q (q (w 0x27e412d8934929b 0xc5c2f549359192 0x32455d83d08bd7 0x101c3b086f10eb2) (w 0x12c46486930892 0x12ac212800509e6 0xe94170867d096e 0x254e24484ad073a)) (q (w 0x1f624c8c00b1461 0x2fec4c581d301ce 0x2224156899111aa 0x13544954a119106) (w 0x12c1e58c9e9463 0x296e1ce88d0947f 0x3c4531c32f14d1 0x13543df899102e6))))) (q (q (q (q (w 0xe742b884eb14b6 0x284252dc5711462 0x173c30685a70ca6 0x222451f88830d0a) (w 0x26ec52d881310b6 0x1094002895309e6 0x19f425b83bf0956 0x12b41ce83a505c2)) (q (w 0xcac53449538912 0x5fc2f68a1181e2 0x24545084a3f86ba 0x28fe1ae8a3f0f8a) (w 0x1934064800d081d 0xe944a985e50bc6 0x12dc02584ad000a 0x103e17084890cfa))) (q (q (w 0x1d8438c87270415 0x40c47849538e66 0x1cac1054a5b800a 0xfac1e2820a9537) (w 0x101c3958723127a 0xac5858c8c8e47 0x1124391839f0046 0x2a6a54fc4f31192)) (q (w 0x2a6e0c381850e32 0x12c2128005153d 0xb84244867d096e 0x12c2128a5a953f) (w 0x193426d895294b7 0xf1444d80c91536 0x136e52d83c107d6 0x7942cb887d0309)))) (q (q (q (w 0x3c41568c1890fb 0x20ac41985ed0ce2 0x218a4a9c00b100e 0x296e27988ef0612) (w 0x1cb254dc30910e1 0x1d7c392876f1062 0x93413b8a5b0796 0x8c01581e903ca)) (q (w 0x19f44a984db084a 0x136e02584250912 0x1dbe1cf83c11891 0x1454f89bb09b5) (w 0x19f425b84ab095a 0x136e20782e10912 0xe7c0158b0b07a1 0x11243b087230eb2))) (q (q (w 0x19f425b804b1192 0x88a391c2e10912 0x17b43d780f10656 0x1f543db47af86ba) (w 0x2c3d78813103a 0x109400287230f5f 0x23243d7472389e6 0x8c1f5893d0892)) (q (w 0x136c4dd84f30e46 0x12ac2568425000a 0x103c244867d096e 0x1c8e078894489b7) (w 0x177c4dd87cb0d62 0x178c32682a30ce2 0x22342f284890cfa 0x103e20784db1032)))))) (q (q (q (q (q (w 0x136e1e581bd11dd 0xf5a033c0670e61 0x172c1fe43d78046 0x1ec444b807b0902) (w 0x2842418c89110ca 0xd4c16e4a1182e2 0x12ac27d840e953f 0x74c2d6440f8912)) (q (w 0x1a4457f82dc9587 0xd4411246598cb2 0x2b5e00582dd069a 0x36c27a85071891) (w 0x7c01381e889eb 0x1d7c1a288fe8a0f 0x9c413b87310e4e 0x7c013850703ca))) (q (q (w 0x9c59548ff8096 0xab418a891b003e 0x246a585c8330a12 0x2dcc52d4b19855a) (w 0x246c1e585971132 0x14140dc82ad11aa 0xf0455883f49683 0x9c413b8b40968f)) (q (w 0x7c013850703ca 0x19f425b8005062a 0x2c40344b418912 0xcf40e18b1f03ce) (w 0xf041e581530682 0x158427a843f0896 0x1bbc00686f70e4a 0x49409481210dce)))) (q (q (q (w 0x3040028b4101b6 0x122433e84b70096 0x178c326412185c2 0x223c46441258bca) (w 0x12c002850509e6 0xc5400f802703ca 0x122425b82b9081e 0x4a6284867d05c2)) (q (w 0x233a0f8c15b03e1 0x19f425b84a907d6 0x96c398444b8912 0x23244fc8aa3063e) (w 0x343748561136e 0x122433e84b70096 0xa462c800505c2 0x103c06081290952))) (q (q (w 0x12dc02580050572 0x4a617084890cfa 0xb2a37bc2730e61 0x7c2447c18b061e) (w 0x1447f8c590dde 0x201c47680c10096 0x12dc094840f1032 0x7c617084890cfa)) (q (w 0x23b60c5822b0595 0x1cc247fc69b1521 0x101a548c8ed1552 0x1b0c36084490d32) (w 0x192464388c48d33 0x62c16382cb03d2 0x2a4434c83490e62 0x8b40f44a9191fe))))) (q (q (q (w 0x12b42128a909683 0x12c37886e90956 0xb84244867d096e 0x315c6164a91800a) (w 0x12241ce83990ede 0xe7444d4b8781ae 0x2c4f54b958052 0x2efe0bf810c93d7)) (q (w 0x2f361f583c50ebd 0xf1401385e91135 0x16c0dc880d03ca 0x206408682d909aa) (w 0xcec224817f01a2 0x1a4c4fc88c9158a 0x103c40980c103e2 0x12dc0258129000a))) (q (q (w 0x4a617084890cfa 0xb14279830b1269 0x63c0c58a91054e 0x12ac2568425096e) (w 0x7c633e8ad30912 0xa94279831b1269 0x12dc0f882c70596 0x12ac25684250cfa)) (w 0x1f18912 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(4,1148544913942175945),(5,235),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,103366240837765),(28,8523710524),(41,963883583378350217),(51,32040297616812779986280454),(56,7416347802642181816360),(67,807168341448865030987638505513),(71,544759511306622050728527675525),(79,13825794191),(85,1328598175166021636),(91,4021858626415561875526),(117,1098981675319402643),(125,99517413433477),(126,8634035592734449189021),(138,986386185466314899),(144,246385371101296419590376248674654487912469),(146,64878367359026),(147,2576140873485902440565880637571116),(148,3407759281619072626041672803188777),(149,123705595429000),(167,52231164887063),(192,222108194734179),(193,218259904036963),(194,224307217989731),(195,213861857525859),(203,454892702778163205),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(213,16510337205),(224,727944410248868925175312482310),(225,1324114368627269638),(238,125906229469331),(248,314468205518176315940698136596),(249,119989023840511190087385094),(252,35738154827793),(261,48855051566222284086320996748709904388),(263,1148515765876817952),(267,1806001728584532012),(270,21460868502579972841578500),(271,103915929854108),(272,414377899861377029),(273,125906699329684),(286,73752924623199418436657316),(307,1071984270167023791),(329,9445786914167584981137),(336,572010485164728400),(341,19949416080169151068422148),(358,103366241058964),(359,1031430430090764457),(363,69826907979838),(364,1556646),(368,51682885672982),(382,9076897086833086128283),(383,936835043887792261),(394,28412966877247168575610884),(402,1053948428361777309),(408,864795044384964763),(409,105565801316508),(411,4353900032388126728239),(412,8523538497),(423,1148546560793501868),(427,1148546563343458440),(439,1008923427472842921),(442,649855940684398061813355949069501236170217301732237680644),(450,80273342496835),(454,99515802632276),(455,108311694327940),(456,109411205955716),(457,116008275722372),(458,124804368744580),(461,1204384537726240838788763832915610642992709676),(467,11953868503918762827780),(468,11953940561512800755716),(469,11953940565911115702276),(476,954875284611965060),(477,85771571437601),(478,1026937276696404100),(486,12818833505),(488,12027736546106405347334),(489,12027736550504854511622),(491,468412297619251205),(495,1035945575865450695),(496,963883583378350214),(497,1035941177416278150),(507,21763099804354644795244548),(508,292768063861006357),(509,810740302977540228),(515,15053020595190753755202),(517,112709740839044),(519,415979288739577498482359214100),(520,113809252466820),(522,67792777968062397151519314978296840196),(523,120406322233476),(524,572022029701234767),(525,8117535783463230546077),(549,475397992773659041519031025673),(551,38387453479846891496267846),(552,9445881512302029979820),(568,9445881511201511907504),(585,60480052568102),(588,74357940935341591244529842),(590,10884011393588319059984),(591,981902380739747986),(604,51682885550102),(607,1098984424098644125),(621,144296839210555928168030771995941166981159),(622,52232909922324),(630,123314344747336099095494722),(634,2150165700526935801809428260470790),(643,468400752277233669),(652,123160135106716),(653,1144031959606591520),(654,1747456585514975276),(688,14757926742553046450194),(693,3837377677628765970468),(695,15436906723),(698,35667333523754324494532645),(705,11141111895),(708,1062977070777794724),(711,58337681405923517195878537),(721,77380661420841874503508146),(725,1071984270166769830),(727,69826371133527),(728,6107603004),(732,9445881521099197178046),(750,436895897461628957),(755,67792777973018993122619759036782362630),(757,67076987822125),(758,815237302917267484),(763,1639370194458083372),(767,130307430383788),(771,1648386740300070990),(772,1648378493358686254),(773,1648386740299874350),(781,1144045712428351662),(790,815207064401518665),(791,7248502869),(798,463922444504735766),(799,69825297104947),(812,1130501371528659038),(819,1148544913472413897),(827,8560104498502420471974),(844,8275537590727082831315641160974398),(849,1153061705090981983),(850,139654822838458),(861,572013784035156041),(865,69826371108926),(866,9408947491757964665004),(867,141304090280127),(873,1153061708313116862),(874,125355601207437),(881,1751936540138848260),(882,869299193499615293),(883,1769950938648330244),(884,1787965337157812228),(885,414377898519330836),(886,1751958533056086060),(887,1823994134176776196),(888,1842008532686258180),(889,945855437886095507),(891,119687567112827634096349201),(892,3252489),(893,125906229469332),(894,3350793),(897,3350799),(899,3252501),(901,3318037),(902,3350805),(904,3318043),(905,3350811),(907,3350817),(909,3219749),(910,3252517),(911,3285285),(913,1098977826827378749),(915,3252519),(917,3350823),(918,1769972931565568044),(919,1819488887564034066),(920,1783483730447679532),(921,14352044320389790793794),(922,1819512527466643500),(923,1842030525603495980),(927,3350833),(928,14499618272979467206722),(929,14942340130748496445506),(930,117268165960611931365933084),(931,3350845),(934,436884902143926289),(936,3252549),(937,3318085),(940,3252551),(942,125906229502109),(943,88859885123832280323784710),(944,14610298737421724516418),(945,128658364154028),(946,15053034108739421585474),(949,3318097),(950,59380540940324),(951,144294679154210597108698960016868626284550),(952,80273342496875),(953,756685010740740136),(954,1026900988382969956),(956,900800198816596040),(960,954843394345042004),(963,864771401797632064),(966,1143994578694602878),(967,963850593599782998),(968,1035908187637710950),(970,6778691661),(974,981901280825409620),(975,657604719426961424),(983,7121010720986959872028),(985,4362461201),(989,1148546560793419936),(990,3984965149811403989012),(998,3837242545447534395399),(1000,1153061707843117231),(1001,4058752127208035762198),(1002,1148546562941001885),(1003,1067469673342738564),(1004,1008886589873487968),(1005,47834460635158),(1006,57181383041069),(1007,1148555359436914878),(1008,57181383336013),(1009,5704917069),(1010,126459138875433),(1011,1108003719926767687),(1012,31435871794169839217975337),(1013,126457260343401),(1017,810728206269186100),(1025,1008898681883779112),(1029,73752924623199417563578428),(1037,69826371084375),(1040,3984965149812410720297),(1048,628933389016735290321900470288),(1051,3837377668281373466665),(1053,125357748199465),(1055,2150098844208105591415719610859524),(1057,1026915284316102793),(1058,1053948428160475305),(1059,73752887527039391577047177),(1060,127006345150630),(1061,15503605929),(1062,35667149065323534828773383),(1063,1044962122311188646),(1064,1044962122311188649),(1066,9445804950009323200717),(1073,17614299415393040341799765633323614252),(1080,7248248891),(1086,257521754969624567618824372230),(1091,35738289143825),(1095,292763115857453076),(1098,549941168539222854147581987681440800833542),(1102,463922444504809545),(1103,463924093772251215),(1104,6383316631413488566420),(1105,463926291520200745),(1106,69825297276990),(1107,1071984270166614182),(1108,1652879341253935148),(1109,53332622876701),(1110,722988418703555085364703068164),(1111,51682885394454),(1112,50583374045204),(1113,8523579452),(1114,4353927054535982620742),(1115,98961684234292),(1116,13540387581146570522690),(1117,92365419872296),(1118,123158791979092),(1119,6443139144),(1120,6443155528),(1121,123709420126280),(1122,247610980067397176060280905734),(1123,105558754000960),(1124,69826908110942),(1125,1153027620231151785),(1126,35738288914461),(1127,105559559307328),(1128,139646433230920),(1129,69826908110910),(1130,97867675975782),(1131,1026943867390058592),(1132,8523726910),(1133,81919253839900),(1134,1112523260997050516),(1135,722988418740655753939327975428),(1136,9445881518349948297423),(1137,1153027620096778400),(1138,292185285143143893822542757924),(1139,85768350007324),(1140,900801844728102964),(1141,1143996227424780340),(1142,238717721305751572),(1143,262470492037476332793191841836),(1144,247610980104290664207699984388),(1145,3837377660034230853670),(1146,846776247359185044),(1147,16510238783),(1148,17114316978),(1149,12752068743),(1150,47834460618772),(1151,69826907979835),(1152,9408969986663605567636),(1153,134153036538004),(1154,1053947328648847525),(1155,12752117929),(1156,140203437580460),(1157,810736450055700532),(1158,954851638131720256),(1159,963858837386477632),(1160,1044941227764777096),(1161,468430992873914404),(1162,88521222914112),(1163,572022030372397118),(1164,1157548262489571424),(1165,17114218662),(1166,46733808001044),(1167,1153061705292783776),(1168,14429864102),(1169,67076719288349),(1170,67076719345693),(1171,7822068051783042080809),(1172,8560320698775009566884),(1173,8412616116498780954676),(1174,9408852909568585629841),(1175,274854729019115366590001463342),(1176,32989308690468),(1177,69823350833184),(1179,262468981064678267941168398340),(1180,2150190453584585897409895756611588),(1181,9002970490152766119957),(1182,2150183033198643116711202311913476),(1183,554002134774620196),(1184,572010484829143110),(1185,4686022498754864357455),(1186,1098977826827305021),(1187,2990417),(1188,9224471042172615540923),(1189,1148546560592019625),(1190,723417223406414272396168302601731627726755276753735843846),(1191,8523710556),(1192,436895898602479645),(1193,7084117232837393285148),(1194,252563344724350999821138575364),(1195,1153050160420618397),(1196,8412616123095850721344),(1197,9445602264932789231649),(1198,77380034150470326601253037),(1199,1153052362061512877),(1200,77380034159485224383807692),(1201,140204578291884),(1202,35737685065760),(1203,454914145604223049),(1204,15905800284),(1205,16845873244),(1206,50581897388052),(1207,67076383940677),(1208,1031423831812767891),(1209,9408911461862038323398),(1210,134153036538020),(1211,1026930671908069381),(1212,1099004215777730733),(1213,59379802611732),(1214,486445941139210300),(1215,1053948428361834670),(1216,1053946228801650845),(1217,7084401004151520624668),(1218,6174695484),(1219,50583239688252),(1220,382843355278901268),(1221,1098977826827509908),(1222,71333560125763489279221905),(1223,108307600261140),(1224,17114243244),(1225,436895898602676292),(1226,436900846605959197),(1227,122602056810528),(1228,8560320698775009263749),(1229,3726571094801937383432),(1230,62870636653085369849487502),(1231,6174507059),(1232,50581561843732),(1233,7674624745369370738828),(1234,9224480056518695886995),(1235,292766963879641105),(1236,76773873955536453938405523),(1237,81919790981202),(1238,53332622934045),(1239,68916151280405058473836608),(1240,864776894657568821),(1241,554007631661555782),(1242,73751559406503730701631636),(1243,69824693108765),(1244,140203437473964),(1245,47834460299284),(1246,47834460495901),(1247,7674638247921580048417),(1248,12953444521),(1249,46734747344916),(1250,139650863194285),(1251,66497856833787026402869393),(1252,35667370430758769427931209),(1253,3837377677628094578708),(1254,631420150497895528918162866324),(1255,1148555359034204353),(1256,55531444805705),(1257,4353927054535982620710),(1258,77379886544978794094379165),(1259,135253286338695),(1260,314470321470415540720478142508),(1261,4353900032387120152614),(1262,15503630511),(1263,126457998540934),(1264,35667370430758769629257801),(1265,9445786914166779674781),(1266,9076838540034976899143),(1267,16510238759),(1268,103366241058973),(1269,140750441906336),(1270,127006345150639),(1271,332152148205239737023341769194789487059014),(1272,463926292795432998),(1273,35667149065317487514796054),(1274,7859258839086304477311),(1275,1026940575633997924),(1276,8523595838),(1277,8523538494),(1278,140200686010534),(1279,9076843046387409870919),(1280,35667149065321336745304102),(1281,126457259827241),(1282,463918595878494230),(1283,124807187701924),(1284,124806717800596),(1285,1067447680156934276),(1286,3837283095438514528273),(1287,1153050160420790432),(1288,8412706195644597207197),(1289,15503605895),(1290,4990047236500344315685011329433734),(1291,35667370430758768689618982),(1292,69827176357953),(1293,1144019871287713966),(1294,125906229543045),(1295,9445881521099733713007),(1296,135255970693295),(1297,16510263471),(1298,15503704245),(1299,9372054009106090336404),(1300,103912372346909),(1301,1359935),(1302,74357940935336641697374386),(1303,8486367012868504215616),(1304,8412728706489465217076),(1305,8301827554674377588872),(1306,56631627399206),(1307,69826907922494),(1308,54432000286740),(1309,17114341557),(1310,9408947493957793226929),(1311,564567155955470666310483705884),(1312,46734747541533),(1313,9445881518900173586611),(1314,9076870068535266418886),(1315,1148546563343655089),(1316,9445881518899099844780),(1317,6510329885),(1318,69823350931488),(1319,127554691563655),(1320,69823350874141),(1321,8486403092793753395252),(1322,982960057972650308992139182084),(1323,14942340133497879494722),(1324,9371972920119111884869),(1325,17614299415393040341799765633659158572),(1326,1144039663100477545),(1327,1026937276695650388),(1328,1148544910586355878),(1329,564567155512712779746717704340),(1330,1144006672785416293),(1331,454896551270432809),(1332,564567155771003225575670390932),(1333,486445941139406884),(1334,56826191711672146827321412),(1335,13429779179795774930988),(1336,382843355748802580),(1337,752158315597078564),(1338,752191854459879465),(1339,69825498677280),(1340,869298093987987519),(1341,4685896383670841393178),(1342,53332488708128),(1343,3579091739247060246597),(1344,36876591420795475506798642),(1345,117110136520868),(1346,53332421550112),(1347,53332421550148),(1348,727940178934465571109608914950),(1349,495453140528414790),(1350,292760367078309917),(1351,1144034165945630846),(1353,69826908004411),(1354,53332018855968),(1355,876604),(1356,53331616145440),(1357,7248289851),(1358,876636),(1359,140204242903218),(1360,6174507067),(1361,6174498845),(1362,572024230804594735),(1363,6174711875),(1364,572022030170726447),(1365,743151115872550920),(1366,32038895664264827462058000),(1367,3984965149810598518789),(1368,262472305868950137102397882384),(1369,262470492148165809933201719312),(1370,25390246441303524251942918),(1371,58830852235300),(1372,140202632290485),(1373,4501537035372787810354),(1374,6174416941),(1375,6174548027),(1376,4353900032388126400519),(1377,9076843046387410583687),(1378,67075914219597),(1379,35667149065323536305479753),(1380,4538430527368699109414),(1381,9445881511203122577584),(1382,486445941273698372),(1383,9683496604854182252543147880195922846789358632964),(1384,468429892825489444),(1385,69826908086366),(1386,1153061707843354814),(1387,135252883685548),(1388,1148544913740849353),(1389,4353900032388327727111),(1390,8560194582591139094664),(1391,4686022498754461556768),(1392,19949194611137382822494212),(1393,69823350923296),(1394,527425932019624851274736910463),(1395,3837377682025805750308),(1396,4362559520),(1397,220702222412103702),(1398,3837359656632179630088),(1399,10773348927599706152964),(1400,831924723608170158329017245737),(1401,1026937825176912004),(1402,8523620414),(1403,14429962421),(1404,1643872141999194156),(1405,572024230804987966),(1406,9408708776786176376992),(1407,860257356004376670),(1408,9445804952206936744081),(1409,1144020420103487504),(1410,604186074354943536044875022504),(1411,572022031244599355),(1412,1157531217576312860),(1413,2141117924430041118007019330422916809306218517),(1414,53331213131793),(1415,269902968788186869195566759980),(1416,269902968788186869195566759997),(1417,1837529677708247086),(1418,1153049061915754605),(1419,53332622876704),(1420,17114243238),(1421,9408947490659057287334),(1422,9408947490108965724326),(1423,14905446628855839596585),(1424,571992890025566240),(1425,1108013067185963183),(1426,981902380337037398),(1427,21103644601263457654040081686669410348),(1428,9408947493957323702462),(1429,752158315127275528),(1430,302085782737004513073710735381),(1431,50583642480708),(1432,117110941851805),(1433,1819515279198765102),(1434,116004651442244),(1435,3837138965954975301639),(1436,53332622442525),(1437,122408425186410819356295234),(1438,77078245480477032680317118),(1439,128655813984433),(1440,4021858607171692167176),(1441,7822068058931142991945),(1442,1130537659036631188),(1443,1182081068939323718610052077244168261102338056),(1444,959366236432547868),(1445,7674633752568625479820),(1446,7248511067),(1447,35737349496864),(1448,66498484090639526938181777),(1449,9445881521099733713071),(1450,15089670863666976956420),(1451,35667149065325183559393312),(1452,127008962560169),(1453,32946918275626545650696196),(1454,2211030262614319319231187575676989),(1455,4353900032388126875727),(1456,1765480330611507246),(1457,17614238560735380151456110419145769004),(1458,1107989973884592297),(1459,2150098845719447346883892655210500),(1460,9408947490108965724358),(1461,5172623582532897584992720542728230),(1462,67077457584181),(1463,53332488675360),(1464,553999385324347465),(1465,3837377684775725506565),(1466,1004367593928802374),(1467,3837377677628094857224),(1468,9445777926760882086064),(1469,8523620381),(1470,131404995559591),(1471,127008962322503),(1472,1148541614467727558),(1473,572010484694515741),(1474,9445746397714998100125),(1475,11601985134574935873124745452759142838905308618758),(1476,62870636653085369849487496),(1477,53332488675408),(1478,959370086871089300),(1479,463926292795170823),(1480,103912372445213),(1481,9003056068993060610221),(1482,1159777599653824388224422744613607238621265926),(1483,69825498619964),(1484,53332153073729),(1485,9003074085041173471396),(1486,815207064065974345),(1487,685850821877394178768682688578),(1488,87971467501701),(1489,69825297309758),(1490,77380661402830222222934182),(1491,139652338819167),(1492,3837377684775725768740),(1493,9445795942809799827632),(1494,954875284611965065),(1495,454914145604149268),(1496,53332421566496),(1497,50581897322528),(1498,633896029395852145253445492884),(1499,6510256195),(1500,53332018757692),(1501,53332488675357),(1502,6510272541),(1503,123708011348104),(1504,9408884439714182586569),(1505,1031427680908943508),(1506,9445881521099734048990),(1507,1153061709118496990),(1508,17114341542),(1509,1153061707440578750),(1510,5963285941298592584784126486544390),(1511,51682885648454),(1512,117110136324243),(1513,92919471177873),(1514,53332622934081),(1515,292768063391268881),(1516,53330676531248),(1518,118209647952019),(1519,9445804952206936891567),(1520,9003056070092773687460),(1521,125906229428372),(1522,35737685082148),(1523,1062977070777794597),(1524,1049465172316979241),(1525,69825498677277),(1526,53332018872388),(1527,69825498357789),(1528,53330676531260),(1529,105009870544956),(1530,8781713156154913759408),(1531,67076383744045),(1532,53332622778385),(1534,16510140563),(1535,8265105231901107585169),(1536,531478088182808646),(1537,50581561778213),(1538,50581092057133),(1539,12027736547755672788998),(1541,53332622811168),(1542,135252682432678),(1543,69825498619933),(1544,1044961020786090148),(1545,118210252128422),(1546,1107991623152033961),(1547,69825498456124),(1549,35738289143837),(1550,4362584093),(1551,92919471177863),(1552,9408965512754617655486),(1553,53332622712861),(1554,262463237744553761983627837444),(1555,8265105231901711663252),(1557,572010485164728352),(1559,38387748641262869798314016),(1560,7248535643),(1562,144294679032498808326202026140991415001134),(1563,88517196365909),(1564,5476483349289677751891024563798022),(1565,1108016365787996326),(1566,8412679160296561352741),(1567,628944875140655635248625090734),(1568,1071984268623061157),(1569,7248240693),(1570,2028404386586195586886435954900998),(1571,1008926177124515936),(1572,262470492037476332790507159556),(1573,2150158271677700505475193753354244),(1574,17047535735),(1575,1728702),(1576,8707908163811694452869),(1577,1144013267573112852),(1578,572004986935435337),(1579,2028486098790218399601680219283477),(1580,19949194611138482535448580),(1581,119687567288493311217205314),(1583,1648378493358686257),(1585,46733271146525),(1586,77078245480485830585467052),(1587,17614096571487847391846150224063021060),(1588,53332622876737),(1589,8117526774614708363397),(1590,14905446626656480772140),(1592,87971467427973),(1594,53332018872340),(1596,69825498636350),(1598,2251609936497483573855380341899308),(1600,9076870067985376362662),(1601,3837377660034230853640),(1602,436895898468458528),(1603,468429893160902701),(1606,2150187984958800258232302042628102),(1607,53332488618001),(1608,8265123243004034801759),(1610,436895898468065297),(1611,4501537032623068954643),(1613,105007723020320),(1615,2150158273491163044391430826016772),(1616,468426593351049284),(1618,135252682383526),(1620,16510263462),(1621,135256373444774),(1622,2150190453584401461496005454520324),(1623,14905541226988472623148),(1624,8523595841),(1625,67076048461901),(1627,2150158270771006118245676865765422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11243b084f309c5 0x27e44648ac5029a 0x35c3748ad30d26 0x7c4002804b01be) (w 0x19f424482e1096e 0x11243a141298252 0x191431f86bd0e5e 0x1c9c3af41f195a6)) (q (w 0x17a60f2873109b6 0x1b0c397c1450ab9 0x227c44e85991566 0x1a6421f872e9137) (w 0x1c9439587410e5f 0x17a413c889b0ebe 0x2a1c55484f911fe 0x9c28381e50952))) (q (q (w 0x22ac18a801f0052 0x12dc0258ad3000a 0x103c17084890cfa 0xb94360489b8252) (w 0x122463a469b8d36 0x13e439784ec926b 0x107c34c44ed95a6 0x156c2ab84f9828a)) (q (w 0x24d400184ed0952 0x12dc0258ad3000a 0x226c17084890cfa 0x15b44b941298252) (w 0xd92276c5c90c1a 0xfdc0f4472f8682 0x1c9458f87b3179a 0x1ba437386ef0e62)))) (q (q (q (w 0x2a7a44dc04b000a 0x13cc3b74a918d12 0x140c7819111e2 0x1ab43de4bdb884a) (w 0x1b9c3928bcd11e2 0x12c25584ad084a 0xb84244867d096e 0x13cc2f44bfb8596)) (q (w 0x7940f488ed049a 0xb1c1528bfb0046 0x12b4212800517b6 0x19f425b804b0956) (w 0x602476c2e10912 0xf041e28bdb8e86 0x1d3c1e5818697f7 0x19345fd83a9127a))) (q (q (w 0x23b20c3c4250d56 0x2a5a476c2e10206 0x2a7c604c82f0626 0x226409286890546) (w 0x122433e840f11da 0x57c1b148ed8252 0x1cc40f3834107ee 0x1437786e9163e)) (q (w 0xb8a60cc0051272 0x2c4844c298d12 0x141427987609213 0x9e613c86f6985b) (w 0x22643e587d5105d 0x306237bc00b110a 0xa9415e8b1f046a 0x20aa619c0050dde))))) (q (q (q (q (w 0x2c44087c70faa 0x30a41a9844a98bb 0x6e40f482c30546 0xfdc0f2444b83c2) (w 0x1ba43988279049a 0xc2c4984c29800a 0xbac55d81c29263 0xd043984abb8422)) (q (w 0xfdc0f34c61867a 0x1cc40a9809904ae 0x56c1b18307023e 0xd8e00286e918c2) (w 0x2e561e283eb1729 0x201a585cb0b100d 0x28c44094c6f9632 0x31de4678a3b18e7))) (q (q (w 0x7841b283410385 0x31ee15282bd163e 0x31fe3058ac905dd 0x57c32682bd06d9) (w 0x7a40f083f70b2e 0x21c458f4c89800a 0x2a5c63085f706ca 0x62c63d82c29917)) (q (w 0x2a5c20383cb1916 0x1ba418985b10a0a 0x1c94001877f0dde 0x30402580df0dce) (w 0xc4c41b4c8b800a 0xd92645c4a71916 0x1dbc630869d163e 0xafc16081250c9a)))) (q (q (q (w 0x315c1cc8bcd0316 0x1c9437786e90912 0x31fa649c0df0dce 0xd9c10881d9027a) (w 0xb046308c1906ca 0x304374818b057e 0xc1444d413d800a 0x30cc16181d9861e)) (q (w 0x109c2148955027a 0x324c47883ff0806 0xc3c580c101be 0x322209ec04b000a) (w 0x19141528c7b163e 0x259c55b81d90586 0x322c254813d0322 0x1c94377867d0912))) (q (q (w 0x30402580df0dce 0x95c0a9413d800a 0x93c0a941d984aa 0x100e0ec81e104a2) (w 0x100e201834b1871 0x122425b83c11859 0x1bdc00280df0dd2 0x5b40a9489b81ba)) (q (w 0x94613c8251049e 0x26412e81450161 0x26600281e707ee 0x2be0b68143015d) (w 0x1449c8c2903c1 0x9e40b684028287 0xaf40888143046a 0x1c3c3808749054a)))))) (q (q (q (q (q (w 0x1bdc00286e90e2a 0x29c0518152846b 0x165c1fb81e1014f 0xb94174864d10fa) (w 0x2bc0ec440385d6 0x1c5404c81db015f 0x2b3a04cc0050dd2 0x26413c824f02da)) (q (w 0x193434b81110e62 0x1bfc0c582bf010a 0x30437487150e1e 0x55c0864099800a) (w 0x9e40f081c303b2 0x1bdc374870f0222 0x1c943af83f700b6 0x19f425b804b0dce))) (q (q (w 0x24c400282e10912 0x11241e581810132 0x14142798c2d087e 0x1bbc37480d11136) (w 0x12c00280c101be 0x19f425b813d0dee 0x26606e82e10912 0x1cc412880af03cd)) (q (w 0x21432684e10d3a 0x2f343b7818b057e 0xfac1f38c570732 0x1c5437f80dd0912) (w 0x37c37387250dd2 0x21600280c10096 0x50a057c2c10d6d 0x8d416184030636)))) (q (q (q (w 0x109c2148955015e 0x21447883ff0802 0x12c06f80990952 0x4f437b80050182) (w 0xb84244867d096e 0x30b44b3408581ba 0x26600284890782 0x129c41086ad106d)) (q (w 0x8cc116844a83b3 0x23440c8876d0286 0x4f437b809903b2 0x21406e80df0dd2) (w 0x30425b804b0252 0x19f400288ed05c2 0x1aa432642358912 0x9e42b9844b057a))) (q (q (w 0x8d43af83f714d6 0x76425488d10322 0x1c9409e86f70132 0x37406f86e90dce) (w 0x12dc0258129010a 0x1447682e10182 0xfda0ecc4890cfa 0xba447981e5014e)) (q (w 0xa941618abb05ca 0x2140c8809903b2 0x1b9c392813d0dee 0x1406e80df0dd2) (w 0x12c47680c10252 0xb84244867d096e 0x9f4210849c810b 0x9c28383f50ebe))))) (q (q (q (q (w 0x206427a8315003e 0xf145ca84a90242 0x26600284890782 0x318458f830706cd) (w 0x1437786e906c6 0x9dc54640a782b6 0x340ad8561014e 0x12c0608005062a)) (q (w 0xb84244867d096e 0x4f626a880c814f 0x12a409081d99026 0x4a404c80a70052) (w 0x12dc02588ed0182 0x21417084890cfa 0x2e5427a84a88133 0xc52053c4890782))) (q (q (w 0x8bc60141218a12 0x143778721033a 0x15c463b422f8096 0x204a117c22f046b) (w 0x6e46378a3b177e 0x8bc0f481e100b6 0x8d4577422f91a2 0x94600286ef0e42)) (q (w 0x342b08abd1851 0x1cf41404279800a 0x21f2174c0050dd2 0xbac0a9864d0146) (w 0x56409782e505ce 0x834108810f05d2 0x14478842904f2 0x12a41178251046a)))) (q (q (q (w 0x158405388d10242 0x3440028315001a 0x19f425b804b0182 0x70a006c2e10912) (w 0xf041e284070e56 0x15c451f81d88147 0x141427980a30f5e 0x12a412684eb1616)) (q (w 0x9c28386f703ca 0x3406d801f0052 0x12c4768129000a 0xb84244867d096e) (w 0x23c2006c099010a 0x21625584ad084a 0x2cb204cc4270d6d 0x142424485b10d2a))) (q (q (w 0x13ec53f84a8814f 0x43e244867d096e 0xc21f841f0829 0x12a454e855701be) (w 0x12c08784fb0956 0x122433e82e1096e 0x32087c00d000a 0x107c2ac412189f6)) (q (w 0x145ca88f102ba 0xc5402580290182 0xb8425484b70052 0x103c00684890cfa) (w 0x1eda087c121021e 0xa410e41218bda 0x19f417084a9096e 0x22ac094c0050912))))))) (q (q (q (q (q (q (w 0x101c18585b0825f 0x17cc21f8c070286 0x1e5453589670aae 0xc06b875b09f6) (w 0x12dc0258c7501be 0x19f40c882e1156e 0x43c00680050912 0xe940538c4a843b)) (q (w 0x2a7425481290aae 0x12dc02584fb0f2a 0x122433e82e10182 0x103c087800d000a) (w 0xfcc1d4400d843a 0xe641e3876e814f 0x12f40828002821f 0x12241cc810f080e))) (q (q (w 0x87629d853501ae 0x41425e80450f99 0x14d42038003045f 0x33a11ac4890a76) (w 0xd41fd42519352 0xb9e08284bc84f3 0x2a7a174c9390b39 0x317444842eb8cca)) (q (w 0xbae17586d6860f 0x1bc218ac05b03cd 0xe943b28363854e 0x12ac25687bd058e) (w 0x14244853b0322 0xfde30685b887cf 0x63c44786e30a39 0xfee16282a70596)))) (q (q (q (w 0x23bc0308b1f166d 0x1bb2201c93d0e86 0x17dc0f3877704e2 0x111c25e80410092) (w 0xa9435883fb0806 0xb1454b818f0c8a 0x19f4189888f0596 0x100e29e86f687f7)) (q (w 0x100c207c53b080d 0x100e00282a70de2 0x76e0ef81db04b9 0x61c25e853b193d) (w 0x19f42018125058a 0x14141fd84fb1482 0x1425684dd0956 0x9cc237425d8912))) (q (q (w 0x1da40dd83f303ce 0x1d0447783c700c2 0x1df45374403927a 0x1041f983a90ea6) (w 0x100c2238441097a 0x191415282bb152e 0x19f4117818b000a 0xea43a981808577)) (q (w 0x10402483f30b42 0x193425e8441089a 0xc2c35581870806 0x62c15d8125058a) (w 0x13ec33e825d045e 0x12b426e84ab0a0a 0x236212ec489000a 0x20bc37b817f14f2))))) (q (q (q (q (w 0x253215dc5e1110a 0x9bc12682bb0bd2 0x192415283030636 0xb1c16581e503d2) (w 0x974000818f0046 0x137427d850507f6 0x1433e84ab095a 0x8d212ec4891482)) (q (w 0x129c35a85df084e 0x1415f82bd0c8a 0x141400282348577 0xaec2548a9707f7) (w 0x122433e82bf057a 0x1410e42bb84ba 0x3202201c489024a 0x1056342856d0c1a))) (q (q (w 0x112e34483530da1 0x12f412b81470161 0x1d7c1e881e100d2 0xc6c39a81431852) (w 0x19f405782c30616 0x1c9437186f50dde 0x109c21480050dce 0x100c1d483ff083e)) (q (w 0x1400187550eb6 0xaec09280d701be 0x974253867d0912 0x37c10e893c815f) (w 0x1df42fb86b68163 0x1041f983a90ea6 0x2c42238441097a 0x129c09280df000a)))) (q (q (q (w 0x122411782c10316 0x8bc16085b10132 0x122415d84a7015e 0x2be006825d0cfa) (w 0x50e0028003081d 0x100e282827110c5 0x103e1b2814b06d9 0x60c3bd44038806)) (q (w 0x100a20fc64d0bee 0x122409280050a76 0x5b40a844298cfa 0x23bc0888273049e) (w 0x79c0c1864d0d2e 0x11402683cf008e 0x1c5c3898105097a 0x30b40928005080e))) (q (q (w 0x19f42448125000a 0x14ec28284d909f6 0x62c16081430852 0x12a426c850507f6) (w 0x35c15d8125015e 0x2904006867d04ba 0x8d41f340478912 0x6443f08ab7045e)) (q (w 0x14244867d008e 0x14ec6164047801a 0x28141f5820a809b 0x1bc406480af897a) (w 0xf1c17341838752 0x976000893d046b 0x22b41d487530e41 0x12f4020804907e6)))))) (q (q (q (q (q (w 0xaee00084470882 0x18445680490979 0x1d0c49e8721078e 0x312415dc0010576) (w 0x2ba173c5350a76 0x24f406087210e52 0xa41738a570576 0x8ba057c5350a76)) (q (w 0x3141558be30312 0x1410a8125111a 0x17242c2421581a2 0x5fc4e6837c8753) (w 0x15b41d443e78016 0xd3e005834e8753 0x1d8a112c00b0449 0x2c4c043eb8016))) (q (q (w 0x10a6005897e87f7 0x2582192c00b0649 0x2c4f1446f8016 0x13860058a0e893b) (w 0x26e227ac00b1209 0x2c1ab451d8016 0x4e005801286af 0x5a149c00b0525)) (q (w 0x2c00c40178016 0x15660058a3c8033 0x3f22b0c00b0d89 0x2c4e640fd8016) (w 0x17b60058b3e8bd3 0x291a34ec00b0f75 0x2c4ab46c58016 0x114600584508dcf)))) (q (q (q (w 0x1f5237ac00b1769 0x2c42246f78016 0x1c0600589d48dff 0x252a387c00b18c9) (w 0x1c7c0ce400b8016 0x14ac00647138e12 0x85440c471583ae 0x12402088ac842b)) (q (w 0x48c0a84049897a 0x10a4166411f823e 0x1c7c22380488e7b 0x85438287090e66) (w 0x14003800101c2 0xe0413184288093 0x1b4c36e817f07ce 0x2512384c6dd04c7))) (q (q (w 0x1ad438fc2a30ce2 0x179440c8125111a 0x12fc3e546b58bbe 0x1d2615186710a12) (w 0x1c3450280c101c1 0xa40028407127a 0x19c44da88f88ec7 0x20ac4198765855a)) (q (w 0x1da455c88d08ed3 0x19f4057839903b2 0x3428f8005008e 0x46c38a80d103ae) (w 0x14f424485090952 0x240a0ecc1d7001a 0x1dbe3e787698656 0x1dee0b8817f0f89))))) (q (q (q (q (w 0x98a3b4c7690f89 0x1b743bd82638bd2 0x254c338876f0ed2 0x199416e4769860e) (w 0x1a241a9844b0edf 0x204c403881d0dba 0x1b7c27047698ed2 0x76429e87688f77)) (q (w 0x75c006851f008e 0x1ad20ecc71501a2 0x494446882f0e92 0x19f424481d91032) (w 0x76606881d7008e 0x76424489c312a5 0x3429e81d7008e 0x26ec3d746b583ae))) (q (q (w 0x24d435a81d7008e 0x4c3f941d983b2 0x1d2633884be8d6b 0x75c006853d03b1) (w 0x1adc21380ae83b3 0x142418c82150952 0x3433e848901b6 0x7640eb8005008e)) (q (w 0x140828c58842b 0x1ebe11188808ed3 0x1bf410587b300d1 0x1d6c38d872d0e56) (w 0x382105c3d10eae 0x1bf6003822f0e26 0x88c389c4d510b9 0x204a111c0d10f5e)))) (q (q (q (w 0x88c529875789aa 0x12f437e820b0b22 0x1adc18183170ed2 0x19f40578399084e) (w 0x1c540028047001a 0x12a40148abf042a 0x14ec24481d703b2 0x1f3a057c1d7001a)) (q (w 0x103a105c7c70eca 0x602111c40304ee 0x67432681e10b2e 0xc2418b86ab163e) (w 0x30b43a1871d0446 0x316406284bd088e 0x11c33e848915c2 0x3426c81d9000a))) (q (q (w 0x296a0cec50503ae 0x100e13882770a76 0x1414024819d0a0e 0x19f424480af09b2) (w 0x75c0028047001a 0x2a5a024c21503b2 0x2064092888d0e3e 0x11c33e84890092)) (q (w 0x12f2024c0d103ae 0x40c3a88183030e 0x1d8420387210e52 0xaec29d8a5705ce) (w 0x88a057c67d000a 0x1402380af0a76 0x141400684dd095a 0x76424480490956)))))))) (q (q (q (q (q (q (q (w 0x100c0f440af83ae 0x1414256802b0046 0x340ec80490956 0x2bc24481d7000a) (w 0xa8c3388722815f 0x4944468a970f96 0x19f424480af1032 0x75c02489bb008e)) (q (w 0x2be30689728093 0x60e0f380410979 0x47c25e824f010d 0x1ba404d8b8f020a) (w 0x19f43b088ef0eb2 0x8bc155864c8137 0x137c61885790ae6 0x15e404d86b6823f))) (q (q (w 0x1d84374822f031a 0x47c29d867d1546 0x75c0068005008e 0x259c3f080db01aa) (w 0x2a8c24484a90092 0x321c190409b8cfa 0x136c47288ee823f 0x67626d88e4830f)) (q (w 0x12f422381871919 0x15e42f9822f18b2 0x16c435986b70d2e 0x75c0028047001a) (w 0x12a41d289670fc2 0x61e02484890cfa 0x15a43268697023d 0x38400380c5191a)))) (q (q (q (w 0x1da43838747097a 0x47e0028761080e 0x8bc32680c515c1 0x137c61885790ae6) (w 0x14ec08f41d9800a 0x34023818703b2 0x259c3f0809b03ae 0x122433e84a9074a)) (q (w 0x1f1204dc8b10092 0x47e40988291422 0x78412b825502a1 0xa04544421595d6) (w 0x3234032816d042a 0x19342ba85690ebe 0x38400380c50186 0x1c9c38b873f097a))) (q (q (w 0x1d8420387690e0e 0x17cc35384d9000a 0x295c39442158a76 0x9c5b985690ebe) (w 0x25f410a8001003e 0x34002867d0912 0x12427d85090a0a 0x26c25381d7008e)) (q (w 0x5b404e8150842b 0x2940568150813b 0x274506806503ce 0xc8410882e51576) (w 0x1c0c39587470e2e 0x12f422385e7191a 0x122400380c10186 0x3426c80050cfa))))) (q (q (q (q (w 0x15ec2b486490a0a 0x129c3568581031a 0x11c04d84fb0a12 0x1cca04ec04903ae) (w 0x38438280a58a76 0x8543568aaf013a 0x141400684d9000a 0x75c02380490a12)) (q (w 0x95446c409d8136 0x15a43af40ad84b2 0x400f802716e6 0x67439a415181c2) (w 0x1a9c2f9864d0552 0x2a020b6c5690afa 0x1bb43a2419d8d4e 0x135450887be8423))) (q (q (w 0x15c408f88cf1462 0x1240eb8047073a 0x1424244809d095a 0x26e04d84eb09f6) (w 0xcac1668189156d 0x142454e409d81e2 0x2064417809d0f96 0x1240eb80470136)) (q (w 0x96c3a680688137 0x1c0de89d303ce 0xc5c07083750e6e 0x61c37c8707163e) (w 0x1d0c4b38abf074a 0x2fb449a8c5b080e 0x1224293852109f6 0x14023800d0cfa)))) (q (q (q (w 0x2760eb80490fc2 0x2c7c3d9806903cd 0x1d843a188ef0df2 0x111c034cc8d09b6) (w 0x1400380c1097a 0x111c0dd8182842b 0x1c2c39986ed163e 0x140708ae10e0a)) (q (w 0xe9418b81d9042a 0x259c2548abf030e 0x3433e84891162 0x75c02487e1008e) (w 0xfec510870e8307 0xb4c1668651065e 0x1f1434482ad01e2 0x1a20c3c8131112))) (q (q (w 0x6342bc8a9b000a 0x40c25e8c8d02da 0x1c26c80050e86 0x3433e84890a76) (w 0x26c0c181d70fc2 0x1a6024839d074a 0x15e40438a9b163d 0x4145c7822f097a)) (q (w 0x1d843a187590dd2 0xe74034853b0cfa 0x1f840028489074a 0x26c0c184d90092) (w 0x15ea034c1d7001a 0x21e2b4816d0aea 0x7841b282550145 0x2c7c0a582ee82db)))))) (q (q (q (q (q (w 0x1ab4032816d112a 0x1d0c2c0875f0d4e 0x101c38187610e4e 0x52e26c8447191a) (w 0x5245a3860703b5 0x2c7c1a087b306d6 0x15d44be830911de 0x21c646814b031a)) (q (w 0x12f422387430f12 0x1c06080c50186 0x542043c4d90cfa 0x21c02687070e4e) (w 0x11c2448069095a 0x27402487e1000a 0x75c006809b0306 0x360eb800d0a7a))) (q (q (w 0xfe40f082550e61 0x17cc1178c290dd2 0x1adc06a80db0af2 0x2a8c4dd89670952) (w 0x122400685090632 0x26c02480050cfa 0xc0c4f487ca801b 0x2a7454b81890a12)) (q (w 0x11c0068819156e 0x1ada006c04903ae 0x5c3c840478a12 0x25d2024c0130032) (w 0x112c0cf83290ca2 0x1ba2026c2ad08a2 0x12f406d80d5079e 0x12243f084ab0ec2)))) (q (q (q (w 0x17a438440698cfa 0x259c43240878ff6 0x27624484d50137 0x1fec0bf89ab010d) (w 0x134043c00d0912 0x1bdc3da404d8db6 0x12243fd87ed1482 0x26f43bd40c3801a)) (q (w 0xd3a062c52b1216 0x5261c08383065a 0x54636d814b8536 0x204c45880dd0f8a) (w 0x122451884a882db 0x3744b387be8307 0x15c424487010306 0xe041aa829b0dba))) (q (q (w 0x13540b686dd0536 0x14ac06288b102da 0x14ac28f804d0186 0x13404e8888809b) (w 0x259c467404d8a56 0x136295804d0912 0x1ad204ec1c50851 0x21a061c019002e)) (q (w 0x1fd2043c51f0a56 0x8743fd80c589aa 0x21c3f680050a56 0x122440284ab0952) (w 0x98a043c00d0cfa 0x202a0b6c6dd02fe 0x282418184a9072e 0x22040d386711786))))) (q (q (q (q (w 0x3440b684890a56 0x3743bd416d8a3e 0xe020c6c90b0307 0xa6c295818d06a6) (w 0x134043816d0db6 0x17540d18c1082db 0x2824181880a831b 0x6ee0d386711786)) (q (w 0x21940dd821d1039 0xe5c295888909aa 0x3440b688910952 0x14026867d0912) (w 0x208a043c8b1010e 0x2424524416d843a 0x13540b641d98d12 0x6ec4038829103e))) (q (q (w 0x19f424484a9072e 0x343f7882b01a2 0x22c402680870a56 0x4c00c8772809b) (w 0x5b632788dc810f 0x6ee55f8bb30e69 0x66a0edcac10381 0x93c1b342158af2)) (q (w 0x1ada0ddc1bb06da 0x1914161421d8626 0x95e4b380c48447 0x1cd2131c5cd17c1) (w 0x1ed2154c305061e 0x6b428e42ab8632 0x1fec12b87fd17c6 0x14ac0068489100a)))) (q (q (q (w 0x95e15688b101a2 0x1a40c3819f0a39 0x216c03f83571106 0x259c15682b9154e) (w 0x3ec22842bb8912 0x2fc0b98c1f0ef2 0xae406880e10f7e 0x2f1442f42e7855a)) (q (w 0xb9c08d80691202 0x1c3415d84d50db2 0x147c22384b5080e 0xa4553852b06ba) (w 0x12244b382570952 0x1a2402688b101a2 0x220c26a885e80d3 0x212c48d81b9146a))) (q (q (w 0x95c156852b00d2 0x259c468848912ce 0x2422034c52b0912 0x72c3ba82db01f6) (w 0x1d8c0b9888b183e 0x1ba405f80d50416 0x1a2429d876104ba 0x1bec03488911102)) (q (w 0x344295835d04ae 0x19f42548029154e 0xae402688b10912 0x19c43894069855a) (w 0x1adc18187af05a2 0x1a41d18399084e 0x12a445880d10a56 0x1a629a82ad0912))))))) (q (q (q (q (q (q (w 0x15e405fc2230d65 0x82e10e831301f7 0x82e105857118e5 0x1ffc2e583f30fe9) (w 0x12f42cd85890082 0x111c220844d0312 0x191432080b10586 0x109c35985b10286)) (q (w 0x1ff410e83130bde 0x82c1cb8aa70fda 0x19f424484a900d2 0x34026852b1162) (w 0x12f45bf881684af 0x1ba406a80c10ec6 0x19f4244876104ba 0x4f206ac8150052))) (q (q (w 0x14ec29a80d50732 0x1a41058aa71026 0x14ac45884890952 0x29a06ac257009a) (w 0x12f439080410ea6 0xb0c22384410336 0x50c32280b1180a 0xc4c21386b30b62)) (q (w 0x1a410580d5043a 0x22c42548aa70052 0x134006867d0912 0x1b6422840418a56) (w 0x1a61e384bc809b 0x1dca053c5d91755 0x69c13140b180ee 0x3561cb89590ce2)))) (q (q (q (w 0x264209ec92d0f41 0x14240c3420b833e 0x147c00687fb0416 0x298a0c3c52b0082) (w 0x5cc026820b8eba 0xab400687b501e2 0x260c4848b64809b 0x95e34482ad065e)) (q (w 0x4ec16682411321 0x24241fd88f484c7 0x95c13142bb86b2 0x1a2415d81aa84af) (w 0xf14473426381e2 0x6e40e587c9146a 0xb9e37d87c71632 0x6c190c1c91235))) (q (q (w 0xab417380e701ea 0x147c284804d04c6 0x61c295804109d6 0x52e36e814a809b) (w 0xd5a0c3c52b1025 0xfbc1fa8a5300b6 0x203436c856508c2 0x294a173c7ed09aa)) (q (w 0x40c25e83bf16b2 0x24ac1cf825d0de2 0x135440682e7073a 0x1fb4275851f0912) (w 0x14243db8173001a 0x1364203867d1026 0x2024020852b0a0a 0x8f40ff404d809a))))) (q (q (q (q (w 0x19a426a892b0346 0xb6416f89090cae 0x1fcc1cb81c900de 0x34407280ef095a) (w 0x14ec026423d8d12 0x9ec19e88ee809b 0xc4c1b6836704ea 0x245429d87a705cf)) (q (w 0xcbe420815702de 0xdd607280ef0fb1 0x134282832f02a1 0x1f1400687fb09b2) (w 0x54602084fb0a12 0x216c441807f06ad 0x41425e83c7079e 0x210433e84890006))) (q (q (w 0xcbe00684fb0ff6 0x1ac4374857904b9 0xb2c32282a70056 0x101c19784ad058a) (w 0x141426c8489185a 0x54441483131082 0x19f4026804109f6 0xa14148822482a3)) (q (w 0x54629d815084bb 0xcbe3da86f70fdd 0xd5e0bf81730f71 0x135408280691045) (w 0x1433e84890006 0xf145ac882c80d3 0xefc46783e512b2 0xe7c37443a38a9e)))) (q (q (q (w 0x12f40818105119e 0x52c03488fd0746 0x142a7867d0912 0x1a61ab800d065e) (w 0xe0410f828d12c5 0x1b741a988e30896 0x1d8420380690f72 0xae402084d90a0a)) (q (w 0x147c29d8005009a 0x5441ab800d065e 0xb9e28282e680d3 0x5cc0be87930a76) (w 0xfe600284d902ae 0xd8a173c15f05cd 0x50c25682c5073e 0x101c33e8489046a))) (q (q (w 0x4f21b1c0050a76 0x1414189836309aa 0x1364002853b05ce 0x1a41fc851f09d6) (w 0x1424020804d02a2 0x69c4ba404d8082 0xab442540698ce2 0xf142b481c0827b)) (q (w 0x224411a813d112e 0x3c426a86fb10ca 0x207429d8c2d0e4e 0x34402867d0912) (w 0x1f3c27d888910a6 0x54602680410a12 0x28141df8b59112d 0x29643748103097a)))))) (q (q (q (q (q (w 0x8d41f28853073e 0x12b20e0c4890cfa 0x23440e082350286 0x19f4244853b185a) (w 0x214c006880509b2 0x13402084fb0a0a 0x4bc49a404182a2 0x1fb451d87ee809b)) (q (w 0x13ec026412f801a 0x14405884d6809b 0x3443da8171021a 0xb6415a84ab12a2) (w 0x1fbc3448353153e 0x153c24484b30942 0x55c61340b1801a 0x128445880d10ab6))) (q (q (w 0x2a0a1c54f0966 0x50c058400b9212 0x31a4020804d09f6 0x257c48440b18082) (w 0x1bec26a89ae82a3 0x28ec24488b101a2 0x7060978a3b1052 0x201c40986dd123d)) (q (w 0x95a173c12f1216 0x95e08d891501e2 0x28ec12b85090f71 0x4bc17381c109d6) (w 0x12dc06a8a2e825f 0xf9433e84890952 0x4be058812e81ab 0xfd20e0c69509c5)))) (q (q (q (w 0x56c0dd425788c2 0x30400280db0dde 0x4a424484ab0632 0x19f425b804b0956) (w 0x1f1206dc2e10912 0x1f22094c7fb04c6 0x98c42587bf078a 0x82a0ddc4d5055a)) (q (w 0x1ed44c880f102e6 0xc820ddc00d0376 0x13ac0dd4263855a 0x12dc00681290a12) (w 0x36c28484890cfa 0x212c15a87f28253 0x13540868a5300ea 0x1fb4244823d183e))) (q (q (w 0x4a440987b702e6 0x122425b80db0a12 0x2c4097800d0cfa 0xdd461340db8082) (w 0x26f4094c77b0f8a 0x12cc250835311f6 0x4be00687fb1052 0x1ba40ab8c6106cd)) (q (w 0x34406080df184e 0x2120ddc3130942 0xac08786b10af2 0xb2c2568645054e) (w 0x2162d88489058a 0x210400582270375 0x21042598313010a 0x12dc025800d0ff6))))) (q (q (q (q (w 0x4bc17084890cfa 0x4be05880db0082 0x6ee3df814b1045 0x2d6441686f70f91) (w 0x1ba46168967060e 0xefc1e283c1078e 0x6ec25b80050912 0x19f4244832f09aa)) (q (w 0x35c0588041001a 0x36c06e835701be 0xad442540b1825e 0x12b41d184b68377) (w 0xcbc0a5867d0912 0xa341c0414b86ae 0x1ee211ec6dd06a6 0xcbc005823d0296))) (q (q (w 0x1044dd800d06ae 0x12a2005c0b1025e 0x12241e0810f185a 0xd9c13d8c608163) (w 0x1e4a0a5c15f06da 0x1e8211ec17302fa 0x31411e84d517a6 0x1ba405880d10296)) (q (w 0x16c404280d701be 0x342448a410626 0x19f425b804b000a 0x2c02082e10912) (w 0x21a005c0db025e 0xd341124085802e 0x2c627d8142810f 0x3440280411112)))) (q (q (q (w 0x174442840db8016 0x225c097c84b0cd2 0x3440283bf078a 0x234433e8489096e) (w 0x2c06d854f0082 0x106294804c8017 0x3402084d50ff5 0x13629e800a8083)) (q (w 0xcec1e28a250ffd 0x1a4c02686c1096e 0x3424487f50cfa 0x343f680410016) (w 0x72c42440418016 0x19342ca818081b7 0x1a6c43882ed033a 0x32320a5c6930d7a))) (q (q (w 0x7c4087864d0b2a 0x11241c3804b0206 0x122433e84b70d7a 0xb8428284f3095a) (w 0x2c24486931162 0x6765fd864c8303 0xb3c2eb86ff0411 0x5b40d541f1834e)) (q (w 0x26dc19d8303047b 0x9ee058877b13f2 0x602043c351010d 0x2c13d818181a2) (w 0xde213dc04d0082 0x24ba0fbc2cd03ee 0x22cc47384f3078a 0x7dc181832b136e))))))))) (q (q (q (q (q (q (q (q (w 0x12dc464844904b6 0x27e419d8cb3021a 0x2c33e84890d26 0x13413d80b1000a) (w 0x7de02681810082 0x20a20a1c4fd0285 0x96c59940b18162 0x31544648743078a)) (q (w 0x35465984f3096e 0x19f4244869313f2 0x2c426a8823000a 0x7dc020800b009a) (w 0x5c40a187b68163 0x309a06ac8071216 0x16aa0a1c4b30942 0x18041bc858f03fa))) (q (q (w 0x19f44fc88c90676 0x96c279892e83ef 0x27e446488b31966 0x2c62a80050d26) (w 0x122433e84b7078a 0x294c0fb8303009a 0x122408684b7077e 0x135440688070cfa)) (q (w 0x10402680d50286 0x1340c080b10016 0x2c61cf8c668083 0x10600583390081) (w 0x122434984f30339 0xb0a06ac3890cfa 0x317c1b241438462 0x1b7c37341818d7e)))) (q (q (q (w 0x7de5528364833b 0xe1c08782a701a9 0xac10a40d5873a 0xc4c35882cb0462) (w 0x37c3748c2c821f 0x7f625684a901ae 0x1efc0728113019d 0x89432e84d50ef2)) (q (w 0x23ec48382dd0252 0x1bc4151801d119e 0x165411381030c9a 0x52c1e8810f0e6a) (w 0x101c06a871d0eb2 0x13cc61684fb0e86 0xcec25984a1094e 0x96c52086931966))) (q (q (w 0x12c464844903fa 0x122433e8005096e 0x35c06f8c24821f 0x22cc2558bf70d36) (w 0x2324025825b021e 0x27e400282e1096e 0x3433e84890d26 0x43e02680410016)) (q (w 0x138a094c7270ec1 0x2c434c8645029a 0x12a41cc8c55170e 0x12dc025800301ae) (w 0x52e24484ab0cfa 0x32cc0fe84f301a9 0x2c2448c550d26 0x12dc02587f10082))))) (q (q (q (q (w 0x43c17084890cfa 0x43c062804d001a 0x52c06240d5801a 0x1fc4020800b01aa) (w 0x134006810f05c2 0x31427d87fa818b 0x13e206ac00d021e 0x12ac2ad85570006)) (q (w 0x3143fd80d50952 0x12c3f880410016 0xb84244867d096e 0x2e026800d021e) (w 0x1af2020c42107dd 0x17842f2867d0a7a 0x1674449404d8016 0x178c2f081b90396))) (q (q (w 0x34400867d05be 0xab402688990d12 0x672006c00b1032 0x20bc442804d82f2) (w 0x1abc3e5831309f6 0x17942ef8a410d62 0x2e0058489001a 0x238c24e82830649)) (q (w 0x2b5c513400d82e2 0x842062c2ad1316 0x43e12d80d58466 0x52e1568c150851) (w 0x1bba029c053040d 0x14ac5ea4179803a 0x7f60ba8378833b 0x84607883fb0599)))) (q (q (q (w 0x162c2c3803b0fad 0x142c2898018842b 0x17e41d6858884f7 0x2f0c503821485cf) (w 0x116c12e805285db 0x212c09782b3114e 0xd0c0fb40538396 0x7de30085aa825f)) (q (w 0x162a015c02b14e1 0x11b212ec64f0cb6 0x275c1c8430782d6 0x141427988ee8643) (w 0xd5e1818a78865f 0x18e21b1caf90bed 0x1c9c62d439f88f2 0xf2c62443a383b6))) (q (q (w 0xefc0fb43cf879e 0xf4623583f283ef 0x28321fcc0dd0f9d 0x188c2ac440388d6) (w 0x2c61c380b0881f 0x31c2228c6831391 0x6c42c5407780ee 0x170c44043b18762)) (q (w 0x2994448445b8ff6 0x20542e187ec896b 0x136e0ae8c2a897b 0x1de226ec0d1131d) (w 0x137e00c8013002e 0x2a3a176c1a705d9 0x30ea271c60d0c1e 0x97c31844f98d1a)))))) (q (q (q (q (q (w 0xcfc4ec426984d2 0x89229ac6c10d7a 0x17245cd453b9646 0x15ce0b7810c8acb) (w 0xb0a2bac61904cd 0x1840f345798316 0x16061568a1c8af7 0x2322173c5d305cd)) (q (w 0x19c41d8458f8cf2 0x16563468b228763 0x2b822cbc38b126d 0x1a0c4f0459b800a) (w 0x1796344870e8bc7 0x23122f3c5c50fd1 0x19fc4a145e98712 0x186636d891e8c0f))) (q (q (w 0x24f2311c6831401 0xe246464699870e 0xf9e36e83e68d57 0xbb21e7c389079d) (w 0x199432c42ed8ce2 0x14e2e880528cb3 0x14d2051c3c70145 0x16dc2f143c78cfe)) (q (w 0x178e02285e88a6b 0x28a2f4c31d18c5 0xe7425640a38712 0x1ad60dc8622895b) (w 0x203236fc66505c5 0x1fd237bc7bf01ba 0x16f444146f99076 0x17043fe46fd8ff6)))) (q (q (q (w 0x225a37cc83b0df2 0x1b0a380c8050b7a 0x19a416e4703868a 0x16d444b47078cb6) (w 0x235c44147099122 0x164e2c984b68e17 0x1c362e085b510bd 0x1c3442e85bb1115)) (q (w 0x1c3e1df8c008e1b 0x2c7a021c0430385 0x9c459041c3860a 0x1c560c7875e8e27) (w 0x1c5e2b685cb1251 0x89222ac4550175 0x1a3450a471f84c2 0xe4442847218396))) (q (q (w 0x123c53d4723872a 0xa9416247298a66 0x5c00c838e8e7f 0xdb21d9c3b70766) (w 0x1c1407142a98552 0x2952371c0050dc6 0x12da3a2c6e9020a 0x29443e2474793ca)) (q (w 0x22943a386c28eb3 0x3a407b87d88e8f 0x1d7e39b8b128ebb 0x2ad21f5c08707d5) (w 0xf823b1c2cb054e 0x19ac16d476588b2 0x93455647698cba 0x1ece2a08bc68f5f))))) (q (q (q (q (w 0x17140c983a10afd 0x1ef64f389f08aff 0x1f3644e864708a1 0x140623385010abd) (w 0x30ba3eac27106d5 0x56c3e247d78cfa 0x202e0ae87ce8fd3 0x2ea410c15d0f71)) (q (w 0xa2c112484584de 0x212e28f89ac8517 0xe261c4838b096d 0xe021c5c18f0dc5) (w 0x85c3a5485182f6 0x1d2e07c84b0842f 0x1d12431c6170ffd 0x20da3a2ca550206))) (q (q (w 0x1d8e0c88a670ec6 0x22623ebc7d70ab9 0x14a43eb487195a6 0x6e451588a48faf) (w 0x21f62948623113a 0x225635e825b0c11 0x12dc25d804b0d55 0x12ee07987c88097)) (q (w 0x13c629084f10ab5 0x224a355c17b0f31 0x2d8244dc5e10a6a 0x14d44f8874104b2) (w 0x8c1d5489b9136 0x316a456c3f307de 0x208a458c8ad0ea2 0x1f1a462c82b0b82)))) (q (q (q (w 0x16ec41148cf8b82 0x16ec43248d1905a 0x16ec40648d7912e 0x14f45b848dd902e) (w 0xc4460d48e39432 0x239628f863c8623 0x1142055c0ab03b5 0x147c44e48e78c82)) (q (w 0x16a402b83e091db 0xd0c1b248f18b4e 0x72c3468ca48687 0x30606086e291eb) (w 0x892482c4e50a2d 0x1a842ca85a712ba 0x1b142dc86610d3e 0x246e1a986db0c1a))) (q (q (w 0x2a7427d84c710dd 0x64455b491f910a 0x16f45454929911a 0x24de27d86b29257) (w 0x247e43d84cb123d 0x291249ec16b134d 0x17ec0d949438c1e 0x252e2f78b6c928b)) (q (w 0x1d8461684f70dc5 0x17da374c0050dd2 0x191c25b494d884e 0x1e8a4a9cb5f0882) (w 0x193c655495580ca 0x25661ce8acc92af 0x30a4aec67910fd 0x175c2c4496188f6))))))) (q (q (q (q (q (q (w 0xf6c4b9497d875e 0x293c3bc46178c2e 0x1c340ee81a70b02 0x1b4a4b9c5b3027a) (w 0x1d9636c84ed0eca 0x7de46481f7096d 0x25fe27680570829 0x2ce22bcc31b0af1)) (q (w 0xbd419a498182ce 0x260e277840685eb 0x32da4c7c2751565 0x6a4d3c987157e) (w 0x13ec28187810836 0x2c413441b89d6 0xc6446d82d09353 0x168a4d5c2b90606))) (q (q (w 0x8e4112896305e6 0xd4c3e8838106fa 0xdf61898c1685e7 0xe042d1c2b30bd9) (w 0x5bc3d147d185ba 0x123c299889c935b 0x10242168c3e935f 0x293c03a8722885b)) (q (w 0x6ee0dd81cb040a 0x2f3a391c24f11dd 0x1024dcc48f09b2 0xf0c1f74041884a) (w 0x57c3cf49bd96be 0x27361898b969393 0x7ca4e9c44711dd 0x123425541f381ae)))) (q (q (q (w 0x184c1f184c493ab 0x1a1c36886d30cc6 0x27864c284aa87c7 0x2d324f1c52f0aad) (w 0x13ec4bd49e589de 0x14244c289c293cf 0x105c2658c9093d3 0x12c2500c40b0822)) (q (w 0x19cc27585031692 0x123c61884b6941b 0x1d2e339874a941f 0x285607380f50f1d) (w 0x4aa50ec0f91719 0x14245ce412b81e2 0x1cc035878e9443 0x1bc03a878e80e7))) (q (q (w 0xb264cf82c8945f 0x7e24cfc99f14cd 0x2e9c59c41f984fa 0x235c5608a049463) (w 0x15c44be8c4510ca 0x225c0eb867d10a6 0x19bc2f7856492fb 0x28fe2698864947b)) (q (w 0x1c0449c859f078a 0x6444488a3d112e 0x19f44298899100a 0x8c40c486b30c82) (w 0x2e9c25b4a3d8d6e 0x25f444885f1079e 0x19f42598899112e 0x1a5432186410c8a))))) (q (q (q (q (w 0x17bc11881890d66 0x3640698a3d0d6e 0x21cc05f82b918a6 0x140c18e8aa30bd2) (w 0x6242e881ba879f 0x3640698a3d079e 0x2a8c43980bf18a6 0xae428185e9063a)) (q (w 0x6ee2b584a881a7 0xf3e23384ff0abd 0x2ca2b5c3db1285 0x161222bc0bd08ae) (w 0xa1c19249438bf2 0x2b5c1598224850f 0x28f657687b092fb 0x290628a850d0025))) (q (q (w 0x2916119822d06d9 0x2222523c4c710e5 0xa6c1bc4a4f8a36 0x139408c4a51810e) (w 0x9045284a558276 0x2e9c2ae4a518276 0x21941d783a894b7 0x75c33787010b8e)) (q (w 0x11b2531c805096a 0x29962af855b0882 0x12da537c2f517a1 0x1cd44778a570796) (w 0x225c116842b09ee 0x192c06d86b10d66 0x214c44c82a30c8a 0x29bc3c640db8cfa)))) (q (q (q (w 0xab40cf81a5143a 0x2ba406d8be5103a 0x46c1ae818911f6 0xdb41b3824f0676) (w 0x291c43f88730632 0x149c2118ab281b7 0x1a5435b8c230abe 0x140c1b686b304fa)) (q (w 0x22641f284cf1112 0x23ee18c880510a6 0x308c55f844111dd 0x140c2af850109e2) (w 0x13c4268888889e3 0x21941b6827104ee 0xc6406d880511f6 0x291c43f88531132))) (q (q (w 0x144452740db90e6 0x28ac1b344f189d6 0x3cc278813b0606 0x171c0f281b902de) (w 0x16c0c4807b10ca 0x33a278c079100a 0x19bc15880eb0266 0x125c27886d504f2)) (q (w 0x3cc03c806b0f1a 0x171c51f40eb805e 0x16c402827d03d2 0x22242358a5a892f) (w 0x1fc43284f189a2 0x62407587b1092e 0x291c2788a3e81d7 0x15cc3d8449790e6)))))) (q (q (q (q (q (w 0x1f3c07580f3092e 0x36e4398a4701b6 0x21cc26881631111 0xcc409d40db81b6) (w 0x1e405e40eb8272 0x156c23087b102ae 0x8dc120855717f2 0x1ad209cc865036e)) (q (w 0xfac16c889711ae 0x14ac09c81a3010e 0x26fc3d8413990ca 0x2fe42ad8b0308c2) (w 0x4e401780350aae 0x241a01ac8650a56 0x5c4528832506e2 0x140c3e780f3001a))) (q (q (w 0xdbc269803509d6 0x1344439400d9112 0x20cc006887e806b 0x36c4398a47006a) (w 0xc2c0b08aac801b 0x13ac12680bf0ab6 0x298c09d81e903ca 0x1f3c1138243047e)) (q (w 0xae406982790366 0x4e640281891132 0x33425f8a4b0f9d 0x1ec4035878d17a2) (w 0x19cc269886517f2 0x16c4198139103a 0x4e603186e2819b 0x36c5d380cd0219)))) (q (q (q (w 0x291c43f8873001a 0xbc086400d9112 0x34c3e7400d801a 0x291c43f88eb01e6) (w 0x36444800d10e6 0x55c0b88a310f9d 0x20cc5238889001a 0x2f5a006c03501b6)) (q (w 0x1b64565403582be 0x13ec3f1855e819b 0x36e59d873481a7 0x61a11bc5fd073d) (w 0x188413c843b0a1e 0x2f3c2c685850baa 0x191c2b385f90cde 0x180429a8451102a))) (q (q (w 0x17e42ea8638830f 0x294c45a881484f3 0x18d430080a704f2 0x1a0c23d86390b66) (w 0xecc0c340a7902e 0x10244068a530bb6 0x203c3068817081a 0x29c26785b30016)) (q (w 0x18e42d9800b101e 0x29e23d86350c1a 0x23e2068513011d 0x203a0c3c47312c1) (w 0x14f4464433189a2 0x10361e483f0873f 0x20420a3c14713f1 0x8dc4b144978996))))) (q (q (q (q (w 0x11c431b80c30c2a 0x12fe350869f0bda 0x522278c5a306f5 0x1804464414982e2) (w 0x127414382928a03 0x19b427486a4850f 0x27fc25b429385fa 0xbf629e867d0b1e)) (q (w 0x1eda274c5290ead 0x13ec61b86e709b6 0x207427484d51026 0x20342d9868d1236) (w 0x2c2de88170b8e 0x13a6265881289b7 0x143e31c860d0bb5 0x214427d83bb0ab5))) (q (q (w 0x17b428f88130292 0x199415986d1139e 0x2074343835305ba 0x2de226dc4db1022) (w 0xadc067447988f2 0xade345856a819f 0x1e62288c5f90751 0x2c4074567961a)) (q (w 0x132c268856b9022 0x13b44bf83e08b47 0x3441cc84ae8bb7 0x1a9636d81488c43) (w 0x22b235ac5fb0751 0x14c438146d58ea2 0x1d4653a85868e07 0x12a425580290d31)))) (q (q (q (w 0x23ee33584c48eaf 0x264a483c5311039 0x172415b49618732 0x1b0644a86c0856f) (w 0x118c35e844907dd 0x118c2ab48958a5a 0x163a4dfc52d1327 0x22cc17286af021e)) (q (w 0x1582087c69313f2 0x1a3c5fe45618d0e 0x1224290875693ff 0x28ae2358c8e8eaf) (w 0x201c0bd85671215 0x242e29288ee8acf 0x28d2518c3370d7d 0xc941bc4a478372))) (q (q (w 0x294636d8ad4949f 0x130626084c30dad 0x5cc00880ef011d 0xdc21a83b88023) (w 0x203407887be806f 0x1a2436f86d6811f 0x130e21f8952886b 0x8e617882390e3d)) (q (w 0x194e329864f1639 0x17440e588a705c5 0x19f44ae46df8d1a 0x226e2c8889a8e3f) (w 0x1b0434d825b1151 0x1a4c299881b1746 0x8c1d3481b8d02 0x12dc32381da8047)))))))) (q (q (q (q (q (q (w 0x116459e41db8972 0xcf437643a787c2 0xf6456148a98682 0xbc416843d98d1a) (w 0x19c40658a25055a 0x19b417d8a248197 0xab42b6868d0196 0xc643e040cb8ce2)) (q (w 0x2e4c11242f1904a 0x32c338856d03a2 0xb52065c68d1952 0x19c40d68587048a) (w 0x89424f8a2c92a7 0x8542fd841305aa 0x6c41d8858707c2 0x219224fc671001e))) (q (q (w 0x1f624aec8050b8e 0x127c1c84a2d8b5e 0x16a42d3826703a6 0x32c156856d0d1a) (w 0xe3a24fc60d04cf 0x162c01d821507b2 0xab42b681ad12a6 0x213a01dc0cb0ce2)) (q (w 0x15b434681d313ae 0x1a041cf484f855a 0x32c427878f0f1a 0x160424f82670c02) (w 0xe7e3388b9284cf 0x12541d98943002d 0xf8417182fb0cda 0x89433882ad0b4a)))) (q (q (q (w 0x99c2b68595073e 0xe3a171c60f0d1a 0x3217dc58b1332 0xe4c30684a115ca) (w 0x16b40e982fb0362 0x19c415680cb05c6 0xb8e34682670ada 0x74c1c881b105f5)) (q (w 0x19c42b685a90b4e 0xbee34682670196 0x343c784cf1459 0x18341ec83b10e2e) (w 0x128417d860105c6 0x99e065856d04ce 0xf7456142e3898e 0x183c00942fb8d1a))) (q (q (w 0x1af21d8c38f076a 0x138c34886791402 0x6c420583930cda 0x89424c83b10b16) (w 0x169c0e886010076 0x19c4156868d0b5a 0x99c17d82e30196 0x126429d43b18ada)) (q (w 0x6c42c583b50026 0xab4346803b0722 0xbec17180cb0ce2 0x99c1d883db0ada) (w 0x10a44bc403b8b92 0x289a065c671010e 0x99e156898b0a3a 0x1e9a171c35306f1))))) (q (q (q (q (w 0xecc2c243b182be 0x13cc0e043b58cde 0xacc27a41c18916 0x19bc1d786b487b3) (w 0x93c21188ee875f 0x2afc1b683670d6e 0xb9406a43db9766 0x60421588b881ab)) (q (w 0x1a4c33c88b30d62 0x113434986b309b2 0x24b20c0c8d913f2 0x9844b143dd82ee) (w 0x2d8a130c0cd178e 0x302c2ad855d09de 0x125619c881087c3 0xc5c1b2822d0d61))) (q (q (w 0x253c21180b68933 0x96c46440b78082 0x174c23c449f9746 0x32e1a880ca88f3) (w 0x246a267c5c116ed 0x177c06a44e38d12 0x14ee2f0875e81ab 0x130a216c4330859)) (q (w 0xe740dd44338d06 0xe261c487448377 0x263a261c97f0ec9 0xf6a109cc350426) (w 0x25cc40643db953a 0x21c37f86768b2b 0xd360e588f5069a 0xd341a980cb0e11)))) (q (q (q (w 0x11fc06645a58b66 0x2fc2f78be68c1f 0xc4c1cb84a7043a 0x9744a283a88cef) (w 0x21c402543a98c9e 0x2d7459746b58a7a 0x100427985b10c5e 0xe4427647178912)) (q (w 0x2a3c00c80170026 0x1b6434f87b28e8b 0x45615a81148ebf 0x1ad23b2c5e90f9d) (w 0x1ad63498cb30832 0x69c37d84dd0b11 0xc0c2f7803889bb 0x137603484dd0f67))) (q (q (w 0x14f42c9c5931191 0x303245cc67d109f 0x15dc597491b9212 0x2c279862f0e2e) (w 0x258c12f85a88aef 0x27da12fc6850cc2 0x11ec26f87450b82 0x18343af895f08e6)) (q (w 0x1d1636c86b90b66 0x11ec1dc80310411 0x17ec0c681a30c72 0x1d143f5870d0522) (w 0x23720c6c6d90b66 0xdb4181831300d2 0xa7441687ab02be 0x11ec13c826f0536)))))) (q (q (q (q (q (w 0x1263f5870d0092 0x183436f84c30df1 0xc4c034880c8773 0x1e840af836d0606) (w 0x9bc14d829d1046 0x16ec26f847b04f2 0xee43f5870d0092 0x76448485450a82)) (q (w 0x13540c686d90966 0x1f22024c4a10016 0x19320c6c7bf0b76 0x7da092c12517b6) (w 0x14a0e6c1cd0a7a 0x20320fbc4d50966 0xec3f642798076 0xbf213cc2790b8e))) (q (q (w 0x16cc47e83970752 0xae4244856d001e 0x101a17ec00b04f2 0x193429982bd152e) (w 0xc3c581850d82 0x106413c82fd000a 0x122433e86931966 0x7dc2b8803f0b22)) (q (w 0x7dc4ae800b09aa 0x61602484d50016 0x61437c81cd14b9 0x2c2d984890cfa) (w 0x17da0c2c04909aa 0x1ba43bf894f17ee 0x1a4c06f80d70006 0x49406480b0839b)))) (q (q (q (w 0x12ac1f484f30fb6 0x32cc244867d11fa 0x1be2064c00b0b82 0x135400584b300a6) (w 0x19f4244823480a7 0x219438b86b4824b 0x122433e812503ef 0x15c42c884d50092)) (q (w 0x1c84400412580a6 0x23f41c380c8846b 0x19f424484190d26 0x16cc39088048193) (w 0x124029856d030a 0x2c2e384b309aa 0x734390827885fb 0x16cc25982350192))) (q (q (w 0x142b685710b22 0x122420c800b0b8e 0xbf433e86931966 0x13540298125030a) (w 0x124244867d03ee 0x14c2b8859109aa 0x13419c882c80a7 0x137446e85e90f92)) (q (w 0x12242d9870d0fd6 0x16ec02484d511ae 0x217a064c0530016 0x14c46b80c9109e) (w 0x2c24484d50092 0x2e5c42d40498cfa 0x228c441405390ca 0x136435940c99102))))) (q (q (q (q (w 0x119c64241258d2a 0x2442fe843a830b 0x73604382da8123 0x7de4128049104d) (w 0x276412d84430a75 0x8d64fc858f0aae 0x163a17ec4831695 0x163a1c3c4470892)) (q (w 0x221a1d4c4430882 0x14a458b43b98626 0x95412d85a087d3 0x110e2e28c828877) (w 0x802223ca7305b5 0xb3e0d382cf0dfe 0x13b2261c1710dcd 0x39c19044d98e1e))) (q (q (w 0x2d1226ec2ad01ea 0x123405844df8ca2 0x14ce25784ab0916 0x2b322e2c2ad1241) (w 0x10ac2cb46b58b6a 0x12b61ce84af095a 0x1b7e27985051561 0x2d3a260cb7d0981)) (q (w 0x10e42ff46e984ee 0x57408746ff848e 0x321c01c470f8ab6 0x47408747178be6) (w 0x13bc394855b1166 0x14a424f410f8a52 0x27bc28188da823b 0x1aec30547218aae)))) (q (w 0x10cc23387430f12 0x123c22882590e42 0x206444e86230c8e 0x1a0c1e2880f1012) (w 0xe43 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(4,1148544913942175945),(5,6980034645),(6,139649050722388),(8,123708816728197),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(17,11953868503918762827785),(21,3136216737647807332357),(22,103366240837765),(26,35738288988177),(27,116561655931021),(28,8523710524),(29,15504023733),(32,468425493705203782),(33,1324114368627269641),(35,59379332644893),(36,15100207189),(37,19608263125813677294180403933310713928),(38,15101075613),(41,9371954905717850832956),(51,32040297616812779986280454),(52,125906699329705),(56,7416347802642181816360),(57,963850594338021462),(59,110511657296005),(66,981897982156013608),(67,12953575596),(71,900801843922632732),(72,8117504253867792375965),(76,50582702825532),(77,76774168810667520975085650),(78,869298644079419559),(79,13825794191),(81,262470492369517729969126883367),(82,117571947095157762127659074),(83,5192928279289788487903876957790260),(85,160630559239959005243519546030396255813636),(86,8523210791),(87,1148545463832297670),(88,262470492295739760873408970758),(91,572014332448677958),(95,50581561843748),(96,3099179117818564100100),(97,981897982156111924),(98,1144049561658368148),(100,69521647351997886754103337),(101,125907034955957),(102,9408884439714115485872),(103,945858736420978835),(105,53332018831392),(106,32945590051500394952376348),(109,2576128492272046993798201285656620),(117,544751652366511396798814388364),(125,4021845122213212553269),(126,959366238379032733),(135,38387305919407300194861108),(138,120407060545683),(142,572022030372364335),(143,564568365877355874538238672924),(144,702630815397740572),(146,6376087612),(147,2576140873485902440565880637571116),(148,10884056434532395089986),(149,123707206115464),(151,4686022498752313917487),(156,207995991008910979545320988678),(158,15503630505),(161,490925348289396781),(163,69823149383703),(164,1153061705292841117),(165,1107991623890280617),(167,52231164887063),(168,9445881514501724569791),(182,135802303979668),(188,1824030971037630470),(192,38387305941911552959955004),(193,7121168344774156394517),(194,436895898267099168),(195,1013429776953016372),(198,1035937875927834652),(203,454892702778163205),(204,10773132750418941878276),(205,10773348923201055662084),(206,53332488675393),(213,16510337205),(221,3837377681477190885412),(224,51683154108442),(225,122105418783588687511167017),(230,1107991623152009382),(236,140754602934444),(237,727944410248868922977430323240),(238,125906229469331),(248,8449514115399096279176),(249,14647097636781151133702),(251,1013427578131185728),(252,35738154770449),(254,7121298999746992775313),(261,66497598579374392717058196),(263,1148515765876817952),(264,99517480599709),(265,17614096561584327188257083269163991089),(266,604184865318429938479321612437),(267,1436706559140151340),(270,59379802447925),(271,103915929854108),(272,414377899861377029),(273,67623992074276),(274,12483674284),(279,35667148993257142550298631),(282,2576106208444534874833731841376300),(283,9445777913566272553133),(284,12819341489),(286,104466222588052),(296,5152252032179510946872818614304915),(299,941309501624582152),(302,1112516666678870180),(303,77078282337941882249027756),(304,5192928278081084119313216737632428),(305,140199880630407),(307,1108019661638115476),(308,1153051262549614759),(316,8523427196330918617140),(317,1013431426018943123),(323,1153027618217631889),(325,102266461061265),(329,76775866442615785679896731),(336,572010485164728400),(340,122105418783584289129087008),(341,756690503667785768),(347,127008962699471),(349,9408699764637844086932),(356,414364154623983636),(358,103366241058964),(359,8560320680630919962790),(363,69826907979838),(364,1556646),(368,51682885672982),(369,1148524020469465248),(371,125907840344228),(372,1315893708569132548068715563213403113769811972),(373,9408947493956987920574),(374,70126147101307335890870441),(376,954868684588482621),(377,9445881511752878268576),(378,864795043847962779),(381,1044962122311327879),(382,8301823051074750234764),(383,936835043887792261),(387,831925025839625061987854589985),(392,35738289086493),(394,617050326775963686),(400,1107994921686679684),(402,106115557081245),(407,262471398990104467996261335084),(408,123707138408500),(409,105565801316508),(411,4353900032388126728239),(412,8523538497),(417,571992890830880815),(422,1044962120096456873),(423,140200686117036),(427,869291495843684413),(433,32947139744644019507281964),(439,1008923427472842921),(442,1008892638194090080),(446,69825498456117),(450,80273342496835),(451,8523472967),(452,14647246270964299276292),(453,207989946379853442644585889798),(454,99515802632276),(455,108311694327940),(456,109411205955716),(457,116008275722372),(458,124804368744580),(461,1204384537726240838788763832915610642992709676),(463,1044961022799421613),(465,10779756656385511582251138867661867789127438893079),(467,631424986976031819071848169606),(468,8523489359),(469,11953940565911115702276),(471,1040457422299799725),(472,1008885487811174433),(473,1031444175731146949),(474,71335183677961896652873934),(476,35738289086481),(477,85771571437601),(478,1026937276696404100),(483,2576168108166656024956687278940204),(486,12818833505),(487,53331481927712),(488,3837359656632313847816),(489,12027736550504854511622),(491,468412297619251205),(492,105015374389413),(493,227808171048175156737998290976),(494,9408852909568585605265),(495,1035945575865450695),(496,2150175606767148711559750597574688),(497,633902377621617324592832430214),(499,9408852893623519715476),(500,572010484829167648),(501,15503728812),(507,1153061709118496958),(508,9371648620261259255829),(509,103915996954781),(513,3837359656632179826705),(515,15053020595190753755202),(517,112709740839044),(518,3837386678229943779335),(519,1148553160547639473),(520,113809252466820),(522,140203236565158),(523,120406322233476),(524,572022029701234767),(525,532373460936253588940776022109),(527,2474746158441767312161170423955500),(532,106115557138606),(534,76775349870719781284741294),(537,468430991934496847),(538,1148548761762906278),(541,4353900032386247680047),(545,3726571094802407170056),(547,74355948470745615372197924),(549,1153061709118423233),(551,38387453479846891496267846),(552,4058752127208774099017),(554,67405252188283597323616392),(555,7637744768020833730696),(557,1026943871617933408),(567,9445804950009255952588),(568,9445881511201511907504),(572,1153047412447191216),(585,60480052568102),(586,963869284827144244),(587,123707138424884),(588,67074571878445),(590,1153027619291398301),(591,572022030171037743),(598,2211045120614873819911350741155844),(602,1144039660952993897),(604,51682885550102),(605,1035945022283628572),(606,1026919682362122292),(607,5192928283823518579398113192476724),(608,77078245340852798707007655),(609,17181450397),(615,454910296508121096),(620,77077544427583856064520274),(621,77378373709265926932037673),(622,135253286363285),(623,138000857333908),(624,140750441848992),(625,140203303690433),(628,118209580367924),(630,140203236565190),(632,1153027620231151795),(634,105015844151461),(636,130857454854310),(640,131400163311710),(643,468400752277233669),(647,5192928280196888784582656652607656),(648,1099005318041018564),(652,123160135106716),(653,1144031959606591520),(654,17114218668),(665,32039928803546089866297350),(666,495452590638293065),(669,4095636594410358423596),(684,1148553160883183793),(688,1148539965200146604),(690,1099008066954502308),(691,6641552986211915038749),(693,963886880570277940),(695,15436906723),(697,86321596080264),(698,1148545463832322223),(699,50033618231368),(700,29140413947945),(701,3837251556495415623687),(703,454917443333464069),(704,15369412741),(705,11141111895),(708,1062977070777794724),(711,8523726942),(713,38387748677300463782781010),(714,900812841253666868),(715,32039670540121858879045636),(717,1918587496001439842308),(721,123707138572340),(722,7121303499497859432553),(725,1071984270166769830),(727,69826371133527),(728,6107603004),(732,9445881521099197178046),(738,14429888678),(749,9408879935014238273736),(750,436895897461628957),(753,3689691127350883926025),(754,1148555359906676908),(755,3800484189480675614761),(756,5704687645),(757,67076987822125),(758,12953534641),(763,1639370194458083372),(767,130307430383788),(771,572024229798355023),(772,1648378493358686254),(773,1648386740299874350),(775,9408884439714115428528),(779,9408884439714182652111),(780,140200685936800),(781,1144045712428351662),(784,671086927717965897),(785,3837386689776091471910),(790,815207064401518665),(791,7248502869),(798,463922444504735766),(799,69825297104947),(809,1148552610657673382),(812,137997233078366),(819,1148544913472413897),(827,70126146529278156947759125),(844,262473514794756239832910438404),(845,572022030170824763),(846,140200686035104),(849,1153061705090981983),(850,140200685994141),(853,869293694933958672),(858,59380540940356),(861,572013784035156041),(864,110621398517237324282839118),(865,69826371108926),(866,140203236270257),(867,141304090280127),(873,1153061708313116862),(874,982955826953629079724622422086),(879,262472305979648617592566333456),(881,3099179116718851145732),(882,869299193499615293),(883,140750441676957),(884,35737148137504),(885,414377898519330836),(886,1751958533056086060),(887,1823994134176776196),(888,1842008532686258180),(889,945855437886095507),(890,77378373745324965554774164),(891,7379508363184359145493),(892,125357748715625),(893,125906229469332),(894,1035951070872674400),(895,15906668685),(896,1144040760464621673),(897,69826371133505),(899,1859774),(900,1144040764491153513),(901,1035953273654026336),(902,126459139653737),(903,38387305919408949797847092),(904,3318043),(905,571992889958408224),(906,727940178934488086356751859717),(907,572014334059495469),(909,3219749),(910,3252517),(911,17047404663),(912,332152147535811276845649453768448001253428),(913,2150158270771006118244577152737324),(915,3252519),(917,3350823),(918,1769972931565568044),(919,35738154827823),(920,1783483730447679532),(921,14352044320389790793794),(922,1819512527466643500),(923,1842030525603495980),(926,869294245563105428),(927,32989308690452),(928,14499618272979467206722),(929,14942340130748496445506),(931,4990044759106894469259077324824638),(932,1031430429688086685),(933,990909030104334517),(934,436884902143926289),(936,4949492321115697447272464794386473),(937,3318085),(939,17614299425299583487190228511790563400),(940,8264843976389180268597),(942,1008923424519667808),(943,140203236532443),(944,14610298737421724516418),(945,2109620688057955812204622354128902),(946,1144000075715485749),(948,14161526950),(949,3318097),(950,59380540940324),(951,16846340286),(952,80273342496875),(953,756685010740740136),(954,1026900988382969956),(956,900800198816596040),(957,106113677393948),(960,954843394345042004),(963,864771401797632064),(966,1143994578694602878),(967,963850593599782998),(968,1035908187637710950),(970,6778691661),(974,981901280825409620),(975,657604719426961424),(983,32038895664264827327799312),(985,15906349183),(989,123708011618464),(990,9076599781630398881865),(998,4058752127208505663561),(1000,1153056757490630816),(1001,4058752127208035762198),(1002,292768063793995808),(1003,572010484829118496),(1004,1008886589873487968),(1006,57181383041069),(1007,1148555359436914878),(1008,57181383336013),(1009,5704917069),(1010,126459138875433),(1011,1108003719926767687),(1012,1008892084880941089),(1013,126457260343401),(1017,810728206269186100),(1025,1008898681883779112),(1029,1144000075715584033),(1037,314468810276252043934337310764),(1040,864776896872185889),(1048,628933389016735290321900470288),(1051,3837377668281373466665),(1053,125357748199465),(1055,2150098844208105591415719610859524),(1057,1026915284316102793),(1058,7674566190327676338225),(1059,73752887527039391577047177),(1060,127006345150630),(1061,122602056810525),(1062,35667149065323534828773383),(1064,1153027620231053457),(1066,9445804950009323200717),(1073,9408915951713541472296),(1080,139645896450142),(1086,4685941425714831745097),(1095,292763115857453076),(1098,314473646569884865102522949700),(1101,2555838656236901012812690897838146),(1102,463922444504809545),(1103,463924093772251215),(1104,6383316631413488566420),(1105,463926291520200745),(1106,69825297276990),(1107,1071984270166614182),(1108,1751958533525987372),(1109,53332622876701),(1110,802216581217963559589350285382),(1111,51682885394454),(1112,1182081069604079713180101155827970467391127618),(1113,8523579452),(1114,4353927054535982620742),(1115,98961684234292),(1116,572014883949437010),(1117,92365419872296),(1118,123158791979092),(1119,6443139144),(1120,6443155528),(1121,123709420126280),(1122,1026930679089012800),(1123,105558754000960),(1124,69826908110942),(1125,1153027620231151785),(1126,35738288914461),(1127,1026906483994468380),(1128,1035937878343753792),(1129,69826908110910),(1130,97867675975782),(1131,1144040762612105321),(1132,8523726910),(1133,81919253839900),(1134,1035937877538447412),(1135,722988418740655753939327975428),(1136,9445881518349948297423),(1137,572013783363952705),(1138,1004359347591520278),(1139,4538394495273078022217),(1140,900801844728102964),(1141,1143996227424780340),(1142,1004359347591594057),(1143,262470492037476332793191841836),(1144,609138438975003871660595593416),(1145,3837377660034230853670),(1146,127006345175209),(1147,16510238783),(1148,17114316978),(1149,1108007568553853107),(1151,69826907979835),(1152,9408969986663605567636),(1153,134153036538004),(1154,1008927826794610843),(1155,1144013267908943924),(1156,17114325164),(1157,2150175607069564678944540112306220),(1158,954851638131720256),(1159,963858837386477632),(1160,1044941227764777096),(1161,468430992873914404),(1162,88521222914112),(1163,572022030372397118),(1164,1157548262489571424),(1165,1148553157460459686),(1166,46733808001044),(1167,876630),(1168,14429864102),(1169,67076719288349),(1170,67076719345693),(1171,7822068051783042080809),(1172,1026879545892315177),(1173,495452590436827177),(1174,9408852909568585629841),(1175,274854729019115366590001463342),(1176,3959857188),(1177,69823350833184),(1178,53332153114644),(1179,67076719550524),(1180,2150190453584585897409895756611588),(1181,9002970490152766119957),(1182,436884902009708561),(1183,554002134774620196),(1184,572010484829143110),(1187,2990417),(1188,9224471042172615540923),(1189,130300315705397),(1190,1639370194458026028),(1191,8523710556),(1192,436895898602479645),(1194,7822068051783578886153),(1195,16443228326),(1196,3984965150914137202761),(1197,9445602264932789231649),(1199,1153052362061512877),(1200,436895898602676297),(1201,140204578291884),(1202,35737685065760),(1203,454914145604223049),(1204,15905800284),(1205,16845873244),(1206,50581897388052),(1207,67076383940677),(1208,1031423831812767891),(1210,134153036538020),(1211,1026930671908069381),(1213,59379802611732),(1214,135252883652780),(1215,140203236565127),(1216,53332622417937),(1217,123314344747336098625716290),(1218,6174695484),(1219,50583239688252),(1220,382843355278901268),(1221,1098977826827509908),(1222,71333560125763489279221905),(1224,17114243244),(1225,436900847076106313),(1226,436900846605959197),(1227,122602056810528),(1229,3726571094801937383432),(1230,62870636653085369849487502),(1231,454914143926263849),(1232,50581561843732),(1233,7674624745369370738828),(1234,9224480056518695886995),(1235,17614137148688570892724093505833017390),(1236,963875880353570880),(1237,9002826357364987797565),(1238,954851642225360912),(1239,572013783632502857),(1240,864776894657568821),(1241,554007631661555782),(1242,73751559406503730701631636),(1243,69824693108765),(1244,51133398310982),(1245,47834460299284),(1246,35667149065323535231688772),(1247,572010485164662857),(1248,12953444521),(1249,46734747344916),(1250,139650863194285),(1251,66497856833787026402869393),(1252,5387097861545668386849),(1253,3837377677628094578708),(1254,572010484694786101),(1255,1148555359034204353),(1256,55531444805705),(1257,2150170653798176453410861072367660),(1258,50583239294995),(1260,314470321470415540720478142508),(1261,4353900032387120152614),(1262,15503630511),(1263,126457998540934),(1264,50583239622676),(1265,53332488618063),(1266,7248552027),(1267,59380138156052),(1268,46733270949908),(1269,140750441906336),(1270,127006345150639),(1271,332152148205239737023341769194789487059014),(1272,463926292795432998),(1273,35667149065317487514796054),(1274,7859258839086304477311),(1276,8523595838),(1277,8523538494),(1278,140200686010534),(1279,14429765779),(1280,7932757550916841758815),(1281,126457259827241),(1282,463918595878494230),(1283,124807187701924),(1284,124806717800596),(1285,1067447680156934276),(1286,64383048409795003325096029),(1287,531484135765237830),(1288,8412706195644597207197),(1289,15503605895),(1290,963869836059918422),(1291,35667370430758768689618982),(1292,69827176357953),(1293,1144019871287713966),(1294,117110606307506),(1295,9445881521099733713007),(1296,815207063596113949),(1297,16510263471),(1298,15503704245),(1299,9372054009106090336404),(1300,103912372346909),(1301,53332488560657),(1303,963863238788849750),(1304,314473646569911890550188687407),(1305,8301827554674377588872),(1306,56631627399206),(1307,69826907922494),(1308,54432000286740),(1309,17114341557),(1310,628917065935527240566311518216),(1311,139652271947848),(1312,995412629462950021),(1313,9445881518900173586611),(1314,59927746158624),(1315,91816133959750),(1316,9445881518899099844780),(1317,6510329885),(1318,69823350931488),(1319,7121298993149788815517),(1320,1148544913472233662),(1322,465521675725580317569332691084),(1323,14942340133497879494722),(1324,9371972920119111884869),(1326,1144039663100477545),(1327,1026937276695650388),(1328,1148544910586355878),(1330,101553347930352102320373776),(1331,454896551270432809),(1332,564567155771003225575670390932),(1333,486445941139406884),(1334,56826191711672146827321412),(1336,382843355748802580),(1339,69825498677280),(1342,53332488708128),(1345,117110136520868),(1346,53332421550112),(1347,53332421550148),(1352,17114341554),(1353,69826908004411),(1354,53332018855968),(1355,876604),(1356,53331616145440),(1357,7248289851),(1358,876636),(1360,6174507067),(1361,6174498845),(1362,572024230804594735),(1364,572022030170726447),(1365,743151115872550920),(1366,32038895664264827462058000),(1368,262472305868950137102397882384),(1369,262470492148165809933201719312),(1374,6174416941),(1375,6174548027),(1378,67075914219597),(1379,35667149065323536305479753),(1380,4538430527368699109414),(1384,468429892825489444),(1388,1148544913740849353),(1389,4353900032388327727111),(1390,8560194582591139094664),(1391,4686022498754461556768),(1393,69823350923296),(1395,3837377682025805750308),(1396,4362559520),(1398,3837359656632179630088),(1400,831924723608170158329017245737),(1401,1026937825176912004),(1402,8523620414),(1403,14429962421),(1405,572024230804987966),(1406,9408708776786176376992),(1407,860257356004376670),(1408,9445804952206936744081),(1409,1144020420103487504),(1410,604186074354943536044875022504),(1411,572022031244599355),(1412,1157531217576312860),(1414,53331213131793),(1415,269902968788186869195566759980),(1416,269902968788186869195566759997),(1418,1153049061915754605),(1419,53332622876704),(1420,17114243238),(1421,9408947490659057287334),(1423,14905446628855839596585),(1426,981902380337037398),(1427,21103644601263457654040081686669410348),(1428,9408947493957323702462),(1429,752158315127275528),(1432,117110941851805),(1434,116004651442244),(1437,122408425186410819356295234),(1440,4021858607171692167176),(1441,7822068058931142991945),(1448,66498484090639526938181777),(1449,9445881521099733713071),(1450,15089670863666976956420),(1451,35667149065325183559393312),(1453,32946918275626545650696196),(1455,4353900032388126875727),(1456,1765480330611507246),(1459,2150098845719447346883892655210500),(1460,9408947490108965724358),(1461,5172623582532897584992720542728230),(1462,67077457584181),(1463,53332488675360),(1466,1004367593928802374),(1469,8523620381),(1472,1148541614467727558),(1473,572010484694515741),(1474,9445746397714998100125),(1476,62870636653085369849487496),(1477,53332488675408),(1480,103912372445213),(1484,53332153073729),(1486,815207064065974345),(1487,685850821877394178768682688578),(1488,87971467501701),(1489,69825297309758),(1490,77380661402830222222934182),(1491,139652338819167),(1492,3837377684775725768740),(1494,954875284611965065),(1495,454914145604149268),(1496,53332421566496),(1497,50581897322528),(1499,6510256195),(1500,53332018757692),(1501,53332488675357),(1502,6510272541),(1504,9408884439714182586569),(1507,1153061709118496990),(1508,17114341542),(1509,1153061707440578750),(1516,53330676531248),(1518,118209647952019),(1519,9445804952206936891567),(1521,125906229428372),(1522,35737685082148),(1524,1049465172316979241),(1525,69825498677277),(1526,53332018872388),(1527,69825498357789),(1528,53330676531260),(1529,105009870544956),(1530,8781713156154913759408),(1531,67076383744045),(1532,53332622778385),(1534,16510140563),(1535,8265105231901107585169),(1538,50581092057133),(1540,12885778485),(1541,53332622811168),(1543,69825498619933),(1545,118210252128422),(1550,4362584093),(1552,9408965512754617655486),(1553,53332622712861),(1554,262463237744553761983627837444),(1555,8265105231901711663252),(1557,572010485164728352),(1558,14610298739071461736514),(1566,8412679160296561352741),(1568,1071984268623061157),(1569,7248240693),(1571,1008926177124515936),(1574,17047535735),(1575,1728702),(1576,8707908163811694452869),(1578,572004986935435337),(1584,1783483730917580844),(1585,46733271146525),(1588,53332622876737),(1589,8117526774614708363397),(1590,14905446626656480772140),(1592,87971467427973),(1594,53332018872340),(1596,69825498636350),(1598,2251609936497483573855380341899308),(1603,468429893160902701),(1610,436895898468065297),(1611,4501537032623068954643),(1613,105007723020320),(1616,468426593351049284),(1622,2150190453584401461496005454520324),(1623,14905541226988472623148),(1624,8523595841),(1625,67076048461901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4c0c3895f04c1 0x61e36c860d0ebe 0x23ba130c2970515 0x58c53b428b8a5e) (w 0x102420985168e53 0x1d1627f87428827 0x156a3c4c4630ab9 0x17dc31747db8fce)) (q (w 0x1aca3bfc77f080e 0x356349894f01aa 0x268a3f3c66f0ac9 0x124198484f8112) (w 0xcc640984e91022 0x207440784fb0e51 0x14c436044e98662 0x27444df87410f06))) (q (q (w 0x16444048819101a 0x19e440a87950d26 0x2074198880f09f6 0x75c25e856b099a) (w 0x1ca627d85568d83 0x17ec14a85010c65 0x241c39484610b92 0x13a440386c107d6)) (q (w 0x20741988679101e 0x6bc2fd858c89d3 0xb640e987f3076e 0x2e8c32c833b134a) (w 0x204429486790d1a 0x15b4263881d0662 0x14ea0d7c4e90cde 0x19e44df88b30d36)))) (q (q (q (w 0x24bc1cb8894876f 0xedc27584ff0962 0x1fcc26980f7101a 0x195c33582b503a6) (w 0xb7416c85af023a 0x12f408789f90676 0x20641f58227035e 0x19e434685911012)) (q (w 0xcc4408852903ae 0x207427484c70d26 0x191c2be41af86ba 0x6bc50c8806876f) (w 0x13a426388110d26 0xcec5d141af903a 0x13e225ec52905b2 0xcec35f86010ba2))) (q (q (w 0x72c33c869305b2 0x6be40e81af0fda 0x164435c8a6111a9 0x15aa274c1cb035e) (w 0x13a43f685c309a6 0x121c5ba86d68a03 0x168c40946598cc6 0x64c1d08ae68cc7)) (q (w 0x1d8458f838906da 0x302c27784630e86 0x58c0ce8b9915d2 0x20342e1867d0a56) (w 0x204440488190a02 0x13a43f685c30cc6 0x5242b387b68a03 0x203440381af05e6))))) (q (q (q (q (w 0x1b6c27185590b9e 0x1a343068501100e 0x17242714501835e 0x1b6442a80c28ab3) (w 0x25222b3c60d0ebe 0xebc331c22512c6 0x172c2ba856d0cde 0x1d5c3488cb2875f)) (q (w 0x12dc28f85270dae 0xebc407848909f6 0x159c1df88130cb2 0x172c5e0860d09da) (w 0x6bc346881907ca 0x20542b688110cfa 0x31042c343af8a02 0xe9c22989630bf6))) (q (q (w 0x172427685db03a2 0x15b4346841512fe 0x9e42b5866f035e 0x140440a84e9075e) (w 0x23e213cc1af0c1a 0x1a3430686d70cca 0x1b6c26d43af835e 0x31a440344db8d72)) (q (w 0x147c2a1881309b6 0x6bc263880f075e 0x9e613c84e90fda 0x61e0c385b30b45) (w 0x29c14b80350f31 0x61c2a280c30bfa 0x29e408875f0db2 0x5540a981030221)))) (q (q (q (w 0x13bc3888ab3088a 0x308c605873507c2 0x9c4574855b1732 0x58c295836b04fa) (w 0x131c40880a71026 0x89c4048819101e 0xa2c63440a78fda 0x58c5428ae901a6)) (q (w 0x202440c836b04e2 0x29c3f68163044e 0xcec4848353100e 0x30e0d784e904f2) (w 0x201c0538049092d 0x9e419d890906a6 0x30c40981af09d2 0x94c56486ae814f))) (q (q (w 0x2d5c1b585f7049a 0x2ba45d988ef0682 0x30e3a1877d0cf6 0x2a140c28a9909f6) (w 0x58c266880d11ba 0x202440c84cb1026 0x672088c0a7102e 0x2044024881309f6)) (q (w 0x131c24a41118222 0x20520a9c111101e 0x154444d87210cde 0x13ac408880908c6) (w 0x203c26384ef09fe 0x20442dd819d1732 0x205c45b880f098e 0x54e0a98111014e)))))) (q (q (q (q (q (w 0x157a0aac433080d 0x140c18c818787b6 0x54e0a98812835f 0x9e612682530b41) (w 0xa2e33d843b06d6 0x44440784d102a5 0x155c21186ae8223 0x1aec40e415389fe)) (q (w 0x237431181b91792 0x201c0538817101a 0x1f8c55943af8222 0x155c44f81610aee) (w 0x203c27d8489162e 0xf6e29588091032 0xf941ed84a1116d 0x14ac0538817075e))) (q (q (w 0xebe36d881c814f 0x20721edc6191039 0x5842ad853109b6 0x14c41ed87ec8877) (w 0x58427d855b0876 0x29c40884c7101e 0xf6a222c111100e 0xf6e08888070a62)) (q (w 0x2f2426286650981 0xd4c3478c4f1522 0x14c440e83db092b 0x201c05388110a3e) (w 0x1c3c1d743db8222 0x156c0ae87b7050e 0x13ec22287991032 0x29c40884c7101e)))) (q (q (q (w 0xebe1ed8111100e 0xf6e08888070d56 0x176436d84bf0895 0x14c43f6880d103a) (w 0x10ec230846b0a3e 0xf6c27d855f0ab6 0x131c40783af02ae 0x44440380a71022)) (q (w 0x14c45fc40a78662 0xcc627f8b8a8223 0x6ba1d7c5f90c65 0x91c50543db82d2) (w 0x10ee5d388aa848f 0x111643a88ab0f85 0x31f224bcba705ad 0x23fc605855d0456))) (q (q (w 0x29343818aa9122e 0x8ae1a2816306d6 0x29a25fc69d014d 0x10944b744c18852) (w 0x15042a28b24884b 0x140c27d87c089b7 0x195432e826689d3 0xbde17b82248a03)) (q (w 0x20aa11ec32b0479 0x29a2b3c0a70076 0xab4541456b9202 0x14a420c804a8b47) (w 0x10664a684ae8097 0x31d22e5c30b1541 0x2d6a243c4c5090e 0x1fc0f84659884e))))) (q (q (q (q (w 0x27604e82ce83e3 0xb72167c2a7192d 0x10dc2ff44f189e2 0xd4c3b789ce886f) (w 0x19ec43c465d8d1e 0xa5411b46ab8cfa 0x21fc0248872846f 0x1f0c02487c08d83)) (q (w 0x2c94024879c8e07 0x1c8602882d88e23 0x1ca643c804910d9 0xcec1a98a3710c9) (w 0x128445f47578cfa 0x122c58747998a9e 0x64425584af084a 0x25ec35986eb0466))) (q (q (w 0x132c42c479d8d26 0x13543cc88570092 0xd4c53b88648f33 0x13f41c1837b02ae) (w 0x1bdc4f043838f7e 0xe0c18183290f6f 0xe0e3df84fd052a 0x1ede3df84fd0f6d)) (q (w 0x29dc3f6ca9110c9 0x1edc15684e102ae 0x138618187bf09fa 0x21623dbcb8310c9) (w 0x1fac278800b0d1e 0xe0c04384e11196 0x29c1e68a2489c3 0xe0c36d88650bd2)))) (q (q (q (w 0xb721c1c7bf07d6 0x27823f9c68f079a 0xab405386f7063a 0x1efc27e87f30f7e) (w 0x1fac4a885948def 0x1bdc42c800b0912 0xe0c27086db10ca 0x4fc0e043838f7e)) (q (w 0x1a6c2ad8153046a 0x8cc349853113f2 0x138627d8679129e 0x1b6c432883500a6) (w 0x216c1c181710dce 0x1d5c42c40538f32 0xcb452a81368707 0x1efc1f5821b011a))) (q (q (w 0x21943cc885b17de 0x236029885701ee 0xe0a2cacb7b0f7d 0xe0e15a82dd098e) (w 0x74c26384bd10b1 0x14c438744bd8ef2 0x29c59887bf0a06 0x21841ae84bd011a)) (q (w 0x215c346838310ca 0x1b6c3cc885b00a6 0xbce17984e2811b 0x140c17988b310c9) (w 0x1b9c4f587bf0606 0x2363cc885b011a 0x2602179c1710b29 0x21941a98a510a3e))))))) (q (q (q (q (q (q (w 0x1e840b887bf05e6 0x1e6442d808d02f6 0xbce29882d6811b 0x216c2638bbd10b1) (w 0xe0e42b81710f7e 0x28744328b910f7d 0x29c156869d1662 0x1fb225ec85710b6)) (q (w 0x644587459597de 0x6e40f381e50452 0x13bc08682d900b6 0x218441a88b309fe) (w 0x1a4c30380390fea 0x219442f87eb097a 0x216c029808d0706 0xdc4079869b8f32))) (q (q (w 0x16543df86e70db6 0xe0c25e88570606 0xdc63cc885b00a6 0x23cc16783d71271) (w 0x216442e85691146 0x193c32d868f160a 0xa5416e862b0c52 0xde4185831b04de)) (q (w 0xae443088350d36 0x1efc07986930fea 0x27ac36d886517de 0x19ec3f584bd06e2) (w 0x216c046838310be 0xf3402988570f32 0xdc44f586db10ca 0x1e64029838310b6)))) (q (q (q (w 0xf34372869a86e3 0x21945f787bf01e6 0x14c1c184bd10ae 0xacc2f6879910b6) (w 0x1b6c1c044bd86e2 0xacc2f684bd06a6 0x1e64029838306e2 0x1efc4e0832486e3)) (q (w 0xc0c43288b30a06 0x12f630c829b06f2 0x1a4c25e833b15f5 0xe0c1b8861910ca) (w 0x14c046885f0cf6 0x29a029c79910b6 0x8c4165408d9662 0x1a21b8c31b0072))) (q (q (w 0x251c2fb409d813a 0x8d21c1c42308da 0xc7c186810f02a6 0x43e28186931166) (w 0x1d241958c2714d1 0x140c46d87c102e2 0x8d605384eb09f6 0x2ffc1dd8aff0479)) (q (w 0x1ae45d386930cf2 0xd5c459423d82ae 0x11b614f830d93f2 0x55c11e80f10776) (w 0x2e9c26982350ab6 0x29c26686b9055a 0x22f211ac79900a6 0x12f622d823d8016))))) (q (q (q (q (w 0x1bf42cac00b117d 0x2a25ec4bd0076 0xd340f888690e16 0x230425e85d909a6) (w 0x29c0298799046a 0x8d651d888883e3 0x1e0c3a085f50e59 0x16742cf84490c16)) (q (w 0x1acc55186410d2a 0x225c62685030d6e 0x226442987010f9e 0x92c4f681c51476) (w 0xab40dc8429010e 0xca41958303046a 0x1a3c5dd887e8853 0x27f43e781cd0a06))) (q (q (w 0xab419583290852 0x169425a41cd846a 0x19cc4ba42358196 0x1c02214c873001a) (w 0x12f62d98709013a 0x12f447a803b0969 0x133443f4235846a 0x73421482350016)) (q (w 0x7c451d879900a6 0xa241bd4053814e 0x49e27f8126839b 0x1cda0f8c64516d9) (w 0x7c41624235862e 0xdee1ac89ec8513 0xf82214c35113d9 0x2ba41b6827704e2)))) (q (q (q (w 0x4da25ac52b02c6 0x4940d744bd920a 0x169628186b6835f 0x2db21cdcc870735) (w 0xc0c5dc45f5927e 0x18a627d8a6d0c33 0x1a6e3fa839d0fed 0x1f0a155c2ab0fdd)) (q (w 0x25234ec8270632 0x25605d80b50476 0x50e18d81430d61 0x2fb211dc67f0b25) (w 0xcac05345938912 0x1b9627d8a2a8657 0x1b3431a869112d1 0x1c0650680a68def))) (q (q (w 0x1c3e2d984e30fd5 0x147c29584950ff1 0x1fb636d82868eaf 0x1e5c36d829f10a1) (w 0x1fd43ab835317f2 0x1fce26987f68eaf 0x2a423abc75709f6 0x1fb43cb4807856a)) (q (w 0x5c424a851f17f2 0x1fda3f6c4cd0fea 0x125428f84c7132a 0x1fb43da815d0f6a) (w 0x1fe43ab8bba892b 0xad403847ed892a 0x5c4548810d00ee 0x24d438780d100e3)))))) (q (q (q (q (q (w 0x1fb43da87f90016 0x218c36b4077892a 0x155c1f9851f078a 0x1e5c258846b1482) (w 0x1c3c3b98ba10062 0xad402d80510fea 0x1c433286570cd6 0x3cc5488bc9021a)) (q (w 0x1d5c1a9868902e2 0x12543f687b50ff2 0xc640280770fee 0x1fe2038c4a11176) (w 0x1de3fb80490996 0xc601887fb00e2 0x1c627d84e11165 0x4fc1d481c111dd))) (q (q (w 0x155c0a982330692 0x253c16b86b30ab6 0x14c447f84fb0d26 0x1fc43f9813f8cf2) (w 0xc426a87fb1002 0x12565f780308383 0x1fe2270c5310061 0x253a36bc7f70016)) (q (w 0x13ec05b89371622 0x1c3e29685230d26 0x8ae33c85310455 0x1fe2307c5cf0c1d) (w 0x2f7c36747578092 0x149c3c447738c2a 0x3c607880a68f13 0x156a158c2b1014d)))) (q (q (q (w 0x192c0a147ed89de 0x1fce54d88ee8287 0x88a404c15d0f81 0x29141b68b6d0452) (w 0x17341764223861e 0x67e0cf80a68453 0x29a169c2d3014d 0xb4405341ab8356)) (q (w 0xbb619180a685a3 0x29a191c329014d 0xb5405340f981f2 0xb3616680a685ab) (w 0x29a080c2b90201 0x3b405340e781ce 0x3d607a80a681db 0x19d207fc0ff014d))) (q (q (w 0x19cc05343298572 0x19c633880a68ce7 0x29a0d2c1a5014d 0xabc05342ad855a) (w 0xc9e19380a6855f 0x29a0d3c1a7014d 0x6c405341ad835a 0x6ce15c81b28363)) (q (w 0xcca0dbc2b9036d 0x25d405343338572 0xfee1fd80a68ceb 0x29a406ca3b014d) (w 0x262c053402d805a 0x20464da80a6901f 0x29a409ca27014d 0x281c05348159322))))) (q (q (q (q (w 0x206650480a6902f 0x29a10fc2b9043d 0x211c053481d92e2 0x211e57b80a6906b) (w 0x29a429c903014d 0x1bd405340fd81fa 0x218e5ee80a68deb 0x29a1c6c38d014d)) (q (w 0x2a0c053488793ea 0x1bce37980a6916f 0x29a37dc6fb014d 0x77405348bb97c6) (w 0xdbe1b780a683bb 0x29a45ecb9d014d 0x2bcc05348dd98d6 0x23f651180a691eb))) (q (q (w 0x29a2c0c581014d 0xf9c053462d8c5a 0x240650880a687cf 0x29a481cb19014d) (w 0x289405340c5818a 0x52e0a580a6920b 0x29a3a4c749014d 0x2774053413d827a)) (q (w 0x1cf639e80a6920f 0x29a034c069014d 0x82c05347bb8f76 0xaee15d80a68417) (w 0x29a0b6c16d014d 0x287405342118422 0x250e4d580a6927f 0x29a20dc41b014d)))) (q (q (q (w 0xae4075412b8256 0xae63a580a681d7 0x29a131c263014d 0x99c05340cb8196) (w 0xd361a680a684cf 0x29a1cfc39f014d 0x1714053403b8076 0x137e26f80a68b8b)) (q (w 0x29a26ec4dd014d 0x168c053474b9442 0x27604e80a68b47 0x29a4a2ca15014d) (w 0x18a405345018a02 0x29e11480a68c53 0x65e1d2891d032d 0x8a61d4838707e5))) (q (q (w 0xae06f802b0595 0x1c0a0a3c145028d 0x5fc3dd85e9009a 0x134448ec867074b) (w 0x2526459887e928f 0x21d23ddc17f0f75 0xc9c16a4947928e 0x20642c542d5855e)) (q (w 0x254631d8ac8864f 0x215a11ac3090469 0xc7405f4953913a 0x25a60bd84be92bb) (w 0xc6c0f0822d0071 0x197c169496f8316 0x62c5a049718c9e 0x17e42e9858492e7)))))))) (q (q (q (q (q (q (q (w 0x10ac2fb43ad875a 0xc4c3598b6d12eb 0x2c344b487a492f3 0x1f0c43a84d310b2) (w 0x7324b4c32b09a2 0xd3c11281cd8db6 0xb3416881ad055e 0x25a607c866f12d2)) (q (w 0x5c44878b0d0f85 0x19bc429490f904e 0x134443a497f81f2 0x25a44a485031317) (w 0x25fc19587c30606 0x6245d44949904e 0xc4c33b8bb892d3 0xb4a4b6c4fb12da))) (q (q (w 0x2cc3d2497f8312 0x21fa059c26f04fa 0xcec1a281ab0d12 0x25264a4898b17e2) (w 0x25244c7c30310a5 0x214a4a4c0f90ce2 0x3c434e48538ce2 0x214e181835d10a6)) (q (w 0x56c08680f10f85 0xab447c499182ae 0xd9c43f833b132b 0x28bc4298991149a) (w 0xac44bf41dd83ba 0x43402d807303ca 0x6e418a812a92ff 0xcec0b282d90f86)))) (q (q (q (w 0x24f41b2836d10ea 0x9ac17e412b84fa 0xfec09981b905b2 0xb444bf80730de6) (w 0x5bc0868bff0a02 0xab41ae867101e2 0x21e42de812b0f4a 0x214c0ee87f90076)) (q (w 0xbd437941339292 0x25144ef82d1101e 0xd74338806b00e6 0x16f409587a5055a) (w 0x7743fc803b10f2 0x326a039c13310a6 0x15602a82d91322 0x25620484750129))) (q (q (w 0xcec0c487070b19 0xdc123836503c2 0x120c05d80b504de 0x2541ef80590372) (w 0x16643c85bd09aa 0xdb409880830165 0x16443a816909fa 0x434068894500aa)) (q (w 0x219c2c0867100e6 0x21e42de812b0f4a 0x214c0ee87f90076 0x15609987c31292) (w 0x21d419d88f90875 0x1540ab817d06ce 0x4ac3d281330f86 0xab401d88790b7a))))) (q (q (q (q (w 0x219c42981dd0ff2 0x2fac43f40559292 0x21d443384fd101a 0x252402a8827123a) (w 0x24745ff80f10f86 0x154413817b1292 0x253c58886b280b3 0x148c2af84690d26)) (q (w 0x111427e81670a5a 0x21d441e887b0f86 0x32c3a488f910fe 0x24744338571055a) (w 0x1e944a48055104e 0x6444ba405580b2 0x16610689311886 0x17642e98c3d12b9))) (q (q (w 0x20e4cb894680e7 0x76434f82371649 0x1cc23880830896 0x243c281885900a6) (w 0x55c4a386db06e6 0x5ec3d281710f86 0xd4c34484f1104e 0x1a243e888270db6)) (q (w 0x1ce41386db06a6 0x6ba041c31d0b49 0xaac3da855b0a4e 0x2dba04ac7f90ff6) (w 0xd4c46540b382ae 0x196c59440b58db6 0x4ae36d8b528177 0xcec04384971065)))) (q (q (q (w 0x4ce48486ce8263 0xb2a0b2c34f0d9d 0x252012c12d004a 0x1fbc3da81690fe2) (w 0x153c08d85030ff6 0x43e294810e812b 0x2f2a096c4d30fd5 0x11437841678db2)) (q (w 0x14741158804835f 0x19cc40787f11002 0xab426887fb01f2 0x1a4c49287b483bb) (w 0x7743f78031011a 0x1fec156893f0606 0x119413f408d89a2 0x22a4127873911de))) (q (q (w 0xd9c60587ed15d2 0x7765cc822312ca 0x8de295831302c6 0xb6414f81d1149d) (w 0xcec3cb86bb0ffe 0x5c43fa89fb17f2 0x8dc3f781c10062 0x1fc440087b50a56)) (q (w 0x8de04684d10ff6 0x23411b84950129 0x23626887fb0966 0x23604684c70ff1) (w 0x163a04ac5230fd9 0x1bb459d891704b6 0x26fc3bb877d161e 0x8de33c86ad0bee)))))) (q (q (q (q (q (w 0x157c1ed84411845 0x91e28186b30d2a 0x16443f584cb0dad 0x32c43f7808d0382) (w 0x1fc4400813e84d7 0x8da155c08d0fee 0x253c0a982e50466 0x1a4c16b893709f6)) (q (w 0xaae15587fa846f 0x31a43f7426b84d6 0x2343fb826b0062 0xb9626587fa84d7) (w 0x9ac3fd875704d6 0x212135c08d0fee 0x18343af86d910aa 0x1243fc82b70b92))) (q (q (w 0x1da042c08d0fee 0xaae1558077811a 0x1fec0468c690fed 0x201401880850fde) (w 0x21613587ff0556 0x1fdc135c96d0075 0x21427087ef011a 0x1ac08642ab85ca)) (q (w 0xaae2e482aa80d7 0xbd6302834911b1 0xfba17ec2ab0ffe 0x166a18ac39908ce) (w 0x48c00f86ef18da 0x2b140c283f5091a 0x14cc587839908ce 0x1c3c4a783c90466)))) (q (q (q (w 0x148c29684fb126e 0x2c1a091c6930b76 0xdce5878363089a 0x200417e812305c9) (w 0x15c404687f70fe2 0x48e15587ff010a 0x101a17ec4c90ff5 0xbf21efc5370a7e)) (q (w 0x48c3fa80850a62 0x2a9412689508247 0x258458742fd8cfe 0x261405f81250462) (w 0x1fc44008313043a 0x2343fb84fb0ae2 0x58c06142318fea 0x1fc440085250187))) (q (q (w 0x1fdc01887ef09f6 0x7c2cd4409811a 0xfd4257848d0792 0x2584233831507b6) (w 0x102427d84010732 0x2143f885bb0462 0xc43f782ab0ffe 0x1fdc26687f50246)) (q (w 0xb94042852f011a 0x21402488028247 0x2343fb81230ff2 0x48e01f8532810b) (w 0x8c6347849b0989 0x12f2155c6451809 0xc5628c80370862 0xf6e292852f0185))))) (q (q (q (q (w 0x2ee2200c1f30a65 0x13ec189821d01f6 0x65e06f819681f7 0x1c643998ca11325) (w 0x6ec18b80270332 0x3ec5dc8795095e 0x1fbc37c8a8709f6 0x1fc440086b90062)) (q (w 0x1fd404287fd0d36 0xc604687f7099a 0x101c01382c116a9 0x17cc0dd8a87095e) (w 0x22cc4df86f90be2 0x1fc440084fb129e 0x1fd404287fd0d36 0xc4402808d0fee))) (q (q (w 0x133a018c2e5099a 0x1fba0ccc3f5087e 0x1b5c37c81c1033a 0x1fe403b87fb09f6) (w 0x2343fb80850062 0x14242f488bc8063 0x2162e3857a80ef 0x1b52046c1a50599)) (q (w 0x113a0e0c7611562 0xb961d486030a72 0xc2204c005027d 0x129c39f406980d2) (w 0x205a218c309157e 0x13ac37b443b8606 0xf8454c890a888b 0x11a62db8958889f)))) (q (q (q (w 0xfd41f7801f035d 0x7c022859a835f 0x4ea00fc3f507de 0x1cc43f4045862a) (w 0xfd60028070862b 0x3e4339898f1165 0xd7418a83f510ce 0x140c48087c288e3)) (q (w 0x219c1b7805509d6 0x153c1ae831507ea 0x131c238c94708e2 0x1256104803088eb) (w 0x2d4a24bc8b31111 0x142434386b30d22 0x130418184bf06ee 0xcac3e28323069e))) (q (q (w 0x1dec28481ba86ef 0x6c4440845b097e 0xddc166808d0312 0x13ac08f437781ea) (w 0x6c444088bd0e96 0x3d41ae82cd011a 0xcac4db87c4823f 0xddc444811f0606)) (q (w 0x11d423888691182 0x220208fc4710996 0x171c2e08031103a 0x27e419d88468363) (w 0x19c42b6829286ef 0x13141df84cf1102 0x28a43e242938d16 0x12f6338874905a2))))))) (q (q (q (q (q (q (w 0x624267c32b0599 0xe743a589130f8a 0xa4c44184bd1102 0x126c15883770a3e) (w 0x6c4086805b10c6 0x1bd448c86b901ce 0x39c460886310d2 0x11d408f84cb0fb2)) (q (w 0x12fc44441b188e2 0xcac3e285091166 0x132c43481b10606 0x125a0d8c47508e2) (w 0xbb408b84e70ac2 0x230208bc3030646 0xb4433888810e96 0x24543bd8509022e))) (q (q (w 0x218c43481b106ba 0x132c3ec80e70562 0x45e2388475023e 0x220c01880a71101) (w 0x29e2dd85c70b82 0x32c08fc74b1101 0x23043bd847510d2 0x47a0d8c471108e)) (q (w 0xa6c018411f8ce2 0xbb60c489ca8527 0x19d21bbc1a70061 0x3c43e282ed023e) (w 0x144440810d01a2 0x216c05385c50196 0x6c44238869099a 0x29e2388475022e)))) (q (q (q (w 0x1f141a78509092d 0x29c181832b0646 0x11d42388869108e 0x1f3a053c4710996) (w 0x32e43287b1161a 0x1304551824b1559 0x19c43a482d10f9e 0x13ec3168abd1122)) (q (w 0x21cc43288990562 0x12fa08bc35d0f1a 0x3c4267411f82e2 0x39c15882d28363) (w 0xbb62e380528563 0x6240f18af5022d 0x28408582ed0e7a 0xc8c016893f0102))) (q (q (w 0xd441a981b90676 0xab42e28847010e 0x1712016c05b0062 0x11c4266802d00a2) (w 0xf94029402d814e 0x45e4068c4c8103 0x23a1a7c4630a65 0x212c46d408f82ba)) (q (w 0x29c07880f909d2 0x2ebc2318b0e86a3 0x8cc255848b011e 0x144bd85df0846) (w 0x278428f85570ab6 0xd4c423408f81a2 0x20404783508467 0x29c07880f909d2))))) (q (q (q (q (w 0x1a3c26e8486811f 0xd46053847101a2 0x5ec25f8beb11d5 0x236c42b8b0d0f46) (w 0xd4407880f909d2 0x23e04080a7011e 0xd4c19d8af510e5 0x108e2638351908e)) (q (w 0x55c0bd8b430abd 0x6b4121850e88eb 0xc8c14a82cd0dee 0x147c23085610db6) (w 0x12fc0ab855b0abe 0x121e21184fb0d0e 0x219224bc0710195 0x5ec24b44bd80e2))) (q (q (w 0x108c243810d02e2 0x140168081011e 0x1f1a016c0a708e2 0x1efa047c891181e) (w 0x2fac3df44238f6e 0x8ce1198470890f 0x1de43c086e50f3d 0x224404d8872892f)) (q (w 0x13a404dc8b3130a 0x24440d883030baa 0xdbc07a81a5011a 0xc7c4ec408d8a9e) (w 0x122c1cc859d1546 0x28e43e388911116 0x133e45e84ab095e 0x17c430280db0619)))) (q (q (q (w 0x253c551831f0926 0x1f04435886d08ea 0x2a7400284cf10e6 0x25dc2cb40db89d2) (w 0x1a4c3f08607007e 0x217c3bc84ab095e 0x36c474886510ba 0xc0c16680d101ce)) (q (w 0x6e408b8a9d0136 0x24440ff85d10baa 0x11c4266808d0536 0xb41b784e90466) (w 0x2192046c0a70a9e 0x22f4047409b890e 0x23e274809b06a2 0xdbc266808d034e))) (q (q (w 0xb411984710a9e 0x233c3df408d814e 0x69c52e8beb0137 0x13a404685b30412) (w 0x11c4266829b0466 0x29c2a7802d06de 0x3c40b8810c811b 0x296451e408d811a)) (q (w 0x29dc439886514ba 0x36c40e849681b7 0xdbc2668157020e 0x1d4037805b0a9e) (w 0x133404740db80f2 0x39c40e854f06de 0x1e340388780811f 0x17fc21c813a820f)))))) (q (q (q (q (q (w 0x157c2308633086e 0x67c0fd822504da 0xcac0d8811306f2 0x39c431881d011e) (w 0xdbc14d8005020e 0x23406d807500de 0x153c1198471005a 0x12f442b408f814e)) (q (w 0xde40cf8086820f 0x23c1dd832b0362 0x23406d80790536 0x11c4053802d0466) (w 0x21cc1e68378811b 0x13a427d832b02e2 0xb41b7829b011a 0xb611980a70a9e))) (q (q (w 0xab419085010989 0x2a00ac00f002a 0x2363ba87810b86 0x23e328866505a1) (w 0x13a401680b3097d 0x2c05a845a814f 0x47c01680a710d2 0xb44338893f07ce)) (q (w 0x14ac43440a7855a 0x2d633980c48167 0x29c0b684b309ae 0x29e3dd8081005a) (w 0x1e9a062c4bf10e5 0x36e1dd87c502b2 0x45e29c83a913dd 0x16cc37e809d0e15)))) (q (q (q (w 0x21a426084290016 0x27615680a7005a 0x16cc1a680810e19 0x21cc344814a823f) (w 0x1bec08f800b1166 0x47e0538303005a 0x14c45984750189 0x29c19584e90606)) (q (w 0x314176800a818b 0x274274811f0062 0x276053832b005a 0x316459880d0019) (w 0x22b44f780a50e9d 0x19f433984a1000a 0x10a41b7812d005a 0xab4053809d0982))) (q (q (w 0x1da44438888814b 0x274191808713fa 0x291c08fc2ad014e 0x168c47a8881007a) (w 0x10a444183c506de 0xab4053809d0982 0x47a0a5c02d00a6 0x8b41cb81e30372)) (q (w 0xe40328b0f07e2 0x13dc08b80a51562 0x222445980b709d6 0xf140a58571101a) (w 0x1444287c51106 0xc4339832b0606 0x4b433e85a30312 0x274260842906de))))) (q (q (q (q (w 0xb402982ad014e 0x1f2443e8120814b 0x14c05280c50a06 0xc0c016835d025a) (w 0x168c1b784a10656 0x29c04e84c10852 0x2a04ec7bb055a 0x43c43940a58b7a)) (q (w 0x236c002835d101a 0x27407c886910de 0x2a053c02d0f76 0x69c48840c591ae) (w 0x16cc38687eb00de 0x3d401687790016 0x2042c8809d01ce 0x29c00585bb014e))) (q (q (w 0x270c3e24081805a 0x27407880d1126a 0xb601680490912 0x284a037c06f0061) (w 0xb41c6886d055a 0xb6040809d01f2 0x1e4a040c5fb0c69 0x814018409d97f2)) (q (w 0x1b142298636814f 0x1b6c276860d0bb6 0x1dbc367411f8b92 0xd4c30686db0d0a) (w 0x4b60c885f48243 0x14ea0a5c2950491 0x9c0604159889a 0x2c26587c28183)))) (q (q (q (w 0x16cc0ad87c10f8a 0x67c10488b70422 0x1e41568219051e 0x4320b6c163102a) (w 0x69e0ab80f500ea 0xaec339870309ad 0x6ac086826700fe 0x132c06d41b18d12)) (q (w 0x6ac07382bb0362 0x55c1ae81a71392 0x5b40ad82630d12 0x1f14265870281b7) (w 0x14408680f101f2 0x56c47e890303aa 0x1a240ab816301b6 0x5b60b187e881b7))) (q (q (w 0x26740d3c1630761 0x139404f8517085e 0x82c27a88a10826 0x5b407880fd0422) (w 0x241c09e8157055a 0x205410d89051206 0x238413d416d81b6 0x228428585630232)) (q (w 0x3c4108820b04ce 0x86c483813d0d12 0x56c381413d902a 0x99c33981b18996) (w 0x36c0b6813d0d12 0x6a0f1c35d02ae 0x78c07a80e702b6 0x36c509816d027a))))))))) (q (q (q (q (q (q (q (q (w 0x4f60ab835d055a 0x1e8a0b6c4d10361 0x210a0d8c7a50092 0x19c410889c503da) (w 0x204c47e81ab05be 0x1b020f1c0f1055a 0xab441a805513f6 0x6c20f6c4cb09a2)) (q (w 0x132c268807902be 0xd7c3f581e882bf 0x6240af803103da 0x78c327868d12e2) (w 0x3c409e835d09aa 0x55c086805b02da 0x21d20afc16d01e2 0x1a3c42d888311c6))) (q (q (w 0x4340f1807b0d1a 0x69c3e2888901e2 0xd740af815b02c6 0x1ad209ec13d02ae) (w 0x1fb20afc5f1084a 0x131c3c7416d824a 0x2b7c04a8b2683c7 0x7b62568468812b)) (q (w 0x136a0fdc5d90061 0x60c01642058a86 0x82632f88fa8307 0x1402105c16f1741) (w 0xd540e6421b805a 0x4ae1aa812a839b 0x127a116c175050d 0x1a0408e42338d02)))) (q (q (q (w 0x4ce3448132823b 0xc9a131c5df06c5 0xc4c4a1426d8ce2 0xa1e1c7841a84f7) (w 0x2c3a147c5e1125d 0x94c17e429b8bbe 0xa2618982888577 0x1b7a012c0d90049)) (q (w 0x1a4c09740d989f6 0x94615a8250825f 0xb920ccc5c10331 0x1a0c0ed42e58796) (w 0xbb6202881a83b7 0x194440782f7011d 0xa34018408f8cca 0xa461488030851b))) (q (q (w 0xc20d0c1a10061 0xa0c018419f833e 0xa6614c80308507 0xc217bc5d50061) (w 0x175c01842fd8b9a 0xc862e88030863f 0xc214ec29d0061 0xa1401841eb83d6)) (q (w 0x1e603c8030850b 0xc203ec07d0061 0x1d4018407f80fe 0x1b6036803080eb) (w 0xc20d2c1a50061 0x71401841f583ea 0x71e0e38030838b 0xc20e5c1cb0061))))) (q (q (q (q (w 0x6a401841a38346 0x7be0f780308353 0xc20e4c1c90061 0x7fc01842018402) (w 0x81e103803083ff 0x752018c2030061 0x75c0da41d583ae 0x6ce0eb81b2836b)) (q (w 0x45a098c9090261 0x1a0402541178cfa 0x2e04658878c8097 0xe4c1c88c690fb2) (w 0x103c0a4801a83af 0x311c2a688ab0db6 0x104420b840b0996 0x75c3c3851f0d1e))) (q (q (w 0xe4c1c884c50a3e 0x1e32101c68f0f02 0x25cc01c4323929e 0x13bc53e43278636) (w 0x80e26382028657 0xd3633883770b15 0x2a1427680c30f21 0x157c3c6846708c6)) (q (w 0xa1c2638781129e 0xe441c2877102c6 0xe3c33885850bde 0x1f62061c203072a) (w 0x30e06182878996 0x30e061802d0f0d 0x1e320d9c2430365 0x132c623813f1522)))) (q (q (q (w 0x1dc432b866f0f02 0x104420b840b070a 0x162c0d985848487 0x1e1c4b682868367) (w 0x6cc33787810486 0xe3c10180c30487 0x72c2d640c3872a 0xd56149820686a3)) (q (w 0x75c00d86a50f0d 0x147c26387810bd2 0x242416c84c503d6 0x131c3c0813f0f1a) (w 0xe4c1c883850ee2 0xe3c2c581a3069a 0x75e3478203072a 0x2a441afc96d0f0d))) (q (q (w 0x19bc3c0813f0f1a 0xe143b881d70cae 0xe541c78203069a 0xd8e266877883af) (w 0x8ac3c640c38186 0x13243c88c4715b2 0x30c2e385bd0ef2 0xe143b8802d0f0e)) (q (w 0x104420b840b072a 0x80c1c783950486 0x30c0eb82868187 0x7ec03e8adc8187) (w 0x311c1ce8aec80fb 0x102c26384cb0f02 0xd8c2e08411082e 0x75e02d80c30eea)))))) (q (q (q (q (q (w 0x80e33c86051461 0x1e1a121c6890019 0x19bc2c542878392 0x21c527436f85ee) (w 0x7141af83a982e2 0x1e7c0d18c950036 0x125410384610fb2 0x1fc1fe84d500fa)) (q (w 0x16ec3ba8779069a 0xe541c785b30b6a 0x1f621afc7810722 0x27c43c743b189a2) (w 0x1dd426384d30ef2 0x72c3c843cd8372 0x2f921f3c1a3079a 0x258c09941f183e2))) (q (q (w 0x168400686010db6 0x6c18e867b0072 0x17bc0f887870752 0x1e3c1da834d078a) (w 0x1e4426383cd0b76 0xe541f381cb038a 0x128420884170312 0x134c3bc81eb0372)) (q (w 0x2da20f7c38f03de 0x2c3c743b58d0a 0xf363ba85b506c6 0x25b43c3829306bd) (w 0x174c3c7800b0b7a 0x1e041f283cd0186 0x2943c743cd89a6 0x1e3a1f3c0c306ee)))) (q (q (q (w 0x16d4202c00b099a 0x1e041e683e70eea 0xe441da879109a6 0xd343ba43cd872a) (w 0x10142d985b50b7a 0xe441da8791071e 0x187c0b243e7872a 0x1e1c32885fb0c4e)) (q (w 0x162c2c4825d07fa 0x16f43ba807f12da 0x1e441c785b30b6a 0xf341ca8391076a) (w 0x13c20b2c40507ce 0x1e1c34483530db6 0x1e0212ec3030626 0xb3a0b2c16509a6))) (q (q (w 0x32b449c82c30d52 0x17cc263878f13e2 0x6442bf876d1262 0x19ec3bc8771070a) (w 0xd4c27842cf8ad2 0x1b6c1a98ba4876b 0x290c16d43cd8d12 0x152c21a43e78d12)) (q (w 0x9741e6878717e6 0x14d44f886010372 0x104420b84c70f1e 0xf363ec81650ef2) (w 0x101636d82930291 0x1e3a207c5030dc5 0x104e2638787033a 0xe3c1e68701005a))))) (q (q (q (q (w 0xb621e6c7d90726 0xdbc0f781a31212 0xb2a20dc395071e 0x4ca217c0bf1276) (w 0x18742fd86b10d22 0x6242c685ef0c4a 0x19bc20d81b3085e 0xe3c1e6825d0eea)) (q (w 0x9761c9854f072a 0x12c433782cf0ee9 0x3cc1c9838f09a6 0x1e7c0328022859f) (w 0xde4137829f03d2 0x1cd448b87530676 0x644451820311de 0x1dc41c2856902be))) (q (q (w 0x1a4c33d85bd0c0e 0x1de443e878e8047 0x8c3ba84d30186 0xc4c185878702e2) (w 0x13ac3598bf70606 0x16f45f7801b059e 0x9743c686930942 0x4dc17c81188047)) (q (w 0x13ac35b830306f2 0x6c07981710962 0x24c26887d90106 0x1e1c149820700f2) (w 0x17e41c9841703e2 0x6240f781a30bde 0x19bc17b836f0b0a 0x1e42049c395071e)))) (q (q (q (w 0xe441ca83cd015e 0x1e3c27582a0815f 0xe3c327868b0962 0x1af4500878e8233) (w 0x4642d386010b5e 0x1a4c1c88393072a 0x6dc0eb84948233 0x14d410c82850f1e)) (q (w 0x10443ba86010c36 0xe6c01c41378f22 0x18cc2f789e51886 0x4dc23786e10526) (w 0x1e442b486070406 0x2c3400d80f30232 0x2bc3c686790d26 0x1dd42e08771070a))) (q (q (w 0x153c20584850126 0x1e7c23583e50822 0x1e3435d81e2826f 0x1dd42a78791079a) (w 0x6dc24a41d78126 0x46423080bd0112 0x2fbc00d80f302de 0x1e3414e80790cf2)) (q (w 0x75c19080af026e 0xec42a780930eea 0x1de2049c4d30ef2 0x1f62057c5c709a6) (w 0x1344014822f081e 0x267c165864b054e 0x12840c88a67106e 0x87449d82888233))))))) (q (q (q (q (q (q (w 0x10bc0c4858d0bde 0xe4c08c87750cde 0xe541c787870626 0x78c33e8093015e) (w 0x17240118790826f 0xe541c7866f0366 0x1f620d9c3b10126 0x8e04984d10046)) (q (w 0x75e3c684610541 0x7be3c686c505c5 0x29ac2f889bf051d 0x1ab41db8c548407) (w 0x16bc17682030a76 0x134c3bc81ef023a 0x6c0b880230f22 0x24c4181831d0636))) (q (q (w 0xe1426887d90232 0x78c33e80af0ee2 0x6cc3ba8191026e 0xab449f401b8126) (w 0x1f6427584128047 0xb41c984d10572 0x30aa00dc38f0036 0x1e7c3c6878f02d6)) (q (w 0xf9403e816506c6 0x1f61c88787071e 0x1de2049c2f70699 0x1e043ec807d0c5a) (w 0x24c3ba802d0036 0xd8a03ec38f072a 0x1e0403e8711117a 0x104420b840b0036)))) (q (q (q (w 0xe3c1ca80930eea 0x1f64265871080fb 0x1e0403e84fb0127 0x104420b840b0036) (w 0x234265878e80fb 0x1f400d80af8ae2 0x3845cf801e8233 0x2ee40c980c70632)) (q (w 0x6ec4e88baf12ce 0x31e3ca84fb073a 0x1e3c08c87d906c6 0xe142b885c3011a) (w 0x1f400d87810ee2 0xc8a070c02d0f0e 0x16143c885ef09da 0x2c27d85b30b7a))) (q (q (w 0x30c388878f0fb2 0x1f407087750ce2 0xe4420584170822 0x6c3c08395071e) (w 0x4fc0b2878c80fb 0x1dc41c285c70ef2 0x1e3a070c01b0f02 0x38400581198186)) (q (w 0x3863ba801b0f02 0x3843ec80490231 0x38600d87810eea 0xd8a057c01b015e) (w 0x2bc3ec84fb0376 0x170c0c8808d0f1e 0x6c3c080e10ae2 0xb045d7408d80fa))))) (q (q (q (q (w 0xe7427d81bb1772 0x30c3ba85c1015f 0x75c1fe40c386c6 0x17043bc807f02ca) (w 0x16cc27d8391071e 0x234061878f0016 0x38600d878100fa 0xd7c3c8868d06a1)) (q (w 0x1dd44b687870526 0x1e3c00585b301c2 0x6c3c083950186 0x24c046839100fa) (w 0x6c20584170822 0x72c1908b1a8037 0x1924356857c80fb 0x1eba046c2c70596))) (q (q (w 0x24e0f481e50fba 0x8ba070c66f0b19 0x46616187630c96 0x157c2208125030d) (w 0x28ca09bc55b024b 0x5ae14e816582ee 0x6a0bbc3c503b5 0xbe017819393fe)) (q (w 0x9220c9c0750325 0x1fc10341b38606 0x78e1e181ec83af 0x1baa0f6c1c90035) (w 0x64445184a3094a 0xa44142822483df 0x87627d821c8407 0x6a12ec1cb040d)))) (q (q (q (w 0x1bc0fa82a197fa 0x72c4fe41f580ea 0xb1e52b87348573 0x6a167c03910fd) (w 0x7440e982250226 0xcec334874685db 0x1a340e582d905be 0xd3629e86790647)) (q (w 0xe2400080630e29 0x9c0cd40018e4e 0xc2c1528931058a 0x7fa0cdc71b0e5a) (w 0x72416c43518342 0x33e08980ce86bf 0x6e43328a1f0925 0xd4c3448bc91522))) (q (q (w 0xd8e3328a908227 0x80a1b7c1c91791 0xe1649082070566 0xe3e07a81a50599) (w 0x7520c9c1cb0325 0xad44ff82dd04ca 0xb7c1ec820684cb 0x714112439185b2)) (q (w 0x147448482b305b2 0xe5614884948727 0x101c395853d02ed 0xf144d780b70737) (w 0x22fc17288851082 0x14f41c443b18016 0xf1405b89af0ec2 0x210433e82e50b2a)))))) (q (q (q (q (q (w 0x2bc447743b7910a 0x7941f981e9037a 0x1d9c0c780631262 0xedc42088850e66) (w 0x16541e289af016e 0x20a401683b105ca 0x122445c43b18672 0x16ec42d84d310d2)) (q (w 0xddc45d43b18762 0xec41a68882876f 0x1bc03a82a0869b 0xb419c88288543) (w 0x15e4224853a879b 0x23241e688af0972 0xd3429e88ff0466 0x1f621a6c67d0762))) (q (q (w 0x89c15a873502f2 0x41408183eb05ba 0xcec2c181d3069a 0x27ec11988ff1052) (w 0x2214420853d1432 0xec4441868d0d26 0x72c32941038cfa 0x1c2c2e085c310b6)) (q (w 0x21a4338800b1102 0x2224156802305a2 0x1e408641798206 0x21a44dd87c485a3) (w 0xd3606880f901e2 0x220c190807904b9 0x93413a84930f4e 0x22041b4826f04a6)))) (q (q (q (w 0xd340bc8303076e 0xd043ea8341027a 0xc841034179827a 0x68c1c9425d8396) (w 0x220417b8369892a 0x1e412e88830926 0x94c12682750f4e 0x9d6189872f04de)) (q (w 0x1cba1d8c5c311e5 0x5e4189827504e2 0x5e608188891052 0xf3608181211111) (w 0x134c42d43d982f2 0x2c434867d142e 0x37428482c887fb 0xd8c367440b863a))) (q (q (w 0xff41b1c6010db6 0x6f42de868906a6 0x40c44483d91106 0x1a241b143d982f2) (w 0xff40dc8bc886c7 0x5e4081888906c6 0x12540d1897c86c7 0x1c2c42d807f0526)) (q (w 0x1a241b185b30b76 0xf6412581031112 0x22241a9888302f2 0xd421b1c1790206) (w 0x198c00d828d00ea 0x195c334866b056a 0xd8c15c836f0396 0x2224125817907b2))))) (q (q (q (q (w 0xc2c39f41798206 0xff43008c208573 0x2a445e486650372 0x40c444868906a6) (w 0xd461e688830b7a 0x22221b1c8e50869 0xf660dc81031792 0x12543e281890815)) (q (w 0x134c14988690292 0x40c44485b30db6 0x8f41a8807f005a 0xd4c175423d90b6) (w 0x191c44e851f0d12 0x19f41fe859f0c02 0x16ec1ec81031112 0xf34441823d078a))) (q (q (w 0x66c2268b60847b 0x22141fe89f1113a 0x220a0cdc1790206 0x19a4156819b00fa) (w 0x1f608188890d12 0x27c40cd83b71101 0x72c0e488830eba 0x21a4344807d05be)) (q (w 0x22241c982270016 0x72c27c407d8206 0x3020cdc3210c1a 0x307416182c5020a) (w 0xb7c189833b0546 0x2224344890305b2 0x8f4414800b0206 0x6e44ed807c85d7)))) (q (q (q (w 0x66c44183c505d6 0x1f633e81031112 0x6e40e589f31105 0x10455f42eb8cfa) (w 0x1e0c11387410e5a 0x11341b1860b1212 0x281431e8601091e 0x220a1a8c3c50fa6)) (q (w 0x1f417583510336 0x20a40bc88851082 0x22fc0818889047a 0x1fc1b4407d8016) (w 0x220c38585bb10b6 0x81a175c5b30396 0x1f42d982eb0542 0x1f608188890d12))) (q (q (w 0x2222103c4151101 0x246a150c1030726 0xa4415042eb8d12 0x53c44e407d80fa) (w 0x258c1d3414f940a 0x74c3f384ed0bf6 0x53c441841503a2 0x1a2411e88290966)) (q (w 0x134c42d81031112 0xa860a7888283a7 0x8f4414831303a5 0xe842f98c2483a7) (w 0x22fc1178931054e 0x6445338837025a 0x5e444288410b86 0x8f441483130cfa)))))))) (q (q (q (q (q (q (w 0x9dc484844686c7 0xa8c2158263044e 0xc4c5f280bf1262 0x1f9c15043a78d12) (w 0x17bc1d381890543 0xc4c0bc81031112 0x216c2e3823d1052 0xe9e03e888109a6)) (q (w 0x74c48485fb0541 0x216c1d381f10312 0x22241b1888109a6 0x20a4189807d0206) (w 0x22b20e9c869047a 0x220c5018b5f0796 0x1f9c3a1875310b6 0x17bc215877d09a6))) (q (q (w 0x1acc4bc81891102 0x2f942bc8a6716da 0x192c3218647091e 0x2214420886903a6) (w 0x20a4189867d00fa 0xafc20f41d3847a 0x258c2f242a18316 0x98c0e88227057f)) (q (w 0x220c35382a11262 0x2a6c0c582c68543 0x12dc28f82a103e2 0x13b44c383bf0a0a) (w 0x220c33b860d082a 0x16cc2e185bd1102 0xc4c0e9800b0912 0x40c44488851082)))) (q (q (q (w 0x20a433e807d02f2 0xec44141d3847a 0x7c62e185bd1102 0x1a2413342a180fa) (w 0x8f4163c1031112 0x2c434867301a2 0xb1a0e9c1d30542 0x21a4339823d069a)) (q (w 0x162a150c2a10016 0x15b42e481b91556 0x10ac13142c7882a 0xa244d082b90322) (w 0xa8418982cb111e 0x20a40bc807d03a6 0xe440534179847a 0x232419b89d283a7))) (q (q (w 0x15a44ec86bf116a 0x15f211ec6930cfe 0x220a0cac5f3032a 0xa8644488290242) (w 0x220443483b301c1 0xb416281130306 0x2a4415183530e0e 0x15241c0823f048a)) (q (w 0x112c2f682250a8e 0x2a4433282b30256 0x1a1c090888306a6 0x38634383b50606) (w 0x144112819f0929 0x18340ea4051838e 0x2a44332812b0d9e 0x60e343835305b2))))) (q (q (q (q (w 0x71e30a81c507cd 0x64a0e6c21f0399 0x6a12ec25d00de 0x4e00980170032) (w 0xbdc2fd82910c71 0x662e48854802f 0x33412fc95f04bd 0x2045f443378c1a)) (q (w 0x20623986130c6e 0x18d2028c0510401 0x6a1a6c47b0bfa 0x1be037807580ea) (w 0xd8e1c881a103d9 0x99a1c8c2b500dd 0x3d40f643a781ce 0x1a241d382671206))) (q (q (w 0x72403681fe81eb 0x7b60e485c480db 0x115a1d3c0791711 0x26a441243b38112) (w 0xf360bc88748797 0x6be06b84a7035d 0xf6618984fb026d 0x8443e343e7800a)) (q (w 0x205447e8069033e 0xe7431443fd8d0e 0xf6c42f43fd87fa 0xff426b43db800a) (w 0x494181831907b6 0xf9c27d80d30ab6 0x58c005891f000a 0xf6e33880f4824b)))) (q (q (q (w 0x1c341ed85b312d9 0xe5c30c4125824a 0xbdc1bb826d059a 0xc0c068804484db) (w 0xe5c01b8bb9095e 0x2ba4227404589f6 0x25941e78367049e 0xc4c41c886f10ae)) (q (w 0xf9e0b18393044e 0x84451a84e90fb5 0x3d40cf81b90caa 0x23f409e85c510d6) (w 0x3d634383db102a 0xa1402880750929 0xbdc078821105aa 0x1461bb86710562))) (q (q (w 0x20e427482f1026d 0x21b41f380f480eb 0xa6c3f940f5824a 0x1e241458bb11136) (w 0x16ec1e28223079e 0x4de41c886f02c6 0xf6c15687bd10d5 0x219c09b828b8d12)) (q (w 0x215c43686b901ea 0x1e41b440f5824a 0x157c235879b053a 0x2bc41582f709f6) (w 0xccc12441258b76 0x68c2c48037008a 0xde17b82910bf6 0xe4a09bc46313c5)))))) (q (q (q (q (q (w 0x20ac0928157006e 0x208c41685bb015e 0x27a201bc0f5104a 0x1ee406882150876) (w 0xddc338805104da 0xdc316882b05ee 0xde07a8823104a 0xf2402f8097009d)) (q (w 0xbdc0f9888115b6 0x82c24a87a718c2 0x6c162806f0342 0xd7c15182b50372) (w 0x210419d88f905b2 0xe4c1488227110a 0x17e03c81a6809f 0x3441ba803f107d))) (q (q (w 0xd9c0ab805f021a 0x9d41c98227009e 0x16ec33d88851082 0x17a43e283130056) (w 0x8443e2404f9052 0x23f4440819f0e96 0x13c34383db102a 0x220c2dd800b10ea)) (q (w 0xde01b886910b6 0x25a2027c2170695 0x132c01b405f8ad2 0x1b4434f8710812f) (w 0x5aa07ac6d902ce 0xee40d880790112 0x2e140ec80f50676 0x4960b986890db2)))) (q (q (q (w 0xe4c00b83bd0121 0x81423d85130022 0x17a438186d9024a 0x4601b8049012e) (w 0x237c3b9802104ad 0x1c74108897109be 0x1c0c616818901e2 0x22f448989bd0bde)) (q (w 0xe742b484690e96 0x21ec36c805510ee 0x216402485bb107a 0x4404b86ab0e52) (w 0x2aa008c0370092 0x6e412c8351020a 0xb14228859f004e 0x192c323849117ca))) (q (q (w 0x1ae41458313029e 0x19ec2dd883910de 0x21b404b8867078a 0x7da008c01110ae) (w 0x4600880370996 0x8600d806f18e1 0x155a013c4050f7d 0xde51c8463158e)) (q (w 0x1bc1c983630929 0x2bc3e3880705ee 0xb434385bb0bd2 0x24636d82930292) (w 0x57458b851f07c5 0x1f2404bc35306de 0x2ae36d82930292 0x2ac0488097004d))))) (q (q (q (w 0x1b6c07080110db6 0x9e008865d0022 0xe0419284e908e9 0x1a1c1a983b5038e) (w 0x215c00886db0526 0x4432e802710d2 0x6240378494804f 0x37418e82c9100e)) (q (w 0x1f40a484fb031a 0x2c2d986db0526 0x2462dd885a80fb 0x441ae807d00e5) (w 0x123c094407d804e 0x2a644a981db1816 0x5243e080b302ba 0xf14434883910de))) (w 0xa4c36d88570b76 0x4403e886d10ce 0x27804e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8052408797934819377209528872771625),(1,15089819494550180372486),(2,67),(4,1148544913942175945),(5,6980034645),(6,139649050722388),(8,9408875422067822428200),(9,14631420108),(10,74357129229047904219488308),(11,1153047412648288296),(12,9445804949459567386829),(13,9798992004),(15,257515709381282297887949234194),(16,720662261841051688),(17,14295728180),(18,2213847997219529244677),(19,77077507511629394467004456),(21,46733271146501),(22,1581108),(23,968365190423847046),(24,8560081975006121230376),(26,35738288988177),(27,2393581855892487406927855835750420),(28,8523710524),(29,15504023604),(32,468425493705203782),(33,1324114368627269641),(34,554661218047874865082946822229),(35,59379332644893),(36,15100207189),(37,2576128493783278118354723858382920),(38,15101075613),(39,38085074315869460088864812),(40,125904617898024),(41,12952600628),(42,125908443381812),(44,1639361395613409321),(47,6087893975317026086985),(51,32040297616812779986280454),(52,125906698272808),(53,87970863521927),(54,792723704102576168),(55,9799016488),(56,69825498619970),(57,140202094542912),(58,64080152691914524548669472),(59,55531042054173),(60,9731907624),(63,13490004008),(64,5192928277476399767500127567454249),(65,59380137893917),(66,328789163828887559),(67,12953575596),(70,3837377682024798912532),(71,138000387440692),(72,1008916274741043296),(73,2150192940042986813777729930002440),(74,1416263397510015100891964621844779838797611040),(76,50582702825532),(77,1026930676673093660),(78,5756032722676344234012),(79,13825794191),(81,262470492369517729969126883367),(82,56630687997993),(83,1044926384022028328),(86,8523210791),(87,3837377684225969954869),(88,262470492295739760873408970758),(89,1008922871139590228),(90,1144049559577722932),(91,572014332448677958),(93,1148548762098712766),(95,50581561843748),(96,3099219652964123844614),(97,64985149857110765674864693),(98,9371981927318366642261),(99,17614380564842122612747295941626069033),(100,69521647351997886754103337),(101,9371846795141497995361),(102,9408884439714115485872),(103,945858736622305427),(105,53332018831392),(106,38386789261939053112442908),(108,32039965697035886888763408),(109,1148544353179172897),(112,9445881506804002201696),(115,10000425012),(117,544751652071309446774061629493),(118,117107988783156),(120,10537312308),(122,631423777275484989841345183934),(124,14295408692),(125,454916894383153205),(126,959364588843016244),(127,117107988668468),(128,7822122130718134927413),(129,123153825923159),(131,9371900862523127693378),(135,314468810091766577252920623133),(136,69825498521617),(137,1153061705292243045),(138,120407060545683),(139,40545916528959929167898539037855129670),(140,160630559199366955586961374484661665079332),(142,69825498636335),(143,9408879935014238224577),(144,17114652865),(145,40805157536115261268631572),(147,314470321470447075263718572076),(149,1148555360443310255),(150,3984965149812209393705),(151,572022028224659503),(152,7896066745642435485760),(153,1153061709118554284),(155,53332488609865),(156,207995991008910979545320988678),(158,4362502177),(159,572015433302581314),(161,67075779764269),(163,8523096087),(165,8707732500884695056524),(167,3800421137436625084476),(168,9445881514501724569791),(169,67076719624269),(170,8275485593014081778220100504617026),(172,4095636603756207259692),(175,67077122334797),(178,8301827553025110147208),(179,140202833731774),(182,53332421345312),(187,88859885128365020432375848),(188,15033172055),(192,38387305941911552959955004),(193,9445881501854722998313),(194,436895898267099168),(195,240188176235980160128348815392),(198,1035937875927834652),(201,1040449720617582632),(202,468429893160837165),(203,55531041890309),(204,3726625152293264719880),(205,17114652712),(206,53332488675393),(207,95118829191208),(209,125905692565544),(210,90718635196456),(212,125905155432488),(213,16510337076),(214,125905692565556),(215,8295763047532366175352370523185173),(216,1013427578130792464),(217,8707655931444088373309),(218,1026915284114505769),(219,1026915284114505781),(221,3837377681477190885412),(224,1182081069604059418390190195560087866774667280),(225,122105418783588687511167017),(226,11745419304),(228,11208286248),(229,15503515688),(230,1148524019596886069),(233,1108013062823149608),(234,1035923583015108649),(235,1044945626281066536),(236,140754602934444),(238,17614238570640713485497660992020348960),(241,2150190464163683073838761944072196),(245,97317987590184),(246,118206560108584),(247,3800484189481346703401),(248,1008864047334326313),(249,14647097636781151133702),(250,135255567704104),(251,1013427578131185728),(252,35738154770449),(253,15638011944),(254,7121298999746992775313),(255,792724804889280552),(256,1044931881714614312),(257,12483698728),(258,1148541615004549206),(259,9408879932262237110368),(260,122060220711091),(261,10537279621),(263,1148515765876817952),(264,95668518756404),(265,17614096561584327188257083269163991089),(269,14161182772),(270,486442091774746677),(271,103915594154037),(272,414377899861377029),(273,35737685041184),(274,12483674284),(276,572014332582895624),(277,572015433302425665),(278,140750441652369),(279,35667148993257142550298631),(280,122060220711059),(281,69825297309743),(282,1842030526073380910),(283,2576158205553257499089438752972866),(284,12819341489),(285,4685945929314257789010),(286,21103644626026188297274718012517597228),(289,135800760025172),(291,3578965623613214162973),(296,628937015646912955181771686035),(302,127008022855720),(303,633902378396452642630600884401),(304,12483698833),(305,4021840609816753848364),(306,9076834030386760695849),(307,1108019661637845044),(308,1153051262549614759),(309,8560329707615746170945),(316,4353900032386247565359),(317,1098976171250950205),(321,106114751782952),(322,11879702568),(323,7084301905715446415400),(324,59377990410260),(326,106114751766568),(327,33551455035463848864268334),(328,11879686184),(329,12953460776),(332,106114751537192),(333,32946918338680239438708780),(334,11879456808),(336,1008875592609431616),(340,122105418783584289129087008),(341,67626139557933),(342,1466420),(343,12550823988),(344,134151425646644),(347,127008962699471),(348,3959857172),(349,572014334193311791),(351,1148548761762775212),(355,631423173033967626705810300936),(356,414364154623983636),(358,103365100077108),(359,1144031960344739900),(360,87970863521832),(361,1098976176620339252),(363,69826907979838),(364,1556646),(368,51682885672982),(369,1148524020469465248),(370,69825901289551),(371,125907840344228),(372,1315893708569132548068715563213403113769811972),(373,140200283308198),(374,8523170473009478852740),(376,954868684588482621),(377,69826908004414),(378,8523669551),(379,15638241320),(381,1044962122311327879),(382,128108608659496),(383,936835043887792261),(387,831925025839625061987854589985),(390,7121235933955757949020),(392,35738289086493),(394,117656200593472),(399,128108474212392),(400,15638257704),(401,8522967784083983884328),(402,106115557081245),(403,4685941398223551012872),(404,134705476960309),(405,6510305312),(407,262471398990104467996261335084),(408,53332153073741),(411,77380661425344924375326928),(412,8523538497),(417,571992890830880815),(422,9445804946159421489325),(423,262472608174210033102104985606),(426,1044941227563221032),(427,869291495843684413),(431,12751790120),(439,140200685658152),(440,69822545502228),(441,1416257951496762878046461834555333905551310892),(442,1008892638194090080),(443,125905154768936),(445,140203236147375),(446,69825498456117),(449,32946918298147842523758608),(450,1044953322191126568),(451,8523472967),(452,14647246270964299276292),(453,207989946379853442644585889798),(454,81922609545268),(455,103363018915880),(456,12013609000),(457,17114169384),(458,1044930232312725544),(461,172881056776406531206617814566569488433192),(463,1044961022799355956),(465,10779756656385511582251138867661867789127438893079),(466,1013427578131193941),(467,62870636653085369849487400),(468,869291496784101533),(469,11953940565911115702276),(470,1099004218328064201),(471,8781695140107338227888),(472,454892702644117542),(473,62568405198181712555810952),(474,1153061708849750204),(475,125904013918248),(477,85771571437601),(483,2576168108166656024956687278940204),(485,963886881375584320),(486,15034138720),(487,53331481927712),(488,3837359656632313847816),(489,12027736550504854511622),(491,468412297619251205),(492,3579051192556225732640),(494,9408852909568585605265),(495,15053115179580162408514),(496,2150175606767148711559750597574688),(500,572010484829167648),(501,15503728812),(506,8523620437),(507,1153061709118496958),(508,9371648620261259255829),(509,103915527053364),(512,8052379083746471807875246555832326),(513,3837359656632179826705),(514,140200685838376),(515,15053020595190753755202),(516,69826102698069),(518,3837386678229943779335),(522,140203236565158),(524,110016271425549869557055508),(529,76774168945773310303076384),(530,8187912261),(532,127006546477231),(534,76775349870719781284741294),(536,382843905840209973),(537,468430991934496847),(545,3726571094802407170056),(546,633902378211985196395276140720),(551,2150175601326982523293919311396896),(554,67405252188283597323616392),(555,7637744768020833730696),(564,486445391383535689),(566,7121163868115382812764),(572,1153047412447191216),(586,1044931881580167208),(588,67074571878445),(590,1153027619291398301),(602,262472607989688540922607271977),(604,51682885550102),(605,1035945022283628572),(609,17181450397),(620,77077544427583856064520274),(625,140203303690433),(628,116558702321757),(630,140203236565190),(632,1153056757490630844),(643,468400752277233669),(648,1099005318041018564),(653,1144031959606591520),(654,17114218668),(665,32039928803546089866297350),(666,495452590638293065),(669,4095636594410358423596),(684,140203236565185),(690,1099008066954502308),(691,1040437073750261812),(693,9408969986661927780404),(695,15436906723),(697,86321596080264),(698,1148545463832322223),(699,50033618231368),(700,29140413947945),(704,15369019444),(708,1062977070777794724),(711,8523726942),(713,53332153114692),(721,14295531572),(725,1071984270166769830),(727,69826371133527),(728,6107603004),(732,9445881521099197178046),(741,6174498869),(749,9408879935014238273736),(750,436895897461628957),(753,3689691127350883926025),(754,1148555359906676908),(755,3800484189480675614761),(756,5704687645),(757,67076987822125),(771,572024229798355023),(772,1648378493358686254),(773,1648386740299874350),(775,1148544913673625776),(779,9408884439714182652111),(784,671086927717965897),(785,3837386689776091471910),(788,3837377684225969913908),(790,454916894383218740),(791,7248502869),(798,463922444504735766),(799,69825297104947),(812,4021840607618468773892),(819,1148544913472413897),(824,16443547700),(825,16443416628),(827,70126146529278156947759125),(844,262473514794756239832910438404),(846,963875883843239997),(849,1153061705090981983),(853,15436791927),(861,572013784035156041),(864,1144038014773264510),(865,69826371108926),(866,140203236270257),(867,141304090280127),(873,1153061708313116862),(881,3099179116718851145732),(883,140750441676957),(884,35737148137504),(885,414377898519330836),(886,1751958533056086060),(888,1842008532686258180),(895,15906668685),(897,1013427578130890780),(899,1859774),(900,1144040764491153513),(902,126459139653737),(904,8302016735550037934284),(905,571992889958408224),(907,572014334059495469),(911,17047404663),(912,12751806599),(913,2150158270771006118244577152737324),(915,3252519),(916,1035951623716372582),(917,3350823),(918,1769972931565568044),(920,1783483730447679532),(922,1819512527466643500),(923,1842030525603495980),(927,32989308690452),(929,14942340130748496445506),(930,122407650382625127550009410),(934,436884902143926289),(936,4949492321115697447272464794386473),(937,3318085),(940,8264843976389180268597),(943,140203236532443),(944,14610298737421724516418),(946,1144000075715485749),(948,14161526950),(949,3318097),(957,106113677393948),(959,1010191112280821755587106193452),(964,436896997912944672),(966,1143994578694602878),(970,6778691661),(972,1843272),(974,2576128490760520793405639545397268),(985,15906349183),(998,4058752127208505663561),(1003,572010484829118496),(1004,1008886589873487968),(1007,1148555359436914878),(1009,5704917069),(1010,126459138875433),(1011,1062976521022120100),(1014,53332622925856),(1027,17114341523),(1028,954848889419759649),(1029,1144000075715584033),(1030,17114341428),(1031,1098976177224319028),(1032,73751559406502079957729332),(1034,17114169396),(1036,124805576818740),(1040,864776896872185889),(1048,628933389016735290321900470288),(1051,3837377668281373466665),(1053,125357748199465),(1055,2150098844208105591415719610859524),(1058,7674566190327676338225),(1060,127006345150630),(1062,35667149065323534828773383),(1063,7674624745370176069774),(1064,1153027620231053457),(1073,118207835955252),(1080,139645896450142),(1095,292763115857453076),(1098,314473646569884865102522949700),(1101,2555838656236901012812690897838146),(1102,463922444504809545),(1103,463924093772251215),(1105,463926291520200745),(1106,69825297276990),(1107,1071984270166614182),(1108,1751958533525987372),(1110,802216581217963559589350285382),(1112,1182081069604079713180101155827970467391127618),(1113,8523579452),(1115,117109935079476),(1119,6443139144),(1120,6443155528),(1121,123709420126280),(1122,1026930679089012800),(1123,105558754000960),(1126,35738288914461),(1128,1035937878343753792),(1129,69826908110910),(1130,97867675975782),(1131,1144040762612105321),(1132,8523726910),(1134,8117526774614707970100),(1139,4538394495273078022217),(1142,1004359347591594057),(1143,262470492037476332793191841836),(1144,609138438975003871660595593416),(1145,3837377660034230853670),(1147,16510238783),(1150,16510214196),(1151,69826907979835),(1153,17114120244),(1155,15503581236),(1156,17114325164),(1158,954851638131720256),(1166,1013427578131193942),(1167,876630),(1169,67076719288349),(1171,7822068051783042080809),(1172,1026879545892315177),(1173,495452590436827177),(1174,9408852909568585629841),(1176,3959857188),(1177,69823350833184),(1178,53332153114644),(1179,67076719550524),(1180,2150190453584585897409895756611588),(1182,436884902009708561),(1184,572010484829143110),(1187,117660696969302),(1189,130300315705397),(1190,1639370194458026028),(1191,8523710556),(1192,554003234286264358),(1193,64080447601127274584899666),(1194,7822068051783578886153),(1195,16443228326),(1197,9445602264932789231649),(1198,50581091942429),(1201,140204578291884),(1202,35737685065760),(1205,16845873244),(1206,8560320627847918526517),(1207,4685941398223551012902),(1212,13429779179795036676140),(1214,135252883652780),(1216,53332622417937),(1217,123314344747336098625716290),(1218,6174695484),(1220,382843355278901268),(1221,117662039146582),(1222,71333560125763489279221905),(1226,17114316852),(1229,3726571094801937383432),(1231,454914143926263849),(1232,50581561843732),(1234,9224480056518695886995),(1235,17614137148688570892724093505833017390),(1238,954851642225360912),(1239,572013783632502857),(1240,864776894657568821),(1241,554007631661555782),(1244,51133398310982),(1250,139650863194285),(1251,66497856833787026402869393),(1253,3837377677628094578708),(1254,572010484694786101),(1256,55531444805705),(1258,50583239294995),(1260,314470321470415540720478142508),(1267,59380138156052),(1269,140750441906336),(1270,127006345150639),(1272,463926292795432998),(1276,8523595838),(1279,14429765779),(1281,126457259827241),(1282,463918595878494230),(1287,531484135765237830),(1291,35667370430758768689618982),(1293,1144019871287713966),(1301,53332488560657),(1306,56631627399206),(1311,139652271947848),(1316,9445881518899099844780),(1317,6510329885),(1318,69823350931488),(1320,1148544913472233662),(1324,9371972920119111884869),(1326,1144039663100477545),(1327,1026937276695650388),(1330,101553347930352102320373776),(1331,454896551270432809),(1333,486445941139406884),(1336,382843355748802580),(1346,53332421550112),(1352,17114341554),(1353,69826908004411),(1354,53332018855968),(1355,876604),(1356,53331616145440),(1357,7248289851),(1362,572024230804594735),(1366,32038895664264827462058000),(1369,262470492148165809933201719312),(1374,6174416941),(1375,6174548027),(1378,67075914219597),(1384,468429892825489444),(1388,1148544913740849353),(1393,69823350923296),(1396,4362559520),(1402,8523620414),(1406,9408708776786176376992),(1408,9445804952206936744081),(1409,1144020420103487504),(1412,1157531217576312860),(1414,53331213131793),(1418,1153049061915754605),(1419,53332622876704),(1423,14905446628855839596585),(1429,752158315127275528),(1434,116004651442244),(1437,122408425186410819356295234),(1448,66498484090639526938181777),(1459,2150098845719447346883892655210500),(1461,5172623582532897584992720542728230),(1462,67077457584181),(1469,8523620381),(1474,9445746397714998100125),(1477,53332488675408),(1484,53332153073729),(1489,69825297309758),(1491,139652338819167),(1492,3837377684775725768740),(1494,954875284611965065),(1496,53332421566496),(1499,6510256195),(1500,53332018757692),(1507,1153061709118496990),(1508,17114341542),(1516,53330676531248),(1522,35737685082148),(1524,1049465172316979241),(1527,69825498357789),(1528,53330676531260),(1530,8781713156154913759408),(1531,67076383744045),(1532,53332622778385),(1535,8265105231901107585169),(1540,12885778485),(1541,53332622811168),(1545,118210252128422),(1550,4362584093),(1553,53332622712861),(1569,7248240693),(1574,17047535735),(1576,8707908163811694452869),(1578,572004986935435337),(1584,1783483730917580844),(1585,46733271146525),(1594,53332018872340),(1596,69825498636350),(1613,105007723020320),(1622,2150190453584401461496005454520324),(1623,14905541226988472623148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe04146828312f9 0x1b740bf868906a6 0x440168011004e 0xa22013c4cd0023) (w 0xf6203ec2b904c6 0x9c1e6800502c6 0x2ae26a8010812f 0x1f8c5c54097812e)) (q (w 0x24d444f80290d32 0x20bc1f285770b26 0x20a42da84fb0912 0x20b40fb83cb104e) (w 0x25e0138011012e 0x20943e0816900e9 0xd9c219872280eb 0x88c4b287ed15d2))) (q (q (w 0x2cc0b18b991816 0xc4c434883910de 0x209406ec86710da 0x2ae0558097004e) (w 0x93c232873904fd 0x2ba41b382131152 0x302c3f6822312ca 0x21bc05981631732)) (q (w 0xf9418988691072 0xbaa092c82510ce 0x11e4173820303d6 0x7640b385410e22) (w 0x11fc36c80171212 0x2ac2da886b024a 0x44013809710da 0x9e0cf8394802f)))) (q (q (q (w 0x11e381869d008d 0x5c03f80270725 0x7f200bc01103f6 0x8fc1c940278532) (w 0xa4c0fd807f092a 0x1b6c0088689076a 0x2bc4154011802e 0x64c0e940179046)) (q (w 0xbf42b682fb0396 0x2ae0cd8010812f 0xcdc30b847b0025 0x1b642a18bc70cc2) (w 0xa441a641258ebe 0x19843668133040a 0x183434281cb0b52 0xd9a094c6d90642))) (q (q (w 0xaa2099c36b0386 0x52619e8341163e 0x27520b5c1bf0109 0x5bc5a8417f81ae) (w 0x6860f9883e8327 0x24da0d3c4cd1045 0x83a0e1c30b0d2e 0x520e3c2ad027a)) (q (w 0x5740ea87b901e2 0xb434388fd1206 0x76e283822082bb 0x25920f5c3cf089d) (w 0xd4c42841fd82c6 0x61454c87428407 0xf5c4c4420f950a 0x216a109c18f01be))))) (q (q (q (q (w 0x5ae0b58215899a 0x85e1a081a118c1 0x78415181b91825 0x81a110c18b0af2) (w 0x18404284430372 0x5ac44184cd10b6 0x140b18221042e 0x2ac19d802b06da)) (q (w 0x5ae259891f0626 0x81e42d80091101 0x16f42e385c31106 0xf3405581fd02d6) (w 0xeb4009416b83fa 0x5ae0b581c683fb 0x1b141fb896b06fd 0x1f2436d84c28443))) (q (q (w 0x4dc14d4249905a 0x2fc213818b0cb2 0xac5dc85b10d6e 0x214058425789f6) (w 0x12bc32c848b026e 0x63c16089e718ea 0xc2c027825503c2 0x5fc00282570636)) (q (w 0xc6c027426d89f6 0x23cc4cf893104aa 0x13e27d826d0322 0x138c41580091045) (w 0x171c2e1824904db 0x17a402785b30b7a 0x12cc48f80ab0d72 0x9d634381aa809f)))) (q (q (q (w 0x10a027c33b009e 0x64447981e904aa 0x13e0b5804e8087 0x14ac1708145162d) (w 0x13e0b5804f00e6 0x16f400580e110e9 0x20a409086db1106 0x13e055816b009e)) (q (w 0x1ada090c42704c5 0x5ae27d8bb9129a 0x95627d841913cd 0x13ec4f38659095d) (w 0x1ac4282826284ff 0x241e642838d66 0x382144c85b1102 0x132c027428b8db6))) (q (q (w 0x1ca430082e88553 0x6841fb86cf000e 0x1a4431d86410426 0xcec1b68283027a) (w 0x1a24024883d0db2 0xd0419e80ab009e 0xc4c0d5400798c2 0x1a2419d800705ab)) (q (w 0xb5619d82d4800f 0x23cc02181bf042d 0xb541b6813d032e 0x20f448f8c610e4e) (w 0xaa400386890156 0x1e0278049123e 0xfdc30785cf04bd 0x65e23f86d90c1a)))))) (q (q (q (q (q (w 0x12410bc4cb00e5 0x7f2003c04f000e 0x280c32886610d3e 0x150c09286d10fca) (w 0x59c36c80ab0d0e 0x65c42c41678b66 0x16f42e381670e52 0x150c52441678156)) (q (w 0x3aa0cbc6d90d0e 0x223c289808b01a2 0x56c09e81b10e06 0xc5c1b681f902ae) (w 0x8141d280730156 0x89c0cb86d903b2 0x13c0248167000e 0xc4c09e40078676))) (q (q (w 0x1c027c36b06ca 0x10942f1859e81d7 0x12ac25786430c8e 0x7840f38b6b0582) (w 0x84c0e189390762 0x65e33d84fb02fe 0x247c34380ab04ea 0x1d420fec81f0016)) (q (w 0x1abc2e484150bde 0x9d427d80ab002e 0x2ec328869115b2 0x7f4416860d0fbe) (w 0x9220fec0eb1052 0x2ac2f48005032e 0x9d4528800b123e 0x1a1c0fe86db01c2)))) (q (q (q (w 0xfb413f419781d6 0x79c12b82c1095e 0x70c49c83b103c2 0x7f627d817f0426) (w 0x105437881b90109 0x76c09b80170efe 0x20b40d383e5015e 0x9d40bf855703fa)) (q (w 0x2ac414881f09f6 0x147c075800b123e 0x151c2a48013083a 0x7f412441db832e) (w 0x7f605580050bd2 0x13ec2ab800b123e 0x156c0ab82210a3e 0x9d427d86db0a3e))) (q (q (w 0x65c0ed86db01c2 0xa2c41440e181d6 0x6242fd81b2832f 0x22414b882b04ae) (w 0x24e43cd83b103c2 0x157c10981c302c2 0x5fc5db882d03fa 0x2ac2f487b909f6)) (q (w 0x21416085328367 0x105412b81b903c2 0x208c00b80af026e 0x247c48481b30cce) (w 0x2ac5db84fb0016 0x21603080b0802f 0xd3a00bc353002d 0xfc00a855f01a2))))) (q (q (q (q (w 0x247c343815d03aa 0x20aa00ac9030016 0x208c00a803b0c5a 0x13ec0558359099a) (w 0x5e00b802d002b 0x5842fe8b010f35 0x4c36586c91212 0x11841a985470a92)) (q (w 0x57628f85570ab6 0x13c0cb84fb002e 0x21d200bc0e1000e 0x1c00b807317b2) (w 0xc6c05f40078016 0x5e055818b09f6 0x386005819700e5 0x1cc070801704e9))) (q (q (w 0x62e00380eb0016 0x561a9815d0029 0x38400b84fb0316 0x2c0758073000e) (w 0x2c0758216800f 0x17a41244007800e 0x9b400bc82d00a6 0x170c2e385bd0b66)) (q (w 0x16f400b40538156 0x20aa00bc0ab0b8e 0x16cc271882909b2 0x122433e80ab0b86) (w 0x14e00b805300e6 0x14a070c4e30acd 0x20aa075c00701d6 0x1324501415d805a)))) (q (q (q (w 0x1c05585bd0e52 0x11fc0a8418b81d6 0x62c306812510b2 0x1b6405585c70b66) (w 0x3ac003804902ce 0x3ae1078132800f 0x8745dc8abf0241 0xfc2090c31309f6)) (q (w 0x10ac14d81df0786 0x2a6c55f84311262 0xc4c2d8800504ee 0x684320884c824b) (w 0x9c409287310506 0xc4c015800504ee 0x1f6282807c824b 0x220c33d81250429))) (q (q (w 0x9dc13885710242 0x140b180ea8243 0x2c48f812081d7 0x1dfa090c0ab000e) (w 0x34c2af8a6508c6 0x1dac3bb816b06c2 0x2afc39a86ed0e6e 0x2632069cbb709f6)) (q (w 0x17ec0d687c50606 0xcec48488cd06ce 0x34c3d380db04ea 0x9f413882770242) (w 0x247c003826f0156 0x792090c5710016 0x7cc124893900ba 0x9540b580df0582))))))) (q (q (q (q (q (q (w 0x1cc43768aad0eee 0x2af40bf80050bd2 0x13ec05585cb000e 0x1acc4a8824880bb) (w 0x178c0f2413389f6 0x31d456284a90582 0x16744a882790c8e 0x93427d817f0cf6)) (q (w 0x5d457e415184a6 0x5443d587c9105a 0x94c13981330606 0x1c137805d049a) (w 0x2ac2f4800b123e 0x20b40a882568267 0x14099835300ba 0x2c48f80070156))) (q (q (w 0x4842b8827500bb 0x15c427d805d002a 0x48609081970242 0x2c7c3b5816314c9) (w 0x2afc07d8795018e 0x247c27d8bb701a6 0x9dc138827d0016 0x54625382ca8267)) (q (w 0xc4c0648191133e 0x1ac0ea40c99102 0x1f14078816f1206 0x9d419d8359119a) (w 0x4cc3d380c901b6 0x48400380ab04fa 0x15a40f7864c8193 0x1aa415e82490cf6)))) (q (q (q (w 0x64453580bf0dd6 0x13ec05585e900ba 0x5600a827480bb 0x3240cb84fb00ba) (w 0x1dac0638a6480bb 0x3ec3ca8b1f01b6 0x9dc27d80d3157e 0x21d441e827d04e2)) (q (w 0x2c48f805d00e6 0x34a02ec0070156 0x2fe13e827104ee 0x170c00b88831126) (w 0x1c055805d0b7a 0x1a7c2888012802f 0x11841d7405d8ca2 0x147c2a385570026))) (q (q (w 0x4c2fd8bf4818f 0x1f7c34f896300ba 0x172415b80c70aea 0x9bc00b860d09f6) (w 0x1494042405d800e 0x11842ab83f307de 0x9b42fd8633026e 0x9bc0bf805d1212)) (q (w 0x1cc48f84fb0c1a 0x2c05580070266 0x13b41df85c90ae2 0x15c42e480e1002e) (w 0x2ac0038133002e 0x156c4ad825680bb 0x1b6c1a98a510a3e 0x2165db84fb1056))))) (q (q (q (q (w 0x173c3df817105c5 0x17bc0d386db0c62 0x267c0c8830314d6 0x9bc2f48085015e) (w 0x1cc27d80170c1a 0x2c05580070266 0x4cc039801500ba 0x13ec00580070156)) (q (w 0x1844988b66802b 0x35c33b83f103be 0x17403e89a080bb 0x81c1df83130056) (w 0x15c42e484ed0076 0x9dc13888851082 0xae2c886b90542 0x6444cf8151106d))) (q (q (w 0xfec4e3405d8626 0x23f440a80f102de 0x13ac28487c500fb 0x17413e87a70d0a) (w 0x2ac003802b1102 0x5c2c886b90542 0x176005801510ea 0x27444d381df0331)) (q (w 0x1e54138839d0376 0xac440805d042a 0xa844428841000e 0x21d400b85910d72) (w 0x56055800b002a 0x542d9826b002d 0xac44680be8057 0x2ac00380150b86)))) (q (q (q (w 0x170c144801500a6 0x2ac00b80150b8e 0x11a45f48b14802b 0x5200bc57107ca) (w 0x49402a402b8996 0x21ec137801710ee 0x1b6402488c30d56 0x2ac13e81b10906)) (q (w 0x540158729000e 0x23bc02d8198802f 0x2a6c0b28795073a 0x1bfc43b80470c5e) (w 0x18d442c85c90bde 0x5c306860f019a 0x9c41ae86d904de 0x12441e887b04ee))) (q (q (w 0x9f401581b10906 0x5e00a80070156 0x16cc2de80cd0e51 0xac0d88483002e) (w 0x1c13780ab04fa 0x540248217002a 0x88c12781ea800f 0x58c5f8833d06da)) (q (w 0x21bc0d58313002b 0x5e00386871072 0x58c015cae903d5 0x2424027822704e2) (w 0x20e443780170676 0x5e055800710d2 0x1c00b84cd10ad 0x11e00380dd002f)))))) (q (q (q (q (q (w 0x2ffa027c33b132a 0x1e8c02380f102de 0xd7403a804f0e9a 0x1c055801710d2) (w 0x13fc19e844e802f 0x1a4456c86b310ae 0xcec13887df0176 0x21bc111836706da)) (q (w 0x5c189860d1072 0x58c00380ab10d2 0x215a023c00710d2 0x133411382710056) (w 0x11c09e8815038e 0x21a441c886f10ce 0x462015c0070156 0x302c13180478322))) (q (q (w 0x2cc5b6833d096a 0x9c419d87df0d22 0x21bc111896506ce 0xc4c015867d1072) (w 0x1c0558869002e 0x13e003886902c6 0x9043a689ad0275 0x23c3ef85e50676)) (q (w 0x3c41bd821107f6 0x21a4306819d09d6 0x13c15680070156 0x21a400b80750056) (w 0x4b2015c35d000e 0x173c43586330bde 0x9bc0f588570012 0xd9c1b6847d0682)))) (q (q (q (w 0x58c57480130446 0x20e443785490a8e 0x24f43d180170c1a 0x1c05588690626) (w 0x10fc4d989788013 0x22a447780470eee 0x302c2ae8ae9096a 0xdb4138831302da)) (q (w 0x20e4437822306ce 0x1c05583130a3e 0x2443381630cfa 0x26003802b10d2) (w 0x1c0e3807d124d 0x156c27586850156 0xac28f8009027a 0x5c434835d00ea))) (q (q (w 0x5e2658009800e 0x22fc2758985029d 0x242a7817d125a 0x1c05581f90f46) (w 0x2e404f82d88057 0x13e0be84830116 0x18f41c4814d0049 0x11e443540258cf6)) (q (w 0x1f040128857008e 0x9bc19d8c61009e 0x21bc111896506ce 0xc4c0fc87a30cf6) (w 0xe2c1624025883a 0x192c248810517ca 0x135445f89530c7a 0x1504388802502b6))))) (q (q (q (q (w 0x153c015851f0a8a 0xc4c05580090db2 0x21b400b800710ce 0x2e1407a4025800e) (w 0xd4178833b02e6 0x1b641ae800703f2 0x1c42027c0ab0012 0xbc42858081170a)) (q (w 0x5f4015892d09aa 0x2436c835d0156 0xa5c003886710da 0x5c003804f0f46) (w 0x2434486d903b2 0xae19d81aa802f 0x23f41fd404f806a 0x14e28980f10326))) (q (q (w 0x14c3e0802b1839 0x1c44015c04f0f46 0x5c2a285430a82 0x2ac0048007004a) (w 0x252c31a40178d12 0x7645e382970d22 0xc4437140258c1a 0x192c1538c61045e)) (q (w 0x2342f980010742 0x11c41b8a67133e 0x19f44358191025a 0x4c433841d0032) (w 0x9428f85450a86 0xc4c0fc87a30906 0x164405586d910de 0x2400b875f0c1a)))) (q (q (q (w 0x11141ee4025800e 0x1e8c178826f0906 0xcec01a836706d6 0x2ac36c835d0da6) (w 0x2400b860d0d12 0xd60038025027a 0xd42a2802b0025 0x1a2400b875f004a)) (q (w 0x260558009000e 0x58c04f884512c9 0xf5420a807b02de 0x12041ae807509da) (w 0xec189893d0f46 0x16f443685c310d6 0x2ac00485c710ae 0x640094017800e))) (q (q (w 0x6630686d90ebe 0xf5400c801710d1 0x21b442b886b09da 0x242de85c70b86) (w 0x1f02004c0070156 0x824192851f1496 0xb6454881cf00ae 0x2ac36d8183076a)) (q (w 0x2441283530d12 0x5e0038869000e 0x62412285d30b0d 0xb0c095822510ae) (w 0x199432b82b30c46 0x1c1c43581b90546 0x1b6c0898bc91522 0xb41a980ab0b7a)))))))) (q (q (q (q (q (q (q (w 0x1a2400488250606 0x1b6c1da80b3000e 0x1a244368009104a 0x5e003801710ce) (w 0xb410189551335 0x199442b88490372 0x138c2dc886b0b9e 0x183436283530ab2)) (q (w 0x2441286db002e 0x25f200bc0ab000e 0xed410f8381052a 0x153c36d890d009a) (w 0x203441283530d12 0x1c0048017104a 0x263a988ac800f 0x125200bc319048d))) (q (q (w 0x5a400b40198352 0x9615a801a802f 0xae106829b1885 0xdb41b583410469) (w 0x2a642038743163e 0xd61e7832b15d2 0x6a026c4c7000d 0xa7c101404f81ee)) (q (w 0x15e18989b080a7 0x78a02ec1631041 0x3bc3c640758792 0xefc118407b81ca) (w 0x1f602d806f07e6 0x206026853110c9 0x1ba042c42310ad 0xc840e5838513fe)))) (q (q (q (w 0xfc03d810c8117 0x226429287610802 0x1ec403c816f007f 0x2a5423584630aa2) (w 0x362046c185009a 0x15742ad846b08c6 0x2264439808d011f 0x14c4046c005009a)) (q (w 0x2ae17b81b6813f 0x30c143806d070a 0x5bc03c810d01ca 0x21c4047406d853a) (w 0x14026809f011f 0x8aa04fc08d0cf2 0x4d408640b390de 0x209416b833b004e))) (q (q (w 0x5bc14e80bd0166 0x118423587a300f2 0x19e404f85310aba 0x21ca013c005011a) (w 0x20e4437804d0456 0x215c0408b16811b 0x1343b24027804e 0x23c0138531013f)) (q (w 0x134002809f0cf2 0x2fbc439408f804e 0x9c04787c1009a 0x9e0268027010a) (w 0x1f40868621007d 0x1ea01fc51f009a 0xfa03ec0d10246 0x154c0ab8137000a))))) (q (q (q (q (w 0x226403e403f8aaa 0x118c3d882d100fb 0xfc27d855708d6 0x8201fc157009a) (w 0x1a3c1af82dd056a 0x2160b180268043 0x1e6c4e2820b00d9 0x55c02681610042)) (q (w 0x23e149830c80db 0xfc0ab853100da 0xfe042802709f6 0x208c27d8081011d) (w 0x13401f886502c6 0xb5a01fc02702ae 0xe9a036c33b0aa6 0x5842ab87a308c2))) (q (q (w 0x2094043828d0a62 0x55c010806d02c6 0x2060d1849480db 0x21cc33c806d004d) (w 0x202a01fc04d007e 0xfc298806d809a 0xad447b408f804e 0xcc2558101114a)) (q (w 0x1e408680bd01a2 0xeec02e82990d1e 0x13a42ab846102ae 0x9c01f806d011e) (w 0x9e013803f1012 0x2974019c68b012d 0x234201fc04d11ae 0x17634788c5012e)))) (q (q (q (w 0x5c4010833b05e5 0x1b633c802700ba 0x1b2017c02f0401 0x1b6013803f010a) (w 0x177404d80330319 0x9745bd818c8067 0xcc01f805d0526 0xde2019c02700da)) (q (w 0x20e4059403f82e2 0xa4c017835480bb 0x72c17d808d104a 0x297c2dd886d0ada) (w 0x9c2d9803310ae 0xbe002822a804f 0x83c0a44033923e 0x12cc48f80eb02c6))) (q (q (w 0x1a3c132878c80db 0x34401b807c810b 0x1ec4105808500d6 0x5c462688971456) (w 0x2caa01bc4fb009a 0x1e3408689ff00b6 0x162417d818900f6 0x15b42e485fb18a2)) (q (w 0x114448803707d6 0x20cc2a78171015e 0x134013800500da 0x1160588b34806f) (w 0x24aa036c1910375 0x181c30183c30c82 0xf2402284c480f7 0x14c401b4045877e)))))) (q (q (q (q (q (w 0x1427d806d046e 0x19e4259891f004e 0x140834037806e 0x1d9201bc037009a) (w 0xde026803707ea 0x1b62bc8a6704c5 0x13401b805d10e5 0xa0402188ac80bb)) (q (w 0x118c1c3807b17f2 0x1d4c59d87250e76 0xdc439a872d11de 0x2bd443783490572) (w 0x92021c4ef09fe 0x5c416e820b00d6 0x1a3c2988bf90f46 0x1d4c1d58894804b))) (q (q (w 0x299c3be818f0536 0x310c18580591262 0x13fc349820d054a 0xcec012407b89de) (w 0xdc439882510ae 0x10c57a80d1009a 0x215c013800500ba 0x9601b804d10e6)) (q (w 0x21ca018c1a90061 0x117c22a404389f6 0x1454286801280bb 0xc2c18d87308027) (w 0x122c1cc829a80fb 0x21625584af0d5e 0x202046c5fb0295 0x23dc31f4081863e)))) (q (q (q (w 0xaec0f3408f8546 0x10b45d64097837a 0x17ec0d184950b12 0xde204dc2190522) (w 0x229c214409f853e 0x2be192861103a2 0xde2059c5bf0c45 0x2e614f8089010e)) (q (w 0x72c16f839103a5 0x13a05dc68d0642 0xbdc018404f81d2 0x2f62a888b08063) (w 0x2fe29085271135 0xbba061c3070aad 0xa9447f83470282 0x31e34986790616))) (q (q (w 0x21e2064c1c505b5 0x219a066c883004e 0x21fa069c869004e 0x1c4398889006e) (w 0xc6c2f9803881b7 0x2a9405681e681bb 0x2212070c6930cf2 0x209a072c5e10b5e)) (q (w 0x2222074c833009a 0x1cfa075c875009a 0x15a40ca40f5860a 0x13fc04c83ee81ef) (w 0x50c4a0409988ce 0x38437640fb8d26 0x1b8c07180610e0a 0xb2c41b82a70052))))) (q (q (q (q (w 0x171c0c889310586 0x2a9405683b08053 0x602056c6930cf2 0x1ec2e540e3868a) (w 0x12e203dc5c70cf2 0xf8429d8387028e 0x47429485af00f6 0x4062e3800b000a)) (q (w 0x2c08e807b0e69 0x25c47741058b8e 0x2dc0e0802b00ca 0x24c411e40978b8e) (w 0x1d0c08280970322 0x2c4d782e5016e 0x55204bc3c50b8e 0x19f413188ad141e))) (q (q (w 0x1cdc3aa83c50016 0x4142338330820b 0x188a08cc5c7000a 0x140c05e80c1037e) (w 0xae42e5893109fe 0xf142e3800b000a 0x285c35180b2817b 0x1df421980088183)) (q (w 0x1044dc80590536 0x171c00585cb1886 0x23b43694009878a 0x285c2cf86010c8e) (w 0x1940e04059878a 0x25c07b832701f6 0x2c4d782e5016e 0x239a04bc3c50b8e)))) (q (q (q (w 0x1043c586b30c16 0x24082873707fe 0x2604b83c50b8e 0x27c453383a11959) (w 0x2192004c0091146 0x1f0a07bc859009a 0x21ca082c7cf009a 0x13fc4c14121800e)) (q (w 0x149c219855c8247 0x4ae1558bf6824b 0x209a099c79910b5 0x10ac0234135923a) (w 0x19f42e1812d133e 0x2b44023412d8626 0x170c0c8867d133e 0x4de244823a808f))) (q (q (w 0x38c43f41418016 0x21e443d80050252 0x134409a40e38626 0x132c071c3cd01c6) (w 0x4a404588828253 0x3bc0db408b81c6 0x1bc142810d03fe 0x271415982b506b6)) (q (w 0x1ca2071c2d905be 0x12cc05d817909a2 0x14ac0ee40ef8116 0xa6424a412982c6) (w 0x14ac04e414380f2 0x1e6a04ec17102f6 0x51e02d807907a2 0x1e6a0a4c35d0629))))))) (q (q (q (q (q (q (w 0x3cc2958bf90ae6 0x281432083a28297 0x2644c286b3113a 0x52c3dc80570a06) (w 0xf144178005028e 0xf320a3c0bb105a 0x208c0a3814b89a2 0x51e05d86ab11a2)) (q (w 0xc4c0028c090251 0x4a6269814b028e 0x217c3e48b0d0f55 0x125417b885c828f) (w 0x44c0dc823f00b2 0x1bc1498bc912fa 0x1b6c1a984f1100e 0x73442881470d12))) (q (q (w 0x2ec1a984050db6 0xb443d840598526 0xf340798ba717f2 0x2fc448411389a2) (w 0x2644c282f7113a 0x32c281831d0286 0x21941e280050f9e 0x44a04cc0bb112e)) (q (w 0x34432809902e2 0x1aac1e684a100b2 0x16609484d10176 0x201c03780190035) (w 0x1c3446b829306de 0x4a405d80590b66 0x1400a405989a6 0xc4c02c80f710f6)))) (q (q (q (w 0x16441380591316 0x5602c814909a6 0x7141e08957022d 0x13ac2778325051e) (w 0x1f24149830d06f2 0x2fbc0a9809d0976 0x31e42c7833b04b6 0x217c2948693000a)) (q (w 0x71419240598176 0x1eaa01fc03f05b2 0x14a405d807917f2 0x63425d8171021a) (w 0x2ec42f805916f6 0x2fbc01f87be80b3 0x1aec1498c790676 0x13441e684d300b2))) (q (q (w 0xba02cc0150252 0x16400a807990f6 0xfa04cc0591316 0x2bd43d2833b0532) (w 0x2fbc3e18ba717f2 0x251c00a86b910b2 0x134c02c8099104e 0x1660628872802b)) (q (w 0xfe43e7831d0591 0x20424a83a90312 0x20cc1aa8293038a 0x16cc384804312da) (w 0x16400583cd00fe 0x5400888730d82 0x102443640438176 0xf2a03fc89300b3))))) (q (q (q (q (w 0xdf42948825026e 0x10c00a80bb00fe 0xf3419c81f680ff 0x1fe021801500fe) (w 0x2ec449805901dd 0x1f0202cc043002a 0x31e419d8bef007e 0x1fc0218293002a)) (q (w 0x16402185290282 0xb944d7839a807f 0x142dd83c5016e 0x12443780590086) (w 0x1e6400a803f079a 0x1cda01fc03f079a 0x29341ef80c70932 0xc4c3498005068a))) (q (q (w 0x1acc282887b0087 0x1a4c4338313025e 0x1aac00a801110fe 0xfc202cc0bb007e) (w 0x6bc1e480d90152 0xdc42038003094e 0x163c1e386030446 0x135442c85bb00b2)) (q (w 0x14359850509e6 0x24dc43a887910f6 0x21fc34988670626 0xfc05d80150022) (w 0xf341fa887e8007 0x44001813500b3 0x2ec01f801510ce 0xd1402189f88007)))) (q (q (q (w 0xc4c5b688b30856 0x133400140118d26 0xc2638026802b 0x74c4e280aa807f) (w 0x10e0e4835f03fe 0x7240e982f701c5 0x1a3c026810d06ea 0x3c021407f8006)) (q (w 0x3e001868f009a 0x33c16e81c506b5 0x1a3c15a849b13fe 0x7fc02f88808087) (w 0xbdc00c40318062 0x28d416080748033 0x6444085691752 0x1f6400e80310372))) (q (q (w 0xd9c137800f0086 0x1fc0ab81091266 0x12cc460808b123e 0x20a41a284c710d2) (w 0x13400a803f0996 0x42c021400f8006 0x3c001804d00de 0x132c3ac8828801f)) (q (w 0x5401f8003001e 0xfc26580ea801f 0x3c00184b3099a 0x22c2dd88c0801f) (w 0xc25984cd007e 0xfc048400f801e 0x5626384cd019a 0xbdc0c489cb1101)))))) (q (q (q (q (q (w 0xdd40e481d303fe 0x1a3c0b8810d01a2 0xca433640198526 0x45404d86c70ade) (w 0x42c0fa82b50936 0x127400c808700de 0x17a43bd87c50042 0x216c007868f0526)) (q (w 0x132c26680d3004e 0xc02684b3098e 0x2ec00a400f8176 0x132c00780030966) (w 0x8ac41240038006 0x9c41a1400f806e 0x1400740158006 0x131c26680db123e))) (q (q (w 0x1c4c008400f8966 0xc25980db123e 0x7618988288033 0x1cdc31f839907bd) (w 0x7400a82c514e2 0x247c00280f5111e 0xd1443488c10006 0x133406d800f1052)) (q (w 0x12a200ec4b3098e 0x190c1e980b10082 0x1afc29f853707be 0x1bc412c875b0d86) (w 0x7a449c806100ce 0xc141b082c103c2 0x19e448f8005061e 0x37c06b83450006)))) (q (q (q (w 0x9e030840c8043 0x6401080150021 0x133406d891f003a 0x21a425988c11052) (w 0x1dfa007c4c7001e 0x19407087370452 0x3a00ac003000a 0x8ac07b400f8996)) (q (w 0x1448f84cd1182 0xc00785c70966 0x3c2e381a68033 0x1e8a007c0190006) (w 0x2fe40b8802508da 0x1a4c49185310f82 0x131c06d8107006e 0x13425980050a9e))) (q (q (w 0x7ca00cc00f099a 0x1cc4212879d004e 0x1a4c0028015065e 0x19419382290bce) (w 0x141414d40158006 0x23fc2e58c430a6e 0x1941148327002a 0x19e42f382f5000a)) (q (w 0x15e419740158006 0x23c47f830d0c06 0xbd433c80050b1e 0x6bc1b8401d8006) (w 0x36401588ef07be 0x14dc29f80050a0a 0x11405b88ee8043 0x840bf812b0b96))))) (q (q (q (q (w 0x7428f853f0a6e 0x179c00a87a7053e 0x1a3c001800505ea 0x17a43bd84b3123e) (w 0x2224266885b001e 0x14142e54015809a 0x76002853b051e 0x15b42e482fb06e9)) (q (w 0x2b402d8881021a 0x14fc29b801d01c2 0xde419d82d711a6 0xfac1138295065a) (w 0x1dec00180151106 0x19e42f487c5001e 0x131c434804d1112 0x4ca007c4cb0032))) (q (q (w 0x21842638857027e 0x133400785c701ee 0x3e00180050966 0xa9c1d0822f0dc5) (w 0x299c41b82cb0c96 0x28a00ac0030322 0x3ec4b78bf709de 0xc00280970202)) (q (w 0x315200cc11d0d26 0x1cc430485790c96 0x1404b80010f0a 0x2e8c1a3858f0466) (w 0x15e408c40018006 0x2cc12c80bd0c96 0x8603c83cc803b 0xc002803510b1)))) (q (q (q (w 0x134c0b1800f10f6 0x219c4e6887e804b 0x960078025000e 0x9e00781110629) (w 0xc9c15380610271 0xb3c131806d06e2 0xcec1a483790606 0x5c42988af502a6)) (q (w 0x1ec03986930f86 0xa7c0028003062a 0x9441380270f4a 0x15c42698859001e) (w 0x1e92013c00f0942 0xc0c5fc833b013e 0x2164014853115ea 0x9c43b80dd09a6))) (q (q (w 0x5c418a887b0942 0x3c01287c3104e 0x16443340278006 0xf340128073004e) (w 0x1c443f4025801e 0x1344012402790ce 0x1c7c09780108053 0xc4c01480070d82)) (q (w 0x942a78947104e 0x5a008c00f10f6 0x52c0088025800a 0x2fbc18a4029801e) (w 0x3c41389470022 0x318c43340298052 0x3c008831d0052 0x10cc2ed885e8023))))))))) (q (q (q (q (q (q (q (w 0x10845d88ab3087a 0x145cc8163033a 0x2194189893d001e 0x30240018011005e) (w 0xafa014c4d306ba 0x74422c845d109e 0x176c20a84ed08ee 0x12d4014402b8c1a)) (q (w 0x3c1e68313000a 0xc008835d1812 0x4b4269885c8053 0x12d4008800b0006) (w 0xf3418980050052 0x441ae8c09001e 0xbe26880298006 0xa3c07d859912dd))) (q (q (w 0x2a4c19587d711de 0x16bc08e800502c2 0xc33e852902a6 0x2194018c0110d26) (w 0x5c437386db006b 0x134c41188610f42 0xfe36d86e6806f 0x1e6c000809d0f62)) (q (w 0x19f42958bf90f5a 0x54c00c40418022 0x6600886930a52 0xfcc16383c50491) (w 0x100c2358065072e 0xda021c0110006 0x3c1e6802f0082 0x192c2cc804a806f)))) (q (q (q (w 0x98c03680fb12de 0x1a4c0a985af023a 0xc01c80110a52 0x13bc1bc8303068e) (w 0x31e4294830d0676 0x1b9c14f86db10ca 0x3c1e6882310c2 0x5bc26985710022)) (q (w 0x2e40468086808b 0x192c2bc404b86f2 0x440028009113a 0x172405740098006) (w 0xc941258009112e 0x34581804b0606 0x284008800b1066 0x1f32004c01902de))) (q (q (w 0xc31e889d003a 0xac124401d8022 0x740b7800f0012 0xfc43840098ae2) (w 0x4433e8009105e 0xdc022852b02de 0x3c1e6802f0022 0x2c463400989a6)) (q (w 0x1e8201bc011003b 0x1b9c36d84d3006a 0xc494803702e2 0x31e201ac02f0082) (w 0x2174432804706ae 0x8b414f84d30db6 0x440058003118e 0x6f44f8403782de))))) (q (q (q (q (w 0x152c13083b2807f 0x1b4c350869f12c6 0x4a020c60d07ee 0x22414b813b08ae) (w 0x18ac17685aa8027 0x117c22c805d05fe 0x1f7c273854b08ee 0x258c02082b30602)) (q (w 0xfc124860d044a 0x14ac1c4807d0496 0x2c00a830302de 0xc008867d0262) (w 0x18c009800f079a 0x24c4181809300b6 0x640c880151066 0x24a4079800b1056))) (q (q (w 0x28400180110cfa 0x2401a803702de 0xfe017800f079a 0xde402d8013010d) (w 0x5449883030126 0xa7c36d88910322 0x24a4079802f0016 0x28400180110cfa)) (q (w 0xfc00c822d02de 0xf340178035006e 0xc0048929001e 0x2426987be8013) (w 0x6402187ce8027 0x1b6c10140358f96 0x1ee400c829f0f9e 0x19bc01a87930f96)))) (q (q (q (w 0xbc00783cd0026 0x2c244f540358012 0x1f1c00a83030032 0x1f2c009809d006a) (w 0x3c1e680090f72 0xbc008867d0016 0x4e012800989a2 0x155c3d584330705)) (q (w 0x1b441fb851f1302 0x1a2436d835300a6 0x4ac51f8691118e 0x20c5f78923008e) (w 0xc005831d0a06 0xf3400980110012 0x6f42cf4013801e 0x20b400ac3c50232))) (q (q (w 0x4ac60480130fce 0x190404185ef0b96 0x20ac4ae81891246 0x3c1e68503133e) (w 0x19f4004811b00ae 0x6601480110006 0x1eac06081bd0231 0x19bc2b286db06a6)) (q (w 0x2fbc00c87a90f62 0x267c54b8013161a 0x17bc2e5812b063a 0x140c4ae81890106) (w 0x24001800f079a 0x52012c0110cfa 0x5600180110cfa 0xa644887e7112d)))))) (q (q (q (q (q (w 0x9401486db00a5 0x20c2f78bef0032 0x190400a895d0312 0x267c09585cb1246) (w 0x2418e8a970a06 0x3c1e680130006 0x19f429e80008013 0x134400440018022)) (q (w 0x14d44d789d88013 0x1c19c88728027 0x56008800b0012 0x12041bc87b30c65) (w 0x2c0038873053e 0x2400a83cb0022 0xc43d14019801e 0xcec30081710032))) (q (q (w 0x2fbc63c85af0f82 0x215c3cc85d3079a 0xf2c437800710e6 0x2c004800f002a) (w 0x443940198022 0x2c004886f000e 0x27c3d140018022 0xcec018830302e2)) (q (w 0x2fbc63c80470f82 0x1e6400c83cd10d6 0x1c43980030002 0xf2c008800b10de) (w 0x60078009002a 0x171c00784d310b1 0x14ea004c0030002 0x23c41df843d01f6)))) (q (q (q (w 0x3c47f868d0b4e 0x15b433e85bd0b66 0x47429484d31406 0x400485af0c02) (w 0x5bc01540098006 0x5c49e87bf0f42 0x28fc08f88c70626 0x142698a030012)) (q (w 0x42e384a1001e 0x134c41d40098006 0x2600180010012 0x3c00487990799) (w 0x2600180010b8e 0x240038005004d 0x5143eb4011801e 0x250425c848f051e))) (q (q (w 0x54c30085a7077e 0x16bc2b6868d05ae 0x21b43498529023a 0x16f42d9800510e6) (w 0x1c38f80030002 0x56008800f0012 0x58425b83bf1061 0x19644a78ba70a36)) (q (w 0x164c09580df072e 0x5424484fb126a 0x16f42e185c70022 0x1c38f80030002) (w 0x1e62008c00f0012 0x3c00883cd0b8e 0xf32008c0010006 0x21dc44880490812))))) (q (q (q (q (w 0x1c008886b111a 0x3c00085c30012 0x1a3c05a40018006 0xe00080f9009a) (w 0xcd2004c00100a9 0x417b8051073e 0x46000810e801f 0xb200ac387022d)) (q (w 0x5414740178002 0xb34157800e802b 0x5da007c8b71032 0x13bc395828f0b76) (w 0x1e2408e80e50246 0x14a42d781530ab6 0x3a00cc6930a9e 0x41bb80f9005a))) (q (q (w 0x1a3c07c80b4801f 0xc00440258002 0x32bc3a281868007 0x4940b68367147e) (w 0x4f428e83030dd2 0x218442f8a03035a 0x134c2d188c70046 0xab401d84a1005a)) (q (w 0x9e00780050002 0x54c27584ef0029 0x47429486bb1166 0x3e42e386930b5e) (w 0x5600080230606 0x6b400a851d0019 0xab425086710b46 0x141e680270002)))) (q (q (q (w 0x134400184b3001e 0x29c11c87208007 0x3a2007c1c90402 0x209a00ac001005a) (w 0xb4a013c001005a 0x416640298002 0xb600080e68057 0x3fa017c00101d9)) (q (w 0x433940318002 0xde0008670806b 0xfea01fc0010559 0x440740418002) (w 0x11600088108087 0x3f2023c0010ad5 0x443140498002 0x13600088dc8097))) (q (q (w 0x241a028c0010b01 0x440640538002 0x15e000826680ab 0xea02cc00101f1) (w 0x406a403b8002 0x17600085a280b7 0xe3202fc0010435 0x431440618002)) (q (w 0x19600080f080c7 0x7a033c00106ed 0x40d2401f8002 0x1be000813c80db) (w 0x23f2039c001033d 0x415840758002 0x1a6000806880f3 0x8a03dc001076d))))))) (q (q (q (q (q (q (w 0x41c740238002 0x1fe00081ec80fb 0x7c2040c00102b9 0x40d540838002) (w 0xe42d883728003 0x562043c77f046a 0x27e446c8309062e 0x123400f40898302)) (q (w 0x2b1421287e3010a 0x126430180870a0a 0x7e34988d913f2 0x21600180171049) (w 0x3a043c00710fd 0x1a4033806105ee 0x1e400d406180f6 0x146033803700a2))) (q (q (w 0x3c028407980fe 0x1a4033800b0b66 0x3e03080790012 0xdc000827b1935) (w 0x146347806f007e 0x12cc48f822b1181 0x216a030c3e5000a 0x1844418083003e)) (q (w 0x12cc48f813f068a 0x15c41418319000a 0xec62686e90d26 0x1c4c5718003000e) (w 0x132c007806f00a2 0xd9c18c8104803f 0x402b833b00ca 0x1a3c037835d006e)))) (q (q (q (w 0x2200fc4b3003e 0x225a01bc01f0672 0x484007803b014a 0xc01b80070006) (w 0x21400fc01f0012 0x5c0388828806f 0x132c01b8005003e 0x16f41e540098012)) (q (w 0xc2598017105a 0xe00f800f0076 0x24001801f0029 0x1b401440038006) (w 0x15a004c0350062 0x1fc004801b005e 0x3e3478035007e 0xcc434802510e9))) (q (q (w 0x9441340158d72 0x5635c8015104a 0xac17c80730449 0x1f400d802d0096) (w 0x10403b87c4803f 0x1fc266801f10b6 0x1a3c03a80011102 0x94400d40258006)) (q (w 0x5bc105805f00d6 0x1a3c03a800100ca 0xa446687c48053 0x941b5827d0f4e) (w 0x1bc34780010676 0x9600a86b90066 0x94414881f00e1 0x844134015802a))))) (q (q (q (q (w 0x75a00ac017002a 0x714142802183f6 0xfc35d804910ba 0x30c2ad40258006) (w 0x32bc09380130ed6 0x1784301871702a6 0x15a44fc858f067e 0x4e34985290b6a)) (q (w 0x1bc1f4802510d5 0x308c00280130f8e 0x217a009c0030a52 0xa14010801900a6) (w 0xfc0378049038a 0x72c02288488033 0x16400c87c9007e 0x662948c23006a))) (q (q (w 0xc8c2948b1710d9 0x64294868100de 0x72009c0050026 0xc41585b50d76) (w 0x64191882c8033 0x5429486810026 0x1a0437480948027 0x14a43498153023a)) (q (w 0x1400a80e500de 0x17bc13487688033 0xf4269804d17d2 0xc0c0da89ed0072) (w 0x8c02e80430092 0x1ee402d84eb007e 0x442c7833b04b6 0x64417805913f2)))) (q (q (q (w 0x540098529000a 0xc01a86b90dc2 0x20ac2e183ca8023 0x12cc00880190006) (w 0x4600b8013002a 0x4600881030029 0xc43b80138996 0xc19c8080802b)) (q (w 0x57c4774015802a 0x2a9422685370112 0xd1449988d913f2 0x1a4c33c85eb15c6) (w 0x4c037887b002a 0x4c0134005800a 0x286c00f4005800a 0x1fc347800100ea))) (q (q (w 0xce40024001802e 0x5c26881f68027 0x1400984b30022 0x10c1c9887e800b) (w 0xfc01a800f00b2 0x4043400f800a 0x141ae800f000e 0x6c02389a48003)) (q (w 0x1741218056801f 0x14250803500b2 0x1c384800a8023 0xd7400080110242) (w 0x600280030b22 0x1a2401f83590191 0xd4027800e8027 0x72416f400f8d12)))))) (q (q (q (w 0xfc0048049001e 0x1a004c0130d12 0x3e00288970022 0xfc00781cb11a9) (w 0x61ae8001000a 0x1400080171065 0x15bc02a80088003 0xc00081210336)) (q (w 0x12840034009800a 0x172000c0010012 0x260028873001a 0x15a006c0050241) (w 0x3402c8035002e 0x1284004c0090d12 0x133452c8062801b 0x170c005808701d6))) (q (q (w 0x1400680091122 0x21a007c0030002 0x22442e1800b0996 0x340008005001e) (w 0x3400380030012 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h15 h28 h44 h60 h62 h64 h75 h76 h81 h91 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4028,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1037 u92 92),(R u37 Z1875 37),Z2806⟩,⟨⟨Z190,Z4133,Z190,Z190⟩,(R Z1206 u56 56),(R u120 Z2056 120),(R u57 Z3011 57)⟩,⟨Z510,Z1496,Z2344,Z3385⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1657 u92 92),(R (R Z2567 u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4066,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1068 85),(R u37 Z1907 37),(R u120 Z2891 120)⟩,⟨Z353,Z1229,Z2117,(R u121 Z3144 121)⟩,⟨Z678,Z1521,Z2383,Z3495⟩,⟨Z921,Z1728,(R Z2619 u179 179),Z3906⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4085,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R u57 Z2923 57)⟩,⟨(R u1 Z408 1),Z1305,(R u108 Z2201 108),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u15 Z728 15),(R u15 Z1561 15),Z2411,Z3559⟩,⟨(R Z957 u27 27),Z1770,(R u60 Z2661 60),Z3950⟩⟩,⟨⟨⟨Z151,Z4108,Z151,Z151⟩,(R u85 Z1157 85),Z2011,(R u121 Z2939 121)⟩,⟨(R Z480 u12 12),(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u37 Z2296 37),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u15 Z786 15),Z1620,(R u108 Z2466 108),Z3665⟩,⟨(R (R Z1011 u28 28) u148 148),Z1813,(R u37 (R u21 Z2716 21) 37),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4036,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1041 u92 92),(R u101 Z1889 101),(R Z2829 u56 56)⟩,⟨⟨Z287,Z4140,Z287,Z287⟩,(R u120 Z1217 120),(R u57 Z2067 57),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u108 (R u76 Z604 76) 108),(R u62 Z1504 62),(R u62 Z2348 62),Z3417⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),Z2590,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),(R u37 Z1912 37),(R u120 Z2900 120)⟩,⟨Z371,(R u57 Z1254 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u62 Z3167 62)⟩,⟨Z689,Z1537,Z2388,Z3505⟩,⟨Z925,Z1735,Z2642,Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4089,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1128,(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨(R u1 Z420 1),(R (R Z1313 u58 58) u154 154),(R u108 Z2254 108),Z3247⟩,⟨(R u15 Z733 15),(R u15 Z1573 15),Z2425,Z3609⟩,⟨(R u91 Z970 91),Z1775,(R u120 Z2674 120),Z3954⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4115,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1168 85),Z2026,(R u121 Z2943 121)⟩,⟨(R u76 Z489 76),(R u21 Z1455 21),(R u101 Z2322 101),Z3321⟩,⟨Z793,(R (R Z1630 u64 64) u160 160),(R u57 Z2490 57),Z3690⟩,⟨(R (R Z1015 u28 28) u148 148),Z1821,(R u101 (R u85 Z2742 85) 101),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4040,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1050 21),(R u101 Z1894 101),(R u120 Z2839 120)⟩,⟨⟨Z293,Z4147,Z293,Z293⟩,(R u120 Z1221 120),(R u57 Z2080 57),Z3105⟩,⟨(R Z643 u5 5),Z1512,Z2368,Z3447⟩,⟨Z898,(R u101 (R u65 Z1698 65) 101),Z2594,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u101 Z1936 101),(R u120 Z2907 120)⟩,⟨(R Z377 u136 136),(R u121 Z1271 121),Z2168,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z697 u142 142),(R Z1548 u126 126),(R u15 Z2392 15),Z3521⟩,⟨Z929,Z1754,Z2646,Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4094,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1132 21),(R Z1983 u167 167),(R u121 Z2931 121)⟩,⟨Z459,(R Z1337 u92 92),(R u108 (R u76 Z2262 76) 108),Z3260⟩,⟨(R (R u15 Z745 15) u143 143),(R u91 Z1584 91),Z2437,Z3635⟩,⟨(R u91 Z980 91),Z1788,(R u120 Z2680 120),Z3981⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4119,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1187,(R u120 Z2043 120),(R u121 Z2981 121)⟩,⟨(R u76 Z497 76),(R u85 Z1475 85),Z2333,Z3327⟩,⟨(R u76 Z815 76),Z1636,Z2541,Z3769⟩,⟨Z1021,(R (R Z1842 u44 44) u164 164),(R u62 Z2770 62),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u101 Z1901 101),Z2850⟩,⟨⟨(R u15 Z308 15),Z4160,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1225,(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨(R (R Z670 u69 69) u79 79),(R u62 Z1516 62),(R Z2378 u126 126),Z3488⟩,⟨Z904,Z1723,Z2613,Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4081,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u120 Z2911 120)⟩,⟨Z403,Z1288,(R (R Z2192 u44 44) u171 171),Z3211⟩,⟨Z719,(R Z1552 u126 126),Z2399,Z3545⟩,⟨Z936,Z1760,Z2651,Z3946⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4104,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1142 21),(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨Z476,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R u37 Z2278 37),(R u120 Z3298 120)⟩,⟨(R u15 Z779 15),(R u91 Z1597 91),(R (R Z2457 u44 44) u176 176),Z3645⟩,⟨Z990,Z1801,(R u120 Z2692 120),Z3990⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4126,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1194,(R u120 Z2049 120),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u76 Z501 76),(R u85 Z1487 85),Z2340,Z3353⟩,⟨Z819,(R Z1653 u92 92),Z2560,Z3811⟩,⟨Z1028,(R u108 Z1855 108),(R u120 Z2791 120),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4029,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1038,(R u37 Z1876 37),Z2823⟩,⟨⟨Z247,Z4134,Z247,Z247⟩,Z1213,(R u120 Z2057 120),(R u57 Z3013 57)⟩,⟨(R u15 Z525 15),Z1500,(R u62 Z2345 62),Z3390⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1658 u92 92),Z2583,Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4067,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1073 85),(R u37 Z1908 37),(R u120 Z2892 120)⟩,⟨Z359,Z1235,Z2122,(R u121 Z3150 121)⟩,⟨Z683,Z1527,Z2385,Z3496⟩,⟨Z922,Z1729,Z2627,Z3907⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4086,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R u57 Z2924 57)⟩,⟨(R u1 Z411 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 Z2204 108),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u15 Z729 15),Z1562,Z2414,Z3560⟩,⟨(R Z962 u27 27),Z1771,(R u60 Z2662 60),Z3951⟩⟩,⟨⟨⟨Z157,Z4109,Z157,Z157⟩,(R u85 Z1159 85),Z2016,(R u121 Z2940 121)⟩,⟨(R Z481 u12 12),(R u91 (R Z1393 u75 75) 91),(R Z2299 u173 173),Z3317⟩,⟨(R u15 Z787 15),(R (R Z1627 u28 28) u160 160),(R u108 Z2473 108),Z3668⟩,⟨(R Z1012 u148 148),Z1814,(R u37 (R u21 Z2719 21) 37),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4037,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1044 21),(R u101 Z1890 101),(R Z2830 u56 56)⟩,⟨⟨Z288,Z4141,Z288,Z288⟩,(R u120 Z1218 120),(R u57 Z2070 57),(R u121 Z3039 121)⟩,⟨(R u108 (R u76 Z606 76) 108),(R u62 Z1507 62),Z2359,Z3418⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),Z2591,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R u120 Z2903 120)⟩,⟨Z372,(R Z1256 u27 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u62 Z3168 62)⟩,⟨Z690,Z1538,(R u15 Z2389 15),Z3506⟩,⟨Z926,Z1737,Z2643,Z3911⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4090,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u37 Z1971 37),(R u57 Z2928 57)⟩,⟨(R u65 Z441 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 (R u76 Z2256 76) 108),Z3257⟩,⟨(R u15 Z734 15),(R Z1575 u27 27),(R Z2430 u79 79),Z3610⟩,⟨(R u91 Z971 91),Z1782,Z2676,Z3955⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4116,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1169 85),Z2029,(R u121 Z2944 121)⟩,⟨Z491,(R u21 Z1456 21),Z2329,Z3322⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2511,Z3694⟩,⟨Z1016,Z1822,(R u101 (R u85 Z2745 85) 101),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4041,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1052 21),(R u101 Z1895 101),(R u120 Z2840 120)⟩,⟨⟨(R Z296 u69 69),Z4148,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1222,(R u121 Z2093 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z650,(R u62 Z1513 62),Z2370,Z3449⟩,⟨Z899,(R u101 (R u65 Z1703 65) 101),Z2600,Z3896⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4078,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1085 21),(R u101 Z1937 101),(R u120 Z2908 120)⟩,⟨Z400,(R u121 (R u91 Z1274 91) 121),Z2170,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z705,(R Z1549 u126 126),Z2394,Z3522⟩,⟨(R Z930 u81 81),Z1755,Z2647,Z3941⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4101,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R u121 Z2932 121)⟩,⟨Z465,(R Z1338 u92 92),(R u108 (R u76 Z2264 76) 108),Z3261⟩,⟨(R (R u15 Z748 15) u143 143),(R u91 Z1586 91),Z2439,Z3639⟩,⟨(R u91 Z982 91),Z1791,(R u120 Z2685 120),Z3983⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4123,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1188,(R u120 Z2045 120),(R u121 Z2982 121)⟩,⟨(R u76 Z498 76),(R u85 Z1478 85),(R u62 Z2335 62),Z3328⟩,⟨(R u76 Z816 76),Z1646,Z2547,Z3773⟩,⟨Z1022,(R (R Z1843 u44 44) u164 164),(R u62 Z2771 62),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4045,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2858⟩,⟨⟨(R u15 Z317 15),Z4161,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u120 Z1226 120),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨Z671,(R u62 Z1518 62),(R Z2379 u126 126),Z3489⟩,⟨Z906,Z1724,(R Z2615 u179 179),Z3903⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1105 85),Z1957,(R u57 Z2919 57)⟩,⟨Z404,Z1293,(R (R Z2193 u44 44) u171 171),Z3231⟩,⟨Z723,Z1553,(R u15 Z2400 15),Z3546⟩,⟨Z942,Z1761,(R u60 Z2655 60),Z3947⟩⟩,⟨⟨⟨Z141,Z4105,Z141,Z141⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨Z477,(R (R u91 Z1389 91) u92 92),(R u37 Z2284 37),(R u120 Z3299 120)⟩,⟨(R u15 Z780 15),(R Z1603 u79 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩,⟨Z992,Z1808,(R Z2697 u124 124),Z3993⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4127,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1196,(R u120 Z2051 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z502,(R u85 Z1488 85),(R u62 Z2341 62),Z3357⟩,⟨(R u76 Z820 76),(R Z1654 u92 92),(R (R Z2562 u58 58) u178 178),Z3813⟩,⟨Z1031,(R u108 Z1859 108),(R u120 Z2792 120),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4033,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1039 u92 92),(R u37 Z1879 37),Z2824⟩,⟨⟨(R Z272 u5 5),Z4135,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1215 120),Z2059,(R u121 Z3036 121)⟩,⟨(R u15 Z530 15),Z1501,(R u62 Z2346 62),Z3412⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,Z2588,Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4068,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1910 37),(R u120 Z2896 120)⟩,⟨Z363,(R u57 Z1242 57),Z2126,(R Z3155 u126 126)⟩,⟨Z684,Z1529,(R u15 Z2386 15),Z3500⟩,⟨Z923,Z1732,Z2639,Z3908⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R u37 Z1962 37),(R u57 Z2925 57)⟩,⟨(R u1 Z414 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2222 u75 75),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u15 Z730 15),(R u15 Z1563 15),Z2416,Z3598⟩,⟨(R u91 Z967 91),Z1773,Z2663,Z3952⟩⟩,⟨⟨⟨Z160,Z4113,Z160,Z160⟩,(R u85 Z1166 85),Z2020,(R u121 Z2941 121)⟩,⟨(R u76 Z486 76),(R u21 Z1449 21),(R u101 Z2311 101),Z3318⟩,⟨Z791,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2485,Z3670⟩,⟨(R (R Z1013 u28 28) u148 148),Z1818,(R u37 (R u21 Z2720 21) 37),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4038,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1891 101),(R u120 Z2837 120)⟩,⟨⟨Z290,Z4142,Z290,Z290⟩,Z1219,(R u57 Z2074 57),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u62 Z1510 62),Z2362,Z3420⟩,⟨Z896,(R u37 (R u1 Z1678 1) 37),Z2592,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u101 Z1932 101),(R u120 Z2905 120)⟩,⟨Z373,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u62 Z3178 62)⟩,⟨(R Z692 u142 142),Z1540,Z2390,Z3517⟩,⟨Z927,Z1750,Z2644,Z3912⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4092,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u65 Z449 65),(R Z1335 u92 92),(R u108 (R u76 Z2258 76) 108),Z3258⟩,⟨(R u15 Z736 15),(R u91 Z1580 91),(R Z2432 u79 79),Z3613⟩,⟨Z972,Z1784,Z2677,Z3956⟩⟩,⟨⟨⟨Z173,Z4117,Z173,Z173⟩,(R u85 Z1170 85),(R Z2034 u56 56),(R u121 Z2945 121)⟩,⟨Z495,(R u21 Z1458 21),Z2330,Z3323⟩,⟨(R Z803 u12 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3756⟩,⟨Z1018,Z1831,(R u101 (R u85 Z2746 85) 101),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1057 21),(R u101 Z1896 101),(R u120 Z2841 120)⟩,⟨⟨(R Z298 u69 69),Z4149,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1223 120),(R u121 Z2096 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z651,Z1514,Z2373,Z3471⟩,⟨Z901,(R u101 (R u65 Z1704 65) 101),Z2606,Z3898⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4079,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1102 u150 150),(R u101 Z1938 101),(R u120 Z2909 120)⟩,⟨Z401,(R u121 (R u91 Z1277 91) 121),Z2188,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z714,(R Z1550 u126 126),(R u15 Z2395 15),Z3524⟩,⟨(R Z932 u81 81),Z1757,(R u60 Z2649 60),Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4102,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u121 Z2933 121)⟩,⟨Z466,Z1339,(R u108 (R u76 Z2267 76) 108),Z3262⟩,⟨(R (R u15 Z749 15) u143 143),Z1588,Z2444,Z3641⟩,⟨(R Z985 u81 81),Z1797,(R u120 Z2686 120),Z3987⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4124,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1190,Z2046,(R (R Z2998 u124 124) u126 126)⟩,⟨(R u76 Z499 76),(R u85 Z1481 85),Z2336,Z3351⟩,⟨Z817,Z1647,Z2548,Z3774⟩,⟨Z1025,(R (R Z1844 u44 44) u164 164),(R u62 Z2773 62),Z4022⟩⟩⟩,⟨⟨⟨⟨Z35,Z4049,Z35,Z35⟩,(R u85 Z1064 85),Z1905,(R u120 Z2886 120)⟩,⟨(R Z323 u5 5),(R u120 Z1227 120),(R u121 Z2109 121),(R u57 Z3124 57)⟩,⟨Z674,(R u62 Z1519 62),(R Z2381 u126 126),Z3491⟩,⟨Z908,Z1726,(R Z2616 u179 179),Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),Z1958,(R u57 Z2921 57)⟩,⟨Z405,Z1294,(R (R Z2194 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u15 Z725 15),(R u15 Z1556 15),(R u15 Z2401 15),Z3547⟩,⟨Z943,Z1762,(R u60 Z2656 60),Z3948⟩⟩,⟨⟨⟨Z147,Z4106,Z147,Z147⟩,(R Z1154 u151 151),(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨Z478,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R u37 Z2287 37),Z3300⟩,⟨(R u15 Z781 15),Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨Z995,Z1811,Z2700,Z3995⟩⟩,⟨⟨⟨Z186,Z4128,Z186,Z186⟩,Z1199,(R u120 Z2053 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z504,(R u85 Z1490 85),Z2342,Z3359⟩,⟨(R u76 Z821 76),(R Z1655 u92 92),(R (R Z2563 u58 58) u178 178),Z3816⟩,⟨Z1034,Z1867,(R u120 Z2795 120),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4035,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1040 u92 92),(R u37 (R Z1888 u5 5) 37),(R Z2827 u56 56)⟩,⟨⟨Z284,Z4136,Z284,Z284⟩,Z1216,Z2064,(R u121 Z3037 121)⟩,⟨(R u76 Z602 76),Z1503,Z2347,Z3415⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2589,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,(R u37 Z1911 37),(R u120 Z2899 120)⟩,⟨Z370,(R u57 Z1245 57),Z2135,(R u62 Z3166 62)⟩,⟨Z687,Z1532,Z2387,Z3501⟩,⟨Z924,Z1734,Z2641,Z3909⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R u57 Z2926 57)⟩,⟨(R u1 Z415 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 (R u76 Z2253 76) 108),Z3241⟩,⟨(R u15 Z731 15),(R u15 Z1569 15),Z2420,Z3604⟩,⟨Z968,Z1774,(R u60 Z2667 60),Z3953⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4114,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1167 85),Z2022,(R u121 Z2942 121)⟩,⟨(R u76 Z488 76),(R u21 Z1452 21),(R u101 Z2317 101),Z3319⟩,⟨Z792,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2488,Z3689⟩,⟨(R (R Z1014 u28 28) u148 148),Z1819,(R u101 (R u85 Z2736 85) 101),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4039,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1049 21),(R u101 Z1892 101),(R u120 Z2838 120)⟩,⟨⟨Z291,Z4143,Z291,Z291⟩,Z1220,(R u57 Z2076 57),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u15 Z621 15),Z1511,Z2366,Z3445⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),Z2593,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 Z1933 101),(R u120 Z2906 120)⟩,⟨(R Z376 u136 136),(R u121 Z1268 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z695 u142 142),Z1543,(R u15 Z2391 15),Z3519⟩,⟨Z928,Z1752,Z2645,Z3913⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4093,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1131 21),(R u37 Z1974 37),(R u121 Z2930 121)⟩,⟨(R Z455 u75 75),(R Z1336 u92 92),(R u108 Z2260 108),Z3259⟩,⟨(R u15 Z743 15),Z1583,Z2435,Z3632⟩,⟨(R u91 Z979 91),Z1785,(R u120 Z2679 120),Z3960⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4118,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1182,(R Z2035 u56 56),(R u121 Z2980 121)⟩,⟨(R u76 Z496 76),(R Z1470 u157 157),(R u62 Z2332 62),Z3325⟩,⟨(R u76 Z814 76),Z1635,(R Z2537 u81 81),Z3765⟩,⟨Z1019,(R (R Z1839 u44 44) u164 164),Z2753,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4043,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),Z2849⟩,⟨⟨(R u15 Z305 15),Z4153,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u120 Z1224 120),(R u121 Z2100 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R Z668 u69 69) u79 79),(R u62 Z1515 62),(R Z2376 u126 126),Z3475⟩,⟨Z903,Z1712,Z2610,Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u120 Z2910 120)⟩,⟨Z402,(R u121 Z1280 121),(R (R Z2191 u44 44) u171 171),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z718,(R Z1551 u126 126),(R u15 Z2398 15),Z3525⟩,⟨(R Z934 u81 81),Z1758,Z2650,Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),(R u101 Z1988 101),(R u121 Z2934 121)⟩,⟨Z469,(R Z1340 u92 92),(R (R u108 Z2270 108) u124 124),Z3263⟩,⟨Z777,(R u91 Z1592 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨Z989,Z1799,Z2689,Z3989⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4125,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1193,(R u120 Z2047 120),Z2999⟩,⟨(R u76 Z500 76),(R u85 Z1482 85),(R u62 Z2339 62),Z3352⟩,⟨Z818,Z1648,Z2553,Z3810⟩,⟨Z1027,(R u108 Z1846 108),(R Z2776 u56 56),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4065,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u37 Z1906 37),(R u120 Z2888 120)⟩,⟨(R (R Z352 u69 69) u79 79),(R u120 Z1228 120),Z2112,(R u121 Z3143 121)⟩,⟨Z677,(R u62 Z1520 62),Z2382,Z3493⟩,⟨Z920,Z1727,(R Z2618 u179 179),Z3905⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R u57 Z2922 57)⟩,⟨Z406,Z1296,(R (R Z2195 u44 44) u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u15 Z727 15),Z1557,(R u15 Z2402 15),Z3551⟩,⟨Z946,Z1765,Z2657,Z3949⟩⟩,⟨⟨⟨Z148,Z4107,Z148,Z148⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R u121 Z2938 121)⟩,⟨Z479,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u37 Z2290 37),(R u120 Z3310 120)⟩,⟨(R u15 Z785 15),Z1614,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩,⟨Z1001,Z1812,(R u37 (R u21 Z2710 21) 37),Z3997⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4132,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1205 u56 56),(R u120 Z2054 120),(R u57 Z3010 57)⟩,⟨Z505,(R u85 Z1493 85),(R u62 Z2343 62),Z3375⟩,⟨(R u76 Z822 76),Z1656,(R (R Z2565 u58 58) u178 178),Z3817⟩,⟨(R Z1036 u92 92),(R u37 Z1873 37),(R Z2804 u126 126),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
