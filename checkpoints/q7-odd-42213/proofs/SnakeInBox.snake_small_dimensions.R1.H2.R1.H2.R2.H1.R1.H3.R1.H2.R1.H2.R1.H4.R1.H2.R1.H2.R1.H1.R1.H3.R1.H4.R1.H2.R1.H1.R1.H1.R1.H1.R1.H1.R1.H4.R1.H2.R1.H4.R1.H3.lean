import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2692193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 57349) (lf 57349)) (lf 811043) (lf 5436448837) (lf 1621361844068057128)) (node (node (lf 1187977) (lf 13087408144) (lf 1187977) (lf 1187977)) (lf 12685025453) (lf 6107603027) (lf 1007715)) (node (node (lf 14295408787) (lf 16107462768) (lf 14295408787) (lf 14295408787)) (lf 12148170901) (lf 53332555702301) (lf 9445872513900345000124)) (node (node (lf 51129505521685) (lf 131955757547606) (lf 51129505521685) (lf 51129505521685)) (lf 680003) (lf 123710025212113) (lf 3457321))) (node (node (node (lf 873787397950718084) (lf 3178857) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130181) (lf 1695823) (lf 110016382146554406048989228)) (node (node (lf 9961593105863934074886) (lf 13087506460) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11142328842871013425166) (lf 1531270608053633044) (lf 2056371)) (node (node (lf 5838659603) (lf 136350717116456) (lf 5838659603) (lf 5838659603)) (lf 8254890043) (lf 123709890928797) (lf 141304157569248)) (node (node (lf 8117414157133615939732) (lf 15772467302) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125908377247941) (lf 6913040483) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (lf 127005338427527) (lf 16040714439) (lf 7584211023)) (node (node (lf 114910844559501) (lf 13087522846) (lf 114910844559501) (lf 114910844559501)) (lf 3288702993) (lf 122609976631495) (lf 16577781975)) (node (node (lf 1237129) (lf 14362001475) (lf 1237129) (lf 1237129)) (lf 4094074909) (lf 53332690034719) (lf 3383707)) (node (lf 122606218043535) (lf 118211393151111) (lf 1062975421309026468) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 132506252353743) (lf 7584210993)) (node (node (lf 12013756563) (lf 1335363) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 16846135515) (lf 1135045110511911098)) (node (node (lf 120407060603027) (lf 16912449603) (lf 120407060603027) (lf 120407060603027)) (lf 1135011022429913260) (lf 123710025097375) (lf 3244315)) (node (lf 6509830161) (lf 745549) (lf 1108016365720617126) (lf 3342667)))) (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (lf 1859747) (lf 7315497029) (lf 876643)) (node (node (lf 86321394720901) (lf 125353990062096) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 14430150867) (lf 1666398938913718322)) (node (node (lf 10537312389) (lf 16912769148) (lf 10537312389) (lf 10537312389)) (lf 103915996881045) (lf 68725718556701) (lf 8255299679)) (node (node (lf 85837127663781805736280084) (lf 126458870415456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1728707) (lf 123710025113761) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (lf 8412490009117514285188) (lf 5436465167) (lf 132507057823917)) (node (node (lf 113810124972175) (lf 125354795368476) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 1098999269653364932) (lf 16980582645)) (node (node (lf 5838659591) (lf 116560312827956) (lf 5838659591) (lf 5838659591)) (lf 12819325107) (lf 139103053717709) (lf 3195139)) (node (node (lf 1302559) (lf 16107044971) (lf 1302559) (lf 1302559)) (lf 8412670172895966150788) (lf 1876069) (lf 3506487))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 16040714383) (lf 7449731119)) (node (node (lf 7674638256168252850316) (lf 125354929586206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695639569) (lf 999917328870719638) (lf 17249018101)) (node (node (lf 1319049) (lf 15301640259) (lf 1319049) (lf 1319049)) (lf 8389107741) (lf 6510338127) (lf 3457297)) (node (lf 8191210140627843104910) (lf 14027382981) (lf 1892455) (lf 3227973))) (node (node (node (lf 22541129293829) (lf 3359103) (lf 22541129293829) (lf 22541129293829)) (lf 1433763) (lf 16174948557) (lf 141303419363565)) (node (node (lf 29139004465171) (lf 14362001443) (lf 29139004465171) (lf 29139004465171)) (lf 483379) (lf 14967070875) (lf 1711436586065690684)) (node (node (lf 120409073868947) (lf 125358553464916) (lf 120409073868947) (lf 120409073868947)) (lf 12819316894) (lf 1008928926708973726) (lf 3522845)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 6913040425) (lf 3162451)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 15906513101) (lf 1925347)) (node (node (lf 95118293049477) (lf 136349106503696) (lf 95118293049477) (lf 95118293049477)) (lf 15906218125) (lf 14430134419) (lf 2007251)) (node (node (lf 14295408773) (lf 116559507521576) (lf 14295408773) (lf 14295408773)) (lf 170427658059798) (lf 123709890978005) (lf 25636487262)) (node (node (lf 121506840682651) (lf 136354475212896) (lf 121506840682651) (lf 121506840682651)) (lf 55531042021381) (lf 141302345474209) (lf 3457327))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (lf 2751782919) (lf 7449862223) (lf 139104127590605)) (node (node (lf 927837190414786694) (lf 131951865233436) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 9003002017000365523092) (lf 16980549861)) (node (node (lf 10671546503) (lf 126455917625396) (lf 10671546503) (lf 10671546503)) (lf 16845856923) (lf 9298167940976811344076) (lf 3293443)) (node (node (lf 10551960966121102983182) (lf 16912449643) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 12027736546106338197510) (lf 6778560549) (lf 3440955))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (lf 3288670245) (lf 53331750412305) (lf 132507191861423)) (node (node (lf 5570207763) (lf 131951999451166) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 9076798001593970114710) (lf 8389615707)) (node (node (lf 50029859676187) (lf 876611) (lf 50029859676187) (lf 50029859676187)) (lf 103916399665309) (lf 6376054863) (lf 3227925)) (node (lf 2214846493) (lf 13960265924) (lf 61029808136231) (lf 3211591))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (lf 1925307) (lf 132505178579089) (lf 141303419347153)) (node (node (lf 46731190509573) (lf 15301640227) (lf 46731190509573) (lf 46731190509573)) (lf 837768498751226002) (lf 1810525) (lf 139105067180253)) (node (node (lf 981886983818403986) (lf 131955623329876) (lf 981886983818403986) (lf 981886983818403986)) (lf 21475328048) (lf 1843297) (lf 3326241)) (node (lf 10805813393) (lf 1925325) (lf 8121098341) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (lf 88255274378863047984037892) (lf 15906611405) (lf 68727060930637)) (node (node (lf 918828892453707908) (lf 10940022812) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 51132995624981) (lf 2023635)) (node (node (lf 117110136283269) (lf 126455112319016) (lf 117110136283269) (lf 117110136283269)) (lf 2039989) (lf 121510733455517) (lf 141304224686305)) (node (node (lf 121506572181645) (lf 131956697071716) (lf 121506572181645) (lf 121506572181645)) (lf 13758931077) (lf 1153045214564941984) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (lf 88859811084653856798556166) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 44533509398543) (lf 10940039198) (lf 44533509398543) (lf 44533509398543)) (lf 3288719401) (lf 1540282755446358038) (lf 16443547829)) (node (node (lf 118208171532423) (lf 136351522422836) (lf 118208171532423) (lf 118208171532423)) (lf 4094124061) (lf 9298167940976408625308) (lf 3416479)) (node (node (lf 122606218076311) (lf 138555109113976) (lf 122606218076311) (lf 122606218076311)) (lf 15503909063) (lf 125909316706469) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 792726454291169416) (lf 12396716465226540220432) (lf 1076488969238724782)) (node (node (lf 12013707411) (lf 11275624488) (lf 12013707411) (lf 12013707411)) (lf 132503030833297) (lf 8255152219) (lf 8255135803)) (node (node (lf 87421711769747) (lf 16107044931) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971885) (lf 123710025195735) (lf 3227927)) (node (lf 6509830175) (lf 13960265864) (lf 1108016365720846534) (lf 3195211))) (node (node (node (lf 11342520453) (lf 10939924496) (lf 11342520453) (lf 11342520453)) (lf 7315267629) (lf 132506252353681) (lf 1085498367919390896)) (node (node (lf 10182981046450943836164) (lf 1925155) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1387141674136125476) (lf 68725718605853) (lf 141304224522429)) (node (node (lf 51129505521691) (lf 125358687682646) (lf 51129505521691) (lf 51129505521691)) (lf 175925887369248) (lf 1585320401457348640) (lf 3227943)) (node (lf 1008894837821505680) (lf 1794243) (lf 1621361844068073572) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3342685) (lf 155653) (lf 155653)) (lf 1351843) (lf 6241787981) (lf 1925227)) (node (node (lf 11342585993) (lf 116557896908816) (lf 11342585993) (lf 11342585993)) (lf 11879686285) (lf 5704933395) (lf 1007699)) (node (node (lf 99516339626131) (lf 16643981347) (lf 99516339626131) (lf 99516339626131)) (lf 12685058213) (lf 68725987057693) (lf 9445872513899808129212)) (node (node (lf 51131384602653) (lf 136353804124246) (lf 51131384602653) (lf 51131384602653)) (lf 811075) (lf 141302345490653) (lf 3522857))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (lf 125906229502117) (lf 5436465223) (lf 110016824881924623630434348)) (node (node (lf 87420906365063) (lf 116558702215196) (lf 87420906365063) (lf 87420906365063)) (lf 11879702695) (lf 12544200348022960848916) (lf 1859795)) (node (node (lf 2080563207) (lf 138549740404776) (lf 2080563207) (lf 2080563207)) (lf 11585104750433446281242) (lf 139103322218701) (lf 141303889133792)) (node (node (lf 8117414157133615939724) (lf 131956831289446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117111747289221) (lf 106993846205060452603936802) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (lf 783718705347707014) (lf 13893165199) (lf 7584210991)) (node (node (lf 6493974569610265067656) (lf 116558836432926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703085) (lf 135804653068487) (lf 2039929)) (node (node (lf 10805747849) (lf 14362894422) (lf 10805747849) (lf 10805747849)) (lf 8389107765) (lf 53332690001999) (lf 3293453)) (node (lf 7010483411371519295630) (lf 127007486173319) (lf 1099004218327990436) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 123709085573265) (lf 62129856716849)) (node (node (lf 14161240211) (lf 1597603) (lf 14161240211) (lf 14161240211)) (lf 434227) (lf 14832853147) (lf 2072701)) (node (node (lf 120409073885339) (lf 16913031292) (lf 120409073885339) (lf 120409073885339)) (lf 1135011022429913244) (lf 122610245099679) (lf 3277083)) (node (lf 10625756950164884652048) (lf 647235) (lf 9076870067985174806694) (lf 3359055)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (lf 1351717) (lf 7315628109) (lf 1007723)) (node (node (lf 112709673787525) (lf 126453501706256) (lf 112709673787525) (lf 112709673787525)) (lf 15906218149) (lf 14698586323) (lf 2023669)) (node (node (lf 12147990677) (lf 98967321215016) (lf 12147990677) (lf 12147990677)) (lf 9002857884217955877012) (lf 68725718491165) (lf 210014909087838)) (node (node (lf 88521223397525) (lf 15033262176) (lf 88521223397525) (lf 88521223397525)) (lf 1859779) (lf 141302345490593) (lf 3260715))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (lf 8412526040113556504708) (lf 6375989319) (lf 139104396091597)) (node (node (lf 96217938911367) (lf 126454307012636) (lf 96217938911367) (lf 96217938911367)) (lf 12819226791) (lf 990909030104334484) (lf 16712114405)) (node (node (lf 10256777031044682629126) (lf 117659824472116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819325083) (lf 121510330736797) (lf 3227907)) (node (node (lf 18144022454295) (lf 16108052592) (lf 18144022454295) (lf 18144022454295)) (lf 1630279) (lf 59930162520101) (lf 3522871))) (node (node (node (lf 2617434119) (lf 3375481) (lf 2617434119) (lf 2617434119)) (lf 26940786663461) (lf 8781650092566125265038) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252850312) (lf 126454441230366) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7583703057) (lf 1108007568553951382) (lf 140754200477940)) (node (node (lf 87970997764232) (lf 15302418532) (lf 87970997764232) (lf 87970997764232)) (lf 68723570810925) (lf 6510338079) (lf 3391763)) (node (lf 8191210140627843072142) (lf 13356277897) (lf 7449927751) (lf 3260741))) (node (node (node (lf 9731907719) (lf 3383707) (lf 9731907719) (lf 9731907719)) (lf 1532079) (lf 14027432081) (lf 132507192107217)) (node (node (lf 46731190509587) (lf 14362632278) (lf 46731190509587) (lf 46731190509587)) (lf 417811) (lf 14698569883) (lf 1711436586065559612)) (node (node (lf 837756402579759250) (lf 126458065109076) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819218590) (lf 1008928926708908190) (lf 3359007)) (node (lf 10805829777) (lf 1695949) (lf 8121098343) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (lf 29140078338053) (lf 14832738501) (lf 2056427)) (node (node (lf 112710479093893) (lf 138548129792016) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 14698569875) (lf 2007219)) (node (node (lf 14295670933) (lf 117659019165736) (lf 14295670933) (lf 14295670933)) (lf 20804059158) (lf 139103322218715) (lf 210014909087838)) (node (node (lf 121506572230805) (lf 138553498501216) (lf 121506572230805) (lf 121506572230805)) (lf 11953940561512599404548) (lf 141302345375905) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (lf 6912548903) (lf 7449731087) (lf 139104127590573)) (node (node (lf 927837191354310790) (lf 136349911810076) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 1098999269653250196) (lf 16980549845)) (node (node (lf 14429708439) (lf 12080472116) (lf 14429708439) (lf 14429708439)) (lf 9224227824150620029082) (lf 9298167940976811344028) (lf 3318163)) (node (node (lf 10551960966121102950414) (lf 16913358972) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 14430101703) (lf 59930162274341) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (lf 10920688686960707141640) (lf 62128917192781) (lf 131407143362735)) (node (node (lf 82814444134824463330082835) (lf 136350046027806) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849681) (lf 1794139) (lf 8389615675)) (node (node (lf 10404368998033204142098) (lf 1925187) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021045) (lf 6376054815) (lf 3293461)) (node (lf 53328528793629) (lf 114362498449544) (lf 13208364209366475784230) (lf 3227975))) (node (node (node (lf 11342520455) (lf 3539327) (lf 11342520455) (lf 11342520455)) (lf 1053944579064430754) (lf 16175079633) (lf 141303419347121)) (node (node (lf 46732801187861) (lf 15302156388) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 53332555817045) (lf 141304224719037)) (node (node (lf 981886983952621714) (lf 136353669906516) (lf 981886983952621714) (lf 981886983952621714)) (lf 21475328032) (lf 53332690051153) (lf 3178789)) (node (lf 15100813469) (lf 1695939) (lf 7584129065) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (lf 99517413531813) (lf 14832738445) (lf 68727060930605)) (node (node (lf 1171471) (lf 92369446043676) (lf 1171471) (lf 1171471)) (lf 3154436111) (lf 51132995510293) (lf 2023603)) (node (node (lf 7822230220957683957892) (lf 11275165736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 2039977) (lf 139103053766813) (lf 141303956250849)) (node (node (lf 121508719730829) (lf 136354743648356) (lf 121508719730829) (lf 121508719730829)) (lf 15369674949) (lf 9445746397716005126304) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 82209907429036952849055752) (lf 92369580261406) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719377) (lf 1540278906820018198) (lf 16443416757)) (node (node (lf 10134659209) (lf 138550545711156) (lf 10134659209) (lf 10134659209)) (lf 8389107771) (lf 1826911) (lf 3449251)) (node (lf 105014032031887) (lf 14430036103) (lf 130307497435301) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 385069) (lf 15101206735) (lf 1974385)) (node (node (lf 10403111059) (lf 12080021539) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 6376087579) (lf 16980599003)) (node (node (lf 102815008792731) (lf 16107724912) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971869) (lf 123710025195679) (lf 3277079)) (node (lf 2214830097) (lf 13960249480) (lf 1108016365720846502) (lf 3244363))) (node (node (node (lf 1122437) (lf 92368640737296) (lf 1122437) (lf 1122437)) (lf 7315234853) (lf 8855446076609906966672) (lf 9445818464107209818288)) (node (node (lf 10182981059645083369476) (lf 1335403) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1387141674136125460) (lf 53332555767885) (lf 139104127525053)) (node (node (lf 51129237069845) (lf 126458199326806) (lf 51129237069845) (lf 51129237069845)) (lf 1597507) (lf 12986944728738600452128) (lf 3309863)) (node (lf 303139) (lf 1925339) (lf 1621357445350457384) (lf 3490135))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 548869) (lf 548869)) (lf 1368227) (lf 7315529805) (lf 893035)) (node (node (lf 1384585) (lf 117657408552976) (lf 1384585) (lf 1384585)) (lf 15906250925) (lf 5839151123) (lf 1007667)) (node (node (lf 117108525670547) (lf 16644333688) (lf 117108525670547) (lf 117108525670547)) (lf 12685058197) (lf 68725718556749) (lf 9335178535360133824700)) (node (node (lf 51131384569877) (lf 138552827412566) (lf 51131384569877) (lf 51131384569877)) (lf 1614019) (lf 123710025212065) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (lf 125906229436549) (lf 6376005711) (lf 139104396091621)) (node (node (lf 113809185431687) (lf 117658213859356) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 1531274456545656852) (lf 1859763)) (node (node (lf 47830836371463) (lf 12080144436) (lf 47830836371463) (lf 47830836371463)) (lf 12819341499) (lf 123709890863261) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 136354877866086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125907840311429) (lf 15504023779) (lf 3424567))) (node (node (node (lf 7231862348606289805445) (lf 3506547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035923583082487970) (lf 16040845519) (lf 7449927759)) (node (node (lf 7674566190327676371080) (lf 117658348077086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288670225) (lf 122609976533143) (lf 3080313)) (node (node (lf 1319061) (lf 15033172035) (lf 1319061) (lf 1319061)) (lf 4094009373) (lf 6510338135) (lf 3211535)) (node (lf 8191075032088930599054) (lf 127008023044231) (lf 9003074083391570215076) (lf 3547567))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 132505178595473) (lf 7584194609)) (node (node (lf 7748434236364146507923) (lf 14227767331) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 14967070931) (lf 68727732019293)) (node (node (lf 120407194820755) (lf 117661971955796) (lf 120407194820755) (lf 120407194820755)) (lf 1135011022027194524) (lf 122609976598687) (lf 3326235)) (node (lf 10805829789) (lf 745551) (lf 7584145509) (lf 3178833)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440993) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078370853) (lf 14027432133) (lf 1941739)) (node (node (lf 95118293082253) (lf 15771762704) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 14295916691) (lf 2056437)) (node (node (lf 14295474325) (lf 11274838056) (lf 14295474325) (lf 14295474325)) (lf 20804157478) (lf 105181121531399715726917660) (lf 25636585582)) (node (node (lf 88521223397517) (lf 15772418144) (lf 88521223397517) (lf 88521223397517)) (lf 1613893) (lf 141302345474257) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 7449731143) (lf 139104396091565)) (node (node (lf 113810124955783) (lf 10469859356) (lf 113810124955783) (lf 113810124955783)) (lf 11745419407) (lf 1098999269653364884) (lf 16712114389)) (node (node (lf 10671546515) (lf 123157382692916) (lf 10671546515) (lf 10671546515)) (lf 16845889723) (lf 139103053717661) (lf 3252619)) (node (node (lf 10551681742394114621454) (lf 16643981419) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 56630687948871) (lf 7315693637) (lf 3359035))) (node (node (node (lf 4764917767) (lf 3408249) (lf 4764917767) (lf 4764917767)) (lf 2751782949) (lf 1712209) (lf 132507192058063)) (node (node (lf 7674638256168252833928) (lf 10604077086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494582086001678942224) (lf 1108003719927611542) (lf 2056315)) (node (node (lf 1269787) (lf 15435874371) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 6376087639) (lf 3490067)) (node (lf 8191210140077751713934) (lf 14027382921) (lf 7449927719) (lf 3293509))) (node (node (node (lf 9731907719) (lf 3408255) (lf 9731907719) (lf 9731907719)) (lf 1925295) (lf 132506252353741) (lf 141303419363537)) (node (node (lf 46732801122323) (lf 15033172003) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 16846119067) (lf 14020088513050138345532)) (node (node (lf 981871590655615122) (lf 14227955796) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094042145) (lf 1008928926440472734) (lf 3490079)) (node (lf 15100813471) (lf 1679555) (lf 7584145449) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 15906480325) (lf 1941613)) (node (node (lf 112711552966797) (lf 86871887822876) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 8043744303020015894674) (lf 2056439)) (node (node (lf 117108525670533) (lf 123156577386536) (lf 117108525670533) (lf 117108525670533)) (lf 1482921) (lf 123709890977949) (lf 141304224751857)) (node (node (lf 103914386186381) (lf 126459138850916) (lf 103914386186381) (lf 103914386186381)) (lf 14295867589) (lf 1153045214564942032) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3260783) (lf 11074084997) (lf 11074084997)) (lf 6912598055) (lf 100949364644900102929432590) (lf 130307497500845)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 1761367) (lf 16980549813)) (node (node (lf 14429642887) (lf 15772057652) (lf 14429642887) (lf 14429642887)) (lf 1548349) (lf 9298167940976811278492) (lf 3326211)) (node (node (lf 88521357615255) (lf 136355548954736) (lf 88521357615255) (lf 88521357615255)) (lf 15503843527) (lf 13134568224772871192612) (lf 3277117))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (lf 11879653543) (lf 53331750395921) (lf 1080995317913796814)) (node (node (lf 10134659219) (lf 138549069316126) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 6376104027) (lf 1007707)) (node (node (lf 10404369013426501156891) (lf 1597547) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100906021021) (lf 6375989279) (lf 3326229)) (node (lf 2214846481) (lf 114362498449544) (lf 127008828350631) (lf 3342663))) (node (node (node (lf 9731907717) (lf 85771570872336) (lf 9731907717) (lf 9731907717)) (lf 3288703013) (lf 15101206673) (lf 1153054011731837136)) (node (node (lf 46732801122309) (lf 15435874339) (lf 46732801122309) (lf 46732801122309)) (lf 33538661834773) (lf 53332555816989) (lf 141304224653533)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 175925887369248) (lf 53332690051105) (lf 3309861)) (node (lf 123705863938193) (lf 1794255) (lf 8120999977) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 125905692598437) (lf 15906480269) (lf 68726792429645)) (node (node (lf 17043571204103) (lf 98966515908636) (lf 17043571204103) (lf 17043571204103)) (lf 7449468967) (lf 1531274456545771588) (lf 2056419)) (node (node (lf 1237015) (lf 15771959336) (lf 1237015) (lf 1237015)) (lf 16644473000) (lf 123709890928845) (lf 141304157634800)) (node (node (lf 6936696433977169445004) (lf 138553766936676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 14295801989) (lf 1153045214564843680) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 14027448463) (lf 1957999)) (node (node (lf 114908697059465) (lf 98966650126366) (lf 114908697059465) (lf 114908697059465)) (lf 7583703087) (lf 1540282755446259734) (lf 16712130791)) (node (node (lf 1237141) (lf 14227767363) (lf 1237141) (lf 1237141)) (lf 68723570860085) (lf 53332690034775) (lf 3514795)) (node (lf 122606218076303) (lf 15503777927) (lf 1099008066820260036) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (lf 483373) (lf 16174948559) (lf 62129856946225)) (node (node (lf 12013723795) (lf 12080930868) (lf 12013723795) (lf 12013723795)) (lf 797232803100295312) (lf 14967087323) (lf 16980598971)) (node (node (lf 120407194837147) (lf 16643981379) (lf 120407194837147) (lf 120407194837147)) (lf 139100905906333) (lf 123710025162959) (lf 3293463)) (node (lf 53328528777233) (lf 647245) (lf 1071983720075411622) (lf 3260747))) (node (node (node (lf 11342520453) (lf 98965710602256) (lf 11342520453) (lf 11342520453)) (lf 7315365933) (lf 1728595) (lf 1153054011731607728)) (node (node (lf 10537312403) (lf 1925283) (lf 10537312403) (lf 10537312403)) (lf 1387137825643986964) (lf 68725987057749) (lf 9445872513900345131228)) (node (node (lf 51131384569883) (lf 14362173526) (lf 51131384569883) (lf 51131384569883)) (lf 565315) (lf 1585320401457250336) (lf 3375401)) (node (lf 319523) (lf 1053962173398220994) (lf 1621361843396968488) (lf 3539287))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (lf 1466531) (lf 6241755205) (lf 909419)) (node (node (lf 9887797121270329483268) (lf 123154966773776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 102157552558725185994768402) (lf 679987)) (node (node (lf 117110136283283) (lf 16912449571) (lf 117110136283283) (lf 117110136283283)) (lf 12148056213) (lf 51132995575837) (lf 9445872510601273245884)) (node (node (lf 85837127537679366701088780) (lf 125359358771296) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1630403) (lf 141302345490641) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (lf 6641602578041397330052) (lf 7449747535) (lf 132507057823949)) (node (node (lf 96217938927759) (lf 123155772080156) (lf 96217938927759) (lf 96217938927759)) (lf 11879702671) (lf 121510330671253) (lf 9224480056518695862450)) (node (node (lf 5838725143) (lf 13087703092) (lf 5838725143) (lf 5838725143)) (lf 12685107355) (lf 139103322218653) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 138553901154406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 125908377182341) (lf 8634112179769926238370) (lf 3473719))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (lf 1035923583015338118) (lf 14966972559) (lf 7449927727)) (node (node (lf 7674638247921714299016) (lf 123155906297886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703081) (lf 1108007568553951430) (lf 17249018103)) (node (node (lf 1220745) (lf 15033983072) (lf 1220745) (lf 1220745)) (lf 8389107757) (lf 53332690001951) (lf 3244303)) (node (lf 8191210140627843104918) (lf 8486466157489704943750) (lf 1099008066820014244) (lf 3178821))) (node (node (node (lf 22541129293831) (lf 3539325) (lf 22541129293831) (lf 22541129293831)) (lf 1925293) (lf 15101206733) (lf 13577312605488510795824)) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 16846151899) (lf 1711436586065690716)) (node (node (lf 120409073901723) (lf 123159530176596) (lf 120409073901723) (lf 120409073901723)) (lf 12819316910) (lf 1008928926708973774) (lf 3440925)) (node (lf 88521357631633) (lf 745539) (lf 8121016421) (lf 3293521)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 14832771277) (lf 1958123)) (node (node (lf 112710479126669) (lf 131951059927056) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 14698602707) (lf 2007267)) (node (node (lf 12147925125) (lf 13087604776) (lf 12147925125) (lf 12147925125)) (lf 20804157462) (lf 105181121517887267174711324) (lf 25636585566)) (node (node (lf 103914654638235) (lf 131956428636256) (lf 103914654638235) (lf 103914654638235)) (lf 55531042086981) (lf 123709890896033) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (lf 3154452519) (lf 5302181903) (lf 132507057627309)) (node (node (lf 113811198828687) (lf 15771861020) (lf 113811198828687) (lf 113811198828687)) (lf 16040452263) (lf 1098995421161226388) (lf 16712114357)) (node (node (lf 14429642899) (lf 125356405981236) (lf 14429642899) (lf 14429642899)) (lf 12550824091) (lf 139103053652125) (lf 3260675)) (node (node (lf 10551960966121102983190) (lf 16644923512) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 56630687883271) (lf 7315693605) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 62128917192783) (lf 132507192058031)) (node (node (lf 1543675923) (lf 15771877406) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 1108007568553853078) (lf 1024123)) (node (node (lf 32437673631771) (lf 15436636262) (lf 32437673631771) (lf 32437673631771)) (lf 95509714816837451367415836) (lf 6376087583) (lf 3178773)) (node (lf 1318945) (lf 14027366537) (lf 6912794663) (lf 3162439))) (node (node (node (lf 11342520455) (lf 3441023) (lf 11342520455) (lf 11342520455)) (lf 1532067) (lf 123709085556881) (lf 141303419363505)) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (lf 12550824083) (lf 9224371956933029675162) (lf 1711436585126035516)) (node (node (lf 981886983952629915) (lf 15772319828) (lf 981886983952629915) (lf 981886983952629915)) (lf 175925887369248) (lf 1004422578034032798) (lf 3522847)) (node (lf 123705863954577) (lf 1794253) (lf 8121016361) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 13758931085) (lf 68727060930661)) (node (node (lf 918828891648401540) (lf 10469269532) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719375) (lf 1744981) (lf 2023651)) (node (node (lf 117110136348821) (lf 125355600674856) (lf 117110136348821) (lf 117110136348821)) (lf 16711590057) (lf 139103053766869) (lf 141304224751841)) (node (node (lf 103914654638229) (lf 15772450916) (lf 103914654638229) (lf 103914654638229)) (lf 15369609413) (lf 1013431976714698912) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (lf 6912532487) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 18143082831881) (lf 10603487262) (lf 18143082831881) (lf 18143082831881)) (lf 1450033) (lf 1540282755446358086) (lf 16443547861)) (node (node (lf 118208171532435) (lf 131953475846196) (lf 118208171532435) (lf 118208171532435)) (lf 4094124085) (lf 9298154428528259072156) (lf 3350935)) (node (node (lf 87421577519247) (lf 138554572243056) (lf 87421577519247) (lf 87421577519247)) (lf 13893165191) (lf 130307497681093) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (lf 11879653541) (lf 62128917192721) (lf 1080995317913600174)) (node (node (lf 10403094675) (lf 11274616867) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 6241869907) (lf 1007675)) (node (node (lf 10404369013426366930962) (lf 1925315) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103915996946589) (lf 105784551419033653416149022) (lf 3211543)) (node (lf 53328528793617) (lf 13289160840) (lf 131407143297191) (lf 3162443))) (node (node (node (lf 9731907717) (lf 86871082516496) (lf 9731907717) (lf 9731907717)) (lf 4094042157) (lf 16174948497) (lf 1153054011731837104)) (node (node (lf 10182836931262867980292) (lf 15436374118) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 33538661720085) (lf 68725718605909) (lf 141304224653501)) (node (node (lf 18143888236565) (lf 123159664394326) (lf 18143888236565) (lf 18143888236565)) (lf 21475229728) (lf 1585320401457348688) (lf 3211559)) (node (lf 15100813457) (lf 1925327) (lf 8121098281) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 125906229469349) (lf 8707854109071898083468) (lf 68726792429613)) (node (node (lf 9961593097067841052678) (lf 10469531676) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 7449468943) (lf 1531274456545771540) (lf 2056403)) (node (node (lf 2080563219) (lf 131952670539816) (lf 2080563219) (lf 2080563219)) (lf 4094124083) (lf 139103322218709) (lf 141304157634784)) (node (node (lf 8117288054694580748428) (lf 15435915366) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 15369543813) (lf 1153045214430625952) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 14966972615) (lf 7584211047)) (node (node (lf 114908697043081) (lf 10603749406) (lf 114908697043081) (lf 114908697043081)) (lf 3288703017) (lf 12617996332616565440534) (lf 16712130775)) (node (node (lf 1319063) (lf 14228676692) (lf 1319063) (lf 1319063)) (lf 4094074925) (lf 6510338139) (lf 3547567)) (node (lf 105014031999119) (lf 127008023109831) (lf 1099008066820260004) (lf 3473729))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 483375) (lf 14027448465) (lf 7584211025)) (node (node (lf 14161207443) (lf 548899) (lf 14161207443) (lf 14161207443)) (lf 1080961229026328744) (lf 14832853203) (lf 16846119099)) (node (node (lf 102814874558611) (lf 16644595832) (lf 102814874558611) (lf 102814874558611)) (lf 851282596235411612) (lf 123710025162911) (lf 3162395)) (node (lf 6509830173) (lf 630851) (lf 1108012517094375590) (lf 3293515))) (node (node (node (lf 11342585993) (lf 9664225296) (lf 11342585993) (lf 11342585993)) (lf 11879686309) (lf 5839167571) (lf 1153054011597390000)) (node (node (lf 12147925139) (lf 16107044899) (lf 12147925139) (lf 12147925139)) (lf 1387141674136010772) (lf 53332555767837) (lf 9445872513900345131196)) (node (node (lf 33537319477269) (lf 15772336214) (lf 33537319477269) (lf 33537319477269)) (lf 581699) (lf 1585320401323032608) (lf 3424553)) (node (lf 417827) (lf 1679437) (lf 1621361844068073512) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12da4ddc1d106e5 0x1c3a4dec3ad0a86 0x11fc25c49bf8d9e 0xa1c144819c9383) (w 0x1b9c341849c9387 0x271e341870e938b 0x15840e5805f0895 0x9ac15282a902e6)) (q (w 0x1c403d80209393 0x2076430881c9397 0x1c0a4e6c417012d 0x1fd2381c7070d1a) (w 0x21ac3d0470790d6 0x27462a589be939f 0x202c4e9c86110bd 0x105c20981a493ab))) (q (q (w 0x170434785c693af 0x984117830c8b83 0x1cb43b987890432 0x34392872b0e4e) (w 0x276631f870c8b8f 0xff404c80a5018d 0x62c06b816a814b 0x69c19381728317)) (q (w 0x1a1418749db833e 0x21bc3d489dd8e1e 0x1fe43fd873b0e7a 0x15842ad83fc93bf) (w 0x278e34384b893c3 0x12ae25986910955 0xc3a259c69f0959 0x279e09389e585c6)))) (q (q (q (w 0x127a4f4c2ef06cd 0x21ac43449eb88fe 0x1c3c4f7c85d13db 0x40c0ce49f18dd6) (w 0x4c401049f382b2 0x49c25d49f5825a 0x12e24fcc47f13ef 0x11fc093855313be)) (q (w 0x132434c84ce93f7 0x133e2ae83b30993 0x4644fec39d095d 0x91e155824693ff) (w 0x28063a088690e21 0x24dc49d8625125d 0x25d431289689407 0x1a5437e4a0592e2))) (q (q (w 0x21a4435884a940f 0x12b2505c6c51413 0xc644b94a0d8226 0x28043dc4a0f941a) (w 0x1faa509c36f1423 0x285e3fa8a1590d6 0x1d9e3cd88510ecd 0x1f6250cc8610f75)) (q (w 0x11cc2ca4a1b90b6 0x287e4358808943b 0x288e2be8a2190d2 0x11fc25b8a170941) (w 0x1d044208688944b 0x289e35486ca9083 0x2482514c6ad0d95 0x52a515c3150632))))) (q (q (q (q (w 0x21a43874a2d83da 0x1e6a517c7b90e82 0x202c2bd4a3190a2 0x28d61dd80629467) (w 0x1fb251bc9cf0f2d 0x28ee4058a3990c2 0x1b1251ec6250b79 0x1fd251fc73b109e)) (q (w 0x202250fc4b7143e 0x1d043cb4a019402 0x290e1dc85de9483 0x1f04522c811101d) (w 0xdd4524c57d148f 0x293650c87989497 0xdd2527c3b90999 0x1b3c3854a518f76))) (q (q (w 0x295642887ee94a7 0x1fc439e879d05f9 0x29662af84ca94af 0x296e25b86830e15) (w 0x1c3a406ca3f1019 0xe542544a5d9446 0x2986367870c94bf 0x28ac485831b1271)) (q (w 0x283635d8a0c94c7 0x86c10f899704e5 0xeec264421b8406 0x299e43587b894cb) (w 0x29a639c884d0d89 0x28fc3de4a6b8fda 0x261a537c37714db 0x11cc1ec4a718bce)))) (q (q (q (w 0x1d043dc837694e7 0x273c3dc4a7590d2 0x29e61bb830d14ef 0xbfa53dc1e50385) (w 0x29f61b787bd1462 0x29fe459831b1135 0x2a0644e81131145 0x1e62541c7570255)) (q (w 0x29a617182fd14d2 0x12aa14dc29b0619 0x7940e24a85872a 0x2a26239859e950f) (w 0x242a545c2e305f9 0x24ea546c9110226 0x25ca547c6af0d52 0x1c0a548c9390226))) (q (q (w 0x1ccc3ae4a938c4a 0x1aa435989728e67 0x1c0c3598a048ebb 0x1acc4944a958e02) (w 0x20342be4a978d6a 0x1e3440387de9533 0x24e254dc26107d2 0x296a54ec6b50d52)) (q (w 0x82217c42f0866 0x1cdc3c74a5b8776 0x271c251478f84c2 0x2a8634884cc953f) (w 0x2a8e3cc88611099 0x12da552c4890959 0x1ad43804aa7938e 0xeac25b4aa986b6)))))) (q (q (q (q (q (w 0x2ab636e82729557 0x26fa557ca4906ed 0x24aa558c57b1442 0x52a559c913062a) (w 0x21243ac4ab583ca 0x42c08689288eb3 0x18fc3884a819502 0x14b435984ac956f)) (q (w 0x2aee0f288ba9573 0x2af61eb840d07b1 0x8255fc8610f31 0x1c024afc90512be) (w 0x18ac3814ac18d22 0x1e72562c52f1587 0x1282563c7f11022 0x2b2e1718ac994ae))) (q (q (w 0x21a2566c3bb0999 0x29d43884acf94ce 0x2b4e40887f095a3 0x1c0252dc38714b5) (w 0x7944634ad58b16 0x21444274ad783e6 0x213256dc7bd15b3 0x2b7636284a11472)) (q (w 0x15645324adf88fe 0x2b8e0f9814a95c3 0x1c3a572c55f0991 0x189433a4ae78daa) (w 0x1c3a574c71908e6 0x1b6c2774aeb8d0a 0x2bbe291859495db 0x982578c6870941)))) (q (q (q (w 0x149c2cf478d8f1a 0x2bd6220865895e7 0xff257bc4150ce9 0x10fc57cc4dd0826) (w 0x13ba57dc59d0b3e 0x1c4257ec49302c2 0x271c25c4aff8c7a 0x22e446080209603)) (q (w 0x4cc09a812f1183 0x250c4fa88c49607 0x230a581cb0311d6 0x27d649f88e713ea) (w 0x218a582ca7706e5 0x21444314b079462 0x2c1e58386ea9613 0x1ce4585c7bb06e5))) (q (q (w 0x2c3e17d8b0d8f32 0x140c3754b1185c6 0x2c561a08b109627 0x12aa58bc52b1509) (w 0x272c1ca83db081e 0x272e245848d07fa 0x145c31d86790e41 0xe541cd83c907fa)) (q (w 0xe1c4e584af095a 0x44408080209397 0x272e1c389cb1633 0x229458dc1df1629) (w 0x39c18c892b0212 0x2c7e52682fa963b 0x229446283411376 0x8406b80fd0386))))) (q (q (q (q (w 0x39c09e8145163a 0xab418c892b05c6 0x81418d82430556 0x2c86040814a963b) (w 0x7840ec88851606 0xb1c53c4b23839e 0x25e253cc7151302 0x82c10886150b7e)) (q (w 0x1e6442f82f90dde 0xd0c1b987bb0e72 0xb8c53c898509fa 0x2c9604480c294f3) (w 0x1cec36788630dd5 0xb8c1a182f90f36 0x24ac18d89130422 0x13f435589790d5e))) (q (q (w 0x1ab44b286a9130a 0x2ca636786ea964f 0x2cae15b81cf06f1 0x12b2596c6cf0dd1) (w 0x2be658c84af15f2 0x9b413584e70dc1 0x2c664e7885c89cf 0x2be62448af90995)) (q (w 0x1b3c3758b190619 0x24a2598c343165f 0x14ec3874b338632 0x27c636789f0966b) (w 0xc3259bc7b906e5 0x2ce61718b05960a 0xdcc59dca1910bd 0x2cc61718b30967b)))) (q (q (q (w 0x70c21f84e90acd 0x1cfc3fe4b3f8396 0x272a5a0c7ab097e 0x175c0308205076a) (w 0x2d0e58f83789397 0x1a9a5a2c39b0b85 0x1cfc4334b478dbe 0x2c1c17c4b498dd6)) (q (w 0x2d362a284b69697 0xbea5a7c7410fea 0x286c4184b518d0e 0x2a9a5a9c64b07d2) (w 0x1cec39e886f0ff6 0x151418687a50f52 0x2d5e42887f896ab 0x1c3c25b8b5990de))) (q (q (w 0x2d54342868716b7 0x7641bb4b558a8a 0x21bc42887a496bb 0x2d7e387830d0f4b) (w 0x16f42e1828b0c71 0x2d8e1ac827296c3 0x2d8a3bfc8510efd 0x2754375485186a6)) (q (w 0x2d9617182f896c7 0x1faa5b3c8490fb5 0x146c2774b69969e 0x18c42de4b6b82ba) (w 0xbbc36e86a696db 0x2dc6171830c96df 0xd761aa835d04e5 0x152c52e4b73834e))))))) (q (q (q (q (q (q (w 0x714195836694bb 0x1cdc39a4b758396 0x1cde17680e48e6b 0x2dde4388a450aed) (w 0x16f25bcc9d10a96 0x1fea5bdc49d071a 0x2df63d487fb9022 0x26fa5bfc4eb0d4d)) (q (w 0x12dc3fc873b10de 0x1b3c37347f988fe 0x2e0e079849e9703 0x1af43654b8589fe) (w 0x1b3c2a58b5e970f 0x2e2e42e86ea9713 0x2e362bc8a4706e5 0x1b2a50fca1f0af1))) (q (q (w 0x11fc25b4b8f8d56 0x2cf659e86ea9723 0x1d063a087a116e1 0x15e23d0c3b91255) (w 0xa1433a4b6396c6 0x2e4e33a863b0cfa 0x2e5615182550485 0xc425cbcb3b0dd1)) (q (w 0x2e6e25e8b9996fa 0x1ba25cec61b0dd1 0x17cc4b84b9f8cba 0x2e8e22b857c9743) (w 0x127a5d2ca5510c5 0x218c3f886eb0d06 0x1e6c3ce873b0e7a 0x1cb4395800c8f37)))) (q (q (q (w 0x1cec3f7849e8e57 0x1bac17d88630d0e 0x1aac2de472d8f36 0x11fc5b4849e8e77) (w 0x19f4208863a8fdf 0x16b437347f18cee 0x152c4624b69893a 0x10243734ba78a8a)) (q (w 0x2eae07384a49753 0x1eaa3c1c73f0f05 0x8f413947ab8e7e 0x1cfe39f879e975b) (w 0x1e7e105838d0b85 0x1e6e342879b05f5 0x1b9a3c4c78904c1 0xfa25d7c49f0d06))) (q (q (w 0xd4413947db8fb6 0x1a0c375435186ae 0x1ce43f6885f093a 0x20ee41e883a9763) (w 0x2dba5d9c6a10615 0x3841784b6f8922 0x2ede575830c976b 0x16fa5dcc089034d)) (q (w 0xe342504bbb8c66 0x2efe27d849c977b 0x1c9639387250019 0x1aac54782111339) (w 0x2f0627f87ee8e4f 0x1e5a5e1c5f31339 0x20f43c04bc58e0e 0x2f1e23f8b4c8f03))))) (q (q (q (q (w 0x12ea5e4c4ff0af1 0x17cc4db4bcb9732 0x1fe62a287f8979b 0xd241b94bcf8756) (w 0x1ce442f8b2897a3 0xdcc5eac7bb17a7 0x2f661c6849c97af 0x287a5edcb551255)) (q (w 0x8145ca4bdd8a8a 0x1fb650c87ec972b 0x2e1a50cca670fe9 0x13c42564a678d52) (w 0x2d544894bdf81ce 0x2f8e1d385c297c3 0x1cf440785450af1 0x203e5a487c28e7b))) (q (q (w 0x6825a4c53b0995 0x1a143754be582b2 0x1e6442f8be785f6 0x21643af47398e72) (w 0x1e662a289128ebf 0x2f5a42fc15901c9 0x1b3c3764be98692 0x21943ce8be68ddb)) (q (w 0xddc523857e90cb 0xc645aa87a097d7 0x2f6a3d0c3ab045a 0x77c5ee4bdb8632) (w 0x2f060798bc097db 0x2d7a5f7c0750189 0x21ac3be4bf185c6 0x2e865d089688efb)))) (q (q (q (w 0x12b25f9c07f0195 0x29e44b24bf58a5a 0x2c925fbc1cf16aa 0x2c8c452888500f6) (w 0x29e458e81df03c2 0x17541c3822d12ca 0x272c15683b90f42 0x90c1368b9504c6)) (q (w 0x1b2c03082050636 0x68253cc6bd0ae2 0x2d5453c4b1d82ba 0x17541d58be117ee) (w 0x9b45ca82631396 0x18410282430ae2 0xee435e86cb0636 0x2c7a3d0c22d0f42))) (q (q (w 0x38c3534a7981e6 0x1fc45e64b1f82e2 0x2e54121892304c6 0x175c03082050636) (w 0x1aa4355899d1366 0x4741884b238f42 0x1e843648b22964b 0x2c8e1718b888f43)) (q (w 0x2cc2586cb0d05f1 0x1e84598c4fd045a 0x1b3c1168bf0979b 0x2c7e3708b1e97c3) (w 0x79458f84ed16fd 0xc6c1214b1f976a 0x1e825f8c26d16ff 0x12242654be197c2)))))) (q (q (q (q (q (w 0x2be25fbc96f12fe 0x73257cc387077e 0x2be44628b3f163e 0x90c13582ad0556) (w 0x18435e82050636 0x1e8437185710baa 0x72c0e78b048bab 0xb8c15682ab0686)) (q (w 0x1754461831b0486 0x2f8429d854517ee 0x1af4102822d179a 0x1b2417987a100c2) (w 0xb8c2a28b9a8bab 0x8b4461813312ca 0x272a57cc11d0756 0xc6c5ca824304c6))) (q (q (w 0x1b242b88061040a 0xcc419786a69397 0x272c5988af8963f 0x8145f885d50f42) (w 0x8b459145d580c2 0x1a9a2eac5d50f42 0x286c40244e789ce 0x2245f7480587d2)) (q (w 0x286e19383609397 0x17541d5822d17b5 0xb6c5f945d58772 0xd8c132836495f3) (w 0x1841028b7e86c7 0x1aac3f88ba086cb 0x244451486e30d96 0xee459347f19452)))) (q (q (q (w 0x1fc41d586cb0ff2 0x98c13682a3047a 0x1af42eb85d506ca 0x29dc18943658f42) (w 0x157c2cb45d586ee 0x1e865d2849c8baf 0xdca3f8c489095d 0x154c3874b23839e)) (q (w 0xd34284872c964f 0x2dfe5d286ea9663 0x27aa5cdc2ad0165 0x2dfc24f4ba18a12) (w 0x2e963678b7f8a12 0x1c2a5e6c0a70195 0x142424f4bdb8c7e 0x53c0a88a9a97c3))) (q (q (w 0x1af42d285de829f 0x2fbe2ae84c682a3 0x2fc62478559098d 0x1fd25f9c4910999) (w 0x285c24f477d8efa 0x110432b47f59382 0x2fe614481a697ef 0x2fee32286471535)) (q (w 0x26fa5fec4f10b29 0x1a1c25f4bff8aa6 0x70c2ad81709803 0x3016233859e9807) (w 0x29044344c078a46 0x21a650a88689483 0x249c49a89e11179 0x28562af859c93c3))))) (q (q (q (q (w 0x3026230855d0b39 0x1662605c5250b3d 0x1ba2606c5590a2a 0x154c46a4c0f8c2e) (w 0x2b1c2514c11930a 0x1bac584884e9827 0x2c26383884a909f 0x270260ac15b0665)) (q (w 0x18f42ec4b5996b2 0x30660ad81a0982f 0x2ffa60dc6250dfd 0x2d66093855316b2) (w 0x39c0858be11165 0x307e02b85de983b 0x12ba610c53b0395 0x1b042f14c238226))) (q (q (w 0x1aec2448c22984b 0x30a6208859e984f 0x262615c4730cf9 0x1cd40064c2d883a) (w 0x30be2ac84c88e6b 0x30c62d286c10bbd 0x30ce2fb85f51331 0x284a61ac0a30195)) (q (w 0xef41ec4a138c7e 0x21c43fd84be986f 0x284e1638a129873 0x30ee16382c5111d) (w 0x3323e1c7c50f85 0xec0d34c3d88f2 0x310613f82de987f 0x26da621c0a90895)))) (q (q (q (w 0x2e92164c8930592 0x147c2564c4588fe 0x189c1cb85bc988f 0x312e29d85989893) (w 0x269260bc3ab182d 0x16942ec4c4d8bda 0x1fd623f87f4989f 0x2e92628c037095d)) (q (w 0x1f143b74ba581e6 0x314e2788c4a8edf 0xf4a62ac3bd14e5 0xd244554c578756) (w 0x2d9c3e44c59934e 0x2ffa3e4c39307d2 0x49c46a4a7594ea 0x1bf434e85c496cf))) (q (q (w 0xec144822898b7 0x273601e89cc98bb 0x31725cdc0591735 0x8141224c5d8406) (w 0xbc610382f0848b 0x1962370c6130dc1 0x183c32a46598c1e 0xf1e1c383c68cab)) (q (w 0x12522d3c38b0b4d 0xe141d444958712 0x90e10282428753 0x18da32bc60f0cad) (w 0x183431c46378c1a 0x18ee306863a8c73 0x89a114c2030451 0x80c11542278406)))))))) (q (q (q (q (q (q (q (w 0x91e10282468457 0x28a257ac60f15e9 0x1aa43934c5f8d7e 0x2ed61978bb48e4f) (w 0x188a5fbc60f17ed 0x181431046238c0a 0x8e60fe82388c43 0xe4a243c381090d)) (q (w 0xdfc1d8439386fa 0x192e303864a8763 0x8622d1c6090b45 0x1adc5a2421983f6) (w 0x2eee3588bba968b 0x2f8a4e5c1f11395 0x1aec6114be38d6e 0x318609383129847))) (q (q (w 0x2bea62dc6b118b5 0x1b8c54a4afb870a 0x2cc60798b30952b 0x2fea217c551085d) (w 0xa9c4e44bfb8c0e 0x29600d80a49393 0x322e3c1fb0b8d 0x1ca400647318e62)) (q (w 0x36397800c8e53 0x34a397c74b01a5 0x1e1413040d38e9a 0x1d363c382608e97) (w 0xa82130c78b04c1 0x1eb419142a18f22 0x1e1e3d783228f0b 0xc8a3c5c7b10645)))) (q (q (q (w 0x1f5c1f443238f66 0x1eb63ec83e88f23 0xfa23d7c7dd07d1 0x1f841f447b18fbe) (w 0x10d63f1843487d3 0x168a243c7e9090d 0x206c2d147b3902e 0x1f6640a85a28faf)) (q (w 0x1a222d1c8190b45 0x211c34447dd9086 0x1a2642286888fbf 0x1e123b5c86b0ed5) (w 0x21ac21a478590d6 0x1cbe430872e886b 0x1f723c3c8610f0d 0x20f43a447dd90c2))) (q (q (w 0xa8641e82a08e93 0x34a3b6c8110ed9 0x1f143b440d39022 0xc8e3e283228ed3) (w 0x1d2a3e2c8590f9d 0x21643c8474b90b2 0x121e42c84868f23 0x1d32394c85b0e51)) (q (w 0x216c3d6474d90b6 0x1f3e42d87d88f5b 0x1de23a8c8490ea1 0x21243e947799092) (w 0x1f6642488248fa7 0x20d23d9c8490f65 0x20dc3e547e1906e 0x3641b800c8f97))))) (q (q (q (q (w 0x1eba130c83704c1 0x201c3a147af906e 0x1d4e40387528e87 0x1f9a3e6c8070f99) (w 0x201c39847e3900e 0x1ec640387b08e63 0x1d523b2c7b70ec9 0x1edc3b847558f6e)) (q (w 0x1ede4ab80208ee3 0x821f9c3f30041 0xe1401043898712 0x1f9e4aa8020870b) (w 0x821bdc37b0041 0xe2c0104387870e 0xfb61f680208717 0x821fcc3f90041))) (q (q (w 0x252c01047e9921e 0x204649f8020900f 0x8240ac9630041 0x250c010481792b6) (w 0x206e4a780209033 0x82412c9470041 0x22040104835924e 0x864508020906f)) (q (w 0xff200fc01f07f9 0x541fe483d91c6 0x6e00d83fc802b 0x1eda1fec8fd1079) (w 0x8242d347b791fa 0x20f61038bb48b4f 0xdea3f3c8fb0fcd 0x8241c5437b91c2)))) (q (q (q (w 0x1f5e10087d68717 0x1f3a2d1c2010b45 0x8043d947cf8402 0x1fa646c87e88f67) (w 0x2042403c8f3100d 0x242440a481191ce 0x205e4808816902b 0x206a40cc8eb1031)) (q (w 0x23bc412481b91ee 0x20d646e8834904b 0x8241bc879106d 0x76452e40219132) (w 0x211600b89c89087 0xdba052c00f0149 0x3152423c9e714ee 0xe741c4484980e2))) (q (q (w 0x147c25684ab091a 0xd0c45a48598d66 0xe6c1ed485b8682 0x257a435c47310c3) (w 0x26bc00a801b003e 0x11cc1cf83da90f3 0x2286093830e9103 0x21cc471c7ab061d)) (q (w 0x49c1718bff11f7 0x1b7416b835e921f 0x189438186fd0cfe 0xa3c38049278d62) (w 0x2b6c1b9493f8c6e 0x4443f449438d8a 0xd044a149478202 0x24dc31f89309297)))))) (q (q (q (q (q (w 0x24dc2f8892e929f 0x26742f889b692ab 0x25a42f8897092af 0x179c2f889a292b7) (w 0xd0c1a4889c92c7 0x24fe49f86fc9393 0xe1252ec4610b29 0x2b6e2558a0d091a)) (q (w 0x2702423c341108d 0x29b44dd4bb593be 0x18f43864c638692 0x28e457882fa98cb) (w 0xa145564af1957e 0x1cb2556c7030e02 0x14fc573472d8f36 0x113c22983e88f37))) (q (q (w 0x319e34f84cc95cf 0x15e2331c6630e21 0x1b3438045418a82 0x31a62bb870f09e2) (w 0x2daa635c2c706f1 0x2dae36d8563091e 0x31b6248813701c9 0x31be081815905da)) (q (w 0x1e6c510ca210af1 0xc3a638c4f30a7e 0x17cc4cd4c7385d6 0x14fc2bc4c758bee) (w 0x1506279854098ef 0x28e44f689c7093d 0x31e62bc880b1012 0x1ed263dc6dd0e01)))) (q (q (q (w 0x31da130c34f04c2 0x105c04c434f89ea 0x1ed608b84ac89eb 0x31de26586cd1669) (w 0xdea63ec54b0e21 0xf4a63fc1070232 0x14a452f4c81876e 0x15942b188789907)) (q (w 0x321e342830c990b 0x332644c2310621 0x30d2645c08900ee 0x117c0664c3580da) (w 0x32360448077002a 0x6ba647c13914c9 0x27b44ee4c918ede 0x204c40487ab13bb))) (q (q (w 0x26c264ac57b1927 0x325e302860b0dd2 0x1b9a64cc6cf181d 0x4e45664c9b8c16) (w 0x327617487dc959b 0x1baa64fc5650991 0x30d44af4ca18da6 0x274c5c04c359916)) (q (w 0x27fe35d89fe9947 0x257a652c6171701 0x1c32653c1370272 0xdf424e4ca98532) (w 0xa643884cab8702 0xa546438ca8995b 0x32be3a58792990f 0x1f9622c87910fc9))))) (q (q (q (q (w 0x32c636083b9098d 0x326a311c2790c45 0x9dc3774c9b8c0a 0x328619d8ca09967) (w 0x126426b80d1090d 0xc2c3508700890f 0x188c3c7882e89af 0x181c38546238c0a)) (q (w 0x1b5c387482f8c16 0x135e35a84d6996b 0x176265bc6bb12e9 0x12243da4cb98772) (w 0x16ac4204cbb8d76 0x10c1c245ab8dca 0x29142a585788dcb 0x6c4034cbd90aa))) (q (q (w 0x32ca65fc015003e 0x12245274cb384f2 0x32de35a8cb69983 0x1b92661c0e70341) (w 0xb6433d46e58406 0x331e36b870c998b 0x332625784130a69 0x224a662c63d1989)) (q (w 0xe1a665c8750a5a 0x10144e24ccd803e 0x20b431044058802 0x20e43254ccf8f62) (w 0xae415f878c9073 0x5400d881899a3 0x25e2669c97f003e 0x79c61a4cd58bea)))) (q (q (q (w 0x2886510870e986b 0xdca66bc7c306e5 0x21cc3874cd9945e 0x337665a8a9a99b7) (w 0x21e2240c4810939 0x1c1266fc52f0a36 0x32142644ce18dba 0x273c4ee4ce3994e)) (q (w 0xddc672c7b913bb 0x33a636d887899cf 0x9ca658c4891961 0x1b742ef85d9055e) (w 0x1c0c380862d0d3a 0x33b61dc83d899d7 0x33be22e846910f1 0x1bfa678c5e91349))) (q (q (w 0x274c5b44cf38dba 0x1b3c5b14b699472 0x33de00d86e499eb 0x2cf628183491679) (w 0x1ec25cbcb9706e5 0x2eda67cc5490a7e 0x21cc3884bb793da 0x33f6523857899f7)) (q (w 0x177a67fc4fd0af1 0x3332680c4d10d46 0x205a666c3b30776 0x340e4d5801f0036) (w 0xc3a682c2c719cd 0xe1a683c7b9139e 0x12244ff4d09820e 0x34361cc83da9a17))))))) (q (q (q (q (q (q (w 0x17a44d14d0f88d6 0x344e1dc84c89a23 0x34561d98565098d 0xf5a68bc45f07b1) (w 0x90a68ccabd0752 0x346e2ef85d9055e 0x22c2687c0771a1d 0x347e4548d1d8be6)) (q (w 0x34861ec8abd08f5 0x3484691c43907b1 0x169e30885a69a43 0x34961ec803707a1) (w 0x3442693c3a907a1 0x17cc4d14d298be6 0x34b62a58ad09a57 0x127a697c2330ba9))) (q (q (w 0x34c62bc8a3b9476 0xf4a699c05307a5 0x1de03b839908d6 0xe225dfca39177d) (w 0x17cc4c04d358922 0x34e62f4897a9a6f 0x195a69dc4a70615 0xaec1bb4d3d8876)) (q (w 0x3506655893c9a7f 0x20b26a1c20b04b1 0x1f3631083930f9a 0x9f624f827d005a) (w 0x28e430e838f1389 0x32bc16649c593a6 0x351611a830c995f 0x1ba26a3ca6b1955)))) (q (q (q (w 0xfbc2994d498686 0xe6c11445338a72 0x352e09482388a73 0x32406580310131) (w 0x353e0ef8bc89a9b 0x3326a8c4550af5 0x116c2ce4d538132 0x2c26abc5611aab)) (q (w 0x2c60e381c50562 0x21b26acc3f50ab6 0x9ac1b54d5b8fba 0x66404c436986d2) (w 0x32c14180390836 0x10fc1e3436b818a 0x357e35684ae9abb 0x1fa26b0c0710fd1))) (q (q (w 0x2b526b1c12d0262 0x1c6437e4ad58b0a 0x359e28f84aa9acb 0x5c26b4c6250df9) (w 0x18542e04d6b864e 0x307e02a8c1e9adb 0x19fa6b7c6270b81 0x1c1c25c4d718c4e)) (q (w 0x15ea6bac8091ae7 0x152c45d49d593aa 0x35d66ba85789aef 0x35e648b85f1123d) (w 0x35ee281834d13e1 0x1fa26bec2cb06e9 0x1e642bc4d7f80ae 0xe226c0ca391016))))) (q (q (q (q (w 0x152c55b4d8380e2 0x14e61ce85389b0b 0x1f1e39287c70725 0x16fa6c3c5451229) (w 0x1fa26c4c6290446 0x176a6c5c0fd0212 0x15f21b2c5d906ca 0x16fa6c6c1d90a8e)) (q (w 0x169439d4d8f8b4a 0x364e24484cc9b23 0x1fa229cc5390955 0x35ca6cac119020e) (w 0x15f442188090d06 0x1af42d283649087 0x10be21784349ae7 0x12a221ac4890951))) (q (q (w 0x11cc33f4d978736 0x366e0be81ae9b33 0x36763678a0b0e19 0xc326cfc4730b39) (w 0x2c243624da183fe 0x368e2f889489613 0x25226d2ca6b0939 0x1b3c4b04da78bea)) (q (w 0x1b144e7884a9b53 0xb8c6d6c30f1b57 0x1aac2d286a69b5f 0x1db42a581ae9b63) (w 0x7641878db38f52 0xb8c17d4db5823a 0x36d409988be9b6f 0x13ac35f84cb029a)))) (q (q (q (w 0x1f726dac2e309d2 0x25843d18db98d9e 0x25142cc8717061e 0x132c08e813f1b6a) (w 0x13a427583830702 0x36d617186bf09c6 0x36ee25480410959 0x17b44ac4dbd8d5a)) (q (w 0x370618c89249b7f 0x7445f44db59b6a 0x13f46554be98a12 0x227c0ae88be9b87) (w 0x371e4ef84be9b8b 0x35c1bd4dc98aa6 0x1ab46de84ad1b97 0x277a6e6c4e309d6))) (q (q (w 0x2e7c3864dcf8a8a 0x21b442e8b9f86e2 0xd0c3ee88410f76 0x1b3c1c1838105c6) (w 0x25644b08dc11ba3 0x35ca6e9c71b0e2e 0x154c61c4dd58c7a 0xe041bf812717fe)) (q (w 0x375e0f685989873 0x14241a487a11651 0x30e445f815d113e 0x375a3d0c37d0702) (w 0x376e4a28dd98e2e 0x353a6eec37f178e 0x20246ed8ddf8a8a 0x57444f8ddd0e0e)))))) (q (q (q (q (q (w 0x16626edc4e309d2 0x73c0ec89450e2e 0x12fc3fe876f035e 0x376c45f81270aa6) (w 0xe041bf87a112c2 0x1e8627184e9029a 0x1e863d08dcd1279 0x25026e6c5091955)) (q (w 0xbea3d0cdb50f42 0x2d344a04db5958e 0x372e0888dca9bb7 0x2d3e3628b4f1095) (w 0x370a6eecdcb0959 0x36e44264de194d6 0xb8c1c183810d8a 0x378e42586c49b73))) (q (q (w 0x13a42cc4de59082 0xe742554de789c6 0x24326f5c1151bd3 0x19943114ded8bee) (w 0x9dc19b82f70b6a 0x2dc41bb8373052a 0x227c0ae88bf03b2 0x28e440e8b850942)) (q (w 0x215c42687c30f56 0x24f44a489250d8a 0xe0435986b10d6a 0xf7c1c1837d11be) (w 0x7c40d3466592c2 0xb2c19a887f0112 0xdec0ec837706e6 0x227c0ae8161117e)))) (q (q (q (w 0x350425084ff01ce 0x215c42687c31472 0xdf41c0893d0d8a 0x138c2758ddd09c6) (w 0xd0444f4def8cca 0x249408a82e305f6 0x39c06b8c7f06f6 0x37c60ef837298ff)) (q (w 0x37d63e18df38682 0x1c146fbc33506e5 0x7640ef8dc49bf3 0x37f65368df89bf7) (w 0x215c39f8c7f0959 0xb4412c4c7f8d8a 0xdec139807d047a 0x2534486816102c6))) (q (q (w 0x179c2fa820b113e 0x25246a085b509fe 0x18943168a39103a 0x1b146fe884d0c2a) (w 0x25646fd8c7f127a 0x254c47086651bde 0x13ac276838306fa 0x250a11ec96109c6)) (q (w 0x1c643808665866a 0xc2a63fc4e309da 0xd041108925021e 0x58c0b4889f06f6) (w 0x87c1854163865e 0x5ac49280d701c2 0x7bc44f81750682 0x21fc23a859703ea))))) (q (q (q (q (w 0xb1c165890d02c6 0x25246fb8a6f06e6 0x1b1442b87c30be2 0x31fc4ac84e309d2) (w 0x58e4b0823d128a 0x21fc0b4c4750b2d 0x57444f81db18ff 0x75463f4def917e)) (q (w 0x138c2748def039e 0x13ac6ee4c7f839e 0x76c6e24def89c6 0x31fc0b14dc583aa) (w 0x25620b1c23d128a 0x4742654c7f8be2 0x36ac450830f1282 0x13a417184eb117e))) (q (q (w 0x17c44ac87191bae 0x252449284e909c6 0x58c34586b10d6a 0x25744b0823d128a) (w 0x210459b41638f42 0xe042cb81cf0d9e 0x8f61a182e30706 0x1e844ae8db902c5)) (q (w 0x7cc23985969baf 0x213451c8dcd113e 0x24f427184e90d8a 0x25242f889590d76) (w 0x58c6eb89250d72 0x27da6ebc7a112ba 0x1c724fbc38106fe 0x7cc2cc859708e6)))) (q (q (q (w 0x213451c8dcd113e 0x1b8c27184e90d8a 0x14245eb4df792ba 0x7cc44f83491bfb) (w 0x37dc49e4dff839e 0x1e840b18dd71bde 0x132c08e8dae9baf 0x37bc506868b124a)) (q (w 0x37be27184e909d6 0x22fc0ae8bd1113d 0x212c3e1870713ee 0x37bc4a086c510ae) (w 0x25146fd8de1127a 0x1e844ae81631bae 0x2240538b7282c7 0x17623d0c95311c2))) (q (q (w 0x369c4864b73876a 0xcbc1858315044a 0x61a197c37b02e2 0x1d0c3a9808701f6) (w 0x254446f8cd1058a 0x21e1ef800b000a 0x3ee1c0837f169d 0x33405484710029)) (q (w 0x21fc03a80890186 0x254c16382c512b2 0x1ff20c3c1e5056e 0xce444f47439922) (w 0x31c065874d031a 0x21fc050807f0e8a 0x29142be844d0172 0x237c1f186c510aa))))))))) (q (q (q (q (q (q (q (q (w 0x9dc15b800912a2 0x6c414b809b06e6 0x1f0c1bb814d0ede 0x93c186409b83b2) (w 0x2843a2874d05d2 0xa5c04d890d058a 0xdcc1bb81b104ee 0xf8c3e187ab0ede)) (q (w 0x534004895111be 0x215c362409b83b2 0x251445f854b0136 0x4ac3ac87888143) (w 0x237c6d783370173 0x636005800912a2 0x13fc49e84891bb9 0xc54486429789e2))) (q (q (w 0xa5c24e80870e8b 0x254446f838104c2 0x1da44a0814d06fa 0x249435a884d1472) (w 0x27b43d58c87031a 0xdcc53782771096 0x258436288570f86 0xe041908c9c810f)) (q (w 0x1b9418542978706 0x1aec6138c6f05c2 0x24f4540889f0fba 0x37841a486cf124a) (w 0xe046438087031a 0x1eac0d489410706 0x9dc19a884b13da 0x1f0c1b9829714de)))) (q (q (q (w 0x21e362884d10ae 0x1d4e08480750295 0x227c43f815906f6 0x4cc0e781df03c2) (w 0x25044a280a1010e 0xd0c4208b8a810f 0x2861c1838105c6 0x21e4a280fb010d)) (q (w 0x8f41bd855d003d 0x254c239839d072a 0x25844a485f112b2 0x12ac49286b30d6e) (w 0x12246e58a0d095a 0x1da622685968eb3 0x544edc09313b5 0x2d3e4a9837b02da))) (q (q (w 0x2e2e0f981ed02d9 0x52648c0e715b9 0x157c267859708ce 0x116c2cb4c9d8266) (w 0x2d3a6ebc55d1b4f 0xdec64e816d0212 0x32e25a7cdd712a6 0x32e62d28c9d8d82)) (q (w 0x17bc31e8949129a 0x22fc0ea8ad10bea 0x21fc29d855f058a 0x2140408597121a) (w 0x36c00f814b08ce 0x254c6eb8b4f01ae 0x18ac63f8948969f 0x162c56a87030d62))))) (q (q (q (q (w 0x2b562f5894c8b17 0x132c38c86c112b2 0x119c4b0858b0b2a 0xcc4267801f1bfe) (w 0x5bc07180db064e 0x2d3c0f981ed1716 0x162e4a98759127a 0x49c1c0837f1b91)) (q (w 0xdfc3a184be8eb3 0x49c3a1c5530702 0x5340e781ed117e 0x22fa5a7c58b1282) (w 0xdfc25d4dc993ee 0x2b7c49e4ddd8702 0x1ec0a580e70222 0x2d3c6ee811d06fa))) (q (q (w 0x58c043858b1282 0x6140c083729bdf 0x1f0c51c8d41030b 0x2b7c3628857109a) (w 0xc726fbc93d06fa 0x2b6c6fdc14b010a 0x35c0ac889f1bee 0x377408e8def06f6)) (q (w 0x250436188e11b92 0x58c0438b4f0b16 0x351c49e458b9612 0x27dc50b8caa95b7) (w 0x7c00a837a942f 0x103c6e4c461169f 0x98c04c4def92a6 0x7c0548b750192)))) (q (q (q (w 0xcba700c01101b6 0xadc29d8e011ad6 0x1f0c4f68371137e 0x217445f887f0d76) (w 0x7440ed892510ce 0x2f5c05086eb039e 0x258444f86cf0692 0x254c28f851d0a42)) (q (w 0x21c2c58def09e2 0x304c17d432f82c6 0xb8c07983411827 0x351a6b5c37d0702) (w 0xcbc49e8d4789e2 0x89418e432f8b16 0x18e435185c50442 0x5c41d38265095e))) (q (q (w 0x37be35b816306f6 0x12ba5e9cbd31099 0x37bc0718e018736 0x14842f889490d6e) (w 0x351c49e851f0a3a 0x2564043858b0d86 0x147c49e4087865e 0x43c6b58924865f)) (q (w 0x372c1bd889f127a 0x13c404380d70326 0x3cc17d40878b16 0x351e2fa890c8b17) (w 0x12ea65eccbd0d89 0x1ec0a54d6b9612 0x37be36084cc9b97 0x227a701c28b044d)))))) (q (q (q (q (q (w 0x1b045274e0582b2 0x37262368dc8949f 0xf5a5e9cbd30d89 0x14b43824e078772) (w 0x34946934e098d66 0x3664239862b1a4f 0x2b565278ad49c17 0x383606b811506f5)) (q (w 0x188a6b6cd6d0ddd 0x16d414b82770be2 0x21343e1881d06e6 0x237c3628a6f10ae) (w 0x188e1ef838306fa 0x2d12471c8e30ff9 0x381445f4e0f8b4a 0x38463598c469c0b))) (q (q (w 0x321c14b827704c1 0x1cfc17d4e1386e6 0x5c470688589c2b 0x36f434f8701064e) (w 0x1aa447087170a3e 0x14b46f44e1786f6 0xe741bd4e198222 0xdfc08e8dc69c37)) (q (w 0x2f744a04dc78702 0x357c255848909e2 0x386444f81df1c36 0xdfc70b89450222) (w 0xdca70bc37b0702 0x3cc1a084a30fda 0x1fb66e0837d0702 0x227c27f8e1b83be)))) (q (q (q (w 0x321c2a580b89c3b 0xc3c36b8579067e 0x2104405837306ee 0x28e43e187ab13da) (w 0x2f7424e87f30fd6 0x254446f838106fe 0xe0c1be800b0012 0x15146e340b985c6)) (q (w 0x1d40a581331282 0x78445f887f0212 0x249405c81cf03b2 0x210205cce1d0632) (w 0x371e1c183810d9a 0x4240d380310295 0x2abe2a58aae8063 0x21fc45f84570596))) (q (q (w 0xdec01881f103ca 0x21c4ae871512b2 0xddc331857c9c3f 0x1fec3e1880910e2) (w 0x2f1c2a287fd0e0e 0xc3c6d988be8cc7 0x250470f811d0266 0xb8c0a6837f0cc6)) (q (w 0x21c4ae871512b2 0x69c044887e9b67 0x243270fc1cf03c2 0xddc0c38e218636) (w 0x1b746e381730f72 0x58c70f8db30e02 0x257408482e30d52 0xdca0c3c37b010e))))) (q (q (q (q (w 0x372a50ccbc71432 0xdfc50c89410266 0x52a50cc93d0212 0xdc43dc89dd023a) (w 0x1d43d080c3056e 0x28640f0857510fe 0xc9c0ca818f02e6 0x24940848187066a)) (q (w 0x387405c84f10632 0x257470b893d06f6 0x5205cc163010e 0x61e2cf85610822) (w 0x37642b08c070029 0x5cc0b881e90a4e 0x65638b8953064e 0x5cc0f481870b31))) (q (q (w 0x149c38187010dba 0x65438b86a912a6 0x1e860f68d56830f 0xcc43808523002a) (w 0x6540c3817102da 0x254c05c89450e2e 0x21c4ae86a902c6 0x1afc36540b986f6)) (q (w 0x656231859c830f 0x2866265843f0999 0x7a6d9c6bf0995 0x36c07189531432) (w 0x293c2d34dcb8d7e 0x38435387050c62 0x36c07186bf0d52 0x24f470d889e81c3)))) (q (q (q (w 0x148c294852f128a 0x3866e580e109e2 0x14bc4a28bed113d 0xe041bf84f10a46) (w 0x15f40e781a68b4f 0x377c388865f113e 0x1c1c3fd880910e2 0x25144ac8545169a)) (q (w 0x1c5c38a841d127a 0xdfc3808705095a 0x169e2d386a90702 0x2f7232fc1eb1641) (w 0x38125f6c38106fe 0x37660ec8dcb83be 0x6525f6c4f117da 0x76c45f887f0ac2))) (q (q (w 0x6220cac1cf03a2 0xd0407982fb0ece 0x65418c892505c6 0x149c28f889f127a) (w 0x13c45f689450e2e 0x372c3314189829a 0x24f44a289590eb2 0x1c0425687170e2a)) (q (w 0x35c071837f0312 0x25042d3801f0d52 0x38c06b895301c2 0x21043cb82fa81c3) (w 0xb8c1a080f30313 0x1b2a0cac3830702 0x15aa2d3c6a90e2e 0x250426584cd087e))))))) (q (q (q (q (q (q (w 0x3702331c8bf0eb2 0x21cc3e183730682 0x2504265853b0e1e 0x1d9c2a28b5a8ecf) (w 0x37643318159113e 0xe041bf85a7128a 0x2a92331c0db01c6 0x2d6e49e87678a52)) (q (w 0x38434a86cd0cc5 0x12b45f6894481c3 0x38c06b86a9188e 0x2b4c27884a28cc7) (w 0x1b3438b879d0dfa 0x3cc0ca894505f6 0xdfc331893d1782 0xcd4354837d0702))) (q (q (w 0x65618c892505c6 0xdf41c080f31825 0xd7c14781948cc7 0xc9c0ac889f0632) (w 0x1ea43fd89f6832b 0xd6c49282e31142 0xc9c0ca88bf02de 0x1b2c38b856a832b)) (q (w 0x133421f86a902b2 0x36c07186bf0996 0x376427f87ec9783 0x227c0b78a59128a) (w 0x2d6c06d80e30d7e 0x133421f801f1782 0x6544a086bf0996 0x38c06b86a912a6)))) (q (q (q (w 0x386070832701b6 0x311a0cac6a90ecd 0x13fc33147678d52 0x58c07080b88fdb) (w 0x12ba05cc08712ba 0x12b2070c4ad0826 0x1b3c0504a599992 0x2f0618c892516b7)) (q (w 0x25144b0889f0a06 0x2e45e0896097db 0x37a25e0c08712ba 0xdec7068bc109e2) (w 0x304e4338b289783 0xb32664c2db0199 0xadc12c47958f2a 0x2f045f64dcb8416))) (q (q (w 0x2f06043895d0172 0x37646f4c34317ad 0x38c35684ad09e2 0x2fb47068bc11b82) (w 0x2e44b0808712ba 0x341c1b94bc1928a 0x37661a4889e97db 0x1b3c42082e31b81)) (q (w 0x1fac4b083830702 0x24f44b089451b86 0x38160ec85789b87 0x2af2706c2c506ed) (w 0x370c4ae4e178772 0x2f0605c8bc1010e 0x356a6e1c9531b91 0xc6449289bf05c6))))) (q (q (q (q (w 0x14ec36783830702 0x13c46e1823c9b93 0x24946e880a112b2 0x37244b086cf0632) (w 0x356c4df423d92c2 0xe0429d8e1b8d9e 0x8f270ec2e30706 0x2e4043895d02c6)) (q (w 0xb8c3ee40879782 0x58e35e8b8e8173 0xe0c1c082e30d11 0x17c265423d8d9e) (w 0xf042644689898e 0x387e18b89249783 0x388e35f84890d11 0x3724712c13514c9))) (q (q (w 0x25642f6890c9b93 0x1b2c38a8e278636 0x21c6e489610d52 0x111432b4dc98d7e) (w 0x38a62ef85d90482 0xf6455e84390035 0x25242f9890d00e6 0x254c2748e290b4a)) (q (w 0x38ae4ac83c50d7e 0x38b635f86a30d11 0x38b42ef805d0991 0x1afc38a8e2b9c56) (w 0x1afc35486cb078a 0xf1435f8e2a9c5b 0x10e4247801a9c57 0xf6455e84cd0992)))) (q (q (q (w 0x38be02a805d0d7e 0x1342718c3c512a6 0x1c2c45f853b0272 0x13f45b4886d13a2) (w 0x1b2a5b4c6cf0702 0x15aa719c6bf0e36 0x388c26684e90372 0x2da449e4e358d7e)) (q (w 0x193471989451c6a 0x1a3c35189490c7a 0x38c42ef81510bc2 0x1afc71689611c56) (w 0x18942df4b69878a 0x37245b4894c9c57 0x7cc2cc4b69810e 0x38b60ea81ae9b93))) (q (q (w 0x38c62e18635044d 0xc6c4a485f31219 0x18f438a8d7312b2 0x21c44df871112c2) (w 0x38d65a685450ff6 0x252271bc38106fe 0x34f41ec4e398be6 0x54460f85d90482)) (q (w 0xc5c4868e390b4a 0x24944ac86bd077a 0x1c6c4b089591ba2 0x38de71b89450e2e) (w 0x1ab43558c1f1a31 0x3c1de86cb0d1e 0x7a42cc4e3b8d7a 0x13c429d88bf1c7b)))))) (q (q (q (q (q (w 0x12745c889f9113e 0x251456987fb1b9a 0x24f44b087f9047a 0x1abc35686a9124a) (w 0xe041bf8e370d96 0x2da44a0808706fa 0xc0c2df423d8d7a 0x373629d859493f3)) (q (w 0x1d9c71bc6990d95 0x10e4236801a9c7f 0x39062cc859f09d2 0x5c5c581310395) (w 0x13a421c856e9c87 0x1d0a722c5990b3e 0x25140a68e45039e 0x1d0e4a088bf024e))) (q (q (w 0x149c722cc3912c1 0x5c3a184e302da 0x1d0e4a088bf128a 0x22fc3a187171c89) (w 0x24323a1c9451282 0x374449285ed062e 0x1c5c38d896112b2 0xf6457d83da9c8b)) (q (w 0x254c239807103da 0x17b47104e47810e 0x1d0c7238e269c93 0x8f44a689451c8a) (w 0x2d7a3a1c08716d2 0xe6c2de4e278466 0x391e1198b549c8b 0x392e1bf831b121a)))) (q (q (q (w 0x39361c0837f1699 0x25345b48e4b1281 0x19f211ec743047a 0x15144df474385b6) (w 0x393e07382fa96d3 0x2572512ca251279 0x3802728c23d01f6 0x152c45f4e018d6e)) (q (w 0x13c42bc853b191e 0x320a729c489095a 0x39562448c838d66 0x36b272bc39507a1) (w 0x13b40b84dad8d0a 0x152c04d4e598dba 0x9dc27f8261031a 0xdcc6558c87052e))) (q (q (w 0x1f0c3d58a3913da 0x29bc42b884d1096 0x26e4a888df0d8a 0x636359810d17e9) (w 0xd0449281131ca5 0x21543e18a4506e6 0x227c49e86c510ae 0x24f424486b3031a)) (q (w 0x26e37189410136 0x192a14bc4890319 0xc343f0829d0b9a 0x1c4409586850eb6) (w 0x32ac2ba89dd0e1e 0x212c3d58a3913da 0x24f43628857109a 0x7640ef889f052e))))) (q (q (q (q (w 0x1c7c391865b0136 0x2574005800907c6 0x52a004c9410ae2 0xf8e1be83811922) (w 0xe0c1c082e31bc9 0x21c72880088fc3 0x1c40a54009847a 0x384271801a97eb)) (q (w 0x44c35d8a0d0782 0x1f8429d89250992 0x4d44a986cf137e 0x1b1442589ed0912) (w 0xa5c0ef889e8783 0x12d41e089610136 0xf06037831c8137 0x21c1ad818f07c6))) (q (q (w 0x25326f2c23d12ba 0x25241e28e518bce 0x394e34586b1099a 0x1a543668b350d11) (w 0x2b02729ce530e02 0x37947298ac18d3e 0x212c4f68087026a 0x213451c8cab09e2)) (q (w 0x227c11e895d0d8a 0x213451c8cab09fe 0x24f46f086c512c2 0x8f44ae80870136) (w 0x3ec4a040098012 0x13ac27184ac8137 0x2574004809a9957 0x15946474009847a)))) (q (q (q (w 0x37966dc89248137 0x2832729c53b137d 0xa3c0b8835f09d6 0x396438086fd064e) (w 0x29ba72cc6b30a3e 0x39761658e5b83b6 0x14ec2cb847510fe 0x1b144258707096e)) (q (w 0xf5a72fc38106fe 0x7b472f4e61877a 0x1c644ac8759117e 0x257404380171cb2) (w 0x251428f889f047a 0x1ac46b44e598012 0x39646fb889e9ad3 0x12da6fbc23d12ba))) (q (q (w 0x1b1442587071896 0x7cc293838106fe 0x257400489451bee 0x21140654e59847a) (w 0x25c056847500d6 0x1074148801b04e6 0x254c47086f7034e 0x5740f98527001e)) (q (w 0xb2c1b84e5f82b6 0x1c140f183351cc7 0x251429381751bf2 0x39943588da29ccb) (w 0x3dc1718dc71cbe 0x143440187550ee2 0x28e43ac8d41117e 0x213442580e70f86)))))))) (q (q (q (q (q (q (q (w 0x1b1456f895910ae 0x2c0028e590e32 0x21c1f383df06fa 0x5d43718009128a) (w 0x8f44ae84971bee 0x22fc0988bf4800b 0x1449e810d0eb2 0x25146fb808703e6)) (q (w 0x1a7c38040058012 0x13a42af816c8017 0xf9e3188da287bf 0x254446f8e1306ed) (w 0x200e38c8e408eab 0xf8a614cc290e05 0x1a2c34884cd00ae 0x256409a83e70e0a))) (q (q (w 0xc9c198893d1006 0x5cc00d8527052e 0x157c2ae83df1716 0x299400b895309d2) (w 0x21c0028941026a 0x244a2823d12ba 0xcc609a8ae0800b 0x11e443f8dc51285)) (q (w 0x16642cb83490e3a 0x22fc0ae81ed113e 0x13a44ae89611872 0xcc6198894109c6) (w 0x24921f1c55f191d 0x132470e83df0216 0x5c09a83bb0296 0x30e445f43df80e2)))) (q (q (q (w 0x44c51243e78262 0x24941f3814b01ce 0xdf41bf853b1c3a 0x2af400d43e780e2) (w 0xcac721805b015a 0x24f4086816d02e2 0xdf44a980e715be 0xf7c4a083e700e2)) (q (w 0xdc20b6c0171716 0x2afc3dc82f91b96 0x279c18e87a3139e 0xcae17982e30686) (w 0x17dc1ec847312b1 0xcac4928315121a 0x17c02e8131117e 0xf7c4a0816d0296))) (q (q (w 0x25744b08b8b00e2 0x25140028331002e 0x16043823d0012 0x165a004cddd1281) (w 0xe5c1e9408788ce 0x14846a0416d88ce 0xaa433a423d89e2 0x2a4c31288511b32)) (q (w 0x11cc6ff89610e32 0x12aa195c95311c2 0xcc649e81130736 0x282c387432b8656) (w 0x1c644b083df8d9e 0xf9e2cb859f0a76 0xf9a401c01b1b85 0xcae1958a2588e6))))) (q (q (q (q (w 0x3fc176849101c9 0x2b8400d4b8b825e 0x7b445f4ae1899e 0x11cc1f38b0913ee) (w 0x25046768e5093ef 0x12b24fbc47313ee 0x2144fb4b09891a 0x25246a3832b1292)) (q (w 0x2141ed432b8656 0x258450b832e93ef 0x227c6768c631282 0x7b40f98085117e) (w 0x179c2fa894d121a 0xcbe195858f09e2 0x19fc50bc2b714dd 0x227c63189610c4a))) (q (q (w 0x73c0f681f3117e 0x163c2c8832f1292 0x6c5a7432f8656 0x2d3e53683788b23) (w 0x200a679c62519e5 0x2b6a401c46112a6 0x200a6d1c4f10a22 0x8f46ec4dc3881e)) (q (w 0x1b3c51c89d30dd6 0x1c643628961109a 0x394c4b0423d89e2 0x28e44f68d410a3e) (w 0x1b14278884d1096 0x368c6e1823d0b3a 0x164211ec32f0656 0x4d45e0432b92a6)))) (q (q (q (w 0x22022c8c55d065f 0x5b4570488180f6 0x5b603881350776 0x13ba570c2910c71) (w 0xc546f64bc18a26 0x8f611e89591b47 0x170a6e1c48d1c01 0x15842cb4dc58b4a)) (q (w 0x37662ac8aec9b97 0x26099811d0011 0x324260dc6b11835 0x324649e837d0702) (w 0xf9a6dacdb50941 0x28926eec46d0a4a 0x13c4079889f03e6 0x213451c8d410942))) (q (q (w 0x24941be83810d8a 0x21fa512c23d127a 0x15741954ded9cc6 0x12dc4a08df78ab2) (w 0x37b423a85970a76 0x37b2709c38106fe 0x68419a8e13011e 0x3cc44f81f3033e)) (q (w 0x1c1c6a084a109e2 0x213442587c31472 0xdf41c086c510ae 0x324449e8925000a) (w 0x28965128959047a 0xdf41c080f315b9 0xcd420b8e1295bb 0x43425581a1033e)))))) (q (q (q (q (q (w 0x215c3e18521000a 0x2894362884b0e0e 0x21fc1658a6e9923 0x324664881cf03ea) (w 0x15646a0c4b71281 0x212c27787070a76 0xdfc3f086c50d9a 0x200c24580050702)) (q (w 0x7cc6ee852107ce 0x32444ac823d124a 0x157c6a043e7944a 0x32461c0837f0a76) (w 0x14421e80bd0161 0x165c00481c50296 0x22fc07381ed1922 0x141a089bb05f6))) (q (q (w 0x1f0c1f3889f05c6 0x212c38388570e7e 0x2611e89250d8a 0x1f84004851f1b51) (w 0x2611e8925144a 0x2f644f834d0cc5 0x13c4291852512c2 0x49c5a089e6847b)) (q (w 0x12a434f86fc87cf 0x2896359840d0822 0x309a5a0c07b07a5 0x250449e8925072a) (w 0x22fc61c8dff1ba2 0x1c6c0f6896112b2 0x30e62ca85970e2e 0xc6449282e30479)))) (q (q (q (w 0x30e411ec51d127a 0x32460f6856e9873 0x1c6c4b08dd112b1 0x29e41b74d418e2e) (w 0x24340ca82c5127a 0x25842b7831b028a 0x21fc44f83411c3a 0x73c0f681f703e6)) (q (w 0x24941718d410b3e 0xfac61c823d0632 0xd1c5ce419587de 0x14940f48596847b) (w 0x240ca895c94f3 0x174c1198e20832b 0xdfc35e894d0c7e 0x145405e45d38706))) (q (q (w 0x37444b040bd89e2 0x2e7635786a9124a 0x1b3c3ee881f0ba5 0x174e17183830702) (w 0x156c1f3c3e7117d 0x207e29d838106fe 0x207c195856107cd 0x250429d838106fe)) (q (w 0x25821f3cdc11bee 0x30e6278851f16b6 0x30e41a086631279 0xb8c27881f3113e) (w 0x16542ce8319124a 0x244ae819507ce 0xf9e1478638832b 0x244ae8dd30329))))) (q (q (q (q (w 0x25746e986ca832b 0x116c19546398012 0x25342398dbe8cc7 0x654004895d0d7a) (w 0x24f417180bc9873 0x1abc35684ef124a 0x30e431c868d0d22 0x244ae80050cc6)) (q (w 0x169c4b04639832a 0x30e6004895d0c72 0x36a600284ef0cc5 0x1a646d485130cc5) (w 0x18e44b08c390d2a 0x1d6445f4639832a 0x10e44a0832b0ab6 0x18e60ca86391bee))) (q (q (w 0x1d6618b881f1249 0x258240fcdf71282 0x1aa4277893d017a 0x1b2c34686910d5a) (w 0x1418b892505c6 0x2434004895d103e 0x350470f40bd8c72 0x2434004895d017a)) (q (w 0x2f60ca86630c72 0x174c277851312c1 0xc5c22d89250656 0x18e44868195000a) (w 0x257405e86990d2a 0x1b3c59845d38012 0x24f444f89250cc7 0x144428a831712c2)))) (q (q (q (w 0x256440184ef0a26 0x24340ca80050ba6 0x2f434c86950c72 0xcaa2e9c00912ba) (w 0x25042e984390eb2 0x18e448680bd0d7e 0x119c0ca800912ba 0x17b44a64009832a)) (q (w 0xc6c48686cb0d7a 0x20ec33340bd973a 0x17b471a894c832b 0xe041bf831b121a) (w 0x2f605e8009128a 0x33ea2e9c34305f1 0x124452746398f56 0x346c71785de8eb3))) (q (q (w 0x38e2401c3b90d7e 0xc6c48688030b4a 0x2f605e894112a6 0x2f605e8e491299) (w 0xc3a40fca230e21 0x16944014a23823a 0x1b3c27e80a0973b 0x1b2c38a89610143)) (q (w 0x2f44ac8009128a 0x2405089449873 0x1afc61c86a912c2 0x2a92050c319124a) (w 0x1f7c278873f1c9e 0x2584367834316b6 0x24f43568c5f0e2a 0xc6449282e30142))))))) (q (q (q (q (q (q (w 0x2f44ac83830702 0xe042a28e1a8143 0xb8c00489450706 0x2d6e6e080a11282) (w 0x1b2c72586bd1299 0x2844a08009128a 0x2f44ac87150d52 0x2a92050cb5b12c2)) (q (w 0x33205ec6ad021a 0x19d25adc471011e 0x237c6574c398c2a 0x16942de48df92a2) (w 0x2842f8895c92a3 0xfcc03883d6995f 0xe6c70081110202 0x23841d98caf1292))) (q (q (w 0xe6c1e84caf8912 0x170267dc3b308ba 0x194433b4d418416 0x32bc67d89589b53) (w 0x36fe29485170656 0x11741ec80851a8d 0x2844ae89590766 0xcac6578dbf1292)) (q (w 0x2512657c5290a2e 0x2844ae800901f6 0x351e1da83d881f7 0x32be65780fb1281) (w 0x1c46dfc43907a5 0xdea6e0c1350992 0xdea6e9c135025e 0x374c26680e50776)))) (q (q (q (w 0x36e44ae4ddd800a 0x32be65789610142 0x52c0998e05117d 0xdea6dcc009128a) (w 0x36e401b8df780e2 0x25040e78b8b184e 0xe041bf84b70af2 0x44c0048945000a)) (q (w 0x374c532837a9b73 0x142448b8b13fe 0x21545228db90a76 0x2574362884b0e0e) (w 0xe041bf8ddb0142 0x212c3838009128a 0x2494050895d0d8a 0x24f2532c4f1195e))) (q (q (w 0xe042788a651b4a 0x2996050895d06fa 0x17d46f083311291 0x244a28315121a) (w 0x258453280a112ba 0x32be12185da8663 0x25744b083311bc9 0x78458243318142)) (q (w 0x1a3c1168701066a 0x19c443f85d90bc2 0xee467684770cd6 0x17c43608959010a) (w 0x179c366890d129a 0xe0c1c087dd0bea 0xcc45328009128a 0x257417180fb1282))))) (q (q (q (q (w 0x2c94527487f8142 0xcac2f0848f045a 0xee4676845d0cd6 0x17c44ac862b010a) (w 0xb8c19885f5121a 0x21fc3d180a112ba 0x394407d89410d82 0x330a43fc0a112ba)) (q (w 0x28e444f84a103ca 0x1b1442b884d1bea 0x2514002837d0702 0x2844ae8a650012) (w 0xd040ef8b36964b 0xa5c382889f1b8e 0x299400489450d66 0xb8c07d89410662))) (q (q (w 0xa7417b8622966f 0x1c444a18b710942 0x7643d58a3913da 0x215c426884b0a96) (w 0x24f459286c5117e 0x25141be8381166e 0x21fc19886e30012 0x237a311c0a112ba)) (q (w 0x17d40f0887f84ea 0xa4c1b9837105f2 0x1b5c1ae87c30e7e 0x1b143f0889f10ae) (w 0x25144a988e10fda 0x196c17183310012 0x188c19a80a112ba 0x22fe0ef8b0e8fdb)))) (q (q (q (w 0xa5c256889f01ce 0x1fb449e86b30912 0x244a28623066a 0x3ec4a0833114ca) (w 0x2844ae8c7f05c6 0x125c27f8ada8c47 0x2844ae8009128a 0x237e0898aa48fdb)) (q (w 0x188c49285f50e89 0x188e4a480a112ba 0xd6c0d081cf0ea9 0x1fb4250889f01ce) (w 0xe0417988df127a 0x1b8c532800506fa 0x188c35880fb1282 0x215c3d587c30662))) (q (q (w 0x212c4f6884d1472 0x1d16050895d0d8a 0xdc414a824b10fd 0xbe46fc8b7103c2) (w 0x371c38286d7066a 0x1d1449282e30fc2 0x212c3e187ab0e7e 0x244a286c510ae)) (q (w 0x1ac453280a112ba 0xcc431189590c4a 0x1d561cd84348e8b 0x1a946f680891bb9) (w 0x82c0cf85c30d2e 0x1419a82f91646 0x1f0c56e889f05c6 0x128407388570e7e)))))) (q (q (q (q (q (w 0xdf4362884d1472 0x25743a28755127a 0x188c19886b10142 0xe0453280fb1282) (w 0x143918700800b 0x1d143f086cd0cb6 0x1ac4050895d0012 0x1653286230662)) (q (w 0x1d140028da31249 0x2b52002c0a112ba 0x1d14002839f1ba6 0x250431180a112ba) (w 0x348c264400581f6 0xdec666832b00e2 0x23841cf83971ba6 0x123c248862312a6))) (q (q (w 0x2607d8941000a 0xecc1eb807b1bed 0x242de86310656 0x143518491091e) (w 0x3ec4a086230d62 0x123c26540058662 0x170c70185bc8013 0xf6a050c6910d46)) (q (w 0x4046e140fb88e6 0x169411085c28657 0x188e3588a3c8663 0x15aa3a2c7191525) (w 0x11cc4fb47e189ba 0x147c35984a88fdb 0x227e1f7856a90ff 0x1c1249ec1d11295)))) (q (q (q (w 0xa24113494189e2 0x28f61a183729297 0xf4469284150751 0x5400f881094cb) (w 0x204256ac96f0036 0x34d256dc0ff021e 0x1b0426484cb078a 0x3f4084881095bb)) (q (w 0x2cbc2ba8b5e9647 0x195a592c6cf160a 0xb4433b4b378552 0x31fe381835d0c9e) (w 0xfa2661c47f1ad5 0x330269ac40b09aa 0x10c1134cc18d82 0x16fc39d82871ad7))) (q (q (w 0x189454986fd0d3a 0x117c6214da38e2a 0x9cc1ae8ce09887 0x3b407a873499c3) (w 0x370e27e8bb09b73 0x371e289848f1bb1 0x374e22d84670035 0x340a6ecc32504e5)) (q (w 0xbc2681c9ab002a 0x34d206cc0d90602 0xbec374802b0e6a 0x1d52180c2f90dd6) (w 0x4c455a47558d6e 0x1b3c1a68b129bb7 0x297e28e8a5e9627 0xd2c17c827b0ddd))))) (q (q (q (q (w 0x12ea6eec9d3157e 0x1eac3838311009e 0x378609488571096 0x2c026f2c4230761) (w 0x1fec4398ded8a8a 0x37d618887a90f56 0x174e0fd81ff0ba5 0x37de3d487fb1381)) (q (w 0x1afc265847d0fb9 0x2d7c29d854511d2 0x7fc0fe830d0f46 0x52a6ffc6cf0402) (w 0xddc0328e13839e 0x273c3c087b904a6 0x235c163830d0f4e 0x7ec0ff81fd0636))) (q (q (w 0x1c5447f80e71c37 0x23fa6ffcdff120e 0x37fc476871b1c36 0xc6446d4dff81ce) (w 0x7fc0fe8df49c37 0x241c2e98e1a9beb 0x2afc6fa88ed0e2e 0x4cc47483110f46)) (q (w 0x37d608e81ff03fa 0x23fc2a581d91a09 0x241c38b871511da 0xc4c3d18abf0ba6) (w 0x22dc0fe831b11ae 0x37fc70d811d1bea 0x140c1a48b62916f 0x3416239867896c7)))) (q (q (w 0x20ca618c3b91861 0x7dc06548338fa6 0x36ac1864df588f2 0x346a6ffc1ff03fa) (w 0xc644814e1b8d82 0x2e6425c4e1d9bfe 0x61e0c388e89733 0x240a70fc2231775)) (q (w 0x12247004dff9bfe 0x38be3d2870c9c43 0x236a4f5c4fd13d5 0x2afc71ace1d0ba6) (w 0x8fc1de85de9c73 0x38e43d18da09c83 0xda183fa 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1108007568822427798),(5,9445872510600199430332),(6,14794586003383372529668),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,8117414157133615906949),(59,112713230590085),(67,1013431976714674336),(77,118211392823431),(80,8449559153044570308740),(82,38884340957047103400135936313234882695),(88,549707643026093256057979797638),(92,1878068121400131637),(94,1121517267924459677),(105,129660319644891343849947155),(108,12483715221),(112,1098995421161300116),(125,132506252247176),(167,17613853160286055090968586459025743899),(168,1121523316177813670),(177,140754200355045),(180,1013431976714305681),(182,1053968221987332231),(194,175928101806101),(195,1153058410179772451),(196,36875853429412795251048468),(197,837758051981418645),(198,139102516822173),(202,15680241429891399680048),(268,10773348923201055662084),(269,6863004042621361627236),(275,810742502202318980),(276,1026915284316102788),(277,1026919682631049348),(284,10847144907794660253702),(286,1711436586065731629),(289,95668787273862),(290,126455515512999),(291,126456656355462),(304,2515281252579394438835855339831324),(318,56494461720635688689786308427396980797),(331,139102651064477),(333,170427658133519),(336,15680227885003563122702),(356,9298239956233342033961),(376,102266662445202),(384,284377893859581741964303672503540174658025827975970822),(401,15975429839976319565850),(405,15369674899),(407,122060220784775),(408,9003051565391419875461),(423,1585320401255530525),(424,8633927506343123763357),(430,9335106447525364908189),(433,138551150149788),(434,9187586565073077551201),(436,1564830),(437,66800826099900788803485832),(445,80273342496835),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(457,1459221259950268420),(468,1026937276964839556),(472,1468229558850871302),(480,136351522562183),(483,1035945575865442438),(495,8389599326),(497,123709487833223),(499,1135039063399170237),(500,15053020595190753755202),(502,923326993851793540),(505,932334193106534532),(508,986377388634980484),(510,119860593524899),(514,114860497212360430753292365),(535,8377581055865370199753447348756550),(538,1098999269787607236),(576,1531274456948449348),(579,1751951388109856789),(586,981902380739747986),(597,120960574849172),(601,1130537661654278292),(612,122060220711062),(615,123709488226454),(619,77380587498732848476881044),(627,623996137740767002339090776239),(634,887303695062114436),(665,1135030266232471708),(668,8117526753722108256404),(672,12986944727088862855199),(709,11363577188362316300317),(712,123709488226439),(721,1819510331262394434),(723,139104933036257),(725,1022576255403432186992226877477),(736,129757741613220),(739,421967749281312230811522458248172875595780),(745,169333179719715),(746,26390829465622),(747,8302025743298779676831),(784,13429734148748914294828),(785,1139543212245663940),(795,1080994217999302828),(796,20871757918),(797,1135037413527748780),(805,13503521126143398363182),(810,131957436235982),(811,131957436039342),(812,131407076245678),(815,87421241950353),(817,68725181423645),(818,12684566560),(836,1108007568553951367),(880,138555311210682),(882,108312969494662),(886,1711436585126035516),(897,1153060608667254972),(899,3383639),(914,14351864145614343290884),(915,1121531005711491109),(916,14499438098204019703812),(917,14647012050793696116740),(918,4612100396326377136148),(919,126033542186047456325828627),(920,14942159955973048942596),(921,3318039),(922,15089733908562725355524),(923,7748447747163028619411),(924,15385147558008749203476),(925,1121526064957112516),(926,1932097572630618144),(927,3547445),(928,27716395046),(929,9445818464105330450577),(930,9335137994716412084412),(932,3481873),(933,14352044302795457003554),(934,14499618255385133416482),(936,3252501),(937,720662262109577349),(938,125908847091925),(940,127008022642835),(942,139104663568468),(943,3186971),(946,3350811),(947,9335174021313602404500),(948,1013431976714305617),(949,3383583),(950,3514655),(951,3547423),(952,3350817),(956,3252519),(958,2810153),(959,3449129),(960,3481897),(961,3547433),(962,15237560077027937501210),(963,15385134029617613914138),(964,14610298719827390726178),(965,15495814494059871223834),(966,14905446625006743552034),(967,15089914065743839068194),(968,14352044320389790793794),(970,118478862613607843522478096),(972,963862685744357416),(973,25636380763),(975,1099004218326949925),(976,140752589545631),(978,3137847),(981,3547447),(982,14499618272979467206722),(983,14794766178158820032578),(984,14942340130748496445506),(985,1787985133870800962),(986,9003002017000365400221),(987,129202415255684),(993,3547457),(994,3187015),(995,247610979993596671374374518788),(996,262473514794756239832709087236),(997,3285317),(998,33853944789819434383802372),(999,1769970735361318978),(1001,3252551),(1003,1837524729771876418),(1004,3252585),(1005,14610298737421724516418),(1006,1878068121400131634),(1007,1945622115810689074),(1008,1008928926910234782),(1009,3318097),(1010,277330608654923736974124138512),(1011,80273342496875),(1012,756685010740740136),(1014,132506252247209),(1015,3579082729299831734292),(1016,1098996520874180756),(1018,3468402264857574031380),(1020,563003285574426694),(1021,3514711),(1025,9187532518028922773672),(1026,12950091770787864870978),(1027,1026900988382969956),(1030,2891897),(1031,1445724208050700348),(1032,954843394345042004),(1034,1134987379439861884),(1035,1080944183911415920),(1036,963850593599782998),(1037,1035908187637710950),(1038,3416421),(1039,495449291633590304),(1042,1008886589873487968),(1047,25636462686),(1049,3006791),(1050,810728206269186100),(1051,657604719426961424),(1052,15053047628335000698926),(1053,3481969),(1054,12081062043),(1056,1860053722890649650),(1057,29319919505397765076410390),(1058,4564081965550534640428572447301767),(1059,3209972185996139421725),(1060,132506655137927),(1063,1697925787183448124),(1064,9335106447525834768546),(1068,9335065928322052685958),(1069,138548934582325),(1071,63475173286816934754680979),(1072,125908377272456),(1074,15790975927630359339028),(1076,3137877),(1077,1085493419378909320),(1084,1117012568181407864),(1087,1139534415078768836),(1088,132506520920197),(1103,1008928925903593630),(1104,170430141186079),(1115,141303954563093),(1119,3578938595417709060116),(1120,711649014467035166),(1135,1098999269787607221),(1137,23018749974),(1149,25703104534),(1159,68725315641375),(1171,5192923329040936262423041348542620),(1182,66524010504221),(1183,633901773896676373164203933900),(1184,9335178535360133562461),(1185,8120664096),(1187,959359089606967336),(1189,810740302977540228),(1191,1080990366486618164),(1192,1099008066954502340),(1194,1080989266975072308),(1195,1135039062794535033),(1197,1080989269122555988),(1199,1116972980930379896),(1201,131956831363173),(1245,175925887229981),(1246,12618036870511105556559),(1247,25636610142),(1248,1540282755446382614),(1249,6383316631413488566420),(1250,15385147562958699274317),(1251,25636356179),(1252,98966516506685),(1253,936835043887792261),(1254,108313439240333),(1255,3383607),(1256,210015110307871),(1257,3416445),(1258,14056855885013754445856),(1259,7564052382712138514580),(1260,210014909112423),(1261,4462669916623847844076646281920645),(1262,27716730902),(1263,23019110422),(1264,8302039248048467902494),(1265,1540282755446104086),(1266,20804182038),(1267,170430141210655),(1268,105015374364819),(1269,12544348973408069525524),(1270,3383679),(1271,3137917),(1272,68725785722940),(1273,56826191963905616159858828),(1274,954846142989500446),(1275,13960249513),(1276,9003074083391570157749),(1277,5839167519),(1278,1098995421160833157),(1279,117112082702469),(1280,23690330206),(1281,8744567407048492089396),(1282,8744711522236567945300),(1283,9445872512251077689564),(1284,3137913),(1285,3137657),(1286,120960574963893),(1287,9003002015349151301716),(1288,21542846558),(1289,4169428083101051199520),(1290,9445746393866908729503),(1291,11879260192),(1292,1108003719927685270),(1293,1135011022027194523),(1294,1153054010859307228),(1295,29319919527919614859722784),(1296,549492487162134560),(1297,20804984882),(1298,9445872497405590118605),(1299,140754468937974),(1300,140754200477909),(1301,12147687464),(1302,1013397337400311944),(1303,21542944862),(1304,3449141),(1305,15348127970173423058976),(1306,7932847631706153353351),(1307,2548021),(1308,3416405),(1309,1589821251701587988),(1310,175930249486368),(1311,3448953),(1312,3137845),(1313,1108012517094514854),(1314,3514721),(1315,2892097),(1316,1445708813008764960),(1317,3579091732649117876256),(1318,2629941),(1319,127008023134358),(1320,228702445502496),(1321,210015110414430),(1322,3449173),(1323,1535756613347213332),(1324,623995532539951397781544075412),(1325,968383332164452484),(1326,9445818456959444811983),(1327,1099002018432434381),(1328,25636610158),(1329,8053489704),(1330,1067478470241157318),(1331,140754468937959),(1332,66524010545172),(1333,2793593),(1334,2629753),(1335,8120565792),(1336,1026943868463800416),(1337,132506252263560),(1338,562997785398607903),(1339,2629943),(1340,8302034746649542385821),(1341,7010478906672380297358),(1342,2213848006016092078100),(1343,85769960357916),(1344,81919253839900),(1345,14462634679850460397574),(1346,120960574922900),(1347,8191070527389791600782),(1348,1153054010859290784),(1349,169328347742228),(1350,756686656652083240),(1351,136905640345652),(1352,1116974629257904180),(1353,9445872508951536042172),(1354,633901773896568258178059108436),(1355,139104663273524),(1356,544988887534665760),(1357,2150158270771006118241827568320546),(1358,139104663568436),(1359,115464959982556156892053524),(1360,1108020212937572502),(1361,3088693),(1362,1098999269787607188),(1363,1720563080452825158),(1364,9445872513898734067869),(1365,1540340480276619346),(1366,5192923329947815094563755007525026),(1367,436893147541536799),(1368,4612122919274464018464),(1369,117653515960360),(1370,716158662482231432),(1371,210014305050718),(1372,1139527817807241364),(1373,756693258620698654),(1374,13758939272),(1375,3416373),(1376,1153060607593439420),(1377,9445872508950931939516),(1378,9445872508949925167261),(1379,2793781),(1380,25692699239112873404039188),(1381,3136315825087020564500),(1382,1108003719927292039),(1383,3137857),(1384,60479448154144),(1385,3514709),(1386,981901280825409620),(1387,88521222914078),(1388,3449209),(1389,954862636805177428),(1390,8523395679379461947524),(1391,544983389372448788),(1392,1135039063399170189),(1393,1013396237888684168),(1394,1013428126947205270),(1395,123314603042287727034376258),(1396,1139543212849668321),(1397,25636356147),(1398,9335052421375286984858),(1399,9445872500154973159629),(1400,15384967400829514850324),(1401,9445872500154033242269),(1402,131407076188334),(1403,9445818464105330745541),(1404,8892267485169968095374),(1405,77379886544987041975279776),(1406,9224371956933029240979),(1407,25637544030),(1408,1720563080452825110),(1409,83021986971678),(1410,32988704587808),(1411,1391681012522254396),(1412,1098999269652856979),(1413,27917778976),(1414,270245118056103968),(1415,270245118056071188),(1416,32988905865236),(1417,1711436584387518493),(1418,29139205857300),(1419,117111746961556),(1420,3121463),(1421,53329870954516),(1422,66499000599473590939918484),(1423,9076897086833086128283),(1424,87970997764241),(1425,954849442665644116),(1426,563003283762200614),(1427,210014908899359),(1428,208915598639164),(1429,175933740032060),(1430,208915598770236),(1431,563000534983131174),(1432,563017029335293981),(1433,136903425425460),(1434,25637412986),(1435,131957436039345),(1436,32988905914400),(1437,3121473),(1438,563017030140428317),(1439,554661822473859659052858130574),(1440,114362498449541),(1441,2213848007116409012244),(1442,125909249728676),(1443,74357940935341590908985522),(1444,1108003719927218271),(1445,37783433282875301464260644),(1446,1540284404713799750),(1447,66524480405536),(1448,1387154318989631508),(1449,2271904730338006202848682145497134),(1450,53332152991782),(1451,3449175),(1452,68725315903519),(1453,72845344589573134576918664),(1454,175928370397215),(1455,67076517937190),(1456,623995533130319274531454812356),(1457,4612235510914549547037),(1458,169328817643556),(1459,1134993975838171159),(1460,210015110307927),(1461,1139531116677685405),(1462,9335151505515361181892),(1463,76473634987712128721838227),(1464,20804182054),(1465,1108016365720846543),(1466,8191138083033805144206),(1467,1724931989905834064),(1468,563003285909930015),(1469,841872979896949730667626405970),(1470,2810167),(1471,37783433251362199170162708),(1472,208915598770268),(1473,12544200348022960726045),(1474,12544222866021097578525),(1475,140754200461543),(1476,563003283091013663),(1477,118209647952019),(1478,436900847075950624),(1479,140754200477925),(1480,1540282755446382662),(1481,633901471333153051283839123660),(1482,11879637126),(1483,563017030878855200),(1484,3468379744108309430294),(1485,113260906135695),(1486,9187532518029124100264),(1487,115466436739913713867169852),(1488,12544348967910376710164),(1489,12987016787982039646225),(1490,4612068869479718101021),(1491,117658348167263),(1492,14020088513049064480837),(1493,1531305793096949828),(1494,70730683680981960566825122),(1495,114860497212369227316109332),(1496,15385147558010427047996),(1497,9261364506677514371220),(1498,51682885672982),(1499,227069955653670),(1500,66497856775238581375606917),(1501,1139536614974136484),(1502,1531332180906229780),(1503,15385021453372368724036),(1504,76473782476094126723580058),(1505,1135032458745356329),(1506,2810165),(1507,1540284404713824326),(1508,12986944728738130296861),(1509,3210102802481169088534),(1510,62870636662092569238446216),(1511,896285051833737301),(1512,175930249314333),(1513,68727597662268),(1514,176480005619772),(1515,68725651243040),(1516,1531332181376016466),(1517,1720442135448969310),(1518,3579082729299630407712),(1519,1098995421160382485),(1520,12544348966810663755796),(1521,1031448573777313925),(1522,66497856775239681491239059),(1523,114859316620739711664037908),(1524,68725181243421),(1525,436899746758918176),(1526,32988704538646),(1527,9076811512392852299974),(1528,1108009218089869510),(1529,1108003719121911955),(1530,87970997764231),(1531,131957435981998),(1532,66497856833789775383339156),(1533,274853821881965740856030101538),(1534,1153045214564843613),(1535,210015110225951),(1536,12617996332615759978518),(1537,37389060829265809130654960225495433358),(1538,1153045214430601376),(1539,1153060607928934560),(1540,9445818456958974943392),(1541,9445746390018416705693),(1542,9445746396066401747101),(1543,14020088513050473963580),(1544,1135024764445753439),(1545,237502900961340),(1546,75564874335441879278280861),(1547,1108012517093662791),(1548,66497856896837421320347796),(1549,9445872513900143747260),(1550,841874186793267153695102640210),(1551,1108012517093875847),(1552,7010483411371250794591),(1553,117112082825397),(1554,8781690634858913120422),(1555,118211795779765),(1556,77380587521268440410587296),(1557,1153054011731746992),(1558,1067447680156934276),(1559,1013430327111630998),(1560,127008962699430),(1561,131956697145385),(1562,614081130122138649675026276472),(1563,127007552766087),(1564,1153054011731607661),(1565,131951059410985),(1566,72846082459336082153635976),(1567,66497856797758229383905413),(1568,1080961229026295973),(1569,8781650092015765151889),(1570,4612077878328240087060),(1571,9335151503315465552020),(1572,1099010815599329485),(1573,1153045214430232671),(1574,1117019159479066665),(1575,1108016365720871110),(1576,9002970490149545255045),(1577,1153045210403168349),(1578,1085494518889906311),(1579,114362363740231),(1580,1135033560404377661),(1581,77380587570812985120686244),(1582,125355601207437),(1583,140754200223957),(1584,170430141087775),(1585,68727597162525),(1586,25637544058),(1587,1130538760830238870),(1588,7748752055763182616480612870766672),(1589,1441214007192395808),(1590,7932901679850289528979),(1591,968373436358566035),(1592,53332421550112),(1593,20803928083),(1594,136354743590953),(1595,14094443011074927771798),(1596,3579091739247865233428),(1597,9445872510600199241915),(1598,210014103674911),(1599,42540427911505465998566319173846450333),(1600,936862535100989575),(1601,139102516822221),(1602,9150589481488032718968),(1603,210027525054511),(1604,1396143375027191815),(1605,7674638256169058181253),(1606,579421832369791269522193391749),(1607,122060220391559),(1608,8302039255747332260001),(1609,23690199062),(1610,3579091739247529689110),(1611,208924121587772),(1612,1711436585461653564),(1613,208915598762076),(1614,130857387704535),(1615,968387732626989206),(1616,208915598639163),(1617,229256563884124),(1618,1711436585461653596),(1619,9150553421901131186296),(1620,210014908588079),(1621,1098998719897100436),(1622,210013029539887),(1623,74357719596934550405841030),(1624,127008492937429),(1625,1711436584051941421),(1626,25636356155),(1627,134702322122836),(1628,130857387729111),(1629,990910129817165981),(1630,544988887400054815),(1631,8634103167071704154212),(1632,127008023158934),(1633,544983389372465174),(1634,77380144848943668064821359),(1635,25636487227),(1636,72845455238512378637287560),(1637,8154420226473410658320),(1638,70730204196258027511496836),(1639,2271899778577775274351287710793772),(1640,14905446625006944854050),(1641,981902380337037398),(1642,1026938370905522217),(1643,29058629664),(1644,67076518019104),(1645,28992028766),(1646,63472786966907651102848931731830308898),(1647,9335169515514481582200),(1648,5132053815798301307210009802981533),(1649,74961333834901890245099640),(1650,21542715414),(1651,51680267993110),(1652,9335183041156771053688),(1653,348491185552484634634873119233963940348066),(1654,127008023117960),(1655,1117025213370474616),(1656,1117019159478968361),(1657,77380587606848379813331131),(1658,4612122919274463854624),(1659,70730204155725630730969234),(1660,14942340134597927993410),(1661,1085493418707820751),(1662,1445708813008863264),(1663,12987070831177568526368),(1664,74357461301979076122427542),(1665,1080983771162443888),(1666,1085498367919530160),(1667,21542354966),(1668,64382642513860942950875268),(1669,118211795656837),(1670,114362967720069),(1671,13758505093),(1672,1080990361923133481),(1673,127008492937366),(1674,1108003719927685279),(1675,113812742217864),(1676,1026937276561686660),(1677,9076838540037124849798),(1678,1080949679254216732),(1679,1080989265363804188),(1680,8855446084305950998664),(1681,122609439654024),(1682,13960265861),(1683,1026937277233332422),(1684,131956831199273),(1685,1080990361252044841),(1686,495449288546189343),(1687,463897152649953302),(1688,29319919527918515347783700),(1689,936857587298787463),(1690,123314455468334038047637570),(1691,1080981565091790889),(1692,1035945568818085929),(1693,604181540181999570305777287332),(1694,131957436063918),(1695,175925014822929),(1696,129757741613093),(1697,792726454290939941),(1698,170431214927919),(1699,127007553347720),(1700,1711436586065690677),(1701,88859811269304740122779671),(1702,515044718053547161499015979150),(1703,1585320401457291293),(1704,106389051217826614702506001),(1705,4219246330294658346999938901147780),(1706,1153045214564835488),(1707,1153045213557817503),(1708,557139212270719285252192338054),(1709,1724945734069534770),(1710,1035950524204638342),(1711,1121513419298078868),(1712,756685010942066728),(1713,756692158707171368),(1714,76473782561672966145056988),(1715,1139534415078654100),(1716,9445872513900143747292),(1717,887308094182588581),(1718,114856402354971225879183420),(1719,1085493418036592804),(1720,9445818459157528420528),(1721,1121527164602982497),(1722,29319919527919614859411478),(1723,756691605327175720),(1724,1080989266169765928),(1725,563003286043926557),(1726,1441214007192322065),(1727,7342560826347343609896),(1728,103068822085268754718326816),(1729,950348591616041092),(1730,1720437186975506463),(1731,1008898681883779112),(1732,9003096601389706944685),(1733,756691059061342248),(1734,1585320400987488287),(1735,1099008066954502308),(1736,1121526065091354820),(1737,1108003720128938134),(1738,7859128219301800099880),(1739,1099004217925476562),(1740,1153054011597529264),(1741,708130115659367595909417508886),(1742,8389599342),(1743,1153054010859307168),(1744,1024035),(1745,626472924513770031154386600104),(1746,544986138151632964),(1747,1013431976714690720),(1748,9445818463005751771311),(1749,2547833),(1750,8255381526),(1751,8120606742),(1752,75567051312475548071641266),(1753,1121518367436062870),(1754,25692699239116721896177684),(1755,169328817643540),(1756,123615801299355078483943430),(1757,1098999269653364869),(1758,1121517267790217349),(1759,1004416529646256264),(1760,968387732627292295),(1761,15385147560759206117436),(1762,1099005318040944804),(1763,1139534415481462938),(1764,1153045214564941981),(1765,8302025739450421870751),(1766,1153045214430625887),(1767,188572754436118),(1768,68727060586549),(1769,1053966022494265479),(1770,1121523316177100897),(1771,1013430876867518624),(1772,8633936517940425097378),(1773,716158662347915399),(1774,15385147558008279416877),(1775,1585320400987529245),(1776,1697904893777821703),(1777,3375225),(1778,1468229559052197894),(1779,1153045214363123867),(1780,68725651185696),(1781,120960574529669),(1782,1720563080654151702),(1783,1040449725517054102),(1784,175928370495517),(1785,175928370438173),(1786,8892344050210917433480),(1787,1400671166997897238),(1788,96723400747705694110318624),(1789,1116991674373030036),(1790,562996686692286493),(1791,2031651),(1792,125908377288852),(1793,1067452079008948356),(1794,1585320401457348639),(1795,127008023019656),(1796,9335178530960543547549),(1797,633901773564562913995982946480),(1798,175924612169745),(1799,127008962683044),(1800,1139534415078768788),(1801,82473305309217),(1802,1950091627557437460),(1803,127008023093384),(1804,139102516387973),(1805,8523413693780387496070),(1806,1482787),(1807,1139536614974202029),(1808,125908511531156),(1809,1121518367436087431),(1810,14899929223),(1811,549495785696673833),(1812,74357793383910848532627591),(1813,9335151512112632447140),(1814,10551960965571011592209),(1815,20871856238),(1816,4949494796088970878297956299374724),(1817,1121530463808921815),(1818,20670554147),(1819,140754200461523),(1821,140754200354951),(1822,9445746397716004724893),(1823,77380587629368026949394580),(1824,1108012517094137991),(1826,1099008066820260053),(1827,463924093772152873),(1830,188022998622275),(1831,1387190602873348146),(1833,25637412989),(1834,139102651064525),(1835,117111948681414),(1837,66523674943505),(1838,66528037019665),(1840,127006747459719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692193,get4 s2692193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f271cc41107b5 0x13c45ec4e438822 0x1074148863697b3 0x1f743d18b709c93) (w 0x8040ff81fd0d9a 0xf42100ce1d11b6 0x31a41c683ab089a 0x23b424e8b550a8a)) (q (w 0x225c380852709e2 0xbf417c80f3066a 0x2afc51c8a4510e6 0x2dc43d187a90f56) (w 0x1aa40fd81ff03fa 0x387446d82011bfe 0x8066d0890708fe 0x7ec0ff88b705f9))) (q (q (w 0x1e5a45bce1d11b6 0x236c0fe88b70e82 0x37fc10087419c3a 0x2d5629387008403) (w 0xd04380852d112d 0x1e8c55f82f9066a 0x7fc0fe8695061a 0x1acc70e88db03f6)) (q (w 0x3684483820111ca 0x80447286b30d96 0x2dc20fdcda1120e 0x1d040fd42018f56) (w 0x1d06042814a83f7 0x1acc28f800b188d 0x7ee0fd8dfe8017 0x143a44bc4390b3d)))) (q (q (q (w 0x11342be450f8806 0x31a6563849e988f 0x2cae6cc8b2b0b3d 0x13f430a88ed08e6) (w 0x219c59486e909e2 0x174c55f873f0f76 0x236c1a186ad11ca 0x1aa448386cf1c3a)) (q (w 0x219c39f8e348ba7 0x1c6c47684fd0dd6 0x241c1a186cf0ba6 0x236c35686a911ca) (w 0x7ec0c345d39c3a 0x13f460941878ba6 0x241c476873f0686 0x61c38a871b116e))) (q (q (w 0x2c920c3ce1d11b6 0x241c47685d38686 0x7fc0fe87150e36 0x239462f8e1d11b6) (w 0x61e0fd88e9030e 0x23d20ffc3ab07ad 0x17cc2f688f1173a 0x23a447c831b11ae)) (q (w 0x61e0c388ff03f6 0x7ee1cf807b07ad 0x2dc23acc12f0eb1 0x61c48181fd1b56) (w 0x27f20c3ce1d11b6 0x11b433f41fd8912 0x148c61448b78c56 0x7dc23c859c91af))))) (q (q (q (q (w 0x23962448e1091b7 0x1eca2d1c3830b45 0xe0c3eb47b38706 0x1f3e1c187ce8faf) (w 0x2a92474c41d15c1 0x12246d948ed8d5a 0x23d60898ada91e3 0xd9246fc6bb11bd)) (q (w 0x1adc6cb43658d7a 0x23fe2078a2491f3 0x36c2481c6b119e5 0x181469a49078d7a) (w 0x211e0e88846944b 0x34fa4e2c5051389 0xfd44224adb83aa 0x2b860ef8b3c908b))) (q (q (w 0x368a592c1d91a59 0xd345d24b3d8d56 0x210e2a28842974b 0x15b2614c7191c15) (w 0x17822b4c56907ea 0x10122b6c5dd0d2e 0x10468c44058a0a 0x17d44ca45dd87ae)) (q (w 0x20c44845e18bde 0x179c4454cf39242 0x1cc4af4d2d9112 0x2fce06a8bf280e7) (w 0x34d627984fb07d1 0x2aa267bc01f19ed 0x1acc29681170966 0x365e72481a69a7f)))) (q (q (q (w 0x1f1a6d0c21705f9 0x2b1c17f47c7830e 0x1bfc2788335093e 0x7a40b94da38dfa) (w 0x8a40d281a70022 0x146c5544db198ba 0x1c545134db38db6 0x37fe34a86ca944f)) (q (w 0x12e2705c4750b3d 0x265c65f4e1d8a8a 0x18b41ac8702997f 0x5c007811a9c6b) (w 0x12b408c8d088237 0x7340f281708233 0xbac1884d098396 0x2ea424e4e498242))) (q (q (w 0x392e4e98a390a0a 0x61c392874f01ed 0x39662f889aa9ca3 0x49c72fc5531601) (w 0x21dc0ee88949cc7 0x74c0eb88749ccb 0xb8c2e94e659cca 0x225e44b85988ba7)) (q (w 0x399e09081291ca1 0x1b12734c5270e09 0xd1c375484f909e 0xb8c68383709cd7) (w 0xac41468dd89cdb 0x71c543819f0342 0xc34025812a8563 0x15c2644dd9861e)))))) (q (q (q (q (q (w 0xee45f84e6f80a6 0x15343854e718d82 0x36b43864e738daa 0x39d63ea83b09b5b) (w 0x165c2788a6b093d 0x219c3e183709cef 0x11bc23180149cf3 0x24fc31986fc9cf7)) (q (w 0x15f420185789cfb 0x289e35f8a269cff 0x2fea0a7c187029d 0x61c3924bfb830e) (w 0x360c3800c8e4b 0x1cd2394c1870e51 0x61c3954735830e 0x1cc60c387308e57))) (q (q (w 0x1e3a3c6c1870f19 0x61c3c4478f830e 0x1d2e0c3874a8f13 0x33723a6c1870e99) (w 0x61c54d4cdd830e 0x33460c38cd09537 0xc02130c18704c1 0x61c6dc4301830e)) (q (w 0x36e608287e8830f 0x25c26c2c8731b09 0x268a740c9750e2a 0x257a741c6410c8a) (w 0x2c3a742c0fd0212 0x3a1e2a58aeb03b2 0x1dee398877b0471 0x6bc0d880490e69)))) (q (q (q (w 0x3a26077817b01d2 0x55c0d780490361 0x3a2428780ed030e 0xfa43c887650ffe) (w 0x15e42be8e7f084e 0x29143dc876b0c0e 0xb0454d40498f82 0x49425c450f8fca)) (q (w 0xdcc00280488ecb 0x1e6c38786d71d0e 0x152c38881d9137e 0x1f9666b88728093) (w 0x19e2024c1d90092 0x1dd23ffc28b04fe 0x1c423bac2190e62 0x151463c4cd78aa2))) (q (q (w 0x3a1e2a2871098f3 0x7c00a801b1049 0x1cd41f44e89931a 0x33c02684231d17) (w 0x27042bb802d071e 0x291424f849d096e 0x21bc4388a3916ae 0x3a362a2847f10da)) (q (w 0x8d43238e2f16e1 0x11cc312867e9d1f 0x3a4e10882fc9d23 0x36ec019840f07a5) (w 0x69a74ac39501c2 0x2eb274bc291051e 0xac3ba4bad840a 0x2dc23bac2f905f6))))) (q (q (q (q (w 0x13dc54d8d9d053a 0x3a661a5833d0a0a 0x3a6e131826b06bd 0x1b0411f83c50bbd) (w 0x39460678e509d3b 0x3a7e2a1853d0fb5 0x2afc28480f317cd 0x29dc4dd4be793a6)) (q (w 0xd042c54ea1861e 0xe7408884aa8b17 0x12ac01983d29d47 0x1adc7224ea5873a) (w 0x265c722c6110c1a 0x176c03085d89d4f 0xec2754c6110c1e 0x32fa3e9c7db0fa6))) (q (q (w 0xfec1fb83f10bce 0x3aae2f789ae87e3 0x2762756c23316e1 0x153c5fd4eaf8d9e) (w 0x2a6a758c70d137e 0x1cd473a461b8c36 0x26cc70488ae9ceb 0x3ad610585be9d67)) (q (w 0x35ae2df8d6b0b79 0x3ade308860d04ce 0x176c754cea90485 0x3aee09084b89d73) (w 0x5c02e80591a11 0x1c6c23c86749a13 0x18343078365131a 0x9b47544ebd8c22)))) (q (q (q (w 0x3aa630786110bb6 0x3afe24e802d1ccd 0x25bc23f8cc31cee 0x165c45784f10a42) (w 0x14ec0e783490686 0x25fc4df8a6f06e2 0x254c1d58ea90d82 0x28e442b87c3056e)) (q (w 0x1b1442589ed109a 0x11e433a87191366 0x3af44d7860f0c1a 0x9b413382dd05be) (w 0x14ec0e78b749cef 0x17402c8a6f119e 0x90c4bf8e63137e 0x18442ec856d0d82))) (q (q (w 0x212c4f68707056e 0x19d438c89b30d8a 0x26bc307860d08f2 0x99c16e82df1d7a) (w 0x16c5ba4ea984da 0x39dc7544ebd80be 0x49c0ec8ce69cef 0x79c0b84ce78a8a)) (q (w 0x233c0e58171839a 0x5c02e805919ce 0xd9c121897f0ace 0x183c2ec856d0d82) (w 0x18441fd83f704e2 0xb7473b898d056e 0x3af202cc26d04ce 0x5c02f805b02e2))))))) (q (q (q (q (q (q (w 0x9b4138836707f6 0x10406b838682e3 0x15146e784bc8083 0x71c020865e839b) (w 0x2041ed81cd023a 0x233c0b8847703d6 0x23f425a8ce70ace 0x263415b83fb07ee)) (q (w 0x99c16e82df1cee 0x9c41b380590756 0xf1465743f784da 0x183c1fb897f0d82) (w 0x16602c861104da 0xe1a1fbc335169d 0x7c40a5810901fa 0x151464e897e87f7))) (q (q (w 0x12f64c686110c1e 0x9b44cb821b0b7d 0x86e308860d04e2 0xfea2b3c7071721) (w 0x5c44bf81cd023a 0x176c2b686c10756 0x233c0ef88af11fa 0x784446807f03b2)) (q (w 0x183c1b289af14de 0x1644c682b70c22 0x212c3d58bb682e3 0x23f636281cd90ae) (w 0x26bc25e8171045a 0x18444c6860f06ca 0x12f612a805882e3 0x39a25dbc31500b1)))) (q (q (q (w 0x26cc45785db0d16 0xcd41a18341045a 0x183c309837116e2 0x1f0c15b86110c1a) (w 0x2edc42b89350f56 0x176a0b8c1710d8a 0x5c44d786bd04aa 0x16602c86110c1e)) (q (w 0x36ea0b8c48910fd 0x95628f86b30912 0x212c38389ed154d 0x2a9e35e89af0d8a) (w 0x26ba5dbc60f0ad9 0x8b42ec86bd11fa 0x14ec308860f176e 0x2a9c2ed48fd80b2))) (q (q (w 0xeac1dc897f097a 0x183c02c853b11fa 0xd0c75940598c22 0x183430983350682) (w 0x23f6278849c897b 0x11fc2de8bd90e09 0x12f44d9896f0d62 0x183430983350686)) (q (w 0xb6c38e44bd8c22 0x69c4e680c10b3e 0x13c407388af131a 0x2ec45788be71b86) (w 0xe344b789b306c2 0x16fc2e086b70d62 0x99c1bc81cf04ae 0xadc308860d04e2))))) (q (q (q (q (w 0x95c2df40c185e6 0x3041a189b30d62 0x1f0c36186110c1a 0xfc4362884d10ae) (w 0x86a060c0591342 0x179c10dc9970d72 0x1644d080c1126a 0x95e2f38ea68183)) (q (w 0x99e19b833f0f1d 0xe60d180390341 0xc02138ca4d06e1 0x61c51243618aa2) (w 0x2ca411b864507e3 0x1c3438782fb0dd2 0x27b455f89d316e2 0xdc43dc87bb139e))) (q (q (w 0x184e1a186cf05c6 0x306060831b135d 0x265a4e6c08107b1 0x1644d08aa78bd2) (w 0xc6475b4bb7923a 0x2a9a5dbcbb70d56 0x3045db4aa79d6e 0x2f6623b8674976f)) (q (w 0x3aaa541c7291505 0x247402c89a1176e 0x3f43db40598182 0x1b4427b86e68183) (w 0x2ede09984c88f6f 0x3ae2657c5ed1341 0x1844136860f0d7a 0x26ac18d891d195e)))) (q (q (q (w 0x183430780590cee 0x32be2f289a084db 0xc6c18c8aa71239 0x26341b289a10d52) (w 0x1844307826d0e2e 0x39de11985d2954f 0xc6c18c891d126a 0x184430783651342)) (q (w 0x1dd2753caa71366 0x3ab417d830f019e 0x8f4607823705c6 0x1eac367834316e2) (w 0x21b44e988730e7e 0xc6449a423d9d5e 0x26ac35e89a1047a 0x26cc753898d0e36))) (q (q (w 0x3aa64a9826d154e 0x183c2ed822d16e1 0x1eac6578eab8c22 0xd0c3678c0f10ce) (w 0x26ac7548319126a 0x26cc753898d0e36 0x3ada136c26d154e 0x9b44cb86ab0636)) (q (w 0xb8c586426d8632 0x32be10582fe954f 0x23ea67eccfd06f1 0x26fc4ef88fb93c6) (w 0x3a9e19a837093c7 0x303a754c21105f1 0x2b3c1b84e799cf2 0x86c48e4eaf9d5e)))))) (q (q (q (q (q (w 0x3ade3a5882a9d67 0x1caa552c6b31549 0x1ba275cc7890462 0xdc2760c6d3067a) (w 0x32744d04ec38586 0x3b1e1c68ade9d8b 0x3b2611c874d0eed 0x376a765c47f1c95)) (q (w 0x183c6824ecd80d6 0x3b3e4c680590c1a 0x26ac2f885f71d65 0x3ace13689af1d9e) (w 0x17dc682cd051355 0x26bc02c860d0c1e 0x3412767c98d04da 0x164306860f0bd6))) (q (q (w 0x34164c6826d135e 0xdc43ba827505f1 0xc3c25e81211da3 0x1f0c3d5873f1472) (w 0x1b1442b884d1bc2 0x265c722896f08fe 0x24d417189530be2 0x3b3c13689af1d66)) (q (w 0x12c0908360897b 0x27b45b8830f137e 0x212c3d5873f13a6 0xd0c3628857109a) (w 0x19dc38c89b30d9e 0x180c30784bd1356 0x263402c89530c1a 0x26bc759893505c6)))) (q (q (q (w 0x36ac755436184da 0x26841b0897f0d82 0x24d413689af1a0a 0x78444643619d66) (w 0xd8422684770afa 0xcfc10982f8897b 0x8e43bb874d0e52 0x1c445a6829d0ba2)) (q (w 0x2dc40908129138e 0x254c30182e313ba 0x15144f68cb50e0e 0x109c54d421386c2) (w 0x265e094872a931b 0xdc45b8824b05f1 0x26ce3e187ab0e7e 0x1d6e6ec800d0eb5))) (q (q (w 0x73c0f08b211119 0x114454d488d86c2 0x4240604d0595b6 0x36ae0f08e0c8183) (w 0x39162c586871709 0x12f2755c05b0389 0x1b1442a8a450a8a 0x268433c8c9d12fe)) (q (w 0x24742fb85ef1356 0x164308860d0c1e 0x12f61b0826d135e 0x92418a82131269) (w 0x1eac4bf873f097a 0x26bc362884b10ae 0x19e472c421384da 0x15fc49a844d0436))))) (q (q (q (q (w 0x183c0ef84ff1c8a 0x9b44d780590c1a 0x350a10dc4bd06c2 0x39c0608a6900de) (w 0x30613689af00b2 0x47c306c0f50e55 0xcdc4678a8b0f12 0x7941058d4504ee)) (q (w 0x9644d0837706e6 0x21464e888d0e82 0x254c30886030c1e 0x12c17187c300b2) (w 0x2dc411680c11b5e 0x84c18a89350f56 0x2154522821b115e 0x215c39f884d1472))) (q (q (w 0x9b44d784bd0d8a 0x183c2f78ec480b3 0x30613689af0c22 0x1b1442587071c39) (w 0x26bc23f8059023a 0x247210dc36104da 0x86c4bf80c1062a 0x9b46d789ae8183)) (q (w 0x30449a8059023a 0x268464e821280b3 0x26bc02c896f04ae 0x166307861104da) (w 0x29bc060c17f06e1 0x12dc2168a5282ff 0x200428642138aa2 0x28c1e3421b8f5e)))) (q (q (q (w 0x95e1ea80cb0886 0x213a136cde5096d 0x12f627b83618da2 0x1ba2301c61f0dd1) (w 0x85417f460f8da6 0xd1c3014611867e 0x187e38c8a888c07 0x2052368c47307a1)) (q (w 0x2bfc2b647af80e2 0x183e19d860e911b 0x34d2190c3211081 0x182442048af8e6a) (w 0x2e044d848cf8c16 0x1b541f4491d8c0a 0x24d6388870f085a 0x171a4a9c6430e21))) (q (q (w 0x171e10882e3041a 0x143440087cb0725 0x1ec42d14393880e 0x168e2d188408a1b) (w 0x1f6a3e5c1f31511 0x22a2400c50509ee 0x17024b7c9870a4e 0x6ac3c2497f8c4a)) (q (w 0x1e2436c88408357 0x128420387c68db3 0x32bc62d49a1893e 0x26ae3128a93066a) (w 0x22523e5c5270f95 0xec4a549af83da 0x252e19f83708077 0x34a57fc2e51081)))))))) (q (q (q (q (q (q (q (w 0x1c6449b4caf8242 0x18fc2d14d43925a 0x1a742de45a38e12 0x31ce0908c728e13) (w 0x89a70ec02d1ce9 0x1ac44a84e458c66 0x280e49789311406 0x292139c05904e5)) (q (w 0x16457d40a580b2 0xd7602c835c95f7 0x2d821a8c05906a1 0x1645c94b6180b2) (w 0x214602c88509727 0x2ab200ac0590029 0x16400d4aad80b2 0x7e02c801e8037))) (q (q (w 0x3232675c05919d5 0x1646664c8d80b2 0x5b602c816c999b 0x31fa401c0591005) (w 0x1645ce4c7f80b2 0x374e02c8dd2973b 0x39ea670c05919c1 0x1641584e5980b2)) (q (w 0x33de02c8cf68563 0x210202cc0591759 0xba4190484185d2 0x210636988408643) (w 0x20525d6c0151069 0x374c00a8e7b803e 0x206a759c46708b6 0x3b1600a801f0036)))) (q (q (q (w 0x3782767c3ab0975 0x3b4e0c38de185c6 0x2eb600f801b1759 0x3b5600a801f0fd1) (w 0x112769c47f1da5 0xd0c3774ed78112 0x3b6634282f88ddf 0x39ea76dc78f0fad)) (q (w 0x1e3273dc0150036 0x226a76ec337067e 0x3b643754edf8692 0x3b860428a729db3) (w 0x33260fb84791991 0x1c14046808f0c6d 0x7fc25d4ee3834e 0x26bc4534ee5823a))) (q (q (w 0x7ac43a49af95ae 0x7c443b4ad783ca 0x226a56bcad7112a 0xb3c0614abb9576) (w 0x67c0d381b706ba 0x42441241b78112 0xb5c1394ee781fa 0x3bae12c8ee985a2)) (q (w 0x684046815b04e5 0x21ea776c35d034e 0xaa44284eef82d2 0x8ec05580629de3) (w 0x7c00d80208477 0xb3c1ae4ef3802a 0x11ac04780cd034e 0xac60ac82b09deb))))) (q (q (q (q (w 0x1fb277bc41107a9 0x2141eb4ef9871a 0x3bf601789a09df7 0x3bfe19f821505f1) (w 0x3c060f981f710e9 0x301c76ac01b1da9 0x3a2e1c88e8a9e07 0x29ba782c4210cad)) (q (w 0x30641394f07857a 0x4b41584f0986ba 0x3c2e14e82388563 0x3da786c6430e19) (w 0x7415840018002 0x156c2b08bac81ef 0x1c64230859a8563 0x32a665483709e1f))) (q (q (w 0x35a431286b10e11 0x3c4e0f987409e23 0x3c2e5b88f0b0e21 0xf5278acbf70bb5) (w 0x23a40224f17871a 0x101c10d4f198b82 0x377c27f8a3a9e37 0xd245bf4a3b88fe)) (q (w 0x1c5c5aa4b7f8d9e 0x3c76011873096ab 0x257a5ddc21d1775 0x176a78fc12d0262) (w 0x145443c4f218c9e 0xab415581ca9e47 0x118c23788789e4b 0x151c0ec8d749e4f)))) (q (q (q (w 0x3cae23c859e9e53 0x158443c4f2d8e32 0x3cc61c7821a9e5f 0x3562799c5611e1d) (w 0x373c4e04d5982ca 0xb2c4484f358a8a 0x3ce638c8d689e6f 0x72a79dc63304e5)) (q (w 0xef42ee4f3d854a 0x201c09688c89e7f 0x167c64885949e83 0x1bf41f583ef0822) (w 0x1f0c41f4c91927e 0x3d0e31e85da907f 0x13c73a4f458e1a 0x3d1e3d1830e809f))) (q (q (w 0x9ca7a4cdd30b2d 0xb0c3c64f4b8526 0x186e30c861a9e9b 0x7a7a7c12d1069) (w 0x3aaa7a8c5150a4a 0xa743864eab80be 0x3d5615e83769ea7 0x3c8a71ec5271c79)) (q (w 0xe5c2e04f238a4a 0x148c5d64f578c4e 0x85c5654f598a26 0xf6c21b83c69eb7) (w 0x18f42b64f5d87ae 0x3d8632e8d489ebf 0x3d8e110839f0b81 0x21e27b2c15912bd)))))) (q (q (q (q (q (w 0x1cfc7684f6788ce 0x1f5c3ef4f698f86 0x3c4c45947df830e 0x257a7b5c0e701e6) (w 0x4240c9815d1e92 0x170a7a4c0d703da 0x13a7b6c68b0d2e 0x12ec4e083110856)) (q (w 0x151c702404f88fe 0x15fc52383789edf 0x3dc60798a3a948f 0xb8c5c28ac70b15) (w 0x2e163208a9a958f 0x3dce28284f71535 0x39d275bceb70c41 0x118443c4f758c82))) (q (q (w 0x2ca44f78b689eef 0x9b6136857693df 0x162a7bcc46d0b3d 0x5740cf4f7b957e) (w 0x3dfe1d58f5e9efb 0x33727bdcf7b0f45 0x6cc3888429053e 0x1ff43fd876f10e2)) (q (w 0x210c79489c10806 0x764638854508fe 0x12746778f168807 0x1282214c4f10a36) (w 0x28e417e89a1005e 0x322c4484843957e 0x228266ec2b70596 0x32326fbc5471bee)))) (q (q (q (w 0x224423581b70a36 0x241415b82cb19ba 0x32361658376836f 0x49c6fb4cdd83c2) (w 0x5543af87729bef 0xcfc19b821909e6 0x127c00181210e5e 0x28e442182fb05fa)) (q (w 0x11fc56382e3157e 0x1d7e05480ca82ab 0x52794cf5f1349 0x116c2338335163a) (w 0x149c0db85971cda 0x3dac459811d1e3e 0x7b404280e701e6 0x1284798849e836f))) (q (q (w 0x2c7655f8a390b16 0x24147a483fb0161 0xe3c7454f3183da 0x3cc445983411b6a) (w 0x269479f85dd076a 0x12c08e87410bca 0x1e8c5b8830f18e6 0x11fc24b85a9163a)) (q (w 0x7b404282e312ba 0x15342a8853b1322 0x127c01783929d17 0x28e42c582fd0942) (w 0x11fc18787a3157e 0xa0c04b4f3185c6 0x5a42cb81a308ce 0x9642938f490212))))) (q (q (q (q (w 0xcd41a0820b1166 0x2141718db51596 0xe447ad4f5f83da 0xb5416782729eb7) (w 0x2f1c27d8934859f 0x28e43fd8873093a 0x11fc3d187a90f56 0x238e47189c085ab)) (q (w 0x29260f08a4919b9 0x9b42d082350db1 0x1c1c405830d1dfe 0x1fac51c87ab0e7e) (w 0x2922136c2e30fe6 0x174478545a188ae 0x1c1c4f68bc70e22 0x1b62524cb710db3))) (q (q (w 0x1eac3948b710eee 0x2b2c3f987eb042e 0x484094847f0942 0x9b424f46d99e6a) (w 0x128478d849e84db 0x3c2e1658e6c9597 0x15442a68b1d1e8d 0x21e258ec2e308fe)) (q (w 0x21e278dc5130a46 0x301c2cc8d570a26 0x8dc1d78bca9e8f 0x3e0660389909ed7) (w 0x3e0e6ab855b10f1 0x100e024833f0805 0x55c3dc876b0361 0x6c62978ef482af)))) (q (q (q (w 0x33a23b5c54d1e61 0x33a67998f3908da 0x3bd64c881ed1e8d 0x1ac479c869d1c55) (w 0x19fc36e8ee89e63 0x24143128ce91e72 0x3d1e19a81a699d3 0x7b477a8f811f05)) (q (w 0x31a42c54ef59322 0x13c429388b301e6 0x60e0c18d9a9f03 0x1b6c230846d19ed) (w 0x3ce479889271e22 0x2bc477e82fe924f 0x1bf26cdcabf1472 0x1ac431883970e12))) (q (q (w 0x2c7658e876a9dfb 0x37125d1c1e11745 0x392788c20b071a 0x1cd43eb4f318d36) (w 0x34d413683e89f07 0x1cd4395838f0fa2 0x11fc7ad86d90e52 0x3cd409081290a8a)) (q (w 0x1f46746893484db 0x3a361018e2b1201 0x3daa2e3c20f0b8d 0x314c24f4f6b8252) (w 0x1e743838ad30972 0x171a629c47f0f2e 0x1fcc3f587ab0642 0x295e52b849e8643))))))) (q (q (q (q (q (q (w 0xbf41078f830641 0xb8c3f9873f05f6 0x3e0e1da85de8643 0x194c222844916e9) (w 0xad459f81508ca7 0x3e1632b82af0566 0x127c250817d0725 0x2afc51c872f05f6)) (q (w 0x39245cc87a30a9a 0xb8c23f80030242 0x1cbe0268f748727 0x22f2556c4f11559) (w 0x194c7c24e49824e 0x3e162898ed49eeb 0x2eca7c3c55311c5 0x379c5e04bb398ba))) (q (q (w 0x19342b64bc18ab6 0x16c42504de7876a 0x3e2e326867c9f13 0x33bc7c6c64d0ce9) (w 0x31a46d04f8f90f2 0x49c7c34c6981ea 0x4a41188b989f0f 0x3e461718f869733)) (q (w 0x2a6a556caad0fe9 0x113e2278f938c86 0x39d41ee83e50fa1 0x170a1f2c0f5030e) (w 0x1f4635885bd1c8a 0x257a722cf9111a5 0x8942e14f9580e2 0x1742ef4f97873e)))) (q (q (q (w 0x261a7cdc3bd1f33 0x22ea7cec9150bea 0x1ac47154f9f9f22 0x23642fa88f31c57) (w 0x35e27d0c2030412 0x17dc4584c339866 0x8c4d04d799136 0x2b4c09481210fa2)) (q (w 0x36d43ce8c53071a 0x11fc4c782e305f6 0x8aa629c5a905e6 0x14bc76a422b8c4a) (w 0x17c44c34fa38a36 0x17d44854fa5931e 0x10b470e4fa7925e 0x24dc2fb890a9c3b))) (q (q (w 0x24642fb89a29f53 0xcc61cf83309f57 0x210c17d817d195d 0xb8c23f80f3093e) (w 0x1a745bd417d9472 0x18945498c1b09e2 0x3c542ef4caf8d62 0x3eb600b8d1a9e2b)) (q (w 0x2dea7d7cc751369 0x30d25bdc4f10dea 0x564047887908be 0x30d60d081a702ba) (w 0x26d27d8c6b11335 0x3e844804fb38bda 0x37127d0c5f70492 0x16c456f4fb58d62))))) (q (q (q (q (w 0x2e44994fb794d2 0x2652499c60b0c12 0x26aa7dcc9990bd6 0x3c4453449ab89e2) (w 0x16c417f4f1195be 0x1fdc39f8af11f77 0xe5c5b64fbd8ffa 0x3e2e22e8f8a96db)) (q (w 0x36927dfc45d0ce9 0x24d45a64da589e2 0x21e41da8cea9f83 0x1bc648286db0de2) (w 0x33ae381851b1f1d 0x21e436e851b0e01 0x2414327864d04e6 0x1a543784f8f958a))) (q (q (w 0x2d7405488d28de3 0x1fcc1d487c31396 0xb74040842907aa 0x379c1da82b70546) (w 0x146c67788790cfa 0x18b47c786f10e02 0x2b146758ac5092e 0x1bc623f8f711166)) (q (w 0xadc1d58a650cfd 0xd047de8a7d096e 0x22cc2a981d101e6 0x3bd423987cb11a6) (w 0x24e410886f11322 0x1bc623f8497170e 0x1e32675c45d1f19 0x3bfc1178f8f996a)))) (q (q (q (w 0x1eac39f887116e2 0xf945a687fd0ff6 0x844634873114ae 0x11fc17185451732) (w 0x266a1f2cf350242 0x1bc63788c69970e 0x224405980811be9 0x29f415b82c51f16)) (q (w 0x22cc74d80f303a2 0x3bd43e5884911a6 0x3ef649c83351322 0x11dc5e6c2d31799) (w 0x2c340f088910102 0x234c1ae81e505c6 0x3ef47b880491166 0x2e1c48289390422))) (q (q (w 0x1bc63788c69066a 0x2c945ae829f02ad 0x34668878d0ec6 0xcdc63881250e62) (w 0x1240ec8403067e 0x3b407a8f710a8a 0x1c1c4f68fc0801b 0x3d6c17e87350f2e)) (q (w 0x2ed409082e308fe 0x1ec7ca41258a8a 0x1bc438a831c82af 0x100e3268b72853f) (w 0xa7e14f86a90639 0x1bc610882e314ad 0x1d8e002899f07c9 0x11745324b738bd2)))))) (q (q (q (q (q (w 0x146c7238cbf0756 0x13c45b989951152 0x125c37f87010c56 0x37fc7b887150d52) (w 0x22aa5b9c7150d52 0x31a6354898916aa 0x13c437880f30bd2 0x1bc638a86a90e02)) (q (w 0xb8c2c58a371d59 0x1bc44ca896f1bff 0x2dcc36586950e02 0x1c54354829f08fe) (w 0x25be2f489308de3 0xa7c3788b73925e 0x3d6e32886748de3 0x784073865f1115))) (q (q (w 0x2e64586811d024a 0x232c1718f3509f6 0x1423f899f0ec6 0x17a410880490a8a) (w 0x39c32f4763866a 0x1e8c0f088431112 0x3ab4582811d0242 0xb8c1198f351ed6)) (q (w 0x1243b189951192 0x1d8e002833508fe 0x2a2445584f11705 0x1e740f687cb15a6) (w 0xb8c7c882f91196 0x17a4108847f1312 0x22a455f817c9707 0x3ab43e587a30f52)))) (q (q (q (w 0x26544c382e31ed6 0x11fc00287631706 0x1bc419a8715053e 0x1bc65678aea82fb) (w 0x2dca3b1cb0506e6 0x266a0bec29f02fa 0x5f614f817d19e2 0xa7e6b582870b7d)) (q (w 0x1ac434a86971836 0x3ab25b9c7150c4a 0x127c3f98b838f56 0x2dcc3654f9588fe) (w 0x1ac47e0c7151f7b 0x9fc2df417d82fa 0x146c382427f9ad6 0x8b47bf4fc38db6))) (q (q (w 0x5f60be831c9f8b 0x26f617d8bc51379 0x197c50f81e110f5 0x9b453280e70756) (w 0x146c76a842108ba 0x1bfc562870109e2 0x246c48b890d092e 0x22ec23f8ac71136)) (q (w 0x3cd408e82e31bee 0x11fc4de826c943f 0x217c3f449bd85c6 0x39c0a5807b00e2) (w 0x47450f8335137a 0x1a6434d87991e6a 0x2aec45d86cb0d2a 0x2b1c48c8df71136))))) (q (q (q (q (w 0x11fc25a8b8705c6 0x1aa4486891b1216 0x3e124dec9170e2a 0x7b45448d57180e) (w 0x242c7c888bb143f 0x360424f4a658e2a 0x24547de89bc958f 0x2484354871514ca)) (q (w 0x8b42b6417d82fa 0x1c441d5830d0c7a 0x1c1c4f68b4d15d6 0x15143f987eb0f56) (w 0x29962f98986937b 0x15145754bc5931e 0x11fc24f87eb13da 0x3e162f9898e9b03))) (q (q (w 0x295e23f8d8114ad 0x26647dec5ed1329 0x3f2622f80c49f8f 0x5f45338d291f8d) (w 0x3f1e2f289189a53 0x299e48f891714ce 0x301c44b855b1da9 0x38f629381e91c7a)) (q (w 0x3f2e22d85610b29 0x299a7e6c5e5122d 0xb7a533c17d1a52 0x34a606680c5054e) (w 0x4927e7cd111331 0x151423f82e31732 0x26a41088a5709f6 0x17cc7e8c0051332)))) (q (q (q (w 0x3f479f88069fa7 0x222432f80230102 0x47409084fb0f8e 0x232424f84a10b42) (w 0x37dc4de8f351732 0x151423f849705c6 0x147e88fd31f7a 0x3f463988edc9e7f)) (q (w 0x3cfe38b8f3f1789 0x3cfc5e28f711a3d 0x2f16533871702fa 0x7842288edd1495) (w 0x2dc44478c3b045e 0x1cc416a865f1a6a 0x2e6424d811d030e 0x172417183e51e6a))) (q (q (w 0x3b407a80e708fe 0x1400688d10a8a 0x1c5c4c78d111352 0xf963218b8485ab) (w 0xb52525c7bb06e1 0x197c44442d58be6 0x3cd446485a1023a 0x261c2a282e31bee)) (q (w 0x2f1407382d51332 0xb56533871702fa 0x4961ee85b10249 0x3cd413686d90252) (w 0x1e6448b890d1236 0x21ea5c2c4b5122a 0x22ec2d0811d0cbe 0x2f161718df71e6a))))))))) (q (q (q (q (q (q (q (q (w 0x24543cc8b8501ce 0x299c38b82d5123e 0x368a16ac17d096a 0x3bf431884131a82) (w 0x2e1636e8f3a94cf 0x3446318852f0df9 0x347e04b826506cd 0x1e8a6d1c6cd0e1d)) (q (w 0x2dc40908efd9086 0xb8c79a82331732 0x151423f8b871346 0x233c2e34f3b800a) (w 0x1fcc3f5804d0f56 0x295c3f787f51b02 0xcdc38084f1093e 0x142a2847f066a))) (q (q (w 0x4a44218a4a94af 0x3cd4002847f05c6 0x295e16386a914ae 0x1c0427881210fe9) (w 0x36062a286a9066a 0xfc08e8ad70295 0x1f444e08ba300f6 0xe343838a451eda)) (q (w 0xbec6da87970f3a 0x295c1738d810092 0x3cec36586950d2e 0x15142d486a908fe) (w 0x5544364a579ee2 0x37dc79a8129156e 0x247c5c3891905c6 0x15142d486a914ae)))) (q (q (q (w 0xe4c77e4a57800a 0xb8c1198ead1732 0x14371847f1346 0x31a42788f948727) (w 0x1aa419a83410e02 0x366c5254ba38d2a 0x2e626cdc47f1b03 0x4747094f3b85c6)) (q (w 0x27041bc8035007e 0x1c1c3dd8f6d0fa2 0x36d43cb8abf071a 0x3cec6cd82e705f6) (w 0x11fc34b8393058e 0x1aa43658b871746 0xb9e2d48a57000a 0x263c62981ed11a1))) (q (q (w 0xb1c0028d808727 0xb1c73681290242 0x2e8c17385530726 0x11fc3658b870d2e) (w 0x1452b85a90d52 0x3b52173c17d05aa 0x22ec0f68d571782 0x1a5434c8a671f22)) (q (w 0x295c17389150d96 0xb54354817d08fe 0x1ee46d5888e85cf 0x3ab408e89cf0cbe) (w 0x344d188d11e6a 0x1407389a9170e 0x1df63be82528727 0x21d443b885f106d))))) (q (q (q (q (w 0x1a6c040807b00e2 0x2b5c365814b0d32 0x37dc79a85a1023a 0x3cc07386a905ea) (w 0x19041d848778a8a 0x27b47568b4d0e22 0x1ee43ea89cf0e0e 0xb8c5cc8371030e)) (q (w 0x11fc1c982c710ee 0xe4e2a280050d52 0x8bc38887a516e1 0x247a3eacedd0c86) (w 0x39c2a28393178a 0x21de2ad8d028727 0x34444688fcb0b32 0x22c47c8852703e6))) (q (q (w 0x1aa43658695131e 0x3ab43d28ab694af 0x262457988aa94cf 0x1ec3e883cf14ce) (w 0x2ed44d7811d0296 0x1b2c34b8b871f22 0x17b46344ad78d52 0x171c17c4af3866a)) (q (w 0x168c55f8cc71747 0x273c4f688cf0b47 0x4a43dc87bb0e62 0xb8c5798e6d06e2) (w 0x1a5452b82c715ae 0x1aa423f86cb170e 0x3d407980e70b52 0x295e1c9800501da)))) (q (q (q (w 0x245444d8e3d1f3d 0xb9c1c980f314ae 0x268a173c2d502fa 0x21b475687111baa) (w 0x2e6409088430f46 0x16a423f82e31e6a 0x35ca1c9c0050a8a 0x34d424f4a579eea)) (q (w 0x8bc19086410f1e 0x20bc388833f066e 0x1e8c436837116e2 0x299c09088430f76) (w 0xb1c1718f351732 0x15142d4847f0726 0x21b455b4393800a 0x4a452b88431232))) (q (q (w 0x22ec55d811d0242 0x247c1718df71e6a 0x16a423f84b50726 0x147b885450e2e) (w 0xe3401187d08727 0xc842d284a11342 0x2e6453381211312 0x16a423f82e3176a)) (q (w 0x2aee4c58945122a 0x3ab41a083211595 0x210c3dd87a306e2 0xb8c3b581210252) (w 0xb1c55d85510a9a 0x263c48a89451316 0x16a4371847f0726 0x29dc75643938e2e)))))) (q (q (q (q (q (w 0x295c44789a31b56 0x79479a811d0cbe 0x26a4458800d11a2 0x3cc07384b5123e) (w 0xd42e1400d800a 0x1cc43ea476b806e 0x151400280ed01ea 0x2aee2a28b988fab)) (q (w 0x182c3048d5b105d 0x11fc17a8abb0faa 0x2adc39742f58a8a 0x27b45a689c10e22) (w 0xbd41b887b90e0e 0x1407680f508fe 0x345e282c70a8a 0xe4c07387170a8a))) (q (q (w 0x1ec1e587d0801b 0x52c2d286bd0bb2 0x299c08e89891eea 0x24544c784b5176a) (w 0xdda17acf91118e 0x1ee4129809f016e 0x1e9c4e787810542 0x1d1c321822f16e2)) (q (w 0xb1c398872b1dba 0x1af41d58d1a813f 0x8c44c48bcb0b4a 0x24540238f6b0252) (w 0x27e17b809e816f 0x1eec4e789ed0b45 0x1cc404f83710f72 0x26bc17a8551016e)))) (q (q (q (w 0x262c16382e31f22 0x14006898f122a 0x39c07980f501da 0x16a417387170726) (w 0x360be847f05aa 0x24c204fcb7d0971 0x1aa45c380b78bda 0x47432f887c85ab)) (q (w 0x24dc16a890a85cf 0x227216ac00d02fa 0x17741de83fb1476 0x2040f5865f14ae) (w 0x168445e811d10fa 0x12d424b89fb1e6a 0x24b42a2893711ba 0x2de38b8937016e))) (q (q (w 0x3cd42d082e71179 0x2dc073854513f6 0xb5438b892d126e 0x360be800d1216) (w 0x167a05bc411127d 0x2e1438142d583e6 0x1bf2173c35d0e02 0x9c42c540b7816e)) (q (w 0xb8c2c542f585c6 0x168e15e8edc8727 0xac2304c52705cd 0x1c5c2cf859d0a46) (w 0x23c20f42b183da 0x18c41cb852f08d6 0x1d1e10682f88e5f 0x1e061da845f1e2d))))) (q (q (q (q (w 0x26d23d3c1091771 0x340be89210be6 0x52c01f85c282fb 0xc723eac07b073e) (w 0x1bc45874a57801a 0x299e27481728de3 0x38e07184eb0929 0x27b455f8aeb05f5)) (q (w 0x12561b887b90f76 0x2aee171827105f5 0x2c8a27ac03d09e9 0x1c6445b4acb821a) (w 0x1f2e38c87ca916f 0x2d5256bc1f702d1 0x1fc6644af38d52 0x2d561048e8c9647))) (q (q (w 0x3e5a5bec71b1b3d 0x1c647484b858d72 0x2f063588d109773 0x34023e3c37d0f8d) (w 0x147284bc58d82 0x280e3718a029797 0x3562629c37f1ce9 0x1ac41734c69802e)) (q (w 0x1826358860885cf 0x1f2208cc6bb0231 0xdfc3e9437d86fa 0x186e302861a8f93) (w 0x6c23e9cbb91851 0xdfc49a41b18106 0x24d60f38c3486ff 0x13a614c1411dc9)))) (q (q (q (w 0x1ac45aa404f800a 0x2f9e1a68be696ab 0xdfa07bc0fd01ed 0x1c5c5c3437f905e) (w 0x17b44c74c358d52 0x73c29d8b7c9993 0x312e0e78c4a9a03 0x8c4688c4070f91)) (q (w 0x356e38a8b869ab3 0x144c2ca4d818d52 0xc640064d9b8ab6 0x1cd41bf8b90801b) (w 0x4a4090870713da 0x36d61b88bb50f72 0x1b626eac4631da9 0x1514002826d024a))) (q (q (w 0xbf2092cf350252 0x1cfc51c88431f12 0x32136c7fd0fee 0x154c55b46d98636) (w 0x8b47ba85da8fef 0x1af44f28b71023a 0x355c7814e138b4a 0x1b6c2898c909c7b)) (q (w 0x38f60f68e3c9923 0x1fde4f387a50fed 0x3cba728c3411575 0x9240924e758ab6) (w 0x24e44c889ad14ae 0x173c79441258db2 0x2dc438883ab045a 0x9b43d1886d169a))))))) (q (q (q (q (q (q (w 0xb8c4ae847f02aa 0x3cd409081290a8a 0x264409286d90492 0x1b640d48a571272) (w 0x9b455585dc824b 0x47409481210e82 0x187c4da8e8b11c6 0x257424b86e3010a)) (q (w 0x7b42b889ad14ae 0x24e417181251f02 0x9b636c85a908fe 0x195a471c71919d1) (w 0x8ec1ec856d087a 0x8ee1de823f00c6 0x1b5c16182bd0e99 0x22cc1a081891576))) (q (q (w 0x1d043e7823b1d0a 0xcc42fe8f1f1046 0xb8c12489ad0b92 0x2144da899b03da) (w 0xe3402d83d68313 0x14ec7a48f5f150e 0x21b45b88ab7045a 0x1d0474280850f46)) (q (w 0x2c745da4ce983da 0x2b5c79b8aba963b 0x2adc459853b0682 0x3dac421886d19d2) (w 0x4743588189134a 0x238c4da8b1d0242 0xb8c7c0826d1336 0x15c452b81ed08fe)))) (q (q (q (w 0x26b44ae8939024a 0x24e472286d90dc6 0x1c2438241258db2 0x12840c4c4f1071a) (w 0x28ec459426d9a62 0x238e03883d88e13 0x128425b838d18ad 0x2c7623f87f30ffa)) (q (w 0x25c2108023115d 0x18b4315893510f2 0x135c35087050ce6 0x68462e815d0616) (w 0x25744d684f1034e 0x192a339c35b0d6a 0x17446f288339066 0x15dc186842d053a))) (q (q (w 0x27b44058aeb0e22 0x1fcc3f58a390f56 0x79433987ef093e 0x4a445988d30216) (w 0x3cd451d89fb0242 0x16a4092847f0a8a 0x53a3f7c6d9136a 0x8bc1b78433057e)) (q (w 0x6bc0d981830e26 0x1eac3b7887118c2 0x1ff43fd85070f86 0x3e1c25c87f50d0a) (w 0x234c2a981d1024e 0x1f2c38c88b31dea 0x11fc49087ef1322 0x1b644da895d135a))))) (q (q (q (q (w 0x6820a7c125062a 0xd6c0188bf51eca 0xc60f6810b0a4e 0x2b5c13582a51805) (w 0xdac062828305be 0x43c4af80a30196 0x20432f847501fe 0x116c00a418383da)) (q (w 0x17cc49041af88ce 0x49418a86d9029e 0x26f45de85bc829f 0x368a0d9c47f0b4a) (w 0x13c43f5870513da 0x151423f8c7904da 0x12844348aea84db 0xf543d5838d061a))) (q (q (w 0x7844488081163a 0x8cc72383ab04da 0x248423f81b3134a 0x3f0c6778545062a) (w 0x53c4cd86250d6a 0x1c2436c812506b6 0x214455641b38db2 0x234c1548553024e)) (q (w 0x11cc5dc8ef50cea 0x18940d989910e32 0x4940a7899b0d6a 0x12820d9c6d9120a) (w 0x1cbc4de88790f02 0x17b445989a51b66 0x204391847f1476 0x26d42a285a11122)))) (q (q (q (w 0x266c18a89210366 0x1b644c88125029e 0x24c6d3801484db 0x68478f81b902ba) (w 0x149c1ad8031034e 0x3442018c1ed0216 0x1c3c250849f09b2 0x1c1c4f68a391722)) (q (w 0x1ee43dd86410c7e 0x22440ed837715a2 0x2ed408e81290306 0x234c16389ad08fe) (w 0x22cc49089b513f6 0xa43b480ba8507 0x127c4d0802709e2 0x1efc51c87490942))) (q (q (w 0x22440ed83770f76 0x47409081290306 0x26d4163895d08fe 0xa645981ed1242) (w 0x12ec2508d59093d 0x273c3838a390626 0x76c1bb87b90f76 0x2e1478f81831122)) (q (w 0x26b423f89a50b4a 0x22cc49089b5058e 0x15442a680290bda 0x234c4cd82830a76) (w 0xc449089b513f6 0x6cc4fd88d304da 0x1b64092814f062a 0xc60ae81c68053)))))) (q (q (q (q (q (w 0x90a05dcef10ce9 0x4966f38f8b0546 0x3cb406584471e35 0x224404081f711b6) (w 0x11cc38c82b7058a 0x4964248124829f 0xdfa0c1c6f106e5 0x2f744f68c5307ba)) (q (w 0x13fc39a85e91012 0x6ce0788ddf03be 0x9b61de824102a1 0xdda141c39f07ad) (w 0x26f44d240c18182 0x19cc1c8849d0bd2 0x11fc0ba81e51796 0x295c179892101ce))) (q (q (w 0x2ed40948029019e 0x266c4fd88d30a8a 0xdac0d988b286d7 0xa4067895d08fe) (w 0x24842a28bb50252 0x3ebc00689911336 0x1df20d9c00d1242 0x19e41168b4d056e)) (q (w 0x10843298de70762 0x2db441088790f8a 0x16a42e485a50bf2 0xdae67786250cb6) (w 0xadc04084291269 0x28e46d582531122 0x21cc43687c30f06 0x391c2e583ab0e22)))) (q (q (q (w 0x11fc1b589a50466 0x4a408e802901ce 0x234c0f28545176a 0x943128fc313f6) (w 0x5d41ad8bcb0056 0x4a435a82f30052 0x302012c545176a 0x2e343e1833919a2)) (q (w 0x77c27f87311026 0x3062a280f11bbe 0x33c06080251165 0xa409489ad12ba) (w 0x3d92012c545176a 0xa8c59f81c300c6 0x32c04682df054a 0x21e4054845f018a))) (q (q (w 0x22440f280810e5e 0x26d439185a11b66 0x22cc5e58023004a 0x4a446981b30182) (w 0x2ed44fd811d019e 0x26442a28a5705e6 0x344d6895d1242 0x3f22012c029096a)) (q (w 0xa2c6d840c18152 0x36cc38184d70dba 0x49c04f8c608367 0x17b4458409f8aa6) (w 0xf7607988aa86d7 0x13a40cf44299262 0x135e3218ad08867 0x5f6006817d1335))))) (q (q (q (q (w 0xd6c29381b31551 0x69c5d98e688367 0xd6c29386b51b2e 0x39c0f981b30e32) (w 0x5f60be80250052 0xdba0d9cf3d16e9 0x1cac3e18789068a 0x12e4118822f0ffa)) (q (w 0x3e1c093809f05d2 0x53c469855303a2 0x942b8847f1dea 0x3c4490895d135a) (w 0xa40be88b301d6 0x31d4490409f801a 0x27c075c9b5001a 0x1c64075409f801a))) (q (q (w 0x27e0068025013e 0x3401285711de9 0x53e4fd88d281d7 0x90a075c00d01d6) (w 0xed4225856d015e 0x31a400f845b0ca6 0x39d432f8bf512be 0x16945c28b6d1e3e)) (q (w 0x39c62681ed0d62 0x1c644da809f1242 0x3452b802501d6 0x36006814f0052) (w 0x36d43dd838f177d 0x962a2847f06e2 0x27e32386391a89 0x54c3dd86d70f0d)))) (q (q (q (w 0xb0463883730f12 0x95a075c76103c2 0x20c0d88c8b0752 0x15b2041c47703ce) (w 0x8b41d58c531e0a 0x1eac5ab8b71169a 0x190c388887310de 0x3da20a9c5450526)) (q (w 0x2adc04f88731dba 0x1ca40948f3482fb 0x257412485ff1046 0xa400680f501da) (w 0x22420d8c65b0db2 0x9415b80eb0106 0x24144ae84971336 0x234c25a80f501da))) (q (q (w 0x3cc45982e31bee 0xa400680e7135a 0x16a430040eb8db2 0x151404f8edd01d6) (w 0x61c39587311052 0x196c0d885c91ed6 0x26b44ae824908fe 0x3417180f501da)) (q (w 0x3d32075c6d90052 0x3b745af80250dae 0x17240a9877b0bfa 0x1cc42a282e308fe) (w 0x5f2012cf350252 0x20a401289a50bca 0x3cd409481870e62 0xb8c07589b50a8a)))))))) (q (q (q (q (q (q (q (w 0x26b4006895d0492 0x24e407a80ed1322 0x28aa012c6d90052 0x96012800d0492) (w 0x234c5da853b036d 0x3c4c4da811d13f6 0x3cc45980e70f96 0x1b64014800d004a)) (q (w 0x2afc3dc8ed0804b 0x3b745b887a3139e 0xa639882e30ef6 0x28ac36c80251271) (w 0x2322006c00d0492 0x2462012c8bb0bea 0x3ae2f089170bce 0x11fc56f8189093d))) (q (q (w 0x34362884d1472 0x24542f7898882a7 0x17ac2f7891e82fb 0x24542fb898e8313) (w 0x23442fb88ba8363 0x95e7d088d8836f 0x2d340e68fc50e21 0x212c4f687070a8a)) (q (w 0x301c6cd8cbe8583 0x1c64239812503da 0x27ec46482c11f3a 0x3436280eb08fe) (w 0x245438c8a1e824b 0x17d44fd80250582 0x11fc07586c5024a 0x36943824125801a)))) (q (q (q (w 0x19e21b7c6250d62 0x17641208b950792 0x1b74139864f1e42 0x387c181836f0d2a) (w 0x363c2de838d063a 0x95c361847f0b4a 0x49431286b1001a 0xdbc70e81528483)) (q (w 0x4841ad87110d9a 0x189435888ab0e1e 0x27b442a8a451bbe 0x151425c8b4d009a) (w 0x11fc362884b0e0e 0x172c388436f801a 0x11fc2a28b4d06de 0x212c4f68707000a))) (q (q (w 0x32ba1b7c00d0d8a 0x1c642398bb90176 0x213451c836f02fa 0x1894120831d0d8a) (w 0x95c361847f024a 0x1e7c17f40bb801a 0x1cfc079834115be 0x26a2092c6c510ae)) (q (w 0xdbe48d82418bee 0x25c56b81b90cbd 0xd6c29381a1034e 0x16620dcc1ed0216) (w 0x340a26cc5130ab6 0x1e8426c8e3d0bee 0x6247d585a516da 0x13660f68c330d62))))) (q (q (q (q (w 0x396a283c6b116f5 0x21da2fec88f1876 0x17dc2fe8ad70ac2 0x180622d8dca8bfb) (w 0x3b542ad8e5d1ddd 0x141c2fe891f0c02 0x7b40dc8d7909b2 0xb040db8a390362)) (q (w 0x387c36289fb109a 0x16945b6831d170a 0x30cc0c486b11f56 0x34361847f0176) (w 0x363c1438d6a8177 0x11fc16041b98b4a 0xef41c344d98d8a 0x4741d58cc28bfb))) (q (q (w 0x24bc2f389308c73 0x34b416d80828ca7 0x1dec14a8a6f03c2 0x10a407680f516e2) (w 0x26247db8de101ce 0x125c25a85e711ee 0x1405d824908fe 0x194c36288570f56)) (q (w 0x108c3e44083801a 0x150425b87651cfe 0x232c2a381d91b1a 0x11fc2f3899f1312) (w 0x10a653889888847 0xe3c24e8a250b69 0x1c3417b83e90d02 0xdc4739871119ae)))) (q (q (q (w 0x61c3bd8c87053a 0x3edc6f08c7301ea 0x11fc26c898b16e2 0x1eac3e180050b92) (w 0x213440e8a3910ae 0x1506362884b13da 0x261a2dac2c11259 0x1b142da85410582)) (q (w 0x2ec2a0c24908fe 0x14ec5fe4673801a 0xeac1c684b7093a 0x11fc2398ee10fda) (w 0x21344258a390e0e 0x1c6400680bb0d8a 0x20c339c6730d03 0x2d342e78b708107))) (q (q (w 0x1eac23f8995130e 0x1b14425870710ae 0x1b6404184228db3 0x2154522884b0e0e) (w 0x3433986530d8a 0xa4c01440838d02 0x262c4538ce11bc2 0x28e424e84f10582)) (q (w 0x1407680f5109a 0x11fc56f81250d8a 0x2eec2e485a90492 0x1ac431285bd071a) (w 0x2ec2d2865b16aa 0x16d43624423801a 0x34041847f0846 0x18942938c7e8847)))))) (q (q (q (q (q (w 0x19ce38c865b16aa 0x148c67b84731f19 0x1c6433989270a26 0x16946c785bd0846) (w 0x20c31286b10176 0xbfc105897e8847 0x54c2508335071a 0x1cfc31286b108fe)) (q (w 0x1b144268a3910ae 0x172c25b4153801a 0x173c14e877a8b97 0x27740268b710e22) (w 0x92423f8545169a 0x215c3d580050176 0x1b1442589ed0e0e 0x3f447b44673801a))) (q (q (w 0x2dc41718de1046a 0x3d433989891316 0x215c3d5815301da 0x92423f86c5000a) (w 0x108c04185a90176 0x173c5a64673801a 0x1b1442581cd0e0e 0x19cc498892d0a8a)) (q (w 0x108e211800d08fe 0x1f0c1718de11da1 0x19ce36288570e7e 0x3b451c8caf066a) (w 0x1b140028153109a 0x2ec124800d08fe 0x108c38c80830b52 0x3d642208ee082a7)))) (q (q (q (w 0x19d41688609124e 0x1c640a984731772 0x20c3128b550846 0x2ea041c65b0176) (w 0x20e0418153862a 0x9ca211c4d90019 0x136635a885118f6 0x182647985e711ed)) (q (w 0x1c02340c9631f71 0x55236cc69d0d1e 0x37dc7db884d1bc2 0x556171847f0d8a) (w 0x1c1c1eb81211d9d 0x212c6f0838d1086 0x1b1456f8fb7109a 0x2144aa82e308fe))) (q (q (w 0x3404180050176 0x22a42f888b08de3 0x330c1c681fe8e13 0xc5437841ff95be) (w 0x17c447946f18176 0x150434047139202 0x150600680830176 0x13c4d7811d0e81)) (q (w 0x212c3d587071142 0x1b143a4c57110ae 0x3b407a82e30a82 0x172405d895501e6) (w 0x39c00680830d02 0x150605d83150de2 0x1bc649b85eb1261 0x1d864c485eb131d))))) (q (q (q (q (w 0x34362847f0b69 0x127420086668b6b 0x335c278861507d2 0x190c15e87010dfe) (w 0x19cc01486d5066a 0x2ec12486c30e46 0x212c4f68a390d62 0x262c4c788531076)) (q (w 0x1f5c05c86cd1bc2 0x1b1442685410b52 0x3d423f800d0106 0x108c7888ed301da) (w 0x150435885c90b6a 0xa600686c5000a 0x1ca43bb85451491 0x1eac0aa80ed01ea))) (q (q (w 0x1b144258de110ae 0xa4378876108fe 0x2ec124800d000a 0x1ac478840298106) (w 0x1d220aac00d0a82 0x1724362802905c6 0x169435881250176 0x3d407680e70a82)) (q (w 0x31a2092c00d02aa 0x20d445e801f03da 0xed408e812708ea 0x3bec0ff83db077a) (w 0xcc456f838d010a 0x1d040988f4e82ab 0x39c4fd88bd03da 0x4941988b6d02aa)))) (q (q (q (w 0x150435880bb0b4a 0x210a092c00d0052 0x213442b87ab18e6 0x11fc36282e31bc2) (w 0x7fe08e89e482ab 0x17ac07388b11e26 0x39c07680f50e92 0x1bc4171858b02aa)) (q (w 0x215c3d5873f024a 0x16a404180bb0d8a 0x3400280290a82 0x1c54514402982a6) (w 0x6448288110107 0x1e3205dc01d0026 0x49619b833f09ae 0x4920a9c48d10bd))) (q (q (w 0x17cc49741258b46 0x100638b8a2882ab 0x14e2211c6db0df9 0x1f4414586f5007e) (w 0xe6c5a286cb0e76 0x145c2948ed489af 0x4142468ab88a83 0x1f4401f8c3e8b47)) (q (w 0x1694296839b168a 0x2f8c01f84aa8b6b 0x11d44484673874e 0x1b1439e88548dff) (w 0x226429688108e7b 0x1d2600e80130032 0x9ca3b0c5f512d1 0x2447a54765854a))))))) (q (w 0x6840d38edd02b6 0x1da601181150e62 0x3bca3b7c6bd0801 0x15e23bec5170a52) (w 0x8845f14781901a 0x149c45147878b4a 0x79f8a3e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10182836931262867980295),(2,67),(4,1108007568822427798),(5,9445872500154369015956),(6,139096274690133),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,1026913084621398046),(20,16979255381),(24,67103463518288104782012566),(28,8117414157133615939717),(29,98967322140813),(32,7342691439533838475398),(36,53330340913183),(39,6937351638104046737235724407554052),(44,1040433780048076967),(57,9150346249170507038840),(59,112713230590085),(65,1139547611433148629),(67,1013431976714674336),(77,118211392823431),(79,56631157473327),(80,8449559153044570308740),(82,4422080338314117699579800034803847),(88,549707643026093256057979797638),(91,633901773896676373164203933905),(92,1878068121400131637),(93,9335160519307457134676),(94,1121517267924459677),(96,7637672709877039988872),(105,129660319644891343849947155),(108,12483715221),(112,1098995421161300116),(113,117661972979867),(117,126459139391609),(123,8191345248616664244371),(125,132506252247176),(140,66498779337645340180627590),(141,954862087519248519),(146,122105677222671446645841952),(167,1116979577060253781),(168,1121523316177813670),(169,64381867651527906635710611),(170,1026919678670700585),(171,136349240860792),(177,140754200355045),(180,1013431976714305681),(182,125909182636167),(184,1139534415213011140),(190,1035951070872805472),(191,1441218404433502229),(193,423371353878691860),(194,175928101806101),(195,15089819494550180372486),(196,131952670613607),(197,837758051981418645),(198,139102516822173),(202,15680241429891399680048),(213,1022575346901097381969671741463),(215,123709689569413),(216,1080987067146510432),(217,8191151593832687255694),(219,1080956280149843998),(220,73753182900152591254454440),(230,25300811814),(253,15369552005),(254,1098996520873787525),(255,20804984885),(256,29058572326),(265,14094852772111974023247),(268,10773348923201055662084),(269,2515281263158786803703400460992540),(275,810742502202318980),(276,1026915284316102788),(277,76473450488720902581428356),(284,10847144907794660253702),(285,72544072333835562562683015),(286,563012082741035061),(288,131949516382249),(289,95668787273862),(290,126455515512999),(291,126456656355462),(298,1139534415213011077),(299,139099496538233),(304,307041168527758110209454997532),(307,1842030525804879918),(310,1121523316177625223),(312,20737130544),(313,102266259734690),(318,56494461720635688689786308427396980797),(319,73753182891143742128267432),(321,125907370049669),(331,139102651064477),(333,170427658133519),(335,73753182891143742732271784),(336,15680227885003563122702),(344,76473745582598280105418804),(352,1697984059621957714),(356,9298239956233342033961),(359,837766848812695697),(362,1153045214430625949),(371,77380587539282836839481501),(376,102266662445202),(378,382838957232488477),(384,34714098371530974360876913147404806476809793323014),(400,464162762820157606665100910309029334630406),(401,15975429839976319565850),(405,15369674899),(407,122060220784775),(408,1099005318040723589),(423,1585320401255530525),(424,851279847053607069),(430,1139514621251829917),(432,563016480049553468),(433,138551150149788),(434,1121527164602957921),(436,1564830),(437,1080949679388434460),(439,131952670613611),(445,80273342496835),(446,32040223973969267557703684),(447,1837678660996923463),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(457,169330495365149),(468,1026937276964839556),(472,1468229558850871302),(480,136351522562183),(483,1035945575865442438),(494,8486204891529061244949),(495,8389599326),(497,123709487833223),(498,279808000481105357465559973932),(499,1135039063399170237),(500,15053020595190753755202),(502,923326993851793540),(504,2211017883516157902312198535028742),(505,932334193106534532),(507,103911969390624),(508,986377388634980484),(509,60150036978055297937506438),(510,119860593524899),(512,1139547611433017557),(513,1108018014988288207),(514,14021056788617746849869),(529,9445872510601273245915),(532,1035953273654157408),(535,8377581055865370199753447348756550),(537,67405731997284298554245260),(538,1098999269787607236),(551,18777597050400550140588372530861391916),(576,1531274456948449348),(579,1751951388109856789),(586,423371353878822932),(597,120960574849172),(601,1130537661654278292),(606,563016479982395452),(612,122060220711062),(615,123709488226454),(619,5132066198221377685491792622289064),(620,77380587498728999716487330),(627,623996137740767002339090776239),(634,108313439338637),(643,841876909533052776727225999442),(646,262474119626695511910847709250),(647,18611342099260499994968268333337944110),(665,1135030266232471708),(668,8117526753722108256404),(672,9335047913926496157736),(691,1860038328989687878),(692,123160269340830),(694,130857387475110),(709,1387155418031472669),(712,123709488226439),(720,62128917299217),(721,139102516387987),(723,139104933036257),(725,1022576255403432186992226877477),(730,5132021627240884795634275759423645),(736,129757741613220),(739,6287809440369762416709180925820934),(741,12618072902607129206866),(745,68725986730022),(746,26390829465622),(747,8302025743298779676831),(750,1026937276561793160),(752,126459139006505),(766,1040440926202380420),(768,1013430876330262687),(769,1711436586065633325),(772,126459139350649),(774,119989023840511190087385094),(775,208915598770235),(776,1387164214124453908),(777,4612149935922680864816),(781,309519165997544756919495245870),(783,1139543211977179296),(784,13429734148748914294828),(785,1139543212245663940),(795,1080994217999302828),(796,896299347095511125),(797,1135037413527748780),(805,13503521126143398363182),(809,1035953270701367348),(810,131957436235982),(811,131957436039342),(812,131407076245678),(815,87421241950353),(817,68725181423645),(818,12684566560),(825,1031448574247477381),(832,131956832239737),(836,1108007568553951367),(872,132506252263620),(876,1153060608063275196),(880,138555311210682),(882,108312969494662),(886,1711436585126035516),(887,1711436585126035509),(888,1080990366486700084),(895,1117016416672743440),(897,1153060608667254972),(899,3383639),(900,1080989265364459548),(905,131956697489529),(914,1751936540138848260),(915,1121531005711491109),(916,1769950938648330244),(917,1787965337157812228),(918,4612100396326377136148),(919,1139536613564719249),(920,1823994134176776196),(921,3318039),(922,1842008532686258180),(923,7748447747163028619411),(924,15385147558008749203476),(925,1121526064957112516),(926,544988887400505376),(927,3547445),(928,92919471194260),(929,9445818464105330450577),(930,9335137994716412084412),(931,11363464594523139973161),(932,1139532212699037724),(933,1751958533056086060),(934,1769972931565568044),(936,3252501),(937,720662262109577349),(938,125908847091925),(940,15503909011),(941,767548818697252899169624965124),(942,139104663568468),(943,62871780364728738858016904),(944,1026937271393878057),(945,51681073348640),(946,860289795288826018),(947,9335174021313602404500),(948,164643002765990450574990197118850543018461476044292102),(949,1099004218327507077),(950,3514655),(951,1139547610426384597),(952,3350817),(954,51177306242105847302383458256748167174),(956,3252519),(957,252559716987521837668862312452),(958,9335047913926496059420),(959,3449129),(960,544988887534764064),(961,3547433),(962,15237560077027937501210),(963,1040457422299537541),(964,1783483730447679532),(965,15495814494059871223834),(966,1819512527466643500),(967,1842030525603495980),(968,14352044320389790793794),(970,118478862613607843522478096),(972,963862685744357416),(973,25636380763),(975,1139534415614607388),(976,140752589545631),(978,3137847),(979,8117414157133615865989),(981,3547447),(982,14499618272979467206722),(983,1134987379641188476),(984,14942340130748496445506),(985,218259904036963),(986,9003002017000365400221),(987,1711436585126027349),(993,3547457),(995,3689691126247949647876),(996,32040297760945562395926534),(997,139104395993245),(998,33853944789819434383802372),(999,216060880781411),(1000,76473007717332334281031812),(1001,9335137992516516233392),(1002,9003042556540481618053),(1004,3252585),(1005,14610298737421724516418),(1006,1878068121400131634),(1007,588028202835370778104799794103038349844486),(1008,1008928926910234782),(1009,3318097),(1010,25703186464),(1011,80273342496875),(1012,756685010740740136),(1014,132506252247209),(1016,1098996520874180756),(1019,508963388580601887),(1020,563003285574426694),(1021,3514711),(1023,1085498366040055973),(1024,119688268305299409180672066),(1025,1121523315976626344),(1026,12950091770787864870978),(1027,1026900988382969956),(1030,2891897),(1031,1445724208050700348),(1032,954843394345042004),(1034,1134987379439861884),(1035,1080944183911415920),(1036,963850593599782998),(1037,1035908187637710950),(1039,495449291633590304),(1042,1008886589873487968),(1047,25636462686),(1049,12064675088394053337134),(1050,810728206269186100),(1051,657604719426961424),(1052,15053047628335000698926),(1053,3481969),(1054,12081062043),(1055,3023169),(1056,1860055372158091323),(1058,557135889458790364289495687303),(1059,391842307860848669),(1060,132506655137927),(1063,563017031751532604),(1064,1139514621721690274),(1068,9335065928322052685958),(1069,138548934582325),(1071,63475173286816934754680979),(1072,125908377272456),(1074,15790975927630359339028),(1077,1085493419378909320),(1084,1117012568181407864),(1087,1139534415078768836),(1088,132506520920197),(1094,1720502064537452638),(1099,1153045214430617760),(1103,1008928925903593630),(1104,170430141186079),(1115,1139543211977056432),(1119,3578938595417709060116),(1120,711649014467035166),(1127,227056332455986),(1131,9445872500153832145056),(1133,1153054010859307153),(1135,120960709206197),(1137,13960265863),(1138,1139534415213011092),(1140,138554573168781),(1142,1121517267924459668),(1144,1121518367436087446),(1146,99515802632276),(1148,125908847075538),(1149,1725066680080195606),(1150,1531345375045763140),(1151,1153060607123661005),(1153,9445872508951535780027),(1155,9224493560170953719986),(1159,68725315641375),(1166,208924121587804),(1177,229260254863442),(1182,66524010504221),(1183,633901773896676373164203933900),(1184,9335178535360133562461),(1185,8120664096),(1187,959359089606967336),(1189,175925417607213),(1191,1080990366486618164),(1192,1099008066954502340),(1193,210014304976943),(1194,1080989266975072308),(1195,1135039062794535033),(1197,1080989269122555988),(1199,1116972980930379896),(1207,1035926877120135209),(1215,1139543212245418148),(1222,2251609936497483573855380341899308),(1227,14647106643978392584196),(1237,6247616059698279057977398100664340),(1239,88517128732700),(1241,1950091627557437481),(1245,175925887229981),(1247,25636610142),(1248,1540282755446382614),(1249,6383316631413488566420),(1250,1878069770868924493),(1251,25636356179),(1252,98966516506685),(1253,936835043887792261),(1254,13960265873),(1255,3383607),(1256,210015110307871),(1257,3416445),(1258,14056855885013754445856),(1259,7564052382712138514580),(1260,210014909112423),(1261,4462669916623847844076646281920645),(1262,27716730902),(1263,23019110422),(1264,8302039248048467902494),(1265,68725785681942),(1266,20804182038),(1267,170430141210655),(1268,105015374364819),(1269,12544348973408069525524),(1270,3383679),(1271,563003285909987388),(1272,68725785722940),(1273,56826191963905616159858828),(1274,954846142989500446),(1275,13960249513),(1276,9003074083391570157749),(1277,5839167519),(1278,1098995421160833157),(1279,117112082702469),(1280,23690330206),(1281,76471790025011701868167220),(1282,8744711522236567945300),(1283,9445872512251077689564),(1284,3137913),(1285,3137657),(1286,120960574963893),(1287,9003002015349151301716),(1288,21542846558),(1289,4169428083101051199520),(1290,9445746393866908729503),(1291,11879260192),(1292,1108003719927685270),(1293,1135011022027194523),(1294,1153054010859307228),(1296,549492487162134560),(1297,20804984882),(1299,139104932995287),(1300,140754200477909),(1302,1013397337400311944),(1303,21542944862),(1304,3449141),(1305,15348127970173423058976),(1306,7932847631706153353351),(1307,2548021),(1308,3416405),(1309,436896998315237396),(1310,175930249486368),(1311,3448953),(1312,3137845),(1313,1108012517094514854),(1314,3514721),(1315,3579082725449863135264),(1317,27917778992),(1318,2629941),(1319,127008023134358),(1320,228702445502496),(1321,210015110414430),(1322,3449173),(1324,623995532539951397781544075412),(1325,968383332164452484),(1326,9445818456959444811983),(1327,1099002018432434381),(1328,25636610158),(1329,8053489704),(1330,1026943867926872105),(1331,1004404982089474194),(1332,66524010545172),(1333,2793593),(1334,2629753),(1335,8120565792),(1337,132506252263560),(1338,562997785398607903),(1339,2629943),(1340,8302034746649542385821),(1341,7010478906672380297358),(1342,2213848006016092078100),(1343,85769960357916),(1344,81919253839900),(1345,25994340227052891329839108),(1346,120960574922900),(1347,8191070527389791600782),(1348,1153054010859290784),(1349,169328347742228),(1350,756686656652083240),(1351,136905640345652),(1352,1116974629257904180),(1353,9445872508951536042172),(1354,633901773896568258178059108436),(1355,139104663273524),(1356,544988887534665760),(1357,262470492037476332793191841836),(1358,139104663568436),(1359,115464959982556156892053524),(1360,1108020212937572502),(1361,3088693),(1362,1139531666433941652),(1363,32988905898016),(1365,1540340480276619346),(1367,436893147541536799),(1368,4612122919274464018464),(1369,117653515960360),(1370,716158662482231432),(1371,210014305050718),(1372,1139527817807241364),(1373,32988905996308),(1374,13758939272),(1375,3416373),(1376,1153060607593439420),(1377,9445872508950931939516),(1378,9445872508949925167261),(1379,4340851632354503067912448912916500),(1380,25692699239112873404039188),(1381,86321663098964),(1382,1108003719927292039),(1383,3137857),(1384,60479448154144),(1385,3514709),(1386,981901280825409620),(1387,123709958094993),(1388,3449209),(1389,175925014814737),(1390,8523395679379461947524),(1391,544983389372448788),(1392,68727664812061),(1393,1013396237888684168),(1394,1013428126947205270),(1395,123314603042287727034376258),(1396,1139543212849668321),(1397,25636356147),(1398,9335052421375286984858),(1399,9445872500154973159629),(1400,15384967400829514850324),(1401,9335178538108174434461),(1402,131407076188334),(1403,9445818464105330745541),(1404,8892267485169968095374),(1405,9445746390018014355616),(1406,9224371956933029240979),(1407,15237560097920202006581),(1408,1720563080452825110),(1409,83021986971678),(1410,32988704587808),(1411,1391681012522254396),(1412,1098999269652856979),(1413,27917778976),(1414,270245118056103968),(1415,270245118056071188),(1416,32988905865236),(1417,1711436584387518493),(1418,29139205857300),(1419,117111746961556),(1420,3121463),(1421,53329870954516),(1423,9076897086833086128283),(1424,87970997764241),(1425,1085491216597000332),(1426,60479649480735),(1427,210014908899359),(1428,208915598639164),(1429,792359005287492328952507793468),(1430,208915598770236),(1431,563000534983131174),(1432,563017029335293981),(1433,136903425425460),(1434,25637412986),(1435,131957436039345),(1436,32988905914400),(1437,3121473),(1438,76473745654667421699965096),(1440,114362498449541),(1441,2213848007116409012244),(1442,125909249728676),(1443,74357940935341590908985522),(1444,1108003719927218271),(1445,37783433282875301464260644),(1446,1540284404713799750),(1447,66524480405536),(1448,1387154318989631508),(1449,2271904730338006202848682145497134),(1450,139103590178928),(1451,3449175),(1452,68725315903519),(1453,72845344589573134576918664),(1454,175928370397215),(1455,67076517937190),(1456,76171329727819428086251716),(1457,4612235510914549547037),(1458,169328817643556),(1459,1134993975838171159),(1460,210015110307927),(1461,1139531116677685405),(1462,1139544861513105613),(1463,76473634987712128721838227),(1464,20804182054),(1465,76473745681695617137934504),(1466,8191138083033805144206),(1467,1724931989905834064),(1468,563003285909930015),(1470,1121528813467713696),(1471,562996688168656916),(1472,208915598770268),(1473,238051180060713),(1474,125909249466501),(1475,140754200461543),(1476,563003283091013663),(1477,118209647952019),(1478,436900847075950624),(1479,140754200477925),(1480,1540282755446382662),(1481,77380550699847784177729740),(1482,11879637126),(1483,563017030878855200),(1484,3468379744108309454855),(1485,113260906135695),(1486,1121523316177952936),(1487,115466436739913713867169852),(1488,12544348967910376710164),(1489,422001312409900258163981400172167417708550),(1490,562996688168853533),(1491,117658348167263),(1492,14020088513049064480837),(1493,1531305793096949828),(1494,981897982156111924),(1495,114860497212369227316109332),(1496,15385147558010427047996),(1498,51682885672982),(1499,122060220711071),(1500,1139543212245655728),(1501,1139536614974136489),(1504,9445872513899338244253),(1505,1135032458745356329),(1506,8523395679381877997718),(1507,1540284404713824326),(1508,12986944728738130296861),(1509,1918587497101152796676),(1510,72845455265533977341075592),(1511,896285051833737301),(1512,175930249314333),(1513,68727597662268),(1514,176480005619772),(1515,68725651243040),(1516,1153054011731837073),(1517,1720442135448969310),(1519,1098995421160382485),(1520,12544348966810663755796),(1522,66497856775239681491239059),(1523,1878069769794920477),(1524,68725181243421),(1525,436899746758918176),(1526,32988704538646),(1527,9076811512392852299974),(1528,1108009218089869510),(1529,1108003719121903763),(1530,87970997764231),(1531,131957435981998),(1532,66497856833789775383339156),(1533,33551491928950896100589612),(1535,210015110225951),(1536,12617996332615759978518),(1538,1153045214430601376),(1539,1153060607928934560),(1540,9445818456958974943392),(1541,9445746390018416705693),(1542,9445746396066401747101),(1543,14020088513050473963580),(1544,1135024764445753439),(1545,237502900961340),(1546,75564874335441879278280861),(1547,1108012517093662791),(1548,66497856896837421320347796),(1549,9445872513900143747260),(1550,841874186793267153695102640210),(1551,1108012517093875847),(1552,7010483411371250794591),(1553,117112082825397),(1554,8781690634858913120422),(1555,118211795779765),(1556,1540338834834382930),(1557,1153054011731746992),(1558,1067447680156934276),(1559,1013430327111630998),(1560,127008962699430),(1561,131956697530489),(1562,139104932913377),(1563,127007552766087),(1564,1153054011731607661),(1565,131951059410985),(1566,72846082459336082153635976),(1568,1080961229026295973),(1569,8781650092015765151889),(1570,4612077878328240087060),(1571,1585381974309847072),(1572,1099010815599329485),(1573,1153045214429700129),(1574,1117019159479066665),(1575,1108016365720871110),(1576,9002970490149545255045),(1578,1085494518889906311),(1580,1135033560404377661),(1581,77380587570812985120686244),(1583,140754200223957),(1584,170430141087775),(1585,68727597162525),(1586,25637544058),(1587,1130538760830238870),(1588,68010157747890537482051728),(1589,1441214007192395808),(1590,7932901679850289528979),(1591,968373436358566035),(1593,20804460563),(1594,136354743590953),(1595,14094443011074927771798),(1598,210014103674911),(1600,936862535100989575),(1601,139102516822221),(1602,9150589481488032718968),(1603,210027525054511),(1604,1396143375027191815),(1606,175929444007953),(1607,122060220391559),(1608,633901773675297423283908731094),(1609,23690199062),(1610,3579091739247529689110),(1611,208924121587772),(1612,1711436585461653564),(1613,208915598762076),(1614,130857387704535),(1615,968387732626989206),(1616,208915598639163),(1617,229256563884124),(1618,1711436585461653596),(1619,9150553421901131186296),(1620,1720550987703746607),(1621,1098998719897100436),(1622,210013029539887),(1624,127008492937429),(1625,1711436584051941421),(1626,25636356155),(1627,134702322122836),(1628,130857387729111),(1629,990910129817165981),(1630,544988887400054815),(1631,1026940575633997924),(1632,127008023158934),(1633,544983389372465174),(1634,77380144848943668064821359),(1635,25636487227),(1636,1080987062784229417),(1637,8154420226473410658320),(1638,8043748802220791185540),(1639,2271899778577775274351287710793772),(1641,981902380337037398),(1642,1026938370905522217),(1644,67076518019104),(1645,28992028766),(1646,175929444540433),(1647,9335169515514481582200),(1649,74961333834901890245099640),(1650,21542715414),(1651,53332152811551),(1653,1153054011597578447),(1654,127008023117960),(1655,1117025213370474616),(1656,1117019159478968361),(1657,1116968032187777040),(1658,4612122919274463854624),(1660,14942340134597927993410),(1661,1085493418707820751),(1662,3579091739246187642912),(1663,12987070831177568526368),(1664,1121528813466673185),(1665,1080983771162443888),(1666,435579043897361968613270922093486078681105),(1667,21542354966),(1668,67103426624814251550957703),(1669,118211795656837),(1670,114362967720069),(1671,13758505093),(1673,127008492937366),(1674,1108003719927685279),(1675,113812742217864),(1676,1026937276561686660),(1677,9076838540037124849798),(1678,1080949679254216732),(1679,7527131865269501272196),(1680,8855446084305950998664),(1681,122609439654024),(1682,13960265861),(1683,1026937277233332422),(1684,594274089346039146732810502280),(1685,1080990361252044841),(1686,1035953268285448208),(1687,463897152649953302),(1688,29319919527918515347783700),(1689,936857587298787463),(1690,123314344747336099095494722),(1691,1080981565091790889),(1692,1035945568818085929),(1693,604181540181999570305777287332),(1694,131957436063918),(1695,1153060607123431581),(1696,129757741613093),(1697,9482765963555997745204),(1698,170431214927919),(1699,127007553347720),(1700,1711436586065690677),(1701,88859811269304740122779671),(1702,515044718053547161499015979150),(1703,1585320401457291293),(1704,106389051217826614702506001),(1705,4219246330294658346999938901147780),(1706,1153045214564835488),(1707,1153045213557817503),(1709,1139547611298930919),(1710,1035950524204638342),(1711,1121513419298078868),(1712,756685010942066728),(1713,756692158707171368),(1714,76473782561672966145056988),(1715,1139534415078654100),(1716,9445872513900143747292),(1717,73753182891143742128226472),(1718,114856402354971225879183420),(1719,1085493418036592804),(1720,9445818459157528420528),(1721,1121527164602982497),(1722,29319919527919614859411478),(1723,756691605327175720),(1724,1080956280015626268),(1725,563003286043926557),(1726,1441214007192322065),(1727,7342560826347343609896),(1728,139104932995303),(1729,950348591616041092),(1730,1945617168344031263),(1731,1008898681883779112),(1732,9003096601389706944685),(1733,756691059061342248),(1735,1099008066954502308),(1736,1121526065091354820),(1737,1108003720128938134),(1738,7859128219301800099880),(1739,594282856124500891624589729940),(1740,1153054011597529264),(1742,8389599342),(1743,1153054010859307168),(1744,11363649242107861958661),(1745,25637642334),(1748,9445818463005751771311),(1749,175928370339857),(1750,210014841978902),(1751,8120606742),(1755,169328817643540),(1756,64381498707634834069553192),(1757,1098999269653364869),(1758,1121517267790217349),(1759,1004416529646256264),(1760,968387732627292295),(1761,15385147560759206117436),(1762,1099005318040944804),(1763,1139534415481462938),(1764,1153045214564941981),(1766,1153045214430625887),(1767,188572754436118),(1768,68727060586549),(1769,123709689569415),(1770,68010121075103512023670824),(1771,1013430876867518624),(1772,11438233373678686683154),(1773,716158662347915399),(1774,15385147558008279416877),(1776,1697904893777846279),(1777,3375225),(1779,132506654990502),(1780,68725651185696),(1781,120960574529669),(1782,1720563080654151702),(1783,1040449725517054102),(1784,175928370495517),(1785,175928370438173),(1786,8892344050210917433480),(1788,96723400747705694110318624),(1789,1116991674373030036),(1790,562996686692286493),(1791,463917494420447261),(1792,125908377288852),(1793,1067452079008948356),(1794,1585320401457348639),(1795,127008023019656),(1796,9335178530960543547549),(1797,1153045214430232721),(1798,175924612169745),(1799,127008962683044),(1800,1139534415078768788),(1801,51512635750937842113641072971841003573),(1802,1950091627557437460),(1803,127008023093384),(1804,139102516387973),(1805,8523413693780387496070),(1808,125908511531156),(1809,1121518367436087431),(1810,14899929223),(1811,549495785696673833),(1812,74357793383910848532627591),(1813,1139543212245663908),(1814,10551960965571011592209),(1815,20871856238),(1816,4949494796088970878297956299374724),(1817,1121530463808921815),(1818,9445872508950931742893),(1819,140754200461523),(1820,130305886814344),(1821,140754200354951),(1823,77380587629368026949394580),(1824,1108012517094137991),(1825,9003042556543770403012),(1827,463924093772152873),(1828,810734800184180759),(1829,15385147574503101579341),(1830,188022998622275),(1831,1387190602873348146),(1832,29140279599124),(1833,25637412989),(1834,139102651064525),(1835,117111948681414),(1836,1013429776952729733),(1839,1720563079982604310),(1840,127006747459719),(1841,210029672849439),(1842,711654512695975969),(1843,26296571781038489540403204),(1845,1711436586065559597),(1846,32988905996310),(1847,122060220211335),(1848,127008694296791),(1850,9150598493085333971064),(1851,563006584780136489),(1852,4612235519711112560688),(1853,1135026966690889852),(1854,633901773896676373163666931885),(1855,1585320401457225760),(1856,9482747966750479745108),(1857,131956831281231),(1858,1116979029250982008),(1859,210014103674967),(1860,1008926177124515936),(1863,67077121941551),(1865,11363649242107862130708),(1866,9002970490153370960005),(1867,8744747577974843482260),(1868,51510120437479476006584577754678140981),(1869,103915929854108),(1870,1040455773166313607),(1871,119687567288493311217205314),(1872,270243467513536534),(1873,14765695109),(1874,990909029970133125),(1875,21476384816),(1876,11363649245956354228265),(1877,8191250673024489439367),(1878,170431214952489),(1879,563012082740985904),(1880,7748189990480797316851808225034271),(1881,1135030815786934396),(1882,1099008066820259877),(1883,277331515939669825596911108140),(1884,2150098843603384418182525842767876),(1885,1540282755446358035),(1886,8191250680721137983623),(1887,56494056017969720086977076164397555733),(1888,1711436585125765173),(1889,175929444237357),(1890,1035947774888738918),(1891,887275652884635668),(1892,262474118076930293647676858374),(1893,15385147574503235821645),(1894,716158662347989127),(1896,53175367061162516977590561641689399302),(1897,123626574292487311370657813),(1898,981897982156013608),(1899,59243416400319521383055493),(1900,114859316620739711664037924),(1901,32040297805993102333558828),(1902,1819512527668027438),(1903,756690507694317608),(1904,132506252263593),(1905,344407298648360227072717044857660658319505),(1907,1008892638194090080),(1908,1085469776657326242),(1909,72844643581776435227148424),(1910,5131994375935408803559223275454609),(1915,1067465824917815432),(1916,132506252025925),(1917,13289160873),(1918,51675766787573561819203576823504060422),(1919,1387164214124494893),(1920,123705862881296),(1923,66528037167136),(1924,5131994375935777747448446611333268),(1925,508939746798649361),(1926,210014909112367),(1927,76473450434700800018735264),(1930,9076879075184429351078),(1932,623994323798500117755466940549),(1933,9335169517714511872120),(1934,1824030971037630470),(1935,1116980128896811128),(1937,9150598491985956544632),(1938,8191142590481790394518),(1939,9150598490336890331256),(1941,9445818456959310102673),(1942,9335137992517052792977),(1944,9113637413006729183379),(1945,76473450434699699634307231),(1946,53332153114646),(1948,9335178533710396661980),(1952,8412395414831426732062),(1953,1108012517094113391),(1954,14094420484831191548026),(1955,8117288054694178029629),(1960,1013431426018943123),(1961,210014908571687),(1962,175929444130848),(1963,132506520756388),(1964,9335065932723052249140),(1965,9445818463005819134127),(1966,1035945575193837702),(1968,114852565098909483380678705),(1969,129757741392005),(1971,9150598490336890830968),(1972,8782530966338520241272636886368262),(1973,463918595878305799),(1974,135805055565988),(1975,1585320401323089951),(1977,2535563671855448907461402672087084),(1979,74962293160180313788874872),(1980,9445818456959310471328),(1981,1400666216913584157),(1982,66499000473372251483439244),(1983,127004733988935),(1985,1108012517094449318),(1986,1080987062650011689),(1991,14906689644895398117420),(1992,47834460495903),(1993,2292187139941215097370564656316460),(1996,9076838540037124710535),(1997,1108012517093990535),(1998,1026943871618064480),(2001,9335047910075655233576),(2002,1080989269927862368),(2003,1026919682362253364),(2004,1080962877890699316),(2005,1080990365681393766),(2006,9076838540037124849811),(2008,1139547061609234532),(2009,1117024657037123625),(2010,1139537714687279268),(2013,11363649250904626339860),(2014,1035953266204901417),(2015,1153054011731837135),(2016,76473745668184818255823016),(2017,9335151509363181977757),(2019,1035920280856076328),(2021,1153045214430617759),(2022,1026913081601351720),(2023,1080990369707851817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692193 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1644485f1111d 0x1f5e19c83450f19 0x18ac641869f1ac9 0x1fd62ad84ee8fdf) (w 0x2f9240ec2e505f5 0x1eac66d4823820a 0x21a62a2870e9087 0x21de19f82c31575)) (q (w 0x212c4f689c70581 0x226636282c18a8a 0x22be4f28d4b16e1 0x3d12493c3bd0ad9) (w 0x24d634a869d0d9a 0x2d3a4b1cee9116d 0x1a7c47c49a18596 0x6c00f8384937b))) (q (q (w 0xe9e1d383a107fa 0x244217bc2f706e1 0xff41c34a1f8bee 0xe741ca848d0916) (w 0xf6c25683b5077a 0x8141c44a2587b2 0x1a8c24685df183e 0x12b425580370796)) (q (w 0x2c02512c6bd144a 0x15144f28dcf0f4a 0x292657e801e9457 0x4a416382bd0ef5) (w 0x1f0c4f2837116e2 0x1de44574a578f56 0x92c11c47798f12 0xd040bf82f9190e)))) (q (q (q (w 0x1ca43a7877701f2 0x1cfc3e180050e4a 0x2dc4171884b13da 0x5fe36288570f56) (w 0x1c9407cc74f01f1 0x121475d4725800a 0x1d3e0f38eec890b 0x1c441168f7f1699)) (q (w 0x1c1c4f6830d138e 0x2dc2457c545139e 0xb2c43d4a71845e 0x11240314aa9858e) (w 0xe5400d83c30bc6 0x40408888248893 0x2ab61a08db68bc7 0x28c0624b1d8042))) (q (q (w 0x2ab65568894967f 0x27b43838e630476 0x1b1442b873f1096 0x1b1442b873f163a) (w 0x2ece1718e1496f7 0x53436d848b0fe9 0x32c36b878b1e4e 0x1ddc448874d0146)) (q (w 0x8e415b82cb0586 0x1eec5b88371052a 0x1e5c55f8a31139e 0x92428f85c91b6e) (w 0xb8c02389b5135a 0x1ff44398e6311a6 0x257c53f83411766 0x4340a3814516f6))))) (q (q (q (q (w 0x92407381010222 0x7b43a04047863a 0x11223c5c9e71182 0x3a8c3c5823f00de) (w 0x147c36288570f56 0x123435186991ace 0x211a224ce110916 0x22444698a7f0596)) (q (w 0x1e2e0fb81ed03e6 0x1e2c0a5807900e5 0x38442468449136a 0x11e18e8249008e) (w 0x154c09389dd1bc5 0x51c11d831c80e7 0x22f40808111106a 0x1126023893900e6))) (q (q (w 0x52c01b83c11069 0x27b473188bd03da 0x1b14246884b0e0e 0x24e42248e111ace) (w 0x2a8c58e4037808e 0x2ab2023c95f0d8a 0x1cfc38389ed1cc6 0xf0636288571096)) (q (w 0x234c17183411d41 0x11c09883c11166 0x39c0808111021a 0x1eac4f24047823a) (w 0x241442c43c190ae 0x11c08e83c10d8a 0x103421d801a8783 0x1a8c7cd83c08893)))) (q (q (q (w 0xdc0238e110d32 0x4c47518834808f 0x147c03988bd025a 0xde01b80471272) (w 0x4346db8341114d 0x3bc52b404781ce 0x48439f83411b6e 0x295a1e0c7ab13ca)) (q (w 0xb8c6db82f90056 0x1eac4f281210e7e 0xcd449a87008f17 0xf04453852d0f16) (w 0x17245b88723045a 0x1eac4c786b3000a 0x1e2e0948c888783 0x215c42589ed0781))) (q (q (w 0xdc49689910d8a 0x1c6428f8a88806f 0x1fd61a083728783 0x1eac17188a1112a) (w 0x73c36288570f86 0xdc1e081f303da 0x1ee44e789e68ffb 0x22cc423c34106e6)) (q (w 0x7b40e787fd11a6 0x1ff601b83c103e6 0x20e2518c265012d 0x32b421688398f1e) (w 0x29bc38889c7096e 0xcdc19f89af0aa6 0x212c4f687070682 0x8aa52bc1cf0d8a)))))) (q (q (q (q (q (w 0x24d412c8e090512 0x209418e8ee900de 0x208c0d3876902b6 0xd04453852d0342) (w 0x23bc4c58005066a 0x279c463884b13da 0x4a4639873f008e 0x1eac5b8822d13ca)) (q (w 0x11e4c886c510ae 0x36dc17c802b02fd 0xb8c36288570e7e 0x5fc52b804682ff) (w 0xa44f28c730252 0x1eac4c5865b0b92 0x1ff44c886c510ae 0x1cc45e4047806e))) (q (q (w 0x24b449c83c103da 0x52a01bc037008e 0x25c0a8806b00ba 0x3a2474b8d970786) (w 0xf420b8e09104a 0x168c2558cab0d3e 0x14b40d081a7031a 0xcd41a088a7021a)) (q (w 0x261a023c6b31ab6 0x273c55f8ea91c26 0x49c3dc87bb118e 0x11c1718e6d06e2) (w 0xc6c48a82c7096a 0x11e3598d5b131e 0x261c115c5a509ad 0x279c4d783411d52)))) (q (q (q (w 0x1ee43dd89cf157e 0x11c0e782e306ee 0x263c18d8915058e 0x1af46ad876f125a) (w 0x2a2201bc6b3006e 0x1c6401483410f3e 0x2b2c037823a808f 0x2eec3bc82931e12)) (q (w 0x25b4488895b0b4a 0x47403988c311ce 0x259c3cf833f066e 0x4a40bf83411146) (w 0x215c3d58c7313ca 0x17dc01485c90d8a 0x5fc023802912e2 0x1eac4f28c730252))) (q (q (w 0x24a42e486c510ae 0xa401b897312ce 0x1ce3588d8e808f 0x7cc461893d1145) (w 0x24a44b9804703da 0x11e014803712ce 0x235c3cf889715a9 0x3aa20bfc3350682)) (q (w 0x7cc451423b84e2 0xb1c11d834102fe 0x25c417189691922 0xc6c6ad81631222) (w 0x259c02386a90e2e 0xa425a80371252 0x11e1718ea8806f 0x12a20bfc1010959))))) (q (q (q (q (w 0x9c635985170916 0x18221e1c101102d 0x17a44cd441796aa 0x6e631281b88c13) (w 0x1a9a3b4cd3b0b89 0x81c10483fd0916 0x18b4140867a840f 0x1dbe3cb8e928c5b)) (q (w 0x12a23bcc6db1ad1 0x6e40be479f8d3e 0x3c3c222867a8373 0x11741ec47fd88c2) (w 0x10a41da808511af 0x145c2948e88926b 0x3ba46d4827294af 0x189434e86dd1776))) (q (q (w 0x122c0a284ac955b 0x1652565c1ed0ade 0x119c2ca4b1d88b6 0x2cf434e89f896ab) (w 0x27e63128d691526 0x1002528c2c514a1 0x147c6b484018d2a 0x2dee3598e3e967b)) (q (w 0x1c025d9c3fd0711 0x100628f86b30802 0x353226cce3509b1 0xdca5dec26305a6) (w 0x14042bf4bbf8fae 0x2f7615c83768a03 0x1ac41a4bbf977e 0x12346c14be380ea)))) (q (q (q (w 0x2f9675184ad0296 0x12ac098812d0709 0x2c025f2cea317ca 0x23ee09389df11f6) (w 0xa7421688330761 0x2bac1868b4d0ba2 0x37b409489c70e22 0x196c3d583b18a8a)) (q (w 0x215c425870713da 0x14b45f2442d8d8a 0x232445485d1821a 0x1acc0e781d903be) (w 0x27b41d8483391e6 0x3e721d8c9cf0e0e 0x32d42e34b01885a 0xb8c24282f90f16))) (q (q (w 0x1e2e19a85c7905e 0x2d36064828d1a99 0x1b341398cc50e15 0x2ef43c58c1b1206) (w 0x27b4434470b8152 0x35a436686c51096 0x316c18484b08f17 0x332a184c39b0d66)) (q (w 0x1d243be88950e16 0x73c0ef81e11136 0x39342bb8579089a 0x27b45228f6f0a8a) (w 0x21543d5873f0e0e 0x1b8c36288571096 0x14b427886250052 0x2d32258c78b0a52))))))) (q (q (q (q (q (q (w 0x2144057846505a6 0x1d243be88951996 0x7640ef81e1113a 0xa4371873d039e) (w 0x1c2e294852d09e2 0x2a41118bbd04e5 0x2254665876908ca 0x78444e87490efa)) (q (w 0x1cf40e781d903be 0x306c481869d0d42 0x14b429484b10e16 0xa4371878b09e2) (w 0x12c658086250d66 0x6e2169c2d304e5 0x2c0425886b305e6 0x1a84184892c8d43))) (q (q (w 0x2c043128d690d3e 0x19447df43098962 0xc2452b81b910a2 0x23bc58086250d66) (w 0x33ac0be41b98962 0x12c40dc8a9314ae 0xf4a0dccb010c4a 0x320c040847d1556)) (q (w 0x12c60dc8c328613 0xb7a242c4850e49 0x2041ed46a18502 0x13c43cf87008e17) (w 0x1b1442a8a450af2 0x1cf62a2839b0d66 0x1cfc38389ed0b8d 0x1b1442b884b0f56)))) (q (q (q (w 0x77c4588d3f126e 0x256448f85450cca 0x3b522e3c3350372 0x9c43f483d3076e) (w 0xcac75180810612 0x15f4278844d0736 0x2aa43838a450af2 0x1b145a7884b10aa)) (q (w 0x12c419a85450bee 0x174444d43098b8e 0x17dc35988d91176 0xc240e781d903be) (w 0x34fc2da43098b8e 0x1cf40e781df1af2 0x12c418481891f56 0x6e60dc81b10372))) (q (q (w 0x1402184c55311f5 0x29c5de445388a6 0x1b0c21687228963 0x1f220dcc5710372) (w 0x12e625b84b9009a 0x3b52280c10d0955 0x17422dac46b08be 0x234448088b103ca)) (q (w 0x4441e145c78d66 0x1cf601587248787 0x1f5a2e8c6b30ba1 0x1d263d883731eaa) (w 0x265a3b4c39b13ed 0x117c6a3477d8242 0x1e7e3518b6c8f17 0x143c3a684550f29))))) (q (q (q (q (w 0x1ec476e83728a1f 0x114e22987488f2b 0x1d7a2e8c1e50ba1 0x17f41eb474988be) (w 0x1e1c042832b0736 0x14f41ff87948bfb 0x10dc2be8ec50a86 0xf5c13887c3148a)) (q (w 0x3c1c42b8855089a 0x1b1404287690736 0x24c44cf86811346 0x5fa3afc0050372) (w 0xf6c1de8385091a 0x1c4c0428ea307b2 0x104420685bc82ff 0x383c10185fc881b))) (q (q (w 0x23742fe89548e27 0x212c2f583b08bfb 0xb8c45743b18d8a 0x10b43af86c51096) (w 0x10b43af85fd0762 0x6e22fec1b90762 0x320a2fec5fd062a 0x10dc1e3801b0f3e)) (q (w 0x2143b4827107ae 0x22c23afc39b0d66 0x1a023cac8ab0bd6 0x17c42e3479f8ebe) (w 0x1c4c0ec81df1066 0x6e421685fd0f3e 0x41c25641b9896a 0x17ac445442d891a)))) (q (q (q (w 0x80c1048b448bfb 0x5f60dc817c8f3f 0x5f428f89bd1ac9 0x5f635980eb0c4a) (w 0x1f5e28f86b30fdd 0xf423f7c1110141 0x2342419c3db00ae 0x622434cd031f96)) (q (w 0x5f60be8fab02fa 0x26ea457c1b90851 0x49c4ee48fb8682 0x357477049978aa6) (w 0xedc56549bd943a 0x1acc50e8ee1137a 0x1a041e087190a3e 0x22be0be84b5115e))) (q (q (w 0x26f622e84690029 0x1d7a549c1f502d1 0x5f6457817d096a 0x178e2f18b091049) (w 0x22be0dc803702f9 0x3a24336866b0845 0x8fc55e83d90ada 0x295c75185e3077a)) (q (w 0x3e743598935010a 0x108e0be81b91f4a 0x2874770843f1595 0x147c35987190782) (w 0x1a8c34c8e408bc7 0x24d660f814a8cd7 0x1366137826b09b1 0x21641028f83040d)))))) (q (q (q (q (q (w 0x1a7c351866b072a 0x1acc7088d670d32 0x50c1c38a72840f 0x2a2442488590202) (w 0x3a8c12b8c330e32 0x12d42f141438a3e 0x95e0be84230286 0xd0458781db0f89)) (q (w 0x255423a82e30e12 0x39c086825702fe 0x5f43598143040e 0x50a0bfc4230a3e) (w 0x5f4211817f062a 0x5fe37b829e8287 0x6c2103c0cf0e49 0x16f431287130372))) (q (q (w 0x5f42d286b30736 0xef41e841b18286 0x9c408383891ba6 0x6c428f853911f2) (w 0x1c4c31988af044a 0x383c1cd82030b7a 0x1acc0be81430b4a 0xd040ef8b0c8287)) (q (w 0xb343a5879282fb 0x77c0f088748363 0xde45268ea88373 0x1ee212bc1df0682) (w 0xcdc17c429f932e 0x1dec3bb82170e9a 0xc3c0948eff0472 0x1eac39f8b7118e6)))) (q (q (q (w 0x138c298423985c6 0x13f43aa896c859b 0x108e4d8891d09e2 0x218a29cc489098d) (w 0x193462745e3947e 0x1dde34884c68cd7 0x127a3c9c3ab14e5 0x19643ff47c596a2)) (q (w 0x216613183eb08d2 0x122314c629044d 0x1ba243ac8d510b6 0x8b418682e90c36) (w 0x18f449785a50bb6 0x303c2aa854f1262 0x26fc4ec870d1e1a 0x22be38d89370d9e))) (q (q (w 0x274c45789d11259 0x1ee43dd89cf13da 0x2f5a457c3491376 0xd2448ec1df0a06) (w 0x90c08e8f24932f 0x176c11680610626 0x18f449785a50bb2 0x26fc3868c0f0a76)) (q (w 0x1eec4e789ed13a6 0x3abc1b889310f72 0x7b449b86cf058e 0x22f44cb892d0e36) (w 0x24ec4858349115e 0xc6c3638005113a 0x8bc75c48af8632 0x1e1451fcb71045f))))) (q (q (q (q (w 0x273c00286eb02f6 0x83c10689d30f72 0xb8c17d80e905f2 0xb1c1b887bb157e) (w 0x29343698a3e949b 0x1ee44e7800501d2 0xbe4107820d05f6 0xdc43dd8abf05c6)) (q (w 0x18546a4420f858e 0x16942df86cf0da7 0x82c10788a91156 0x8ec36482f9192e) (w 0x1eec4e98abf05c6 0xdc43dc89cf1d5a 0x3082107c85b058e 0x2fdc38882b3056a))) (q (q (w 0x8b40a885db0c7a 0x7b44f28b71023a 0x264c46a89a70b4a 0x196c363820f133a) (w 0x3ab44f682e30476 0xb1c1b887b9139e 0x2b42107c8af10b6 0x23c42ed853b0c7a)) (q (w 0x27945b8811d045a 0x16942c581d112ea 0x267445a89a7130a 0x1eec55f82e30d8e) (w 0xdc43dc89cf13ce 0x155418046c790b6 0x27944df8123023e 0x1c9251fc2e30d9e)))) (q (q (q (w 0x1cac3ed880109f2 0x325c51f44f9800a 0x274c756820f0d8e 0x1eec4e789ed157e) (w 0xb1c1b8823b0f72 0x22bc171885b000a 0x229c38d88b0841f 0x264c38d89b68d8f)) (q (w 0x1e14106822e947f 0x6043dc8b0d160a 0x3a4171817b030a 0xc8c5d1417b81de) (w 0x5dc11887ab0e7e 0x2ca45eb8b2f10ce 0x1b3c17180e902f6 0x5e43c28a9a82ef))) (q (q (w 0x352426a84310816 0x219c4df870d1652 0x1cfc15c82bf13da 0x2c3c17d8abb0f2e) (w 0x26a40bbc6cf02ee 0x5da0bcc2e30e36 0x1b1c51f81791316 0xb8c42d8005041e)) (q (w 0x3d843864177915e 0x1e5c39f89ed10ce 0x1b3c17182fb1576 0x2c342d28eb482f3) (w 0x303c0c08615122e 0x5ee3678b291a92 0x2dc4786804b0ef5 0x21743d589ed13ca)))))))) (q (q (q (q (q (q (q (w 0x3a4077817b10ce 0x1b3c11e891902f2 0x226c48a871b123e 0xc6c00281771246) (w 0x22bc171885b0d92 0x156c288859682ef 0x12ac3f784a882f7 0x8361638256830b)) (q (w 0x21d448e80491129 0x83e0bb88af10b6 0x264c4ba886b1339 0xc8e204862084af) (w 0x176c2ec80610485 0x1a2c34b8b608d8f 0xc9c0c7816a8d93 0x1123f7c1b501b6))) (q (q (w 0x994148828b0316 0x18dc1e483cd070e 0x1a2c35884c70d12 0x6d43f787010e06) (w 0x2e144af418b81b6 0xf3623983e3016e 0x1b6c23988f9016d 0xf341af46378a26)) (q (w 0x1a2c34b87011cfa 0x62c0b281670012 0x1b6c1f7848f1b8e 0x11cc482859903d2) (w 0x18da1e6c5130b2a 0x25cc3ae87ef8916 0xa41e6898290d7 0xf36289859510d6)))) (q (q (q (w 0xddc41fc83f0ccd 0x22144bd863f0596 0x2dc5c786bf1302 0x18542268b8708e6) (w 0x144c43ac6a90dfa 0x20fc1ba491d8db6 0x25ac4b882cb0c7e 0x2e3c34c86371106)) (q (w 0x345c38473016e 0x1bf419a8615123a 0x1b6c1e686a90e02 0x7bc2ca844d039e) (w 0x1c021bac5130b32 0xd045a743cd87ee 0x25c416583cd152e 0x50c451888308e6))) (q (q (w 0xf3628986db0052 0x26021fbc6b30fdd 0x8941fc46379342 0xf240048f6d0406) (w 0x22121f1c3e30992 0x11cc05b83e30c6e 0x7bc0e78375079a 0x6d40b283350b2a)) (q (w 0x16640f4816706be 0x144c38086fd051e 0x11cc31b41678db6 0x59c6e3888507c7) (w 0xf3436d8701066a 0x7bc0e781e906ea 0x59e28985950b32 0x2214495834107c5))))) (q (q (q (q (w 0x13bc0da84cb114a 0x59c34586910d6a 0x7a40f78375079a 0x16640e785950db6) (w 0x9bc0b541678a26 0xd7a0c5c0db0316 0x39f419385c30606 0x1a5c1e48701016e)) (q (w 0x62c26584c90d16 0x1b6c1f7848f1b8e 0x7cc2ca847302ce 0x244a0c5c5130b32) (w 0x6d61af83150bee 0x1a2c3808e7d064e 0x5241eb426f9302 0x1a9c2d285b7078e))) (q (q (w 0x1b6c1fa86fd016e 0x1ac42f889788293 0x5c0a443758052 0xc9c1af816b05da) (w 0x1b6c1f787011cfa 0xfbc137837509d6 0x26040f985130db6 0x24aa00bc4730052)) (q (w 0xcd4014835305ea 0x1a443808e7d036a 0x2604165801709de 0xfbc0f9818b114a) (w 0xa40b385990db6 0x5e289859508e6 0x11cc23a85fd111d 0x5c4428e710b2a)))) (q (q (q (w 0xa4289859508ea 0x11d40e78874802f 0x5240c589828293 0xa42ca85990db6) (w 0x279200bc513002e 0x59e17181499ef6 0x39f43808a0f06bd 0x11cc36d851307de)) (q (w 0xd7c18a8a1e82d7 0x13bc193818f02d6 0x5c1fb89710b32 0x165423983ef1cfa) (w 0x5ae36d85130e02 0xcd444181cf1341 0x5ac34c8b8f10d6 0x166436d8701016e))) (q (q (w 0x11cc23a83f712e2 0x2de00b85130b2a 0x2dc358895b0eb9 0x165400b847307ee) (w 0x17dc4c040178a26 0x5ae1598366816f 0x24aa0c5c559002d 0x1d720c7c9290052)) (q (w 0x2442006c983001a 0x20420dac96b0bde 0x244a137c1430052 0x17d44c1435f99aa) (w 0xf361d984c686eb 0x25e21f1c5f512e5 0x2c721bac91306ea 0xa246b543f78aba)))))) (q (q (q (q (q (w 0x15741e642898b7e 0x13ae6928388879b 0x1b422dbc55d1aa9 0x546818385199a) (w 0x2b522fec01b003e 0x131a31bccd30052 0x1ac42e18f6d0d46 0xff41c281708fdf)) (q (w 0x396456a801b003e 0x1a2c503483f88de 0x1dde345877690d7 0xf6243ac5eb1035) (w 0x1a54633491d9cde 0x21ac55086fc940f 0x13942b546fd940e 0x1c42435c4c9099a))) (q (q (w 0x21f2503c5490c82 0xed43354a0f8102 0x14742544a1f8d82 0xd2c3a34a4d874e) (w 0x1a5434f8c768e8f 0x282e5058c86952f 0x2a861c38389098d 0x39e2555ca410e19)) (q (w 0xd040244acb8d9e 0x2c761a180489603 0x17025a6c34306e1 0xbec10586850da6) (w 0x259a5a8c34305fe 0x177a5d1c0290286 0x1b041dc82050412 0x50c0c74bbd91d6)))) (q (q (q (w 0x1c6c5c34bfd9256 0x170c701873a9807 0x14541fe4c0f8d56 0x8241028c249843) (w 0x2c1468088ee984b 0x1b3c17185d316be 0x289c41a89090686 0x7431f88170632)) (q (w 0x206c11980190026 0x7418d87e91006 0x30fe10480190026 0x20d440d8e2f1d59) (w 0xc6c18c87e91006 0x4c00e82090d9e 0x240261fcc3f0032 0x200c40d8a270bda))) (q (q (w 0x4c18d87e90412 0x30fc484801d0032 0x313e2f48806987f 0x12c067802b0ef5) (w 0xbec12582950ef7 0x1cfc1b889e516ca 0x319443987c30f56 0x1b3c47082e30ba6)) (q (w 0x1fa2125c8ef0686 0x4c00e831b0bd2 0x300c1254c538032 0x204405d86ad1212) (w 0x176c00c8013003a 0x81410489050d7a 0x2aac5b240bb91ee 0xa448483430d9e))))) (q (q (q (q (w 0xc6c3f482110176 0x23dc35e85db0c7a 0x23ac104820518a6 0x241418c8835187e) (w 0x2ee00e80130032 0x1af42ed8669170d 0x1aac10185bf040a 0x8dc768424b8412)) (q (w 0x1cfc5b88c731d5a 0x1ba443387c30f56 0x92c40d86cf05c6 0x185431289090686) (w 0x2ec47986ab0b7e 0x23ac47082090406 0x241418c8835187e 0x2ee00e80130032))) (q (q (w 0x1fa2125c31b1209 0x4c00c824b0bda 0x92e05d8901003a 0x9a410482051e29) (w 0x2ec12588f70d7a 0x149461040bb920a 0x9a631e8d9c8497 0x155a470c9c91651)) (q (w 0x9bc5de4557900a 0x7431e8d9d1212 0x201647b80190026 0x23ba480c3b91849) (w 0x52c4f681ed16d2 0x22e408e80e70f72 0x243c7368abb06e2 0xc5415b88350686)))) (q (q (q (w 0x814101808504b2 0x7400c826f1212 0x39c5164aab8026 0x2b7c47788b9023a) (w 0xf2c3fc8b591986 0x383c7b688e7071a 0x2aac3f485f511e6 0x82410282030bb6)) (q (w 0x2404475826f1212 0x23dc009801d0032 0x23dc102856d0756 0xc5446c4013900a) (w 0x2ec00988dd0bde 0x7629280868033 0xb8c07680f50eb5 0x23640428258810f))) (q (q (w 0xadc10282030bde 0x29b405d801306e2 0x17ac20b42058176 0x4c1a189090b92) (w 0x4e00c80bb040a 0x127a00cc0ed0c19 0x71205dc0ed0906 0x81626480b10886)) (q (w 0x2132104c51d1809 0x274c5d744179946 0x110e362884d1472 0x12aa306c721170d) (w 0x103c2cc47f98a42 0x22e62888598900b 0x2e7a473c71d0b31 0x11d42eb49018d9e))))))) (q (q (q (q (q (q (w 0x29b60998ae4945b 0xe1c555c47507a1 0x257a572c013070a 0x21d635f86c110ea) (w 0x23040ea8ae5106d 0x2306009838714da 0x133241bcaab106d 0x21d40098389070e)) (q (w 0x230474481d91606 0x4c1f683f307f2 0xd0c5f648c1896a 0x341c1bb4aab85c6) (w 0x2e7e5b08cbe95cb 0x1ee41bb82cb106d 0x4c1c3838513ba 0x474099856b1182))) (q (q (w 0xfcc1c48387099a 0x21d429d801307f2 0xe1c43a84c6906f 0x20de41b80130712) (w 0x177c2ec82af0cad 0x196c2f88b9e90eb 0x230435c8cbe9183 0x1aac5b048c18be2)) (q (w 0x21e42f98cbf173f 0xfe41c5865b0bee 0x4c1f683f3070a 0x17dc4af4baf8dc6) (w 0x30862f98806980b 0x2ebc40a887f0c6d 0xfcc41b8389070a 0x21fe00983f907da)))) (q (q (q (w 0x18dc5cfcb9f1841 0x20dc1c2838b0cb6 0x4c1fc83ed07e6 0x196c3718b9e975f) (w 0x4c1c283ed0716 0x8343e88cbe973f 0x2054296802105c6 0x2ebc35684a9173e)) (q (w 0xbcc1c483850716 0xfcc43f8e890492 0x301400983f907da 0xe1c1c28efa90ff) (w 0x4c43f87e9173f 0x21fc18b883490ff 0x206c35e8874862f 0x257c13788c0975f))) (q (q (w 0x334c1c2838b062e 0xfb41f983f9106e 0x9be43f88350026 0x21e218bc6bd1a35) (w 0x1fa42fb85ed175e 0xfe41c5865b04de 0x4c1f683f3070e 0x17141438bf884df)) (q (w 0x157434445c59d2e 0x21fe2ac8688906f 0x2d82460c1d514e9 0x1e325d7c3d11c86) (w 0x444257495392a6 0x3fc087881897f3 0x2cfe0368b3e821f 0x30163768b3b18d5))))) (q (q (q (q (w 0x308655f89d31db1 0x2221ec43d0185 0xd0c5864c258ac6 0x314e1638b4c987f) (w 0x357a62bc16509dd 0x11142634c5b8912 0x132262ec6c10bb2 0x346a633c441088a)) (q (w 0x146400a4c719f32 0xefc5f74c778a56 0x18ec6cc4bef8d82 0x31ee15a865698f3) (w 0x31fe06a80db0339 0x8ba644c4e302e5 0x109422c4c8b867a 0x33222cc57f0af2))) (q (q (w 0x79407b4c918102 0x67c50d81a681ef 0xd240ed83789437 0x127c1c689aa86f3) (w 0x156400449ab8942 0x118438d85949947 0x32be3558dc49957 0x213439f89d316a1)) (q (w 0x158c1d34b5190ae 0x332e1dc86d0998b 0x12b25fcc39d17f1 0x1a8c2e14cd18a32) (w 0x1fe266ac39b1c02 0x14842cb47f9821a 0x10b635d842c99af 0x1c3266dc6a91f61)))) (q (q (q (w 0x27b427c89bf0862 0x1ee401580e90096 0x30fc5878bed0a16 0xb8c5828bd706e6) (w 0x89a285c3490d9e 0x17b44d349c39386 0x33a62f789a699c3 0x392a675c1d51c19)) (q (w 0x20342bf4cf78d9e 0x101627e84051a03 0x1332681c6c51271 0xfd429a4d07825e) (w 0x151467a4d1187d6 0x34ee0f08a0e99eb 0x333666683b30029 0x298c2f9822b125d))) (q (q (w 0x24e4359831b0d7a 0x20d45b780588457 0x3a743608bbb1486 0x1bc435885a50662) (w 0x13aa02cc9551f52 0x317421d805d01be 0x16940a8887518ce 0x1761dc86bf1ae6)) (q (w 0x24bc06fc5f314c5 0x196c46e805d0663 0x17b4531405d9272 0x24b402e893109d7) (w 0x2a7435f86cb0e2e 0x196c0c780591272 0x196c65886f080bb 0x10e42078bac9487)))))) (q (q (q (q (q (w 0x14445d64a9d89ba 0x167c23689e096df 0x27245eb4bbb8b32 0x24ec28a889d03b6) (w 0x11e47ac8bad10fa 0x2eec278846d08c2 0x27c262ec1a903da 0x352e2928d479392)) (q (w 0x167449d853b13c2 0x2eec2788c5d0562 0xcc2158c1ed0352 0xcc615889370d86) (w 0x2eee5ff87a518c1 0xac445e8e331256 0x1aac18d890b0466 0x24da62ec1631262))) (q (q (w 0x242c62e8d4d8bda 0x31760b189310636 0x317449d8fc11a99 0x58c18d89311216) (w 0x1b0c2754c5d8d56 0x13ae62e871b126e 0x24c1d285c51435 0xfbc29289da8b8b)) (q (w 0x16941cf8b6093b7 0x355429285c49aab 0xf9c63f45c58b4a 0x32bc2df841511d2) (w 0x171441a80db1386 0x1c6c638813d00be 0x1aac2d2831b0d7a 0x13ac49888af03e6)))) (q (q (q (w 0x346a1f3cc5d0e2e 0x21d22e2cc1f0796 0xef436383d90876 0x52c07e883504da) (w 0x1af438d8b610b8a 0x7cc35585a50636 0x1c5c2758931115e 0x3642136c3e718ba)) (q (w 0xc6c13683971c62 0x13ac49885a50d56 0x4243b5814a84db 0x22bc0f983e704da) (w 0x1c5c27589310b4a 0x554136c6ab18ba 0x24dc0aac6c314c6 0x13ae084814a87cf))) (q (q (w 0x24bc36185e914c5 0x2d5c4e089288b8b 0x22f44378521024e 0x9b419889bf1a8e) (w 0xcc62c184f10a76 0xcc449d851f031d 0x352c49d4331896a 0x24ac2ae8f59175a)) (q (w 0x14ec27884dd0662 0x1dae0fb8f2a8663 0x33aa4e1c2c51181 0x317629d89bf159e) (w 0xac445e831b1216 0x24dc38d876b10fa 0x63a0aac33102aa 0x31fe0aa893b144e))))) (q (q (q (q (w 0xf040a28e370959 0x24ec38b833118fe 0x24da0aac155151e 0x1b0c53181550be6) (w 0x20d20aac26d125e 0x147c50e4331825e 0x12d4460893b031e 0x21f416282b1117a)) (q (w 0xc6c485815511b6 0x289c49d48c187ce 0x19d420c8b9298ff 0x1c3431e84730b2a) (w 0x1b3c1bb87b913da 0x31fc371890b058a 0x21f40ea88c11256 0xc6c15888db117a))) (q (q (w 0x5560aa826d07ce 0x24da158c1350661 0x24bc0aa871b01be 0x311a06fc6c304da) (w 0x17449b41559926 0x24ec24b818f144e 0x9b66a68930831f 0x24c41368fc10b89)) (q (w 0x9b64858a8f1276 0x356c49b822b1251 0x2a3c49d86c3031e 0x2a820c7c31b04da) (w 0x8ae56e8139026e 0x9b6388857506ed 0x30247ac8f791759 0x7d42cf43318316)))) (q (q (q (w 0x1066174822e87cf 0x2eb22e2c6ad170d 0x1a3c40148c188e2 0x13b437048db970e) (w 0x12da276cb1f0d4e 0x35c2370ca53182e 0x27b45b44a8f88d2 0x39c41ca8bac9543)) (q (w 0x2c7e2448bef1996 0x1d5467d8a5f16dd 0x122458f86530d6e 0x1adc5268bac963f) (w 0x2dbe3138950949b 0x32c41dc8a9d07a1 0x1d542788d00982f 0x2eb428c889d03ba))) (q (q (w 0x113423b846910fa 0x242c3b4875519f6 0x305c49886f10bde 0x33b260bc39b0eaa) (w 0x75c54c4c47810a 0x21f45d68563117a 0x113423b84690872 0x3e9c658853b188e)) (q (w 0x2a6660b89550ca6 0x290c5f785591499 0x2c7c49b86f112aa 0x290e2448a99125a) (w 0x75c54ccbb71179 0x2ff422e8058963f 0x21f40ee8d00982f 0x13c4226805908ee))))))))) (q (q (q (q (q (q (q (q (w 0x2eb428d889d17fa 0x305c7ac892d081e 0xb40268bca83bb 0x1274026c4b71382) (w 0x202451c8707093e 0x11fc2a285771016 0x81423b86f09013 0x4cc0f28c8f149e)) (q (w 0x20245bc892b117a 0x24ec54e84f1089a 0x137c0ba84e3125a 0x774299840f0a62) (w 0x76c5a744df9252 0x1454165889d1392 0x116c2398bad126e 0x137c23a887d081e))) (q (q (w 0x2eb20eec1dd1276 0x2eb226fc45b1ce2 0x774207851108b6 0x151440685768a67) (w 0x14cc49684f1089a 0x7760ee8a431256 0xe6c35b85a516c1 0x1b0429c453392aa)) (q (w 0x20262a58ab08aef 0x24b40ee80df1271 0x202640488bc9563 0x2de635f81330011) (w 0x2e0260bc6bf0a71 0x2da2623c49d0b5a 0x1134278854516ee 0x77449c818f1562)))) (q (q (q (w 0x10dc60b853096ef 0x22f2298c40f07ea 0x392a63fc1d916f2 0x1c341878bfb0d0e) (w 0x2de45d64d4b8d9e 0x15c45bb892b0a62 0x24e40c786e31562 0x20242078a9d03ba)) (q (w 0x24ac2988bad18fe 0x1b8c558857116ee 0x103c0ee8939031e 0x77622684f1153a) (w 0x14c629d854b1531 0x152c44e8b6b1179 0x29142bf857d09fe 0x24e45fe86c510aa))) (q (q (w 0x2272404c6e3031e 0x13fc27788bd02ba 0x15f42bf853b0a96 0x2c7c2b188bc9533) (w 0x63c68141d783ae 0xac45274a9d8dc6 0x18946c78a030086 0x172424785a90d62)) (q (w 0x2ff4521805900ba 0x10e371818f1272 0x21540eb8a451531 0x2a7443e848f0db6) (w 0x11340ee8477137a 0x2141ec8d19125a 0x290c49480591dc2 0x194c5fe83b91f4e))))) (q (q (q (q (w 0x75e371818f1272 0x194e38286690e01 0x1a443518c9d0d3e 0x11743bc8bac8d23) (w 0x1894547867f03ba 0x24e45fe805903ae 0x20223bcc6e3031e 0x11dc5d6887d03c2)) (q (w 0x24b4226846908ba 0x24a40eb80591772 0x63c49c8bfd1486 0x141c62b48098dc6) (w 0x1c4434188bd0a76 0x16e41c2870d18fa 0x27dc1588eeb146a 0x123c31e88dd010a))) (q (q (w 0x3d8c15a826b0db6 0x212c4f6884d1472 0x24c42f7890b0d8a 0xfd40218659055e) (w 0x1de431288090cf2 0x2ee44968a431252 0x24e40eb8bfd00b2 0x1322021c6e3031e)) (q (w 0x333431e8dad023a 0x10c5d6844511ba 0x16431288090cf2 0x63c49c81d717fa) (w 0x1b1456c886f0dc6 0x10e371818f1272 0x36b408e8b490e21 0x1a8c362884b13da)))) (q (q (q (w 0x18f40218b6d0d2e 0x189435888090cf2 0x24e45fe805903ae 0x24c2021c6e3031e) (w 0x242c13f85ef0b4a 0x16e60f08a6e8a0f 0x2ff44968d430315 0x1de6371818f1272)) (q (w 0x1b8c0c785b91271 0x23746668ee09013 0x24b43bc8f390a46 0x3ba436e8a4300ba) (w 0x75c35886250a0e 0x24e45fe805911ba 0x17602186e3031e 0x237466688d71759))) (q (q (w 0x21f4404805c8ef3 0x10c15b850705b6 0x1640eb86b10c4a 0x1b8c0c7893917fa) (w 0x166016837c8087 0x17631e8cb9129d 0x16fc09b81390dc9 0x4cc32f41d78b7a)) (q (w 0x169415785de8a0f 0x195432b86c10772 0x195603d8d828bbf 0x20d2372cc671885) (w 0xfac44f48098202 0x253e0548bac913f 0x24e1cc8093083d 0x2623a1c4770e85)))))) (q (q (q (q (q (w 0xf146f7428d851a 0x2a3e0888c509407 0x316a54cc07b0561 0x15c41a81010796) (w 0x1ab435f8a8f099a 0x2a642448a431272 0x24e41ce8c5a951f 0x2a6652182b10222)) (q (w 0x2ad254ec10d15c5 0x132a558c89d1502 0x1f842564ab58d82 0x265c24b8a811562) (w 0x23c406f8a19125a 0x24e40c786ad0d7e 0x12245478a991486 0x23c406a83868fc3))) (q (q (w 0x2eb2478cc171c46 0x79c4e44a438a3a 0x73c2bc854b117a 0x2a6614e878c951f) (w 0x106254804109dd 0x2ac62ac855d1759 0x12a2571c5191ef9 0x23c44764b1f8d5a)) (q (w 0x290a478c4891b7a 0x7c404c4a438a22 0x195a063c0c70196 0x4244ed42b38566) (w 0x248a5a4c1f30022 0xa043b24b778636 0x11ac59f4281864a 0x11ae2a689be864b)))) (q (q (q (w 0x26da3b2c1df16c5 0x156c73d4b6384ae 0x14847054c178c02 0x124c5a34c4383ea) (w 0x31461a488a2968f 0x88c2df828f0615 0x1ae46c4428f8d72 0x205e137881698af)) (q (w 0xc2a20bc4170d89 0xd6635c822306b2 0x244a62dc55315a1 0x16f2633c9110052) (w 0x260a63fc6b7074e 0x107a64ec9730052 0xe0c57f4d438076 0x20c43d6874d0702))) (q (q (w 0x198420582790c96 0x325c21884d50532 0x1c341b88b291a92 0x27b43dd88670e1e) (w 0x1b8c3cb8abf0e7e 0x2d4a1c0c3430d9e 0xa6432e843109aa 0x1f0c1b8870f0e1a)) (q (w 0x325c42589ed10ae 0x1b3c6a4840b0dc6 0x21344e983431652 0x144428e8ed48707) (w 0x1d3616283788cbb 0x20941c286d1102d 0xe141eb47ad870e 0x11a41ed4aff870e))))) (q (q (q (q (w 0x20d26aac3951a9b 0x9e43744d598922 0x167213cc34706e2 0x147443c4d5b8ab2) (w 0x74453a4d5d8a22 0xd245ea837094eb 0x359e0ad81c897ab 0x3eaa006c6a90019)) (q (w 0x147c52b4d718312 0x2de62b18b7894af 0x2db23d3c1f10f4d 0x1c5c5bd4b6d8d62) (w 0x100638b840096f7 0x28b243fc48f10fd 0x124468341ef83de 0x33563568cd4945b))) (q (q (w 0x2ab211ecdd10479 0x1ab45124aad8026 0x27e635589f8944b 0x276a41fc463107d) (w 0x1b0411540118022 0x137e23384de8457 0x1ff241cc6071071 0x1c4c3af47fd8e32)) (q (w 0x5fe379817e8e27 0x6121fec3fd0bf9 0x1aac26b41858d6e 0x17f618c8d4689af) (w 0x114a043c005010d 0xa9c059445383be 0x2322153c0cd018a 0x2672379c8cb0bce)))) (q (q (q (w 0x26da3afc9a70bce 0x269a4edc9230bee 0x3b1c5a84d078bd6 0x1d44003800096a3) (w 0x142427b88010f92 0x2ebc1c6849d0a0a 0x330c4e083ab0856 0x213451c847f0052)) (q (w 0x14362884b0e0e 0x3dc01688fc8003 0x1f1a003cd791796 0x142424e86ed0812) (w 0x1a078c34901e2 0x2fd440b80f11ca6 0x48409481b703da 0x39c000811d024e))) (q (q (w 0x21344e98a3908fe 0xdbc362884b13da 0x16a401489db0312 0x3ea42d28b850d72) (w 0x2e42000cd711866 0x7cc00e83ab0a76 0xe346bc8b61175e 0x1ae40008adf17c2)) (q (w 0x213451c847f1f52 0x276c362884b0e0e 0x30cc6b885a50052 0x1e5a886c48003) (w 0x1bbc61086151a81 0xd0c4e9838d0936 0x286c14381a681e3 0x3a5c50d41898076))))))) (q (q (q (q (q (q (w 0x31c40a541b791d2 0x167a143c3cf0792 0x16fc34582870e3a 0x13c40c481b70b82) (w 0x1c07380f1093a 0xbcc5d28d7903e6 0x35c44ed85a50002 0x213451c847f1866)) (q (w 0x636180290d8a 0x14ec24e84f111cd 0x47461489c1071a 0x213451c847f0e82) (w 0xa4362884b0e0e 0x26da143c0010d86 0x1a04003836f9a0e 0xe341eb83bd0de2))) (q (q (w 0x3f40848adf102e 0xa418a828701ce 0x1bc2143c001010a 0x1e541b78ba5062a) (w 0xa1c000802908fe 0x1d041c68c28879f 0x2e8428480e7093a 0x1c1c4268a3908fe)) (q (w 0x10ae00086c51096 0x24ea24dc3151139 0x126c2158751862a 0x1e5614380010052) (w 0x22d442d80f31b6d 0x474171804e8f8f 0x39c07680f50e82 0x1eac3ca87c7000e)))) (q (q (q (w 0x212c38388570e7e 0xa1c00080290d8a 0x1c22003c3cf0b92 0xa1c00389570856) (w 0xc5472440078052 0xe341eb83ab0976 0x11fc5f38509093a 0x212c383884d1472)) (q (w 0x7b400080850d8a 0x216c4d0404f800e 0x73c458849b1e02 0x1f1c3a8428783e6) (w 0x1c0f98287009e 0xa436288570e7e 0x20045b340018002 0x127425b81ed0aa2))) (q (q (w 0x28e449987070e82 0x213442580e7023a 0xe343628adf1986 0xa477087ed0756) (w 0x1f64002800108fe 0x432d82490bf6 0x1e18a85c90b52 0x13e3138d431ead)) (q (w 0x127424f8c9b00b1 0xa1e50e800080b3 0xf3e2cb8571135d 0x12e4215c53b0aa6) (w 0x3b2c2e4800108e6 0x212c38389330d9e 0x127428484f709e2 0x11fc362884d1472))))) (q (q (q (q (w 0x1edc30a89508937 0x172437084b90d16 0x12ee23f82130b4a 0x1a2c7b6862912a1) (w 0x1e3c13b82528c4f 0x176c18f8293045a 0x18543348b2d0d8e 0x89c13487fe8c53)) (q (w 0x1f7431386290b82 0xbc01382870bf6 0x13c441087b30046 0x1e441f487db06fa) (w 0x12ec29d854d00b2 0x11cc32d849b071a 0x16942e485a90002 0x1b3c7658005000e))) (q (q (w 0x274c51c88570f06 0x27b4109884d1266 0x11fc362884b0e0e 0x9a660b8596804f) (w 0x28e44d7849d09e2 0x1b1456f884d01e6 0x4239847f0ae2 0xe5c01488d51276)) (q (w 0xa449d8f91071a 0x3d440278268850f 0x1b4445a8815076a 0x3cc4408849135e) (w 0x235449d84730ae2 0x13c0f682688937 0x29ac24d849f09e2 0x24ec7c888d5050e)))) (q (q (q (w 0x11cc23f8029004e 0x25a013c0070002 0x5644f981a10836 0x76c1b888b5066a) (w 0xb1442b8a6f0f86 0x4b432f88930d8a 0x2352027c0ff03da 0x212440a804f13f6)) (q (w 0x2dba027c0010052 0x13c4914269872e 0x2e1462b80070052 0x1e00080270b4a) (w 0x10aa013c82f0971 0x16401384f10a12 0x3b2c2e4800108e6 0x21344e98a390d9e))) (q (q (w 0x212c38389ed0426 0x27b4235847f0d8a 0x16a400386c51096 0x1edc13e8480800f) (w 0x11fc1f084f7097a 0x1b1442689d31472 0x7b42848b66809f 0x28e40a5849d135e)) (q (w 0x17c56f884d01ce 0xe3436283091986 0x3b843f683ab078e 0xa425a8571010a) (w 0xf3a13ec00108fe 0x13c428488950ab6 0x1c1c4f6821300b2 0x212c7658a3913a6)))))) (q (q (q (q (q (w 0x1b143678b59109a 0x134c000847308fe 0xa1c6748922850f 0x1c2d4802904fa) (w 0x17bc465428787ea 0x165c2ad83091176 0x4239827d03e6 0x1c143851507ea)) (q (w 0xf865d8884c850f 0x13c4215c509079d 0x172c529446b8aa6 0x11fc77c84a08937) (w 0x269c2f789230002 0x1d0225dc029000e 0x39c77081f30c72 0xa42f789230002))) (q (q (w 0x12f453584ba897b 0x12ee0148007134e 0x7b430083eb0a6d 0x12ec18488d504fa) (w 0x17bc4918287092e 0x9f60148007134e 0x1c1c13e847f0935 0x126e362884b13da)) (q (w 0x9f4000847308d5 0x33dc02c446b8a76 0x3ec03883c70842 0x11ac24e838d0da2) (w 0x213451c89d30936 0x11fc25a86c5009e 0x1c2d480010cb6 0x3b2c02c449b84fa)))) (q (q (q (w 0x11ac36782130977 0x196c2d4804f08fe 0x21344e98a390002 0x1b1442589ed0e0e) (w 0x108425c446b84fa 0xe5c24e8ec50a0a 0x12dc1d586d1071a 0x212c51c870708d6)) (q (w 0x11fc362804f109a 0xa1c2d480010cb6 0x1c24d899f04fa 0x13c2d68480800f) (w 0x274c51c84f70f6e 0xf3a027c6c5109a 0x127429d84f1024e 0xeac1c68cc3096e))) (q (q (w 0x11cc23f8ee10fda 0x213451c80eb0002 0x1c362884b0e0e 0x142477c849c84fb) (w 0x1b144268a3904fa 0x11fc01480eb0ebe 0x10aa13ec0070002 0x52c0f68c11024e)) (q (w 0x47429d80e709e2 0x330c25b8adf093a 0x3b843f683ab071a 0x11fc01484b5010a) (w 0x213451c800108e6 0xa1e362884b0e0e 0x1644e98a39188d 0x940f6859709e2))))) (q (q (q (q (w 0x3b2c013853b0aa6 0x11fc02786cf0426 0x1c00084730cb6 0x274c51c827d0b92) (w 0x212c4f68707109a 0x17d449140018d8a 0xa1c0008025933a 0x2e4a000c0070052)) (q (w 0x1184225400795ee 0x9f600a8816804f 0x1f72143c15d02b2 0xbea215c8cf0a1a) (w 0x1eac1718ed31d32 0x27b410988570e7e 0x11fc362884b0e0e 0x2cb413d8b6488d7))) (q (q (w 0x274c42b873f0696 0xe5c1fe427b909a 0x196c6658a1f1ce2 0x126e67283728903) (w 0x25e425bc02912d1 0x254317841e897b 0x399c1a18b8c883f 0x202c51c849d005a)) (q (w 0x11fc67f8d311aea 0xe7c2e1450d89fa 0x4bc09a88248b5b 0xc7e18f830e8b97) (w 0x3722192c08f0649 0x118438e45fb8a2a 0x19e2313c8970b2e 0x1ee430a89ed18ca)))) (q (q (q (w 0x18a63678373172e 0x3832082c1051611 0x201450a463983b6 0x11bc76246d18abe) (w 0xa40a1896a8dc3 0x167c606883e8e13 0x1a023a8c1f50a4e 0x5c40fa8f2d074e)) (q (w 0x1c244bd896b0a4e 0x5a62ac81688f07 0x7d4384897b0f06 0x149c0b447838a4e) (w 0x5a60fa802912f6 0x1a02370c4630dc1 0x3b1438b89a50e5e 0x1b842cb859f0aba))) (q (q (w 0x7d42938f2d02d2 0x165a0b4c02912f6 0x26943c184630aba 0x7d429387510e2e) (w 0x1c5c62146e182d2 0x1b844bd8143134a 0x60a0b4c16912d6 0x1d9c19a81d501ce)) (q (w 0x156c27287011196 0x1664762853b0db6 0x5a44458527112e 0x1c5c69f8931001a) (w 0xa44b58709134a 0x65c200400d92f6 0x1c5c47f800d16f6 0xa44b58709134a)))))))) (q (q (q (q (q (q (w 0x1a54514400d92f6 0x342cf819715e6 0x1c244d285270e2e 0x2dec4bd802912d6) (w 0xa4384896b134a 0xfdc762400d92f6 0x1c5c29382d4832f 0xfdc233819687ef)) (q (w 0x3438b818b0a4e 0x2b14318868087ef 0xfdc4d285270e06 0x13960ea8cd88803) (w 0x157c4658401066a 0x149c3668b550a76 0x1b8600681691116 0xd54340896301d5))) (q (q (w 0x26945e088f70802 0x62c0cb86e107ee 0x29ba0cbc00d0a4e 0xfdc4d2835583aa) (w 0x65c38c89a30596 0x3b12200c1691116 0x7a45b5859708b6 0x3429384011196)) (q (w 0x15742ac8ec48dc3 0x232a370c00d0dc2 0x2694006855f06aa 0x1c644d182cb07ee) (w 0x360b4888b032e 0x100446581e90039 0x294a006c6e1001a 0x1b120b4c427084a)))) (q (q (q (w 0x9ac16f419784f6 0x50c488427b84ca 0x79401843f79246 0x28fc1a08f0a8063) (w 0xc640c744018ae2 0x109e2ad88b8884b 0x1b86079885b161d 0x73c45a842505c6)) (q (w 0x1b8445a47518b3a 0x1b8617181cf03e6 0x1e0e0e8885b0305 0x224c16281db14f9) (w 0x2e1c39383db0102 0x1e5c4e78ead134e 0x22d442d80f30b16 0x39ec2cf85250826))) (q (q (w 0x24ec1718b771d66 0xb2417a47278632 0x2df445a885b08ea 0x1c9c2ad85fb0b3a) (w 0x355c18c893b16ee 0x14742cf42f583da 0x25d42138eb31cf6 0xbd60f68d5705ea)) (q (w 0x17a44d38e3b062d 0x92434786ab133a 0x3940a68e2c8bf7 0x20403883f31126) (w 0xf642b781470282 0x11cc34c869b09ba 0x2e3c6cf8a891102 0x17a455b899d136e))))) (q (q (q (q (w 0xeac2fd8b87134e 0x11fc45a84bf03e6 0x304417189090b16 0x1db43d18abf16ce) (w 0x1eac43987a90ff6 0xc6449d898513ce 0x17ee17a88d516ee 0x26745b181471c01)) (q (w 0x28a434c85e912ea 0x25d42e289a7156e 0x279c3d588730bf6 0x2ddc2b889851822) (w 0xc6449d82f511aa 0x1d42393cc5f0bf7 0x1c9c4ba81f30b0a 0x22d407987828b0b))) (q (q (w 0x14ec2ae8e7b0a4a 0x23542c2859d1ab6 0x1c9c4ba85fb05ea 0x29422c2c3191276) (w 0x7dc2c58893157e 0x167c45a885b039e 0xb8c5bb858505aa 0x1c9c4ba83191276)) (q (w 0x16642ac8eb28b0b 0x17ec18c893b0dc2 0x1d462c2872712ea 0x303408e81491169) (w 0x2b920a4c2e30012 0x224c26481d5023a 0x118423184370592 0x103c2c781491cf6)))) (q (q (q (w 0x25d42c287510b02 0xb8c2fd86bf0e4e 0xbd446a83191276 0x33ac449414996ee) (w 0xcd442d87a70f72 0x27947368815139e 0xb2608e8135025e 0xb1c1648ca31d65)) (q (w 0x15c435f858d147e 0x3aca17acb770292 0xbd446a458196f2 0xa7c67542f58b02) (w 0x2ddc23a8893053f 0x68217ac2f5130a 0x116c2338109050e 0x2054736833510b6))) (q (q (w 0x1c6c08e8131025a 0x2ddc2b88a3f058e 0xa1e0a485930b1a 0x2a1c0d180ab1a3d) (w 0x2aec0ae8031066a 0x20545fa80e70236 0x5da018cc6905e6 0xc400780b102ba)) (q (w 0xb1c759846708ea 0x16345bb8571147e 0xa1c0a485930b0e 0x125c17a88d508b6) (w 0x10044494031884a 0x5240f981f7116a 0x2732055c425023a 0x12fc44980b18756)))))) (q (q (q (q (w 0x261446a8c1119d6 0xf6c1cf8bc28237 0x4c4096881500f6 0xc44c2847f0236) (w 0x1ea43fd8b77147e 0x10944f289cf0f72 0x46e2b88149023a 0x34a40ce826502e5)) (q (w 0x224c28a80750112 0x205467582c90212 0x4cc09a812f11aa 0xcd442d87b90236) (w 0x2ac4f28e6d139e 0x1c6c124811d084a 0x15c40a48a3f058e 0x13aa055c03116ee))) (q (q (w 0xef440a411b80f6 0x46c0a583d901fa 0x7de07e81a082e7 0x52451f8bc316ed) (w 0x3d440c442878ae2 0xc5c1e583b5195e 0x5cc0388147102a 0x1aac2d281770faa)) (q (w 0xc45bb8249050e 0x52437082f30156 0x28fc5bb8ce10ae2 0xc621281490ae2) (w 0x17a44d38eb31449 0x1a8c24585bf133a 0x148425681b70312 0xc640bb81f3021a)))) (q (q (w 0x1c6c01889750d5a 0x2ddc12485710292 0xf442098d268063 0x52657d80fa8157) (w 0x33320b9c5211bd5 0x145427741b7803a 0x144447c428782ba 0x1f0c6d542c98916)) (q (w 0xc400089b885eb 0x269c2e785668797 0x1b1444c81cd1096 0xf2c4c989b90a8a) (w 0x1cd41bf8bc68803 0xe441c7870713da 0x11fc7498ac90f2e 0x1bfc2110a8a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(2,67),(3,77380550699847784177729733),(4,1108007568822427798),(5,9445872500154369015956),(6,1139537164662710374),(8,68009641239055924328562821),(9,163),(10,119860593524869),(11,1153060607929073883),(12,14647097636781151133702),(13,119860593524871),(14,1013431975707672733),(15,119860593524883),(16,702641815212294172),(18,1135032461698236537),(19,72846562295392469364818062),(20,16979255381),(24,138555177050236),(27,1139537711398125655),(28,8117414157133615939717),(29,98967322140813),(32,340322912878049595222002457726033773895814),(33,16980017204),(35,1387164214594281513),(36,53330340913183),(38,6936816843473529828925462234234901),(39,4612231015561058508885),(44,63145226128563981892316692146670911564),(46,8855468597904833110068),(57,1139540463600836772),(59,112713230590085),(65,1139547611433148629),(67,93694924242949546480672774),(73,8707854109071897763973),(77,118211392823431),(79,56631157473327),(80,8449559153044570308740),(82,4422080338314117699579800034803847),(85,1026942225304125638),(88,13959831623),(91,1080981566433968169),(92,1878068121400131637),(93,1531274456545533971),(94,1121517267924459677),(96,7637672709877039988872),(99,515044718053547153251739172996),(105,129660319644891343849947155),(108,12483715221),(111,136904298627124),(112,1098995421161300116),(113,117661972979867),(117,126459139391609),(120,126038965866607537734197269),(123,999920074226901139),(124,14315051718961883398148),(125,132506252247176),(130,1098999269652930707),(135,963869836059918422),(140,66498779337645340180627590),(141,87971467542661),(146,122105677222671446645841952),(161,139102516093015),(164,77380144799404073908699272),(167,1116979577060253781),(168,1121523316177813670),(169,64381867651527906635710611),(170,941305654742876182),(171,136349240860792),(177,140754200355045),(179,46732801187862),(180,210015110176847),(181,16040583354),(182,125909182636167),(184,1139534415213011140),(185,123709353599109),(187,1157563659410702432),(188,563012079855247380),(189,8302021238599640678559),(190,436878304268812317),(191,77682818994189793674821800),(193,423371353878691860),(194,8449599694788139319464),(195,15089819494550180372486),(196,623988277361495025147052269716),(197,1153060607929049303),(198,139102516822173),(199,136901278269492),(202,15680241429891399680048),(203,68727597342765),(213,1022575346901097381969671741463),(215,123709689569413),(216,277330607474187983474303238160),(217,8191151593832687255694),(218,1035944473803038804),(219,557140121105158535093331165341),(220,85771571437601),(230,25300811814),(235,73753182891143744476930199),(238,121510062096436),(247,1013430876867125393),(251,8117414157133615939731),(253,15369552005),(254,1098996520873787525),(255,20804984885),(256,29058572326),(258,549710363109187388973622886534),(259,3099179117818564100100),(260,1153045213960839328),(262,34155881083294467783729181),(263,1157563659410718876),(265,14094852772111974023247),(268,10773348923201055662084),(269,2515281263158786803703400460992540),(275,810742502202318980),(276,1026915284316102788),(277,8523395679379462021252),(279,262463237744544753136515039236),(284,8782545832500836828512826727710760),(285,3726512548007385628713),(286,68727060881461),(288,131949516382249),(289,95668787273862),(290,126455515512999),(291,126456656355462),(293,1013431426018992285),(298,1139534415213011077),(299,76171218578922891765350484),(304,307041168527758110209454997532),(307,1842030525804879918),(308,1099010815733571789),(310,14094753684674505842736),(311,80273342496881),(312,139102919499972),(313,102266259734690),(316,1711543788650840109),(317,131953946140840),(318,8855419053362740609158),(319,73753182891143742128267432),(320,105016045478050),(321,125907370049669),(323,75566165760667020611018909),(324,73753182891143742128193677),(326,918838238302544004),(327,8449626698792509481108),(331,139102651064477),(333,170427658133519),(335,47831507525649),(336,15680227885003563122702),(339,515045321926098099812703469702),(344,968372886065676340),(345,131957436039359),(352,207273444778071),(356,125909182669013),(358,9298167940976408625307),(359,837766848812695697),(361,8892168410377017901201),(362,1153045214430625949),(371,77380587539282836839481501),(376,102266662445202),(378,238050777309201),(379,1441181021038223381),(384,34714098371530974360876913147404806476809793323014),(388,712735),(395,9187519004479382159494),(399,170428396429334),(400,464162762820157606665100910309029334630406),(401,13429734148748914237484),(402,7563885733583007129735),(405,15369674899),(407,122060220784775),(408,633901773564549397697394901044),(423,1585320401255530525),(424,851279847053607069),(426,66523674959889),(428,9335083925129450070164),(430,1139514621251829917),(431,1026938374059925590),(432,563016480049553468),(433,138551150149788),(434,1121527164602957921),(436,1564830),(437,1080949679388434460),(439,1135039062928752761),(442,1117018066276122710),(444,1441220603456757777),(445,80273342496835),(446,32040223973969267557703684),(447,137490194890288136617767745308901263949830),(448,169882935935029),(449,1697925785841057845),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(457,169330495365149),(467,1031444175731146949),(468,1026937276964839556),(472,66527366488151),(480,1139543211977121952),(481,1080981018557595760),(483,1035945575865442438),(485,1135030809477701717),(486,1108009217821393103),(487,8302034753246812422172),(494,8486204891529061244949),(495,8389599326),(496,13909408032113662918716),(497,1117009262599110697),(498,279808000481105357465559973932),(499,9445746396615687774353),(500,15053020595190753755202),(502,923326993851793540),(504,2211017883516157902312198535028742),(505,932334193106534532),(507,6198664521646495924264),(508,986377388634980484),(509,60150036978055297937506438),(510,8302016736099391078512),(512,1135043453861421141),(513,1108018014988288207),(514,940937193163787259717503000608),(518,1099004218328096973),(523,68727597793372),(524,262463237486290336104581316612),(527,72845898136035275568423069),(529,14020660529033867255905),(531,9445746396066267529375),(532,1035953273654157408),(533,567659611894114294978831787170373013356594),(534,120960574726291),(535,8377581055865370199753447348756550),(537,67405731997284298554245260),(538,1098999269787607236),(542,63174011819632395212128392),(545,4612231013362102345748),(548,1076480171736342663),(551,18777597050400550140588372530861391916),(553,7140200496266596183360915615793181),(556,871611341558262914637088686096),(565,8295815049477271720431909322899509),(576,1085494519159070935),(578,846779399838072838405339791364),(579,1751951388109856789),(586,423371353878822932),(589,51681073299478),(597,120960574849172),(600,596749970605233053198351302801),(601,1130537661654278292),(603,1139536064278200407),(604,6936846558568276579038940627583052),(605,4650222659586080175621638772194707298239266894),(606,1139536064413335652),(612,122060220711062),(615,123709488226454),(619,626472924587502962603959156904),(620,9445872508950931792053),(623,8523409190181498421300),(626,549490835612491793),(627,623996137740767002339090776239),(630,76171403532808471092543643),(634,108313439338637),(636,2535563671855190644012429787316228),(640,120960574849181),(643,118208171507857),(645,563008231094616093),(646,309514329740850469240918245404),(647,1248986026960004440160805156344218424306925608),(664,7932991763383883391028),(665,623994323872363677236350361652),(668,1108007568553976006),(672,9335047913926496157736),(683,2150173131189928875084353894891550),(692,123160269340830),(694,130857387475110),(699,1040453574143418566),(709,1387155418031472669),(712,123709488226439),(720,62128917299217),(721,139102516387987),(723,139104933036257),(725,1022576255403432186992226877477),(726,1099004218327728261),(730,981899629007347752),(731,1153045214095073440),(732,66526963433489),(736,129757741613220),(738,140754200355029),(739,9335133482313106833436),(741,1008924524165496928),(744,1139527814586032285),(745,68725986730022),(746,26390829465622),(747,8302025743298779676831),(750,1026937276561793160),(751,1080995317578129614),(752,126459139006505),(753,3121273),(766,1121482077511598172),(768,1013430876330262687),(769,1711436586065633325),(772,1117018059967356969),(774,9298280543613355876576),(775,208915598770235),(776,1387164214124453908),(777,4612149935922680864816),(781,309519165997544756919495245870),(783,1139543211977179296),(784,13429734148748914294828),(785,1139543212245663940),(787,76171477234214174658781344),(788,8892267489015909285920),(790,77380587593335930254500013),(795,9335034403677772824780),(796,175924612145169),(797,1135037413527748780),(805,13503521126143398363182),(809,76473782561672966346342588),(810,116009349562505),(811,131957436039342),(812,131407076245678),(814,8302030245798761267240),(815,87421241950353),(817,68725181423645),(818,12684566560),(821,9076883578784258318534),(825,1031448574247477381),(832,131956832239737),(836,1108007568553951367),(840,76473450461721297935818940),(848,1080967826297438376),(867,9076870067985174610088),(868,9298271534214339461316),(872,9445746393866707402911),(873,1711498158918287413),(876,1153060608063275196),(882,67103316020917599491768465),(886,1711436585126035516),(887,1711436585126035509),(888,1080990366486700084),(889,1035953269224972318),(894,77380587570808036982833302),(895,1117016416672743440),(897,1153060608667254972),(899,3383639),(900,1139537157682937943),(901,13960249489),(905,1139536614169157801),(914,3099179116718851145732),(916,1769950938648330244),(917,1787965337157812228),(918,4612100396326377136148),(919,1139536613564719249),(920,1823994134176776196),(921,3318039),(922,1842008532686258180),(923,7748447747163028619411),(924,15385147558008749203476),(925,1121526064957112516),(926,3099219652963989602310),(927,3547445),(928,92919471194260),(929,1153054011731288209),(930,9335137994716412084412),(931,11363757328498919055401),(932,7637744768021773295752),(933,1751958533056086060),(934,1441220602986995729),(935,626464157218677831915835392145),(937,720662262109577349),(938,125908847091925),(940,15503909011),(941,767548818697252899169624965124),(942,139104663568468),(943,1135033565236396153),(944,1026937271393878057),(945,51681073348640),(946,563017030140936221),(947,9335174021313602404500),(948,125908377272489),(949,1153054010859290769),(950,3514655),(951,15200572009439448866836),(952,3350817),(954,51177306242105847302383458256748167174),(955,134705074331846),(956,72845824380583627291951156),(957,252559716987521837670137520149),(958,1787976885251268612),(959,3449129),(960,544988887534764064),(962,15237560077027937501210),(963,1040457422299537541),(964,1783483730447679532),(965,127007485730952),(966,1819512527466643500),(967,1842030525603495980),(969,132506251755591),(972,963862685744357416),(973,25636380763),(975,15369674915),(976,140752589545631),(978,3137847),(979,990895282651799685),(981,3547447),(982,729663412976517216),(983,1134987379641188476),(984,14942340130748496445506),(986,9003002017000365400221),(993,3547457),(994,102770058275970783923052564),(997,139104395993245),(998,33853944789819434383802372),(999,216060880781411),(1000,76473007717332334281031812),(1001,9335137992516516233392),(1003,1139543211977121997),(1007,588028202835370778104799794103038349844486),(1008,118211795648564),(1009,3318097),(1010,25703186464),(1011,80273342496875),(1012,756685010740740136),(1014,132506252247209),(1015,76473007699328382340202660),(1016,1098996520874180756),(1018,175925417476125),(1019,508963388580601887),(1020,123709353918621),(1021,3514711),(1022,626470506366910834173971660960),(1025,1121523315976626344),(1027,1026900988382969956),(1028,7859123705255805616180),(1030,2891897),(1031,1445724208050700348),(1032,954843394345042004),(1034,1134987379439861884),(1035,131951194325124),(1036,963850593599782998),(1037,1035908187637710950),(1038,1387141674538803220),(1039,495449291633590304),(1041,66498779238544706425299091),(1042,1008886589873487968),(1049,13960249479),(1050,810728206269186100),(1051,9076811512392852299911),(1052,33854018585804027250196524),(1053,3481969),(1054,12081062043),(1056,1860055372158091323),(1057,20871856222),(1058,557135889458790364289495687303),(1059,391842306787106845),(1060,132506655137927),(1063,563017031751532604),(1064,1139514621721690274),(1068,1085493967792218277),(1069,138548934582325),(1071,63475173286816934754680979),(1072,125908377272456),(1074,15790975927630359339028),(1076,633897843965317323446612262942),(1077,74357203016031898994720918),(1082,9076879075184429613254),(1083,62125964107796),(1084,1117012568181407864),(1087,1108009218089869447),(1088,132506520920197),(1094,1720502064537452638),(1099,1153045214430617760),(1100,127001713975383),(1103,123160269267102),(1104,170430141186079),(1111,1157563659410702388),(1115,1139543211977056432),(1119,3578938595417709060116),(1120,72845824353563129039429684),(1131,132505044304008),(1133,1153058409308414120),(1135,120960709206197),(1136,1711466824917295196),(1137,13960265863),(1138,1139534415213011092),(1140,138554573168781),(1142,1121517267924459668),(1144,9187478468785342161058),(1146,99515802632276),(1148,125908847075538),(1149,175925417467933),(1152,14095024016102748201020),(1153,9445872508951535780027),(1155,9224493560170953719986),(1159,68725315641375),(1166,999917328736501895),(1171,130857387212935),(1178,74357461319963234840772743),(1182,66524010504221),(1183,633901773896676373164203933900),(1184,9335178535360133562461),(1185,8120664096),(1187,959359089606967336),(1189,175925417607213),(1191,65893984251314717351600180),(1193,122115601602514899060604972),(1194,1080989266975072308),(1195,1135039062794535033),(1197,1080989269122555988),(1199,1116972980930379896),(1207,1035926877120135209),(1215,1139543212245418148),(1222,2251609936497483573855380341899308),(1227,8389402653),(1237,56498437436918622877469716436381769748),(1239,88517128732700),(1241,1950091627557437481),(1245,175925887229981),(1246,132505782591621),(1247,25636610142),(1248,1540282755446382614),(1249,562997784928837649),(1250,1878069770868924493),(1251,25636356179),(1252,98966516506685),(1253,936835043887792261),(1254,13960265873),(1255,3383607),(1256,210015110307871),(1257,3416445),(1258,14056855885013754445856),(1259,7564052382712138514580),(1260,210014909112423),(1261,1135039058768003193),(1262,27716730902),(1263,23019110422),(1264,8302039248048467902494),(1265,68725785681942),(1266,20804182038),(1267,170430141210655),(1268,105015374364819),(1269,12544348973408069525524),(1270,3383679),(1271,563003285909987388),(1272,68725785722940),(1273,56826191963905616159858828),(1274,954846142989500446),(1275,13960249513),(1276,77380587629366377950445736),(1277,5839167519),(1278,1098995421160833157),(1279,117112082702469),(1280,23690330206),(1281,1040449725516660871),(1282,8744711522236567945300),(1283,210014305001551),(1284,3137913),(1285,170432422879279),(1286,120960574963893),(1287,98965240840208),(1288,21542846558),(1289,4169428083101051199520),(1291,11879260192),(1292,1108003719927685270),(1293,623988277361513036796581281932),(1294,1153054010859307228),(1295,1085494519158989007),(1296,549492487162134560),(1297,20804984882),(1298,9187519001181854236820),(1299,139104932995287),(1300,140754200477909),(1301,53332152852502),(1302,135254360244371),(1303,21542944862),(1304,918837137985609860),(1305,15348127970173423058976),(1306,7932847631706153353351),(1307,2548021),(1308,3416405),(1309,436896998315237396),(1310,175930249486368),(1312,3137845),(1313,8302030245798761365556),(1314,3514721),(1315,3579082725449863135264),(1316,75566055071188231870718099),(1317,27917778992),(1318,567044548113797287115417354292),(1319,127008023134358),(1322,3449173),(1323,1139532216055480416),(1324,623995532539951397781544075412),(1325,968383332164452484),(1326,9445818456959444811983),(1327,1099002018432434381),(1328,25636610158),(1329,8053489704),(1330,1026943867926872105),(1331,1004404982089474194),(1332,66524010545172),(1334,123709488152735),(1335,8120565792),(1336,170427859460137),(1337,132506252263560),(1338,562997785398599709),(1339,2629943),(1340,8302034746649542385821),(1341,7010478906672380297358),(1343,85769960357916),(1344,81919253839900),(1345,25994340227052891329839108),(1346,120960574922900),(1347,8191070527389791600782),(1348,1153054010859290784),(1349,169328347742228),(1350,756686656652083240),(1351,7139853887564145084401882099064884),(1352,1116974629257904180),(1353,1013431976714281105),(1354,633901773896568258178059108436),(1355,210023566991510),(1356,14905469169393964777511),(1357,262470492037476332793191841836),(1358,1013427024684040328),(1359,115464959982556156892053524),(1360,227057540538455),(1361,3088693),(1362,1139531666433941652),(1363,32988905898016),(1364,92368641335345),(1365,68723033767958),(1366,77380587638373577205080233),(1367,436893147541536799),(1368,8302039254097393516596),(1369,117653515960360),(1370,1040453574143393942),(1371,210014305050718),(1372,1139527817807241364),(1373,32988905996308),(1374,13758939272),(1375,3416373),(1376,1153060607593439420),(1377,9445872508950931939516),(1379,4340851632354503067912448912916500),(1381,563012082606768176),(1382,1108003719927292039),(1383,3137857),(1384,60479448154144),(1385,3514709),(1386,981901280825409620),(1387,123709958094993),(1388,3449209),(1389,175925014814737),(1390,8523395679379461947524),(1392,68727664812061),(1393,66196547657539709675143308),(1395,123314603042287727034376258),(1396,1139543212849668321),(1397,25636356147),(1398,9335052421375286984858),(1399,9445872500154973159629),(1400,15384967400829514850324),(1402,131407076188334),(1404,8892267485169968095374),(1405,9445746390018014355616),(1406,9224371956933029240979),(1407,729663413110751364),(1408,53329870970909),(1409,83021986971678),(1410,32988704587808),(1411,1391681012522254396),(1413,27917778976),(1414,270245118056103968),(1415,270245118056071188),(1416,32988905865236),(1417,1711436584387518493),(1418,29139205857300),(1419,117111746961556),(1420,3121463),(1421,53329870954516),(1422,68725986730015),(1423,1121517267790217412),(1424,87970997764241),(1425,1085491216597000332),(1426,60479649480735),(1427,210014908899359),(1428,208915598639164),(1429,792359005287492328952507793468),(1430,208915598770236),(1431,563000534983131174),(1432,563017029335293981),(1433,136903425425460),(1434,25637412986),(1435,131957436039345),(1436,32988905914400),(1437,3121473),(1438,77380587629366377950486741),(1439,7674566198024459092103),(1440,114362498449541),(1441,2213848007116409012244),(1442,125909249728676),(1443,74357940935341589365407891),(1444,1013422626704695429),(1445,37783433282875301464260644),(1446,175930249486384),(1447,66524480405536),(1449,2271904730338006202848682145497134),(1451,3449175),(1453,72845344589573134576918664),(1454,175928370397215),(1455,67076517937190),(1456,76171329727819428086251716),(1457,76167344708617620161298516),(1458,169328817643556),(1459,1134993975838171159),(1460,210015110307927),(1461,1139531116677685405),(1462,139103590695117),(1464,20804182054),(1465,76473745681695617137934504),(1466,8191138083033805144206),(1468,136903896260767),(1470,1121528813467713696),(1471,562996688168656916),(1472,208915598770268),(1473,238051180060713),(1474,125909249466501),(1475,140754200461543),(1476,563003283091013663),(1477,118209647952019),(1478,436900847075950624),(1479,140754200477925),(1481,77380550699847784177729740),(1482,11879637126),(1483,563017030878855200),(1484,3468379744108309454855),(1485,113260906135695),(1486,1121523316177952936),(1487,761197407266455684),(1489,1139533859148005463),(1491,117658348167263),(1492,14020088513049064480837),(1493,1531305793096949828),(1494,981897982156111924),(1495,76171329727819428086202564),(1496,15385147558010427047996),(1497,65894242622850078675615876),(1498,51682885672982),(1499,122060220711071),(1500,1139543212245655728),(1501,68725315518495),(1502,15503482966),(1503,14906410421714944262173),(1506,8523395679381877997718),(1508,12986944728738130296861),(1510,72845455265533977341075592),(1511,896285051833737301),(1512,175930249314333),(1513,68727597662268),(1514,68725651144733),(1515,68725651243040),(1516,1153054011731837073),(1517,1720442135448969310),(1518,175925014896672),(1519,1098995421160382485),(1521,810728207007424564),(1522,73752592523240603670274196),(1524,68725181243421),(1525,436899746758918176),(1526,32988704538646),(1527,1040455223410835663),(1528,1108009218089869510),(1529,1108003719121903763),(1530,87970997764231),(1531,131957435981998),(1532,134154714497157),(1533,33551491928950896100589612),(1534,1139528365549494324),(1535,210015110225951),(1536,12617996332615759978518),(1537,1121530463808970977),(1538,37783101313557161385992224),(1539,1153060607928934560),(1540,9445818456958974943392),(1541,9445746390018416705693),(1542,9445746396066401747101),(1543,75264081897717705106325636),(1544,1135024764445753439),(1545,237502900961340),(1546,75564874335441879278280861),(1548,66497856896837421320347796),(1549,9445872513900143747260),(1550,841874186793267153695102640210),(1551,1108012517093875847),(1552,15385147558008749203492),(1553,117112082825397),(1554,1108005919286091926),(1555,118211795779765),(1557,1153054011731746992),(1558,1067447680156934276),(1559,1013430327111630998),(1560,127008962699430),(1561,131956697530489),(1562,139104932913377),(1563,127007552766087),(1564,1153054011731607661),(1565,131951059410985),(1566,72846082459336082153635976),(1567,562979093835186208),(1568,1080961229026295973),(1570,4612077878328240087060),(1572,1099010815599329485),(1573,1153045214429700129),(1574,1117019159479066665),(1575,8412372896833289904169),(1576,954848891298807869),(1577,1441220607819030569),(1578,1085494518889906311),(1579,1085493419445756077),(1580,1135033560404377661),(1581,495443790988050463),(1582,1004371439132074001),(1583,140754200223957),(1584,170430141087775),(1585,68727597162525),(1587,1139528367697362984),(1588,68010157747890537482051728),(1589,1441214007192395808),(1590,7932901679850289528979),(1591,968373436358566035),(1592,9076838540037124849815),(1593,20804460563),(1594,136354743590953),(1595,995412629462950021),(1596,633901471333108010338152218796),(1597,131957436039311),(1598,210014103674911),(1599,8707894651365021622478),(1600,936862535100989575),(1601,139102516822221),(1602,9150589481488032718968),(1603,210027525054511),(1604,995397782834733202),(1605,20771337532983820851159295846537904132),(1606,175929444007953),(1607,122060220391559),(1608,936845490254913676),(1609,23690199062),(1610,3579091739247529689110),(1611,208924121587772),(1612,1711436585461653564),(1614,1139547059529613432),(1615,968387732626989206),(1616,208915598639163),(1617,1108009218089869462),(1618,1711436585461653596),(1619,9150553421901131186296),(1620,1720550987703746607),(1621,9187564039927511089359),(1622,210013029539887),(1623,1121523316177797284),(1624,127008492937429),(1625,1711436584051941421),(1626,25636356155),(1627,134702322122836),(1628,130857387729111),(1629,990910129817165981),(1630,544988887400054815),(1631,1026940575633997924),(1632,127008023158934),(1634,69219231389185426411004063),(1635,25636487227),(1636,1080987062784229417),(1637,1085494518890553540),(1638,981902929958592674),(1639,2271899778577775274351287710793772),(1640,9002997513400737833108),(1641,981902380337037398),(1642,1121522215592165524),(1643,8302034749398522790045),(1644,67076518019104),(1645,139104663568484),(1646,175929444540433),(1647,9335169515514481582200),(1648,1135033558256984105),(1649,74961333834901890245099640),(1651,53332152811551),(1653,175924612161553),(1654,127008023117960),(1655,1117025213370474616),(1656,1117019159478968361),(1657,1116968032187777040),(1658,4612122918174616682528),(1660,14942340134597927993410),(1661,1085493418707820751),(1662,3579091739246187642912),(1664,544988887400448032),(1665,206724830494772),(1666,435579043897361968613270922093486078681105),(1668,67103426624814251550957703),(1669,118211795656837),(1670,114362967720069),(1671,13758505093),(1672,1135030266232430748),(1673,127008492937366),(1674,1108003719927685279),(1675,113812742217864),(1676,1026937276561686660),(1677,9076838540037124849798),(1678,1080949679254216732),(1680,8855446084305950998664),(1681,122609439654024),(1682,13960265861),(1683,1026937277233332422),(1684,594274089346039146732810502280),(1685,1080990361252044841),(1686,1035953268285448208),(1687,463897152649953302),(1689,936857587298787463),(1690,123314344747336099095494722),(1691,1080981565091790889),(1692,1035945568818085929),(1693,810723255983177761),(1694,131957436063918),(1698,170431214927919),(1700,1711436586065690677),(1701,567654464948780580064839830327915513741334),(1702,132504910069896),(1703,1585320401457291293),(1704,106389051217826614702506001),(1705,4219246330294658346999938901147780),(1706,132505447014536),(1708,7933050310181522538548),(1710,9150598491986426708088),(1711,1121513419298078868),(1712,756685010942066728),(1713,756692158707171368),(1714,76473782561672966145056988),(1715,67102393593621030745907342),(1716,9445872513900143747292),(1717,73753182891143742128226472),(1718,114856402354971225879183420),(1719,1085493418036592804),(1720,131956831748217),(1721,1121527164602982497),(1723,756691605327175720),(1725,563003286043926557),(1726,1441214007192322065),(1727,7342560826347343609896),(1728,139104932995303),(1730,1945617168344031263),(1731,1008898681883779112),(1733,756691059061342248),(1735,1099008066954502308),(1736,1121526065091354820),(1737,1108003720128938134),(1738,7859128219301800099880),(1742,8389599342),(1743,1153054010859307168),(1744,11363649242107861958661),(1745,25637642334),(1749,175928370339857),(1751,8120606742),(1755,169328817643540),(1756,64381498707634834069553192),(1757,1098999269653364869),(1759,1004416529646256264),(1760,968387732627292295),(1761,15385147560759206117436),(1763,1139534415481462938),(1766,1153045214430625887),(1769,123709689569415),(1770,68010121075103512023670824),(1771,1013430876867518624),(1772,11438233373678686683154),(1773,716158662347915399),(1774,15385147558008279416877),(1776,1697904893777846279),(1779,132506654990502),(1780,68725651185696),(1781,120960574529669),(1784,175928370495517),(1785,175928370438173),(1786,8892344050210917433480),(1788,96723400747705694110318624),(1789,1116991674373030036),(1790,562996686692286493),(1791,463917494420447261),(1792,125908377288852),(1794,1585320401457348639),(1795,127008023019656),(1796,9335178530960543547549),(1799,127008962683044),(1800,1139534415078768788),(1803,127008023093384),(1804,139102516387973),(1805,8523413693780387496070),(1808,125908511531156),(1810,14899929223),(1811,549495785696673833),(1812,74357793383910848532627591),(1813,1139543212245663908),(1815,20871856238),(1817,1121530463808921815),(1820,130305886814344),(1827,463924093772152873),(1829,15385147574503101579341),(1831,1387190602873348146),(1832,29140279599124),(1833,25637412989),(1834,139102651064525),(1835,117111948681414),(1839,1720563079982604310),(1840,127006747459719),(1842,711654512695975969),(1843,26296571781038489540403204),(1845,1711436586065559597),(1846,32988905996310),(1847,122060220211335),(1848,127008694296791),(1850,9150598493085333971064),(1851,563006584780136489),(1853,1135026966690889852),(1855,1585320401457225760),(1856,9482747966750479745108),(1857,131956831281231),(1858,1116979029250982008),(1859,210014103674967),(1860,1008926177124515936),(1863,67077121941551),(1866,9002970490153370960005),(1867,8744747577974843482260),(1869,103915929854108),(1870,1040455773166313607),(1871,119687567288493311217205314),(1873,14765695109),(1874,990909029970133125),(1875,21476384816),(1877,8191250673024489439367),(1878,170431214952489),(1879,563012082740985904),(1880,7748189990480797316851808225034271),(1883,277331515939669825596911108140),(1886,8191250680721137983623),(1887,56494056017969720086977076164397555733),(1888,1711436585125765173),(1889,175929444237357),(1890,1035947774888738918),(1892,262474118076930293647676858374),(1893,15385147574503235821645),(1894,716158662347989127),(1896,53175367061162516977590561641689399302),(1898,981897982156013608),(1899,59243416400319521383055493),(1901,32040297805993102333558828),(1902,1819512527668027438),(1903,756690507694317608),(1904,132506252263593),(1905,344407298648360227072717044857660658319505),(1907,1008892638194090080),(1908,1085469776657326242),(1915,1067465824917815432),(1918,51675766787573561819203576823504060422),(1919,1387164214124494893),(1926,210014909112367),(1930,9076879075184429351078),(1932,623994323798500117755466940549),(1933,9335169517714511872120),(1934,1824030971037630470),(1935,1116980128896811128),(1937,9150598491985956544632),(1939,9150598490336890331256),(1944,9113637413006729183379),(1945,76473450434699699634307231),(1946,53332153114646),(1952,8412395414831426732062),(1953,1108012517094113391),(1954,14094420484831191548026),(1955,8117288054694178029629),(1960,1013431426018943123),(1961,210014908571687),(1963,132506520756388),(1965,9445818463005819134127),(1966,1035945575193837702),(1971,9150598490336890830968),(1972,8782530966338520241272636886368262),(1973,463918595878305799),(1974,135805055565988),(1977,2535563671855448907461402672087084),(1979,74962293160180313788874872),(1980,9445818456959310471328),(1986,1080987062650011689),(1991,14906689644895398117420),(1992,47834460495903),(1993,2292187139941215097370564656316460),(2001,9335047910075655233576),(2002,1080989269927862368),(2003,1026919682362253364),(2004,1080962877890699316),(2006,9076838540037124849811),(2009,1117024657037123625),(2010,1139537714687279268),(2013,11363649250904626339860),(2014,1035953266204901417),(2017,9335151509363181977757),(2019,1035920280856076328),(2022,1026913081601351720),(2023,1080990369707851817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692193 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee476e89cf14e1 0x224c0f08dab161a 0x39c07a865f0e62 0x24ec171821106fe) (w 0x47409481210632 0x26c44fd8bb511aa 0x1514491840112c2 0x17e21bfc3cb1326)) (q (w 0xe3e41489cf1d5a 0xbe476e809f0bf1 0x3b407a87311052 0x2e640c3838f0f2e) (w 0x10962a2847f05c6 0x1ee4212825105ed 0xb8c5cc8187071e 0x25844d8854508fe))) (q (q (w 0x100436183cb1326 0x3bf475641879276 0x4240c4425185c6 0x13c41c68c0f195e) (w 0xc842d2849f0942 0x22d40f28251134e 0x61c5158a3b0242 0xb8c7c88b9911aa)) (q (w 0x11fc4b089b11276 0x264c2a289230802 0x61e1bf899d0796 0x61e0c383190801) (w 0x1aac20083cb0c19 0x17cc2f6899d134e 0x248c20081870cb6 0x94603d87ae830f)))) (q (q (q (w 0x61e200831b030d 0x1b042b18c7109a1 0xee44e642f7891e 0x122c01f8e008643) (w 0x11741de8e7b102a 0xcac12883db07ae 0x1adc134839b1c1e 0x17bc4d3818712ea)) (q (w 0x9464ed80251246 0x39ec1cb846907a9 0x27b463e88d505ee 0x346c02a86c51096) (w 0x1b0450f8c310772 0x264c2d28cb90c7a 0x9412889850902 0x276c49185ef134e))) (q (q (w 0x4d40978814804b 0x26e418a802484a3 0x144450640258632 0x44c542437f8916) (w 0xc644dc438f8a3a 0xf561db83d88797 0x18ea200c7e11251 0xde220ec291083a)) (q (w 0x140449443798596 0x1002212c4f109fa 0xe8c255440189fa 0x1286600830e8747) (w 0x302a169c2d905a5 0x1aac71944eb83d2 0x16062848bd48acf 0x1f61cf807d07b5))))) (q (q (q (q (w 0x28822c2c4110b81 0x63a2c3c1d90a96 0x100606f892d0802 0x127c0738be30295) (w 0x28b409984cd08fa 0x21f47028a8f117a 0x274c5228dab1652 0x21b443887c31472)) (q (w 0x1f844df892910e6 0x1afc0c780df125a 0x14ec18d890b0802 0x16361dc896e88fb) (w 0x163e1dd808107f5 0x21f417ac2f510e5 0x13142fe858f137e 0x24b446e853b08fa))) (q (q (w 0x242c200818f01be 0x163c26444018636 0xc4c43e811d08fb 0x21cc3e187ab1b56) (w 0x37c49688dd137e 0x1aac36588af0802 0x8cc0c786e30d7e 0xc6c4858b9d1262)) (q (w 0x132c1cb80a08b27 0x7940998ccd0236 0x152c29888bd16f2 0x1aac36588af0b26) (w 0x24b40c786e311ba 0x100418d86bf01be 0x20d42348d0c8143 0x124432a83bb199a)))) (q (q (q (w 0x237426584c90012 0x24c41628d2e88d3 0xf5c23b83b910fa 0xac403d811d07b6) (w 0x22f406f892d03b2 0x17cc49b84690266 0xc6c48580a1125e 0x131a298c6bf0802)) (q (w 0xe643bc848f0b1a 0x11a4158807b0a62 0x28449785f3126e 0x100418d890b0d7e) (w 0xac636785868143 0xf6c0ee831b0309 0x47425041dd8736 0x7c41ec814b0756))) (q (q (w 0x2a046d5887d08ee 0x1f0c3d58b57113a 0x2da4439886f15c2 0x17cc49b86cf0a8a) (w 0x28449580df125a 0x63c0ee892f092e 0x127455087ea83bb 0xd242818a468803)) (q (w 0x11fc24e446983be 0x2f3c49444a189fa 0x24b40c781dd07ae 0x14c6050892b01be) (w 0x34ec36785451441 0x37c49684250a62 0x298c050892b031e 0xbd45b444258d86)))))) (q (q (q (q (q (w 0x37c4968a0f05eb 0x1b0c53180a11256 0x11fc2004531831e 0x14c40ee892909fa) (w 0x37c4968425071a 0x298c050892b031e 0x24aa0eec89d0d86 0xd240ef80a119ea)) (q (w 0x24b40c781dd0a06 0x20f435340a181be 0x39ac66740df81c6 0x63e0508d0281c7) (w 0x20d20eec0431275 0x1fb4113440181fa 0x3d5c1cb888110b2 0x165c27888e0884b))) (q (q (w 0x26fc29d81ed19ae 0x2ff449d8bff117a 0x1f8449580a11272 0x3c1ce8f5c8a63) (w 0x1636050831c8b0f 0xf7a2c9c69310bd 0x1f8449583df8a8a 0x24e449680431276)) (q (w 0xf7c49d45cf8142 0x28449c892d0086 0x329402e892e8bf3 0x176021893b0cb6) (w 0x1d0c15b85b910f9 0x17449b871f0cee 0x274c31e8b810c2a 0x24ac362884d1b3a)))) (q (q (q (w 0x173c49484fd0bf2 0x24e42c680431276 0x2302021c92d0142 0x23c4a7405d88ca) (w 0xb6c03f80cd0196 0x2f4202ec05d03ca 0xa44616458d83be 0x7744e48dfc8523)) (q (w 0x22740e787e11252 0x126a2dcc04303e6 0x49c2a9893b1392 0x22f42dc892b17fa) (w 0x10c0e781ed03e6 0x24e224dc0a11272 0x16e64e480a11286 0x70404588090295))) (q (q (w 0x290c0bd8597175a 0x22e05480a30086 0x24a42e7c509109d 0x2c8c03f8af90116) (w 0x76c45e887d08f2 0x1b3c4e485b903a2 0x227405089390086 0x2ff438c83308117)) (q (w 0xcc602180a11272 0x64c41a80790295 0x4cc02e820502b2 0x2ac428a8bad065e) (w 0x2eb202ec0430a4a 0x10c2928515099e 0x64e198893b0116 0x153c14e8d4b1071))))) (q (q (q (q (w 0x1eac4f689dd0626 0x2134425833b068e 0x1b146ce884f10ae 0x17445e8193023a) (w 0x149428a8bad0842 0x196c021892509e2 0x22c36780a11272 0x1f8449483311276)) (q (w 0x52c08d840080bb 0x2142cb84c50776 0x10c02e84731dc2 0x176198893b0116) (w 0x12fc3d586871141 0x4744df89df10e6 0x1d041d5853b13c2 0x11cc7708cd7162e))) (q (q (w 0x24ac0008a811252 0x10c050893900ba 0xcc449d808b02ea 0x1204498405d8936) (w 0x449585ef1f4e 0x28449c80431252 0x11cc298408b9216 0x212c4e989ed0086)) (q (w 0x174045818f109a 0x18f461c8b8080bb 0x10c2338e568117 0x24e40ee86e30a66) (w 0xf320c7c05d0142 0x137c43a807d1ab2 0x449586c11d3a 0x25542d2818f1252)))) (q (q (q (w 0x10c05089391f52 0x24e402e86f100ba 0x123441a407d8142 0x24a43c382c9149a) (w 0xed41de892b0002 0x24e47d489550772 0x1f402e80430142 0x28449c805d0de2)) (q (w 0x22945228d4e8087 0x9dc4c6405d92ee 0x1e6c65a8e7f0afa 0x29141b98c7d195a) (w 0x212c42a87c313da 0x1f60ec8a6f10ae 0x3cc17183411685 0x144c2918cd28143))) (q (q (w 0x64e2038ba8831f 0x77643f88370035 0x2bba102c5a518ad 0x48c39243318e32) (w 0x2c3c5f6802b023e 0xc72200c2e3187e 0x12da203c14b00fe 0x376c7a0449b8286)) (q (w 0x4340d48deb0cbe 0x6a40988f40896f 0x156c2b08cbe89bf 0x15942b18cbe8a63) (w 0x126c1ef899c8a67 0x153e26f81c48937 0x32a05fc0bf0895 0x12da225c463108a))))))) (q (q (q (q (q (q (w 0x15c05f446380d6 0x22426f865e80af 0xd0c73340bf821a 0x5d44a486eb1382) (w 0x2d5c4e986cf0a76 0x127c24e802d10de 0x13f45b4886d1472 0x261c23f8029133a)) (q (w 0x25e405f89690a62 0x3052299c08f0a66 0x1b7c57e82ef0336 0x28c65f8273100e) (w 0x23447980a9014e 0x66e2998089011e 0x25e42258f35130d 0x32fc403813900a6))) (q (q (w 0x5740ac8273023a 0x66c0e48d670396 0x23c04681e711e6 0x14cc05f89690112) (w 0x10dc26f8062817f 0xaac15280570196 0x15e479827302d6 0x15c13584df16e9)) (q (w 0x32fc0ae854e80af 0x22404781e700ae 0x15e04680bf0a66 0x15c40381590a9d) (w 0x15e299808903ce 0xca4072819909dd 0x9cc4038493065a 0x29c05181bb197e)))) (q (q (q (w 0x2fc02b81bf0152 0x23404780890a66 0x3c34667405791e6 0x26fc38684311536) (w 0x27b45b48978811b 0x2ca44f4885d18da 0x13c47a8899d130e 0x6740cf833506ba)) (q (w 0x23cc05480a701fa 0x2fe0ac805703ce 0x103c09cc439197d 0x67c14084dd0192) (w 0x71407e88f3033a 0x56402b81e7017e 0x14ec4f840bf89be 0x26740e3833509e2))) (q (q (w 0x5640e180a706ba 0x67a0b5c8f303ce 0x79c26f816b01fa 0x2fe05f815900ae) (w 0x56405f80fd0339 0xc9205fc05703ce 0x14741d1416b83ce 0x66e09a8a028333)) (q (w 0x12e20dfc2eb0831 0x25d20e1c5450426 0x26620e4c985030e 0x13f424f41cb8bd2) (w 0xa962f489688503 0x38045a2803f181d 0x156c14342ab8736 0x8d464382a0850f))))) (q (q (q (q (w 0x121211ac29b0c8e 0x10243e6429b8056 0xbc2d987cc8543 0x28e45348443094a) (w 0x205a192c6c5109a 0xca608d814b00e2 0x4bc1e181fd102d 0x142458341fd826a)) (q (w 0x3f440b432d869a 0xf0e28e8a8486bb 0x3ea204c3b91a49 0x228a20cc39900f6) (w 0x2b52221c8a50002 0x18ea225ccd30002 0x156450e448584c6 0x25ec000896a8973))) (q (q (w 0x153e2f389788a67 0xfca268cccd09a1 0x1c244bd457d8066 0x17e65d189768b73) (w 0x186451c89d300b1 0x30143dd853d0a86 0x11fc1638c6b19fa 0x2cec6a4405989fa)) (q (w 0x98c6b5453d969a 0x2d1c00f45438cae 0xaae24582aa8bf7 0x17f62b887210b89) (w 0x5230cc7170315 0xc44c943a5874a 0x191e01489768c77 0x9ba32bca010af1)))) (q (q (q (w 0x9ba33bcdeb020a 0x4d40a083d7073a 0x1a4e66083b90eb2 0x131c26681411a41) (w 0x1af440183b90d46 0x228c01488a48d4f 0x1b8658088ba8dbf 0x293a378c1d9155d)) (q (w 0x145400a47258d46 0x11cc0a447278a4a 0x13c430a8b2a8293 0x1eec4338b291a92) (w 0x1b3c2398abf0e7e 0x121433c47418686 0x15b2242cb950486 0x33d23a1c64d077e))) (q (q (w 0x19b469e47518686 0xc5c157805507b2 0x61a02ac5a502a2 0xf9a18bc02913d6) (w 0x41c18543e78a4e 0xb8c106410785da 0x1a8c60f8388841b 0x1d4c03583888ef3)) (q (w 0x1ab421a47838296 0x5463b83a2886b 0x1e1e14a82388747 0x3a4541479186e2) (w 0x12c0be8b0f0056 0x3d123cacb0517da 0x2cbc42e822d13da 0x13c43d7c6cf1652)))))) (q (q (q (q (q (w 0x1ede00c8e9e8f67 0x21a3e3c34313dd 0x2dc417e80878096 0xb8c3d5873f13ca) (w 0x3cd475f89ea8f93 0x27bc43683431472 0x13f423f800516d2 0xbe42d8849c8f9b)) (q (w 0x219c431873f14aa 0x16c61a186170dde 0x279230bc34913dd 0x14ec08e87110f4a) (w 0x27923eac4c7099a 0x2ca443387ab010e 0x1f661a185d30092 0xb8c18780870619))) (q (q (w 0x1eac1b981d9010f 0x8b45e247db8f86 0x1f764f28b71023a 0x152323c64712cd) (w 0x169435e86c717ee 0x6fc18946c782c6 0x10a0dfc005061e 0x1fae1a187e18632)) (q (w 0x1fac5658163130d 0x245432d82c70e42 0x26ca3f6c6e30636 0x8ec31047ff85c6) (w 0x2d4c416825b0572 0x135420584310f62 0x8ee37489bf0e1a 0x1ffc43388731652)))) (q (q (q (w 0x172418c804305c6 0xc6c48a898b000a 0x96e3f587ed0d9e 0x63401187790295) (w 0x231c086852d1046 0x279c453822f023a 0xcdc19f89e516e2 0x259c18c80430682)) (q (w 0x1435e802918e6 0xbf2117c3351316 0xa5c4b38019049a 0x29c4453804b0f12) (w 0xcdc19f89e516e2 0xc6402182e30682 0x262c002822f12ee 0xddc0e7873f0f56))) (q (q (w 0x245443987c3058e 0x8bc4f389ae849b 0x8be18c80430682 0xe243c1805f18e1) (w 0x69c74b803d012e 0x273c3dc8377039e 0x1a8c7048415045e 0x4140c684ab0d3e)) (q (w 0xd04453810d0a5a 0xa44b383190086 0xcd435489150d7a 0x9ec21e8d28845f) (w 0x6747448c8904ca 0x1e9c044851b0a5e 0x4bc4638ceb110e 0x4f40a081330b96))))) (q (q (q (q (w 0x263c1638377039e 0x1a9c4bb427b922a 0x1a8c714443d8102 0x52c7738a03078a) (w 0x9ec08d8add087a 0xc640218341114e 0x8bc4bb83350d7a 0x273c3dc8377039e)) (q (w 0x24546c0898f058e 0xf164f287e084f7 0x36047c2443d823a 0x2400a8adc8b97) (w 0x1c446b5853b0c62 0x3c541df863d04c6 0x261c2d281510bb6 0x10c5b8822d0b96))) (q (q (w 0x25dc13d843d0632 0x1aa435e824d045e 0x24546c0898f058e 0x3a243188d9082a3) (w 0xefc0048add074a 0xc6402187dd087a 0x3d0c388422f8d7a 0xc6401b424d845a)) (q (w 0x14ec1268b7084f7 0x25dc18c822f0086 0x273c35e85a504f6 0xb1c1b887b913da) (w 0x24540a88d81131e 0x24546c0898f14ca 0x4c18d825b0c76 0x2ca464b823a82a3)))) (q (q (q (w 0x1b3c3ff886710e6 0x8be1a182e3000a 0x20e45a984db0f09 0x1724117423b8862) (w 0x54461a863b049b 0x22ec3d589e684b7 0x15642ad88731226 0x11b429d8ed5137e)) (q (w 0x7cc16a88970b32 0x1ebc28484f114fe 0x300c514868f1222 0xd0c12d891f0e36) (w 0x18ec35e86c305c6 0x1f8418d8151186a 0x1904118830084b7 0x2afc4df870d16e2))) (q (q (w 0x21cc0678605139e 0x14f43dc87bb10ce 0xb1c62987ff1cda 0x5e417186cf000a) (w 0x7cc0c440cf8686 0x16940b185bf02ee 0x185427889170d56 0x1b3c6a486eb1932)) (q (w 0x18ec18c80430686 0xbe4786877a8313 0x1cfc4f689e516e2 0x624433885d0f56) (w 0xd0c0bc80e7019e 0x1b3c18c804305c6 0x18ec12d80050b92 0x33e18d8151186a)))))))) (q (q (q (q (q (q (q (w 0xbe4002834b1915 0x1a9c0408e0682a3 0x62606785710636 0x385c35181410999) (w 0x96e35e88030772 0xed46f388e30909 0x327a13dc64d08ba 0xd2402c443d8266)) (q (w 0x12162458cd080b3 0x33226dc1eb167d 0x35cc5c380810cde 0xf6229ec0cf0d56) (w 0x25a40678081179e 0x205a2e5c1eb0a7a 0x104c16640bf817e 0x31040d3819d008a))) (q (q (w 0x272c06680a70d42 0x7ac05f810900ea 0x77c02c404589b6 0x25a44cc80451152) (w 0x1163718571122e 0x334694828504fd 0x1aac2d280810632 0x172c02280598636)) (q (w 0x1160f580cf0636 0x137c1c281010295 0x7ac3858081073a 0x14f402c40a78026) (w 0x7ac26d8045014e 0xa2433488e8808b 0x16943558b870632 0x166067831b1ae6)))) (q (q (q (w 0x16402b89971151 0x11606786e3008a 0x1e5a02cc6690e41 0x9fe17c80a79542) (w 0x16fa142cc1f186d 0x35cc2d2857100b2 0x1663558b87019e 0xd0c02c820b04fd)) (q (w 0x1b8c18c804305c6 0xbd44444059819e 0xc6c0228059122e 0xbd448b4045819e) (w 0x2fa02cc0cf0636 0x2fe23184b700ea 0x113405f84f117d5 0x2faa13fc2c70cb6))) (q (q (w 0x22a413f896909fa 0x33c23482c7089a 0xb1c02c8889089a 0x32fa13fc31b122e) (w 0x2fc571852b08be 0x15c32d81eb021a 0x33c13f81df1152 0x25a202bc0591112)) (q (w 0x9fc0ef80570f9a 0x266202bc045019e 0x164444805708ee 0x19b45c34057808a) (w 0x18340678d730d56 0x15c402280570d56 0x1832022c6e3019e 0x15e35586e30ae2))))) (q (q (q (q (w 0x8bc45d4059819e 0x196c18c8043163a 0x33c18d85c900b2 0xc2446440598dc6) (w 0x25e2022c04500b2 0x15e02280cf00ae 0x1b8c2e4865b045d 0x244c18c804300ae)) (q (w 0x932022c31b008a 0x196c18d89130dc6 0xc6c4898d370fc2 0x43444d4057808a) (w 0x13f423f85b080b3 0x1141718057019e 0x1b8c2fe80ce817f 0xc6c2f980bf1222))) (q (q (w 0x2fe18c8043008a 0x11402380a700ad 0xd0c067831b123e 0x196c05f83190086) (w 0x246c3e18790814f 0x2da42e9822f10e6 0x17241a186e3000a 0x15c02280cf0636)) (q (w 0x236a022c7e1014e 0x33c2b8831b0e42 0x8ba02bc0450dc6 0x1c9440140a78dc6) (w 0x1eca126c11d017f 0x3f4636819f0d4a 0x136c06483ed037a 0x1d4c238808f15ba)))) (q (q (q (w 0x1d0c5bc81331daa 0x8b445d887b1136 0x1af42e485d3045e 0x196c02286e30026) (w 0x7640e78df105c6 0xdc415b837303c2 0xc640218343019e 0x8ea0dec31b00ae)) (q (w 0x1c3477f83ff053a 0x27b455f8ed5137e 0x1ee43dd874316f2 0x6f4116891b1176) (w 0x1b3c02485d3045e 0xc6402182e30686 0x1b8c18d80050b92 0x15c32d8045019e))) (q (q (w 0x13f463f8910837b 0x58c5bc87af0cd2 0x22ec3a185a51ae6 0x174c117822d122e) (w 0x10c1718343163a 0xc6c35e85c90632 0x196c02280cf0dc6 0x2db2022c1bd00ae)) (q (w 0x36042a140578b4a 0x6f62d286ab0632 0x8be73d84d70c6d 0x8bc5b682690e41) (w 0x2e740b180550882 0x1af435585a51ae6 0x11406785710636 0xed46418cbe82c7)))))) (q (q (q (q (q (w 0x8b41b2856d0d46 0xd0456887630c7a 0x23242e888a903be 0xa42a28ce712d2) (w 0xb1c02180cf0026 0x1144ce8d811332 0xc6c18c8163122e 0x273409c84c6845f)) (q (w 0xee412d86a70d46 0x360411789791006 0x1af418c8163133a 0x11406785710636) (w 0x1ee412689dc8273 0x2de4464854b16ba 0x26641638139019e 0x245c022899d1b02))) (q (q (w 0x8b449341638636 0x2b443b183f90c7a 0x12b40ef83410202 0x145c021839d1152) (w 0x232424582710ba2 0x151467389690632 0xb1c0b189790052 0x245c3548d811332)) (q (w 0x11418d8013133a 0x2b420b1c139019e 0x29ec32f8c3b0372 0x37406c853b0ad2) (w 0x15c44838aed05e2 0x37c1598c670c7a 0xfd40de86f50db6 0xad413586ab170e)))) (q (q (q (w 0xaac0e48d810d8e 0x1af409c85a50632 0x58c6b9831b008a 0x5f436f40d9819e) (w 0xfc105803b034a 0x36424983890b5a 0x6f40bf80df0dea 0xb8c15581c90db6)) (q (w 0x15418c83bd0086 0xc6c00986bd170e 0x1aac09c83f5008a 0x33c0b18d730b4a) (w 0xee18d8163173a 0xea02acd371225 0x10ec1b240d98be6 0x1a8c1ca8a250036))) (q (q (w 0x140408684850cee 0x1ab4067852d031a 0x1cc465a895281bb 0x3a43dc804b13da) (w 0x2c145f68217042a 0xd040be818306e6 0x37444d813983be 0x33c00280d91236)) (q (w 0xc6402182e30636 0x7c477140d98076 0x43461d83350d3e 0x339c024852d031a) (w 0x8440be85c71162 0x33c2a280d9123e 0x20c35685a90636 0x1af418c804305c6))))) (q (q (q (q (w 0x1a4c0fe40d98076 0x20c06c8055017e 0x1af4356803b0636 0x2c5c13d8e7a81b3) (w 0x5f445a810d090a 0xb8c35685a9019e 0x1b0c1e580430422 0xc6c06c89230076)) (q (w 0x171406c8721008a 0x3d1a06cc0cf0ae2 0xf473d8b0d09ba 0x83c703843903b2) (w 0x96c2638d2511aa 0x4cc09f813d0282 0xb8c10886a304a2 0x200c46d83b9017e))) (q (q (w 0x248c1e581c90086 0xc6c06786bd0d86 0x37606c803b008a 0x47417c8a3713c9) (w 0x204771814b066a 0x146c36d82e303e2 0xa42f98e80827f 0x15c4353805518ce)) (q (w 0x36401d8045019e 0x1aa45c3831b1b02 0xf94740416381ba 0xa474383ff12da) (w 0x1e6c00280550c6e 0x96c00a8d1880ab 0x2d9419b80550772 0x1eac55f88731dfe)))) (q (q (q (w 0x52c08e89e50f46 0x16a402280cf027e 0x2e1c01d82e301b2 0x7c4040878b1b02) (w 0xc6c06e86a902c6 0x17741de83fa808b 0x10ca02ac081027a 0x3b5401e84c70a36)) (q (w 0x96c0c486a31a32 0x84463388030772 0x4c0f88055008a 0x360406c803b0b52) (w 0x3740b180810f16 0x1b82022c31b0d7a 0x319c44d80bf0266 0x37418d80d9019e))) (q (q (w 0x5f468e4055808a 0x360402280550422 0xec17180dd019e 0x3d441c3403b8fc2) (w 0x6bc69240458e4e 0xef460f83d680ab 0x33e00a8bb2817f 0x15ba06ccedf1245)) (q (w 0x229206ec59509d6 0x6c13e413f8692 0x190440f4163803e 0x33e00d80ce82ff) (w 0x58a0c4c6410c35 0x3b220d2c51b0a5e 0xcdc58741af866e 0x145c29481628373))))))) (q (q (q (q (q (q (w 0x3b241498f14837b 0x17ea0fec5c9045a 0xa1468d421185de 0x13bc06b8384845f) (w 0x279211dc4a91b76 0x58a126c6cf1c5e 0x544188425b88ce 0x54617187ab0e7e)) (q (w 0xbea0bcc34302f1 0xb8c2858b290302 0xc5402142718692 0x23e4641893e84f7) (w 0xaa41318c7884fb 0x11cc6938b9315ea 0xa2638b801684ff 0x25c2155c5210209))) (q (q (w 0x179445442b3847a 0x58c6e983d4856b 0x33342b286e4859b 0x1afc24787d485df) (w 0x21ec1bc891e85e3 0x3b52188c47508e6 0x167c2cc84670ab2 0x10425643158b6e)) (q (w 0x10636d85170d66 0x31f443987ab0789 0x245431f81331176 0x248c38a8717123e) (w 0xc6608e803b1232 0xf1a1b2cb8f1f99 0x12241e643799d56 0x43458b43c58d7e)))) (q (q (q (w 0x116c1648ed48797 0xf564908c3308ce 0xf9667d8cb101d5 0x1fa21fac3b30879) (w 0x342c64784c9026e 0x104e3aa8c3287f7 0x89a219ce211865 0x18d428e87e9085a)) (q (w 0xf6c2de8b61006a 0x1adc1cd8e0f0b4a 0x24846198d7107aa 0x4de09b84c8885b) (w 0x15221ec3b31b81 0x152c03e44419ce2 0x45608a8db880fb 0xf441ed86731afd))) (q (q (w 0xe6c254848d0d46 0x12146ea44638d6e 0x4341d0859708d3 0x21ec44d87f90a42) (w 0x24540e781d503a2 0x3aa1d0c9110d6e 0x1c40c28abd077a 0xe5425589470226)) (q (w 0x3a545f987e8830b 0x10ca25bc48901c2 0x1adc61944338cb6 0x36fc76a44d78cb6) (w 0x4d43f484b70066 0x122426387f117e6 0x129c21940339b26 0x131c26b84dd0066))))) (q (q (q (q (w 0xce32d84130912 0x196c01986c11ae1 0x226c06c8dfc8067 0x1b1449044138dc6) (w 0x12de1a18b108867 0xd0c08bc1170085 0x246226bc6e301b2 0x247c38e863f0076)) (q (w 0x3b542918f7889bf 0x157465544eb9812 0xcc623683308a03 0x38407384b71245) (w 0x16225bc6ad0912 0x122407084b703be 0x362c59040598d5a 0x21ec238808f09b6))) (q (q (w 0x73c0ef81e11136 0x244427e8bd70266 0x2c741a188bb00b2 0xd9202cc7e11246) (w 0x15c401d89190e42 0x16602c891f0d7e 0x2c2a1b2cb171135 0x12de1a185030e72)) (q (w 0x136e25b83cb1135 0xd9429ec5030ea1 0xd9648984db01ce 0x3840828d630f05) (w 0x21ec086852b0746 0x77c0f088bb1136 0x1f841b281cf03b2 0xfac49188d90d5a)))) (q (q (q (w 0x370a1b2c05907de 0x358c32f40f181e2 0xec76683c700ee 0x226c0ec88bb07d6) (w 0x1640f0887b03be 0xe8e3618a6280ef 0xb8c2868f6b0f6d 0xd0c331872d08fe)) (q (w 0xffc48d890d0746 0x248c27e803b1232 0x16448983651222 0x42c021407780ee) (w 0x13f423f8ac6878f 0x1cb226dc0e71226 0x42c021850d8686 0x39c26d81df1136))) (q (q (w 0xd9448884fd00ee 0x226a02cc92300b2 0x1434021810b0b1a 0x13f418b87f30f86) (w 0x12da03bc0e71246 0x2a34086889b03be 0x39c49180771222 0x158c58e88ba80ef)) (q (w 0x1a2409a8a191daa 0x24445468489128e 0x2de41fa8ed4862f 0x226c0ef841286cb) (w 0x13f428680430216 0x1dc48986bf062e 0x1de07380591246 0x309476a8ccd193d)))))) (q (q (q (q (q (w 0x2c743f0410b91b2 0x248c02c83651176 0xd962b28ed4862f 0x238a176c2ed0085) (w 0x245c2f2891f08ba 0x1fa41cd8ed5076e 0x37ac2558485020a 0x1dc01d891900b2)) (q (w 0x1ab4281889b09e2 0x1f1c49184fd1222 0x298c49183171226 0x4440cc40598d86) (w 0x41638d8a2880ef 0x6664d8814312d9 0x10a209c1351981 0x44c021435786ae))) (q (q (w 0xc2e18580428227 0x10a25bc9f30085 0x3fc02141038206 0xc16182804281ff) (w 0x10a183c3070085 0x1ad402144db8d5e 0x15a635d80428a87 0x10a2d8c6b90085)) (q (w 0x87c021435386a6 0x88e1118042843f 0xc72112c2250085 0xbcc113431d85e6) (w 0xd8e1798362844f 0x10a181c3030085 0x2834021435b86b6 0xd461a880428b8b)))) (q (q (q (w 0x10a2e3cc230085 0x214402145cb984e 0x17ee60e80428bbb 0x10a2fecc6f0085) (w 0x27fc021460d996e 0x18866ca80428c37 0x10a31accbb0085 0x23d402146699716)) (q (w 0x19be39b80428cdb 0x10a339cd0b0085 0x464021467791be 0x1a261798e9a8233) (w 0x2dca347c2f30fa1 0x2e14021469385e6 0xde17980368d43 0x303a26cc4d90085))) (q (q (w 0xbcc6fd46a785e6 0x1ad61798a1a8d5f 0x10a147c28f0085 0xd6402146b998ae) (w 0xdfe1bf804286b3 0x10a212c2f30849 0xbcc06f4025804a 0x43e087804281bf)) (q (w 0x10a179c2f3080d 0xe3c0214107820e 0x8161028042871f 0x10a203c7b50085) (w 0x11c4066404387f6 0x121c06880f887f7 0x25cc01d896a81a3 0x11c60938aaa81f3))))) (q (q (q (q (w 0x155a243c5a50b59 0x1b3c38689bf0862 0x16b60848ed68aaf 0x231235dc5ed1301) (w 0x25ea35ec8c30052 0x96a363c0f90052 0x138c0b7425b88b6 0x30347b3859e82df)) (q (w 0x2c4a370c5b71e46 0x3aa372c50313aa 0x2fc412d46f593ee 0x196c0b1470b9d4a) (w 0x73c55543fd87fa 0x1a042ac84730b2e 0x464020811d134e 0x12240ee8bf10012))) (q (q (w 0x23dc47889a50eaa 0x1a0208cce710ab2 0x8ec73783bb14e6 0x4643458695095a) (w 0x156447b88f1134a 0x4663aa84891ce2 0x12b406a891d1035 0xf341d98ea50d16)) (q (w 0x133c22d855d17de 0xd0c6db423b8912 0x119c3aa86f48e43 0x4641fe46f5872a) (w 0x1bd44d241198476 0x122408c8395163e 0xf4c02988168477 0x33041dc870b01aa)))) (q (q (q (w 0x297c345823b1996 0x46423383950786 0x34cc6c940538912 0x4c1c340d58776) (w 0xfb208ccea30202 0x35475181010026 0xe541e18a5f0d16 0x6a06ac48908ce)) (q (w 0x8ee1dd84cf185e 0x119e4af85e7100d 0xe146c9813b07ad 0x35424481dd0232) (w 0x46600981011d46 0x12a41c281350475 0x40400981190d16 0x46606a84891d46))) (q (q (w 0x23b4029875508cd 0x1a2c0ee84ab073a 0x3542448119095a 0x2406d84ee80a7) (w 0xf34029801f0ab2 0x464256868b0d1a 0x3ac2029c48901aa 0x4bc26740d58d9e)) (q (w 0x14c28e8511003e 0x46634089a481b7 0x17944cd839b175d 0x15f209dc777136a) (w 0x38040eec3d31cde 0x772233c4890736 0x1a0409d41dd894e 0x119c08c801308ce))))))))) (q (q (q (q (q (q (q (q (w 0x15745f783cd0d2e 0x58c12d8ccd078a 0x144428f84890026 0x46606d80530a3a) (w 0x12240ee89fd07e5 0xcbc00983b30eee 0x11cc06d80530aba 0x144428e83fd0232)) (q (w 0x148c666405380a6 0x9240da40db8a26 0x4ee34985a68233 0x25cc18d8911054a) (w 0x38ca0dac9730fc2 0x8b40e641dd89b6 0xa961c186c4839b 0x58a0c3c029030d))) (q (q (w 0x5e2db8c07002e 0xc921e2c5df1971 0x1b3c27e84a50326 0xc9622188b28327) (w 0x1f12233c64109f1 0x167a254cabf1472 0x52a26dcc091e36 0xfb2277c071026a)) (q (w 0x9822bec10901fa 0x1eac1b989e5063e 0xd045f642618f86 0xa2c113431f85c6) (w 0x3db439d8d5f007e 0x34e201fc6970d32 0x25da2dbc9130076 0x1c5438d89851cee)))) (q (q (q (w 0x244c365803b12f6 0x1c2e73b89128deb 0x17dc38580a71225 0x1c2c4bd803b1306) (w 0x1c6c35d470b9226 0xc6c2db89788e4b 0x4ec35d45b79306 0x4ee01d897b1226)) (q (w 0x1aee4dd8a7716e1 0x2c145af84f11895 0x26141a186cf165e 0x8cc3f082e30276) (w 0x1c94489803b12f6 0x16dc01d897b1226 0x4ee4c1831b1306 0x260a2dbc7d90a19))) (q (q (w 0x13f42db47258636 0x1b960e986e48b6f 0x13f4286834301e1 0x1a4c385898481e3) (w 0x26044bc86ab0dea 0xec4bd85ed0bd2 0x244c09d89771306 0x4ee4c187e10e4a)) (q (w 0x1b120a9c2ed02a5 0x744462407d80fa 0x1c2e0868e008deb 0x226a392c2331671) (w 0x1954430472797a2 0x14d2396c32b0f3e 0x140c39c4737881e 0x10dc0674739869a))))) (q (q (q (q (w 0x1adc2de83d70822 0x195424586a30736 0x1046396832b0f3e 0x14746e98c8102c5) (w 0x1c447c839b0592 0x10445fc832b102e 0x117c64042c98d6e 0x6f426e873688bf)) (q (w 0xeec21e84c907a6 0x2621e9c071026a 0xb3c12c80c3043a 0x5140e283690666) (w 0x138c27086a506c6 0x16c23d8b6109ba 0x103c39b805f00c2 0x1c4c3b483d71a22))) (q (q (w 0x38042e3879f1ae2 0xb241e980711cc2 0x1adc5fc832b102e 0xe6c208870b11f2) (w 0x234c5d386e480c3 0x2e3c4c888b31372 0x74c2a38a32859f 0x22cc4dc88d30e72)) (q (w 0xb3c10781d39322 0x4ec0738145038a 0x58c36484dd09c6 0x10dc02f805b037a) (w 0xf4c2788e010b8e 0x2fe419588170592 0x1841cd870b0d6e 0x104447c840f089a)))) (q (q (q (w 0xcac40b807107ae 0xe6c20886b717f2 0xcac40b807107b6 0x104435b8bf90736) (w 0xf44038838680bf 0x214353406187b6 0xe1c4af838b07ae 0xe6c2e3832b0f3e)) (q (w 0x6f635b841117f2 0x1b2c0a28379041d 0x1c2c2e3831b007e 0x138c26e8e611c02) (w 0x1174207801b0a2e 0xcac35b8bf900c2 0xeec20888f90f3e 0xe6c02f807107ae))) (q (q (w 0x5141bc81d2807f 0xeec01f813b01ce 0xf5c26e84e30a2e 0x6f4038801b1cc2) (w 0x13c4700870b0b8e 0x11cc47c840f089a 0x10445fc806108ba 0x1e7c1cd832b0d6e)) (q (w 0x5141bc403f80be 0x231c0ed8470837b 0x25dc12b88a7110e 0x7147328d00838b) (w 0x171c24b85a9037a 0x11342788e010e16 0x138c26e847708e6 0x1174207801b0a2e)))))) (q (q (q (q (q (w 0xcac35b8bf900c2 0xeec20888f90f3e 0x1c4730805f07ae 0x1a3a01fc03f0736) (w 0xe2c1eb8535010a 0x11cc01f838707f2 0x2fe402f8061081e 0x10442e3870b11f2)) (q (w 0xe6c35b879f0656 0xeec73783d6807f 0x123424580ce80bf 0x33e4e98d6c80c3) (w 0x17720dec615082d 0x117a0e2c6f91eb6 0x1c8c173406d80da 0x215c3e1872683a7))) (q (q (w 0x248c02c89210d8a 0x95e48a889b03be 0x77c1b9834114c5 0x5d412b42cf8286) (w 0x61c1fb42e78ae2 0xcce2398cd68657 0x22ec2b081e90c4d 0x212c4f686cf164e)) (q (w 0xcac0a186c30d8a 0xd8e29080531226 0xda653a82b70c51 0xda21bcc1cf1285) (w 0x165c2b088bb03a2 0xcac23080d906f2 0x226c02989130286 0xf54231437986c6)))) (q (q (q (w 0xde636183791866 0x30cc1ea839b1065 0x244c0a186c3085a 0x3645e943d380a6) (w 0x14c489832b0286 0xd8e1bc84f106c6 0x3b542368b3514f1 0x27b459388bb06c6)) (q (w 0xcac36786c51096 0xcca1bcc0531226 0x22ec0f483790ab6 0x1b1442589ed164e) (w 0x14c489832b0d9e 0x74423983688667 0x226c02989130656 0x50c06c894286d3))) (q (q (w 0xde619980531226 0x73c0bd81851da9 0xda445d83630cba 0x14c489814301b2) (w 0xf4c1bc84730666 0x616111830a82f7 0x5ec48a83df0655 0xcce3988f8e8657)) (q (w 0x16aa1b1c56306c9 0xb8c17c821701a2 0x12b435b8917092e 0x226c086848909e2) (w 0xbfa068c32b1226 0x1cfc59680d10b5e 0x245c362884b10ae 0x122427884ad0d6e))))) (q (q (q (q (w 0x2454589889b021a 0xd0c195891302f6 0x3441a186ea81a3 0x14ac31a40d18d9e) (w 0x10a1b2c32b1226 0x23641b28363199a 0x10e068832b1226 0x244c02185190c69)) (q (w 0x22ea021c0d10656 0x246c02180d180fa 0x10e0bd8915121a 0xd9642b87c30b19) (w 0x2454021889b0d8a 0xf92021c5e302f6 0x247c2448c8306c6 0x248c2a083b30066))) (q (q (w 0x34419589130086 0x5ec48a890d1236 0x243448d807c8067 0x251a0bdc17b122a) (w 0x5ec45d8363191e 0x248c6418033154a 0xcac48984890086 0x58c02084c68067)) (q (w 0x320c68a8acd06c6 0x1afc24488d90106 0x226a021c0331242 0x45608a86211602) (w 0x4542f28e01122d 0x20c029891f122a 0x1afc244803b1232 0x10c45d80331242)))) (q (q (q (w 0xe6c0368540822b 0x2c9448b8aa90eaa 0x247c48a863f0bca 0xec48c808300a6) (w 0x1afc08a80431176 0x2452021c0331242 0x2484021831700a6 0x8f453140438066)) (q (w 0x248401d891900db 0x1c6c50e41158066 0x16720bdc0331242 0x5ec32e846103da) (w 0x248408a891f0e36 0x96c2ca41158066 0x1c5c28f828902f6 0xcc49081150062))) (q (q (w 0x7cc423889a8063 0x10c48981cf0746 0xc445d80331242 0x3642378468822b) (w 0x316c1b98aa909ae 0x2ffc43987c30d5a 0x248449180431226 0xe847e6417b8066)) (q (w 0x1c6c26f891f02f6 0x4542cb85990e2e 0x15c401d8919092e 0xc445d80331242) (w 0x7443f28bfe822b 0x248c44d80d902f7 0x22ec08a851f0a42 0xc602189130062))))))) (q (q (q (q (q (q (w 0x2adc43987c3059d 0x164489803b1232 0xc448a80430f32 0xcca08ac0331242) (w 0x5f44f680ef042a 0x4a404f87b91622 0xb8c48b8df10242 0x1f843498341063e)) (q (w 0x1e6408a891f0106 0x244c486891b03be 0x16401d89190086 0xcc4908031122a) (w 0x20c34c818c822b 0x1fdc2e888ba8513 0xec48c88d90746 0x45444d8289123e))) (q (q (w 0x244c018891500b2 0xc601989210086 0xec48c803f1f99 0x19d208ac0331242) (w 0x27e42a08439088a 0x247c38a80310c4a 0xb3e0198921022a 0x27b43be8cb50f11)) (q (w 0x2c3c3dc802b042a 0x77c6f8817d063e 0x1d9a195c2e30682 0xcac48a83c1028a) (w 0x226c3f082e3013e 0x245c04186990512 0x246c08a891f059e 0x24640218913121a)))) (q (q (q (w 0x14ec01989210076 0x9c414d40838062 0x274c5ab8db705f2 0x21b443782370e7e) (w 0x1b3c4df8b5f10e6 0x10c48984971236 0xec48c80310a76 0x248c01989210686)) (q (w 0x24843f082e30106 0x31cc7b440318066 0x2d7c43982370f56 0x1f841a182e3137e) (w 0x10e2f2891e8067 0x298a041c6c300d9 0x20c49041158686 0xcdc40e40838bd6))) (q (q (w 0xbc42da89cc84e3 0x21ec08e889b0b1e 0x1cfc66e89e50726 0x2adc43987c30f56) (w 0x1afc2d389150fc2 0x248c48985eb1242 0x236431f8083030e 0x27e2041c0311222)) (q (w 0xcc48942898e2a 0x16436789150ace 0x16a448682891246 0x10ca019c083123e) (w 0xa6e4df886f15b2 0xcd41ad87db05f5 0x1c3c57586cd0e0a 0x27b45228d4f1136))))) (q (q (q (q (w 0x215c42588550e7e 0x24440c389230d8a 0x73c66c42cf8062 0xcd436684eb05e3) (w 0x1c643a28d650316 0x1ac431282cf122a 0xa6c0c389231226 0xc448880331242)) (q (w 0x2452019c083123e 0x42a041c567062e 0x3dcc1b0410b8266 0x1c642cd429b9536) (w 0x9d613a8b64859f 0x1c1c250804d0501 0x21344258a3901e2 0x448a86c505ce))) (q (q (w 0x244c633818708fe 0xc4488803b1242 0x120412d822e809b 0xee436085a51ce2) (w 0xa063608fac845f 0x26f401a858508f5 0x34941eb85b50876 0x112414242e7873e)) (q (w 0xa0417387e9017e 0xee465c86c10b4a 0x246402680bf845e 0xbdc06842818066) (w 0xee411789150502 0xec2d28921009a 0x243448d80331232 0x169417b8d768067)))) (q (q (q (w 0x2fc11789150772 0xa24041404d8066 0x162c34389aa8107 0x1c6450e40bf81e6) (w 0x226c099847c81a3 0x23640f081df10f6 0x250c0f980d8845f 0x3442398597039e)) (q (w 0xcc29d854b122a 0x173a140c04d1ae2 0x1b3c0f4889b01b2 0x34423989230bae) (w 0x105a068c0311222 0x1b3c27e840501c6 0x1b6c62484d081c7 0x75c358869d0d3e))) (q (q (w 0x189435886950d3a 0x248c35886251bf2 0x1f0c51c89d301c6 0x1b141178857109a) (w 0x34448a853f0a92 0x35c42f582811176 0x244448688d91236 0xcc29d85a90062)) (q (w 0x132a068c04d1232 0x1b603686bf0632 0x2464019853b0d46 0x2e3c041891f009a) (w 0x38e06889210d7e 0x2464019853b00d9 0x2e3c041891f009a 0x13606889210d7e)))))) (q (q (q (q (q (w 0x22ec166854b1229 0x17c6478e6f072e 0xd43f7405f8a76 0xe7c3558283175e) (w 0x333401a8e3880db 0xe7c39d806d0b86 0x1244247805f0712 0x1aac04180e3009a)) (q (w 0x14ec46c80d11242 0x46c340358066 0x244401a89130066 0x8f448f404d8062) (w 0x61c29d8b7d0fc2 0x7a401d89191222 0x1344908059122a 0x154c45d803118ce))) (q (q (w 0x17e01980351226 0x1f0c0f683110b2d 0x36428486eb10ce 0x1b3c45d805f1136) (w 0x248402c89150aa6 0x244c6338187009a 0x2444019853b006a 0x3cc58a40338062)) (q (w 0x2dc402589e4806b 0x17e5e98920809b 0x1fa2036c7cd030d 0x46c1e385fd09de) (w 0x248a041c13303ca 0xfd404185b71f46 0x5d403689130066 0x1aba041c0311222)))) (q (q (q (w 0x1fa4516812f0d7e 0x4bc79840d183f6 0xcba071c491145a 0x38a0ebc0711a46) (w 0x75c06887e90322 0x75c6c540d18066 0x69466681fb01a2 0x289c3f0851b0a5e)) (q (w 0x22ec03e892100b2 0x5d403689130106 0x244448688d91236 0x1f82041c0330062) (w 0xd60188911006a 0xd1419c8c870a1d 0x246c6f8845314de 0x215c3d587c3121a))) (q (q (w 0x15241a7884b13da 0x1b1442a8a451792 0x15fc0ef80311222 0x24843628855148a) (w 0x20c44d81df006a 0xc2a01ac03309e2 0x45459440839756 0x13c45ed886d13a6)) (q (w 0x1b3c01d89190066 0xd448a80011242 0x3460188911030e 0x11fc51c89d30975) (w 0x21b44ec40e3830e 0xcc27885a901c6 0xec48c81870d9e 0x248406885510a9a))))) (q (q (q (q (w 0x245401889110002 0x8dc7b440d1806a 0x36dc597886701da 0xd0c17187411652) (w 0x34448f871b14c6 0x4490803b1232 0xc4488890d030e 0x245401984f10b52)) (q (w 0x1afc2d340d1806a 0x149428a8ed4822b 0x64601a89150066 0x1afc08a8177171d) (w 0xd448a80d11226 0xcc278805e82ef 0x17e06c892302ee 0x4bc3f4839f1681))) (q (q (w 0x3b540bbc45b099e 0x2364291851301b6 0xd448a816d0066 0x17e02f80d11226) (w 0x14540c88ccd02ed 0x244c0b6805f0a4a 0xcc01a891501a2 0x116c055403391b2)) (q (w 0x149428a8ed5199a 0xd6019803111b2 0x15642cb84730085 0xcc48b8e711232) (w 0x4bc3f480111daa 0x7cc01a8dd70266 0x8f449140439b16 0x1f8438d8717123e)))) (q (q (q (w 0x3ac490405f9232 0x1d64019831500be 0x7cc021811b0fd2 0x1c468c4035806a) (w 0xc401a800f0776 0x195455e40358066 0x22ec099810b149e 0x1b041dc875900fa)) (q (w 0x245448688d91236 0xcc0758921006a 0x358468c40439242 0x17e0198031145a) (w 0x1bbc6e185b31841 0x2ae4e984fd0686 0x245c068c03b1f8d 0x164513891f0066))) (q (q (w 0xd601a89150086 0x2482021ca2700b1 0xcc48b8c3301a2 0x1c6c13f40d1923e) (w 0xfbc13f410b8076 0xcc018810a82ef 0xfac29280dc8217 0xcc23981770216)) (q (w 0x248438d803b18ce 0x244c01889110002 0x70a06ec0d1006a 0x13c4e2870713da) (w 0x17c42f3884d1096 0x245402c89210d8a 0x319c0c3847f01ba 0x245c48d80351226)))))))) (q (q (q (q (q (q (w 0xd601889110066 0x61c01480d91889 0xd444d80311222 0x37607987e080b3) (w 0x95c000892100b2 0x226c01889110052 0x3744884059806a 0x37601a889b0062)) (q (w 0x1a1c341832d0b15 0x42e4328ad30946 0x142408587411f75 0x248c06c81dd0e36) (w 0x10c513891501ba 0x2444019891701a2 0x244c01a889b0062 0x102402f404380b2))) (q (q (w 0xcc07586c10772 0x10c49080591226 0xca02cc4730067 0x2154522857f089a) (w 0x77c018891109fe 0x16448a80351136 0x34402189210d8a 0xce2918ac28063)) (q (w 0xd643c803b1d89 0xf02021c55910f1 0x1b6c382405983da 0x11bc793828d0522) (w 0x211a02fc0cb0186 0x3d4c5b840c383a2 0x3272068c9cf13da 0x36648281330ba2)))) (q (q (q (w 0x5a43228551085d 0x1baa06ec9ed0e0e 0xe946b740eb97be 0xa44424169802a) (w 0x1b0c09d41779106 0x69618d80308323 0x42a0e1c3e10d89 0x3bfc1a9410b81e6)) (q (w 0xa746158ec91dd2 0x2bac388804b0c7a 0x27b44ee8abf196a 0x1eec2fa85e706ea) (w 0xcd41b987630f72 0x1c6436188eb12fa 0x100c2dc41d792f2 0x1a5436d8cd30bce))) (q (q (w 0x14ec0eb86d90e02 0x2a243eb8a1d039e 0x1c64359851f12f2 0x368c6b441d7807e) (w 0x1c64362884b13da 0x1bd20eec1911306 0x149c0c788a50ac2 0x17720fdc53b03ba)) (q (w 0x28e433d80bf0ca2 0x215c42682b70e7e 0x229423086c5169e 0x18944758527031e) (w 0x6444c183350e32 0x260c50b87fc817f 0x772117c6250322 0x334c23682cf0a76))))) (q (q (q (q (w 0x2fc6b486db045e 0x2fe01f871912ca 0x2fc23681fb059d 0x23140ea888483bb) (w 0x334c3fe8f3305a6 0x35a436d86dd03ba 0x2fc312871911d6 0x3cc254884c83bb)) (q (w 0x221425885dd0d8a 0x11840e881db118a 0x149c291818f114a 0xf044b281dd09e2) (w 0x6444c188eb017e 0x73c33240bf866a 0x2fe0c88983017e 0xc445286391109))) (q (q (w 0x7741698bb883bb 0x23ac36288570f86 0x63c55685271206 0x2fc38c8c1b0e8a) (w 0x221205fc1911306 0xadc1ba82db06aa 0x7760c88983017e 0x179c33e864d0b71)) (q (w 0x6444c1871903ba 0x77623080bf12f2 0x73c3e587f51149 0x7ec13d835e83f7) (w 0x7ee09d80bf0f76 0x301c693843f031d 0x7ec1e08d9f1512 0x7ee05f871908e6)))) (q (q (q (w 0x23120c1c3410305 0x77638c87a103ba 0x13642c581d712c9 0x1c4431e867d1dd2) (w 0x1ee41ba89ed15d6 0x2fc36188eb06e6 0x22940fd8abf0276 0x165429d81cf0f96)) (q (w 0x75e30f84730e32 0xcd41a085430e01 0x7b42b786db03ae 0x1c640c7861f0b2a) (w 0x7743e588a508e6 0x75e20a8ef6831f 0x2bfa0eec21f0061 0x4d44af41fb977a))) (q (q (w 0xfc4cd421f825e 0x1be0378030845f 0x36da12bc5f31329 0x3ae55f89d301d6) (w 0x7ee25a875903f5 0x9fe3d5878716e1 0x122472a80411999 0x99c1b940418776)) (q (w 0x10c441c428197ba 0xa0e3428aeb0e1a 0x25ea015c02b040d 0x76444a42078076) (w 0x4441428983be 0x2dfa146c8851122 0x191c4bb802508fe 0x40c0d0429192ce)))))) (q (q (w 0x1c64019410382b2 0xb3603e88c28067 0x3b1451385ef12bd 0xfe41f9838b1c36) (w 0x205c1c3803107da 0xb9e0098384859f 0x22fa17bc6590ce9 0x8417180e70682)) (q (w 0x5c414b88250fe2 0x8640a86b305ce 0xc6c01886a7189d 0x20640a18879006a) (w 0xfcc173838b0042 0x205400983ed07f2 0x4c1c482e70b8e 0x43))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123703179010133),(2,67),(3,77380550699847784177729733),(4,1108007568822427798),(5,9445872500154369015956),(6,1139537164662710374),(8,68009641239055924328562821),(9,163),(10,119860593524869),(11,77380587588825184741286048),(12,14647097636781151133702),(13,119860593524871),(14,1013431975707672733),(15,119860593524883),(16,959346993972412540),(18,16912449588),(19,72846562295392469364818062),(20,16979255381),(21,3099219652964123844614),(24,1376296),(25,1139543211977056444),(27,1139537705760907317),(28,8117414157133615939717),(29,2040039),(31,1876181),(32,9335052418626105172130),(33,74961702855361106359713912),(34,68010231742054406217244806),(35,1387164214594281513),(36,53330340913183),(38,20804182023),(39,4612231015561058508885),(41,15101255893),(42,123709689479301),(43,139103724937421),(44,1139543211977121951),(46,129665559258870089339551829),(47,23112760264852499306148624005555839033456899162232),(48,117112150016204),(54,53332153114652),(55,9195020328),(57,1139540463600836772),(59,123709353992325),(62,544993835538202655),(65,6896623436806820511134950149881908),(67,11437368682000677060629),(69,114857398681837378682609756),(70,519972228317351986096842500730718748360748),(73,8707854109071897763973),(77,118211392823431),(79,56631157473327),(80,382835108606115869),(82,4422080338314117699579800034803847),(83,563011532918005801),(85,15385147562959034818613),(88,13959831623),(91,1080981566433968169),(92,1878068121400131637),(93,1531274456545533971),(94,1121517267924459677),(95,9335137994716412035158),(96,7637672709877039988872),(97,47832312832029),(99,515044718053547153251739172996),(103,126038966186406545745215548),(104,227057338851375),(105,129660319644891343849947155),(106,945823972746265076228264656927),(108,9335169481426332737656),(109,9335065932723656384674),(110,15237573611468198895686),(111,619044377583625476291825983541),(112,1098995421161300116),(113,1032478868691268590847188967502),(117,1032515745098262441695207981109),(120,15385615950514420883509),(123,999920074226901139),(124,116556286443604),(125,132506252247176),(127,10000425012),(129,66497856775239681491230772),(130,1121531563320549589),(131,9002970478055991173172),(133,37782326446710080015867933),(135,963852242866847796),(137,14295408692),(138,139104932864215),(139,117108525670452),(140,1035944470648619049),(141,87971467542661),(146,122105677222671446645841952),(155,999917328065093779),(156,2292174759029923295518656737722397),(157,14362280022),(159,963856090553565245),(161,139102516093015),(164,9445818456957900816520),(167,1116979577060253781),(168,8782592875429484397964748338118660),(169,64381166666242057993084980),(170,941305654742876182),(171,136349240860792),(177,131956026753228),(179,46732801187862),(180,8892362087703264919685),(181,923325345322639495),(182,125909182636167),(183,995397782834741403),(185,123709353599109),(187,1139528367697166352),(188,68727060471828),(189,562997786203906077),(190,436878304268812317),(191,4169401061504629465120),(193,423367504178683924),(194,73752924452052736723288116),(195,8322211925),(196,309519166071417308204323258414),(197,1153060607929049303),(198,139102516822173),(199,1139543211977130070),(200,16711860310),(201,63145226128570329490770957093665341460),(202,15680241429891399680048),(203,68727597342765),(204,558512881428783188),(205,127008023134343),(210,2039848),(213,1022575346901097381969671741463),(215,2150187976193165593699170983927814),(216,277330607474187983474303238160),(217,8191151593832687255694),(218,76473450434695295748857940),(219,557140121105158535093331165341),(220,265741518428700692),(222,130300517490780),(223,11437458731452430729220),(225,4612231004565539422268),(226,5132046388157585925557391514157108),(228,138552828133500),(229,1080989262411522089),(230,25301409886),(233,5132063720527356960465788486303901),(235,130305886830728),(238,125905154768936),(247,1013430876867125393),(251,8117414157133615939731),(253,1040449720550473860),(254,40878629220687645862318704592448446470),(255,20804984885),(256,29058572326),(258,1085494519158644788),(259,136903559790678),(260,1153045213960839328),(262,4169419077550594138141),(263,1157563659410718876),(264,74357940935334443680751763),(265,14094852772111974023247),(268,10773348923201055662084),(269,2515281263158786803703400460992540),(271,1117010915222388856),(273,125905692565556),(274,125905155432500),(275,774711505958502453),(276,1026915284316102788),(277,8523395679379462021252),(279,136353737015396),(282,15681453008141989330991),(284,8782545832500836828512826727710760),(285,1013428127349784711),(286,68727060881461),(288,131949516382249),(289,95668787273862),(290,126455515512999),(291,126456656355462),(293,1013431426018992285),(294,68726859145238),(296,1135025313731870844),(298,1139534415213011077),(299,1035953266204917801),(301,131956496613585),(304,1072093554632464304967744978966),(307,1842030525804879918),(308,1099010815733571789),(310,14094753684674505842736),(311,80273342496881),(312,169328750534676),(313,102266259734690),(314,1387141674136117293),(316,1711543788650840109),(317,1384500),(318,633901773896676373163667005650),(319,8782545832500836828512826727735336),(320,15090877862452845158432),(321,115456548303268648375926828),(322,1108012517094457479),(323,9224385467181551575197),(324,86871888371745),(326,9150598488138068394000),(327,8449626697142906290228),(328,67707742059698682522214420),(331,139102651064477),(333,170161290184051369954878238237849739968556),(335,47831507525649),(336,4132561619850535206916),(338,563016480720437301),(339,515045321926098099812703469702),(341,1099002018432000147),(344,68725987049503),(345,8855391987227976958005),(346,1026906484531585052),(352,207273444778071),(356,131956765106389),(358,64078898155696474016088130),(359,76472490947270798046445700),(361,1085469776657268881),(362,1153045214430625949),(371,108311694327940),(374,12013690932),(375,539806844529100956085009957009),(376,88518874087484),(377,9150305718973622263861),(378,563003285574066193),(379,77380144848955765042036910),(384,34714098371530974360876913147404806476809793323014),(385,12684927028),(386,12684795956),(387,11074183220),(388,712735),(389,9002857882567748780084),(398,16644374581),(399,29139205857302),(400,127008023117969),(401,13429734148748914237484),(402,9150598488138068492316),(404,8855157817642694377618),(407,122060220784775),(408,1139543211977195725),(424,851275997957562420),(425,139100906020916),(427,103915459944500),(428,9335083923479846879284),(430,1080950232232018052),(434,207266331238429),(437,1080949679388434460),(439,1135039062928752761),(445,80273342496835),(446,32040223973969267557703684),(447,123709756710964),(448,169882935935029),(449,1697925785841057845),(451,896305396087570564),(453,124804368744580),(455,123709353992244),(457,169330495365149),(467,1031444175731146949),(468,1026937276964839556),(472,66527366488151),(480,1139543211977121952),(481,123709353992340),(482,1080990919531618510),(483,10537312308),(485,14295867549),(486,1108009217821393103),(487,8302034753246812422172),(494,8486204891529061244949),(495,68727597703255),(497,1117009262599110697),(499,9445872500154033217681),(500,15053020595190753755202),(502,923326993851793540),(504,2211017883516157902312198535028742),(505,932334193106534532),(506,14430101663),(508,986377388634980484),(509,72845344589573133771571336),(510,1013429777355882700),(512,37782031186206661762342940),(513,1108018014988288207),(514,940937193163787259717503000608),(515,9003002017000365203508),(516,127008023117957),(518,1099004218328096973),(521,127008023158919),(523,68727597793372),(524,132506252320901),(526,138554371768461),(527,72845898136035275568423069),(529,14020660529033867255905),(530,8892366597351481647157),(531,9445746396066267529375),(532,1035953273654157408),(533,567659611894114294978831787170373013356594),(538,1121517267924459716),(542,118211393126535),(544,1040455223410737285),(545,8301998720048258031644),(549,68010121097625910757654649),(551,18777597050400550140588372530861391916),(556,871611341558262914637088686096),(563,20771479621279251839890782884747853828),(565,8295815049477271720431909322899509),(576,1085494519159070935),(578,1098998719897116820),(579,1099005318040682629),(586,423371353878822932),(589,1026887242205634647),(597,120960574849172),(601,1130537661654278292),(603,56825417196149820548546612),(604,9445818456959310586071),(606,1139536064413335652),(612,122060220711062),(615,123709488226454),(621,5192923331156999191128259740041336),(626,549490835612491793),(627,623996137740767002339090776239),(630,76171403532808471092543643),(631,118208238616711),(634,108313439338637),(636,2535563671855190644012429787316228),(640,9187564039927376830671),(643,118208171507857),(645,563008231094616093),(646,563000536660877332),(664,8412728730136951906404),(665,8486515701484524347494),(668,1108007568553976006),(670,4612122915423555682333),(679,1026938370905661526),(683,7748189985644835847037650700091422),(691,1121528813736173783),(692,16443416628),(694,130857387475110),(699,1040453574143418566),(702,923326994590113926),(704,68725181382685),(707,1035945576334688389),(711,7932996257091933094033),(712,123709488226439),(713,74054454800065657444663443),(720,62128917299217),(721,139102516387987),(723,139104933036257),(726,7231862353554427674757),(728,16443547700),(731,563003285507317813),(732,1139537163924217958),(736,129757741613220),(738,120960574963764),(741,118211795779636),(744,1139527814586032285),(745,68725986730022),(746,26390829465622),(747,8302025743298779676831),(750,1139514621251829812),(751,1080995317578129614),(752,126459139006505),(764,1139533865389334624),(765,841874185612567443835506540596),(766,968361341596360756),(768,1013430876330262687),(769,1711436586065633325),(772,1117018059967356969),(774,134698496589876),(775,208915598770235),(776,1387164214124453908),(777,4612149935922680864816),(779,563003285909987357),(780,1139547610023682263),(781,117112082309172),(785,1139543212245663940),(788,8892267489015909285920),(790,77380587593335930254500013),(795,9335034403677772824780),(797,138555176222816),(805,13503521126143398363182),(809,76473782561672966346342588),(810,116009349562505),(811,495449291633688608),(812,131407076245678),(815,87421241950353),(817,68725181423645),(820,118207835955252),(821,9076883578784258318534),(822,81922609545268),(823,7748326147773932134452),(825,118211795263540),(827,120960709206068),(832,131956832239737),(836,103915594154037),(840,76473450461721297935818940),(848,125909249073204),(855,1116980678585647157),(858,623988277066311086771828523061),(860,1085493419445690420),(861,270245117250756637),(862,1139528367697281054),(867,9335088446873300566118),(872,9445746393866707402911),(873,1711498158918287413),(879,1139528367697264668),(880,77380403053824951515848824),(886,1711436585126035516),(887,1711436585126035509),(888,53331683049503),(889,1035953269224972318),(894,77380587570808036982833302),(895,1117016416672743440),(897,1153060608667254972),(899,3383639),(900,1139537157682937943),(912,169333179719700),(914,463903750525100064),(916,1769950938648330244),(917,1787965337157812228),(919,1139536613564719249),(920,1823994134176776196),(921,3318039),(922,1842008532686258180),(925,1121526064957112516),(926,3099219652963989602310),(927,3547445),(931,11363757328498919055401),(932,7637744768021773295752),(933,1751958533056086060),(934,1441220602986995729),(935,626464157218677831915835392145),(937,720662262109577349),(938,125908847091925),(940,15503909011),(941,767548818697252899169624965124),(942,139104663568468),(943,1135033565236396153),(944,1026937271393878057),(945,51681073348640),(946,563017030140936221),(949,1153054010859290769),(950,3514655),(951,15200572009439448866836),(952,3350817),(954,51177306242105847302383458256748167174),(958,1787976885251268612),(959,3449129),(960,544988887534764064),(964,1783483730447679532),(966,1819512527466643500),(967,1842030525603495980),(969,132506251755591),(970,1967606677190458988178662742016029),(973,25636380763),(976,140752589545631),(978,3137847),(979,990895282651799685),(981,3547447),(982,729663412976517216),(984,14942340130748496445506),(993,3547457),(996,15975267724133226807326),(997,139104395993245),(999,216060880781411),(1001,9335137992516516233392),(1006,11438021779274065297461),(1007,588028202835370778104799794103038349844486),(1008,2039860),(1009,3318097),(1011,80273342496875),(1020,123709353918621),(1021,3514711),(1023,238048294379561),(1027,1026900988382969956),(1030,2891897),(1031,1445724208050700348),(1032,954843394345042004),(1034,1134987379439861884),(1035,131951194325124),(1036,963850593599782998),(1037,1035908187637710950),(1039,495449291633590304),(1042,1008886589873487968),(1052,33854018585804027250196524),(1053,3481969),(1056,1860055372158091323),(1057,20871856222),(1060,132506655137927),(1063,563017031751532604),(1069,138548934582325),(1076,633897843965317323446612262942),(1077,74357203016031898994720918),(1082,9076879075184429613254),(1083,62125964107796),(1084,1117012568181407864),(1088,132506520920197),(1094,1720502064537452638),(1100,127001713975383),(1103,123160269267102),(1115,1139543211977056432),(1131,132505044304008),(1137,13960265863),(1138,1139534415213011092),(1142,1121517267924459668),(1144,9187478468785342161058),(1149,175925417467933),(1152,14095024016102748201020),(1153,9445872508951535780027),(1159,68725315641375),(1178,74357461319963234840772743),(1182,66524010504221),(1183,633901773896676373164203933900),(1184,9335178535360133562461),(1189,175925417607213),(1195,1135039062794535033),(1197,1080989269122555988),(1199,1116972980930379896),(1215,1139543212245418148),(1227,8389402653),(1239,88517128732700),(1245,175925887229981),(1247,25636610142),(1249,562997784928837649),(1251,25636356179),(1254,13960265873),(1255,3383607),(1256,210015110307871),(1257,3416445),(1259,7564052382712138514580),(1262,27716730902),(1263,23019110422),(1265,68725785681942),(1266,20804182038),(1267,170430141210655),(1270,3383679),(1271,563003285909987388),(1274,954846142989500446),(1282,8744711522236567945300),(1283,210014305001551),(1284,3137913),(1285,170432422879279),(1288,21542846558),(1289,4169428083101051199520),(1292,1108003719927685270),(1295,1085494519158989007),(1297,20804984882),(1299,139104932995287),(1300,140754200477909),(1301,53332152852502),(1302,135254360244371),(1303,21542944862),(1304,918837137985609860),(1306,7932847631706153353351),(1307,2548021),(1308,3416405),(1310,175930249486368),(1312,3137845),(1314,3514721),(1316,75566055071188231870718099),(1317,27917778992),(1319,127008023134358),(1322,3449173),(1323,1139532216055480416),(1324,623995532539951397781544075412),(1325,968383332164452484),(1326,9445818456959444811983),(1328,25636610158),(1331,1004404982089474194),(1334,123709488152735),(1335,8120565792),(1336,170427859460137),(1337,132506252263560),(1339,2629943),(1345,25994340227052891329839108),(1347,8191070527389791600782),(1349,169328347742228),(1352,1116974629257904180),(1353,1013431976714281105),(1354,633901773896568258178059108436),(1355,210023566991510),(1356,14905469169393964777511),(1357,262470492037476332793191841836),(1358,1013427024684040328),(1359,115464959982556156892053524),(1361,3088693),(1362,1139531666433941652),(1363,32988905898016),(1365,68723033767958),(1369,117653515960360),(1370,1040453574143393942),(1371,210014305050718),(1372,1139527817807241364),(1373,32988905996308),(1374,13758939272),(1375,3416373),(1376,1153060607593439420),(1383,3137857),(1384,60479448154144),(1385,3514709),(1386,981901280825409620),(1387,123709958094993),(1389,175925014814737),(1390,8523395679379461947524),(1392,68727664812061),(1393,66196547657539709675143308),(1395,123314603042287727034376258),(1396,1139543212849668321),(1397,25636356147),(1400,15384967400829514850324),(1405,9445746390018014355616),(1408,53329870970909),(1409,83021986971678),(1410,32988704587808),(1411,1391681012522254396),(1413,27917778976),(1416,32988905865236),(1418,29139205857300),(1420,3121463),(1421,53329870954516),(1422,68725986730015),(1423,1121517267790217412),(1424,87970997764241),(1426,60479649480735),(1428,208915598639164),(1431,563000534983131174),(1432,563017029335293981),(1433,136903425425460),(1435,131957436039345),(1438,77380587629366377950486741),(1444,1013422626704695429),(1445,37783433282875301464260644),(1449,2271904730338006202848682145497134),(1453,72845344589573134576918664),(1454,175928370397215),(1455,67076517937190),(1457,76167344708617620161298516),(1458,169328817643556),(1459,1134993975838171159),(1460,210015110307927),(1461,1139531116677685405),(1464,20804182054),(1466,8191138083033805144206),(1468,136903896260767),(1472,208915598770268),(1473,238051180060713),(1476,563003283091013663),(1478,436900847075950624),(1479,140754200477925),(1482,11879637126),(1483,563017030878855200),(1485,113260906135695),(1487,761197407266455684),(1491,117658348167263),(1496,15385147558010427047996),(1499,122060220711071),(1500,1139543212245655728),(1501,68725315518495),(1503,14906410421714944262173),(1510,72845455265533977341075592),(1513,68727597662268),(1514,68725651144733),(1515,68725651243040),(1516,1153054011731837073),(1518,175925014896672),(1522,73752592523240603670274196),(1524,68725181243421),(1530,87970997764231),(1533,33551491928950896100589612),(1535,210015110225951),(1542,9445746396066401747101),(1544,1135024764445753439),(1545,237502900961340),(1548,66497856896837421320347796),(1549,9445872513900143747260),(1554,1108005919286091926),(1560,127008962699430),(1565,131951059410985),(1566,72846082459336082153635976),(1572,1099010815599329485),(1574,1117019159479066665),(1575,8412372896833289904169),(1576,954848891298807869),(1577,1441220607819030569),(1578,1085494518889906311),(1580,1135033560404377661),(1582,1004371439132074001),(1583,140754200223957),(1584,170430141087775),(1585,68727597162525),(1588,68010157747890537482051728),(1589,1441214007192395808),(1593,20804460563),(1594,136354743590953),(1597,131957436039311),(1598,210014103674911),(1602,9150589481488032718968),(1603,210027525054511),(1606,175929444007953),(1607,122060220391559),(1608,936845490254913676),(1609,23690199062),(1610,3579091739247529689110),(1612,1711436585461653564),(1614,1139547059529613432),(1616,208915598639163),(1617,1108009218089869462),(1619,9150553421901131186296),(1620,1720550987703746607),(1624,127008492937429),(1625,1711436584051941421),(1626,25636356155),(1628,130857387729111),(1630,544988887400054815),(1631,1026940575633997924),(1632,127008023158934),(1634,69219231389185426411004063),(1635,25636487227),(1636,1080987062784229417),(1638,981902929958592674),(1639,2271899778577775274351287710793772),(1641,981902380337037398),(1642,1121522215592165524),(1644,67076518019104),(1645,139104663568484),(1647,9335169515514481582200),(1648,1135033558256984105),(1649,74961333834901890245099640),(1653,175924612161553),(1654,127008023117960),(1655,1117025213370474616),(1656,1117019159478968361),(1657,1116968032187777040),(1660,14942340134597927993410),(1666,435579043897361968613270922093486078681105),(1668,67103426624814251550957703),(1671,13758505093),(1673,127008492937366),(1675,113812742217864),(1676,1026937276561686660),(1682,13960265861),(1683,1026937277233332422),(1685,1080990361252044841),(1686,1035953268285448208),(1690,123314344747336099095494722),(1698,170431214927919),(1700,1711436586065690677),(1702,132504910069896),(1704,106389051217826614702506001),(1705,4219246330294658346999938901147780),(1706,132505447014536),(1710,9150598491986426708088),(1714,76473782561672966145056988),(1725,563003286043926557),(1726,1441214007192322065),(1730,1945617168344031263),(1735,1099008066954502308),(1742,8389599342),(1743,1153054010859307168),(1744,11363649242107861958661),(1749,175928370339857),(1751,8120606742),(1755,169328817643540),(1757,1098999269653364869),(1761,15385147560759206117436),(1763,1139534415481462938),(1766,1153045214430625887),(1771,1013430876867518624),(1772,11438233373678686683154),(1774,15385147558008279416877),(1776,1697904893777846279),(1779,132506654990502),(1780,68725651185696),(1781,120960574529669),(1784,175928370495517),(1785,175928370438173),(1786,8892344050210917433480),(1791,463917494420447261),(1800,1139534415078768788),(1804,139102516387973),(1810,14899929223),(1811,549495785696673833),(1813,1139543212245663908),(1817,1121530463808921815),(1827,463924093772152873),(1829,15385147574503101579341),(1831,1387190602873348146),(1832,29140279599124),(1833,25637412989),(1834,139102651064525),(1839,1720563079982604310),(1840,127006747459719),(1843,26296571781038489540403204),(1845,1711436586065559597),(1846,32988905996310),(1848,127008694296791),(1850,9150598493085333971064),(1851,563006584780136489),(1856,9482747966750479745108),(1857,131956831281231),(1858,1116979029250982008),(1860,1008926177124515936),(1863,67077121941551),(1873,14765695109),(1875,21476384816),(1878,170431214952489),(1879,563012082740985904),(1883,277331515939669825596911108140),(1886,8191250680721137983623),(1888,1711436585125765173),(1889,175929444237357),(1890,1035947774888738918),(1892,262474118076930293647676858374),(1893,15385147574503235821645),(1896,53175367061162516977590561641689399302),(1901,32040297805993102333558828),(1902,1819512527668027438),(1932,623994323798500117755466940549),(1933,9335169517714511872120),(1934,1824030971037630470),(1935,1116980128896811128),(1937,9150598491985956544632),(1939,9150598490336890331256),(1960,1013431426018943123),(1963,132506520756388),(1973,463918595878305799),(1979,74962293160180313788874872),(1993,2292187139941215097370564656316460),(2002,1080989269927862368),(2009,1117024657037123625),(2010,1139537714687279268),(2014,1035953266204901417),(2017,9335151509363181977757),(2023,1080990369707851817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692193 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8431b8b9f059d 0x4c1f983ed07f2 0x61c0cc4021902a 0x5c6239825a806b) (w 0x1b1a083c569020d 0x7c43a941998b72 0xb3e2b4840684b7 0x16b2022c24b0089)) (q (w 0x3b2c0c3407580ea 0x5e6cf80168497 0x1f4a188c6051d6d 0x13c0c3431580a6) (w 0xc5e3038b52809f 0x62218cc605199d 0x7546be41898c86 0xcae2fd8a908637))) (q (q (w 0x712196c6cf1951 0xeb406e41c58df6 0x42e1a6810a81bb 0xc216bc2d70061) (w 0xb4401842db85b6 0x1fe03f803085a3 0xc2042c0850061 0x8fc018407980f2)) (q (w 0x87610e8030847f 0xc2110c2210061 0x964018427b84f6 0x91612482448063) (w 0x8a2121c2490485 0x92411342298492 0x96612482dc844f 0xc7216ec24905bd)))) (q (q (q (w 0x181404642498492 0x16c40ee85c2811b 0x1b14078884c83bb 0x841c582e703ba) (w 0x77401f881083bb 0xabc12141dd8f5a 0x206c61886c10bb2 0xe1c1c581dd0bde)) (q (w 0x2e3c33883d083bb 0x7744af873b0d7e 0xe1c40b82e70716 0xa2e145822683bb) (w 0xb7e355873b0b86 0xa2e2e1828b0b79 0xc763f082df0349 0xe1c199c08507ad))) (q (q (w 0x201a1a6c2e70026 0xd3e1a685f5007e 0x16f21aac5f504f5 0x112c41284fd037a) (w 0xd5440385b103ba 0x4c1f683f907e6 0x20441c582e70042 0x1df440c41bd869e)) (q (w 0x3b40ee81510f12 0x80c1058a7101ea 0x28e44e985c10326 0x215c42686150f56) (w 0x1b1420b834b067a 0x9bc3f3837b17a6 0x13f440381bd05ce 0x86010834f1022))))) (q (q (q (q (w 0x440c801303b9 0x20444038021104a 0x861a685f5069e 0xb9c3f082df189d) (w 0x257c01d881b0716 0x1b2010c34d0042 0xa7414141518c2e 0x180c187831305d2)) (q (w 0x30f20c9c6cf0e1a 0x6f604482db03ea 0x77616b821d0061 0x71a101c47319d9) (w 0xc2a0b2c1650ab6 0xb6c1fd426f8ad2 0xb7e6608cf08507 0xb4616b82d104e5))) (q (q (w 0x4ac3b980030431 0xcdc19f87330e96 0x8dc17d82fd1dba 0xb8c1868087061e) (w 0x1bba001c73f0f56 0x6417e412b89fa 0x8dc01887890416 0xadc1618337045a)) (q (w 0x2d741b98d4516e2 0x7643e187ab0e7e 0x26b40428d8505c6 0x29dc5ae421992ba) (w 0x86610c82c71d5a 0xb0e110839f1e31 0x10a16bc08507b1 0x157c46140438aba)))) (q (q (q (w 0x14406442e792ca 0x53c4b94051819a 0xbf619f8ec2829f 0x10ec1428d250041) (w 0x1b0465c85a50bbe 0x4b401042858772 0x29dc62941318262 0x8fc2b6434b96e2)) (q (w 0xe5c6a6434d877a 0x3a2466688d6869f 0x1d64142435591de 0x64a1afc98906b7) (w 0x212c3d589d313da 0xc20c9c857109a 0xa2a1b0c22d0416 0xa44453428b8d46))) (q (q (w 0x13e2148c0e7078e 0x3dac72580f501da 0xd0c3908b290426 0x259c0c3847f0d9e) (w 0x21cc2f48987007e 0x1eac55f89d30ff6 0x262c18687a30f52 0x69411987e105c6)) (q (w 0x9ea1b1c03b1312 0x3741f480e308d6 0x13c426884b0496 0x1b3c4c589450d8a) (w 0x264c2f785eb0bce 0xfc4b384b50bf2 0x17241b189910852 0x37601f8966809f)))))) (q (q (q (q (q (w 0x32d419e8c730601 0x3062071c2e30d9e 0xd2427888a7135e 0xcb43738273066a) (w 0x1e3c147808d0526 0x10ac1f482e105d2 0x1c3c13c82910a9a 0x231c4c588ef128a)) (q (w 0x274c42b87c30612 0x13c4c485a50b52 0x1b3c426824b092e 0x27b406e847f0426) (w 0x264c362884b0e0e 0x12d41b189910bf2 0x2e40718eda811b 0x2340cb80d11bc2))) (q (q (w 0x16a406e847f0426 0x13c367898b128a 0x274c42b873f0f56 0x212c4f68707109a) (w 0x12d42fc89930d8a 0xe0a046c3631322 0x17e44c986c5128a 0xd8c4c8804f096a)) (q (w 0x240430e83168173 0x1c3412f833b0c1e 0xcb441c40d18d9e 0x1b3c13c870d1202) (w 0x9e42f8883881bb 0x3a22071c5510d9e 0x24404a8021015a 0x6840ae815b04e6)))) (q (q (q (w 0x2464778103034e 0x846848ebd0ad9 0x5640ae815b0376 0x106c518409596ea) (w 0x2540e3819d06ce 0x1cd40f18023016a 0x105c30e83e90ee2 0x4a45ba809109e2)) (q (w 0x282c0c98a6f023a 0xf1c07182930c86 0xcd41a488a7135e 0x154431e80d101ba) (w 0x1c34639853b0a9a 0x2344c380b90e1e 0x1f0c3d589d313da 0x215c426884b118e))) (q (q (w 0x13c4c486c50612 0x264c4c589450d9e 0xd8c4c884b50bf2 0x351413f8ed0809f) (w 0x1ffc026837118e6 0x1cfc3d587c305c6 0xbc0168a8a811b 0xe6c1458b1e805b)) (q (w 0xfc21440918d5a 0x2b62d28622812b 0xff205ac03f0ebd 0x297205cc5230a26) (w 0x96433d40d18aba 0x8206ec6590c5a 0x82071c88102da 0x6e00a801f0036))))) (q (q (q (q (w 0x7e236862f0cf5 0x56e21385610035 0x16742cc851102e1 0x18cc10e85be82bb) (w 0x1e401041938d62 0x13c4bb406f80de 0x71e08f87748377 0x6da0f1c0a90035)) (q (w 0x2a4c0fa83d90a2a 0x7d6009847500fe 0x16fc1c686a50105 0x1854041c5b10b82) (w 0x16e42f589808427 0xe34067421d8052 0x33e36281c3109a 0x6ba0e1c3350425))) (q (q (w 0xa541b9804d04ee 0x6be5b881d916ba 0x214199839f03f5 0x84e618823f0772) (w 0x58a125c221090d 0x11b400d4259957a 0x16c41ab818484bf 0x3774150812a830b)) (q (w 0x370c19186ec8257 0xc4213bc4fd13a6 0x9fe37586e90a0a 0x1d1a145c0e70d69) (w 0xd0c525428f85c6 0x101422c40f181e2 0x1f8c415827706da 0x13f4650878d0e96)))) (q (q (q (w 0xae440689d31472 0x274c27e8cb3058a 0xa461a18b4a84ef 0x1ffa150c4770641) (w 0x24c11342e98686 0x89e28b801a8127 0x3b02141c08f0505 0x8212ec25d0632)) (q (w 0x44c07041118222 0x229a070c5690912 0xd0c1a08993052e 0xc460428d548603) (w 0x32a18bc07d11a1 0x32e0f38b5b03c6 0x2d6c06584650035 0x181c38641e385b6))) (q (q (w 0xb439441e78c16 0x37640438757094a 0x2ec1718005009a 0x15d41408d34805b) (w 0x2fec38840bb8a92 0x6e617281b88503 0xdf20bfc54902fd 0x11440d8402f805e)) (q (w 0x152440f809f15a2 0xb9653b80868363 0x80218cc04906e6 0x1c445688873052a) (w 0x78a100c5490c92 0x2244469807f16d6 0x78e0e781e103b2 0xba0d8cbfb0361))))))) (q (q (q (q (q (q (w 0x2afc57882ff0c22 0x33cc0658890805f 0x99c0178b0a85ff 0x13ec2798d351536) (w 0xaec17f402f8372 0x6e65b58cef056e 0x17fa15dc3191621 0x99c54d88290362)) (q (w 0x25744d684fb09e6 0xcdc19f82e30cb6 0xdda0d8c4b50576 0x152c3dc88d30372) (w 0x17fc6a2809f139e 0x6c410087b1104e 0x26b427d84f305c6 0x6c60f1865b12ba))) (q (q (w 0x99c54d8ae702fd 0xcdc19f84fb09e6 0x1efc2b9819482ff 0xaf4321837715a2) (w 0xcd4381861502fe 0x25744d684f10576 0x26d42b884b50e46 0xfd412c417f8362)) (q (w 0x234c06c858f16d6 0x7840ec8cf31122 0x69400981b102fe 0x5fe14c883881b3) (w 0x36606c829712e5 0x4c6668d1702c5 0x3660d280d882c7 0x36ec642804119c5)))) (q (q (q (w 0x22cc58088d31caa 0x8ba020c0130912 0x820cac9a50bca 0x6c624481010336) (w 0x13fc3ae804112e5 0x69406c84f11166 0x3661a184008083 0x329c08681e50d5d)) (q (w 0x13c458e88d31bd6 0x13f44b985031166 0x3e2020c0411372 0x69402041b98566) (w 0x234c65382de8083 0xfc6f5899b0092 0x78e1a189731166 0x22aa049c41f0125))) (q (q (w 0x4344544201821a 0x9662b28cc4845f 0x2c7412c810d1129 0x23b410085e9045e) (w 0x4c01d88f1086a 0x80473b80f88403 0x13c427e850303c6 0x27743b741e38082)) (q (w 0x39c100c11d05c6 0xfc5528cc11336 0x26e402084f10a76 0x269465889a503c6) (w 0x8bc01f8608845f 0xabc0e9422f8082 0x26d463a8cb91862 0x269427f88b30ae2))))) (q (q (q (q (w 0x78c4dc822f12e6 0x74e00984f10082 0x3d5a117cfb30081 0x1c92049c3970126) (w 0xa5c459834103be 0x36ec0d889a51372 0x1d744b98489095a 0x78c4dc804109e2)) (q (w 0xa6629d85a084cf 0x8408e81551a49 0x1d64360819b099a 0x152c19a86910772) (w 0x820aac1d90092 0x79409984ef0236 0x39c3ac815511a6 0x22cc0f189b909e2))) (q (q (w 0x293a0aac26709fe 0xe7c05642018402 0x293c100821f1336 0x1242a583350d22) (w 0x293c32a8cec815b 0x234c5b5813319de 0x74c0aa8759015a 0x78c4dc804109e2)) (q (w 0x269413384ff1166 0x7c459040ad8026 0x74e11780ac82ab 0x2fec63e8b8310e5) (w 0x2574024833f066e 0x18ac04986088403 0x2dac1fa8cef0036 0x104278820111a6)))) (q (q (q (w 0x13ec27981e31372 0x2b413384ff1166 0x1d5412b409383a6 0x113a056c03b1346) (w 0x1bc4592833f066e 0xa6407b41d38092 0x4cc28383291116 0x39c0e988cb03ca)) (q (w 0x268c163894d133e 0x22ac27d84f309e2 0x3e4a07bc03b09fe 0x2c9419f83371d06) (w 0x268c4a6899f0092 0x29c4503802e83a7 0xddc3dc89cf13da 0x5ac2be402f858e))) (q (q (w 0xbc0f0888b0a0e 0x232c5b583f50036 0x13ec45580f703a6 0x2b407c84f309fe) (w 0x10427889a3058e 0x25340f189a7133e 0x289c00980930076 0x24c01d81e3134e)) (q (w 0x1cbc177801a805f 0x25c2056c01316d6 0x1d540e540f78bda 0x10407b84f10bda) (w 0xafc4a5416b805e 0x2ec65a871117f6 0x273c3d587b910e6 0x26a405dc23316e2)))))) (q (q (q (q (q (w 0x1427d84f30bda 0x806151824483a7 0xbc02081d302d5 0x1042f4802e82d7) (w 0x8be01f899c83a7 0x24c0b58a2712ea 0x317a0e9c1d303c6 0x13cc05d420f841e)) (q (w 0x289c4d8800509f6 0x24c017816b03a6 0x2622017c04103c6 0x38cc4b34041801a) (w 0x24e354871518be 0xec02080bd01ed 0xbc2788093034a 0x2ee38d84b88127))) (q (q (w 0x140438d82d504be 0x5ae05e896701ef 0x6e20e9c3430929 0x24c31d816b017a) (w 0x3322049c02f09e2 0x102c10d40bd944e 0xec2f6804082d7 0xbc51381a5131e)) (q (w 0x155a0dcc6bf0b4e 0x25144c58b710f4a 0x262425a81a90466 0x97413f41e38076) (w 0x26fc19686cf0aaa 0x274c3dc8873051e 0x273c3d585e9157e 0x8cc1a58b710f46)))) (q (q (q (w 0x25141a181e3118e 0x13dc0d2803b1312 0xbc0dc863b0a0a 0x34ac4ca41e38126) (w 0x29b45bc81b684bf 0x6de00981f30abe 0x3aba133c2e31c4d 0x17a412e427f858e)) (q (w 0x155415f88671536 0x99c3098e8f0ffe 0xd0c13f89a911a2 0x12643ef425d8d9e) (w 0xd2c3ff8abb0462 0x268c2f982c705c6 0xec36781b704ba 0x1428284f70686))) (q (q (w 0x18ec04984f101ee 0x6940f1802f0372 0x1964169801e8127 0x1a2406e86dd04e6) (w 0x18ac23680331aca 0x1aa401d85010036 0x7e00986190e2e 0x284c4c78a27041d)) (q (w 0x261c12c88c703a2 0x229c01d89890bd2 0x10d40d2853b0602 0x376009896711e2) (w 0x25c407bc5ed01f1 0xbc207cc01f00a6 0x6de2ca859f0a76 0x1c6c05d801b08da))))) (q (q (q (q (w 0xe9c0e541b98a02 0x23c421a855d0ab2 0x6e42f6801312e2 0xe9c4ca41e38d9e) (w 0x10d42f9855d0ab2 0x78c4b589a311e2 0x18ec42d86cf0372 0x4c06e803b01f2)) (q (w 0x2f431d40dd834a 0x14240d2803b1312 0x1b3c0db40bd914e 0x6c31d885b08da) (w 0x140438d80bb003e 0xdaa00fc0bd09e2 0x2f408a863b0a12 0xb1c72840bb803e))) (q (q (w 0x2ec4d188ab07ba 0x3740d2803b003e 0x7e01784f10126 0x175a049c05312e5) (w 0x27b453040bb88e6 0x328c34a8286817b 0x165c0b880dd891e 0x7cc07cc55f0266)) (q (w 0x6e62728890836f 0x136c2cc846d0085 0x98c35a41e38e32 0x14406481470166) (w 0x74a059c08f16b6 0x2cc15b82d90516 0x1b3c0dc89b9011e 0x14ec2ae804308da)))) (q (q (q (w 0x26e41a181b711a6 0x29a059c1f303c6 0x33ac3dc89cf1d5a 0x2cc2cb84791122) (w 0x26e432d81b711a6 0xa0a059c1f303c6 0x10c36781b900fe 0xd0c46981f30a76)) (q (w 0x12c2aa83f08193 0x2c145558b9719b2 0x1b3c0ea82e31622 0x3242cb84791122) (w 0x78c4dc83430166 0x7cc4ae805312e6 0xbc4c881b711a6 0x552059c01f09e2))) (q (q (w 0x87c29d849501ce 0x13c402181b71692 0x26d4163802f1322 0x142064c01f0166) (w 0x3a14132826b05ba 0x68c0d380d714ce 0x6dc0f980c9066a 0x156479380b309e2)) (q (w 0xbc4c88043011e 0x16c4e64051803e 0x14403f80c5054e 0x15740f98f27011e) (w 0x13c40db80430ab2 0x14600f802f1322 0x1c3c36a89bf0435 0x2b443dc864113da)))))))) (q (q (q (q (q (q (q (w 0x22440ea82cb06ee 0x14ec02183ff00a2 0x234c0ba895d135a 0x13c40178991036e) (w 0x14600f80b3136a 0x199c26a855502d5 0x269202dc63f156e 0x279408e805b1a26)) (q (w 0x1efc4e789ed1076 0x75416583770f72 0x1c743718a931122 0x234c0ba895d135a) (w 0x166405989b5036e 0x13c40288597089a 0x7c017899103e6 0x62c068801a80a3))) (q (q (w 0x24a02dc7190662 0xbda047c9b90a12 0x25cc47282550362 0x78c2c4855d0e32) (w 0x24e02d80430c56 0x18ac33f82b70141 0x2ce08e81668143 0xcc34480a10125)) (q (w 0x1c6402181cf0b12 0xce459805b03c6 0x234c0e8853b0305 0x23944b9405b8abe) (w 0x165a049c0e701e6 0x2c540e781db0dfe 0x22cc278809300b6 0xbc00f899100a2)))) (q (q (q (w 0x264402888b3011e 0x5c200fc02f003e 0x26d2017c59f181a 0x13a443c4051832a) (w 0x36da047ca190996 0x146400d4093960e 0x309400d40a18a56 0x133c06e8878818b)) (q (w 0x133c651801a8193 0x1e603c82c281a3 0xd4206bc01304e5 0x4c2ee40dd8026) (w 0x59e00983f2828f 0x2b720b5c0131999 0x4c3a741838026 0x68e00985d0832b))) (q (q (w 0x8aa0d8c01317c9 0x4c32a41b78026 0x74e009858e8373 0x71206dc01301b5) (w 0x4c52d41c58026 0x4e00982d0841f 0x62c45b816b0629 0xee4220421b8e32)) (q (w 0xd0c36780928457 0x138c38240939372 0x2edc46942318db6 0x31d212ac53b0a96) (w 0xaec4b9425986b6 0xd040ef84b500a2 0x2eda028c8b31322 0x2af458088d3190a))))) (q (q (q (q (w 0x25ca12ec3b9010a 0x1eec01f8abf0726 0x77c1068c6b1336 0x2644028825d0682) (w 0x2242028c9b51166 0x76c02d8f1b15ae 0x2cc58889b9099e 0x25cc07989b5047a)) (q (w 0x22cc028834100a6 0x29b44dd88d280b7 0x1eec02d89a50772 0x14c4b98393157e) (w 0x14645980510682 0xb8c07480ef0eb5 0x8dc4e78b1b00b7 0x2c046f88b050f72))) (q (q (w 0xb8c1a0895d096a 0x1c82077c8b303be 0x8dc3d5873f00b6 0x2ca459781d110ce) (w 0x16e17183410a16 0x2692019cf1b0065 0x33b2077c99101de 0x30945278cef0372)) (q (w 0x6e63ac86c10266 0x234c4c88b011165 0x3be02880ef0372 0x2cc267803300a1) (w 0x3bc02989731166 0xcc02d89b88067 0x26b44ae801f096a 0x257a019c9a51166)))) (q (q (q (w 0xcc3ac88490812 0xce02880ef08e6 0x3f410781d70df9 0x52c08d8cdf10f2) (w 0x79409983f516d6 0x14410c88d280a3 0x8f44dc829712e6 0x1c8c2f68033010a)) (q (w 0x1464d289b51322 0x3f41078abd19c5 0x79409986af0236 0x18947e140b38066) (w 0x346467786b101df 0x3f4084820f05ae 0xb5a0ebc297010a 0x1caa106c45d0766))) (q (q (w 0x341210cc123023e 0x27742bd87b908aa 0x9762a581d91926 0x3be4cd8cdb01dd) (w 0x1e744f68ad3153d 0x3bc6d083910f2e 0x97409182190032 0xb8c4d6895d09a6)) (q (w 0xcdc19f83350a96 0x97658e89b90092 0x19e434586950ca5 0x57c24880130996) (w 0x38941cc89d712be 0x21e42b583db0c56 0x554448825d19de 0x75c14b8973003e)))))) (q (q (q (q (q (w 0x83466f8049066a 0x2cc4698b1d1372 0x4e4c880850066 0x224422a879b1a09) (w 0x1e9c2bd87b910e6 0x87c64989dd04c2 0x1e2466f8013023a 0xcd419f83371372)) (q (w 0x152c0248b1d013e 0x5d44d6895d003e 0x2cc46981d905c6 0x8344c880850066) (w 0x1e6c6a882808027 0x1ee43e089ed148a 0x27e2a581d919d6 0x269402882490025))) (q (q (w 0x3c8c0f180928027 0x52c0738e850b22 0x14601981f3003e 0x142049c52703c5) (w 0x224403f81bd043e 0x26e400f8de903aa 0x14601981f30126 0x4cc2af801d0191)) (q (w 0x2af411d401d83e6 0x1abc07e8e85041e 0x4c0f980850236 0x75464640938066) (w 0x10c3dc8ad71122 0x87c1878b49139e 0x1c742938093023a 0x234c17181f30dc2)))) (q (q (q (w 0x26d40198013003a 0x4c00e88d300a2 0x3252009c2490066 0x3c7468c401d8a96) (w 0x49414b8123023e 0x1240ec89b9003a 0x257400f8255163a 0xf642268033135a)) (q (w 0x5c2028c0130772 0x234c02889911ce2 0x21410983d90166 0x1464da80130772) (w 0x1444da82590025 0x1eac511886a80a3 0x274411688731bce 0x24e1dc86c11712))) (q (q (w 0xfac335845d1a4d 0x7422684088167 0x2cc435811d043e 0x24c4dc829703b2) (w 0x1b04019801f05c6 0x1440dc88d30772 0x257a00ec9910026 0x74738884900aa)) (q (w 0x4c3ac83b900a2 0x7604d81668027 0xce1a182e91825 0x3445583dd1ca1) (w 0x14c4b58033134e 0x1332006c2c70076 0x138c0b1405183a6 0x22468787a7033a))))) (q (q (q (q (w 0x4bc09a813d0042 0x24e35f81f100a2 0x58c1cb8d0f0639 0x20404986a3091e) (w 0x2aec17283708127 0x240b540c98092 0x2a6c29d83ff0992 0x1e6c503857b023a)) (q (w 0x27b45228a7113ca 0x115c3dc87c1139e 0x24c44581e11b56 0xcfc19b83411156) (w 0x344c480c9066a 0x267c4d1896b058e 0x694002803b096a 0x2342004c6bf007e))) (q (q (w 0xcd40b1804916f2 0x223c04080930e5e 0xc344e787b91b56 0xb8c11988b1131e) (w 0x25c44db8dff022a 0x24019803f0bda 0x2600f8013034a 0x360d2803b04bd)) (q (w 0x4c00481a50bda 0x4c0d2800d0396 0x29c4d340098012 0x232c58088aa801b) (w 0x74c1cf82508127 0x20423b89cd07b6 0x37cc4ce8893116a 0x273c3dc85e91b56)))) (q (q (q (w 0xcc4d3823316e2 0x29e0d28a270076 0x29c51380330c75 0x7c0098009034a) (w 0x16642068e748013 0x1a3425940138b3e 0x18c43198096803f 0x3261718138814f)) (q (w 0x4341e5801f127d 0x266c06488b30a5a 0x25744da8723007e 0x32742a28571135a) (w 0x260c0c389b90eba 0x2a6438840c98012 0x12c36b89ed0e62 0x1ee410b821501d2))) (q (q (w 0x2c543b1831f19b2 0x77c1a08df302fa 0xedc471404b85c6 0x2692074c31100c2) (w 0xf2c03085e90806 0x1a643518cef01d2 0x6342d1848512be 0x12c459810d1c32)) (q (w 0x1d74064803f1336 0x25744dc8187193a 0x244c18545135a 0xbe4094802a8193) (w 0x1b439f8a2b0e42 0xd0c5b48d7b10e6 0x260c2a282e30192 0x404088406d8012))))))) (q (q (q (q (q (q (w 0x652074c0a30193 0x2ac09541018a5a 0x3d41a189d31762 0x21e2055c4fd0a1a) (w 0x7b421387a10412 0x2244051805e8223 0x32455d82b70596 0x147c0d88ea301ce)) (q (w 0x125c088871d0eba 0x234c0f68341136a 0x244c188b30186 0x61a02fc06d1322) (w 0x21402f89730cc6 0x17e45980091306 0x1eac3fd88731cbd 0x3c7c46989e70f52))) (q (q (w 0x25cc0b98a9d023a 0x2403689911306 0x1e608480788147 0x42635780e702f1) (w 0x7cc4da80791e3e 0x61c014806d1322 0x260c02f80850146 0x7cc08440798012)) (q (w 0xc3a084c06d1322 0x42408e8c991632 0x26d417180791336 0x21405181870686) (w 0x1e6004898300be 0x1e4084c90f11a5 0x17c04280a3030e 0xbca02fc0091306)))) (q (q (q (w 0xb6c03f8df501d2 0x35742cb407983da 0x37d403c81c10152 0x224423c82db00fe) (w 0x1644dc850b03b6 0x264402f89ad03da 0x30c469407980da 0x28e004898300f2)) (q (w 0x39d45718f770b2d 0x14840f98077007a 0x164a01ec10d0ff2 0x2a7403782ab091a) (w 0x1b44c8803d1e3e 0x26e4084803d821a 0x28c45981f30782 0x1b44c880091306))) (q (q (w 0xf4459407780be 0x42a01ec05f00f2 0x394c1e740798a12 0xedc3cb8f2313da) (w 0x26440738e850e42 0x19e2051c8b300da 0xadc31e89d30da6 0xc3c736824d0f46)) (q (w 0x1e405186af023a 0xd0c367803d12e6 0x7b40a487191372 0xe3416b82e30352) (w 0x17c042847307b6 0x61a01ec06d1322 0x21cc03b897317fe 0xf446989e70f56))))) (q (q (q (q (w 0x327201ec0091306 0x2b3c530405f8a3e 0x92401e406d86e2 0x13c4407874c807b) (w 0x64203bc4730b2e 0x9f2051c03d0012 0x1aa451486950d32 0xfc025899481d3)) (q (w 0x14004899f0332 0x37ca084c03d0076 0x42e084863f1422 0x269c088c5ed0349) (w 0xf42a2803b0216 0xec08489a68217 0x42c0514109807a 0x39c66a89988217))) (q (q (w 0x2a9c58a804b0416 0x42c4d489710682 0x28c00281870a8a 0x2652025c1df007a) (w 0x14f4025410b807e 0xad2025c1df0146 0x22940c388a3007e 0xf401d88ab0012)) (q (w 0xec11e88aa8147 0x28e458803d0146 0x12e00481bb0096 0xcc0bc81810a15) (w 0x3a628f80e8823f 0x3a2091c1a50079 0x17b40cc41258e2e 0xec0048123024a)))) (q (q (q (w 0xf402585710c76 0x4940748970824b 0x18ec0c880290e2e 0x12c01e85710012) (w 0x17cc11e810a81d3 0x3f3c01e803b0217 0x12c01e803b0592 0x47a025c12301d2)) (q (w 0xf401d823d133e 0x268c6ff8970823f 0xf401d804b023e 0x12e051812301d2) (w 0xec70c809104ad 0xf402585ed0a5a 0xec670404b8246 0x12e091804b007a))) (q (q (w 0x664048c5ed0245 0x61c01d804b12ea 0x12e004803d0322 0x28e0d2803f0395) (w 0xec02589a312e2 0x2401e8191030e 0xec091810b0097 0x28c4d140e9807a)) (q (w 0x28e01e803b01d2 0xf401d811112d5 0x3c44ca40e98146 0xec0d282c70be6) (w 0x240dd80e90122 0xc32048c04b007a 0xb8c11980ab0f46 0x268c4c789710246)))))) (q (q (q (q (q (w 0x12c01e803b0122 0x8f44b540918146 0x4a423340ab8076 0x141407680f500da) (w 0x267c01981791cda 0x17b416383430076 0x24091813b0156 0x1b6051804b007a)) (q (w 0x2d7c61d853b15ad 0xcc119861309e2 0xec4d186cf05c6 0x28c4b881a512b2) (w 0x24401e804b00da 0x1b607587a28097 0x24601f8105130d 0xb8c17d873d16c9))) (q (q (w 0x1c542968ac08147 0x4344d383351572 0x232c0498b1d0092 0x126025803d0076) (w 0x24e00485450275 0x42402481a31155 0x12601e803b134e 0x306c54a852d1151)) (q (w 0x1ee46f980a3066a 0x1e8c4e786cd157e 0xc341d78b5f0242 0xb8c32d8e471456) (w 0x48c11980090276 0x17a4025803d0e2a 0x28e09180930092 0x12405185e9045d)))) (q (q (q (w 0x32024c1230126 0x196c01e800d8076 0x1b8c73b80938096 0x2f62024c1230092) (w 0x1c4450288830c7a 0x1ee443985e91b56 0xc3474089cf0f56 0x12c32d85451cee)) (q (w 0x8cc17180090276 0x12401e803b12d6 0x1c6c59e40498246 0x11c51b89e68147) (w 0xf401d89951196 0x2442f480090276 0x38440058699066a 0x28c02c83c1028a))) (q (q (w 0x6ec025871b0c76 0x2e091803d0012 0x1b3c186869900d9 0xf4356804b0122) (w 0x24c119834305c6 0x24c2f481230dc6 0x124091800b0dc6 0x13c46e68b5e8017)) (q (w 0xce17180330d9e 0x6d4119863b08e6 0x1c6c005896b034a 0xf401d80490376) (w 0x27ba005c0090096 0x61c1a1804f09fa 0x11e004813b0016 0x2c014865b0019))))) (q (q (q (q (w 0xf40d280090276 0x8cc019400d8096 0x2c0c3800d08e6 0x69438d80090276) (w 0x26025803d008e 0x269a005c04d1d91 0x50c452400d8b72 0x156400d4029916a)) (q (w 0xcfc13a83708067 0x11e2948226807b 0x1064d380411155 0x33b2005c00b16e1) (w 0x5a024ce7102e2 0x14c4b840178e32 0x8b429d888c8097 0x215c3d58b710fba))) (q (q (w 0x1b61dc884b13da 0x259a01ac03512f9 0x8240ad4091812a 0xa1c00d409382ba) (w 0xf0c300801f00c2 0x1c74049401f8a42 0x24e24180d280c3 0x2200fc1e9003d)) (q (w 0x1574019409587be 0xce03f81f5069e 0x159404d81370041 0x145c023839d02d6) (w 0x1acc2448aa5095e 0x1b603686c480ff 0x3ec62a839d0041 0x12441e6406f80de)))) (q (q (q (w 0x26e36083c5050a 0x28e00282a50011 0x2612055c0050549 0x7fa069c1bb031e) (w 0x123c42b8a4f0f56 0x80c55e83550d8a 0x21405180d30772 0x15468c40e98012)) (q (w 0x263c1dc8e7100a6 0x15604280e91302 0x3cc1a082b71575 0x28c3af80410436) (w 0x25ec4d1805312d6 0x15600480551312 0x84c4c082a501a5 0x331a074c0050012))) (q (q (w 0x8b40fe85db0c7a 0x3a6074805481d7 0x86a076c0451491 0x1e455d89a7056e) (w 0x3b445583dd0682 0xe3406885590d2a 0x3ec1ec812f0036 0x38c106834f12d6)) (q (w 0xfc042847302da 0x3a44c4897b1346 0x214024405580aa 0x17c432d8fa512f2) (w 0x331c00540498012 0x273c4f682bd0cc2 0xd043cb88771576 0x3aa03cc39301e6))))))))) (q (q (q (q (q (q (q (q (w 0x1eec5b8804d05fa 0x1e5c55f89cf13da 0x37c0fb40e98cb6 0x6c1de86db0042) (w 0x116c1ec40eb90ea 0x1bdc1f340f1876a 0x1cc24380a70792 0x82c0d0819f1f6a)) (q (w 0x1ac41718b651c9e 0x3aa039c52703e6 0x37c03983350072 0x169432d80e910ea) (w 0x7cc358803f12fa 0x15c00d86db0a4e 0xd3463d80628073 0x1abc07e8021077a))) (q (q (w 0x2794116811d0236 0x21400486c316e2 0x11d45cd80c680c7 0xadc0bb84870062) (w 0x2d941b8831b0416 0x64c02b86b1010a 0x1ce01f86bd0b4a 0x29e07e81610341)) (q (w 0x398459b85bb0061 0x82063c23f069a 0x3f0c05380c70496 0x2afc3dc8073066a) (w 0xa1c03187a3139e 0x6c36d80390d32 0x22940f9852701e2 0x2614358805700f2)))) (q (q (q (w 0xfc04289650146 0x12432d897d0376 0x154024821300aa 0x1e405180408073) (w 0x265401f896b133e 0xe400480550be2 0x219c04682388073 0x232446685af1a92)) (q (w 0x1aba020c343000a 0x24361806f025a 0x21cc4e3404983da 0x27944ef84bf0f56) (w 0xeac0248b671822 0x2144248a730192 0x28c0048143096a 0x182024c039009e))) (q (q (w 0x1560f680090d86 0x1244db890f11a2 0x2401c804f0286 0x28c01b81c88093) (w 0x1260248039096a 0x1541c0804116c9 0x13c367890f0686 0x255c00480390286)) (q (w 0xe400481430cb6 0x12432d895b0092 0x2401c804f0002 0x30c4614041807e) (w 0x12d40f981ed0886 0x1aba024c0090002 0x72202ac72101ce 0x1436280370706))))) (q (q (q (q (w 0xe425a80090082 0x7b40988054806f 0x1b0c48788cb0702 0x161c25a8009001a) (w 0x12d400480370a66 0xde0428039009e 0xac17d4041835e 0x434080402b85f2)) (q (w 0xa60048029110a 0x2e9a02ac4891569 0x14ec02a89850052 0xa741bb871103c2) (w 0xcdc0058293052a 0xc3402681e70056 0x1cfc4f68df3007a 0x212c08e87c30f56))) (q (q (w 0xdc3628daf10ae 0x2417184970b92 0x242e48005054a 0x242e480371132) (w 0xd0458087948053 0x15e171800503be 0x2c15b829d04d9 0xb410582710062)) (q (w 0x8b44b287c9010e 0x10401e830d0582 0x27b404280a3006a 0x1f0c3d5873f1472) (w 0x1b1442b884d1096 0xb8c01485c9006e 0x2e004806d0012 0xa609983f50189)))) (q (q (q (w 0x4c42cb84a70d5d 0xc44239853103da 0x1bcc2f3858701f6 0x214361890f0d02) (w 0xfc04a81bb006e 0x2c05a80090016 0x153a016c0090286 0xb44bd8009007e)) (q (w 0x1734386402d8016 0x1e5c4e789ed061a 0x27d435780e70e42 0x25c407d8969073e) (w 0x243c024823d0bce 0xdc0dd800105c6 0xb436186cf012a 0x22018c009010a))) (q (q (w 0x2bec16b40358762 0x25c438c847301f6 0xd42fc80490bd6 0xc40e4800d030e) (w 0x21401680090016 0x28f40d589e48063 0x1eac4f6829b0aae 0x141427b86450f86)) (q (w 0x213c6ce88571096 0xb8c00286c5032e 0x242db86cf1d1e 0xd8459740358686) (w 0xd0c17186cf0522 0x25ec4be8034806f 0xc401689650016 0x34c63e80028083)))))) (q (q (q (q (q (w 0x8d410e85e70b9a 0x214c3d589ed16e2 0x259436288571096 0x1040e4897b12fa) (w 0x2c016803105c6 0x3f4107402d8012 0x11cc357811b05ae 0x1b0c45a89b703e6)) (q (w 0x25c2018c02d0012 0x1064b388a30f96 0x2d401f818d1151 0xb400580090912) (w 0x1b1450481e68093 0x186004800500fa 0x2dac1fa834f15a9 0x25d4451896912e2))) (q (q (w 0x79c00140639186 0x214c3d589ed046a 0x18c36288571096 0x179c2f580850092) (w 0x15c03082e30012 0x2af2001c02d096a 0x1abc76280fd041e 0x2dac04283f50236)) (q (w 0x232c455813303ca 0x15c0308003134e 0xb425a800b0d86 0x1045b140038012) (w 0xc409780e28083 0x2c4c9875f06de 0x12d400480390bd6 0xcd40e34031805a)))) (q (q (q (w 0x3f0c01e89e5009a 0xd543e187ab0e7e 0x1ac4312834f10ae 0x10a4453898f0d8a) (w 0x179c171800b000a 0x12d400480390bd6 0x1aba026c085005a 0x24361811b06ba)) (q (w 0x1cc400c809280c3 0xcdc76e809d0f12 0x2b6c0ea8373035a 0xf46e3888f029a) (w 0x1db43dc801500ea 0x441cf8221157e 0x1e8c3d489cf0046 0x4bc09e89e50042))) (q (q (w 0x1a040b68061023a 0x7cc3e58dd71352 0xb400580050a4e 0x460d482e30012) (w 0xd3c0c5816b05ad 0x22c4454871908e6 0x104018804d0022 0x17ac2f380850092)) (q (w 0xb425a80090072 0x46004893d0006 0x231c1a78b6b06a9 0x5621488a7131e) (w 0x149c3e580f911a1 0x29b406d80ba8033 0x5400c88951162 0x17ac00580850062))))) (q (q (q (q (w 0xb425a80090072 0x77427a4015935e 0x31a415b8247019a 0x7b400d8abb02ca) (w 0x83407d80f30266 0x1094071816d08e6 0x1d7c1b78b6311aa 0x17ac2f3800b1326)) (q (w 0xb425a80090072 0x66042834102ea 0x2443628aa30725 0x5a018c0090016) (w 0x230c02582e703da 0x7ba00bc053096a 0x234444784cf0172 0xadc4f2821b023a))) (q (q (w 0x2c4455d89cf03b6 0x5c1c980f30f2e 0xe42f580190062 0xd04004802d096a) (w 0xe0018011002a 0x9345308a410055 0xb8c1a182370b9a 0x16dc2e980570156)) (q (w 0xc004802d096a 0x2444c580348023 0x12d401c80090016 0xcc4414015805a) (w 0x364451896903aa 0x5e01680530096 0x14406884251a59 0x130426181d5098a)))) (q (q (q (w 0x11cc16b86290b2e 0xd0c004802d0016 0x1c74017401983e6 0xb436181f30032) (w 0xd200cc6e30012 0xdc2788019115a 0x5400b8613056e 0x17ac2f38005010a)) (q (w 0xb425a80090072 0x1ee42e680bc802f 0xd0c00b88fb0d76 0x5e01684b50072) (w 0x29b41fa80450175 0x230c451804b191e 0x6602984b505ce 0x1bcc2ac834f0035))) (q (q (w 0x2423980bb079e 0xb46eb80850016 0x21a460688b08017 0x2c38e88d10da2) (w 0x184c15b803709e2 0x1436189af0032 0x2401c85eb0dc6 0x54042802d096a)) (q (w 0x2ec278805a8017 0x230c025896d03da 0x54029800b1662 0xe42f586cf000a) (w 0x5c004802d096a 0x82001c0030022 0x7ea005c07b0eb2 0x922005c00b0456))))))) (q (q (q (q (q (q (w 0xe00180090d86 0x111421e8cb90751 0x104c0c1886b113e 0xee4360800f026a) (w 0x2e424800a8013 0x82007ce5500fd 0x156c225401180d6 0xefc5168020802b)) (q (w 0x2f7200bc6c10336 0xce440988390f86 0x195c2bc8421068a 0x77c2788047171a) (w 0xc1a989028033 0xb6001827a8057 0x54a017c1891345 0x2e2446940318006))) (q (q (w 0x17f400e80a08067 0x760018489059e 0xc2d889410105 0x33c0e18b80806b) (w 0x2401040378006 0x9a43ac86a10052 0xc2d885a50d82 0x36ac0aa888a8013)) (q (w 0xc1c58185ef1156 0x13f45ae8037044a 0x108c08c82770006 0xd943e18a3913a6) (w 0x16a43628857109a 0x15c4004865b007e 0xb840148032806f 0x16c47ab830b0d36)))) (q (q (q (w 0x13bc01040338006 0x27c46985fd03ca 0x89410f81551122 0xcd419d83470066) (w 0xfc4b984fd0466 0xc4cb88b3078e 0x224428388d28067 0xcc5eb81e103b2)) (q (w 0x265c27e88b3078e 0x2401b89a512e6 0xc2b88005007e 0xce001802d004a) (w 0x2a5c18383050069 0x232c44581330a0e 0x79c03e8dab0bde 0x213451c88570f86))) (q (q (w 0xc362884b13da 0x24312803f0232 0x83a01ac0050ae2 0x87c04784cd0cd2) (w 0x25fc34b86a3073e 0xde0018e2b1eae 0x19412a834f02d5 0x1dfc186825315d6)) (q (w 0x1ee43de89cf13da 0x5544488dab058a 0x87c10585a901de 0xe60018037044a) (w 0x5ac24882310cdd 0x11dc1a783d9041e 0xc31285b10102 0x1a42a58a82807b))))) (q (q (q (q (w 0x94c1758aeb00ce 0x273c4f6877f061a 0xb143dc87bd0baa 0x77c01e88911b56) (w 0xc0c10f80391166 0xdc1058225060e 0x15c400489a50466 0x1401980350006)) (q (w 0x22c6ce4033805a 0x15c4012871f09fa 0x7346f340358006 0x17bc0d9800d0a76) (w 0x30405480891606 0x1cbc7e18cd30196 0x51c31286e30b62 0x7ac0408477179a))) (q (q (w 0x354a006c003118a 0x88c11282b707fe 0x2efc0418a6f19f2 0x1b7c02e84ff03be) (w 0xd43128147001a 0x21540408477179a 0x7ac42689d31472 0x215c3e18dab110a)) (q (w 0x25f403e88c50d8a 0xfc4b28571005a 0xc01980051306 0x36743cd802e801b) (w 0x212c4f685ef082e 0x1b1442689d31942 0x141ad811909fa 0xbe0018025007e)))) (q (q (q (w 0x2b453781df1155 0x222c4d18133058e 0x1f46d585ef1196 0x1b1412088570f86) (w 0xb4002802f06b6 0x3401680b7001a 0x26d41ad8c4c805f 0x340178983005a)) (q (w 0x17bc44c8708801b 0xfc25a83df0392 0x542017c00d005a 0x612019c18709fa) (w 0xd600186b90d4a 0xbc019c03312e5 0x1f82006c00d007e 0x36006802f8006))) (q (q (w 0xde001803f1665 0x64201cc03f01ed 0x17bc13d403d830e 0x193c57440418006) (w 0x9438c802b01ae 0x29a022c003040a 0x379c1b8844b066a 0x1260f9822d049e)) (q (w 0x318446186010029 0x21cc3e187ab0092 0x165c010853b0e1e 0x11cc424826912ca) (w 0x1b3c2d884811102 0xc01f896703e6 0xfc006897112d6 0x9c2c1867c802b)))))) (q (q (q (q (q (w 0x379c12182ad0546 0x19342308849076a 0x149428a801b004f 0x25ac0068967002a) (w 0x180200ac03f12e2 0x197c634801b0a6e 0x5ec46189f503da 0x9a44b2866d0042)) (q (w 0x314424088811092 0x11437180151146 0x25cc020896b005a 0x16c44b88967006e) (w 0x56001800d007e 0x45a01bc003096d 0xc07f40458006 0x13600182ec8097))) (q (q (w 0x16c2028c0030ad1 0xc11240538006 0x16e00185c480af 0x2aca02ec0031521) (w 0xc06e40618006 0x19600185ca80c7 0x17f2033c0030655 0xc30640698006)) (q (w 0x1b6001861a80d7 0x19ba037c0030cd1 0xc33940738006 0x1e6001867680eb) (w 0xd6203dc0031ccd 0xc012407f8006 0x20e001810e804b 0xe3a042c003020d)))) (q (q (q (w 0xc10240878006 0x22e001837e8113 0x44a046c003078d 0xc0e2408f8006) (w 0x24e00181028123 0x38204ac00304dd 0x17bc4c840038006 0x12c03f80d6813b)) (q (w 0x38c01582a9009a 0xae38c8bb915d2 0x61c0698a27013a 0xb4012800d002a) (w 0x17bc08a89b480ff 0xb403f898f1302 0x540c38025001a 0x276017809c80ff))) (q (q (w 0x165a04fc02d001a 0x3d44469889118ba 0x12c0f9806902aa 0x2242051c12f099e) (w 0x2f5c16281cf1642 0x22cc28483490b02 0x12c09785ef0146 0x28e017847301c6)) (q (w 0x2340a5825b0021 0x2a1c05780628023 0x25c73a801b006e 0x56407286a31892) (w 0x197c010804d18d2 0x7cc046803517ea 0x2204098802f00a6 0x2954033865e806b))))) (q (q (q (q (w 0x2ca416288631122 0xc9428483490b02 0xbc4698131006a 0x2eec23f803f1102) (w 0x28c2f7813b0466 0x5403f802d013e 0x18e01789b4806f 0xde01b802d0bde)) (q (w 0x26244c780090375 0x92004c037001a 0x940c380bf0056 0x14ec5178cea8057) (w 0x55446585971116 0x12c0f980691ea2 0x222a033c12f099e 0x2f5c16281cf1642))) (q (q (w 0x22ac62c85090b02 0x38c025812f00ce 0x1b3c371848108e6 0x6dc02b81688097) (w 0x287c099855f184a 0x12c01640678d82 0x5401b80090056 0x47429d89dc8097)) (q (w 0x12403985970f72 0x124c28a816103e6 0x379c2c0801b0886 0x20c239822d049e) (w 0x12642480210002 0x47429d88430625 0x29cc078814b01da 0x18a2034c1f31092)))) (q (q (q (w 0x379c0d38b95066a 0x231422581d5004e 0x25c039815902c2 0x1a40408141051a) (w 0x1b0c36786950d32 0x2124010808308e6 0x139c2cb406983e6 0x6c7a880d70926)) (q (w 0x7cc03484030422 0x2242d286e3007e 0x134239805304d2 0x1a642488810042) (w 0xb140e78c911109 0x14242c08bd7056e 0x1a4221813f0132 0x9a444084730092))) (q (q (w 0xb401f802b00a6 0x4025897b0112 0x12601b8009002a 0x1b04010821f1269) (w 0x303433885968097 0x2d246c781690086 0x7cc033805300ae 0x10e2b38a1f1e46)) (q (w 0x134037849109d9 0x7cc04680430096 0x19c4698be91166 0x159c4d285a50d82) (w 0x1e4a021c6e300a6 0x277c44884bf0102 0x234c2a981271386 0xb423f802f006a)))))))) (q (q (q (q (q (w 0x20c43e78840806b 0x29842a8864b02fe 0xafc42e89ed137e 0xd242c08b290572) (w 0xb401a83250a12 0x4ec23f803f0b52 0xdc00a802b0086 0xae0248009005e)) (q (w 0x260201ac219037d 0xec4da80010136 0xdc004802b1346 0x2741af4009802a) (w 0xb400680090cb6 0xae2fb8008802b 0x3600680150375 0x269200ac02b0059))) (q (q (w 0x242f68015005e 0x2432d809b005a 0xf464e402b801a 0x81c4c140378392) (w 0x12fc23a80b0807b 0x270c2a9828d13be 0x3c8c0094043824e 0x7cc02188d30f42)) (q (w 0xc942d2803f00a6 0x1b8c32d871d134a 0xf423f82c70b02 0xe401f80370bda) (w 0x34015802d002a 0xdda004c02f0012 0x98c052400d83a2 0x28d40fc82450402)))) (q (q (q (w 0x212009c4ef00e2 0x5bc13283270452 0x56004807900de 0x4d419784470025) (w 0x1d422e80150042 0x145c0238003011e 0x4e2e48079005a 0x5615885ef11a5)) (q (w 0x544ca85f51349 0x10e400340158012 0x1b0432683bf0a72 0x284012871f002a) (w 0x13c401680650a5a 0x232a003c00900f2 0x1e427889a5197a 0x6445940218512))) (q (q (w 0x14ec278802d197a 0x11c1df86c10a72 0x1e04469401980f2 0xefc29c853b0032) (w 0xa2427880210d82 0x4e0098079008e 0x296400a84dd1961 0x13c40038013004a)) (q (w 0x1440478079005a 0x26a418b40078912 0x1e0028007136a 0x2312009c4030035) (w 0x1c09d897d00fa 0xefc2bb4007800a 0x229c06a80a11312 0x3284735853b0c3a))))) (q (q (q (q (w 0x1b3c4df841718c6 0x21344e9807909e2 0x261c362884b13da 0x8c00b40158012) (w 0x262c2f780351312 0x83436288570f56 0xd1419c8c870f12 0x295c45389bb001a)) (q (w 0x27b400a8025052e 0x215c42587c30f56 0x262c24480790d8a 0x26444bb898f118e) (w 0x259a003c005000e 0x1c4b68973059a 0x744554007800a 0x4cc2448075149e))) (q (q (w 0x1b3c570802d0bde 0x23c007400d804a 0x17d4016400d801a 0xee40408abc801f) (w 0x1d8200ac6c10052 0x36006802d0012 0x3214016805519e1 0x25cc4cd80030266)) (q (w 0x182001c009001a 0x4ec006c9790bea 0xe00380030012 0x1e004800f130d) (w 0xb2001c0031322 0x24001801798ea 0x2400788c88007 0x36ac00a88888033)))) (q (q (w 0x6401685f50bc2 0x79c03e88570f86 0x14362884b13da 0x2772002c0070012) (w 0x36ac43587b9023a 0xee444882550166 0x269436081b90542 0x266c24b802d0bd2)) (w 0x3c0091322 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,123703179010133),(1,136354474934356),(2,15034146937),(3,9150670551229865590869),(4,229),(5,132506655138007),(6,125358687854678),(7,991333),(8,720662262109585553),(9,9076883578784057082060),(11,16644866161),(13,14631420108),(15,1013427024818315412),(18,2064508),(19,8892371098751817343017),(22,40),(23,249),(24,7859029134062751219859),(25,1117009263874285655),(29,2040039),(32,991335),(34,14295474325),(35,139103053717710),(39,15033172055),(40,2007253),(44,1139543211977121951),(45,14765695186),(46,136349442048084),(47,9335169517714511937656),(49,16107110512),(53,16442687572),(54,14295908485),(59,40047557464875151384801493614711775249),(61,3210030721795574898692),(67,15101239501),(69,15101288661),(70,1286293),(71,1745045),(72,9335137990317224616125),(73,8117414157133750182035),(74,959370086669648020),(157,14362280022),(161,139102516093015),(167,1117009266424610903),(171,136349240860792),(195,8322211925),(216,9003002016997009776788),(223,11437458731452430729220),(228,138552828133500),(276,1026915284114505769),(289,95668719894569),(316,1711543788650840109),(326,9150598488138068394000),(335,47831507525649),(378,563003285574066193),(388,712735),(487,8302034753246812422172),(495,68727597703255),(497,1117009262599110697),(513,1108018014988288207),(524,132506252320901),(526,138554371768461),(589,1026887242205634647),(597,120960574849172),(606,1139536064413335652),(704,68725181382685),(815,87421241950353),(932,7637744768021773295752),(946,563017030140936221),(949,1153054010859290769),(981,3547447),(993,3547457),(1137,13960265863),(1257,3416445),(1265,68725785681942),(1270,3383679),(1308,3416405),(1428,208915598639164),(1514,68725651144733),(1614,1139547059529613432),(1631,1026940575633997924),(1656,1117019159478968361),(1682,13960265861),(1779,132506654990502),(1850,9150598493085333971064),(1875,21476384816),(1935,1116980128896811128),(1937,9150598491985956544632),(2014,1035953266204901417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2692193 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x2400380171369 0x260a001c0050006 0xbc0048003001a 0x2424d899a8007) (w 0x2541318228800b 0x1e47180910486 0x11c6f383b508ba 0x1a6434d84ad00da)) (q (w 0xe54009400d8012 0x16c25586a30916 0x1a9469280068027 0x379c1da840308ba) (w 0x240068013008e 0x244cd85e9134a 0x61c02e89b500d6 0xb401280030286))) (q (q (w 0x7241f184bc800f 0xb425a8187000e 0xa003c0090006 0xc4008400d87be) (w 0xc240f8811d11a6 0x17417a889113c6 0x15143b288b3092e 0xb4001800d0d9e)) (q (w 0x340194011800e 0xbc00380110006 0x142f9802c800f 0x13c01780070006) (w 0x1044cd40038006 0x2652002c009005e 0x266400180050016 0x32fa002c00912f2)))) (q (q (q (w 0x14404381b1004e 0x240f6808b011e 0x17bc4ca83091192 0x44b4802d1332) (w 0x600480050006 0x266a002c045003d 0x60048001005e 0x2c4d24007801e)) (q (w 0x4001802f0bd2 0x1c09d8063005a 0x234c14f88908017 0x17c64e80590ed6) (w 0x3625a80030e32 0x1d22007c3090015 0x1dc15b88910102 0x22cc278834917aa))) (q (q (w 0x140d88e750036 0x23c02886cf010e 0x234c00181ed0116 0xb40068025001e) (w 0x24a002c0070016 0xa340ab82c51d4e 0x106478f865f0296 0x7b40d483cf1cea)) (q (w 0x3e23988b3011a 0xf3c791802719e1 0x1b3c000870f0a76 0x53c0d4800d004a) (w 0x22cc005802d000a 0x46001800708e6 0x127c1c8807b037d 0x9e400784f1093a))))) (q (q (q (w 0x1f0c3d58a3913a6 0xc008887310da 0x1b3c4ae89ad096a 0x11fc00680250002) (w 0x1c002814f12e6 0x19e2000c00b005a 0x7b404080cd083a 0x1c3431e800908f2)) (q (w 0xb1442e889113da 0x14242c08b29056e 0x25cc0a780010692 0x943678003000a) (w 0x1c005802d001a 0x1c4da4001805e 0x3ef4000c02f0002 0x42fb802c8007))) (w 0x266c01d8002800b 0xb42f98009000a 0x2 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h27 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h100 h108
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R u52 (R Z2673 u36 36) 52)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3905,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1104 85),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z489 76),Z4010,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 Z1317 92),Z2344,Z3207⟩,⟨⟨Z684,Z4129,Z684,Z684⟩,(R u37 (R u1 Z1677 1) 37),Z2463,Z3512⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3793,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z925,Z1958,Z2776⟩,⟨⟨(R Z323 u5 5),Z3948,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1154 u31 31),(R (R Z2141 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u27 Z528 27),Z4031,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u21 Z1456 21),Z2368,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z720,Z4149,Z720,Z720⟩,Z1755,(R u57 Z2490 57),Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,Z981,(R u101 Z1996 101),(R u63 Z2814 63)⟩,⟨⟨Z395,Z3968,Z395,Z395⟩,(R u32 Z1196 32),Z2207,(R u121 Z3039 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4083,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u32 Z1512 32),Z2386,Z3341⟩,⟨Z768,Z1809,(R Z2590 u116 116),Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2045,(R u52 Z2866 52)⟩,⟨⟨(R u65 Z449 65),Z3991,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,(R u101 Z2310 101),(R Z3155 u127 127)⟩,⟨⟨Z651,Z4099,Z651,Z651⟩,(R Z1548 u96 96),Z2417,Z3445⟩,⟨(R u32 Z797 32),(R u37 Z1875 37),(R Z2645 u116 116),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z284,Z3910,Z284,Z284⟩,(R u85 Z1108 85),(R u121 Z2093 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z496 76),Z4014,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1331,Z2348,(R u63 Z3225 63)⟩,⟨⟨Z694,Z4134,Z694,Z694⟩,(R u101 (R u65 Z1703 65) 101),Z2470,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,Z932,(R u37 Z1962 37),Z2792⟩,⟨⟨Z335,Z3953,Z335,Z335⟩,(R u85 Z1159 85),(R Z2164 u108 108),(R u121 Z2973 121)⟩,⟨⟨(R u27 Z532 27),Z4039,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1484 85),Z2372,Z3319⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,Z1763,Z2541,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,Z989,(R u101 Z2000 101),(R u63 Z2826 63)⟩,⟨⟨Z403,Z3973,Z403,Z403⟩,Z1201,(R Z2218 u108 108),(R u92 Z3091 92)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4087,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R u32 Z1516 32),(R u63 Z2390 63),Z3395⟩,⟨Z774,(R u100 Z1845 100),Z2594,Z3635⟩⟩,⟨⟨⟨Z153,Z3880,Z153,Z153⟩,(R u85 Z1065 85),(R u100 Z2049 100),Z2887⟩,⟨⟨Z465,Z3997,Z465,Z465⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2317 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z663,Z4116,Z663,Z663⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z2431 u127 127),Z3458⟩,⟨Z807,(R u37 (R Z1888 u5 5) 37),(R u52 Z2651 52),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,Z898,(R u101 Z1934 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z290,Z3915,Z290,Z290⟩,(R u85 Z1112 85),(R u121 Z2106 121),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z500 76),Z4023,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2356,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z701,Z4138,Z701,Z701⟩,Z1732,Z2477,Z3540⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z944 27),(R u37 Z1972 37),Z2796⟩,⟨⟨(R Z349 u69 69),Z3957,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),Z2168,(R u121 Z2977 121)⟩,⟨⟨(R u76 Z543 76),Z4043,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u85 Z1493 85),Z2376,Z3325⟩,⟨⟨(R Z748 u31 31),Z4158,(R Z748 u31 31),(R Z748 u31 31)⟩,(R Z1788 u36 36),(R u52 Z2557 52),Z3593⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u52 Z1002 52),Z2020,Z2842⟩,⟨⟨(R u1 Z415 1),Z3977,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1215,Z2222,(R u57 Z3111 57)⟩,⟨⟨Z622,Z4091,Z622,Z622⟩,Z1532,(R u63 Z2399 63),Z3415⟩,⟨(R u32 Z780 32),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2613,Z3644⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3885,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1073 85),Z2053,Z2899⟩,⟨⟨Z477,Z4001,Z477,Z477⟩,(R Z1282 u91 91),Z2329,Z3192⟩,⟨⟨(R Z669 u69 69),Z4120,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2435,Z3475⟩,⟨(R u76 Z814 76),(R u101 Z1892 101),(R u52 Z2658 52),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,Z906,(R u101 Z1939 101),Z2767⟩,⟨⟨(R Z298 u69 69),Z3942,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),Z2124,(R u121 Z2937 121)⟩,⟨⟨Z505,Z4027,Z505,Z505⟩,(R u92 (R u76 Z1436 76) 92),Z2362,Z3304⟩,⟨⟨Z715,Z4144,Z715,Z715⟩,(R u100 Z1751 100),(R Z2484 u108 108),Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,Z959,(R u101 Z1986 101),Z2803⟩,⟨⟨Z363,Z3962,Z363,Z363⟩,(R u32 Z1187 32),(R (R Z2193 u44 44) u59 59),(R u121 Z2981 121)⟩,⟨⟨Z556,Z4047,Z556,Z556⟩,(R u32 Z1503 32),Z2381,Z3331⟩,⟨⟨Z763,Z4165,Z763,Z763⟩,(R u100 Z1799 100),Z2577,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1038 u116 116),(R Z2034 u36 36),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z440 65),Z3982,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1224,(R u37 Z2284 37),(R u57 Z3124 57)⟩,⟨⟨Z645,Z4095,Z645,Z645⟩,Z1544,Z2409,Z3425⟩,⟨(R u32 Z787 32),(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2641 u116 116),Z3663⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3899,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1080 21),Z2057,(R Z2908 u116 116)⟩,⟨⟨(R Z481 u12 12),Z4006,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1310 u28 28) u58 58),Z2339,Z3200⟩,⟨⟨Z675,Z4125,Z675,Z675⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2458 u44 44) u64 64),Z3501⟩,⟨(R Z827 u96 96),(R u101 Z1898 101),(R u52 (R Z2668 u36 36) 52),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),Z2700⟩,⟨⟨(R u100 Z186 100),Z3907,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1105 85),(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨Z491,Z4011,Z491,Z491⟩,(R u92 Z1325 92),Z2345,Z3208⟩,⟨⟨Z687,Z4130,Z687,Z687⟩,(R u37 (R u1 Z1678 1) 37),Z2464,Z3515⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,Z927,(R u37 Z1959 37),Z2777⟩,⟨⟨Z331,Z3950,Z331,Z331⟩,(R u85 Z1156 85),(R Z2142 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u27 Z529 27),Z4032,(R u27 Z529 27),(R u27 Z529 27)⟩,(R Z1470 u31 31),Z2369,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z721,Z4150,Z721,Z721⟩,Z1756,Z2511,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z983 u91 91),(R u101 Z1997 101),(R u63 Z2815 63)⟩,⟨⟨Z400,Z3970,Z400,Z400⟩,(R u32 Z1197 32),Z2213,Z3052⟩,⟨⟨(R u76 Z602 76),Z4084,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u32 Z1513 32),Z2387,Z3378⟩,⟨Z771,Z1810,(R Z2591 u116 116),Z3619⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,(R u85 Z1060 85),Z2046,Z2869⟩,⟨⟨(R u65 Z450 65),Z3992,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2311 101),Z3158⟩,⟨⟨Z654,Z4100,Z654,Z654⟩,(R Z1549 u96 96),Z2421,Z3446⟩,⟨(R Z799 u12 12),(R u37 Z1878 37),Z2646,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,Z883,(R u37 Z1913 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z286,Z3911,Z286,Z286⟩,(R u85 Z1109 85),(R u121 Z2096 121),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z497 76),Z4017,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1339,Z2349,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z698,Z4135,Z698,Z698⟩,(R u101 (R u65 Z1704 65) 101),Z2471,Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,Z934,(R u37 Z1969 37),Z2793⟩,⟨⟨Z343,Z3954,Z343,Z343⟩,(R u85 Z1166 85),(R Z2165 u108 108),(R u121 Z2974 121)⟩,⟨⟨(R Z534 u12 12),Z4040,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1487 85),Z2373,Z3321⟩,⟨⟨Z725,Z4155,Z725,Z725⟩,Z1765,Z2548,Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R u1 Z102 1),(R u1 Z102 1)⟩,Z990,Z2009,Z2829⟩,⟨⟨Z404,Z3974,Z404,Z404⟩,(R u32 Z1202 32),(R Z2219 u108 108),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4088,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1518,(R u63 Z2392 63),Z3403⟩,⟨Z775,(R u100 Z1848 100),(R u52 Z2600 52),Z3637⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3881,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1066 85),(R u100 Z2050 100),Z2888⟩,⟨⟨Z466,Z3998,Z466,Z466⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2320 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z665 u69 69),Z4117,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z2432 u127 127),Z3460⟩,⟨(R u76 Z808 76),(R u101 Z1889 101),(R u52 Z2652 52),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,Z900,(R u101 Z1936 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z291,Z3916,Z291,Z291⟩,Z1129,(R u121 Z2109 121),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z501 76),Z4024,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2358,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨Z704,Z4139,Z704,Z704⟩,(R Z1735 u36 36),Z2481,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z945 27),(R u37 Z1974 37),Z2797⟩,⟨⟨(R Z352 u69 69),Z3958,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),(R Z2169 u108 108),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z545 76),Z4044,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1496,Z2378,Z3326⟩,⟨⟨(R Z749 u31 31),Z4159,(R Z749 u31 31),(R Z749 u31 31)⟩,(R u100 Z1796 100),Z2560,Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1010 u28 28),Z2025,Z2851⟩,⟨⟨Z429,Z3978,Z429,Z429⟩,Z1218,Z2276,(R u57 Z3112 57)⟩,⟨⟨(R Z640 u5 5),Z4092,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1533,(R u63 Z2401 63),Z3418⟩,⟨Z781,(R (R u100 Z1866 100) u108 108),(R Z2620 u59 59),Z3645⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3886,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2054 100),Z2900⟩,⟨⟨Z478,Z4002,Z478,Z478⟩,Z1288,Z2330,Z3197⟩,⟨⟨(R Z670 u69 69),Z4121,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2437,Z3488⟩,⟨(R u76 Z816 76),(R u101 Z1894 101),(R u52 Z2660 52),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,Z920,(R u101 Z1940 101),Z2768⟩,⟨⟨Z300,Z3943,Z300,Z300⟩,(R u21 Z1141 21),Z2135,(R u121 Z2938 121)⟩,⟨⟨Z510,Z4028,Z510,Z510⟩,(R u92 (R u76 Z1440 76) 92),Z2365,Z3307⟩,⟨⟨Z717,Z4145,Z717,Z717⟩,(R u100 Z1752 100),Z2485,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,(R u101 Z1987 101),Z2804⟩,⟨⟨Z379,Z3963,Z379,Z379⟩,(R u32 Z1190 32),(R (R Z2194 u44 44) u59 59),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z593 76),Z4048,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u32 Z1504 32),Z2382,Z3333⟩,⟨Z764,(R u100 Z1800 100),Z2586,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1044 21),(R u100 Z2042 100),Z2859⟩,⟨⟨(R u65 Z443 65),Z3983,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1227,(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨⟨Z647,Z4096,Z647,Z647⟩,Z1545,Z2412,Z3427⟩,⟨(R u32 Z791 32),(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2642 u116 116),Z3665⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3900,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u21 Z1083 21),Z2061,Z2909⟩,⟨⟨(R Z483 u12 12),Z4007,(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R Z1311 u28 28) u58 58),Z2340,Z3204⟩,⟨⟨Z678,Z4126,Z678,Z678⟩,Z1659,(R Z2459 u64 64),Z3505⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),(R u52 (R Z2670 u36 36) 52),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3908,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 Z1106 85),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨Z492,Z4012,Z492,Z492⟩,(R u92 Z1326 92),Z2346,Z3209⟩,⟨⟨Z690,Z4131,Z690,Z690⟩,(R u101 (R u65 Z1692 65) 101),Z2465,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,Z929,(R u37 Z1960 37),Z2790⟩,⟨⟨Z333,Z3951,Z333,Z333⟩,(R u85 Z1157 85),(R (R Z2143 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z530,Z4036,Z530,Z530⟩,(R u85 Z1475 85),Z2370,Z3317⟩,⟨⟨Z722,Z4151,Z722,Z722⟩,Z1757,(R u121 Z2516 121),Z3575⟩⟩,⟨⟨⟨Z87,Z3840,Z87,Z87⟩,(R Z984 u91 91),(R u101 Z1998 101),(R u63 Z2823 63)⟩,⟨⟨Z401,Z3971,Z401,Z401⟩,(R u32 Z1199 32),Z2214,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4085,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u32 Z1514 32),(R u63 Z2388 63),Z3384⟩,⟨Z772,Z1811,Z2592,Z3620⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,(R u85 Z1062 85),Z2047,(R u52 Z2872 52)⟩,⟨⟨Z455,Z3995,Z455,Z455⟩,(R u57 Z1242 57),(R u101 Z2313 101),Z3166⟩,⟨⟨Z657,Z4114,Z657,Z657⟩,(R Z1552 u96 96),Z2426,Z3449⟩,⟨(R u76 Z804 76),(R u37 Z1879 37),(R u52 Z2648 52),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3760,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z894,(R u101 Z1932 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z287,Z3913,Z287,Z287⟩,(R u85 Z1110 85),(R u121 Z2100 121),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z498 76),Z4020,(R u76 Z498 76),(R u76 Z498 76)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2353,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z699,Z4136,Z699,Z699⟩,Z1712,Z2475,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,Z936,(R u37 Z1970 37),Z2794⟩,⟨⟨Z344,Z3955,Z344,Z344⟩,(R u85 Z1167 85),(R Z2166 u108 108),(R u121 Z2975 121)⟩,⟨⟨(R u76 Z539 76),Z4041,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u85 Z1488 85),Z2374,Z3322⟩,⟨⟨(R Z745 u31 31),Z4156,(R Z745 u31 31),(R Z745 u31 31)⟩,Z1782,(R u52 Z2553 52),Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u52 Z993 52),Z2011,Z2838⟩,⟨⟨Z405,Z3975,Z405,Z405⟩,Z1205,(R Z2220 u108 108),Z3105⟩,⟨⟨Z618,Z4089,Z618,Z618⟩,Z1519,(R u63 Z2394 63),Z3408⟩,⟨Z776,(R u100 Z1851 100),(R u52 Z2601 52),Z3639⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3882,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1068 85),Z2051,Z2893⟩,⟨⟨Z469,Z3999,Z469,Z469⟩,(R u121 Z1271 121),(R u101 Z2322 101),(R Z3182 u64 64)⟩,⟨⟨(R Z666 u69 69),Z4118,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1620 32),(R Z2433 u127 127),Z3465⟩,⟨(R u76 Z810 76),(R u101 Z1890 101),(R u52 Z2654 52),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,Z901,(R u101 Z1937 101),Z2753⟩,⟨⟨Z293,Z3940,Z293,Z293⟩,(R u21 Z1130 21),Z2112,(R u121 Z2935 121)⟩,⟨⟨Z503,Z4025,Z503,Z503⟩,(R u92 (R u76 Z1434 76) 92),Z2359,Z3301⟩,⟨⟨Z705,Z4141,Z705,Z705⟩,(R u100 Z1749 100),(R Z2482 u108 108),Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3822,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z954 27),Z1983,Z2798⟩,⟨⟨Z353,Z3959,Z353,Z353⟩,(R u85 Z1171 85),Z2170,(R u121 Z2979 121)⟩,⟨⟨(R u76 Z547 76),Z4045,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1500,Z2379,Z3327⟩,⟨⟨Z751,Z4162,Z751,Z751⟩,(R u100 Z1797 100),(R Z2566 u58 58),Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1020 92),Z2026,(R Z2853 u127 127)⟩,⟨⟨(R u65 Z434 65),Z3979,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1220,(R u37 Z2278 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z642 u5 5),Z4093,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1536,(R u63 Z2402 63),Z3420⟩,⟨(R u32 Z785 32),(R (R u100 Z1867 100) u116 116),Z2636,Z3651⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3896,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1077 21),(R u100 Z2055 100),(R Z2906 u116 116)⟩,⟨⟨Z479,Z4003,Z479,Z479⟩,Z1294,Z2333,Z3198⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2439,Z3495⟩,⟨Z818,(R u101 Z1895 101),(R u52 Z2662 52),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R u101 Z1941 101),Z2770⟩,⟨⟨Z305,Z3944,Z305,Z305⟩,(R u21 Z1142 21),(R (R Z2138 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2366,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z718,Z4146,Z718,Z718⟩,(R u100 Z1753 100),(R Z2486 u108 108),Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,(R u101 Z1988 101),Z2806⟩,⟨⟨Z386,Z3964,Z386,Z386⟩,(R u32 Z1191 32),(R (R Z2195 u44 44) u59 59),(R u121 Z3027 121)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4081,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1507,Z2383,Z3337⟩,⟨Z765,(R u100 Z1801 100),(R Z2588 u116 116),Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1046 21),(R u100 Z2043 100),Z2863⟩,⟨⟨(R u65 Z446 65),Z3984,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1229 u96 96),(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨⟨Z648,Z4097,Z648,Z648⟩,Z1546,Z2413,Z3428⟩,⟨Z792,(R u37 Z1873 37),(R Z2643 u116 116),Z3666⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3901,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1085 21),Z2064,(R Z2910 u116 116)⟩,⟨⟨(R u76 Z486 76),Z4008,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1312 u28 28) u58 58),Z2341,Z3205⟩,⟨⟨Z681,Z4127,Z681,Z681⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2460 u44 44) u64 64),Z3508⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),(R u52 (R Z2671 u36 36) 52),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R u65 Z873 65) 85),(R u37 Z1910 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z270 u5 5),Z3909,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),Z2086,(R u57 Z2928 57)⟩,⟨⟨Z495,Z4013,Z495,Z495⟩,(R u92 Z1328 92),Z2347,Z3210⟩,⟨⟨Z693,Z4133,Z693,Z693⟩,(R u101 (R u65 Z1698 65) 101),Z2469,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,Z930,(R u37 Z1961 37),Z2791⟩,⟨⟨Z334,Z3952,Z334,Z334⟩,(R u85 Z1158 85),Z2161,(R u121 Z2945 121)⟩,⟨⟨(R u27 Z531 27),Z4037,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u85 Z1481 85),Z2371,Z3318⟩,⟨⟨Z723,Z4152,Z723,Z723⟩,Z1758,Z2537,Z3577⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,(R Z988 u91 91),(R u101 Z1999 101),(R u63 Z2824 63)⟩,⟨⟨Z402,Z3972,Z402,Z402⟩,(R u32 Z1200 32),(R Z2217 u108 108),(R u92 Z3085 92)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4086,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u32 Z1515 32),Z2389,Z3385⟩,⟨Z773,Z1817,(R Z2593 u116 116),Z3632⟩⟩,⟨⟨⟨Z147,Z3879,Z147,Z147⟩,(R u85 Z1064 85),(R u100 Z2048 100),(R Z2883 u64 64)⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,(R u57 Z1245 57),(R u101 Z2316 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z660,Z4115,Z660,Z660⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2429 u127 127),Z3454⟩,⟨Z805,(R u37 Z1882 37),(R u52 Z2649 52),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,(R u101 Z1933 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z288,Z3914,Z288,Z288⟩,(R u85 Z1111 85),(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z499 76),Z4021,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2354,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z700,Z4137,Z700,Z700⟩,Z1729,Z2476,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z941 27),(R u37 Z1971 37),Z2795⟩,⟨⟨Z346,Z3956,Z346,Z346⟩,(R u85 Z1168 85),(R Z2167 u108 108),(R u121 Z2976 121)⟩,⟨⟨(R u76 Z542 76),Z4042,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1490 85),Z2375,Z3323⟩,⟨⟨(R Z747 u31 31),Z4157,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1785,(R u52 Z2554 52),Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u52 Z996 52),Z2019,Z2839⟩,⟨⟨(R u1 Z408 1),Z3976,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,(R Z2221 u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z621,Z4090,Z621,Z621⟩,Z1525,(R u63 Z2398 63),Z3412⟩,⟨Z777,(R u100 Z1857 100),(R u52 Z2604 52),Z3642⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3883,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1069 85),Z2052,Z2894⟩,⟨⟨Z476,Z4000,Z476,Z476⟩,(R u121 Z1280 121),Z2325,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4119,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z2434 u127 127),Z3467⟩,⟨Z812,(R u101 Z1891 101),(R u52 Z2656 52),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,(R u101 Z1938 101),Z2764⟩,⟨⟨(R Z296 u69 69),Z3941,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1132 21),Z2117,(R u121 Z2936 121)⟩,⟨⟨Z504,Z4026,Z504,Z504⟩,(R u92 Z1435 92),Z2361,Z3302⟩,⟨⟨Z709,Z4143,Z709,Z709⟩,(R u100 Z1750 100),(R Z2483 u108 108),Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z956 27),(R u101 Z1985 101),Z2802⟩,⟨⟨Z358,Z3961,Z358,Z358⟩,Z1182,(R (R Z2191 u44 44) u59 59),(R u121 Z2980 121)⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,(R u32 Z1501 32),Z2380,Z3328⟩,⟨⟨Z761,Z4163,Z761,Z761⟩,(R u100 Z1798 100),Z2573,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1026 92),Z2031,(R Z2856 u127 127)⟩,⟨⟨(R u65 Z437 65),Z3981,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1221,(R u37 Z2281 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z643 u5 5),Z4094,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1543,Z2404,Z3424⟩,⟨Z786,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2639,Z3661⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3897,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1078 21),(R u100 Z2056 100),(R Z2907 u116 116)⟩,⟨⟨(R Z480 u12 12),Z4004,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1305,Z2335,Z3199⟩,⟨⟨Z672,Z4124,Z672,Z672⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2456 u44 44) u64 64),Z3500⟩,⟨(R u76 Z821 76),(R u101 Z1896 101),(R u52 Z2665 52),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,Z1957,Z2771⟩,⟨⟨(R Z322 u5 5),Z3947,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u21 Z1145 21),(R (R Z2140 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨(R u27 Z524 27),Z4030,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u21 Z1452 21),Z2367,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z719,Z4148,Z719,Z719⟩,(R u100 Z1754 100),(R Z2487 u108 108),Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,(R u101 Z1995 101),(R u63 Z2811 63)⟩,⟨⟨Z392,Z3967,Z392,Z392⟩,(R u32 Z1193 32),(R Z2196 u59 59),(R u121 Z3028 121)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4082,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u32 Z1511 32),(R u63 Z2385 63),Z3339⟩,⟨Z767,Z1808,(R Z2589 u116 116),Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1050 21),(R u100 Z2044 100),(R u52 Z2865 52)⟩,⟨⟨(R u65 Z447 65),Z3989,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1230 u96 96),(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨⟨Z650,Z4098,Z650,Z650⟩,(R Z1547 u96 96),Z2415,Z3441⟩,⟨(R u32 Z793 32),(R u37 Z1874 37),(R Z2644 u116 116),Z3668⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3904,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1103 85),(R u57 Z2067 57),(R Z2911 u116 116)⟩,⟨⟨(R u76 Z488 76),Z4009,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1314 u28 28) u58 58),Z2342,Z3206⟩,⟨⟨Z683,Z4128,Z683,Z683⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2461 u44 44) u64 64),Z3510⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,(R u52 (R Z2672 u36 36) 52),Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
