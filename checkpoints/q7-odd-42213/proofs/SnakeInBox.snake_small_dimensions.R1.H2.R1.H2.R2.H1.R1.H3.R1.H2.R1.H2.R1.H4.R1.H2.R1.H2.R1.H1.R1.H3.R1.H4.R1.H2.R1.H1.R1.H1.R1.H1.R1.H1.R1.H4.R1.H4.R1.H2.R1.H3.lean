import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2612651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771861020) (lf 57349) (lf 57349)) (lf 123708011454623) (lf 139100906021045) (lf 843817)) (node (node (lf 9731907717) (lf 131953475846196) (lf 9731907717) (lf 9731907717)) (lf 97318121824421) (lf 1630403) (lf 2023651)) (node (lf 99516071190675) (lf 35737416605737) (lf 16040714439) (lf 3326211)) (node (lf 1286173) (lf 105015777091751) (lf 53332555702301) (lf 3309923))) (node (node (node (lf 4630585349) (lf 131951999451166) (lf 4630585349) (lf 4630585349)) (lf 811043) (lf 4362592315) (lf 16980517101)) (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433773) (lf 15503909063) (lf 2056315)) (node (lf 47830836387863) (lf 132503030833321) (lf 132505178595473) (lf 3178789)) (node (lf 8117414157133615890572) (lf 106115288719513) (lf 1135030266232520860) (lf 83572547584016))) (node (node (node (lf 1543577607) (lf 15033172003) (lf 1543577607) (lf 1543577607)) (lf 12148121765) (lf 106115691372703) (lf 132507192058063)) (node (node (lf 114908697059469) (lf 16912449603) (lf 114908697059469) (lf 114908697059469)) (lf 12685025453) (lf 1695949) (lf 563017030879117372)) (node (lf 100615582834823) (lf 3691405331) (lf 14698602707) (lf 3211569)) (node (lf 855771900802154638) (lf 4501284810151336230938) (lf 6510321697) (lf 131951059927056))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 127004935774343) (lf 141300197728441) (lf 1085498367919390896)) (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 4228243471) (lf 7315496973) (lf 141304224686305)) (node (lf 17593863946248) (lf 32988905898004) (lf 1843353) (lf 3162443)) (node (lf 35736342700049) (lf 35738221977629) (lf 7449927751) (lf 15771828248)))) (node (node (node (node (lf 1204357) (lf 10940039198) (lf 1204357) (lf 1204357)) (lf 106113677893777) (lf 139101174472885) (lf 893035)) (node (node (lf 10268844169) (lf 13087719478) (lf 10268844169) (lf 10268844169)) (lf 101716168319113) (lf 5167947781) (lf 2056403)) (node (lf 99516071190661) (lf 62126769446953) (lf 1712209) (lf 3162391)) (node (lf 51131384569877) (lf 135802505322663) (lf 8389369885) (lf 3228009))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (lf 1859747) (lf 4362592303) (lf 139104396091565)) (node (node (lf 96217938927759) (lf 138551351017536) (lf 96217938927759) (lf 96217938927759)) (lf 1433763) (lf 127008023044231) (lf 1007707)) (node (lf 47832446984211) (lf 106114751733905) (lf 132506252353741) (lf 3326245)) (node (lf 2214846487) (lf 101716973658265) (lf 6510272591) (lf 10939924496))) (node (node (node (lf 4764917767) (lf 1925155) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 864796144299327662) (lf 1080995317913796814)) (node (node (lf 7674566190327676371080) (lf 14362173526) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611185293) (lf 1695939) (lf 141304224653501)) (node (lf 118208171532435) (lf 12148170899) (lf 5570600981) (lf 3326259)) (node (lf 35736342749213) (lf 12819325083) (lf 13060772241828601151522) (lf 10200834072))) (node (node (node (lf 13745036271621) (lf 15771959336) (lf 13745036271621) (lf 13745036271621)) (lf 127005875298439) (lf 7121298999747529801888) (lf 1007699)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 15906480325) (lf 141304157569248)) (node (lf 6789122479188201341064) (lf 9002857885867424759972) (lf 745555) (lf 3293515)) (node (lf 87045020344130017658339344) (lf 68723839311901) (lf 61029808136231) (lf 10469269532)))) (node (node (node (node (lf 1335431) (lf 105563719991326) (lf 1335431) (lf 1335431)) (lf 123708011454617) (lf 103915996946589) (lf 1941739)) (node (node (lf 86321394720901) (lf 12214689846) (lf 86321394720901) (lf 86321394720901)) (lf 828755251310133384) (lf 13758931077) (lf 1728691)) (node (lf 810731505810817156) (lf 106114751783081) (lf 53331750395921) (lf 3293463)) (node (lf 121506572230797) (lf 9076653869361651925142) (lf 123709890977949) (lf 3342701))) (node (node (node (lf 13221568645) (lf 12885426211) (lf 13221568645) (lf 13221568645)) (lf 29140078338053) (lf 34638307647519) (lf 9298240007368015970476)) (node (node (lf 113811198828687) (lf 15033983072) (lf 113811198828687) (lf 113811198828687)) (lf 1417261) (lf 1712327) (lf 16846119099)) (node (lf 84023517438318590189256710) (lf 7084346957107568115856) (lf 15101206673) (lf 3309863)) (node (lf 88521357582479) (lf 833265998702641304) (lf 794655) (lf 105562780467216))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 56628540203047) (lf 35738289143856) (lf 7584211053)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 15906218125) (lf 1925339) (lf 9445872513900345000124)) (node (lf 118209782210711) (lf 1482805) (lf 5503483924) (lf 3350935)) (node (lf 35736342749201) (lf 9224227824150620029082) (lf 134156258132132) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 105565196386356) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 9445602264933327044768) (lf 679987)) (node (lf 29139004497941) (lf 12819226767) (lf 8707854109071898083468) (lf 3162371)) (node (lf 120407194837147) (lf 9002857885867424645268) (lf 1126020867820241050) (lf 3244381)) (node (lf 88521357631633) (lf 68723570745373) (lf 135805189808295) (lf 100066027552796)))) (node (node (node (node (lf 873787397950718084) (lf 123155906297886) (lf 873787397950718084) (lf 873787397950718084)) (lf 1335331) (lf 7084401006900703232156) (lf 1941613)) (node (node (lf 112711552868493) (lf 12885450816) (lf 112711552868493) (lf 112711552868493)) (lf 876589) (lf 56630687883271) (lf 2007221)) (node (lf 30238247673875) (lf 132504104607919) (lf 16174948559) (lf 3211553)) (node (lf 6936696433977169445004) (lf 106115288719541) (lf 139103322218653) (lf 3342703))) (node (node (node (lf 13221666949) (lf 1335363) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 96111964126363120197550110) (lf 7584210991)) (node (node (lf 44533509398537) (lf 1925187) (lf 44533509398537) (lf 44533509398537)) (lf 4094009381) (lf 1712265) (lf 68726792364093)) (node (lf 118207768879251) (lf 3691421747) (lf 712787) (lf 3260715)) (node (lf 7010483411371519295630) (lf 4228358203) (lf 712735) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 100066832859176) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 106115691421857) (lf 132507192107217)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 7315529805) (lf 1007727)) (node (lf 18143619768341) (lf 32988906012708) (lf 1108003719927611542) (lf 3293509)) (node (lf 53328528777241) (lf 68723839311931) (lf 134156257886372) (lf 117657945423896))) (node (node (node (lf 10268778631) (lf 123157382692916) (lf 10268778631) (lf 10268778631)) (lf 26940786663433) (lf 581699) (lf 2007267)) (node (lf 3556974613) (lf 1450033) (lf 909391) (lf 3252619)) (node (lf 120407194820755) (lf 34088551858214) (lf 6510321741) (lf 3318163)) (node (lf 106113677910169) (lf 106115557187765) (lf 1108012517094375590) (lf 117658213859356))))) (node (node (node (node (node (lf 155653) (lf 131951865233436) (lf 155653) (lf 155653)) (lf 88521223381137) (lf 139100906021021) (lf 925737)) (node (node (lf 92919001325701) (lf 138550545711156) (lf 92919001325701) (lf 92919001325701)) (lf 101716168335525) (lf 1728707) (lf 2023635)) (node (lf 99516339626131) (lf 35737416605713) (lf 13893165199) (lf 3350935)) (node (lf 51131384569883) (lf 105015777091735) (lf 68725987057693) (lf 3342691))) (node (node (node (lf 2483134469) (lf 138549069316126) (lf 2483134469) (lf 2483134469)) (lf 1351843) (lf 35738356211759) (lf 16175177933)) (node (node (lf 918828892453707908) (lf 12885778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417379) (lf 14430036103) (lf 1024123)) (node (lf 30238247673863) (lf 106114751766673) (lf 15101206733) (lf 3195173)) (node (lf 1302559) (lf 101717107875993) (lf 1135030266232406172) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (lf 11611185285) (lf 106115691307167) (lf 132507192058031)) (node (node (lf 97316511015049) (lf 16913031292) (lf 97316511015049) (lf 97316511015049)) (lf 11879686285) (lf 1679555) (lf 68726725247036)) (node (lf 118207768879239) (lf 92484965266054652776169490) (lf 14430134419) (lf 3309873)) (node (lf 855771350710796430) (lf 12819341499) (lf 53332488618016) (lf 138548129792016))) (node (node (node (lf 13745036271623) (lf 123156577386536) (lf 13745036271623) (lf 13745036271623)) (lf 100617059360903) (lf 141300197728433) (lf 9445818464107209818288)) (node (node (lf 14161207443) (lf 16107044971) (lf 14161207443) (lf 14161207443)) (lf 11879702695) (lf 14832771277) (lf 141304224686273)) (node (lf 17593863929864) (lf 103916265447589) (lf 15034138776) (lf 3195211)) (node (lf 53328528744465) (lf 68723839311925) (lf 7449927719) (lf 131951596797976)))) (node (node (node (node (lf 1335429) (lf 92369580261406) (lf 1335429) (lf 1335429)) (lf 123705863938193) (lf 106115557073053) (lf 909419)) (node (node (lf 11342585993) (lf 117659958689846) (lf 11342585993) (lf 11342585993)) (lf 6789194545579406164104) (lf 1459208065340948484) (lf 2056371)) (node (lf 99516339626117) (lf 62126769446929) (lf 62128917192783) (lf 3211543)) (node (lf 86322065875085) (lf 135801968320663) (lf 68725718491165) (lf 3342697))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 4362592287) (lf 132507057627309)) (node (node (lf 113810124972175) (lf 14362001475) (lf 113810124972175) (lf 113810124972175)) (lf 1532079) (lf 8486466157489704943750) (lf 1007675)) (node (lf 47832447049751) (lf 132504104607913) (lf 123709085556881) (lf 3162407)) (node (lf 4228128799) (lf 106115288604825) (lf 794711) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 1335403) (lf 4765048839) (lf 4765048839)) (lf 30239724216359) (lf 864796144299262110) (lf 1080995317913600174)) (node (node (lf 7674638256168252850316) (lf 15772336214) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218149) (lf 1794255) (lf 139104127525053)) (node (lf 118209782145171) (lf 12550856883) (lf 6241689621) (lf 3178813)) (node (lf 18144022437905) (lf 16845889723) (lf 1892579) (lf 10939990040))) (node (node (node (lf 22541666164741) (lf 131952670539816) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 9445602264933595545776) (lf 1007667)) (node (node (lf 29138736029715) (lf 138554572243056) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 15906611405) (lf 141304157569216)) (node (lf 10404368998033204142098) (lf 9002857885867424759956) (lf 14832853147) (lf 3342667)) (node (lf 87046200935750735069642768) (lf 33538661785629) (lf 495452590436827174) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 10603749406) (lf 1597575) (lf 1597575)) (lf 123708011454609) (lf 139100905971885) (lf 1958123)) (node (node (lf 95117487743109) (lf 15772074038) (lf 95117487743109) (lf 95117487743109)) (lf 828759099802173576) (lf 1630279) (lf 9224480056518695862450)) (node (lf 810733705035423876) (lf 97318524493969) (lf 62128917192721) (lf 3326231)) (node (lf 121508719763613) (lf 9076626847213796245654) (lf 139103053766813) (lf 3211631))) (node (node (node (lf 10000375941) (lf 12886237248) (lf 10000375941) (lf 10000375941)) (lf 10773096719422698307588) (lf 4228309039) (lf 1957999)) (node (node (lf 927828394321764486) (lf 15435874371) (lf 927828394321764486) (lf 927828394321764486)) (lf 3288703013) (lf 1630345) (lf 1135045110511911098)) (node (lf 84023517546408279781031942) (lf 8855301943827497320616) (lf 16174948497) (lf 3162411)) (node (lf 87421577519247) (lf 864792845495894168) (lf 745559) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 16912449571) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 35738289143840) (lf 62129856946225)) (node (node (lf 3422724115) (lf 15033262176) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488437388) (lf 1053962173398220994) (lf 9445872513899808129212)) (node (lf 118209782145159) (lf 33538661834773) (lf 6174572564) (lf 3178821)) (node (lf 53330676293663) (lf 1548349) (lf 129757540286628) (lf 105563317338136))) (node (node (node (lf 92918464454791) (lf 12080144436) (lf 92918464454791) (lf 92918464454791)) (lf 26940786663461) (lf 9445602263833815416992) (lf 67076786634802)) (node (lf 1946361877) (lf 16040583343) (lf 1695823) (lf 3187075)) (node (lf 102814874558611) (lf 1499191) (lf 1810525) (lf 3277149)) (node (lf 106113677910173) (lf 95507501207548606221221916) (lf 1108016365720846534) (lf 105563585773596)))) (node (node (node (node (lf 1089541) (lf 126454441230366) (lf 1089541) (lf 1089541)) (lf 303139) (lf 9298023808194401632412) (lf 68727060930637)) (node (node (lf 95118293049477) (lf 13087801408) (lf 95118293049477) (lf 95118293049477)) (lf 483375) (lf 12027736546106338197510) (lf 16577781975)) (node (lf 47830433718291) (lf 132503030849681) (lf 14027448465) (lf 3244321)) (node (lf 8117288054694580748428) (lf 101717107974313) (lf 139103053652125) (lf 3252619))) (node (node (node (lf 13221798021) (lf 1597603) (lf 13221798021) (lf 13221798021)) (lf 12148088997) (lf 106115691405495) (lf 7449927759)) (node (node (lf 2951623176328392572936) (lf 1597547) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 7315234853) (lf 114362498449544) (lf 68727664902236)) (node (lf 87421443301511) (lf 3959857203) (lf 745555) (lf 3309867)) (node (lf 720663361889681550) (lf 4094124083) (lf 647199) (lf 126453501706256))) (node (node (node (lf 13355901063) (lf 105564391079976) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 106115691389105) (lf 141303419347121)) (node (node (lf 10403094675) (lf 15435915366) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 6241755205) (lf 1007679)) (node (lf 18143619768329) (lf 32988906012692) (lf 1843415) (lf 3342661)) (node (lf 35736342732817) (lf 33539064504349) (lf 1892455) (lf 123155503644696))) (node (node (node (lf 11342520455) (lf 126455917625396) (lf 11342520455) (lf 11342520455)) (lf 26940786647049) (lf 680003) (lf 2007251)) (node (lf 3557007381) (lf 35737416622121) (lf 647183) (lf 3260675)) (node (lf 120409073901723) (lf 34088551858198) (lf 8389402717) (lf 3342687)) (node (lf 123705863954585) (lf 106115557187741) (lf 1108016365720617126) (lf 123155772080156))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548935098396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893785) (lf 106115557138605) (lf 197919610028072)) (node (node (lf 10268778629) (lf 105565330604086) (lf 10268778629) (lf 10268778629)) (lf 101716705222823) (lf 1859779) (lf 2023603)) (node (lf 86321931657349) (lf 62126769446957) (lf 16040714383) (lf 3178761)) (node (lf 33537319477269) (lf 101717107859607) (lf 8389369933) (lf 3178857))) (node (node (node (lf 2483200005) (lf 11274616867) (lf 2483200005) (lf 2483200005)) (lf 1368227) (lf 35738356211743) (lf 16175177901)) (node (node (lf 87420906365063) (lf 15772155968) (lf 87420906365063) (lf 87420906365063)) (lf 1532077) (lf 15503777927) (lf 8389615707)) (node (lf 47830433718279) (lf 132504104607917) (lf 16174948557) (lf 3227941)) (node (lf 18144022454295) (lf 106115288703145) (lf 794715) (lf 86871082516496))) (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 12148056197) (lf 105015911309471) (lf 132507191861423)) (node (node (lf 114908697059465) (lf 123159664394326) (lf 114908697059465) (lf 114908697059465)) (lf 15906250925) (lf 1794253) (lf 141304224768237)) (node (lf 118209782161559) (lf 12282405043) (lf 14698569875) (lf 3277107)) (node (lf 1318945) (lf 12685107355) (lf 15101305041) (lf 85772107743256))) (node (node (node (lf 22541129293831) (lf 126455112319016) (lf 22541129293831) (lf 22541129293831)) (lf 127005875364007) (lf 141300197695665) (lf 1153054011731607728)) (node (node (lf 14161240211) (lf 16108052592) (lf 14161240211) (lf 14161240211)) (lf 12819243183) (lf 15906513101) (lf 141304224555201)) (node (lf 10268893333) (lf 101716973625493) (lf 1794139) (lf 3244363)) (node (lf 53330676293657) (lf 35738221912093) (lf 6912794663) (lf 138548666662936)))) (node (node (node (node (lf 1597573) (lf 98966650126366) (lf 1597573) (lf 1597573)) (lf 123708011454621) (lf 139101174472877) (lf 876643)) (node (node (lf 11342651529) (lf 123157516910646) (lf 11342651529) (lf 11342651529)) (lf 828759099802173604) (lf 1679557) (lf 1859795)) (node (lf 702645114753925252) (lf 91882494649641645491191848) (lf 53331750412305) (lf 3227927)) (node (lf 121506572230805) (lf 7010591510958326464662) (lf 105181121531399715726917660) (lf 3178861))) (node (node (node (lf 10000343173) (lf 12214255651) (lf 10000343173) (lf 10000343173)) (lf 29140078370853) (lf 34638576148511) (lf 16980484301)) (node (node (lf 96217938911367) (lf 14362894422) (lf 96217938911367) (lf 96217938911367)) (lf 1925295) (lf 14027382981) (lf 16980599003)) (node (lf 47832446984199) (lf 132503030800529) (lf 132505178579089) (lf 3211559)) (node (lf 2080563215) (lf 864792845495992488) (lf 794703) (lf 98965710602256))) (node (node (node (lf 9597689991) (lf 1925283) (lf 9597689991) (lf 9597689991)) (lf 30239321546759) (lf 1581121) (lf 1076488969238724782)) (node (node (lf 7674638256168252850312) (lf 131955757547606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992653) (lf 1925327) (lf 9445872513900345131228)) (node (lf 100615985488007) (lf 12282388627) (lf 6174687300) (lf 3277117)) (node (lf 35736342749209) (lf 12550824091) (lf 15906414757) (lf 92369177608216))) (node (node (node (lf 22541666230281) (lf 138549740404776) (lf 22541666230281) (lf 22541666230281)) (lf 8486285992611741450374) (lf 9445602264933595545760) (lf 811091)) (node (lf 1677893651) (lf 11745419407) (lf 14832738445) (lf 141304157438144)) (node (lf 87421711769747) (lf 9002839869819446395028) (lf 14698569883) (lf 3178833)) (node (lf 87046201075363972919820304) (lf 68723570810925) (lf 135805726941383) (lf 92369446043676)))) (node (node (node (node (lf 1335443) (lf 13087522846) (lf 1335443) (lf 1335443)) (lf 8264866511433774596240) (lf 139100905971869) (lf 1925347)) (node (node (lf 95118293082253) (lf 131953610063926) (lf 95118293082253) (lf 95118293082253)) (lf 828759099802157192) (lf 56630687948871) (lf 2072821)) (node (lf 1237015) (lf 132503030849705) (lf 12396716465226540220432) (lf 3244315)) (node (lf 121506572181645) (lf 9076653869361651826838) (lf 139103322218701) (lf 3285391))) (node (node (node (lf 11074117765) (lf 548899) (lf 11074117765) (lf 11074117765)) (lf 99517413531813) (lf 4228309023) (lf 7584211047)) (node (node (lf 927837190414786694) (lf 15436636262) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094042157) (lf 1712325) (lf 2072701)) (node (lf 87421443301523) (lf 8855234388183685070992) (lf 132506252353681) (lf 3195179)) (node (lf 105014032031887) (lf 864792845361676440) (lf 745503) (lf 13087408144))) (node (node (node (lf 10134610055) (lf 16912769148) (lf 10134610055) (lf 10134610055)) (lf 88859811084653856798556166) (lf 35738289045536) (lf 508967238280806448)) (node (node (lf 5570224147) (lf 15772418144) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 1679437) (lf 9335178535360133824700)) (node (lf 7896026202252887867526) (lf 29140480991253) (lf 1761367) (lf 3195205)) (node (lf 18143888220177) (lf 35738222026805) (lf 134155586797732) (lf 10201096216))) (node (node (node (lf 9731907719) (lf 13087703092) (lf 9731907719) (lf 9731907719)) (lf 22542605918217) (lf 1597507) (lf 2023669)) (node (lf 29138736029701) (lf 16040452239) (lf 663631) (lf 3195139)) (node (lf 120407060603027) (lf 34638307680295) (lf 6510321755) (lf 3211615)) (node (lf 123705863954589) (lf 95509714830349899919622172) (lf 1108016365720846502) (lf 10469531676)))) (node (node (node (node (lf 1409359877) (lf 10604077086) (lf 1409359877) (lf 1409359877)) (lf 319523) (lf 1564735) (lf 68727060930605)) (node (node (lf 112710479093893) (lf 117660629778496) (lf 112710479093893) (lf 112710479093893)) (lf 876591) (lf 14430101703) (lf 16577781943)) (node (lf 17044108140551) (lf 106114751766697) (lf 132506252353743) (lf 3293473)) (node (lf 8117414157133615939732) (lf 101717107974297) (lf 1135030266232520908) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 14362001443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11342749829) (lf 106115691405471) (lf 7449927727)) (node (node (lf 2951695233922430500872) (lf 16107044931) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7315365933) (lf 745549) (lf 68727664902204)) (node (lf 100615985504407) (lf 3557187603) (lf 679955) (lf 3326251)) (node (lf 855771900802187414) (lf 8254890043) (lf 12913153246644708950046) (lf 9664552976))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (lf 100616656707719) (lf 141300197744825) (lf 1153054011731837136)) (node (node (lf 14161191059) (lf 15772467302) (lf 14161191059) (lf 14161191059)) (lf 4228243495) (lf 7315497029) (lf 909375)) (node (lf 17593863946260) (lf 29140413874196) (lf 15101255833) (lf 3227975)) (node (lf 53328528777233) (lf 68723570860085) (lf 7449927779) (lf 126454038577176))) (node (node (node (lf 84122371432581) (lf 12080472116) (lf 84122371432581) (lf 84122371432581)) (lf 3288670217) (lf 811075) (lf 2007219)) (node (lf 3556941829) (lf 35737416622097) (lf 16040730831) (lf 3293443)) (node (lf 981886983818403986) (lf 30239925518358) (lf 6510321693) (lf 3195235)) (node (lf 106113677910161) (lf 139101174472891) (lf 9076870067985174806694) (lf 126454307012636))))) (node (node (node (node (node (lf 1106053) (lf 10603487262) (lf 1106053) (lf 1106053)) (lf 123705863938201) (lf 106115557138589) (lf 1925227)) (node (node (lf 11342520453) (lf 12214362166) (lf 11342520453) (lf 11342520453)) (lf 101716705222821) (lf 1613893) (lf 2056419)) (node (lf 99516339658901) (lf 35737416572945) (lf 1071971074416623758) (lf 3293449)) (node (lf 51129505521685) (lf 105015642742935) (lf 6241755165) (lf 3211625))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (lf 1466531) (lf 4362592311) (lf 139104396091597)) (node (node (lf 113809185431687) (lf 131954281152576) (lf 113809185431687) (lf 113809185431687)) (lf 1925293) (lf 118211393151111) (lf 8389615675)) (node (lf 47832447000599) (lf 132503030833297) (lf 14027432081) (lf 3309861)) (node (lf 34636831121431) (lf 106115288703129) (lf 6510305311) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 6641602578041397330052) (lf 105015642808479) (lf 131407143362735)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992677) (lf 1925325) (lf 141304224768189)) (node (lf 100615985488019) (lf 12550840499) (lf 981902380672499858) (lf 3309875)) (node (lf 18144022470681) (lf 16845873339) (lf 1153045214430625952) (lf 86871619387416))) (node (node (node (lf 22541666164743) (lf 11275165736) (lf 22541666164743) (lf 22541666164743)) (lf 127005338427527) (lf 141300197630113) (lf 1153054011597390000)) (node (node (lf 7748434236364146507923) (lf 16912449643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702671) (lf 14832738501) (lf 141303419248833)) (node (lf 12416393367) (lf 6936804533563976614036) (lf 761947) (lf 3260747)) (node (lf 53330676293649) (lf 68723839311917) (lf 56631493189671) (lf 86871887822876)))) (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 139101174472861) (lf 1007723)) (node (node (lf 6198790635083801870468) (lf 126456051843126) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 792726454291169416) (lf 1613957) (lf 1859763)) (node (lf 810733705035423890) (lf 91882494582086001678942224) (lf 62128917192781) (lf 3277079)) (node (lf 103914386186381) (lf 9076653869361651925158) (lf 139103322218715) (lf 3309933))) (node (node (node (lf 11074084997) (lf 12215148598) (lf 11074084997) (lf 11074084997)) (lf 29139809902597) (lf 4228341815) (lf 16980484269)) (node (node (lf 113810124955783) (lf 15033172035) (lf 113810124955783) (lf 113810124955783)) (lf 1053944579064430754) (lf 1630405) (lf 16980598971)) (node (lf 84022336846697872777953286) (lf 132504104607889) (lf 16175079633) (lf 3227943)) (node (lf 4228112407) (lf 864792845495992472) (lf 6510207007) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (lf 56628540153895) (lf 35738356260897) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 138552827412566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906349229) (lf 1794243) (lf 9445872513900345131196)) (node (lf 118208171532423) (lf 12550824083) (lf 6174687252) (lf 3211583)) (node (lf 53328528793625) (lf 16845856923) (lf 134156258132164) (lf 98966247473176))) (node (node (node (lf 9740061023700435124228) (lf 100067638165556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8486322024707295297670) (lf 9445602264933595480224) (lf 811059)) (node (lf 3556941843) (lf 16040452263) (lf 15906480269) (lf 141303352131776)) (node (lf 102815008792731) (lf 9002857884217955877012) (lf 16846119067) (lf 3293521)) (node (lf 88521357631641) (lf 68723570810909) (lf 131407143297191) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 117658348077086) (lf 1597587) (lf 1597587)) (lf 8265006124671490523280) (lf 139100905906333) (lf 2056427)) (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 385069) (lf 47834057990151) (lf 16980549813)) (node (lf 17044108140563) (lf 106114751783057) (lf 15101206735) (lf 3178785)) (node (lf 121508719730829) (lf 9076653868811560468630) (lf 123709890863261) (lf 3309935))) (node (node (node (lf 11074183301) (lf 1597475) (lf 11074183301) (lf 11074183301)) (lf 11611218085) (lf 4228243487) (lf 7584211023)) (node (node (lf 1187857) (lf 876611) (lf 1187857) (lf 1187857)) (lf 7315267629) (lf 14027366537) (lf 68727731888189)) (node (lf 100615582834835) (lf 1466419) (lf 1728595) (lf 3244331)) (node (lf 105014031999119) (lf 1531963) (lf 712783) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 98967321215016) (lf 11208351879) (lf 11208351879)) (lf 100617059377319) (lf 35738154827808) (lf 141303419363565)) (node (node (lf 3025491222364862709779) (lf 131956428636256) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719399) (lf 5436448837) (lf 9445872510601273245884)) (node (lf 1253401) (lf 33538661720085) (lf 47834259308566) (lf 3227973)) (node (lf 35736342732825) (lf 35738222026781) (lf 1099008066618687652) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 117659824472116) (lf 92919001325703) (lf 92919001325703)) (lf 2751782949) (lf 565315) (lf 2056437)) (node (lf 1677893637) (lf 8781505959783715618958) (lf 647239) (lf 3227907)) (node (lf 102815008776339) (lf 34638307680279) (lf 8389369947) (lf 3244383)) (node (lf 88521357598865) (lf 95509714816837451367415836) (lf 1071983720075411622) (lf 13087506460)))) (node (node (node (node (lf 2483101701) (lf 15771877406) (lf 2483101701) (lf 2483101701)) (lf 417827) (lf 35738356244535) (lf 13429734148749316948012)) (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318609442) (lf 15503843527) (lf 16577650871)) (node (lf 30238650343447) (lf 97318390276241) (lf 123709085573265) (lf 3326241)) (node (lf 8117414157133615939724) (lf 106115288719529) (lf 1008927827197264028) (lf 3219847))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 106115691372719) (lf 110620845065368920025317422)) (node (node (lf 2951695242168969052172) (lf 16107724912) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879686309) (lf 12175328519692063703106) (lf 68727664771132)) (node (lf 118208171548823) (lf 3959873587) (lf 5839151123) (lf 3178801)) (node (lf 855771900802187406) (lf 4228341811) (lf 1843297) (lf 15771762704))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875314855) (lf 141300197744817) (lf 1153054011731837104)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 7315628109) (lf 8188182590)) (node (lf 13745371906056) (lf 270245118056103956) (lf 1761433) (lf 3342663)) (node (lf 53330676293661) (lf 35738221977645) (lf 6913024071) (lf 10201423896))) (node (node (node (lf 92918464454789) (lf 15772057652) (lf 92918464454789) (lf 92918464454789)) (lf 216195324652584968) (lf 1614019) (lf 2056439)) (node (lf 86321931657363) (lf 62126769446959) (lf 14027448463) (lf 3318163)) (node (lf 981886983952621714) (lf 34088551759894) (lf 68725987057741) (lf 3228003)) (node (lf 123705863954577) (lf 103916399665309) (lf 925799) (lf 10469859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23b644785ff1129 0xe361c686850729 0xd9e1b3867d06e1 0xdc6085823f0822) (w 0xd9a1cac3450721 0x1532477c10b0472 0x23ce35d88f18cd2 0x1b4e36b86770da5)) (q (w 0xce436bc0f906b5 0x101c1d3836a91eb 0x23e607c815c91ef 0x174e2e986790bb1) (w 0xa7c219824b06f1 0x1be439087370466 0x1437886f70de6 0x23ee17a80b48bb3))) (q (q (w 0x23f6342868f0be9 0xdea47fc6350dbd 0xce41bd49018cd6 0x241629c854e9207) (w 0x241e09a813b0031 0x220a484c0f106b5 0x208a485c8810c42 0x243646c88a90402)) (q (w 0x243e1d483a710b5 0x244621e8443055d 0x2062489c79f0ec5 0x231248ac21103f2) (w 0x17a48bc5610abe 0x18842e749198946 0x216c1d188849237 0xe841d58858923b)))) (q (q (q (w 0xe7c3e9491d923a 0x247648e87d10f9a 0x128434d825f0bf1 0x216c4508885123f) (w 0x12842fc4921913a 0x249634f83909247 0x1f4a493c33906b9 0x24a648787cd074a)) (q (w 0x1b7a495c5611031 0x8143f3492d8d46 0x4be385812e925f 0xaba498c68506d5) (w 0xeac3f64933863a 0x109c22a49358fe6 0x24e61958472926f 0x1fea49dc1ef0375))) (q (q (w 0x1884369493d8ac2 0x1bfe37f8710927f 0x243c43883ab10ad 0x1cec3bc87688e23) (w 0xe4a487c29f097e 0xd241b5494184ba 0x251625180189287 0xe424a3c23506cd)) (q (w 0x10243684949883a 0x1c0c39e494b8d2e 0x9741c6473d853e 0x253e2d587f8929b) (w 0x15424a8c5ab10ed 0x1a5c36849538a72 0x1abc1574955882a 0x1c363cd870c92af))))) (q (q (q (q (w 0xaba389c7030e25 0x19ec3684959857e 0x166c31386d292b7 0x257e1a6801892bb) (w 0xe324b0c41506d5 0x8d414a496384ae 0x15ec3f24965863a 0x2516240894492cf)) (q (w 0x25a610381ef1031 0x25ae11182250521 0x25b634186910725 0x15424b7c6210cbd) (w 0x1cec14f49718ce2 0x25ce2ff87e28e77 0x1a74252895f0725 0x5d42b8495f84be))) (q (q (w 0x205400c41758a8a 0x50c09c88159012 0x241c40b4139827e 0x4e609c883f115a) (w 0x20bc09fc69f0725 0x25820a1c225044e 0xa4a483c3450d2e 0x109c1bf49618656)) (q (w 0x160c1f786be92eb 0x25e6213845292ef 0x1afa4bdc33906b5 0x1a8c35e497d8d46) (w 0xde24c0c61912ff 0x1ac43494983884e 0x261e338835a930b 0x1e4a4c4c1d30f8d)))) (q (q (q (w 0x262e31f84bf1226 0x1cdc4c6c79b0ded 0xb2c318498f800a 0xa524c8c5cf0baa) (w 0x264e31882c50596 0x26562008413055d 0x26343b2499786d6 0xd624c6c4bf000a)) (q (w 0x1e6c3b249998672 0x26761e986bc9337 0x15c203fc07f0529 0x173a4cfc1710b26) (w 0x18b42e849a18c5a 0xd3c35786929347 0x269e19c8378934b 0x100e2018417055d))) (q (q (w 0x7040dd83c90891 0x1c0638187009353 0xaba381c34901cd 0xdb41b58445058e) (w 0x1a4a4d5c345072a 0x121c2e749ad8696 0x5524d8c54d135f 0x40c4a1415581be)) (q (w 0x26ce1a582ae9287 0x1aea4dac10b120d 0x109c4d349b78d46 0x26ee35686929373) (w 0x26f62be80fb0a9d 0x26fe171828504d5 0x11cc238840b1221 0x197c44049c183e6)))))) (q (q (q (q (q (w 0x271607987ee9387 0x271e2e886190d75 0x124e4c6690a9d 0x11aa37bc6f90dee) (w 0x153a37cc2eb05c6 0x27361ae89cb8ce2 0x273e17582e308dd 0x22724e8c16f0379)) (q (w 0x1b40b049d38b56 0x275e2d8881693ab 0x15044c249d98b56 0x276e1f186be930b) (w 0x5724eec6190cc1 0x137435d49df822a 0x9944d9839093c3 0x3a42a949b3844a))) (q (q (w 0x27961a2836893c7 0x67a4f3c25b055d 0x3e449349e982de 0x263e4c7829e93d7) (w 0xd6a4f6c24113c9 0x276c1f180f90cd6 0xa7a4edc85b10ae 0x19a435d47378e6e)) (q (w 0x1d9425f49ef8a9e 0x27c61fc82ae8ecb 0x27ce20883ff055d 0x15344fac6690d7d) (w 0x27e6345836e93ef 0x26924fdc1710ae1 0x15f42a949a58a86 0x27fe4b8835c93fb)))) (q (q (q (w 0xd72500c2c706d5 0x3e44e24a0381f2 0x281619b836e938b 0x1542503c62f0ba1) (w 0x7643f94a09890e 0x1bc40024a0b83ca 0x5b40de46f18de6 0x28362be854e8de7)) (q (w 0x283e10d821f1405 0x1532508c5450d25 0x48c0b04a13890e 0x285e0fe8468942b) (w 0x26fa50cc17109a5 0x16ac46649bf844a 0x28762be87f09437 0x203a50fc5ab1195))) (q (q (w 0xce41be4a218242 0x9ac1a289969447 0x3d40b14997844a 0x289e04a80ca944b) (w 0x28a61ad866b0d7d 0x702515c3270195 0x16ac4304a2d822a 0x28c60b680e6945f)) (q (w 0x5560df81550381 0x28ce442825f10b5 0x26f2360c6a30d81 0x3ec1ad4a358a72) (w 0x6ea51cc3ef146f 0x10944d34a3b81b6 0xf3c1e68692947b 0x18741f686bc879b))))) (q (q (q (q (w 0x12fc4898774879f 0x244e17680b48eeb 0x27c251fc30708ad 0x140c50c49f1880a) (w 0x140e24081c1037a 0x28662ea84e90ba1 0x29061f785890d7d 0x11c4236831713e1)) (q (w 0x291607987f09487 0x3cc523c5891209 0x1a2c15f83689493 0x153a525c2c50d9e) (w 0x2a40664a4d8b12 0x102447489f0949f 0xfec20582ae94a3 0x294e24385d68817))) (q (q (w 0xe4a3aac79f0ea9 0x192a02dc05b00ba 0x18f44874a558a02 0x16244be4a578c76) (w 0x296e2e585f494b3 0x11c4239843f0815 0x11cc192891094bb 0x5140a14a5f88da)) (q (w 0x298e2dc882294c3 0xb8c2384a65919e 0x299e20289f11222 0x11b423983231221) (w 0x29ae05482f694d3 0x27c45338911062e 0xe42533ca69080a 0x1a2c1b54a6d822a)))) (q (q (q (w 0x15442b980e90da2 0xc941574a6f8a9a 0x11b4239843b087e 0x29ce132838e94e3) (w 0x1b9436885990219 0xaba53ac007001e 0x5bc1e84a778876 0xb4017836694f3)) (q (w 0x29f60b7819c94f7 0x23a253fc6210d9d 0xb944ac4a818d9e 0x14e02985f892b3) (w 0x1752541c0ad0381 0x118c52740318062 0x19e43478368950b 0xdb2544c5d1150f))) (q (q (w 0x17f2545c6790d1e 0x14bc3324a8d8d36 0x1c063808004951f 0x172c548c69b0bf1) (w 0x2a5618c89f09527 0x27c254bc2690725 0x2a662398471087e 0x70254dc5310199)) (q (w 0x2940664a9d8152 0x2a861e1844a953f 0x2a8e34c824506d9 0xe4a552c2ef071d) (w 0x2a9e1a2839505d6 0xe52539c69d14e5 0x2a9c5504aa98d3a 0x28041b64aa1872a))))))) (q (q (q (q (q (q (w 0xe3417681c09403 0xb8c1c64aab888e 0x2abe01a81a0955b 0x2a82558c6a10da9) (w 0xd141b58aa71356 0x2ace05585069543 0x2ad6100891108e1 0x2ade00780070219)) (q (w 0x173a530c37314c1 0xaba55cc623091a 0x293255dc40d07fa 0x172c2f94abd81f6) (w 0x10fc5568470957f 0x2b062158454955b 0x122c25f899b0ead 0x2a6454a8a709337))) (q (q (w 0x1014192847294e3 0x1b3434385d6952b 0x200c52688ea9533 0x23ee28288fa9587) (w 0x1aca489c0571225 0x184c32646b38c2e 0x192630986488c9b 0x151a255c4810955)) (q (w 0x89413545478906 0x9be112826e84d7 0x192a136c22504d9 0x1844318464b8c26) (w 0x91e11182468c63 0x29524acc22312b1 0x41c47b4a558c26 0x187e304861e91ef)))) (q (q (q (w 0xd0a12ac21d04a9 0x11dc2454343843e 0x126e23c849a8917 0x172231fc60b0c7d) (w 0x86c11945c98c1a 0x25961d289648467 0x281a4d1c6951345 0x1a5454c4a078d2a)) (q (w 0x292e2098a4a9533 0x264a4d9c69d1365 0x7d428149938c22 0x29a60fe8a688a07) (w 0x265a4afc48112bd 0x182c52b49978d2e 0x299e0fe8a6694af 0x29ba4d5caa71355))) (q (q (w 0x86c2ec4a6f8d2e 0x176637e80048437 0x1237ac6f50009 0x1ccc14f40058df6) (w 0x1bf639a829e8df7 0xd0a14fc739053d 0x1d1c1a147338e8a 0xd0e3a483428e6b)) (q (w 0x12fa39cc761097d 0x1d9c25f47458ec6 0x1d263b484be8e8f 0x172225fc76b097d) (w 0x1e0c2e447618efe 0x1d9e3be85c88ec7 0x1c222e4c7810b91 0x1e7439547098f3a))))) (q (q (q (q (w 0x1bee3ce86fa8e57 0x1c8a39cc79d0e71 0x1e7c37a47238f3e 0x1bf63cf86fc8deb) (w 0x1d9a3a2c79f0e89 0x1e6c39247678f3e 0x1cbe3cd872e8e4b 0x1d723abc79b0ead)) (q (w 0x1e6c3c4475d8f36 0x1d863cd87608ed3 0xa7a002c7950009 0x1e543a3429f8f2a) (w 0x1c1e3bc87068e8f 0x1d6238ec7790e39 0x1de43b747598ef2 0x17663bc85d88ed7))) (q (q (w 0x1ca23a4c7790e91 0x1d4438f47298ea2 0xd0e3a883428e3f 0x62264c4c90031) (w 0x11fc00c44838906 0x1d4641b801888ff 0x623b7c8bb0031 0x120400c447588ea)) (q (w 0x121624280188903 0x62261c4c30031 0x217c00c44cf899e 0x1df644d80188ef3) (w 0x623bfc8c30031 0x22b400c4781917e 0x1e2644480188f07 0x623cac8b50031)))) (q (q (q (w 0x22c400c479b8fae 0x1e7e43a80188f3b 0x623dac7b50031 0x5c26940198fee) (w 0x1f5e41d84d2802f 0x134a006c00d09a5 0x21343eb40138026 0x1d4610c875089a7)) (q (w 0x11d23b7c84b0edd 0x8a424244759072 0x1d8e1108762890b 0x1d9a2e4c2210b91) (w 0x8843b047678442 0x1de641387788ec3 0x1dfa3bec8330ef9 0x21443c0477f90aa))) (q (q (w 0x1e0e41f87828f03 0x1e523c4c82f0f11 0x1f2c3cd4795908e 0x1e76421879c8f37) (w 0x1ed23cfc82b0f3d 0x1fac00c47a98f52 0x1ed634b8a4a8033 0x20123ebc9b30719)) (q (w 0x263a3fbc3e107c6 0x8bc41bc33d0676 0xdea41dc36106b6 0x17e2426c4250256) (w 0x21d612f885f8d3a 0x199c35783210831 0x1a5431086d30d9a 0x8ec1a4836c8833)))))) (q (q (q (q (q (w 0x226e21584529113 0x22b6440863510f5 0x1a5c1a2823906d9 0x25b412e84829163) (w 0x22ee12f85f4916b 0x11b418b832314ed 0x10fc23848bf88e6 0x22fc55d83171187)) (q (w 0x25b601b8368917f 0x263629e853b1319 0x263e2be80f30aa5 0x255a4b8c97106b5) (w 0x255e36986d1058a 0x26ce1918317055d 0x11a2525c1190ded 0x143c25f4a77883a))) (q (q (w 0x15044cf450b8a16 0x524073499f8d5a 0x5b41a48ac58a86 0x3cc2a74ac78206) (w 0x4cc002870e9593 0x1ebc10487f09597 0x2b3e0ac837a959b 0x1b52568c4dd0aa5)) (q (w 0xd041bd49f993f2 0xe4256ac11915a7 0xd141cc81510882 0x3a42a84ad78d3e) (w 0x3b408b815c95b3 0x2b761cc89e495b7 0x1b4256fc67106f5 0xa7c3a64ae18d5e)))) (q (q (q (w 0x7c43f943f787ee 0x5c3be4ae38f62 0xde2572c00d0026 0x2040674ae78cd6) (w 0x1d454f4ae98122 0x2bae2b9854e953f 0x31a576c39908d1 0xe42577c0a5012a)) (q (w 0x11045764af18732 0x2bce28785c295db 0x2bd6033811d02c1 0x2042525c1231495) (w 0x7cc3d24af782a2 0x47c1bd4af98412 0x2bf62bd85c295f7 0x182430786bd11cd))) (q (q (w 0xfce3a583f295ff 0x19ca580c60f0d75 0x1a9c35f4b03867e 0xb6416d86de960b) (w 0x11ec23b854c960f 0xdbc1a283b29613 0x2b9c5834b0b86ce 0x1db2573c2d905ae)) (q (w 0xdaa3b6c5150e72 0x29aa586c3450732 0xbbc4ca4a6b888e 0x1dfa587c2250c26) (w 0xdfa588c1530296 0x2c02589c2d905ae 0xad43614b018c12 0x2c5e1ec8b04962b))))) (q (q (q (q (w 0x2c6603580f702c5 0x2c6e20484071009 0x2c7634b84091619 0x2792548c4a11521) (w 0x2c7e1cc86970812 0x230445e86e31131 0x2c8e31489109643 0x1a5c1b7868b0da1)) (q (w 0x2c9e25085f2964b 0x2bc2594c42108a5 0xec23f4af1868a 0x28560338a149657) (w 0x115258ac2b71629 0x1a7c5784b2d8852 0x102442a8a50965f 0x2cc6074819c94a3))) (q (q (w 0xe5a595c2231655 0x22945724b3382a2 0x2cd635586de95cb 0x23ca59bc0170901) (w 0x187a59cc4d709b2 0xaf459dc7490f1e 0x1e663cc863e967b 0x2c8e2378b230ccd)) (q (w 0x1cea594c3d91651 0x17d259fc2fb0602 0x1e0a5a0c64304ca 0x232c00b800d0026) (w 0x2d1629d854c9687 0x2c8a5a3c6af0da9 0x1b8c197853303fa 0x2d2635786ce9647)))) (q (q (q (w 0x1bda5a5c5b11045 0x2b6e57a8adb1632 0x1d2257ac0131655 0x1d925a6c5ad0b4a) (w 0x15625a7c5ad0b4a 0xbcc4f84b518d1a 0x7f45348a671486 0x299e28885c29487)) (q (w 0xc641574b538af2 0x88c1b44b55864a 0x1a342fc4b57844e 0x15ec44b4b598ab2) (w 0x1fac2038b5696b7 0x12742518b3696bb 0x5c0098780966f 0x26ec2694b5f91ca))) (q (q (w 0x2d862428481044e 0x17e42f982ef04d5 0x2d961e986c296c7 0x32a4b6c96d06d5) (w 0x205a5b3c31b0152 0x13f43254b69823e 0x2db60798a4c96d7 0x187c24587590f1d)) (q (w 0x153c15e802716df 0x2dce27a85c296e3 0x108c5bac25106f1 0x292c129837c96ef) (w 0x2de639d87370bb2 0x2dee066802b0195 0xe3a5bec30308ad 0x16fc3764b7f84ae)))))))) (q (q (q (q (q (q (q (w 0x2e0e1f186bc9703 0x16862d184c50b41 0x32c066802b0145 0x168e05180ce8057) (w 0x28a5c2c10706d5 0xb0c01984ed032a 0x1b32019c0c9019a 0x18843664b878dc2)) (q (w 0x2a5e34e8a968d9b 0x14a5c4c6190ba5 0x188c333405380a2 0x2e362d8880a9717) (w 0x122a5c7ca8b0ba9 0x218a3a9c6f10ea6 0x1a741364b918b56 0x18bc36a4b9385da))) (q (q (w 0x189412085d0972b 0x2e6629b8558972f 0x2a925cdc5cb0ba1 0x5343bc4aa585e6) (w 0x1641364b9d828e 0xfec4d989c0973f 0x36402c877887f7 0x29a25d0c391071e)) (q (w 0x26cc23443fb87f6 0x2b5c4054a6983fa 0x199a5d1ca2f0b62 0x84c45f4ba58a5e) (w 0x27b620889ec917f 0x115a5d3c10b1545 0x153a5d4c3e7162a 0xde22b4c5670ad2)))) (q (q (q (w 0x155a5d5c21d043e 0x11ec23c8bad824e 0x1b9c1068a70975f 0x15ec2c488af0fea) (w 0x15341cc88b91072 0x2ec6460847708f6 0x11dc23d80f90aa1 0x2ecc5d888729767)) (q (w 0x1b8c2048a6e9763 0x11dc23d83991762 0x24fa5d8cbb310e6 0xe9449c4bb58dc6) (w 0x15ec2ad88ae9273 0x1fd42038bb51182 0x2c242a8857301e6 0x2ec44438baf1156))) (q (q (w 0x21cc23b847b117a 0x109c1bd4bb19766 0x2ede3518672976b 0x2ee607981d902b9) (w 0x5725ddc57b1611 0x2efe0ec8bbd81e2 0x5725e0c339176d 0x16ac4574bc383ca)) (q (w 0x2f1e17a81c0978b 0x15425e4c5ab1155 0x22aa5e5c47708f6 0x15844574bcd8abe) (w 0x2f465d788aa979f 0x21725e9c55b1155 0x1f525eac3a50c06 0xf4c4bc4bd7975a))))) (q (q (q (q (w 0x1b8429a85c697b3 0x2f765d78bd297b7 0x29625efc8870faa 0x127c2f94be187d2) (w 0xea411d836697c7 0x11ec1de8b0297cb 0x16ac5e643bd88fa 0x2c9a5f4c8af17cf)) (q (w 0x2fae2e58b278d36 0x22225f4c56117d1 0x172c5b14bed8d32 0x1804459869b0942) (w 0x103c3694bef90ba 0x2fbe5f788aa97e3 0x2fce11d83a506cd 0x10245f98baf17dd))) (q (q (w 0x2fbe4438be90faa 0x156c5facbbb115d 0x221c5f78bd11182 0x11ec56c8be90faa) (w 0x2ecc3ea4bd188ee 0x2f444398bef97d2 0x2e265c486c297a3 0x2fa43ea8bdd17e9)) (q (w 0x15425eec8871182 0x2fa45ef4bf781e6 0xef415a83f697bf 0x11542298ae7077b) (w 0x2ecc4c7842717f3 0x11dc45b883517f7 0x1f5444c81e50d6a 0x2f445ee8bdf115e)))) (q (q (q (w 0x2bea5e8c88717d2 0xbe414a4afb8672 0x2ff6183845497bb 0x2bea5ffc3390ce5) (w 0x8342e34afb886a 0x10940e984549803 0x30160a785589807 0x2c22603c6210ba1)) (q (w 0xcb43324c098ae6 0x114c58983bc9817 0x109c45b883508aa 0x7945dd8bb91766) (w 0x4a1dec8870faa 0x2b405782af013e 0x5bc0b881a10382 0x3a43fa840f03e6))) (q (q (w 0x2c242a88bb90ae6 0x20e421a8813029e 0x107423b847b1172 0x2ec42df864f0dd2) (w 0x9241bf40af9132 0x156434685fd1773 0x18cc31a88b30d36 0x24040a784a30dbe)) (q (w 0x2eec59085b11026 0x22ac5e883bd015e 0x2be3ea88870b56 0x20e44888a83055d) (w 0xb244fc43bd9172 0x1a5c0d083bd05a2 0x3a420781f302de 0x15cc46087f510e6)))))) (q (q (q (q (q (w 0x2eec4c78bb30aa2 0x204c23b847b1612 0xef608a8899023e 0x22dc41a8bbb17f5) (w 0x2bc1de81e508ee 0x2be3ea888717a2 0x5f21dec4a70ab1 0x2ffa253c6af0ade)) (q (w 0x11a22fec47d08f6 0xfbc1ad49f99222 0x16ac5e680ae9507 0x256e344895a815f) (w 0x29ba590cbbb1181 0x2ec45d9887317aa 0x230423b847b081e 0x263c3fa4a6f9776))) (q (q (w 0x21ca537c47714de 0x29bc3ea4bb19766 0x2ec634b8bb094df 0x128c2ac4bcd9642) (w 0x5fc0a786890cfe 0x5fe2b7800f0d5e 0x1b3c2b584eb0b3d 0x7945ec85bf0da2)) (q (w 0x22645e68b2102fe 0x2bc5f387d514de 0x25522b7cbd1110e 0x15bc5d988731812) (w 0x2f9c3ea8bd102fe 0x2be5e48b21015e 0x2f3a0bfc6950d99 0x11ec23c8bd7015e)))) (q (q (q (w 0x2bc4578bd3110e 0x22dc41a8bf8815f 0x75c229456f884e 0x20d619c8a828d9b) (w 0x2fca537c6351259 0x101c0ce4a83880e 0x7342294b21841a 0x254a5e6c4251793)) (q (w 0xba432e4bcf81d2 0x2f56036816297a3 0x1fd43d98bd781e6 0x2f660e281f503fe) (w 0x2d225f3c6af16a9 0xb443184b498c42 0x2fee2e585d497f3 0x114253fc69514fd))) (q (q (w 0xce45da4c0d884e 0x30461678630981f 0x281a520c6a31481 0x2f7c5e24c13857e) (w 0x14b404b80ce982b 0x191428c86648a5b 0x199c27e865e982f 0x306e30c865c9833)) (q (w 0x173a60ec0910331 0x2f7c5fa4c1f8b96 0x15442b98b3097eb 0x22643fa840f1612) (w 0x11ec0e281e503b2 0x2fd446080af08ee 0x2752598cbdf115e 0x204c42e87b3023e))))) (q (q (q (q (w 0x30860f98bf30412 0x674610856f1131 0x21cc07487f5082a 0x2ecc2a8898f0ae6) (w 0x2bc23b847b1612 0x2f7c4578bf51182 0x174a057cb31110e 0x191432f456f8456)) (q (w 0x2c2621a8138910f 0x22ac057855f0fa9 0xd341c940af982a 0x172c11e85d49663) (w 0x246e34a891a97bf 0xe5a5fac6e1127d 0x97c1c94c158d3e 0x308e19b835a9843))) (q (q (w 0xdb2612c5730da9 0x30a61a28c278d32 0x1a6411d810106d9 0x30b616482469857) (w 0xe6c11d8ad91851 0x11dc23d860110ba 0x30be0578bef10e6 0xc1c0d080950f65)) (q (w 0x1fd422a8c090822 0x2f6407480f302b2 0x16ac15788af12a6 0x1074223844510ba) (w 0x20e41c983970736 0x2fa43ea84771172 0x2fbc43983451156 0x2bc61788b30d3a)))) (q (q (q (w 0x26c15747b3822a 0x6840b6816f08ea 0x1fd460489f3033a 0x254c5ec80e901e6) (w 0x11dc45c88390ac6 0x21744558be90faa 0x1ecc12f826504d2 0x22cc5f78873015e)) (q (w 0x5dc1e847b3985e 0x11e43d9855697b3 0x155a3d9c8ab08f6 0x22ac3d988130242) (w 0x2fa43ea847b08f2 0xe6c11d8c288f67 0x2ec420a836e9813 0x2bc1a28be90faa))) (q (q (w 0x1abc0b983d09763 0x90412282af08ea 0x27cc4cb8bb10702 0x2eec13282691182) (w 0x156c25088af0bf2 0x30bc45985cb1812 0x154407480f30fea 0x1a7c5d98873068a)) (q (w 0x11ec45c88390f66 0x2fa43ea80af08ee 0xdac20387f482e7 0x2fa43ea80e901e6) (w 0x2f2c0578399068a 0x1f545d988730d32 0x5ce0b9889917d2 0xe3a3d9c3e308a5))))))) (q (q (q (q (q (q (w 0x27c420d86750786 0xd9c1b682c113e6 0xd1c1b4441b868a 0xc4449948398476) (w 0x190c18a865e9267 0xe3a4cbc6d30806 0x14e42ab4bb18d3a 0x137c2b384be9767)) (q (w 0x26b634e89ac9797 0x30be2178433121d 0x1fca01dc03b048d 0x172c43a4c31882a) (w 0x2ace28d8ab29867 0x30d60f381d30f49 0x2d1a4c4c1e51311 0x1c025a3c2af0806))) (q (q (w 0x27da61bc0ef01fa 0x5c3cd4c398af6 0x30ee3f0800d0026 0x5f251dc0d91475) (w 0xf0c157417d8792 0x23940068b5e987b 0x2ef60e38bbc96bf 0x1af401287011795)) (q (w 0x2f2e1ac86bf06b6 0x25da41bc83706b5 0xfb435f49778d46 0x31060448168987f) (w 0xfb41ac82bb0d85 0xdf402585569887 0x22243a84c45825a 0x2092623c0770106)))) (q (q (q (w 0x2a8a624c6011812 0x50409b87510212 0x10fc5bf4c4b868a 0x25060a9894096ff) (w 0xe4c084825d0ea1 0xd146258c091856 0x313611d82909897 0x4243a8825d00ee)) (q (w 0x2114624839b0202 0x312e1cd8c4b0d3a 0x1d42627c67b01cd 0x214a628c1010212) (w 0x20c41b4869717c2 0xe6c1a2843b0786 0x75c030816297c3 0x27c41608831052a))) (q (q (w 0x2f84157869906d2 0x86408187e90476 0x3a462587c91092 0xe6c1a28395154e) (w 0x315634c896c98a7 0xa545f082af0582 0x8e4085802d0fd2 0xe5412e8c530ea2)) (q (w 0x212410c8393154e 0xa425f0c39b068a 0x201a629c239005a 0x53441e8c578b72) (w 0xe1c629875102a6 0x5721c3c0d90736 0x17fc4274c5983ae 0xa5462c88310656))))) (q (q (q (q (w 0x8e4085802d0fd2 0x16412f8751108a 0x45406c8387071e 0x1f241cd834517c2) (w 0x31321c3c0e91896 0xe2c6298751009e 0xe2e1c3839b01b2 0xda44f8843f12c5)) (q (w 0xd1442482190476 0xe2c1c386750736 0xbe4030829497c3 0x1fa40eb845702c6) (w 0x3a4424821913e6 0x2f844188c4b0f92 0xe1c33a836907a6 0xa321c3c39b068a))) (q (q (w 0x95c1c68be185ca 0x8ec1c5839b070e 0xe2e29c8bb6870f 0x88410f869710a6) (w 0x214c52c87e8976f 0x212410c899513e6 0x5343a84c4b87a6 0x95c223838d028e)) (q (w 0xdac1b682391896 0xe1c1cd8345176e 0x8e41464bb798ae 0xe3c0a582e50ea2) (w 0xe6c4a08257154e 0xa32625c3450d3e 0x1d4411c88b10836 0x212410c83930296)))) (q (q (q (w 0x1a7c1cd8941070e 0x211220dcc4b068a 0x20f420d825f1892 0x19821c3c387176e) (w 0x99452d441b8a5e 0x2ede300882494b7 0x190c52d4c49870e 0x211434e8603109e)) (q (w 0x31261c388251892 0x5a549c4a11525 0x2cac24685431376 0x26ee31085d10b9e) (w 0x156c40385b11081 0x19cc29b855902a2 0x19044dd88530d46 0x2a4c25082690be6))) (q (q (w 0x1a741108849043e 0x213c30088450b96 0x87c1c548078c06 0x201c41e838b8442) (w 0xd141c388250d32 0x312e612854c9377 0x121c15786af0a72 0x18842e885cf0482)) (q (w 0x20f44dd8853132a 0xd144248219100e 0x21142e586991892 0x2094301884f0c02) (w 0x83c0664387870e 0x8744c1420f8a6a 0xe1c4168807843e 0x24cc12d828c9377)))))) (q (q (q (q (q (w 0xe9411d8839055e 0x180c2ff8825108a 0x864310862f109e 0x312620486971092) (w 0x281a420c5ab1081 0x7e42364c4d8482 0x199c25a85ce98a7 0x21145a485cb16aa)) (q (w 0x180c3008c49109e 0x20c420483a5104a 0x20b44248219084e 0x20b45d58697070e) (w 0x102453f4c57870e 0x316c5f3846a98b7 0x102462b88490432 0x2f9c20e8baa97cf))) (q (q (w 0xe1c41688071062 0x201e40388309757 0xda43458c490d9d 0x102462b86970476) (w 0x2f9c301882497cf 0x20b44038bab109e 0x8ec5444807870e 0x180c41283a51892)) (q (w 0x1a5c20486e3109e 0x26ec4184807900e 0x187c35e4807900e 0x213e2bd8904904b) (w 0x1562482cc51188d 0xdf4544c537022a 0x87c10e86a30ce6 0x1a6c40388530442)))) (q (q (q (w 0x8762508387105a 0x20f4403838b10a5 0x7e44fc421d843a 0x1a641fc8838843f) (w 0x7540b14221874a 0x1a6403b8904870f 0xe2e4dd8831074a 0x222454580310ea1)) (q (w 0xa3414a80510d32 0x212410c82211266 0x8ec4dd8831074a 0x22c1c387a68063) (w 0xb43a881030fd2 0xe2c3e4803101d2 0xa54146806100a2 0xe9411d82211266))) (q (q (w 0x26ec41888490432 0xc610e8845176e 0x8660a0807702d1 0x20a210ec4a50bf1) (w 0x284a1c5c031141e 0x15843e447518ae6 0x2340b4438b8716 0xe2e1c588408f4f)) (q (w 0x1b423f4c57915e5 0xeac62948078b32 0x20c61898a4e905b 0x29e2420c69d14b5) (w 0x172c48f48458696 0x199c27e864c9093 0x14a433348538cbe 0x103c4ae48898c4e))))) (q (q (q (q (w 0x157c50787c8920b 0xc4414838b107a 0xe2e5f487d48063 0x1d822e4c47d0b91) (w 0x11f43b1476188fa 0x1d9e23e87668ec7 0xe2a277c4ef17f1 0x1b8c48247c9975e)) (q (w 0x20a61cd88b08fab 0x2d2241ec69913d9 0x1a7c4a048b18d2a 0x20e634c8838920b) (w 0x86248fc3a91855 0xe6453842198746 0x22fe37288be9283 0x2608780090225))) (q (q (w 0x43e2fb86810bf5 0x2ce2089c349123d 0x15e425f45f78b0a 0x5c57a45fb8aea) (w 0x257657b8884923f 0x227a3a9c0310ea5 0x1dac3c749bb8b56 0x27b627486d28ed7)) (q (w 0x27e629f811b0aad 0xde2507c52f0b8d 0x57a509c3b90776 0xea45c24a5b824e) (w 0x12fc2bb854c94e3 0x2bce01887010ea6 0x2bd6094834106f9 0x2bde2c289e10a99)))) (q (q (q (w 0x2ce609d81350f39 0x1afa5a4c5990da9 0x7845be4b8587ce 0xbc41668c3c96fb) (w 0x6f449d819b033a 0xde402381309277 0x7fc0dd4bab86f6 0x240648086de975f)) (q (w 0x243a3afc75f0935 0x2ede01885b30b6e 0x3236bc33b0dad 0x5825f3c52b0a3e) (w 0x295a5f4c121039a 0xc441d4a578062 0x1bc601886f09077 0x1bd2002c0310009))) (q (q (w 0xc44c646f58062 0x1c060188700931b 0x176237bc0310ded 0xc439d45d98062) (w 0x1cf6018873c8e77 0x1bea39bc0310e6d 0xc437e46fb8062 0xa7e018829e8dfb)) (q (w 0x243a565c0311595 0xc459f490f8062 0xfde01883f6967f 0x292a56dc03115b5) (w 0xc45bc4a4b8062 0x2fe60188c2e96f3 0x2f2a41bc031106d 0xc461b4bcb8062))))))))) (q (q (q (q (q (q (q (q (w 0x2f262158bc88063 0x30ae03b825d0525 0x1cc62ec873104a9 0x243a617c5d90e75) (w 0x22ea61bc76d0606 0x193433048bb8b96 0xe4c12b82ae987b 0x311e33f868b0d5e)) (q (w 0x312616582bf0cc1 0x1c1603786f10e09 0x314611985d90e4d 0x5c00680130f39) (w 0x1c0425f4c5391aa 0x166c2c98c3a98af 0x115c20f8b3e98b7 0xd243cd4c5d88a6))) (q (q (w 0x269a62fc36914f6 0x199a630c2510866 0x27b2631c52f0c42 0xbc14649ed89ce) (w 0xb3c0d04c658526 0x8944f34c6785a2 0x2a9a634c10f13cf 0x946284c6b873a)) (q (w 0x269a628c35906b6 0x2fe4487892d05be 0xfb41ee85850aee 0x4be37a812e98db) (w 0x17e2637c39b13c9 0x31c634d82610952 0x2a8a31fc2db0c7d 0x28da551c109073a)))) (q (q (q (w 0x1a746104c7387c2 0xce4093837a9843 0x184c297865c98eb 0x1a7445d4c778c22) (w 0xa0425785d298f3 0x184430985f50be6 0x12bc0874c7b8c2a 0x19d42e885cf0502)) (q (w 0x1854308861318f6 0x173c33a85f298f7 0x239432e84b50962 0x184c63d88690c06) (w 0x31f622f86150c22 0x17ca63fc493021d 0x185430985f500ba 0x1d943ae849a9903))) (q (q (w 0x32162ff88e49907 0x321e30088690656 0x237263ecc7d11ba 0x93c4d34c898bfe) (w 0x323607c815e9917 0x243a647c38f1125 0x2e7c1c84c918c3a 0x2e7c1c74c93871e)) (q (w 0x314a5cfc34515e2 0x49c5d94c958b56 0x2d605a8154992f 0x1334156826b0652) (w 0x1640e0415598fa 0x207c100815500ae 0x325c249810f0b72 0x185459388cb1126))))) (q (q (q (q (w 0x184c63e8c8711ba 0x131c26684d11876 0x97c30188689933 0x239464c869d0bea) (w 0x2374309861518ee 0x2c9c4658c95190e 0x131c26684d10c2a 0x31de3098c8711ba)) (q (w 0x224a3afc7010ebd 0x43c34e8493192e 0x185459388cb0bea 0x30ec64388dd0c26) (w 0x326626384cd09a2 0x91c2438bcf06d5 0x9ac00385d10b9e 0xa9c33a86850d3a))) (q (q (w 0x11942318611055a 0x185459388cb18ee 0x326464388dd0c26 0x280c11585d09937) (w 0xe4443f83370cfa 0x18445d9811515e2 0x17cc2498b271196 0x320413586150c26)) (q (w 0x11941568c991936 0x321c46e8c7d18ee 0x131c26684d11876 0xdf43388bac88cb) (w 0x124c44981271933 0x17d42f9824904be 0x184c30a8b271196 0x119c13081549937)))) (q (q (q (w 0x326c34e85b9103e 0x13342688c3b08ca 0x2c9c4658c77098e 0x321c46e86130c2a) (w 0x43c25280b482ab 0xab42dc881f02aa 0x326c34e832908ce 0x232c63b8c7d08ca)) (q (w 0x23743098615164e 0x13342688c3b190e 0x31ec46e40b5898e 0xec2e74155990e) (w 0x184415384658ba2 0xe8453644678c2a 0x3204249826b1766 0x19d433e85f50be6))) (q (q (w 0xcac59388cb08ce 0x2d41a88c7d055a 0x184c30a8c8711ba 0x180c0aa886888cf) (w 0x19ca0aac46711ca 0x4140b444678a7e 0x232c2dc881e94db 0x1a745788145027a)) (q (w 0x2d464388dd18fa 0x155a63bc15510fe 0xca44898539145a 0x17cc640849304d6) (w 0x207c0fc82ad0bea 0x184c26686150b72 0x31f464388dd18ee 0x158464a4a2d816a)))))) (q (q (q (q (q (w 0x2d426384cd09a2 0x184c2fa869b1196 0x131e64388dd0c2a 0x17c42508a2d1195) (w 0x131e64388dd098e 0x13361e98a5914a1 0x291c2b986d511d1 0x13341b580e90a9e)) (q (w 0x23dc46588010a72 0x185c33a86850d36 0x17cc1d38611055a 0x1854309815510fe) (w 0x131c64388dd016a 0x55625088ca816b 0x115440f81c51351 0x109c2dc805900ae))) (q (q (w 0x1a6c449826b1196 0x18542f9810f0d3a 0x2d430988a505f2 0x325c3f044c7855a) (w 0x1a6c44988cb0ac2 0x9fa266c4930d3a 0x3dc03585510052 0x16dc2d984bf0e02)) (q (w 0x2ecc57b811b024a 0x181c2b087e10a72 0x55424986a31172 0x131c26685f50492) (w 0x14d432e86e111d2 0xbe430a86110c26 0xa9c198833310d2 0x287a0aac0b5055a)))) (q (q (q (w 0x131c0aa88d50942 0xa9e27a8c5682ab 0x232a156c6711305 0x1742198c5ab164e) (w 0xcce30a86110476 0x131e0938adf1759 0x1152266c5610fc1 0x17c621584d1839a)) (q (w 0x3220aacc7b02a9 0x29bc5404a1f8146 0x1efc19688e50dde 0x184430b88d503ce) (w 0x55446e80b5114a 0x2a060aa8c88945b 0x29c447483e310fd 0x78440087e11692))) (q (q (w 0xcb43df8a7183b6 0xf4c5168a8111ca 0x185c2138c0d08aa 0x2d445282f90c22) (w 0x29c2516c6850cea 0x1a1433a86110c2e 0xcb46424a7187a6 0x55446e8a818f7e)) (q (w 0xbe4538845495bf 0x2352538c0b5114a 0x232c5388c778b56 0xbe456f84510d3e) (w 0x28b444980b5114a 0x2b7e09e838c94e3 0x7845404c7b8746 0x31ec3f0815511ba))))) (q (q (q (q (w 0x2d4452842b103e 0x229417c8457083a 0x2d2463b481f816a 0xf841f1880111d2) (w 0x20061e986110c2e 0x207c400833310fd 0x224c34f88cb14e2 0x19d405a88a5145a)) (q (w 0x207e2b9854c9003 0x14e42e787510da9 0xf4c1f188e90d2a 0x224e30a86110c2e) (w 0xd6419b8339191d 0x2352516c22b050e 0x254c61c80f9099a 0x174c34a848711d2))) (q (q (w 0x114420e8a2d0ba2 0xbe430a86111126 0x133605a88a51002 0x3e446a855d0fc1) (w 0x121c47489711872 0x28b42e885d30d2a 0x18543088451083a 0x157605a88a505f2)) (q (w 0x154c07c855f0fc1 0x173c36a84870ae6 0xf4c1f188e90d2a 0x185c26688cb0aba) (w 0x229440086150c22 0x1a6419944cd816a 0x13342aec87f0667 0xf541ef873c899b)))) (q (q (q (w 0x20061f18c0c8c2f 0x21fa449c5330cb9 0x254c2e880f90d32 0x28b624386150c22) (w 0x2372538c3e7121d 0x133443481550c02 0x2a0608a8396899b 0x79422a4c77883a)) (q (w 0x31f6392873698f7 0x320635285770d75 0x321633a868506d1 0x1742643c0e90ad1) (w 0x133430a86110502 0x323e14085d29913 0x15844658a2d0fc1 0x21a41408c8f0ab6))) (q (q (w 0x55446e86110c02 0x30e2140c8d5099a 0x1a5424388e907c6 0xccc6448c8f10fe) (w 0x1334308860110d2 0x2294140815511ba 0x8ac1b040b5816a 0xa0620e8ade82ab)) (q (w 0x133607a80eb16f1 0x197a516ca4b0e6d 0x239405a86110c26 0x1efc0f18afc9873) (w 0x2d433085090a66 0x2e7a644c6110c26 0x322446a4b9f8732 0x229437188e90dce))))))) (q (q (q (q (q (q (w 0x46410d48a591ca 0xcfc1bc421b8246 0x1f844528c389913 0x1ad42268b80914b) (w 0x30e637d878c9703 0x184c5c0841b11a9 0x229447280b50c22 0x2d430886130cbe)) (q (w 0xcc446e441b91ca 0x21a430a86130c02 0x106c47486e111aa 0x1844309865f11ca) (w 0x1572198c8e5016a 0x15422aec16301f2 0x26340188b819336 0xccc43f85790bf6))) (q (q (w 0x15743df806900c6 0x198445c86070a66 0x16b43088613016a 0x198428485c30ace) (w 0x184c37088d503ca 0x23a447280b50c22 0x229420d83310cbe 0x2d4308861311ca)) (q (w 0x108459a40b58fc2 0x1cdc12686f68663 0x21a430180b4849b 0x157618484508837) (w 0x181e08d81250e01 0x184c2ff8b2711b9 0x121c4a946138c2a 0x21a61cf84708f7f)))) (q (q (q (w 0x3262452ca4b06f5 0x22e609380450086 0x1cb2472c5310b8d 0x107422948e98dfa) (w 0x23a64748254964f 0x323e21484210e75 0x26ba434c44110d1 0x3e464d89530cea)) (q (w 0xccc43f86131196 0x185430885ff11ba 0x2d605a841b0fc2 0x2fc2199c53915ed) (w 0x198a20dc6e50b32 0x158446a46118a6a 0x15fc5334613816a 0x4b609686f68aff))) (q (q (w 0x11444d3827306b1 0x1856002870e84e7 0x109c64547e19756 0x23561a68a3090ff) (w 0x26f246ec1e717f9 0x232a4d7cc730ce2 0x184c05a85ab0abe 0x19c092815e816b)) (q (w 0x1c0424c85568c27 0xeec22848cb8c0e 0x201a518c735077e 0x1632403c6e1082a) (w 0x1afa3b9c7470ee6 0x299e2bb86a58d4a 0x30c24bac04b12e9 0xefc39a4bf18812))))) (q (q (q (q (w 0x1e343538824877f 0x209635386bc8e6b 0x2062618c5b70e89 0x1b7a64ac1f3041a) (w 0x843a94c99884e 0x13dc010899a9937 0x58a64ec55702be 0x5bc0dc4c9f8042)) (q (w 0x136c2b48c9c9943 0x328e29c854f0aa2 0x17a648085e906fd 0x228a652c6b906c1) (w 0x18243078ca79706 0xfd414f874c9953 0x14c400680a0853f 0xb4431686ad0a2e))) (q (q (w 0x1a5436885c70342 0x1b942cc841b081e 0x2aa220dc0b5041a 0xf64412474d873a) (w 0x10243728472904b 0x32b613485f89957 0x10ec21f8225055d 0x32be05a83910726)) (q (w 0x32c6307860d0ce5 0x32ce1d382111955 0x32d630489b711cd 0x172202fc0a500bd) (w 0x103c44245c98e92 0x15dc3b24cb78fe2 0x18842e94cb98b0a 0x69c0d283c09977)))) (q (q (q (w 0x154426d8752834b 0xe9c1b341a78a9e 0xe9c5288366997b 0xf4c0aa8a9894a3) (w 0x1f9a54cc621127e 0x1b8c44f4cbf83f6 0xd46164cc18dc2 0x35e09480d6985b)) (q (w 0x122c661c7590e4d 0x2e4e02b8b92998b 0x19ca663c6870b9d 0x4a456946db8db6) (w 0x3326317824695a7 0x114a24dc24f0935 0x307a0c3c189030e 0x62643d890b0d2a))) (q (q (w 0x2442157c0b5055d 0x2d43eb4911816a 0x26ae05a89aa8faf 0x100a4e0c0b51381) (w 0x2d44f94403816a 0x264605a899093e7 0x102a4f8c0b513e1 0x2d4281440b816a)) (q (w 0x297605a8a5c8a07 0x250252fc0b514bd 0x2d44ac4941816a 0x2ad605a8ab492b3) (w 0x265255dc0b51575 0x2d45504995816a 0x3605a800c9543 0x26ca4abc0b512ad)))))) (q (q (q (q (q (w 0x2d400949b3816a 0x5e05a80168027 0x290a591c0b51645 0x2d45aa4a43816a) (w 0x2cde05a8b3696ab 0xfea534c0b514d1 0x2d445f43fb816a 0x24ce05a8932917f)) (q (w 0x2d1a4cbc0b5132d 0x2d45f34b47816a 0x24ee05a893a97cf 0x247a10fc0b5043d) (w 0x2d4634491f816a 0x279e05a89e698d3 0x170a05ac0b5188d 0x1a9c5814c4789ae))) (q (q (w 0x1f6c10087c69607 0x1b9c4a04915922a 0x3336006879e9997 0xe341c88b930381) (w 0x2e4e1a2813d0882 0x1cea667c14d0719 0x1bec1f94cd18846 0x3400b878887e7)) (q (w 0xc6c3218a6a99a7 0x5c3bf4a6b84ca 0x5c009879499ab 0x7cc4014cd7801a) (w 0x7cc3d14cd9914e 0x21a2571cae303fa 0x83449c4cdb8656 0xce46224939880e)))) (q (q (q (w 0x2e3a66fc03119bb 0x1f9a670c23b0d32 0x338e64a87fb0402 0x1f6c0798a830ff5) (w 0x95c4f84a8381d2 0x5c0098ccc99cb 0x8dc31285d0999b 0x89c1118c2699cf)) (q (w 0x8dc31285d2984f 0x24cc221847099d3 0x33ae1108bf313e2 0x1a3c30c8b6506dd) (w 0x11a25b2c5d50ba6 0x33be4888ced9266 0x1de2678c3fd1265 0x11c2679c00d002e))) (q (q (w 0x7e44974cf59266 0x87c11b8294925f 0x8844994cf78756 0x10ec4994cf99956) (w 0x230a67dc47308da 0x33ec1fe8abb1266 0x24c633a89309187 0x33f643780f90fa1)) (q (w 0x33fe3e380f91019 0xf266fc53919bd 0x19ac1ac4d018122 0x341639e87629a07) (w 0x3356006801319a9 0xd6462882b308a1 0xf541ef873a98a3 0x1f6c07c88789a0f))))) (q (q (q (q (w 0x340e68186be9a13 0xdb2685c1e10f45 0xa42686c2270446 0x3e44404d0f84b2) (w 0x3ec3e74d118fc6 0x2d7a689c9c50f8a 0x32fc3fd4d158156 0x8ec5fd496992d2)) (q (w 0x253268bc699197f 0x4143ce494d8282 0xc841574d1981fe 0x34761478d1b862a) (w 0xaba68fc1271945 0x67404a8d2182de 0x2042691c4030342 0x203a692c1f5041a))) (q (q (w 0x30cc4504d278402 0x1a6411d8c6e9a53 0x111c22282ae98df 0x21a667888689a57) (w 0x1b52676c16f19d9 0x4c00c4cf198ce 0x1b4a696c00d002e 0x302443c4d2f858e)) (q (w 0x291652287d09a63 0x2e3a49dc16d1275 0x42c3cd4b8f8476 0x12ea699c7c50206) (w 0x5b427284c300f6 0x13bc633819b0c62 0xd343cf44e58ba6 0x34de01481a69a6b)))) (q (q (q (w 0x334a679c01319e5 0x10ec1574cd38026 0x34e61a28c208877 0x34ee21182ff08a9) (w 0x34f62018a7d055d 0x1a3c43a4d3f85aa 0xb7412a4d419842 0x351643a87949a87)) (q (w 0x351e0df80550379 0x351a677c16f19dd 0x6726a3ccef1222 0x2740064d4999de) (w 0xabc634879f0c8e 0x6740b7817102da 0x28204ec82b0342 0x66423484ed0652))) (q (q (w 0x13b667789111a92 0x2152634cd271119 0x333a677c223163e 0x106c6894ccf84ba) (w 0x352643c8d2781d2 0x1b94100886919f5 0x24e6373893890d3 0x8ec11089330529)) (q (w 0x4d609a893a9a97 0x11cc49dc31d1221 0x24cc55a482d905a 0x10ea6a6c40d07fa) (w 0x2d5c67c443b887e 0x5343ce4d4f8d2e 0x3dc3804d51828e 0xc4c54d4d5381da)))))))) (q (q (q (q (q (q (q (w 0x351254dc08b0152 0x18e436f4d45890a 0x4d600a81349aab 0x22326abc44712c5) (w 0x295445d4d319a62 0x5a245dc69d1866 0x356607480fb12d2 0x11426adcc8f1259)) (q (w 0x171a6aec6df0c7e 0xaba6afc6e10a3a 0x33b24e8cd2b13a2 0x1b844544ced8816) (w 0x2c1c2284d618dce 0x359669581bc9ac7 0x111c695840319e1 0x1a1c33c868f072e))) (q (q (w 0x29542238bc699e3 0x331a5e3c8750bea 0x359e0bf86210d2a 0x208c4868d6119b5) (w 0x350266dc5bf11d6 0x11144ac495f92be 0x35ae28c864c9ad3 0xd6c6b6c2b90465)) (q (w 0x25a41d587a69adf 0x1f926b8c561113e 0x35c43ed87d31a4e 0x349e1a880fb01d2) (w 0x33ec52e83110815 0x33ee52a85f494bb 0x1f6a6b8c4ef0079 0x29526b9c7fb01e6)))) (q (q (q (w 0x308447e838d05e6 0xfca610c25f1a82 0x2dfc4f84d41857a 0x1dce26d877296ff) (w 0x2dfa5aecb5d1065 0x8dc5034b7f868a 0xbb417581be9aeb 0x23bc4a384ec9aef)) (q (w 0x190c2fa4947880e 0x5b4627836a9af3 0x198a627c3490206 0x265436583150c8a) (w 0x1ce0398aee9af7 0xaba577c6e102fd 0xb940e04d7d8c5e 0x360650382ae9aff))) (q (q (w 0x360267cc21119f1 0xb8c4ca8839150e 0x23441cc291052a 0x27cc1b34d818476) (w 0x18cc2fa4d83820e 0x25ac41c4d858dbe 0xba408748398476 0x3626025875e9b0f)) (q (w 0x343a6c5c0f312a5 0xc7c0394d0f80f6 0x324630d8c9080e7 0x11fa6c6c5ab0fb5) (w 0x2e3e6868b8f17da 0x363e3c481030fe1 0x36462c88597002d 0x364e3f7840f10e1))))) (q (q (q (q (w 0x1c126cac2df0dbd 0x121c5b24d978086 0x83452e4b658a9a 0x35ee28e8d7a94bb) (w 0x301c04180770909 0x366611d81131072 0x366e311848d0ba5 0x33326cec5890ff5)) (q (w 0x358a6cfc58f0b2a 0x15846884d638852 0x368e24785d29b43 0x123c6b88da5847a) (w 0xa44b84d71847a 0x19d434085d49b4f 0xdf427b8d889b53 0x12026c4c5390aae))) (q (q (w 0xb8c137405b80b6 0x36ae124837c84df 0x36b618e84631a8d 0x36be2c28577121d) (w 0x11044b18ced0379 0x187a676c39f041a 0xc843304c399872 0x78c28985c29b63)) (q (w 0x36d622383969b67 0x29726dbc25f1176 0x7340ae4a5d873e 0x88c112828c9b73) (w 0x36f625982929b77 0x125624c849518ad 0x154262bc253185d 0x36fe1ae81a70052)))) (q (q (q (w 0x30ae4a6845f1855 0x8142078dad19ed 0x79c185845499ef 0x370605580cc9b5b) (w 0xd6c1ae83df0465 0x31f663e82329b87 0x37162a887730a9d 0x1dca6dbc69d1b6d)) (q (w 0x16fc2b147738b6e 0xe8c09e8d589b8f 0x107c6684d598346 0xff44888cf499a3) (w 0x20b60fc882d081a 0x301a67ac5050381 0x372634a8aef0d0e 0x2e1c6e482370169))) (q (q (w 0x68205ac6950c42 0x35e41574b8787a6 0x34ac1cb868f0696 0x14a448f4dcb8d3a) (w 0x10646b386ad0a3a 0xd8220ccaef1b92 0xd82577c9711a6e 0xae414f4d37803e)) (q (w 0x2fea6e7c3b91b9b 0x36e26e8c22b090e 0x24442364db98242 0x11cc49d846c9ba7) (w 0x1ed4488493b8402 0x27523daccab08da 0x354c2fd49d583c6 0x37560f18bd49957)))))) (q (q (q (q (q (w 0xdf44f5827502bd 0x3e46ebc1270672 0x374e1008dd29bb3 0x376e24f8641021d) (w 0x32a6eeca79055d 0x22c4184ddf8592 0x37862d588d69063 0x19926f1c5ab10f1)) (q (w 0x190432e4de58c82 0x11bc53c8b549bcf 0x11cc609843a9bd3 0x2145364c1388da) (w 0x29b603c8168810b 0x17526f5c2e3021d 0x332634a85cf1992 0x37b624782450ba9))) (q (q (w 0x247a6f7c0590bf1 0x29fc32f86ad0c82 0x123401d840d064a 0x172c31085d10b9e) (w 0x1f3430187e30d2a 0x37c62dc87c68077 0x255a6e3c5551b8d 0xa1c1888bfb0ea2)) (q (w 0xd6a143c69508de 0xa1c1e9840f1a26 0x1f1c4888dc7122a 0x14e448e83390b72) (w 0x172c6ba82710f96 0x1d463ee83510076 0x24563e5893b1be1 0x1f6c48a8d4d1be1)))) (q (q (q (w 0xec3e587510b56 0x218a01dc3510fba 0x306448f47518ac2 0x173c3568b55091a) (w 0x29fc45889158ba2 0x306634a85cb0c42 0x16ac60c85611085 0x190c4b74c198076)) (q (w 0x301e34a8c069a9b 0x35326e3c2230452 0x37ce55d8d4d96aa 0x30666e38c1907fa) (w 0x1d426fac56111ad 0x1d462d58df50c06 0x200a60ccc190076 0x17526fbc7ed0c06))) (q (q (w 0x24aa6fcc48702aa 0xeac046896b105a 0xec60c85ab0b72 0x25ac49982929257) (w 0x22c434389149833 0x2456310869514fe 0x1ff45d289bd11a1 0x24541fe840f16aa)) (q (w 0x219430188df0c42 0x16e440d4dfb908e 0x211c6fd83ab105a 0xee01d85391256) (w 0x2452495c08d12d5 0x180c3f1496b9b8e 0x215a6ffc7cd1bfb 0x2082700c8810c06))))) (q (q (q (q (w 0x235c6e98e038b72 0x38162e58c4d074e 0x218c6e985b91015 0xe9c2d58e050c06) (w 0xe9c5ab85cb189a 0x25ac34a8dff1c02 0x37cc700496b8076 0x25ac1fe84091056)) (q (w 0x16e4406496b8076 0x1f3c1d5882d1be7 0x24cc4f3828c9c0b 0x172c110823b1aea) (w 0x9c470289291c0f 0x1f2c1d5892a9c0b 0x382401d8e049c13 0x245446f496b92d6))) (q (q (w 0x2342702c8470c06 0x219467c8e0b8b56 0x21ec1d384091c0a 0xec4b587dd108e) (w 0x10ec09b87d68077 0x37843018b9092d7 0x383637186e519f3 0x383e37286e31bc1)) (q (w 0x3846432860311bd 0x3632706ce0d0075 0x2f7a709c03b0dca 0x33dc68c4bdf891e) (w 0x8142d5881909da 0x33de2dc83ab0dca 0x36fc1ad818301ad 0xce429c80fb0a9e)))) (q (q (q (w 0x35c2d587fa81af 0x14e419c8c4519ee 0x25ac3ce40d78dca 0x16ac1d5888d1856) (w 0x1b940468bdf01ae 0x378c2e58d750d2a 0x384c1d58e070dca 0x3834704803b0716)) (q (w 0xa4c0468d8c81af 0x118c1fe846113ce 0x383470580d7081a 0x234a01dc03b0dca) (w 0x3a450440d78b56 0x1b543438cc88307 0x153c2a88573090e 0x41634a80e9020a))) (q (q (w 0x11863e589150fc5 0x25ae413891510d5 0xeac41689151c05 0x383c230896b1c12) (w 0x118601d86010bfe 0xce451b89350f89 0x1f6a49ac3d3123a 0x24cc3108ba5146a)) (q (w 0x1f2c3e687e30f8a 0x3064177865e92d7 0x30ae6318862946b 0x23460c82ef12dd) (w 0x25be5aa85ab1856 0x25bc435882d1c05 0x209a416c3fd1576 0x24d44b5882d1256))))))) (q (q (q (q (q (q (w 0x1804230840f07fa 0x28d2416c03b0bfe 0x242c0468abb1266 0x20ac42b87111102) (w 0xff435a882d0f9e 0x17fc30084610812 0x26f446b47118076 0x1b8c37288031102)) (q (w 0x103c20485ff0e22 0xee01d853908c2 0x29fc2b986871361 0x118634a8621127e) (w 0x33d2388c2e91081 0x127c2fc85f3070a 0x242e67d85f8905b 0x377249ac9cf1b0d))) (q (q (w 0x25ae34e839704ca 0x69a434c39f10d1 0x22520d3cbef067a 0x235a4b7c82f122a) (w 0x371c42849b1922a 0x220251ac603139f 0x306651a8603122a 0x26c420d89151bed)) (q (w 0x332651a860304e2 0x24524b7cdd912dd 0x20b45af4cf7946a 0x1c444ab85950b1e) (w 0x8042208c1308de 0x1a7441086950b96 0x16ac4d8896f19ee 0x18043018e050b72)))) (q (q (q (w 0x12d42ea482d946a 0x33242cc83650b8e 0x374c10086971006 0x180470285cb189a) (w 0x25be51a86031362 0xcd42ca858f1a29 0x287a173c2e712ae 0x43c2ca833516d6)) (q (w 0x13c02c894b126a 0x37c3c084a7094a 0x60417381bf0382 0x37b4488846f12de) (w 0x20842e58c4d0402 0x18041388e0519ee 0x16e44168c190d2e 0x180c51a85ab1362))) (q (q (w 0x129e34a8bfa85cf 0x20b643d8d4d1101 0x9942e384b10bf1 0x119444a86cb0d3a) (w 0x1a542e588f50402 0x37ec6a6882111ae 0xff420683d30a72 0x20b420485b91576)) (q (w 0xff42048abb0b56 0x180c3008a3505ce 0x110440c42e784e2 0x254c64f8752905b) (w 0x25be092811b126b 0x14e449a85870a9d 0x313421d8ba08b0f 0xe6458e83451bda))))) (q (q (q (q (w 0x384442c85cb0d3a 0x381c47649b18d2e 0x35b447a4a1f874a 0x3e46a44b6b93d6) (w 0x1c845b54ba182ae 0x2fe437d89530912 0x31d415c8433085e 0x344444088f513d6)) (q (w 0x21a449d8895074a 0x21ac45e88d71042 0xb9c0ab891511c6 0x16cc2db85ab0b72) (w 0x30665ff887c9827 0x1f2468f860f0c1a 0x2bac4ab4c9f8a72 0x804220846f0e22))) (q (q (w 0x218c42c880b0d2a 0x244414347119c22 0x22342e5893b1aea 0xa1e476880f18d2) (w 0x574092811b0b0d 0x338c2c3c95308ee 0xa1c1cf88c3038a 0x14e45d08c9f0e22)) (q (w 0x193c2d585b905ce 0x1fb2143cc130bfe 0x328c07480f30836 0x2fca20dc86710c6) (w 0x381c46d471181d2 0x106c1d287111a3e 0x287a20dc1270f92 0x106c4d8871198de)))) (q (q (q (w 0x304c32785ff050e 0x1752143c5ab05ce 0x16ac5d086950f7e 0x2d5a20dc2290446) (w 0x209c20d8697074a 0xa1e01d82e7050e 0x37e249dcb551855 0x21944abc9530b96)) (q (w 0x26f449d886b0bfe 0x14e442b87ed0d2a 0x121c5758d669277 0x223250fc53912a6) (w 0x354440c4ba198c6 0x95c4b18c6518c6 0x327c5d0839f0876 0x2e864e285b90b56))) (q (q (w 0xa324abc95711d9 0x255c1cf825702aa 0x21a440641558d2a 0x327c0aa8d3110de) (w 0x24cc5d085b90b56 0x10341e98abb1276 0x27140ab800907fa 0xb9c20d8409081e)) (q (w 0x55601d82870812 0x3422143c6031bc1 0x55c64f82e78b56 0x12041a6838e9277) (w 0x1a7412f843f094a 0x21ec5ef88bb1866 0x255e2ff8695073e 0x55c07c8d1119fa)))))) (q (q (q (q (q (w 0x45461088d09743 0x234c64e839f0bfe 0x16ac2d9888d11ae 0x2fbc4a9854f09b6) (w 0x255c4404bf38a72 0x33e45d08bf310de 0x1b8c01d841b1276 0x347a20dc1550dca)) (q (w 0x16ac43188d31506 0x26c249dc1570f92 0x255e413886b0bfe 0x255c1d28b570e21) (w 0x106c34b82871276 0x55437286e30076 0x2a6201dc41b0812 0x190c55d41558ae6))) (q (q (w 0x22c45aa42878cbe 0x1ab43208ae48837 0xafc4f68a7f0cbe 0x174423285cf058e) (w 0x228434a86210b96 0x9c43018601114e 0x1f4c2b089ba8e23 0x3744493493b8076)) (q (w 0x3e450f495792a6 0x26c601d88711276 0xbcc651834d1501 0x2f7c34e84a50902) (w 0x28cc6198c791176 0x327c4508695110a 0x3e44d888a70bfe 0x20cc45188991276)))) (q (q (q (w 0xec388885b10e2 0x24ee24689a08e23 0x19724d0c5191bc9 0xabc57286430a32) (w 0x20cc53f88b10d5a 0x12b46f549b18c42 0x2654321865d0cbe 0x31342e7848d1362)) (q (w 0x20cc30088a10b96 0x34724d8c6210d2e 0x197c3338b0f096e 0x29fc4ca8401062a) (w 0x8ec65d85d10d0e 0x20cc31089b110b6 0x12de38886970076 0xabc4f386470be9))) (q (q (w 0x19fc35686af15ca 0x24a46c046479066 0x26c642d88330fa6 0x32fc243881f0da1) (w 0x268c50386470d2e 0x2fc2323c5cb0476 0x121c4d8864717ee 0x17fc42d88a1197e)) (q (w 0x1a5c25b88a70c06 0x12de01d85390e22 0x3302323c1151b11 0x349a388c4b70b56) (w 0x3e407e80ef0c8e 0x191e2dc833912ae 0xe5c4f6c1151765 0x1294179877d069a))))) (q (q (q (q (w 0x31e445d869d0926 0x191c4428a331866 0x2f7c44c86ef0b7e 0x180c42d85ff1142) (w 0x21c434a8711114e 0x191e25b803b0d6a 0xec3018711114d 0x28ce0ab8562943f)) (q (w 0x3dc1b783371b11 0x49c4a980e901da 0x121c3648c6f110a 0x26c42e58cbf0ba2) (w 0x229c2ff88a10476 0x1a5c50f885b0e22 0xec44c84b70c8e 0x12de695896a8077))) (q (q (w 0x293a323c629055d 0x19045f147118636 0x25ae171865e9133 0x25aa422c845055d) (w 0x75c3fd496b85de 0x119415f85d09363 0x293e09e8396943f 0x2a0635685930da9)) (q (w 0x1a1c3578b41055d 0x2a6628d80c89507 0x341a587cd2b0fad 0x1abc6be4ba18bb2) (w 0x18bc695884497c7 0xcec48748458daa 0x1b445f186d297e7 0x9946da4be38806)))) (q (q (q (w 0x18bc6978a0697ef 0x30ae17f8d069827 0x13c2632c59917c5 0x12342cd8527012e) (w 0x8b41ac4c698c5a 0x327e0b68110993b 0x90c16481a1033e 0x2fda65fc417140e)) (q (w 0x15b42a34bf78d3a 0xd2c4d683d101ca 0x15b61a28aa28a8f 0x34e24a6c3a31299) (w 0x1b8444449ad8736 0x201e34b88069113 0x318a551c6991bd9 0x1a745a04c638dc2))) (q (q (w 0x11ee23d898c9683 0x2d623a9c4770ea5 0xe2c097498d8d36 0x62635a8188825f) (w 0x326a3afc4790ebd 0xe945bf4b5988f2 0x326e1d28d4a96ff 0x3602664c3a51a9d)) (q (w 0x21c6b84cf78752 0x230e1cf88c299f3 0x2f8a684c3a91b31 0x1a546324be38d2a) (w 0x26ae68689aa98cb 0x320a4cdc4771335 0xe845c94c8388f2 0x336e2268cda9727)))))))))) (q (q (q (q (q (w 0x2e3a4a3c3a5128d 0x18246484b8f8d32 0x125623c84949923 0x33aa550cd0d1541) (w 0x1b846bd4ceb874a 0x34660088d469a2b 0x2112276c1f309d9 0x1a0467848458d2a)) (q (w 0x2bce23d8af299e3 0x3622272ccf909c9 0x10544a14d1d8f92 0x1145ac4d278d2e) (w 0x33262048cc896b3 0x3422039c1f100e5 0x7e45c94d098d2a 0x4d607f81349727))) (q (q (w 0x34624a3c1f3128d 0x100c4224d1983e6 0x33c61148cf0908b 0x191a697c5b31b89) (w 0x100c36886d30d5e 0x34c62d887c68c8f 0x2f1a69cc5b91031 0x327a5e3c25f0d3a)) (q (w 0xb44147819f010e 0x2d2425b82c50596 0x2f1c343868f19e2 0xb460fa859904be) (w 0x2f1c201868f17ed 0x1b52168c1f505a2 0x2d262b984b78d0e 0x15cc2438cc70da9)))) (q (q (q (w 0xabc3438c4c978f 0xba44ca88b114fe 0x1abc2a34c9f8cba 0x31344ca8d2b055e) (w 0xd1434b85cb17ee 0x34ac54e89d0998f 0x5ee0bd83d099e3 0xd721e8c1710379)) (q (w 0x327c6314d47845e 0x257e5ef895e993f 0x35260ef81e50f89 0x10546a5c5ab1ae5) (w 0x353e2d588429a9b 0x1fb254cc0ab1531 0x171a6b6c7cd01e6 0x35fc4d4451f8a3e))) (q (q (w 0xdfc025875e9ae3 0x14e407b8127175a 0x14cc4184d7b95a6 0x11c24c85ea9063) (w 0x1ec23f412f825e 0x33845f68839091e 0x1f7407987fc99c3 0x35fe39889b89afb)) (q (w 0x153a6c0c2830bf1 0x2f1e29c8953178e 0x361e431860111a1 0x1f346c4c6010fb9) (w 0x366630087fc9b1b 0x21aa2b1c5550ac5 0x235a6dac5ff0c02 0x327a6e8c8630c06))))) (q (q (q (q (w 0x371c37086210a5e 0x158c01d844d076a 0x53424085f8993f 0x1a746638385028e) (w 0x202a663c5cb1546 0x209a6e3c8210c06 0x331c6e34a35946a 0x327c6da85b91c22)) (q (w 0x11342aa83b50766 0x314a64fca350076 0x172c34a88991276 0x1fec4b481a0998f) (w 0x16e42d5887901f6 0x153423085730dc2 0xb1c164895301d2 0x327c29c839d08ca))) (q (q (w 0x172c2e784871736 0x312a6e9c6210d2a 0x1982625c6210d2a 0x17cc13389bf095a) (w 0x1abc15786431af2 0x31341b18c4b0cfe 0x173c2438dd3075a 0x113429c85cb1736)) (q (w 0x188434a8a350076 0x16ac2b08d8684cf 0x254a133c267193e 0xeb607d83e11bf2) (w 0x99e1338751193d 0x219c3a8c60311c5 0x21643018894937f 0x26545418c4a993f)))) (q (q (q (w 0x1a542e78487189a 0x172c5a0869d0c42 0x19fc3568cc69507 0x2e6c1638c4b0b56) (w 0x1a542e585cf090e 0x331a6e9c5390c42 0x1fec20a8a811262 0x16ac4468427030e)) (q (w 0x254c074854d04ce 0x119454185cf090e 0x188434a85cb1ba6 0x331e29c803b146a) (w 0x374e340868f0721 0x331e66385ab1b0d 0x172c5cd82c708c9 0x324c0df880e9bbb))) (q (w 0x107421581c5078a 0x3034340868f055e 0x1934282845108ae 0xbe450f82c105d2) (w 0x37742978c630cba 0x1b843108695146a 0x3c587a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(4,98966516727957),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,515044718053547161499015979150),(24,1842008535035191302),(25,66800826099900788803485832),(29,16979255360),(41,1108012517093875847),(45,609126650177158998776142250116),(47,59847953106111429574983815),(57,6383334645262242160775),(63,6789194545579271790725),(66,6789122481387425939589),(78,21102883240471624360655108401191656073327761473588),(87,1491011),(90,5132046384833002920029427326009494),(107,15033262167),(130,5132033994248570423193572941668434),(135,130857387475110),(137,99517144965267),(150,119989097627488584571437060),(151,18278974272894313203375646855651278852),(154,8117288055794293743763),(156,689133764974657566),(159,7932928714643804045462),(161,968375085894385718),(170,77380587593312832791683092),(185,67),(186,1126020867819806867),(189,75565944255605904046964895),(190,981889732597473426),(191,1153060609606951132),(193,13221666898),(195,418870503634346005),(196,9334935305787561263156),(210,36874451373274902995132439),(211,3025504746907505836036),(263,72846082459332233862955144),(268,6752269527285920596103),(269,17613609726801645458219823203952549892),(270,1108012517094113415),(271,477901681466873220910678270105),(272,106115422920873),(281,1315075283132653572),(291,810742502202318980),(294,17613609726801645310645872814238875652),(298,10847144907794660253702),(307,139100637429847),(309,819750800968704134),(310,1035923583082487942),(311,1035927981732978822),(313,19647332235249081842548777),(320,6789226069127060463679),(323,5192923329041194566371423450169506),(335,307041168638452088749129302044),(339,262470492148156797232764469252),(342,45634095079462),(343,102266259734690),(360,23112715657918581396593549429527115306308895703190),(371,1008905282778750997),(408,7382507579),(409,68727664730189),(417,15089697890763104739346),(435,846777897163456660),(440,828761848849604741),(451,130618134431408136),(453,548888),(454,855785096552431766),(458,9076653869361651949718),(470,9003028969319165239325),(478,9076766473647597731975),(479,14905252968024146075666),(482,626470505960920315172754882625),(486,9076897086833086128283),(487,563017031214342189),(488,8080529676185585819798),(505,262462633392378466706752110620),(507,307041168527758110209454997532),(509,77378373727300121617735825),(513,1139514621251829917),(517,869298643609600157),(524,5192923329040788688461655579107484),(525,77380587593311189900599458),(541,869299743725289634),(560,1153060609002537042),(562,9003074081739215569064),(563,549493036447842323),(570,80273342496835),(573,3911083585281550499844),(575,887298196832829572),(576,896305396087570564),(577,950348591616016516),(578,124804368744580),(581,178125984538628),(586,262474421489161483201370275844),(589,98530332310453589293457414),(595,139103724667044),(597,1035945575865442438),(603,9335151509363719110844),(607,15053020595190753755202),(609,923326993851793540),(611,391851654649405465),(612,932334193106534532),(614,144296838723706290810587421937615168020501),(615,986377388634980484),(616,292768063861022745),(617,119860593524899),(626,2810220602644888903268713444584976891757437076),(630,32071438946930506450836585105069342852),(631,138554573168781),(641,68009604521225754697244822),(645,123314603042287727034376258),(655,9445746396615620690065),(662,72845344589573134576918664),(675,5071206585475893846501901630660791),(686,508942496182009897),(689,15033630807),(692,745492),(694,100617461899397),(695,15839297573),(703,563003284902903825),(707,391830761713639444),(720,138553499295900),(721,4219246330294658346999938901147780),(740,32040297801484556246286402),(745,15839297700),(748,1823994134176776196),(756,463909798443147286),(760,35737349382169),(763,8389271629),(765,15053020599040051101762),(766,67074706038837),(771,15089828501747556081668),(776,77380144857966263972266129),(777,391835709247488007),(778,1256540581128093700),(779,15089914069593136472110),(783,1639371844329504812),(792,1135039063399170220),(799,13503521126143398363185),(803,633901773675301922482066571421),(804,131957436235982),(805,131957436039342),(806,131407076245678),(850,68725651497020),(857,138555311210682),(864,68726725247036),(870,292768064666312729),(873,1153060608667254972),(875,32989308690457),(877,53881573204018),(888,1751936540138848260),(889,7010483411371720622227),(890,1769950938648330244),(891,1787965337157812228),(892,9445602263833815408807),(893,1751958533056086060),(894,1769972931565568044),(895,3318039),(896,1842008532686258180),(897,7748447747163028619411),(898,19948751844240868136501252),(899,3318025),(900,3186967),(902,3252503),(904,72845455265533977341075592),(905,3350807),(910,3318049),(911,3350817),(913,3219749),(914,3252517),(916,3350821),(917,3186983),(919,3252519),(920,252559716987521837668862312452),(921,14757656497436332810258),(922,117270416693082401068769324),(923,1783483730447679532),(924,14352044320389790793794),(925,1819512527466643500),(926,1842030525603495980),(930,14499618272979467206722),(931,14794766178158820032578),(932,14942340130748496445506),(934,8523251546600475140246),(936,16107003945),(937,342311506039324676),(938,3219781),(939,3252549),(940,3318085),(942,3252551),(943,3763487110841554223108),(944,26643054691),(945,27381252195),(946,14610298737421724516418),(947,26374619235),(948,3252585),(949,2990417),(950,277330608654923736974124138512),(951,80273342496875),(953,2515281263158786803708347793555484),(954,12950091770787864870978),(956,756685010740740136),(958,864771401797632064),(959,1134987379439861884),(960,1080944183911415920),(961,963850593599782998),(964,819735405523927094),(970,1035908187637710950),(972,15053047628335000698926),(973,684627416702812184),(974,1008886589873487968),(975,810728206269186100),(979,6789163015433339715732),(980,657604719426961424),(985,562985691710398496),(986,42540427871878387091561147708734701727),(991,13221158932),(996,5839020087),(1002,1139543210634780829),(1003,8523251547150365327510),(1008,14290539747242876090180290210366013444),(1012,62128917159968),(1019,1134992872366907445),(1024,562985691240636464),(1027,9335178533710127866013),(1034,711649014467035166),(1039,14831730756),(1042,68726725025851),(1044,9334876759545986842757),(1046,8265010644765603790878),(1048,8892118866382264983697),(1050,562980193548083220),(1051,2150098844208105591415719610859524),(1052,1139511872942579848),(1053,2150098844208105591415721020260358),(1054,828762948898234525),(1056,130857387352239),(1058,626473225859519980254772060317),(1060,127008022913193),(1062,391848905400533023),(1063,68725987008532),(1065,9445818463007295275182),(1071,1040455772025577638),(1076,76472859994753809337565343),(1082,1040455772025577641),(1087,463906499438485545),(1091,9445818463005751771311),(1092,1139543211977056432),(1097,1153054011731837073),(1100,1108018014988288207),(1101,35738154696735),(1106,119988322846223092072783876),(1110,1080990366486618164),(1112,1153060609002537147),(1114,522466313918402277334697787524),(1116,391843405828792327),(1117,1080990916444274857),(1119,76472859994754360032903313),(1121,77380587377132908953485472),(1125,1012666085185398941849200246788),(1130,63475357754257671850197139),(1134,436884902143926289),(1138,1153045214430232721),(1140,262474118076930293647676858374),(1142,131956831862838),(1143,6936804533563372576901),(1144,8255144004),(1145,68726725247044),(1146,32989040255001),(1147,9002880402216092672153),(1148,29139205824534),(1149,131401304367238),(1150,130857387319462),(1151,67077793439806),(1152,60477300727830),(1153,34088551882774),(1154,7932928714643804070023),(1155,9334881264245931221140),(1156,270245118056046617),(1157,9076879075184429351078),(1158,9297884160865784561694),(1159,262470492037476332793191841836),(1160,869299742987010207),(1161,113260906021007),(1162,9445872508949119860898),(1163,10268442710),(1164,7932847631706153353351),(1165,139104396001476),(1166,833201119059836952),(1167,981897982156251301),(1168,68311392817365298125914152),(1169,1108012517094514854),(1170,7932955736791659724950),(1171,30240126828564),(1172,833265441161150488),(1173,101166412488857),(1174,8389509182),(1175,869283249036443676),(1176,1112492474403037332),(1177,869296994543542434),(1178,215424538861343192449741373446),(1179,35737819283488),(1180,8892344059559182409885),(1181,139104597328077),(1182,85772175409180),(1183,1153060609002799292),(1184,77380144655275140729553056),(1185,9002857885867424587923),(1186,968383332164452484),(1187,58337349278957948676317332),(1188,9076626847213796114495),(1189,9445872513898734166197),(1190,855784545856987271),(1191,117658213949468),(1192,117659824562228),(1193,5839028244),(1194,9445872513898734067869),(1195,9003051487316631003156),(1196,105015844151461),(1197,1153060607593439420),(1198,7932964725840985636894),(1199,73752998221017381562761366),(1200,8892199939422498898056),(1201,7010591510958125162646),(1202,869294245496037512),(1203,1134990675491397656),(1204,725163659088871452),(1205,1153054011597119655),(1206,9002857885867424759941),(1207,26296940778972557672112148),(1208,37387422310420),(1209,131951596724248),(1210,319791311362375687),(1211,68725986730013),(1212,35738154885152),(1213,32989040254996),(1214,8389361724),(1215,8389492796),(1216,15905824828),(1217,35737819299878),(1218,74357940935341591244529842),(1219,45633759518740),(1220,711652310518341665),(1221,2271904730338006202848682145497134),(1222,1040449724711485590),(1223,53330877587481),(1224,9298258023415256023236),(1225,76171182140342292813521032),(1226,1139514621721690274),(1227,5192923329041194566386265514852509),(1228,32989040255012),(1229,3911115110478942609412),(1230,103912238432364),(1231,1139531116677685405),(1232,1153054011261837488),(1233,139103389196452),(1234,76473634987712128721838227),(1235,34088551882790),(1236,58035154740059337426911374),(1237,609140250592629665003423842452),(1238,1040432131384615062),(1239,53330676457501),(1240,8264843959344669401113),(1241,869296994543485073),(1242,9334881264245931221125),(1243,8389492828),(1244,35737819324454),(1245,123158187925568),(1246,53331817308189),(1247,16107503723),(1248,77378373727307818400473245),(1249,77380034168463832845778996),(1250,98966515687445),(1251,9003029011654390005852),(1252,8255143956),(1253,6174433300),(1254,50581091942420),(1255,16979878000),(1256,453138648998012049449500778646),(1257,117660629868608),(1258,436871705521209361),(1259,117658348167254),(1260,14362591329),(1261,58035080926042198873800729),(1262,1085498366040080493),(1263,83015275585556),(1264,563017029805252677),(1265,9999974468),(1266,9002857885867559002276),(1267,1040433780048076967),(1268,66497856896837421320347788),(1269,30240126828569),(1270,10134151238),(1271,68726725246996),(1272,869298644079460514),(1273,851279847053607069),(1274,68725651431484),(1275,68725651308604),(1276,47833453633555),(1277,9224362949183414722717),(1278,53330877587476),(1279,37386952409108),(1280,9002839869819446468756),(1281,29140413874201),(1282,9002857884217016221747),(1283,139103388934308),(1284,13221117972),(1285,864776896871931929),(1286,53331817111572),(1287,1153054010859290784),(1288,75566940623001157109170323),(1289,33539064520742),(1290,247720521641435143),(1291,58337681405931764137058449),(1292,134155586871460),(1293,131955757547617),(1294,819740900598718518),(1295,9003074081739215610024),(1296,6715326459403781218327),(1297,30240126844950),(1298,238708374114467845),(1299,62870636653085369849487502),(1300,563000534983155732),(1301,72845455256526777146785932),(1302,2150098843603716468584700197396484),(1303,117659019255848),(1304,122103906101030099490308114),(1305,15034138649),(1306,16979919011),(1307,32988906012701),(1308,68723033915421),(1309,720663361554112654),(1310,292764215905927199),(1311,292766963879641105),(1312,8389042205),(1313,77378373727310567179542673),(1314,819740904289386517),(1315,68725315444756),(1316,68725315444761),(1317,14647012062339038109700),(1318,68724979900436),(1319,74355948493304303359090841),(1320,58337349301477045922070652),(1321,1099008066618425413),(1322,131957435981998),(1323,33551491928950896100589612),(1324,8389099549),(1325,391843405828882440),(1326,77379554359464781218594973),(1327,633898145016036472503902929055),(1328,968375087236669593),(1329,138549069316183),(1330,138552827691132),(1331,8389353532),(1332,477902286077402023408285507729),(1333,8892371075658985758865),(1334,6789122479188201341063),(1335,68727060881470),(1336,20771337592410081520240230993746149422),(1337,8523251547150365376687),(1338,5132068673496292208019745470062727),(1339,7121289990348714803263),(1340,75564874335441879278280861),(1341,846777897163235461),(1342,66497856896837421320347796),(1343,1153060609606951100),(1344,9335151509363181977757),(1345,76473450461700954688602194),(1346,5213094309532466471032427897823368),(1347,1022420481855627428),(1348,1108003719121362967),(1349,1022418282630906004),(1350,8781690634858913120422),(1351,1153054011731746992),(1352,127008761372838),(1353,15503909030),(1354,77380144655275690485457056),(1355,8523224525002509566087),(1356,7637672709877039988872),(1357,8301823056023559331985),(1358,7010550965916021211281),(1359,7674638256169192398983),(1360,609140250887782074883392061588),(1361,15168086149),(1362,9076874545743393079471),(1363,9076626847213997645974),(1364,8523251547150365401238),(1365,6789226074074929946774),(1366,77378373727311667563593878),(1367,66497856797758229383905413),(1368,9335151509363249086587),(1369,1071970524056510609),(1370,633893309312739995191319216287),(1371,85772108734599),(1372,134156593676493),(1373,1139516821281816738),(1374,68724980097053),(1375,135255904018630),(1376,35737349390367),(1377,9298239962829606764564),(1378,7932901679850289528979),(1379,968373436358566035),(1380,50583038042137),(1381,212945636025492529259076435972),(1382,7121262956098378498064),(1383,2287643990609495269397),(1384,59929558360084),(1385,47832917008403),(1386,34088551653395),(1387,968380035039142047),(1388,9999892548),(1389,14647012054642926542873),(1390,9002880406064719110308),(1391,7010591510957521100953),(1392,9445872510600199241915),(1393,725166955476254736),(1394,981897982156210240),(1395,3691388975),(1396,7674638256169058181253),(1397,14831730708),(1398,58337607596435821894566047),(1399,24785414542562743784980486),(1400,9076667383459068944534),(1401,309517049233599241753372704772),(1402,47832447107091),(1403,68727664689229),(1404,869283249304879120),(1405,30240126787609),(1406,68725986951200),(1407,16912310332),(1408,8389484636),(1409,563003834994483255),(1410,68725651243067),(1411,8187682863),(1412,5645383802672395051063),(1413,604172774547398091968487817364),(1414,9002880406064719110292),(1415,69822255308817260636004502),(1416,9298127387684947132540),(1417,30239858483222),(1418,68725651152941),(1419,68725651284027),(1420,22542136057861),(1421,869298644079050780),(1422,1139516820879220884),(1423,1139516820879220900),(1424,68010194790009567702106260),(1425,76473450290566916352499857),(1426,77380587498732848476881044),(1427,105007723020320),(1428,68723839295520),(1429,108312969494662),(1430,35737349513248),(1431,7932969250889076744342),(1432,9076626847212990808211),(1433,74356870862035935812698271),(1434,7382483003),(1435,8043748802220791185540),(1436,8264857501485405077600),(1437,277331515939624790701357154348),(1438,277331515939624790701357154365),(1439,14905446628855839596585),(1440,1085494518957400239),(1441,981902380337037398),(1442,6174761028),(1443,626471413061253001856599474333),(1444,9335151509363718848605),(1445,138549069316193),(1446,1824016129711505474),(1447,1783483733065171010),(1448,1108010317332922518),(1449,53331481591825),(1450,1085473625552068770),(1451,1098981675520925859),(1452,342312608973602825),(1453,1135007168165814326),(1454,9002839869818438942748),(1455,1080983771162443888),(1456,42041825443638678169279933591151755396),(1457,74357461319984127709347974),(1458,73751153456518773653340242),(1459,72845455265533977341075596),(1460,7895918079571503816727),(1461,10773146266165626216452),(1462,68724979900441),(1463,4132561606656395673604),(1464,33853944753793936369688637),(1465,53332488609824),(1466,463904850171019311),(1467,463906499438460975),(1468,144296838723706290810476723457673614475268),(1469,7674638256168252850309),(1470,292766964148019217),(1471,74356059200793093166407842),(1472,262470492185059298080217792516),(1473,563017030878896181),(1474,563017029805154349),(1475,8117288054694178029629),(1476,882795695307456572),(1477,1153054009718317232),(1478,92369580728360),(1479,6789217063576334811268),(1480,123156577312808),(1481,7121267470700773630105),(1482,9335178535359059820717),(1483,1099010815397634221),(1484,1108003719121911891),(1485,134156258173092),(1486,6752265023136403062824),(1487,609136019684333933426464112808),(1488,2150098845719558045365482201071620),(1489,7121267470700773122088),(1490,1153054011597529264),(1491,828761849185149061),(1492,563000535318634528),(1493,688320656035437137980463185938),(1494,391858252256043033),(1495,8301750990182512992398),(1496,8523251547150365376678),(1497,5839044630),(1498,35737819299862),(1499,32039744295566358048260140),(1500,91813382119446),(1501,8389402691),(1502,238707824627228694),(1503,436878302859436054),(1504,563003834994450485),(1505,436884899660742676),(1506,15033098307),(1507,9335151509361100775444),(1508,35738154688537),(1509,20771662150577820835137273276775153670),(1510,292766964819157017),(1511,9999933508),(1512,9445818463005818888367),(1513,15100198979),(1514,184665178586120209),(1515,184665178854596625),(1516,75564874335441879278280851),(1517,9335137992517052792977),(1518,828755251175686193),(1519,134155922120837),(1520,7047484994707095077028),(1521,9445872497402972487837),(1522,846776247090618516),(1523,1013429776952729733),(1524,391848903789715464),(1525,15973802199),(1526,828761848581095571),(1527,548917),(1528,1139514621720789020),(1529,2150158270771006118239079124811820),(1530,1139543211977179324),(1531,8523220018653901873302),(1532,262470492037476332793527459884),(1533,134155922342052),(1534,292768063391268881),(1535,549493036112338997),(1536,9445746396615688069277),(1537,436884901674221599),(1538,9076766473646993825927),(1539,139104396001444),(1540,100617462030484),(1541,9445818464105330450577),(1542,35738154885168),(1543,35737819324438),(1544,1135039063399170237),(1545,1153060607996166317),(1546,7932955736241568268438),(1547,1153054009650970799),(1548,6641377364520427208759),(1549,1153054011731607661),(1550,56825417187140972093513861),(1551,134156258173124),(1552,8855477588061859422358),(1553,98410317651988),(1554,9335178535360133562461),(1555,101167217795220),(1556,828762948898160788),(1557,122105677222655503727239217),(1558,98967322140813),(1559,262463237744553761983627837444),(1560,14499618272980071186498),(1561,127006882062505),(1562,711647912471830561),(1563,152464114477142015958780054190553332850734),(1564,33853944816841031409844268),(1565,981897982155882520),(1566,72846488530926476014780590),(1567,563017029805056045),(1568,6789122479188201341073),(1569,563000534513369133),(1570,391858251249369095),(1571,436899746557763616),(1572,1085498366040055973),(1573,9335178533707644026948),(1574,139103388999853),(1575,56826302738945650591973523),(1576,1338799984786681399450123550998534),(1577,1008926177124515936),(1578,846777897163571333),(1579,17614360195764928077432756408097587204),(1580,292749920375586836),(1581,9335047910074916995096),(1582,122105418783588137889505312),(1583,4949373464363045048728027246149656),(1584,56628540252207),(1585,139104395993264),(1586,9445872500151751557277),(1587,8744747577974843482260),(1588,139101979517073),(1589,9076622342514455814294),(1590,309517049787010571166800076853),(1591,103366375415977),(1592,1040455773166313607),(1593,35737685082141),(1594,391847256133115929),(1595,9076622340864583655447),(1596,130857387352233),(1597,436884902143983641),(1598,32038674249289998237212676),(1599,130857387212871),(1600,8389492827),(1601,32040297760945562395926534),(1602,1112492474403037348),(1603,1220699),(1604,34088820334630),(1605,463904850171043881),(1606,29138736037896),(1607,1819512527936544812),(1608,309519165997544756919495245870),(1609,609136019573626447386241253544),(1610,869283249305419806),(1611,47833453879321),(1612,67077591801911),(1613,869294245227544712),(1614,270245118056177705),(1615,131953610522678),(1616,57430876234641815261855886),(1617,3911101593079567794196),(1618,4612176961917619044372),(1619,7084112741335347060789),(1620,105561505751093),(1621,262472608211071987802574069766),(1622,9076838540037124972679),(1623,74356059178275094828253334),(1624,7181320242),(1625,9335065917328211706009),(1626,16912310364),(1627,9334903781686459678748),(1628,14610384314611744227394),(1629,139104395755684),(1630,7121289988698641997972),(1631,5132009245119191295024756163846296),(1632,1157564208629153856),(1633,2662693),(1634,161083554308100),(1635,1139543211909644375),(1636,9335065917328211648672),(1637,72846082535909922618753184),(1638,981897982156111924),(1639,7010591510957722427527),(1640,14905446628856175190060),(1641,981897982156128310),(1642,1135026966690889852),(1643,1035947774888738918),(1644,8855162322339282550812),(1645,623989788998452445540986519582),(1646,391858251249393671),(1647,15089828501749569593365),(1648,9334881263145614327956),(1649,869283245211238428),(1650,58337644489923968843964578),(1651,1099010815397568681),(1652,132504305901737),(1653,633883637463393658697095045268),(1654,557131355101487057948120424598),(1655,869295345544487036),(1656,453138044166158352911577563281),(1657,981897982156013608),(1658,8818476016820374724758),(1659,1139510222869774489),(1660,1135039058835308677),(1661,74357793383910846921818278),(1662,819754098428919829),(1663,810734804546076693),(1664,59243416400319521383055493),(1665,563000534983155748),(1666,3911169165218134999084),(1667,14905446628856040955950),(1668,1139543209023971481),(1669,5756032705080064180249),(1670,1098979476296196244),(1671,828758550046343303),(1672,1080962876816883733),(1673,98966516727829),(1674,5132046384833039917103665514881186),(1675,127006747828393),(1676,477901681466855204862700003463),(1677,1085469776657326242),(1678,30830818381367338189602820),(1679,3911101593081581084692),(1680,6420241645857945133211),(1681,5131994375935408803559223275454609),(1682,1013398437381013534),(1683,1139511872942481555),(1684,7305775444934093750336),(1685,860288145685758111),(1686,981897982155915292),(1687,2515281263158565406745718256009236),(1688,86871619936280),(1689,6678405983748827086872),(1690,6752319077325906935860),(1691,270245116042616837),(1692,123155906297943),(1693,508942495712141344),(1694,5131994375935777747448446611333268),(1695,5131994375330945893751908688101423),(1696,269902967459890680502558244892),(1697,10847144917140509089798),(1698,59848580340443732211957862),(1699,238718270792957957),(1700,702645111263600673),(1701,1008892088639217685),(1702,76472823083250162755887125),(1703,15033720919),(1704,8264965591174996852832),(1705,1842008533156143110),(1706,67077793103919),(1707,6789226074075533926550),(1708,453137137361081639651569475605),(1709,14905532221990992617516),(1710,906208985126926689974234890300),(1711,9335137992517053178016),(1712,1157557610485874752),(1713,67074571862063),(1714,55314702657001752064376982),(1715,1153060609002799300),(1716,860288146021327007),(1717,1085498917272559790),(1718,756690509506084885),(1719,88253540411941717050294276),(1720,58035154753570136309022862),(1721,1008892088639291413),(1722,139103388934313),(1723,788221754749477018),(1724,9076883578784056729766),(1725,30830818484956728903540757),(1726,1035913686403563541),(1727,16948995746240348182452716812709707780),(1728,74357461319984127910682789),(1729,55617266207344130883035289),(1730,9076838540034976989246),(1731,126458870956128),(1732,126454038077464),(1733,47833319448601),(1734,126455112728600),(1735,55012803184930330922893340),(1736,1013431426018943123),(1737,9334903780586948034588),(1738,67074370428967),(1739,19948751938817560292696068),(1740,126454306512924),(1741,16174915748),(1742,1008892086827352157),(1743,9335065932723052249140),(1744,1080987617707556885),(1745,15839035525),(1746,15839076485),(1747,270245117183557637),(1748,16577495204),(1749,91812912316438),(1750,508960088569397265),(1751,309517049787010571166598676524),(1752,8892402629995650195625),(1753,508960090381033489),(1754,16107503719),(1755,72544072396896403981590678),(1756,391848903789715476),(1757,101166882300067),(1758,896317492729028774),(1759,24785414511035897125945350),(1760,62871780364728738858016904),(1761,88253983147315782721110020),(1762,2515281263158676087210160513318932),(1763,131952670916638),(1764,1139543211977179300),(1765,596756921153919078720158818454),(1766,307041168638452088749129244700),(1767,307041168638461097597651427356),(1768,131956429095008),(1769,1022421581367271574),(1770,436871705521192977),(1771,3209981195944777162772),(1772,391843407708102681),(1773,132506654990502),(1774,9003074084488598683816),(1775,62870636653088118829883534),(1776,131956428636247),(1777,123157382619188),(1779,9445818463007362646223),(1780,348490686990447881973653780134568473649309),(1783,9076838540037124710535),(1784,86871619854360),(1785,98966650413108),(1786,131951663906912),(1787,131952670900252),(1790,131951596216344),(1791,131952670867480),(1792,131953476304948),(1796,106114214813720),(1797,126458870415447),(1800,131956831748198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612651,get4 s2612651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26542978bd118c5 0x331c3708461078a 0x28d401d85390c42 0x27b43eb43c584ce) (w 0x21042fc82f30926 0x19762e5869d04ca 0x31d44f6c5611bfd 0x19745e8cc9f084e)) (q (w 0x99c51a8c651826 0x37dc2d58dd10b32 0x36d470885cb075a 0xf1401d86951c02) (w 0x1b1432e88449827 0x16641338a350c5e 0xeb46fb85ab1ba2 0x371c60986951c02))) (q (q (w 0x36d470885cb0b72 0x682362c3c50076 0xb1c1648cbf020a 0x7d436285d108ca) (w 0x166429c85b91b8e 0xeb46fb85ab1ba2 0x38046da8e110b96 0x2f441e2803b0d2a)) (q (w 0xec70085ab1ba2 0x11142a34105878a 0x26541578dc70d5e 0x28d42aa865d0b72) (w 0x414626869504ce 0xf146da8e110b96 0xb1e2db8d7a820b 0x27b4222c1271946)))) (q (q (q (w 0x4140578c9f084e 0x36d44df85ab1ba2 0x2eca082c03b078a 0x21d408a83c58926) (w 0x1f72362c25f1b96 0x16ac69c4bd18ac2 0x32fe0fa8d3e9827 0x2d1c66e82d51afd)) (q (w 0x15cc2d587fb111a 0x1b1407780fd0a9a 0x14e44a983ad17de 0x35d42ed82710076) (w 0x1a5431085cf090e 0x4142e5864f139e 0x265a362cc131bc6 0x193c4e786210b32))) (q (q (w 0x14bc6f349978dc2 0x10642c78595123e 0x173c36286e1132e 0xec22685cb1736) (w 0x10663108695020a 0x1fbc3e78d130b0d 0x46c1e98aee8b0f 0x3e46518bc7024a)) (q (w 0x1b165f786950a72 0x121c1b0822b1975 0x14e45e3855107a6 0x34e248fc6210d2a) (w 0x1b143ed808d1ab2 0x265e08285ab11a6 0x33741288ba118a1 0x223421389b90672))))) (q (q (q (q (w 0x265c2d588d111a6 0x2fbc48f80ef01fa 0x188408282710a72 0x9466f1803b0832) (w 0x359c10c81371655 0x318a05acdc9016a 0x1f142cc8be3062a 0x866370864f139e)) (q (w 0x273c2cc82070169 0x24f41d186e10c9e 0x2d607485bf0432 0x109c19c8cdd18a1) (w 0x10662b087d08433 0x11841e980b50432 0x247c07d80ef01f2 0x9c401d853917de))) (q (q (w 0x2d612886e1020a 0x1fbc0ed85610b0d 0xcb418a87ad18ca 0x94437080b518c6) (w 0x193c082803b139e 0x16a445c875e816b 0x7940938bad02c2 0x94629c80ed01ee)) (q (w 0x170c02284d70ea5 0x7940938bad02c2 0x153c2a6802701da 0x352c4a944618a72) (w 0x1a1c2438c4b082a 0x342411d8c071976 0x161e05a81050a72 0x1a5c4ca8ae1055d)))) (q (q (q (w 0x24f621382c6923f 0x4c00b800d0909 0x16543438a7f1a2a 0x273c6e48c070b1e) (w 0x2d42c386e10476 0x1dca05ac1050c9e 0xbcc45d45878b66 0x328c0f2896e8ee7)) (q (w 0x136c23b88db0fba 0x25be4a985390a9e 0x97c19b8d2b072d 0x4546df88190d3a) (w 0x48408d88d10c5e 0x17fc3628ca3024a 0x235c42188d30fb6 0x254c23b85ab10f2))) (q (q (w 0x1b1605a81050a72 0x1b124cbc0f90fb9 0x17fc43d42e785ce 0x22ea570c8810d8b) (w 0x2d42e58d750cba 0x235a32ec1050746 0x2f1e2d588d10bfe 0xb9e05a82e70cba)) (q (w 0x12fc2a684d70ca9 0x1b3c2db85730c32 0xf4c31c82ff0da2 0x1bbc10c8d7f0d52) (w 0x1a540828271089a 0x1a8466e88d311ae 0xec05a876317fe 0x337c07780fd0a72)))))) (q (q (q (q (q (w 0x378c2d5888d12ae 0xb9c05786950bb6 0xe5a173c0b5178e 0x8ac1ae83370ee6) (w 0x2d44a9848717f6 0x97c34e8c790d2a 0x30cc2498bb3022a 0xb446f846a9820a)) (q (w 0x1aa468980f90f96 0x4541738695016a 0x30cc249865d1766 0x34d46db42d1820a) (w 0x4844068bdf094a 0x2ecc08a82d10f9e 0x414619865d0926 0x34ba168c695016a))) (q (q (w 0x46c49a81d70b6e 0x16fc35a8ca3024a 0x14e42a784db17de 0x238c32ec03b12a6) (w 0x15843f146a9816a 0xb4457082e70d52 0x236c32e46a9816a 0x1aa42ff8bd10bfe)) (q (w 0x2d41688ae105ce 0x36842ff8bd08cbb 0x2b8432e86a981f2 0xb4617380b505a2) (w 0x255c2a788910b0d 0x16fc29c86b512a6 0xb441d680af05ce 0xeb601d85cb0d2a)))) (q (q (q (w 0x16646bf8cbf1be1 0x33f468987cb19ba 0x2bc17382710a72 0x35d42ed803b05a2) (w 0x3e407481050b96 0x15841d680fd01de 0x15843e743ad85ce 0x197643e8d1f0b0f)) (q (w 0x197421382c70b0d 0xb9c2ed83ad10de 0xb1e01d82d1015e 0x2b4c245875919a1) (w 0x36fc01483df09b6 0x254c493897b0a9e 0x14e419c8cb119ba 0xb1c57088ed0d52))) (q (q (w 0xb4405782e7016a 0x1efc68b42c78076 0xe3a168c105058e 0x1b2c48f825717c2) (w 0x174c6d482290d92 0xd1411d86950baa 0x282463784130736 0xb9e16381050a72)) (q (w 0x238c68f8cf70fc5 0xeb616380b5020a 0x17fc4688cf712dd 0x121c2ea8229075a) (w 0xb9c05788ed12a6 0x1a5405a803b05a2 0x161e08282c70476 0x11343778d4d1649))))) (q (q (q (q (w 0x14e42a685730476 0xb1c0748d17090e 0x161c01d8105016a 0xea44958ce08cbb) (w 0x161c074865d0d53 0x17ea32ec2c7020a 0x118407680f71196 0x235c46f87e30b52)) (q (w 0x1f72230c53911c6 0x11842ff88d104a2 0x2bc32e88ed0d52 0xec2c380e91812) (w 0x94608282c7016a 0xd2423f89e70439 0xdbc5ef8685068e 0x1a544178a45082a))) (q (q (w 0x172c6ba8d170476 0x24f210ec0e91812 0xb1c01d821d0bb6 0x282230c2d1020a) (w 0x34f420a81a11536 0x61c3e387c503ea 0x35d412884270b72 0x15cc11d85cb1346)) (q (w 0x14e4074803b0a9a 0xb4410e8d17090e 0x2f7c23087cb058e 0x11fa01dc1050d2a) (w 0x20e4613808300ee 0x3a401d81130752 0xb1c0828d1705a2 0x347c67b87dc8077)))) (q (q (q (w 0x8a41d685ff11b6 0x23b44a984870baa 0x8ec34a82e7015e 0x2d401d8105058e) (w 0x1054502837c830f 0x3cc5d688030bca 0x14e446f87e3024e 0x3024476823b0d2a)) (q (w 0x414163818701d2 0x347210ec0b50076 0x49c07b8415140a 0x17fc3ee8d7d01da) (w 0x23b411d8695043a 0xb1c0c380e91812 0xee05a803b020a 0xec1d4892b19ed))) (q (q (w 0x17a01dc2c7020a 0x9a4252814d00ea 0x191c18c846e816b 0x8941c94105881e) (w 0xcdc1cb4187844e 0x94630188a6843b 0x323c2298c2b08a9 0x1a740c38b0e858f)) (q (w 0x6cc5f380c885a3 0x7020cdc19b02e2 0xb9415741b38156 0x316463b845285cf) (w 0xc1464743ad83ae 0xf8461183ac88c3 0x12142408874875b 0x16a63b98c788b0f))))))) (q (q (q (q (q (q (w 0x191e1eb83e50e75 0x1186229846108ad 0xb1c23082971a0d 0xb1e19d835a852f) (w 0x24043198c7f098d 0x19760938bb9024e 0x1b2643886a9884e 0x1cb429f8cb10df9)) (q (w 0xae41dc82550e62 0x25ec16e801f1172 0x249c63a837d14b6 0x49c1b980af0672) (w 0xd8415984568d97 0x34840df46cf87be 0x1dce0458dc08e63 0x19fc34386a11b09))) (q (q (w 0x21d669287f2905f 0x2cfa45cc20b17b5 0x232e22b84530842 0x288248fc175002d) (w 0x7c46914935824e 0x10cc12589a6927b 0x946128885a92af 0x1e624b7c0a50191)) (q (w 0x10ec3eb47998e7a 0x268e30c8a528faf 0x8ca502c6951735 0x38244134a098046) (w 0x294e3108ddc9443 0x2a6e1d2823506d1 0xaba587c6ad02fd 0x1abc6ba8d1b110e)))) (q (q (q (w 0x25ea443c6210d0e 0xc6c0154bb981e2 0x191c62e402b8542 0x16062c085c2978f) (w 0x108c17dc2fb08a9 0x2ac0194423978e 0xbee21482fa978f 0x1e8218dc31b055d)) (q (w 0x364a5edc7c503ba 0x2d5c4154be197e2 0x114c1828cd097cf 0x143c2c0430588ae) (w 0x2ba454f87788a1f 0x1c40b4458183e2 0x2fc60358a2480e3 0x115a015c0a90055))) (q (q (w 0x2a82609c3e50602 0x34ec3234aa1873a 0x2212182c749060a 0x4a409646479a52) (w 0x308e28d8dc0825b 0x309e03d80870f01 0x2582615c23b163d 0x25cc3ee4c4b92d6)) (q (w 0x1ff42ff880292e7 0xeb607883ac98a3 0x317645385ff1141 0xe5a632cd3702c5) (w 0x17a42634c7f829a 0x17a61948a16898f 0xa3a50bc26918fd 0xabc02988fd05d2))))) (q (q (q (q (w 0xd241a3847f13ce 0x1bec39f48fd8d0a 0xf4c5584c7f861e 0x29ae535893c9563) (w 0x328e0ef81e70f45 0x32d265fc42710b1 0x2bfa663c8e70af6 0x5c3b74ce187a6)) (q (w 0x21f267bc013001a 0x156c4644ca7994e 0x2afe3208abe9a13 0x236a600c6e71801) (w 0x572690c6010942 0xe420d7c1ab035e 0x16c420e881d02a2 0x1a7c305860f0dbe))) (q (q (w 0x12845cc8a829a47 0x544663860111b6 0x16c4433881d0ea2 0x1a7c4258d230736) (w 0x1d4646983451192 0x348c3488d210ab1 0x16c440e81510d3e 0x12c404980ce9507)) (q (w 0x1dbc4d982af0966 0x1a441a6834b0ab2 0x192a258c69f1096 0xe5c1368beb1646) (w 0x2940548abb0962 0xed40fe81c10156 0x37543de8cc71506 0x1b7c20e884b10ce)))) (q (q (q (w 0x1a7c07c860b0c1e 0x21f42d8881d02a2 0x2d4460344b18fbe 0x17fc2f588e30926) (w 0x92412f828311b6 0x1ef634f860d0c16 0x19cc00f853d1595 0x1ef460a833706ba)) (q (w 0x5740b188e70082 0xe7c45181e51706 0x107445b860d0c12 0x3e4305860f0dbe) (w 0x21f42d8881d02a2 0x234c3a884b10fbe 0x2244464855f1a12 0x236c24985ea8f7b))) (q (q (w 0x1a44124825f0ab2 0x12c43de8d23071a 0x1b7c20e869f0c1a 0x20740a8860b0c1e) (w 0x234c2af87510b62 0x12c646488911a12 0xf4c3a8c9870a9d 0x189412347bd8ae6)) (q (w 0x92e125824c9097 0xdf2126c6191705 0x3ac07a824b1496 0x17413548b78672) (w 0x29e202ec5f50be6 0x2d524c3c67f0d0a 0x2a5452f8ab507f2 0x19d4340899087f3)))))) (q (q (q (q (q (w 0x2a0e301886094f3 0x12fc08b811d0e01 0x4761cf8962822f 0x2392380c6031199) (w 0x7343d248e583fe 0x10343694a9583c2 0xec43b4ab58c52 0x331e30088c696a3)) (q (w 0x1a7c06c8a750f05 0x1be41c7838d0cfe 0x10ec235841b066a 0xd1420486e50482) (w 0x22fc58e8b1f006e 0xcd635a8cef0732 0xe7c22c89631575 0x22fe2ff88c68df3))) (q (q (w 0x23345de811512be 0x21a440b8695122a 0x21dc3ec87f9073e 0x1b9441f8a5d1856) (w 0x1be2434c55b0076 0x714079886913be 0x1f6452e88c30ff2 0xec372855b107e)) (q (w 0x1be434b83348df3 0x294c48a43358076 0x180446688c70d2a 0xec430883f0c06) (w 0x156c19a86f90dca 0xec5a143358ac2 0x21a62ff87948df3 0x5724afc3ef1771)))) (q (q (q (w 0x2eda00ec161003a 0x33a4efc3e707b2 0xe4253ac533064e 0x34ac0a88c15050a) (w 0x1bbc36942858d3e 0x24962208924963b 0xff635783fd17b1 0x2afe34d849f157d)) (q (w 0x11ea5dcc3ed1939 0x154c2a780410042 0x1db25dec15d02c6 0x29c217fc2fd05fe) (w 0x1152538c9f7162e 0x10c6174bd99626 0xdfc00e8161067e 0x7656a8bd906f6))) (q (q (w 0x222a5ecc6ed0ccd 0x4f43a64c2b8076 0x45407489aa8e9b 0x174a4d5c16102c6) (w 0xd6c115866b049a 0xd62126c3e306c2 0x8a42fc4c9d87c6 0x1a6c2508cef844a)) (q (w 0x16442694d21907e 0x348e1958dba89a7 0x2a3611482251519 0x2982502c6211409) (w 0x165c2694a618746 0x1dd63ba85bc89a7 0x293a480c4271201 0x10ac3c488090d3a))))) (q (q (q (q (w 0x89c00a841d084e 0x24b411280110016 0x4400580150efa 0xec6904a4f908e) (w 0x293c697c8551a53 0x2a32527c8470c66 0x15846a74a8d8942 0x293c4238a8d107e)) (q (w 0x1e7c4008788949f 0xa3c1d483a305f2 0x1804413808d1256 0x293c3be82250446) (w 0x54008803b10aa 0x24aa400c7cb0016 0x20ac30088270752 0x175a495c7cb149e))) (q (q (w 0x8a411186950c42 0x29843008778951b 0x2c00a8783149e 0x3f43f04a618022) (w 0xa3a3f0c33901de 0x88c3008827011a 0x1e2460682f9044a 0x1df4527880114c2)) (q (w 0x1f2c008800b002a 0x21542ff89ce9003 0x1f2c4008a4f07c6 0x4400580150efa) (w 0x14f42a748019256 0x2002530c0ef1257 0x18045104d359c12 0x1a5c5f34a219002)))) (q (q (q (w 0xdea69bc82b0812 0x88c50c4b099612 0xa8c2e886310452 0x1aca151c2290446) (w 0x10bc59a4a198996 0x170c27a8bbc9a77 0x27ba287c57d0a1e 0x18644db4d3d8af6)) (q (w 0x2f560f08bd49a7f 0x8942ff8a91108d 0x33ec6774a918452 0x17fc15188470cea) (w 0xaa411482250c9e 0x3e436542298076 0x13bc5c386bc8547 0x2a443c142a98c32))) (q (q (w 0x5400580110452 0x13be0a88cf08453 0x31ba548c69b10d1 0x17e43ca4b8787a6) (w 0x8a424084850bfe 0x16c42ad8c5299f7 0x3b407b85d89a97 0x17cc177864a9a9b)) (q (w 0x12143278d4f8bf2 0x2a4411484c90902 0x2a4205486990d2 0x1a6432789909523) (w 0x167414184e49ab3 0x3a42b081ef0f4e 0x4ac6df8c3b102a 0xdf457a8115024e)))))))) (q (q (q (q (q (q (q (w 0xce451c8c451a5a 0x33ec6a282490f12 0x11d43278a790bfe 0x180c3bc848108fe) (w 0x1be43bf8b430a72 0x132426184cf10d2 0xec6ac412b8452 0x21a45a1847f090a)) (q (w 0x8a426184c9099e 0x12ea095c12b0f3e 0xbc25d44e58a4e 0x404084878294f3) (w 0x4dc0a0878299f7 0x1dc04187829a5b 0x356603a896e9a8b 0x28fa1afc9cb06bd))) (q (q (w 0x74422b49cb83ce 0x1b1c1b54a3f860e 0xaba363c6970d16 0x2d8a6b3ccaf0696) (w 0xadc22b4d7b9bde 0x172c42f4d7f857a 0x5ee358817a9b0b 0x37e06c80df0331)) (q (w 0x4d26c9c3dd0495 0x121c0aa413583de 0x30420aac5510a9e 0xacc1b04c118812) (w 0x18044704da1856a 0x37060e88bfc9b77 0x37262bd85f70b85 0x326e8cb4d0e75)))) (q (q (q (w 0x279a59bcb37093a 0x35d4491879f134a 0x172c5ef8c710d36 0x248e7008ae10d2a) (w 0x36ba4d2c64f16a2 0xbcc1574c718c6e 0x37762e084549aeb 0x37960a9814b0f3d)) (q (w 0x379e43d860110ad 0x24b420e899d08dd 0x199c33286190c66 0x15545a888830d46) (w 0x26762978de70656 0x199c33282cf1ae9 0x26745704d758786 0x26741008df2933b))) (q (q (w 0x26743738ae0933b 0x1fe194807e933b 0xfca125c33f0495 0x6fa6f3c42f0866) (w 0x14945c54deb82e2 0xc6455d841a9717 0x37b60b781988837 0x1e3e30f8b4d0f1d)) (q (w 0x58a6f7c623183d 0xbe43304df383c6 0x54434f85589bf3 0x2d4428c89229bf7) (w 0x38160ee85c29c07 0x142449185330f5a 0x164c3f78b510ae6 0x367c43c84e3199a))))) (q (q (q (q (w 0x7cc0de4d9f9c06 0x14242e14e0382a2 0x6fa703c8790ae6 0x11041cf84691522) (w 0x14cc3744a918652 0x270a1fdc82b07f6 0x24b430c86330ca2 0x270e20e845d136e)) (q (w 0x153c14786711b55 0x66408880e9006e 0x2a408a840b01be 0x6fc0de80c1018a) (w 0x2a4443783fb1386 0x73c406882b0652 0x78c3d681e510e2 0x15ac70381c50f9e))) (q (q (w 0x15cc2d084e30b3a 0xde43c8d9f1106 0x1eb401b85331c01 0x1f3c43c8e0703c6) (w 0x16ac2af8876806f 0xdc062c8790183 0x109c6f340378b8a 0x6660f881be81bf)) (q (w 0x16c43f7899f1019 0xfee5a885c30afa 0x138e3718abb1229 0x263c3f784031501) (w 0x190c243855f0f9e 0x1a543108beb0312 0x248c4d285db1056 0x15ae5a8855b10f2)))) (q (q (q (w 0x2d422cec55f0f9d 0x156c43c45a18abe 0xdc5878ccc9387 0x138c5c58667182e) (w 0x188441586e30836 0xfea01bcb511246 0x14cc66687ad03ce 0x21c428485250a32)) (q (w 0x248c6318879006e 0x128c5b043fb96a2 0x5440e18dfb02f2 0x2a4634f85410996) (w 0x21bc50686691931 0x267c54887ef1a26 0x36942d085b1101a 0x180417a82f310ae))) (q (q (w 0x132c2b5887b0c9a 0x21c463188790d2a 0xfec3308633006e 0xbd65a889230c42) (w 0x1b541fb81810b3d 0x1a8457383d3056a 0x326469d8c7b08a6 0x15ae0f286b5084e)) (q (w 0x1e7c14182891231 0x1a342a188b5180e 0x369441581511bf6 0x167e5a889230c42) (w 0x21f42af856b0f9d 0x198417a86330d2a 0x21e4437862107f6 0x21c45a8892318c6)))))) (q (q (q (q (q (w 0x16c4406456b806e 0x180442b856b0b3e 0x333455f850510f6 0x21e441582f5166e) (w 0x18841fd866118c6 0x36f217acb511246 0x4542af8559075e 0x2034599886f1202)) (q (w 0xbbc17988570b62 0x172c0c4864d0c02 0x1234340868f0d1a 0x18cc17a84c11276) (w 0x318c43c83fb0cc2 0x248c3108695134a 0x62601b887116a2 0x287c30085cb10f5))) (q (q (w 0x79c22a42f590ae 0x15ae4e18b5087f7 0x167e437842707f5 0xd2c1428ac11019) (w 0x1eb42b581e70b3e 0xbd4190832d1a36 0xdc438818905f2 0x20ac49186950c42)) (q (w 0x1b8c20d403796a2 0xa164cf8b368313 0x22b217ac0271335 0x2caa20dc63317d6) (w 0x173c2e88149029e 0x172c17785f88ad7 0x1924325869b0942 0x16862998c0a8b3f)))) (q (q (q (w 0x1532277c1f109dd 0xe4a324c0f708f6 0x1a8634f834d0296 0x184619786e70c21) (w 0x1d920bbc1771589 0x102c23448ad9496 0x246605280ca916b 0xc5c4d9840b13d1)) (q (w 0x237621388dc862f 0xb9a491c2f30c95 0xa2c173c3c30582 0x3d400f89268517) (w 0x149c6ac49a5944a 0x26cc21e8ca093d3 0x136c3a949b383e2 0x32b250fc5510a9e))) (q (q (w 0x17d2512c69d094a 0x151c1b583811246 0x1c0a548c3450d3a 0xe161a2836b070a) (w 0x99442082f3072d 0x2ae454848418d3a 0xe5c28083c3002e 0xd142e5869d10be)) (q (w 0x3742a186890d32 0xdaa548c54501c6 0xe061a283c30702 0x13a43188899002d) (w 0xd8c1e1c5d50ba2 0x1a742a38aa90802 0x1a2415286990b96 0xd8e2a280e30a86))))) (q (q (q (q (w 0xd8c1c08a910be9 0x1a642e5869d01ba 0x295455c801686c7 0x1ac442f85f50a02) (w 0x172c1a283630d26 0xe0615586990d3a 0x36455483650785 0x1ac41e58381070a)) (q (w 0x1a4c1e686af078e 0x172c34e82a506c6 0x353a152c699068a 0x3743498a19095e) (w 0x1744167862506de 0xabc1208c4d0baa 0xd142e5869d04ca 0x37615280150d32))) (q (q (w 0xd942e886251245 0x21041cb8393055e 0x5434c834501b2 0x17d442f8501054a) (w 0xd8e34e85cb01ba 0x9042e882cf06dd 0x1ab400b42cf8d32 0x12bc4c843819276)) (q (w 0x1a4c1c086b3098a 0xabc6bc884101c6 0x17d42808363059e 0x5415280dd10be) (w 0x1a641a285cb0d3a 0x353c13484c881bb 0x1a74551805b0bf2 0x16e06e83450b96)))) (q (q (q (w 0x1e0c071c5ab0f39 0x172c51242a59546 0xd8c133878286c7 0x172c551839b01ba) (w 0x188423f85ce84cf 0x99c551805b06c6 0x37434c85cb1a52 0x172c51282a480b7)) (q (w 0x16ac46c426781ba 0x9a45518480854b 0x1a742fa85f3044a 0x11fa1c0c0dd0b96) (w 0xb3c2ea8039144a 0x1a641a285cb0482 0x239440a438581ba 0x26dc04785730b72))) (q (q (w 0x196413385610976 0x353c2e786190cae 0x13243c1847f0efe 0x1a741b185870902) (w 0xe0406e86990b96 0x16e2e58aa300b6 0x124c4968c771765 0x89441f8cef1a5e)) (q (w 0x1a741c0863300b6 0x1a645cb405b868a 0xd8e095878084cf 0xe0634e84a91959) (w 0x3420086410c61 0x2cac248836f0ba2 0x1a642e5847f0072 0x1e742bd89b68787))))))) (q (q (q (q (q (q (w 0x1e04310877f0ab6 0x173c122861910d2 0xabc4c283c30baa 0x17cc6778265070a) (w 0x1a641a2869d0bf2 0x172c02d838101ba 0x214202dc05b0942 0x42c01e40dd8452)) (q (w 0x904209836e870b 0x1a7450b43c38d32 0x27c41208adc878f 0x1f9a1e5c6990876) (w 0x54c54b43cd839a 0x40c08583628827 0x12a601d87d88923 0x7463dc81d11031))) (q (q (w 0x13a64678a390ff1 0x2b0a280cc2d09e1 0x16240f545479a26 0x12fc6bf8b850e3e) (w 0x11422c3c38b121e 0x13e44964659856e 0x196430f878d0e72 0x15dc3ef8bef07c6)) (q (w 0x19661f1897f0b0a 0x1a4e1f186a30d7e 0x194c27c85671315 0x2bfc22886df05b6) (w 0x1a8c5c184df0d6a 0x256216dc3e312fa 0x136448745678696 0x115c22986c305b2)))) (q (q (q (w 0x3502329cba9162e 0x1b943da46b38772 0xe1a361c2010812 0x4ec038438781e2) (w 0xdac1a4812a80e3 0x1e061b38699048a 0x131a114c229139d 0x350c1be44c7824e)) (q (w 0x19242a947b586f6 0x114415b86bc8c93 0xbb413542b787ce 0x43c283869d00ae) (w 0x5bc0df46bd8be6 0x217e18b80ce90a3 0x3842434ca8d01b9 0x348c06e49239b6a))) (q (q (w 0x262e0a28d2c92b3 0x4720bbc34f02ed 0x1a5449d411d887e 0x26462028a9a9277) (w 0x22e24e7c1ff0365 0x54449248b98b32 0xff621e83fc924b 0xf2a21ec69f1665)) (q (w 0xcd466d43cb887e 0x24563718914942f 0x294a443c229110d 0xb9c6ba4a198d2a) (w 0x294e2208e029473 0x1e62359c6090d65 0x7c467847998c16 0xfe637383f894ab))))) (q (q (q (q (w 0x41218bc209062d 0xa7417f41058dc6 0xbfe11388fc853b 0x1f8214ec29d186d) (w 0x2c0432947e18716 0x222c606889c8ca7 0x25cc3738a8e91fb 0x10144f889e705de)) (q (w 0x279e3e582211266 0x2a36436860311d5 0x3741b1807b1935 0x3c1d28b8e951f) (w 0x17fc4704a91951e 0x96c52d88ec9537 0x184146811d13ce 0x26441b48933055e))) (q (q (w 0x1a6411d82211936 0xd2454880e901b2 0xe942b080dd151e 0x26440438c9a9323) (w 0xf1425d499181ba 0x264c3ad85230c0e 0x6c0438da50916 0x148e23b84870076)) (q (w 0x136c0af8b591765 0x264e4a985390a9e 0x10743a48d550e75 0x1a8c2db83cf0776) (w 0x22546df8aef037a 0x21bc49a88971122 0x49409385390076 0x206c2ff882093cf)))) (q (q (q (w 0x2a3e06e8c2119da 0x2a3c44b857713cd 0x36c4c981270242 0x148c08880d101b2) (w 0x153c26d8477041a 0xec07489530a72 0x3462b089910012 0xce466e81291b7d)) (q (w 0x14e408a8c210fa2 0x11de4b9895308ee 0x13dc4cd80011905 0x15dc2ed84771766) (w 0x1f7c3f289730f9e 0x254c2a784db01a2 0x158407485390076 0x13dc5fc40d19322))) (q (q (w 0x32041f684db1766 0x25ec2a7812915a6 0x121c2e98dbf0c32 0x249c4a98c450456) (w 0x1f943e7891d0672 0x4a629c803b0fbe 0x183c3068c191121 0x36406d89e688ef)) (q (w 0x6c00181111326 0x24106899b0a47 0x153c26d80af0ac2 0x14e423b80e912a6) (w 0x24106852293cf 0x254c26d80af0ac2 0x153c01d88970aee 0x2eca004c53901d2)))))) (q (q (q (q (q (w 0x122c3ad860709ee 0x225c2bb89e70012 0x153c26d84771a3e 0x4a429c803b12a6) (w 0x3a4068839f015e 0x11342b082711322 0x1f9468f88968013 0x266a068c0af0076)) (q (w 0x2ecc4c9800309ee 0x12946c084ec8253 0x5b411b86750256 0xaa40ce85d30b9e) (w 0x36fc577866b07a6 0x4a4092811b126a 0x225467c820d0b96 0x347c3f8886f11da))) (q (q (w 0x2bc00480dd0076 0x154426d8573090e 0x11dc0688577148e 0x14e42a785611322) (w 0x1adc15485d289db 0x834493897b0456 0x13b43e287cf0fa2 0x121c2b980d1148e)) (q (w 0x158401d85510a9e 0x14e44c884770012 0x337c3b18bc08553 0x34442ff85390f9e) (w 0x15cc1e9809c89db 0x32442a682b112fe 0x16cc219899b17f2 0xdfc0b081ab19fe)))) (q (q (q (w 0xccc01f804b008a 0x124c335833f0ebe 0x2eb45708d1d09ee 0x3e407b80ed024e) (w 0x344c106853909da 0x220a04ecd110bfe 0x274276c7e501f2 0x2bc23b82a919fa)) (q (w 0x26442b085390076 0x3845d8409d8012 0x97c2d48a250902 0x3742e58c331842) (w 0x3844cb8ae081c3 0xe7c68885ff19f2 0x4540908a8e8553 0x32c44cd4523873e))) (q (q (w 0xc19e84f70ad2 0x136c2918bb31326 0x148e29c85510a9e 0x31442ff8abd11c1) (w 0xec57085230a8e 0xe7c07045238a72 0x384291897281c3 0x2644004809d0552)) (q (w 0xec67c803b0ac2 0x9dc36540098012 0x3e419c837d124e 0x207c590409d824e) (w 0x371c2d9816d1336 0xdfc0b083330356 0x12c022866b0256 0x3b43af8d1d007e))))) (q (q (q (q (w 0x347c27b80e901ee 0x49c29c886b1766 0x2bc64f809d1c02 0x29246fb89bf1b6a) (w 0x2c52070c03b151a 0x5b45db8b210ae6 0xd8c0d58b131b8e 0xfc0338a1504fe)) (q (w 0x2ecc19984f715e6 0x3b407b80e1024e 0xdbc115833f0cd6 0x37dc2038699066e) (w 0x27470080e91492 0x36d401d8a8d015e 0x197464f8375137e 0x380449185cb1546))) (q (q (w 0x15846ff8c9f013a 0x3b468e80091b6a 0x36d464f812701ee 0x38600485611bfe) (w 0x153c26d85770251 0x49c29c80e10aa2 0x2a342b08dff193e 0x38600489bf0076)) (q (w 0x6c22086f306c5 0x46c0908a1f1b8e 0x15dc0948115024a 0x37dc106854f09b6) (w 0x380407c8a4112a6 0x172c070805b144a 0x26fc4918a8d1bfe 0x14e401d85610012)))) (q (q (q (w 0x3863df824c8013 0x1aa464f424d81f2 0x2a341268e0100b6 0x27b412889230076) (w 0x2a6c47542518012 0xb3c19b8d1c8553 0x3a407b80ed06eb 0x225c0688631024e)) (q (w 0x345c02d85d1091a 0x239c3f286990476 0xaa42e588eb0bfe 0xcdc6db45238076) (w 0x49408d8dbf0a8f 0x30cc2498557022a 0x13b46dc80d11046 0x230415485231106))) (q (q (w 0x14e43f288a911ce 0x151c40845238076 0x46c09088851b7e 0x4a404e8115024a) (w 0x136c2bb88a30fa6 0x14e44a9854f01c2 0x22ea04ec5db17de 0x155c1a681151082)) (q (w 0x30cc51284930f36 0x8643e845478b96 0x33e43e983e30a8e 0x27407480f901de) (w 0x158429182710a72 0xec0048bef04a2 0x31741268972813b 0x9442b08523013a))))))))) (q (q (q (q (q (q (q (q (w 0x2394407409d8012 0x78435486eb0f5e 0x2bcc0228be902c2 0x3dc07685730b0a) (w 0x11e429c89530a9a 0x86601d8bb309ee 0xdfc0b0844f0d7d 0x347402580450cd6)) (q (w 0x3dc076854b0ebe 0x121c68b886f1a3e 0x176c27b84790432 0x1165d984931866) (w 0x3dc07683750c61 0x347c2e8848d01d2 0x191c34c823b1a2e 0x176c2e5804510e2))) (q (q (w 0x27412885610a46 0x245d9849308f2 0x25d457940458076 0x2d9427b84790b0a) (w 0x3dc0768c0911da 0x1a645d9853901d2 0x136c094404b8476 0x12c4a9854f0ad2)) (q (w 0x14e40228c5d15c2 0x2412885610a46 0x343c2484045813a 0x31bc1cd8c0913e6) (w 0x314457088ed0476 0x15cc633404b81ba 0x153431881f501d2 0x123449a87f112a6)))) (q (q (q (w 0x345c02d85d1090e 0x172c29c86990476 0x148c52481270096 0x27401d80090ac2) (w 0x2f7c1b1421984a2 0x28946db867d069a 0x172c10c886f101a 0x45409381210096)) (q (w 0x15842918a49008a 0x11604e800904a2 0x319c42681f50f8d 0x162416787c5066e) (w 0x153431880e90ae6 0x121c24687d112a6 0x8ec68b805b0ba2 0x25cc3e785cb0d32))) (q (q (w 0x148c01d85390fa6 0x27400482510ac2 0xdbc2438bce8013 0xf4c19b88db17f6) (w 0x32c42ff86990476 0x114471887d15fe 0xec128809d0012 0x33841b740098a72)) (q (w 0x11601d895301d2 0x32e445486a9112d 0xec5d984970a9a 0x181c1d280af0a72) (w 0x3a407b8d5306da 0x9c430287690f16 0x16c05785db0c9e 0x2413382ff008a))))) (q (q (q (q (w 0x345c24385cb1546 0x121c4a986990476 0x2f3c1b640459a2e 0xf4c4bf404b890e) (w 0x1f944a980e906de 0x1864022804b0752 0x2a8c5cd848705fe 0x1a6411d8d1704ce)) (q (w 0x1162e580090076 0x1f443e78cdf12a5 0xccc618404b8716 0xec3f287df0d46) (w 0x1e1c2b085b30716 0x2432782710c0a 0x16cc618409d8bb6 0x220c43e86a30666))) (q (q (w 0x32e210cc0af0076 0x225c44889cd0b6e 0x2bc10c80f913d6 0xa424542518076) (w 0x225c35189530666 0x86407c82510546 0x1e1c3aa87690076 0x2432782710c0a)) (q (w 0x86604e80450bb6 0x107408a821d0ce5 0x14e4351892d1766 0x33a46e58822843b) (w 0x2ecc24381150242 0x30cc249825f12a6 0x874276803b10aa 0x1a7463c84930c66)))) (q (q (q (w 0x55c10c8c3304be 0x1e1c3b38045013a 0x193c01d82710c0a 0x3712022c5db0012) (w 0x15843f284ed075a 0x239c46088831152 0x11f42e4409d8b7e 0x1a8c10e83330c1a)) (q (w 0x2e92090c5b70b66 0x1b9c19282198c4a 0x2154532809d1b96 0x4542d985b70242) (w 0x14e401d85551766 0x124c02d85db0012 0x172c2fa86331b0a 0x13b4575409d8d3a))) (q (q (w 0x16e44868561141e 0x48629c803b0b7e 0x87631185011b35 0x48622686e70241) (w 0x27ec3fb42518012 0x19dc33d8cd506c2 0x174c2e7821d0456 0x254c2a784870ae6)) (q (w 0x15842dc84ed1046 0x14bc29c82511152 0x242e5869d1132 0xec02d8883008a) (w 0xb4408a8128843b 0x254c2a7882309b6 0x1f941da84ed0b72 0xec47385390ac2)))))) (q (q (q (q (q (w 0xa8e2b087e484a3 0x16c022812104a1 0xec3118cd50aca 0x874312869d1132) (w 0xbd2090c5cb0012 0x8762a6854f1602 0x16fc3738ce30b8d 0x344c0fa8cfe84a3)) (q (w 0x21f458c899a85eb 0x254c07088570f9e 0x15840e2887505ea 0x2429782510b8e) (w 0x4544a4892c85eb 0x9fc19b8bb30c7e 0x8430286731906 0x1d843c980010052))) (q (q (w 0x1d943a2899b0f0a 0x1a8c19985390e72 0xdd63048ca685ff 0x10a413f80650b0d) (w 0x1f4c32c897f167e 0xcec018835306aa 0x12fc35185bf01f2 0x18fc19840658e92)) (q (w 0x19443887331462 0x254c302867301a6 0xbfc3c287610f26 0x1d1c3b287450e92) (w 0x15841da83750e72 0x15cc2c4825102e6 0x16cc2db85b9043a 0x92409086a30666)))) (q (q (q (w 0xdcc02d869d013a 0x24297864f0a72 0x1b22032c0450bb6 0x158467e804b0672) (w 0x12fc65c87610ce6 0x1a8c19980af0bb6 0x15dc4a9806508ee 0x307a025c5390a9a)) (q (w 0x27633a8da91096 0x92439e82b504fd 0x1742fa83bb05aa 0x48630c865712fe) (w 0x24b41bb8c8f1109 0x91c1588c490c66 0x2ecc04e81210ba6 0xbd430286731906))) (q (q (w 0x6c00080290042 0x15cc2c487850ec2 0x12fc3b287491336 0x16cc2dc821d0e72) (w 0x14bc327804b090e 0x1142e585db0012 0x11dc3518333015e 0x12e29c85b700ca)) (q (w 0x8742b9858904a1 0x27629c85b30b72 0x1a8c19985b70096 0xa8a025c0090a5e) (w 0x21b444b88831bb2 0x194022803b0096 0x190424f86bc8097 0x37ba123c52f0243))))) (q (q (q (q (w 0x7fc6bb42f5891a 0x1dfc047826b02f2 0xf1408784bb00a2 0xbd466a81270a5e) (w 0x16e441182470d32 0x172c55185610fca 0x19444b804b0012 0x2842047c03b008a)) (q (w 0x5e625284810bda 0x15cc2c88ac91009 0x58217fc5390076 0x18417f85c7038a) (w 0xd1c35881790976 0x23c3218657055e 0x49c42a852f183e 0x91c34c82f519aa))) (q (q (w 0x99c55185610fca 0x225c02580090b96 0x23e01d804500ca 0x171c0fa8d8b1009) (w 0xbfc01d88230fca 0xec3f280090a5e 0x109c2224179890e 0x335404781791ac2)) (q (w 0x15843f285b9048e 0x176c01d88e7112e 0x172c03280af008a 0x24025869905ea) (w 0x2d8c33f8174811f 0x124c641803f099e 0x2eb445188330fe6 0x15942ed85390d52)))) (q (q (q (w 0x67c05b80a082eb 0x357422a83d303d6 0x326438f87930c7e 0x1d140fa8171084e) (w 0x1f1c3e287d3097e 0x16fc2dc81750fbe 0x2bc2ed80090c9e 0x15942db86a30666)) (q (w 0x34c4cd89528143 0xeec6ae40d38006 0x34c3998175877e 0x1d243b087930ce6) (w 0x5e63b287470e8a 0x193c0508891110a 0x15cc05785db0012 0x16dc2b2821d0b12))) (q (q (w 0x158429c86a30666 0xccc004852f013a 0x1112050c5b70d46 0x2b9461d842719ee) (w 0x2742b0812119a6 0x2bc2ed80090a5e 0x2842db86a30666 0x99c55182f5011e)) (q (w 0x19402583510d32 0x11602285cb0012 0x299c6408b711689 0x12e29c84bd0aee) (w 0x19842fa82e300b9 0xccc2db821c80bb 0x1f943e286a30b12 0x15942b085390076))))))) (q (q (q (q (q (q (w 0x202c300881a80cb 0x17745818a56811f 0x1f4c2138c99056e 0x1a8c2dc833304a2) (w 0x16442b087e50fba 0x14e401d80650302 0x159402280090a5e 0x295a050c419015e)) (q (w 0x24b415b8449076e 0x6f40dd841d05e2 0xefa090c6a3015e 0x177c496867301a6) (w 0x48408a8bb30bc2 0x5c41288885049a 0x24297880f03ea 0x14e42db8749111e))) (q (q (w 0xccc05788910aca 0x29243f885910d46 0x114050803b112e 0x243467541218b72) (w 0x3a427688a91ac2 0x21b42638d1f084e 0x239c47088230c02 0x2401d85bf10aa)) (q (w 0x7ae2dc8157008a 0x12fc68f84991aa5 0x1112123c8a31142 0x109c64c84c70c16) (w 0x16dc04e824704a3 0x7ac3518bb30666 0x14bc0508121024e 0x2bc2b280450012)))) (q (q (q (w 0x4863358af68143 0x22842f2824706fa 0x49c5d984f70a72 0x91e1f3801c83d7) (w 0xb8e450860110b5 0x81e10381f51be1 0x5c41a6854501cd 0x2ecc3e384cf022a)) (q (w 0xc424a85b9007e 0x1f3c25f80fd01de 0xccc0748c090b6e 0x15943ef86a312a6) (w 0x123c2b08a210716 0x2841518065090e 0x355c4e840e78076 0x1f1a17fc5b90f8e))) (q (q (w 0x1a4c2dc841d07a2 0xbfc1cd891d0f9e 0x288430083730c9e 0x1ec0a384ce85ff) (w 0x16e425d87c7010e 0xbfc08a8bb30926 0x81c073856119d2 0x284151852f00ca)) (q (w 0x196510803b0012 0x180403285610f99 0xd0a032c04517a2 0x19cc12680d302ea) (w 0x2743b087931142 0x12fc3b287450e92 0x22cc35183330b6e 0x14bc327853911b6))))) (q (q (q (q (w 0xdcc2b280450012 0x1cd2069c0650142 0x182c39c8a5713be 0x2e1c57f40e78c7a) (w 0x356a0bac86710fa 0x174a073c74901ce 0x60e11d8c090306 0x1eb419688311879)) (q (w 0x368a103c183101a 0x1eac52a8b9d048a 0x209c3f6880b10ae 0x18646bf81c5040e) (w 0xac41f38b7d12fe 0xec126817501ce 0x1a8c19986010c9e 0x16e429c85b71492))) (q (q (w 0x60c1e9898082eb 0x4546b2418398de 0x1544243812919d2 0x5c40c1887101f2) (w 0x204442d87f31066 0x5cc0ba88a310ea 0x2429785b9013a 0x180405084cb008a)) (q (w 0x16dc0328a4901a6 0x14e42b286a30666 0x22a42dc8a1681a7 0x1d4a103c03b0c9e) (w 0x46c09284db0042 0x31642a7855102c6 0x46e29c80f303ae 0x34ac32686251b61)))) (q (q (q (w 0x123c25d4125888e 0x51c255877f010e 0x5c409281bd029a 0x208c08d880503ea) (w 0x180443682070b72 0x1554069885511c2 0x114004852f0076 0x19603280a10996)) (q (w 0x2860748c0909d9 0x16cc05085b71b89 0x15843f282070236 0x239c00485390b7e) (w 0x2384300886d1182 0x342050c03b008a 0xec05088e70ac2 0x22a421384c681a7))) (q (q (w 0x21b43f284ed1272 0x242b0803b0c02 0x225c02288e101a6 0x342069c03b0142) (w 0xec47387e501e6 0x28406988050ac2 0x7ac44240a18076 0x48424a40d1815e)) (q (w 0x179407b80ed06fa 0x14e40258bb31a3e 0x21644328867024e 0xcb43b940d3815e) (w 0x39c1f38b7c8237 0x366c669811b0f5e 0x203c43781f50476 0x19429785b9049a)))))) (q (q (q (q (q (w 0x16243f88891015e 0x1a8c19985b7043a 0x14e4004864f0096 0x14bc04e41218142) (w 0x944090888e824b 0x114069812501a2 0x24327804b015e 0x2842db86a30666)) (q (w 0x109c15b80e681a3 0x1f7c3ee81250fa6 0xccc2db80d10fa2 0x2432786a30096) (w 0x34605780a1008a 0x944199809d05c5 0x114004852f0d46 0x49c5d984f70142))) (q (q (w 0x1f7444780af04e2 0x34602280d10c02 0x34e31283211749 0x46c1f38b7d0f59) (w 0x1fbc0fa817501ce 0x16e4126880d10e6 0x8742c480450a5e 0x12c35183330b6e)) (q (w 0x3440c180090c9e 0x2b9208dc5390142 0x2c4056816d0986 0x34ac0e081bd13a2) (w 0x266c67481150036 0x3e44a984870252 0x21c43f98d251022 0x1624032811b1066)))) (q (q (q (w 0x12c19985b7043a 0x60c1ba80090c9e 0x2842dc86a301a2 0x19bc09740658a72) (w 0xaec24c8c9d1766 0x1b7401880fd01de 0x39c34980e11706 0x12fc03287d30f9e)) (q (w 0x16dc1b985b902e6 0x24327804b0666 0x14e4068818306ea 0x21ea018c0a10d46) (w 0xc43ee88a1049a 0x34402285390306 0x9340bc40318142 0x12c46d87dd1166))) (q (q (w 0x14e42db86a30666 0x914048838480cb 0x29545ce848f0102 0xac41f38b7d0f56) (w 0x202c12680e710ae 0x1f34433885d0fda 0x16e40328601104e 0xdcc022803105c6)) (q (w 0x16dc10e858901a2 0x193c02586a30666 0x27405085390012 0x14bc35183330b6e) (w 0x262b080a10012 0x141a018c3330439 0x341b140458a3a 0x2760b8816d00cb))))) (q (q (q (q (w 0x28665885c90ce5 0xce466f8c6d06b5 0xaec4cc40ad8b6e 0x1afa058c3ed12fe) (w 0xf4c4be40d18af6 0x5840918d5281c3 0x18ac27840e782c6 0x10540d0409f813e)) (q (w 0x10ec1c7411b8b32 0x2444e41218732 0x4a61f78908824b 0xdea097c48f0ba9) (w 0x32f20b0c3bb0772 0x25c4f441758212 0x102c04a819e82f3 0x1720c1c4431222))) (q (q (w 0x1a6c2f9823b095a 0x1a6460f8b9b0b96 0x7ae0ed8bfc80bb 0x1ae03580f702bd) (w 0x156c103c03b118d 0x94667382ae849b 0x942151c1531829 0xf42128c68f0696)) (q (w 0xc2c49b42e383de 0x16442b842ff83c2 0x24cc146434382e2 0xd4e1d2823b0442) (w 0x29d21aac1e30f85 0x15545194375812a 0x2415243778012 0xeb611e8294854b)))) (q (q (q (w 0x29a21ddc48d09c9 0x37ec6bd43bf87a6 0xf162a0869b0ab2 0x12841dd8cd51696) (w 0x156c46c85cb157e 0x2c442a185588777 0x1d40408b630efe 0x233c250869b0776)) (q (w 0x23842e58a8d054a 0x233a1ddc86d0c02 0x10662af83d1854a 0x335424685250975) (w 0x1442d88823078a 0x2afc54984a116c6 0x156c46c85cb0d36 0x180447082a5119e))) (q (q (w 0x3752222ca8d10da 0x16c2af87e509da 0x233c2ad88d9088a 0x23841dd87c3054a) (w 0x1c21ddc86d0c02 0xd1409f407183ee 0x2fe43898baa827f 0x19c429d853d097e)) (q (w 0x11260e58ada888b 0xc6a23bcaa51925 0x36bc35d431b864e 0x11f65c28b3a88f3) (w 0x1e4425f861f1901 0x12566bf897e8927 0x1a8c4db86b30d7d 0x12660048878892f)))))))) (q (q (q (q (q (w 0x1262255c0951455 0x212443b44998b56 0x19f412844ad8932 0x11941218b9a84a3) (w 0x19ec2a186230f3e 0x2afc1e28dfb199a 0x125a263c5cb0702 0x10dc56d80f31972)) (q (w 0x10ac2dd81ab035e 0x21cc43e84c7101a 0xdc441892d10ae 0x6be3198a930bde) (w 0x3802263cadb0ec9 0x12b424c8877035e 0x6be24c887717d6 0x270c256c00910ed))) (q (q (w 0x10a437d44e590f2 0x6bc06087ce89e3 0x1a545ca40c189ca 0x139606086c4835f) (w 0x26da062c5610189 0x16b46e48ba91676 0x270c0f2857b0b4a 0x21cc43e849910ee)) (q (w 0xdc44180c50f9e 0x19f436a40c58c9e 0x3040628ae08933 0x140632985c2818b) (w 0x15fc43e89c51779 0x160c0e285c309ea 0x7cc3f780371106 0x7f43d681f90f9e)))) (q (q (q (w 0x31443885b1101a 0xcbc2998a9e8a0f 0x294574879e8a47 0x1eb40b6832f0a66) (w 0x15160ec81e30fde 0x26dc35f82bd0f1d 0x2bf42fb857b0d46 0x7042af87cf0a8a)) (q (w 0x16ac43b8151037a 0x1104439887d1102 0x31443885b1101a 0x139401b88830a0e) (w 0x474128839089cb 0xeb604383ac84a3 0xeb41288de50959 0xcac1cf80d30876))) (q (q (w 0x215c06288710dce 0x20ac060887b0c02 0x1a7c4ce887681a7 0x31443880c101a6) (w 0x131a062c4e510f2 0x34e2da81ab0b76 0x30606080c515c1 0x2b3a062c1850aa5)) (q (w 0x764338855301be 0x21f46e48af709ba 0x1a8c2bd80c110de 0x21cc43e878f057a) (w 0x1a8c35f86bb057a 0xdc441859d0af6 0x21e44a888790c9e 0x19c429e8baa830b))))) (q (q (q (q (w 0x6160c28e008357 0x2fe46e484dd0189 0x21f42138433092e 0x15ec4db82bd10e6) (w 0x30443786a301a2 0x1672060c5ad0b4a 0x14cc2e187ad03c6 0x21c419586610a12)) (q (w 0x106a062c18510f2 0xfec3d642518c9e 0x1bb432f85a105f2 0x94444080c5089a) (w 0x24b431989b70c32 0x15ec6f188770182 0x21e40c280371106 0x3061248a92806f))) (q (q (w 0x21da062c8f10dbd 0xde01b80090ab6 0x2f3408f81cd048d 0x18cc60d89b6830b) (w 0x31040808782848f 0x33c0db80a50126 0x290c22f8911019a 0x2a144f84093907e)) (q (w 0x29a41a3817a836f 0x28c01a85d282f7 0x118c60880a9018e 0x290c0fc89f1080a) (w 0x4e2128c83f074e 0xe9c6208a51047e 0xfc244861487f7 0x1e0c29e84450356)))) (q (q (q (w 0x404084854f0aa6 0x1ad42d683fb01d2 0x244422186e90562 0x222c128817b083a) (w 0x55c0d188ab1192 0x22441f83a71486 0x1e020bdc1f9118a 0xfee0848007074e)) (q (w 0x6dc25a852704a1 0x22441f8a43080e 0x23341fd81f9074e 0x24c0db846884a3) (w 0xe9c521832f0a66 0x6de0fc8089107e 0x146c25a817b0df1 0x24c37480c70132))) (q (w 0x704220845f1222 0x1fe43c1857d014a 0x4e462081070202 0x158446281b704a2) (w 0x290c0fc81a30112 0x49c83f074e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(4,1843287),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,2150098845719594947859730302967830),(21,596749970605233053198351302801),(24,37783433282891796420640846),(25,66800826099900788803485832),(27,1474612),(29,2072663),(34,8892402623948269338766),(37,68726993674327),(41,1108012517093875847),(45,15503646901),(46,72846562344937013604958389),(47,59847953106111429574983815),(50,8855419053362740609158),(53,22541666271237),(56,6789117975588439728263),(57,6383334645262242160775),(63,7121271967703062683781),(66,6789122481387425939589),(71,126455112777758),(73,64684652607834066731016278),(78,72543150154257864512987270),(79,72845898136035275568423069),(80,302088200514816231442559287346),(86,1012672734978432648254149025845),(87,1491011),(88,68723168157741),(90,1040432129908023431),(96,15503908903),(98,60479314100286),(104,68727664812092),(105,32039338422159089756004377),(107,15033262167),(110,1966243),(111,32038858784290777862602780),(112,12684599388),(113,1008886589873487959),(115,15089733920108537126920),(130,5132053817308941951305837886832797),(135,130857387475110),(137,99517144965267),(139,2150158270771006118226982751887364),(141,76472859940697968619978892),(142,869295345141883030),(144,609124836751527081486377599138),(146,123709420994624),(148,562979093835128857),(149,80273342496881),(150,14647106643980540108804),(151,134155586535557),(154,990879339733262483),(156,689133764974657566),(159,7932928714644005372054),(161,968375085894385718),(170,9445872508941669670932),(176,33539064520726),(185,67),(186,7121289988698641997957),(187,968376734893375635),(188,7563885733583007129735),(190,981889732597473426),(191,1153060609606951132),(193,4462608015390717002396293422858385),(194,309517048790827842191902367769),(195,1107986675685154966),(196,1139543209829343394),(204,7010478906672380256398),(205,306290687244307951276212023338651459059845),(210,36874451373274902995132439),(211,3025504746907505836036),(213,84023517677030263308402712),(215,1139548159443697837),(217,7637807818416556523665),(232,8264852992934283845665),(245,292768063391244305),(259,139103657705574),(263,72846082459332233862955144),(268,1153054010858930349),(269,17613609726801645458219823203952549892),(270,4612100399076632805452),(271,477901681466873220910678270105),(272,106115422920873),(276,2072739),(281,1315075283132653572),(291,9445818447607085523036),(293,2150098842696874520912291057254404),(294,139103657795686),(298,10847144907794660253702),(307,132506319233197),(309,819750800968704134),(310,1035923583082487942),(311,1035927981732978822),(313,19647332235249081842548777),(320,6789226069127060463679),(322,76472491109420726670844061),(323,5192923329041194566371423450169506),(325,472950223541155074972583215240),(331,14905478176593689354272),(334,18611342099260499994968268333807779889),(335,307041168638452088749129302044),(337,7932955736241568268423),(338,16912449623),(339,262470492148156797232764469252),(340,138554573111420),(342,45634095079462),(343,102266259734690),(347,563017027993190445),(355,32989308690452),(359,1017913033534840980),(360,8523224525002106986646),(365,4612145421877625995317),(369,8080529675635695755414),(371,105016045478050),(378,134156593717453),(381,35737282355232),(383,508942495711961105),(386,18777495598732707710884520402922766365),(395,544751954487240799467821211788),(397,1085469776657268881),(408,7382507579),(409,68727664730189),(410,139103321989303),(417,9224385467181551575197),(425,869294245227577506),(426,9297807599672186118169),(431,414364154623983636),(433,131951194325124),(435,846777897163456660),(440,828761848849604741),(442,8892109854235006476424),(443,712729),(448,1040455773166428295),(450,59244043621148172366184581),(451,238706724847099912),(453,548888),(454,855785096552431766),(458,9076653869361651949718),(470,101166882300037),(477,16912810108),(478,9076766473647597731975),(479,477902286003606027819363213373),(481,1139510223473844372),(482,69823804997472680739668127),(483,8523251546600273862791),(485,869299743725363362),(486,5829873724570430832665),(487,563017031214342189),(488,16913186940),(505,262462633392378466706752110620),(507,307041168527758110209454997532),(508,596755108134178589692453453983),(510,9334921798841399500947),(513,1139514621251829917),(517,869298643609600157),(521,8523364137141049639047),(524,16912687228),(529,122105418783585388170838045),(541,869299743725289634),(542,7932955736241568268447),(548,14647012054642859384849),(560,14905478176593689411616),(562,9003074081739215569064),(563,549493036447842323),(570,80273342496835),(571,609138741132487128346504085672),(572,2535603290470952626436154650378284),(573,3911083585281550499844),(574,170161456459304730276229213219661738950721),(575,887298196832829572),(576,896305396087570564),(577,950348591616016516),(578,124804368744580),(581,178125984538628),(584,1080963426908545158),(585,1010196855121281358436890066988),(586,562985691576115232),(587,37782326352131738525089820),(588,9335178530961013309619),(589,98530332310453589293457414),(595,139103724667044),(596,139102583455768),(597,72845455256526777952116878),(600,7181353014),(603,9335151509363719110844),(607,15053020595190753755202),(609,923326993851793540),(611,2150158270771006118232480779853849),(612,932334193106534532),(614,144296838723706290810587421937615168020501),(615,986377388634980484),(616,292768063861022745),(617,1013431426018992285),(625,1139543209829318818),(628,9298122869237550063666),(630,1135006072345427989),(631,64986515087325502857519249),(632,14352044306644888666156),(640,2535541388632694783153534759567392),(641,68009604521225754697244822),(645,123314603042287727034376258),(647,34156065550723658597736468),(655,9445746396615620690065),(657,8892199926227688104071),(662,72845344589573134576918664),(686,508942496182009897),(689,15033630807),(691,860288146155643045),(692,745492),(693,9003074081741564272791),(694,100617461899397),(695,15839297573),(703,563003284902903825),(704,515036255277603405470345863208),(719,131957436113102),(721,4219246330294658346999938901147780),(724,1080990916981219497),(745,15839297700),(748,1823994134176776196),(756,58337681405931763667296401),(760,35737349382169),(763,8389271629),(765,15053020599040051101762),(766,67074706038837),(776,8892402629996791210129),(777,391835709247488007),(779,15089914069593136472110),(783,1639371844329504812),(799,13503521126143398363185),(804,32039928772019792627572742),(805,131957436039342),(814,1040379346839592985),(848,968375087236694163),(850,68725651497020),(852,1040379347040919577),(864,68726725247036),(865,76472859994754359898685599),(867,9482766002593493065876),(869,30830818381368988665061396),(870,292768064666312729),(871,292763115857379348),(873,1153060608667254972),(875,32989308690457),(877,53881573204018),(888,1751936540138848260),(889,7010483411371720622227),(890,1769950938648330244),(891,1787965337157812228),(892,1139530566855147724),(893,1751958533056086060),(894,1769972931565568044),(895,3318039),(896,131955757334569),(897,7748447747163028619411),(898,19948751844240868136501252),(899,3318025),(900,3186967),(902,3252503),(904,72845455265533977341075592),(905,3350807),(910,3318049),(913,3219749),(914,3252517),(916,3350821),(917,3186983),(919,3252519),(920,470469809548007373298088517774),(923,1783483730447679532),(925,1819512527466643500),(926,1842030525603495980),(930,14499618272979467206722),(932,14942340130748496445506),(934,8523251546600475189401),(936,50581561843732),(937,342311506039324676),(939,3252549),(940,3318085),(942,3252551),(945,27381252195),(946,14610298737421724516418),(949,2990417),(950,277330608654923736974124138512),(951,80273342496875),(954,262472305868972655100534734878),(956,756685010740740136),(958,864771401797632064),(959,1134987379439861884),(960,6936804533561963102321),(961,963850593599782998),(964,819735405523927094),(970,1035908187637710950),(972,33854018585804027250196524),(973,684627416702812184),(974,1008886589873487968),(979,6789163015433339715732),(980,657604719426961424),(985,562985691710398496),(986,88859811125191751070040070),(990,121508718878740),(996,5839020087),(1002,1139543210634780829),(1003,69822587354720235020370070),(1008,212944427136669989417443827718),(1012,62128917159968),(1024,12886237208),(1027,9335178533710127866013),(1034,711649014467035166),(1042,68726725025851),(1044,9334876759545986842757),(1046,8265010644765603790878),(1047,138004212793406),(1050,562980193548083220),(1051,2150098844208105591415719610859524),(1052,1139511872942579848),(1053,2150098844208105591415721020260358),(1054,828762948898234525),(1058,626473225859519980254772060317),(1063,68725987008532),(1064,7010605009111549714574),(1065,9445818463007295275182),(1071,36557989103176568615828316027817656456),(1076,16980148387),(1087,463906499438485545),(1091,9445872514449899380905),(1092,1139543211977056432),(1097,1153054011731837073),(1101,35738154696735),(1106,119988322846223092072783876),(1110,2150158270771006118240176891420676),(1112,1153060609002537147),(1114,477902285929783029324777259165),(1115,65965089389670053909351535265074847765),(1116,1139543211976663185),(1117,1080990916444274857),(1119,126458199416918),(1121,77380587377132908953485472),(1125,14905446628855973748768),(1130,63475357754257671850197139),(1134,436884901674164241),(1140,262474118076930293647676858374),(1142,131956831862838),(1143,6936804533563372576901),(1145,68726725247044),(1146,32989040255001),(1147,9002880402216092672153),(1148,29139205824534),(1149,131401304367238),(1150,7896071254737473208368),(1151,67077793439806),(1152,60477502054422),(1153,34088551882774),(1154,7932928714643804070023),(1155,9334881264245931221140),(1157,9076879075184429351078),(1159,262470492037476332793191841836),(1160,869299742987010207),(1161,113260906021007),(1162,1139543209829433506),(1163,10268442710),(1164,62870636594538024132509831),(1165,139104396001476),(1167,9224362942036186472595),(1168,68311392817365298125914152),(1169,16108011688),(1170,7932969247590541836447),(1171,30240126828564),(1172,833265441161150488),(1173,6174179347),(1174,8389509182),(1175,869283249036443676),(1176,1112492474403037332),(1177,869296994543542434),(1179,35737819283488),(1180,8892344059559182409885),(1181,16980394189),(1182,626464157218677831915835392145),(1183,1153060609002799292),(1184,77380144655275140729553056),(1185,9002857885867424587923),(1186,968383332164452484),(1187,58337349278957948676317332),(1189,9445872513898734166197),(1190,855784545856987271),(1191,117658213949468),(1193,5839028244),(1194,9445872513898734067869),(1195,30240126918697),(1196,106115221495971),(1197,1153060607593439420),(1198,7932964725840985636894),(1199,562980193548083225),(1200,8892199939422498898056),(1201,7010591510958125162646),(1202,869294245496037512),(1203,1134990675491397656),(1204,725163659088871452),(1205,1153054011597119655),(1206,9002857885867424759941),(1207,62870046294216368882516103),(1208,37387422310420),(1209,131956831617048),(1211,68725986730013),(1212,35738154885152),(1213,32989040254996),(1214,8389361724),(1215,8389492796),(1217,35737819299878),(1218,74357940935341591244529842),(1219,9113547359708362563741),(1220,711652310518341665),(1221,824242854582845526),(1222,1040449724711485590),(1223,53330877587481),(1226,1139514621721690274),(1228,32989040255012),(1229,3911115110478942609412),(1231,1139531116677685405),(1232,1153054011261837488),(1233,1099002564899086405),(1234,247727118711201797),(1235,34088551882790),(1236,58035154740059337426911374),(1237,4990076932854822215708040197513224),(1238,1040432131384615062),(1239,53330676457501),(1240,8264843959344669401113),(1241,477898356109135971996419629198),(1242,9334881264245931221125),(1243,8389492828),(1244,35737819324454),(1245,123158187925568),(1246,53331817308189),(1248,77378373727307818400473245),(1250,98966515687445),(1251,9003029011654390005852),(1252,8255143956),(1253,436884902009708561),(1254,50581091942420),(1255,8301967182756440096913),(1256,453138648998012049449500778646),(1257,117660629868608),(1258,436871705521209361),(1259,117658348167254),(1260,14362591329),(1261,58035080926042198873800729),(1262,1085498366040080493),(1264,563017029805252677),(1265,9999974468),(1266,9002857885867559002276),(1269,30240126828569),(1271,68726725246996),(1272,869298644079460514),(1273,851279847053607069),(1274,68725651431484),(1275,68725651308604),(1276,47833453633555),(1278,53330877587476),(1279,37386952409108),(1280,9002839869819446468756),(1281,29140413874201),(1282,139104396042404),(1283,139103388934308),(1284,1315075283132653581),(1285,864776896871931929),(1286,53331817111572),(1287,1153054010859290784),(1289,33539064520742),(1290,247720521641435143),(1292,9335137995813507465384),(1293,131955757547617),(1294,819740900598718518),(1296,10939588632),(1297,30240126844950),(1298,127008761110663),(1299,62870636653085369849487502),(1300,563000534983155732),(1302,2150098843603716468584700197396484),(1303,117659019255848),(1306,16979919011),(1307,32988906012701),(1308,9445818447611515347106),(1309,720663361554112654),(1310,292764215905927199),(1311,292766963879632913),(1312,8389042205),(1314,819740904289386517),(1315,68725315444756),(1316,68725315444761),(1317,14647012062339038109700),(1318,68724979900436),(1319,105564056264806),(1321,7932969247039175237786),(1322,55314702657001202174312593),(1323,33551491928950896100589612),(1324,8389099549),(1325,391843405828882440),(1326,77379554359464781218594973),(1327,633898145016036472503902929055),(1328,6174449683),(1329,138549069316183),(1331,8389353532),(1332,477902286077402023408285507729),(1333,42041723999407240355317562715971682449),(1334,6789122479188201341063),(1335,68727060881470),(1336,20771337597365468528672609921581719598),(1337,8523251547150365376687),(1339,7121289990348714803263),(1340,936857587298902149),(1341,846777897163235461),(1342,66497856896837421320347796),(1343,1153060609606951100),(1344,9335151509363181977757),(1345,117659019386966),(1347,1022420481855627428),(1348,1108003719121362967),(1349,1022418282630906004),(1353,15503909030),(1354,711647910324084761),(1355,8523224525002509566087),(1356,7637672709877039988872),(1358,7010550965916021211281),(1360,609140250887777570182374015124),(1361,15168086149),(1363,9076626847213997645974),(1365,6789226074074929946774),(1366,77378373727311667563593878),(1367,66497856797758229383905413),(1368,9335151509363248554045),(1369,1071970524056510609),(1370,9445872508950931841197),(1371,85772108734599),(1372,134156593676493),(1373,1139516821281816738),(1375,132506655056079),(1379,968373436358566035),(1381,212945636025492529259076435972),(1382,7121262956098378498064),(1383,2287643990609495269397),(1384,59929558360084),(1385,47832917008403),(1386,34088551653395),(1387,968380035039142047),(1388,9999892548),(1389,14647012054642926542873),(1391,7010591510957521100953),(1393,725166955476254736),(1395,3691388975),(1396,7674638256169058181253),(1398,58337607596435821894566047),(1400,9076667383459068944534),(1402,47832447107091),(1403,68727664689229),(1404,869283249304879120),(1405,30240126787609),(1410,68725651243067),(1411,8187682863),(1412,46246984111492259721396246),(1413,604172774547398091968487817364),(1414,9002880406064719110292),(1420,22542136057861),(1421,869298644079050780),(1422,76473413590753348012212412),(1423,1139516820879220900),(1425,76473450290566916352499857),(1426,77380587498732848476881044),(1427,105007723020320),(1428,68723839295520),(1429,108312969494662),(1430,35737349513248),(1431,7932969250889076744342),(1432,9076626847212990808211),(1434,7382483003),(1435,981902929958592674),(1436,8264857501485405077600),(1437,277331515939624790701357154348),(1438,277331515939624790701357154365),(1439,14905446628855839596585),(1440,1085494518957400239),(1441,981902380337037398),(1443,626471413061253001856599474333),(1444,9335151509363718848605),(1445,138549069316193),(1446,1824016129711505474),(1447,1783483733065171010),(1449,53331481591825),(1450,1085473625552068770),(1451,1098981675520925859),(1453,1135007168165814326),(1454,9002839869818438942748),(1455,1080983771162443888),(1457,74357461319984127709347974),(1459,72845455265533977341075596),(1460,7895918079571503816727),(1461,10773146266165626216452),(1462,68724979900441),(1463,4132561606656395673604),(1465,53332488609824),(1466,463904850171019311),(1467,463906499438460975),(1468,144296838723706290810476723457673614475268),(1469,7674638256168252850309),(1471,74356059200793093166407842),(1472,262470492185059298080217792516),(1473,563017030878896181),(1476,882795695307456572),(1478,92369580728360),(1480,123156577312808),(1481,7121267470700773630105),(1484,1108003719121911891),(1487,609136019684333933426464112808),(1488,2150098845719558045365482201071620),(1489,7121267470700773122088),(1490,1153054011597529264),(1491,828761849185149061),(1493,688320656035437137980463185938),(1494,391858252256043033),(1495,8301750990182512992398),(1496,8523251547150365376678),(1498,35737819299862),(1499,32039744295566358048260140),(1500,562979093835259945),(1501,8389402691),(1502,32039928772019790211653652),(1503,436878302859436054),(1505,436884899660742676),(1506,15033098307),(1507,547232369144430752099806093448),(1508,35738154688537),(1509,20771662150577820835137273276775153670),(1513,15100198979),(1514,292756517445337105),(1515,184665178854596625),(1516,76171219029337837332332720),(1517,5756068777312087449624),(1518,828755251175686193),(1520,1139514613868953628),(1521,9445872497402972487837),(1522,846776247090618516),(1523,1098981675520778292),(1525,15973802199),(1526,828761848581095571),(1527,548917),(1528,238713322386694149),(1529,2150158270771006118239079124811820),(1530,1139543211977179324),(1531,8523220018653901873302),(1532,262470492037476332793527459884),(1533,134155922342052),(1535,549493036112338997),(1536,8892344074404401520797),(1537,436884901674221599),(1538,9076766473646993825927),(1539,139104396001444),(1542,35738154885168),(1543,35737819324438),(1545,292758717542432797),(1546,7932955736241568268438),(1547,1153054009650970799),(1550,56825417187140972093513861),(1551,134156258173124),(1553,7637744768021773295752),(1554,9335178535360133562461),(1555,1080956829100482672),(1556,828762948898160788),(1557,139102583701558),(1559,262463237744553761983627837444),(1562,711647912471830561),(1564,33853944816841031409844268),(1565,981897982155882520),(1567,563017029805056045),(1568,6789122479188201341073),(1569,563000534513369133),(1571,436899746557763616),(1573,633898146602478980841933709448),(1575,56826302738945650591973523),(1577,1008926177124515936),(1578,846777897163571333),(1579,17614360195764928077432756408097587204),(1580,292749920375586836),(1581,9335047910074916995096),(1582,131956831944768),(1583,4949373464363045048728027246149656),(1584,56628540252207),(1585,139104395993264),(1586,2213847997219260760069),(1588,139101979517073),(1589,9076622342514455814294),(1590,309517049787010571166800076853),(1591,103366375415977),(1592,2535581008456939921856172757729324),(1593,35737685082141),(1594,391847256133115929),(1597,436884902143983641),(1598,32038674249289998237212676),(1599,277330607474187983474303238160),(1602,1112492474403037348),(1603,1220699),(1604,34088820334630),(1605,463904850171043881),(1606,29138736037896),(1607,1819512527936544812),(1610,869283249305419806),(1611,47833453879321),(1612,67077591801911),(1613,869294245227544712),(1617,702640713217089569),(1618,4612176961917619044372),(1620,105561505751093),(1621,262472608211071987802574069766),(1623,74356059178275094828253334),(1624,7181320242),(1625,9335065917328211706009),(1626,16912310364),(1627,9334903781686459678748),(1629,139104395755684),(1630,7121289988698641997972),(1631,819747495520755752),(1632,1157564208629153856),(1633,2662693),(1634,161083554308100),(1635,126458199195689),(1636,9335065917328211648672),(1637,72846082535909922618753184),(1639,7010591510957722427527),(1640,14905446628856175190060),(1641,981897982156128310),(1642,1135026966690889852),(1643,1035947774888738918),(1644,8855162322339282550812),(1646,391858251249393671),(1649,869283245211238428),(1650,58337644489923968843964578),(1657,981897982156013608),(1658,8818476016820374724758),(1661,7896021699202881994838),(1664,59243416400319521383055493),(1665,563000534983155748),(1666,3911169165218134999084),(1667,14905446628856040955950),(1668,15100371030),(1669,5756032705080064180249),(1670,1098979476296196244),(1672,1080962876816883733),(1673,98966516727829),(1674,5132046384833039917103665514881186),(1676,477901681466855204862700003463),(1677,1085469776657326242),(1680,15503482966),(1683,1139511872942481555),(1685,860288145685758111),(1688,86871619936280),(1689,6678405983748827086872),(1690,11342733336),(1691,1139516820946182196),(1692,123155906297943),(1693,7382458423),(1694,68726725287956),(1695,15905824860),(1698,7895967656007152246870),(1699,238718270792957957),(1700,702645111263600673),(1701,981902930092851231),(1702,1823994134646661126),(1703,9076879075184429613254),(1704,8264965591174996852832),(1705,1842008533156143110),(1706,67077793103919),(1707,6789226074075533926550),(1708,7674566198024459092103),(1711,9335137992517053178016),(1713,67074571862063),(1715,609124836788429574634028155030),(1716,860288146021327007),(1717,1085498917272559790),(1718,756690509506084885),(1719,88253540411941717050294276),(1720,58035154753570136309022862),(1721,1008892088639291413),(1725,74357461319984127709347991),(1726,1035913686403563541),(1729,55617266207344130883035289),(1730,127006882062502),(1731,126458870956128),(1732,126454038077464),(1734,126455112728600),(1735,55012803184930330922893340),(1736,1013431426018943123),(1737,170158797070203461017491916287379673071620),(1738,67074370428967),(1739,19948751938817560292696068),(1740,126454306512924),(1741,16174915748),(1742,1008892086827352157),(1744,29140346839060),(1747,270245117183557637),(1750,508960088569397265),(1751,309517049787010571166598676524),(1753,508960090381033489),(1757,138553901154345),(1760,292768063391260689),(1761,88253983147315782721110020),(1764,68725986926624),(1766,307041168638452088749129244700),(1767,307041168638461097597651427356),(1768,32040113230447832239292460),(1769,1022421581367271574),(1770,436871705521192977),(1771,3209981195944777162772),(1773,132506654990502),(1774,436900295508213808),(1775,62870636653088118829883534),(1776,131956428636247),(1780,348490686990447881973653780134568473649309),(1781,8080529676185585819790),(1782,56826413324834500674486412),(1785,436862909092601864),(1786,131951663906912),(1788,1085498367919390769),(1789,968389381894627487),(1790,131951596216344),(1791,131952670867480),(1794,436899746758762513),(1797,126458870415447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276204cc1891965 0x624462847303f2 0x20fc20486e30132 0x351414a4099874e) (w 0xe9c19581130476 0x6de07d883482f7 0xda128c9f1006d 0x16545a142218442)) (q (w 0x102401b43fb8b1e 0x111626d89e08837 0x162407989c90d7d 0x27c4120836688bf) (w 0x2de2221c4431222 0x172c13344638232 0x6fc0c78b6688e7 0x2a820c7c0a903e2))) (q (q (w 0x115a244c67b0d06 0x355459d44ad83ca 0x12d636f84f9121e 0x235a125c3410495) (w 0x15ec2a744e59436 0x19f433b8de88a0f 0x199c1798d6a8a8b 0x2d3a2a3c45b0cbe)) (q (w 0x12e4625454b9496 0x12e6195866710a6 0x13ee27a84fb0179 0x154c2bd8c6d03da) (w 0xa44d2801f0046 0x1c743a08b6b061a 0x1cdc39d86fd0e4a 0x3e44f588f507ba)))) (q (q (q (w 0x4a457d8c610162 0x237c45e88e30672 0x5722b8c27111d6 0xf6c0ec89a50436) (w 0x86e1ab82b90672 0x34ea2c1c43316e9 0x160c6e68a130bc6 0x238c4f588f50436)) (q (w 0x86e35a8339117a 0x235c01d855b1199 0x237c22685710436 0x121c2e9421b9246) (w 0x27bc11586190aa6 0x15c6475857b124e 0x23322c3c3dd1609 0x16862ad859d8012))) (q (q (w 0xdec0b082dd1b99 0xa42a5816186fa 0x26f42a8854f09b6 0x5822e4c3570672) (w 0x17222eec15d03b2 0x12842ee81151732 0x23d446683570d36 0x238c35a803b13d6)) (q (w 0x15c22e4c339117a 0x235c22685c901f2 0x233210dc21b0b42 0x15c63f185ab0abe) (w 0x1b042e4c4dd16dd 0x19a407e854d1886 0xce42bd80d11452 0x15c610d85708bbb))))) (q (q (q (q (w 0x2dba2efc4f316bd 0x249c4f785530052 0xdf416e8c568bcb 0x37d216ec3391206) (w 0x86e10d87e30ae2 0x200a272c5a109c9 0x102420388eb08be 0x1a3c551457187a6)) (q (w 0x17b634c824506de 0x8426b8123054d 0x170c0b1853d0a76 0x3cc506898f02ba) (w 0x1f02153c1d90afa 0x13cc286801302f2 0x3746138c9a82f3 0x1f8c1538803158e))) (q (q (w 0x22f42d088d70abe 0x139410d803711c6 0x62c0c181b88bdf 0x2944d980c7032a) (w 0x37540a787c100ea 0x1f8c06e80e90922 0x24440e041958abe 0x2944d980c7012a)) (q (w 0x3402302c14f00ea 0xd8c24782450102 0x181656380dd0c0a 0x19222f6c5ed006d) (w 0x14440bc87530bf6 0x2d3a0bcc8bd11c6 0x22f447185c30af2 0x5e42b287648c0f)))) (q (q (q (w 0xd8c30385110a1a 0x39c0768a4b0bda 0x37544ea8b19142a 0x18143e081e300da) (w 0x2b1c2f7886b032a 0x15c4153880319b2 0x238c226855f0fc6 0x235c10d8037117a)) (q (w 0x2082076c4e50b42 0x168446b80ed0b62 0x5e60468c9a81db 0x6566378ce506a5) (w 0x8e4477807f0429 0x8562d888d680ff 0x11b210dc34d06c5 0x1ba455689f10796))) (q (q (w 0x3742af88cd0076 0x3a442743538732 0xec47588d70f4e 0x4f40fc855f119a) (w 0x21410d839089cb 0x248c401869d04d2 0xdc47584e51482 0x23341a9838d0076)) (q (w 0x11040fc855f027a 0xe4434e892286a7 0xefc3e044e58882 0x37407c8dd506b6) (w 0xcdc43588d70882 0xd1401b84e50696 0xefe1a987e309ca 0x37401b89f118dd)))))) (q (q (q (q (q (w 0x2b2c06a89bc89cb 0x5744bb88eb0076 0x22f41c3806900c6 0x3c40fe87c1038a) (w 0x1394410844d19b2 0x139644a811d112a 0x11a4238840d0dd1 0x233434f8d67063a)) (q (w 0x139408e80dd1bc2 0x1f8c22088d7077e 0xefe44a882106a6 0x23341bbc3770fc5) (w 0x22541a983bf02a2 0x11145b743539042 0x1aec4e68553045e 0x15ec33886691886))) (q (q (w 0x16b44cd43bf8a0e 0x200c142855888e3 0x135426b85c303b2 0x238c06e855308e2) (w 0x225441081510d3e 0x31a459b8dfa850b 0xa142be8803133e 0x14dc29d8a03045e)) (q (w 0x208444a80dd0ce2 0x266c63485de850b 0x20844cf87c111c6 0x13942e08b1889cb) (w 0x15d42bc8dd5119a 0x26f42a785511006 0x1f041df88eb050a 0x21ac3f18d111baa)))) (q (q (q (w 0xe84466839f006e 0x235c10a83530732 0xe841bb80ed112a 0x3b444a821506a6) (w 0x8561cc803681db 0xd8a142c33d08cd 0x3b21a9c1530296 0x29043fc40ed8b42)) (q (w 0xefe00487d886ef 0x21843fc8bd70f6d 0x84c1df800908cf 0x13960e28211041a) (w 0x58a2b2c0f91399 0x2504036803701f2 0x72c37384e510c2 0x121c2b741cb902e))) (q (q (w 0x154c4e686190adf 0x3e46008573136e 0xf441008941006e 0x15c629786e7066a) (w 0xdda2d0c009107d 0xcd41e885710012 0x1b9c1008941006e 0x15841df43778b42)) (q (w 0x243fc437786ee 0x177e52080368ae3 0xcac5d285891a7d 0x15c42ef8ccb09ca) (w 0xcd41e885a10dce 0x26dc30c8ba489cb 0x177c2b985c68bbf 0x14bc0e587b7065e))))) (q (q (q (q (w 0x83452e833507a2 0x1b9c2b083bf09ca 0x72e1bb80090b42 0xe321bbc0091685) (w 0x3b2272c051009e 0x25620e5c55b0396 0x24463452f873e 0x111429d8b3a8bbf)) (q (w 0x1afc15e854f0aa6 0x11a22f6c6a313de 0x110409e82d1064a 0xaec1b043258742) (w 0x11a215dc3ed12fe 0x2cbc0a5881500fe 0xe641a2890515ae 0x17be297819480ff))) (q (q (w 0x136428a876b0c3d 0x26dc2e18dd50a2b 0xf4c1f88b0d01d2 0x17bc5d186bf0d32) (w 0x1a8c01b81d90b5a 0x1e944c387a287e3 0xc641978b55173e 0x14542e181c508d2)) (q (w 0xf2c4db8dd5057a 0xf4c5868b5701d2 0x2e8c35f805b0d32 0x16c4351839901da) (w 0x101c3fc45158b5a 0x15622f7cad715da 0x150c0a589650966 0x23bc03f88150876)))) (q (q (q (w 0x1f9c34f8905080e 0x1fe1a2839913b2 0x2b5c2f781f30ff1 0x1454195852f00fe) (w 0x72c07685b10b56 0x16c40d407f82ae 0x145601b880b0c02 0x15ec01b83f100fd)) (q (w 0x21540ca83ba80ff 0x1f9203fc03700fe 0x6546c643bb8832 0xfc601b87cb00b6) (w 0x17be1f8855f13b1 0x17bc2d5817b1725 0x3b401b83f10abe 0x16c6c3407f80fe))) (q (q (w 0x361a0bcc84302f2 0xe645bf89f114e6 0x1e7462a8843068a 0x1642b188c50296) (w 0xd141cc843b0242 0x1a641b5417b9086 0xfc61a2839901b2 0x1e7402c83cb071d)) (q (w 0x315442183450732 0xe640bd840507e2 0x6546c34059868a 0x1a7401b884302f7) (w 0x5ea02cc03700b2 0x2bc20bdc8430d3a 0x164421817b0796 0xdc0e5807f02f2))))))) (q (q (q (q (q (q (w 0x34dc204891480b3 0x3b401b839900b2 0x1fe59b855880b3 0x5e6076843f09c5) (w 0x5e40bdc52f1469 0xe6601d88c482f3 0x6c402a85330165 0x1a3c17b8665072e)) (q (w 0x2d0432182651342 0x245407640b38d3a 0x1fe403683868363 0xec3ec88610f6e) (w 0xd444e2836084cb 0x123c65d822b1b1a 0x994151814b090a 0x14cc23b83970742))) (q (q (w 0x199c32f86810d1e 0x188450c846512d6 0x1b8c02c83510d2a 0x103c20683d302f2) (w 0x3b40d88abb0632 0x2cc31084b884cb 0xc64132839f1186 0x3b437181b11576)) (q (w 0x10e2059c17b02f2 0x1b5a0bcc6fd0e9e 0x341c465417b87aa 0x3e442741b185f6) (w 0xbde3358b8284cb 0xd6a18cc3e70e79 0xec3fc42f785ee 0xe5e4f9836a870f)))) (q (q (q (w 0x35b21e5c0ed114d 0x321cbc0e9072e 0xa921f8c5970b22 0x1f82204c03b109e) (w 0x26e41ae840d808e 0x10e619c8427181e 0xde2232c3e312f9 0x103619c837b081a)) (q (w 0x26e408a82491319 0x92c1bf4477981e 0x92e1b980af06f6 0xf8c139c33904e5) (w 0x2bc1f68d928973 0x14be1ac84e386e6 0x138e07780fd09c5 0x24ea25cc4270971))) (q (q (w 0x364424045638b96 0x49c5b443f187e2 0x22741f487f88bdf 0x32416180a28c0b) (w 0x4c03240a3819a 0x165c6c8859100cb 0x19600b80648587 0x30ba303c03b1139)) (q (w 0xbec56a8a151632 0x109c1b980af1652 0x164c2cd80648c2b 0x18961ea88e88c47) (w 0x14be19c852f06f9 0x2dea315c1d71a15 0x1a5436846318636 0x191e20380368c83))))) (q (q (q (q (w 0xf4c20388f5006d 0x19364b68036880f 0x194e2ad800910c1 0x263c2be8c471779) (w 0x7cc32bc7ed1ada 0x219c0e285b11016 0x194c43187cd09e6 0x1f3443386568cb3)) (q (w 0x1eac2078b228caf 0x209c6e4851110da 0x216232fc65310c6 0x354c02c806301ce) (w 0x2ef425f876d01f2 0x219c42e85c30cbe 0x194c43185a50c9e 0x21b420789148cbf))) (q (q (w 0x209c32b865f0af6 0x194c43187cd09e6 0x28ec0bb82ae8ccf 0x160460b8a2702ef) (w 0x1fb43d5832f0156 0x218c41381d903c6 0x2e32337c5190ca6 0x199e32988630cce)) (q (w 0x199c0e7866f1015 0x19643e6865310c6 0x289c32281768ccf 0xcbc0558ab30b02) (w 0x7640f187ed0f56 0x14643298863104e 0x197c32b4177893a 0x15ec2d8880b02ee)))) (q (q (q (w 0x196433386e310da 0x194c43187cd09e6 0x5de3298863145e 0x1a8c199804b0439) (w 0xec29c886d0af6 0x194c431864f10c2 0x5de0bb855f09e6 0x87632985b110c5)) (q (w 0x1f3224ec99f19e5 0x1f5424e46598abe 0x197e4948036893b 0x219c42e82a70cb1) (w 0x21b2333c65310c6 0x216402c80b312ee 0x194c431864f0cce 0x243c26a8cf28ccf))) (q (q (w 0x16452983dd02e2 0xfca337c86710ba 0x19bc42c89a71426 0x15ec4db80d1057a) (w 0x199c3f6849d10da 0x169436e86d90bc6 0x1134433863b0c7a 0x87440581770c9e)) (q (w 0x2faa1f9c65310c6 0xfce1f988650c66 0x2cea333c6670fd9 0x2162337c2bd088a) (w 0x19de433805901be 0x196433780f90aa5 0x16b42d282bd0cee 0x1a8c4db80d1125a)))))) (q (q (q (q (q (w 0x60424e886d0af6 0x219c42e83f30cce 0x87440581770c9e 0x218c517865310c6) (w 0x32ac2a841778ca6 0x1f3425d84870a9a 0xfc02988630a6e 0x2d8c2ad807f0abe)) (q (w 0x209c433885d1af6 0x13f42e5869b0942 0x167c27984cb0982 0x14e0bb892317d6) (w 0xd4c03f85430ef1 0x3e46f9421d904e 0x18404087cd0f56 0x123c43184bb0abe))) (q (q (w 0x16c01b821d0ab6 0x130426580530702 0x2fac2e5859f09fa 0x5dc49184a10d36) (w 0x5de2d6865680a7 0x218210ec495191d 0x10940c2435380a6 0x41e0838036830b)) (q (w 0xda1f9c3e31451 0x2fcc1ad43498692 0x114c22b82d90d9e 0x12763718ab4892b) (w 0x1b3a1d3c3a7006d 0x60a260c1d701e2 0x24441918a27036a 0x6d620880368307)))) (q (q (q (w 0xda11fc23f006d 0x23dc01b4235846a 0xda61b480368647 0xda1b6c36d006d) (w 0xe5401b437186e2 0xdae1b58036872b 0xda202c405006d 0xd9c01b436f86de)) (q (w 0x1046477803686cf 0xda088c3510221 0x40c01b410b8216 0x40608080368207) (w 0xda084c109006d 0x1a5c01b436586ca 0x199e34c80368997 0xda1d2c3a5006d))) (q (q (w 0x8e401b43a98752 0xe6e1cd80368473 0xda1cec39d006d 0xd1c01b4345868a) (w 0xffe1ff8036868f 0xda200c401006d 0x90401b423b8476 0x91612280368483)) (q (w 0xec21dac3510769 0xd441d743b186a2 0x105620a8036875f 0xda337c907006d) (w 0x279401b467792aa 0x1a5e1a889da8d27 0xda34cc9b5006d 0x29ec01b46b193e6))))) (q (q (q (q (w 0x1ade50080368d67 0xda35ec995006d 0x2a1c01b46c1954e 0x1b2654580368d8b) (w 0xda368cac7006d 0x2fb401b46d99052 0x1c9658f80368e3f 0xda399cb0b006d)) (q (w 0x2c9401b47359636 0x1d0641e80368e73 0xda3a3cbe5006d 0x2e9c01b474f9296) (w 0x1c0e38180368ea7 0xda3aacc29006d 0x317c01b41138226 0x1d8664280368ebf))) (q (q (w 0xda3b3cc6b006d 0x201c01b456d8ada 0x1dae1a88d128ed3 0xda3b6cd33006d) (w 0x313c01b4773935a 0x1e1e63780368f0b 0xda3c5ccc9006d 0x2d7401b478f9272)) (q (w 0x1e7e49880368f27 0xda3d1c947006d 0x360c01b47a59a1a 0x1eb66c780368f4f) (w 0xda3dfc943006d 0x345401b47cf9072 0x1fbe69380368fc3 0xda3fbcaa3006d)))) (q (q (q (w 0xfe401b48079356 0x1d363a6803687f3 0xda406ccbd006d 0x1b0c01b46c78d8e) (w 0xd461a884ec8d87 0xda1c2c385006d 0x99c01b42cf859e 0xf0e1e1803684cf)) (q (w 0xda248c491006d 0x16c01b44ed8f02 0x486090803680b7 0xda02ec05d006d) (w 0x4fc01b411b8236 0x5d60ba8036827f 0xda0cac195006d 0x33ec01b40998132))) (q (q (w 0x24e04980368f03 0xda244c489006d 0xe5c01b44438886 0xde2398036872f) (w 0x11ce2a886711405 0x57240fc021003e 0x28da410c88b0bde 0x3cc41048298672)) (q (w 0x1eda410c817038e 0x57c0ea8061178e 0x2f1c233482b82ba 0x5f20adc06102b6) (w 0x273c0558baf1476 0x56c0b181d50f6e 0x15c4079882b022a 0xb241a4836e82b7)))))))) (q (q (q (q (q (q (q (w 0x116c488817d0196 0xb264e780ab175e 0x116e3db81d508cd 0x914097c5cb025d) (w 0x18412780a3118e 0xb2408a815f06fa 0x19c40ad845b0156 0x3cc410854f0d86)) (q (w 0x106c43089170952 0x20fc2df878b0996 0x163c2b983351856 0xfec2cc85710b2a) (w 0x8ac5fd415b8b8a 0x3ec2a98487139a 0x16642b8857302b6 0x231c6308b788593))) (q (q (w 0x23242b083bf0592 0xa415c83391156 0x20a41ed8553139a 0x56c07d854f0a7a) (w 0x30ac2b985990ae2 0x171a0adc695066a 0x18b436942c98a2e 0x1ab432045178dca)) (q (w 0x23d41e985170df2 0xcd4615815b0592 0x15843ec45178dca 0x1be228bc5170b1f) (w 0x106c369862d0592 0x145c372874f0d5a 0x20842b8415b82b6 0x84410682010952)))) (q (q (q (w 0x72a0adc33502b6 0x94453988c70bfe 0xd1410a883f08b2 0x8443ec82011042) (w 0xf4410685711482 0x1e1c22d421582b6 0x1f6410088210426 0x8342b88a410422)) (q (w 0x80610a815b07a2 0x24420cac83f0329 0x1b9c195846f0432 0x48c474420d907e) (w 0x240c4d38d5514de 0x17fc3da42118d46 0x5740af81ed00c6 0xa3c03d878280c7))) (q (q (w 0x6f417c891302da 0x13d431b86550382 0x2dc63686b909e6 0x269401481ed0aa6) (w 0x18c08a8a4b0036 0x1bec39b87170e5e 0x2334108841d0866 0x16fc57d8817041a)) (q (w 0x80445588c9089a 0x13a407c8a4104e2 0xfb41ee83d30672 0x8ac0ad83d111ea) (w 0x222c2b087d913d6 0x1dd464387a280c7 0x22ac41f88c9102e 0x1e0c248871e841b))))) (q (q (q (q (w 0x1d143968255007e 0x2334537820d0b6a 0x15c4203878f0822 0x13e43388b6d15ee) (w 0x1b7c1bd837f05be 0x222c45588c90b7e 0xe942b087d904e2 0x56c1e880630d46)) (q (w 0x3cc3d18570841b 0xc7468c421181d2 0x101c3d184690922 0xe941fc841d0ae2) (w 0x222c1068435102e 0x1f6441f80630402 0x17a43db42138ac2 0x84c22f81d507a6))) (q (q (w 0x10d440b821102ba 0x56c1e8820d083a 0xe942b087d91116 0x175a0eac83f00c6) (w 0x121c333823b0d8a 0x154c1e9820d8c32 0x84e2c4845f136e 0x8364db820d0aa5)) (q (w 0x1a8c36f84f90ee9 0x11a41108932842b 0x15dc2c28215083a 0x84c2b88407041a) (w 0x7542f7811f0422 0x15843ec8063074a 0x22ac41f88c90b7e 0x222c100815b07a2)))) (q (q (q (w 0x23343738a0e80c7 0x18c43082010c06 0x15841d841d58ae6 0x1d94224858e841b) (w 0x18c43088ab1192 0x18cc30887b709f2 0x186446686a30dbe 0xf442da81d5136e)) (q (w 0x9e405d421182b6 0xde40d681a9017e 0x2bdc270867106f6 0x218444582110bee) (w 0x18cc30887b700c6 0x186446686a30dbe 0x56c1e881d5136e 0x1ddc07b88a48177))) (q (q (w 0x2bdc2de85530ce2 0x124a05fc4bd088a 0x3dc12581231aa6 0x1f6405f82150ad2) (w 0x2ec40b8a5f074e 0x22ac41f88c90b7e 0x18c430888b0402 0x1afc4db82bd07a6)) (q (w 0x13e446686e703aa 0x56c1e886a30dbe 0x269c27185ec8177 0x232436f84f90176) (w 0x18c430888b1156 0xf4435181d50d7e 0x83423640bb82b6 0x116c3ec40bf8dce)))))) (q (q (q (q (q (w 0x2fc06f83a70302 0x1074236846f065e 0x232446686e70176 0xf4c031888b0402) (w 0x75435f89b7057a 0x2ee0ad83d10d46 0x2ea05fca4b02bd 0x18e03188610c06)) (q (w 0x4c421684310e75 0x1600285d90e1e 0x2ee07e822f124d 0x6b607e8da706c1) (w 0x1dd20eac1cb00c5 0x32343ec42018ad2 0xeb4149898b00c2 0xc4408e8257022a))) (q (q (w 0x22ec45f411d80c6 0x180c430839f023a 0x1e0a08ec64f00c6 0x2a0a106c14d028e) (w 0x754031811d032a 0xdf44ab8a2c80c7 0x3d46a3411d8672 0x269c217811c832b)) (q (w 0x205a08ec22f045a 0xffc1b741d58076 0xf6418c4211868e 0x8661ce83948427) (w 0x2452110c16d06c5 0x156c445422d8836 0x9e601d82a48497 0x227a152c6030165)))) (q (q (q (w 0x167c5f542c98ab6 0x19d4342836c85bf 0x154c22285e48633 0x179219ac6a30af6) (w 0x23121d6c9ef15a2 0xdb21fcc57b00c6 0x15ec23243ff866e 0x10b62b6898a880f)) (q (w 0x2312218c05b198d 0x1e0a224cc630b62 0x2ba40b480cd00aa 0x181408382030f7e) (w 0x14cc0448449119e 0xc2418388cd0f6e 0xf4c226866705f2 0x11261a4836a8407))) (q (q (w 0x222a22cc1d3122d 0x11642188455084a 0x41c30288ce88bf 0x1d1c0898d450f9e) (w 0x80c22f446587a6 0x80e226846510c2 0x109c445874d198d 0x117e1018817083a)) (q (w 0x117c22a81df122d 0x24da22fc1070ff2 0x1e0c03c8169038a 0xd141a481391116) (w 0x117c1b3836b048a 0x117e10183d30cce 0xd9c0b482450271 0x22406680a50f02))))) (q (q (q (q (w 0x23343db853303ee 0x117c17c8309060e 0x80e101881707a6 0x1134101846510c1) (w 0x10744a688fc8407 0x1e045ee844d08a2 0x44c6a2823b0406 0x44c6a28bdc88bf)) (q (w 0x113447e41138476 0x8ec22f87550406 0x83c46241138226 0x1edc17c81d3119a) (w 0x28fc22884530aba 0x1540278139084a 0x4545da404f800e 0x13c3c0836d066e))) (q (q (w 0x80c08988611116 0x1164229404f8cce 0x13c1228139084a 0x13e216888b0406) (w 0x231202ac20312f1 0x41c3fc81df0ac2 0x714620407180e2 0x72440b404f809e)) (q (w 0x41c3c087f900e2 0x23f2027c055009e 0x113402787b7060e 0xdcc08988610406) (w 0x13c218888a809f 0x275a027c11310c2 0x227403188c50126 0x4545844055809e)))) (q (q (q (w 0x9143c1807902d2 0x191c19b8349101a 0x227433381070646 0x2cf435f4071809e) (w 0x26446786a3136e 0x170c2898511119a 0x15f40ee85ad0b4a 0x231445588c90ff2)) (q (w 0x1edc031807100f3 0x1c6027889d00aa 0x16c46385ff00b1 0x1e2049c04f113a) (w 0x81402a87b700c6 0x2274049888b00e2 0x18043cc404f809e 0x1c62898e0480ab))) (q (q (w 0x37e203cc3550fc9 0x11742a340938c66 0x44e10e84528133 0xb1a0eec55b10c5) (w 0x105c52a420387aa 0x1252107c86d104e 0x8761e9841501f2 0xc8e4878daf0d49)) (q (w 0xd56048810b0341 0x2662216c6e10b8d 0xf145c644318566 0x156c43184a10b96) (w 0x1bbc5f18656878b 0x218c413844d03ca 0x14c42d44518f9a 0x33cc2798abf08a2))))))) (q (q (q (q (q (q (w 0x2fac17785cb1276 0xf142af855b1526 0x14dc1cb8506878b 0x35ec1d985590d22) (w 0x14c34b866700b6 0x1f341e2886d0af6 0x156c17788630abe 0x209c5f58a930942)) (q (w 0x15921cbc69b0b96 0x11ca1e2c0f9194a 0x173c2e884870456 0x268c2a9445181f2) (w 0x103607c840c88b3 0x3ec639867102a9 0x11760f2865882ab 0x26da0eec5b103b9))) (q (q (w 0x1a8c2bd8dc908fa 0x115404986de88bf 0x1ab455c807e8127 0x119634a86870d12) (w 0x157c3d5820f0cad 0xf4c22b829d0a22 0x1a7c0a884650daa 0x1a544138cbf0842)) (q (w 0x117422f886d0c42 0x156c43185a50b5a 0x14c42d81dd1016 0x219c42e88650bfe) (w 0x24a107c3971246 0x142410784531562 0x117c43686210d2a 0x218c2d285ad08ba)))) (q (q (q (w 0x17fc029885b0ab6 0x248c433885d10ca 0x15ac2324093872e 0x188434a867f0d0e) (w 0x1b5410e8658841f 0x15e42be87ed041e 0x1a5431080930b86 0x16b422e845f10da)) (q (w 0x202c2ad88630b4a 0x17fc029885b03ba 0x217441388671246 0x2e42029c39710ca) (w 0x14e02988610012 0x1562049c3e112f5 0x77634f85430296 0x83e4d380471205))) (q (q (w 0x6aa10ec66b1885 0x1d1438582a717f2 0x55c0bb41ab8a76 0x3dc4cd417783ca) (w 0xa762a6854f09ae 0x91401e819706dd 0x235433383450ef2 0xf602980e901f2)) (q (w 0x65e2a984d71779 0x12bc25184b30079 0x1eaa01ec1511bf6 0x11c2c086490a22) (w 0x24dc4c1837b05f2 0x1b4401e8859197e 0x14dc0cb80f90a92 0x14242d6829d0ce2))))) (q (q (q (q (w 0x16ac2e185a510c2 0x15cc43385b11016 0xf60bb81e500a6 0xf43e6855f145d) (w 0x11e4f1836e807b 0x16ac01e835310b5 0x9e429c8030807b 0xf432988628063)) (q (w 0x1b8420a86d2807b 0x5de30183ca80a7 0xa762ad803b00c5 0xdba1a9c3ab0079) (w 0x269a113c2270446 0x6c21cbc4331b2a 0x1e1a1d5cbf10bb2 0x16c4b9445d8d7a))) (q (q (w 0xa2e145838e88bf 0x1f6c3c383d301a1 0x1a8c02d80091b1a 0x11962aa84a90fca) (w 0x54c13184471829 0x11ce2d887da84c7 0xefa23ec4411a61 0x11f43ed84938ab6)) (q (w 0x12562ad87d888fb 0xe2c2ed82db00b5 0x11e641284788953 0x90422289e30e65) (w 0x18f433387871872 0xf8c1ec83e71a56 0x26dc3e3892d07a6 0x1f6c2bd85b101a2)))) (q (q (q (w 0x1f2c25487dd0926 0x11f43e9841d0fbe 0x16a46ff43d98d46 0xf661ec864f12e6) (w 0xb6a254c7870079 0x48c37844af884e 0x10c3da44bd8232 0x1cac25e8a23191a)) (q (w 0x2012270cb6b0e42 0x225a28bc57b0afa 0x244454547936e 0xce42704549911a) (w 0x153601d87b689c3 0x198c0aa86450d79 0x1fe428e845705f2 0x227441f859907f6))) (q (q (w 0xf4c370862102b6 0x2d0c294842c8abb 0x14a60bf86ad1abe 0x14a22aec6e10aba) (w 0x3ec3a845298dc2 0x205c3db802b0d7a 0x1fe428e81c903b6 0x15cc2cc859507f6)) (q (w 0x227441f855d0a52 0x1f82015c3d302b6 0x1f6407984670ea2 0xf4c41f81fb03fe) (w 0x1fe41fd8573038a 0x226c40b41938326 0xf4c0ad889d0326 0x226a0c9c02b038a)))))) (q (q (q (q (q (w 0x227401581c507a6 0x22245a1451d82b6 0x1f6423388871a36 0x205c0fd81ff03ea) (w 0x5fc35686af0a3a 0x20fc01581c50326 0xe74445402b8dc2 0x1f642138193809e)) (q (w 0x1fe43db845b03d6 0xc6c63141eb807a 0x227441f815503d6 0x16643fc88b102b6) (w 0x29fc5fa83fb110e 0x2cb2015c02b0dc2 0x12fc0898213160e 0x79c2bf85a50e92))) (q (q (w 0xe9c02741138d46 0x7ae14a803c82ab 0x7d633c868f06d5 0xf20aac55f02a9) (w 0x288442341fb8476 0x4041a4836c83ff 0x5d612281748427 0x1d9a11dc1010891)) (q (w 0x4ec5364295828a 0x11b432d85ce87f7 0x110c1b1847f043e 0x7e41fd86670482) (w 0x203411183a703ea 0x7d4333823a83eb 0x5520bac175074e 0x15540ba89d91a72)))) (q (q (q (w 0x203a0bac56102aa 0x15ec07041f58b62 0x8ee0ba841b0832 0x158411d8a590ff5) (w 0x106c20c864707a6 0x29343fd417582ea 0x5d408380e90812 0x554004853904f2)) (q (w 0x1de03b803c82ab 0xf20bac2910079 0xee459a423b92c2 0x1084180873c8523) (w 0xbec30b845308ae 0xee627c8798874f 0x114c26082d9106d 0x58c0ae84570082))) (q (q (w 0xa2a16cc0f107c2 0x193401686bd04ae 0xe6c1a284cb0db2 0x161410a402d8472) (w 0x244be828b8aee 0x207440c88131046 0x75c0e487c687f7 0x10241e687c48813)) (q (w 0x20640e687da879b 0x26c43ed44099312 0x243db44439a92 0xe4c33a86b68893) (w 0xd1427280511a56 0x1e740e9881488b7 0x74661a81d088cf 0x50409b856d08cd))))) (q (q (q (q (w 0x1fea233c561027a 0x1e9c65187b903b6 0x1f401783190ece 0xe740e2810902d2) (w 0x158422681571002 0x23543ce407d88ce 0x41c0b4848908b6 0x4260ab8801073a)) (q (w 0x1ee4260c39d1881 0x1f408487fb03b6 0x158422681c508ce 0x2314523841883b7) (w 0x155448b44198732 0x1fec0ed80e90832 0x11340e288190212 0x42603e84670ac2))) (q (q (w 0x77c083855f129d 0x5a40448ca283b7 0x119c08481db038a 0x23543d4451d873a) (w 0x147426081d108b6 0x79c0ed81690912 0x20041ce81c50212 0x119c2b0844d02ae)) (q (w 0x41c620407d80fa 0x7240e981d10ff6 0x1584233807d0346 0x125203ec1c5073a) (w 0x68c204810988ca 0xf20e4c1cd00fa 0x241404741d18c02 0x20540ea808f8826)))) (q (q (q (w 0xd1441187ef0d32 0x23e1a2808e83b7 0x1c0a136c05b04d9 0x104440a81030a86) (w 0x2440b813f04da 0x20540858c1c8823 0x112c1e484110296 0x205c54a81c5089a)) (q (w 0x16fc1fd83d30012 0x1f1c0ed841d0d6a 0x31a1e4c1c900fa 0x52c40a80910d66) (w 0xf2436082f105ca 0x71420e83fb07a6 0x23c35a8a950b7e 0x1f1c0ed8009102e))) (q (q (w 0x2052063c1c900fa 0x31c1ca814b0ea6 0xd140048817011e 0x2440b408f8392) (w 0x23e0e4808f0d3e 0xbc01a819b0891 0x243ec878303c2 0x1f40e2814d028e)) (q (w 0x66e4b181d0818f 0x66c063857312f9 0xf441e986b11a56 0x1e7c18c86b70f4a) (w 0x177c33a83450cde 0x31e34f808f0d3a 0x1e0a0cdc0090419 0x11943ec41c98012))))))))) (q (q (q (q (q (q (q (q (w 0x62c295896e83a3 0x1444e781b90026 0x1a0c33f83430712 0x14c46ac41db814a) (w 0x76c1c68d2b012a 0x74400881e10892 0x42c081819b0392 0x1f40e2869f018e)) (q (w 0xd143a940c7811e 0x1e0c028896e83b7 0x34ac35880950f0a 0x8341ca83930d82) (w 0xd14004883f03b6 0x23c0e284490a62 0x1f40e881e1018e 0x7943dc408f8ab6))) (q (q (w 0x79c3ed40c78f42 0x1d0469541db83c2 0x1a7c0a88187072a 0x61e03e808f0812) (w 0x1e740398a971b0d 0x34ac35883710f0a 0x210c1a283950d82 0x8363a98d5080e7)) (q (w 0x832039c34500e6 0x1ac43c3420d868a 0x1a741068d871aae 0x7440f2884300e6) (w 0x10240ed80c7030e 0x2952039c07d011e 0x5f40dd408f8956 0x3e052814d001e)))) (q (q (q (w 0xe4c3b082bf1bbd 0x3c26280a300a2 0x34ac0a68007068a 0x32a003c0a50022) (w 0x14c400382c1059a 0x110c0e2862b014a 0x1cc1e680111a56 0x132c35b400780fa)) (q (w 0x1c1ec83bb156e 0xf340088d2b068a 0x3662003c07d00e6 0x1a7c01e81d103ae) (w 0x2a5c0038395199e 0x1cc1e68345029a 0x5442b8400780fa 0xe5434f8570801f))) (q (q (w 0x1f422183cd001e 0x1a4a007c07303ae 0x28e26586bd0482 0x277423c417d8fd6) (w 0x14c4537863d1006 0x9b43b9831f0ffa 0x1a8c496863309f2 0x1fd409f817d100a)) (q (w 0xac4223841d0ffe 0x15c40a887eb1a56 0xf340eb862b001e 0x1c03e80730886) (w 0xf6405183ba800f 0x54436083951a56 0x1c40081d10d3e 0x1f403983cd089a))))) (q (q (q (q (w 0x180402d87fc800f 0x1c0eb839b007a 0x3c0848442801f 0x140c6fd400f80fa) (w 0xdbc0d0867b0b2e 0x1ac44e8823f0136 0x15c176876d0f36 0x305436881810382)) (q (w 0xe12039c151068a 0x13ac27382d30186 0x1e6c61d81a1047e 0x5c40da80950eda) (w 0x6f427780570156 0x305436881810382 0x76c0638151068a 0x20040e283d900e6))) (q (q (w 0x3c226807d03a2 0x2c7419382d280af 0x200449e83650c5e 0x2541508415089a) (w 0x6ec0c683c28137 0x13bc04d8c5b0156 0x7141a281db018e 0x3c0e881511002)) (q (w 0x1f422680570776 0x18a4029409b800e 0x1cc6958dff0b32 0x74402b83bb0136) (w 0x1f40e2844d1002 0x15e00780070736 0x21141208687140d 0x1ce00785990542)))) (q (q (q (w 0x26e0a68a550891 0x1ccc0ce80350441 0x105426584910236 0x98c4e840a38b32) (w 0xd14051814d0136 0x4c2408dfa8137 0x189c00686f9002e 0x14c6af86890d5a)) (q (w 0x1134039809b0ed2 0x1c1cd807d038a 0x3c2cc805703c2 0x37445c87a880a7) (w 0x14c00a800b0022 0x14e02b81e1001e 0x1ce0b681030339 0x7240cd80a50371))) (q (q (w 0x246204dc07306aa 0x4a051c1c90316 0x724061c14d139e 0xc6c05181a1012e) (w 0x14d404d817102de 0x67a04dc07306aa 0x25419381a10146 0xd54039809b1a56)) (q (w 0x34ac0c7409b8a6a 0x28e29a81b50d62 0x4260df83830375 0x5bc06186310901) (w 0x12ac0848d2b02da 0x18cc1bb80ab008a 0x1a8c35f844f125a 0x15cc2c8859707a2)))))) (q (q (q (q (q (w 0x14c29a80a30136 0x156c0e28007001e 0x156c02b81e10892 0x1322022c55b0b42) (w 0x6440648d590102 0x2ac28f810902da 0xb0c2e3409b8a62 0x3c0e285310136)) (q (w 0x1c02286eb01ba 0x1f02007c44d00a6 0xf4022800f0c06 0x15c0f080070736) (w 0x3c02d8d86801f 0x1c1cd805703ca 0x73402d8d8c801f 0x1c007839b0a2a))) (q (q (w 0x1b0422e400780fa 0x241401688150296 0x205c34f85150736 0xd1441188090076) (w 0x166c2c98cd2801f 0x1162ad81c8805b 0x180442385ab1a41 0x154c07c866680a7)) (q (w 0x34d44db86190ba2 0x121c2bd8053007a 0x1dfc022879d08fe 0xd8c2428b2b180e) (w 0x14e3bf8869008b 0x130c267855f0df1 0x14e3bf80530992 0x246a02bc55b0f39)))) (q (q (q (w 0x1dfc1b18485008a 0x26e1a783fc80fb 0x31a051ca4904f1 0x8a448a40c383b6) (w 0x3260fe8522818f 0x9e206ec14711a9 0x134c1f8410984ca 0x51e19982788237)) (q (w 0xc92090c3450241 0x182461c414d83f2 0x12e025827882df 0xbda0bec6091675) (w 0x7f442f418187c6 0x62e3518d62830f 0x207a0c6c1f30a89 0xe2c00240f781ee))) (q (q (w 0x63e18e803c800b 0xf20cdc31f0079 0x8d401e419d8642 0x686188803c833f) (w 0xf20dac3290079 0xe7c01e41b98656 0x6fe1d2803c8377 0xf20e4c32d0079)) (q (w 0xc4c01e41d1862a 0x22e045803c83b7 0xf2046c08d0079 0x1ec01e40838106) (w 0x83611c803c80f7 0xf2110c3a30079 0x95c01e42298736 0x8e612c803c846b))))) (q (q (q (q (w 0xf211fc25b0079 0x97c01e425784c2 0x8de11b803c84b3 0xf211ec23d0079) (w 0xa0c01e4087810e 0x97e144803c84b7 0xf212ec25d0079 0xa3401e42618752)) (q (w 0x9b6149803c84cb 0x9aa01ec28f0079 0x9c41d9426b84e2 0xa2613883b48507) (w 0x12d2138c2710761 0xad400e428d8c12 0x7342f88bc9003b 0x114a147c427023e))) (q (q (w 0x175200ec455003a 0x87a149c66703f6 0x15941e9879b06a6 0x1f411582371a06) (w 0x174a10fc3630372 0x101c3be821f1a7e 0x636488818c843f 0x1214022821f0525)) (q (w 0x87e02b807d0af6 0x17cc1778dfb04d5 0x18043ca8a930d36 0x120c2408485043e) (w 0x10d4496421f902a 0x130c6a5821e8543 0x17e210fc4c9099e 0xd4c13242bf84b2)))) (q (q (q (w 0x88c1128a21149e 0x10ec45a42c382ae 0x101c3be42cd840a 0x20040dc82c285cb) (w 0x16ac3c142c382ae 0x87c1bb42ef843e 0x34fc2e742f18f3a 0x87c1bb879d0af6)) (q (w 0x130c26784c90cce 0x11403e81551002 0x1f217bc157090a 0x1e0a172c2f705ca) (w 0x87c2978737025a 0x8ac4ab80fd01de 0x174c3c483350446 0xf7440a8619029a))) (q (q (w 0x16c44db83d307da 0x18043ca82e512fa 0xd8c095876f08ea 0x1f42bd82f7008a) (w 0x89454981fe825b 0x1e740048783043e 0xbba096c157025a 0x7fe09683630586)) (q (w 0xbc2112c69d057d 0x130c26784c903fe 0x4b61b1812d0586 0x18644f7857b00ad) (w 0x1f4096879b01f2 0x11410f82230ba6 0x9640dd838c80af 0x8d420541ff8882))))))) (q (q (q (q (q (q (w 0x11040a1838d08d2 0x50e1b981bb02a2 0x1e7215fc2bb02f1 0x4b43cd80090212) (w 0x31fa084c0570f06 0x11414942c3960e 0x1402172c109090a 0xbbe2e184f514ce)) (q (w 0xb9402d86010f29 0x186469e42f18212 0x88c11385d701d2 0xa0c333821f0c8e) (w 0x640848485008a 0x11d41788789054e 0x1f42ad879d0ede 0x114149812d0f36))) (q (q (w 0xbba00cc109090a 0x2f9c3c983d303ca 0xa9c00c8667043e 0x1e742bd82f10f12) (w 0x1e6c3b784750ab6 0x6603e8109025a 0x643c1800901c5 0x57c00f835c808b)) (q (w 0x12946c2407d81ea 0x23ac154860304b2 0x156c2e68bd881c7 0x15042ac40f58976) (w 0x3d428c852519aa 0x1a7c01e826d0376 0x13443f240f587a2 0x107469582211046)))) (q (q (q (w 0xabc1a582a30726 0x6e40e8819d1152 0x54c03d80f505f2 0x23841e886010d3e) (w 0x38e07188551b0a 0x3d612e82691b75 0x3d407184a307a1 0x67411b803c81c7)) (q (w 0x97c350801881eb 0x1e40b1402f805e 0x156c11488d906a2 0x22c3f280190d42) (w 0xf44030808d010e 0x4b62ad88d88033 0x6ec11d419d83ca 0x69e33881a6843f))) (q (q (w 0x88e2a884db0915 0x1bc43ac853d1256 0x69c6e187210e4e 0x58c0ae80f70082) (w 0x87c45488c1033a 0x7ec0ba419d81f2 0x157c3f2819d0452 0x2a4c47086010032)) (q (w 0x2a4c1e8401987a2 0xb6200cc0190552 0x67607883e118ca 0x6612c80e30031) (w 0x1762071c1d70339 0xf20cecd4d1256 0x2a40cc42278492 0x1c8400182328153))))) (q (q (q (q (w 0xf7c37f86fb0262 0xd6c1ae8d0707aa 0xde4206837b04a6 0x6ec1c741318672) (w 0x33c02680ca8333 0x2eb42f38a22809b 0xb6a065c66d024e 0x54c1c640cf8856)) (q (w 0xcf41ae423b84ba 0x95c087425f81d6 0x10643fd42a3894a 0x5d2154c0e9020e) (w 0x2ce411e81eb04de 0x9b209dc13d0276 0x9be1c683930ace 0x1fec4b4810702d1))) (q (q (w 0xc4056858904c2 0x12c0a385b7097e 0x17fc35188d3115e 0x23642dc8601011a) (w 0x4ea056c5550732 0x16e440c80ad02ce 0x2b62ed8601011a 0x1e744e8825d01e9)) (q (w 0x25a404281351556 0x15cc2c4813d0ff6 0x16dc2dc80311032 0x236435188430096) (w 0x17fc46b85550732 0x2b44468221011a 0x7ec3aa40318c02 0x1e7411e81748097)))) (q (q (q (w 0x9641108141026e 0x2062056c03111a2 0x22bc06782db0502 0x3d646882590442) (w 0xd141c9813d1a71 0x234412c82210d3a 0x63c13641078062 0x88442180ad0fae)) (q (w 0x3d444f88d104b2 0xe6446c8031020e 0x4dc59840ad8aaa 0x2b403b8083008a) (w 0x234434e822104b2 0x16e441640ad8062 0x10741a282db113e 0x2364457838d0726))) (q (q (w 0x234434e85550732 0x41e02d88d081eb 0x90c09741358062 0xb4433e834d0f3a) (w 0x206409e80f504d2 0x3d601888d10b72 0x107422082db113d 0x206409e80f50722)) (q (w 0x234434e88af0b72 0x15541cc88d90062 0x180c0b740f5826a 0x274209dc2b1026f) (w 0x4ec52087fb12d2 0x137c0c584211086 0x1a8c1f186bf1706 0x33c40c813d17ee)))))) (q (q (q (q (q (w 0x3d41d0889f05b6 0x236405688af026a 0xc446885550732 0xcdc5dc8136819f) (w 0x1afc0c584df019e 0xf8c16d8b830842 0x4d407a83a1113e 0x236435188af015a)) (q (w 0x2b601885550732 0x10bc1ee8ad31795 0x29f2067c3390d46 0xfa42b987fb12d2) (w 0x62c35d82af07a6 0x1cf4167828d05aa 0x28425f8337067e 0x109c15b82a90b66))) (q (q (w 0x210c4578155113e 0x172c2dc881911a6 0x1a8c0a3803111a2 0x2b444685390b6e) (w 0x3d62aa839911b2 0x33745ff80cf1a09 0x16dc07a80b1072e 0x1a8c46988af0a72)) (q (w 0x2364056888d0062 0x249a018c5550732 0xb1a013c029004e 0x13dc2ab40ad87ba) (w 0x2cfc6688c88819f 0x9646c240f58602 0x4de1378174826b 0x4ee1c782e704c9)))) (q (q (q (w 0x506214863d1259 0x101412882350241 0xabc0cf81ea8243 0x31a028c23900a2) (w 0x59e0c48621050e 0x9920cfc1fb0ba5 0x34022405180a2 0xb4a006c0170026)) (q (w 0x4e11b80950336 0x1a5431782370ba1 0x1dc0418108802f 0xb1416581ea80ef) (w 0x1de1a680768107 0x8a412e8153027d 0xc601888c48213 0x11419b820d06dd))) (q (q (w 0x4540a7837b0922 0x47c00e413f8da2 0x47e1b980af084a 0x47a0a9c6cf08c5) (w 0x984027411f839a 0x25c0538064809f 0x32026c04d019a 0x310c1d640658156)) (q (w 0x33146e140a78672 0x153c2a885790052 0x122c6618232841b 0x2b40b781808487) (w 0x4e31780128303 0x11a134c48f1a01 0x174c2e884870d1e 0x9be30c80478cce))))) (q (q (q (q (w 0x5400580110089 0x225c15388048017 0x4605788d911ce 0x141a00ac06103d5) (w 0x2332140c57b13ea 0xa1e01d82070bfe 0xa364fb84871711 0xaa641181cf0fc9)) (q (w 0x23e42d785a7022d 0x17fc4684117839e 0xb1e07b8116858b 0xb2e0da808b03d5) (w 0x1892137c3d304dd 0xb5c229820f056a 0x28f40e984251806 0xb3e01887da83a7))) (q (q (w 0x23ca169c0f91a79 0x17442ea8619090e 0xb5e2e581fb0cce 0xb661b5864d0f59) (w 0xc12177c5cb0525 0xdcc057857d16e6 0x2e422a42f18fd2 0x12fc3a480e719a2)) (q (w 0x7941b980af0a1a 0x15bc2a940b98a22 0x12cc0ee42f786ba 0x15e040807500ae) (w 0xc161ee86a701a1 0x298437b85870e6d 0x79447c431197de 0xc4e08a81510fa2)))) (q (q (q (w 0x1fa42d785a7098d 0x25146024315839e 0x116469e431986c6 0x2abc1b7431b8af6) (w 0x2c18c431d8216 0xc7e24884ec8633 0x9a2190c3471309 0xc7a040c2450102)) (q (w 0x14f433942698c8e 0x15e4245431f8682 0x122c2a843258aa2 0x41e3008106864f) (w 0x1aea0a2c1450431 0x1cda10cc6bf057a 0x4645e1432995b6 0xdcc05785d91a9a))) (q (q (w 0x2fe05f87368657 0xcb618083e708ad 0xce45bb81531785 0x53c1de415383ca) (w 0x25ec1ea81528667 0xf20a9c1e5134a 0x8f40f5433583f6 0x47c40c423d810e)) (q (w 0x288a08fc8d3111a 0x44c161433f9496 0x19406641139652 0x32032c1f10a5a) (w 0x72429680650a42 0x182c64c84b0819b 0x9c37a42c38c1e 0x2eac206870b0aa6)))))))) (q (q (q (q (q (q (q (w 0x298419c838b041e 0xd0e0da81428683 0x11421a7c23703d5 0xd4634a86210b96) (w 0xd56102835308d1 0x23a148c291053d 0x7c40a885210156 0x83c5d0408f8016)) (q (w 0xa7e4ab842704e6 0xd8e1ad8dcf06b9 0x1262066c1f10199 0x12dc49d43718d16) (w 0xd2c1c843778c5a 0xd2e0058d2b055e 0x188417a8a810019 0x93612688d086f3))) (q (q (w 0xd2a009c4170025 0x374c1c68017046a 0x227c2bd88a886f7 0x7cc48881048707) (w 0xaa2082c00b093a 0xaa60e280790686 0x5c11f89110e61 0x172c549859f0a0a)) (q (w 0xd0e00581f317d6 0xc5c49e80910221 0x29a423482ab0136 0x26e00581f3081e) (w 0x1274207818d0209 0x7cc0a141058016 0x50e31c8c708223 0x5440c781a10695)))) (q (q (q (w 0x4460dd869f0222 0x1cda0c6c6f30089 0x1722155c3dd07da 0x154c35d8671032a) (w 0x3e44e480f90a9e 0xabe00582ae862f 0x27021a5c00b1221 0x2c20143858016)) (q (w 0x94600582508713 0x1af21c7c00b0815 0x2c59143958016 0xe7e0058b368737) (w 0x2d1a1d0c00b14d1 0x2c21d43a38016 0xea60058d2a874b 0x29aa1d6c00b13a1))) (q (q (w 0x2c51c43b18016 0x61e00581868767 0xb9a0c4c00b0311 0x2c03f42e78016) (w 0x60e005818280ff 0xb32116c00b0459 0x2c02842cd8016 0x59e005816680a3)) (q (w 0x4ea090c00b0241 0xf6c63e400b8016 0x20a41ae839707d6 0x11b209dc33901f6) (w 0x37b415743b58696 0x5345a0838e877b 0x63c1da414d8b96 0xdea1dac38503e6))))) (q (q (q (q (w 0x1f121e1c1510752 0x235a049c76b0126 0x8f410d43c98ab6 0x242c21f81a114e6) (w 0x1a7412c85cb144a 0x172c12c85f48437 0xa161428b78879b 0xf660f9838f08d1)) (q (w 0xe141da81a1071d 0xe4c03b8136870b 0x1de110869d04b2 0x4a209bc4471539) (w 0x146c0064129866e 0x21c03d8044871f 0xe4e42882ae810f 0x20ea1dac03f0089))) (q (q (w 0x95450943e78316 0x1bd41fa872d0536 0x58425e81190e96 0xa6e15c8373015e) (w 0x2bc39b88e9067d 0x83c474433f86e6 0xb0c49b8ae7041f 0x7942d584271372)) (q (w 0x5ac525871487d3 0x10bc1e085a51206 0x16c41b980af0d56 0x3ac0788999004a) (w 0xf32012c33906b6 0x5440ff40eb8d3a 0x7fe10388e082d7 0x239c64c829d1145)))) (q (q (q (w 0xf06307860b0962 0xa7a0adc15b1139 0x1f9a14fcc0f0232 0x5ae3fe87f102d6) (w 0xfc644781111035 0xd8205fc0ad017d 0x233a1fac6d718fa 0xa743f2415b82b6)) (q (w 0xe04347841287f7 0x6ec10f8265005e 0x225a017c2590372 0xfc445040198032) (w 0x24b21c0c8c70ffa 0xaec05681790772 0x9640948bb08773 0x16ac1ec88d10ff6))) (q (q (w 0xfc622081bb05aa 0x1332012c3dd0049 0x4a43fd43fd8672 0x4a60dd8111124a) (w 0x100e31e84371259 0x101619c8b7708c5 0x3032204cc2b112d 0x32ba205c3df0862)) (q (w 0x52e34f814b069a 0x3ac4478beb1115 0x57c0e3813281d7 0xcf4000801f02c6) (w 0x3c41b0835b0466 0x93612688e0838f 0x172c00b834b0725 0x225c3f8880f03e6)))))) (q (q (q (q (q (w 0xcec1ed835a869b 0x56e0ad88c48677 0x83e213820f1371 0xf6e47a83d3018d) (w 0x103644e80b31115 0x2342066c08b0199 0x2cc44744118ab6 0x2232209c8e11142)) (q (w 0x263220bc89f005e 0x1066250825902a2 0x154a212cb4d1a0d 0x10a601389a50b82) (w 0x143a218c0f909c2 0x58a21bc0f903b2 0xe040e787e9058e 0x5cc07c8431086e))) (q (q (w 0xb1e450829d11a2 0xb1c1e583db0825 0x832163c8e11142 0x2b2c19e825f01aa) (w 0xfa4106c04101ee 0x3e40bd88f902c6 0x9341f4c1e50b62 0xd32163c173058e)) (q (w 0x248411f85050b62 0x2a4c5f581350b3e 0x10dc21884a10b96 0x2b2a1a6c64f02e6) (w 0x15f407b85b114c2 0x7645df81630082 0x4140fa443781e2 0x1b8c3f889a1005a)))) (q (q (q (w 0x10ee1e580b30372 0xa6a21fc3510795 0x27ac0b081230852 0xce415380f911ea) (w 0x22a4017889702c3 0x5cc1a683cb087e 0x8340b1402f858e 0x8360f280f911f2)) (q (w 0xbe0b983e9005d 0x9c03e8a890aa1 0x1a6c19c80f909c2 0x156c446429b8942) (w 0x5cc14d8135069b 0x156c20b429b8942 0x1c842788454882f 0x1bc0d38dc30616))) (q (q (w 0x58c383804101ee 0x5ec07c829702ba 0x30c4cf80cc80df 0xa6a14bc8190ff6) (w 0x365a017c2c7005e 0x3234511807d03c6 0x156418f811511f2 0x12844698cb10a6e)) (q (w 0x12c41e0869b0672 0xbc307860d11b6 0x193c10d402f82e6 0x2274445840d0376) (w 0x23240b981610537 0xfa401788cf118e 0x7843db416182e6 0x2b9c0ba84550116))))) (q (q (q (q (w 0x83c1d782490456 0xdcc21389b913d6 0x5ee0bd844d1192 0x205c3db809d0151) (w 0x1bc17981cd03c2 0x2894466890b093e 0xac2b18d85079a 0x1a7412c88c90b96)) (q (w 0x38c3fc817b1116 0x231446388c902e6 0xbc467816102b6 0xae44bd402f84f2) (w 0x1fa408b406f924e 0x6c21b8381039e 0x234411d814b05ca 0x104c14e83a50376))) (q (q (w 0x223c47081731142 0x12b4126409d8aaa 0x1bc6d0809d07be 0x27614c82b101f2) (w 0x353c11f85050725 0x1a6c2e58a9317d6 0x3e403740a98942 0x129a0a5c02f022f)) (q (w 0xd841158971090e 0x1fca0bdc3eb02c3 0x193c054416b82d6 0x203c21d834b03e6) (w 0x10f2054c2b1110a 0xe940cc41e18752 0x1a3c0f088110333 0x5ac0548259044a)))) (q (q (q (w 0x16c4250869b0562 0xb22054c09d02f6 0x964112868f0332 0x1a6c15880a9069a) (w 0x2a607c809d0942 0x15a42c687570ee1 0x1d444b884db0916 0x1b3c1b081e50462)) (q (w 0xf7c14c817301c6 0x52c01780a901f2 0x2a408b80188153 0x129a00cc02f013a) (w 0x58204ec4870456 0xec14d83df01f2 0x640ff802f0296 0x47200cc01907a2))) (q (q (w 0x236c07c892704ee 0xa7a017c373015e 0xdcc0578339032a 0x8ac50281768153) (w 0x6401780f9124e 0x45c2508476822f 0x61a017c019005e 0x34293809700ae)) (q (w 0x11044cf81b30c46 0x1ff440d8af902a2 0x37543dd8437062a 0x104c14e864f11a2) (w 0x155425880191142 0x3e4017888f1166 0x67406a8324812f 0x1bfc3ac80410266))))))) (q (q (q (w 0x6c45f8815d02c6 0x25c12681e50b62 0x12c400c88b301f2 0x10da04bc555005e) (w 0xe3a08bcbef0aaa 0x60c04d414b8a4e 0x159404e85528137 0x52c04d409d81f2)) (q (w 0x2742b981f5133e 0x3e46ea87af159a 0x26e13888850fe2 0x2765f58cf505bd) (w 0x158c00680571531 0x267c57182d1012a 0x15e3d887f302a2 0x375402b85b11021))) (q (w 0x26c152828901f2 0x29e40974057822e 0x13f40ee8045091e 0x1a545f582df144a) (w 0x1284059864f0b96 0x15e02b834d0592 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614015387373118663031096323856187396),(3,100609676443681),(4,1843287),(5,609123627862609962203474067496),(6,14631420108),(7,824245601549320222),(8,9298167919532173131801),(9,1139505824017817640),(10,828759099465596937),(11,139103388934184),(12,5608368700840147746841),(14,262463238002880242657853120534),(18,4612122900030527283225),(19,37936842579973),(21,1139543211977130070),(22,9335047910076594757686),(23,626462645249575406257379385369),(24,123159664861280),(25,66800826099900788803485832),(27,132506654711860),(29,2072663),(30,792724804889280552),(34,9798992004),(35,1062952877159055412),(37,828762946682650664),(38,4868318109604165922084120947654791),(39,963854438668599336),(40,56221839806623085169639464),(41,689131016330182780),(42,33854018477706640271704105),(43,5132021623007393365690450337669145),(44,106115153920052),(45,15503646772),(46,72846562344937013604958260),(47,59847953106111429574983815),(49,123709421002838),(50,596752993067360545410701729928),(53,22541666271237),(55,30240126902292),(56,508960090381066257),(57,66497856775239681491230772),(59,8523220004908327936040),(60,9297843639466133823521),(61,9195020328),(62,238718269719232517),(63,9076779987195460681878),(64,707146515089498164),(65,1067454278367510568),(66,6789122481387425939589),(67,9799016488),(69,9731907624),(70,10268778536),(71,72845713664078841734471825),(73,5756068733878559744024),(75,626467181045814827291536433177),(76,8892393619496854085817),(78,72544072541018188523233430),(79,72845898136035275568423069),(80,302088200514816231442559287346),(81,5838708761),(83,4612190472166879698964),(84,3911002507842330894361),(86,68723436593172),(87,1491011),(88,68723168157741),(89,139101174423664),(90,1040432129908023431),(92,2150175605558518035345051746508817),(93,30240126869509),(95,170158797070188605132299327490936994332676),(96,15503908903),(97,1008889889078911009),(98,60479314100286),(99,139104395731132),(100,1085473623739867271),(101,3800475183379724541977),(102,8892312515668482334760),(103,47834259382294),(104,68727664812092),(105,32039338422159089756004377),(107,15033262167),(110,7748456757111532191891),(111,32038858784290777862602780),(112,12684599388),(113,3911007016939516305433),(115,15089733920108537126920),(117,8781690566680533975080),(118,16107708528),(122,122105418783585388707782694),(123,29138735931397),(128,84122639949876),(129,86321663205428),(130,77380587593326033642971293),(131,1008906928287809577),(132,968374534258720808),(133,86321663090740),(135,130857387475110),(136,7932969247039175237672),(137,1393962651314563480906905926676423795336871968),(141,8302030241950000717958),(142,262463237633904821090837110809),(143,8264961087021922131993),(144,9076667382909312073768),(146,123709420994624),(148,37222745077942598937479519915854856217),(149,80273342496881),(150,138552894521440),(152,144296839129371816159864810553103289139224),(154,127006882062376),(155,6752296548884087488657),(156,689133764974657566),(157,36876148455716935501586436),(159,332155471315893066116915462595522060517416),(160,68726389481519),(161,309519166071403799054708588588),(162,9076766462650870865972),(163,8187994189),(165,14631444625),(166,72846303896838805656936601),(169,2150190462954056241911740909166612),(170,12953264180),(173,963838496421363776),(179,1153060609002889409),(183,4132561606655657492524),(185,67),(186,828753601908244520),(187,16106651689),(188,262462633466165444101101944862),(190,33853944744784538091667500),(191,1153060609606951132),(192,309518862548492140661449261076),(194,37782842869974101360107545),(196,139104395731121),(197,68723839303727),(198,57429880105957135337177220),(199,106114751766568),(201,963854438668615732),(202,238718270792998917),(203,32039928785531688605392916),(205,97318390079528),(206,14942277067156016381956),(207,129755525840936),(208,106114751782952),(210,36874451373274902995132439),(211,238718819139371012),(213,144295842208419548150852506649060173922333),(214,4026966021),(215,1139548159443697837),(218,106114751537192),(219,68723168157725),(220,132504104607784),(221,106115288719400),(223,106115287646248),(227,48522460568963067162233516689182662681),(228,132503030603816),(229,123708011634800),(232,132503030849576),(233,262474119515861905838128300063),(234,139102583504926),(237,97318524297256),(238,118210789040275),(240,7932924208294994952351),(245,828759099466383400),(253,11073388584),(255,126458199507046),(256,262472305721362672613656346644),(257,35738087759892),(259,139103657705574),(262,1967606677190643460124649269215257),(264,9002853371271070253108),(265,9002839860471919697972),(266,2535563672762327775647406762737694),(268,68727664771117),(269,8855477593009728970792),(270,563017579560869933),(271,8892199938872541511720),(272,101717107744808),(273,1459217412061822980),(275,792723703497818151),(276,101717106917416),(278,139104395730996),(281,1315075283132653572),(282,100617059360808),(283,11611185192),(284,96218475716648),(286,101166882005032),(287,127005338427432),(288,11611185204),(289,2804215871770080878596),(290,11074052148),(291,9445818447607085523036),(293,123707272642614),(296,106115557081140),(298,10847144907794660253702),(299,127004801294376),(300,127005875298344),(301,101716034101288),(302,100616522227752),(303,29139474259987),(304,101715093651496),(305,7932924208295196221575),(306,828759099600830504),(307,132506319167540),(308,72542670448838854461759540),(309,819750800901324841),(310,828759099600601128),(311,738650268446990388),(312,833265996822650921),(313,2398355985748178935849),(316,1015895),(320,68725986787348),(321,864792845495762985),(322,91300921871206619983361405282044152583069686500106244),(323,139104328925398),(325,309517049897758600598919823390),(326,90168342839356),(327,3911007016939650539545),(328,307042379113811718018055897116),(329,124257967702056),(330,9076766458802043297844),(331,344405802861154856993196431365060386078748),(336,68726859161631),(337,130857386958888),(339,3911146629077854822425),(340,41875043063189804418977480918052438049),(341,14610384314609596538926),(342,45634095079462),(343,12483674284),(347,563017027993190445),(349,68723033874452),(351,20771337528032665341440065392437608468),(353,7181353025),(354,126458870505568),(357,869295894159302696),(358,477900472504160119234267160729),(359,123159664394264),(361,563009333559205913),(363,1040400239573762088),(364,4949373464363082005256668273082396),(365,4612145421877625995317),(366,17614360195764928077464281604348329988),(367,131956899242190),(369,8080529675635695755414),(371,12819341489),(375,127006746771496),(376,279806488991789439804267298845),(378,134156593717453),(379,1062900093151494164),(381,35737282355232),(383,508942495711961105),(386,68725986779189),(392,309517049750004482032439181316),(393,532362277302533494998431088693),(395,37783064347989978378477593),(396,74357793311844454106284164),(397,9003029011654389800980),(398,604181237028121879175312220212),(400,74357940935341591244529716),(401,2535563667321644988466722431680556),(403,1459211364345217028),(404,2150098843603384418182525373112345),(405,122407318197095717618630660),(406,562985690569449504),(408,7382507579),(409,9076766473647597805703),(410,792724803009544232),(413,32439150026772),(415,144296672407940112621933042039261132537860),(416,27808466970370566084870168),(417,626470203950943438936680407080),(418,12282388532),(419,12550823988),(420,12013690932),(421,106115691282591),(422,118209714585654),(423,828759100070363176),(424,1139543212378464281),(425,106115288473640),(426,58337681405927364815429672),(431,414364154623983636),(433,2515281253486273275493363101171732),(434,101715899752500),(435,846777896022474804),(436,9002857885867223318580),(437,9002857885867223187508),(438,9002839868169239298100),(439,9002857882567748780084),(440,1139540462862303411),(442,8892109854235006476424),(443,1139544860908953788),(444,76473561187227783176618141),(445,626472015826900229750252552232),(448,569483248852803340241245290524),(449,1135030264285339712),(450,9445602261633114284072),(451,139102583488540),(452,139100905914525),(453,548888),(454,855785096552431766),(458,139100905914420),(459,67073900716079),(460,139103255052384),(461,9335137974922719256721),(462,101717107744820),(463,119861197504711),(464,58337681405932864185557137),(465,76473561164703735578198173),(467,15089914069592599502880),(468,105015642783903),(469,2150098845719262843409411208265734),(470,55314776489014043176312982),(472,5132046386646391644934576515743889),(473,1153054009718202557),(474,9798975495),(476,20771459326489037799536723686439763988),(477,16912449560),(478,465518049390856844449347174540),(479,123709420666904),(481,626472016749237433436602621992),(482,563009880362090521),(483,8523251546600273862791),(484,131955824656480),(485,16107044928),(487,563017031214342189),(488,16913186940),(492,58337681387912967446847645),(493,9335137974913792909337),(499,20771337532985030035273861553694343174),(504,2497946190632353257718702646544272958041686041),(505,563000535318700052),(506,2150083986811755719100389889572868),(507,307041168527758110209454997532),(508,963876431518736470),(509,1013416029232005144),(510,17614360195764928077464282705336410133),(511,9002839860471583375411),(512,139100906020916),(513,68726389334047),(514,144296838723723622877905582458428570394628),(515,68725986828341),(516,117659959001142),(517,35737819324461),(518,9335016333195713445942),(520,126458266435680),(522,139100905775156),(523,72846303995870162327093288),(524,1040449723704795176),(525,139101174472756),(529,122105418783585388170838045),(530,262472607583828645553581236270),(534,9335137992517053186208),(536,30831187365791159141335065),(539,29319624262902701306912793),(540,25994303446171228477571096),(542,7932955736241568268447),(545,1008892088639037473),(546,68727664648261),(552,1099008066617516057),(559,1080964526083833880),(560,14905478176593689411616),(568,3911146642273403969540),(569,123155503112216),(571,8523364144829711179829),(573,3911083585281550499844),(574,869299743725125656),(581,178125984538628),(584,1080950232232017972),(585,15100739608),(586,123705259376664),(587,37782326352131738525089820),(589,98530332310453589293457414),(596,103366374359080),(599,4612145421877625937973),(600,7181353014),(604,562985691240636457),(607,15053020595190753755202),(625,309517048606315360509791363093),(626,855785096552194183),(628,9298122869237550063666),(637,355810759982284808),(643,68725986967572),(645,123314603042287727034376258),(651,138548934877277),(663,2535563660369472862852026797801476),(675,1135007168904003638),(676,117659958771766),(677,262472607583828640053606932484),(678,139102583390224),(690,50581091942425),(692,745492),(694,100615582687284),(696,123709420699676),(705,56628540227631),(718,131956496580720),(721,4219246330294658346999938901147780),(740,504463086280081412),(748,1823994134176776196),(750,4612190474915994329141),(751,126458938441830),(760,35737349382169),(765,15053020599040051101762),(766,67074706038837),(771,139102583783488),(777,391835709247488007),(778,309517048753889308151665393689),(783,1639371844329504812),(785,1139542661952815261),(799,13503521126143398363185),(803,106115556941876),(805,131957436039342),(814,1040379346839592985),(815,833201118925619224),(819,2007092),(827,9445872513898733871156),(841,9002857885867558862900),(852,1040379347040919577),(857,846777894210412596),(866,1022420481855488052),(867,9482766002593492795444),(868,1022418281489924148),(869,30830818381368988665061396),(870,292768064666312729),(872,968361341596360756),(877,53881573204018),(888,1751936540138848260),(891,1787965337157812228),(892,1139530566855147724),(893,1751958533056086060),(894,1769972931565568044),(896,131955757334569),(898,19948751844240868136501252),(900,3186967),(902,3252503),(904,72845455265533977341075592),(905,3350807),(910,3318049),(913,3219749),(914,1139516820879081524),(916,3350821),(919,3252519),(922,869298640253255708),(923,1783483730447679532),(924,77380587498732847335899188),(925,1819512527466643500),(926,1842030525603495980),(936,50581561843732),(937,828760198508224564),(940,3318085),(942,3252551),(943,4949373464362417805378079053742104),(945,27381252195),(946,14610298737421724516418),(949,85772107948053),(950,5608481308422950846488),(954,262472305868972655100534734878),(975,1112492474402766900),(985,562985691710398496),(990,121508718878740),(991,9002857885865813893172),(996,5839020087),(1002,1139543210634780829),(1012,62128917159968),(1015,1139511871331786804),(1019,15167692852),(1027,4990076932854822116570024523276296),(1044,32989040255005),(1047,138004212793406),(1050,562980193548083220),(1087,463906499438485545),(1097,1153054011731837073),(1101,35738154696735),(1110,2150158270771006118240176891420676),(1115,65965089389670053909351535265074847765),(1119,126458199416918),(1134,436884901674164241),(1142,131956831862838),(1146,32989040255001),(1148,29139205824534),(1149,131401304367238),(1151,67077793439806),(1152,60477502054422),(1153,34088551882774),(1161,113260906021007),(1163,10268442710),(1167,9224362942036186472595),(1171,30240126828564),(1174,8389509182),(1175,869283249036443676),(1179,35737819283488),(1183,1153060609002799292),(1193,5839028244),(1195,30240126918697),(1197,1153060607593439420),(1198,7932964725840985636894),(1199,562980193548083225),(1203,1134990675491397656),(1209,131956831617048),(1211,68725986730013),(1212,35738154885152),(1213,32989040254996),(1214,8389361724),(1215,8389492796),(1217,35737819299878),(1223,53330877587481),(1228,32989040255012),(1229,3911115110478942609412),(1231,1139531116677685405),(1232,1153054011261837488),(1234,247727118711201797),(1235,34088551882790),(1236,58035154740059337426911374),(1239,53330676457501),(1243,8389492828),(1245,123158187925568),(1246,53331817308189),(1251,9003029011654390005852),(1253,436884902009708561),(1254,50581091942420),(1257,117660629868608),(1258,436871705521209361),(1269,30240126828569),(1276,47833453633555),(1278,53330877587476),(1279,37386952409108),(1281,29140413874201),(1282,139104396042404),(1283,139103388934308),(1284,1315075283132653581),(1285,864776896871931929),(1286,53331817111572),(1289,33539064520742),(1290,247720521641435143),(1294,819740900598718518),(1297,30240126844950),(1298,127008761110663),(1312,8389042205),(1314,819740904289386517),(1317,14647012062339038109700),(1318,68724979900436),(1321,7932969247039175237786),(1323,33551491928950896100589612),(1325,391843405828882440),(1328,6174449683),(1329,138549069316183),(1335,68727060881470),(1336,20771337597365468528672609921581719598),(1339,7121289990348714803263),(1343,1153060609606951100),(1344,9335151509363181977757),(1353,15503909030),(1356,7637672709877039988872),(1369,1071970524056510609),(1372,134156593676493),(1375,132506655056079),(1383,2287643990609495269397),(1386,34088551653395),(1388,9999892548),(1389,14647012054642926542873),(1391,7010591510957521100953),(1395,3691388975),(1396,7674638256169058181253),(1402,47832447107091),(1403,68727664689229),(1405,30240126787609),(1411,8187682863),(1420,22542136057861),(1427,105007723020320),(1428,68723839295520),(1439,14905446628855839596585),(1441,981902380337037398),(1444,9335151509363718848605),(1445,138549069316193),(1446,1824016129711505474),(1447,1783483733065171010),(1449,53331481591825),(1453,1135007168165814326),(1467,463906499438460975),(1472,262470492185059298080217792516),(1499,32039744295566358048260140),(1501,8389402691),(1502,32039928772019790211653652),(1503,436878302859436054),(1506,15033098307),(1513,15100198979),(1514,292756517445337105),(1517,5756068777312087449624),(1520,1139514613868953628),(1525,15973802199),(1527,548917),(1539,139104396001444),(1543,35737819324438),(1545,292758717542432797),(1551,134156258173124),(1553,7637744768021773295752),(1554,9335178535360133562461),(1559,262463237744553761983627837444),(1565,981897982155882520),(1567,563017029805056045),(1577,1008926177124515936),(1580,292749920375586836),(1581,9335047910074916995096),(1582,131956831944768),(1584,56628540252207),(1588,139101979517073),(1590,309517049787010571166800076853),(1594,391847256133115929),(1597,436884902143983641),(1605,463904850171043881),(1607,1819512527936544812),(1610,869283249305419806),(1611,47833453879321),(1612,67077591801911),(1620,105561505751093),(1626,16912310364),(1627,9334903781686459678748),(1632,1157564208629153856),(1635,126458199195689),(1643,1035947774888738918),(1649,869283245211238428),(1668,15100371030),(1688,86871619936280),(1693,7382458423),(1700,702645111263600673),(1702,1823994134646661126),(1704,8264965591174996852832),(1705,1842008533156143110),(1706,67077793103919),(1716,860288146021327007),(1719,88253540411941717050294276),(1720,58035154753570136309022862),(1721,1008892088639291413),(1726,1035913686403563541),(1732,126454038077464),(1741,16174915748),(1742,1008892086827352157),(1750,508960088569397265),(1751,309517049787010571166598676524),(1753,508960090381033489),(1760,292768063391260689),(1764,68725986926624),(1766,307041168638452088749129244700),(1768,32040113230447832239292460),(1770,436871705521192977),(1771,3209981195944777162772),(1773,132506654990502),(1774,436900295508213808),(1781,8080529676185585819790),(1789,968389381894627487),(1790,131951596216344),(1797,126458870415447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612651 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ec3b186db18f5 0xeac19e825f01aa 0xe9c0ae81630082 0x2afc1bc409583ca) (w 0x3e404a409b8d2a 0x2fbc2aa84b1022f 0xbc04b801900ae 0x15e1a883c8805f)) (q (w 0x4be0e682fb0651 0x25c017860300ad 0x30408e402f8032 0x15e47388c113d6) (w 0x128405a81dd0089 0x824197853315d2 0x23ac5a58057112e 0x375440287c30c06))) (q (q (w 0x3e402b88c1086e 0x72a04bc8a90aaa 0x225c04b88d90c06 0x22a400c88e100ae) (w 0x2540964057805e 0x230447380f900ae 0xd2a017c019005e 0xedc2e583a1140e)) (q (w 0xf4c6e6822b0f6e 0x23d44f582a71baa 0x22740ad881701f2 0x2a44ab8afb04e2) (w 0x2324455801906e6 0x15e01781ff0076 0xbc01d86030819 0x45a02bc01900ae)))) (q (q (q (w 0x233204ac8ab1192 0x180c298820b085a 0x166407c8bd50f6e 0x38c3fc8095118a) (w 0x2324455801900ae 0xf4200cc02f0076 0x30ba00cc019005e 0x1bc0918119134a)) (q (w 0x3c45df81d90676 0x62017c373015e 0x2cc40840578bfe 0x103c0634095901e) (w 0xa442f189a6812f 0x23d403780a986c6 0xce42c1802f01f2 0xf6c451402f8032))) (q (q (w 0x642ff83cb005e 0x2cc65b80c6805f 0x267c03240b58796 0x3040e780948183) (w 0x1ec404585330392 0x2d2204ac3cb03c6 0xd6c17b845107a6 0x1040d386950c42)) (q (w 0x25447c816301ee 0x3e421b80b50fe6 0xbc5f780570796 0x1fe404b88cc805f) (w 0x232445582a70bfe 0x17fc2064057913a 0x9e400c802f00ae 0x1012017c0190c02))))) (q (q (q (q (w 0x303c205845307aa 0xdcc05782c3084e 0xe7c6fd4057934a 0x2566038d9b0d1a) (w 0x15e0f285ab00ad 0x16c42d58bef0419 0xbe00c802f00ae 0x2bc1ef83d507f9)) (q (w 0x15e19c8b7706e6 0x2664159841f07f9 0x54c02b845708a6 0x2ddc1b980af03ca) (w 0x9e446440578672 0xbc3008018812f 0x69c6b78a02805f 0x1ef40bf40b581f2))) (q (q (w 0x1884228868714fe 0x17fc1e58cc10d2a 0x35411140c181f2 0x1c9c3788759033a) (w 0x10407c80b50e42 0x3e40ae816301ee 0x156c14b88d6816b 0xb0c07180b5039a)) (q (w 0x17fc01780c10aaa 0xac46640c18032 0x17fc06083990076 0x22ba060c019005e) (w 0x30206ac27917a6 0x6401780d50c02 0x3065748044805f 0x2a206ac2a7086d)))) (q (q (q (w 0xce447a806f0b06 0x642d580d501f2 0x1be01788c111ce 0x1bc44b82a90169) (w 0x35440283d11152 0xbc46088e70b56 0x16c402b820c80df 0xbc47388c100de)) (q (w 0x6430080190b56 0x23642ad83d08033 0x30200cc02f0032 0xbe0fe832f0192) (w 0x2ba402280750099 0x292c0218a22809b 0xaac056833f017e 0x1824169404392f6))) (q (q (w 0x1be0b9843080af 0x154c222802908e1 0x15ec16983c50a76 0x1a8c03784b10a0e) (w 0xafa037c0f90032 0x16ac03740a9815a 0x306043803c80df 0x2bc4d28a4b02b9)) (q (w 0x14cc01740c986e6 0x14ec222817c805f 0x15ec28382d30aa6 0x3e415d85ff17de) (w 0x1bc00c86a30b5a 0x35610e8c3e80df 0xaec35183970085 0x2d60b980b48087)))))) (q (q (q (q (q (w 0x1ff43fc809d0fcd 0x5b448980c0813b 0x205a060c1bd0382 0x274060881b05be) (w 0x195405b841d05f2 0x13cc27a81ed134e 0x95408a81430d72 0x154c636871d0e5e)) (q (w 0x1cec39b800100fa 0xe5c02180270456 0x5cc19c897b124e 0x71405682bb0d46) (w 0xf12013ca410c9e 0x13d432a80bd1412 0x7b417085690b7a 0x1c6c58386391aaa))) (q (q (w 0x1c3439186fd0ef6 0x57c099870b0e26 0x1a8c001800101ee 0x3aa000c0ad0576) (w 0x2a427982d50c96 0x50c2c2892d0eea 0x5cc05682bb0aee 0x90a001c64f0702)) (q (w 0x26dc2b285530c36 0x290401380010006 0x2d403780190576 0x1c2439481c68003) (w 0xe30f878d0f22 0x2272013c411118d 0x276462806380c6 0xf2c013895f082d)))) (q (q (q (w 0x13ec63640a9813a 0x1cfc0f6830d014e 0x1bec00f80230e3a 0x249c1cb80430e76) (w 0xaec351817312f6 0x27420b80a9015a 0x2d400083cb004e 0x86a000c06f0032)) (q (w 0x8e445801f8376 0xa000c0f90001 0x20d44be897f0b16 0x89a001c2bb07de) (w 0x4540a48a23010e 0x20643fd81b90182 0x107405b855b113e 0x32410a81c503da))) (q (q (w 0x15dc2c284f30e3a 0x36bc39d87370456 0xce42c18927014e 0x2fbc00180ad0576) (w 0xe2ff83cb013a 0x227c40c81291119 0x3e404e80030ab6 0x603780190002)) (q (w 0x234444f801f1119 0xe32786cb0012 0x206444681b907e1 0x1b2c1dc8009113e) (w 0x6407c80030796 0xa12001c00100de 0x3184058842f00fa 0x1f2463a81270196))))) (q (q (q (q (w 0xf6200fc6a30672 0x51c3fd8bb705aa 0x6e422081bb0146 0x22bc44f8819111a) (w 0x2b42ff83cb0d46 0x3e4004801f0576 0x1bc00c80010006 0x234c0048d088003)) (q (w 0x4d2000c06f0002 0x2344462888d0942 0x227401188c68007 0x227200fc64f0ab6) (w 0x7c00140238ab6 0x7e000806f15f6 0x8e01181cb0495 0x1bc00f8afb0006))) (q (q (w 0x161424540038002 0x7ac115856513fe 0x7e07c806101ee 0x7c0af81a902c5) (w 0xaec056873d0eb6 0x2bec44681bb01f2 0xf2c44f84030372 0x2bec011401f8bfe)) (q (w 0x6400185ff003e 0x12c2001c00100de 0x64001860b0542 0x600085b90002) (w 0xf3c07c81ad07e9 0x32a41f186a30316 0xaec5db4003889a 0x22bc16d842101f2)))) (q (q (q (w 0x137c0c5844d1952 0x241f1897d12fe 0x7e00c806f0002 0x50410182bb02dd) (w 0xf8c4be897f09be 0x400f800301f2 0x62c1fa40038032 0x23d40d682bb0962)) (q (w 0xc00c800107c6 0x180c0c0400181f2 0xfcc2c282bb0316 0x18a001c3e301f2) (w 0x6400080030ab6 0x2fc13a811c803f 0x2ec4ab802393d6 0x8a013c0f90576))) (q (q (w 0x2c44ab86a30bfa 0x27a011c339032a 0x5c40068525091a 0x1dd452983ad09e6) (w 0x161410a817905aa 0xf2c18b85730aee 0xaec00181510962 0x290467180f9015a)) (q (w 0x290444f87fb0c06 0x231440c888d0006 0xaec18b400397de 0x23ea021c0f90af6) (w 0x28940e081dd005e 0x54425085cb17d6 0x10a037c44103e6 0x6400080030c06))))))) (q (q (q (q (q (q (w 0x234c0134003803e 0x22dc011402797de 0x9c01280570e6e 0x8e5f789570162) (w 0x18cc52b8beb11a1 0x94069892c804b 0x266a012c5770b0a 0x186c117853b0b76)) (q (w 0x15942a78553062e 0xaec0568025136e 0x12c45f788c501f2 0x8c00185b10046) (w 0xe00c801f0002 0x184c15d83e307cd 0x8e0048002803f 0x6c1e38d510319))) (q (q (w 0x2844cd88d1066e 0x1fec67186010b6e 0x28c29c8953028e 0x2064446889f0882) (w 0x35c00f85b30d46 0x16e407c85ab1bae 0x640018023178a 0x52c02640018002)) (q (w 0x1f6c35180d08007 0x2d3200cc0010ab6 0x3200dc73b0716 0x2afc54989131bd6) (w 0x94c02485ea803f 0x2dc00f87dd05ba 0x372433681e90dba 0x1c5c00d84d515ee)))) (q (q (q (w 0xd0418886fb083a 0x29c07e80ef072e 0x1f1c0f981110fa2 0xfb435187df0716) (w 0x1f141f187d307ba 0x6435a896707de 0x1f642ad87db0fc6 0x156c3ed85b10002)) (q (w 0x1d4200cc0010fb2 0x6e3e2876b0afa 0x8e000801f8fb6 0x96c1ac83370879) (w 0x1c8404a837b0466 0x1a7c20e84210df6 0xc0c17e84530626 0x6b44bc84570fa2))) (q (q (w 0x267c06687a10186 0x1f7c2d887c70046 0x642ad87db0fca 0x8e00087d90fc6) (w 0x43ec855b003d 0xd2c3148098803f 0xe14006846f1342 0x1f54207899f03e6)) (q (w 0x1b8c0dc87d9003e 0x643f280230fa6 0x1f6c69880010fc6 0x8e00087d90ab6) (w 0x143428881ab1379 0x1e845ed857d0b86 0x1f7c1c581a30736 0x1f8c1f5855b0fb6))))) (q (q (q (q (w 0x1f4c05987d107a6 0x1f9401187c507c2 0x34c400087d90032 0x43ec855b0fb6) (w 0x1a4455c807e804b 0xf0c12d843d0d1e 0x1a5404a82370752 0x267c3e883130d3e)) (q (w 0xbf421240278002 0x109c1a084550af2 0x1f7c1c580c3004e 0x3343d081a30046) (w 0x1f6c3f28025133e 0x1f643f180190ab6 0x10741a040278002 0x4143e8846f0ae6))) (q (q (w 0x6e405986e303e6 0x8c1e980270fa6 0x643f280250346 0x1f6c69880010fc6) (w 0x6600087d90ab6 0x11a200dc0010035 0x1f42011c47d0376 0x6d40fe80230276)) (q (w 0x1c433480290f42 0x15f44e68a0d0aa6 0x1f4c1fd87db0ed6 0x7c1e983ef07c2) (w 0x43e280190fbe 0x8e0008494803f 0x7c012c7c708e6 0x10644b9401f8002)))) (q (q (q (w 0x400c864f0fb2 0xe5c30d8dd0804f 0x15ec18280b1136e 0x43ef838b0d46) (w 0x11dc1a187d28053 0x1f4401487e50942 0x8c3ed864f004e 0x43ec8019003e)) (q (w 0x316c1bb800c803f 0x7c4b940238d2a 0x9400080190c9e 0x15541df40198002) (w 0x16ac00087db0032 0x156c3ed40198032 0x43ed83bf0002 0x23c62d83b0803f))) (q (q (w 0x272c1b087a101d2 0x9600f80190002 0x12013c6010031 0x9ac51180bb007e) (w 0x190c12487d1125a 0x2fac549806f0c66 0x35453080270fba 0x15ec3e287d30f8e)) (q (w 0x1f7c4bb84070b62 0x1f6400c801f0fc6 0xf4c01240058002 0x267c04a822b0136) (w 0x26bc3e285b10f8e 0x1f4c6c48001003e 0x1f6400c87e30166 0x9600080050fca)))))) (q (q (q (q (q (w 0x9cc3ee83d30135 0x64049842710fe 0x103c00d40278002 0x9c3e980c707a6) (w 0x143f280250fa2 0x43f1801f0fb2 0x64301801f0b56 0x162b080308003)) (q (w 0x247a00cc0010abe 0x2b7c40b401b8236 0x1074215822104b2 0xe2c25782db1116) (w 0x7e463800102ae 0x1da012c5610001 0x74c00c4027827a 0xe2c25789d28053))) (q (q (w 0x3772021c00102ae 0xd04115803d05f2 0x260c2d582490872 0x25c3038029084e) (w 0x55c046804307a2 0xce42ed80190002 0x1262af80008053 0xe1440b40298052)) (q (w 0x298c40b404d89d2 0x24bc0fc86e312ee 0x107421a846908d6 0x9244cc89a707a6) (w 0x6e40f5826d0456 0x6202bc00106a6 0x1ba4026806f8b56 0xd4c19c86b50b62)))) (q (q (q (w 0x16fc000808d00ae 0x5d2026c0190052 0xd74095822b04ae 0x5a404280e901fe) (w 0x15c07683530672 0xa400c8001011a 0x63c01a83bc80ef 0x9241aa81750342)) (q (w 0x4e44818a23083a 0x103c03b811502ca 0x7e4037808d06a6 0x402683d103aa) (w 0xb2c2a640358052 0x15f41ae80710456 0x3b41a9833901f6 0x64000808d00ae))) (q (q (w 0xa602683d10052 0xa41c385b10069 0x157c00c804d07a2 0x7c44e40298002) (w 0x75200fc5db00de 0xf4420485b1004e 0x640148001003e 0x96410f821a803f)) (q (w 0x222c000808d06a6 0x157c014801f00de 0xfbc1af401f8002 0x5d46b4826c804f) (w 0x17fc0594029871a 0x1ecc0d28c0e806b 0x15dc31d8323042a 0x2c435f892d0b0a))))) (q (q (q (q (w 0x1a8c63083390716 0xf8c0008157080e 0x7c46388c9084e 0x6e453b404d80de) (w 0xf4c1c286e90682 0x8142d880d1102e 0x2274018835307f2 0x6dc3fc804d00c6)) (q (w 0x1a8c35a800102ae 0x94462404d80de 0x1bc35183e301a2 0x1fe407d8026804b) (w 0xd3c11a822b059a 0x23340dc821f03d6 0x22741fc808d0bfe 0x1344458221004a))) (q (q (w 0x7c03788c70002 0x142d88130804b 0x232400081570b06 0x1bc2138339118e) (w 0x3fc0294027803e 0xa40b4808504ba 0x7541c3813d03de 0x1404685b1135e)) (q (w 0x9c204822107a2 0x15a013c001004a 0x7c0008287011a 0x940ad83d10c0e) (w 0x1022014c06f004e 0x9c3038029006a 0x1bc463802507a2 0x281200fc049003e)))) (q (q (q (w 0x21fc21c82070456 0x12400f800102ae 0x103c41487f8804b 0x322c20e846f07a6) (w 0x1b8c0c4816703fe 0x4012860703f2 0x1241e881d5003e 0xbec5a98424804b)) (q (w 0x55c1c581e71396 0x1240008031003e 0x6f40c88a98804f 0xdd437c83a90746) (w 0x22409b83891502 0x188434a804918d2 0x153400081ef027a 0x23242d881d5004e))) (q (q (w 0x9e02480010062 0x180c46685b10049 0x642d5801f0092 0x1982012c0490812) (w 0xbe400688fb09fe 0x9fc17181c1016e 0x372408a804103d2 0x14bc01f871909aa)) (q (w 0x138c1ab861902de 0x298418886fd083a 0x205c1a080a7136e 0x255c02187f9125e) (w 0x16c42bd83050162 0x290420385dd0176 0x55c46488cd1116 0x7c30086030002)))))))) (q (q (q (q (q (q (q (w 0xa601285ab0092 0x12e401ac00900c5 0x9401480310a92 0x9600f80490002) (w 0x233401389af0ff1 0x180c01280b30c0e 0x64024801f0b7e 0x6602483d104f2)) (q (w 0x205c44e814d0ff1 0x231c2d884071482 0x18043018001119a 0x12400f8019004a) (w 0x12400080050b56 0xabc002c3210003 0x7e0d082ae8033 0x96000804f0fb1))) (q (q (w 0x1742013c211055d 0xf4c30c80298d8a 0x16b40898c7a8063 0x2bc21381e5056e) (w 0xffa020c6a306e6 0x92452d837d01d2 0x6e40f5826500c2 0x6fc09381fb0cce)) (q (w 0x33c24d40438002 0x1bdc29f8af513f2 0x49c1b980af0eba 0x13626c817c8093) (w 0x13e00081930fb1 0x9940ba82e709c9 0x14e000825d0452 0x43338c25008d)))) (q (q (q (w 0x10546a4845280af 0x301c343805707a6 0x26da037c0010c42 0x1de146807184de) (w 0x109c03783bb12ce 0x40fd82610fa2 0x4044fe876c80fb 0xe40e88051008a)) (q (w 0x121c1ca840101d2 0x301c0cf86c50d92 0xe600081fb0c42 0x259c4db80310519) (w 0xeec0fd86670abe 0x4012807d0072 0x2ac0ed89a88063 0x7c409f80230006))) (q (q (w 0x199c20a899f0da2 0x1f12001c0010fa2 0xe63ef8d4905e2 0x1f44213844d0005) (w 0xb5c53787dc8007 0xe400183bb12ce 0x1f1c6d685a50f42 0x1f443f185b1084e)) (q (w 0xe600080768007 0xc4001855f0049 0x24b2001c001004a 0xeec376857b048e) (w 0x4e46b840318b7e 0x19454c80ab0122 0x199c6348a811686 0x14cc38883950c42))))) (q (q (q (q (w 0x440b81f70112 0xbe426a85a280cb 0x11545a68241048a 0x15f40ef8423008e) (w 0x18841ca8065070e 0x22429987110062 0x23743db81f7084e 0x23242d888171116)) (q (w 0x157c057844d0006 0x35c461140658002 0x8c0a780a500ea 0x267c0f88415008a) (w 0x312011c0010fde 0x16b45a6805509ae 0x108c60983d70b86 0x1f1422982fb0afa))) (q (q (w 0x1563ef84271a92 0xc403782450045 0x1f44213844d0a66 0x15400085b10f8e) (w 0x1f6414188dd0f42 0x2bc32780650fa2 0x37f2011c44d0006 0x1c0401180030abe)) (q (w 0x1f1a001c0230006 0x36c06c85b10386 0x9441b682eb05da 0x1ec043875f0692) (w 0x1f4c0dc81eb04ca 0x197c0fd86670abe 0x1c406840238002 0x8e01180248063)))) (q (q (q (w 0x6202ac6011141 0x2fac17a8c3b0c86 0x199c2e5869b157e 0x11c1208d890002) (w 0x3444db83d30c32 0xeec351855f12ce 0x8b43e940478002 0x8c00080470abe)) (q (w 0x1f640aa889c8047 0xc2af80478002 0xe145ed85c280cb 0x1ba44b385b10f8e) (w 0xb2c3d085130b7e 0x1c600087e303f6 0x114157823902e9 0xd1c00b87f7010e))) (q (q (w 0x106c1b486c50692 0x40fd866700e2 0x1f4c02380230cbe 0x180c00080650006) (w 0x11c01180650fc6 0xa2001c5ab0006 0x7ac33382c10106 0x17ea00bc00103f6)) (q (w 0x142403085c301ce 0x18cc1248665066a 0xfdc69d8a130b5a 0xad415380410dda) (w 0x114c03782f915ce 0x16fc21389370586 0x193c0f2844d02ae 0x15a011c00103f6)))))) (q (q (q (q (q (w 0x188460384150d0e 0x2d6c014c00103f6 0x29140cb4041943a 0x170c44b85ad0052) (w 0x8c44880410072 0xc0ab81e5015e 0x32011c00103f6 0x2fac17a86430032)) (q (w 0x93c2d6863e8033 0x24dc59f80f51a76 0x1063cb81e50586 0x79450a8b190656) (w 0xc2d580230c9e 0xfc23d8b80808f 0x1b1c16c85ad01d2 0x188449f86d506e2))) (q (q (w 0x2d6c2be8579082a 0x2bc3338573143a 0x18600085a51122 0xcb46e485c914e1) (w 0x224405788970a8e 0x16b42d28b1905f6 0xccc016406583ca 0x9143488371008a)) (q (w 0x10541b3879f06d6 0x291436880650c42 0x170c2d6819701d2 0x16c44078b1900c2) (w 0xa0c02388911116 0x1134333864f0046 0xc2d5815703ca 0x42c18c40238002)))) (q (q (q (w 0x19dc4ad87390cfe 0xb600086d1082a 0x308c01982e9004d 0xe7c0a58ab30156) (w 0x188c2cd801303e2 0x22c0fd8667133e 0x18d418740138002 0x1d0c073825500d2)) (q (w 0x2d342fd872f0dee 0x34ec50985ad169e 0xad42bd857907ee 0x1d0c18740278002) (w 0x2e46a98d4d0a16 0x9c2e185ad032e 0xa9c57382b50246 0x169400e845315aa))) (q (q (w 0x79421382c3126e 0x24dc1848040803b 0x285458c832b03ca 0x2d6a00ec1e5003a) (w 0x9e2b98a1d005a 0x29141e980130e71 0x225c5de846101d2 0xe42d68b4d0f5e)) (q (w 0x1bbc0fd80271b66 0x203c2df888b089a 0x22543f488910b62 0x55c2d58023003a) (w 0x400181e5015e 0x8c00e88950c06 0x7600180af0b56 0x16b42e185a50099))))) (q (q (q (q (w 0x9e368802e8047 0x11a436282670695 0x6fc0dc873503e6 0x7ec45480111046) (w 0xa43f940338002 0x15ec2be8033045a 0x4001801d0b7e 0x435180308083)) (q (w 0x32d415380328063 0x1fca019c5bf015e 0x8b401488a3054e 0x7ec02080310066) (w 0xc2d880af003a 0x152c4ea40318002 0x10601787c28067 0x239c2bc8b190066))) (q (q (w 0xce2bd85b11046 0xcc017c02f00f1 0x145c1e888230da2 0x16c40ab85bf0706) (w 0x572019c0010af6 0x170458c85ad115a 0x228c141836b01d2 0x2f841b8893f0dc6)) (q (w 0x15d42bc80330c42 0x55c33385730afa 0xc400180af003a 0x224c3d840338002) (w 0x8c49681e30c66 0x8644db80df0c32 0x22a437686a301a2 0x32d4153864f0b7e)))) (q (q (q (w 0x144402040478002 0x16b40cb8d53097e 0xbc2d285c3142a 0x441e888230da2) (w 0x32d42d881570b7e 0x740188033008e 0xbe00080af0006 0x2bdc2a98671159d)) (q (w 0x16942d6817d09ba 0x8644db80df0046 0xa9c01786a301a2 0xc057864f196a) (w 0x152017c0010066 0xa9c5f087f30136 0x742d588a3113a 0xbc0188003015e))) (q (q (w 0x4017822d0002 0x1b14074831a805f 0x199c0fd81bf06ce 0x1acc02240318002) (w 0xce00086470f7e 0x222c3d780270fe1 0x8c2d581e303b2 0x25f44db880f057a)) (q (w 0x2bc44b8b5b0b62 0x74442864f0006 0x22141168001005e 0x9e000801d005e) (w 0x187406f86511259 0x229c153897d136e 0x16fc45183831152 0xc4411402f8002))))))) (q (q (q (q (q (q (w 0x40df8647070a 0x3441e980308083 0x16c402080110d46 0x9c01785bf0dd2) (w 0x460578003003a 0x4400e802702ed 0x204401687f28023 0x142017c6070dde)) (q (w 0x112018c00103f6 0xabc0d08031047a 0x1a2c1a48347035e 0x2f8401781bf06d2) (w 0x16fc33385730afa 0x1ec2018c00103f6 0x36cc01787f30026 0x181c4538811054e))) (q (q (w 0x40fd85bf1146 0x154c2438292805f 0x6fc1b386c501d2 0x16c4018802f0836) (w 0x440bb800103f6 0x2bc001801d004e 0x7ac00b801e8023 0x9a41b4807b068e)) (q (w 0x6fc0fd86670c8e 0xbbc47640178002 0x5c3f8898f090e 0x22140138003112a) (w 0x180c0008011003a 0xe0138011112a 0xca008c6c5138d 0x6e40df81eb00f6)))) (q (q (q (w 0x7600081fb0cce 0x4600086670021 0xb200fc0010459 0xf4c00840138026) (w 0x9e00080808023 0xdba016c00106d1 0x41b3402f8002 0xce00083648063)) (q (w 0x199a020c0010691 0x41a240478002 0x1460008346809b 0x902030c0010801) (w 0x412240658002 0x1c6000841a80d3 0x94203ac0010d25 0x41ca40778002))) (q (q (w 0x1ee00086c480f3 0x1c9203ec0010da1 0x41fb407f8002 0x20e00087528103) (w 0x1db2042c0010ad9 0x43fb40878002 0x23600088068113 0x17202dc00100b5)) (q (w 0x424b405d8002 0x16600080588123 0x40a01bc001006d 0x41ce40938002) (w 0x25e0008646812b 0xa4a04cc0010921 0x40fd409b8002 0x27e000845e813b))))) (q (q (q (q (w 0x3a052c001037d 0x4039400f8002 0x1e000800680e7 0xa52053c0010451) (w 0x410940a98002 0x2b600084a88157 0x422025c0010095 0x409040b18002)) (q (w 0x2d600082d68167 0xc7205bc001020d 0x40a240b98002 0x1f6c2af82ce8003) (w 0x190c15740bb8006 0x2ea02ec03700ba 0x2ee05d84930ac2 0x1a1c36683d300ad))) (q (q (w 0x2740148c070ff6 0xc30084270c42 0xa400f889e8053 0x15dc3ba401f8006) (w 0x27427c80390b0a 0x2bc0c286011932 0x7c46c86a311a6 0xc05d88d70aaa)) (q (w 0x162400886be8053 0x274052801d0ff6 0x1a8c014889f0c02 0x2ec46b801f11b2) (w 0x326444f40118006 0x325c02186a30bc2 0xe6446283d10c02 0xc05d88d70022)))) (q (q (q (w 0x1b54273800c8023 0x17403086af000a 0x188455f869b183e 0x11c13c88d9118a) (w 0x62002c5cb0006 0x2afc01b85cb008e 0x235c00888d10d36 0xed4024400d8006)) (q (w 0xcdc03580730172 0x1d9402180970ae6 0x325421980910142 0x16cc44f87fb1032) (w 0x16e42db865d028e 0x49c35480a30a72 0x14351800d118a 0x2bc023801111a2))) (q (q (w 0xc46b88d30176 0xe2006c55b000b 0x24b4305828f0516 0x462138003015e) (w 0x11200cc03b0055 0x20bc6ed84a50036 0x2bdc100401b821e 0x260c1bf867102b2)) (q (w 0x177c17a801b0492 0x18540eb85710c02 0x11c0088069013a 0x61431980090006) (w 0x1a8c15b80af0c16 0x641e8892d09f2 0x3405d8005084e 0x6400680348033)))))) (q (q (q (q (q (w 0x342ce4019800a 0xd32002c0050032 0x1524002800d8006 0x245a002c003000a) (w 0xc3ed85550006 0x1432780128033 0xab42a84013813a 0x1c1401e80210492)) (q (w 0x24dc0b1812305f2 0x1fec6b9844318b2 0x2b543dc808b0026 0x2bc377811f05fe) (w 0x113404e81570c9e 0xc00c8427000a 0x5c044810c8027 0xc401680410c9e))) (q (q (w 0x227c03880a500f6 0x14023809d0026 0x4e00c81570006 0x4c00dc6030009) (w 0xe2009c00311b2 0x4444f80171b3a 0x642aa80030c9e 0x6c04e80050026)) (q (w 0x1fec00b889e8027 0xb1405a85890d52 0xe641e882cf118a 0xc002864f0026) (w 0x156c009c0050c06 0x18cc08a8900802f 0x231c25282a300be 0xbc2b880990bfe)))) (q (q (q (w 0xabc03c81d700a2 0xbe40ed819b08aa 0x2743278047007a 0xbfc2a6808b084e) (w 0x660048063004a 0x1e42438ad9005d 0x231c2e5823f0136 0xcdc335867111fe)) (q (w 0x205c00c82491306 0x109c00883d1051e 0x244648063004a 0x4c00280af008e) (w 0x1600d809d002e 0x140018549001a 0x13c34f800a8007 0xeec03c823504f2))) (q (q (w 0x29c04e804d06e6 0x2a002c003015a 0xe42005c079046a 0x1340ae8115164e) (w 0x12c07480ad07a6 0x360018007014e 0x4600280030d3e 0xf4460386810019)) (q (w 0x1413c8011119a 0x2ac0224005813a 0x29c04e8047010a 0x38405640118006) (w 0x4404385890006 0xc053804b0162 0x29340434013800a 0x9429c80530022))))) (q (q (q (q (w 0x3a4056809d0026 0x1400180a70096 0xbe400a8162800b 0x2b41e9809d08ae) (w 0x1c053804b01d2 0x112002c0050006 0x12c02680830126 0x992009c003014e)) (q (w 0x560dc8077046a 0x134059800b1151 0xc05680a7013a 0x1fc44e400b800a) (w 0x9e4005869f07a2 0x2e002809d0006 0x257428483b30721 0xdcc2d886ed0b86))) (q (q (w 0x229c35a80a7009a 0x282c00587f30b12 0x2cc3e98013113e 0x2c400880ad0d3e) (w 0x2e2ad80050006 0x2272009c0a70029 0x2b404e80131376 0xf2c00580050006)) (q (w 0x4c0924015800a 0x1400180ad013a 0x542ce80150016 0x3404f40058016) (w 0x4434f80050c9e 0x22fa005c0030162 0xc002805b04f2 0xa04162400d8016)))) (q (q (q (w 0x3a405683d300b6 0x1400180a70096 0x17fc2ef400d801a 0x2c001800500b6) (w 0x2cc62e400b801a 0xc056805b0d3e 0x3600580050c9e 0x16c45f85ff1c15)) (q (w 0xd400680050006 0x1804002c00d0016 0x1e403280748017 0x4054881b0752) (w 0x23443ee85b1012a 0x1a7c02383bb0016 0x2362000c00300b6 0x1484330400d8b62))) (q (q (w 0x1d92008c4d518a6 0x2a0400888d10c76 0xcc43fd86330b6a 0x2b6c097862107ae) (w 0x16c445788d70f72 0xf4c17c8301001a 0x10ac44d85f11b82 0xdcc2aa84b1008e)) (q (w 0x14001800700b6 0x39406e8216801b 0x70c0e080450a66 0x18cc13182ed0cc2) (w 0x11341db8331055e 0xea402681e102a2 0x15e429e83268023 0x1d646a6819d0bb2))))))))) (q (q (q (q (w 0x3cc00880808027 0x1a404681630066 0xbe4180827d00ca 0x11c63d845300de) (w 0xdcc2aa84b10d3e 0x14001800705f6 0x112008c62102ae 0x35f401f802700fa)) (q (w 0x1eec0b1801301d2 0x12c4183827d167e 0x2c640ab83730aaa 0x16c4598007000a) (w 0x19c0b140158006 0x323c040801301e6 0x2c641b985550962 0x10840018007000a))) (q (q (w 0x23c6348cd68027 0x9fc4cf806d0f76 0x4c1f282b90ffa 0x10f4124801508ae) (w 0x134008841d0842 0x22cc002800705f6 0xc02d88e111a2 0x34007800b11be)) (q (w 0x156c001805b0002 0x430180048003 0x15ec01189b68003 0x2dc001400b9776) (w 0x37245a6400d800a 0xbec39d800d1776 0x12c4003832d1652 0x1400183730aaa)))) (q (q (w 0x331a000c0010ab6 0x14001800100b6 0xcb400580b68003 0x9e40028003000e) (w 0x180c00080090002 0x16c02a4001800a 0x600080050006 0x14001860300b1)) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h42 h44 h47 h52 h58 h59 h60 h63 h64 h100 h106 h108 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3956,(R u1 Z3 1),(R u1 Z3 1)⟩,Z813,Z1533,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R u100 Z180 100),Z4046,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1016,(R u101 (R u65 Z1698 65) 101),(R u121 Z2936 121)⟩,⟨Z488,Z1193,(R u101 Z1996 101),Z3327⟩,⟨Z671,Z1372,Z2344,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3977,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z849 1) 21),(R u63 Z1557 63),(R u114 Z2790 114)⟩,⟨⟨(R Z296 u69 69),Z4072,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1060 85),(R u100 Z1799 100),Z3105⟩,⟨Z519,Z1221,Z2047,Z3488⟩,⟨Z723,Z1426,(R Z2378 u106 106),Z3895⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3999,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u114 Z927 114),Z1585,Z2838⟩,⟨⟨Z383,Z4099,Z383,Z383⟩,(R u85 Z1104 85),(R u101 Z1889 101),(R (R Z3182 u64 64) u190 190)⟩,⟨Z546,(R u57 Z1251 57),(R u121 Z2102 121),Z3546⟩,⟨(R Z775 u111 111),(R Z1470 u157 157),(R u47 Z2439 47),Z3914⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,Z972,Z1645,(R Z2908 u116 116)⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1143 21),(R u37 Z1915 37),Z3304⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 (R u100 Z2267 100) 108),Z3661⟩,⟨Z794,Z1512,(R u52 Z2600 52),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3962,(R u65 Z21 65),(R u65 Z21 65)⟩,Z817,Z1539,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u100 Z185 100),Z4052,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1029,(R u42 Z1730 42),(R u121 Z2940 121)⟩,⟨Z499,Z1200,Z2011,Z3422⟩,⟨Z690,Z1385,(R u42 Z2348 42),Z3795⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R u65 Z875 65) 85),(R u63 Z1562 63),Z2794⟩,⟨⟨Z334,Z4077,Z334,Z334⟩,(R u85 Z1065 85),Z1811,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z528,Z1225,Z2051,Z3496⟩,⟨(R u47 Z731 47),Z1434,(R u47 Z2387 47),Z3899⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,Z936,(R Z1601 u127 127),(R Z2853 u127 127)⟩,⟨⟨Z401,Z4127,Z401,Z401⟩,(R u85 Z1108 85),(R u101 Z1894 101),Z3199⟩,⟨Z551,(R u121 Z1271 121),(R u42 Z2126 42),Z3561⟩,⟨Z780,(R u85 Z1487 85),(R Z2511 u50 50),Z3920⟩⟩,⟨⟨⟨Z152,Z4029,Z152,Z152⟩,Z982,Z1653,(R u57 Z2924 57)⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R u85 Z1159 85),(R u101 Z1937 101),(R (R Z3311 u124 124) u127 127)⟩,⟨Z612,Z1336,(R u47 (R u37 Z2287 37) 47),Z3668⟩,⟨Z798,Z1516,Z2613,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,Z822,Z1543,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z284,Z4059,Z284,Z284⟩,(R Z1039 u116 116),(R u114 Z1757 114),(R u121 Z2944 121)⟩,⟨(R Z509 u106 106),Z1213,Z2026,Z3428⟩,⟨Z706,Z1390,Z2359,Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3987,(R u65 Z65 65),(R u65 Z65 65)⟩,Z900,Z1570,Z2803⟩,⟨⟨Z346,Z4086,Z346,Z346⟩,Z1076,(R u108 (R u100 Z1849 100) 108),(R u121 Z3150 121)⟩,⟨Z534,Z1229,(R u100 Z2055 100),Z3505⟩,⟨Z755,(R Z1444 u124 124),(R u63 (R u47 Z2392 47) 63),Z3903⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,Z954,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u52 Z2860 52)⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,(R u85 Z1112 85),(R u101 Z1901 101),Z3207⟩,⟨Z557,Z1288,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3613⟩,⟨Z785,Z1496,(R (R u114 Z2589 114) u116 116),Z3924⟩⟩,⟨⟨⟨Z172,Z4035,Z172,Z172⟩,Z989,Z1657,(R u57 Z2928 57)⟩,⟨Z471,(R u85 Z1169 85),Z1957,Z3317⟩,⟨Z648,Z1340,(R Z2325 u111 111),Z3745⟩,⟨Z805,Z1520,Z2640,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3972,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z830,Z1547,Z2753⟩,⟨⟨Z289,Z4065,Z289,Z289⟩,(R u21 Z1048 21),Z1785,(R u121 (R u114 Z2981 114) 121)⟩,⟨Z515,Z1217,(R u100 Z2043 100),Z3470⟩,⟨Z718,Z1421,Z2371,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3991,(R u65 Z70 65),(R u65 Z70 65)⟩,Z923,Z1574,(R u63 Z2815 63)⟩,⟨⟨Z372,Z4092,Z372,Z372⟩,(R u21 Z1081 21),(R u108 (R u100 Z1862 100) 108),Z3178⟩,⟨Z542,(R u57 Z1239 57),(R u57 (R u42 Z2067 42) 57),Z3522⟩,⟨Z771,(R u21 Z1449 21),(R u63 (R u47 Z2401 47) 63),Z3909⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,Z968,Z1635,Z2888⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1131 21),(R u37 Z1908 37),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z566,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2222 u111 111),Z3639⟩,⟨Z790,Z1504,(R (R u114 Z2593 114) u116 116),Z3930⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4041,(R u100 Z176 100),(R u100 Z176 100)⟩,Z995,(R u37 (R u1 Z1672 1) 37),(R u121 Z2932 121)⟩,⟨(R u42 Z475 42),Z1182,(R u47 (R u37 Z1972 37) 47),Z3322⟩,⟨Z657,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u42 Z2340 42),Z3756⟩,⟨Z809,Z1527,(R Z2644 u116 116),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3957,(R u1 Z5 1),(R u1 Z5 1)⟩,Z814,Z1536,(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z181,Z4048,Z181,Z181⟩,Z1017,(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121)⟩,⟨Z491,Z1196,(R u101 Z1997 101),Z3328⟩,⟨Z681,Z1373,Z2345,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3979,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 (R u65 Z862 65) 85),Z1558,(R u114 Z2791 114)⟩,⟨⟨(R Z298 u69 69),Z4073,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1061 85),(R u100 Z1800 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z520,Z1222,(R u100 Z2048 100),Z3489⟩,⟨Z724,Z1428,(R Z2381 u106 106),Z3896⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4000,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u114 Z928 114),Z1587,Z2839⟩,⟨⟨Z385,Z4100,Z385,Z385⟩,(R u85 Z1105 85),(R u101 Z1890 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z547,Z1256,(R u121 Z2106 121),Z3550⟩,⟨(R Z776 u111 111),(R u85 Z1475 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3916⟩⟩,⟨⟨⟨Z146,Z4025,Z146,Z146⟩,Z979,Z1647,Z2909⟩,⟨⟨(R u65 Z447 65),Z4154,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1156 85),(R u101 Z1933 101),Z3305⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1325,(R (R u108 (R Z2272 u106 106) 108) u124 124),Z3663⟩,⟨Z795,Z1513,(R u52 Z2601 52),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3963,(R u65 Z22 65),(R u65 Z22 65)⟩,Z818,Z1540,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u100 Z186 100),Z4055,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1036,(R (R Z1735 u36 36) u50 50),(R u121 Z2941 121)⟩,⟨Z502,Z1202,Z2019,Z3424⟩,⟨Z702,Z1387,Z2349,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,(R u63 Z1563 63),Z2795⟩,⟨⟨Z335,Z4083,Z335,Z335⟩,(R u85 Z1066 85),Z1817,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z531,Z1226,Z2052,Z3498⟩,⟨(R u47 Z734 47),Z1437,(R u63 (R u47 Z2388 47) 63),Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,Z941,(R Z1603 u127 127),(R Z2856 u127 127)⟩,⟨⟨Z403,Z4128,Z403,Z403⟩,(R u85 Z1109 85),(R u101 Z1895 101),Z3204⟩,⟨Z554,(R u121 Z1274 121),(R u42 Z2135 42),Z3598⟩,⟨Z782,(R u85 Z1488 85),(R u121 (R u114 Z2516 114) 121),Z3921⟩⟩,⟨⟨⟨Z155,Z4030,Z155,Z155⟩,Z983,Z1654,(R u57 Z2925 57)⟩,⟨⟨Z462,Z4163,Z462,Z462⟩,(R u85 Z1166 85),(R u101 Z1939 101),(R (R Z3312 u124 124) u127 127)⟩,⟨(R Z640 u5 5),Z1337,(R u101 Z2311 101),Z3670⟩,⟨Z799,Z1517,(R (R Z2620 u59 59) u179 179),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3967,(R u65 Z27 65),(R u65 Z27 65)⟩,Z823,Z1544,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z285,Z4060,Z285,Z285⟩,(R Z1040 u116 116),Z1765,(R u121 Z2945 121)⟩,⟨(R Z511 u106 106),Z1214,Z2031,Z3430⟩,⟨Z713,Z1391,Z2365,Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3988,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z906 u50 50),(R u63 Z1571 63),Z2806⟩,⟨⟨(R Z348 u69 69),Z4089,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1077 21),(R u108 (R u100 Z1853 100) 108),(R Z3155 u127 127)⟩,⟨Z538,Z1230,(R u100 Z2056 100),Z3517⟩,⟨Z761,(R Z1445 u124 124),(R u63 (R u47 Z2394 47) 63),Z3904⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,Z956,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2863⟩,⟨⟨(R u1 Z414 1),Z4135,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1128,(R u101 (R Z1904 u69 69) 101),Z3208⟩,⟨Z558,Z1294,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3632⟩,⟨Z787,Z1500,(R (R u114 Z2590 114) u116 116),Z3925⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,Z990,Z1658,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u42 Z472 42),(R u85 Z1170 85),Z1958,Z3318⟩,⟨Z650,Z1341,Z2329,Z3746⟩,⟨Z806,Z1521,(R Z2641 u116 116),Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,Z3974,Z35,Z35⟩,(R u21 (R u1 Z836 1) 21),Z1550,Z2767⟩,⟨⟨Z290,Z4066,Z290,Z290⟩,(R u21 Z1050 21),(R Z1788 u36 36),(R u121 Z3039 121)⟩,⟨Z516,Z1218,(R u100 Z2044 100),Z3471⟩,⟨Z719,Z1422,Z2375,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z924 114),Z1580,(R u63 Z2823 63)⟩,⟨⟨(R Z375 u136 136),Z4093,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1083 21),(R (R u100 Z1867 100) u116 116),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z543,(R u57 Z1242 57),(R u57 (R u42 Z2070 42) 57),Z3524⟩,⟨(R Z772 u111 111),(R u21 Z1452 21),(R u63 (R u47 Z2402 47) 63),Z3911⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,Z969,Z1637,Z2900⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1133 21),(R u37 Z1910 37),(R u63 (R u47 Z3227 47) 63)⟩,⟨Z570,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 (R u100 Z2254 100) 108),Z3641⟩,⟨Z791,Z1506,Z2594,Z3931⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4043,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1001,(R u37 (R u1 Z1677 1) 37),(R u121 Z2933 121)⟩,⟨(R u42 Z478 42),Z1187,(R u47 (R u37 Z1973 37) 47),Z3323⟩,⟨Z660,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u42 Z2341 42),Z3757⟩,⟨Z810,Z1529,(R Z2645 u116 116),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3959,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z815,Z1537,(R u52 (R (R Z2670 u36 36) u50 50) 52)⟩,⟨⟨(R u100 Z182 100),Z4050,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1020,(R u101 (R u65 Z1704 65) 101),(R u121 Z2938 121)⟩,⟨Z496,Z1197,(R u101 Z2000 101),Z3351⟩,⟨Z683,Z1375,(R u42 Z2346 42),Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3981,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z868 65) 85),Z1559,(R u114 Z2792 114)⟩,⟨⟨Z331,Z4074,Z331,Z331⟩,(R u85 Z1062 85),(R u100 Z1801 100),(R u57 Z3111 57)⟩,⟨Z521,Z1223,(R u100 Z2049 100),Z3491⟩,⟨Z725,Z1431,(R u63 (R u47 Z2385 47) 63),Z3897⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4003,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u114 Z929 114),Z1591,Z2842⟩,⟨⟨Z386,Z4124,Z386,Z386⟩,(R u85 Z1106 85),(R u101 Z1891 101),Z3186⟩,⟨Z548,(R u121 Z1265 121),(R u121 Z2109 121),Z3559⟩,⟨Z777,(R u85 Z1481 85),(R u108 Z2472 108),Z3918⟩⟩,⟨⟨⟨Z147,Z4027,Z147,Z147⟩,Z980,Z1650,(R Z2910 u116 116)⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1157 85),(R u101 Z1934 101),Z3306⟩,⟨(R u108 Z595 108),Z1328,Z2276,Z3665⟩,⟨Z796,Z1514,(R u52 Z2604 52),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3964,(R u65 Z23 65),(R u65 Z23 65)⟩,Z819,Z1541,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u100 Z187 100),Z4056,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1037 u116 116),(R u114 (R u100 Z1750 100) 114),(R u121 Z2942 121)⟩,⟨(R Z507 u106 106),Z1204,Z2020,Z3425⟩,⟨Z704,Z1388,Z2353,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3985,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1565,(R u114 Z2796 114)⟩,⟨⟨Z343,Z4084,Z343,Z343⟩,(R u85 Z1068 85),(R u100 Z1845 100),(R u121 Z3137 121)⟩,⟨Z532,Z1227,Z2053,Z3500⟩,⟨(R u47 Z742 47),(R Z1442 u124 124),(R u63 (R u47 Z2390 47) 63),Z3901⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,Z944,Z1606,(R Z2858 u127 127)⟩,⟨⟨Z404,Z4129,Z404,Z404⟩,(R u85 Z1110 85),(R u101 Z1896 101),Z3205⟩,⟨Z555,(R u121 Z1277 121),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3602⟩,⟨Z783,(R u85 Z1490 85),(R u114 Z2586 114),Z3922⟩⟩,⟨⟨⟨Z158,Z4032,Z158,Z158⟩,Z985,Z1655,(R u57 Z2926 57)⟩,⟨(R u42 Z463 42),(R u85 Z1167 85),(R u101 Z1940 101),(R (R Z3313 u124 124) u127 127)⟩,⟨Z645,Z1338,(R u101 Z2320 101),Z3689⟩,⟨Z801,Z1518,Z2637,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3968,(R u65 Z31 65),(R u65 Z31 65)⟩,Z825,Z1545,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z287,Z4061,Z287,Z287⟩,(R Z1041 u116 116),Z1782,(R u121 (R u114 Z2977 114) 121)⟩,⟨Z512,Z1215,(R Z2034 u36 36),Z3445⟩,⟨Z715,Z1392,Z2369,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3989,(R u65 Z67 65),(R u65 Z67 65)⟩,Z920,(R u63 Z1572 63),(R u63 Z2811 63)⟩,⟨⟨(R Z349 u69 69),Z4090,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1078 21),(R u108 (R u100 Z1855 100) 108),Z3158⟩,⟨Z539,Z1231,Z2057,Z3519⟩,⟨Z764,(R Z1446 u124 124),(R u63 (R u47 Z2398 47) 63),Z3905⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R u65 Z125 65),(R u65 Z125 65)⟩,Z959,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u1 Z421 1),Z4136,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1129,Z1905,Z3209⟩,⟨Z562,Z1296,Z2170,Z3633⟩,⟨Z788,Z1501,(R (R u114 Z2591 114) u116 116),Z3926⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4037,(R u100 Z174 100),(R u100 Z174 100)⟩,Z992,Z1659,(R u121 Z2930 121)⟩,⟨Z473,(R u85 Z1171 85),(R u47 (R u37 Z1960 37) 47),Z3319⟩,⟨Z651,Z1352,(R u42 Z2330 42),Z3752⟩,⟨Z807,Z1524,(R Z2642 u116 116),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3975,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z842 1) 21),Z1553,Z2768⟩,⟨⟨Z291,Z4069,Z291,Z291⟩,(R u21 Z1052 21),(R u100 Z1796 100),(R u121 Z3040 121)⟩,⟨Z517,Z1219,Z2045,Z3473⟩,⟨Z720,Z1423,(R Z2376 u106 106),Z3866⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,(R u114 Z925 114),Z1582,(R u63 Z2824 63)⟩,⟨⟨(R Z376 u136 136),Z4095,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1085 21),(R u37 Z1875 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z544,(R u57 Z1245 57),(R u57 (R u42 Z2074 42) 57),Z3525⟩,⟨(R Z773 u111 111),(R u21 Z1456 21),(R u47 Z2404 47),Z3912⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,Z1639,(R Z2906 u116 116)⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1140 21),(R u37 Z1911 37),(R u63 (R u47 Z3231 47) 63)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2256 108),Z3645⟩,⟨Z792,Z1507,(R u52 Z2595 52),Z3933⟩⟩,⟨⟨⟨Z178,Z4044,Z178,Z178⟩,(R u52 Z1008 52),(R u37 (R u1 Z1678 1) 37),(R u121 Z2934 121)⟩,⟨(R u42 Z479 42),Z1190,(R u101 Z1987 101),Z3325⟩,⟨(R Z669 u69 69),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u42 Z2342 42),Z3767⟩,⟨Z811,Z1530,Z2646,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3961,(R u65 Z19 65),(R u65 Z19 65)⟩,Z816,Z1538,Z2700⟩,⟨⟨(R u100 Z183 100),Z4051,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1026,Z1712,(R u121 Z2939 121)⟩,⟨Z497,Z1199,(R Z2009 u111 111),Z3357⟩,⟨Z684,Z1384,(R u42 Z2347 42),Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z873 65) 85),(R u63 Z1560 63),Z2793⟩,⟨⟨Z333,Z4075,Z333,Z333⟩,(R u85 Z1064 85),Z1809,(R u57 Z3112 57)⟩,⟨Z522,Z1224,(R u100 Z2050 100),Z3495⟩,⟨Z730,Z1432,(R u47 Z2386 47),Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4004,(R u1 Z102 1),(R u1 Z102 1)⟩,Z930,Z1596,Z2851⟩,⟨⟨Z400,Z4126,Z400,Z400⟩,(R u85 Z1107 85),(R u101 Z1892 101),Z3188⟩,⟨Z550,(R u121 Z1268 121),(R Z2112 u106 106),Z3560⟩,⟨Z778,(R u85 Z1482 85),(R Z2485 u111 111),Z3919⟩⟩,⟨⟨⟨Z149,Z4028,Z149,Z149⟩,Z981,Z1652,(R Z2911 u116 116)⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,(R u85 Z1158 85),(R u101 Z1936 101),Z3310⟩,⟨(R u108 Z601 108),Z1335,(R u47 (R u37 Z2278 37) 47),Z3666⟩,⟨Z797,Z1515,Z2610,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,Z821,Z1542,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z188,Z4058,Z188,Z188⟩,(R Z1038 u116 116),(R u114 (R u100 Z1754 100) 114),(R u121 Z2943 121)⟩,⟨(R Z508 u106 106),Z1205,Z2025,Z3427⟩,⟨Z705,Z1389,Z2358,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3986,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,(R u63 Z1566 63),(R u114 Z2797 114)⟩,⟨⟨Z344,Z4085,Z344,Z344⟩,(R u85 (R Z1075 u69 69) 85),(R u108 (R u100 Z1846 100) 108),(R u121 Z3138 121)⟩,⟨Z533,Z1228,(R u100 Z2054 100),Z3501⟩,⟨(R u47 Z743 47),(R Z1443 u124 124),(R u47 Z2391 47),Z3902⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4009,(R u65 Z116 65),(R u65 Z116 65)⟩,Z945,Z1609,Z2859⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,(R u85 Z1111 85),(R u101 Z1898 101),Z3206⟩,⟨Z556,(R u121 Z1280 121),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3608⟩,⟨Z784,(R u85 Z1493 85),(R (R u114 Z2588 114) u116 116),Z3923⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4034,(R Z164 u36 36),(R Z164 u36 36)⟩,Z988,Z1656,(R u57 Z2927 57)⟩,⟨(R u42 Z469 42),(R u85 Z1168 85),(R u101 Z1941 101),(R (R Z3315 u124 124) u127 127)⟩,⟨Z647,Z1339,(R u101 Z2322 101),Z3694⟩,⟨Z804,Z1519,Z2639,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3971,(R u65 Z32 65),(R u65 Z32 65)⟩,Z829,Z1546,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z288,Z4063,Z288,Z288⟩,(R u21 Z1044 21),Z1783,(R u121 Z2979 121)⟩,⟨Z513,Z1216,(R u100 Z2042 100),Z3469⟩,⟨Z717,Z1393,Z2370,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z922 114),(R u63 Z1573 63),(R u63 Z2814 63)⟩,⟨⟨Z353,Z4091,Z353,Z353⟩,(R u21 Z1080 21),(R u100 Z1857 100),Z3168⟩,⟨Z541,Z1235,Z2064,Z3521⟩,⟨Z767,Z1447,(R u63 (R u47 Z2399 47) 63),Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2887⟩,⟨⟨(R Z429 u137 137),Z4137,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1130 21),(R u37 Z1906 37),Z3210⟩,⟨Z565,Z1305,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3635⟩,⟨Z789,Z1503,(R u114 Z2592 114),Z3927⟩⟩,⟨⟨⟨Z175,Z4040,Z175,Z175⟩,(R u52 Z993 52),(R u37 (R u1 Z1666 1) 37),(R u121 Z2931 121)⟩,⟨(R u42 Z474 42),Z1180,(R u47 (R u37 Z1969 37) 47),Z3321⟩,⟨Z656,Z1353,(R u42 Z2335 42),Z3753⟩,⟨Z808,Z1525,(R Z2643 u116 116),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z847 1) 21),Z1554,(R Z2776 u50 50)⟩,⟨⟨Z293,Z4070,Z293,Z293⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1797 100),(R u121 Z3041 121)⟩,⟨Z518,Z1220,Z2046,Z3475⟩,⟨Z721,Z1425,(R Z2377 u106 106),Z3868⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,Z926,Z1584,Z2829⟩,⟨⟨(R Z377 u136 136),Z4096,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1103 85),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z545,(R u57 Z1248 57),(R u57 Z2080 57),Z3545⟩,⟨(R Z774 u111 111),(R u21 Z1458 21),Z2435,Z3913⟩⟩,⟨⟨⟨Z139,Z4021,Z139,Z139⟩,Z971,Z1641,(R Z2907 u116 116)⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1142 21),(R u37 Z1913 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1313 u58 58) u154 154),(R u108 (R u100 Z2258 100) 108),Z3651⟩,⟨Z793,Z1511,(R u52 Z2597 52),Z3934⟩⟩,⟨⟨⟨Z179,Z4045,Z179,Z179⟩,(R (R Z1010 u28 28) u148 148),(R u101 (R u65 Z1692 65) 101),(R u121 Z2935 121)⟩,⟨Z486,Z1191,(R u101 Z1988 101),Z3326⟩,⟨(R Z670 u69 69),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2343,Z3769⟩,⟨Z812,Z1532,(R u60 (R u52 Z2652 52) 60),Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
