import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2754684 : Store4 := (node (node (node (node (node (lf 57349) (lf 106115691405495) (lf 68727060930605) (lf 57349)) (node (lf 6241624097) (lf 57179973926920) (lf 974903) (lf 6241624097)) (node (lf 163831125229612) (lf 531476438915366934) (lf 3326231) (lf 163831125229612)) (node (lf 32988906012692) (lf 53332622934048) (lf 1376296) (lf 32988906012692))) (node (node (lf 1543577607) (lf 1581121) (lf 62129856897071) (lf 1543577607)) (node (lf 55528088969221) (lf 5436465223) (lf 68726792364093) (lf 55528088969221)) (node (lf 15906349229) (lf 1810525) (lf 3244331) (lf 15906349229)) (node (lf 104465954168998) (lf 486445941139456068) (lf 123157382692916) (lf 104465954168998))) (node (node (lf 2951695233922430500872) (lf 6778626117) (lf 62129856946257) (lf 2951695233922430500872)) (node (lf 30239321546759) (lf 6510223437) (lf 572022031244836926) (lf 30239321546759)) (node (lf 35737416622121) (lf 8389369933) (lf 3293511) (lf 35737416622121)) (node (lf 35738222026805) (lf 127558852591782) (lf 125357211287616) (lf 35738222026805))) (node (node (lf 1252030384766599174) (lf 6912794631) (lf 1007715) (lf 1252030384766599174)) (node (lf 26940786663461) (lf 5839151123) (lf 1157563658807279808) (lf 26940786663461)) (node (lf 132503030849681) (lf 123710025195735) (lf 3178861) (lf 132503030849681)) (node (lf 139101174472891) (lf 7047258153) (lf 131956428636256) (lf 139101174472891)))) (node (node (node (lf 1106053) (lf 12953575607) (lf 13429734148748914294828) (lf 1106053)) (node (lf 12819112087) (lf 1695949) (lf 7986798679) (lf 12819112087)) (node (lf 1417261) (lf 122060287959190) (lf 3178789) (lf 1417261)) (node (lf 1499191) (lf 141302345441441) (lf 1736788) (lf 1499191))) (node (node (lf 4765048839) (lf 35738289143856) (lf 69826438291503) (lf 4765048839)) (node (lf 10773132750418941878276) (lf 7449731143) (lf 563017030879117372) (lf 10773132750418941878276)) (node (lf 7449485359) (lf 68725718605909) (lf 3178801) (lf 7449485359)) (node (lf 106115288719541) (lf 1062977070777794724) (lf 138550545711156) (lf 106115288719541))) (node (node (lf 3025491222364862709779) (lf 6778560517) (lf 508967238281003088) (lf 3025491222364862709779)) (node (lf 56628540137479) (lf 6510223377) (lf 1153061708313116862) (lf 56628540137479)) (node (lf 35737416605737) (lf 139103322218701) (lf 3260747) (lf 35737416605737)) (node (lf 8389107771) (lf 7047274597) (lf 139650862661696) (lf 8389107771))) (node (node (lf 12282159239) (lf 127008023109831) (lf 811059) (lf 12282159239)) (node (lf 468400752277372964) (lf 50583239802948) (lf 3227907) (lf 468400752277372964)) (node (lf 132503030833297) (lf 140202833862871) (lf 3211631) (lf 132503030833297)) (node (lf 1135011022429913260) (lf 860201) (lf 139653278580836) (lf 1135011022429913260)))) (node (node (node (lf 4630585349) (lf 17114341567) (lf 132507057823949) (lf 4630585349)) (node (lf 6510092321) (lf 6241787981) (lf 8389615707) (lf 6510092321)) (node (lf 7315267629) (lf 15034163412) (lf 3309861) (lf 7315267629)) (node (lf 279253416822489110) (lf 9445746397715736690848) (lf 1884262) (lf 279253416822489110))) (node (node (lf 13356032135) (lf 7121298999747529801888) (lf 140203907735783) (lf 13356032135)) (node (lf 125905692598437) (lf 4058707078566841466894) (lf 69827243663455) (lf 125905692598437)) (node (lf 4228243471) (lf 68725987057749) (lf 3211583) (lf 4228243471)) (node (lf 105565532881064) (lf 61029808136231) (lf 117659958689846) (lf 105565532881064))) (node (node (lf 46732801122323) (lf 11953940565911115702276) (lf 9445818464107210014928) (lf 46732801122323)) (node (lf 100616656707719) (lf 123709085573265) (lf 141304359002305) (lf 100616656707719)) (node (lf 35737416572945) (lf 53332690001999) (lf 3211601) (lf 35737416572945)) (node (lf 4362575917) (lf 7584161895) (lf 131955623329876) (lf 4362575917))) (node (node (lf 2214813717) (lf 5436399685) (lf 2072789) (lf 2214813717)) (node (lf 101716168319113) (lf 990910679573102740) (lf 3326211) (lf 101716168319113)) (node (lf 3557187603) (lf 140202699612375) (lf 3187075) (lf 3557187603)) (node (lf 35738356211759) (lf 132506789388457) (lf 139654083887216) (lf 35738356211759)))) (node (node (node (lf 10000343173) (lf 12819292335) (lf 1135037413527748780) (lf 10000343173)) (node (lf 29140078370853) (lf 7315628109) (lf 8255135803) (lf 29140078370853)) (node (lf 7315365933) (lf 8255168603) (lf 3309863) (lf 7315365933)) (node (lf 531458844581478422) (lf 59930162520133) (lf 98967321215016) (lf 531458844581478422))) (node (node (lf 2751602697) (lf 9445602264933327044768) (lf 140203773452495) (lf 2751602697)) (node (lf 1368103) (lf 1712209) (lf 572024230805094494) (lf 1368103)) (node (lf 11745419407) (lf 8389402717) (lf 3178821) (lf 11745419407)) (node (lf 8254873627) (lf 4353927054535982366758) (lf 138550679928886) (lf 8254873627))) (node (node (lf 46732801122309) (lf 6912860231) (lf 9445818463007429755056) (lf 46732801122309)) (node (lf 819750800968704134) (lf 5839167571) (lf 141304224686305) (lf 819750800968704134)) (node (lf 91882494582086001678942224) (lf 69825364418639) (lf 3162467) (lf 91882494582086001678942224)) (node (lf 68723570810925) (lf 7584161893) (lf 126458199326806) (lf 68723570810925))) (node (node (lf 6241624091) (lf 5436383241) (lf 1745077) (lf 6241624091)) (node (lf 8560118009301034123400) (lf 47834326425623) (lf 3162391) (lf 8560118009301034123400)) (node (lf 1482805) (lf 1843297) (lf 3342715) (lf 1482805)) (node (lf 69823216672815) (lf 68727060930661) (lf 69823216672815) (lf 69823216672815))))) (node (node (node (node (lf 155653) (lf 12953575611) (lf 62129722466349) (lf 155653)) (node (lf 6241624085) (lf 57179973910536) (lf 8523800679) (lf 6241624085)) (node (lf 1433773) (lf 531472590289027094) (lf 3244315) (lf 1433773)) (node (lf 29140413874196) (lf 53332622835744) (lf 1474612) (lf 29140413874196))) (node (node (lf 4764803079) (lf 35738356260913) (lf 69826572574799) (lf 4764803079)) (node (lf 29140078338053) (lf 6376005711) (lf 68727664902236) (lf 29140078338053)) (node (lf 1433647) (lf 53332555817045) (lf 3260715) (lf 1433647)) (node (lf 104465954168982) (lf 486445941139456036) (lf 125356405981236) (lf 104465954168982))) (node (node (lf 1543675923) (lf 5167947781) (lf 62129856946225) (lf 1543675923)) (node (lf 56628540153895) (lf 7583965261) (lf 140754603065566) (lf 56628540153895)) (node (lf 26941189333009) (lf 123709890978005) (lf 3162443) (lf 26941189333009)) (node (lf 68723839311931) (lf 130857387475110) (lf 126456722931776) (lf 68723839311931))) (node (node (lf 1252047976952643590) (lf 56630687948871) (lf 1007699) (lf 1252047976952643590)) (node (lf 22542605918217) (lf 1744981) (lf 3162371) (lf 22542605918217)) (node (lf 106114751766697) (lf 140202833862875) (lf 3244397) (lf 106114751766697)) (node (lf 106115557138605) (lf 925801) (lf 138553498501216) (lf 106115557138605)))) (node (node (node (lf 9798992004) (lf 140200686117047) (lf 13429788193594314162220) (lf 9798992004)) (node (lf 999903581619536014) (lf 1794255) (lf 7986798647) (lf 999903581619536014)) (node (lf 3288703013) (lf 122060220711062) (lf 3195173) (lf 3288703013)) (node (lf 34638307680295) (lf 9445746397716005191888) (lf 1753174) (lf 34638307680295))) (node (node (lf 11208351879) (lf 35738289143840) (lf 13503521126143398363182) (lf 11208351879)) (node (lf 10773348923201055662084) (lf 5302181903) (lf 68726725247036) (lf 10773348923201055662084)) (node (lf 4228243495) (lf 6241869909) (lf 3244337) (lf 4228243495)) (node (lf 101717107974313) (lf 1892455) (lf 139650057355316) (lf 101717107974313))) (node (node (lf 1220629) (lf 55531042086981) (lf 508967238281003056) (lf 1220629)) (node (lf 10846928735012546469894) (lf 7583965201) (lf 140203706269886) (lf 10846928735012546469894)) (node (lf 26941055115281) (lf 1826911) (lf 3293515) (lf 26941055115281)) (node (lf 35738221977645) (lf 7047274597) (lf 117661971955796) (lf 35738221977645))) (node (node (lf 14429905047) (lf 127008023044231) (lf 679987) (lf 14429905047)) (node (lf 468396903785332744) (lf 50583239802900) (lf 3252619) (lf 468396903785332744)) (node (lf 132504104607913) (lf 15101321431) (lf 3285391) (lf 132504104607913)) (node (lf 1564735) (lf 132506789404901) (lf 131956831289446) (lf 1564735)))) (node (node (node (lf 2483200005) (lf 12819325111) (lf 132507057823917) (lf 2483200005)) (node (lf 1297089473536073744) (lf 7315529805) (lf 8389615675) (lf 1297089473536073744)) (node (lf 4094009381) (lf 6376104027) (lf 3326245) (lf 4094009381)) (node (lf 531458844581576742) (lf 6913040483) (lf 1966192) (lf 531458844581576742))) (node (node (lf 22541129293831) (lf 9445602264933595545776) (lf 132507192058063) (lf 22541129293831)) (node (lf 125906229469349) (lf 16040714439) (lf 69827243532351) (lf 125906229469349)) (node (lf 7449600047) (lf 6510321749) (lf 3277119) (lf 7449600047)) (node (lf 4228358203) (lf 4353927054535982596166) (lf 123157516910646) (lf 4228358203))) (node (node (lf 3556941829) (lf 116561924366468) (lf 9445818464107210014896) (lf 3556941829)) (node (lf 127005875314855) (lf 132506252353741) (lf 141304358904033) (lf 127005875314855)) (node (lf 62126769446953) (lf 69825498701911) (lf 3211615) (lf 62126769446953)) (node (lf 68723839311917) (lf 860263) (lf 138552693194836) (lf 68723839311917))) (node (node (lf 4093911067) (lf 7047012421) (lf 2072757) (lf 4093911067)) (node (lf 8560118009301034123428) (lf 1761367) (lf 3350935) (lf 8560118009301034123428)) (node (lf 3959873587) (lf 140202699579599) (lf 3219847) (lf 3959873587)) (node (lf 69823350956087) (lf 128108541542568) (lf 139654889193596) (lf 69823350956087)))) (node (node (node (lf 11074084997) (lf 140200551833775) (lf 1957999) (lf 11074084997)) (node (lf 55528357437477) (lf 3984911095072614285324) (lf 13946306041455445753914) (lf 55528357437477)) (node (lf 12685025453) (lf 8255135771) (lf 3326247) (lf 12685025453)) (node (lf 105015777091751) (lf 59930162520101) (lf 126455112319016) (lf 105015777091751))) (node (node (lf 9740061023700435124228) (lf 9445602263833815416992) (lf 1080995317645164718) (lf 9740061023700435124228)) (node (lf 30239724216359) (lf 6510223439) (lf 572024230805094462) (lf 30239724216359)) (node (lf 16040583343) (lf 68725718556749) (lf 3227973) (lf 16040583343)) (node (lf 4501284810151336230938) (lf 130857454854342) (lf 139650191573046) (lf 4501284810151336230938))) (node (node (lf 1237015) (lf 5302181895) (lf 1007735) (lf 1237015)) (node (lf 1035923583082487942) (lf 6107603027) (lf 141304224686273) (lf 1035923583082487942)) (node (lf 91882494649641645491191824) (lf 12913153249393756520526) (lf 3228003) (lf 91882494649641645491191824)) (node (lf 8389107765) (lf 62129454227497) (lf 131955757547606) (lf 8389107765))) (node (node (lf 4093911061) (lf 57179973926980) (lf 1040503) (lf 4093911061)) (node (lf 8560118009301034107016) (lf 52232641372183) (lf 3211543) (lf 8560118009301034107016)) (node (lf 29140480991253) (lf 53332690051153) (lf 1179664) (lf 29140480991253)) (node (lf 11732417495893935570990) (lf 62129722662989) (lf 11732417495893935570990) (lf 11732417495893935570990))))) (node (node (node (node (lf 155655) (lf 140200686117051) (lf 68726792429645) (lf 155655)) (node (lf 270233571573268492) (lf 647245) (lf 8523800663) (lf 270233571573268492)) (node (lf 1532079) (lf 531476438915268630) (lf 3277083) (lf 1532079)) (node (lf 32988905898004) (lf 53332488618016) (lf 1490998) (lf 32988905898004))) (node (node (lf 2617434119) (lf 35738356260897) (lf 69826572574767) (lf 2617434119)) (node (lf 55528894341157) (lf 7449747535) (lf 68727664902204) (lf 55528894341157)) (node (lf 3288719399) (lf 68725987057755) (lf 3309867) (lf 3288719399)) (node (lf 101167352037526) (lf 468429893160960036) (lf 126455917625396) (lf 101167352037526))) (node (node (lf 3422724115) (lf 6778691653) (lf 62129722695729) (lf 3422724115)) (node (lf 56627600613383) (lf 62128917192781) (lf 140754603065534) (lf 56627600613383)) (node (lf 62125695688745) (lf 139103322218715) (lf 3195211) (lf 62125695688745)) (node (lf 4094124085) (lf 1908841) (lf 131954281152576) (lf 4094124085))) (node (node (lf 12282159251) (lf 56630687883271) (lf 1007667) (lf 12282159251)) (node (lf 26940786663433) (lf 51132995624981) (lf 3187075) (lf 26940786663433)) (node (lf 132503030833321) (lf 15101321435) (lf 3309933) (lf 132503030833321)) (node (lf 139101174472885) (lf 7584161833) (lf 126459138850916) (lf 139101174472885)))) (node (node (node (lf 1409359877) (lf 12953575599) (lf 13429788191944442740780) (lf 1409359877)) (node (lf 1318945) (lf 14631420108) (lf 7986667575) (lf 1318945)) (node (lf 4094042157) (lf 123709622509781) (lf 3227941) (lf 4094042157)) (node (lf 30239992635415) (lf 9445746397716005191840) (lf 1835104) (lf 30239992635415))) (node (node (lf 13355835527) (lf 35738289045536) (lf 13503584177088541343790) (lf 13355835527)) (node (lf 10773348927599370608644) (lf 7449862223) (lf 1153060608667254972) (lf 10773348927599370608644)) (node (lf 3154436111) (lf 8389369947) (lf 3326257) (lf 3154436111)) (node (lf 106115288719529) (lf 61029808365607) (lf 105565330604086) (lf 106115288719529))) (node (node (lf 3556941843) (lf 46734412128261) (lf 508967238012370992) (lf 3556941843)) (node (lf 10847144907794660253702) (lf 101553901350691461298487312) (lf 141304359002353) (lf 10847144907794660253702)) (node (lf 62125695672361) (lf 53332690034775) (lf 3342667) (lf 62125695672361)) (node (lf 4362575925) (lf 57731273498665) (lf 123159530176596) (lf 4362575925))) (node (node (lf 118209782145159) (lf 117661570228358) (lf 549504032302579762) (lf 118209782145159)) (node (lf 468400752277372936) (lf 46734747664404) (lf 3260675) (lf 468400752277372936)) (node (lf 3691421747) (lf 140202833862863) (lf 3342703) (lf 3691421747)) (node (lf 35738356244535) (lf 128108608659625) (lf 138553901154406) (lf 35738356244535)))) (node (node (node (lf 4630683653) (lf 140200551866551) (lf 139104396091597) (lf 4630683653)) (node (lf 15101075617) (lf 6241755205) (lf 8523833435) (lf 15101075617)) (node (lf 3020201997) (lf 8255152219) (lf 3211559) (lf 3020201997)) (node (lf 531458844581576726) (lf 194620404039779) (lf 2064508) (lf 531458844581576726))) (node (node (lf 2751537159) (lf 9445602264933595545760) (lf 140203907735759) (lf 2751537159)) (node (lf 125905424130181) (lf 13893165199) (lf 69826975227999) (lf 125905424130181)) (node (lf 4058562945784431820814) (lf 68725987057741) (lf 3326271) (lf 4058562945784431820814)) (node (lf 4094124083) (lf 4353927054535982596134) (lf 125356540198966) (lf 4094124083))) (node (node (lf 5704425477) (lf 1630279) (lf 9445818464107209818288) (lf 5704425477)) (node (lf 127004935774343) (lf 123709085556881) (lf 141304358904001) (lf 127004935774343)) (node (lf 62125695639569) (lf 69825498701903) (lf 3293535) (lf 62125695639569)) (node (lf 8389140541) (lf 7047274537) (lf 123159664394326) (lf 8389140541))) (node (node (lf 4093861909) (lf 4765294601) (lf 1876181) (lf 4093861909)) (node (lf 8560081976655523119240) (lf 52232641470535) (lf 3211529) (lf 8560081976655523119240)) (node (lf 3691405331) (lf 17114587351) (lf 3277179) (lf 3691405331)) (node (lf 69823350956079) (lf 131957033582760) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 13221568645) (lf 17114325175) (lf 69826572574823) (lf 13221568645)) (node (lf 29139809902597) (lf 14832771277) (lf 2072701) (lf 29139809902597)) (node (lf 15906250925) (lf 4501428942933745877018) (lf 3162411) (lf 15906250925)) (node (lf 105015777091735) (lf 55531981545509) (lf 139649252048936) (lf 105015777091735))) (node (node (lf 1216014783430647814) (lf 1613893) (lf 1144045712428351662) (lf 1216014783430647814)) (node (lf 25841275035655) (lf 7583965263) (lf 572024230804963390) (lf 25841275035655)) (node (lf 16040452239) (lf 6241820749) (lf 3293509) (lf 16040452239)) (node (lf 12819325083) (lf 130857454854310) (lf 117660629778496) (lf 12819325083))) (node (node (lf 47832446984211) (lf 6912925767) (lf 974931) (lf 47832446984211)) (node (lf 1035927981531652230) (lf 5704933395) (lf 141304224555201) (lf 1035927981531652230)) (node (lf 106114751783081) (lf 12913288357932669026382) (lf 3309923) (lf 106114751783081)) (node (lf 8389107757) (lf 860261) (lf 125359358771296) (lf 8389107757))) (node (node (lf 6241394709) (lf 43985163288584) (lf 974951) (lf 6241394709)) (node (lf 385069) (lf 531476438915366982) (lf 3227927) (lf 385069)) (node (lf 33538661720085) (lf 53332690051105) (lf 105562780467216) (lf 33538661720085)) (node (lf 11732696719620923932718) (lf 62129722662957) (lf 11732696719620923932718) (lf 11732696719620923932718))))) (node (node (node (node (lf 141838207991812) (lf 106115691372719) (lf 68726792429613) (lf 141838207991812)) (node (lf 414364153214615564) (lf 181425459019852) (lf 8523800631) (lf 414364153214615564)) (node (lf 12483674284) (lf 122060287959238) (lf 3244321) (lf 12483674284)) (node (lf 846777897163456660) (lf 141302345490649) (lf 1572928) (lf 846777897163456660))) (node (node (lf 4764917767) (lf 35738221944865) (lf 69826438291535) (lf 4764917767)) (node (lf 55528894275589) (lf 6375989319) (lf 68727664771132) (lf 55528894275589)) (node (lf 4228259887) (lf 6510321755) (lf 3326251) (lf 4228259887)) (node (lf 104465886920854) (lf 486445941139210276) (lf 131953475846196) (lf 104465886920854))) (node (node (lf 3422740499) (lf 5704818693) (lf 62129722499121) (lf 3422740499)) (node (lf 56628540203047) (lf 7584096337) (lf 140754602934462) (lf 56628540203047)) (node (lf 62126769446959) (lf 123709890928845) (lf 3244363) (lf 62126769446959)) (node (lf 68723570860085) (lf 62129454243941) (lf 138551351017536) (lf 68723570860085))) (node (node (lf 118209782145171) (lf 12027736550504854511622) (lf 811091) (lf 118209782145171)) (node (lf 26940786647049) (lf 51132995510293) (lf 3195139) (lf 26940786647049)) (node (lf 132504104607917) (lf 123710025162959) (lf 3342701) (lf 132504104607917)) (node (lf 139101174472877) (lf 7584161833) (lf 138553766936676) (lf 139101174472877)))) (node (node (node (lf 2483101701) (lf 140200686117039) (lf 139104396091621) (lf 2483101701)) (node (lf 4362346513) (lf 5436448837) (lf 8523849851) (lf 4362346513)) (node (lf 3288702989) (lf 14564376788) (lf 3260709) (lf 3288702989)) (node (lf 34638307581975) (lf 9445746397716005126304) (lf 1867876) (lf 34638307581975))) (node (node (lf 13355901063) (lf 35738154827808) (lf 13503584176538181550126) (lf 13355901063)) (node (lf 95119098552453) (lf 7449731087) (lf 2089087) (lf 95119098552453)) (node (lf 7449468967) (lf 53332555767885) (lf 3277107) (lf 7449468967)) (node (lf 106115288703145) (lf 56631493189671) (lf 116560447045686) (lf 106115288703145))) (node (node (lf 5704425491) (lf 55531042021381) (lf 508966138500743216) (lf 5704425491)) (node (lf 10847144912193109417990) (lf 132506252353743) (lf 141304359002337) (lf 10847144912193109417990)) (node (lf 62126769446957) (lf 69825498701915) (lf 3178833) (lf 62126769446957)) (node (lf 68723839311925) (lf 7584161895) (lf 125358553464916) (lf 68723839311925))) (node (node (lf 1270064576834265106) (lf 126457663250566) (lf 2072805) (lf 1270064576834265106)) (node (lf 468400752277356552) (lf 50583239688212) (lf 3293443) (lf 468400752277356552)) (node (lf 3959857203) (lf 17114603743) (lf 3252619) (lf 3959857203)) (node (lf 69823350956091) (lf 132506789404841) (lf 138554572243056) (lf 69823350956091)))) (node (node (node (lf 4630814725) (lf 17114325179) (lf 139104396091565) (lf 4630814725)) (node (lf 1351717) (lf 7315497029) (lf 8523833403) (lf 1351717)) (node (lf 7315234853) (lf 6376087635) (lf 3227943) (lf 7315234853)) (node (lf 531454995955236886) (lf 1876069) (lf 2080894) (lf 531454995955236886))) (node (node (lf 2751537157) (lf 9445602264933595480224) (lf 140203907735727) (lf 2751537157)) (node (lf 125906229502117) (lf 16040714383) (lf 69826438225983) (lf 125906229502117)) (node (lf 12819226791) (lf 6510321741) (lf 3350935) (lf 12819226791)) (node (lf 8254906427) (lf 4353900032388126785574) (lf 126456051843126) (lf 8254906427))) (node (node (lf 5704687637) (lf 5839118407) (lf 9445818464106941382832) (lf 5704687637)) (node (lf 127005875298439) (lf 132506252353681) (lf 141304358772929) (lf 127005875298439)) (node (lf 62126769446929) (lf 69825364451415) (lf 3318163) (lf 62126769446929)) (node (lf 4094074925) (lf 7584161893) (lf 125358687682646) (lf 4094074925))) (node (node (lf 6241345557) (lf 5436399625) (lf 1876149) (lf 6241345557)) (node (lf 8560118005452542083208) (lf 52232641470487) (lf 3244303) (lf 8560118005452542083208)) (node (lf 11289668611578937106450) (lf 17114587343) (lf 3309947) (lf 11289668611578937106450)) (node (lf 69823216705591) (lf 1941613) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 1105927) (lf 17114325167) (lf 62129856897103) (lf 1105927)) (node (lf 55528894308389) (lf 15906513101) (lf 68727732019293) (lf 55528894308389)) (node (lf 12684992677) (lf 122060556427418) (lf 3195179) (lf 12684992677)) (node (lf 855785096552431766) (lf 59930162274341) (lf 100067638165556) (lf 855785096552431766))) (node (node (lf 26940249612297) (lf 5704884293) (lf 1974385) (lf 26940249612297)) (node (lf 56628003282983) (lf 62128917192783) (lf 572024230268092478) (lf 56628003282983)) (node (lf 1450033) (lf 8389369941) (lf 3342661) (lf 1450033)) (node (lf 1548349) (lf 1071984270166769830) (lf 123158187999296) (lf 1548349))) (node (node (lf 47832446984199) (lf 5839052807) (lf 974899) (lf 47832446984199)) (node (lf 1384489) (lf 6107619411) (lf 141303419248833) (lf 1384489)) (node (lf 132504104607919) (lf 12913288357382577635406) (lf 3342691) (lf 132504104607919)) (node (lf 106115557187765) (lf 7047258153) (lf 126458870415456) (lf 106115557187765))) (node (node (lf 4093911053) (lf 57179302821896) (lf 974935) (lf 4093911053)) (node (lf 483373) (lf 423386199232135190) (lf 3277079) (lf 483373)) (node (lf 32988906012708) (lf 53332622934096) (lf 138548129792016) (lf 32988906012708)) (node (lf 11732696719070832541742) (lf 68727060930637) (lf 11732696719070832541742) (lf 11732696719070832541742))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12f22fac25d05f9 0xb6418045f7891e 0x128c23182e88bf3 0x81410781068bf7) (w 0x117423184bc840b 0xc1422e82fe841f 0x64a182c25d05ff 0x2ac08081f90176)) (q (w 0x139427585090a42 0x121c00384e309d2 0x17fe20e84ba8bfb 0xc02300c4650329) (w 0x652301c45f08d6 0xb64175460582da 0x182624784a68c0f 0x37609b819b01b9))) (q (q (w 0x16540cdc4710b11 0x178c04a85c68c17 0x80c10681068c1b 0x8361c983b28407) (w 0x41a307c5730a89 0x119c1d2421f843e 0x184e10e81a28c23 0x16142c081ad0b0d)) (q (w 0xc6c0dc806e8c2b 0xc6e24784b88373 0x12e230bc16d0305 0x186e17e861988c6) (w 0x18762c081af0b0d 0x12f230fc48f0975 0x11ec25d462183e6 0x13ee27d80628c47)))) (q (q (q (w 0x185a0b1c163020d 0x64a312c00f001a 0x12b2096c131025a 0x11ec25e4131881e) (w 0x14942ab854a881f 0x41a313c101050e 0x18a60f081e7086e 0xaae15582af0c35)) (q (w 0xabe08084f30a4d 0x22a293c2d905d9 0x11a41d2461b8422 0x13f62b784fc8c57) (w 0x12b2280c4f30a01 0xf5c2c7462d882a 0x854083462f8b26 0x18c61fc858e842b))) (q (q (w 0x12b2319c2090345 0x125425e463587ee 0x18e623582ec8c6f 0x1302292c5250201) (w 0xdbc30d463b883a 0x76c253461b812a 0x7cc0c9463d8672 0x11ac0c0463f890e)) (q (w 0xa1c30785688c83 0x9ea322c42b0c87 0x15bc2744647847a 0x192e00385210c93) (w 0xa1c00386490a8d 0x19360ea84a68c93 0x151a327c16d02fd 0x11841d146518ade))))) (q (q (q (q (w 0x12141a982fc8ca7 0x195e0b681928cab 0x13cc2784659890e 0x13ce23383a089e3) (w 0x27c074465b85d2 0x197e24784a28cbb 0xbaa32cc1f30cb1 0x198e199866180ae)) (q (w 0x199616c848d05f9 0x199e22b811d08a1 0x1292334c4510832 0x914174466b8802) (w 0x13ac27480068cdb 0x60c23582ea89d3 0x115c14f841889d7 0x73c253441988a6))) (q (q (w 0x19c6157856c8cdf 0xa02339c2970945 0x40233ac2c707ce 0x11940c0464b8c96) (w 0x402337c66f039e 0x11a40c945218a42 0xbac23184a28cef 0x19ee23083a08cf3)) (q (w 0x41a2a3c547050d 0x118c25341df83be 0x9ea33fc2e90cfb 0x12f2340c24507b2) (w 0xcbc174468388ca 0x139427180068d0b 0x139619982ea89c7 0xbfa343c3330701)))) (q (q (q (w 0xd2c1c0468980b6 0x66422f81908d17 0x10ac0f786708323 0x66625c84bd0266) (w 0x132a338c3f90945 0xf84075468d843a 0x1194253468f813e 0x1882349c1810d23)) (q (w 0x15c0c04621890e 0x10040ec84a48d2b 0xa1c30785528d2f 0xbf21afc35f0c1f) (w 0x78c0ef469988c6 0x1a6e11e82f083bf 0x76c34ec33f094d 0x60c23483a28d3f))) (q (q (w 0x1a8e19f86068d43 0xa7c22946a580ae 0x119c1d9429f88ae 0x12e2354c3030d4f) (w 0xcfc17546ab883a 0x1abe1b484c68d5b 0xdbc26346b18416 0x1ad61c983b48d67)) (q (w 0x61a34ec48f0d39 0x10a431346b7812e 0x119c1db46b9884e 0x1af60af82388d77) (w 0x80a35fc4610765 0x1b0611a823b02ce 0xe42361c36b0721 0x1292362c2cf06ce)))))) (q (q (q (q (q (w 0xfe41d346c787f2 0x1b2e16582828d93 0x8041038167020d 0xeda366c2350476) (w 0xeca367c39304ba 0x1aec18146d18836 0x1b5623d85f68da7 0xc2236bc20b0341)) (q (w 0x6c0c346d9861a 0x12c35b40198032 0x1ac626b86b08db7 0x1aee12e86bb05f9) (w 0xc0a31dc47b0c75 0x11fc2fc46dd84ba 0x1b7e20e831a8bf3 0x1a1e1c3c307e9))) (q (q (w 0xe414143f589e2 0x1b860af81de89e3 0x77a371c2cb089d 0x1b9611d8239040e) (w 0x852373c25d0771 0x6fc34e42158436 0x2e40f5819e8437 0x1bae20e844a8dd3)) (q (w 0x132a35bc1bf0d6d 0x75434e46ed8836 0x1bbe0ea86088d3b 0x1b3a378c393076d) (w 0x80c11c46cf8912 0x7840834203812a 0x15c35646f383ce 0x40c08281e88deb)))) (q (q (q (w 0xa1c328853a8207 0x1b9437086cc820b 0x78c0b3823a83d3 0x41c10b84c683c7) (w 0x1b3e1e586ce8ca3 0x17fa372c4890be9 0xd6415545ff8906 0x1b7624486dc8557)) (q (w 0x1a277c4ef000d 0x13b400344e789ce 0x13b628e8100800f 0x40228ec51f0201) (w 0x14bc0bb41018a46 0x147e2a1828682ef 0xa1a291c545050d 0x152c143452f8a92))) (q (q (w 0xa1e2a682868a87 0xe522a2c55b0729 0x15741ca45498abe 0xe562ac83948a97) (w 0x126a2a6c5750935 0x15dc24d45598af2 0x13e62b884f88937 0x147a276c57109d9)) (q (w 0x15c41ca451f8ae2 0x142e2b9850a872b 0x1472273c57309cd 0x15cc291451d8ae6) (w 0x14362b7850c8a47 0x14ea28bc56f0a2d 0x15bc2a2453b8ade 0x143e2b5850e8a8b))))) (q (q (q (q (w 0x402003c56b000d 0x15ac29741018ad6 0x14f62ab853c8a5f 0x15522a0c5570a81) (w 0x155c27745558aae 0x150e2ab854289df 0x144a29ac5370a69 0x14dc28d45138a6e)) (q (w 0x14b629b852c8a37 0x1a82155c4850555 0x27c1d34537813e 0x27c315817e8aaf) (w 0x5c40b7864a8ab7 0x157e0e6822e8abb 0x11422b5c0d30781 0x602208c41105a6))) (q (q (w 0x8540d1456f82da 0xb8412f84e88ae3 0x17a22b9c30105fe 0xf742da457587ba) (w 0xe2e167838a8aef 0x179a2bcc3dd0b45 0xf8c37145a387ba 0x1a8610884c68c57)) (q (w 0x27c0bf46e386ea 0x1be610382388def 0x1bee36384650ded 0x1bf61d184610945) (w 0xe1237fc2c70505 0x25c1d242c5858a 0xba40258467030e 0x18e40c0470185de)))) (q (q (q (w 0x2fc062864a8c73 0x1c1624a831c8e07 0x8ba383c0c30d69 0xccc1c2470982a6) (w 0x150c2b2840c8e17 0x1c3e0ba81948e1b 0x6a4319c06b0c65 0x1c4e19182e88e23)) (q (w 0x131a38ac34f0701 0x8442dd471786ea 0x11ac0ca47198412 0x1c7626886e28e37) (w 0xeda193c3270e29 0x11940c947158186 0x1c8606081968e3f 0xe82391c4d1098d))) (q (q (w 0xcc41c2472587f2 0x1ca610482388e4f 0x14ca395c48f0d8d 0x6cc396c1fd0202) (w 0x1cc622383848e5f 0x129a399c17308d9 0x1cde0e487358926 0x1ce609381290975)) (q (w 0x1cee28f85610815 0x49c092871f0e71 0x56c27685288e3f 0x14a628f854e82b7) (w 0x130a2a7c1110815 0x874263473d899a 0x1d0626684c68e7f 0x13543a1c20b098d))))))) (q (q (q (q (q (q (w 0x1d1e23483b68e8b 0x12aa3a4c1270325 0x92c32d474b821a 0x70c39a474d880a) (w 0x1d461ba85c88e9f 0x1ad23a9c027076d 0x17b235ac129024a 0xe4c1d147558862)) (q (w 0xa9c15683b28eaf 0x1d4e01287528eb3 0x16b43adc21d0e2d 0xdd42f9475d8b92) (w 0x6de0db81fc8ebf 0xe823b0c43108ad 0xa641d347638726 0x1ac0d34765852a))) (q (q (w 0x1da615785668ecf 0x13442e2454f8a9e 0x136c2f8476b899a 0x17ca2f8c76b0b92) (w 0x17c42f785c709aa 0x1dae21884c88be3 0x1db623e83930ea5 0x1c5a378c47d0de1)) (q (w 0x434252476f899a 0x7bc1154771880e 0x127c1cd846c8ee7 0x127e33d84a48737) (w 0x1dc233dc4a1074d 0x3aa3b8c4070ca6 0x4443a547758026 0x132c21884e08e97)))) (q (q (q (w 0x7541174777898e 0x1dee24b84ba8ef3 0x1df614782930bf5 0x1dfe2a185650811) (w 0x11623c0c56d0855 0xcc41c0478387ee 0x1e1e24884a68f0b 0x14923b9c1c30ee5)) (q (w 0x1c1a3c4c1410292 0x120c215478b8902 0x7fa3c6c4bd097e 0xc4418441ff8a66) (w 0x1e4610a84c68f1f 0x15a40f784970f19 0xc723c6c5230c4e 0xb6c174407580ea))) (q (q (w 0x130422d84be863b 0x135410284c6897f 0x1c1c15483b68983 0x30c2458393079a) (w 0x130c09d86508e0f 0x2f4076413b898e 0x1e4e19c83808ca3 0x1e561aa834f0a85)) (q (w 0x1e5e1aa834f0a8d 0x12ea389c2db0e25 0x122c38a4799890e 0x184e03586128e2b) (w 0x57e0b3815f020d 0x19fa0b3c3310b71 0x196a3cdc701037e 0x128a3cec33107f2))))) (q (q (q (q (w 0x85c262479f8922 0x5860b48161020e 0x115a0b4c4350cd1 0x92c2fd416182c2) (w 0x31c0c94457880a 0x65a334c48b03e2 0xa841d947a18192 0x45c05447a3854a)) (q (w 0x132c20d83b48f4b 0x1e9e23e84a708c2 0xa323d4c1cf0949 0x10221a3c3470686) (w 0x13fc03047ab8ac2 0x2443434061800e 0x1ebe0f9822a8f5b 0x1b7a3d8c05b033d))) (q (q (w 0x57c37c46df8906 0x57e36681e10de6 0x127a366c2450f35 0x1ece122879b87f2) (w 0x13123dac24504fd 0x136c0af44d189a2 0x136e163838282bf 0x1ede20f82590765)) (q (w 0x1ee60f182050469 0x166a345c08d0d15 0x97413d459b87a6 0x1bae1e786ea8f77) (w 0xdfa3dec4970979 0xf7436647bf858e 0x1f0624285f68d9b 0x12e23e1c0b9033d)))) (q (q (q (w 0xaac15847c58846 0xac621182570557 0x151a355c4830d55 0xbb23e3c0a90a1a) (w 0x91417744f389e6 0xe4c1e383a28f93 0x74c3a5822e878f 0x188e24786228f97)) (q (w 0xc5e189831705d5 0x6523e6c33f05d1 0x1bea3e7c16d0902 0x5b423647d1839e) (w 0x1f5602b85268fa7 0x5b43ebc1cd0301 0x1f6e21884c28fb3 0x10d43eec36d0991))) (q (q (w 0x1f8602b87d68fbf 0x6bc0c347e382da 0xdbc26447e58166 0x10d41bb84c88fcf) (w 0xc1c017830886ef 0x180624086008fd3 0xe3a3f5c41d0c45 0xd8418f438f86de)) (q (w 0x1fb60f98228863f 0x1132335c1d30cd5 0x11323f7c1570596 0x73c0bf47f182a6) (w 0xfce06f83f28fe7 0xba23fac26f060d 0x5b434a47f78662 0x1fe60e684aa8d2b)))))) (q (q (q (q (q (w 0x69a07bc0d301ed 0x136409847fb843a 0x1ff606981a48263 0x8aa3ffc47f05f9) (w 0xb3c0b44801839e 0x65a0b4c4d30512 0x10c32542898c06 0x64c334819703da)) (q (w 0x5760ae81628c07 0xa1a0b1c2d90605 0x189a401c2990626 0x1eda402c1f703f2) (w 0x135c37147b787a2 0x14402c83f4900f 0x202e198867e9013 0x17aa18fc345063d))) (q (q (w 0x602406c3d307c6 0x123c31e455d8aba 0x5c400b80608c7b 0xb9c0c0818502da) (w 0x20461f6856a901f 0x143402f87210155 0x204e292852109de 0x10ea40ac1170955)) (q (w 0x5fa09ec13d056e 0xc0a15bc1d9102a 0x10ee02f81970052 0xc023c9c0910f25) (w 0x10c426246198c32 0x1cc6398822e902b 0x132240bc29704f5 0xe1240cc41b0696)))) (q (q (q (w 0x10c420c481b8672 0x9c41bf441989aa 0x77c10286bc903b 0x9b235ec7b903c6) (w 0x11223dcc3bd0566 0x1ee42b5481f8836 0x1ee60df86348ad7 0x11b234dc04b0d35)) (q (w 0xae41c14821892a 0x1bc61e486f09047 0x195a412c481032d 0xb5c1c848278902) (w 0x20a602b86168723 0x1db2415c4cd1029 0xcec22b476d8792 0x7a60d481e888af))) (q (q (w 0x1af238fc4870e3d 0x122435446bd89aa 0x1c961eb87248d53 0x10ea0b1c47f02c5) (w 0x42c3b8443b891a 0xac61ac82b08ee3 0x1862144c48d0511 0xf343c54619890a)) (q (w 0x1d3619d874c8f17 0xac23bec33b0ef9 0x27c30b42b1857a 0xc8c1978286905b) (w 0xe4c04f83a48647 0x166e1f4859a905f 0x20ba418c06b0b59 0x1d4c32548338792))))) (q (q (q (q (w 0x5fc09381b30086 0x195c0cb80e90306 0x20d6061848b02da 0x20d4074810d02fd) (w 0x60a41ac0c302da 0x3ac0b68835001a 0x27c1c980c3079a 0x20de0538182906b)) (q (w 0x65a41cc4cf0985 0xc3c1c6483b8186 0x6cc0da8192907b 0x19de33b83b4907f) (w 0xeca420c129024e 0x21161c9884384ba 0xd72423c46705d5 0xe82424c5230aa6))) (q (q (w 0x212e233824107f6 0x213602e8175032d 0x213e19d867305d1 0x95c33282a30501) (w 0x214e08580ac90a3 0x1b1a42ac5090159 0xcc41bf46538ca6 0x21661b4830a90af)) (q (w 0x216e10481ad033d 0x2176092812f0899 0x1176231845d0f89 0x18a359c2110d65) (w 0x1f160ca8193004a 0x189a300c6010975 0x9ea42fc35706b2 0xb44146486187ba)))) (q (q (q (w 0x133c39f42d185aa 0x117e22f868285ab 0x1a0e27785190199 0x218e06983ed0779) (w 0x219605584ef0a21 0x32e29085170195 0x195a433c2c70899 0x60a434c0c703f2)) (q (w 0x18a4268486b813e 0x604009886489a3 0x47411b462982fe 0xa8c224411d8242) (w 0xe9a090c4230972 0x9141ee82ed02fa 0xd6412b82fc90cb 0x4040ff486d88f6))) (q (q (w 0x21be052817e83ff 0x21c61a8834d0a8d 0x1a4a439c1290855 0x192243ac33f00ae) (w 0x1540278877847e 0x95c16c86a305d2 0x76c2b7487984be 0xef61f583bc90f7)) (q (w 0x64a1d6c3ad0325 0x30c076487d8186 0x11f40b6887c90ff 0x2206046838490fb) (w 0x1a22441c4010c4d 0xc02344c1a704aa 0x754114488580ba 0x22260308302910f)))))))) (q (q (q (q (q (q (q (w 0x13a4195833d0a8d 0x2236048822c9117 0x18e222fc45f0325 0x72c437488f839a) (w 0x224e048822e9123 0x2a244ac2fb0321 0x5c438148978026 0x1d1c31f489982de)) (q (w 0x189a3a3c4830186 0x20ba44dc1c303a6 0x139c27d482f848a 0x99402f86d289f7) (w 0x227628685208da7 0x227e24883290945 0x1ec2450c05100c1 0x225422f47b183d6))) (q (q (w 0x30c0f984830e8e 0x225604b817e8e8f 0xf1e1fc809f078d 0x1462451c48f0949) (w 0xb413748a589de 0x229e19886cc805b 0x12e2454c16f02fd 0xc72455c355084e)) (q (w 0x22be12288ad8652 0xb32458c4ef0f11 0x93c1d245298a52 0x7bc3bd40a18142) (w 0x22d60ba846c9167 0x3b245bc07b0c11 0xb1c38548b98256 0x148406084e89177)))) (q (q (q (w 0x22fe0a98228917b 0x230624883130945 0x230e24981c70949 0x68a462c4250a41) (w 0x43431348c78356 0xe4c12287249193 0x232e0a782288e4b 0x233622681110891)) (q (w 0xe12394c1ad0e51 0xcdc1c2432f865e 0x233e28e8514866f 0xffc25182910891) (w 0x234e03586d891a3 0x1492467c8cf0199 0x17fa46ac1f503de 0x213a2ffc41d0d7e))) (q (q (w 0x7343f646bf85b2 0x235e03e822a8fdb 0xed246cc20f0dc9 0x1f42b748db88c2) (w 0x237e0f6862691bb 0x1b4a470c05f09d1 0x4cc1da48e38192 0x3840bf48e58256)) (q (w 0x239e0b682290cae 0x13fe3e2800709fd 0x1842474c24705dd 0x9d41744611848a) (w 0x1f84235866291d7 0x23be02c84e891db 0x23c615682a30899 0x1654479c36f05a9))))) (q (q (q (q (w 0x8b403d822891eb 0x23e6153830291ef 0x131a47dc15311ed 0x4e406d48fd899e) (w 0x11b2015c08b0056 0xaa418d40db862a 0xbb209cc35905fa 0x240616c88ff848a)) (q (w 0x240e10e84d30991 0x23541ac88730ef5 0x1e1a482c52108fe 0x101c25247878652) (w 0x16b447985c8920f 0x49406749098b7e 0x3aa485c0eb01de 0x844391490d8052))) (q (q (w 0x244624984a4921f 0x2b407680fd019d 0xe12489c90b10a6 0x126c2364915851e) (w 0x145428889128937 0xa1a48bc4e709de 0xa9c1ab8919847e 0x246e16c847f0606)) (q (w 0x3b240fc81f0995 0x113a48ec0eb10a6 0x7340c2491f82ae 0x189a491c09f1243) (w 0xa1a492c31b0552 0xd5c1ac848f0d7e 0x72c0528184924f 0x1b5409989249253)))) (q (q (q (w 0x74c48349258636 0x24ae4798584920f 0x244a496c4d31079 0x144c28d83f500ba) (w 0x9d412e832b050e 0x24be013829504ae 0x1524284851b1225 0x24bc2fc4931872a)) (q (w 0x91c16c847f05fa 0x70e0e18910925f 0x244612382570c91 0xb64175892f05d9) (w 0x2fc31349019202 0x11cc2ca492f84c6 0xf0249ac5831267 0x81c083493781ae))) (q (q (w 0x222a103c1a30402 0x10c12b888b80aa 0xb6417e80271202 0x1dd249cc47f0bf2) (w 0x1540304775801a 0x11fc17e80270086 0x3ba49dc5f905b2 0x112249ec00d0026)) (q (w 0x24e249fc2a10552 0x9c030494182f2 0xbf24a1c47f05fa 0x23ae16c847f11d6) (w 0x8fc23684951221 0x3ac061818d0a92 0xfd4174824510a6 0xbf401384ef0a22)))))) (q (q (q (q (q (w 0x23ac2fc82d908fe 0xba4021891090a7 0xb6417e80271282 0x11fc0bc89010bf2) (w 0x3b40c78637047e 0x11fc4a188eb10a6 0x10c4a082e9002a 0xb640bc89010bf2)) (q (w 0x17e416c894290a7 0x2506336858e91d7 0x6120a1c1430a41 0x22824a1c0990396) (w 0x4340c248a180b2 0x125414349458132 0x251e25f84bd0552 0x18da4a4c11101dd))) (q (q (w 0x2642fe891103ee 0x5b402e8617013e 0x17e423f82fd004e 0xb6417582ed052a) (w 0x252e355890a8c6f 0x245e00a8245122d 0x102a429c8530b05 0x27c29b81850232)) (q (w 0x2536237858e8817 0x253e0b88183013e 0x14742c985151295 0x6fc08681250262) (w 0x3ac2c7846502de 0x440c1818501de 0x253c475809d049e 0x17e423f82fd004e)))) (q (q (q (w 0xb64175832105da 0x185c04e86368263 0x4c602b81310c6f 0x17f23dec1f70f79) (w 0x214a2fec16d0132 0x27c2fe41318262 0x4c6098858c8bfb 0x165419481c71249)) (q (w 0x11fc17e81710302 0xb6417582ed052a 0x242c195892e924b 0x4944a285210a2e) (w 0x60c07580ef02de 0xbf4013809d0022 0xbb414a85f908fe 0x2492485c2d905d6))) (q (q (w 0x23ac0b881830132 0xbf401388a11216 0x23ae23f85f905b2 0x214c47580570c6d) (w 0x11cc2c141318262 0x125c0d984bc8c6f 0xb64331885291d7 0x10c41dd41318262)) (q (w 0xb4c146485387d6 0xcac488490b859e 0x249617582ed052a 0xb6423f82fd004e) (w 0x150c2a5492f8bf2 0x252e12b825d128b 0x95c4a585430935 0x252e2a5846c8937))))) (q (q (q (q (w 0x1bd419581c50935 0x5c40c18181013e 0xbac1768295125e 0x240416c847f05fa) (w 0x51429041318262 0xca42a3449b829a 0x52c0a1492f8676 0x52e0e388a88287)) (q (w 0x22a612e8275122d 0x4c248bc04300c1 0x152c06d41319276 0xbb404f82951222) (w 0xb640b6861705d6 0x165206dc25d08fe 0x27430b493b88de 0x13bc06d494f80b2))) (q (q (w 0x24641744951929e 0x17402b89509233 0x222c174495180be 0x19b24a9c0ef04ea) (w 0x11cc2f149559116 0x6e404345a18b42 0x634114846d0126 0x9c448e8041031e)) (q (w 0xf444582e904ea 0x2b4089811501fa 0x141c28184f712a6 0xf6277851109d2) (w 0x11b43c484991221 0x9d411f891d031a 0xf4288893905d2 0x95c277825d0a96)))) (q (q (q (w 0x17c17e89511202 0xb6409885f900ba 0x24c043404188fe 0x14840a1810d021e) (w 0x63423681b90932 0x8fc488891d0176 0x10444582e904ea 0x95c12e854b007a)) (q (w 0x11fc17e89511202 0x13a4283850305b2 0x17c02e84ef0a22 0x1d201ec1310bf2) (w 0xcfc16c87870922 0x95c4aa404190f2 0x1194251407585b2 0x17403a803c810f))) (q (q (w 0xbf44a8890100be 0x4c42fc82d908fe 0xbf44a8890100aa 0xb6423f81310bf2) (w 0xbf203ac333007b 0xb6423f82e9103a 0x1e2201ec075007a 0x84140407582de)) (q (w 0x43e23785e88127 0x4c611f825f1221 0x3aa0dcc0231219 0x6e418180250042) (w 0x1f8403a82288373 0x1d62a188d5039a 0x158a138c94d0b29 0x93c0b8840b09d2))))))) (q (q (q (q (q (q (w 0xbac17681830eca 0x27c0dc8057013e 0x102e16c847f04e2 0x154c1bd807506b9) (w 0xa543868523089e 0xbac17683171286 0x165a03ac15311e2 0x15c03a44999256)) (q (w 0x1d6205803d05b2 0x1704205c20b0e45 0xd2c2cb846f0b6a 0x13de03a803d0b2a) (w 0xb8c2c680951079 0x161c1a9834b05e6 0x2640eb81848a07 0x161c26e858c8a0f))) (q (q (w 0xb6417583210a06 0x13dc01e835300ea 0xfd203ac59500ae 0x60c127880302e2) (w 0x27c17582ed0a6e 0x5c4153888889ef 0xbb40c184f7049e 0x6e402b809f05b2)) (q (w 0xb6423f8075013e 0x1740244075807a 0xab41dc854a8093 0x36c14380bb08da) (w 0xfd42fe88130a9a 0x1e4024800709de 0x10ec23f894f038a 0xa540b68181062e)))) (q (q (q (w 0x26416c82eb05da 0x17418140078c2e 0xf402b800681b7 0x27c414400780ea) (w 0x1942003c075000e 0x150c31380350f12 0x15840a084ec80eb 0x84012840901da)) (q (w 0xa8c15683030fe2 0xef203ac075054e 0xa5c03a43bd8862 0x11fc3a787870956) (w 0x1bd4003407585b2 0x30c1dc400785b2 0x1b7413a891289ef 0x10744a545038606))) (q (q (w 0x24c18144b18962 0xc0a2a6c2a70546 0x97c01a891d004a 0x42a685430a22) (w 0x17a600389348ac7 0x140a328c07d045d 0x140e02185110a32 0xb6403088a90605)) (q (w 0x150c2818519802a 0xb6400a823f0ac6 0x1c361ab83590a07 0xba2391c04f1115) (w 0x174387481d8666 0x5c00880ea8e1f 0xa0a414c84d07ea 0x8c48e483d801a))))) (q (q (q (q (w 0x139c02f80c10606 0x54c22748798a16 0xd241a2828c9113 0x64406083f4868b) (w 0x11fc0f9870f1236 0x5040a489049153 0x23ec27484ef11ee 0x21e42b488a900be)) (q (w 0x7cc38782d9002a 0x235a3a3c74708fe 0x12742f440838106 0x235e39182e89153) (w 0x64a0dbc1b708d9 0xedc21684690266 0xa1a47dc0c309ee 0x541fa8091122a))) (q (q (w 0x1140db870e9203 0x5441483f50176 0x21c42a285630a6a 0xd341a98351050e) (w 0x12ac03d8384836f 0xb6411f81b68a6b 0x6de003803d08fe 0x14d614782970a69)) (q (w 0x1c23f81b70a05 0x6de01e834d06a2 0x2072414c1170159 0x5da0dbc2d9036e) (w 0x143c1ca846d036a 0x23043c388290a12 0x542f485030632 0x1c2a681b9000a)))) (q (q (q (w 0x5de23f82d9007a 0xc0c23682751261 0xb6428c8043008a 0xc6400a800708fe) (w 0x1c01e847f0a06 0x245c47c404382ee 0x5401e81770086 0x2472021c2d908fe)) (q (w 0x6a42c240458042 0x10bc0a2844e82ef 0x10c3e641a98892 0xc0a021c2d90bd2) (w 0xb640dac05f04be 0x134c0b041b988fe 0x171421883eb05ae 0x17042e485c30afa))) (q (q (w 0x1e1c08c840882c3 0x2541c843958946 0x6a441480e88723 0x247413c83950936) (w 0xf418c8007031a 0x45c4a4418d82e6 0x2ec29281dd0952 0x6341818275123a)) (q (w 0x142418c846d02e6 0x159c4938549050e 0xfd427484e309de 0x21e42b4803d0372) (w 0x63623f82d9000e 0x15ec18784d70721 0x16340b085970b26 0x23c439b849a82c3)))))) (q (q (q (q (q (w 0x13a4428803902c2 0x13c0c683590a9a 0x11fc16c82f305c6 0x10c0db803d0696) (w 0x22a42ca801505ce 0x165416c87cd047e 0x124c39940439152 0x129c0ee840882c3)) (q (w 0x1d4c33a84610946 0x1b7412e80350ac2 0x14d4143851f07ea 0xf41a68351009e) (w 0xb643fb80150662 0x4fc074418d88fe 0x6a60c38231012e 0x24620c6c18d0085))) (q (q (w 0x17a20dbc88b07ea 0x114181418d831a 0x142c2738265018a 0x16143a28592808b) (w 0x6e601e834b0b2e 0x6a2132c0950b19 0x1cdc20081bf0e06 0xd740dc88c10f0e)) (q (w 0x154c19f804b007a 0x1c0278055008a 0x1c640bb82d908fe 0x245c181404584ca) (w 0x161a0d4c2a70a9a 0x6a40c68043008a 0xb6423f803d00aa 0xba438680070b06)))) (q (q (q (w 0xf423f82d9067e 0x10840fe4045800e 0x11a447d87370326 0x30c27b83b7055a) (w 0x21e42b4853104ba 0xcfc01e83f5124e 0x213436980070eea 0x11fc02280430186)) (q (w 0x1a8c454859505b2 0x11619886068087 0x1d2021c0430bd1 0x2440ea89010f96) (w 0xf41a68351009e 0xb643fb80430662 0xa5c2b1851880eb 0x75417487870956))) (q (q (w 0x11fc16c804f067e 0x6360218007007a 0x20a447b818f01d1 0x13bc18185090f12) (w 0xd7421d82a709c6 0x129c255855308ca 0x1cdc0ea88790f0e 0xb640278055067e)) (q (w 0x10c003803d08fe 0x1f3203ac18d00ea 0xb6403a818d0e8e 0x1e0218007007a) (w 0x1a8a01ec1f10a49 0x12aa003c5e9000e 0x10e1fc86fd0d6e 0x1e16c866d000d))))) (q (q (q (q (w 0x1d6097812b0c45 0x1a0c6c7450b09 0xcfc2554007867e 0x6e616c866c8353) (w 0xbb2003c0070bd1 0x1c2c0430f8e46 0xd760b587288633 0x20241c8c16d0875)) (q (w 0x5ac0f18202872b 0x11dc2c7442f89be 0x160a0dcc1b90953 0x181c0dc850380ae) (w 0x2c420983a88373 0x8040ae450f87e2 0x1be2100c23b046a 0x8040f086f302ba))) (q (q (w 0x78616c839482bb 0xfdc23288950751 0x11940bf4201894e 0x8ee0d58318846b) (w 0x5fc314810b0451 0xebe1d780cc872b 0x14660e081cb0a49 0x132229ac235094d)) (q (w 0x140c303454d8836 0x158e19981b88aa7 0x11cc0dc833f0b29 0x1726286892e8afb) (w 0x4f22bec57d0b05 0x158c2c645e981a6 0x181e28480aa8ac7 0x242224cc4990b29)))) (q (q (q (w 0x18361bc860d012a 0x1ade2dc890f0b59 0x216c30d85e90991 0x17a62e3821d09ae) (w 0x1adc2f4840b1211 0x17a61bc860d125a 0x6e419f84990ac5 0xebe1d7846c8ac7)) (q (w 0x1424236839d0155 0x1241fa84e30ab2 0x5c0e2807903ae 0xcfc30b818105da) (w 0x158c1c8816d00ae 0x1c23f82d90afa 0x41a024c1b90626 0x12a203cc2190426))) (q (q (w 0x23435e85930086 0xcc402287850096 0x160c2c389350c3a 0x1eb416c8663000e) (w 0x9c45040438092 0x104175404585fa 0xcfc16c847f05fa 0x6e649a80418092)) (q (w 0xb6412b8131061d 0x10c2c642138656 0xbb40b881308087 0x8663c382d90302) (w 0x16c179836f0bd1 0xb8c17583210082 0x15c02485f905b2 0x1060dc80430632))))))))) (q (q (q (q (q (q (q (q (w 0x17417e85031249 0xb6402083910bf2 0x6e40bc804908fe 0x73c45082188083) (w 0x12640214219804e 0x17e423f82fd0432 0x6e402082d90092 0x6e43f180408087)) (q (w 0x332020c5970086 0x213438780438256 0xcc445b87848093 0x1042c1893306a6) (w 0x1b220dcc2d909ca 0x163c04b867105ce 0x86c02587e5030e 0x1634132842f0b26))) (q (q (w 0x1040dc8319091e 0x61e2c186a30b0e 0x61c2c180070c39 0xeba0c3c5831266) (w 0x6540cb84b303f2 0x137404a815c8373 0x15402781b682bb 0x93410982e8836f)) (q (w 0x33428a852309ce 0x6441d8812f0052 0x84e16c83030c02 0x91c176800d04fd) (w 0x86e12388768433 0x10ac17682c31079 0x148c273856d049a 0x4bc06685150a36)))) (q (q (q (w 0x117c24a82a90762 0x7cc310805d097e 0xb6417e8027000e 0x9e02085f908fe) (w 0xd5c12f81b70d45 0x10416c830306b2 0x4c3d241b788fe 0x16441c983a50742)) (q (w 0x6dc499424d8b1e 0x97e10d82ec836f 0x249c12285130499 0x11dc02080070b1e) (w 0x8ec0db805b0ffa 0x24cc35183190b0a 0xd5c0038212836f 0x1040f9870f06b2))) (q (q (w 0x86c46b421388fe 0x1c3c1ac835705b2 0x10402f847f03e6 0x97c0db81870426) (w 0x7cc387821300be 0x11fc0c382d9036e 0x6de020835906ae 0x84e2c888110b1d)) (q (w 0x1ff2126c4250975 0x8ee2c285910476 0x8ea12fc5491041 0xbf402d831904ba) (w 0x6dc2fc847f05b2 0x160c0c381b7004e 0x5fa0c3c7d5004f 0x21cc11441b7822e))))) (q (q (q (q (w 0x5742c3423b8976 0x112c166430f8b2a 0x8404784b70502 0x45418180850452) (w 0x4c403781170216 0x5c40b780ab0436 0xb640e687e1030a 0xd4c013800708fe)) (q (w 0x1414291855105ce 0xa5414385130a5e 0x91c020835906ae 0x1ce4114406f848a) (w 0x4563528026810b 0xc3a098c4250895 0x1c037858d0c2a 0x4540c3804106a6))) (q (q (w 0x161401381790aa6 0x114176406f8632 0x9c23f82d90bf2 0x14c40fd404580de) (w 0x97410941158a3a 0x11fc16c82fd04aa 0x16140378045048a 0x219443740458632)) (q (w 0x1474401846d0a92 0x146c09584b303ee 0x6e40cb81950a2a 0x11fc16c82fb04ba) (w 0x9ea037c35902da 0x86c14381878522 0xc0c10c805d07ea 0xe44003847f00de)))) (q (q (q (w 0xd5c013804505b2 0x97a003c04106b2 0x91c122821b07ea 0x14840fc894680df) (w 0x5c08983f509d2 0xa54407818311d6 0x17e402e87d505ce 0x5b423f80070cca)) (q (w 0x9c02082d90722 0x9c16c8661008a 0x9e1a586ec800f 0x4c2020c29304f5) (w 0x31c1da40458e72 0xffc44141318842 0x6e621c88388307 0xefa042c1f50109))) (q (q (w 0x4f426542138836 0xca431342198116 0x4ac397425f8676 0xb363b484088523) (w 0x84a17dc0c90c95 0x2274055421384aa 0xc6628584f4861f 0x17d201ec1ed0079)) (q (w 0x2742fe432b890a 0xb2616484f0873b 0xebe0c287b90a6d 0x68a1d8c4891085) (w 0xf7c2c7442f80b6 0x12661ee894c88bf 0xf8c2c944a9800e 0x5760d6815c8967)))))) (q (q (q (q (q (w 0x1a272c3dd000d 0xf343ab44f187d2 0x3a403c87c28a0b 0x14be05c82128a47) (w 0x12f425c81ef0d71 0x85e10b821e8aa3 0x1462067c8a5019d 0x2640bf421f828e)) (q (w 0x156601a80ec8aa7 0x212a2b1c1ab0ff9 0x135c359457d87b2 0x17d6246884c8bd3) (w 0x1c3a2fcc47b0635 0x4442a745fd891a 0x180624488448a9f 0x20ba306c3d510fd))) (q (q (w 0x122c27b462187c2 0x198624188aa89ef 0x4c20dac48d0369 0xf7c07441318916) (w 0x1a8e24486ba8ccb 0x238a359c48710d1 0x31c42046b7891a 0x1600280488d77)) (q (w 0x1542024c4b50961 0x122c30144b18906 0x15462468812896b 0x21d2300c3cb0c01) (w 0x122c35d460383b6 0x1624680048d77 0x192616180370c91 0x9fa369c1190895)))) (q (q (q (w 0x19261f3827b0c92 0x1bce0a78147055d 0xf0222fc45f0b01 0x163a37cc65504aa) (w 0xf4c2d244e589ca 0x163c1e485908b4b 0x1c0e1ee858e8793 0xeba2d3c3e30b4d)) (q (w 0x7ac0d143af813e 0x1c36254819a8347 0x2354115821f0459 0x15ae069856a843f) (w 0xe8a387c14f11a9 0x1a241df454f8a9e 0x83c25c81eb0836 0x1a261a986f908c6))) (q (q (w 0x67403c80af01ed 0x2be03480650016 0x3de115870f045d 0xfec12082c30535) (w 0xd5c16f8704833b 0x7140eb85248537 0xb7c2be85468df3 0x14622b9c3010ae6)) (q (w 0x3de10f80f701fa 0x186210fc16f0301 0x14e412845198a5e 0x15f602d86e88a5f) (w 0x1a3230cc0b90341 0xb7c180468d8836 0x100c46246e986ae 0x126c161844f089a))))) (q (q (q (q (w 0xb8444244038a8e 0x1c1602f87208937 0x65425e82f70091 0x13bc0fb84970ef6) (w 0x1260b68705073a 0x27c2ad869b0309 0x1a6e1578780873b 0x1be4026805309dd)) (q (w 0x1c3e0b686f68e0b 0x20ea390c053106d 0x814268472382da 0x8f42ab41e783ce) (w 0x13461b187da840b 0x11521bbc21106ed 0x119c1d8455785a6 0xd2c20d87298dca))) (q (q (w 0x1d1e40c86a88e67 0xcda0dcc36d0371 0x1c1c21643378582 0xcaa1b6c5690f16) (w 0x7fa195c6ab08c6 0x4cc21546ab8266 0xfa42c047078972 0x1da604088dc8eaf)) (q (w 0x23822b9c2570ae5 0x44128477580ba 0x36a3c0c28104f6 0xec27a84e705c2) (w 0x1adc13d82810022 0xf4c2c840db84ba 0x1e1603481a689eb 0x1e8238dc71b0db9)))) (q (q (q (w 0xf429084ef0eea 0x63c1dc478983da 0x11841d8478b8d52 0x1eb61a586e48f4b) (w 0x1e122b9c57305fd 0x6ac0d040d781ae 0x7040bf478581a6 0x1a0c28a80a70a3a)) (q (w 0x65402f8891019a 0x29e0b686570bfa 0x3361ec82450f39 0x129a1d2c2450749) (w 0xc3418346838662 0x190632082ea860f 0x1ea23cec0bb1179 0xcb42a347c387ee))) (q (q (w 0xf9c43347cd89d2 0x1f9614b84088fc3 0x1e8c151846705f9 0xd7626f835c8fef) (w 0xf6e1fc83db0895 0x78c36086e10405 0x80e02b888e83c7 0x1d8a360c3630e85)) (q (w 0x12a42c546e1848a 0x106c1e147638336 0x27c27543c384aa 0x160c28185810b1e) (w 0xc840ae819b08e6 0x163c1d785828ffb 0x66c26e85030b02 0x5743fe847308be))))))) (q (q (q (q (q (q (w 0xebe0eb80aa82bb 0x20920aec46f02b9 0xf443dd447382da 0x10e413483ba87a3) (w 0x10041fc86288777 0xc6c10982fc8f77 0x1ff61b488fc8427 0xc642980310779)) (q (w 0x10322a9c1d90aa5 0xcaa206c2af0ace 0x12440c1480f86a6 0x204e19c8737094e) (w 0x206616f83570dc9 0xea21aec09506b9 0x60404b84650f86 0x17323e1c1cf030a))) (q (q (w 0x3a240ec4a908e2 0x141604d85050222 0x208616f83130ffd 0x1e020c3c295030d) (w 0xd6a223c3f9088e 0xda441c460f8c1e 0x20a60a983da904b 0xe7c17883210955)) (q (w 0x96413d482f847a 0xcfc36647a38f46 0x20de213860e8d9b 0x5b4028805909fd) (w 0x20ee153862689ff 0x23ba295c52b02b1 0x9841dc483d80a2 0xbaa420c48b0192)))) (q (q (q (w 0x9bc183484385ba 0x1fac3d886a8908b 0x7dc3bd46a9883a 0x8fc1ff85fa8ef7) (w 0x212e19984ea8f63 0x1e7a426c3390955 0xcc433c479f864a 0x1b661b486d88cf3)) (q (w 0xe3214ec29d0719 0xd8442243438686 0x19f4356428b8516 0x135c04a838e86c3) (w 0xc8431a83a0871b 0x23fc0df82ef08ce 0x18d619d87b0871f 0x1ab616182bd0c1d))) (q (q (w 0x8d23d8c48f0ce1 0x211634b81d9014a 0x7240ee80450c4d 0x1163638341065a) (w 0x214616f88c105f9 0xd36163834d06fd 0x216e22d84630605 0x219621182bd0fe1)) (q (w 0xabc0c181dd0949 0x21a6231866c90cf 0x123c32f81210089 0x1a4437b404587f2) (w 0xb6437a85f28d23 0x184417446f58952 0xcb41a086268c23 0x60a437c1c903ba))))) (q (q (q (q (w 0x5b43f948718262 0x464088822e8fe7 0x77420084aa90e7 0xa3e147825090eb) (w 0x21de086810b0309 0xe123d7c1d50f5d 0x1f9a3bec3310efa 0x2e435448798836)) (q (w 0xad401646a98772 0xad60b9879c805b 0x113a434c8690945 0xc2a0a6c3e7029a) (w 0xc4136487f80d6 0x13543ed426d90a6 0x1e660f9879890a7 0x12aa441c53b0f01))) (q (q (w 0x24419c81d50e62 0x1d4e3a987a08e63 0x1cf20ddc1730375 0xbb21b9c43506e6) (w 0x91e05682470026 0x12f2342c23f0d09 0xaa413d44bd8e0e 0x1c1e1aa82bb0972)) (q (w 0x9ec141802304cd 0xd5415d837e8047 0x1e8603381a484cf 0x1daa40fc211103d) (w 0xf643f7476b89aa 0x9141fc84f2910b 0x1fde15087f689e7 0x192616f82e10c91)))) (q (q (q (w 0x161a135c26b126d 0x1c2c5488b83aa 0xfb61f68580911f 0x17442f786a50bb5) (w 0x132c1c384c48ba3 0xab41898644870f 0x103c25d81290886 0x1ea414c847b0452)) (q (w 0x110e0e78609091e 0x12ac09382930c4d 0x1f2c3a7822f0456 0x8ec14c86428bdf) (w 0x123c23d8609094a 0xab424784a70626 0x65a11dc6230daa 0x132a021c1950086))) (q (q (w 0x8ea321c4610da2 0x90c02046a583aa 0x14940c384ef0cbe 0x1292020c4290d72) (w 0x90e0e982290222 0xbdc0b983ad02c1 0x17f438d83570082 0x11ec35b825d0daa)) (q (w 0x1b9416f8040875b 0xeb40fb84b70936 0x10623d825d0d6e 0xa94204824904f5) (w 0x205a1d6c5430562 0x12de0c3865f0526 0xeb4152809309d1 0xbf416f82e10c4e)))))) (q (q (q (q (q (w 0x217c2b3831b05fe 0x24e29282af0a42 0xeb63e081330635 0x234a1bbc4d506ed) (w 0x123424d46d186d6 0x1c6e24387bc8937 0x1ed23bdc4870ef5 0x137c0f147b587ba)) (q (w 0xf361e6850483c7 0x1fda282c3d70f65 0x91430847bd8912 0x17fe24185fe8c23) (w 0x1d4a3c5c48b0f15 0x121434447538916 0x1161eb80448d13 0x100a222c445088d))) (q (q (w 0x1234053440387ce 0x36e24480da814f 0x122223c4890f11 0xf4c2f64049890e) (w 0xb9c10087f88f13 0x69a100c1cf047a 0x188c0b181eb00b6 0x134626984d085cf)) (q (w 0x199a3fbc3f71145 0xf1421884d11216 0x374263481789a6 0x741b180f501f6) (w 0xb4c1298009051a 0x143c0588459059e 0x166c1e481650826 0x2626983c5102e)))) (q (q (q (w 0x131c00382e3042e 0x174206ec36f09a6 0x11dc2d382e307c6 0x3d6179862f0952) (w 0x11b206ec00701ba 0x3d40034253928a 0x95420d82e681eb 0x149a287c81110c6)) (q (w 0xd5c143821b1012 0xb6410986bf0272 0x5c42328007078a 0x7c254859508fe) (w 0xb9c2ca459b81aa 0x204443182550836 0xd5c2a142e78952 0x11b42a5886d0426))) (q (q (w 0xb9c2dc848f0d7e 0x12a423f85970b36 0xeac00383c505b2 0x149a173c0d5072e) (w 0x146c0f0800500de 0xb6423f886d02da 0xa1c11f87d480df 0x1bc2a487d3092a)) (q (w 0x7c16c847f10da 0xb9c1d580df072e 0x1be06e86f501ba 0x86c0f0c0550a4d) (w 0x143c2cf817507ea 0x21b41ab8253050e 0x16a424786bf0426 0x35423b806f0b56))))) (q (q (q (q (w 0xf1416c84a908fe 0x7c1d580dd000e 0x1d5c003406f872e 0x11dc2cc406f80de) (w 0x110c2bc42e787d2 0x35c2e0856303d6 0x117c1d5835d00d2 0x86c0f084e881af)) (q (w 0x94c06b857702ea 0xeac07a83dd0a8e 0x4e424786bf003e 0xf1416c821306ae) (w 0x35423f84a90b46 0x1c06e857508be 0x4643d5401f80de 0x13c32f84a709c6))) (q (q (w 0x1be247833f00aa 0x58c12980470435 0x149c17582730652 0xf7435f82d908fe) (w 0x15ac2c240d5800e 0x7c00383c505e6 0x35c34f82e681af 0x35e00384e5091e)) (q (w 0x35c2ce856b0b75 0xb6417983e9036a 0x7c06e8007078a 0x4e424780d4803f) (w 0x165a06ac47f05b2 0x1bc06a40d781ba 0x1afc1cb83ab087e 0x3d4272801f091e)))) (q (q (q (w 0x7e254859501ae 0xf2423b86030b49 0x1be00384a90f12 0x45c327401f803e) (w 0x219a06ac1d91146 0x173a06bc287091e 0xcba06ec5d70952 0x1d2407440f58582)) (q (w 0x1104152869a8273 0x17e41bf86b90266 0xda43f441638daa 0xdac14e86c2836b) (w 0x84e18b860e83c3 0x9ce15382a90bf1 0xa7603d807d0c11 0xa9615282a30bf1))) (q (q (w 0xa9e09581330771 0x9fe140828f04fd 0x111a147c3650685 0x1c1430b42c18cd2) (w 0x13543b042d98c9e 0x1a8c2be82fe85cf 0xcbe12e835311b2 0xbac16d82dd0435)) (q (w 0xccc2e9421b85de 0x201428087c485d7 0x11ac16d82dd050e 0xe0403986088687) (w 0x1ce1a983250536 0x113214dc3530759 0x130a013c37f004e 0x11ec022435d86ea)))))))) (q (q (q (q (q (q (q (w 0xdae15d838286cb 0x159c1438409113d 0xfd643988a28773 0xa1a220c4d70d81) (w 0x17bc1c244478f7a 0x128a271c33903aa 0xa4e19a837f0526 0x6ea280c1f109d9)) (q (w 0x5320ddc49703ee 0xddc136414d8802 0xf3606183cc86ef 0xafe15f835106fd) (w 0x4e224bc09109c5 0x77c2c140bb8176 0x77e41585d88273 0x19ca0f2c1e50b05))) (q (q (w 0x10c448144e3852a 0x83c22e88048a1f 0x146e163885688bb 0xbba0bac1750569) (w 0x1aec09a42b58fca 0x7e40968429018e 0x4d638f81348a4f 0xbc22a4c3210d21)) (q (w 0x81619084a1040a 0x18140cb812b05f5 0x1622178c16d0902 0x160a17dc5950c06) (w 0x1c442c141e983d2 0x228c08b81848a97 0xa4c0b1456b83b2 0x7740e480730cbe)))) (q (q (q (w 0x1ce19c848f0c12 0x11520b1c81d0ba9 0x45436a41c99046 0x115623287a88527) (w 0x3ca2bac363098d 0x21a208dc11b023e 0x1e5407b411f87f2 0x14dc02582048aef)) (q (w 0x602102c09f0dfa 0x15241ce445588aa 0x14de046881a873b 0x24a2a4c3f90ca5) (w 0xefa0ccc19904ae 0x29a12bc43304d2 0x4c27740a7824a 0x604448803d00be))) (q (q (w 0x195c0cb85f502fe 0x13fa01ec48d02da 0x5b40ca8193004a 0x6540ba819080bf) (w 0x65621c87dc82eb 0x9a60e7848711cd 0x15221dfc7010b05 0x10ce1fc849f105e)) (q (w 0x16f2134c1f304d1 0x1254307448d83aa 0x1b240df86da893f 0xf6412287b309e6) (w 0x1b1c43787b087b3 0x2540f044ff891e 0x15f611f88048af3 0x14ba2ccc1cf0add))))) (q (q (q (q (w 0x6dc252452f8a3e 0x1f40c041b783b2 0x7540b687af0c12 0x12960f6850080fb) (w 0x14061fc83ff0f01 0x13a431484050a8d 0x124402680530876 0x129c2b784ab08c6)) (q (w 0x14e0b681db056e 0x14c25382a10d31 0x160a21dc48103b6 0xe7c177459b8c3a) (w 0xa941aa837e8b3b 0xfd61fa88d48b3f 0x6da09dc3750275 0x1ce422645a388d6))) (q (q (w 0x45c37545a5884a 0x1ea408582348b4f 0x42e0e58873045e 0x8be27182c30505) (w 0x192412980470605 0x9dc13c84e9054e 0x169420188d107b6 0xfa42128739049a)) (q (w 0xd423d82b1091e 0xd0406b4235806e 0xac411a81830cbe 0x22241fc854481af) (w 0x14cc02381fb08da 0x148408084ef0eea 0xc0413b814d0a4a 0x1ffc3e0832b075a)))) (q (q (q (w 0xfa406b82df06ae 0xdc01a847b091e 0x35e23c8582808f 0x160a080c4770b05) (w 0x6ac2c1414d835e 0x2ce05985828307 0x6c205bc0b70b05 0x642c141ab82f2)) (q (w 0x40e0bc81028033 0x160a0d7c6bd0b05 0x231c2c141b1914e 0x5de0bb858283f7) (w 0x160a0bcc1790a05 0x1e142c142358ac6 0x78e0f1858284ef 0x160a16fc6cd0b05))) (q (q (w 0x554077430187b2 0xab430740ef87ca 0x123c25d85f70607 0x2e41e183a88657) (w 0x25c1fb844d0502 0x18ac16580ed047a 0x55401c86cb01de 0x25e06f83e3087e)) (q (w 0x2322077c0990309 0x112c46081b30e72 0xc6c31188a30242 0x486247847b11a2) (w 0xdfa029c33900a5 0xce402983510876 0x164c317879a80a7 0x116c46d43578b1e)))))) (q (q (q (q (q (w 0x1e742ac84ee875b 0x1b5419688368787 0x1822196c6090c46 0x75419683d98682) (w 0xa2428c82fe865b 0xbfe1a0865e8513 0x2bc005811b0031 0x9dc032806900f2)) (q (w 0x660698183046a 0x1960c984690e29 0x130a034c8050c45 0x444451407986e2) (w 0x2be04c81d901d2 0x161208dc4a90b29 0x16542c6823582ba 0xdc60fa81f90b0e))) (q (q (w 0xb740cb875309f5 0x122c032419788d6 0x153427b40658186 0x2522032c06503d6) (w 0x19ec30843db8132 0xa642044403848a 0x11de06186588877 0x17c32784a50c0d)) (q (w 0x804405447980b2 0x806198866f039e 0x120409781330cad 0x124c1fc830e825f) (w 0xc3e25382b70956 0xf940a2812f0899 0x230c04f843a8917 0x78a21dc0ff0296)))) (q (q (q (w 0xce434941e3812a 0x2dc1d444e383b6 0x1a9c17e40b78826 0xbf61a8841f04c6) (w 0x8aa039c35300e5 0x134c3ef435187ea 0x140e247819887eb 0x1e4a28cc12f0975)) (q (w 0x12441c284970546 0x112a24bc339094e 0x72c0a7817f022e 0xa601480ca829f) (w 0x11220bfc1eb0f9d 0xb7445a4533857a 0x169442e83ac8a9b 0x22ca2acc41d0906))) (q (q (w 0x158e3bf82cd055a 0x120c39c81250759 0x195c0128604824b 0x5b415b8478875b) (w 0x11e60e7866f0902 0x10241bf814711e1 0x13b428f85670576 0xf1405585090a26)) (q (w 0x80429a86850ff2 0x1a0c23184910926 0x19bc02c81cf072e 0x51c23282b6828f) (w 0x86a0a3c1cf0d06 0xe7c29a4201907a 0xcc40e787f91016 0x73c16d873a8813))))) (q (q (q (q (w 0x1cea2c1c63905da 0xb9616d82e50cfa 0xe6c23683150e75 0x5f40bd82e505d2) (w 0x1ed20bdc1170b06 0x18b2141c2830542 0xe3c34a42a18692 0x1622172c24502f2)) (q (w 0xb942c7431582f2 0x66c24c84dd08de 0xa32172c6370337 0x9142c743498d8a) (w 0x1b7224cc2ef071f 0x63e160818f05c2 0xb060fc84870a31 0x234445981f510bd))) (q (q (w 0x19ac20e87eb0dbe 0x1142c74487891e 0x1162cb847b0202 0xd040f7885f0a05) (w 0x75430488a30476 0x4042c789070756 0xd062c3847b091e 0x11ec1a081d50109)) (q (w 0x117a1a0c48f0b0e 0x4041a083c50032 0xa0407281588033 0x200c29486f10a5a) (w 0x44425883590ac6 0xd0612e83d308f6 0xf162a385291105 0xa9421383590555)))) (q (q (q (w 0x8a448388d48557 0xd440478341078a 0x208419c82ab0a86 0x75430488a3010a) (w 0xb8c1e9825d096e 0x1644247858708f6 0xf221a0c5950032 0xd042c480070202)) (q (w 0x165c2ca80450032 0x162200cc2f30ec6 0x100c2ad40458a36 0x82432685868683) (w 0x248c00c4351891e 0x23c041832d02b2 0x200c3bf837d0a5a 0x8ac45182290532))) (q (q (w 0x109c1a883131116 0x1b5431184290486 0x12bc104858703d6 0x1a942c34159891e) (w 0x56610481eb02b2 0x110c08084ff0b1d 0x188c156841d084a 0x161c0f581590daa)) (q (w 0x8742cb41598412 0xf2c370415982b2 0xd460f984428487 0xbaa0b3c1670b5d) (w 0x230c29242eb8672 0xf2e1f0839c8793 0x80a165c2cb123d 0x3ec2c0445f848a))))))) (q (q (q (q (q (q (w 0x1cdc43a852481f7 0x160226ec04f09de 0x167c1a140b38166 0xf9400344ff8902) (w 0x12ac15f88128a07 0x97435442bf8672 0xf3c0034519883a 0x146e0ed884c879f)) (q (w 0x1a6a053c0a70cad 0xdc41264529855a 0x7c06b85888a5b 0x2442c6806b0b16) (w 0x7ec01581a68b07 0x2341b7821d0b06 0x20a2015c0910b1a 0x26c11481c30d56))) (q (q (w 0xfe40ea81530a92 0x163c31785950b26 0x143c08084af0312 0x9dc2c088f306de) (w 0x1632015c02b043a 0xae01581a78122 0x165200cc0190b15 0x1b442c486370d3a)) (q (w 0x8840d385970032 0x136415040198056 0x17c1d6821a8057 0x9de242829a83f7) (w 0xbf214dc4810759 0x4a409242a18912 0x4a60e78454824b 0x21217ec45b0c85)))) (q (q (q (w 0xf741414085891e 0x98e13182aa8507 0x102155c3ff0889 0x120c293404187a6) (w 0x816102839c875b 0x16020b2c1650b01 0xfc42c0416b82d6 0xfbe1f7858087e3)) (q (w 0x16020d6c1ad0b01 0x60c2c0414d829a 0x34e06985808307 0x1602058c0b10b01) (w 0x3c42c040b5816a 0x346068858081e3 0x1602079c0f30b01 0x37c06c40f981f2))) (q (q (w 0x37e06f81aa81b3 0x24a0d5c483090d 0xf6c4514093890a 0xdd418543db83b2) (w 0x3e60b580f88617 0x3621e5c1db0795 0xd445840d9826e 0x9140ea880a826f)) (q (w 0xd061228340888b 0x8e222ac7f70751 0xd7a11cc16b035a 0xbfa22dc79f0cbe) (w 0x1e8400542ff880a 0x3e200dc01b01e2 0x4dc32e40f1835a 0x1fe207cc3e10d1e))))) (q (q (q (q (w 0x6b436b41378662 0xfc422c43e181a6 0x14ca202c16b09be 0x4c0554485883e) (w 0x71c0b7814b0302 0x8120c0c50b0a3a 0x1b40cf420587f2 0x72c465406d81a2)) (q (w 0xf7c0e7839c81a3 0x15bc0258432833f 0x121e2428546873b 0x42404c81490a45) (w 0x19a405383948913 0x239c14d82290bfa 0x29e23f81f102da 0x19721cac3e901d9))) (q (q (w 0x5430b450b87be 0x230c3964017802e 0x87a287c3f9108a 0x61c2514523838e) (w 0x62c0c7452787fe 0x34c1f683c08317 0xf063ba8572831f 0x7d60fa84290c3d)) (q (w 0x83418d88e51075 0x120c1c986b90976 0x2941d1420d891e 0x1c740b140a5880e) (w 0x3ac019815a82c7 0xb64026879d0cba 0x21ac05d81d7038a 0x5b4390870f013e)))) (q (q (q (w 0x27c23785dc85b3 0x11c42e680571242 0xc6e2f185bf0b42 0x11c42e6845f0bb9) (w 0x178c23785bf0bc6 0x27c02b884a8747 0x120e0c4875c8853 0x1b21aec43106b9)) (q (w 0xb6225dc20b035a 0x10a408742d987be 0x10a60618676821f 0x11621b3c3670715) (w 0x5961f8841302ca 0x2ce1f880b30751 0x6d61b481b50fe9 0xc3418384c90566))) (q (q (w 0x16c42c438b86d2 0x30c032819104aa 0xb3c146419186d2 0xfbc0b582e7053e) (w 0x1f6a299c43109a2 0xa3c1a4454986d2 0xc3404a81e183c2 0x78618681e0812b)) (q (w 0xa3e1ba821d0431 0xdd4184434980d6 0x10240a385d68ae7 0x16c22c0c0070662) (w 0x172a2c1c5af000e 0x1bcc14345818b02 0x60e0c18612850f 0x17a2cfc8bb0b89)))))) (q (q (q (q (q (w 0xcc423c45a583d6 0x69c45d44798812 0x7ac26345a98b26 0x161c2d485888b57) (w 0x10242da45a98b1a 0x51e0b385b9028e 0x2ce1fb823d0165 0x15ca0b3c8ed0c6d)) (q (w 0x11e42ca457380d6 0x16042ca4479800e 0xc4423c81470ae6 0x163a0a3c167000e) (w 0x22bc456889f0166 0xa8c3be800706be 0x2ce19883850702 0x2ca23cc0130f8d))) (q (q (w 0x51c2578595034e 0x162427a85a902ce 0x51e23087528167 0x2ce2c680b30b0d) (w 0x1f8c05988f50b09 0x128442341678c06 0x121623e87b7090a 0x165227ac1670b0d)) (q (w 0x13d449a45818ec6 0x8661b482188b53 0x1004099841f11bd 0x55c16587ef0452) (w 0x1c94080858e82af 0x16a427a85930b22 0x126c3e642cb8b12 0x55c06d87bd1092)))) (q (q (q (w 0x4c1878821030e 0x105c1a284ac82af 0xc7a187c4d306e6 0x10dc1468107037a) (w 0x20941b9802b061e 0x59c49a402b8ffa 0x59c0c18584820f 0x6f6269813a8307)) (q (w 0x250411e83f1016d 0x6f419f867d0cfe 0x128423c8498816f 0xe4c12184030f46) (w 0x163c1228457115e 0x164405b81d30202 0x12040b380b30596 0x4ea05bc1070306))) (q (q (w 0xb2c26980b70012 0x2cc00f858b0166 0x121a004c5870b12 0x15bc028883d0f76) (w 0x1a0a059c16d0f0e 0x2ce0b680b3028e 0x2de118813f004d 0x18ca083c71d0b29)) (q (w 0x4ee0048585035a 0x21c20a3c1070011 0x19e44238317090a 0x4bc42041678662) (w 0x17c17884fb0e5e 0x71c0b3805100b2 0x164c02286350166 0x12040b68331056e))))) (q (q (q (q (w 0x32426e40458b1a 0xd843d3812300aa 0x23405b81bf0272 0xb1c1088375070a) (w 0x1634198814d0b26 0xbcc11084af008a 0x20340a3813b0b22 0x135437140458012)) (q (w 0x1652022c009008a 0xb942ca4055846a 0x2440380448167 0x1160f3802a8013) (w 0x2de00b86250dfd 0x162a004c0090b11 0x262c4800900de 0x5c09887530c95))) (q (q (w 0xbbc23381d7038a 0xccc33186951086 0x5b42e185c500ae 0x12bc2f8848280df) (w 0x180c2ca40c9887e 0x4c647685d48247 0x4e62ca88f30b05 0x175209dc48d0351)) (q (w 0x178a0a3c5df079e 0x7c2c541678c06 0x6a619a82c48307 0x163a0dec46f0245) (w 0x161c0de81e788be 0x8c63f185b8837b 0x10fc25785f106b9 0xb162698548846b)))) (q (q (q (w 0x3362c980cd0b1d 0x180c2ca871d0379 0x6f408d858a837b 0xeec14641bd8c06) (w 0xb2e21884d500f2 0x682187c1bd1269 0xea18bc0d302b2 0xff444280a90632)) (q (w 0x1a0449f825b0552 0x91414182bd001e 0x6f408080cc8077 0x11142c740cd861e) (w 0x6c2141c9350202 0xa0c08085c10b36 0xa0e2c681bd126a 0x10c41f7829f0595))) (q (q (w 0x168214fc16b09aa 0x53408085dd0602 0xa0c14f80cd0bc2 0x223a066c009037a) (w 0x3340de81010c5e 0x165415c8726819b 0x6bc31b82e7011a 0x3340b583ef0b1a)) (q (w 0x6f40048283029a 0x4c2e480a8819b 0x1b242fd81d30076 0x91428283f909e6) (w 0x161c2c9862f0b1e 0xee0de830f0202 0x11441fb801f0275 0x5a414684d305a6)))))))))) (q (q (q (q (q (q (w 0xb1431b85950202 0xec21883ef09a2 0x2606681bd0012 0x33400488070305) (w 0xe4446740098b12 0x1b1c01e88c308c6 0xee0e783f9108a 0x134c218836f0985)) (q (w 0xc442b98584807b 0x33625481310153 0x16cc2f0875b028d 0x88406684e111da) (w 0x16ac43e40cd8fc6 0xa3c046859e8263 0x33438e88310b5a 0x51e38e85c28277))) (q (q (w 0x162c09d83e500dd 0x1c7400480cd0952 0x1712037c4a90b16 0x12a42c5806f0e3a) (w 0x210a037c123019a 0x58c2df413b80a2 0x1bc066816702c7 0x3361b482d480df)) (q (w 0x180c03785850b2a 0xc241c4821882d3 0x1c8c09881eb00b6 0x1bc1b4816910fa) (w 0x1ba0b4c00908fa 0x2341a440cd819a 0x3342f681cf0e12 0x3360b480090bd6)))) (q (q (q (w 0x1bc06686b10b85 0x201c2e140cd82d2 0x5a406685b70fc6 0x1be037818300de) (w 0xa02066c83d0ab9 0x5a615e803504b6 0x71c0d7c4930d05 0x74e3f180a8837b)) (q (w 0x16540e9871d0b0d 0x88427085aa83a7 0x5143f04219893a 0x209c10c872d025e) (w 0x154c09d879d06ea 0x12bc0e98331037a 0x24054894f02da 0x59c3f1816283a7))) (q (q (w 0x2a62c980a903a6 0x54c45f87b90895 0x1ac4172858482c7 0x106c0f581630b0e) (w 0x6e441287fd068a 0xf94054806f099e 0x164c30185950012 0x24281858b00df)) (q (w 0x2a427885da8153 0x1322037c00900de 0x47c2c740a98ebe 0x18dc2ca8101067e) (w 0x25c318406f80de 0x164a04bc1550c56 0x24f4474406f80de 0x1be0378588823f))))) (q (q (q (q (w 0x220aac1df0b29 0x224c1d1416387d2 0x59e49a81cd0442 0x46c2c580c90b59) (w 0x1d7438e82fa8193 0x59c2c585f1126a 0x1bc21f84af0236 0x1f0a0dcc60302cf)) (q (w 0x9e438941d3847a 0xa8c095835f01da 0x1f2c3be838103fe 0x1d3c2c28019070a) (w 0xbcc1988009095e 0x241f481670372 0x77e1f4888e8257 0x1de2095c0090256))) (q (q (w 0x6e409585b30032 0x1a2c0f4412b82ce 0x7a603784d50e8a 0x6e40ffc5850b0e) (w 0x16340b383310256 0xe0c15684f68257 0xbb4191827904ea 0x33416e813b044a)) (q (w 0x148415784b509f6 0x30c01080e90132 0x7b4240860d0e46 0x3360b6894f03e2) (w 0x8c20b3c76f0bd9 0x2406681671056 0x4ac0c481eb00de 0x6e60b1893505e6)))) (q (q (q (w 0x202c2a982970599 0x73c0b68409026e 0x8662528854826f 0xcc440587e50955) (w 0x8c60ea8892844b 0xf5406641b98372 0x14741b68218819b 0x224a0f8c1f103da)) (q (w 0x3c06681f10226 0xf5430680c301d2 0x10fc257811b02aa 0x4ac00481eb00de) (w 0x1c5a066c2310372 0x162c089c4af0be2 0x7ac037843f0236 0x8427d41b9819a))) (q (q (w 0x11cc1ca813b129e 0x6f409d85530f3a 0x86198894f02da 0x13b428982470175) (w 0x119424985610ace 0xcc425382250cfa 0xad433c41f18902 0x13c1e142198662)) (q (w 0x144428985670432 0x6cc14880e9015a 0x2ec39640ad83e2 0x12ac2328493073e) (w 0x120419884a71016 0xcc42ce86788177 0xd7c1cf87128367 0x1a1c1c282a308b6)))))) (q (q (w 0xa4407481b300f6 0x84056874d0176 0x139a010c331023e 0x3040fe8531009e) (w 0xd84255811701d2 0x3f407f8331023e 0xbcc1f4802103ba 0x24037843f095e)) (w 0x77c0dc80cd0256 0x10c58d0012 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,6980034645),(4,17114497064),(11,37936842579973),(12,100609676443681),(13,64986515060305552884154408),(15,15100207189),(16,9408848400462339629104),(17,98531291680774055686422596),(19,631406848181408223436445712432),(20,21460573363691889757585447),(21,9408979020803848462524),(22,15436669071),(24,1148550411634647175),(29,20771479598994819754068969863726350376),(30,140203907670241),(32,38388006958739093010702380),(33,727944410174865749708068012038),(34,9408979020803848462529),(35,38388006967737494226149385),(36,21103786592985056144139077716493352964),(41,4612122915423690072104),(42,123708011151414),(47,35666484901452295575085077),(48,243207025469734916),(50,633902377325937933076073472041),(52,314474552969038610054706028588),(54,7932955736791659372584),(55,17114726612),(57,69827377766487),(58,69827377356839),(60,1153061708313092311),(62,572025876515315765),(65,51131653275669),(66,4686036009551196028975),(67,68726725247027),(73,21104030004188359786749591658854465580),(74,9445818456958974992577),(75,68727060373521),(80,3837377684775725506565),(82,4612154448320548741165),(83,3210026235790281318447),(84,633902378433346121429419016316),(87,38388006927186405009727526),(88,125905692565544),(89,123708011151415),(90,125905155432488),(91,4169432588349610565637),(100,77077913195835441772232758),(101,17531416839961858464342022),(103,30829600855720029130375172),(104,508942496181952557),(105,127005875298344),(106,572025875844210733),(107,1744948),(108,860287595594170409),(109,31435871731116694447652880),(110,1139536064413335652),(111,105565531840553),(119,270245117720600596),(120,72846340790326953545629736),(121,8560118009300832780328),(122,53332018831392),(123,14905541230836763238432),(124,250083535120276579126809346052),(125,8560118009300698333224),(128,1876020),(129,138551150108725),(130,178676679950412),(131,140202162528380),(133,562985691106353184),(135,76776124165537134694277161),(137,9408807855973683036224),(138,2361467000100808409132),(141,8322211925),(142,9445800424966601416864),(143,3837337145229770563589),(144,4686036006805437251688),(145,16912130101),(146,572014334193311791),(148,563009331411722260),(150,531454995955310607),(151,61026586763311),(152,77380661294669604869021737),(154,38387453335714109019439118),(155,20771459304200979194578020210173132841),(156,77077322999152655997927478),(157,50583239565331),(158,131957436235919),(161,1783457341564592145),(163,9408979014755862495296),(165,68723436593188),(166,106115287646248),(167,34156213156219589218418733),(170,77077913294950920075657302),(171,424670587700176428471902776964332523169352095708419508384463728058374),(172,12819292285),(173,33852284393686771224117264),(174,139103321989303),(175,9335137974922451017888),(176,4612217497064990793783),(177,17114497129),(178,9445818459157528158248),(179,77077913367022262438297702),(180,508963937799446535),(181,132504104607784),(186,35665599322618872151064580),(187,106115287662644),(188,5704687637),(189,1315896431326467554383626808573303838030077989),(191,105007051874326),(192,118781573913544846685339688),(193,15101247573),(195,57180846399558),(197,255041944627725441412058374148),(198,1148550411030372406),(199,1040457421293019176),(200,5192928275964873094176271323553833),(202,9445881510652964102334),(203,19608222563471558847646971977061941252),(204,778601282009926598912266605336266435346238621100160696364),(205,1139534413735321653),(206,508962289404715020),(207,65289853135170858824146985),(209,101167351906367),(211,15032918049),(212,563012082338471968),(213,38388006967746843095261249),(214,106115288719400),(215,563003285440004155),(216,6788964824610383765556),(218,9408875429215721939150),(219,563017027187785773),(221,571990141984759834),(222,563003285439995957),(225,68726725025851),(228,633898146676459607517467230240),(233,70126146709422142042578964),(240,9445818456958974992544),(241,1085491218207932468),(242,139101174472756),(243,125350030352437),(244,77076843289215202644164660),(250,4686036009553746206767),(253,292181657738423710878695612469),(255,77076842856819608422629428),(256,14647129172425581174790),(257,46733808115765),(258,534854476883373740126638612521),(259,869295895434592406),(262,2576175536109455283082613892792364),(263,69825297276990),(265,29017724939481407440912404),(266,140200551833772),(267,17114325164),(269,414377900196921350),(271,32989308690452),(274,901258131664140883093967306796),(279,4612235519711314026504),(282,9408924972110090043456),(284,77380144655278989154451496),(285,38388006963242141405921340),(289,59380540940373),(294,4686022498755535159343),(297,2474746156326073295823278390738994),(299,8892375605649576943782),(303,37782363340203724858834988),(305,572025879065714767),(306,12953329760),(307,69825498677327),(308,4686035980413466746921),(309,1044962121572868231),(310,9408924972111030304974),(312,1015908),(313,69827377619015),(315,572025878663061551),(319,97926828761958441661038596),(323,34155475169369098644045873),(324,70126220505419381507285014),(325,8486515704233505497222),(329,314474552378625695109095997484),(333,34088551882759),(334,69827377242133),(336,4169432591650964299855),(338,69827377635407),(339,4353900032386247680047),(341,97927603583770077453402161),(343,224854020571180),(344,69826572378191),(347,563000534513369133),(351,4612194978517433679918),(352,572024226576769071),(354,1148550411634614487),(356,468427692124217361),(358,33853944789819433645621292),(360,123709689569425),(364,35667444204202822021324841),(367,828731057691598900),(370,139103321989175),(371,77077913376038258994585776),(373,138552692973661),(376,255033179546553311831286497284),(381,16913170485),(382,77077212210552893074104390),(383,69827377799245),(385,4095609582160590848076),(386,56631157776406),(387,1013431976379195590),(389,140202162569366),(394,14227513365),(395,1040432681274286120),(397,1008911877969543209),(398,50583642480708),(403,69825498669088),(405,314474553264213543429564104766),(406,38388006922706447634014270),(407,55617339782618253926080599),(411,6510190624),(416,37782769240634788462010404),(417,2576158199508074935634890112557100),(418,139103322218702),(419,123709890928846),(422,508960090381574231),(424,4686036000755102965813),(427,1080989263283650620),(431,4649007398023202455628),(434,69827377897573),(435,77380144799410672119767247),(437,53332622827552),(440,572025328839942191),(441,1148557009375387855),(443,9408924972111030304961),(451,1148548761964454078),(453,77380661330765482836009150),(454,1148541614803255489),(455,15301517381),(461,309520677154868823049275588645),(462,4381527874628597679117423983648821),(465,1008911877969543221),(466,468429893161099300),(470,4685941425712012869679),(471,88255274455431388676268036),(472,495453140528414807),(476,1010196855121254340687550840876),(478,1148550411634647206),(479,465521069196382937781298036788),(480,982960058673689645734166978564),(482,18611301559204627391916473960549105680),(483,4612194981816908029993),(484,14905532220887924064300),(485,7969952775289411379241),(486,463926290647719977),(487,62129319895125),(488,508963388580823108),(492,69827377602620),(493,38388006927186405009727496),(496,1148544911525994536),(502,128108608659496),(503,132506789404712),(504,132506789388328),(505,128108541542441),(506,1148550411231813822),(514,72846488526432222370603048),(517,1148557008100139191),(518,37480722248663321169739820),(519,69827176415294),(520,77380144857964065217847501),(524,5172638443557316751253578446143660),(532,35667370430758767011749929),(535,104465954168855),(537,534854477731978015660810477628),(541,110016861775403971802210345),(544,1148541614736023735),(545,4686036000755103023157),(546,563005485268770881),(547,123314270987379752888311884),(554,70126147029229946549542972),(555,68726255427661),(558,314470925601283958557255327788),(569,30240126844950),(571,4685936901221664596009),(578,309519165813135866826718683156),(580,455617248347758942659417579561),(581,4169324478868675223593),(587,563003284097826848),(591,38387933104204405648506956),(594,1751935993403334700),(600,314473646016437503046470606892),(601,1966185),(602,2089249138005804045390101610545156),(603,572025879132741702),(605,9408807857626910089256),(606,906210496653208166023113195598),(607,69826371108926),(608,1148550411030372524),(621,62128917299232),(625,68725986730004),(626,15301533781),(628,218254266122244),(629,414377898519330836),(630,213858904293420),(631,222652312633348),(636,3186967),(638,3252503),(639,21104029974474172029588672571012210732),(640,802222928558244485494326558790),(643,29140078370836),(645,454892702644117542),(646,3252517),(647,311998673001197845845612339246),(651,3252519),(652,3732416491514292797456696417771607),(653,68726725287989),(655,213861052039244),(656,217707194990636),(657,68723436593172),(658,222105241501740),(659,4612235519711314026566),(660,33854018585813373099032620),(661,119687788433222472697184272),(662,38387970114798789575049263),(663,30226466282644251840389124),(665,77380661380308377942892584),(666,563000534983155748),(667,88519075438672),(669,3252549),(670,3318085),(672,3318087),(673,222657145061452),(674,218259904036963),(675,217709342736460),(677,118210453495860),(678,4501537032622934777875),(679,20605305822063862181305002000046735396),(680,16617114660564635238629881849370001412),(681,562979093835259945),(682,3318111),(683,77380144857966263972503728),(684,4685981958661636489263),(685,3837377668281373466665),(687,35737685065760),(689,172883050780674343712721709216983989731372),(693,572025875709927444),(695,32989040254996),(696,1148519072331563158),(698,1153061707440677054),(699,314470925711986937148620578848),(700,9445746394417134674113),(702,314463973945725730219746582572),(704,1753212),(716,562985691240636436),(721,563017029201076269),(722,57730561705556239435866133),(723,4685981958108189401125),(756,17114603713),(760,1157494381789184064),(764,69827377872990),(766,47832917008403),(767,4685981958661636407358),(768,60480052568151),(769,8389304373),(772,69827377725500),(773,1015892),(775,3542202753600629358668),(776,468429892758446116),(778,101709120978984),(779,30240126828564),(780,104465954168871),(781,1148541612990840974),(784,463926292661051433),(785,69827377872958),(787,3320765255823988736044),(788,247606143699950350403966746630),(791,16107995241),(793,118210453504183),(795,2072628),(796,382843355748802580),(797,572019281996005438),(798,69827377766453),(799,571992890495352870),(800,414377898989232148),(802,33854018585810625662386222),(803,108308875313222),(807,32989040255012),(808,418870503500283925),(810,572010484829143110),(813,3984965149814021595204),(815,69827377856604),(816,572024229798355023),(817,53332018872373),(818,454889953395261476),(819,9445818464106941382829),(820,463906499438460975),(821,563017031214440493),(822,55531511914578),(824,563017031214735452),(826,508960088904769544),(835,53332622876704),(836,70126220757660545743331415),(838,140202632208495),(842,46733271162933),(843,563017031214342189),(848,140754602934465),(850,4686036006255144214590),(854,4169396558455429054545),(855,1153061707440644286),(857,572013781216305199),(858,4353900032388327940143),(859,468430991934283783),(860,38387490413869084560539692),(861,468430989786751023),(867,563017031214735420),(871,56631627538470),(872,123709488275639),(873,4169459613796068098093),(874,69827377741886),(876,1148541614467752086),(878,56630687973398),(879,572025879736934494),(882,56631157776466),(883,4353927054535982506022),(884,572022029969711126),(885,572019282331623472),(886,140202632265839),(887,69827377725505),(891,454896551270432809),(892,222105442885678),(893,4612194980714644938793),(897,1867881),(899,38387896309800398572085316),(901,53332018855968),(902,2072663),(903,454896551404675113),(908,106115690905654),(909,69825297080375),(911,69822679752751),(916,495453140528382039),(917,572025879736918076),(918,4648867771589467684908),(919,4648867771589669011500),(920,68727060832321),(921,1076482913468211287),(922,68725651243067),(923,8389361723),(924,572024230804594735),(926,1148557009375576286),(927,140754602934455),(928,1148557009375445182),(929,1153061707239137463),(930,1148550411030372535),(931,5192928265382676990855906528378902),(933,68725651152941),(935,68725651284027),(936,1004420927289540672),(938,9408974517205159870566),(940,4353900032388126990415),(946,468429892825489444),(947,118210252169382),(948,51130982113313),(949,9408924972110560370878),(950,56631627014151),(952,563007134804353069),(953,572025876515348512),(954,1787976884513071108),(955,77078319199900433626169534),(957,69826370822199),(958,563003285440143392),(959,33853944789827131569438764),(960,97926828761958442332684358),(961,9445818460806795624557),(963,68725584339004),(965,33249297426088228964261943),(966,2576143346645639595222488381243436),(967,1008928376751816854),(968,1153061707239055532),(970,1824027674583752780),(971,1783495277937418316),(972,572024230267854903),(974,17531453724441157293981700),(978,554003234286264407),(979,5172564151737207253092909745405990),(980,563017030878896181),(982,122602459422802),(984,572025879736918108),(988,1153060607592603709),(990,468430991934496847),(991,62128917299292),(994,84024698282161779601981458),(996,55531511914516),(998,37782363308677425270931460),(999,34088551882774),(1000,4612194980714980483113),(1003,35737685082132),(1004,35737819324436),(1005,1153061708514517214),(1011,1153061708313141438),(1013,572025879736934462),(1014,571992890495377456),(1016,4169459613797343305769),(1017,562985691240636452),(1021,140200014823574),(1022,1148557008301646014),(1024,562985691710398496),(1026,38386715538020300621275180),(1029,563003285440069692),(1031,572019281996030039),(1033,37783101318063511000547374),(1034,1153061708514517182),(1036,69825901322327),(1039,77077212224058194666520656),(1040,51133398310982),(1042,1148557009174143191),(1043,34088551882790),(1045,1148557009375518910),(1046,454893802491289620),(1049,463926291520200745),(1050,463926290647785513),(1052,1148557009174143198),(1054,1787975784867209222),(1055,531458295094239270),(1056,495453140528062471),(1063,563017029335531597),(1064,4612217502563153141830),(1065,1148550411634589889),(1069,67625804152854),(1070,508963937866604583),(1071,38386900045993434027507756),(1072,55530706485316),(1074,4685981958660025753641),(1083,29140346839060),(1084,1153061707440439407),(1085,68723168157716),(1086,463904850171043881),(1087,122060220711095),(1088,88517196349520),(1091,68723839320112),(1094,53330676531248),(1095,14362148949),(1099,10773132750418941878293),(1100,31131795439656287464644612),(1101,37782252628212986168188974),(1105,69827377856572),(1111,68726255476821),(1113,572022031244599355),(1116,3837206520499544596488),(1119,508942496182009897),(1121,68726724976693),(1126,508967238012370989),(1127,30829748429675369062522886),(1128,4612235519711716900941),(1130,1819524072808636460),(1139,35665710034617308832768041),(1142,53332018733109),(1144,508963938873499696),(1151,55531042127892),(1155,563017030409134125),(1172,454899300049461268),(1178,1015860),(1181,1876092),(1182,468400752277233669),(1190,2072676),(1191,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754684,get4 s2754684 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754684 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x13e0f587fd0b29 0x161a03dc4d30d5d 0x162c1b4806f031a 0x1ec03740ad803e) (w 0x7c357858a80f7 0x8405dc06f09a6 0xe8c00c402183d6 0x88444680198b66)) (q (w 0x8411481d5045a 0x1bc21f81128183 0x3a60608586819b 0xcc430181e90b09) (w 0x30406680e90b1a 0x18dc43e81668183 0x8403785951056 0x1bb421440e98012))) (q (q (w 0x8a40ea80e88227 0x1322074c0c10042 0xdd43a081130eaa 0x1bc21f84af0be2) (w 0x1e72095c4810012 0xcc441381bd0276 0x16443b587768277 0x1204004806f0226)) (q (w 0x304074812b093a 0x16d2060c3750042 0x8444640e98e7e 0x44c11080188227) (w 0x171a00cc021045a 0x1ba095c5b90416 0x32625787190192 0x16b200cc0c10032)))) (q (q (q (w 0x221c2578719043a 0x6606080210032 0xc61de803101b1 0x8a411081d50635) (w 0x36608980210012 0x2443e81470bd9 0x44e49a806f046a 0x1e3a0a3c2110b85)) (q (w 0x8443a8418d80b6 0xcc408f8175031a 0x30401084af0226 0x36400c84810012) (w 0x66003858b0b1a 0x6401081d10451 0x32606480cc8183 0x14d2066c0070b16))) (q (q (w 0x264066833103b2 0xcc40ff40d98012 0x163406680d9023f 0x162a06cc0190182) (w 0x154a089c0070226 0x464251417582da 0x1ddc2c84119894e 0xdd424e806f0982)) (q (w 0x64c06182170b16 0x44c198811908ca 0x30400c81090042 0x3642408009000e) (w 0xac2ca40198b1a 0x1bc0108229037e 0x8411481d50032 0x1142c34021911e))))) (q (q (q (q (w 0xac095807a8057 0x842c3402b80de 0x58c00c80bb0422 0x21c42782cc8033) (w 0xe1415d83b88043 0x158411282270efa 0xcc43a784ed055e 0x1ee0e38734808b)) (q (w 0x11a40b7824b0a9d 0x21e04f86f70ab6 0x30618d88ed1269 0x11206cc2210012) (w 0x1160a48141088a 0x10fc00480d90b1a 0x47a06cc01900de 0x364064858d0c06))) (q (q (w 0x241f480070b16 0x3661ba81308193 0x17940b385a51059 0x1c240806f01b2) (w 0x20d42f340d98012 0x1bc06c84cd0bda 0x24ec49a80d98012 0x1cb2095c0c9111e)) (q (w 0x6f409d8127026e 0x4de198874b129e 0x1bc21f80450031 0x5cc010413b8012) (w 0x6ba010c46508d6 0x840c9872d0e5e 0xcc43a580c30d76 0x65c33640218902)))) (q (q (q (w 0x30c01083930142 0x12bc198813b0b22 0x120400c806f087e 0x4ac2c680070012) (w 0x11bc2f640218192 0x860b180208143 0x2406682210181 0x105411381c88183)) (q (w 0x7ac1a5828d11ce 0x20ac31b873d00f2 0x10c409f84cd06e6 0x20b4111805e80f3) (w 0x165202fc4810e1e 0x8400c806f00f2 0x1e600480c10902 0xc406e805f0c6d))) (q (q (w 0x1bc03c81550b2a 0x1c01083ab0032 0x17e00480c10312 0x162c0f5882b0151) (w 0x12bc02f85f10226 0x1bc0108431087e 0x862c680c1000e 0x24022811f0c06)) (q (w 0x8400c806f087e 0x12bc09b810080bf 0x2400c802100be 0x56a03cc06f087e) (w 0x11ac41f8193024e 0x19b440582c901c2 0x163c19882450c22 0x12043a5804500f2)))))) (q (q (q (q (q (w 0x10fc004833100be 0x1634010801900de 0x3a2010c00907d2 0x841b484d31276) (w 0x8400f858b00de 0x10fc0e68086808b 0xfcc3c1405f8282 0x15fc16b83970486)) (q (w 0x4fc02f86370bda 0x240a8806f09a6 0x11601080450032 0x17e21888250b29) (w 0x4e40378021008a 0xac2c540458042 0x112015c021003e 0x18da015c02b02c6))) (q (q (w 0x1654015846f01b2 0xae037802100be 0xf7c16280a10bc9 0x84037802b07aa) (w 0x131a015c5810012 0xac2c2836902b2 0x116010806f09a6 0x88c12c825f0f4d)) (q (w 0x64403281eb03da 0x5240a085910186 0xac03784d306d2 0x8400c8009008a) (w 0xda403784d30fb6 0x60c00483e90042 0x8405680198042 0x6440f580ba8057)))) (q (q (q (w 0x7c037858b09a6 0x2ea022c0090042 0x8400c8045028e 0xb142c540198056) (w 0x86010801f00de 0x2401083e90031 0x8443f340098b12 0xc2402d817e8033)) (q (w 0x11c40044021898e 0xac39885948057 0x14f43c0402b8b26 0x161c015858c808b) (w 0x17e0ea84968057 0x69c00484710b2a 0x132a032c5870b1a 0x16c2c287cf03d6))) (q (q (w 0x2418382b30db2 0x16540ac84ca80f3 0xc1c159883900f2 0x2418681b50012) (w 0xae004802b01ae 0x22040454079820e 0xb4137802f0672 0x11d42c7402d858e)) (q (w 0x1f3c063850f005f 0x21e185805b08e6 0x16342c88211005a 0x2425785850b26) (w 0xb603c802b0442 0x844045c2b30995 0x16142c98591010e 0x242578079005a))))) (q (q (q (q (w 0x1612016c02b0442 0xb418684d70042 0x21fa010c02b0012 0x8401584bb04de) (w 0xb4045887e805b 0x86010802b0416 0x8601080d70011 0x161c015c09100bd)) (q (w 0x17e23a8008805b 0x207c03cc3f9005d 0x11c42ca8009058e 0x163403285930012) (w 0xe742c740878966 0x164c2c381cf00be 0x21c18684710b2a 0x131a02fc5850012))) (q (q (w 0x1f3c0f5805f09ae 0x21c36c805b0b0a 0x11d4317405f8012 0x1fea02fc00900be) (w 0x17c01080d300d6 0x1a82010c00901ae 0x17e032802109aa 0x24032c4710b29)) (q (w 0x230a045c02d010f 0xe2a050c0ff0efe 0x1b640f082c50112 0x24010805f09a6) (w 0x14940b484ee8043 0x146c39b8813009a 0x122c0ed833909c6 0xfa40ba80b7058e)))) (q (q (q (w 0x164c2c280870042 0x1a343f8404d8b1a 0x1340108587058e 0x165202fc02107d2) (w 0x164c026805f0816 0x23c41af405f8b1a 0xdfc1ff849101ce 0xce428d84a70a6a)) (q (w 0x21fc12a867503b6 0xfa417984af058e 0x164c026805f0042 0x14e413f404d8b1a) (w 0x4c4429859080bf 0x1614015858709aa 0x21e043804d0042 0x21c02687450115))) (q (q (w 0x13600480d70b1a 0x16c2c2804f0f9d 0x13e004804d0db2 0x129404e80e300bd) (w 0xfa4171819f0fe6 0xc1c12a830d0b0e 0x16143e7847302ea 0x2436c805b009e)) (q (w 0xa32010c021009a 0xe2c2ba81950af2 0x1f3c0f5802109ae 0x1b6402d830d0b0a) (w 0x2406b8009009a 0xdd402680090da2 0x1363ca84da8043 0x1902027c0210b2d))))))) (q (q (q (q (q (q (w 0x15c3e484eb075e 0x1c2c1bd82010002 0x3d42a187970a22 0x1a1c027834f06aa) (w 0x4bc25f405f8b12 0x1ac3c7408783f2 0x2262c2834b06f2 0x48c2c3815f0b25)) (q (w 0x1614199837f058e 0x17c04680910c2a 0x17c3b480898112 0xb6c0eb857c80bf) (w 0x198c34a81fb05de 0x22e240826700ae 0x22a046c23f0685 0x224179804f00be))) (q (q (w 0x314075404f8b12 0x1ce4076405f806a 0x180c08785f28113 0x189c05e80888117) (w 0x118c11f81c5006a 0x198c17786410436 0x2261a780570a0e 0x71425c81330229)) (q (w 0x198c3208463041e 0x99c04480570a0e 0x22c19988ed08f6 0xbba044c021009e) (w 0x15c2838663011a 0xccc04582670902 0x13c044802105e6 0x14f4128870680af)))) (q (q (q (w 0x1bdc2b2809d0efe 0x230c0e3843b0296 0xcd424780ff02de 0x7640774089864a) (w 0x23609e84c88117 0x1622054c25906b5 0x217409a40ad867e 0x148205bc1f9025a)) (q (w 0x3b205dc1c703b2 0x41205ec0bf024a 0x113c2268501083e 0x30612a818e817f) (w 0x186c1b782110119 0x1e2c3f5408d80b6 0x199c10a40c5883a 0xea2063c3f5086a))) (q (q (w 0x2c420982b90c8e 0x18e2058c25d02ca 0x192064c1cf03a6 0x164c2cb802f0e56) (w 0x13619b804c819b 0x1fc3df819d0f29 0x2da03fc04d0102 0x206240816d025e)) (q (w 0xbc040807f0df1 0x164c2c68597058e 0x162a03fc0cd0966 0x16342c4800700ae) (w 0x1b4a03fc07f0966 0xa5401140b7821a 0x8e2bb83550a82 0x161c066c2090341))))) (q (q (q (q (w 0x3662c280d30c2a 0xd4c01140dd80fe 0xb1c26d80f7070a 0x164c2c880dd0122) (w 0x8e2cb84b30b1a 0x161430a86330b0d 0x1494048804c81bb 0x162c46680dd1166)) (q (w 0x8c407841d0ab2 0x16342cb82c708f6 0x8e03f84b30b26 0x1360a288b90499) (w 0x11c402bc0570b11 0x162c06ec3e900ff 0x8c2c685950e1a 0x8e2c685970c7a))) (q (q (w 0x38612e87470609 0x163402983e10b09 0x162c03782e30c16 0x161c2c880230042) (w 0xb8c305858d0056 0x9a071c02300de 0x76c19c82bf028a 0x39e192834c804f)) (q (w 0x182c2c38211004d 0xb8c010858b058e 0x16342c980e30056 0x8c03782e30c16) (w 0x1dc41e440278966 0x14bc29d86b50556 0x442a38543017e 0x36c06540118502)))) (q (q (q (w 0xfc1db802501ca 0x118442d84210e96 0x149c03d8449089e 0x4419a83ff0352) (w 0xa8412e83d10502 0x11fc30580e7004e 0x164c2c6858b058e 0x1bc01082e30966)) (q (w 0x125435640118046 0x8e2968081010e 0xaf4161849f0c75 0xf8c2ac83710a5a) (w 0x169c0c2402588fa 0x1254054402790ee 0x10740f987990bfe 0xecc01483b4807f))) (q (q (w 0x107405b80268053 0x1be0d680cc804f 0x188a00cc4d70031 0x20608a86d50a52) (w 0x1ae431382a70c45 0x98c40c84b70ad6 0x148c12e847d07a6 0x1560598054810f)) (q (w 0xc00080630085 0x4443d80548007 0x161430a831680c7 0x164403180550442) (w 0x34c03740638022 0x11d418a406f8b0a 0x2ce031858f0153 0x162c010859706ca)))))) (q (q (q (q (q (w 0x2de2c9801100aa 0xf0205fc02f0b11 0xe9c3b2801710be 0x1ec40e3817d0176) (w 0xb04059872b07f2 0x123c34b847f00c6 0x12cc05b801100aa 0x18e2c8806f0b26)) (q (w 0x18c037c5e90b2d 0x11ec01140638022 0x15bc038822a8047 0x8c46781c10376) (w 0x18fc0f980d10536 0x24ec0f3402382da 0x18c2c386d10b12 0xde401185850022))) (q (q (w 0x18c2c384b30022 0x162c01085970b26 0x16240bc80c88047 0x16142c783ed0da2) (w 0x8c0e783510e56 0x442c580210b2e 0x164c03185870b22 0xffc06080928047)) (q (w 0x7bc33585850b1e 0xd4439588a3010a 0x16442598443091e 0x16540e7847f0b26) (w 0x18c2c380230e1a 0x29c01d802e80e3 0x1c342ca81cf0b26 0x1e603c81288077)))) (q (q (q (w 0x112422582bd050d 0x24c20d83868127 0x10cc12081c30922 0x163c1ab83f90d8e) (w 0x56403c804b08ea 0x1c42cb803b0b0a 0x7c2ca8589039e 0x18c2c380230e1a)) (q (w 0x8e2c984b30022 0x149431d8555007d 0x5b433481f3029e 0x1542c388b306f2) (w 0x107423e84b30022 0x164c2c580210b2e 0x14b4014403b8046 0x107423e846508d2))) (q (q (w 0x22cc1bc80270fae 0x11f425980550b0e 0x164c0108597083a 0xec238858902f2) (w 0x8c2c580110b2a 0x84c242856e804f 0x148423a8589107a 0x5b41d6877b1082)) (q (w 0x1b7c468801106f2 0xfe42c7848f0d2e 0x165c20e84b30242 0xa62c9858b0042) (w 0xa42c286d105f5 0x162c0088027093a 0x185428c40278046 0x11f406281ab0b0a))))) (q (q (q (q (w 0xf3c305825d0966 0xa601380230b26 0x135c108808d01c1 0xee25983ab0022) (w 0x166433481570fe5 0x1adc01d8587039e 0x12cc008837902da 0x164c1e7860b04ba)) (q (w 0xa42cb80270046 0xfe21780e08077 0x442c3861509ae 0xf3c30581590966) (w 0x161401380230b26 0xba025c0290b2e 0x73c1b782fd0d8e 0xec2c281590096))) (q (q (w 0x162412e84b30022 0x8c2c983cf0c16 0x8e0148597004e 0x54c01087ed0b2d) (w 0x8c00880550b0e 0x68c45f40278b26 0x1ac0118593039a 0x16142c3802301be)) (q (w 0x9e0088055004e 0x164c1868205005d 0x162c013849d05f6 0x9e01184b30022) (w 0xb8402e86e904a5 0x193c1ff809d0092 0x123c0b6847f1146 0x1bc15881db0df6)))) (q (q (q (w 0x4401185930b0a 0xa6013870d0b2a 0x8bc026885f0525 0x123c34b847f008e) (w 0x71c37d802e8077 0x8c2c984b30076 0x7c2c4870d0b2a 0xa40c48221004e)) (q (w 0xd1c1c6403b8022 0x64220843905a2 0x25c2bd803b0b2e 0x164401185930052) (w 0x7c2c4870d0b2a 0xba00cc011004e 0x164c00c85870fa2 0x162438685950046))) (q (q (w 0x660088027003e 0x12242c486210819 0xde4012806b0da2 0x16140a986eb01be) (w 0xb0c23e88b308ee 0x842cb841d0fe2 0x161c25980190b16 0x164c011801100aa)) (q (w 0x441e7860a8023 0x1622008c0190b26 0xf1c2c783cf08ea 0x8c00c8011004e) (w 0x9ac00d40118b26 0x5ac0d680f101e6 0x12f200cc0d307de 0x101c451401b854a)))))))) (q (q (q (q (q (q (q (w 0x52c040402383b2 0x9e26f8094804b 0x150a014c1c1043d 0xcdc193879506d6) (w 0x161443d80648077 0x16442c585870032 0x66c09140478022 0x11c2c4804f0b1a)) (q (w 0x162c2c380190b0a 0x2aa00cc0110b22 0x13f428685170006 0x165424782c10176) (w 0x11ec30b846f0ade 0x5b42c580210b2e 0x24401d40038b0a 0x119439c85248077))) (q (q (w 0x2443eb855f0076 0xee010859708f6 0x119c31c87b90741 0x11bc2c788ff048a) (w 0x13641a286d10b12 0x441f780d304ae 0x11c01d858c808f 0x5643b340298052)) (q (w 0xec01485948077 0x16443ec858501a6 0x34c01d893a8053 0xa438183dd0006) (w 0xe2c8858b0032 0xc494856b04e1 0x162c01085970032 0x15403f858c8007)))) (q (q (q (w 0x842cb863d0b2a 0x78200cc58b0b0e 0x642c684df04ca 0xc54008858b0b0e) (w 0x2a400140198006 0xc5200cc0190e06 0x1d9a001c00308e2 0xd440f5858501a6)) (q (w 0x164400185950886 0x642c580210b2e 0x17e417a827a8007 0x106c15c839b073e) (w 0x11d422984590b1e 0x182432788a307ee 0x11fc008859107de 0x1c2c4870d0b2a))) (q (q (w 0x137c0ed816d0006 0x1c342ca80530b1a 0x66001801102d6 0xbe417b801b04f9) (w 0x5c007846d0086 0x14842a885450002 0x5b423f86170a46 0x60428a80050ad2)) (q (w 0x9f2000c48f0582 0x9cc1528017001a 0xa2425e85210eea 0x123c160847f0e36) (w 0x8dc0df83d8800b 0x217c0f584df02d6 0x1634132877b0c46 0x141ac83530856))))) (q (q (q (q (w 0xb040c085690002 0x10fc247801907ba 0x161c386859507de 0xc008859101b2) (w 0x47429b858c8003 0x114c20c85330572 0xddc26a82e70422 0x1c342ca83ef0862)) (q (w 0x1644179858702d6 0x2002c0030022 0x364002859701aa 0xc38685950b22) (w 0x217c1ee81988003 0x16247847f059a 0x16240028023005d 0x34c344858d003e))) (q (q (w 0x2142c281ef0532 0xd4422186091146 0x442c883ef087e 0x43868595039e) (w 0x1632006c00308fe 0x1644008802d007a 0x4110870d0b2a 0x600685970006)) (q (w 0xf4c2c6806500ad 0x162c2c380550002 0x8431e85968007 0x42007c58b001b) (w 0x109c1dc4017804e 0x984420876d096e 0x14402c883d05e2 0x148415780170b12)))) (q (q (q (w 0x165c3598011087e 0x6ea00bc3d30042 0x5c03d81c700ee 0x165c007858d10f6) (w 0xc2c3858b0042 0x10f42ab400f8002 0xc841fb8367051a 0x1824451830d0516)) (q (w 0x8cc0ed85890206 0x342c684df0246 0x842cb80010756 0x1b424e801102d6) (w 0x161c2c282090c2a 0x362c58003001e 0x1624101846f071d 0x342ca8065001f))) (q (q (w 0x189c1be8772802f 0x123c33083250f1a 0x6e368858c8033 0x9141d2875902f5) (w 0x1e1c25885630726 0x161400c801b0b12 0x18243d4829900fa 0x5c0fa848f039e)) (q (w 0xf4c008843f001a 0x842cb800108fa 0x19c103400d8b16 0x661c980a4802f) (w 0x2d407d801d08a9 0x2c00c858f07e2 0x1854104806d002e 0xc0ec80d50b0a)))))) (q (q (q (q (q (w 0xf4c008858702d6 0x162c01085970002 0x3a001c00d0212 0x1942005c00308e2) (w 0x1824451856b0222 0xc0e5800b0b2a 0x162c0108597001a 0x98c02080688007)) (q (w 0xf4c40c825d096e 0x99426f82388017 0x1854104832f0b1a 0x182c008800b0b0a) (w 0x41e98003000e 0x21e4300400b8b0e 0x76c02986290b1a 0x1adc10880e100ba))) (q (q (w 0xc003860b02da 0x4426a800107a6 0x1854104803e801b 0x165c26a800d0b0a) (w 0xf4c00180110016 0x1012005c5870002 0xcbc3c0858d0572 0x18542c783f70a72)) (q (w 0x2064451851f0b0a 0x98c06a8023096e 0x7642c3825d0022 0xf4c003860b0016) (w 0x1b92006c0030002 0x118c3e683b1055a 0x6dc051818708c2 0x1adc327805d056e)))) (q (q (q (w 0x7641e9825d02da 0x161430a8570801f 0x844070805b001e 0x424006859709aa) (w 0x182c00885870016 0xc00083d3000e 0x13a4047852a8017 0x62c2fe88010452)) (q (w 0x16643f98013096a 0xf4c0b686b70cd2 0x2354041400d839e 0x206430480870a86) (w 0xf4c12e8263096e 0xac0054013839e 0xc1e980070c16 0x106c20840178002))) (q (q (w 0xd2c1b18729051a 0x134c1f880b10f22 0x180420d84c48037 0x134c1fa801b0b1e) (w 0x4c2cb80170b1a 0x10fc006858502b2 0xc003860b0022 0x36005800107a6)) (q (w 0x4e24785a30ca9 0x6da00ec29d010d 0x9740b6800f10b6 0x163c2318906801f) (w 0xfd41a5801b0dca 0x3c2c281590f22 0x163400e859709a6 0x34084810b002e))))) (q (q (q (q (w 0xc003860b0016 0x6008800107a6 0xe000870f1299 0x1542c680dd0001) (w 0x3e2005c5950b0e 0x5c400a81a50172 0x1bdc2ad818502de 0x1ac237858f013e)) (q (w 0x88406f80030b0a 0x2c0e6800107d2 0x1d428540038b2a 0x2e247847b0e72) (w 0x842cb863d0005 0x163c23a82fa801b 0xf2a007c003093a 0x162200ac001061a))) (q (q (w 0x3c04f80150682 0x1634001800107d2 0x1ea001c58b001a 0x361f4847b0112) (w 0x4421f82d9005d 0xc003858908fe 0x2fa007c00107d2 0x41f48003000e)) (q (w 0x27c0058024802b 0x1c305800f002a 0x10fc000800307d2 0x844262400b8022) (w 0x3e008843109aa 0x5c401a8037019d 0x3f41ed8175015e 0x165c247800b036e)))) (q (q (q (w 0x1c3058587001e 0x164400083e90006 0x7bc14c80048017 0x8ec4518609010a) (w 0xac005400588fe 0x41f480070c16 0x31c018400f8006 0x9b41f582cf032a)) (q (w 0x56440a401589a6 0x542c7870f0b0a 0x44007858d09a6 0x2c0e7859105e6) (w 0x41f480070c16 0x1864057400f8006 0x9a400281eb0b0a 0x37c00785970476))) (q (q (w 0x10fc0058221039e 0xc003860b0022 0x1492002c00107d2 0xfa40038277001a) (w 0xe405e86268017 0xfa425b83c50142 0x27c0a5820c801b 0x12dc2a1800b001a)) (q (w 0xfa4003881904c6 0x2144223400b84ba 0x1c23f82cd0f02 0x36157853f04ba) (w 0x1dfc2b287bd0089 0x230c0c388210876 0x9741f4800700f6 0x119c3d684c8801f))))))) (q (q (q (q (q (w 0x97437383b70836 0x1d0c39984c4802b 0x84400a80c30b0a 0xc23f801109aa) (w 0x56002800107d2 0xf6c00980390789 0x98c25b800b0032 0x9741f480071032)) (q (w 0x50415382288017 0x129c21687a48027 0xabc14281870ada 0x9741f4800f001a) (w 0x92444c400d8016 0x3441986cf0dee 0x24f403086dc801b 0x52402f846b02e2))) (q (q (w 0x26404581750aa6 0x161c0e78013001a 0x9740058597002a 0x11fc003860b000a) (w 0x10fc00083e90006 0x46c30540018022 0x9cc15288608007 0x1e0008100800b)) (q (w 0x18da005c00103c5 0x406b400d8002 0x4600081e4801f 0x6c2009c001077d) (w 0x40bb40158002 0x6600082de802f 0x53200dc0010a95 0x444b401d8002)))) (q (q (q (w 0x1254189840e8003 0x2e00e800a8043 0xca430786450bf1 0xf9c43240238676) (w 0x9e1728586804b 0x1622004c0090b2d 0xc0c3cc4029801e 0x20c47f8463041e)) (q (w 0x860f9833d0042 0x43e284f90a11 0x184423582dd022e 0x91417482ef0cb6) (w 0x22bc22b832a8003 0xbe0068594805b 0xae2c3858d0056 0x4a00dc01b0b09))) (q (q (w 0x542ca80110666 0xa42c78703048a 0x1634003802b003a 0x50c01984e88023) (w 0x1994075871f02b6 0xe642a681610f3a 0x13fc174824f073e 0x115c32f86710232)) (q (w 0xb8c2ca82eb091e 0x11ec110858f07be 0x196a009c00d000e 0x6a00ac24b07f6) (w 0xf3401140138026 0x4c2c6401b84be 0x162c01480110056 0x4403980648023))))) (q (q (q (q (w 0x1c27285888027 0x462c680110026 0x42009c0070b1d 0xde4196401d8da2) (w 0x165435281f30022 0x162a011c1f308e2 0x8e0118585003a 0xbc01180ad0ddd)) (q (w 0x2e00580108047 0x7dc402801b0231 0xb4457800503f2 0x9940f08589048a) (w 0x162c1bc800b05fe 0x164c26f801308f6 0x8c2c38055091e 0x6401440058022))) (q (q (w 0x161c02a8005002e 0x1601180130022 0x14008801f0051 0x26c1fe83a6800b) (w 0x1174012860e8017 0xba4000831d0016 0x16241228021002a 0x7cc2c783d7001e)) (q (w 0x11ec002801106f2 0x226a000c585000e 0x162419484250846 0x7432f81211146) (w 0x163c1fc83d705fe 0x400685950b16 0x42000c007000a 0x161a003c595004e)))) (q (w 0x1654003858502ba 0x12000c0010022 0xc000801306ca 0x6009800506ca) (w 0x800f0011 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h36 h44 h60 h64 h76 h79 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2754684 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1580,Z2768,(R u1 Z3 1)⟩,⟨(R u14 Z687 14),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u60 (R u57 Z3003 57) 60),(R u14 Z687 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2193 u44 44) u171 171),Z3430,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3922 u12 12) u76 76),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z90 1),Z1606,Z2813,(R u1 Z90 1)⟩,⟨Z899,(R u37 Z1959 37),Z3178,Z899⟩,⟨(R u85 Z1111 85),Z2329,Z3521,(R u85 Z1111 85)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z2562 u58 58) u178 178),Z4041,(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨(R Z376 u136 136),(R u36 Z1724 36),Z2862,(R Z376 u136 136)⟩,⟨Z944,(R u36 Z2022 36),(R (R Z3236 u64 64) u191 191),Z944⟩,⟨Z1187,(R u14 Z2349 14),Z3649,Z1187⟩,⟨Z1501,(R (R Z2644 u113 113) u123 123),Z4071,Z1501⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u36 Z1775 36),(R u57 Z2923 57),(R (R Z533 u12 12) u15 15)⟩,⟨Z990,(R u57 Z2080 57),(R Z3316 u124 124),Z990⟩,⟨Z1218,Z2409,Z3810,Z1218⟩,⟨Z1530,(R u36 Z2663 36),Z4137,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u79 Z1585 79),(R Z2776 u53 53),(R u65 Z19 65)⟩,⟨(R u79 Z756 79),(R u101 Z1889 101),(R u57 Z3013 57),(R u79 Z756 79)⟩,⟨Z1076,(R (R Z2219 u105 105) u123 123),Z3488,Z1076⟩,⟨Z1341,Z2480,(R (R Z3929 u12 12) u76 76),Z1341⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2824,(R u1 Z104 1)⟩,⟨(R Z904 u17 17),(R u37 Z1970 37),(R (R Z3183 u58 58) u190 190),(R Z904 u17 17)⟩,⟨(R u21 Z1133 21),Z2335,Z3545,(R u21 Z1133 21)⟩,⟨Z1421,(R Z2590 u113 113),Z4048,Z1421⟩⟩,⟨⟨(R Z429 u137 137),(R u36 Z1728 36),(R (R Z2880 u64 64) u184 184),(R Z429 u137 137)⟩,⟨Z956,(R u36 Z2029 36),(R Z3261 u125 125),Z956⟩,⟨Z1193,Z2369,Z3666,Z1193⟩,⟨(R u14 Z1510 14),(R u60 Z2649 60),Z4078,(R u14 Z1510 14)⟩⟩,⟨⟨(R u79 Z555 79),Z1808,(R u57 Z2927 57),(R u79 Z555 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1224,Z2414,Z3820,Z1224⟩,⟨(R Z1551 u78 78),(R u60 (R u36 Z2667 36) 60),Z4147,(R Z1551 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u79 Z1589 79),Z2791,(R u1 Z39 1)⟩,⟨(R u14 Z793 14),(R u37 Z1907 37),(R u57 Z3111 57),(R u14 Z793 14)⟩,⟨(R u21 Z1080 21),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3495,(R u21 Z1080 21)⟩,⟨(R (R Z1362 u28 28) u155 155),Z2486,(R (R Z3933 u12 12) u76 76),(R (R Z1362 u28 28) u155 155)⟩⟩,⟨⟨(R u65 Z130 65),Z1653,Z2837,(R u65 Z130 65)⟩,⟨Z922,(R Z1983 u167 167),Z3225,Z922⟩,⟨(R u21 Z1143 21),Z2341,Z3608,(R u21 Z1143 21)⟩,⟨(R (R Z1446 u76 76) u124 124),Z2613,Z4055,(R (R Z1446 u76 76) u124 124)⟩⟩,⟨⟨Z469,(R Z1737 u33 33),Z2906,Z469⟩,⟨Z970,Z2046,Z3294,Z970⟩,⟨Z1199,Z2387,Z3690,Z1199⟩,⟨(R u14 Z1514 14),(R u36 Z2653 36),Z4120,(R u14 Z1514 14)⟩⟩,⟨⟨(R u14 Z672 14),(R u36 Z1819 36),(R u122 (R u121 Z2978 121) 122),(R u14 Z672 14)⟩,⟨Z1029,(R Z2165 u105 105),Z3327,Z1029⟩,⟨(R u57 Z1245 57),Z2420,Z3866,(R u57 Z1245 57)⟩,⟨Z1558,Z2686,Z4164,Z1558⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u79 Z1596 79),(R Z2804 u117 117),(R u65 Z63 65)⟩,⟨Z894,(R u37 Z1913 37),(R u57 Z3124 57),Z894⟩,⟨(R u21 Z1085 21),(R u37 Z2290 37),Z3505,(R u21 Z1085 21)⟩,⟨(R (R Z1366 u28 28) u155 155),Z2547,Z4017,(R (R Z1366 u28 28) u155 155)⟩⟩,⟨⟨(R u36 Z160 36),Z1657,Z2849,(R u36 Z160 36)⟩,⟨Z936,Z2011,(R (R Z3232 u64 64) u191 191),Z936⟩,⟨(R u85 Z1167 85),(R u14 Z2345 14),Z3632,(R u85 Z1167 85)⟩,⟨(R u21 Z1467 21),(R Z2619 u179 179),Z4063,(R u21 Z1467 21)⟩⟩,⟨⟨Z479,(R u36 Z1771 36),Z2911,Z479⟩,⟨(R Z983 u81 81),(R u57 Z2067 57),Z3304,(R Z983 u81 81)⟩,⟨Z1205,Z2399,Z3765,Z1205⟩,⟨Z1518,(R u36 Z2659 36),Z4126,Z1518⟩⟩,⟨⟨(R u14 Z681 14),(R u36 Z1831 36),(R u122 (R u121 Z2982 121) 122),(R u14 Z681 14)⟩,⟨Z1040,Z2185,Z3422,Z1040⟩,⟨Z1288,Z2435,Z3872,Z1288⟩,⟨Z1571,Z2764,Z1571,Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u79 Z1582 79),Z2769,(R u1 Z5 1)⟩,⟨(R u14 Z690 14),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z3010 57),(R u14 Z690 14)⟩,⟨(R u85 Z1060 85),(R (R Z2194 u44 44) u171 171),Z3445,(R u85 Z1060 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3923 u12 12) u76 76),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z92 1),Z1608,Z2814,(R u1 Z92 1)⟩,⟨Z900,(R u37 Z1960 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z900⟩,⟨Z1129,Z2330,Z3522,Z1129⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R Z2563 u58 58) u178 178),Z4042,(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z408 1),(R u36 Z1725 36),Z2863,(R u1 Z408 1)⟩,⟨Z945,(R u36 Z2023 36),(R (R Z3258 u123 123) u125 125),Z945⟩,⟨Z1188,Z2356,Z3661,Z1188⟩,⟨Z1504,(R (R Z2646 u113 113) u123 123),Z4072,Z1504⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z1782,(R u57 Z2924 57),(R (R Z534 u12 12) u15 15)⟩,⟨Z992,Z2117,Z3317,Z992⟩,⟨Z1219,Z2411,Z3813,Z1219⟩,⟨Z1537,(R u60 (R u36 Z2664 36) 60),Z4139,Z1537⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1586,(R Z2777 u53 53),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z775 79),(R u101 Z1895 101),(R u57 Z3014 57),(R u79 Z775 79)⟩,⟨(R u21 Z1077 21),(R (R Z2222 u105 105) u123 123),Z3489,(R u21 Z1077 21)⟩,⟨Z1352,Z2482,(R (R Z3930 u12 12) u76 76),Z1352⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2829 u53 53),(R u65 Z126 65)⟩,⟨(R Z906 u17 17),(R u37 Z1971 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z906 u17 17)⟩,⟨(R u21 Z1140 21),(R u14 Z2336 14),Z3547,(R u21 Z1140 21)⟩,⟨Z1422,Z2594,Z4049,Z1422⟩⟩,⟨⟨Z459,Z1729,(R (R Z2881 u64 64) u184 184),Z459⟩,⟨(R Z957 u17 17),(R u36 Z2030 36),(R (R Z3263 u123 123) u125 125),(R Z957 u17 17)⟩,⟨Z1194,Z2382,Z3668,Z1194⟩,⟨Z1511,(R u36 Z2650 36),Z4114,Z1511⟩⟩,⟨⟨(R u79 Z557 79),Z1811,(R u57 Z2928 57),(R u79 Z557 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3322,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1226,(R u79 Z2415 79),Z3823,Z1226⟩,⟨Z1553,Z2674,Z4150,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u79 Z1591 79),Z2792,(R u1 Z43 1)⟩,⟨(R (R Z802 u12 12) u15 15),(R u37 Z1908 37),(R u57 Z3112 57),(R (R Z802 u12 12) u15 15)⟩,⟨(R u21 Z1081 21),(R u37 Z2278 37),Z3496,(R u21 Z1081 21)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u57 Z2490 57),(R (R Z3936 u12 12) u76 76),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨Z147,Z1654,Z2838,Z147⟩,⟨Z924,(R u101 Z1996 101),Z3227,Z924⟩,⟨(R u21 Z1144 21),(R u14 Z2342 14),Z3610,(R u21 Z1144 21)⟩,⟨(R u21 Z1449 21),(R Z2615 u179 179),Z4056,(R u21 Z1449 21)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z1760 u97 97) u100 100),Z2907,(R u14 Z476 14)⟩,⟨Z971,Z2051,Z3298,Z971⟩,⟨Z1200,Z2388,Z3752,Z1200⟩,⟨Z1515,(R u60 (R u36 Z2655 36) 60),Z4122,Z1515⟩⟩,⟨⟨(R u14 Z674 14),(R u36 Z1821 36),(R u122 (R u121 Z2979 121) 122),(R u14 Z674 14)⟩,⟨Z1037,Z2170,Z3328,Z1037⟩,⟨(R u57 Z1248 57),Z2425,Z3868,(R u57 Z1248 57)⟩,⟨Z1560,(R (R Z2697 u100 100) u124 124),Z4167,Z1560⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1597,Z2806,(R u65 Z64 65)⟩,⟨Z896,(R Z1931 u166 166),(R Z3129 u53 53),Z896⟩,⟨(R u85 Z1104 85),(R u37 Z2296 37),Z3506,(R u85 Z1104 85)⟩,⟨Z1372,Z2548,Z4027,Z1372⟩⟩,⟨⟨(R Z162 u12 12),Z1658,(R Z2855 u117 117),(R Z162 u12 12)⟩,⟨Z941,(R u36 Z2016 36),(R (R Z3233 u64 64) u191 191),Z941⟩,⟨(R u85 Z1170 85),Z2346,Z3635,(R u85 Z1170 85)⟩,⟨(R Z1470 u157 157),(R (R Z2641 u113 113) u123 123),Z4064,(R Z1470 u157 157)⟩⟩,⟨⟨Z512,(R u36 Z1772 36),(R u57 Z2919 57),Z512⟩,⟨(R Z985 u81 81),(R u57 Z2070 57),Z3305,(R Z985 u81 81)⟩,⟨Z1206,(R Z2404 u15 15),Z3769,Z1206⟩,⟨(R u14 Z1519 14),Z2660,Z4129,(R u14 Z1519 14)⟩⟩,⟨⟨(R u14 Z683 14),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u60 (R u57 Z3000 57) 60),(R u14 Z683 14)⟩,⟨Z1041,Z2188,Z3424,Z1041⟩,⟨Z1296,Z2437,(R (R Z3895 u12 12) u76 76),Z1296⟩,⟨(R Z1574 u15 15),Z2765,(R Z1574 u15 15),(R Z1574 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1583,Z2770,(R u1 Z9 1)⟩,⟨(R (R u14 Z692 14) u142 142),(R u37 Z1873 37),(R u57 Z3011 57),(R (R u14 Z692 14) u142 142)⟩,⟨(R u85 Z1066 85),(R (R Z2195 u44 44) u171 171),Z3446,(R u85 Z1066 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3924 u12 12) u76 76),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z102 1),Z1609,Z2815,(R u1 Z102 1)⟩,⟨Z901,(R u37 Z1961 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z901⟩,⟨(R u21 Z1130 21),Z2332,Z3524,(R u21 Z1130 21)⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z2565 u58 58) u178 178),Z4043,(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z414 1),(R u36 Z1726 36),Z2872,(R u1 Z414 1)⟩,⟨Z946,Z2025,(R (R Z3259 u123 123) u125 125),Z946⟩,⟨Z1189,Z2358,Z3663,Z1189⟩,⟨(R u14 Z1506 14),Z2647,Z4075,(R u14 Z1506 14)⟩⟩,⟨⟨(R u79 Z550 79),Z1785,(R u57 Z2925 57),(R u79 Z550 79)⟩,⟨Z995,Z2124,Z3318,Z995⟩,⟨Z1221,(R u79 Z2412 79),Z3816,Z1221⟩,⟨Z1539,(R u60 Z2665 60),Z4141,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u79 Z1587 79),(R Z2778 u53 53),(R u1 Z37 1)⟩,⟨Z777,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3015 57),Z777⟩,⟨(R u21 Z1078 21),Z2250,Z3491,(R u21 Z1078 21)⟩,⟨Z1355,Z2484,(R (R Z3931 u12 12) u76 76),Z1355⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2830 u53 53),(R u65 Z127 65)⟩,⟨(R Z908 u17 17),(R u37 Z1972 37),(R Z3208 u125 125),(R Z908 u17 17)⟩,⟨(R u21 Z1141 21),(R u14 Z2339 14),Z3551,(R u21 Z1141 21)⟩,⟨Z1425,Z2607,Z4050,Z1425⟩⟩,⟨⟨(R u14 Z465 14),Z1730,(R (R Z2884 u64 64) u184 184),(R u14 Z465 14)⟩,⟨(R Z959 u17 17),Z2035,Z3292,(R Z959 u17 17)⟩,⟨Z1195,Z2383,Z3670,Z1195⟩,⟨(R u14 Z1512 14),Z2651,Z4115,(R u14 Z1512 14)⟩⟩,⟨⟨Z558,(R (R Z1813 u97 97) u100 100),(R (R (R u57 Z2929 57) u58 58) u185 185),Z558⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 Z1239 57),Z2416,Z3825,(R u57 Z1239 57)⟩,⟨Z1554,Z2677,Z4152,Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1592,Z2793,(R u1 Z44 1)⟩,⟨(R u79 Z813 79),(R u37 Z1910 37),(R u57 Z3117 57),(R u79 Z813 79)⟩,⟨(R u21 Z1082 21),(R u37 Z2284 37),Z3500,(R u21 Z1082 21)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3938 u12 12) u76 76),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u36 Z151 36),Z1655,Z2840,(R u36 Z151 36)⟩,⟨Z925,(R u101 Z1997 101),Z3228,Z925⟩,⟨(R Z1154 u151 151),Z2343,Z3612,(R Z1154 u151 151)⟩,⟨(R u21 Z1452 21),(R Z2616 u179 179),Z4057,(R u21 Z1452 21)⟩⟩,⟨⟨(R u14 Z477 14),Z1765,Z2909,(R u14 Z477 14)⟩,⟨Z972,Z2052,Z3299,Z972⟩,⟨Z1201,Z2390,Z3755,Z1201⟩,⟨(R u14 Z1516 14),(R u60 Z2656 60),Z4124,(R u14 Z1516 14)⟩⟩,⟨⟨(R u14 Z677 14),(R u36 Z1822 36),(R u122 (R u121 Z2980 121) 122),(R u14 Z677 14)⟩,⟨Z1038,Z2181,Z3352,Z1038⟩,⟨(R u57 Z1251 57),(R u79 Z2427 79),Z3870,(R u57 Z1251 57)⟩,⟨Z1562,(R (R Z2698 u100 100) u124 124),Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u79 Z1598 79),Z2811,(R u65 Z65 65)⟩,⟨Z897,(R u101 Z1933 101),Z3158,Z897⟩,⟨(R u85 Z1106 85),(R Z2299 u173 173),Z3517,(R u85 Z1106 85)⟩,⟨Z1373,Z2551,Z4033,Z1373⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1712,(R Z2858 u117 117),(R (R Z326 u5 5) u15 15)⟩,⟨Z942,(R u36 Z2017 36),(R (R Z3234 u64 64) u191 191),Z942⟩,⟨(R u85 Z1171 85),(R u14 Z2347 14),Z3639,(R u85 Z1171 85)⟩,⟨(R u85 Z1487 85),(R (R Z2642 u113 113) u123 123),Z4069,(R u85 Z1487 85)⟩⟩,⟨⟨Z528,(R u36 Z1773 36),(R u57 Z2921 57),Z528⟩,⟨(R Z988 u81 81),(R u57 Z2074 57),Z3306,(R Z988 u81 81)⟩,⟨Z1213,(R Z2406 u15 15),Z3773,Z1213⟩,⟨(R u14 Z1520 14),(R u60 (R u36 Z2661 36) 60),Z4133,(R u14 Z1520 14)⟩⟩,⟨⟨(R u14 Z684 14),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u60 (R u57 Z3001 57) 60),(R u14 Z684 14)⟩,⟨(R u21 Z1044 21),(R (R Z2191 u44 44) u171 171),Z3425,(R u21 Z1044 21)⟩,⟨Z1305,Z2439,Z3903,Z1305⟩,⟨(R Z1577 u15 15),Z2766,(R Z1577 u15 15),(R Z1577 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1584,Z2771,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R u14 Z695 14) u142 142),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3012 57),(R (R u14 Z695 14) u142 142)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2217 u105 105) u123 123),Z3471,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1335 u89 89),Z2467,(R (R Z3925 u12 12) u76 76),(R Z1335 u89 89)⟩⟩,⟨⟨(R u1 Z103 1),Z1620,Z2823,(R u1 Z103 1)⟩,⟨Z903,(R u37 Z1969 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z903⟩,⟨(R u21 Z1131 21),(R u14 Z2333 14),Z3525,(R u21 Z1131 21)⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z2567 u58 58) u178 178),Z4046,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),(R u36 Z1727 36),Z2875,(R u1 Z420 1)⟩,⟨Z954,(R u36 Z2028 36),(R (R Z3260 u123 123) u125 125),Z954⟩,⟨Z1191,Z2366,Z3665,Z1191⟩,⟨Z1507,Z2648,Z4077,Z1507⟩⟩,⟨⟨Z554,(R Z1791 u33 33),(R u57 Z2926 57),Z554⟩,⟨Z1001,Z2135,Z3319,Z1001⟩,⟨Z1223,Z2413,Z3817,Z1223⟩,⟨Z1541,(R u36 Z2666 36),Z4146,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1588,Z2790,(R u1 Z38 1)⟩,⟨(R u14 Z791 14),(R u37 Z1906 37),(R u57 Z3106 57),(R u14 Z791 14)⟩,⟨(R u21 Z1079 21),(R (R (R Z2273 u76 76) u100 100) u124 124),Z3493,(R u21 Z1079 21)⟩,⟨Z1358,Z2485,(R (R Z3932 u12 12) u76 76),Z1358⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2832 u53 53),(R u65 Z129 65)⟩,⟨Z921,(R u37 Z1974 37),Z3211,Z921⟩,⟨(R u21 Z1142 21),Z2340,Z3559,(R u21 Z1142 21)⟩,⟨Z1431,Z2610,Z4054,Z1431⟩⟩,⟨⟨(R u14 Z466 14),Z1732,(R (R Z2885 u64 64) u184 184),(R u14 Z466 14)⟩,⟨(R Z962 u17 17),Z2045,Z3293,(R Z962 u17 17)⟩,⟨Z1197,Z2385,Z3689,Z1197⟩,⟨Z1513,(R u60 Z2652 60),Z4116,Z1513⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R (R Z1814 u97 97) u100 100),(R u122 (R u121 Z2977 121) 122),(R (R Z644 u5 5) u15 15)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3325,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),(R u79 Z2418 79),Z3854,(R u57 Z1242 57)⟩,⟨Z1557,Z2680,Z4163,Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u79 Z1595 79),Z2794,(R u1 Z45 1)⟩,⟨Z883,(R u37 Z1911 37),(R u57 Z3118 57),Z883⟩,⟨(R u21 Z1083 21),(R u37 Z2287 37),Z3501,(R u21 Z1083 21)⟩,⟨(R (R Z1365 u28 28) u155 155),Z2541,(R (R Z3939 u12 12) u76 76),(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨(R u36 Z157 36),Z1656,Z2841,(R u36 Z157 36)⟩,⟨Z927,(R u101 Z2000 101),Z3231,Z927⟩,⟨(R u85 Z1166 85),(R u14 Z2344 14),Z3613,(R u85 Z1166 85)⟩,⟨(R u21 Z1462 21),(R Z2618 u179 179),Z4058,(R u21 Z1462 21)⟩⟩,⟨⟨(R u14 Z478 14),(R u36 Z1770 36),Z2910,(R u14 Z478 14)⟩,⟨Z982,Z2057,Z3300,Z982⟩,⟨Z1202,Z2394,Z3756,Z1202⟩,⟨(R u14 Z1517 14),(R u60 Z2658 60),Z4125,(R u14 Z1517 14)⟩⟩,⟨⟨(R u14 Z678 14),(R u36 Z1825 36),(R u122 (R u121 Z2981 121) 122),(R u14 Z678 14)⟩,⟨Z1039,Z2183,Z3385,Z1039⟩,⟨(R Z1256 u17 17),(R u79 Z2428 79),Z3871,(R Z1256 u17 17)⟩,⟨Z1566,Z2753,Z1566,Z1566⟩⟩⟩,⟨⟨⟨Z88,(R u79 Z1599 79),Z2812,Z88⟩,⟨Z898,(R u101 Z1934 101),Z3166,Z898⟩,⟨(R u85 Z1107 85),(R (R Z2325 u105 105) u125 125),Z3519,(R u85 Z1107 85)⟩,⟨(R Z1388 u89 89),Z2560,Z4034,(R Z1388 u89 89)⟩⟩,⟨⟨Z370,(R u36 Z1723 36),Z2859,Z370⟩,⟨Z943,Z2019,(R (R Z3235 u64 64) u191 191),Z943⟩,⟨Z1182,(R u14 Z2348 14),Z3641,Z1182⟩,⟨Z1500,(R Z2643 u113 113),Z4070,Z1500⟩⟩,⟨⟨Z532,(R u36 Z1774 36),(R u57 Z2922 57),Z532⟩,⟨Z989,(R u57 Z2076 57),Z3310,Z989⟩,⟨Z1217,(R Z2408 u15 15),Z3774,Z1217⟩,⟨Z1527,(R u60 Z2662 60),Z4134,Z1527⟩⟩,⟨⟨(R u14 Z685 14),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u60 (R u57 Z3002 57) 60),(R u14 Z685 14)⟩,⟨(R u21 Z1046 21),(R (R Z2192 u44 44) u171 171),Z3427,(R u21 Z1046 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3916,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R Z1579 u15 15),Z2767,(R Z1579 u15 15),(R Z1579 u15 15)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
