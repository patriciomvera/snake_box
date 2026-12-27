import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2513570 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1532083) (lf 123709890977949) (lf 126453501706256)) (node (lf 26940249612297) (lf 35738356244511) (lf 132506789404873) (lf 1597560)) (node (lf 33537050976269) (lf 127007083520135) (lf 2072827) (lf 33537050976269)) (node (lf 6789194545579406164104) (lf 123709085556937) (lf 3506485) (lf 6789194545579406164104))) (node (node (lf 11074183301) (lf 1564857) (lf 9298167940976811278492) (lf 15436284006)) (node (lf 29139004465171) (lf 1581121) (lf 13429734148749316948012) (lf 138552693194836)) (node (lf 53330676293663) (lf 12175328519692063703106) (lf 141304224653533) (lf 53330676293663)) (node (lf 11879686309) (lf 8043744303020015894674) (lf 3195211) (lf 11879686309))) (node (node (lf 1122313) (lf 12819325083) (lf 1013430876934635680) (lf 123155906297886)) (node (lf 117110136316053) (lf 581699) (lf 132507192058063) (lf 138553901154406)) (node (lf 106113677861009) (lf 15906513101) (lf 17248952513) (lf 106113677861009)) (node (lf 11879702671) (lf 14430134471) (lf 3490145) (lf 11879702671))) (node (node (lf 110512261243017) (lf 139101174472891) (lf 1071984270166999238) (lf 116561118134336)) (node (lf 1761439) (lf 117111747289221) (lf 9445818464107210014896) (lf 1761439)) (node (lf 11611185285) (lf 1712209) (lf 3457297) (lf 11611185285)) (node (lf 62125695639569) (lf 14698569883) (lf 3449251) (lf 62125695639569)))) (node (node (node (lf 1597575) (lf 169328817643556) (lf 123709890928845) (lf 10470227996)) (node (lf 88520417992841) (lf 12953575611) (lf 16175145129) (lf 123158724870216)) (node (lf 6936696433977169445004) (lf 8486430125394151096454) (lf 2056379) (lf 6936696433977169445004)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 3408193) (lf 8560118009301034123400))) (node (node (lf 2617319431) (lf 12953526453) (lf 53332690001951) (lf 1245304)) (node (lf 10182981046450943836164) (lf 1441187619047702560) (lf 139104396091597) (lf 15772336214)) (node (lf 53330676293649) (lf 1695939) (lf 1139548160517701820) (lf 53330676293649)) (node (lf 12684992677) (lf 186923151433748) (lf 3293521) (lf 12684992677))) (node (node (lf 84122371432583) (lf 68723839311931) (lf 9445746396616225063072) (lf 138549069316126)) (node (lf 117110136283269) (lf 1859779) (lf 16040911055) (lf 16912449643)) (node (lf 7084274890716363292816) (lf 15906611405) (lf 1157563658807279808) (lf 7084274890716363292816)) (node (lf 16040583343) (lf 119311441764505) (lf 3309933) (lf 16040583343))) (node (node (lf 24740957921293) (lf 106115557138605) (lf 1071983720075411622) (lf 12885778496)) (node (lf 14563877001) (lf 1630279) (lf 9445818463007429755056) (lf 14563877001)) (node (lf 10847144907794593103878) (lf 53331750395977) (lf 3326245) (lf 10847144907794593103878)) (node (lf 106114751783057) (lf 68725987057755) (lf 3187075) (lf 106114751783057)))) (node (node (node (lf 4630585349) (lf 103916265447573) (lf 123709890863261) (lf 12080840756)) (node (lf 7674638256168252850316) (lf 12953575599) (lf 893035) (lf 13422755912)) (node (lf 34636831121435) (lf 12101532526851584983048) (lf 208915598770268) (lf 34636831121435)) (node (lf 1532077) (lf 132506252353681) (lf 3522881) (lf 1532077))) (node (node (lf 1122439) (lf 12953526425) (lf 12986944728738600452128) (lf 117658213859356)) (node (lf 99516339626131) (lf 141300197744829) (lf 16980484269) (lf 126458870415456)) (node (lf 123705863954577) (lf 1679437) (lf 140754267521214) (lf 123705863954577)) (node (lf 15906218125) (lf 990910679573217476) (lf 3359063) (lf 15906218125))) (node (node (lf 110512261111943) (lf 35738221977629) (lf 127558517031076) (lf 117659019165736)) (node (lf 14429659283) (lf 11953868503918561476612) (lf 8855513644349823500462) (lf 14429659283)) (node (lf 29140078370853) (lf 6376005711) (lf 3252619) (lf 29140078370853)) (node (lf 35737416622121) (lf 123709622493337) (lf 3342703) (lf 35737416622121))) (node (node (lf 95117487743109) (lf 103915996946589) (lf 57731273269289) (lf 14227767363)) (node (lf 50029859676187) (lf 56630687899719) (lf 1859795) (lf 50029859676187)) (node (lf 1035923583082487942) (lf 62127843385361) (lf 3522857) (lf 1035923583082487942)) (node (lf 106114751766673) (lf 68725987057749) (lf 3416479) (lf 106114751766673)))) (node (node (node (lf 13221568645) (lf 846776247694688404) (lf 139103053717661) (lf 13423018056)) (node (lf 1269907) (lf 12819226783) (lf 2056427) (lf 126458065109076)) (node (lf 35736342749213) (lf 7969930299079227113608) (lf 1711436585126035516) (lf 35736342749213)) (node (lf 1417261) (lf 14295916691) (lf 3424585) (lf 1417261))) (node (node (lf 13355835527) (lf 106115288604825) (lf 1585320401323032608) (lf 138548935098396)) (node (lf 99516339658901) (lf 9445602264933595480224) (lf 62129856897103) (lf 15033368672)) (node (lf 123705863938201) (lf 7315628109) (lf 17249050865) (lf 123705863938201)) (node (lf 7449468967) (lf 990910679573102740) (lf 3375457) (lf 7449468967))) (node (node (lf 92919001325701) (lf 68723570810925) (lf 61029808136231) (lf 117659824472116)) (node (lf 14429659271) (lf 14295834821) (lf 13577312605488242360368) (lf 14429659271)) (node (lf 11611218085) (lf 14027448463) (lf 3416479) (lf 11611218085)) (node (lf 62125695672361) (lf 6376104027) (lf 3539313) (lf 62125695672361))) (node (node (lf 17043571204103) (lf 9298023808194401697964) (lf 66527500509225) (lf 15033172035)) (node (lf 120409073885339) (lf 127007486189767) (lf 991335) (lf 120409073885339)) (node (lf 10920940892388331929636) (lf 132505178595529) (lf 3309867) (lf 10920940892388331929636)) (node (lf 132504104607913) (lf 68725718556749) (lf 3383707) (lf 132504104607913))))) (node (node (node (node (lf 1106053) (lf 1466515) (lf 139103053766869) (lf 9664552976)) (node (lf 82208726765350394861289480) (lf 35738356146207) (lf 132506789404841) (lf 16913031292)) (node (lf 85837127663781805736280084) (lf 127008023109831) (lf 16980599003) (lf 85837127663781805736280084)) (node (lf 8560118009301034123428) (lf 132505178579145) (lf 3522869) (lf 8560118009301034123428))) (node (node (lf 13221666949) (lf 1515687) (lf 9298154428528259072156) (lf 1245291)) (node (lf 46732801122323) (lf 35738356162593) (lf 16980517101) (lf 123159664394326)) (node (lf 35736342732817) (lf 1695949) (lf 1153060609606910172) (lf 35736342732817)) (node (lf 12685025453) (lf 1744981) (lf 3244363) (lf 12685025453))) (node (node (lf 22541129293831) (lf 9224227824150620029082) (lf 1153045214430691488) (lf 126454441230366)) (node (lf 99516339626117) (lf 1614019) (lf 132507192058031) (lf 16107044971)) (node (lf 123705863905425) (lf 14027432077) (lf 17248821441) (lf 123705863905425)) (node (lf 16040468655) (lf 118761685926086) (lf 3514795) (lf 16040468655))) (node (node (lf 6198790635083801870468) (lf 103916399665309) (lf 1071984270166999206) (lf 117660629778496)) (node (lf 1761415) (lf 13758931077) (lf 8892402629997261095088) (lf 1761415)) (node (lf 12148056197) (lf 53331750412361) (lf 3522833) (lf 12148056197)) (node (lf 62126769446929) (lf 1126020867820241050) (lf 3473785) (lf 62126769446929)))) (node (node (node (lf 1597587) (lf 169328817643540) (lf 139103322218709) (lf 10604445726)) (node (lf 97317584773257) (lf 12953575611) (lf 15638012073) (lf 126457259802696)) (node (lf 8117288054694580748428) (lf 8486466157489704943750) (lf 16846119099) (lf 8117288054694580748428)) (node (lf 8560118009301034107016) (lf 132506252353737) (lf 3440961) (lf 8560118009301034107016))) (node (node (lf 4764803079) (lf 12416622761) (lf 53332689936415) (lf 16912679036)) (node (lf 86321931657363) (lf 11806208975238779502624) (lf 139104396091565) (lf 131955757547606)) (node (lf 123705863954589) (lf 1794255) (lf 1153060608667254972) (lf 123705863954589)) (node (lf 15906218149) (lf 1531274456545656852) (lf 3391829) (lf 15906218149))) (node (node (lf 110510650499207) (lf 68723570860085) (lf 1892579) (lf 14362001443)) (node (lf 6641530511650192507012) (lf 1613893) (lf 16040911023) (lf 16107110512)) (node (lf 303139) (lf 14832738445) (lf 3162371) (lf 303139)) (node (lf 16040452239) (lf 123709622509769) (lf 3342701) (lf 16040452239))) (node (node (lf 42333143965709) (lf 106115557138589) (lf 1908841) (lf 131954281152576)) (node (lf 119309428072601) (lf 47834058006599) (lf 2056419) (lf 119309428072601)) (node (lf 15503532199) (lf 62128917192781) (lf 3227943) (lf 15503532199)) (node (lf 132504104607919) (lf 68725718605909) (lf 3219847) (lf 132504104607919)))) (node (node (node (lf 1409392645) (lf 846777897163571364) (lf 139103322218653) (lf 12886147136)) (node (lf 7674638256168252850312) (lf 12953575583) (lf 909419) (lf 138551887888456)) (node (lf 52231030448159) (lf 12101532530700077023240) (lf 208915598770236) (lf 52231030448159)) (node (lf 1925293) (lf 8855446076609906966728) (lf 3547567) (lf 1925293))) (node (node (lf 13355786375) (lf 12416524441) (lf 1585320401457348640) (lf 126454307012636)) (node (lf 117108525670547) (lf 7121298999747529801888) (lf 15906480301) (lf 15033262176)) (node (lf 123708011454623) (lf 6241787981) (lf 17181917374) (lf 123708011454623)) (node (lf 8707709976289488437388) (lf 990910679573217428) (lf 3473751) (lf 8707709976289488437388))) (node (node (lf 84122371432581) (lf 68723839311925) (lf 129757540286628) (lf 11275165736)) (node (lf 10671562887) (lf 117111747322053) (lf 1974385) (lf 10671562887)) (node (lf 29139809902597) (lf 7449747535) (lf 3293443) (lf 29139809902597)) (node (lf 62125695688745) (lf 119311307448473) (lf 3457393) (lf 62125695688745))) (node (node (lf 95118293082253) (lf 139100905971885) (lf 66528037642313) (lf 14228676692)) (node (lf 102815008792731) (lf 47833655336967) (lf 1859763) (lf 102815008792731)) (node (lf 1384489) (lf 62128917192721) (lf 3162411) (lf 1384489)) (node (lf 132504104607917) (lf 53332555767837) (lf 3441021) (lf 132504104607917)))) (node (node (node (lf 10000375941) (lf 846777897163456660) (lf 139103053652125) (lf 14228324436)) (node (lf 1728659) (lf 1564847) (lf 1941613) (lf 14227955796)) (node (lf 53328528793629) (lf 8560226109437932765320) (lf 1711436585126035516) (lf 53328528793629)) (node (lf 4094042157) (lf 14698602707) (lf 3457353) (lf 4094042157))) (node (node (lf 1368199) (lf 12819341499) (lf 141302345474265) (lf 105563719991326)) (node (lf 117108525703317) (lf 9445602264933327044768) (lf 62129856897071) (lf 138553498501216)) (node (lf 106113677893777) (lf 7315496973) (lf 17249050849) (lf 106113677893777)) (node (lf 7449468943) (lf 1761367) (lf 3408225) (lf 7449468943))) (node (node (lf 110511187370117) (lf 68723570810909) (lf 131407277777095) (lf 12080472116)) (node (lf 1761433) (lf 117111478853765) (lf 13577312604388730732592) (lf 1761433)) (node (lf 12148088997) (lf 16040714439) (lf 3547567) (lf 12148088997)) (node (lf 62126769446957) (lf 1558297154291458074) (lf 3252619) (lf 62126769446957))) (node (node (lf 25840603766799) (lf 9298023808194401632412) (lf 16175145191) (lf 15033983072)) (node (lf 981871590655615122) (lf 113812943986823) (lf 991319) (lf 981871590655615122)) (node (lf 10920940892388331929608) (lf 114912858284177) (lf 3326251) (lf 10920940892388331929608)) (node (lf 132504104607889) (lf 68725718556701) (lf 10201726992) (lf 132504104607889))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 121510733455517) (lf 9664659472)) (node (lf 82209907429036952849072136) (lf 1432179870104240174) (lf 128108608430249) (lf 116561655005256)) (node (lf 85837127663781805736230924) (lf 127008023044231) (lf 16980598971) (lf 85837127663781805736230924)) (node (lf 8560081976655523119240) (lf 114912724066449) (lf 3277119) (lf 8560081976655523119240))) (node (node (lf 13221798021) (lf 1564839) (lf 53332690034719) (lf 1925272)) (node (lf 46732801187861) (lf 35738221944865) (lf 16175177933) (lf 126458199326806)) (node (lf 53328528777233) (lf 1679555) (lf 1153060609606910140) (lf 53328528777233)) (node (lf 11879686285) (lf 51132995510293) (lf 3293515) (lf 11879686285))) (node (node (lf 40134925950983) (lf 1548349) (lf 1153045214430625952) (lf 10604077086)) (node (lf 117108525670533) (lf 1630403) (lf 16175194319) (lf 983147)) (node (lf 123708011454617) (lf 14832738501) (lf 141304224686305) (lf 123708011454617)) (node (lf 11745419407) (lf 123709622509781) (lf 3539297) (lf 11745419407))) (node (node (lf 7379454317793297612932) (lf 139100906021045) (lf 1044962122311188646) (lf 123158187999296)) (node (lf 14563877013) (lf 14295801989) (lf 9445818464107209818288) (lf 14563877013)) (node (lf 810742502202318980) (lf 62127843434569) (lf 3178773) (lf 810742502202318980)) (node (lf 106114751783081) (lf 1810525) (lf 3506553) (lf 106114751783081)))) (node (node (node (lf 106662426886276) (lf 1387141674136010772) (lf 123709890928797) (lf 1245219)) (node (lf 6493974569610265067656) (lf 12953575599) (lf 132506789159081) (lf 13422649416)) (node (lf 8117414157133615890572) (lf 1646665) (lf 2072701) (lf 8117414157133615890572)) (node (lf 10994736881380318609442) (lf 123709085524113) (lf 3473729) (lf 10994736881380318609442))) (node (node (lf 4765048839) (lf 12416622745) (lf 1843297) (lf 86871887822876)) (node (lf 99516071190675) (lf 1441187619047604256) (lf 132507057627309) (lf 14362280022)) (node (lf 106113677910169) (lf 1794243) (lf 17249034479) (lf 106113677910169)) (node (lf 12684992653) (lf 121510599237843) (lf 3424597) (lf 12684992653))) (node (node (lf 92919001325703) (lf 68723570860061) (lf 129757943185604) (lf 983075)) (node (lf 10671562899) (lf 46734412161093) (lf 131407143362735) (lf 138554572243056)) (node (lf 319523) (lf 15906480269) (lf 3187075) (lf 319523)) (node (lf 8781505959783715618958) (lf 123709622509721) (lf 3211631) (lf 8781505959783715618958))) (node (node (lf 9887797121271134789636) (lf 106115557073053) (lf 62129454243913) (lf 12885884992)) (node (lf 7969822190145161560200) (lf 56630151028807) (lf 2056403) (lf 7969822190145161560200)) (node (lf 15503581351) (lf 62128917192777) (lf 3424553) (lf 15503581351)) (node (lf 106114751766697) (lf 68725718605853) (lf 3375485) (lf 106114751766697)))) (node (node (node (lf 10000343173) (lf 846777897163571348) (lf 139103053717709) (lf 1245251)) (node (lf 7674638256168252833928) (lf 12819325087) (lf 1941739) (lf 117661971955796)) (node (lf 1318945) (lf 12101532530700077006856) (lf 208915598639164) (lf 1318945)) (node (lf 1532079) (lf 14430150867) (lf 3227973) (lf 1532079))) (node (node (lf 1171591) (lf 106115288703145) (lf 12986944728738600452128) (lf 10469859356)) (node (lf 117110136283283) (lf 9445602264933595545776) (lf 9298240007368015970476) (lf 15772418144)) (node (lf 88521223381137) (lf 7315529805) (lf 17181819070) (lf 88521223381137)) (node (lf 4228259887) (lf 972894631594852500) (lf 3490139) (lf 4228259887))) (node (node (lf 92918464454789) (lf 68723839311917) (lf 129757942939812) (lf 131952670539816)) (node (lf 1302681) (lf 13758963909) (lf 13577312605488510992464) (lf 1302681)) (node (lf 10773132750418740527108) (lf 14027448519) (lf 3326211) (lf 10773132750418740527108)) (node (lf 62126769446959) (lf 123709622395033) (lf 3482023) (lf 62126769446959))) (node (node (lf 112710479126669) (lf 139100905906333) (lf 66528037642281) (lf 14362001475)) (node (lf 120407194837147) (lf 98531217821735768159698950) (lf 1728691) (lf 120407194837147)) (node (lf 26940786647049) (lf 101553901283135817486237712) (lf 3244331) (lf 26940786647049)) (node (lf 132503030833297) (lf 68725987057741) (lf 3506557) (lf 132503030833297)))) (node (node (node (lf 11074117765) (lf 1515699) (lf 9298167940976811344076) (lf 14362542166)) (node (lf 14161240211) (lf 1564831) (lf 68727060930637) (lf 15772319828)) (node (lf 35736342749201) (lf 8560262138234951729288) (lf 139105067180253) (lf 35736342749201)) (node (lf 7315267629) (lf 14430134419) (lf 3490121) (lf 7315267629))) (node (node (lf 1630343) (lf 12685107355) (lf 141302345441489) (lf 116558836432926)) (node (lf 99516071190661) (lf 9445602263833815416992) (lf 13503516619794991923246) (lf 15435915366)) (node (lf 123705863938193) (lf 14027432133) (lf 17249050817) (lf 123705863938193)) (node (lf 11879702695) (lf 188022797295686) (lf 3440993) (lf 11879702695))) (node (node (lf 110512261111941) (lf 106115557187765) (lf 131407277777063) (lf 12080578612)) (node (lf 1761427) (lf 13490495621) (lf 132507192107217) (lf 1761427)) (node (lf 11342749829) (lf 13893165199) (lf 3178765) (lf 11342749829)) (node (lf 35737416572945) (lf 16846135515) (lf 3408249) (lf 35737416572945))) (node (node (lf 43432789811215) (lf 9298010295745849426076) (lf 15638257865) (lf 15436636262)) (node (lf 981886983952621714) (lf 127008023060679) (lf 843863) (lf 981886983952621714)) (node (lf 10920940892388331913224) (lf 132506252353743) (lf 3391797) (lf 10920940892388331913224)) (node (lf 8855234388183685070992) (lf 123709890978005) (lf 116557896908816) (lf 8855234388183685070992))))) (node (node (node (node (lf 1597573) (lf 33538661720085) (lf 139103053766813) (lf 138548129792016)) (node (lf 82209907429036952849055752) (lf 1432179320012783646) (lf 16175145161) (lf 117661166649416)) (node (lf 121506572181645) (lf 7896134315035445444742) (lf 2056411) (lf 121506572181645)) (node (lf 8560118005452542083208) (lf 132506252353741) (lf 3350935) (lf 8560118005452542083208))) (node (node (lf 7231862348606289805445) (lf 104465954128038) (lf 53332690001999) (lf 16107372656)) (node (lf 46732801122309) (lf 1441187619047702576) (lf 16175177901) (lf 14362173526)) (node (lf 53330676293661) (lf 1794253) (lf 1153060609606779068) (lf 53330676293661)) (node (lf 15906250925) (lf 186923151433796) (lf 3342667) (lf 15906250925))) (node (node (lf 40134926016521) (lf 35738222026805) (lf 1153045214162190496) (lf 10604183582)) (node (lf 117110136348821) (lf 1728707) (lf 16175194287) (lf 1925240)) (node (lf 123708011454609) (lf 15906480325) (lf 141303419248833) (lf 123708011454609)) (node (lf 16040452263) (lf 119311441764553) (lf 3178861) (lf 16040452263))) (node (node (lf 1155085) (lf 139100906021021) (lf 1071984270166769830) (lf 126456722931776)) (node (lf 10805780617) (lf 7822338331541218279556) (lf 9445818464106941382832) (lf 10805780617)) (node (lf 1368103) (lf 62128917192783) (lf 3522845) (lf 1368103)) (node (lf 132503030849705) (lf 53332555817045) (lf 3539321) (lf 132503030849705)))) (node (node (node (lf 2483101701) (lf 103916265447589) (lf 139103322218701) (lf 11275534376)) (node (lf 7674566190327676371080) (lf 1581247) (lf 1080992019110232232) (lf 131954818023496)) (node (lf 1302559) (lf 12101532530700077023300) (lf 68726792364093) (lf 1302559)) (node (lf 1433773) (lf 132505178546321) (lf 3506497) (lf 1433773))) (node (node (lf 9597689991) (lf 12953526441) (lf 1585320401457348688) (lf 13087506460)) (node (lf 117108257235091) (lf 1441187618913386528) (lf 16980484301) (lf 138552827412566)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 17181917422) (lf 123705863954585)) (node (lf 15906349229) (lf 121510330785941) (lf 3490133) (lf 15906349229))) (node (node (lf 110511187370119) (lf 35738221977645) (lf 129757943185572) (lf 109962437656616)) (node (lf 1253523) (lf 46734143692805) (lf 16040714415) (lf 16912449656)) (node (lf 1351717) (lf 1695823) (lf 3227907) (lf 1351717)) (node (lf 1450033) (lf 123709622493385) (lf 3285391) (lf 1450033))) (node (node (lf 86321394720901) (lf 139101174472877) (lf 66527500754985) (lf 138551351017536)) (node (lf 32437673631771) (lf 43435608825863) (lf 2056371) (lf 32437673631771)) (node (lf 15503515783) (lf 53331750363153) (lf 3457321) (lf 15503515783)) (node (lf 132503030833321) (lf 53332555767885) (lf 3391869) (lf 132503030833321)))) (node (node (node (lf 11074084997) (lf 828761849185206420) (lf 121510330736797) (lf 1597592)) (node (lf 1220755) (lf 1564859) (lf 1958123) (lf 123159530176596)) (node (lf 18144022470673) (lf 8560262142083443769540) (lf 1711436585126035516) (lf 18144022470673)) (node (lf 128655344124076) (lf 14698586323) (lf 3227975) (lf 128655344124076))) (node (node (lf 11208351879) (lf 106115288703129) (lf 1585320401457250336) (lf 10469965852)) (node (lf 86321931657349) (lf 9445602264933595545760) (lf 1957999) (lf 131956428636256)) (node (lf 106113677893785) (lf 7315497029) (lf 16779165886) (lf 106113677893785)) (node (lf 4228243495) (lf 990909030104334484) (lf 3318163) (lf 4228243495))) (node (node (lf 110510650499205) (lf 68723839311901) (lf 1892455) (lf 11275272232)) (node (lf 1253511) (lf 112713432342661) (lf 13577312605488510992432) (lf 1253511)) (node (lf 95119098552453) (lf 16040730831) (lf 3350935) (lf 95119098552453)) (node (lf 35737416605737) (lf 1008925627905638600) (lf 3506545) (lf 35737416605737))) (node (node (lf 918828892453707908) (lf 7084401006900703232156) (lf 62129453998121) (lf 14362894422)) (node (lf 120407060603027) (lf 118211393167559) (lf 137454121795762) (lf 120407060603027)) (node (lf 57727649128485) (lf 123709085573321) (lf 3260715) (lf 57727649128485)) (node (lf 106114751733905) (lf 68725987057693) (lf 3539325) (lf 106114751733905)))) (node (node (node (lf 13221601413) (lf 12819308711) (lf 8265136760400524181660) (lf 15033630816)) (node (lf 1220629) (lf 12819226783) (lf 68727060930605) (lf 14228062292)) (node (lf 53328528793617) (lf 8560262142083443753096) (lf 139105067180221) (lf 53328528793617)) (node (lf 7315365933) (lf 14698569875) (lf 3162443) (lf 7315365933))) (node (node (lf 13356032135) (lf 16845873339) (lf 1153045214430691536) (lf 117658348077086)) (node (lf 117108257235077) (lf 565315) (lf 16175194343) (lf 15436021862)) (node (lf 123708011454621) (lf 14832771277) (lf 17248952545) (lf 123708011454621)) (node (lf 12819243183) (lf 14564384967) (lf 3473761) (lf 12819243183))) (node (node (lf 110511187435657) (lf 106115557187741) (lf 128108608413863) (lf 109964048269376)) (node (lf 1302663) (lf 14295867589) (lf 9445818464107210014928) (lf 1302663)) (node (lf 12148121765) (lf 16040714383) (lf 3244301) (lf 12148121765)) (node (lf 62126769446953) (lf 14832853147) (lf 3424633) (lf 62126769446953))) (node (node (lf 927837191354310790) (lf 1564735) (lf 15638257833) (lf 983107)) (node (lf 1286173) (lf 118210990497927) (lf 25233924200) (lf 1286173)) (node (lf 92919941079177) (lf 123709085573265) (lf 3424565) (lf 92919941079177)) (node (lf 1482931) (lf 139103322218715) (lf 117657408552976) (lf 1482931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa2e1458291032d 0x8de13582370429 0x17ba135c5f90b61 0x1b4e2dd86d18be2) (w 0x14ba36ac4f308c5 0x128c29146d789da 0x43411e80fc8db3 0x140429146db8216)) (q (w 0x32416d83b48dbb 0x1a441e9869e8dbf 0x1a42371c6290dc3 0x1b9631486b907aa) (w 0x195a373c5f10b11 0x149a374c66d0472 0x17e42dc46eb8a02 0x1bb62a184428bf3))) (q (q (w 0x14ca2bfc5e10afd 0x14f433646ef8526 0x12fc29846f18d9e 0x1bd62f885aa8de7) (w 0x122c22646f78b76 0x16c62fc85b08df3 0x17e617e816b08c9 0x170237dc2fd08c9)) (q (w 0x1bfe2c786fd8b86 0x1b9c2be4701886e 0x1c1637e84348e07 0x16b2383c5bb0869) (w 0xb4c1d845ad8bc2 0x1c2e28085248e13 0x90a386c53b0dd5 0x7b40cb45058a0a)))) (q (q (q (w 0xb4e16983b88e1f 0x1692388c4a30a55 0x63419085790b6e 0x4b414982ba8e27) (w 0x6342ab857a8e2b 0x1c5e1ca83b28af7 0x322f8c5f10af9 0x12a429546818d02)) (q (w 0x160238dc41b0e33 0x10e22d7c5af0b86 0xa5c0cb471d8dee 0x1c8638182ae8e3f) (w 0x1c8e35181450cc5 0x1c962c585e10bbd 0x632393c50307c5 0x4bc22345798af2))) (q (q (w 0xe7c07b83e2825f 0xe7e2bf85f281ef 0x17ca2bfc5150416 0xe7c28a47298bc2) (w 0xb4e20b82d28e57 0x82a396c2d90769 0xf9428a472f8e06 0x1cce37385ee8e63)) (q (w 0xaba39ac0b701d9 0xb6422847378e5e 0x1cee28584f68e73 0xfdc395c72b0411) (w 0x5c39c473d84b6 0x1d06090860a8e7f 0x16623a1c14f089d 0x1d162de85998bc2))))) (q (q (q (q (w 0x14ba3a3c4370626 0x11c2fd47498a02 0x11440d584b48e97 0x9cc0cb474d889a) (w 0x15b62f0856c8e9f 0x1d3a2f0c3e5076d 0x126c289474f84ca 0x15642f785148ea3)) (q (w 0x1b4e36985148ea7 0x17be2ac85ef0a25 0xe9a3aac5db0b45 0x12bc22647578dee) (w 0x99c13a81968eb3 0x15562ab855484cf 0xe9a2abc50709ed 0x13da3adc5590b56))) (q (q (w 0x140c27b475d8402 0xfcc05283a88ebf 0x1d8e14482b68ec3 0x1d9621986ff0551) (w 0xaa23b3c6f70865 0xcba381c20b0e06 0x139c2708355095a 0x1b4c2194769858a)) (q (w 0x139c0d384de8ed7 0x1dbe28481968edb 0x94c15787330a25 0x1dce24f85128ee3) (w 0x10da2cec5c30b39 0x153c000477586e6 0x94c2bf454f8aa2 0x1dde0a784548aa3)))) (q (q (q (w 0x1cea3bcc49b0a21 0xcdc288473b8736 0x1df60ff82128ef7 0xc4a2b8c55b0ae1) (w 0x160a3bfc36d08ee 0x57c3be455b8ab6 0x15642d583a88b07 0x6323c1c5bb0f03)) (q (w 0x168c19045758aea 0x1e1612e81968b47 0x98e1388263032d 0x174a3c3c7330a35) (w 0x1e262df85d38baa 0x166a3c5c1a90429 0x1bc086459b8baa 0x1e3e258844e8f1b))) (q (q (w 0x152e2a6854b0001 0x1dba2a6c5d50add 0x1d4c2c444998932 0x90a3b7c2af0adf) (w 0x140429847918402 0x16ae37385aa8f27 0xb9422846e7855e 0x6bc11f827a8f2b)) (q (w 0x1e5e14e853684f7 0x82a3ccc0730121 0x10da2acc5590afa 0xee22bec3bd0b62) (w 0xb641d845b185ca 0x16062c0820a8f37 0x23a2bec36d0af9 0xd0c1c9479d80a6)))))) (q (q (q (q (q (w 0x1d821a1c093011a 0x2942bf471d8e3a 0x4843b5479f84b6 0x1e8e08d876a8f43) (w 0x9e23d2c06f0f39 0x163c15747a7847a 0x1e122c7c5c10b86 0x58c10b45c184d2)) (q (w 0xf9408a84448f0b 0x1eae1fd879e8f53 0x1eb6273834109c1 0x17020e2c1c500fd) (w 0x1ebe15d82b703d2 0xa2a3d8c3fb0751 0x1ece15b82bd03e2 0x3be07780f10e25))) (q (q (w 0x432078c44b08c9 0x132c0cb47b580e6 0x70c0d181fc8f6f 0xf0a3dcc2bb056e) (w 0xa3c29947bb8736 0x97c13681968f7b 0x1f0622584628f7f 0xaec15e828d0f7d)) (q (w 0x65c3df87628f87 0x1d8e3e181f303d6 0x110a3e1c37d088d 0x16c39a47c58802) (w 0x1f1e17484688e6b 0x65a3e4c1bd0575 0xaf4144828d03e6 0x1ca42ef47cb856e)))) (q (q (q (w 0x1ca607982428bbf 0x1ef23e6c28f044d 0x11bc34547cf8a86 0x128c29247d188f2) (w 0x1f5606083b48fa7 0xa2c15d81c30a61 0x15562aa80008387 0x40c082806901dd)) (q (w 0x11c18a4069822e 0x40e0f585c081df 0x1f2614687c9044d 0xaf415d828d0b81) (w 0xa6e14d871e851b 0x85a0e3c1c7044d 0x12dc29b42178f16 0xaae2d582aa8e3f))) (q (q (w 0x16422d5c23f09ed 0x126429845918b26 0x9bc13081968f17 0x63c0ca827c84c3) (w 0x1f5e225846084fb 0x12623ecc7250559 0x1f6e29a8533098e 0x165619087550b29)) (q (w 0x1a3e23c84750d1d 0x40e14681030f95 0x712146c4eb08a5 0xb141854037806e) (w 0xc2e24b84d0838b 0xc1a184c2c50611 0xb1c1d04307858a 0xb9e16182e68743))))) (q (q (q (q (w 0x9ea24ac4950969 0x2e411b427b8a3e 0x8de24884a08173 0xb420a6c14d02d1) (w 0xb0417a4169857e 0xbd624984bc85a3 0x1e920a5c14b02a9 0x64c3b44155826a)) (q (w 0x62a980008327 0x632250c5730319 0x167c190418d8aee 0x12f62d08320896b) (w 0xc82268c5a50641 0x16d41ed43218b4e 0x154e2ea856087b7 0x159a1edc5c307b5))) (q (q (w 0x164c2b145618b26 0x12862f484a08ac7 0x12f225ac5e90969 0x176c2b544bd8bd6) (w 0x15ae2ed85968acf 0x16a20c6c5cf0319 0x16dc00045738b6e 0x13462db84d08003)) (q (w 0x322b4c5870ad1 0xb1c00643298652 0xb0e161800c858f 0x32162c2c50019) (w 0xc9400642c98592 0xcb6196800c864b 0x322bbc6730019 0x19dc00645878d06)))) (q (q (q (w 0x165e33e800c8b27 0x322cfc6170019 0x18bc00645a18cf6 0x2e005832e801b) (w 0xcba003c007065d 0x2c34040098012 0xcbe36380070012 0x121c1c582dd063d)) (q (w 0x35c06782c28b4b 0x29412887368b4f 0x35c06786808b53 0x12941c384de8b6b) (w 0x16de39282a889bf 0x118a2e1c37d087d 0x122422584bf02d6 0xa4614882ba8913))) (q (q (w 0x84a2e7c7210411 0x140429945d58042 0x7c40f481968bb7 0xd9c1b583208bd3) (w 0x185e21284328bd7 0x135a317c1df055d 0x1812339c4910926 0x185a33bc6c70bd2)) (q (w 0x8a43be43e787ce 0x19f63c184328cf7 0x1c22341c2fb0631 0x14f42ed4709882a) (w 0xdae1b584388e43 0x1b222f0c09f0bc1 0xaca39bc4910a26 0x27c1d94755851e))))))) (q (q (q (q (q (q (w 0x93612685148ed3 0x1c2a3c1c2bf074d 0x7fc10c47a58a7a 0x1f7614e85da8f97) (w 0xbf41e147df8a72 0x7fc11482148fc3 0x1f9629c87488fc7 0x1f6a3f3c5390bb5)) (q (w 0x8a414782b504d2 0x124428842b58a82 0x66e0cd851a8fd3 0x139a3f5c2490a29) (w 0x14f433547ed897e 0x1504337466b8a72 0x14d2335c66b0d9a 0xbf423046cd897e))) (q (q (w 0x1fc625f84810fdf 0xeda324c29d0c91 0x9416147f3872a 0x92414082a88feb) (w 0x66e0ce819a8fef 0x14cc29b84bf0a91 0x1fee2ce85e48ff3 0x13fa3fec4bf08cd)) (q (w 0x1ffe15787258e4a 0x1c2a400c4c50e91 0xb12139c2730956 0xcd428848038016) (w 0x201e1128536900b 0x20260e881d70af1 0x202e261816d08c5 0x1f6a406c53904e5)))) (q (q (q (w 0x150414782b503e6 0x1c0048592856b 0xc52407c6a90016 0xa1a3a2c4370e8a) (w 0x13ac29b42878b0a 0x1ff423082251023 0x1ff617e8225897e 0x14e4139829b0a65)) (q (w 0x101c19742738a02 0xa2c3c548138836 0x7ae2a081f303d6 0x1f823c5c4810ff9) (w 0xcba3f0c3c7072a 0x1fd23fec3790706 0x1bfc21948158012 0x205e1ad85368dff))) (q (q (w 0x10ca40cc3f10865 0xbfc401481b87ee 0x1e2421a480385ee 0x1e1c157481d89b6) (w 0xed23c3c255093e 0x175410a40b5816a 0xc2e0e4830a8bab 0x12a625484150db9)) (q (w 0x144a40fc42b086d 0x1bf42f2482184a6 0x20961bb84469047 0x6c1a5810700ed) (w 0x6e0478093034a 0x13a203bc4bf03d5 0x208c21b4093894a 0x69629e8792820f))))) (q (q (q (q (w 0x70e13681c30f7d 0x3b20f5c04f058d 0x150438a434b8062 0x195623986548e2b) (w 0x209e0908429086d 0x71a414c44b089d 0xb641dc41c78392 0x20b617883bc9057)) (q (w 0x1e6a417c3950761 0xe2c274479b879e 0x20ce13885829063 0x66e12a819b055d) (w 0xf2c41ac38b088d 0x20e622584f6906f 0x20ee1d880230765 0x1dd23c1c3f10f05))) (q (q (w 0xf2c21f4775823e 0x13ec33a483d8716 0x31416d83b8907f 0x210e1c884449083) (w 0xbe626482f908c1 0x1b62422c4bf0a5d 0x131429a48478a02 0x212e052820a9093)) (q (w 0x13fa426c1ab02c9 0x9bc29247fb8ff6 0xab2427c4b10a02 0xf41e1485183ba) (w 0x1c6e38d82e690a7 0xc2e297830b0a65 0x1c261ca83c70e11 0xc7242ac379063d)))) (q (q (q (w 0xe0422048578602 0x20ae060882a90b3 0x169242dc3990765 0x6c424a485d80b6) (w 0x21861cc872c90bf 0x1dca431c3570a69 0xdc426c477384aa 0x6bc24a486583c6)) (q (w 0x21a61cd885290cf 0x1362435c5990b15 0x49c154486d83be 0x20ae1e9882a90df) (w 0x30606083c90e2d 0x1f3a1e4c2d9105d 0x213422647178a02 0xc7a417c4f108a2))) (q (q (w 0x5ac0c3484d8716 0x2bc430487182ba 0x19fc06d883e90c3 0x128c29c8522907f) (w 0x14ec36e48738a02 0x14ec29946dd8816 0x159c0a648758a02 0x159e41f8614829b)) (q (w 0x15da30ac5410d99 0x1a7400480070016 0x1b360f2870e8d3b 0xfcc3b0811b0ecd) (w 0x1c3e012816487e7 0x13fa3b3c3f10eb5 0x2c2cf483f88e6 0x21de31280070012)))))) (q (q (q (q (q (w 0x1c9e1ff839b0e4d 0x21e61bb83810011 0x65a43dc29b0f25 0x149c29181af0476) (w 0x21f625984528a4f 0x70c3e4c4ef0f91 0xa3c2a182b70f7e 0x65413c41c38462)) (q (w 0xcec0364279831e 0x192e06d864a90ff 0x1daa19ec33d09c5 0x1932440c3f704ae) (w 0x464154464d89f6 0x1f060b687c09107 0x1e4a442c15f0f1d 0x112c3f74887897e))) (q (q (w 0xd1e1a382e68fdf 0x1cb2444c3f10751 0xd6c183488b87a6 0x804113488d88c6) (w 0x1b662a286d8911f 0xeda448c3ef06d5 0x131c130489389da 0x2256100872884c3)) (q (w 0x17e244bc5af0751 0x193432545f98896 0x193628088448c97 0x1f0244cc02505cd) (w 0x192c306489b8996 0x50c1c884468c1b 0xd361a6885e8c97 0x221a29ec53d109d)))) (q (q (q (w 0xf1c1e4484f8a72 0x217e1e988608793 0x21722e1c53f0b85 0x11fc2fc485d87aa) (w 0x40e11481028bf3 0x1e1a0e1c1370385 0xfe4402478783b6 0x20560058814900b)) (q (w 0x1d223a5c74b0c31 0x14fc42148618a76 0x221e2d7820c9087 0x14941f282450752) (w 0xd1444c489d8a46 0x227e27e86be9133 0x140427b48a189f6 0x22961e6864a9147))) (q (q (w 0x1bd41fc877b074d 0x14b427b48a78da2 0x22a626585368a5b 0x11a424bc4970f6d) (w 0xe1c20884448f6f 0x22b617e87ba9157 0x148a3eec53b0fb9 0x13c41db48af8962)) (q (w 0x10dc19984329163 0x1a630680688667 0x15522a5c60d0a95 0x18342a745558c1a) (w 0x630680008a9f 0x15ea2bcc60d0af1 0x18342ba457b8c1a 0x128630684a08aeb))))) (q (q (q (q (w 0x1c4a0c6c60d0319 0x183440447138c1a 0x73c1b084e88c1b 0x22ce1b187129013) (w 0x2ae05580b70d01 0x13623f7c47d0fdd 0x242d048b586da 0x168635a800b000e)) (q (w 0x21da2aac5550641 0x206a35ac41b080e 0x14f4145481b824e 0x107a45bc6250e42) (w 0x107e292852b0a06 0x4320d2c2610349 0x232130c1b1035e 0x140e02985e900e2))) (q (q (w 0x9da45cc16108a9 0x1e1245dc18f032a 0x14da45ec0bd045a 0x94442548bf8536) (w 0x230616685549097 0x1f1a461c3d30771 0x11ec23147c782ce 0x231e04b80ec918b)) (q (w 0x1c4a464c3f1074d 0xbc418748cb893e 0x113c387844c919b 0x59c3a181788e1f) (w 0x1b1e27d86c68e87 0x15ea3ecc7d909fd 0x1442467c247049e 0x15ec2e848d187d6)))) (q (q (q (w 0x1bfe37f82ae8ba3 0x1832469c4a10b8d 0xe3422040018002 0x23560ef82a6871b) (w 0x10e246bc24b0a25 0x641dc43ef87de 0x16c606285b091b3 0x21422dbc5b709fd)) (q (w 0x36c31248db8252 0x153a312c6c70d52 0x14fc29a46a9814e 0x1b0a363c4bf053a) (w 0x78c26d48dd89aa 0x237e124851283c7 0x155616782eb0aa9 0x15d2470c1df0ce5))) (q (q (w 0x22dc31548e3829a 0x23960b78464916f 0x892473c4b108a5 0x189414d422588f6) (w 0xfe41f585a28537 0x23ae125820891d3 0x15d614082830ae9 0xb3616682f30aa9)) (q (w 0x1c822aac3d51069 0x12fc4624721851e 0x13ac22648358896 0x23b641a86c2918b) (w 0x1132477c4cb10c1 0x23b435e48f188f6 0x23ce258816491db 0x23c247ac1df09b5)))))))) (q (q (q (q (q (q (q (w 0x189414548f18896 0x65e31281968517 0x98a133c62504cd 0x18943a642638c4a) (w 0x170631285c08e9b 0x40a3dfc6250f7d 0x18943a741038c4a 0x1ebe31287ae8e9f)) (q (w 0x1eca003c625000d 0x18942f447b38c4a 0x2631280088bd3 0x9ca005c6250015) (w 0x189403b42738c4a 0x1d8e312876280ef 0x70a401c6251005 0x189429341c38c4a))) (q (q (w 0x21ee312887a8a4f 0x21e2366c6250d99 0x189440a48798c4a 0x22fe31288be902b) (w 0x692281c6250a05 0x49421c41a58c4a 0x23de3f486c88c4b 0x135417a81d309b5)) (q (w 0x40e2a3810289ab 0xa2a2c3c00b0b0d 0x23e615d82bd04d2 0x7b42e0828b056d) (w 0xa2a47cc8f903ca 0x23ee15b82bd03da 0xaea47ec29b0fb5 0x146a366c28b0d9a)))) (q (q (q (w 0x242c348ff84a6 0x93c2bc4587800e 0xa7c4544901848e 0x241625b85349207) (w 0x23e2375c2670dd5 0x9b436648f98a86 0x97e2a188fb04be 0x97a366c53b0dd5)) (q (w 0xe3212fc13f045e 0xa540cb48fb87aa 0x22dc30942958532 0x2c4061859e8533) (w 0x12dc43249078c12 0x104c47786cc9213 0x12ee25d84d88d9b 0x1df2477c243032d))) (q (q (w 0xb3c460477d8e9e 0x23061be8444859f 0x1192485c5470ec5 0xd34013488d911a) (w 0x1e2426c490d88aa 0x243e0d1829a8f13 0x1e3a488c4290c8d 0x34c340478f82b2)) (q (w 0x130c2314913819a 0x245609d82b28987 0x11442278023068d 0x232e24e88ca868f) (w 0x245e20084110015 0xd4e26d835309ad 0x11520e4c1c904cd 0x71248cc4a505aa))))) (q (q (q (q (w 0x246e18e831f06aa 0x247627d847f113d 0x16d4450805910e1 0x21c6314891d09f6) (w 0x8cc314491d89f6 0xb1248ec4fb123a 0x16bc425491f807a 0x73c26c45af8ec2)) (q (w 0xd7418c492186c2 0xfe41f5871286bb 0x234e46982369247 0x249626284a709c9) (w 0x10ba493c0d50c8d 0x1bba37bc3a90dee 0xcfc431832f0a0e 0xa4c0998443088e))) (q (q (w 0x4dc3df82bc8267 0x80424b86d4857b 0xcba377c29b044e 0x1e4a494c3ff081e) (w 0x18da14fc4cb053e 0x225c4254793880e 0xf942098637014a 0x24ae14d85da912f)) (q (w 0x12bc16a88c50a45 0x23161b780ee8a47 0x14f629e828b0bb5 0xb3a3bfc0470efd) (w 0x1c8433442bf857e 0x213c255829a859f 0x24be0d48164925b 0x143427d86f10a79)))) (q (q (q (w 0x113447984508a7b 0x24c6027868091e7 0x24ce16e816308a1 0x13a2327c68f0c9d) (w 0x128c388841f067e 0x4140358068883f 0x1ae16a875880d3 0x41629e84fb0cd9)) (q (w 0x13a625581a309c1 0x24c229ec4bf10f6 0x22540cb475980b6 0x9d4263887a912b) (w 0x14043e9493184ce 0x14f445049358a72 0x14f624384a30e16 0x1c2e38781a1089d))) (q (q (w 0x14f629c853d0d21 0xc4249bc4130e19 0x1c6c20f49398e96 0x113c38581a9004a) (w 0x11ec225870f089a 0xc341d188a10946 0x20a2012c5390a7a 0x225c42341a988f6)) (q (w 0x41432e80250a8a 0x107e2c482a6804b 0x12bc1a287771139 0xa5444a43458a46) (w 0x9da14ac5290962 0x140438688af0476 0x9de24d88f48477 0x90a291c1d51201)))))) (q (q (q (q (q (w 0xa6c197820101f2 0x14a425884af032e 0x16bc3c985268a7b 0xd1414f832f0bb6) (w 0xa7e22582f90a02 0x106c22788150899 0x1b9a290c521080e 0x16be3b08251024e)) (q (w 0x14f2373c89b0dd5 0x14f6280889b04ce 0x106c19784c90f2d 0x14f2375c501080e) (w 0x11f414f82f90a42 0x16bc31b86910896 0x195c01286cb03be 0x15d214fc1050cba))) (q (q (w 0x14f20a6c283029a 0xf94225847d05f2 0x191c21481210cfa 0x16bc31b8691053e) (w 0x195c01286cb03be 0xa7e45081050cba 0xffc2ed86e70475 0x11f41a282f9065e)) (q (w 0x1a4408282a10896 0xa7c35c853b0a02 0x53211dc8a10cba 0x204c29e40298052) (w 0x18dc225847d05f2 0xaba0a6c65d014a 0x544104429f8e02 0x1a440a688a082a3)))) (q (q (q (w 0x2dc3c6414d8476 0x19f409086468477 0xa521a2c3e50dd6 0x1bf441386471206) (w 0x14a424d88f50bae 0x24441a245218a02 0xd1608285210dd6 0x9d4133829b1151)) (q (w 0x140423b834504eb 0x16bc31b814d06da 0x195c01286cb03be 0x14ca1a2c1050cba) (w 0x140438688bb0a4e 0x1ae436688970a76 0x41432e82a1068a 0xf841d043459142))) (q (q (w 0xdb4290409d813a 0x11dc3ee86eb0d72 0x5e4014817c87c3 0x17142c88571055a) (w 0x77c1b68121104e 0x191c49b86b908ee 0x18dc36586c507c2 0x93c1038245014a)) (q (w 0x53432b8457020a 0x228401283450cba 0x4842c788268053 0x24dc32386b906da) (w 0x9d21f0c1df07c2 0x1b2c32b83e10a02 0xa40528637020a 0x9432e814d068a))))) (q (q (q (q (w 0xf2c4564025913e 0x4160ff88bc8053 0x20020a6c4871231 0x14fc45242758a76) (w 0x4c60988842868b 0x23ea1f0c47511c1 0x8d447c45218286 0x149e09f890a846b)) (q (w 0xb3229ec5391261 0x124446542c18582 0x4ce2a18132859b 0xa52281c1410a05) (w 0x354314426784ce 0x163e13f88da852b 0x18a42d7c1050b69 0xbd62e882f48baf))) (q (q (w 0x1a4422188251251 0x14d22e8c6b90a76 0x128c24384e1037e 0x14043e9874f098e) (w 0x29431941bf8a72 0x962eb802489c3 0x7560ed81d50af5 0x193a012c91d0049)) (q (w 0x14920edc68f0caa 0x12fc14d84ab09d2 0x13a62808539109e 0x149632984750d85) (w 0xb22012c4fb0049 0x193e004800b000e 0x10da32ac47b09d1 0x841dc467d8f12)))) (q (q (q (w 0x22ba366c2e50f2a 0x91c30646e78a02 0x1bae0b68196848f 0x148e15485230559) (w 0x1a761ff840f0d39 0x1c06225847d0e71 0xcba143c18d050d 0xc7a385c403082a)) (q (w 0x5743ca470d8702 0x13ec314470f8896 0x1dde0ee817c8e37 0xb7c004800b0585) (w 0xdb4083478985ca 0x1b9c4954107907e 0x3de07b800a8dcf 0x1e223c6c41910e5))) (q (q (w 0x6404747938992 0x15940544019803e 0xa7a00fc5670a96 0xec2054c36d03be) (w 0x89a14fc403072e 0x3ec121454b89ea 0x9bc14581a48487 0x9be1bb843e834b)) (q (w 0xa6a2b2c0970195 0x134430648018eda 0x1dde02387769027 0x205616c83d30761) (w 0x1ffa412c16f044d 0x1612413c1df08ea 0xf84361418d831a 0x1154225848e87c3))))))) (q (q (q (q (q (q (w 0xb2c24d814f08a6 0x11c07784db02fa 0x230a077c30d03c2 0x213c35e448f85b2) (w 0x124424988dc8b0b 0xc3c00881689053 0x208c27f40118626 0x122c16c831a82d3)) (q (w 0x211e24587389047 0x91421c8809055d 0x128c43987d307ca 0x179c2c885390a02) (w 0xb1a404c5e50dfa 0x2fc4174895800e 0xc7c0198316912f 0x220e12888828067))) (q (q (w 0x22761bc8383000d 0x1e421c6c13d0719 0xb9422942898512 0xf2c1e1479182c6) (w 0x11840c98196914b 0x13ac28385091016 0x150425f80770a62 0x17e43464193851e)) (q (w 0x1b0c29284730bf3 0x202e23581930a4b 0x22963e784ed1149 0xf941f883c90d35) (w 0x1acc16786c911ee 0x1b4415082fd114a 0x1a9c40584ff0bba 0xae41228736859f)))) (q (q (q (w 0x180c2a181470e42 0xa3c1b683710d66 0x51c167868c828f 0x174c3398829039e) (w 0x13fc2ee85e30da2 0x1a9c35e880b0d86 0xae623d8192828f 0x188a0a3c6bd028e)) (q (w 0xfc432d869b0182 0x1b2447b882107ca 0x19a435384910b0a 0x20842c1865a8183) (w 0x20d4404821f0d92 0x91414d849108f6 0xa7432281210552 0x30413f85e70b22))) (q (q (w 0x30633484ff0d7a 0x20a4329836d0bf1 0x174c06086c307c2 0x1af435384ff0bc6) (w 0x11e434640c18cd2 0x12fc24487ef0ca6 0x177c06042cf8a4a 0x87c41940c189fe)) (q (w 0x95c32d863511da 0x1b2439b829b1042 0x12fc29f88610a6a 0x87e35e849109a6) (w 0x56e0ad822b0305 0x1b2429d878f1255 0x11fc0ad865b1042 0x56e0b584910896))))) (q (q (q (q (w 0x56a115c13d0889 0xf843398653039e 0x1b442e9821f0d86 0x1acc27f85dd0bc6) (w 0x1af40a386690182 0x1b1435386bd059e 0xf0a060c6c509f2 0x19a20a3c395078a)) (q (w 0x1ffa0adc65b1042 0x1f5a094c12903ba 0x126c410421f8982 0x23a41f6801e859f) (w 0x7e2b3854f0b46 0xf261dc88970761 0x8da1f0c4771169 0xe7c28c43ed866e))) (q (q (w 0x9430e439f8416 0x146627d86628913 0x1a52292c27f0bb5 0x1fc046458389f6) (w 0x177e27c86a48b0b 0x17e622586eb08d1 0x1182301c46d1199 0xb0a311c4c90606)) (q (w 0x199a31ac0e301ba 0x1404294464589f2 0x89401f88348ca7 0x149e1188526807f) (w 0x3ba0a8c25902a1 0x94c15340ef86e2 0x15f6178857c8cb7 0x6a232cc4fb0cb1)))) (q (q (q (w 0x4842db41a98946 0x12be25784528cd3 0x1aa2339c41110b1 0x10ac217468d8146) (w 0x1af624e85108d53 0x114a361c4fb0d01 0x13e42cb46c98ea2 0x1bae20683b88b2f)) (q (w 0x167a1f5c3eb0a29 0xfe435e459f81b6 0x1cde1f8842e8d7b 0x17e23a8c4fb101d) (w 0xf44375478f838e 0x167c361880e8dd7 0x1b0e1968329064a 0x219a376c1450dd9))) (q (q (w 0x1e443e5845108f6 0x1f2e22582e502c6 0x83e107827b08a5 0x1b2a13dc03d08c9) (w 0xe1418d47d788ee 0x59400b831a9013 0x1d3422681ab0682 0x6ae05f83b482cb)) (q (w 0x2f605680bd0b25 0xed606780d70b25 0x12602980490b25 0x164e28b87330c5d) (w 0x1cce0ee811d055d 0x202e1b483f50871 0x1d4a10fc303043d 0xd64046482984a6)))))) (q (q (q (q (q (w 0x196a419c13b012a 0x20cc003485983be 0x1a419c417080a 0xf0a44bc417080a) (w 0xf7c07e48a58606 0x2d61cc80b487bf 0x10e4219835106e9 0x42c3d3810c86eb)) (q (w 0x6ae16d81aa8f4f 0x1baa1d9c4050765 0x47442846eb8176 0x1fb629f87ec90a3) (w 0x201421c877b0ead 0xcac210475787e2 0xbdc003477b8646 0xf0c14f88039006))) (q (q (w 0x1fa14fc70905b2 0x1ee429841cb8396 0xdec1ae81548e13 0x1b4c217415580b6) (w 0x111a369c3f106bb 0xa4415e47b990c6 0x76426d4291826e 0xe0c04941d988ee)) (q (w 0x12944784093890e 0x1eec4348308857b 0x72e1af81ca8613 0x19620b4c1690871) (w 0xc1a1afc61101b6 0xf0a01fc225007e 0x17a404643c38dae 0xd7e1af865c811b)))) (q (q (q (w 0x1f920f5c05b03d5 0x11ec10f4611898a 0xc5401582d0843f 0xbec411402b861e) (w 0x2fc46c42d180a2 0x19662128712862b 0x7ee0a081fb0129 0x1fca185c5070615)) (q (w 0x14e4254465d85ca 0x1b5e1b1881e8953 0x15da04cc0990215 0x1dca2bbc0d7019e) (w 0x13fa3b9c5dd0da2 0x3bc31347bb88f2 0x3be314860f08f2 0x220238dc71b0c39))) (q (q (w 0x205c18347e5824e 0x205e18088e48fe7 0x7fc04d849909ed 0x26e0c881950896) (w 0x57c22781af0431 0x208c44d81969047 0x7fc225809b012e 0x65c1d085aa8137)) (q (w 0xd1c253832b0432 0x58c499844f060e 0x9940cb45ab8006 0xb8c4118219092a) (w 0x16ac228844f068e 0x5bc16281631266 0x112c23184610f82 0x23ba2d5c09b03fe))))) (q (q (q (q (w 0x132c14d809d0e9e 0x112c44288a30a02 0xb9a3e0c5ab03fe 0x113c0b187f5102e) (w 0xe8419384950e9a 0x7fc225849909ee 0x16ac25f87c10136 0xd1c40b82c285cf)) (q (w 0x57c41184510046 0xe8604d81ff0896 0x24cc18342e785ce 0x1334232803d058a) (w 0x26c22582e702da 0x1e5416142e78b56 0x58c361430788a2 0x9ea183c3070b57))) (q (q (w 0x26c225830702de 0x26c183427b85ce 0xc1447242e78896 0x9942608494860f) (w 0xb8c10c844f000e 0x112c16180230fea 0x11440b1859e8983 0xe840cb873b0982)) (q (w 0x7fc232846102da 0x9ec18382e70136 0x147c24a44618896 0x65c27b816d0986) (w 0x864003873b0736 0x1144227834705c6 0x7fc1d082c502c6 0x112c18382e70136)))) (q (q (q (w 0x9ec230830305fa 0x9ee259829a8137 0xb12173c39d1145 0x189a1a3c30501ba) (w 0xe8604d847b020a 0x12ba228c39b0ebd 0xd1a230c00705c6 0x58c23043478742)) (q (w 0xe84173859e8743 0xc140ff844b08a2 0x1fec18942e78606 0x186430783710e96) (w 0x30c01344618c52 0x130606e859e895f 0x11f423584610bf5 0x118604d82e908fe))) (q (q (w 0x1b6c044808b0399 0x98c1a4829b01c2 0x12bc10c845304e2 0xb140b182e30186) (w 0x112c230807501ba 0x26c22f845b03fe 0x18aa03ac327060a 0x126c27f85dd0bde)) (q (w 0x184c12b89068113 0x86431480890c56 0x58c1718453041e 0x3741e082c509ee) (w 0x7fc22582270452 0xc1404d845f08d6 0x1d61a382e700ea 0x22630c80ef0bf5))))))))) (q (q (q (q (q (q (q (q (w 0x114a03ac27b00e9 0x1d4260816305c6 0x155a03ac3050896 0x2a045c0070736) (w 0x3be0ff839d0aae 0x1d4077808b0589 0xc0c18281ff0896 0x1d408284c080eb)) (q (w 0x33c48f4075860a 0x13ec30e408b820a 0x1d4045871a81df 0x22e27d865680eb) (w 0x86428e834910cd 0x32432e81630f22 0xe5427b80e30982 0x26c23d81ff0896))) (q (q (w 0x9743c785c0839b 0x7fc11487e3042e 0x1e3c0cb426380ea 0x33c38d427b847e) (w 0x73438d42e7839a 0xd1e28487b6860b 0x1e4a0e6c1cd0a31 0xb0c0b784690a0e)) (q (w 0x9c40d7820f0f22 0x7fc225815f0432 0xd1a0d7c2e700ea 0x112c0ff84f700ea) (w 0x8fc2d58218841f 0x83c22e816f0bf2 0xb9c03a809b035e 0x6be22581ff09ee)))) (q (q (q (w 0x83e03a84970bf1 0x6bc10b827b0429 0x1d40ff844b09ee 0x85620a8528835f) (w 0x1a1a10bc4fb0c7d 0x98c0e6423f89f6 0x9ee0af887c839b 0x135a161c0d70609)) (q (w 0x174c307862703be 0x11a40e685e3096e 0x126c314822309fe 0xb1c08287910f0a) (w 0x7fc13181af0586 0x26c23d847f08d6 0x6be22582e700ea 0x89c06f82110485))) (q (q (w 0x5bc0ff85090536 0x31c192816f0f6e 0xb9c03a81af0192 0x112c16f827b064e) (w 0x17040af867a81bf 0x99410741af8516 0x1e443e582190962 0xb0c36180c902c6)) (q (w 0xb9c0ff844b01be 0x20940e381ae8193 0x5bc23481ff0452 0x1e3a06fc0750896) (w 0x175412e85c104d2 0x98c06f80970d86 0x25e03a81ff0452 0x11ec06fc0db0c4d))))) (q (q (q (q (w 0x38c36141af8136 0x13ec0d786aa838f 0x18720d7c09b08f6 0x73606784fb01ba) (w 0x414107c0d70d85 0x1b0c07180ee8423 0x1872121c1ff0f0a 0x64044425d81c6)) (q (w 0x45438d80e10396 0x86422982450c5e 0x126c12e86c302c6 0x12dc43684d706c2) (w 0x112c121822308d2 0x13ec03a847d03fe 0x179c2b8859103be 0x174c2f2859d08d6))) (q (q (w 0x6bc23d883f0bc6 0x734108809b08fe 0x11f410886188033 0x6434380dd0136) (w 0x6604d84fb08fa 0x194406e82110c1d 0x26c23f84fb0032 0x22605682108033)) (q (w 0x18ac07187b1120d 0x13fc2ee86f50c3a 0x22430d809f09f6 0x32404d846b0032) (w 0x22606d86128033 0x25e04b84fb0cc6 0x26e05880c30d85 0x662eb8019012d)))) (q (q (q (w 0x25e0b682230ef9 0x114c2588505032d 0x26c011822101f6 0x13343a782190426) (w 0x58c1d0809708d2 0x114407180e10d86 0x6403a81ff0896 0x1d6244861a8047)) (q (w 0x6406482110046 0x37406780748047 0x6600c80c90046 0x1d52011c15f11cd) (w 0xfc43a940758462 0x26e3c4844c812f 0x76c32b87d70d21 0x1a7c01286ac815b))) (q (q (w 0x2bc05f83288163 0x30e1c1831e815f 0x146c0da83350e25 0x66c3f582af0552) (w 0x23c444c81a88193 0xe4411540fb8946 0x66e09e884282db 0x10cc21b83e91165)) (q (w 0x102c34e41af8666 0x73623f870e8397 0x140a0edc0db0769 0x4d411d42118322) (w 0x88e28387bc8433 0x1742115c3cb04dd 0x45c034423b8dca 0x3263f480c880d3)))))) (q (q (q (q (q (w 0x25404781c100fd 0x7061c587ec811f 0x90e12983a50ea5 0x9761a682610f4d) (w 0xa22130c4a71061 0x3e628587bf01f2 0x21120adc49102b5 0x223a131c53f0a0e)) (q (w 0x1dc3f642658536 0x12640de846284d3 0x1c36141bd89d6 0x4be29f812e84df) (w 0x1452154c4fb0d9d 0xda41f742c387b2 0x112c23e86fa85bf 0xc16059885a85cf))) (q (q (w 0xf8a199c3870b0d 0x1e6a07ac0f50802 0x202219ac39707fa 0x1f240fe434785aa) (w 0xaec15b81a30e12 0x141c2994349851e 0x1c0416c8164869b 0x13e436041658896)) (q (w 0xaa406d86ae86d3 0x4be1c5812e873b 0xe861b9811f0871 0x178c2e9871f09b1) (w 0xb8617083b8874b 0x10721dac9230a21 0x20ba1f1c3230656 0x1d1a1f7c4f10e7e)))) (q (q (q (w 0x2342175c36305d6 0x10ce2e58321046e 0x1d72228c5430445 0x10da22dc1970932) (w 0x32421c445d86c6 0x76624f81d88193 0xc2a0b2c47d02c9 0x4140ed430b8656)) (q (w 0x14d448784e4820b 0x103c40784c506fa 0x1b6425187d307fe 0x213c352445f8a02) (w 0xe2c240826888c3 0x404009887e84d3 0x641af4013833e 0x40620482e08033))) (q (q (w 0x1aba0cfc3f10e39 0x2cc36142e18552 0x13ec35540c5818a 0x122617d831688d3) (w 0x189c27d80db0d55 0x8a41af44978d96 0x127e07184c08453 0x51e11581470845)) (q (w 0x1f0c2248411000d 0x4fe2a3813f0f8a 0xc8c19582f7028d 0x1c0f98092828f) (w 0x4fc0a3822311fa 0xe2c2a387170796 0x4fe27d85de8127 0xe2c18d82690389))))) (q (q (q (q (w 0xb5c00180170646 0x5e0498487029a 0xa3c1118849000d 0x5e24b80170a8e) (w 0x1d42049c4fb0c61 0x151c14782231092 0xb1418b4147892e 0xf2c07180dd0c6a)) (q (w 0x125c0a384870716 0x3741924147802e 0x13ec352414d81c6 0xd7a115c26903e7) (w 0x13e41154269856a 0x125c00b8147029a 0x13e415c868a802f 0x18aa00bc017092e))) (q (q (w 0x13ec3514147873a 0xd7c15a8496829b 0xad6129872a8457 0x14aa16bc2430eb5) (w 0x9542bd42f78826 0x75c0e881ae84ab 0x10a409087f7055e 0x33c02986c28637)) (q (w 0x4221a5c0ed0696 0x1004003410987be 0x2014389439d8822 0x11261f4835c87bf) (w 0xfc412982d70afd 0x125e264853485af 0xb121d9c3970765 0x2252257c39d122e)))) (q (q (q (w 0x130e1c0837710f2 0x133633182570c61 0x1004137c00904dd 0x9ba27bc411122e) (w 0x13243a4400b8016 0x140e004889484df 0x101e203841b0015 0x105620184150015)) (q (w 0x108a1c0c3810015 0xc8c21f84470272 0x106442043238656 0x69e0d388b88837) (w 0x1392008c49d0021 0x2ec44545058ef2 0x194406d860e8a17 0xb641e4408b8116))) (q (q (w 0x12040e043c987a6 0x31e063835e8383 0xc2222ec42708b9 0xfa43b543098656) (w 0xf4405f81008a33 0x146e27c86988203 0xd7a138c27106bd 0x86c1af42138426)) (q (w 0x32e10280ca8437 0xd7a116c22d06bd 0x57c1af41ff83fe 0x58e0b1835e82bf) (w 0xd7a28ec7d506bd 0x81413e451f8f5e 0x9ce139835e84fb 0xd7a2a3c80d06bd))))))) (q (q (q (q (q (q (w 0x20ac1af45578dbe 0x9e610282788aff 0xd7a2c3c205105d 0x8d41af40b98172) (w 0x40e081835e846b 0xd7a2cfc20511e5 0x24cc1af45ab8b5e 0x6fe0df835e8b5f)) (q (w 0x1e9a2b2c2050ac9 0x81449745c1840a 0x2d605a835e8ba3 0xd7a0adc20502b5) (w 0x8c1af427b84f6 0x976102825c8047 0xfba0b2c20502c9 0x4141af43ef840a))) (q (q (w 0x2f605e835e820b 0xc22102c2050791 0x3ac2224309879a 0x1cd40ed40eb887e) (w 0xf260a2861c86bf 0x29c2ac4235846a 0x70c30e44458bba 0x147c1a445d58126)) (q (w 0x1752114c28f0452 0x1a542a182290f56 0x134c1e4871705c2 0x5ec3e383128453) (w 0x8a60b982288693 0x8d611482350ca1 0x8d43d5825f0125 0xb8434a82290ca2)))) (q (q (q (w 0x149c30e42298e2e 0x1aac08187ab0126 0x1c5c17083c90452 0x22c422941038d2a) (w 0x3f618580fc8453 0x8d614785430f71 0x88c005810103b5 0x40c1e88543046a)) (q (w 0x1ab435182a10e46 0x13ac40384668447 0x97e18186230992 0xe02181c72f0c5d) (w 0x158c042438186ee 0x86e0a7821a8793 0x20dc1c080290615 0x92412a4029888e))) (q (q (w 0x2fc2e8845284ab 0x2fe1d883b909e2 0x14ba185c12b1155 0x94154451f8a0e) (w 0xc8e1bb83228553 0x4a293c22f10e1 0x21c2a784490abe 0x78417982c1103a)) (q (w 0x1814020877f023e 0x4dc118834b01da 0x28c46486370c52 0x1bd42cc83f3014e) (w 0x16f404f80190ac6 0x1bdc35f85c50b76 0x2b41b684fd085e 0xfc433f86c50d96))))) (q (q (q (q (w 0xeec21683d70552 0x149c32b830d0746 0xae435f40138852 0x1ae2009c4fd0026) (w 0xaa2009c0130386 0x4c31b80ad8f56 0x4e27d86290b56 0x64413681090219)) (q (w 0x4c06d86ac8323 0x1294243844c8027 0xce411b426d85aa 0xbce12985151042) (w 0xce60f481410565 0x1296243889d063d 0x94c31882f70d5d 0x23a17bc24504a2))) (q (q (w 0x1b6c19583270726 0xc05b80d500de 0x67a002c135000a 0xae409f4135824a) (w 0x67e35686630d56 0x58422981b1004d 0xb142788027917e 0xc641ad82fb015e)) (q (w 0x13b442f81eb05b2 0xf40e240af87a6 0xc6418f847d072a 0x2bc0f583d305b2) (w 0x49c18140af90be 0x114c0a7873c8363 0x96c1fb839f0936 0x27c36786b90c6e)))) (q (q (q (w 0x2bc26184f105b2 0x10820e2c85f072e 0x1c142c04327867e 0x244c323811b0852) (w 0x6c21adc3f704b6 0x71424741b184b6 0xe5c05784c3064e 0xd0424a41c590be)) (q (w 0x211c37c81590ffa 0x2bc1cb84f105b2 0xd540b288a08727 0x2ec16985030ffa) (w 0xe5c05783d3038a 0xe4c1ca86ad10be 0x1e1aa8006838b 0xde41aa8165027d))) (q (q (w 0x2bc1ca833f0a06 0x5960e2885f072e 0x15621c9c1d30975 0x11f409f439f84b6) (w 0x7141ca8165040a 0xd041aa850282cb 0xb6424586f9063a 0x7ac1cb84f107a6)) (q (w 0x1a0e2c0af10be 0x13c418e858700d6 0xd0405f8214800f 0xe5c2768503082a) (w 0x2fe05f852880d7 0x13c401380d7058d 0x9e27680bf075e 0x1d2429b858f0de1)))))) (q (q (q (q (q (w 0x78426d85d90b22 0x195c35c86cb0c0a 0xdec013849b027e 0x121c23e806b06ae) (w 0x594286800708d6 0xe5427683d305b2 0x2bc261836103d6 0x1e0e2885f072e)) (q (w 0x14ba011c023117d 0x8c19380b90a92 0xcfc281837906ae 0x2bc26180070afe) (w 0x13b427a84f1072e 0x2a003c85f05b2 0xcd420488790d06 0x1b0c027881505b2))) (q (q (w 0xf4c00381ab10be 0xc6401c801a8047 0x9e23e88568037 0x13c01380d9027d) (w 0x6ac42f86c30073 0x1ae16c800707a6 0x13c245803d0639 0xf4c0d5885f0d86)) (q (w 0x1c1a057c2d9000e 0x191c1cf811b0852 0x2e635c86370d9e 0xf4c0d5885f123d) (w 0xd6c36740bf800e 0x18dc35c8361082a 0x9443d2866c82cb 0x174c1c98069048a)))) (q (q (q (w 0x17142df849b0ac2 0x1b142148435103a 0x191a034c12503c2 0x181428080690f2e) (w 0xd3c1bd877b06ae 0x1afc31b865702ca 0xc7423586b90d96 0x14742b38361017e)) (q (w 0x9c1f2872d013e 0x36403586ad009e 0x6ac42f86c30046 0x1c285881507a6) (w 0x1892034c0af05b2 0xe7c30285bb06e6 0xf9404f812d0036 0x50400d40bf809e))) (q (q (w 0x2fc05c83730c0a 0x105436781b10cda 0x1ae436586370cae 0x2bc034831905f6) (w 0x8c06c806b0d5a 0x147442f86c3009e 0x27c0d5850b05b2 0x20541f283d30e5a)) (q (w 0x13c162401b800e 0x1a02034c31f062e 0xf4c00381ab10be 0x2be45086ac80d7) (w 0x13c013831d05fe 0xb641e9848700d6 0xb641e980390036 0x1084030859e804f))))) (q (q (q (q (w 0xb1419682c9063a 0x1a419f838b004e 0x20540d5801b090e 0xf4c003851d0a16) (w 0x26a003c2d910be 0x6e210864f0946 0xe5c39680150ac9 0xcfc1c583790036)) (q (w 0x1c16c831d062e 0x13e43104027890e 0x187417e80070073 0x9e013800709f6) (w 0x17400a83ef0e59 0x13e4358401585b2 0x1ae003862880d3 0x1b340654027804e))) (q (q (w 0xec41dc84f10732 0x121c00382d9004e 0x14442a8008804f 0xe5c2c382c704da) (w 0xec42d8830509e2 0x146013848705b2 0x161c163837905a1 0x121c16c83990a06)) (q (w 0x241bc84888137 0x119c2cb86808013 0xe3c26e806302fe 0xc7418b8739089a) (w 0x1cb405982c50592 0x101400480070136 0x121c0138051082e 0x54252406385b2)))) (q (q (q (w 0x9c028840500c6 0xca200ac48705b2 0x13c428180090b5e 0x31c169872d0766) (w 0xb6400a80b5090e 0xec41c5801a804f 0xc9419482c7062e 0x5405a8487058a)) (q (w 0xca00dc02705b2 0x155a004c0090706 0x6a013c5af09e2 0x5401382d90012) (w 0x9c48f4009890e 0xb6400a80b5090e 0x6c018831c8037 0x2d40138009065a))) (q (q (w 0x2616c8487002a 0x13ac283826d0b41 0x129c0af8454802b 0x9e27d819e8037) (w 0x3ba019c019027d 0x14600483c7000e 0x1441d1830d0dc5 0x13f435640098012)) (q (w 0x18e24d822880a3 0x212204dc0310d85 0x67441040b38a7e 0xc4a05ac253055e) (w 0xdb439b40b990d6 0x31e0528780817f 0xea2065c163093d 0x13141e141258d1a)))))))) (q (q (q (q (q (q (q (w 0x724295415f9006 0x104c29d886110ea 0x596207871882c7 0x5fe348882d0d59) (w 0xed20cec2390115 0x73424f41ab91be 0xf2c1c641b18116 0x7261f28504838b)) (q (w 0x6be0d786d70cb1 0x22d20e6c47b0fd9 0xdc40f141eb896e 0x8162a2845e83c7) (w 0x1b442f385910191 0x3262f286fd0bba 0x4120c5c18b0115 0x134045421589f6))) (q (q (w 0x2541ac807e809b 0x5040c781f10422 0x61c045405380a6 0x1dc1aa84e6830f) (w 0x150411284bf007e 0x1eb42d0421188f6 0x12fc28f821f08f6 0x52114c0770a82)) (q (w 0x8a423d821105f2 0x12fc147853109d6 0x11cc35f40158a82 0x13e4314423988da) (w 0x1bac2bb42c58c42 0x33c06b800d0b4e 0xb2608282c4801b 0xb1416484fb0b55)))) (q (q (q (w 0x5360a686b8858b 0xb262ff84fb0c09 0xb4630481190c15 0x384169c7410c3d) (w 0x6416242d981b6 0x5962a28164858b 0x233c38985eb103d 0x552127c121049e)) (q (w 0x14fc21f42fb85ba 0xc16246808a85ff 0x2302097c3d5025d 0xf2c01443178a7e) (w 0xc6640c82a88053 0xbd218ec53f11f9 0x124446942f58926 0xe0018052863f))) (q (q (w 0xbaa029c06f1065 0x4f422142eb884e 0xc9e1298558864b 0x22a0f6c1ed0115) (w 0x55c04541ef83de 0x7960f2808a82af 0x22a0fbc1f70115 0x11fc04541f983f2)) (q (w 0xcb6245808a8653 0x22a19ac4830115 0x8bc045433f890a 0x79e0f3808a845f) (w 0x22a030c0610115 0x154045405980b2 0x8ce119808a80ab 0x22a0b5c16b0115))))) (q (q (q (q (w 0x574045415982b2 0x17602e808a82bb 0x22a0c1c1830115 0x62404541818302) (w 0x22e0c2808a8313 0x7f20b8c17302e1 0x5cc032418582e6 0x5ce1f4861680cb)) (q (w 0xa420fec16b08c9 0x17841064341833a 0x53c364420d8ea6 0x322106c6d1041a) (w 0xd442ee86d10586 0x3262f286fd0872 0x61e1198061030d 0x79e0f781e7032d))) (q (q (w 0x1b2c329836d04ed 0xfc447f41ef8d72 0x57416e890c84ef 0x5ac11787cc8587) (w 0x254017809086a3 0x246463820e805f 0x55c0c040958136 0xff420488768137)) (q (w 0x225c42041819076 0xd561188762841f 0x1e5200fc0a1003d 0x286194844b02ba) (w 0x30e16a84870185 0xb560b583350311 0x26a001c0710005 0x116c36181ed00b2)))) (q (q (q (w 0x5ac27984f50406 0x1c60ce835101ae 0x1edc231833f0fe5 0x65426584ef09e6) (w 0xd4406b816b031e 0x1ac2038c28f00e2 0x26e35b86650452 0x1ac200ac01500d1)) (q (w 0x63e35d84f90c9a 0x69428088450c89 0xa4c30a41a5926a 0xd5e15c83688453) (w 0xd6620783ff0015 0x1b9a1adc61110e6 0xcca137c26f06b2 0xf3418482ff0b86))) (q (q (w 0x31e063863885ff 0x36642e80d90d85 0x11ec26f40d181a2 0x6f63b681bc8613) (w 0xa32199c4bf0fda 0x586259816105c6 0x2c24f84cb08b6 0x125c29a84eb09da)) (q (w 0xa3614787bd08a2 0x8d404a81010015 0xf441188145019e 0xd34005410188a2) (w 0x8d2171c497046b 0xdf449242358166 0xe1c25684e4869b 0xc740b081c686f3)))))) (q (q (q (q (q (w 0x2cc00587cf01ba 0xe020b0c451051e 0xf3c223844307fa 0x9862438260838f) (w 0x5662588159089d 0x13602680590d85 0x16601c80db027d 0x24d20eac1d50641)) (q (w 0x35431f437b8a7a 0xe3e16587668707 0x63a1c9c3630d51 0xa120c7c6bb0a72) (w 0x36c01c418d831a 0x58c4418608850b 0x1f74255827f0c16 0x58e18e862b10ea))) (q (q (w 0xb821cfc27506b1 0xd642954205840a 0xd6629f86110956 0x2c0cb82410e4d) (w 0x18440b28359098e 0x8d20b2c87510c2 0xe6c07a42358a7e 0x72418b40f58a0e)) (q (w 0x3d4005837d098a 0x3d629f812b0616 0x692095c3f10741 0xd9c40f41c98cd6) (w 0x93c0ea82ae8483 0x134429182830502 0x179c2c888910482 0x179437e83e70ace)))) (q (q (q (w 0x184435a8710849f 0xc5e315853d0a72 0x212c360837b0c65 0x20f41cf862a86b3) (w 0x48412743678a7e 0x94c49a82e08737 0x1cd404843af848a 0xd4c1ef84da8123)) (q (w 0x57c005435391a2 0x20f41e584110802 0x4ac2fd415f8a7e 0x2452095c62b0c16) (w 0x81c1d443b183ee 0xb0c072891a8767 0x13ec08142c385ba 0x1c8416186c28207))) (q (q (w 0x18406780d701b6 0x99c30542c3865a 0x18ac1cd8501080e 0x156c16b884b0c12) (w 0x20fc31385e70bba 0x188c06d86190c4e 0x30422583291136 0x187a133c0590776)) (q (w 0x224133839b81b6 0x5641e0845a84cf 0xca4078889b0896 0xf4446415982d6) (w 0x112c19480f1007b 0x16413383b582d6 0x9be29d826e84cf 0x15422089210115))))) (q (q (q (q (w 0x4f424f83bf02ba 0x12bc2e988650bf6 0x20fc23986090bc6 0x18ac30c86270f56) (w 0x97c078815901b6 0xca423184b7060e 0x99c02c844b02d6 0xed402c40558112)) (q (w 0x5ac173405580aa 0x1bba045c05900aa 0x8cc0c381890342 0x3c60b5833f00c2) (w 0x154078808b01dd 0x3ec439405580b2 0x1640b588348117 0x79c16a405580aa))) (q (q (w 0x89c0678297009a 0xcd40b586d50466 0xe1c00540ef897e 0x211427583330c46) (w 0x60a07dc2630a7e 0x132c22d81ed02ae 0x13cc36183290daa 0xd4407180dd0a96)) (q (w 0x164147822f02d6 0x13cc0fe415780aa 0x5ac01e815986a2 0x164194835109e6) (w 0x7b40c4403d80aa 0x132c361845b00ba 0x13cc10186d50602 0x5ac1a881590a96)))) (q (q (q (w 0xf419f828f045e 0xf60ab805500b2 0xf601e801900b1 0xf6421583f503a9) (w 0x41c0b487ff0502 0x4841b684730cd2 0x41e06d807080ab 0xed20abc4290ee9)) (q (w 0x164078815981b6 0x5ae070863c81e3 0xf601e80f10c35 0x3c63ec82470b6d) (w 0x13fa0c1c68d0415 0x61e0908475049e 0x23a0c4c7210cc5 0x12c26041a1870a))) (q (q (w 0x36c310404b80ae 0x79e05183a883ab 0x135c46a849b05ed 0x21842ed84b704fe) (w 0xb320fec53b03be 0xf9427b88ff069e 0xa0439982c90a42 0x80e42c82530506)) (q (w 0x1c4c02281d302f9 0xe4c21285a3024a 0x222412582070ace 0x2fc1b681d90a2a) (w 0x1bd42f385710d7a 0x179437e85dd0da2 0x11d427f85e30ba6 0xbbc18940bf87e2))))))) (q (q (q (q (q (q (w 0xa62092c365008a 0x30406d803d030e 0x384305417d8776 0x5f40ecc0db03a7) (w 0x1bc07c808c82fb 0x3741a386c30016 0x5bc01b813b0096 0xb9c23e84c90996)) (q (w 0x182430c82fd0fde 0x61c05f812b0c26 0x179437e8059021e 0xeec060847509fe) (w 0x74c01e87ab0a1a 0x190201bc0db02fa 0xdc1cd404b81c2 0x9bc02c403781be))) (q (q (w 0x23606d862b006e 0x13dc0e281250c31 0xd4c0c182cd069e 0xa042ba82d10bf6) (w 0x1ccc2b383eb0506 0x16742e9865b0c5e 0x1dcc2c8855b0da2 0x179c2ee85e50bc6)) (q (w 0x77c087847509fe 0x1b440ad412b84a6 0xa8427f812b0bba 0x36c01e8475006e) (w 0x150c146408d811a 0x23401b80590112 0xe0a01bc0df03b2 0x1a8c0c486a7030e)))) (q (q (q (w 0x23601b803d09f6 0x4ae1f888290bb9 0x12640e783610749 0x1bc00180750f3a) (w 0x205c0ed87bf00fe 0x17fc23e889b05f2 0x18fc05f83a10d0e 0x1bf4353828f01aa)) (q (w 0x18c409b83f10bca 0x4ac331844b0f56 0x13ec23a84ff0d46 0x16404682e1007a) (w 0xdc27d861d006e 0x16442e981fc80b3 0x11d427f85e70bc6 0x13ec081866309f6))) (q (q (w 0x80c343408d807a 0xd4c1668183024a 0xfac14182810aea 0x1b442ce85d30cb6) (w 0x1dcc04985910ab6 0x179c2ee85e50bc6 0x19d423a84ff0f56 0xb8412981df0d4e)) (q (w 0x1640818663011a 0xe0c01b803d09f6 0x13ec30e803709f6 0xb1401b8469006e) (w 0x16600c8068806f 0x5e2032c065011d 0x35c0b380bd0436 0x2360ff822d044e))))) (q (q (q (q (w 0x2f601b80db0c35 0x160a05fc3f506d5 0x134201bc037017a 0x2f61f382df0dae) (w 0x1a4a081c46105c1 0x11e401b87d1109e 0xdec3604125807a 0x4ae27c803709c2)) (q (w 0x9fc0a387e7006d 0x56e06d862a8277 0xe0c30e416f8fce 0x190a0b7c16f02fb) (w 0x40c3c586c10fbe 0xdc01e846f024a 0x69436041038552 0xf423781250f16))) (q (q (w 0x60e01b84d30cd6 0x19ba0c3c1a5006d 0x134c335818706ae 0x36c1694187806e) (w 0x13fc2f38591055e 0x43e087813b04a6 0x94c09083f10edd 0x7163c58688834b)) (q (w 0x43c23784790d62 0x4ec01e81a5006e 0x43e09d81a5029a 0xfc416c82530edd) (w 0x13ec0be41a58276 0x12c0bec10f034a 0x12e0be814d021e 0x6423781050c41)))) (q (q (q (w 0xb12082c03d0776 0x9b4005404b8096 0x150409b8354821f 0x199c310863302fb) (w 0x25e04b85dc834b 0x6dc0bc82071111 0x25c12c824b031a 0x177437a85e70ae2)) (q (w 0x1e2c32f418d89fe 0x11e40d281d98326 0x1eac0c6846b08de 0xeec0608037007a) (w 0x7f61348036831b 0x4ec025818d0112 0x4ee00c86448113 0xdc2698089004d))) (q (q (w 0x5433240898096 0xdc0258089002b 0x22619b831e8097 0x1b443b383ed0a2d) (w 0xfe418f418d87e2 0x5320ffc5150a26 0xda2101c6890f16 0x14fc43a8535097e)) (q (w 0x12c13f8207806e 0x5b416589388437 0x1864304827b05da 0xf342b381ab0c42) (w 0x95c1f2843f107a 0xc7c0ff85111042 0xcc426982810506 0x16742ee86d1070e)))))) (q (q (q (q (q (w 0x14520d5c4ff0bca 0x179c2c882af0f52 0x18b2113c5dd0da2 0x3ac3a5819b0262) (w 0x8dc28883e5107a 0x84c0a585690b96 0x5e40bd814f001e 0x95c1248287036e)) (q (w 0x6ac113824504a6 0x179c2ee85710da2 0x30401e84d309fe 0x13ac3ed821b09f6) (w 0xcc429a84bf09de 0x14cc283800b070e 0x12c13f80b30a7e 0x134c0ff400f806e))) (q (q (w 0x13fc2ee86d1006e 0x1872075c2830502 0x3ac1228253011a 0x179c2b884fb04fe) (w 0x89a046c03d09fe 0x8d41858387099a 0x9fc27f808d0c7e 0x12c01b853f09f6)) (q (w 0x12040de408d8542 0x14fc25f86f30382 0x3c04640eb8716 0x12fc142400f8436) (w 0x67c13f853f0a6a 0x3c27d803709a6 0x141c087400f8096 0x3ec29987d109d6)))) (q (q (q (w 0xdc059853f007a 0x3ac343408d88d6 0x11bc23c808d03e6 0xc72046c037007a) (w 0x13ec046800f0332 0x3e01b827f0096 0xab4025c12102dd 0xb12059c037031e)) (q (w 0xa9c05980eb84a6 0x3c27f85e70b22 0x126c3a140b389f6 0x1b44288847b106a) (w 0x13fc2f385dd0ae2 0x20441f88037007a 0x199427c8667097e 0x43e0598187006e))) (q (q (w 0x1eac098c4f90349 0x43c0fe80370c2a 0xda059c0b3030e 0xda087c7ab0262) (w 0x16441538245126a 0x192400784ff0bce 0x179c2c882ad0242 0xdc0c7800f09fe)) (q (w 0xa3c33741318166 0x52c26981c88297 0x4c60598131006e 0x179c2c880eb054d) (w 0xecc0bc40eb89fe 0x191441a809702ce 0x179c2b883f1006e 0xf427f85dd0dea))))) (q (q (q (q (w 0x52e02282be812f 0x4ea04bc28f012d 0x3ac00a8097051e 0x2cc00780370262) (w 0x181c1a28162802b 0x9140b2864910a2 0xdc1038725054e 0xb1401e8015001e)) (q (w 0x5401b84fb040a 0x191204bc00f01d6 0x58429f8535097e 0x25c0cf80b3806e) (w 0xdc00a84fb09a6 0x4c6147864481d7 0x4c409dc47b01f5 0x25c3224131806e))) (q (q (w 0x67c09d80eb051e 0x13ec01b84d3012e 0x94c20f4015802a 0x914381409785ae) (w 0x1b040958121126a 0x3c01b80970206 0xf400a846f0d62 0x492075c015020a)) (q (w 0x62081c0370f16 0x40c0e28105812e 0x5423c800f01d6 0xd62075c037007a) (w 0xe3c3604097812e 0x17c404b81bf0036 0x190c09082ad0b12 0x3c01b87d10d62)))) (q (q (q (w 0xf400a846f08d6 0x1e2c04586928037 0xf423c8037012f 0x6c0e281050207) (w 0xdc075829d0536 0xf400a8479001e 0xb5c0d482e08037 0x13ec10486a3029e)) (q (w 0xebc15385890be2 0x4fc00c800f006e 0x1eac0d2400f8036 0x199c147822b0306) (w 0x11ac01b84d303b2 0x9c01e847908de 0x3c00dc03709a6 0x15c2d2400f802a))) (q (q (w 0x37406c86c30292 0xa400b829d01c6 0x7cc3e8815f0796 0xf423c846f09a6) (w 0x13ec04680370a7e 0x200200bc00f002a 0x3ec13186870702 0x11e42358017097e)) (q (w 0x23401b853f007a 0x3e007801509f6 0x5631c80db062d 0x179c2ad884b0fce) (w 0x3c405e816e802f 0x1bf427d80c1006e 0xf427f85670bca 0xdc3f38368804f)))))))))) (q (q (q (q (q (w 0x1d9c3f580888053 0x15e36883f104ee 0x75c0e884d300d2 0x3c2034c4ff0bba) (w 0x179437e8121017a 0x1922044c4ff0ace 0x23614e862d06f6 0x16dc12289350029)) (q (w 0x212c13f808d0242 0xdc034818f0052 0x13fc2f3855b001e 0x151c0a34015807a) (w 0x5401b80290536 0xdd41b184328053 0x63415287570872 0x12842bd85730b8e))) (q (q (w 0x1e0c1f887eb0af2 0x1bf402c86d10dea 0x75c27f85dd0bca 0x77401b84d303a2) (w 0x54014800f007a 0x145200ac4fb0182 0x7f432240298496 0x177c00a8187021e)) (q (w 0xc7c288401589f6 0xfc436888a70fd6 0x11bc0ea813e80b3 0x5a00ac03d002a) (w 0x12c013401784fe 0x6400b80890c92 0xdc04b878b0116 0x13fc27d80c1002a)))) (q (q (q (w 0x13a41704017807a 0xdc23d8017004f 0xdc0c3818f002a 0x13fc02c85dc802f) (w 0x2a025c1d103ae 0xcf202cc507057a 0x126402c800b094e 0x64c44d87f90a0e)) (q (w 0x12fc23d821f0a1a 0xdc00781cf002a 0xc3c212814a80b3 0xe4c1b0842f0626) (w 0xa74253863b09c6 0x16414d819303b2 0x1bd42ce86fd03ce 0x73c27f85dd0bca))) (q (q (w 0x67c06083f1097e 0xf400780170096 0xba423d84fb09a6 0x6401b8015044a) (w 0x23ac000404b802a 0x90c1888175008a 0x94c22283270146 0x89400c81c505d2)) (q (w 0x134c04d86b30cf2 0x179c2ad85dd08ae 0x5c00785e50b3a 0x1a8c00a803709fe) (w 0x601e84fb0096 0x11ac01b8103004d 0x9e0008015002f 0x5400c83f10569))))) (q (q (q (w 0xf4007800102ee 0x80c000801b004e 0xf400a800108f2 0xbfc3154001806e) (w 0x13dc063401590e6 0xd3400a83e5073e 0xc74007853f039e 0xd9a00ac001006e)) (q (w 0x401b801501a2 0xdc1398146802b 0x13fc00a85dc8037 0x401b813b0036) (w 0x427d8037040a 0x5c1ad86c0802b 0xdc01e801508de 0xe7403240158002))) (q (w 0x5b407a8073005e 0x18cc1a28391027a 0x73c1a684f90c02 0x3c0ee80370a7e) (w 0x427f85dd0da2 0x98400a87ab007a 0x14fc00781cf063a 0xbc001006e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123159530381397),(1,7121222422059109458053),(2,4868332968512300235693847414374533),(3,14295834777),(4,16174981321),(5,14631420108),(6,1013394037656944668),(7,116556353413168),(8,54504919637412299927881258994663759942),(9,7121132329171277127711),(10,116556555034709),(11,569517405656043692759808745525),(12,1892404),(15,20771337599837721755893946054090997764),(17,123709353959577),(18,16979255381),(20,1711436584052023349),(21,6653437518339196800118881595760708),(23,7674638256168252833927),(25,14362288180),(27,16107864185),(28,15436284025),(30,14228070440),(31,1085494518152282312),(36,7895895594564756512854),(38,84122438541352),(40,14362280039),(41,547233879785268492816664821893),(42,20771641885507841357956162095315124255),(43,8458074323586069912256351123652652),(46,110510113595432),(48,110511187370024),(49,8117526766915979214957),(53,14295834744),(56,1040449174620020776),(58,869298093987987609),(59,132506654875825),(71,515045321926098099812703469702),(72,65289410679057909577621640),(73,117658214146076),(74,7969822190145161543812),(76,8117288054694178087052),(78,117661972979867),(80,127007888285736),(84,279803768797938281253037219872),(85,707149264137011320),(86,47834460495901),(87,15436791928),(88,139102583947384),(89,8302003223650167103552),(90,114859759342582636816474144),(92,11843278113668143300616),(95,12987070839973862809632),(96,876630),(97,1085486271211053192),(98,117108525670534),(100,7646777934906457516293054781685792),(101,14429757492),(111,16107888752),(119,132506654548008),(123,9224362942036186472595),(124,986394433817002141),(125,1085495069049102551),(126,77380107928421827247038610),(128,123709353894041),(131,127006546272296),(132,4482878044082744748514611005898892),(148,36573843402994766131306513),(151,1085491218744598681),(152,8302003223650234212416),(153,1013428676367474808),(154,37782510914157413711192081),(157,132506655138007),(159,15436791929),(166,15034138720),(168,1387177408263987241),(170,534852666298923245296348700805),(171,12987016787981569875985),(172,127007016034344),(173,16913195132),(174,11074052136),(180,4464580493531446640672),(181,118211727753246),(184,1035923583015108649),(185,12987070831177366765599),(190,132504104444057),(191,12618536826696807276638),(192,68010047306144916780023941),(194,8855234388183684874281),(196,139102582915136),(197,8560118009300698333224),(200,477897147109524877472645136524),(203,12483674284),(206,106115288473640),(207,117655261069376),(208,4178683994522777218633010605260934),(211,1044942877569163397),(215,3925101313739088668212658934113614508121653279),(216,127008023158824),(225,123708011421849),(227,1153045213960806560),(229,1139534415615606868),(230,1085494518890496176),(233,14429650974),(234,15436800102),(237,10268737622),(241,111225344855152481691770897),(242,106114751782952),(245,111229993457177056246308912),(246,106114751766568),(247,500937685811321084694425352213793478287401),(251,106114751537192),(252,132504104607784),(253,72845455346594921403482248),(255,940872212921205477553551556652),(262,8458527444099114428100972563103797),(263,7969952819826344042629),(264,1085494518152233153),(266,10268647476),(267,117658348363806),(268,8117414155484079988869),(273,963876433397809238),(276,132506654875807),(281,12416393256),(284,126451421356105),(285,1139498674708807752),(287,117661166936136),(288,12987016787981033013279),(294,1711436584052023325),(298,15089999660526313381934),(302,5111761502976050173704969630416949),(304,9445818456958035165357),(305,132506655138011),(306,102816686637222),(309,3383639),(312,103915459944500),(314,139104395993295),(316,1135012671898640437),(318,1135011021691519029),(322,15436800121),(324,1126006022332702874),(325,12953575596),(328,9445602261634255134873),(330,1302648),(335,9335025397028341039305),(340,8322211925),(341,12580972226334580670496),(348,16175128769),(352,262470492369558262365773406226),(353,8855473093808751845416),(354,52),(355,116008275722372),(356,14362476560),(359,1711498158917820469),(361,1008893188150665249),(369,140752992174270),(373,31435650370187261385113608),(377,114861382656086962585641004),(378,4095636594410358423596),(380,1044962122311262409),(381,65289632116546338221596805),(385,34154552751087973879250964),(386,132506789158952),(388,9445818464106874413261),(394,8117540287059971874949),(396,12986944728738264948768),(397,3925366737142386083887481578132847604015636511),(398,16175079596),(399,4132561606655657492524),(400,15053020595190753755202),(401,633901470742758149637294071961),(402,9445746396616224645265),(404,15638257704),(406,15638011944),(407,119860593524856),(409,77380513806356338425209040),(412,58337681405931764069900433),(416,9445602257234933522472),(417,4868332964281059952614886513688712),(420,446499651663900788226638423720145010892808),(421,7969822190145161560209),(430,4612122919274464018492),(431,65289410679057909577621590),(436,138553901154425),(444,77380144857960215316136109),(448,123709689569481),(449,117658012532766),(454,8302025743848065704081),(461,15034146912),(466,113950482726461713079205936),(472,58337681405931762861875240),(474,127007955943464),(484,130869171668525777130995720),(493,1932095923363209242),(496,111225344864155832655675433),(497,1135030266232471759),(501,1711436583985127484),(505,3579091735397427044381),(525,9335025395928023670917),(548,4612122919274396909628),(557,124258908225708),(558,12986944724889437282336),(586,1135039063399170220),(588,16845750444),(591,1761412),(596,139104395894989),(602,14352044320389790793794),(606,14499618272979467206722),(616,14942340130748496445506),(618,7464832940408710983637451789680681),(635,123709890871453),(652,4612122919274396745760),(653,126458065264724),(656,1013430875927552145),(658,17181941823),(662,1157556511042060466),(678,3481897),(679,1787965337157812228),(680,563000535318700052),(681,3481873),(682,9445818456958035034265),(684,229252201357332),(685,3547445),(689,3547409),(691,67),(693,3252551),(694,3449129),(695,176480005619772),(696,3547433),(702,34155954870293305093595168),(705,117661972242516),(706,4178612185840249384178319526789254),(712,3547457),(713,309519165960660268824102510624),(714,11990861078954968186946),(717,3481929),(718,3514697),(721,14610298737421724516418),(724,3136239255646682480669),(725,10268639284),(726,3449173),(728,990910679572783237),(730,10268737656),(731,4464580475937247166496),(736,5111711971772292256281481385705525),(743,2398346974700163596320),(745,3481969),(756,106115355779217),(760,3416373),(769,99136086636478846428848196),(774,14905446628855839596585),(776,16980517071),(778,132506654875838),(791,11806425149670160670752),(805,9445818456959041609873),(809,139104060407996),(810,16980517095),(814,990910129816895621),(825,8302007723402242293917),(827,869296994543140880),(830,279807698175895012607363776544),(839,1080973869852729385),(865,9798992004),(867,132506655137951),(872,3416445),(873,4612122919273994256444),(875,12986944720490987782175),(877,544759509646406076895413289100),(878,139104060448981),(880,977365239832674376),(883,17181941980),(884,833250051756654632),(885,1013427027301343385),(886,1013430876934512793),(890,3416405),(894,3514721),(895,29319919527907518755242016),(901,1139532216055480440),(902,70125999545371894375547016),(905,262470492037476332793191841836),(906,8892199939422968602777),(912,2072769),(916,75564874335441879278280861),(920,208922041360444),(921,11806208974137992667153),(922,65289410679057909577621637),(930,257520848090832965900827885576),(931,257520848090832965900962103304),(940,905307647540011128),(944,1531277205324603421),(946,29319919527907518889558048),(948,990910679573217301),(949,4612122919274463854624),(952,4612172442924828983328),(954,12987016787982039638033),(955,89464347903048400192700433),(959,99136086609449551411879953),(963,4612194975767178092576),(965,132506655056073),(966,139104395894941),(971,16779165855),(972,62870636653085369849487502),(975,563000536660877341),(976,37782510954696408232853535),(977,37782510954696407897071645),(985,9445602263833815285905),(986,66497856833787026402869393),(989,206716306792489),(991,106115557081245),(1004,4464580475937247068192),(1008,127008023158985),(1010,563003286044024861),(1013,1711436584052072507),(1016,1085494518957662409),(1019,11806479192865621934111),(1023,4464580475937112850464),(1029,12987070831176427577376),(1032,15973769406),(1033,2150158270771006118245676664365097),(1037,12987070831177568362525),(1043,4464621008333759127584),(1052,137454457340082),(1058,140754267545831),(1062,72846340934460285912645768),(1063,139104396042430),(1065,118761685926023),(1068,96718677764131257546350633),(1078,111225344864159681416273961),(1079,11806353092076257116189),(1081,16980517084),(1085,140754468847788),(1091,1535760461839237140),(1097,1130524467044843668),(1101,15571148975),(1103,15436021847),(1104,1884247),(1106,1040450275608510671),(1114,111225344864159682557190192),(1115,12953256060),(1116,1062977068563013765),(1122,99135754568056224505733137),(1130,11806425149670295044137),(1131,1711436585125765173),(1137,32040297616812779986280454),(1141,1387177408666705956),(1146,111225344855152482161532969),(1150,17181843628),(1154,17181425775),(1156,111229993457177054635630609),(1158,623994323909180582197724250245),(1159,12819341489),(1161,87421443145848),(1171,10268639262),(1174,139104396091623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2513570,get4 s2513570 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2513570 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x9c40d980730bf5 0x93412b81fe8037 0x129c00d860907f6 0x75c0e884d30196) (w 0x177436880db063a 0x5401e81dd09fe 0xdc00781cf0002 0x4ec0004015802e)) (q (w 0xc7200ac015006e 0x11e407d868b04c2 0xf400a846b08de 0x429f800f039e) (w 0x73409f8015806e 0x541648391039e 0x4007803d03ba 0x4c4059400f806e))) (q (q (w 0x3c27d84d3033e 0x146c000c0370002 0x5ac14081ae801f 0x1fc428a868507ea) (w 0x1ffc13f81d11022 0x19c434d80b50b6e 0x94c2ee86d1097e 0x179437e86550d42)) (q (w 0x164434b8037001e 0x401e84ff0bce 0x18f406a861a802b 0x434b80150242) (w 0x400786950032 0x243c295401589f6 0x21ec0e5800b06f2 0x14fc13a884f125a)))) (q (q (q (w 0x139200bc263097e 0x12fc47e81f5059e 0x6e184800a8033 0x1ccc2fe83910031) (w 0x179c2c8853f04a6 0xf427f85dd0da2 0x5c35086c70c7a 0x401b8015001e)) (q (w 0x1e2c2c14015858a 0x1a6423c8685006e 0x401e801508de 0x14fc131801a802b) (w 0xae43304017897e 0xdc0078001002a 0xa8c0f585348003 0xe5414f400f84fe))) (q (q (w 0x100c0054015878e 0x66254861110e6 0x95c40d83f70191 0xd0a00dc5e50dfa) (w 0x62a013c0350062 0xd602e832d02ba 0x74a00dc1270035 0xeec060825300aa)) (q (w 0x187c30986270ace 0x40d88284806f 0x9fc16987d8807b 0x21b425b85370f2e) (w 0x184c280836d03be 0x178c2e9862b0c32 0x1a3c01e80db09fe 0x37c06d88b7007a))))) (q (q (q (q (w 0x1f8400a8368808b 0x11430f40158002 0x186200ac0db002a 0xde06d8015006e) (w 0xb2c287844b0419 0x15ac2e6802b09aa 0x5cc12085a3097a 0x156c2ee80bf02d2)) (q (w 0x179437e859d0bce 0xdb427f85e30ba6 0x654084402b88ae 0xb94106845b048a) (w 0x17741ca844b0cba 0x1bc0c885e70ab6 0x38c24f80dd018a 0x46c08f86090bf6))) (q (q (w 0xe54305802b022a 0x13fc2b383bb0182 0x36c30c803d0d1e 0xdc07082850002) (w 0x5606d8627002a 0x36c00a87e10071 0x56a00ac39b0002 0xae00080150032)) (q (w 0x1fdc40588130ffd 0x182c16986d702e6 0x30430980e104a6 0x11e401585670776) (w 0x179437e85e70b22 0x186406d803d0f76 0x185401c402b81b6 0x36c00a802b051e)))) (q (q (q (w 0xe6c00080150012 0xa0c12a4015858a 0x134430687ff055a 0x5cc3fb86d70642) (w 0x202c2f3859108f2 0xae3dd85e50dfa 0x36c0ea88a50301 0xe5442980dd0d86)) (q (w 0x115c1424037878a 0x560008015006e 0xde09b819d0565 0xe611c806b0d21) (w 0x9142df85d303dd 0x11dc21680a9086e 0x2a01ec6cb06da 0xcba005c37f0712))) (q (q (w 0x224c29b404581f2 0xd22025c4b70596 0x21ca02ac54d0b36 0x1b3a02cc6110e16) (w 0x69c24a40198032 0xd6196803508aa 0x18a202ec79f0d3d 0x15041a0406581b6)) (q (w 0x27c2ac406983f2 0x7600e85c08113 0x22e33687210d9d 0x142046c36d06b9) (w 0x102c373409780ca 0x194057409b8a76 0x2be1188628813f 0x28448940b38cda)))))) (q (q (q (q (q (w 0x1ab421486470c52 0x33402640a180ca 0x28404f40b58c52 0x4d40fb86048143) (w 0x2ac01086370316 0x2d4076891301a6 0x1a7c1eb809f0652 0x4b4348836d085a)) (q (w 0x1ab421486470c52 0x1ba436580a100ca 0x86336808b0c52 0x136400884b90b29) (w 0x133c013401189b6 0xedc1cc82c70a6e 0x2ec01b87bf1126 0x1ed414540278c52))) (q (q (w 0x1401340378562 0x2041a08605006e 0x18dc05d8011039e 0x1041f283f507ee) (w 0x180c189842f0596 0x9ac2cd85d30b72 0xbc40bf81150b66 0x19fc35f80390afa)) (q (w 0x10b422486290d8a 0x1ab4365869106da 0x18a408383a300ca 0x44369869e8023) (w 0x19b4348836d0042 0xb0a008c6cb0116 0x19b4032801100e2 0x7e438a40118c52)))) (q (q (q (w 0x6b414540218c52 0x5043d981fb0576 0x10c41b0836f0c0a 0x1afc0bf826b0b72) (w 0x150434881f90422 0x9c067804c804f 0x10a431483f70236 0x19435680210c8e)) (q (w 0x8403486368043 0x29444340218c52 0x18dc035869f0ec2 0xc140c5814f00d2) (w 0x440fc802100c2 0x22c33686290dd2 0x1d14025867c8023 0x181402381e1023e))) (q (q (w 0xdb414785b5000a 0xfc434f80bb08ee 0xf941fb86370c52 0x1a442168429011a) (w 0x191c03286ad0d96 0x1b0c07483148043 0x1a7c01080cf0062 0x10a404683e507e2)) (q (w 0x18a434882950c8e 0x1b2c008808b0cda 0x112010c0650d5a 0x226c0478197070a) (w 0x27c225847d05f2 0x16d406b806f0006 0x18dc08a811f0c0a 0x1a7c1f883f30ed6))))) (q (q (q (q (w 0x1ab4214862900d6 0x262013c64700ca 0x21c05d813700ce 0xfdc2b1869f0c6e) (w 0x1dac2e283e507e2 0x47c1b984290eea 0x13c30286c303c2 0x9c020805f00b6)) (q (w 0x1b2c01082950c8e 0x19b431480650d5a 0x1afa008c0110116 0x8a444f40218422) (w 0x1e8a013c0650d5a 0x1dc148863707ee 0x18a42a080970d7e 0x9c3238429015e))) (q (q (w 0x22c00880650d5a 0x11c43a340118cda 0x3cc144402785e2 0x7940f68499032e) (w 0x4dc12282930566 0x44045825b0c6e 0xc631486e90cda 0x1afc302811f0af9)) (q (w 0x10a414780710762 0x18a437480310c8e 0x18dc34882450cda 0x1b2c008808b04b6) (w 0x249a018c0650d5a 0x19435680378852 0x6ec1e440398c52 0x9c33e85c505ea)))) (q (q (q (w 0x191c08f815705d6 0xdb4356804701aa 0x9e365869108ee 0xd2c34f83ad1071) (w 0x2ac0b882190026 0x1ca401d85b50c8e 0x7c428482650402 0x9c30286770672)) (q (w 0xe41478075039e 0x91403280310166 0x4dc12c824b0d22 0x44045825b0c6e) (w 0x82009c6290cda 0x19b40328013012e 0x1ab403888a08027 0x86314866d00ca))) (q (q (w 0x612013c7350129 0x11f424d889b1172 0xb2c45085b50a22 0x16ec37a86d1074e) (w 0x1b2c314860502ae 0xc61f880650d5a 0x1bc1f181a10839 0x3e42da80d70432)) (q (w 0x1d6401883390bd2 0x1d401383d30dc2 0x8411880cf051e 0x143412d8637026e) (w 0x18a414a86470116 0x44122866d085a 0x18da009c013061a 0x4c045825b02fa))))))) (q (q (q (q (q (q (w 0x46314866d0022 0x19402883b50d7d 0x8607788a08027 0x1a7c00c84290fc9) (w 0x4c05480ad0d96 0x94414a86470852 0x1ab43488011024e 0x484493401980ca)) (q (w 0x106401b803d004f 0x1ab434886290162 0x4c00c863700ca 0x24141f040318022) (w 0x163432385d3053a 0x1a44054862f0852 0x1524129802703be 0x1b2c00980310d9e))) (q (q (w 0x1ab400882a10c52 0x84018c42d00ca 0xee03286ad0c52 0x54428981d1063d) (w 0x156c36887f7055e 0x94c2e285bb0b22 0x17240a882f2807b 0x162426885f10da2)) (q (w 0xfd401e831b08ba 0x94c21485190ed6 0x1b3c01d82950c8e 0x44362867f0f1a) (w 0x18dc03286ad0d22 0x6601884d30032 0x15a010c0210c51 0x1bfc2dd81b503ae)))) (q (q (q (w 0x94c1f883190eca 0x1a7c01d80370552 0x1ab400886290032 0x9c01884d300ca) (w 0x6603580110c52 0xaa412983f10f41 0xe400c869f124e 0x19435680110c52)) (q (w 0x6620584428023 0x4a013c0230d3d 0x18a400886b90046 0xde13f82aa8063) (w 0xb740ae870d0069 0xc405885b5065a 0x19400983d500c2 0x18a411980110d72))) (q (q (w 0x4e03286ad0042 0x1b3c105801f0a29 0x54c24d833b0dba 0x78c043807900fa) (w 0x11c1b880850eee 0x17c40ef84770d8a 0x162c2b685890da2 0x18bc2c685d30aa6)) (q (w 0x4c00886b90232 0x14ec00c401f84a2 0xe5c3b4820a8033 0x16242f884410016) (w 0x50c12881190c5e 0xa54323801f0c0a 0x1b2c1e886910c6e 0x1ae431481010cda))))) (q (q (q (q (w 0x1cc434f80130022 0x18140a180190d9e 0x18bc2c486d1003e 0x94414a86470232) (w 0x1b2c34880130c6e 0x18a4080866d07a2 0x2e34f80110d72 0x3fc20685b10019)) (q (w 0x18a434f83d10016 0x152005c0110d72 0x2e4399400d9212 0x6623b804706e2) (w 0x1ccc2c685d30019 0x77c23b804706e2 0x1e64017807e801b 0x170413c81a300e6))) (q (q (w 0x3f4195843d021a 0x1bc08586db047a 0xbc400c86050432 0x4c03286ad0d7e) (w 0x4435c81390d96 0x66323866d0c52 0x170419581a30b09 0x86403782790db6)) (q (w 0x64225800d0c0a 0x33c06b80e501d2 0x94c09c80250b6a 0x2b431b81c30cda) (w 0x18a400886b90d22 0x1ab400582a90d96 0xa54323801300ca 0x9fc2b788d48033)))) (q (q (q (w 0x104421d809f05c6 0x94c365801907ca 0x2b431b81c30cda 0x18a400886b90026) (w 0x194356800b0552 0x141c29685368033 0x1b6c110821d013a 0x2dc037834b0216)) (q (w 0xe8c19285b5019e 0x3430280190272 0xa54323809f0896 0x70c33682a904a6) (w 0x2c31480ad0c6e 0x1a4436580650d5a 0x3600980110d72 0x44c1ed82c10779))) (q (q (w 0x18bc46a83a70222 0x17d42c8826b0b5a 0x14542fb85ed0be6 0x341f285510146) (w 0x19b412982950c8e 0xaa405686370386 0x1ab436286cb0016 0x1ae4009862900ca)) (q (w 0x2c2005c6910022 0x11ec199400d80b2 0x14fc00cc37d108a 0x4435c800b013e) (w 0x2c00886b9002e 0x8c058400b813e 0x2c420d85b4802f 0x2c1ea80650d9e)))))) (q (q (q (q (q (w 0x7e00886b90c52 0x48c010c5a9004d 0x2c1ea81330cda 0x78400886b90c52) (w 0x1ae2012c0130d96 0x8435c4017802e 0x7840128647022e 0x4400580130d96)) (q (w 0x68c0c240218c52 0x8c415d82b704fa 0x19b40a2828f0a86 0x19430280170042) (w 0x4c00886b90c52 0x17200bc6370016 0x18dc29083e50046 0x5c0a1823b0d9e))) (q (q (w 0x44005830d0d72 0xc8c27b40178c52 0x150c0e383d50dda 0x2242c440218272) (w 0x7c30282530e66 0xa5432380130cda 0xc3409c823b0042 0x2c00886b9002e)) (q (w 0x22e400e40258c52 0x12dc26c846b121a 0x16d411082dd0a6e 0x1d64048802504ba) (w 0xe041bb850701ee 0x1b2c0f0844106c2 0x94c399858d0ba6 0x4c336801f0c0a)))) (q (q (q (w 0x8ec01082950c8e 0x5c09c8673061a 0x4435c862907aa 0x10c041401d8016) (w 0x15742a7807b00da 0x127425a85a30e26 0x1fac1a780a3014e 0x13dc18185930f0e)) (q (w 0x4740f080ff07ca 0x1b441f5858d0aa6 0x7412987330b12 0x19fc30282950c8e) (w 0x19b4011869f0d8a 0x1b2c186823b0042 0x4c00b8139003e 0x2c31480110d72))) (q (q (w 0x13dc17d85b4803b 0x5c00e838d07aa 0x1ae4314800b07aa 0xdc29940178022) (w 0x29416583dd0756 0x30c34f884d0846 0x18dc1288009090e 0xe2c29f843f07ca)) (q (w 0x18a400583d5002e 0x3408b80110d72 0x4c0a2866d03ba 0x19431b812f0c8e) (w 0x1ae4314800b002e 0x155431480e70022 0x18a400580170a7e 0x1812004c0110d72))))) (q (q (q (q (w 0x2c1ea80090c96 0x1ae400b853f0c52 0x4e42aa40098022 0x2c00b853f0012) (w 0x2631480110d72 0x5430e400b802a 0xe8c000400d8012 0x14fc00c803e8023)) (q (w 0xf940a780628027 0x156c01488eb11ae 0x5e2ee86d10bce 0x3600484fb0019) (w 0x4006800702b2 0x66004813f0012 0x21ba002c0530009 0x1e3431882510a4a))) (q (q (w 0x6200ec6630a72 0x2200cc009002a 0x7200fc00b042e 0x1c8427f85e70b22) (w 0x1a5435780090d56 0x7a00ec00b029a 0x914317812101aa 0xdb447a849b0ca6)) (q (w 0x164420c80070d0e 0x13fc2f185d30bce 0x2400c86af0312 0x24c006800b029a) (w 0x74004800b0d2a 0x49c1288826803f 0x53400e8189003e 0x2c35780090032)))) (q (q (q (w 0x2c35786950136 0x62008c0090022 0x4412980090252 0x159c0158686803b) (w 0x2c35380090032 0x554107401f8242 0x861e981db05b6 0x17fc010801f0705)) (q (w 0x2c0088631003a 0x760048001001a 0x67a00fc00b033d 0xf4c1af401d803a) (w 0x532010c1370462 0x216200ec00b003a 0x178c2c885d3001e 0x1a1c27f88270bce))) (q (q (w 0xa841298549000e 0x4428680090032 0x134c006800b029a 0x12641d2400f803a) (w 0xc00281cf03d2 0xa3c02480d503b6 0x2427f84d3019e 0x534010868706da)) (q (w 0x238a001c00d0016 0x11640dc802d002e 0x1dfc45a817b0596 0x17fc0f08047118a) (w 0x16742e981510006 0x17942f185710ab6 0x8434384ff0bce 0x6405d800f0cc6)))))))) (q (q (q (w 0x18c400886a70012 0x74006800b029a 0x76a001c0090002 0x18c4375800585ca) (w 0x4005800d0006 0x6c27f40038012 0xc00880090ace 0x24009813e801f)) (q (w 0x3c0a680070016 0x3e00586ab001a 0x53c24d800508a5 0x1600685cf0ee2) (w 0x112c00281190705 0x2400781df027e 0x96c0058019001a 0xe0a002c0110006))) (q (q (w 0x1a1c1b681690236 0x88c1fb801f000e 0x2400680050cc6 0x400880030016) (w 0xe00484fb0012 0x2c0068007047d 0x64004800308f2 0x854000c0090002)) (q (w 0xc00085aa8007 0x5400080328007 0x400186288003 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h59 h64 h75 h81 h91 h111 h114 h122 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2513570 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 (R u91 Z1274 91) 121),Z2359,Z3911⟩,⟨Z370,Z1556,Z2679,(R Z4098 u124 124)⟩,⟨Z688,Z1801,(R u127 (R u121 Z3132 121) 127),Z688⟩,⟨Z1036,Z2048,Z3569,Z1036⟩⟩,⟨⟨(R u65 Z69 65),(R u91 (R u75 Z1373 75) 91),Z2379,(R Z3933 u12 12)⟩,⟨Z465,Z1606,(R Z2776 u50 50),Z4122⟩,⟨Z787,(R u37 (R Z1888 u5 5) 37),Z3198,Z787⟩,⟨(R u85 Z1103 85),Z2112,Z3663,(R u85 Z1103 85)⟩⟩,⟨⟨Z141,(R u85 Z1487 85),(R Z2483 u111 111),Z3972⟩,⟨Z501,(R u37 (R u1 Z1672 1) 37),Z2838,Z4152⟩,⟨Z820,(R u101 Z1934 101),(R u127 Z3299 127),Z820⟩,⟨(R u85 Z1158 85),(R u75 Z2211 75),Z3762,(R u85 Z1158 85)⟩⟩,⟨⟨Z187,Z1530,(R Z2641 u123 123),Z4068⟩,⟨(R u91 (R u75 Z557 75) 91),Z1756,Z2907,(R u91 (R u75 Z557 75) 91)⟩,⟨(R u114 Z928 114),Z2011,Z3395,(R u114 Z928 114)⟩,⟨Z1201,(R u101 Z2320 101),Z3861,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2366,(R Z3918 u12 12)⟩,⟨Z384,(R u91 Z1580 91),(R u114 Z2686 114),Z4105⟩,⟨Z718,Z1814,(R u127 (R u121 Z3144 121) 127),Z718⟩,⟨Z1040,Z2052,Z3615,Z1040⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1421 91),Z2389,(R (R Z3937 u12 12) u124 124)⟩,⟨(R Z481 u12 12),(R (R Z1629 u28 28) u64 64),Z2793,Z4128⟩,⟨Z797,(R u101 Z1894 101),(R Z3209 u122 122),Z797⟩,⟨(R u85 Z1107 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3694,(R u85 Z1107 85)⟩⟩,⟨⟨Z172,Z1504,Z2487,Z3979⟩,⟨Z505,(R u101 (R u65 Z1704 65) 101),(R u127 Z2849 127),Z4158⟩,⟨Z824,(R u101 Z1939 101),(R Z3316 u124 124),Z824⟩,⟨(R u85 Z1170 85),Z2253,Z3816,(R u85 Z1170 85)⟩⟩,⟨⟨Z261,Z1537,(R Z2646 u123 123),Z4073⟩,⟨(R u75 Z600 75),Z1765,Z2911,(R u75 Z600 75)⟩,⟨(R Z962 u27 27),Z2022,Z3496,(R Z962 u27 27)⟩,⟨Z1216,Z2332,Z3866,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1326,Z2370,(R Z3923 u12 12)⟩,⟨Z403,(R u127 Z1588 127),(R u37 (R u21 Z2710 21) 37),(R Z4111 u124 124)⟩,⟨Z727,(R Z1842 u44 44),(R (R (R Z3179 u58 58) u61 61) u64 64),Z727⟩,⟨(R u85 Z1062 85),Z2057,Z3619,(R u85 Z1062 85)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u91 Z1426 91),(R Z2457 u44 44),Z3951⟩,⟨Z491,Z1636,(R u114 Z2797 114),Z4134⟩,⟨Z812,Z1905,(R u127 (R Z3259 u123 123) 127),Z812⟩,⟨(R u85 Z1112 85),(R Z2164 u122 122),Z3716,(R u85 Z1112 85)⟩⟩,⟨⟨Z177,Z1512,(R (R u114 Z2591 114) u122 122),Z4024⟩,⟨(R u75 Z542 75),(R Z1737 u50 50),Z2855,(R u75 Z542 75)⟩,⟨Z894,(R u37 Z1960 37),Z3322,Z894⟩,⟨Z1187,Z2262,Z3825,Z1187⟩⟩,⟨⟨Z285,Z1543,Z2657,Z4081⟩,⟨Z622,Z1773,(R u121 Z2942 121),Z622⟩,⟨(R Z985 u81 81),Z2030,Z3515,(R Z985 u81 81)⟩,⟨Z1222,Z2341,Z3875,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1339 u122 122),Z2374,(R Z3928 u12 12)⟩,⟨(R u75 (R u65 Z443 65) 75),(R u91 Z1596 91),(R u101 (R u85 Z2746 85) 101),Z4117⟩,⟨Z780,Z1866,(R (R Z3183 u58 58) u61 61),Z780⟩,⟨Z1076,(R u121 Z2100 121),Z3654,Z1076⟩⟩,⟨⟨(R u65 Z127 65),Z1437,(R (R Z2461 u44 44) u64 64),Z3959⟩,⟨Z497,Z1656,Z2812,(R Z4138 u124 124)⟩,⟨Z816,(R u37 Z1913 37),(R u127 Z3292 127),Z816⟩,⟨(R u21 Z1142 21),(R Z2169 u122 122),Z3758,(R u21 Z1142 21)⟩⟩,⟨⟨Z181,Z1518,Z2613,Z4040⟩,⟨(R u75 Z547 75),(R u114 Z1752 114),(R Z2884 u64 64),(R u75 Z547 75)⟩,⟨(R u114 Z922 114),(R u101 Z1988 101),Z3331,(R u114 Z922 114)⟩,⟨Z1195,(R u37 Z2278 37),Z3832,Z1195⟩⟩,⟨⟨Z305,Z1548,Z2667,Z4085⟩,⟨Z654,Z1797,(R u59 (R u57 Z3001 57) 59),Z654⟩,⟨(R Z1011 u28 28),Z2043,Z3524,(R Z1011 u28 28)⟩,⟨Z1226,Z2346,Z3881,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 (R u91 Z1277 91) 121),Z2361,Z3912⟩,⟨Z374,Z1561,Z2680,Z4100⟩,⟨Z694,Z1808,(R u121 Z3137 121),Z694⟩,⟨Z1037,Z2049,Z3570,Z1037⟩⟩,⟨⟨(R u65 Z70 65),(R u91 (R u75 Z1375 75) 91),Z2380,(R Z3934 u12 12)⟩,⟨Z469,Z1614,(R u114 Z2790 114),Z4124⟩,⟨Z791,(R u101 Z1889 101),(R Z3205 u122 122),Z791⟩,⟨(R u85 Z1104 85),Z2117,Z3665,(R u85 Z1104 85)⟩⟩,⟨⟨Z147,Z1496,(R Z2484 u111 111),Z3974⟩,⟨Z502,(R u101 (R u65 Z1692 65) 101),Z2839,Z4154⟩,⟨Z821,(R u101 Z1935 101),(R u127 Z3300 127),Z821⟩,⟨(R u85 Z1159 85),(R (R Z2217 u111 111) u123 123),Z3763,(R u85 Z1159 85)⟩⟩,⟨⟨Z188,Z1532,(R Z2642 u123 123),Z4069⟩,⟨(R u91 (R u75 Z558 75) 91),(R u114 Z1757 114),Z2908,(R u91 (R u75 Z558 75) 91)⟩,⟨(R u114 Z929 114),Z2016,Z3399,(R u114 Z929 114)⟩,⟨Z1202,(R Z2325 u111 111),Z3862,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2367,(R Z3919 u12 12)⟩,⟨Z396,(R u127 Z1583 127),(R u114 Z2689 114),Z4107⟩,⟨Z719,Z1817,(R u121 Z3150 121),Z719⟩,⟨Z1041,Z2054,Z3616,Z1041⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1422 91),Z2391,(R Z3938 u12 12)⟩,⟨Z486,(R Z1630 u64 64),Z2794,Z4129⟩,⟨Z807,(R u101 Z1895 101),(R Z3210 u122 122),Z807⟩,⟨(R u85 Z1109 85),(R (R Z2142 u41 41) u58 58),Z3708,(R u85 Z1109 85)⟩⟩,⟨⟨Z174,Z1507,(R u121 (R u114 Z2516 114) 121),Z3997⟩,⟨Z506,Z1712,(R u127 Z2850 127),(R Z4162 u124 124)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1940 101),Z3317,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1171 85),Z2254,Z3817,(R u85 Z1171 85)⟩⟩,⟨⟨Z262,Z1538,Z2647,Z4075⟩,⟨Z610,Z1770,(R u121 Z2939 121),Z610⟩,⟨(R u91 Z971 91),Z2025,Z3501,(R u91 Z971 91)⟩,⟨Z1217,Z2335,Z3868,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1336 u122 122),Z2371,(R Z3925 u12 12)⟩,⟨Z404,(R u127 Z1589 127),(R u37 (R u21 Z2716 21) 37),Z4112⟩,⟨Z734,(R Z1843 u44 44),(R (R (R Z3180 u58 58) u61 61) u64 64),Z734⟩,⟨(R u85 Z1064 85),Z2058,Z3620,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1428 91),(R (R Z2458 u44 44) u64 64),Z3954⟩,⟨Z492,Z1653,(R u114 Z2798 114),Z4135⟩,⟨Z813,(R u37 Z1907 37),(R u127 (R (R Z3260 u111 111) u123 123) 127),Z813⟩,⟨Z1128,(R Z2166 u122 122),Z3721,Z1128⟩⟩,⟨⟨Z178,Z1513,(R (R u114 Z2592 114) u122 122),Z4028⟩,⟨(R u75 Z543 75),Z1749,Z2859,(R u75 Z543 75)⟩,⟨Z897,(R u37 Z1961 37),Z3325,Z897⟩,⟨Z1189,Z2264,Z3829,Z1189⟩⟩,⟨⟨Z287,Z1544,Z2664,Z4082⟩,⟨Z647,Z1774,(R u121 Z2943 121),Z647⟩,⟨Z989,Z2031,Z3517,Z989⟩,⟨Z1223,Z2342,Z3876,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1340 u122 122),Z2375,(R Z3929 u12 12)⟩,⟨(R u75 (R u65 Z447 65) 75),(R u127 (R u91 Z1597 91) 127),Z2753,Z4118⟩,⟨Z781,Z1867,(R (R Z3184 u58 58) u64 64),Z781⟩,⟨(R u21 Z1078 21),(R u121 Z2102 121),Z3656,(R u21 Z1078 21)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u85 Z1475 85),Z2473,Z3966⟩,⟨Z498,Z1657,Z2813,Z4139⟩,⟨Z817,(R u37 Z1915 37),(R u127 Z3293 127),Z817⟩,⟨(R u21 Z1145 21),Z2170,Z3759,(R u21 Z1145 21)⟩⟩,⟨⟨Z182,Z1519,Z2626,Z4044⟩,⟨(R u91 (R u75 Z548 75) 91),Z1753,(R Z2885 u64 64),(R u91 (R u75 Z548 75) 91)⟩,⟨(R u114 Z924 114),(R u101 Z1996 101),Z3339,(R u114 Z924 114)⟩,⟨Z1197,(R (R Z2299 u41 41) u61 61),Z3854,Z1197⟩⟩,⟨⟨Z308,Z1550,(R u114 Z2674 114),Z4086⟩,⟨(R Z666 u69 69),Z1798,(R u59 (R u57 Z3002 57) 59),(R Z666 u69 69)⟩,⟨(R Z1014 u28 28),Z2044,Z3525,(R Z1014 u28 28)⟩,⟨Z1228,Z2348,(R Z3895 u12 12),Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1288,Z2362,(R Z3915 u124 124)⟩,⟨Z378,(R (R Z1575 u27 27) u63 63),Z2683,Z4103⟩,⟨Z697,Z1811,(R u121 Z3138 121),Z697⟩,⟨Z1038,Z2050,Z3610,Z1038⟩⟩,⟨⟨(R u65 Z71 65),(R u91 (R u75 Z1384 75) 91),Z2386,(R Z3935 u12 12)⟩,⟨Z478,Z1620,(R u114 Z2791 114),Z4126⟩,⟨Z792,(R u101 Z1890 101),(R Z3206 u122 122),Z792⟩,⟨(R u85 Z1105 85),Z2135,Z3668,(R u85 Z1105 85)⟩⟩,⟨⟨Z151,Z1500,(R Z2485 u111 111),Z3975⟩,⟨Z503,(R u101 (R u65 Z1698 65) 101),(R u127 Z2840 127),(R Z4156 u124 124)⟩,⟨Z822,(R u101 Z1936 101),Z3304,Z822⟩,⟨(R u85 Z1167 85),Z2250,Z3764,(R u85 Z1167 85)⟩⟩,⟨⟨Z191,Z1533,(R Z2644 u123 123),Z4070⟩,⟨(R u75 Z595 75),(R u114 Z1758 114),Z2909,(R u75 Z595 75)⟩,⟨(R Z930 u81 81),Z2017,Z3412,(R Z930 u81 81)⟩,⟨Z1213,Z2329,Z3863,Z1213⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1314 u28 28) u58 58),Z2368,(R Z3920 u12 12)⟩,⟨Z400,(R u91 Z1584 91),Z2692,Z4108⟩,⟨Z723,Z1818,Z3158,Z723⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2055,Z3617,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1423 91),Z2435,Z3940⟩,⟨Z488,(R (R Z1631 u28 28) u64 64),Z2795,(R Z4130 u124 124)⟩,⟨Z809,(R u101 Z1898 101),(R u127 Z3239 127),Z809⟩,⟨(R u85 Z1110 85),Z2144,Z3710,(R u85 Z1110 85)⟩⟩,⟨⟨Z175,Z1510,(R (R u114 Z2588 114) u122 122),(R Z4011 u124 124)⟩,⟨(R u75 Z539 75),Z1723,Z2851,Z4163⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),Z3318,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1180,Z2256,Z3820,Z1180⟩⟩,⟨⟨(R Z272 u5 5),Z1540,Z2653,(R Z4076 u124 124)⟩,⟨Z617,Z1771,(R u121 Z2940 121),Z617⟩,⟨(R u91 Z980 91),Z2028,Z3510,(R u91 Z980 91)⟩,⟨Z1219,Z2339,Z3873,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1337 u122 122),Z2372,(R Z3926 u12 12)⟩,⟨Z405,(R u91 Z1591 91),(R u101 (R u85 Z2736 85) 101),Z4114⟩,⟨Z777,(R Z1844 u44 44),(R (R (R Z3181 u58 58) u61 61) u64 64),Z777⟩,⟨(R u85 Z1066 85),(R u121 Z2093 121),Z3635,(R u85 Z1066 85)⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1431,(R Z2459 u64 64),Z3955⟩,⟨Z495,Z1654,Z2803,Z4136⟩,⟨Z814,(R u37 Z1908 37),(R u127 (R (R Z3262 u111 111) u123 123) 127),Z814⟩,⟨(R u21 Z1131 21),(R Z2167 u122 122),Z3739,(R u21 Z1131 21)⟩⟩,⟨⟨Z179,Z1515,(R (R u114 Z2593 114) u122 122),Z4030⟩,⟨(R u91 (R u75 Z544 75) 91),(R u114 Z1750 114),(R Z2880 u64 64),(R u91 (R u75 Z544 75) 91)⟩,⟨(R Z908 u50 50),(R u101 Z1985 101),Z3327,(R Z908 u50 50)⟩,⟨Z1191,Z2267,Z3830,Z1191⟩⟩,⟨⟨Z288,Z1546,Z2665,Z4083⟩,⟨Z648,Z1791,(R u121 Z2944 121),Z648⟩,⟨Z1001,Z2034,Z3521,Z1001⟩,⟨Z1224,Z2343,Z3878,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u91 (R u75 Z1370 75) 91),Z2376,(R Z3930 u12 12)⟩,⟨(R u65 Z450 65),(R u127 (R u91 Z1598 91) 127),Z2767,Z4119⟩,⟨Z785,Z1868,Z3192,Z785⟩,⟨(R u21 Z1080 21),(R u121 Z2106 121),Z3658,(R u21 Z1080 21)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u85 Z1481 85),Z2478,Z3970⟩,⟨Z499,Z1658,(R Z2832 u63 63),Z4148⟩,⟨Z818,(R u101 Z1932 101),(R u127 Z3294 127),Z818⟩,⟨(R u85 Z1156 85),(R (R (R Z2192 u11 11) u41 41) u44 44),Z3760,(R u85 Z1156 85)⟩⟩,⟨⟨Z183,Z1527,Z2627,(R Z4047 u124 124)⟩,⟨(R u91 (R u75 Z554 75) 91),(R u114 Z1754 114),Z2888,(R u91 (R u75 Z554 75) 91)⟩,⟨(R u114 Z925 114),(R u101 Z1997 101),Z3372,(R u114 Z925 114)⟩,⟨Z1199,(R u101 Z2310 101),Z3859,Z1199⟩⟩,⟨⟨Z309,Z1551,(R u114 Z2676 114),Z4090⟩,⟨(R Z670 u69 69),Z1799,(R u59 (R u57 Z3013 57) 59),(R Z670 u69 69)⟩,⟨(R Z1015 u28 28),Z2045,Z3564,(R Z1015 u28 28)⟩,⟨Z1231,Z2356,Z3907,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1305,Z2365,Z3916⟩,⟨Z379,(R (R Z1579 u27 27) u63 63),(R u114 Z2685 114),Z4104⟩,⟨Z715,Z1813,(R u127 (R u121 Z3143 121) 127),Z715⟩,⟨Z1039,Z2051,Z3613,Z1039⟩⟩,⟨⟨Z87,(R (R u91 Z1389 91) u123 123),Z2387,(R Z3936 u12 12)⟩,⟨Z479,(R (R Z1628 u28 28) u64 64),(R u114 Z2792 114),Z4127⟩,⟨Z793,(R u101 Z1891 101),(R Z3207 u122 122),Z793⟩,⟨(R u85 Z1106 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3670,(R u85 Z1106 85)⟩⟩,⟨⟨Z160,Z1501,(R Z2486 u111 111),(R Z3978 u124 124)⟩,⟨Z504,(R u101 (R u65 Z1703 65) 101),(R u127 Z2841 127),(R Z4157 u124 124)⟩,⟨Z823,(R u101 Z1937 101),Z3310,Z823⟩,⟨(R u85 Z1168 85),Z2251,Z3810,(R u85 Z1168 85)⟩⟩,⟨⟨Z247,Z1536,(R Z2645 u123 123),Z4072⟩,⟨(R u75 Z596 75),Z1760,Z2910,(R u75 Z596 75)⟩,⟨Z936,Z2019,Z3458,Z936⟩,⟨Z1215,Z2330,Z3864,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1325,Z2369,(R Z3922 u12 12)⟩,⟨Z401,(R u127 (R u91 Z1586 91) 127),(R Z2698 u124 124),Z4110⟩,⟨Z724,(R Z1839 u44 44),Z3178,Z724⟩,⟨(R u85 Z1060 85),Z2056,Z3618,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u91 Z1425 91),(R (R Z2456 u44 44) u64 64),Z3948⟩,⟨Z489,(R (R Z1632 u28 28) u64 64),(R u114 Z2796 114),Z4131⟩,⟨Z810,(R u101 (R Z1904 u69 69) 101),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z810⟩,⟨(R u85 Z1111 85),Z2150,Z3713,(R u85 Z1111 85)⟩⟩,⟨⟨Z176,Z1511,(R (R u114 Z2589 114) u122 122),Z4022⟩,⟨(R u91 (R u75 Z541 75) 91),Z1727,(R u127 Z2852 127),(R Z4165 u124 124)⟩,⟨Z883,Z1958,Z3321,Z883⟩,⟨Z1182,Z2260,Z3823,Z1182⟩⟩,⟨⟨Z284,Z1541,Z2656,Z4077⟩,⟨Z621,Z1772,(R u121 Z2941 121),Z621⟩,⟨(R u91 Z982 91),Z2029,Z3512,(R u91 Z982 91)⟩,⟨Z1221,Z2340,Z3874,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1338 u122 122),Z2373,(R Z3927 u12 12)⟩,⟨(R u75 (R u65 Z434 65) 75),(R u127 (R u91 Z1592 91) 127),(R u101 (R u85 Z2742 85) 101),Z4115⟩,⟨Z779,Z1865,(R (R Z3182 u61 61) u64 64),Z779⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u121 Z2096 121),Z3645,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1432,(R (R Z2460 u44 44) u64 64),(R Z3958 u124 124)⟩,⟨Z496,Z1655,Z2806,Z4137⟩,⟨Z815,(R u37 Z1911 37),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z815⟩,⟨(R u21 Z1140 21),(R Z2168 u122 122),Z3756,(R u21 Z1140 21)⟩⟩,⟨⟨Z180,Z1516,Z2594,(R Z4031 u124 124)⟩,⟨(R u91 (R u75 Z546 75) 91),Z1751,(R Z2881 u64 64),(R u91 (R u75 Z546 75) 91)⟩,⟨Z921,(R u101 Z1987 101),Z3328,Z921⟩,⟨Z1193,(R Z2270 u124 124),Z3831,Z1193⟩⟩,⟨⟨(R Z298 u69 69),Z1547,Z2666,Z4084⟩,⟨Z651,Z1796,(R (R (R u121 Z2945 121) u122 122) u123 123),Z651⟩,⟨Z1002,Z2042,Z3522,Z1002⟩,⟨Z1225,Z2345,Z3879,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u91 Z1372 91),Z2377,(R Z3931 u12 12)⟩,⟨Z459,(R u127 Z1599 127),Z2768,(R Z4121 u124 124)⟩,⟨Z786,Z1870,Z3193,Z786⟩,⟨(R u21 Z1085 21),(R u121 Z2109 121),Z3661,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1482 85),(R Z2482 u111 111),Z3971⟩,⟨Z500,(R u37 (R u1 Z1666 1) 37),(R u127 Z2837 127),(R Z4151 u124 124)⟩,⟨Z819,(R u101 Z1933 101),(R u127 Z3298 127),Z819⟩,⟨(R u85 Z1157 85),(R u75 Z2205 75),Z3761,(R u85 Z1157 85)⟩⟩,⟨⟨Z185,Z1529,Z2630,Z4067⟩,⟨(R u91 (R u75 Z555 75) 91),(R u114 Z1755 114),Z2906,(R u91 (R u75 Z555 75) 91)⟩,⟨(R u114 Z927 114),(R u101 Z2000 101),Z3375,(R u114 Z927 114)⟩,⟨Z1200,(R u101 Z2311 101),Z3860,Z1200⟩⟩,⟨⟨(R Z352 u69 69),Z1553,(R u114 Z2677 114),(R Z4097 u124 124)⟩,⟨Z671,Z1800,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z671⟩,⟨Z1018,Z2046,Z3566,Z1018⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2358,Z3908,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
