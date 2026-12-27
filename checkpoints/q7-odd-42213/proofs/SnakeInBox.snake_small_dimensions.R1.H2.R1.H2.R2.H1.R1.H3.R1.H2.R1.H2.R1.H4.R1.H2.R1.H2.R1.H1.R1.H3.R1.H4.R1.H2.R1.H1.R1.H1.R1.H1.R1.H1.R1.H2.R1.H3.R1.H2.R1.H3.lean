import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2695665 : Store4 := (node (node (node (node (node (lf 286727) (lf 104465954168982) (lf 1071984270166769830) (lf 10940039198)) (node (lf 10000416900) (lf 106115691389105) (lf 9445818464107209818288) (lf 117659824472116)) (node (lf 125905424130181) (lf 7315529805) (lf 3227941) (lf 131956428636256)) (node (lf 4228259887) (lf 136903762043081) (lf 3514795) (lf 4228259887))) (node (node (lf 13221568645) (lf 4094124083) (lf 132506789159081) (lf 11274616867)) (node (lf 100615985488007) (lf 811075) (lf 3080313) (lf 12214689846)) (node (lf 127004935774343) (lf 14966989007) (lf 3391797) (lf 127004935774343)) (node (lf 1450033) (lf 6510338135) (lf 3285391) (lf 1450033))) (node (node (lf 2751537159) (lf 106115557138605) (lf 7315693613) (lf 15033720928)) (node (lf 19059408908) (lf 127008023060679) (lf 141303956250849) (lf 1638595)) (node (lf 101716705222821) (lf 132506252353743) (lf 3547567) (lf 101716705222821)) (node (lf 106114751783057) (lf 1008928926708908190) (lf 3449251) (lf 106114751783057))) (node (node (lf 87420906365063) (lf 106115691405495) (lf 132507192058063) (lf 11274838056)) (node (lf 319523) (lf 8560262138234951729288) (lf 3449251) (lf 15302459492)) (node (lf 1433763) (lf 2785362) (lf 3391829) (lf 1433763)) (node (lf 1482805) (lf 1603340847750594628) (lf 3441023) (lf 1482805)))) (node (node (node (lf 1335429) (lf 101717107974313) (lf 128108608659625) (lf 105563719991326)) (node (lf 5838659603) (lf 106115288670369) (lf 811059) (lf 12080472116)) (node (lf 30239321546759) (lf 14027432133) (lf 3457321) (lf 15772450916)) (node (lf 7449468967) (lf 6376087635) (lf 3424613) (lf 7449468967))) (node (node (lf 4764803079) (lf 4362575931) (lf 893035) (lf 12214255651)) (node (lf 819742003734659206) (lf 6778626117) (lf 1153058409375531192) (lf 12885450816)) (node (lf 8486285992611741450374) (lf 16040714383) (lf 3424567) (lf 8486285992611741450374)) (node (lf 62126769446959) (lf 6510338079) (lf 3441009) (lf 62126769446959))) (node (node (lf 9740061023700435124228) (lf 35738356244511) (lf 132507057627309) (lf 15436374118)) (node (lf 10551960982613777399830) (lf 127008023044231) (lf 141303889133792) (lf 15033983072)) (node (lf 6789194545579406164104) (lf 114912724066449) (lf 3211591) (lf 6789194545579406164104)) (node (lf 106114751766673) (lf 193520556818512) (lf 3187075) (lf 106114751766673))) (node (node (lf 927837191354310790) (lf 106115691307167) (lf 1974385) (lf 123156577386536)) (node (lf 1368227) (lf 1695949) (lf 3522833) (lf 16107765872)) (node (lf 1053944579064430754) (lf 1540282755446358086) (lf 3359063) (lf 1053944579064430754)) (node (lf 169328817643556) (lf 1062977070777794724) (lf 9663963152) (lf 169328817643556)))) (node (node (node (lf 1335443) (lf 136901614297257) (lf 136904835915977) (lf 117658348077086)) (node (lf 3691175943) (lf 9445602264933595545760) (lf 2039989) (lf 105565330604086)) (node (lf 56628540203047) (lf 15906611405) (lf 3244331) (lf 15772467302)) (node (lf 11879702695) (lf 15034196186) (lf 3408231) (lf 11879702695))) (node (node (lf 11208302727) (lf 4362575925) (lf 1958123) (lf 548899)) (node (lf 18790662152) (lf 112713432342661) (lf 25502253116) (lf 123158187999296)) (node (lf 26940786663433) (lf 53331750412305) (lf 3211583) (lf 26940786663433)) (node (lf 62126769446957) (lf 6375989279) (lf 3359091) (lf 62126769446957))) (node (node (lf 110512261111941) (lf 4362592303) (lf 7584211047) (lf 1925283)) (node (lf 106113677910161) (lf 128107132035271) (lf 3195139) (lf 1925187)) (node (lf 8560118009301034123400) (lf 132505178546321) (lf 3195211) (lf 8560118009301034123400)) (node (lf 132504104607889) (lf 9445746397716005191888) (lf 3416479) (lf 132504104607889))) (node (node (lf 10035389090457605750796) (lf 860289795624386718) (lf 1657386792662171728) (lf 15771959336)) (node (lf 55528088969221) (lf 1695939) (lf 3424537) (lf 126458199326806)) (node (lf 7315267629) (lf 122609976533143) (lf 3391835) (lf 7315267629)) (node (lf 1396149973036711974) (lf 1612349146651181094) (lf 13087408144) (lf 1396149973036711974)))) (node (node (node (lf 4630585349) (lf 136902151184553) (lf 136904835899593) (lf 10604077086)) (node (lf 84023517546408279781031942) (lf 1597507) (lf 3080313) (lf 117659958689846)) (node (lf 96218610196615) (lf 7449747535) (lf 3178801) (lf 16108052592)) (node (lf 16040452263) (lf 53332690034775) (lf 3178861) (lf 16040452263))) (node (node (lf 13355901063) (lf 4094074925) (lf 62129722662957) (lf 1638563)) (node (lf 2293768) (lf 12027664488512300269574) (lf 25636487262) (lf 15772155968)) (node (lf 1333091880732508168) (lf 62128917192721) (lf 3408193) (lf 1333091880732508168)) (node (lf 62126769446929) (lf 123710025162959) (lf 3252619) (lf 62126769446929))) (node (node (lf 3020038157) (lf 4228309039) (lf 7584210991) (lf 16644333688)) (node (lf 105563922088080) (lf 128107668971721) (lf 3293443) (lf 16643981379)) (node (lf 1433773) (lf 679955) (lf 3178833) (lf 1433773)) (node (lf 3959857203) (lf 9445746396616225063072) (lf 3539325) (lf 3959857203))) (node (node (lf 7674638256168252833928) (lf 1441187619047702576) (lf 141303419314353) (lf 105565196386356)) (node (lf 88255274414894044026257412) (lf 1925339) (lf 3440925) (lf 136353804124246)) (node (lf 15906218149) (lf 118761685827734) (lf 3408225) (lf 15906218149)) (node (lf 11437260579116744491030) (lf 130857454854342) (lf 15771762704) (lf 11437260579116744491030))))) (node (node (node (node (lf 9518817198302440767492) (lf 101167352037526) (lf 130857387475110) (lf 92369580261406)) (node (lf 1237015) (lf 106115691323553) (lf 9445818464106941382832) (lf 123157382692916)) (node (lf 1368103) (lf 5436448781) (lf 3211559) (lf 136354475212896)) (node (lf 7449485359) (lf 136904298930377) (lf 3539297) (lf 7449485359))) (node (node (lf 13221601413) (lf 104466222637210) (lf 136904835670185) (lf 11275624488)) (node (lf 118208171532423) (lf 1614019) (lf 3080313) (lf 15772074038)) (node (lf 127005875364007) (lf 16040730831) (lf 3424565) (lf 127005875364007)) (node (lf 35737416622121) (lf 53332690001951) (lf 3342703) (lf 35737416622121))) (node (node (lf 1140924421) (lf 103916332548268) (lf 110016382146554406048989228) (lf 15301640227)) (node (lf 1302559) (lf 118210990497927) (lf 141303956250817) (lf 14362001475)) (node (lf 101716168319113) (lf 123709085573265) (lf 3178821) (lf 101716168319113)) (node (lf 132504104607919) (lf 1843297) (lf 3473785) (lf 132504104607919))) (node (node (lf 96217938927759) (lf 106115691405471) (lf 132507192058031) (lf 13087604776)) (node (lf 417827) (lf 8560262142083443769480) (lf 3547567) (lf 15436677222)) (node (lf 1532079) (lf 22817685572) (lf 3424597) (lf 1532079)) (node (lf 1387141674136125476) (lf 1603340847750594596) (lf 3473791) (lf 1387141674136125476)))) (node (node (node (lf 1597573) (lf 136901614297269) (lf 136905372803303) (lf 10603749406)) (node (lf 2080563207) (lf 141300197695665) (lf 679987) (lf 15772057652)) (node (lf 56628540153895) (lf 14832771277) (lf 3522857) (lf 131956697071716)) (node (lf 4228243471) (lf 1558297154224275482) (lf 3457381) (lf 4228243471))) (node (node (lf 2617434119) (lf 4094124085) (lf 909419) (lf 12215148598)) (node (lf 963857191810515078) (lf 6778560517) (lf 3113068) (lf 13087801408)) (node (lf 1384489) (lf 8781650092566125265038) (lf 3473719) (lf 1384489)) (node (lf 35737416605737) (lf 6376087639) (lf 3457393) (lf 35737416605737))) (node (node (lf 110512261111943) (lf 4362592315) (lf 1080994218401956012) (lf 876579)) (node (lf 10551960982613777367054) (lf 8486430125394151096454) (lf 141303889002688) (lf 15301640259)) (node (lf 8560118009301034123428) (lf 132506252353741) (lf 3227975) (lf 8560118009301034123428)) (node (lf 132504104607917) (lf 193520556818512) (lf 3219847) (lf 132504104607917))) (node (node (lf 1187857) (lf 105015911309471) (lf 62129856946225) (lf 125355600674856)) (node (lf 1351717) (lf 1679555) (lf 3277079) (lf 16644636792)) (node (lf 1417261) (lf 1540282755446358038) (lf 3424599) (lf 1417261)) (node (lf 846777897163456660) (lf 1892455) (lf 10939924496) (lf 846777897163456660)))) (node (node (node (lf 1597587) (lf 106115288703145) (lf 136904835915945) (lf 123155906297886)) (node (lf 5838659591) (lf 9445602264933595480224) (lf 1876149) (lf 12214362166)) (node (lf 56628540137479) (lf 15906480269) (lf 3309867) (lf 131956831289446)) (node (lf 11879702671) (lf 14832845004) (lf 3424615) (lf 11879702671))) (node (node (lf 13355786375) (lf 4362575917) (lf 1941613) (lf 1335363)) (node (lf 2293782) (lf 125907571875973) (lf 25502253116) (lf 125357211287616)) (node (lf 26940786647049) (lf 62127843434513) (lf 3326271) (lf 26940786647049)) (node (lf 35737416572945) (lf 105784551419033653416149022) (lf 3391859) (lf 35737416572945))) (node (node (lf 110512261177481) (lf 4362592287) (lf 62129856897103) (lf 16107044899)) (node (lf 123705863954577) (lf 128107668906183) (lf 3227907) (lf 1597547)) (node (lf 8560118009301034107016) (lf 132506252353681) (lf 3244363) (lf 8560118009301034107016)) (node (lf 8855234388183685070992) (lf 8302034753247350751392) (lf 3441021) (lf 8855234388183685070992))) (node (node (lf 7674566190327676371080) (lf 1581121) (lf 1657386792662171696) (lf 131952670539816)) (node (lf 55528894341157) (lf 1794255) (lf 3473689) (lf 14362173526)) (node (lf 4094009381) (lf 122060287959238) (lf 3211615) (lf 4094009381)) (node (lf 1396149973036711958) (lf 1612345298024710182) (lf 13422952464) (lf 1396149973036711958)))) (node (node (node (lf 4630814725) (lf 864792845495992488) (lf 128108474212521) (lf 15771877406)) (node (lf 100615985488019) (lf 565315) (lf 3080313) (lf 123157516910646)) (node (lf 127005338443943) (lf 6375989319) (lf 3211569) (lf 16643981419)) (node (lf 16040583343) (lf 6510338139) (lf 3309933) (lf 16040583343))) (node (node (lf 13356032135) (lf 499765) (lf 7584194637) (lf 14362001443)) (node (lf 3959676955) (lf 12027736546106338197510) (lf 25636487230) (lf 131954281152576)) (node (lf 1333091880732491784) (lf 12396644407632502292496) (lf 3440961) (lf 1333091880732491784)) (node (lf 91882494582086001678942224) (lf 123710025162911) (lf 3375481) (lf 91882494582086001678942224))) (node (node (lf 112161729912964) (lf 4228309023) (lf 7449927759) (lf 98967321215016)) (node (lf 123156108132496) (lf 8560262142083443769540) (lf 3326211) (lf 16644595832)) (node (lf 1417379) (lf 6107619411) (lf 3211601) (lf 1417379)) (node (lf 3557187603) (lf 6913040483) (lf 3359103) (lf 3557187603))) (node (node (lf 5570224147) (lf 175926223028272) (lf 9445818464107210014928) (lf 12080144436)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 3522845) (lf 125359358771296)) (node (lf 15906349229) (lf 122060220711062) (lf 3440993) (lf 15906349229)) (node (lf 101717107859607) (lf 130857454854310) (lf 131951059927056) (lf 101717107859607))))) (node (node (node (node (lf 1106053) (lf 104465886920854) (lf 132506789404901) (lf 98966650126366)) (node (lf 2080563219) (lf 141300197744817) (lf 9445818463007429755056) (lf 125356405981236)) (node (lf 30239724216359) (lf 7315497029) (lf 3375401) (lf 126459138850916)) (node (lf 4228243495) (lf 136354006221000) (lf 3375461) (lf 4228243495))) (node (node (lf 1543577607) (lf 1548349) (lf 9150666052579048063144) (lf 12080021539)) (node (lf 118209782210711) (lf 1630403) (lf 17249018041) (lf 131953610063926)) (node (lf 127005875298439) (lf 14966972615) (lf 3522869) (lf 127005875298439)) (node (lf 26941189333009) (lf 6510338127) (lf 3375473) (lf 26941189333009))) (node (node (lf 2751537157) (lf 1564735) (lf 132507057823949) (lf 15302156388)) (node (lf 52228882882575) (lf 127007083520135) (lf 141303956119745) (lf 14362894422)) (node (lf 101716705222793) (lf 123709085556937) (lf 3227973) (lf 101716705222793)) (node (lf 106114751766697) (lf 193520556818512) (lf 3506553) (lf 106114751766697))) (node (node (lf 783713206245908614) (lf 106115691372719) (lf 1080995317913600174) (lf 13423149096)) (node (lf 811043) (lf 8560262142083443753096) (lf 3383707) (lf 1638507)) (node (lf 1925295) (lf 2785348) (lf 3490133) (lf 1925295)) (node (lf 169328817643570) (lf 1603336999258325028) (lf 3506559) (lf 169328817643570)))) (node (node (node (lf 1335431) (lf 106115288719529) (lf 132506789404873) (lf 13087522846)) (node (lf 3691241495) (lf 7121298999747529801888) (lf 203416228479026) (lf 131953475846196)) (node (lf 56627600613383) (lf 14832738501) (lf 3162411) (lf 136354743648356)) (node (lf 7449600047) (lf 14967087323) (lf 3539301) (lf 7449600047))) (node (node (lf 4764917767) (lf 499771) (lf 876643) (lf 12885426211)) (node (lf 963870385950048390) (lf 11953940561512599404548) (lf 25502253116) (lf 13423345728)) (node (lf 26940786663461) (lf 1712209) (lf 3506487) (lf 26940786663461)) (node (lf 26941055115281) (lf 6376087583) (lf 3482023) (lf 26941055115281))) (node (node (lf 92918464454789) (lf 35738356211759) (lf 1067481769849749676) (lf 1925155)) (node (lf 8191210140627843104910) (lf 8486466157489704943750) (lf 3162371) (lf 15302418532)) (node (lf 8560081976655523119240) (lf 132506252353737) (lf 3293511) (lf 8560081976655523119240)) (node (lf 106114751733905) (lf 23623114832) (lf 3375485) (lf 106114751733905))) (node (node (lf 44533509398541) (lf 105015642808479) (lf 62129856716849) (lf 126455112319016)) (node (lf 55528357437477) (lf 1794253) (lf 3375385) (lf 123159664394326)) (node (lf 3288703013) (lf 1540278906820018198) (lf 3473751) (lf 3288703013)) (node (lf 1499191) (lf 61029808136231) (lf 98965710602256) (lf 1499191)))) (node (node (node (lf 873787397950718084) (lf 136902151184565) (lf 128108608430249) (lf 125354929586206)) (node (lf 5838921751) (lf 9445602264933327044768) (lf 16644866228) (lf 13087719478)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 3326251) (lf 136354877866086)) (node (lf 12819226791) (lf 15034196172) (lf 3457383) (lf 12819226791))) (node (node (lf 11208351879) (lf 4362575917) (lf 7584194661) (lf 1597603)) (node (lf 18790662152) (lf 1026932878448541828) (lf 25502253116) (lf 126456722931776)) (node (lf 1333091880732508196) (lf 62128917192781) (lf 3350935) (lf 1333091880732508196)) (node (lf 62126769446953) (lf 123710025195735) (lf 3506547) (lf 62126769446953))) (node (node (lf 756683911430455428) (lf 4228341815) (lf 62129856897071) (lf 16107462768)) (node (lf 123708011454623) (lf 119310502125705) (lf 3252619) (lf 16107044931)) (node (lf 483375) (lf 712787) (lf 3293515) (lf 483375)) (node (lf 8855301943827497320592) (lf 9445746397716005191840) (lf 3473789) (lf 8855301943827497320592))) (node (node (lf 7674638247921714299016) (lf 35738356260913) (lf 1657386792661942320) (lf 136350717116456)) (node (lf 55528894275589) (lf 1925327) (lf 3490073) (lf 15772336214)) (node (lf 7315365933) (lf 999917878962077846) (lf 3318163) (lf 7315365933)) (node (lf 1396146124410372118) (lf 1612349146650951718) (lf 117657408552976) (lf 1396146124410372118)))) (node (node (node (lf 10000343173) (lf 1531963) (lf 136905372803273) (lf 131951999451166)) (node (lf 118208171532435) (lf 581699) (lf 3080313) (lf 125356540198966)) (node (lf 100616656707719) (lf 7449731143) (lf 3309873) (lf 16644923512)) (node (lf 16040452239) (lf 53332690034719) (lf 3342701) (lf 16040452239))) (node (node (lf 1122313) (lf 499757) (lf 7584194605) (lf 14362632278)) (node (lf 6107160603) (lf 118211393167559) (lf 25636356158) (lf 136352327729216)) (node (lf 101716705222823) (lf 12396716465226540220432) (lf 3506497) (lf 101716705222823)) (node (lf 91882494649641645491191824) (lf 123710025097375) (lf 3408249) (lf 91882494649641645491191824))) (node (node (lf 25840603766799) (lf 4228243487) (lf 7449927727) (lf 100066832859176)) (node (lf 1335331) (lf 7969930299079227113608) (lf 3350935) (lf 14362935382)) (node (lf 1532077) (lf 5839151123) (lf 3244369) (lf 1532077)) (node (lf 3959873587) (lf 1876069) (lf 3383707) (lf 3959873587))) (node (node (lf 10134659219) (lf 175926223011888) (lf 9445818464107210014896) (lf 13087703092)) (node (lf 95119098552453) (lf 1679437) (lf 3440927) (lf 15033262176)) (node (lf 15906218125) (lf 123709622509769) (lf 3473761) (lf 15906218125)) (node (lf 105015642742935) (lf 1071984270166769830) (lf 136349106503696) (lf 105015642742935))))) (node (node (node (node (lf 1204357) (lf 106115288719541) (lf 128108608659657) (lf 100066161770526)) (node (lf 3691175955) (lf 106115557105825) (lf 811091) (lf 126455917625396)) (node (lf 56628003282983) (lf 7315496973) (lf 3408169) (lf 15301697636)) (node (lf 3154436111) (lf 1794139) (lf 3391845) (lf 3154436111))) (node (node (lf 2617319431) (lf 4362575931) (lf 1925227) (lf 12080930868)) (node (lf 118209782145159) (lf 1613893) (lf 16712016057) (lf 136351656640566)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 3359031) (lf 6715398561535624495238)) (node (lf 62125695688745) (lf 53332689936415) (lf 3408241) (lf 62125695688745))) (node (node (lf 2751602697) (lf 35738356244535) (lf 132507057823917) (lf 15435874339)) (node (lf 52231030431767) (lf 127008023109831) (lf 141303419248833) (lf 15033172035)) (node (lf 128105521225897) (lf 132505178579145) (lf 3162439) (lf 128105521225897)) (node (lf 132503030833321) (lf 23623114846) (lf 3539321) (lf 132503030833321))) (node (node (lf 927837190414786694) (lf 106115691372703) (lf 1076488969238724782) (lf 117659019165736)) (node (lf 1351843) (lf 12175328519692063703106) (lf 3178761) (lf 1925320)) (node (lf 1532067) (lf 1761367) (lf 3539285) (lf 1532067)) (node (lf 169328347856932) (lf 1603340847750348836) (lf 3539327) (lf 169328347856932)))) (node (node (node (lf 1597575) (lf 136902151184567) (lf 132506789404841) (lf 13423067166)) (node (lf 5838725143) (lf 9445602264933595545776) (lf 2040037) (lf 136351522422836)) (node (lf 30239724199943) (lf 15906480325) (lf 3195179) (lf 15435915366)) (node (lf 91277957943850287122137102) (lf 123160135155916) (lf 3359079) (lf 91277957943850287122137102))) (node (node (lf 4765048839) (lf 4362575925) (lf 1941739) (lf 12886237248)) (node (lf 18790662152) (lf 125907840344261) (lf 3113020) (lf 117660629778496)) (node (lf 22542605918217) (lf 62128917192783) (lf 3522871) (lf 22542605918217)) (node (lf 62125695672361) (lf 6376054815) (lf 3539313) (lf 62125695672361))) (node (node (lf 110510650499205) (lf 4362592311) (lf 1957999) (lf 1335403)) (node (lf 8191210140627843072142) (lf 119310502125765) (lf 3187075) (lf 15436636262)) (node (lf 8560118005452542083208) (lf 123709085524113) (lf 3162443) (lf 8560118005452542083208)) (node (lf 132504104607913) (lf 123709890961617) (lf 3391869) (lf 132504104607913))) (node (node (lf 10035389073414974177288) (lf 864796144299262110) (lf 62129722499121) (lf 11275165736)) (node (lf 55528894308389) (lf 1925325) (lf 3408153) (lf 125358687682646)) (node (lf 4094042157) (lf 1540282755446259734) (lf 3490135) (lf 4094042157)) (node (lf 34638307581975) (lf 1612349146651181126) (lf 100065222246416) (lf 34638307581975)))) (node (node (node (lf 1089541) (lf 136901614280873) (lf 132506789388489) (lf 126454441230366)) (node (lf 47832447049751) (lf 9445602263833815416992) (lf 2039929) (lf 13423263798)) (node (lf 100617059377319) (lf 6376005711) (lf 3457327) (lf 16107044971)) (node (lf 11745419407) (lf 1826911) (lf 3539303) (lf 11745419407))) (node (node (lf 11208417415) (lf 532541) (lf 62129722662989) (lf 1638435)) (node (lf 18790662152) (lf 1630279) (lf 7449862207) (lf 12885778496)) (node (lf 1333088032240467976) (lf 53331750395921) (lf 3375425) (lf 1333088032240467976)) (node (lf 62125695639569) (lf 123710025195679) (lf 3539315) (lf 62125695639569))) (node (node (lf 1140957189) (lf 4228341791) (lf 7584211023) (lf 16643981347)) (node (lf 123708011454609) (lf 128106595147913) (lf 3260675) (lf 16107724912)) (node (lf 10994736881380318609442) (lf 745555) (lf 3342667) (lf 10994736881380318609442)) (node (lf 3691421747) (lf 9445746397715736690848) (lf 3506557) (lf 3691421747))) (node (node (lf 7674638256168252850312) (lf 175926223028284) (lf 1657386792527724592) (lf 100067638165556)) (node (lf 88253503491431971867082756) (lf 1794243) (lf 3522841) (lf 131955757547606)) (node (lf 15906250925) (lf 122060287959190) (lf 3375457) (lf 15906250925)) (node (lf 1396149973036613654) (lf 131407143297191) (lf 126453501706256) (lf 1396149973036613654)))) (node (node (node (lf 11074084997) (lf 4228358203) (lf 136905372803241) (lf 136350046027806)) (node (lf 118209782145171) (lf 680003) (lf 3080313) (lf 126456051843126)) (node (lf 127005875314855) (lf 7449862223) (lf 3375413) (lf 136355548954736)) (node (lf 8781505959783715618958) (lf 53332690001999) (lf 3211631) (lf 8781505959783715618958))) (node (node (lf 1140924423) (lf 106115557187765) (lf 7315693645) (lf 15033172003)) (node (lf 19059408922) (lf 127007486189767) (lf 210014103650366) (lf 1638467)) (node (lf 128104984289447) (lf 123709085573321) (lf 3522881) (lf 128104984289447)) (node (lf 106114751783081) (lf 122609976598687) (lf 3424633) (lf 106114751783081))) (node (node (lf 43432789811215) (lf 96111964126363120197550110) (lf 110620845065368920025317422) (lf 105564391079976)) (node (lf 303139) (lf 8560226109437932765320) (lf 3416479) (lf 15034024032)) (node (lf 1925293) (lf 22817685572) (lf 3375445) (lf 1925293)) (node (lf 3691405331) (lf 59930162274341) (lf 3408255) (lf 3691405331))) (node (node (lf 10403111059) (lf 106115691421873) (lf 8892402629997261095088) (lf 13423247412)) (node (lf 99517145063557) (lf 5436448837) (lf 3178789) (lf 15772418144)) (node (lf 3288719399) (lf 136904298930391) (lf 3490145) (lf 3288719399)) (node (lf 104465954168998) (lf 127558852591782) (lf 10603487262) (lf 104465954168998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdaa390c25b0979 0x17442c3472386aa 0x1c9e0eb81e48e4b 0x149a394c5dd0ad1) (w 0xea4390472b8bba 0x1cbe2e885ce8e5b 0x1cce25587318af2 0x1cde21f8735878e)) (q (w 0x12ea39cc0950165 0x1ca4276473b88a2 0x13842f084bc8e7b 0xedc17d473f8ad6) (w 0x122c1b543b7877a 0x1d061aa8360877b 0x17343a1c5dd0bb5 0xee415e83748e8b))) (q (q (w 0x169e39785a68e8f 0x5a23a4c4710956 0xfba131c26304d2 0x17742dd426987b6) (w 0x1d3624e874b8bb6 0x1d3e27085bf093d 0x17742af457b8af6 0x35435e47518ad2)) (q (w 0x14e23a9c7030c3e 0x172c2a847558ba2 0x176c2ee85768eaf 0x13942d8848c8eb3) (w 0x13942ed84bc8b63 0x1704291475b8a6e 0x16542d6856c8a47 0x1d7621184a88adb)))) (q (q (q (w 0x15e43afc5d10ac1 0x1d8e08f83fe8ec3 0xb041ff47658582 0x15fe2c0857e8ecf) (w 0x1da626f852103cd 0x158a3b5c2c106f1 0x15e41e6476d8b82 0x127a3b7c56109be)) (q (w 0x1dc62b084df0b7a 0xb0c1ba477386c6 0x1dde12784bc8eeb 0x9ec3bcc74f0a75) (w 0x139429b827a8ef7 0x1074254477d8bb6 0x1e060e281688eff 0x61e0c5818703e1))) (q (q (w 0x7c20c5c24f04f5 0x75c0f345278a4e 0x1e162ee85a48f07 0xb9c28985750aa9) (w 0x474101478782ae 0x1bac248867e8f13 0x55c26e85148f17 0x1e3622884be8a2b)) (q (w 0x1e3e170830905c5 0x523c8c5d10a41 0x12fa36dc6590db6 0x11443a447938efa) (w 0xd923cbc4350f2b 0x16042b2476f8ede 0x39c074814e8acb 0x1e6e2e085be8f33))))) (q (q (q (q (w 0x1d7c2de479d8a76 0x163e2ee858e8f3f 0x144c0ab45dd8b0a 0x1e163c285da8a27) (w 0x131c24147a18976 0x71407d81528f47 0x1df63be873a838b 0x1836300860d0029)) (q (w 0x1e9607482030c55 0x1e9e21081cf02a1 0x794291c5230ba5 0x174a3d4c23b095e) (w 0x148c25747ab8b82 0x1ebe12782768f5b 0x173a3d8c24f03e1 0x1ed613b87b38eaa))) (q (q (w 0x4d429085d10a0d 0x148e29181e28a43 0x15a43dbc3a106d1 0x1d5c2cf47b989ca) (w 0x15aa2cfc45f05ce 0x14a22b5c5e10b82 0x134a294c5e10b82 0xc28887bb8b72)) (q (w 0x5dc0bc81528f7b 0x1eec2a941778896 0xf12225c2e70006 0x1cc425747338e66) (w 0x154a3ddc3cd0e63 0x1ee42af47bf8b72 0x13602681528f73 0x7c2293c4e50a4d)))) (q (q (q (w 0x75c0f847c18912 0x1f1607783e48f87 0x136a3e3c7590979 0x121c1f044db89ba) (w 0x15842c384dd86be 0x16042b7458789be 0x2b23e4c52d0adf 0x3bc09a40ad80fe)) (q (w 0x13942bb83c68f97 0x121c1b145698ad2 0x1a7421a86a48f9b 0x1f46160867e8f9f) (w 0x9ea398c731078d 0x4f409347d3836a 0x1ecc256413d8322 0x8c43ebc27d0fab))) (q (q (w 0x1f6e3e481f48fb3 0x13da3eec43d0959 0x1f7e05c84f789c6 0x1f860da84350fb1) (w 0x1a123f1c32d0799 0x1db42e947e5891e 0x135426980028fcf 0x135611d84ae89a7)) (q (w 0x122c270856306c1 0x1eb425781e50ba6 0x138627780b883cb 0x158e1aa87b906c1) (w 0x1eb60ca8191051d 0x79c3dcc48b06c1 0x1fae11d81e48fd3 0x1e2c16085630d01)))))) (q (q (q (q (q (w 0x158e15b84970922 0x2da3c5c24f0fa5 0x1fac2b147d3808e 0x1fb604181f68ac7) (w 0x2ca3f7c23103c9 0xc1425547f18106 0x1fd611b82768fe7 0x14ba285c4e30a15)) (q (w 0x130c346452f89c6 0x1fde3428679086a 0x14923fcc2450975 0x1ef40ab44e389c6) (w 0x197c3f7865a8a4b 0x144628881568f7b 0x1fee25587e706c1 0xb9a3fec5cd0955))) (q (q (w 0x8fc0b445538aa6 0x137c2e784ae8fff 0x16ae2d685aa9003 0xf3423b857d8afa) (w 0x13942ed87769007 0x176e105820089cb 0x13ba402c08d03ed 0x133400148078ebe)) (q (w 0x96c40244cd899e 0xdb4394851e899f 0x147e1aa80950f06 0x1eda284c5ad0a11) (w 0x1f6c1b6478386aa 0x1f6e041836e8f6f 0x2ca404c4e303cd 0x14e2405c361100e)))) (q (q (q (w 0x2da406c7af1002 0x1704278480f8122 0x4f6074813c89e3 0x2da2b0c7550ac1) (w 0x1cf405b4755807a 0x204623683ca8e7b 0x204e1b6848b03e9 0x137e26f85cf0955)) (q (w 0x802252c4a50401 0xe8433345cf8106 0x33405680ce902b 0x1a4408f865e815b) (w 0x205e11b880c819b 0x1cc240cc4330961 0x12aa40dc3a90476 0x8e4256481d886a))) (q (q (w 0x1d5c2b9481f887a 0x9043ff475785ce 0x12e43c284728fff 0xf4e1dd83d29043) (w 0xf8a411c23704f9 0x209e0f388258912 0x12ba414c4350ff9 0x8ec3a0882b8fce)) (q (w 0x1e863d08472905b 0x20be008800d0155 0xa5414881c10ffd 0x20ae41583609063) (w 0x1e1a419c4510971 0x109205dc0bb017a 0xdf416e82e1069a 0x1c00280aa906b))))) (q (q (q (q (w 0x2ae3d58588800f 0xde241bc3b506e5 0x20c0584839813e 0x1c8c3a883609077) (w 0x17ce02385f28ea3 0x80a3a8c3550ea1 0xf4241ec0390076 0xc9c232483f8726)) (q (w 0x116c22e8786864f 0x11cc2e085a89083 0x114421a83f10b26 0xebc39045a987b6) (w 0x211622883ee9087 0x1622423c45108e5 0x2ac1f145898b82 0x12ce22080ed0966))) (q (q (w 0x19f434583b70c09 0xa5c0e58262876f 0x16b42ca48498522 0x212e1dd83d68b2b) (w 0x12b2259c23d0965 0x16b42c5484d886a 0x213e20584a88b17 0x1ffc13181910529)) (q (w 0x72413148518482 0x67a0e4c291052e 0x214413181c100c6 0x67e0e482410ffe) (w 0x98413281cb02d1 0x7fa0e0c291052e 0x1eac2df41238246 0x16ea2dfc499095e)))) (q (q (q (w 0xadc1f947ab8e52 0x12643d5836a90a3 0x15ae2b5872290a7 0x7aa42ac74d0979) (w 0xd8200ec01d003e 0xd5424c879f8f3e 0x7f401b812690af 0x11441f84195832a)) (q (w 0xebc2b5884290b3 0xcc1ff456b812e 0x1eae3d5849890b7 0x169e25585a708ed) (w 0x120a3f3c7e70955 0x16a42ec417069a 0x136c001405b8626 0x30402c80ba89b7))) (q (q (w 0x17405d823d017e 0x13f406580c900be 0x70c3ff405d89f2 0xa5413287fe80bf) (w 0x6640ff40bb852e 0x3261ed83f0817f 0x14fa065c2c505c5 0xf6c1f944f98a82)) (q (w 0x354131829489fb 0x14fe002808084c7 0x164a42fc03703fd 0x58c12145938b82) (w 0xe0c3bf416382b2 0x1706129877a8487 0xab417387bf0a89 0x1efe21a843b0eff))))))) (q (q (q (q (q (q (w 0x17e05d805f0381 0x2ee12081cb052d 0x652430c3af0979 0x10c4233419581d2) (w 0xb3615282cc88cf 0xad2165c2a50595 0xdf43a342b58546 0x49e07481268e8f)) (q (w 0x1192094c0e90251 0x10bc22644658862 0xc9e2188326889b 0x110a121c4c10485) (w 0x38408a44438852 0xab614d82ac822b 0xaea15cc29d0571 0x37c07b42bb853a))) (q (q (w 0x117e215845e81ef 0x71207cc0df01f1 0x10bc0bb41c58426 0x72606881c882ef) (w 0x21023dfc4290f7d 0x3440cf48418856 0x136626c8002833f 0xa268c4d10005)) (q (w 0x14340ab400389ae 0x55e287815689af 0xb9a0c7c517031d 0x1544173450d8a9e) (w 0x145e2aa82e68a1f 0xe2a173c55705cd 0x16cc246438b8ae2 0x15462db848c8a9f)))) (q (q (q (w 0xe2a246c5b50919 0x17442a7438b8ba2 0x63e2d6818e8a9f 0x13ea27ac58109e9) (w 0x150427444fb8a82 0x15062e4854689d3 0x143226bc5c909ad 0x172c268450d8b92)) (q (w 0x55e2e5815689a3 0x1402287c5cb0a1d 0x16e42a245018b72 0x151e2dc854a8a8b) (w 0x1532001c5a10005 0x15d426c454b8aea 0x145e2ba851689b3 0x52299c5350a65))) (q (q (w 0xa8c00a42f185e2 0x14d636980148547 0x5214cc2990029 0xbac00a42a5854a) (w 0xbde17b801485d7 0x522a6c6630029 0x1b0400a45558d9a 0x15c635580148aaf)) (q (w 0x522bac6d70029 0x1a5400a45818d8a 0x16b636780148b43 0x522d9c6c90029) (w 0x17c400a45b58cfa 0x4e00982fa802b 0xbea2dbc63505f5 0x3c17d400b8016))))) (q (q (q (q (w 0xbee32885b6801f 0xa6229ac64f0a69 0x188c2a642998c66 0x155632285548a9b) (w 0x15c22abc6390aad 0x19542ba45718c5e 0x160631e85808aeb 0x16b22d0c62b0b41)) (q (w 0x19042d945ad8c92 0x16d631385b48b67 0x1efa00ac5eb0029 0x3bc41345b78536) (w 0x17263bc827c8b73 0x2c00780130db5 0x20940f145cb8e3a 0x17642e984e30b12))) (q (q (w 0x3bc21a85d1895a 0x179c29781f28bd7 0x12743ce82768be3 0x1a3422886868c57) (w 0x14e4397884c8c5f 0x112a31ac1b504fa 0xd92328c35906ae 0x19f605c8663900e)) (q (w 0x3b40c2821f0f0d 0x4e413e827b06ae 0x142429d83610276 0x13bc27984f10ebe) (w 0x10432846958172 0x1b061cb837a8d57 0x1496083810d0a49 0x12f2362c08709a5)))) (q (q (q (w 0xcd417346c98736 0x11b425d46cd865e 0x1b3e08580c888db 0x9f2369c39d078d) (w 0x10ac23946d7836a 0x37c09a47798852 0xc275479d81c2 0x11435540038132)) (q (w 0x13ae05c83610133 0x112e07884370895 0x2ca355c35706c1 0x10426d47bf810e) (w 0x1efc05c8825808a 0x1b3636683cc904f 0x1d641e34863904e 0xb9a364c39b0d92))) (q (q (w 0x21c0f9486588ae 0x41428a84db03ba 0x4e407880ed0212 0x77c0f948678276) (w 0x20944334869810e 0x99c100482590d2 0x81c435c0a510cf 0x21be353861f10db)) (q (w 0x128c438c5090b85 0x21ce32b879d0947 0x2ca43ac39b078d 0x1f1c1e34877810a) (w 0xd8424581f290f3 0x13bc276875f0e56 0x134a43dc08d0166 0x1f7c022804110ee)))))) (q (q (q (q (q (w 0xcbc27b86d30aa6 0x21d4366487d866a 0x21fe05283768d9b 0x2112440c10b07e5) (w 0x4c2b8484587b6 0x802441c00b001e 0x21b434e4885840e 0xcd404c48878d66)) (q (w 0xf3405c8361065e 0x222619a83cc8133 0x2da445c2570979 0xf32446c0410116) (w 0x223e25085c50afe 0x37c07283e30c85 0xf8c09980b89123 0x2244431842d0e0e))) (q (q (w 0x13dc43a888f08de 0x15fc2de87250b8e 0x1b12099c4a10b8a 0x29430446c58122) (w 0x224e04681f290c7 0x12aa3bac0a30ee9 0x10d41f047cf8f9e 0x91423683cc912b)) (q (w 0x11a43e78207051e 0x2254365446d8342 0x11b23e7c29b0542 0x16ec3a1872f0266) (w 0x1c943e785c50afe 0x11a426484a10b7a 0x10a425641338786 0x11bc44884ea88db)))) (q (q (q (w 0x13dc1e6832f066a 0x17142bf875f0b8e 0x12842de87250f9e 0x1cbc099822508da) (w 0x1aca099c4a10b7a 0x16f43978133103a 0xa5a099c1b50942 0x10d426f446d8992)) (q (w 0x1b3641386cc912f 0x15fc3af84f70131 0x16f439287cf0b8a 0x1de42e3850b0f3a) (w 0x12842e185ab0266 0x12ac23783cc8133 0x11be44b85bc8267 0x8b425747798942))) (q (q (w 0x226621e84aa8f9f 0x13aa44dc7790ddd 0xcbc19a84f70eda 0x4cc1e685d90ba6) (w 0x4ce36c871b0cae 0x1c3409988970af1 0x1b3443741338132 0x13ae36c871b0cae)) (q (w 0x13ac35e84b704f5 0x15fc23983c710fa 0x175c27c84f70b56 0x200c40e85d90baa) (w 0x1be436c871b0cae 0x4cc04c870d086a 0x6040c184ba8133 0xa7c14d835e8267))))) (q (q (q (q (w 0x1b36227848089d7 0x10405b802b026d 0x1562401c50b09ee 0x1b5443ec33d0a1a) (w 0xb041b9489d8e2e 0x228621683e2913f 0x7da451c45f0975 0x7c2452c18102fe)) (q (w 0x10a425541818302 0xf3418b887d114f 0x10fc1cd85c50afe 0x12842de872f0956) (w 0x22a402380b89153 0x1d7c27585c709ee 0x22a604c84a10b7a 0x161a25ac16f0969))) (q (q (w 0x12ba455c43f0552 0x22a41e348ad8452 0x22a625085c50afe 0x322016c02d07e5) (w 0x2e20bfc18302fe 0x162c2e14183808a 0xf6c24f83e30b17 0xd941548650915f)) (q (w 0xfba458c4eb06c2 0xb2459c31b063e 0x13dc2e3402b8056 0x22d624f80b7005b) (w 0x4da45bc3db07c1 0x10ac25c48b983de 0x22f601684a09177 0xaa45fc2c107f1)))) (q (q (q (w 0xc6425c402b87b6 0x2282460c3a50796 0x110425a48a18852 0x231612582769187) (w 0x926114824904ed 0xd82407c041101d 0x3e4401407b80f6 0x144c28884d90a02)) (q (w 0xc02080b881f3 0x1b2c321807b0752 0x13dc05984f70306 0x7c408588a28007) (w 0x3e42d1824703ba 0x60c00187bf104e 0x15fc1e383cd062e 0x14bc27b875f0e86))) (q (q (w 0x171c2de85bb0b8a 0x7840d181ab0942 0xe36586430e0e 0x15fc07cc3a9078d) (w 0x1552401c4a10b8a 0x228e0058013001e 0x221e44383a90c29 0x6f419b84430955)) (q (w 0x231e0b884b4837b 0x16741e68133037a 0x1efc268851b104e 0x221c40786430d96) (w 0x15fc27b8183078e 0x16ec2e2872f0e86 0xc25085c70b7a 0x4ea001c0991152)))))))) (q (q (q (q (q (q (q (w 0x7d20dec0f1008a 0xea442a412f825e 0x221e45e80b28a37 0x4ea45ec0831169) (w 0x2152464c4a110e2 0x29410248cb872e 0x220e35c8882919b 0x161a467c2250b7d)) (q (w 0xcf22c3c2ff0602 0x10402384d30aba 0x161c1b080b906b2 0x13ac1e683c7062e) (w 0x13dc3af857f0306 0x21cc2e385bd0b8a 0xe00180990942 0xcf635281d10bdd))) (q (q (w 0x170a275c08d03e9 0x1fe22aec49f0b2a 0x4c15245ef889e 0x234618084aa90e7) (w 0x234e28b859b0885 0x16fc25588d102ea 0x1c1c4608875079a 0x1d0c2de872f0d96)) (q (w 0x12842e2857f0b76 0x23562d1845e9183 0xe04c80031181 0x2312460c4330909) (w 0x6ac28942298452 0x3c2c048c58346 0x235e37a80130016 0xe00188a90ddd)))) (q (q (q (w 0x81c454c265051d 0x160c27c882291b3 0x22ac114878691b7 0x23762c1857909f2) (w 0x174c3b6858909b9 0x137621f82ff0956 0x195c46e83cd10fa 0x8a23b6c6d90e36)) (q (w 0x1db2456c8ad0f66 0xe940d981a30356 0x11c34a48dd8736 0x9443b6469590fa) (w 0x14e413e827b046a 0xf3434a83371156 0x1b6438d865711b6 0x1a5646e839b074a))) (q (q (w 0x1cc23b6c225095d 0x26434a88db846e 0x1a5600186bd0e1a 0xde246ec43f05cd) (w 0xd7a46fc2c3014e 0x14ec13b48e186ae 0x13dc0c148e389e2 0x239e052861e91cb)) (q (w 0x1452474c72f118d 0x2094220825504b2 0x1cbc39585090956 0x13ce27784ed09e6) (w 0xf1c284c7df0b05 0x23ae1d4886e904b 0x1f9a366c4330d99 0x136c17388b1087e))))) (q (q (q (q (w 0x1b6438d8657010e 0x12ac26d88dc8fcf 0x15e427b872f0f7e 0x122409748dd8b06) (w 0x14bc2c483e107ce 0xbfc25585d90ba6 0x23741e6887d0602 0x1b6438d86570fce)) (q (w 0x4be0238041008a 0xbfc25580ab07c1 0x4be097870c8157 0xf3443e82ff0cf9) (w 0x1b6438d806b0a12 0x10fc41382e68603 0x15e427b872f0956 0x1b6438d86570b06))) (q (q (w 0x134c155867c87c3 0x1b6432b80870122 0x9540ee81f287cf 0x1cac47488a50a26) (w 0x2dc27784ed09e6 0x154c173851707ce 0xf9e36c871b0cae 0xf9c19b83010bf9)) (q (w 0x2aa180c3e1079a 0x12dc36740ab887e 0xe9418043e183ee 0x4bc37c88eb0736) (w 0x1c3447583a50736 0x1a5404c80030df2 0x1b3c18e83f28133 0x144a097c10b07b6)))) (q (q (q (w 0x1364220825704ba 0x1d0c43b84ab097a 0x15e42bb84f70e5e 0x1c6c32b83c70b06) (w 0x144a180c86f0db2 0x1364220825504b2 0x1efc0c184ab097a 0x13dc3978743101e)) (q (w 0xf1c2c185790aee 0xf9e36c871b0cae 0x1c3402280410601 0xb041714301904a) (w 0xc041f3870c89e7 0xc37c86950132 0x133c294872c8007 0xc062c788508133))) (q (q (w 0xa1f3c7b5095d 0x118c20040038922 0x21dc0c184d28803 0xea43984463911a) (w 0x19f63ea82768a13 0x1a561d2839b0a2d 0x1cb61d2839b0aa5 0x12ea293c5270a09)) (q (w 0x66c3ff47b58e86 0x3440e4819f1062 0x72619b83cc833f 0xcde0e581c302d1) (w 0xa5a3dfc2c906f1 0xb0c439429783a2 0x3c2ba47d5857a 0xb923f3c7190026)))))) (q (q (q (q (q (w 0x209e1a488258562 0xefe15e83bf06e5 0x1e3e3c782b505c1 0xffc1fc8199024d) (w 0x209e02788269063 0xb6a428c76106c9 0xb6a010c2e30042 0x1d841b04873856a)) (q (w 0x1fb41ba4761878e 0xac41a482dc8fdb 0x4b42394349809e 0x16ac446c3e30192) (w 0xb0c0538374914b 0xf1c3ac84b891bb 0x23a615b82e28eb3 0x2232308c08d0c21))) (q (q (w 0x1192446c3db08a2 0x5fc13d48eb8646 0x22ce45983ca91db 0x7d2477c02f0571) (w 0x144426c86c50226 0xc541f748f18a26 0x22ce45983198632 0x132a479c11703fd)) (q (w 0xaac1b248f58786 0x23e62bd83c691ef 0xbb61ca82ed0721 0x10741c8c4c30951) (w 0x23ee19f83d6872b 0x1e82410c4511041 0xcc16547a1886a 0xc6018885a8067)))) (q (q (q (w 0xdaa165c4450909 0x11161e385770e52 0x15f623a857d0799 0xab242dc32d05bd) (w 0xfe22a1c4cd0a86 0x66c05f45638ac6 0x66e42f85da817f 0x12e22edc0370251)) (q (w 0xf6c44a485f88ae 0x15b62b683f2912b 0x1144419878508e1 0xea4436860288e3) (w 0xcb423a4785902a 0x6460c88128902b 0xf8a47ec34d0909 0xd6c22248ff87b6))) (q (q (w 0x231c13e49018732 0x1d3425d48c7846a 0x24161a683d69207 0xe241b0490786fa) (w 0x38407181f08713 0x242e04a836c9213 0x162c24c490d8f56 0xa6c14f8772921f)) (q (w 0x127439585ba8ee7 0x244e27b80b29223 0x2456295859507e5 0xf1a331c6630165) (w 0xdf41e849178742 0x1d7c1b24919869a 0x247624e85bd1237 0x247e27c822f0f5d))))) (q (q (q (q (w 0x12742e384f90f5d 0x248611b84ae8f5f 0xdb2491c3970979 0x84439436d8f56) (w 0x1ebe11b87ae8f57 0x21ce24e891f0b8d 0xde21a1c34307ad 0x14e2192c377064a)) (q (w 0x246e12782771236 0x9ea492c2311099 0x75c246492789f2 0xdda150c2a1053e) (w 0xa8201cc3730072 0xa6c14f83630aca 0xa8634984910cf6 0x123601b838106f1))) (q (q (w 0xb1424780310f1d 0x1fd2162c0050822 0x12742e3869389f2 0x1dd61dd87748f1f) (w 0xe5c494c25b10a9 0x24b622889029257 0x20aa3eec2350fb9 0x12341ff482b846e)) (q (w 0x123620882c11062 0xa8615087730db1 0x16fa497c3a3078d 0xd3417249318476) (w 0x8418782b49267 0xef40fa493585b6 0x1e060df8780926f 0x1e1a1b6c35506d9)))) (q (q (q (w 0x1d7249cc25504b2 0xef40f9493b8422 0x24f6394872b012a 0x1f9e38c800b0fcd) (w 0x1c8c3948577122d 0x1a4c2f349178742 0x238e47180b28d27 0xf8a479c26511e5)) (q (w 0x2164323493f886a 0x38420b84070ca6 0x16ec2c7863701ca 0xf4153883490b3) (w 0xc09b82b70c7e 0x1034310864707e6 0x10d431b86530842 0x2164321889107ca))) (q (q (w 0x153c2c783550c76 0x16f42dd850b0e4a 0x38c07084990b8e 0x124432b80e501be) (w 0x1e26053878890b3 0x4da4a0c1b70f39 0xdf431b4943808e 0xea431d83770c7e)) (q (w 0x17fc42a8857072e 0x9143c7862d04ce 0x2e24a2c4910cae 0x802016c49d005a) (w 0x221a4a2c209128a 0x195c4a289478106 0xd542a749458922 0x12742de80e501c6))))))) (q (q (q (q (q (q (w 0x21e24a4c4910cae 0xdf4172494b8752 0xf9431f82a7069e 0x18ec24986430006) (w 0x11c31b85e91292 0x142c3928137007a 0x38425085c70b7a 0x124432b80e501be)) (q (w 0x37e4a2862110b2 0x38c07089110f61 0x244604a836e90b3 0x12ea4a2c0fb0295) (w 0xe8425c45298a52 0x124442c8656929b 0x100242cc0df0c52 0x14a4484411b8236))) (q (q (w 0xdea200c0df0c52 0x171c29781f50106 0x18fc3ac849d072e 0x96c14685ff01aa) (w 0x3842278401048a 0x195c42c862d01c6 0xb0406f86290922 0x46c3ff83f90c6e)) (q (w 0xb0432680dd039e 0x105442c862d0426 0x162c44840dd8c6e 0x195c32184350936) (w 0x194c249811b8922 0x23ac03b40dd81ba 0x17fc0d085e901a2 0xd4275879d1282)))) (q (q (q (w 0x14bc28581990062 0x171c1ff83f91062 0x194c08d849b080e 0x216431680e301c2) (w 0x37c31484910cae 0x37431086370582 0x1d0c36084b88237 0x113c01b849d0b76)) (q (w 0x195c1ff83f91062 0x37416080df0922 0x37631b811b081a 0x37606e89490c75) (w 0xae42a483570a1d 0xfc41f9843f063a 0x1c942a7858f1122 0x38424d85bd0b76))) (q (q (w 0x18c4072800101c6 0x124c32189490c96 0x124432b80dd0c8e 0x37607e81528003) (w 0x431280e30f51 0x37e12982768003 0x66a070c43308f5 0xdf43ba40e38416)) (q (w 0x46e204876481cb 0x1f1202fc20700bd 0x218c348419b87b6 0x1026487819a8803) (w 0x4d2275c1d71011 0x42c0bf818d0a4e 0x1da428345278d9e 0x1542294c0ef03ae))))) (q (q (q (q (w 0xf9400c84d906b2 0x4dc01484eb0b1a 0x7b415085130a52 0x149c1ed810b07e6) (w 0x1b3c21580ef03ae 0x10409b44eb8002 0x42a1410d821a 0x1cac3948936826f)) (q (w 0x12e426d88648a4f 0x150e000835b06ba 0x228a2a8c7c107e1 0x4dc1af458b8e12) (w 0x1d7c3f9835e8bd3 0x149c2dd45ff8e5e 0x52310c0950936 0x17e4007800b0026))) (q (q (w 0x16e639285b88c4b 0x18a61dd809d06ed 0xf8c18284390f0d 0x20da316c00107ca) (w 0x25c0fb46318582 0xebc25c463784b6 0x176000805c8c77 0x149231fc0011081)) (q (w 0x422545258002 0x133600084cc8897 0x1942268c00109a1 0x426d46438002) (w 0x134e00084d289b7 0x144a26cc00109b1 0x428a45138002 0x144600085108a2b)))) (q (q (q (w 0x55a26bc00109ad 0x445841578002 0x192e00087868c8f 0x118a326c0011189) (w 0x436244638002 0x194e00088f08ca3 0x22fa000c0011271 0x13642894657880e)) (q (w 0x1b16233847e8d83 0x12602484cd09cd 0x4c005800f0b65 0x136c17344cd8dfe) (w 0x9f4123864c89cf 0x12241f8464d84ee 0xdda3b2c58f03ea 0x3bc0f34769813e))) (q (q (w 0x1e1e20886e68eeb 0x158a3cec3830dcd 0x1bfa3d4c4310f0e 0x12a23cec7a90f3a) (w 0xa14140879d0f0e 0x1e7608f84028f0f 0x1ea645f88570de9 0x16f4271875f0fd1)) (q (w 0xd3423d47c18b8e 0x1c623e2c42f0862 0x13523f4c5f903a2 0x1c22404c5df0e5e) (w 0x4d407580ef07d2 0xfec1fc8103059e 0x16f2167c42f0862 0xfe2420c4a109be)))))) (q (q (q (q (q (w 0xee21883fb0076 0x10c4092883d0805 0x21661aa890c907b 0xadc16488638dea) (w 0x2541bc88d690cb 0x127c2e3852f03ee 0x100c081813f032a 0xbd4177843110ca)) (q (w 0x1a8c01d824505f2 0x7c20cac71d107a 0x14bc3af87b98f72 0x40c24f85c70b7a) (w 0xe12432c71d0d46 0x219420182d30592 0x10c401d883d032a 0xb4c3734195848a))) (q (q (w 0x1b9c1608862870b 0x49a41ec2b70e3a 0x10c441e8403027e 0x1b9a41ec1ed02ca) (w 0x1c74218883d0f52 0x1e1c14081950f0e 0x235c1be86e6832b 0xea41d786ff0503)) (q (w 0xbe417a82ef10aa 0xebc1bb88d68f53 0xbe417a82ef072e 0xfec16886e6907b) (w 0x235c0fe83d706e6 0xea41d7883d0dfe 0x186c3d48855072e 0x10c40ca86a304ce)))) (q (q (q (w 0x91417c82f505de 0x1e1c38e82850506 0x42c29081e6832b 0x42c3e141fd83ae) (w 0x1e1e08588048a43 0x11443d4c0470fd1 0x1a8c08589030272 0x142c12281a104ce)) (q (w 0x654388849f0b8e 0x1bfc48386e68f87 0x186c43083a911ae 0x1c640e786710f86) (w 0xe5c2dd87430e76 0xa0c12288550932 0xbbc17a82f9050a 0x1e82142c1950e22))) (q (q (w 0x1c4412281a108a2 0xeb431f47a1832a 0xaa43e1c4bb097a 0xf8c30d81d902ea) (w 0x99c0f381e90336 0x1a8c3c887250e86 0x4ec0fe85070a0a 0x11c248868b01de)) (q (w 0x7440e786250ce2 0x1b440d087a10e32 0xbbc17a82f9048a 0x1c740ca871107b6) (w 0x123c3844195850a 0x656142871d032a 0x1f14196888f0999 0xbbc218841708f6))))) (q (q (q (q (w 0x66e21782f905ea 0x40c08581ff0d45 0x66e0cd86e683b3 0xfa40f4c2a706c9) (w 0x76409a80eb03fb 0x171c2de850b0ebe 0x66c23c828b0936 0x10bc0d0848f0e3a)) (q (w 0x143a0cdc671032a 0xc5c19d855b0712 0x211c23a84b90876 0x109c26483c308a2) (w 0x1d0c2d587190da2 0x16f42dd85c30ebe 0x684247871d0936 0x1c240cd81d300d6))) (q (q (w 0x186a142c16502be 0x8941d4829101a2 0x1d0c22885bf0972 0x156e38e84990b76) (w 0x1cbc3d0c76d0521 0x1bfc06b849f0b7a 0xa022adc71d0ab6 0xcb41cb83d710ae)) (q (w 0xbbc22884750972 0x16ec3a182f905ea 0x1c6424f85c30b56 0x10415c48058e3a) (w 0x151c083813907ea 0xcbc1cd872d0c96 0x12e421d843d043e 0x211c2df894d08ea)))) (q (q (q (w 0x1b4421384510e76 0x1d0c2d58805099a 0x16ec2e1850b0b1e 0x156c144849f0b8e) (w 0xbe417a82ef0342 0x5940af81d3032a 0x19c4384819b0e32 0x1d62083c71d050a)) (q (w 0x192a0cdc6f50742 0x123c0834285887a 0x42c31041078e12 0x156e09481fe8513) (w 0x4d2402c10b0271 0x142c077883d83b2 0x126c00185c70d16 0x19c41ee81950342))) (q (q (w 0xadc4224863820e 0xd3c38c842505c6 0x11c2fc86e703a2 0xf7433883eb007a) (w 0x76409c4865820e 0xdf42ae886483b3 0x762432c4970dce 0x218c37f88650946)) (q (w 0x235c33881950342 0x76617782f505f2 0x128e07782070d15 0x142c402813b0d46) (w 0x684432849b0b8e 0x216a431c1070ce2 0x11444228475056e 0x1b9c0e88719084a))))))))) (q (q (q (q (q (q (q (q (w 0x4ec01e80470bf2 0x142c2c785ab054e 0x16ec2e180ef0812 0xc24d868b0b8e) (w 0xfac0d08863099a 0xbe446b867107ba 0x41c24b82ef05ea 0x14a409a41d983b2)) (q (w 0x1a8c345810b01de 0x41c0d0820f042a 0x5d427544098ce2 0x75c29081e304aa) (w 0x14142c7872b0f22 0x3bc283872507c6 0x176c10041e387b6 0x78c351850783fe))) (q (q (w 0x10241f5819502ca 0x41c33881d90e3a 0x6540d080ef107a 0x1c742048671020e) (w 0x1c74248868b03b2 0x38c2ad41d983b2 0x7dc25b80c881c7 0x1414395858f0a4e)) (q (w 0x42c04a80470272 0x1c640e886250a0b 0x38c351810b0b52 0xbd417781650342) (w 0x19c41f5819505f2 0x1ea2071c1d9020e 0x684457813b086a 0x41c24f85c70a16)))) (q (q (q (w 0x176c0ff45218ce2 0x6540b28529910a 0x12dc0fb455b87d6 0xa2404a83e08bb7) (w 0x163c2ad86a30216 0x127c2e385bb0a5e 0x38c38e81d90ce2 0x59428340e3820e)) (q (w 0x4d21f0c3eb032a 0xf84351810b03c6 0x684071868b01de 0x1482071c671020e) (w 0x102438e867101de 0x1fa20f1c10701c6 0x1a8c282810b0b52 0x38c0f1868b040e))) (q (q (w 0x684338810703b2 0x10d40fe870881c7 0x170c3af85ab108e 0x1c74217849b0b7a) (w 0x6840a381410432 0x41e07181cf0e32 0x13320a0c75d0dcd 0x1b9c1c183810336)) (q (w 0xbe417a82ef0282 0x3543d0414188a2 0xdf437a863b0c36 0x16ac23a83390dfe) (w 0x16ec2e1872f0e86 0x1c7422884990b7a 0x20fc37f41478282 0x11d41cb832d0672))))) (q (q (q (q (w 0x170c3a185ab1066 0x114417c82ef0b76 0x50438e81470936 0x18940e78719020e) (w 0xbbc17c82f5039a 0x1b9c0d0819501c6 0x133419c857c820f 0xbe417a82ef098a)) (q (w 0x31c443414188a2 0x51c42b83b2828f 0xccc1c4850f0ae6 0x12ec42384750876) (w 0x1d7c3a185ab1066 0xf0c2de85bb0b86 0x50438e84c90932 0x1c6422886d1084e))) (q (q (w 0x7340e78625020e 0xbd417781a101c6 0x83c09e40e385f2 0xb1420883fb0952) (w 0x41e07187110862 0x4f609c810303fd 0x41a0a0c0d707b1 0x158c37f84c50706)) (q (w 0x1c4421886e70822 0x20541eb410781c6 0x186c0f980d5096e 0xdbc421848b072e) (w 0x1ca43a185ab1216 0x171c2dd85c30a5e 0x2b20a3c095093a 0x59409381cd00ce)))) (q (q (q (w 0x33a033c19505ea 0x3540338035006e 0x24dc42183970c36 0x14bc39487430206) (w 0xadc2e385bb07fa 0x1a8c04a8147093a 0x1c4445f86f50342 0x1c64218819501c6)) (q (w 0x19e083871d0f8a 0xe5c394835506d1 0x35c24e83d70b76 0x47c15b81d3069e) (w 0x1f1403383fb07f2 0x22fc37a816502be 0x1c7407187110862 0x1ca43c14067820e))) (q (q (w 0xfe415b849d0b76 0x22fc37a81070e3a 0x133407187110862 0xbbc17a82f900ce) (w 0x2b604a852680cf 0x2212033c0670dcd 0xb3c1b6868b0106 0x1a8c1fd811f0ce2)) (q (w 0x12642e3850b10b2 0xadc37388bf0dea 0x1c4421881950342 0xfe4083871d01c6) (w 0x10c4071871100ce 0xd406a80ce80cf 0x49c30d8397006e 0x40c09f84cf0a4e)))))) (q (q (q (q (q (w 0x1a8c04a819502ca 0x105420681d28337 0x16ec0cd840283b3 0x1c4424f85c70a5e) (w 0x1c74033843101c6 0xbd417c8281020e 0xc345419b85de 0x162c1cb87cb0c42)) (q (w 0x1b9c0688407019e 0xdc01a80470bf2 0x19c4093861b0272 0x684081813f099e) (w 0xbe417a82ef02ca 0x1a8c0718711032a 0x100c01ac1070e3a 0x142c297819b099a))) (q (q (w 0x38c388849f0b8e 0x41c38e80670862 0xe1417782f505f2 0x51c38c403780ce) (w 0x1b9c160840d0dea 0x41c38e81a1056e 0x1a8c03380e30e22 0x40c26740d1806e)) (q (w 0x10c41dd84030c36 0x12ac225862c8337 0x121c1ad835d10be 0xdac017810504aa) (w 0x2540a38621127a 0xf5c1cb819b0dea 0x1c642c580d7069e 0x103420381d90ce2)))) (q (q (q (w 0x5940af81a1082a 0x109c17c82f505de 0x1c942e3852f0da2 0x1d0c39485bd0e5e) (w 0x38c388849f0b76 0x34437381070e3a 0xde01b80670d46 0x10c420182c10dcd)) (q (w 0x1342068c0e30e22 0x19c42c58549037a 0x1b9c20a84070576 0x12e41ae802f063a) (w 0xe84429836f0a4e 0xd406886f5012a 0x1ca43a18037099a 0x171c2dd852f0a16))) (q (q (w 0x1b440d086a3093e 0x41c38e80e30e22 0x19c17782f505f2 0xde112884c806b) (w 0x100c10282b70fb5 0x22140418722828f 0x51c08187cb0d16 0x105420386710b16)) (q (w 0xbe417a82ef0342 0x16ec39485c70a16 0xe84083871d0932 0x10c40ca80e30e22) (w 0x1f2c34541478dce 0x1b9c203858b0006 0x344081813f0ce2 0x171c285814711ae))))) (q (q (q (q (w 0xbd417781a10932 0x1c74071871105f2 0xdc14840d1820e 0x162c3e5868b040e) (w 0x103420380d70e32 0x4e402386e70bf2 0x171c2de850b0e5e 0x40c09f8671093e)) (q (w 0xbe417a82ef0342 0x1c740ca80e30e22 0xde06886ff020e 0x24c2a184370955) (w 0x6f41cb836f06d2 0xb4437a858b07ae 0xbbc160840705a6 0x1b4421382f905ea))) (q (q (w 0x1ca42de872f056e 0x1b9c24f85bb0e86 0x68438c81d301ae 0x34437f816502be) (w 0x38c38880370806 0x19c4083871d0862 0x4ec251813c806f 0x1014206858b0be6)) (q (w 0x684338803703a2 0xbe40718711032a 0xd403382ef05ea 0xd420a86e6806b) (w 0x21c4071871100ce 0xd6083871d093e 0xbbc17c88970b15 0x101c25085bd05ea)))) (q (q (q (w 0x1c7407187110e32 0x1b9c01a8479020e 0x1c4421883fb006f 0x173c1b6406781c6) (w 0xfe415b88bf0dea 0x19c01d81270862 0x65401a828b02ca 0x38c38880370dce)) (q (w 0x204a01ac1070e3a 0x171c2dd852f0e52 0xadc3518095093a 0xfec1fc8103023e) (w 0xd421888bf0dea 0xdc37381070e3a 0x172201ac0e30e22 0x8dc01a86b90342))) (q (q (w 0x139a01bc0350d72 0x122c3d8403b862e 0x3460d0877a80cf 0xf8a071c20903fd) (w 0x192a083c17302ea 0x20c1024127831a 0x249c2d7413b848a 0x4fe22a864a827b)) (q (w 0xde01b84910e39 0x1a2c01a87ef0d71 0x17742754035806e 0x8e411580ef11fe) (w 0x1a2a01bc4350bd6 0x57e24881478fd6 0x93c39d891f0bcd 0x65611d85ea82e7))))))) (q (q (q (q (q (q (w 0x164c47f812d07e1 0x1624452412d8e4a 0x17342e985d50b1e 0x91439d419b87b6) (w 0x9d439d41bd8e86 0x16942f1884d08e6 0x16442c785950e5e 0x17c20e9c451086a)) (q (w 0x1ddc39f81d9877a 0x12aa0f1c24f012a 0x74c422419b8336 0xf6c077893e83fb) (w 0xe841ba86f484eb 0x2dc1e58083072e 0xd4433885f9008e 0x11f421082d105b2))) (q (q (w 0x10bc2188481065a 0x13dc2bf86e7006a 0x1bfc24c85c70b8a 0xa0638c815f0e3a) (w 0x1b9a145c2451195 0x10c42408281069a 0xa0638c8035085e 0x1c72148c3a11221)) (q (w 0x11fc196815f111e 0xaee2178431006a 0x1bfa064c1030191 0x1c6435c84c70576) (w 0xe9422d84b88577 0x76c0c184d2858b 0x138c27b86d103ce 0x57c38e84990b8e)))) (q (q (q (w 0x1cb41e341db81de 0x22bc086843f03b6 0x142c368842701de 0x12642e2857f0b8e) (w 0x14a20edc15f0e3a 0x21543518245040e 0x1a2c00183a10512 0x1c24338871103b6)) (q (w 0x1b9c20b8421081a 0xa0426386ff0576 0x57c38e81650d72 0x9cc47a41db8e32) (w 0x117446186c083cf 0x93c481877b10d2 0x1cbc29786d1084e 0x171c27c82290b7a))) (q (q (w 0xa260af871d093a 0x108423f834d0995 0x9cc01a842f0862 0x79a15dc6e702be) (w 0x4a410241e782be 0x94c30d80e5014a 0x1a8c3c78165048a 0x2e402080450512)) (q (w 0x1c7424d85c709ee 0x106388867102be 0x1d7c02087410de9 0x57c38e849b0b7a) (w 0x3c415583e48083 0x1c2402086fe81e3 0xd3423f8417081a 0x1b9c15d81e70dfe))))) (q (q (q (q (w 0x1c6401a842f0862 0xf4a01ac28103b6 0x115c23a404186fa 0x4242694165862e) (w 0x24c26d41db8a22 0x55c28140898112 0x79e21d84aa8127 0x1c22140c5bd0e5e)) (q (w 0x1cbc01a8493103a 0x57c38e849b0b7a 0x24e0498114806b 0x144a01ac035028d) (w 0x17fa08ac2510496 0xd4c240414786aa 0x6140c683f082bf 0xc6c18e84b8830b))) (q (q (w 0xa2614d81368497 0x4da15dc24f0975 0xd3416d41378032 0x103416d42cf881a) (w 0xb4e09283fe85a3 0x98413280e902d1 0xbbe01a82010406 0x12f20d2c1a50a21)) (q (w 0x69c28842f584aa 0x6b40d241a7835e 0x6b607481fe834b 0x5a20d7c10b07e9) (w 0xd43ff4169806a 0xc5e01a884885f3 0x70202fc03500bd 0xd413141c1806a)))) (q (q (q (w 0x2e01a800a84c7 0x4a007c035001d 0xd40cf4013806a 0xcce01a8336833f) (w 0x1e0219bc0350fa9 0x131c02f4035806a 0xda600585b486bb 0x16b21b6c24d0a25)) (q (w 0xe160058013001e 0x98a1dec44f0905 0xf2e26381cf0176 0xda6009800f06d1) (w 0x80a1e9c42111f9 0xbba1f0c0e9105e 0x5a21f2c1eb01f6 0x120a135c26d04d6))) (q (q (w 0x5a2136c34d0842 0x6a43bd440384c2 0x9942014409849a 0xfee19383fa8807) (w 0xb72213c3830eb9 0xbe2217c3450562 0xd54415443191e6 0x112e03e853e886f)) (q (w 0x1b6c111807f07c9 0x7fc08b811d02d2 0x7ac07d80ff0806 0xd842b285d70eda) (w 0x2074386407f8cb2 0x1d4c1e584930e3e 0x15941d085d70e06 0x1c06183610ea2)))))) (q (q (q (q (q (w 0x20c03e844b0db6 0x1af403f865906ce 0x2182003c35510ae 0x99c2af861f0e86) (w 0xd544428361048a 0x124442b86bd000e 0x17944194007886e 0x17bc23e407d8ade)) (q (w 0x73c20f807f851e 0x10d4257868d044a 0x1d0c2eb84330fee 0xd842af85650ff6) (w 0xd5433c848f0d0a 0x1c21b88570d1e 0x3ee16682de800f 0x1a3a0b4c4930e19))) (q (q (w 0x215c00382110412 0x88e21a87fa800f 0x196406a83cb0e3e 0xf2e04a8916859b) (w 0x10dc35e82cd0e06 0x1a9c1aa856b0c3e 0x1ce2166c00710ae 0xd541b183e5900e)) (q (w 0x11d62b6890a8897 0xd821d1c3a30889 0x5a21f2c35507ca 0x12a20b4c2cd10ae) (w 0x11ca166c41f0982 0x4441f8416d82da 0x10ec142444588aa 0xe842bc83c6850b)))) (q (q (q (w 0x12440b444558ebe 0x11da23cc67f02d3 0xd3c2f681b9027a 0x1cf4485413d865a) (w 0xb9416d803d056e 0x10d409e844b054e 0xe0c04a842306aa 0x93c3f288570d1e)) (q (w 0x109c262868d0cf2 0x11e442b868f0486 0x4f600381690cee 0x25409e89170d05) (w 0x4f600381690cee 0x1c0b4c3e50d4d 0x4f642b813d042e 0x19da0d4c1a904f5))) (q (q (w 0x4f4003c00707ca 0xfa2225c82d027b 0x11e620d81010566 0x1d42251c3390799) (w 0x121225bc08f075e 0xe0c48244d1868e 0x139e20984a889b7 0x13ae07380e90295)) (q (w 0x1e321b6c24706d9 0x1eb4283450384a6 0x83c33b450583fe 0x354301450f842a) (w 0x14a6121867e8a43 0x14fe3cc803502a1 0xffa2a1c7431065 0x100c0ff43fb87f6))))) (q (q (q (q (w 0x2c00785568a93 0x99c0d6455b8026 0x102c20686ea8acb 0x15b63e4836a8ad7) (w 0x18c209fc453027d 0x130426d445386fa 0x15be14f864289b7 0x10c209bc29d026d)) (q (w 0xa6c3bf429d8426 0xa1621482848537 0x17a209fc42b027d 0xa409b44318ade) (w 0x15f601e88e8826f 0x162e1a2833f0015 0x25423a84890f6d 0x25c2b6863688eb))) (q (q (w 0x1e442dc4097875e 0x1696208867e8adb 0x49a2d4c0e90405 0x4ec13b4127863a) (w 0x1d8a09dc22f0166 0x8cc289422f854a 0x15941f045b9844e 0x159628a88d487c3)) (q (w 0x173e0e78213051d 0x9c22f2c4f70fa5 0x1dd20aec15902ba 0x3bc47f858d09c6) (w 0x121c48a427183ae 0x11d424587b703ea 0xf4223ac10b012a 0x119c240458d867e)))) (q (q (q (w 0x17ae0c4864a8bd3 0x9ea2f7c5b90c99 0x17bc12681a38346 0x1cfc0ec84bc8bdf) (w 0x68e12881a283b3 0x163c2de87251119 0x17c62e185ab0b76 0x9f413b81b106d9)) (q (w 0x12e40c6845e8363 0x16e412681a884fb 0x6c628b81a98362 0xdb602580510ae9) (w 0x117e29f826103fd 0x6ba28bc5210cbd 0x47c07141af8aba 0x1486127865c81c7))) (q (q (w 0x14fe160841507fd 0xdca2aec23b1099 0xdea2fcc37d057a 0x11841fc461b9076) (w 0xb041f7870e8c43 0xadc216842b0dca 0x10a425585cd0b1e 0x229a214c37f06e6)) (q (w 0x10b624e85bd0e5e 0x10a621486258e36 0x1bca316c0c70165 0x202445d44298852) (w 0x12e2318c4910d12 0x10ac318871b0e9a 0x802214c429072e 0xea41228619014a)))))))) (q (q (q (q (q (q (q (w 0x18c621588bb0976 0x219a312c4910c49 0x178c3184637841e 0x1c1c21582690b2a) (w 0xb0438782b7091e 0x9a42ee88a08bc7 0x1c1a2eec42b01de 0x84433785dd091e)) (q (w 0xb0438782b70bc6 0xdd405286188bbb 0xde22f1c3970752 0x22ec2f384f70fe2) (w 0x1b941c085dd0bc6 0x1894344842d0e36 0x1a8437984290dfa 0x10b620883f88853))) (q (q (w 0xe422eec4350e69 0x4140ed4391841e 0x178e182844283b7 0x8e440f80f30a45) (w 0x98c11f833281e7 0xb205dc0bb062e 0x199c2fa8239808e 0x98e1dc858c847f)) (q (w 0x23ea18bc3b90bf1 0xb3a291c37d0772 0x1f9c1c282a3066e 0xdf400780130016) (w 0xd0e1dc8342870b 0xdcc2c6c3bb0151 0xde22fcc37d0ed6 0x641b2458d8b1a)))) (q (q (q (w 0x160c27b80b90c4b 0xa8a318c5790ebe 0x1c9a31dc0a7013e 0x9432346438476) (w 0x193647b80b30172 0x178232cc0d700ed 0x114441085df025a 0x4b621a83db1066)) (q (w 0xd8401280190add 0x19c605980b906ca 0x2dc013802907e5 0xa941b940278056) (w 0x1d3c2e984ac8057 0x3f607e81488d17 0xb320a4c3970971 0xc2436242cd86fe))) (q (q (w 0x3a41ff430985d2 0x13aa350c63d0582 0x151c28846a3839e 0x5c409a46b98572) (w 0x171c28580ed11fe 0xeca076c5bd0e4a 0xc6c32541718eae 0x1b461ac83608d8b)) (q (w 0x1b6a373c6950229 0x21441e246f58932 0x1c2612a84ba8dff 0x1c3e1f888ef07dd) (w 0x1c4620388570d41 0x15341e281a702c9 0xab420d832f0a8a 0xa9c00d83e90536))))) (q (q (q (q (w 0x16ac1b0836506ae 0x170c3e0875f0afe 0x193c07385bd0b8a 0x10cc0f2822b0c72) (w 0x124c2da88410876 0x4400486db0c8a 0x2436d849d001a 0x1b6c3bc800d0022)) (q (w 0x59600680110012 0xce423b87df0b5d 0xf402981a1002a 0x864211814f09d6) (w 0x340048011034f 0x59431c80e901ce 0x15542b684e083cb 0x242a68165091e))) (q (q (w 0x189a115c011001a 0x114115829b8922 0x2400881e50a9a 0x5920f2c165001a) (w 0x14c0ea422b8922 0x17420a7c14f09d6 0x8ac2da823101ea 0x123c2aa81e50ae2)) (q (w 0x59400680090022 0x123c21a855481eb 0x59400680090022 0x39c0ad814e83ab) (w 0x3d20a7c16101d2 0xc9c41840f583aa 0x9c432484110ac6 0x3400480110a9a)))) (q (q (q (w 0x16d40d381ed02c2 0x123c0ea85550922 0x34004801108d2 0x59431c80e901ce) (w 0x18341d4873482b7 0x16a41f081d5014a 0x440ad85a1041e 0x56e0b2800d0012)) (q (w 0x53a0d3c2310535 0x18d431184230422 0x123c2aa8571034e 0x44234863902ca) (w 0x5320d3c00d0012 0x68427b86510eaa 0x93412385d90a22 0x19f425680f30fb2))) (q (q (w 0x193c31980e901ce 0x53c10b85b503ae 0x3d431a86230846 0x594247855503aa) (w 0x69c2d084690c72 0x34004815b0ae2 0x56c2b882370022 0x3ce00680090022)) (q (w 0x3d62628219084d 0x1a8441882b70a3d 0x4400680090b42 0xde01b85ac829b) (w 0x3bc10785a1029a 0x3d42a682150b6a 0x3400480f30c82 0x104401b414d8022)))))) (q (q (q (q (q (w 0x83c2da85a1029a 0x34004854d042a 0x3cc32080f50022 0x16140de81ac806f) (w 0x153413882750b42 0x10442d6843501ea 0xe0c26280370952 0x2400880f30c82)) (q (w 0x15542ab829b001a 0xde00680090022 0xda0a6c0d51095 0x11a41fd4037891e) (w 0x155a0a7c16101d2 0x440a7815b8822 0x1fe20a7c00d0012 0x173410881ad0e86))) (q (q (w 0x11440b9884d0b42 0x188c118814f0b5a 0x4401b85710fc2 0x12442da800d0012) (w 0xde00680090022 0xde01b848f0c89 0x89401b85bf0db5 0x53e0048011001a)) (q (w 0xdc0b2c8570db5 0x5ce00680110012 0xb042d68451035d 0xdf41dd8375056e) (w 0x20c04686390c02 0x1b6c0798641110e 0x340088009006e 0x4404081ea81e7)))) (q (q (q (w 0x1682040c0e70012 0x84c2a6820701e6 0x5cc2c0814f0102 0x20600680110012) (w 0x12aa073c2c10bf1 0x8dc2df40f38866 0x1b6c0408571029f 0x340088009006e)) (q (w 0x69e12d88928103 0x126c2e384e30c85 0xdc36d80810b6a 0x6be00680110012) (w 0x6f605282670409 0x16b439d862d1065 0x171c27b86390e22 0x1b6c24d85bb0e86))) (q (q (w 0x16840de860d006e 0x3a40b98581035e 0x5ce0048011001a 0x1cbc0b9855d0aa9) (w 0x2042da849b0b7a 0x4400480370db6 0x3a409d4173801a 0x126c2e384f709f2)) (q (w 0x1b6c04085b50ae2 0x440048173006e 0x21cc2d040e9801a 0x2042da857101d2) (w 0x4400480370db6 0xdca01bc173001a 0x14c170408186fe 0x4ee1c0855681d3))))) (q (q (q (q (w 0x6be1e081738056 0xdc17882f70786 0x113c216855683ab 0x6d43be87930b5a) (w 0x8ba0ebc037054a 0x24942da41e58826 0x1cbc24784910aaa 0x7942d685030bbe)) (q (w 0x2041cb81d70a9a 0x183412981d5099a 0xbac17882a505ee 0x4ec1bc41d5806e) (w 0xdc15281d5014a 0x9ec27285368277 0xe5c0b941d5849e 0xdc0da81d502e7))) (q (q (w 0x5ca0ebc13b0b42 0x108c07441e5806e 0x6e400a855b0702 0x75c2a681e503aa) (w 0xa8c17b813b0b42 0xdc17582f1054a 0x133209dc6f501d3 0xe5c1dd84bf1022)) (q (w 0x75e18d82b883ab 0x23430681d506f5 0x15fc13d88870106 0x16ec2e284f90e86) (w 0xbdc127813b0b8e 0xdc17582f1054a 0x1e7209dc0e90db6 0x1e3425f85ad089e)))) (q (q (q (w 0x15343a68037054a 0xdea0dac77b036a 0xdc1528397128e 0xf1a0eac0e90db6) (w 0x13320f2c5c50afe 0x2941bd83bb11f2 0x7540da82530c1a 0xbac17882a505ee)) (q (w 0x168407486db006e 0x101c2ab40e98276 0xfe40cc84648277 0x1de42aa419987fe) (w 0xbc40cc813b036b 0x1b6c2348037054a 0xa94178819902b6 0x22d209dc469006e))) (q (q (w 0x756041815b807a 0x16ec1b987430291 0x1b6c2ab84a106fa 0x124c0da86da8293) (w 0x2942d041b58922 0xe6c1bd860d0002 0xa0416283970752 0xa6429a881f0972)) (q (w 0x16d42288037054a 0x1d0c2de872f036a 0x4ec2d684990b76 0x8562a3870e83d7) (w 0xcd41ab82178aa6 0x1e543fd858f065e 0x15541ed84350ffa 0x14d40f585cb091e))))))) (q (q (q (q (q (q (w 0xbac17882f70532 0x16b42288367006e 0x164c06441eb8276 0x2a42f0820f03fe) (w 0xeec1bc85551066 0x2041bf848f072e 0x9140748883054a 0x133409d85ad08a2)) (q (w 0xbdc17582f103d6 0x7ac2668149006e 0xbac17b82f1054a 0x4ec2d68451006e) (w 0xbdc05281ae8153 0x3261e1803705e2 0xdec09dc39710f1 0xdc05482a50192))) (q (q (w 0x1e3420885ac8193 0xbdc41487430ab6 0x155401b82eb05e2 0xdfc1cb84a9091e) (w 0x3242668081098a 0x3a444182a5041e 0xdc17582f705e2 0xdfc2c640c98152)) (q (w 0x32401b82a50102 0x133405488788193 0xbdc17582f10192 0x32601b8173006e) (w 0x13dc15287f106f5 0x1b6c01b849b0b8e 0x1d0c05489230192 0x32436d849b0b76)))) (q (q (q (w 0x235c24781648153 0xbdc17582f10152 0x6542aa40c9806e 0x112c2a640c98192) (w 0xbdc05488d70192 0x2a601b82f105d6 0x2a605481b50b69 0x50201cc3b50071)) (q (w 0x23b2064c4c706a6 0x1b5a074c3db030a 0x50611b84b10f66 0x52620882bf0f55) (w 0x1882074c0e90c95 0x131c2e74165858e 0x6561da837682e7 0x5da0d7c2c1059d))) (q (q (w 0xacc23c82e5068a 0x23c1aa83a282ef 0x7ae468888e836b 0x68c115c6950a25) (w 0x8be22484d08347 0x2a118c3a10e61 0x522123c337057a 0x10b40cc82e90646)) (q (w 0xc8418583688293 0xd2c1db424d871a 0x1a2138c3d507b2 0x94c1f3419d833a) (w 0x207214dc23704eb 0xace39082ad8e8a 0x20ca15fc41d0cfd 0x85a163c5470e5a))))) (q (q (q (q (w 0x144210bc8891166 0x27401542cf842a 0x1542015c3770146 0x86a04ec52f0b26) (w 0x10d40a040a3814a 0x11a41ee814885c3 0x19fc16084110706 0x842da43218fca)) (q (w 0x3d607a867e864f 0x66a19bc21909cd 0x11a431787e5086a 0x3d419cc65b0d0e) (w 0x129c29480f58d1a 0xfcc2be80ae8697 0x14ac296859509ea 0x53430284cf011a))) (q (q (w 0x42c346867f069a 0x864287865b0672 0x1a141ed834b0952 0x1314343837f091e) (w 0x35418682708673 0xadc30282db0f56 0x143c0858475012e 0x13141c18243069a)) (q (w 0xafc33f865b06aa 0x1a1c247800701ea 0x19fa003c3390d02 0x10d42f84097869a) (w 0x9c642b868e81eb 0x121c1b042bf800e 0x42c1a5c3f10673 0x16ec2c785bd0ebe)))) (q (q (q (w 0x6f21a9c65b093e 0xdec15b83f50206 0x18141a98677014a 0xe5c2c7862f0d02) (w 0x127c2dd87431066 0x1a3434380070d1e 0x192c25a8846837b 0x95c1d683b1050a)) (q (w 0x16ac41981bd04ba 0x170c140872f0e86 0x127c48185bd0b76 0x1a1c15f86890cf6) (w 0x1c347868d0c5e 0xd4e1be867e837b 0x18fc26b81851205 0xd5c2f183050b32))) (q (q (w 0xd943e7823d090e 0x19ec2df83610956 0x16f4397875f0d12 0x11a424d85bb0b1e) (w 0x11ec0e18466860b 0x6f41ee830486eb 0x6f6003868f0d0e 0xd04182c16308cd)) (q (w 0x12b4219848508fa 0x126c2de872f044a 0x35c11c85ec8683 0xe5c483867e8747) (w 0xe8c149824510aa 0x1a042638341098e 0x1c347865b057e 0x40c41d82048683)))))) (q (q (q (q (w 0x189c20180470272 0xa435c43b78cb6 0x201407684fd08ba 0x19dc08586cf025e) (w 0xccc2f6821d076e 0xd040d081d10396 0x16ec27b850b0b1e 0x1a24313849b0b8e)) (q (w 0x1a14343865b057e 0xa6003868f037a 0xa434680f50935 0x1a1c32d81bd0d0a) (w 0x132014c0070d1e 0xd543b0404d839a 0xb04422868681db 0x163c1b980f5856e))) (q (q (w 0x1a1434683810b9a 0xe8439141a1891e 0x2543a841bd812a 0x1a3c1e5850e843b) (w 0xd06246867e857f 0xede32d812d0d0e 0x4341b0812f0add 0xaac285875f0b1e)) (q (w 0x15e42bb843f07be 0xf1439986ff0b06 0x4be1ba8484821b 0x10cc49a83010ff9) (w 0xefc086832d025e 0x42c1ed80990c0a 0x19fc20e848d0d0e 0x196c10786890986)))) (w 0xafc340850f0432 0x4cc3dd0d1e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262470492037476332793527459884),(1,1026920227353051177),(3,9187514500329663529012),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(14,846777897163235461),(16,8560262142083443769477),(19,13209129821303330324487),(20,70126184053338429638115380),(21,8191327264454925869188),(22,991240),(24,127558852092039),(25,1035941177416278153),(26,869296994543542434),(27,1335409),(28,1013430327178879111),(29,2150170653798360943369593620054020),(32,68010194889103605864071327),(36,19948751844240868136501252),(38,70124818809616195195641989),(45,130303671771268),(46,8518874505234591041990775959371793),(47,77380144655275140729553056),(51,1396161518579933222),(61,22817202195),(62,188573828309086),(63,7748514366741540756574026067280048),(64,1121520017173307590),(68,1842020080779714564),(73,262474118076930293647676858374),(75,1085491219281641524),(76,40047374851395754056721077030185844788),(78,130881752627246259625189414),(81,64986847187275520993910935),(84,80273342496881),(85,55531914534989),(86,1860038328989442086),(93,5192893613642961807120188782674079),(95,131403989049519),(100,8892344074404938391697),(101,70126220906302428157116551),(102,8523260544995784310824),(104,97314899763262),(110,70124486732196270763475077),(111,175926223011871),(112,9445818464106941382765),(113,1040435979809628329),(114,1013428127148531847),(115,69823768085962437155766406),(116,3992268969581000625998529772953209533148643372),(118,6510329943),(120,1603336999258103813),(121,3113197),(122,886430055307623996066630508596),(123,10773132750418941878276),(124,23623114783),(125,4706088545150464936051577227116678),(126,55617081735402543207481477),(131,1603336999258267693),(138,1819512527936544812),(141,8523427204579471057065),(145,1040435979876753583),(147,2251609936497299083896645445173292),(148,1035923583082487942),(150,508963389520461865),(151,633898146602654646518383493313),(153,25635987503),(155,3689691127350883926025),(157,14966071358),(158,11342110772),(159,279808000370424893023302664236),(160,62129655259177),(163,27985109069),(164,616566683673625961724223496390),(166,77379554463065167451660447),(167,991297),(171,1769972931565568044),(173,9194905622),(174,105015575683230),(175,77380144857966263972266129),(177,12685050031),(178,1085495069049020623),(180,136351656640599),(182,13577312605488510509093),(184,2150173131189928875084353894891550),(185,72846082535913771379368105),(187,39881545959620071414608820899624845445),(191,1612345298225864751),(192,11437229051170506792998),(193,18790817797),(194,1612345298024652847),(195,1396146124410445839),(197,175926222970928),(199,128452426897000134244352014),(200,1035925232349929606),(202,1013430327178879126),(204,1080991469421576390),(205,4169459615997910360105),(206,1076473571243581574),(207,77378373727310567179542673),(208,943385574423167852848109486132),(209,53171270007003704406999214110458347561),(210,14610298719827592028177),(211,170427993702431),(212,14906410425567597305911),(214,104465954168995),(215,72846304040972139433107652),(216,6490650879657268016648745269076023),(218,6510272543),(222,188022998622263),(224,633898145016036472505312231584),(226,8560158544446727987336),(228,193520556679185),(233,1616854395546017857),(234,10134560889),(235,1468225711097044998),(236,423386197889835030),(237,2150098843603716459575852614696964),(241,51682885509175),(242,25300836446),(243,25502294093),(244,2785477),(245,208915330244685),(254,508963389520265281),(266,119999095960961312065503310),(267,487342837754783080039576437392414750720066),(270,6308945975),(273,7584129106),(276,21475369019),(277,262472608284849956900372332588),(279,77380144830927622167199917),(280,6510272572),(284,8120508433),(287,963862688898687062),(289,1121528813467541688),(291,8043748802220925706402),(292,175926223003679),(293,25636233287),(294,1004424226965717044),(305,77379554481080116186833097),(308,1612349146651205702),(309,860288145685758111),(310,77380144857960215047700649),(312,136351522152500),(314,4362567711),(318,115465919294318281243607103),(320,25300967501),(322,34156176199688194714189870),(324,3689691126247949647876),(325,14966841465),(328,1540284404713701431),(331,77380144655277889709932689),(332,80273342496835),(333,532511),(334,7121294493398921978018),(336,1491011),(337,887298196832829572),(338,896305396087570564),(342,25703620709),(345,508962289538752543),(346,125358017388676),(348,1468220762757849094),(349,210014103412791),(351,58337496902427040348299316),(354,210013633912911),(355,945885023869225624808182087746),(357,77380144830940816776732848),(358,9187564039927041032361),(359,59485184138905808780496886024922054700),(360,72846304000435343800713412),(361,1044962120432017543),(368,62129185497129),(371,15053020595190753755202),(373,923326993851793540),(374,1835229),(375,869295895434592406),(376,932334193106534532),(378,210013029621815),(379,986377388634980484),(380,869298644079460514),(381,119860593524899),(386,1076486768604717236),(388,596758434119235746451376439470),(395,123709488226505),(396,1612345298024800335),(400,75264155680200845677174836),(402,118761685901462),(403,4706053881015717925524559109341236),(409,1085473625552068770),(411,9445854489054595784873),(412,2785379),(414,7121262964898364047376),(416,75264155635146707462062132),(417,77379554463065167384281233),(420,7969916788280344584325),(421,1612475590958178342),(425,1013429227599855668),(430,72846082535909922618753184),(436,981897982156111924),(438,8855342471824217809008),(450,4564081967666118052877509807964262),(452,22817792091),(453,1878052727767580698),(456,9187564043775398912183),(458,9187564034978299257016),(465,68009198607271794697469993),(475,5050852360538925026080101665325108),(478,9445818460806795624559),(489,77380144848953015792959657),(498,712759),(499,4362584124),(512,7932964725840985636894),(513,869299743725289634),(516,544997681681326127),(532,7181353014),(535,68010047270111171421732997),(536,6896281738755919969511428881170436),(539,712769),(545,13429734148748914294828),(546,13208377720165357772847),(550,130307430383788),(553,1040455223679312073),(554,22884917335),(559,70124818809623892112752776),(561,1788082988123496479),(563,131407076245678),(566,614090803299736137216852099232),(567,25300967525),(568,508966138433749072),(593,193521630584849),(594,1157562006184059030),(601,55531914240041),(602,208914457436205),(603,712735),(614,1008926177124515936),(615,170427993604127),(617,1787965337157812228),(618,3113013),(619,1751958533056086060),(620,1823994134176776196),(621,9187564039927510933664),(622,6778658893),(623,3416172),(625,3547445),(628,3547409),(632,3449113),(633,70126220906306276918108296),(634,3514649),(635,3547417),(636,3547457),(637,3547421),(638,1612345298226036774),(640,3252517),(642,633894820470041541673427067048),(643,8486358059002946240680),(644,6510051359),(645,3547433),(646,14352044320389790793794),(647,1121502422502916148),(648,1783483730447679532),(649,1819512527466643500),(650,1842030525603495980),(651,8301791526421677801502),(653,66526963548191),(656,819747495520755752),(657,9445746393866841956512),(658,2150190453584585897409895756611588),(659,15237433991081509568534),(663,3547447),(665,3350847),(666,80273342496875),(671,1040449724912836774),(672,3187015),(673,227056735281246),(675,3252551),(676,7121271975400181121186),(677,3318087),(678,756685010740740136),(679,229254751731762),(680,108210298332287599078989862),(681,14610298737421724516418),(682,1026900988382969956),(683,109960961769604),(688,2793793),(689,1121527164670107745),(690,277332120402588641210264829996),(692,23019135070),(693,132506789404792),(695,3911083585281550499844),(696,864771401797632064),(698,1080944183911415920),(701,2891897),(703,3514721),(704,963850593599782998),(707,229254953050189),(708,3449189),(709,1013429776953188485),(711,3383655),(713,3449191),(714,3481959),(719,2271904730338006202848682145497134),(720,819735405523927094),(722,1121524415823511604),(723,62129655382064),(725,3481969),(726,1035908187637710950),(728,227055728476210),(729,1008886589873487968),(730,810728206269186100),(731,4169455102501000355844),(732,1819512527936528430),(735,991292),(736,66524815949855),(740,66524816048176),(749,11437481277489053745174),(750,62129185759326),(753,13429734148748914237484),(754,238047019057169),(756,633898146602645627224366383278),(757,2251609936497372893390938084573223),(759,14906410421716555063337),(761,109960826789897),(767,27985068109),(774,711649014467035166),(776,963857187447693335),(781,1261129955884449800),(786,22817087493),(788,1013428677843869843),(789,66524816064572),(790,153938003746847),(791,1080990366486618164),(792,2891781),(795,1121502422369558678),(797,7932987261437885997188),(799,33551491928950896100589612),(803,12544263407213568114692),(805,262470492037476332793191841836),(806,1531377812048224334),(808,1787965339640979460),(809,421967749342159459622661963987299036446724),(811,1071983720276877513),(812,68009752068149049088393352),(817,557078),(824,1531377812048035916),(830,59377990484028),(837,8121057340),(841,25703227454),(842,14942340134597927993410),(848,1044962120633180246),(849,8892375584756775329955),(853,2785371),(864,262463237744553761983627837444),(866,2150170653798176453410861072367660),(868,6510305342),(870,9445818447610508075117),(871,13208364209366676987945),(872,2785299),(873,193520556793887),(877,1116972980930379896),(883,262472608284849956900842233900),(900,210014103363639),(903,108210888628097960200814670),(912,210013029589023),(914,3416421),(915,169328817659957),(916,3383639),(917,3383607),(918,14610298741271156064322),(919,3416445),(920,6510329916),(922,7248552030),(923,55531847532621),(925,210014305050686),(928,2785367),(929,3383679),(931,1013428127551529110),(932,62129789829200),(933,3137913),(936,6308945942),(940,7382769758),(941,21542715454),(943,3416405),(944,6510329938),(946,124833028351988749761298454),(947,1044962121573015718),(948,999917878961954963),(949,1040450275608436886),(951,6510215236),(952,2793593),(953,991299),(955,210013029670967),(956,8121098341),(957,66524816064560),(962,58337423119980733416595496),(963,11437445230550092947487),(964,968375087236718727),(965,1441214007528054825),(971,62129320009808),(973,3449209),(975,3088466),(977,72846562326919316090921136),(978,101166009729078),(979,72845197092194933510815880),(981,70126110225837986101665990),(983,8120705079),(986,27716862014),(988,1531394301769474086),(989,6510215228),(990,105565197238312),(991,1040450275608019079),(992,25300475940),(993,945817322658087977592191025183),(995,23690199102),(998,22817824836),(999,3113019),(1000,1040449724778709044),(1001,153934379532305),(1003,59377990467632),(1006,208914793111597),(1007,3547144),(1009,23624032353),(1010,136901278072884),(1011,1080983771162443888),(1013,53),(1014,767589927709886204974876516390),(1017,25501999173),(1018,21475369022),(1019,77682671415708310233940020),(1024,3416124),(1025,8120967199),(1029,671766),(1030,4362567735),(1031,153935319212039),(1035,532535),(1036,25503309884),(1037,6509994015),(1038,25502294117),(1040,508966138433749040),(1041,21475369008),(1042,70125667467949770584162437),(1043,8560262140434175893637),(1045,671809),(1048,8560329690579020873862),(1049,210014305050718),(1050,41210733388109899868707539066578862216),(1051,1013430327178879174),(1052,972895730301067411),(1056,991340),(1057,210012559826975),(1063,9445854494553160745144),(1066,8120942654),(1067,991319),(1070,77380144857962415681773744),(1076,170428463505427),(1077,968380035106267295),(1078,968380035039142047),(1079,74961333785352945877303326),(1082,23623114843),(1083,18790735891),(1084,6510329918),(1085,4161200159),(1086,277330608654923736974124138512),(1087,999917878961954975),(1088,13208332681418425950249),(1090,869299193969549462),(1091,991254),(1092,193521630584909),(1093,210013029621791),(1095,8120967248),(1097,1396149973036711967),(1098,1603343596663906372),(1100,25502294061),(1101,1026938370905743446),(1102,72539681652918763341316112),(1103,1040453574210543817),(1107,3113067),(1108,77378373745326616365891759),(1109,27985223757),(1110,532539),(1115,1603340847884836932),(1116,89462835188956368241614856),(1118,10134429704),(1119,1071984270166909129),(1120,9445818460806795624557),(1121,208913987674157),(1123,208928684646445),(1124,544961945942654984),(1126,968378385771577503),(1127,1548409),(1128,25502031949),(1129,2271899778577775274351287710793772),(1132,77378373745326066475860143),(1133,6510329921),(1134,8191327264457543311495),(1135,972895730502393991),(1136,22817759300),(1137,35738289143830),(1138,29058473989),(1139,9150553435095270621214),(1147,22817841157),(1148,8120967262),(1150,77380144848956865694474416),(1151,1603340847884836900),(1152,53332421566486),(1153,8121073726),(1155,77380144799411771564171424),(1161,3547158),(1164,77380144799411771899830473),(1165,37387757912119),(1166,991300),(1168,3113025),(1172,66526762164255),(1173,122603667120159),(1174,66528037625918),(1175,193520556761119),(1176,991285),(1177,72846340934460285912645768),(1178,71637415128356456089854150),(1181,9445854480807251861673),(1185,1333088032240467985),(1186,70124486754715918436475046),(1187,1237113),(1189,6510067743),(1190,210014103674967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695665,get4 s2695665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83c04c83b70d19 0xafc340868f0432 0xdca04cc68f0fca 0x1a0404c83970fa2) (w 0x1104000410d857e 0x1cbc45581f70956 0xfcc2cb85910a5e 0x1a1415b808307b6)) (q (w 0x19ec247837306ee 0x1782107c10b0d12 0x27625d85e7013a 0xe94086820f0d0d) (w 0x1a0404c83970736 0x864287865b057e 0x68433f40998d1e 0xe9414284ab021b))) (q (q (w 0x95433d83970736 0x276346809d04b2 0x42c04e812d0fc9 0x1f40de409d8d1a) (w 0x1a3404e86810742 0xe5433f407d8d1e 0x264347807d013b 0x1f404e862e80fb)) (q (w 0x1f604c868f07d6 0x1a1c22785a50ac5 0x1a32096c68f00fa 0x1a1421a87f7109e) (w 0x137c2ef41a1891e 0x9cc34780990342 0x6f6261884e8343 0x6f4346810d1039)))) (q (q (q (w 0x253425c8681072e 0x123c342812d0342 0x264347807d0d0e 0xea443f860480fb) (w 0x1774342410d872e 0x19dc086868f091e 0x18dc347410d80fa 0x1d4203ec07d0cee)) (q (w 0xe84302807d0106 0x1a040da810d0d02 0x274346407d821a 0x1f604c868f00fa) (w 0x163c33f80f50291 0x4f440e86810b9a 0x27634284690826 0x163c3a182c70e1d))) (q (q (w 0x173419a832f01eb 0x19ec09e881d0e92 0x18bc1ed84350d12 0x1a1404e868708d2) (w 0x123c347807d0cb6 0x107c254409d8d1e 0x196c04e868d0986 0x1f6347809900fa)) (q (w 0x76204cc3a101d9 0x1a0204ec3a1012a 0x1a3c33f83810132 0x874287407d80fa) (w 0x13141c184110952 0x1a3c03e8683000e 0xe441a040998cfe 0x13141bf83370816))))) (q (q (q (q (w 0x1a3c03e8683000e 0x3b4190868c81db 0x1a3c03e8683000e 0xe0c20884a881db) (w 0x4b609e865a821b 0x1c262810d0cfd 0x1e347807d0d06 0x10d42f681b70b4d)) (q (w 0xf5c342832d069e 0x196c33f8383091e 0x131434680070432 0x181406a83970d1e) (w 0x3b43408099075e 0x19fa003c07d0d06 0x181406a800709b6 0x1a0404c8397075e))) (q (q (w 0x1a3c03e868301da 0x240c06384b8800f 0x2661a382ca80fb 0x143434a83310789) (w 0x31e22185990b36 0xdea076c4070cfd 0xca40ce410d814a 0x526196888e827b)) (q (w 0xda20cec88f0d05 0x6620d0c33f08a6 0x934160837305b2 0x1a040d0838f05e6) (w 0x6de33f830b10ae 0x122c1ac81db03e9 0x6de04b81b6837b 0x6de0db81490d05)))) (q (q (q (w 0xb20ecc25b1205 0x10ec09f83ef026e 0x121c1ac84ab103a 0x1f3c44c836106ca) (w 0x1a0c19f8369070e 0x1d7c397858f0292 0x1a3424c85bd0b76 0x6dc343830b0cf6)) (q (w 0x4dc1a6819c826f 0x19e209bc67f065a 0x4fe09b8007086e 0x20c25789130bb1) (w 0x4fc3408377046e 0x4dc0038679049a 0x19fa09fc683079e 0x52609b868f0702))) (q (q (w 0xea412987c70791 0x29440b8676833b 0x5241bb819d0c0a 0x19e409f824d065a) (w 0x24820a4c137000e 0xe841e485790e5e 0x4fc19681490d02 0x4de09b80070cf2)) (q (w 0x4fe1e383a50c99 0x52622786570c5d 0x85a0cec08d110d 0x10140b241b790ea) (w 0x7d613e84bc82cb 0x83e1eb813707a9 0x57a10bc09f0405 0x9a20afc1d1098e)))))) (q (q (q (q (q (w 0x7742f5421983a6 0x448181f303ee 0xdda0fbc3c70736 0xee41b4421d8106) (w 0x5bc13d424d876a 0x3a646180e884fb 0xf6c0bf80270d81 0xae42a0855882ff)) (q (w 0xbc18a81b90676 0xfc410c84711042 0x10d41ed845103a6 0x6e62ec84ae805f) (w 0xc941bc82d70065 0x21404584d28067 0x12743a5894c8117 0x866054857483a7))) (q (q (w 0x195215cc2c905a5 0x215c3404037806e 0xd5c1c542bf8d1e 0x6ce0d98822858f) (w 0x12e2164c0d70685 0xda165c4bd031a 0xdf413142d38d46 0x26620b809884c7)) (q (w 0x6820d7c37d035d 0x10ac2b241a1868a 0x2ee26380ba85af 0xc2216cc2fb0709) (w 0x1440bb4301861e 0x6f614f81bc82ef 0x1e4039819300d1 0x100c01a894480d3)))) (q (q (q (w 0xb4c08f80e304c2 0x73c106814a80e7 0x64e00c828881c7 0x71e22381c711f9) (w 0x7d2144c00b0431 0x7d62d182e70756 0x59422982af05b1 0x59623483eb035e)) (q (w 0xa5a14fc2070a91 0x19943ef85f301ae 0x60409a4297898e 0x19440ed8511026b) (w 0x6f4245835907be 0x1a5c47b836106ca 0x229c25582a10cca 0x14bc285875f0e5e))) (q (q (w 0x8b411e85c70b7a 0x84c10385bf093a 0x11f420786e28303 0x91425d844f0c7e) (w 0x10cc14b8173039e 0x1d0c37484ab098e 0x16f42dd846f0e5e 0x894116823d0b8e)) (q (w 0xd5c35f85bf0932 0x6041b282a906c2 0x101c3b341738ee2 0x6f602280b48303) (w 0x76e1bf81950725 0xa5e16d830d0f55 0x54a06ec05101b9 0x23942b341018202))))) (q (q (q (q (w 0x13642f740898112 0xc2608f845e85b3 0x984201803501f9 0xd84044880a81fb) (w 0xe641cf835505ce 0xf340a385788113 0xd5422a835f05fe 0x1d0434041478d02)) (q (w 0x15e404483c68617 0x1a240a3830b0ebe 0x19e2044c6810cf6 0x1f5a0a3c007115a) (w 0x6ae0d582350882 0x13c4185c57f027d 0x14e429d853d0ebe 0x5f4189844c861f))) (q (q (w 0x2f605e82c68627 0x222c17e84410c7e 0xe5c12684ab0972 0x1c33d83a3041e) (w 0x16ec3a185bd0e5e 0xdf40a68605098e 0xd3432d840d0d0e 0x125c15f84c70842)) (q (w 0x41c25642c7800e 0x41e39787250882 0xb2a18ac3a103c9 0x1de400342cb8742) (w 0x78a170c2e10cf2 0xb8434241e38742 0x19e2192c68d0832 0xd5424b80071056)))) (q (q (q (w 0xcbe05f85068653 0x18120a2c14507a5 0x19fc12180a304ea 0x1a0424b80070cf2) (w 0x203433b42758652 0x76c13a82cd0422 0x19e412683d1046e 0x1a041bf8497000e)) (q (w 0x24ca0edc4c10652 0x5161868311028a 0x181412986930eed 0x5141e883970776) (w 0xdfc24b80070cf2 0x19dc20f81db0982 0xca434082cd0422 0x1fd433c41458cfe))) (q (q (w 0x1d6c24b80070423 0xe5c1dd860504a6 0x1c33c83290d02 0x209c06c424d892e) (w 0xddc3b480a30b6a 0x86c46f824d041e 0x51433f8243083a 0xdfc24b800703b6)) (q (w 0x25c26083290d02 0xe5c17e802e812f 0xadc41b808106d2 0xc5c247868503fa) (w 0xf0c24b80070cf2 0x1a34190868706fe 0x19fc1948681012e 0x2060288824805f))))))) (q (q (q (q (q (q (w 0x125c00388170cf1 0x1814129894a812f 0xddc122813a8147 0x3660178683094a) (w 0x1a0c06c80a50145 0x125c0038679005e 0x19fc04b86771276 0xbc46d8682812f)) (q (w 0xe5c24b80070cf2 0xddc04186628147 0x1f9206cc2a70146 0x25c32d868d05c2) (w 0x160c04185e48277 0xd441e685ed06ee 0x28c32d82e5065a 0x1a0c04b813b01b2))) (q (q (w 0x68c1e340d9805e 0x13dc455853d0b06 0x1a2405b84ef09ea 0x1c33c81ab0cf6) (w 0x87424b802f0d06 0x123c34280d9007a 0x25c051865b028e 0x107419240a3892e)) (q (w 0x19fc04b865b0146 0x25c1188680812f 0x125c0038679046e 0x4b2003c02f0d06) (w 0x1a0401786830112 0x1e003867f0702 0xbe00388f90d1d 0x9c2044c46f0d09)))) (q (q (q (w 0x14fc3404097800e 0x28e04b867f023e 0x1c34782531205 0x1a140c0867e816f) (w 0x434316860481b3 0x13dc3a184b9072e 0x1a3c24e85c70b76 0x3641fb8903000e)) (q (w 0x36622780070d1e 0x1a02096c4630aa5 0x19fa06cc09701b2 0x1a0434280d90cae) (w 0x43430240d9812e 0x2374193410d81f2 0x1a0c1be81a11072 0x20e4193410d821a))) (q (q (w 0x1a0a09dc37d0342 0xff4092813b11f2 0x4341cb84b9089e 0xb84346867f081a) (w 0x1f442bf85bb0e86 0x1a3c340849f0b8a 0x28c32d80d9000e 0x23dc0bf40a3812e)) (q (w 0x16f43af85c709ee 0x36624e85bb0b1e 0x167425585e306c9 0x92409980d90a2a) (w 0x1d0c06f887702de 0x13e427b875f0e5e 0x12742e385bd0b76 0x1a1c33d86890b82))))) (q (q (q (q (w 0x11a4003868f0146 0x36431780b681b3 0x234c25540b78146 0x21d416281eb118e) (w 0x16f439785c709f2 0x17142bf85bb0e86 0xd4c1bb40d9893a 0xeec3418007057e)) (q (w 0x1c15f80a50d06 0x3a206fc0b70c0a 0x3644558229058a 0x16f439785c709f2) (w 0x21d42dd87430b1e 0x36624e85c50afe 0x11a433d86890ef6 0x1a3c051868701be))) (q (q (w 0x1a2406c40e9800e 0x1a3c05186870cf6 0x36606f800708d2 0x17241e382350dcd) (w 0x15fc33d868901b2 0x1c347849d0b8a 0x37c0f580e901be 0x1a3c24e85bd0e5e)) (q (w 0xd4c34140d9800e 0xa0408a83770d2a 0x20cc39d83970fba 0x36434682bf014a) (w 0x16f42dd872f0e86 0x1a2405b8605093a 0x1a3c05186870cf6 0x74c34740b7800e)))) (q (q (q (w 0x84206cc62f000e 0x23441e240df84e6 0x4362bd892e81d3 0x8842a780270add) (w 0xf6c47b870f0c7e 0x21f439680c70a8e 0xe9425584af02ea 0x1d7c1e688d10736)) (q (w 0x1a2418a81e50e5e 0x16f405186870cf6 0x16ec2c785c709ee 0x6da013c5c50afe) (w 0x1a242288361090e 0x163c2de875f0cf6 0x1a1c2e2857f0b76 0x28c06c80270146))) (q (q (w 0x402013c02708d2 0x9c24e40c780a2 0x1a12013c0070d1e 0x19fc06cc2c7082e) (w 0x894219807e8203 0x8340e784af0956 0x1a0c26380a30052 0x1cbc05b8679004e)) (q (w 0x4042dd87430b7a 0x1a3c05b86790936 0xa60138683000e 0xa1432584b508e5) (w 0xeb41d8825704ba 0x1cec140887f0c0a 0x1a1c33d86890c5e 0xdf405180290d1a)))))) (q (q (q (q (q (w 0x1cbc33f80270d06 0x16ac2dd87430b7a 0x126c15f83970b86 0x1d0c41980070d1e) (w 0x1a34343849b0b76 0x1c34780a30052 0x154c32881f6804f 0xe6c01386770cf6)) (q (w 0x1c347868911f2 0xe6c33d88d311ee 0x1a3c34488f9074a 0x7ac3474029800e) (w 0x14bc014872f000e 0x17142bf875f0b8e 0x1cbc25784ab02ea 0x1c347849d0b7a))) (q (q (w 0x8aa014c68308d2 0x10f425c82590502 0x52448187090956 0x19dc33d86890cfe) (w 0x1cbc1708685057e 0x12842dd87430b7a 0x196c34180290d1a 0xa6003868f004e)) (q (w 0x1fe00c801b1191 0x19ec34481eb0001 0x16f439784ab02ea 0x9c33b85bf093a) (w 0xe941cd80070d1e 0x1f8c23f402f805e 0xa43418679039e 0x20740a486848147)))) (q (q (q (w 0x34423e40b788d2 0x108405182730996 0x12ac21980b70d1a 0x240c397857f089e) (w 0x127401785bd0b8a 0x1a3c01480970d02 0xa633f8683000e 0x37a017c17d00b5)) (q (w 0x13e40138677049e 0x1a3c33c849d0b8e 0x103445f405b800e 0x1c48c82be8147) (w 0x346014805b098e 0x1c8430283bb057d 0x16ec3a180d1072e 0x1a3c014867f0936))) (q (q (w 0x3460138677000e 0x1cbc22780e10955 0x96c2de80d91206 0xdf40a68605093a) (w 0x16c26380970d02 0x19dc003868f0052 0x19fc0688137004e 0x1cbc05b867e80b7)) (q (w 0x16c346849b0b7a 0xff204bc0070d1e 0x2b205bc44f01da 0x25405b81030bb6) (w 0x14bc2dd80970d02 0x9c33b849b0b8e 0x126c04480070d1e 0x1c347805b0d1a))))) (q (q (q (q (w 0x207420386848113 0xdf40d0802b0042 0x16f439780290c4e 0x1a3c02d868d0936) (w 0x181415f867f000e 0x12e41cb890304b6 0x22424d85bb0e86 0x1c34780270cee)) (q (w 0xfd40f788868113 0x215c1c481710496 0x1d7c2c787430972 0xa042de85bb04b6) (w 0x1a1c317849b1206 0x19dc33d86890112 0x1a3401483c3004e 0x9e003868f00b6))) (q (q (w 0x9c3e88007057d 0xfbc243879e8053 0x18bc01382b70b1e 0xa425085bb0d0e) (w 0x1e003868f00b6 0x4d2013c72f0f9d 0xa6082852f0a16 0x86202dc2f9000d)) (q (w 0xfb414840898f7e 0x2b62488006812f 0x1bda05bc8f70c8d 0x8c430e86a510d6) (w 0x34611d881b0e4e 0x1cb2056c7eb0159 0x4cc0c740d98ca2 0x9640c3845d0222)))) (q (q (q (w 0x38642b86f681bf 0x24c438f40ed86fa 0x41642b871e8203 0x96c43d4111815a) (w 0x454314861c822b 0x1c4c06f8652824b 0xd84245835901ce 0x8b4297875f0e86)) (q (w 0x16f42dd85c302ea 0x127442085bf0b8e 0x5c0f686d50e2e 0x44437b81250432) (w 0x5e056871f0dd2 0x38407281150c39 0x2b438f86e9002e 0x1ba4056871f01da))) (q (q (w 0x37e18a849c802f 0x24401d40e58dee 0xd641ab801905fe 0xf1c05983cd0172) (w 0x171c27b836106ca 0x17142bf85bd0ebe 0x1b5438b803b893a 0x5c38080ad0e3e)) (q (w 0x39e10b80e0802f 0xdb40a881cd01b5 0x36a073c20701ce 0x146a026c0ff009a) (w 0x1bdc04f8885048a 0x474026821910ae 0x1c0410380c301ce 0xe74055889c81cf)))))))) (q (q (q (q (q (q (q (w 0x23e4035888f074e 0x1c4c1ed80c301b6 0x1c2c38f80e7082a 0x1a9438080070926) (w 0x1ae05686e9002e 0x1ac339810d0005 0x2b438f80070926 0x2b4080406b8e02)) (q (w 0x1c7a035c06b01b7 0xd423640e7893a 0x2214339829d04c2 0x81c38080370006) (w 0xd63808493036a 0xe9c43e803f016d 0xf1c05888ab079a 0x13dc3af857f0da6))) (q (q (w 0x39c2e385bd0b8a 0x1c5c05684930e16 0x1c01a80830daa 0x1a94056806b01b6) (w 0x39201ac701002e 0x342035c00710da 0x1ac24e85c709c6 0x1c0430e86a50e3e)) (q (w 0x81c080800680d7 0x5c352803500d6 0x13540034035815a 0x2de103800680d7) (w 0x16f4035c72f00d5 0x124c03540d1893a 0xb9206dc49b0b7a 0x35c02780690046)))) (q (q (q (w 0x2943e985fb069e 0xc5c002837d0106 0x1ac10382028047 0xb6c15b84fd0206) (w 0x6543f383450562 0x16ec27b858f0046 0x126c18b85c70b7a 0xdf40958713084a)) (q (w 0x8e38f80db0e16 0xac416e803d0171 0xdf43a387e7068a 0x1a624e85c709ee) (w 0xd24035c3170fcd 0x1a404187d30bf6 0xb0424e85c709ee 0x1c7c1be802308a6))) (q (q (w 0x29c04f82188047 0x40c19c83f280d3 0x16ec102875f0b1e 0x215424e82450b7a) (w 0x1dac1cb82b70e26 0x36e1be87691072 0x1a406d88df0431 0x41437b837d0046)) (q (w 0x802011c71f0d4a 0xb0c10c87690516 0x8341be806906f2 0x7fa06dc67301c2) (w 0xadc27e810301fa 0x163c028820d006e 0x10bc03540378b76 0x1ae1be8051106e))))) (q (q (q (q (w 0x1aa072c41b02ed 0x1c2c389849b006e 0xde106837d01ca 0x1ae10684150611) (w 0x144035803701c1 0x1c7c011867301b6 0x1ba400b80350d4a 0x3742264017815a)) (q (w 0x108447e80c70102 0xd34263820d039e 0xd60b185068047 0xdc4005815b085d) (w 0x20c1be83b9076a 0xc44226403785de 0x1204206832e8103 0xd34263828711fa))) (q (q (w 0x1034160802081b7 0xbcc1c9826281c3 0xcaa072c46705d2 0x652073c2bd0772) (w 0x39c00580ed928e 0x19407284810892 0x35c141840304ca 0x53400281c10a0a)) (q (w 0xd340708009098e 0x1202032c37d0046 0x99413f817b01ca 0x3961a684c70806) (w 0xa52073c1c30a0d 0x246206dc4c701b6 0x131c0bd8081006e 0x39407380da806f)))) (q (q (q (w 0xdc249803481b7 0x384004850501b6 0x131c1be8023069a 0x8c07280648047) (w 0xd341be80e10012 0x10cc11d868a8047 0x8c10380d0806b 0xde0e5822e8047)) (q (w 0x1084028806b01f5 0x14615882e9000a 0x35c032c857047d 0x1fac003835d00d7) (w 0x8c1a680510012 0xf5c1c683d880a3 0x57c42e831281a3 0x13c03c8077027a))) (q (q (w 0xd3426380d703a2 0x31c226404f800a 0x73c21083d301ba 0x19203bc4c7041a) (w 0x1fac003404f809e 0x13c06a805f00cb 0x24011805100ee 0x18f2011c017098e)) (q (w 0x3cc1e9404f90ae 0x1941ae806b039e 0x16f4397804f098e 0x47c071404f893a) (w 0x11340ac817908ce 0x73c210826d07a6 0x13c00b4051898e 0x100c182828e80bf)))))) (q (q (q (q (q (w 0x1ae249811b038e 0xc5c035831700a1 0x8340e782d304da 0xa9416d4051898e) (w 0x1ae053809f0c76 0x3c00982a305b5 0xc5c0358195048e 0xb2402a407786fa)) (q (w 0xdf441b82e305f6 0x3b417d4079801a 0x14403b8079057a 0x1461be834d098e) (w 0x35c16480d105f5 0x20c0ca82fa80f3 0x5441a87d3057a 0x171c27b807900aa))) (q (q (w 0x4400686230936 0xde202ac2b506fa 0xdf4152883503aa 0x20e40ca824680f3) (w 0x3a063c37d013e 0xdf405380390e8e 0x105c20680788073 0x1dc06382a30842)) (q (w 0x15201cc039069a 0x14420b8421081a 0x131c056805f0072 0xe60118017069a) (w 0x4406b82390029 0x116c3384015801a 0x5448383970972 0x16ec27b875f0e86)))) (q (q (q (w 0xbf424d85c70b7a 0x1a8200ac623098e 0x10841694051881a 0x1443248015041a) (w 0x560f683670852 0x17a2028c37d11bd 0x100c13283330892 0x125202ac2e904c2)) (q (w 0x221410281910132 0x27c263834d00aa 0x541f5805105d6 0x27c02a8201041a) (w 0x131c1f5805105d6 0xbba02fc015069a 0x834210803700d6 0xde1be834d098e))) (q (q (w 0x8bc224840d0bd1 0x131c17781590396 0x250a035c2e9069a 0x19642e385f70a16) (w 0x4a40c881970936 0xcc02a82050206 0x1c14028866d01de 0xd342638417081a)) (q (w 0x1ac103800706fa 0x4ba019c015006e 0x1c174834d006a 0x1ac10384c70066) (w 0xbaa019c37d0ed6 0x17c01980a7013e 0x8c01c804f002a 0x192a00ac017015a))))) (q (q (q (q (w 0x5cc3704023820e 0xce00a80650926 0x21b41e383a10db9 0x200c2e2860f0afe) (w 0x1b7c4988007093a 0x163c10a40358066 0x8b42dd863f0e5a 0x16fc24c80ab047a)) (q (w 0x1bc437783db111e 0xe941cd83a10d86 0x1834026828c806f 0x1e244368885013e) (w 0x18fc3da4039840e 0x8f411685bb048a 0x12641ed80390156 0x185c30a888f0b7e))) (q (q (w 0xdc43688cf0c16 0x73c21080730926 0x10a41cd83a9040e 0xa01bc1ed0742) (w 0xe8401b87850926 0xd4019801711f2 0xb541bd4037800e 0x1bb442a839706ee)) (q (w 0xbbc21081c510ae 0xe64428245040e 0xeb427b88ab0259 0x21542e385bd063e) (w 0xe4334849b1206 0x99c24986130df6 0x1bf43638885048a 0xcc00b8037128e)))) (q (q (q (w 0x97a01ac007006a 0x253201bc1570a62 0x15a41b740398e86 0x13e1328122809b) (w 0x1a028c0690111 0x96c43c40038006 0xc406540558752 0x862c580208063)) (q (w 0x197a02fc0950c21 0x8dc3574065846e 0x4c007828880d3 0x1ce11b867c80d7) (w 0x1aa03bc4570509 0xeec3774079868a 0xcd407a40898c2a 0x10d440e87490b9a))) (q (q (w 0x26616283db08a2 0x26204fc22d0c7d 0x215c3334099855a 0x32e05686750157) (w 0x23405688870ce9 0x19d423480150cba 0xdf40a68603015a 0x5606584c7069a)) (q (w 0x36e05689310ce9 0x36c01a803b0cb9 0x2b433a866f0cc2 0x5623480150cd2) (w 0x2b433a803d0059 0x36c0f482de81b7 0x1d7c0cc83f90646 0x19d400a849b0b7a))))))) (q (q (q (q (q (q (w 0x8206dc2c1015a 0x5b41f140dd88a6 0x127433a40e18872 0x6e427d80c081c7) (w 0x39610580068183 0x1a073c241000d 0x84c00340ed8926 0x3d607f800681df)) (q (w 0x1ef207dc209000d 0x7400340fd83c2 0x3fe4378006803b 0x1a080c885000d) (w 0x21b4003410d91b2 0x4560cf80068223 0x1a08dc35d000d 0xa7c00340bb8176))) (q (q (w 0x1a6402f8886800f 0x10d4019411d8df2 0x47442080ed0dde 0x4763f580d5092e) (w 0x127423780ed0ddd 0x12f418f81708247 0x48c37b41258976 0x3bc443805f0176)) (q (w 0x1a6408e863d0fd6 0x1b0c379812c80bf 0x17c33385c709ee 0x12f41d684bb063e) (w 0x48e24e85bb0e86 0x314038813100dd 0xc1c24581f303e2 0x1a6409188d10bfe)))) (q (q (q (w 0x199c2e384e90a5e 0x57c2fa84bd00be 0x16ec3a184bb089e 0x1cbc25584330dee) (w 0xd92037c49d0b7a 0x1c6397875f0fe6 0x1bc03886ab0249 0x1d7c36186f30786)) (q (w 0x12742dd87430b7a 0xa4c0e8823e80df 0x1bdc263806f048a 0x12bc112805f023a) (w 0x1be24e85bd0e5e 0x6f4022801b1171 0xd94407835909b2 0x142c27b86c306c2))) (q (q (w 0x17c333875f0b8e 0x5d437982550a26 0x16f439784af0956 0x6e34c8259093a) (w 0xd941c4807f0b6d 0x12ec25e846b08ae 0x1d7c255806f0036 0x16ec3a185bd0e5e)) (q (w 0x6e02f8667093a 0x116050809b0b01 0x2e4012843b0325 0x11bc03d84ab06ca) (w 0x1d7c2e384f7110e 0x9624e85bd0e5e 0x9437b87eb0235 0x6e31e811d0036))))) (q (q (q (q (w 0x13ca012c33f00f1 0x5c35d405f86fa 0x1ae18b806a802f 0xdf41a684c70299) (w 0x7c4244888080df 0x171c2dd852f0b1e 0xdf44a3876a80e3 0x1e635680ad0d7a)) (q (w 0x1ee15b83ed0fd9 0xdca038c10b00e1 0xc0415a407f8776 0x28606a80ba8137) (w 0x12ba017c02f00e9 0x25412f407580ca 0x7d41ad853306d6 0x2b407140bb8b3e))) (q (q (w 0x31641985e10f36 0x127406ac48f0ce9 0x9cc03a40e38f36 0x1992071c0e30ba6) (w 0x197c0628673002a 0xf1c33440c581c6 0x47603285be81c7 0x153441882af018d)) (q (w 0x94010803105b6 0x188c229837d02ca 0x38a018c2c1080e 0xc405686750af6) (w 0x31433686650196 0x36c07e80ec818b 0x18aa063c665080e 0xce40c240cb84fa)))) (q (q (q (w 0xc6c19c83ee81b7 0x10401283870766 0x16f43af83670a2e 0x11a424d85bb0b1e) (w 0x19a433781570ae6 0x21fc29040418c06 0xdf41cb86030082 0xec417340418cd2)) (q (w 0x145434a8041075a 0x1cec10f80db0a26 0x198433784510502 0x16ec3a1858f0ebe) (w 0x1cbc25584af02ea 0x192020c49b0b7a 0x12bc0208673002a 0x16f43978665018a))) (q (q (w 0x354063866d0936 0x2b433a40418156 0x1061e182ed0082 0x1961b282ff0ce1) (w 0x5c2055c85701a9 0xfbc316831b03ce 0x19cc22888330976 0x13dc330866f002a)) (q (w 0x1d0c2c7872f0b8e 0xd841ab84870b76 0x19b424e85bd0ebe 0x19a405586670062) (w 0x1cbc03a86650082 0x123c33a849d0b7a 0x19d400a811c8063 0x19ca00ac665015a)))))) (q (q (q (q (q (w 0x2b433a80150ef2 0x9a200ac0310cd6 0xaac06c40318b26 0x52020c8e30552) (w 0x200c303407582a6 0x1a9c02a861e8157 0x3163d3801480ab 0x31e0b0826f0359)) (q (w 0x2b436d82a71239 0x366210801481ab 0x112012c34d0049 0x59c0634045814a) (w 0x36e215859e818f 0x5203bc45900ed 0x73400a40e3837e 0x4760e7801481fb))) (q (q (w 0x52091c40f0029 0x83400a412d882a 0x3be0778014825f 0x52029c0530029) (w 0x3d400a404b8096 0x3ee07d801481eb 0x5208bc1170029 0x48400a41198232)) (q (w 0x47e08f80148243 0x5209ac1430029 0x54400a41378296 0x4a60958128802b) (w 0x4ae10c84170aad 0x961be802505b5 0xfa2075c0eb0f81 0x16f439780eb01e6)))) (q (q (q (w 0x4ac06a80ed0942 0x3ac24786da81d7 0x5608e801481d7 0xe5c15288bd06f5) (w 0xb7c01e857b078e 0x94266888f065a 0x36417582f105ee 0x35415285570432)) (q (w 0x1f041ef8364804b 0x127442085bd0ebe 0x1b6a075c0eb0aaa 0x3ae07580f3815a) (w 0x15c2016c02d01e5 0x4c42d080331046 0x13e42c783f31102 0x15542e385bb07b6))) (q (q (w 0xadc06c8417093a 0xdf416e85ad05ca 0x2a42ab81af069a 0xf407980d50432) (w 0x114063402d805a 0x2a401a80250f4a 0x7b4079836701d6 0x1160768002804b)) (q (w 0x16cc0758367004a 0x11407d4025805a 0x16cc1b380eb004a 0xec2d04025805a) (w 0xa6401685b3004a 0x3ca012c0f30a6a 0xb6012858110ae 0x3a417a831d0175))))) (q (q (q (q (w 0x274165894d0522 0x11642183a103c6 0x7c09a82170049 0x560978014803f) (w 0x1362012c34d00bd 0x3bc147405f8da2 0x1860308128813b 0x12ea054c09103ad)) (q (w 0x1b1205dc25108ba 0x12ec13484b9030a 0x1a063c3db0c7e 0x1e073805b022e) (w 0x171c297810b0aa1 0x1c403d85bb0b1e 0x1c62e3852f04b6 0xb203dc4610145))) (q (q (w 0x2e009800f0016 0x2a007c06300c1 0x148c06883d90622 0x14c03a401386fa) (w 0x564094406181fa 0x77c1ac85b080c7 0x16fc0ba84aa80eb 0x24006802c8147)) (q (w 0xb0416840098022 0x10ac15d8428801b 0xb60c680368023 0xde071812f1151) (w 0x16a068c445059d 0x24135405b8012 0x38e004811a81ab 0xaa074c0090c75)))) (q (q (q (w 0x2408a402b8012 0x28600480a081d7 0x372003c009000d 0x1d42af40098582) (w 0x7b4150805f09a6 0xbbc031820280eb 0x7ec00780ce80c7 0x33e2bf84a2801f)) (q (w 0x1ca401c80970a4d 0xae400f40398742 0x4740978015026e 0x1bf200ac11f0246) (w 0x221a00fc42b129a 0x8401540978ca2 0x1ab401986968043 0x1fcc21f88b68057))) (q (q (w 0x3ce08e87a281bb 0x1e635a80790d5d 0x8207ec0330d65 0xdf409684530582) (w 0x62406d40218776 0x3b63f580ec822b 0x7b415080390089 0x1d0c39485bd0e5e)) (q (w 0x12742e2857f0b76 0x1d0c1e1801f012a 0x1d9200fc49d0b76 0x4401d40398e56) (w 0x11624e85bb0e86 0xea08bc51d0375 0x15840d8411b914e 0x18c400c888906ca))))))))) (q (q (q (q (q (q (q (w 0x2e404380910092 0x22240d840198166 0x13d427b853d0b06 0x1fac05b40198032) (w 0x21e3f580e68093 0x16a059c7eb01ed 0x1fac00e405b8fd6 0x2de3f580fe803b)) (q (w 0x432073c7eb0201 0x1fac00140f78fd6 0x38e3f580e28007 0x44201ac7eb0069) (w 0x1fac07240ff8fd6 0x3ae3f580ea81cb 0x3ba050c7eb0141 0x1fac07a40ef8fd6))) (q (q (w 0x3ee3f580fa81eb 0x1a04ec7eb0139 0x24ac03840078fd6 0x406056870280e3) (w 0x1d7c297810b0f71 0x93c24e85c70b7a 0x240c2158124821b 0x48e07780a08223)) (q (w 0x44418f8115099d 0xd8a08ac4bd1206 0x11441a5406780ce 0xd2a085c10b0b1e) (w 0x16f42dd875f0b1e 0x2f61d680bc824b 0x122c08485ff0861 0x133c43483b1037a)))) (q (q (q (w 0x96c494808d1126 0x2b438a41098ebe 0xe405483f48257 0xe6228858f0a86) (w 0x1c7a054c0ad0df1 0x94c473412d815a 0x3a097c2450402 0x1941e6400f81a6)) (q (w 0x196276855f0aee 0x14640dd80430171 0x221c28884d70ca2 0x4cc008816f044e) (w 0x13dc3a1818b04ee 0x93c2e385bb09f2 0x1a7205cc49d0087 0x13dc1508045027e))) (q (q (w 0x15fc2de875f0b8e 0x16ec3a180110b8a 0x2e2022c0ed093a 0x2e6022869b0542) (w 0x13e40c1880f05b1 0x2e424e85c709ee 0x93c29788690542 0x442e380450d36)) (q (w 0x2e624e85bb0e86 0x136404982ab00cd 0x9dc37d81a9044e 0x32c04880ed049e) (w 0x1d7c2978409110e 0x171c27c824f0b7a 0x21a4150878b093a 0x13e434d824f0a5e))))) (q (q (q (q (w 0x93c496849d0b8e 0x4405c80450d36 0x4624e85bb0e86 0x192c26c86310391) (w 0x246a022c2270b72 0x10612788790082 0x192c04882a90cc5 0x1161198227008a)) (q (w 0x11428c80190375 0xc3c13d813309ae 0x21a402082270466 0xe94032872b0e86) (w 0x93c00186c910f2 0x1a9c38d870d0e06 0x4607682a10022 0x1adc35e803b0d61))) (q (q (w 0x4615080110d22 0x161c2df809f0249 0x5ac24c888f0b7a 0x40c06680d50d6a) (w 0x182420082030402 0x3ec47c83a90736 0x1acc35486b10006 0x3b400881ed029e)) (q (w 0x1a5403681168033 0x177c18182790176 0x200406087bb0a72 0x5ac38a8099046e) (w 0x80410180d5023e 0x21e41d4861f014a 0x1c0c00180fb025e 0x6435e86d90e1a)))) (q (q (q (w 0x3b400881ed0852 0x13dc3af830a8023 0x12742e385bd0b8a 0x1be437786f30dda) (w 0x312008c0ed0022 0x12c08c801981de 0x12c09080188083 0x8f402c80c08033)) (q (w 0x7b4150811a808b 0x16624e85bd0e5e 0x1852032c0350155 0x1cbc2bf80f9103a) (w 0x126407685bd0b8a 0xfc30d406580ca 0x23dc34f86470582 0x1d7c2c78743018e))) (q (q (w 0x8b42c3887d09ee 0xe5c1cd83a5047a 0x223c2e385bd0b76 0xa8424c88f90b7e) (w 0x11a407686970d3a 0x1de4352406781fe 0x3b407f869d00ce 0x4402c842900ca)) (q (w 0x16f4455802280b3 0xec444981dd0912 0x12ec0c48721075a 0x133c12d85bb0e86) (w 0x8e24e85c70a5e 0x44412c80970a21 0x1f3c11e88f706ae 0x1bec45585bf06c2)))))) (q (q (q (q (q (w 0x1cbc3af86fd0d8e 0x12742dd87430b7a 0x1960768059033a 0x1a6c01ac7790069) (w 0x4402c86fb00ca 0xa4289405981da 0xa624584d907be 0x19615587cd01e1)) (q (w 0x1bb437986c30075 0xd4377403b80b2 0x4401d869901da 0xfc058403580b2) (w 0xd4403a86510bfa 0x11fc289851111ee 0x95412c84f70ebe 0x10cc220844f090e))) (q (q (w 0x1d8443c85830af2 0x1b641e387350eb2 0xee076870d0e36 0x64020809b05bd) (w 0x474002804b0586 0x1c52002c0ed01b2 0x12ec22e844f117e 0x1c6c36c80010c96)) (q (w 0x2cc1f1401981b2 0xf6c02b85890866 0x36c06085d308fe 0x55411687cf089e) (w 0x11400080190976 0x1374396887d0a02 0x1c3438d86d9065a 0x36401d83a50736)))) (q (q (q (w 0xfe076871f023a 0xaa411e822d0031 0x1c3401f876f0f76 0x36401d83a50736) (w 0x66076871f023a 0x192c000810f03f1 0x1cb411e86510916 0x23dc1b086470f9e)) (q (w 0x1d7c39788ab1002 0xe6c2f385df0a5e 0xec3868019074a 0x1c6c38f811d01b2) (w 0x1c0c37580ed0db2 0x17f406785d68003 0x132402a80eb103a 0x1c340f6800108d2))) (q (q (w 0x607680ef0e06 0x1c7c06380150e29 0x2f42c78743045a 0x15dc2848441086a) (w 0x1cdc1e387350af2 0x435380b70752 0x1c0c386871b0db2 0x1be4381800301da)) (q (w 0x60768011006a 0x121407a813d005d 0xd440308483000a 0x47407780d900a6) (w 0x605680008007 0x2002c0ed0dc1 0x236c35e401181be 0x2b400083a10022))))) (q (q (q (q (w 0x87c11e8126802b 0x1cdc43c8759009a 0x661d089010e62 0x25400f871b0e1a) (w 0x3b400081ed0542 0x87c11e802c803f 0x8c43ac8879011e 0x1b6438d870d0032)) (q (w 0x9cc1d0801f0022 0x2b40768001002a 0x3b442b870c8023 0x400883a10bba) (w 0x215c0004011815a 0xde2000c0110202 0x34206800901d2 0x261be834d0582))) (q (q (w 0x1274365810d0085 0xef425d401181da 0x1c412d811d01b2 0x1acc263806f0c2a) (w 0x1c2c1be834d0022 0x1bbc24e85bb0e86 0x3b437080ed0002 0x561cb87208023)) (q (w 0xbf4470825b0229 0x1bc00582a70c2a 0xd34229800d00f6 0x1d7c36583c306fa) (w 0x1c143d786b30b7a 0x14bc2dd87430022 0x1bbc000849d0b8e 0x3b437080ed0e16)))) (q (q (q (w 0x36056870c8017 0x3f2005c0ed0016 0x4005869d029e 0x2e076800d01da) (w 0xf94005401190ae 0x39412186e08017 0x1c34000800b0d3a 0x2e076870b0022)) (q (w 0x3ca008c0dd0c95 0x27200cc34d01b2 0x8a00fc08702ba 0x7b415081d90856) (w 0x47446088408047 0x31a016c001098e 0xd843e783570d6e 0xb403c83db020e))) (q (q (w 0x163c397875f01b2 0x41a685bb0e86 0xb624d85bd1156 0x1b441b280a30051) (w 0x1f3c40780651082 0x171c27b802986c2 0x16f439787250ebe 0x7b4150849b005a)) (q (w 0x1adc0378618805f 0x53c0008023005e 0x4416b40238016 0x62424481dd020e) (w 0x69c21583b1075a 0xa840ec8929099e 0x1c942e3852f03da 0x2c24d85bd0e5e))))))) (q (q (q (q (q (q (w 0x1ab4091860e8023 0x1b9401480110002 0x1d7c392872f0046 0x126c2e385bd09ee) (w 0x7b4150814f0016 0x1f3c1ab80c68023 0x1ad41ed810706c2 0x1d7c21480010012)) (q (w 0x16ec3a1858f0e5e 0x1aa424d85bd1156 0x53c000802b0d22 0xb2011c00b0022) (w 0xac3b9800b029e 0xa6008814f0002 0x210419e86cd00f9 0xcc3038239110e))) (q (q (w 0x16ec3a1834d00de 0xac00084c70936 0x53c00080230052 0x1a413b40118022) (w 0x93c24d85c709f2 0x400d80110d5e 0x53c357401b8022 0x6c34c80330022)) (q (w 0x5a008c0010022 0x1f0a008c011029e 0x1cbc3a184ab087e 0x17200bc4ef09da) (w 0xb041cb87150062 0x24d448c82fd056e 0x113c2fe8081089a 0x64001801f11fa)))) (q (q (q (w 0x7b4150811d01b2 0x131c1a6837d0e36 0x4037861f04b6 0x4c0af400381da) (w 0x1f4c22785fd01ae 0x14b42ca84f50d9e 0x131c1a687870a56 0x4e037861f011a)) (q (w 0xe5c2fe84f100b9 0x227c17e80c9015e 0x943d58297007a 0x4c095856b0582) (w 0x187c046825b0006 0xd3440b86bd00de 0x7b4150800106fa 0x2c37580ed0e36))) (q (q (w 0x119a001c0ad0022 0xc5c0038019006e 0x4e00084c70012 0x22c29281a50271) (w 0x2bc07887cf010a 0x13dc28587250e5e 0x11c1ed85e70bbe 0x13bc01380168033)) (q (w 0x237403180830fa6 0x41be84bd072e 0x1cbc40c40178092 0x2fc2778481044a) (w 0x4a43e981c301ee 0x39c0ff8083014e 0xd3400c8017048a 0x12400084c70012))))) (q (q (q (q (w 0x17f41ed80130966 0xa6c35e80e301ae 0x1b6400080090e2a 0x2c353861f0dd6) (w 0x2b400184290022 0x17f4004800e8017 0x3ec27c81b30dd6 0x91409785d9119a)) (q (w 0x1af411b83e7095e 0xeec06186a7016e 0xc00580ad0002 0x205c35340038022) (w 0xc00880a88013 0xc008812c8007 0x2e25b861e8007 0xa007c0490141))) (q (q (w 0x5a4001401190ae 0x4400540138022 0x10dc35e400b8006 0x44009800b001e) (w 0x2e05680030002 0x2b400581050005 0x260a780088007 0x10d407d812f00e5)) (q (w 0x50407680030e1a 0x3b4001870d086a 0x260568009029e 0x10d413980690d15) (w 0x3b400486ef0006 0x2ca004c0090152 0x1aa005c4d709fe 0x20e4028801d085e)))) (q (q (q (w 0x41be84530582 0x2d2007c00308d2 0x44c0f7805f0c4a 0x10f4289854b0072) (w 0x1a74420870904b2 0x171c27b892d0e0e 0x16ec3a185bd0ebe 0xa8400184510936)) (q (w 0x46001877901da 0x8430a8015113d 0x3b434e800106fa 0x12742dd87430dc2) (w 0x4607680110e0a 0x4600887790005 0x16f43af810b0b75 0x227a009c003093e))) (q (q (w 0x14bc1be81090112 0x127c2de85c709ee 0x4c38280010e0e 0xa8434e800501da) (w 0x1cbc40e80ed0022 0x16001849f0b7a 0x1af2006c0ed0019 0x4e0048011815a)) (q (w 0xc64070870901a1 0x163c3a185890b56 0x1e5c2e685d30baa 0x1144056871b103a) (w 0x56001800d07b6 0x187c44f83970565 0x34001837d0042 0x1bac00080ad0d4e)))))) (q (q (q (q (w 0x2b435380150256 0x11440cd4015800a 0x660018017886a 0xdf4159807f0c3d) (w 0xc000800d0582 0x6c1cb889e8037 0x1a9c00c812b06fa 0x1bac000800d015a)) (q (w 0x60028015015a 0x221c420807700f9 0xc36580bd0f9e 0x16f439780ff0c2a) (w 0x3b424e85bb0e86 0x3b400080090d66 0x2a002c0030ef2 0x95c0c282ab01c2))) (q (q (w 0x225447f845107b6 0x16242d587150e76 0x1754007858f0e86 0x207437585cd0ba6) (w 0x4405680b7000e 0x10d40f6842901f6 0x5c0018009001a 0x14000800d0006)) (q (w 0x16c00786ea800f 0x124003812b009e 0x40028013015a 0x3b4001889b0003) (w 0x215c000c0010152 0x1c341118002800b 0x3b4000800506aa 0x15a)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h14 h16 h28 h36 h42 h44 h52 h58 h59 h62 h63 h64 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u46 := (R u62 (R u42 (R u14 Z2348 14) 42) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695665 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1390 u89 89) u123 123),(R Z2645 u123 123),Z3962⟩,⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z1637,Z2909,Z4040⟩,⟨Z925,(R u37 Z1908 37),Z3491,Z4137⟩,⟨(R u21 Z1131 21),Z2257,Z3763,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1452 21),Z2692,Z3981⟩,⟨Z555,(R u37 (R u1 Z1678 1) 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4059⟩,⟨Z972,(R u101 Z1986 101),Z3564,Z972⟩,⟨Z1182,(R u63 Z2388 63),Z3823,Z1182⟩⟩,⟨⟨(R u12 Z149 12),Z1537,(R u62 Z2771 62),Z4000⟩,⟨(R (R (R u14 (R Z697 u10 10) 14) u16 16) u46 46),Z1799,Z3307,(R Z4080 u36 36)⟩,⟨Z1026,Z2045,Z3620,Z1026⟩,⟨Z1216,(R Z2432 u127 127),Z3861,Z1216⟩⟩,⟨⟨Z331,Z1580,Z2838,Z4020⟩,⟨(R u21 (R u1 Z842 1) 21),Z1868,Z3333,(R Z4106 u36 36)⟩,⟨(R u85 Z1065 85),(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u46 46) u58 58),Z3708,(R u85 Z1065 85)⟩,⟨Z1288,(R (R Z2562 u52 52) u58 58),Z3883,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1422,Z2677,Z3966⟩,⟨(R u12 Z516 12),Z1649,(R u57 Z2927 57),Z4044⟩,⟨Z944,(R u101 Z1932 101),Z3512,Z4143⟩,⟨(R u21 Z1142 21),(R u37 Z2287 37),Z3778,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u62 Z1504 62),(R u37 (R u21 Z2710 21) 37),Z3985⟩,⟨(R Z559 u76 76),(R u42 Z1729 42),(R Z3103 u123 123),Z4065⟩,⟨Z985,(R u101 Z2000 101),Z3575,Z985⟩,⟨Z1191,(R u63 Z2392 63),Z3828,Z1191⟩⟩,⟨⟨(R Z164 u36 36),Z1556,Z2795,Z4004⟩,⟨(R Z747 u16 16),Z1811,(R (R Z3311 u126 126) u127 127),Z4086⟩,⟨Z1036,Z2050,Z3644,Z1036⟩,⟨Z1222,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3866,Z1222⟩⟩,⟨⟨(R Z352 u69 69),Z1587,Z2859,Z4025⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),Z3399,(R Z4110 u36 36)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2191 u44 44) u59 59),Z3716,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),(R Z2590 u113 113),Z3898,(R (R (R Z1314 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1429,Z2681,Z3971⟩,⟨(R u12 Z520 12),Z1655,(R u122 (R u121 Z2976 121) 122),Z4050⟩,⟨Z954,(R u101 Z1939 101),Z3521,Z4149⟩,⟨(R u85 Z1156 85),(R (R (R Z2378 u78 78) u106 106) u126 126),Z3786,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u62 Z1513 62),(R u101 (R u85 Z2742 85) 101),Z3989⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z1751,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z4070⟩,⟨Z995,Z2020,Z3608,Z995⟩,⟨Z1197,(R u63 Z2402 63),Z3833,Z1197⟩⟩,⟨⟨Z183,(R u63 Z1562 63),(R u63 Z2811 63),Z4008⟩,⟨Z811,Z1850,Z3319,Z4092⟩,⟨Z1040,Z2056,Z3663,Z1040⟩,⟨Z1228,Z2482,Z3875,Z1228⟩⟩,⟨⟨(R Z377 u16 16),(R Z1605 u127 127),(R (R Z2880 u52 52) u64 64),Z4029⟩,⟨Z899,(R u101 Z1894 101),Z3434,Z4126⟩,⟨(R u21 Z1080 21),Z2214,Z3735,(R u21 Z1080 21)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z2616 u52 52) u59 59),Z3905,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1438,Z2687,Z3975⟩,⟨Z538,Z1659,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4055⟩,⟨Z968,(R u37 Z1961 37),Z3545,Z4155⟩,⟨(R u85 Z1168 85),Z2383,Z3810,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u62 Z1518 62),Z2766,(R Z3994 u36 36)⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R Z1787 u36 36),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4074⟩,⟨(R (R Z1014 u28 28) u52 52),Z2031,Z3615,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1202,Z2413,Z3854,Z1202⟩⟩,⟨⟨(R u14 Z261 14),(R u63 Z1571 63),(R u63 Z2815 63),Z4012⟩,⟨(R (R Z824 u76 76) u78 78),Z1861,Z3325,Z4097⟩,⟨(R u85 Z1060 85),(R u57 (R u42 Z2074 42) 57),Z3689,(R u85 Z1060 85)⟩,⟨(R u57 Z1242 57),Z2487,Z3879,(R u57 Z1242 57)⟩⟩,⟨⟨Z405,(R (R Z1630 u16 16) u64 64),Z2903,Z4035⟩,⟨Z908,(R u101 Z1901 101),Z3454,Z4130⟩,⟨(R u85 Z1109 85),(R (R Z2220 u105 105) u123 123),Z3759,(R u85 Z1109 85)⟩,⟨(R Z1367 u59 59),(R (R Z2641 u113 113) u123 123),Z3913,(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1391 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z3963⟩,⟨Z512,Z1640,Z2910,Z4041⟩,⟨Z936,(R u37 Z1909 37),Z3500,Z4138⟩,⟨(R u21 Z1133 21),Z2266,Z3764,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1496 u89 89) u125 125),Z2693,Z3982⟩,⟨Z556,(R u101 (R u65 Z1692 65) 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4060⟩,⟨Z980,(R u101 Z1987 101),Z3566,Z980⟩,⟨Z1187,Z2389,Z3825,Z1187⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1551 u78 78) u126 126),Z2776,Z4001⟩,⟨Z724,Z1800,Z3308,Z4083⟩,⟨Z1029,Z2046,Z3632,Z1029⟩,⟨Z1217,Z2435,Z3862,Z1217⟩⟩,⟨⟨Z334,Z1582,Z2839,Z4021⟩,⟨(R u21 (R u1 Z847 1) 21),Z1869,Z3339,(R Z4107 u36 36)⟩,⟨(R u85 Z1066 85),(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3710,(R u85 Z1066 85)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2563 u52 52) u58 58),Z3884,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1424,Z2678,Z3967⟩,⟨(R u12 Z517 12),Z1650,(R u57 Z2928 57),Z4045⟩,⟨Z945,(R u101 Z1933 101),Z3515,Z4144⟩,⟨(R u21 Z1143 21),(R (R Z2299 u46 46) u61 61),Z3780,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u62 Z1507 62),(R u37 (R u21 Z2716 21) 37),Z3986⟩,⟨(R Z560 u76 76),(R u42 Z1732 42),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z4066⟩,⟨Z989,Z2009,Z3577,Z989⟩,⟨Z1193,(R u63 Z2394 63),Z3829,Z1193⟩⟩,⟨⟨Z177,(R u63 Z1557 63),(R Z2803 u126 126),Z4005⟩,⟨(R Z749 u16 16),Z1814,(R (R Z3313 u126 126) u127 127),Z4087⟩,⟨Z1037,Z2051,Z3645,Z1037⟩,⟨Z1223,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3868,Z1223⟩⟩,⟨⟨Z353,Z1591,Z2863,Z4026⟩,⟨Z883,(R u101 Z1890 101),Z3427,(R Z4111 u36 36)⟩,⟨Z1076,(R (R Z2193 u44 44) u59 59),Z3719,Z1076⟩,⟨(R Z1335 u89 89),Z2594,Z3899,(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1431,Z2682,Z3972⟩,⟨(R u12 Z521 12),Z1656,(R u122 (R u121 Z2981 121) 122),Z4051⟩,⟨Z956,(R u101 Z1941 101),Z3524,Z4150⟩,⟨(R u85 Z1158 85),(R (R (R Z2380 u78 78) u106 106) u126 126),Z3787,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u14 Z1514 14),Z2753,Z3991⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z1754,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z4071⟩,⟨Z1001,Z2021,Z3612,Z1001⟩,⟨Z1199,Z2404,Z3835,Z1199⟩⟩,⟨⟨Z186,(R u63 Z1563 63),Z2812,Z4009⟩,⟨Z812,Z1852,Z3321,Z4093⟩,⟨Z1041,Z2057,Z3665,Z1041⟩,⟨Z1231,Z2483,Z3876,Z1231⟩⟩,⟨⟨Z401,Z1606,(R (R Z2881 u52 52) u64 64),Z4030⟩,⟨Z901,(R u101 Z1895 101),Z3436,Z4127⟩,⟨(R u21 Z1081 21),(R (R Z2217 u105 105) u123 123),Z3752,(R u21 Z1081 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z2618 u52 52) u59 59),(R Z3906 u36 36),(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1441 u76 76),Z2689,Z3976⟩,⟨Z550,(R u37 (R u1 Z1666 1) 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4056⟩,⟨Z969,(R u37 Z1969 37),Z3546,Z4156⟩,⟨(R u85 Z1170 85),(R u63 Z2385 63),Z3816,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u62 (R u14 Z1519 14) 62),(R u62 Z2767 62),Z3997⟩,⟨(R u14 Z621 14),(R Z1788 u36 36),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4075⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2033 u36 36),Z3616,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1205,Z2415,Z3858,Z1205⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u63 Z1572 63),(R u63 Z2823 63),Z4017⟩,⟨(R (R Z825 u76 76) u78 78),Z1865,Z3327,Z4098⟩,⟨(R u85 Z1061 85),(R u57 Z2076 57),Z3690,(R u85 Z1061 85)⟩,⟨(R u57 Z1245 57),(R u57 Z2490 57),Z3880,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2906,Z4036⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),Z3458,Z4133⟩,⟨(R u85 Z1111 85),(R (R Z2222 u105 105) u123 123),Z3760,(R u85 Z1111 85)⟩,⟨Z1375,(R (R Z2642 u113 113) u123 123),Z3914,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1393 u89 89) u123 123),Z2674,Z3964⟩,⟨(R u12 Z513 12),Z1641,Z2911,Z4042⟩,⟨Z941,(R u37 Z1911 37),Z3508,Z4141⟩,⟨(R u21 Z1140 21),(R (R Z2273 u76 76) u106 106),Z3775,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1500,Z2695,Z3983⟩,⟨Z557,(R u101 (R u65 Z1698 65) 101),(R u122 Z3091 122),Z4061⟩,⟨Z982,(R u101 Z1995 101),Z3570,Z982⟩,⟨Z1188,(R u63 Z2390 63),Z3826,Z1188⟩⟩,⟨⟨(R u12 Z155 12),Z1553,Z2791,Z4002⟩,⟨Z742,Z1801,Z3309,Z4084⟩,⟨Z1032,Z2048,Z3635,Z1032⟩,⟨Z1219,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3863,Z1219⟩⟩,⟨⟨(R Z347 u69 69),Z1584,(R Z2856 u127 127),(R Z4022 u36 36)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1870,Z3341,(R Z4108 u36 36)⟩,⟨(R u85 Z1068 85),(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u46 46) u58 58),Z3713,(R u85 Z1068 85)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R Z2565 u52 52) u58 58),Z3885,(R (R (R Z1311 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1425,Z2679,Z3968⟩,⟨(R u12 Z518 12),Z1653,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4046⟩,⟨Z946,(R u101 Z1936 101),Z3517,Z4145⟩,⟨(R u21 Z1144 21),(R u101 Z2304 101),Z3783,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u62 (R u14 Z1510 14) 62),(R u37 (R u21 Z2719 21) 37),Z3987⟩,⟨(R Z562 u76 76),(R Z1735 u36 36),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z4067 u36 36)⟩,⟨Z990,Z2011,Z3578,Z990⟩,⟨Z1194,(R u63 Z2398 63),Z3830,Z1194⟩⟩,⟨⟨Z179,Z1558,(R Z2804 u126 126),Z4006⟩,⟨Z774,Z1817,Z3317,Z4088⟩,⟨Z1038,Z2054,Z3649,Z1038⟩,⟨Z1225,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3873,Z1225⟩⟩,⟨⟨Z369,Z1596,Z2869,Z4027⟩,⟨Z896,(R u101 Z1891 101),Z3432,Z4124⟩,⟨(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3721,(R u21 Z1077 21)⟩,⟨Z1341,Z2613,Z3901,Z1341⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1433,Z2683,Z3973⟩,⟨(R u12 Z522 12),Z1657,(R (R u122 (R Z2998 u106 106) 122) u126 126),Z4052⟩,⟨Z959,(R u37 Z1959 37),Z3525,Z4151⟩,⟨(R u85 Z1166 85),(R (R (R Z2381 u78 78) u106 106) u126 126),Z3789,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u62 Z1515 62),(R u62 Z2764 62),Z3992⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R Z1763 u106 106),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z4072⟩,⟨(R (R Z1011 u28 28) u52 52),Z2025,Z3613,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1200,Z2409,Z3840,Z1200⟩⟩,⟨⟨(R Z188 u76 76),(R u63 Z1566 63),Z2813,Z4010⟩,⟨Z813,Z1853,Z3322,Z4095⟩,⟨(R u21 Z1050 21),(R u57 (R u42 Z2067 42) 57),Z3668,(R u21 Z1050 21)⟩,⟨Z1232,Z2484,Z3877,Z1232⟩⟩,⟨⟨Z402,Z1608,(R (R Z2884 u52 52) u64 64),Z4031⟩,⟨Z903,(R u101 Z1896 101),Z3437,Z4128⟩,⟨(R u21 Z1085 21),(R Z2218 u105 105),Z3756,(R u21 Z1085 21)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z2619 u52 52) u59 59),Z3908,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1447,Z2690,Z3977⟩,⟨Z551,(R u37 (R u1 Z1672 1) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4057⟩,⟨Z970,(R u37 Z1970 37),Z3550,Z4157⟩,⟨(R u85 Z1171 85),Z2386,Z3817,(R u85 Z1171 85)⟩⟩,⟨⟨Z141,(R u62 (R u14 Z1520 14) 62),(R u62 Z2768 62),Z3998⟩,⟨(R u14 Z622 14),Z1796,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4076⟩,⟨Z1020,(R Z2034 u36 36),Z3618,Z1020⟩,⟨Z1206,Z2417,Z3859,Z1206⟩⟩,⟨⟨Z308,(R u63 Z1573 63),(R u63 Z2824 63),Z4018⟩,⟨Z830,Z1866,Z3328,(R Z4104 u36 36)⟩,⟨(R u85 Z1062 85),(R u57 Z2080 57),Z3691,(R u85 Z1062 85)⟩,⟨(R u57 Z1248 57),Z2541,Z3881,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2907,Z4037⟩,⟨Z921,Z1905,Z3463,Z4135⟩,⟨(R u85 Z1112 85),Z2254,Z3761,(R u85 Z1112 85)⟩,⟨Z1384,(R Z2643 u113 113),Z3915,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1421,Z2676,Z3965⟩,⟨(R u12 Z515 12),Z1646,(R u57 Z2926 57),Z4043⟩,⟨Z943,(R u37 Z1915 37),Z3509,Z4142⟩,⟨(R u21 Z1141 21),Z2276,Z3776,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u14 Z1503 14),Z2700,Z3984⟩,⟨Z558,Z1712,(R u122 Z3093 122),Z4062⟩,⟨Z983,(R u101 Z1996 101),Z3572,Z983⟩,⟨Z1189,Z2391,Z3827,Z1189⟩⟩,⟨⟨(R u12 Z158 12),Z1554,Z2792,Z4003⟩,⟨Z743,Z1808,Z3310,Z4085⟩,⟨Z1033,Z2049,Z3642,Z1033⟩,⟨Z1221,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3864,Z1221⟩⟩,⟨⟨(R Z349 u69 69),Z1585,(R Z2858 u127 127),Z4024⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),Z3351,(R Z4109 u36 36)⟩,⟨(R u85 Z1069 85),Z2170,Z3715,(R u85 Z1069 85)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z2567 u52 52) u58 58),Z3886,(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1427,Z2680,(R Z3969 u36 36)⟩,⟨(R u12 Z519 12),Z1654,(R u122 (R u121 Z2974 121) 122),Z4047⟩,⟨Z953,(R u101 Z1937 101),Z3519,Z4148⟩,⟨Z1154,(R (R Z2376 u106 106) u126 126),Z3784,Z1154⟩⟩,⟨⟨(R u1 Z104 1),(R u14 Z1512 14),(R u101 (R u85 Z2736 85) 101),Z3988⟩,⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z1750,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z4069⟩,⟨Z992,Z2019,Z3579,Z992⟩,⟨Z1195,(R u63 Z2401 63),Z3832,Z1195⟩⟩,⟨⟨Z180,(R u63 Z1560 63),Z2806,Z4007⟩,⟨Z775,Z1846,Z3318,Z4090⟩,⟨Z1039,Z2055,Z3661,Z1039⟩,⟨Z1226,Z2472,Z3874,Z1226⟩⟩,⟨⟨(R Z375 u16 16),(R Z1603 u127 127),Z2875,Z4028⟩,⟨Z898,(R u101 Z1892 101),Z3433,Z4125⟩,⟨(R u21 Z1078 21),(R (R Z2195 u44 44) u59 59),Z3722,(R u21 Z1078 21)⟩,⟨Z1358,(R (R Z2615 u52 52) u59 59),Z3902,Z1358⟩⟩⟩,⟨⟨⟨Z35,Z1435,Z2685,Z3974⟩,⟨Z531,Z1658,Z3052,(R Z4053 u36 36)⟩,⟨Z967,(R u37 Z1960 37),Z3540,Z4154⟩,⟨(R u85 Z1167 85),Z2382,Z3792,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u62 (R u14 Z1516 14) 62),Z2765,(R Z3993 u36 36)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1765,(R u63 Z3231 63),Z4073⟩,⟨(R (R Z1013 u28 28) u52 52),Z2026,Z3614,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1201,Z2412,Z3841,Z1201⟩⟩,⟨⟨(R u14 Z258 14),(R u63 Z1569 63),(R u63 Z2814 63),Z4011⟩,⟨Z823,Z1854,Z3323,Z4096⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 (R u42 Z2070 42) 57),Z3670,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u57 Z1239 57),Z2486,Z3878,(R u57 Z1239 57)⟩⟩,⟨⟨Z404,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2885 u52 52) u64 64),Z4034⟩,⟨Z904,(R u101 Z1898 101),Z3439,Z4129⟩,⟨(R u85 Z1106 85),(R (R Z2219 u105 105) u123 123),Z3758,(R u85 Z1106 85)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2639,Z3911,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1449 21),Z2691,Z3978⟩,⟨Z554,(R u37 (R u1 Z1677 1) 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4058⟩,⟨Z971,(R u37 Z1972 37),Z3563,Z4162⟩,⟨Z1180,Z2387,Z3820,Z1180⟩⟩,⟨⟨(R u12 Z146 12),Z1527,(R u62 Z2770 62),Z3999⟩,⟨(R (R (R u14 (R Z694 u10 10) 14) u16 16) u46 46),Z1797,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4079 u36 36)⟩,⟨Z1022,Z2042,Z3619,Z1022⟩,⟨Z1213,Z2426,Z3860,Z1213⟩⟩,⟨⟨Z309,Z1574,Z2829,Z4019⟩,⟨(R u21 (R u1 Z836 1) 21),Z1867,Z3331,(R Z4105 u36 36)⟩,⟨(R u85 Z1064 85),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3707,(R u85 Z1064 85)⟩,⟨(R u57 Z1251 57),Z2560,Z3882,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z443 65),Z1634,Z2908,(R Z4038 u36 36)⟩,⟨Z923,(R u37 Z1906 37),Z3488,Z4136⟩,⟨(R u21 Z1130 21),Z2255,Z3762,(R u21 Z1130 21)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z3961,(R (R Z1389 u89 89) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
