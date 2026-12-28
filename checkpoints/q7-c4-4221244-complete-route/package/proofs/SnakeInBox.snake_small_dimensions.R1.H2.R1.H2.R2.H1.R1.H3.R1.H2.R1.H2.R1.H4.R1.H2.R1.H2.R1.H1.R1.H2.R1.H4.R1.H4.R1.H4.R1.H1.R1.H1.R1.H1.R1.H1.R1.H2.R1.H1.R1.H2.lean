import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2080349 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138552827412566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 6241869851) (lf 3326211)) (node (lf 43432789794823) (lf 1360022) (lf 9445746397716005191888) (lf 3424585)) (node (lf 31337759285257) (lf 1630279) (lf 132507057627309) (lf 3383707)) (node (lf 15100813469) (lf 14966972615) (lf 7852564565) (lf 1925155))) (node (node (node (lf 13221666949) (lf 16108052592) (lf 13221666949) (lf 13221666949)) (lf 3288719375) (lf 68725987057693) (lf 3391763)) (node (lf 10403094675) (lf 12685107381) (lf 8707908163813707907236) (lf 3359063)) (node (lf 972865490711134344) (lf 1646665) (lf 16040911023) (lf 98966247473176)) (node (lf 125906229469349) (lf 132506252353743) (lf 2072827) (lf 12080144436))) (node (node (lf 22541666164741) (lf 11879686313) (lf 53332690001951) (lf 3457321)) (node (lf 99516339626131) (lf 9298010295745849426076) (lf 132506789404901) (lf 3514795)) (node (lf 8117414157133615939724) (lf 745549) (lf 1007733) (lf 98966515908636)) (node (lf 127004935774343) (lf 981902380672499858) (lf 9445872513900345000124) (lf 14362001475))) (node (node (lf 110512261243017) (lf 33538930286613) (lf 1843297) (lf 3211577)) (node (lf 87421443301511) (lf 1614019) (lf 1007723) (lf 3285391)) (node (lf 18144022470681) (lf 14832771277) (lf 2007219) (lf 10603888670)) (node (lf 128104984289447) (lf 122610110881943) (lf 17249050849) (lf 123158724870216)))) (node (node (node (node (lf 1204359) (lf 15772418144) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 14967087323) (lf 3482023)) (node (lf 927837190414786694) (lf 3825639449) (lf 9445746396616225063072) (lf 3195211)) (node (lf 10330428900450345598984) (lf 118211393167559) (lf 139104127393965) (lf 86871082516496)) (node (lf 8264866511433774596240) (lf 16040714383) (lf 16980549813) (lf 11274838056))) (node (node (lf 2617434119) (lf 16040468655) (lf 123709890977949) (lf 3473689)) (node (lf 14161207443) (lf 139100906021045) (lf 1892455) (lf 3539287)) (node (lf 50031738740763) (lf 128106595147973) (lf 1974385) (lf 10201235480)) (node (lf 125906229436549) (lf 132506252353741) (lf 2056379) (lf 117659824472116))) (node (node (lf 40134926082057) (lf 11879653521) (lf 123710025195735) (lf 3260715)) (node (lf 99516339626117) (lf 12685025441) (lf 132506789404841) (lf 3457381)) (node (lf 86441664234464075638292494) (lf 1679555) (lf 974931) (lf 10469670940)) (node (lf 15503515783) (lf 12544308438262509879316) (lf 140754267521246) (lf 15301640259))) (node (node (lf 24740957921293) (lf 93091568007182266614972436) (lf 12987084341976450695248) (lf 3326269)) (node (lf 118207768879239) (lf 1613893) (lf 2056427) (lf 3482023)) (node (lf 18143888220177) (lf 15906611405) (lf 1859795) (lf 15771877406)) (node (lf 1044931881915957384) (lf 999917878962176198) (lf 2105569) (lf 14362001492)))) (node (node (node (node (lf 1089541) (lf 15772450916) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 16846151899) (lf 3383707)) (node (lf 114910844559497) (lf 94905178124558541550665754) (lf 13134604257418382426180) (lf 3342667)) (node (lf 88520954929289) (lf 127007083520135) (lf 1957999) (lf 117657408552976)) (node (lf 811043) (lf 62128917192777) (lf 7986798679) (lf 117659019165736))) (node (node (lf 11208302727) (lf 1450033) (lf 139103322218653) (lf 3440925)) (node (lf 46730922074131) (lf 16980091061) (lf 108203214782563297027211302) (lf 3211615)) (node (lf 120409073885339) (lf 119310502109321) (lf 132507192107185) (lf 126454038577176)) (node (lf 1026919682631049348) (lf 8855446076609906966728) (lf 114852675792889672658419804) (lf 12080472116))) (node (node (lf 84122371432581) (lf 1466419) (lf 15101321423) (lf 3211569)) (node (lf 1237015) (lf 17181409440) (lf 128108474212521) (lf 3408231)) (node (lf 88521357615255) (lf 1794243) (lf 1007667) (lf 10469859356)) (node (lf 31339370061861) (lf 1761367) (lf 16779165918) (lf 1925187))) (node (node (lf 86321394720901) (lf 1098981675319574692) (lf 12987084341976450596896) (lf 3350935)) (node (lf 10671546503) (lf 97926090784102505085681668) (lf 68726792429645) (lf 3449251)) (node (lf 10805829789) (lf 5436465223) (lf 2007157) (lf 12080021539)) (node (lf 483375) (lf 999917328870719638) (lf 3162371) (lf 1925204)))) (node (node (node (node (lf 11074084997) (lf 15772467302) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 53332555816989) (lf 3162383)) (node (lf 1543675923) (lf 1548349) (lf 134705812644037) (lf 3424597)) (node (lf 720660063086346376) (lf 7896134315035445444742) (lf 16175194319) (lf 85772107743256)) (node (lf 99517413531813) (lf 101553901283135817486237712) (lf 7919796280) (lf 11275165736))) (node (node (lf 13355901063) (lf 11216124826914795126800) (lf 1135030266232520860) (lf 3162407)) (node (lf 46731190509573) (lf 103915996946589) (lf 1071984270166999238) (lf 3375457)) (node (lf 85837127663781805736280084) (lf 8560262138234951729288) (lf 9445818464107209818288) (lf 138548666662936)) (node (lf 11745435815) (lf 5839167571) (lf 114852675792886373586534460) (lf 13422362691))) (node (node (lf 110511187370117) (lf 12148170899) (lf 14967038159) (lf 3424565)) (node (lf 47830836371475) (lf 565315) (lf 1049465172316979368) (lf 3195245)) (node (lf 999887088878043286) (lf 5436448781) (lf 111830139851395718072385586) (lf 92369580261406)) (node (lf 10920724719606218145800) (lf 12618104419007622332438) (lf 70926889525345) (lf 16912449603))) (node (node (lf 774704907479523460) (lf 1098981675319459988) (lf 123710025113761) (lf 3293509)) (node (lf 7895918115861830975622) (lf 125907840311429) (lf 132507057823949) (lf 3391869)) (node (lf 15100813471) (lf 7449862223) (lf 958517) (lf 14362001443)) (node (lf 1925293) (lf 123709622395033) (lf 3252619) (lf 125358687682646))))) (node (node (node (node (node (lf 1106053) (lf 125359358771296) (lf 1106053) (lf 1106053)) (lf 3288702989) (lf 8255168603) (lf 3350935)) (node (lf 9961593105863934074886) (lf 11946737814) (lf 9445746397716005191840) (lf 3457353)) (node (lf 31338296188937) (lf 56630687899719) (lf 139104127590605) (lf 3309953)) (node (lf 10805780625) (lf 16040714439) (lf 7852564533) (lf 16107044899))) (node (node (node (lf 13221798021) (lf 16912449643) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 68725718556701) (lf 3375385)) (node (lf 12013707411) (lf 12685107357) (lf 9003056068993060733092) (lf 3408215)) (node (lf 972865490711117960) (lf 1477224663142154308) (lf 131407143362735) (lf 10201096216)) (node (lf 125905424130181) (lf 123709085556937) (lf 16980599003) (lf 13087703092))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 52232909938719) (lf 3506473)) (node (lf 86321931657349) (lf 174826577149998) (lf 128108608659657) (lf 3539297)) (node (lf 8117414157133615890572) (lf 745551) (lf 958547) (lf 10469531676)) (node (lf 11745419399) (lf 51132995510293) (lf 9445872513899808129212) (lf 14362894422))) (node (node (lf 6198790635083801870468) (lf 31339638464533) (lf 70925010329693) (lf 3277113)) (node (lf 10671562903) (lf 1630403) (lf 1941739) (lf 3408241)) (node (lf 53328528793629) (lf 15906513101) (lf 2056419) (lf 117658348077086)) (node (lf 792726454291169416) (lf 122609976631447) (lf 2105597) (lf 126457259802696)))) (node (node (node (node (lf 1597575) (lf 131956428636256) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 14832853203) (lf 3514795)) (node (lf 927837191354310790) (lf 3825541145) (lf 6913040483) (lf 3244363)) (node (lf 10330428900450345582600) (lf 127007486189767) (lf 8855504637150434525356) (lf 92368640737296)) (node (lf 303139) (lf 1712209) (lf 16443547829) (lf 13087604776))) (node (node (lf 4764917767) (lf 11745419407) (lf 139103053766813) (lf 3490073)) (node (lf 14161240211) (lf 139100906021021) (lf 13208400242012121219142) (lf 3539291)) (node (lf 10404369013426366930962) (lf 110514274869385) (lf 70926084186161) (lf 117657945423896)) (node (lf 810742502202318980) (lf 132505178579089) (lf 16846119099) (lf 123157382692916))) (node (node (lf 92919001325703) (lf 16174686377) (lf 15101321435) (lf 3309867)) (node (lf 702645114753925252) (lf 17248526497) (lf 128108608430249) (lf 3506533)) (node (lf 86441664369572614550798358) (lf 1794253) (lf 974899) (lf 117658213859356)) (node (lf 1035923583082487942) (lf 12544308434414017740820) (lf 17181917422) (lf 15302418532))) (node (node (lf 42333143965709) (lf 93091568025196665124454420) (lf 12986944728738600452128) (lf 3162431)) (node (lf 14429659287) (lf 55531042054213) (lf 1941613) (lf 3506545)) (node (lf 53328528777241) (lf 14832738445) (lf 1859763) (lf 131951999451166)) (node (lf 1044931881915941000) (lf 999917878962176150) (lf 17249050865) (lf 15033172052)))) (node (node (node (node (lf 4630683653) (lf 131956697071716) (lf 4630683653) (lf 4630683653)) (lf 12684992653) (lf 14698569883) (lf 3178765)) (node (lf 7674566190327676371080) (lf 12685107379) (lf 13134604257418382426148) (lf 3244369)) (node (lf 119307817394327) (lf 127008023109831) (lf 16175194343) (lf 123154966773776)) (node (lf 1351717) (lf 53331750363153) (lf 8590901364) (lf 123156577386536))) (node (node (lf 13355786375) (lf 26941189333009) (lf 139103053652125) (lf 3522845)) (node (lf 29139004497941) (lf 12684992669) (lf 131407277777063) (lf 3277151)) (node (lf 981871590655615122) (lf 8560262142083443769540) (lf 132507192074417) (lf 10201423896)) (node (lf 1368103) (lf 8855378520966094717072) (lf 114852675792889672658288700) (lf 15772057652))) (node (node (lf 92918464454789) (lf 3959840787) (lf 15101321375) (lf 3244337)) (node (lf 17044108140563) (lf 17181311136) (lf 132506789159081) (lf 3457383)) (node (lf 122606352326811) (lf 1053962173398220994) (lf 811091) (lf 131951865233436)) (node (lf 26940786647049) (lf 52232641372183) (lf 2105473) (lf 1925315))) (node (node (lf 95118293082253) (lf 1098981675319574676) (lf 12987084341976316379168) (lf 3547567)) (node (lf 118208171532423) (lf 125907840344261) (lf 110016382146554406048989228) (lf 3187075)) (node (lf 123705863954589) (lf 5436465167) (lf 1024117) (lf 1597475)) (node (lf 10994736881380318609442) (lf 123709622509769) (lf 3187075) (lf 16107044948)))) (node (node (node (node (lf 13221568645) (lf 131956831289446) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 53332555767885) (lf 3244303)) (node (lf 1812111379) (lf 68723570810909) (lf 128108474179749) (lf 3473749)) (node (lf 7969714099905612644488) (lf 8486430125394151096454) (lf 16175194287) (lf 86871619387416)) (node (lf 95119098552453) (lf 123709085573321) (lf 8590901304) (lf 15771959336))) (node (node (lf 13356032135) (lf 11879702697) (lf 1135028616763637916) (lf 3260711)) (node (lf 46732801187861) (lf 139100905971885) (lf 1071984270166999206) (lf 3408225)) (node (lf 85837127663781805736230924) (lf 8560262142083443769480) (lf 9445818464106941382832) (lf 86871887822876)) (node (lf 127005338443943) (lf 5704933395) (lf 139105067180221) (lf 13423370312))) (node (node (lf 110512261111941) (lf 1532083) (lf 14967038111) (lf 3473717)) (node (lf 47830836371463) (lf 581699) (lf 893035) (lf 3244397)) (node (lf 999887088878043278) (lf 6241755205) (lf 2056437) (lf 98966650126366)) (node (lf 10920724719606218129416) (lf 122610110882003) (lf 8657969249) (lf 16913031292))) (node (node (lf 918828892453732493) (lf 1458342) (lf 123709890961617) (lf 3342661)) (node (lf 1253401) (lf 918844288368394372) (lf 132507057823917) (lf 3416479)) (node (lf 10805813401) (lf 14027448519) (lf 8389566565) (lf 15033172003)) (node (lf 1532079) (lf 123159866687688) (lf 3260675) (lf 126458199326806))))) (node (node (node (node (node (lf 1204357) (lf 126458870415456) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 6376087579) (lf 3416479)) (node (lf 96217938927759) (lf 31339638497305) (lf 9445746397716005126304) (lf 3490121)) (node (lf 10330320810210796666888) (lf 56630687883271) (lf 139104127590573) (lf 83572547584016)) (node (lf 15100813465) (lf 16040845519) (lf 7852433461) (lf 16912449571))) (node (node (node (lf 7231862348606289805445) (lf 16913358972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 105181121517887267174711324) (lf 3408153)) (node (lf 14161191059) (lf 16980091067) (lf 9003074083391570215076) (lf 3473751)) (node (lf 17044376608787) (lf 1477224663142154248) (lf 16040714415) (lf 13087473688)) (node (lf 125906229502117) (lf 132505178579145) (lf 16980598971) (lf 109963242962996))) (node (node (lf 40133852274697) (lf 11879686289) (lf 52232641437727) (lf 3522857)) (node (lf 99516339658901) (lf 174826577149982) (lf 128108608659625) (lf 3391845)) (node (lf 1302559) (lf 12175328519692063703106) (lf 1007735) (lf 13087506460)) (node (lf 15503581351) (lf 12544308438262509879364) (lf 9335178535360133824700) (lf 15033172035))) (node (node (lf 7379382255801213173892) (lf 93091568025198314593337380) (lf 70925010313297) (lf 3506491)) (node (lf 118208171548823) (lf 1728707) (lf 1958123) (lf 3441009)) (node (lf 53328528793625) (lf 14832738501) (lf 2056403) (lf 123155906297886)) (node (lf 1044931881915957412) (lf 118211661586583) (lf 17248952545) (lf 131954818023496)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 16846135515) (lf 3547567)) (node (lf 44533509398543) (lf 1405154423310975000) (lf 15504023779) (lf 3260747)) (node (lf 88520954929301) (lf 127008023060679) (lf 9298240007368015970476) (lf 98965710602256)) (node (lf 319523) (lf 53331750412361) (lf 974951) (lf 109962437656616))) (node (node (lf 79187223900077411688054791) (lf 16040452263) (lf 139103322218701) (lf 3522841)) (node (lf 1220629) (lf 12685058221) (lf 13208400242012121219110) (lf 3244381)) (node (lf 102815008792731) (lf 128107132035271) (lf 13577380161132323012656) (lf 123155503644696)) (node (lf 1026915284316102788) (lf 132506252353737) (lf 2072701) (lf 125356405981236))) (node (node (lf 110511187370119) (lf 16174686353) (lf 123710025162959) (lf 3326251)) (node (lf 810731505810817156) (lf 12617908384) (lf 132506789388489) (lf 3539301)) (node (lf 86441664369572614550798350) (lf 1695939) (lf 1007715) (lf 123155772080156)) (node (lf 1384489) (lf 102762974726246480931749908) (lf 17181917406) (lf 15435874371))) (node (node (lf 9887797121270329483268) (lf 134702322458773) (lf 12987084341976450695200) (lf 3244351)) (node (lf 10671546515) (lf 55531042086981) (lf 68727060930661) (lf 3359091)) (node (lf 53328528777233) (lf 15906480269) (lf 1728691) (lf 138549069316126)) (node (lf 385069) (lf 972895731106496662) (lf 17249050849) (lf 15301640276)))) (node (node (node (node (lf 9463472261) (lf 138553766936676) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 1810525) (lf 3244301)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 13134604253569890156580) (lf 3375445)) (node (lf 119307280507017) (lf 118211393151111) (lf 132507192058063) (lf 131951059927056)) (node (lf 55528894308389) (lf 62127843385361) (lf 70376663973944) (lf 125355600674856))) (node (node (lf 11208351879) (lf 26941055115281) (lf 1135030266232520908) (lf 3359007)) (node (lf 46731190542357) (lf 16980091053) (lf 128108608413863) (lf 3293535)) (node (lf 981886983818403986) (lf 7969930299079227113608) (lf 9445818464107210014928) (lf 15771828248)) (node (lf 10846892702916925472774) (lf 8855446076609906966672) (lf 114852675792889672121417788) (lf 131953475846196))) (node (node (lf 110510650499205) (lf 1482931) (lf 14967070935) (lf 3375413)) (node (lf 17044108140551) (lf 140750106263712) (lf 1080992019110461640) (lf 3506535)) (node (lf 122606352326807) (lf 5436448837) (lf 811059) (lf 138548935098396)) (node (lf 10920724719606218145828) (lf 12618104422856248672326) (lf 8658067569) (lf 16107044931))) (node (node (lf 112710479126669) (lf 1098977826827436180) (lf 123710025212065) (lf 3195205)) (node (lf 14429708439) (lf 112713432342661) (lf 110016824881924623630434348) (lf 3219847)) (node (lf 10805829785) (lf 6375989319) (lf 958565) (lf 13422362659)) (node (lf 1433773) (lf 123709622509721) (lf 3195139) (lf 16912449620)))) (node (node (node (node (lf 11074117765) (lf 138553901154406) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 68725987057749) (lf 3260687)) (node (lf 82814444134824463330082835) (lf 11658900734477227950124) (lf 9003074085041039229124) (lf 3490133)) (node (lf 972865490711134356) (lf 8486466154191170060422) (lf 132507191861423) (lf 10200834072)) (node (lf 125905692598437) (lf 132505178595529) (lf 8590884920) (lf 131952670539816))) (node (node (lf 1122313) (lf 11879702673) (lf 1135030266232406172) (lf 3309863)) (node (lf 86321931657363) (lf 139100905971869) (lf 1044962122311188646) (lf 3440993)) (node (lf 121506840682645) (lf 8560262142083443753096) (lf 9445818463007429755056) (lf 10469269532)) (node (lf 11342766215) (lf 14698602707) (lf 9445872513900345131228) (lf 688195))) (node (node (lf 110511187435657) (lf 1466515) (lf 14966972575) (lf 3506485)) (node (lf 10268893331) (lf 680003) (lf 909419) (lf 3309933)) (node (lf 999887088878010510) (lf 7315497029) (lf 2007267) (lf 10603749406)) (node (lf 97318121824421) (lf 119311441748167) (lf 1729453183732678752) (lf 13422461000))) (node (node (lf 17043571204103) (lf 1458326) (lf 123709890961569) (lf 3342663)) (node (lf 13745439023113) (lf 1026930679425286276) (lf 139104396091597) (lf 3441021)) (node (lf 123705863938201) (lf 14966989007) (lf 8389566549) (lf 15301640227)) (node (lf 128655344124076) (lf 119311374549144) (lf 3285391) (lf 15772336214))))) (node (node (node (node (node (lf 1597573) (lf 15033262176) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 104576584825608357357961242) (lf 3449251)) (node (lf 113810124972175) (lf 3825639465) (lf 9445746397715736690848) (lf 3162443)) (node (lf 10330428900450345598996) (lf 98531217821735768159698950) (lf 130307497500845) (lf 85771570872336)) (node (lf 15100813457) (lf 14966972559) (lf 16980549861) (lf 98967321215016))) (node (node (node (lf 4764852231) (lf 138554572243056) (lf 4764852231) (lf 4764852231)) (lf 11879702671) (lf 139103322218715) (lf 3424537)) (node (lf 10403111059) (lf 103916399665309) (lf 9003074085041038983332) (lf 3490135)) (node (lf 32437673615379) (lf 1477224663142137864) (lf 8855513644349823500462) (lf 109961363914776)) (node (lf 125905692565637) (lf 114912724066449) (lf 2056411) (lf 12080283700))) (node (node (lf 40134926016521) (lf 16174686381) (lf 12913153249393756454942) (lf 3162411)) (node (lf 99516071190661) (lf 174826577051678) (lf 132506789404873) (lf 3424613)) (node (lf 52228882915351) (lf 1695949) (lf 974947) (lf 109961632350236)) (node (lf 127005338427527) (lf 12544200348022960848916) (lf 9445872510601273245884) (lf 15033983072))) (node (node (lf 15944059559941) (lf 93091568025198314593337364) (lf 70925010313249) (lf 3244349)) (node (lf 10268893319) (lf 1859779) (lf 1925347) (lf 3457393)) (node (lf 53328528793617) (lf 15906480325) (lf 2056371) (lf 126454441230366)) (node (lf 1044928033423917192) (lf 122609976533143) (lf 2105585) (lf 138551887888456)))) (node (node (node (node (lf 106662426886276) (lf 126459138850916) (lf 106662426886276) (lf 106662426886276)) (lf 11611185293) (lf 14832853147) (lf 3358983)) (node (lf 82209907356971112272592904) (lf 4228341787) (lf 1876069) (lf 3293515)) (node (lf 84122774184073) (lf 118210990497927) (lf 9298226494919463764140) (lf 9664225296)) (node (lf 417827) (lf 53331750412305) (lf 974935) (lf 11274977320))) (node (node (lf 10134560903) (lf 16040452239) (lf 123709890863261) (lf 3244315)) (node (lf 15944596496403) (lf 12685058205) (lf 13208400238163494748198) (lf 3277149)) (node (lf 102814874558611) (lf 128106595147913) (lf 13577380161132188794928) (lf 125354526933016)) (node (lf 1026919682362613892) (lf 132505178546321) (lf 70926889607261) (lf 126455917625396))) (node (node (lf 110512261111943) (lf 8855234388183685070992) (lf 15101321431) (lf 3178801)) (node (lf 810733704834072708) (lf 17181409456) (lf 132506789388457) (lf 3359079)) (node (lf 86441664369572614550765582) (lf 1794255) (lf 1007699) (lf 126454307012636)) (node (lf 26940786663461) (lf 12544308438262509764628) (lf 17181819102) (lf 15436636262))) (node (node (lf 9887797121271134789636) (lf 846776247694688404) (lf 106390194929471084095471648) (lf 3277119)) (node (lf 14429642899) (lf 55531042021381) (lf 62129722662989) (lf 3252619)) (node (lf 53328528744465) (lf 8707854109071898083468) (lf 1126034062429536434) (lf 11274616867)) (node (lf 483373) (lf 999917878962077846) (lf 17248952545) (lf 15435874388)))) (node (node (node (node (lf 10000343173) (lf 15435915366) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 53332555817045) (lf 3326221)) (node (lf 7674638256168252833928) (lf 1126003273486450842) (lf 13134604257418382180388) (lf 3391829)) (node (lf 88520954912905) (lf 127008023044231) (lf 132507192058031) (lf 138548129792016)) (node (lf 55528088969221) (lf 62128917192721) (lf 70376663973944) (lf 126455112319016))) (node (node (lf 11208417415) (lf 62125695639569) (lf 1008927827197264028) (lf 3522847)) (node (lf 46732801155093) (lf 16980091037) (lf 131407143297191) (lf 3318163)) (node (lf 1286173) (lf 8560226109437932765320) (lf 9445818464107210014896) (lf 131951596797976)) (node (lf 10847144907794593103878) (lf 1728595) (lf 114852565098911132447113276) (lf 138550545711156))) (node (node (lf 92919001325701) (lf 12550840499) (lf 14967070879) (lf 3391797)) (node (lf 47830836387863) (lf 1597507) (lf 1080992019110461608) (lf 3178861)) (node (lf 720663361889681550) (lf 7315529805) (lf 679987) (lf 10603487262)) (node (lf 10920724715757726105608) (lf 12618104422856248672278) (lf 8658067553) (lf 16107724912))) (node (node (lf 112711552835717) (lf 9002857884217955877012) (lf 123710025179297) (lf 3227973)) (node (lf 14429642887) (lf 125907571875973) (lf 139104396091621) (lf 3375485)) (node (lf 10805829777) (lf 5302181903) (lf 958549) (lf 688163)) (node (lf 1532077) (lf 119311441666201) (lf 3227907) (lf 123159664394326)))) (node (node (node (node (lf 11074183301) (lf 16107044971) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 53332555767837) (lf 3457297)) (node (lf 10134659219) (lf 11658900734476825231388) (lf 9003074085041039229092) (lf 3539285)) (node (lf 972861642219094152) (lf 8486466157489704943750) (lf 16040911055) (lf 92369177608216)) (node (lf 99517145063557) (lf 114912858284177) (lf 2056315) (lf 138549740404776))) (node (node (lf 22541666164743) (lf 16174686383) (lf 1826911) (lf 3408169)) (node (lf 99516071190675) (lf 139100905906333) (lf 1071983720075411622) (lf 3473761)) (node (lf 6936696433977169445004) (lf 647245) (lf 974965) (lf 92369446043676)) (node (lf 15503532199) (lf 14430134419) (lf 9445872513900345131196) (lf 1597524))) (node (node (lf 110512261177481) (lf 1482805) (lf 8265145767599913156766) (lf 3522869)) (node (lf 118207768879251) (lf 811075) (lf 876643) (lf 3342701)) (node (lf 1318945) (lf 7315628109) (lf 2007251) (lf 13087522846)) (node (lf 128104447402149) (lf 122610110881991) (lf 17249050865) (lf 117661166649416))) (node (node (lf 43432789811215) (lf 11946737814) (lf 141302345474257) (lf 3408201)) (node (lf 31337759301653) (lf 1026932878448541828) (lf 139104396091565) (lf 3506557)) (node (lf 10805813393) (lf 16040730831) (lf 8389566517) (lf 15435874339)) (node (lf 3288703013) (lf 123159866572952) (lf 3293443) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9be137856104f1 0x9ba13cc25504f9 0xf5a414c0c9033e 0x83c09f482b8772) (w 0x153c1e2413f841a 0x182437e869b0b62 0x125c36386c90c0e 0x1b12304c4ed05d6)) (q (w 0x156c2e1482d8df6 0xabc13945c38b8e 0x20be22c83e88b8f 0x1be2418c7010d41) (w 0x20ce35d86f98df6 0x1286250855d094d 0x12ea117c22f0111 0x15942e444a78ad6))) (q (q (w 0x114422583528abb 0x113418483ee906b 0x1b8e37c86e2906f 0x4d241cc0b304cd) (w 0x18ea09ac25d04b6 0x13dc3f6463b8dc2 0x1db241dc7f30fea 0x48241ec80d02f2)) (q (w 0x122c255483f82ea 0x16842f185c09083 0x1a8438086949087 0x6140ba8764908b) (w 0x21261588842908f 0xac4425c5891085 0x213e38086b8909b 0x15dc1ea88450795)))) (q (q (q (w 0x1bb42ac48518772 0x17a424145598c22 0x1bb637886588c23 0x214e2d085130b95) (w 0x21563b3876d0ed6 0x1aec42bc6fb0d2d 0x216e27b849c90b3 0x12f2427c84f0d41)) (q (w 0x217e186885d837e 0x1a62430c30d07d9 0xf3431888638de2 0x216423543cd8276) (w 0x16fa318c577079e 0xc3c1f748658b42 0x17f62fe861c90cf 0x219a30ec58f10a1))) (q (q (w 0x1c0437b4851889e 0x1014200846a90cf 0x21a612081fc880b 0x16fa435c24b05a9) (w 0x1a3a436c5610ace 0x7cc1a2864b0d6e 0x21be0de827e8c97 0x165a438c24b059d)) (q (w 0xac42e048738aea 0xf3a43ac5a10b12 0xb4a1e3c3c70a86 0x180c326487782ea) (w 0x21d43aa464d83e6 0xa0243ac17b0e82 0xac41674879837a 0xaf42c485c090f7))))) (q (q (q (q (w 0x21fe37d865690fb 0x220621984fd0b85 0x220e34e86c10cb9 0x221e1e5888584d2) (w 0x222636486e90d35 0x11ca445c4950796 0xaf4139488d90b2 0x223e0dc8280857b)) (q (w 0x1a721e7c88d079d 0x1614443488d8d82 0x22460c287aa910f 0x1fda449c1850fd5) (w 0x1c043674895830a 0x22662b6827e912f 0x226e26581c103d1 0x16f244ec43110f9))) (q (q (w 0x6640f5489f8ac2 0x92c16948a18482 0x5ec06281229147 0x1d7e3af800e914b) (w 0xaf612a85890579 0x229e0bd82b705a9 0x99c376c6ed0df9 0x2cc210829b0b66)) (q (w 0x17409048a98afe 0x22b62a285b29157 0x15ba457c0c30245 0x1bc434048b18b56) (w 0x16842e448b38d7a 0x128c108850c916b 0x8440f548b7893a 0x7f245cc50d0416)))) (q (q (q (w 0x16ca45dc2a90576 0x14c0f548bd9066 0x22fe281849c80a7 0xaae15582bf03f9) (w 0x124215fc6030c01 0x1b141e286018aa6 0x15ba301c6050d2e 0x1b0435346c584b6)) (q (w 0x23060ca81d48d4f 0xf22461c25b03f9 0x23162c2841f0176 0x1252419c83308e5) (w 0x14041a948c7832a 0xb8c29d853706f6 0x22f645e846c9193 0x1a12465c5a903f9))) (q (q (w 0x183431646858d82 0x233617583c48c5b 0x1bf2467c0b50e81 0x153c1e4486390c6) (w 0x182c37e869d0b66 0x182e32c865d0c0e 0x17de2fc85f70001 0xf222fcc57d0c15)) (q (w 0x1bf42ab86070d32 0x15f42fc85b304ce 0x182e11282ce8c0f 0x14dc29d83630a1d) (w 0x1a661de88b08cb3 0x1a763d282eb0f59 0x22c60e288c304f9 0x9c2468c02305f9)))))) (q (q (q (q (q (w 0x183432248d384aa 0x6ee0dd81fc8c8b 0x234a306c60d0cbd 0x22cc239465f834a) (w 0x23562fc82669167 0xe4419148d78afa 0x16c443183c891b3 0x236e2be85450a92)) (q (w 0x7f2345c68b0689 0xa9c0fe48dd8542 0x1ba437342a78572 0xbac19146bf8d7e) (w 0x195c37d86248dcf 0x237e10682728caf 0x23862c280b704d1 0x233a341c6e90d05))) (q (q (w 0x1a5c1e348cf816e 0xec404b46058c0a 0x238e282849e8d2f 0x2472c8570c49) (w 0xf222f8c5f30be2 0x1ba432045f3883e 0x239e20f846c8c83 0x232a474c60d11c1)) (q (w 0x239408348cb89d2 0x63c47048eb8792 0x1bc431348e18316 0x23b612d82968c4f) (w 0x2352477c5a10b95 0x23562bf829b0176 0x50a2fcc5f904d5 0x58c45e48f1802a)))) (q (q (q (w 0x222479c57f0536 0xab446e40898456 0x235621188d491bb 0x23d629d83630a6d) (w 0xb4c168823d11b9 0x23e604f80ca91ef 0xf2247dc2b105a1 0xc07c48fd8846)) (q (w 0x14840fe4005800a 0x8a4104824e91ff 0xfa2480c2d305a2 0x11241f44903889a) (w 0xefc1f64905877a 0x12cc29e490781de 0x113c2e649098a72 0x20ac42283c89217))) (q (q (w 0xac441288dc908b 0xa8c15981fc921b 0x243e22985cc8547 0x1b3a488c5810795) (w 0x1bd433a46cf90ce 0x95c0d682708ceb 0x60416a486783ee 0xe401d827e85ab)) (q (w 0x245624684ba9227 0x9f2372c6f10dc9 0x3ac13e49178ada 0x246e28885ca9233) (w 0x8fc48ec2a305a1 0x218c2db491f85a6 0x1b1e37886c69243 0x1b4a378c8890921))))) (q (q (q (q (w 0x113424346d38dd2 0x39c0e549238742 0x249613d827d044a 0x9ea457c059115d) (w 0x9fa493c5cb0966 0x1ba4364492981a2 0x48400b811c8d93 0x14bc37286809257)) (q (w 0x1a060238395064e 0x23da372c22505a5 0x71413d48f7830e 0x13ac174836e925b) (w 0x1bdc34a85b7078a 0xee41eb86a10e02 0x1cac03c87290846 0x114c2278475000a))) (q (q (w 0x167c21f8479106a 0x172c2e782d30b1a 0x71411682250e62 0x23dc13c827b01a2) (w 0x1ce438c85730bd2 0xac415782ad11ba 0x95439a87250532 0x182a03cc2870e42)) (q (w 0x1c8412a827b0bd2 0x95413d46a1850e 0x24be14387210def 0x24c600b801904dd) (w 0x1742499c44f07d1 0x17a44854935896e 0x1a0249bc55b1217 0x144c39b85d509da)))) (q (q (q (w 0x17a447b85cb0e0a 0x1cbc39a872705d6 0x11dc031833a8d03 0x243c2e68479000a) (w 0x17a447b892705a2 0x12dc340827904aa 0x72c49b85e90b96 0x9e439c8729006e)) (q (w 0x7342ad85890b16 0x1a8414387210e6a 0x9e2031c079125e 0x1a860078681813e) (w 0x7c350803704f1 0x24bc03188d304e6 0xa1c390825500f2 0xb42031c28b0e4a))) (q (q (w 0x1fd203cc1850bd2 0x164c350c5730aee 0x232c27285ca925f 0x17a4169822511ba) (w 0x24e603c82ad030a 0x1bda49dc4f70b7d 0x174c2c949399272 0x24fe2c78592927b)) (q (w 0x1b8c29749418baa 0x218c2d846e38b62 0x158c2e54943878a 0xe541934945897e) (w 0x251e11485ca872b 0xd8c244494985a6 0x13341d6853a8913 0xafe15f80009297))))))) (q (q (q (q (q (q (w 0x164a4a6c44f07dd 0x8fc46e494f8baa 0x1b96372827a92a3 0x72a4a9c55b0b95) (w 0x172c13d851b0a26 0x9d24abc29512ab 0x9ea4acc58b0352 0x16842e5895b845a)) (q (w 0x257e24584ac92bb 0x6b24b0c5770b25 0x9d24b1c53909f2 0x113c1f548df91be) (w 0x259e2c7896092cb 0xa024b4c2950add 0x122c257496b844a 0x20d4002896292db))) (q (q (w 0x173c13a844f08f2 0x8dc116873712a6 0x1c140bc82ad11ba 0x9ec47b82d3059e) (w 0x1c9411881cd0bd2 0x173a41ac2550e6a 0x237407c822d089e 0xb4c167803702f2)) (q (w 0x20d404f85e904f6 0x9e412a87350462 0x18e49c80630516 0x20d612a895d1175) (w 0x23f247bc8cb0b95 0x23ba49cc5730772 0xa940fe82d30452 0x22442f68963856a)))) (q (q (q (w 0x18c14387b308c2 0x25c6073827c92df 0x8fc0fe825b12ae 0x17544b349578412) (w 0x255c4bac7b512e7 0x118444881cd05a6 0x18c4b787b70f66 0x18c3d385e9050e)) (q (w 0xa940fe4957850e 0xcc007496f856a 0x9f42b6825d07da 0xfd407581211256) (w 0x118444889570f52 0x255e03182870f46 0xa1c230889105a1 0x255e2f4895700c6))) (q (q (w 0x25de2c280bb11f9 0x25e60fa81fb0581 0x12e24bdc5670b95 0x25ac169497d891a) (w 0x21161dc884492d7 0x47231bc6730c6d 0xa2c390497f81c6 0x18c4ab8981850e)) (q (w 0x173428d88ca80c7 0x38c13e49578b9e 0x2544168498384aa 0x158c252495185a6) (w 0x17324c3c5bd130b 0xbac40a49899196 0x83c0d6498b8fce 0xe24117420f803a))))) (q (q (q (q (w 0xc7e171831e845f 0xc6a1c4c4e50a4d 0xb8c18c431b85c6 0xf0617283c08633) (w 0xbea17fc2e105fd 0xb8417e42fb85c2 0x149e1f9883685fb 0x142a18ec2e30639)) (q (w 0x138c286450b89c6 0x143e271850e8a1b 0x171a41bc2e111a1 0x136c27a45c7818a) (w 0x13ce26d84f289eb 0x6da0dac18d0369 0xb6c18341b7831a 0xbc616c82f0860f))) (q (q (w 0x226a428c3f310a1 0x161c471489b809e 0x238e2c3898691a3 0x232247ec57d11f9) (w 0x138c45c41f983f2 0x18262bd860889c7 0x245cc42111e5 0x17d400045ff8bfe)) (q (w 0x62fd80008beb 0x272016c60f0059 0x191c0f9409d8c42 0x7ce32481f28bf7) (w 0xd12148c6650521 0x1a241a2460f8d0e 0x191e34683448c43 0xd12324c68f0689)))) (q (q (q (w 0x1aac20343458d22 0x18d63808634880f 0x272016c7010059 0x1ba430f409d8df6) (w 0x18ae360862a8c3f 0x19aa319c6730c65 0x1bcc30c46658de6 0x18e637986388c33)) (q (w 0x183a2fdc6f30bf5 0x1bd436c460f8de6 0x17d637a85f48cd7 0x19da310c6f50c41) (w 0x1b8400046738dde 0x7ce37081f28003 0x19e2323c6e10c8d 0x1adc35a46778d6e))) (q (q (w 0x17fe35b85fe8cf3 0x19a2324c6b70c91 0x19c430b46698ce2 0x19c63e9800e8c2f) (w 0x3a1a6c34d001d 0xb8400742e585ca 0x1a1e3b9800e85c3 0x3a16bc2d7001d)) (q (w 0xb9c00742e385c6 0xd261a4800e85cf 0x3a1a8c351001d 0x1f2c00746898f16) (w 0x1a3e3dd800e8d1b 0x3a348c7bf001d 0x1f5c00746ab8fb6 0x1ade3e1800e8d6b)))))) (q (q (q (q (q (w 0x3a360c7cf001d 0x1f1c00746d98e4a 0x1ba63d1800e8dc3 0xd4a007c745001d) (w 0x1c1a9400d801a 0x2e0058352800f 0x23ea1a9c8b10501 0x37417046ef8bc6)) (q (w 0xea429a46f381ce 0x81c0d8453589f2 0x704265889b03ce 0x68412c82748383) (w 0x15844b889548deb 0x134c19d46fb8ab6 0x15d43f64701875a 0x144c29b47258aee))) (q (q (w 0x163c41547458992 0x22640de82e48ee7 0x15cc2ba88148f17 0x15d42bc87ac8f47) (w 0xbbc03383cc8f77 0x37434440678b02 0x6fc25d42ef81ce 0x1b2424943cd8a26)) (q (w 0x8f416947bf8cb6 0xb423e1c2d112de 0x7c13847c792c6 0x1f3e43382570f97) (w 0x83e137820f0285 0xf3a3e9c391064d 0xf1a3ebc41f016a 0x2d43edc10b11ca)))) (q (q (q (w 0x22cc1934867883e 0x181c2a888d69137 0x22ce2d085cc8c0f 0x9ec0c981b303a9) (w 0x9ca0eac25511a6 0x7f23e7c2570f9e 0x9f2464c245047a 0x239612a88d781ea)) (q (w 0x1244479c4eb10c9 0x23ee16c82df0f92 0xb1616281f1058d 0x22ca163c4b3066d) (w 0xbc24b1c5e308b6 0x15d42488493032e 0x166c29f859c92e3 0x261e1b485c08b37))) (q (q (w 0x25a417c309105d 0x22ca4c6c07100aa 0x354084498f8bc6 0x34413c4991807e) (w 0x644249877c9327 0x176c2cd49958316 0xb7416c83c4932f 0x266e2f188649333)) (q (w 0x19424cec8e50ed9 0x267e11c84f50cd6 0x13d24d0c20506ae 0xd5c4d1c60f0dae) (w 0x75a4d2c4db040a 0x136c4d149a78082 0x17ec32749a3840a 0x81427a49a98472))))) (q (q (q (q (w 0xbc415f867a89eb 0x9ca4d5c2d90026 0x177c45a49ad84aa 0x26c628988b4935f) (w 0x22ca009c0130215 0xab44ab49b38bbe 0x1aaa4dac5e7059e 0x21524dbc0f701de)) (q (w 0xac257485591ca 0x26e62c685988057 0x26e24ddc57510aa 0x34c04e49bd8aea) (w 0xeec058812704a6 0x8e44d486510bea 0xeee2ba859884a7 0x25c24dfc90d04dd))) (q (q (w 0x1b7c18384f5064a 0x65c15f867b0cfa 0x10400949c183a6 0x42404c82be8027) (w 0x2660e981970216 0x270e15882af0ea9 0x27162c482b11359 0x8c443d89b5104d)) (q (w 0x166c2e985d7087e 0xa401549c7932e 0xae2a485988053 0x13d24e4c35505e1) (w 0x175c3fa49cb86ae 0x273e289853a939b 0x23ca4e8c48b0921 0x26ea479c2b10b12)))) (q (q (q (w 0x75a4ddc5d70ba6 0x2644d349d38092 0x269e36b86df0be2 0x4244eac0d30be9) (w 0x12540e9819713af 0x194433584f506ba 0x1aec41682050472 0x19ae361862d1322)) (q (w 0x8e408489d50ca1 0x124c0ff81d3032e 0x264435d882d0cd6 0x23ea335c6c30c5a) (w 0x23ee3ec85890562 0x26fe08580ad137d 0x12544eac19303a6 0x1b0c31684f506ba))) (q (q (w 0x124a1aec6bb105a 0x34c4d3835d13aa 0x87c10e8221029e 0x18dc322866b0436) (w 0x18b44c886bb105a 0x23cc4ca435d8d86 0x20b447d835d0f0a 0x26444eb435d8d76)) (q (w 0xb0c041814e8cd7 0x2744e48127071a 0x20a479c8570792 0x26c4e48149071a) (w 0x17d406988f30162 0x234a1c6c67502ca 0x101a479c5890562 0x193c4d4860f0252)))))))) (q (q (q (q (q (q (q (w 0x23cc41149958472 0xdc41b9802c934f 0xe3406a89a7132a 0x1894311862d0c6a) (w 0x193c33286190cd6 0x65c1aa82390ca2 0x64c0ff81d3039e 0x5944d084930922)) (q (w 0x2664c88098805b 0x53c06980d50bed 0x65c04c86230c6a 0xbc204cc6db0dbe) (w 0x42408380490162 0x264400985f101a6 0x35402085f68027 0x19040a781d701a6))) (q (q (w 0x4c31186290c6a 0x1b6c33b8099092a 0xd5c4e586d70dba 0x18d44c9814e8027) (w 0x64c0e989bf0c46 0x87411080130926 0x23ec016821b043e 0x4e0b2835d08d6)) (q (w 0x19ac10d86510471 0x7fc0e98197137e 0xdcc041402d8326 0x7bc161814f0133) (w 0x19b430d86530472 0x8e40f782c281ab 0x18642fe864f0cde 0x52c0a483730106)))) (q (q (q (w 0x10406a85f70136 0x26e4c88109020e 0x3561a183410731 0x35409580990299) (w 0xb0c02480fd0276 0x7bc101820103ae 0x1a4c31e8239036e 0x19b430d862f0ca6)) (q (w 0x26606985f70bfe 0x1040eb81b304fd 0x95404d80d10132 0xd6403640999322) (w 0xa7406a812b0276 0x185431786670d26 0x10407e80d30bee 0x75c0a7814d0092))) (q (q (w 0x7b410f821d0442 0x97c016809903e2 0x214c3e6402d9322 0xb2036c7d90faa) (w 0x18b432286370c66 0xd7423580130d9a 0x1dfa009c06d02ca 0x1e143c1802d90a6)) (q (w 0x151c2a4858d0026 0x15d41dd854b0a8a 0x2664c981088027 0xb0a04dc6c30c5a) (w 0x52414781f30cde 0x269c4c980d3829e 0x4a42fd40d58326 0x272c4d286d7080e))))) (q (q (q (q (w 0x152406a849309b6 0x23ec2cc85450a8e 0x188c316882d0c6a 0x2341c780990c4a) (w 0x5942ba809b08d6 0x4c11982350086 0x4c43d87848027 0x175c4e389bb0462)) (q (w 0x4e4cb859b0ba6 0x2361ad835f092d 0x1abc05880af0849 0x26634586470bee) (w 0xc9204dc205133d 0x1b7a06ac2f1060e 0x3f626d84f50c9a 0x26aa094c84d1045))) (q (q (w 0x118c2cd41498786 0x19f420b80d4829b 0x17dc15f868b0cf6 0x178c2f3882681ab) (w 0x7b6233859a839f 0x270c13741f18026 0x270404e80ad03e7 0xa4404782c500fa)) (q (w 0x19a430b829f00de 0x105c20c84010cca 0x268c04d86d70dbe 0x64c12f84f501fa) (w 0x20b40cb81d303fe 0x8060e7885481fb 0x1f406a81270139 0x193c0378239011e)))) (q (q (q (w 0xf0c307864b0c26 0xc92037c41f082e 0x18641788083004e 0x8e4328864f0cea) (w 0x1014093864a804f 0x2b405781f28107 0x1f44e08083013a 0x80403780d3004e)) (q (w 0x15242c680fd0922 0x16642a585450a8e 0x18d430f86830d7a 0x18a4313862b105a) (w 0x15d408486250c46 0x7fc0c984150252 0x53a013c19703a6 0x1242037c21f0442))) (q (q (w 0x1bc013835b06be 0x16642a3858d0402 0x1894311882d0c6a 0x15d413c80d10212) (w 0x11942cd402783a6 0x19d44b84027804e 0x8e412983250ca2 0x20403f83770136)) (q (w 0x1634100806f01a6 0x166c2cc84650a8e 0x18a441686350d06 0x34408486250c46) (w 0x1054094857504f2 0x144c2e7407f867e 0x65c03f80268103 0x1fd2013c1ff03a6)))))) (q (q (q (q (q (w 0x20e20b807f938a 0x20c04c841b00fd 0x41c020803f015a 0x6dc0eb40838212) (w 0x26c31c804300fa 0x13d403786d701a6 0x16342498201040a 0x190404685990a8e)) (q (w 0x188c314882d0c6a 0x105409485750c4a 0x2364e2899c80fb 0x2bc33986ad0849) (w 0x23e1e1814905e2 0x7bc161812b0295 0x19b431786530472 0x1bc20f80b10bee))) (q (q (w 0x1254366863700fe 0x23404785990a8e 0x10c056833f0686 0x20c0248041007e) (w 0x15d403e8109020e 0x9c4c984150252 0x265c00981f1029a 0xfe4268784804f)) (q (w 0xfc013884d0fb1 0x12e2009c013082a 0x9e28984c7061a 0xa62c6848b0051) (w 0xb8201fc58d12d9 0xe4c19340418046 0x1f62eb859a80df 0x2c34640138026)))) (q (q (q (w 0xe1422a8007001a 0x219427e88ef1166 0x175c40a85890562 0x204c2cd88110ba6) (w 0x4e4cb80130107 0x1fd2046c58d12bd 0xac40ea408f8b12 0x41c31487f50c82)) (q (w 0x9e4068807f015a 0x19040ec407f811e 0x9ec08481b30c52 0x26612a827901a2) (w 0x1fe009807d00fd 0xb3204dc8490fe9 0x1d5438b817f049a 0x174c2cd409d904e))) (q (q (w 0x6b410885c3015f 0x2744e288f3003e 0x2c64e181cd0086 0x20b424a85470b31) (w 0x7cc0c981db0c7e 0x2c408580ad0786 0x272069c4150aea 0x2764e180431096)) (q (w 0x76406ac1b304f5 0x18a43208255013a 0x1054009899701a6 0x7b403f841f083a) (w 0x166c2eb809a80ff 0x26c03e808e8137 0x2d44c98106811f 0x270c4d6409b8162))))) (q (q (q (q (w 0x42c04ec0ad016a 0x2741e4409b8136 0x189442b85990a92 0x254a04dc5750136) (w 0x16642c6881d0a26 0x175c04d8589104e 0x15d44cb859b0ba6 0x80203fc08f00fe)) (q (w 0x166c2cc85d70b1a 0x15d44cb807f02ca 0x3dc4ae81ca80ff 0x239413c86f70eda) (w 0x23e10084a904aa 0x219204dc409086d 0x162415d809d89fe 0x26d420484388163))) (q (q (w 0x1c5c4a8824d02fe 0x266a069c827104a 0x3f600f81ad0422 0x162415888f3138a) (w 0x73404c804301a6 0x11842cd85d30bae 0x4e03f8013132e 0x23a03fc7cf03f9)) (q (w 0x7342cd85d30bae 0x4e0098165132e 0x13ca047c00d05c5 0x20a04cc6490dba) (w 0x12ea009c9970026 0x71425d40838a26 0x91c4ab40d38a2e 0x1ada093c5e7136a)))) (q (q (q (w 0x1ff400680070016 0x4a428c85ca8253 0x266c1b489b30812 0x1624158884d0b42) (w 0x1ffc2f3807d1002 0x1742009c013132e 0xc3428984b90ac6 0xc3c07b83ec8257)) (q (w 0x1fe45d807e8293 0x23da0a5c5e712ad 0x5362f38247047e 0xfa2095c4c70255) (w 0x144c47a414f8aba 0x144c0a68197898e 0x16942df41b78bce 0x756005804083a7))) (q (q (w 0x11b20ebc3830ba1 0xabc16741d9883a 0x91c11f81fc83b7 0x139427485c883db) (w 0x7c62b3827483df 0x180a0f9c1ed059d 0x7fe2c0841d09da 0x23e184830f011d)) (q (w 0x2084006800b0d69 0x14bc35f846e8403 0x81617a833c8407 0x86e19d801b0665) (w 0xf2210ec3e5122d 0x9ca10fc46d10b2 0xe9c19a42218f96 0x172a119c05505ea))))))) (q (q (q (q (q (q (w 0x1f3c0f942358a36 0x8e620e860883e7 0x1e3a037c04500dd 0x26643de4253883a) (w 0xa460dc827a851f 0xa7620e84210e91 0xf3214fc45507d1 0x15dc42242bb8992)) (q (w 0xb162c685928587 0x164a178c5490b25 0xc9645e83078a8a 0xe41c083e70631) (w 0x10f41a58438864f 0xcfe22087588677 0x2fc1a0c04d0d11 0xd0e177811d0242))) (q (q (w 0x47409080bd0681 0x48a1a0c8af05de 0xd0c1aac059018e 0x16417743438f0e) (w 0xd5e1fc811d0246 0xce21a1c3f90685 0x249401084b70966 0x9ec08782ef0b96)) (q (w 0x7f414a829304fa 0xb4416989790412 0x17a41a085ad0f36 0xd5c1fc834304be) (w 0xa562f687c6821f 0x43e3cd810f0f3e 0xa040ac83870111 0x17434480a102ae)))) (q (q (q (w 0x24ac08e8121009a 0x24fc3c8405d81c6 0x16ca050c0eb0113 0x259c3c84157860e) (w 0x43e0c2810e8683 0x9e2108c21110c9 0xc43444343821a 0xa560c2829486af)) (q (w 0x1bfc45643598f36 0xd021adc88d0b26 0xd760c2812101d6 0x17541ae83f50681) (w 0x1e743c783590f3e 0xd76289814c8683 0x7b416882931249 0x1e6c1ae85ef030a))) (q (q (w 0x17bc0c282d306bf 0xcc18d43418682 0xdc61f583ed089a 0x9f4140825d06ad) (w 0xdce07583579256 0x1e721bbc4f90a79 0x163c169835f129e 0xd643cf857d030a)) (q (w 0xdfc0a743598bd2 0x2441d9814f86f6 0x120c1b082d306be 0x1e441fa844f090e) (w 0x61408785e906b2 0xf5a048c78f0682 0xfaa087c46d109e 0x11043c8834181d6))))) (q (q (q (q (w 0x14c44cd4359887e 0x23bc28d896f059e 0x25dc2a788b886bf 0x5ec0ba873f0eb2) (w 0xa6c2a788bc870f 0x1aec42b858512ee 0x4821c6c41d08da 0x2241b9c0eb06e6)) (q (w 0x1aec42b83870113 0xe1e20e858508da 0xf243ac80ad12fd 0xdcc3c883b90882) (w 0x25dc1db8358871f 0x5ec0ba873f0eb2 0xe3e20e8585071e 0xd64075821d07dd))) (q (q (w 0x5d43ac84410f22 0xcfc3c84359887e 0x1e341ac837300ba 0x215c35d84730726) (w 0x1e4c20e8387071e 0x1f1a02ec78f0122 0x10fc4c7433f8bc6 0x8b425b81ca86b3)) (q (w 0x178c47743878076 0xa041ccc387071f 0xee43c880eb07da 0x1aec42b88c5076e) (w 0xd640bd873f11ce 0x16142c943b38f26 0xdcc3c8858f0777 0x24402e879f0766)))) (q (q (q (w 0x60c044405d8f1e 0x1e3c2c2805d0e16 0x30c028812280bb 0x58c0b3873f0e16) (w 0x57c17780e30eb2 0x2241ab81208113 0x1bec1af435782be 0x175c2ed879f0f3a)) (q (w 0x1e6c02e83738ba6 0x176048879306ae 0xd5e075889907d9 0xb921d9c9490545) (w 0x162c0d643c3809a 0x96405385c7027e 0xbc498826f0d12 0x5ec45282af023a))) (q (q (w 0x1104087413f818a 0x1e443ac83b90b1e 0x34407580e30112 0xbc49886888113) (w 0x17409f8786821f 0x9662bb82c4827f 0xac44cd84f703e5 0x176c3cf879d0b12)) (q (w 0xf363cd85d30bae 0x1aec37c83070b61 0xf5e13c8786860f 0x1cfc20f808900ba) (w 0x1e1c3c983cd0f1e 0x176048813f00ba 0x1e3a044c5d70649 0xfdc3c8858f12c2)))))) (q (q (q (q (q (w 0x100641985b8827f 0xdca117c22f0ba1 0x178c16843738f36 0x1cfc202c2b702f6) (w 0xdcc09f44078f3e 0x4fe02e80910f26 0xe6621f839907e1 0x1aec42b82f11189)) (q (w 0x1e1c2b6839908d2 0x3ac13c828104fa 0xe441b9857707f6 0x1e4c3c6878f083e) (w 0x4fc02e84050e7e 0x3ac1eb43998122 0x163c2d987910536 0x1aec37c85930a8a))) (q (q (w 0x14434b43d78ae6 0xb34344834b0426 0x9f4122825d026a 0x8ac04381cb06a6) (w 0x5740ac8281006a 0x58c385875901c6 0x11cc21f815f02da 0x4dc21083d708d2)) (q (w 0x1e341c885290f36 0xe643cf85d9027e 0x8ba028c0910f26 0xb3413e88c90ace) (w 0xd4115812d0546 0xa043cd815d02b2 0x17441c383f0806b 0x1e4413e85670ada)))) (q (q (q (w 0x10fc01a87590882 0x1e3a01ac2810f26 0x16cc3c382610792 0x164c2a2854904f2) (w 0x11a435d88570df2 0x1e4c2ec8391006a 0x14439f817b0122 0x1e341cc879f0ae6)) (q (w 0x1e4c2ec80a1027e 0xe643cf85730122 0x1e7c048879304a6 0x91c43b40358732) (w 0x10fc220814b0eb2 0x4fc1fd40518f22 0xc9202ec09100ba 0xb4c167815f0532))) (q (q (w 0x96c3cf81ed083a 0x179c13e86fb06be 0x1e3c2bb83730f36 0xd43ce805d01d6) (w 0x246202ec0910f26 0x179c2e680510ace 0xd43ce805d087e 0x164a01ac0910f26)) (q (w 0x15cc19240518ae6 0x9542c4827280bb 0xf2c13184948143 0x4d62c08857105a) (w 0x1a2209fc5811199 0xe141c441598182 0x22cc4ae84b3045f 0x91613d838f06be))))) (q (q (q (q (w 0xf34130c2890f0d 0x93a131c0350e3e 0xb3c114820b1192 0x9ea192c79b071e) (w 0x714290837392f6 0xf3601b81ca8733 0x13b43ce85e712a9 0x884236855b060e)) (q (w 0x3bc3ac868902ca 0x98c4b3879111ae 0xabc3c782530af6 0x9e412a827b006e) (w 0xd438f82890f0e 0xa5c0a9895687af 0x91c2ad85610312 0xb3c0f9824d03da))) (q (q (w 0x11843cd82d1006a 0xc1a0a9c3d7091e 0x1e740f9c4ed0af6 0x5ac2368153082f) (w 0xd438f83d70e7e 0x105a0a9c26304a6 0xa640ab44178bce 0x1aec37c857b02a6)) (q (w 0x1cfc0b5846d082e 0x94c01a871f07ae 0xd438f826104c6 0x1a2414c822082a7) (w 0x1e442a780ef117a 0x1aec42b89390792 0x15cc0b588e7016a 0x1c7c144878704aa)))) (q (q (q (w 0x5620abc253006a 0x1cfc15789ad0442 0x9ec01b878f02ae 0x1e1c2c5827904aa) (w 0x1c7c0a987950512 0x4ca0a9c263006a 0xa5c04f813d0812 0x22cc1af832502aa)) (q (w 0x9543e389c51336 0x1624158884d04f2 0x178c2d082890f0e 0x1c7c3cd81530f3e) (w 0xdc3444153806a 0x55e13e827b013e 0x232a0acc20b059d 0xc962e785cd12b6))) (q (q (w 0x40644d8101079d 0xcdc010804104dd 0x12cc1ff84730716 0x72c1f48307021e) (w 0xe1c276825311ba 0x17443ca879f12b6 0x157c2b8858b0b12 0x98c230879b0ab6)) (q (w 0x49c3ce825504f6 0x9e40778689087e 0x23943ac816502a6 0xd438f82890f0e) (w 0x54e2b982c4821f 0xac40e2879f0f2e 0x9ec131879b11ba 0x1c7c144878704aa))))))))) (q (q (q (q (q (q (q (q (w 0x55c4d64253806a 0x1e420abc2550442 0x15c449f8037021e 0x9e413d825302ae) (w 0x98c144878704aa 0x1e42087c0350e3e 0x43c3c989411216 0x16243cf85710ab6)) (q (w 0x43c49b879284a7 0xb0c21f812684c7 0x98c3c8858f01ae 0x1cfc3ac8423016a) (w 0x17bc168818102f2 0x43c3c982530f3a 0x1c7c3c785890f3e 0x17a44a94253806a))) (q (q (w 0x158412988dd12b6 0x94e08787930f36 0x1e3c21180b51089 0x10fc227858d0f22) (w 0xe6419280d10f2e 0x43c3c985e904f2 0x15cc157873f055a 0x1c7c12a82b10f3e)) (q (w 0x43e3cd88dd006a 0x43e087825302ad 0x14f20abc2250395 0x61c3e14253875a) (w 0x1c7c0878260830f 0xae432f4035806a 0x9860648958821f 0x121a131c2eb078d)))) (q (q (q (w 0x219a1e7c3f3075a 0x15f44cc43d782d6 0x2cc0834417883a 0x2d420f83c68833) (w 0x15f42118998878f 0x109644182668837 0x10de16c82db11b1 0x1ef221cc5df0b79)) (q (w 0xc2c25c443d8aee 0x144c2e4430b8a3e 0x119e2bb859888cb 0x11442e7446f8f7a) (w 0xb5a279c519092f 0x231a27ac00d000e 0x14be2bc82df05b2 0x229a298c2b70b85))) (q (q (w 0x92c43b45f18496 0xa3e20f828e8bef 0x6140bd87c50e86 0x68413745fb8f7a) (w 0x168415a85be8bfb 0x1ef2282c5050b0e 0x1ec01245bf8796 0x50c00a811a804b)) (q (w 0x183436640158186 0xfac1c083ec80f7 0xfa401c83ea8237 0x180e4b087bc8bff) (w 0x170a304c5650bfd 0x61424144898912 0x2b42df460f8bda 0x184e2b985988b7f))))) (q (q (q (q (w 0x13d230ac24b0a79 0x13dc0e944f58016 0x13d63e884f483a7 0x13d230bc5871275) (w 0x173a30cc449089a 0x17fa30dc37d06fe 0x225c257461f877a 0x189e1ce853a8c47)) (q (w 0x16fa314c4af0f99 0x73426c45bf85ba 0x12c02b82d68c5f 0x18de18d83e88c6b) (w 0xa3e42b828f0f79 0x18e61de845507d5 0xb5c31ec25d1231 0xc3e19c830f0c83))) (q (q (w 0xc3e187804d0c81 0x1864320c3bd07d5 0x190230cc3a309ea 0xd8c31884f5087e) (w 0x1d0c3de84a1083e 0x57c05680c3003e 0x18643e28121023e 0xcf419c838b06f6)) (q (w 0x3ac16c830f00b2 0xd8e1438598861f 0x6a42c687890f42 0xb5c3e681a30aee) (w 0xc5418984a30f7a 0xfbc2af8569077e 0xc5622c80eb07d6 0x3ac18a863909e9)))) (q (q (q (w 0x1f642c3835e862b 0x174c2ed85d70faa 0x18663e8860309eb 0x13e424e856912c9) (w 0x19162d0890a8ad3 0x2592323c5d50fb2 0x191c3ea85690abe 0x15dc30c87c50b26)) (q (w 0xc5607583150f7a 0xb5c251801f023d 0x259418b855f077e 0x1f3424680eb129a) (w 0xc8a18ac3150b1a 0x60c341870f0726 0x47c05683cb0d36 0xb6416e82db0242))) (q (q (w 0x1b2191c7bd0aee 0xc8c3e2406d8bae 0xc3c3dc80eb062a 0xc563e884f4861f) (w 0x97414386350f11 0x3ac13c827d0f42 0xb5a2b4c59b09eb 0x97401884a30032)) (q (w 0x9f414085610ad6 0x1bd231ac0eb0c33 0xc3a324c58b017e 0x163c2cc430f8c6a) (w 0x19362c784668c97 0xeb419e464f8f7a 0x11044c1875c8ca3 0xf5414786a28ca7)))))) (q (q (q (q (q (w 0x162c2e386530e86 0x1f0416e82db04aa 0x20fa147c7c5061e 0x1d7406886198c32) (w 0x1874418844107b2 0xb6c46280bb0d2a 0x1f042c782d905ba 0x38c30c4653861e)) (q (w 0xc3c3e084410eba 0xb5c15b88f08c33 0xbc06e84150fb2 0x47409183c5082e) (w 0x1d0c0bd861d015a 0xa3c3d082d90ca6 0x18641ea86a310ae 0x1f043e282db0b1e))) (q (q (w 0xa3e3de82dd061e 0xc3c30cc93f0f81 0x16fe16c85be861f 0x18a230ec1bf03cd) (w 0x68c0f381b3037e 0xb6c2cc80630122 0x6143e3409185be 0x174c3e885d50fb2)) (q (w 0x92c12d89248c53 0x1f44169835d03da 0x18a43ea86538ba6 0x134090465f830a) (w 0xc3a333c0e70ccb 0xa3e21e828f0cbe 0xc3e2ed86470f89 0xc3c07585690645)))) (q (q (q (w 0x253425a88988ad3 0x1f342b487c512ca 0xc3c07589610b1a 0x1f1403185988ad3) (w 0x16344b08647862a 0x133c26087890f9a 0x1ef42bb85690faa 0xc3c4b04569851e)) (q (w 0x1f342c684cd0faa 0x15a43dc87bd0986 0x18a43e2430f851e 0x18a630185698bb6) (w 0x193a334c58f0c05 0x19a418a87c500c6 0x18a43ea84cf0f12 0xc3c3e0858f051e))) (q (q (w 0x18c2678788851f 0xc542b487c50faa 0x24418a87c4861f 0x1a9436981150b26) (w 0x3ac3e082dd07b2 0xb5c21e80d105b6 0x164a048c0e701ba 0x10f42378091061e)) (q (w 0x1f042c7828f0123 0x1f441a9430f81d6 0x11be143859c887b 0x6740d287890f42) (w 0x166c14387888c53 0x141c2c584e30f42 0x128425188d109f6 0x18d4246843d0c52))))) (q (q (q (q (w 0x16343e6853f061e 0x1f041fa87c5062a 0x1e8221ec28f0b1e 0x166c271c28704f2) (w 0xc5421e84c50f12 0x1f043e683f50f8a 0xc3c147858f0b1a 0xc3e2b487d4851f)) (q (w 0x216a21ec5790b2d 0x194c187453f8b0e 0x18a632f87c4861f 0x13dc21c4635862a) (w 0x258221cc5870b42 0xa3e14787bd0c6a 0x15d431ac5db0b25 0xa3c3e4858f0c9f))) (q (q (w 0x1b62e9806c8ca7 0x19a62ba858f0b26 0xfc06881b30501 0xb6c418889707b2) (w 0xc3a335c58f05ba 0x19ac34a85930bf6 0xc3e2c785750cd2 0x194e14787c90ca6)) (q (w 0xa02334c5790b39 0x16343e6866b837e 0x13d4191466d8b26 0x16343e6830d0f72) (w 0xc8e07585930b36 0x13d625585a11235 0x176c03687d90b1a 0x225c19185d30bae)))) (q (q (q (w 0xc8e16f82db0d2a 0xf2c05685fb0239 0xb6416e83ed0646 0x245c3de857501d6) (w 0x15d4336432381d6 0x19b423787888cdb 0xd7c3ea446f8aea 0x174c2eb85db0fb2)) (q (w 0x9e42b087a108de 0x1f0407587d104fa 0x194e14787c90ca6 0x245c4b246298c52) (w 0x1f142c787c101d6 0x1f242ba85930ca6 0x1862336c629051e 0x15d432987c507ea))) (q (q (w 0x19b4314828f0f92 0x18662f088b2851f 0x9fa314c65f0b25 0x15d42c94653837e) (w 0x19be031859a8cdb 0x19ce00d8021023d 0xd5a33ac3bf12c9 0x2192018c0310066)) (q (w 0x197c337403382b2 0x1ef42bb859c82b3 0x5643e28357862a 0x56614786f309c6) (w 0x1bcc0ac866b0f11 0xa1c1ab4159851e 0x9541fa87a10f8a 0x12ec13f83830632))))))) (q (q (q (q (q (q (w 0xbdc001848d097a 0x6c011861d0f12 0xd5e14781590ce6 0xa1c3ea85690b35) (w 0x127c45887a109f6 0x12343e8856104aa 0x6c011861d0f12 0x9f41ab828f02b2)) (q (w 0x48c42b85fa8047 0x163c1ec80910d46 0x8c06880eb0f82 0xb6c0ac801b0042) (w 0x1ef42bb828f05ba 0x9542c582748047 0x15dc32385928123 0x180a0acc58d0f7a))) (q (q (w 0xc5401187cd0b1a 0x1ef42bb8628862b 0xc543e2858d06af 0x962011c0230f9a) (w 0x13143ea87cd0ad2 0xc5601187bd099e 0x215c12a85bf04e9 0x10dc143867f0f42)) (q (w 0x15a433787c50b36 0x130c26087b90faa 0xc543c481590f9a 0xa3c01184990936) (w 0x1b2011c7bd0aee 0x9e43d0846f0ad2 0xbf433983f50f8a 0x8c3e4828f0642)))) (q (q (q (w 0x163c3e080eb0b1a 0xc8c4a687c482b3 0x5643dc83f7061a 0x16343e087cd01d6) (w 0x56601187c90b1e 0x8c3e483f70645 0xc3c2b48592862b 0x1ef42bb83150f82)) (q (w 0xc3e0ac80230f92 0x1f6412a858904e9 0xf2c05d841b0f42 0x1a8c0be88570e86) (w 0x6c01083d90246 0x37437987c10082 0xb6c06880eb01ce 0x15dc14782d905ba))) (q (q (w 0x1f141fc81590f7a 0x6143334123861e 0x48c33980bf05ae 0xa3c18787c507f2) (w 0xc560c2811c85af 0xc3c3e283f905ae 0xfe418a42d78246 0xc56091830f0f8a)) (q (w 0x33c191c25d04f9 0x184090817d0837 0x1a6c364852f0f12 0x1e8418a80ad0796) (w 0xfe4091867305ae 0xb6416e830f0f8a 0x1f243de8577051e 0x5641ab41238046))))) (q (q (q (q (w 0x1f6436884f485af 0x15a42eb813500da 0xb6c4b085990ba6 0x15dc16f82d905ba) (w 0x8c3e481590f7a 0xd6a036c2d70f8a 0x1f6420b841d0bae 0x9bc13a82990b12)) (q (w 0x1f1403687a104aa 0xbf441b802105ae 0xa3c2bb80230246 0x68404840238f7a) (w 0x48e145859a80db 0x4d6265805b03cd 0xccc10d836705fd 0x14dc11f896e82b3))) (q (q (w 0x1a42147c4f70c2e 0x1fc40058007001a 0x68412b827085af 0xb7611d886885b3) (w 0x12ac25782230369 0x88e246885c836b 0x1b6216fc575129d 0x1cd4003800b001a)) (q (w 0xa242bc859885fb 0xc3e05b87f285ff 0x80641080070401 0xa7a18ac1610831) (w 0x141c252429f877a 0x1314111433385f2 0xd5e2b386e48447 0x17a416882a30766)))) (q (q (q (w 0x9cc04f86868767 0x10660638958882f 0x95407380dd0d0e 0x11be07583ec886f) (w 0x62c0c6828b13a5 0x126e07b886e8933 0x1252255c1bd0d0d 0x12be0c8818b05d6)) (q (w 0x1e0c084815f12a1 0x190c2e985d50c56 0xa2c02484990b3a 0x9c2084c5730f02) (w 0x1e040dc81df11ba 0x167224cc25504f6 0x1dd426687830baa 0x12643b7828b0212))) (q (q (w 0x15cc2c584370e3a 0x105a084c27901a2 0xa2c2cc44178442 0x614044877a8933) (w 0x10fc0af84990e3a 0x26d42c685e712a2 0x894211877f09ae 0xabc46e873d038a)) (q (w 0x1ddc2b987810532 0x1dbc084825504f6 0x4262eb89668113 0x1de408480790ef5) (w 0x72a26bc27901d6 0x138e13d860b124e 0xa2c27185d30b39 0x105c2ad84d70e3a)))))) (q (q (q (q (q (w 0x1ddc2b9876f0112 0x9e412a827b006e 0x1dfc2e982c48113 0x7840df88dd059e) (w 0x15cc13d80890372 0x1fa044c2550f02 0x20d44ae80b10c2e 0x162412a87810bbe)) (q (w 0x39c13c407f8b42 0x88413980bf0d0e 0x1e042f182448163 0x2243c2858904aa) (w 0x2fc06386868113 0x1e144a78782848b 0x7ac2bb88f30496 0x67c00b858d0eee))) (q (q (w 0xdc0df86870efe 0x95413c809f04f6 0x29c07c40898112 0x29c2554417837a) (w 0x7f414b827904f6 0x9bc2ad819f0332 0x9543c088dd04e6 0x22612a82910112)) (q (w 0x1dec2e981850dc9 0x1de43bb810912ce 0x1e1412a827901d6 0x1dfa255c71d138a) (w 0x1df413d81c5137a 0x3dc077868712b2 0xa2c12a82790ef2 0x135e25580890ede)))) (q (q (q (w 0x1dda271c1c51229 0x14be2cc84f58aee 0x12ac044876f0516 0x24b2255c4d70b1e) (w 0x126438e44d784aa 0x9ec0e18687018e 0x135c3bf858d0aea 0x27c12a80890ede)) (q (w 0x14ba255c4ab04f2 0xa2c26b877f0b1a 0x10dc38e80890ede 0x10de13c84ab0efa) (w 0x165a255c44f0ef5 0x259c3bb44d789ea 0xa2c38e80eb0ef2 0x13d613c80890ede))) (q (q (w 0x15ba2b4c18505a1 0x163425645bf9196 0x13d627a859a8bf7 0xc04186803f0efd) (w 0x1e0446e4603831a 0x15a43bd4437886e 0x2c2314c5d30bae 0x95431487850b12)) (q (w 0x1e0a058c43709ea 0x13d404485db00fe 0x227447c827880ff 0x9cc27a85d30b42) (w 0x95421b85890442 0x42a21bc07f0ef6 0x184c3c2462b8086 0x1c74145858f086e))))) (q (q (q (q (w 0x226044876f0162 0x1dec3c1844f024d 0x1de427a85d70baa 0xc409040b18112) (w 0x61412283f50063 0x10dc4e2877b01d6 0x1de4058878500fe 0x15b413a407f8112)) (q (w 0x2c00686868113 0x2342122c0070163 0x5d41684437834a 0x184e1b382fa89eb) (w 0x1dfa11cc5d90471 0x12c628885130962 0xb662c582a105b1 0x164a0b4c1690215))) (q (q (w 0x61445146438bae 0x175c2ea877b0f06 0x146431346478ba6 0x197e0cd81ea8c4f) (w 0xb7434381fd00ae 0x97412d81bd0372 0x199e3c0827d0502 0x9ea337c5d70b2d)) (q (w 0x18a42cb467384b6 0x62c0c782650532 0x18a603f87710afe 0x1dec1d9c17b0765) (w 0x22344bb866f0e7a 0x15fc3c086290cba 0x1ddc1dc807f0ee2 0x191c2bf85928c53)))) (q (q (q (w 0x1dc431482870ede 0x108c2fc462980fe 0x62c0c7829b0176 0x17e603f87710afe) (w 0x22341e485af0b2d 0x238432a865d0ab2 0x18a438e80b70512 0x63c2bf87770772)) (q (w 0x16be03f87710322 0x1662314c5d310a5 0x1dc42c286478512 0x5ec168466f80fe) (w 0x174c3c087c68cef 0x1dec462873c8cf7 0x1dc433d818502f6 0xee42d7878500fe))) (q (q (w 0x1dc2337c66f0e3a 0xeee337807f0776 0xfea337c2b70ced 0xfee08e811900c2) (w 0x1fc3b885850b31 0x92c14c82ce8cef 0x176c05d878304d6 0x6140bd877b0e7a)) (q (w 0xa2433d876f0e3a 0x63c2e98677050e 0x1fc3b885850316 0x1d5c22088e68cef) (w 0x57c0c281750ef6 0x1c74337873d05a2 0x19ee03f87710512 0x1cf414c80bb04d5)))))))) (q (q (q (q (q (q (q (w 0x1c742f1866f0cf6 0x1aec33b85970512 0xeec34f88570c1a 0x16bc3c2818b031e) (w 0x9ae03f87710b0a 0x17021ddc889027d 0x2ec14c873d0862 0x62c0c7826904ca)) (q (w 0x16be03f87710b0a 0x185c33dc51b12dd 0x176c3c185a1051e 0xd7c3c1428f8f02) (w 0x1dda33ec7810bb6 0x181a135c58f04d6 0x540584607883a 0x1e04218817d0892))) (q (q (w 0x47200ac26b0ef2 0x9ac3bc80b181d6 0x2b405d873d02f6 0x15e40c5818f04d2) (w 0x1a0e3bb807f0ee2 0x12ba122c7810489 0x12be03f87710af2 0x9ac3bc860308dd)) (q (w 0x225c36484af0eea 0x157c34186550cb6 0x180e3bb85870efa 0x1dbc32dc0eb0ccd) (w 0x1dc43018683850e 0x180e135877900fe 0x1de2343c48d10bd 0xa1c3b7826b0cb6)))) (q (q (q (w 0x167232dc07f0ee2 0x1fc3b885790bb6 0x10b41bf82448d17 0x183c2e48487084e) (w 0x1dec2d0844f030a 0x183e13587790d16 0x5f422684890029 0x159439e83eb0862)) (q (w 0x1de43bb85af0176 0x99414c826904d6 0x1fc3b885790316 0x1a0c3074015831e) (w 0x1dc413587790f06 0x6e44b7426580fe 0x135a2d7c2cf0502 0x163401644d78cb6))) (q (q (w 0x172444b84b0805b 0x253422786550602 0x19f43bd85a1002a 0x6440c6802d09ae) (w 0x196c301826b0ef2 0x9ac3bc80eb04ca 0x1634314877e802b 0x1b34306867704cb)) (q (w 0x1e0c147877d095e 0x1ddc1fa877b0bb6 0x1de400a83f70eea 0x199c3b7428f84d6) (w 0x1fc3b8868b050e 0x1e0c135877901d6 0x541fa877b005a 0x165a00ac26b0ef2))))) (q (q (q (q (w 0x15e414780150cb6 0x10f200ac07f0ee2 0xa242cd402d8512 0x5421ec71d051f) (w 0x1dea258c07f0ee2 0x9ac3bc85db1216 0x165e2c682fe89af 0x135c3c186290efe)) (q (w 0x1c7403f87710b42 0x1dfa00ac4b1002a 0x1672258c5130bf6 0xa242bc82ff04ca) (w 0x135a132c07f0ee2 0x16762bc859d0b42 0x17ee03f87710512 0x167603f859d0ee1))) (q (q (w 0x6fc301c0eb0501 0x1c742ce82870ede 0x1de403f87710bf6 0xfdc430459d84d6) (w 0x16762ce87828c1b 0x16522fdc5fb0f05 0x1fc3b8857909ae 0x16743bf85a10b1a)) (q (w 0x15e431a44d78f06 0x1e0c03f87710b1a 0x12222cac59d0efe 0x25ac122896f085a) (w 0xfd422681850892 0x3ac3c085950ef6 0x9ac3bc85fb0e3a 0x24ac1df878a8913)))) (q (q (q (w 0x3ac1fa818507d6 0x1dea2cac26b0ef2 0x1dbc24485950c6a 0x17ec38e84d7050e) (w 0x1e0c2ce877f0b1a 0x122603f87710af2 0x15b413589190ef1 0x9ac3bc80eb07d6)) (q (w 0x223401588c489af 0x63c05d82690cba 0x1fc3b885790316 0x16344d8877e8317) (w 0x14be297818f8912 0x1df4257888904c5 0x1cf426780bb083e 0x14bc143866f0ede))) (q (q (w 0x135c1fb87770eea 0x1de403f87710ef6 0x56244801504d6 0x1dc414385950edd) (w 0x5600a852f00fe 0x1c74144818f0b31 0x1fc3b88579002a 0x63e1328488802b)) (q (w 0x2202132c2870b35 0x146c47744af856e 0x1cf40c5877689af 0x115422c8245095e) (w 0x54244826b0ef2 0x3ac2d7418b8f0a 0x62c143876f0496 0x1de403f87710f02)))))) (q (q (q (q (q (w 0x63c38e848904d6 0x1e1400a84ab0f0a 0x7b200ac26b0ef2 0x3ac169827d04b6) (w 0x62e13587790f02 0x5ec39e85f90eed 0xc6a0c5c0150316 0xa7c30f85c90a26)) (q (w 0x248c1d482450b4e 0x6141fa83cf090e 0x62c2eb877b089e 0x62e1358779002a) (w 0x6342e785110961 0x238432a88970322 0x9ac3bc844f0eee 0x1dc40c5871d0512))) (q (q (w 0x62c21e418d80fe 0x1dec2eb807f0ee2 0x24720c5c015031a 0x17e439e817b12d6) (w 0xa2438e80eb0eee 0x1de403f87710f02 0x62c3c185d504d6 0x17542cd418d802a)) (q (w 0x540c58783031f 0x15e42c94015831a 0x6362f180148317 0x174c03f86690ee1) (w 0xa8c1664191802a 0x199c14081b903c2 0x3ac143876f0f02 0x1e142fc873d02f6)))) (q (q (q (w 0x1ddc00a85d3031a 0xa2438e826b0ef2 0x5603f87710322 0x1412011c0230e45) (w 0x177c429407f8bc6 0x6462f584ae831b 0x74a087c58b021d 0x131434341d38b0e)) (q (w 0x9162f1887a83c3 0xd6a0e0c0030381 0x15cc183426b8ae6 0xbc62a182f0860f) (w 0x2542161c58f0585 0x17b40c3435b8bce 0x19e05c8066830f 0xd7a1e7c16b0fad))) (q (q (w 0x13c0e0435f8bce 0x1762eb805c8383 0x75221ec58906bd 0x16341b141d5801a) (w 0x12ae1b385c28913 0x160c134807b0929 0x12141d683fc80f7 0x218c47e43fd8906)) (q (w 0x15f42a885570b66 0x12be2d0856e8907 0x1db2258c5e30a61 0x14163db87391306) (w 0x14be02581bd03cd 0x150e31086b1088d 0x4722cac3bd07e1 0x209a06fc0df017e))))) (q (q (q (q (w 0x17208ec5d70bb6 0x16763a588010842 0x5b6384816d0e75 0x5b40b181670e0d) (w 0x12fc27288fe82db 0x16ce22783f08b5f 0x17e61d4842f0909 0x24122fdc1bf04f5)) (q (w 0x54000460f861a 0x17d600a85f48003 0x117a00ac015057d 0x6543c842bf8812) (w 0xe4c38b46218ff2 0xe4429643938fce 0x1c00586e08c53 0xb5232ac809001a))) (q (q (w 0xe1417e42d58546 0x178c1c788b30812 0x16244cd884d06d2 0xd94255465b8562) (w 0x9a60ca826886cb 0x227a255c67b071d 0x260401a46678ace 0x2dc05987488cd3)) (q (w 0x19de2b689188cdf 0x230a33dc1a70941 0x19f6140827d0372 0x12ea341c2650f35) (w 0x113c0f746878982 0x15bc052867083df 0x139c274822104e6 0x19c62ed896689cf)))) (q (q (q (w 0x20921b1c57906c5 0x13a42e5468b80a2 0x1a5e2f3869389ca 0x9f2352c0eb04f1) (w 0x9ea356c27b079a 0xf3612a8279079a 0x253a357c4e5071d 0x174c2e546b18ae6)) (q (w 0x46235ec4e509d2 0x18c01a46c38186 0x1b4e32687f08d9b 0x1ff236bc56104f5) (w 0xfba0f7c1ef0da6 0x218c09f40e581ca 0x1a5c41046d38b62 0xa41e981b48d2f))) (q (q (w 0x7ba014c48b0b1a 0x1cd43cd828b0bc2 0x6d40c78824836b 0x1e6c14586971012) (w 0x1e6c14589970e6a 0x19320dac6970e6a 0x17a434941ef8512 0x265c34b43d39012)) (q (w 0x1abc41245e187a6 0x1b762b9893e8db7 0xa64408858b09cd 0x10740ec805d03e6) (w 0x126c3b487f102ca 0x95436e87fd11ca 0x1b6c2f082890f66 0x1a5c39a83d30bb6))))))) (q (q (q (q (q (w 0x13a42e841b5836a 0x6d60da843f09ca 0x7662f684310a61 0xcae197832b0941) (w 0x164a197c5730c95 0x1abc34543d38e4a 0x10c62c786930ba6 0x12fa24dc5730c85)) (q (w 0x1a943fe43e787ce 0x1eca272c1b50862 0x139e35e84e50d06 0x164c2c6866b1031) (w 0x139c27287b30af2 0x10c43fe81b501d6 0x114c30c41b58d7a 0xff62f283fc8863))) (q (q (w 0x2714479801f0195 0xde01b827a8197 0x1932272c28b0c99 0x139627284e7806a) (w 0x13a60b881810ec9 0x1d6c3db84310f55 0x210a2f0c0d70a63 0x1d92341c587056e)) (q (w 0xae4107468b9306 0x1c8432d87388573 0x1a4e426880c8cb7 0x5ec06282af041d) (w 0x83c4268754841f 0x1eb434187408d2f 0x108c34946838f6e 0x1054107874d0d27)))) (q (q (q (w 0xb0a107c4e50e5a 0x123c10786af9326 0x1d3420a86928d7b 0x1abc12a858b0b8e) (w 0x1eac39686bd1006 0x1a5c32d469389ca 0x1edc20287408d2f 0x1af620f86970cd2)) (q (w 0x1a4c2728415083a 0x1b6e247864d00c6 0x1ed413e856106bd 0x34413c86dd8f6e) (w 0x259c16185d70bb6 0x193403186930db6 0x72425e46db836a 0x2fc073800e8dbf))) (q (q (w 0x26b413c85c70442 0x1a5c32d858b04aa 0x107420a84e51386 0x19340318693083e) (w 0x105420e841f0d06 0x1b6c32680630d26 0x1ed42c3835e8b8f 0x9e43db86838f5a)) (q (w 0xb0c2eb85db01a2 0x1a4c36d85c712ce 0x171e0da864d00c6 0x1a4e260851312f9) (w 0x171c34bc2870c99 0x201c1d987508db7 0xcd2379c1b50e66 0xba43f083810c36))))) (q (q (q (q (w 0x10441e2813f08be 0x200c10781110226 0x2544093895510ae 0x1b8440586a312b2) (w 0x39c06e85d51056 0x9e412a880d01a2 0x1cb43d58983138a 0x174c34b864d00c6)) (q (w 0xee42c783d10aee 0x6d436d80ad09ca 0x9e43a0420f92ce 0x1a0e0da86828c37) (w 0x6a435546db938a 0x9e404880e701ba 0x196c36d87b7102a 0x259c2eb85db0123))) (q (q (w 0x139434b85c7015a 0x105435e46db841e 0x9e40da86dc8d7b 0xd7c2b089548dbb) (w 0x1edc3da80e70b42 0xe0419a46f5836a 0x1044235845f0716 0x49c4aa815f0226)) (q (w 0x374355805912a2 0x1f9c0a2825501ce 0x1bd44e288270a0a 0x4fc1e282e90cb6) (w 0x1a8c41888570d72 0x73c36e80d11056 0x1af423083b907a2 0x15dc33881b5091e)))) (q (q (q (w 0x1b6c10784e50b1e 0x193434b85c7015a 0x1d4a09fc20f0212 0x6d439b880b0766) (w 0x201c14a8822841f 0x1d5214ac1b50e66 0x6d439c880d0766 0x123428986868823)) (q (w 0x1a1e2f385cc8b8f 0x1af640688f30f55 0x1b82231c4630b25 0x69419246db81ce) (w 0x174c40187ab0d7a 0x203442687aa8dbb 0x10fc36e89668deb 0x1b760318697027e))) (q (q (w 0x18c36e82550f55 0xb4236ec6970c9a 0x196c34182b10686 0x259c2e985db0122) (w 0x139436e84410a0a 0x1cb2048c697027e 0x6d40fe43438d16 0xd4e0da835283fb)) (w 0xaaa32cc1b50cb1 0x6d415342ab836a 0x1a0e0da88b6854f 0x345c1b511b9))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(2,963857191877664901),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(9,68915449876284992429301785),(10,1842008532686258180),(17,548888),(18,4138096883630202113681146359382149),(19,1085494518957662409),(20,886453927976558147051287019543),(21,7785308216),(22,70376663457817),(24,7969961801733610061959),(25,1153060609203863725),(26,11274756136),(27,11946614919),(31,1612345298226036774),(32,108312969494662),(40,8590958710),(41,8560081976655388745861),(46,4612122919274463854624),(49,15099961385),(51,2048751176628746425861783922286597),(54,125906229469332),(55,12101501001654058819601),(60,15101034649),(61,250093509127236798688449036308),(62,8389402680),(63,16980418733),(64,140753663484126),(65,1085495069049110694),(68,1098994319703179412),(70,1612349146651205670),(71,70730204196258027646017668),(72,6198664510101623840809),(76,2271899778577775274351287710793772),(77,1008928926910218396),(78,9445872510601608528045),(80,139100838862996),(87,2105400),(88,972895727750684820),(101,1139510221997277330),(105,1085495069049110703),(106,1458215),(111,7969961813278951940243),(114,8191327264457341788313),(126,76473561128657345970479253),(128,174243847637080912787470919963727712485401),(132,68725987008597),(135,125906229502109),(141,972895731106570390),(142,138554572284001),(145,8590270489),(147,16175055029),(148,981902380337037398),(149,1085494518689226953),(154,8523301078498788278405),(159,756656420283916329),(164,972895731106521223),(165,16175055020),(166,16175186097),(167,9445732883618252595407),(169,8590958695),(171,1035925232349929606),(172,71637415128356456089854150),(180,84626873538978432130621448),(182,711654512695975969),(195,139103926231185),(197,8590901301),(198,16980517095),(199,8389533752),(200,139104395829405),(203,9445818460256838688944),(218,235),(219,132506654974153),(221,8634116660276118233255),(224,8523422693281852891271),(231,17247993968),(233,9445872508951535780027),(234,8634058124478226407589),(235,137453853335751),(236,139104060448925),(237,140749636501661),(240,1040457422434017449),(246,132506856145073),(247,47834460495897),(248,1130537659036631188),(249,13023977845518307729500),(252,633898146676441616215547707565),(254,12483674284),(255,126035128889805808591347780),(256,1080983771162443888),(257,2596428236360868531541610613571616),(258,70125667467949770584162437),(263,1080925489662754840),(264,9445872510598051635365),(269,8560262142083443769477),(270,14430134471),(271,2596435660676447550407540109213716),(272,1098981675319574661),(273,127008962560169),(279,1080995317645303982),(281,7969916788280344584325),(282,140754267545775),(284,37783101282034714451451940),(290,16980025520),(297,77380144848956865694474416),(300,8590778453),(304,1031423832416821381),(305,12544240884268099248148),(306,8590368809),(308,762606126775057607192803090452),(309,1535797850066878524),(311,103366241058964),(316,1482902),(327,8590368793),(328,11946811561),(330,68176902357016),(334,85770296369245),(335,120411020517574),(337,128655545450653),(339,103915996954781),(341,139100905914525),(348,564567155512712779746717704340),(349,132506655146153),(350,139100368904340),(351,8265145769249180598430),(353,3468402264857574031380),(354,8590884967),(355,591805161919245383289701458056),(362,9445786931758965833885),(363,119860593524820),(364,125906632220841),(366,128655344148649),(367,68727396507749),(368,108311694327940),(369,109411205955716),(370,116008275722372),(371,124804368744580),(375,756688860172288040),(376,1048659),(381,112163609419908),(382,981897982155882520),(383,7919280153),(387,1589841045595455580),(389,1044962122311262409),(391,1080925486777049109),(394,84626873647068122326442006),(396,963883583378350214),(397,1035941177416278150),(398,1035945575462789254),(399,1035945575865442438),(401,1228947),(402,140752387981484),(403,122608969900183),(405,8707894637619850805385),(407,8389320760),(409,73752924623204365970473093),(413,138553499295900),(415,16980459680),(416,999917878962176153),(417,1008905828776001560),(418,15053020595190753755202),(420,112709740839044),(422,113809252466820),(424,120406322233476),(425,15503556758),(426,7969898762884168753285),(427,140754334113952),(428,2072671),(429,132506856104096),(430,16175128753),(431,139104597450986),(433,7919280169),(434,1153060606586691772),(440,569520428118590078569229238409),(441,17181819046),(443,77380144830940816776732848),(451,131404995559591),(452,1080995317645164718),(454,316950432568012042933312421917),(455,2072814),(457,9298059812248247607377),(458,12101573059248096681992),(460,17181761711),(473,128657961230489),(477,13171430182774224076873),(480,119861130453138),(481,7785431306752970793092),(483,12544222866020157857817),(486,126455985324200),(487,316947712484877374873250537497),(489,15301869686),(491,29319587378422851043532808),(499,71939609680768615469858967),(509,67707741866079089696358548),(510,72846082666534654992187544),(512,2596457949340068861777887034310688),(514,16979828889),(515,756688858359595036),(520,1134975282260967448),(523,64683767101067584267813015),(524,1031423832416788613),(525,810733704901206148),(530,103065206037019005284663316),(536,16980385951),(539,9335097462319832539309),(540,139104396026076),(542,139104396066997),(561,531488534214467677),(562,1153058959735447774),(563,7919542328),(567,972895731106496665),(577,316950432383504056055540981780),(580,63778587058217),(587,140753462108367),(588,64878971002905),(589,8389574753),(592,1062977070777794724),(595,1071984270166614182),(597,139104396067005),(599,1139544861311647922),(600,139104060407965),(619,140754468872367),(625,1071984270167023791),(626,92364815900697),(627,92364815900712),(628,88521222914078),(633,140753663434959),(634,140750106124441),(642,1134975279308193816),(645,1080994217999302828),(646,1135039063399170220),(647,1135037413527748780),(659,1013428127551529110),(663,1044928033289609351),(664,810716109090488350),(666,77380144857964065217847501),(671,9335137996365948010692),(673,262472306053458110236139733022),(684,124826092412252981700476978),(686,140753462083795),(692,140752589389977),(714,999919528229519510),(715,6912647193),(717,1048632),(718,623986463087002093054058790944),(727,8523413684433733386406),(729,1013428127752831126),(735,9003029036946714640556),(737,1153060608667254972),(739,132506655170726),(752,54406237107581989303820311),(760,9445872508947508994201),(761,102762974748764479068282900),(762,1769950938648330244),(763,1153054007100694681),(764,77380144799411770892746909),(765,15503605929),(766,1031427680908943508),(767,999917878962176135),(768,13134604257418382303300),(769,14429765785),(770,1878051627853185044),(771,316950432567971496792972238868),(772,1130525566757953671),(773,140750106255527),(774,8523364151435908554902),(775,8523409192380991725769),(776,1013431976714764448),(777,130305551278212),(778,9445818463007429755049),(779,9445872513900143747260),(780,16980386014),(781,85771973722140),(782,1044962118485704840),(783,999919528296767623),(784,8412679160296561352741),(785,15237542086271545425958),(787,9445818460806728720560),(788,111225898279995991260733488),(789,84626873593025476285333521),(790,3547417),(791,1049465172316979241),(792,240188780772708476631948460052),(793,3547421),(794,64878971592801),(795,569519521424225367597751271558),(796,120411020517526),(797,3285287),(798,14429659283),(800,999919528296767638),(801,68727396532321),(802,16980386007),(803,64878971101209),(804,1031423831812808851),(805,7785340984),(806,5839167544),(807,64878770167905),(808,72846340934460285912645768),(809,127005539770518),(810,1008926177124515936),(811,2531609),(812,633901471333153050184327233708),(813,83571205636120),(815,8560081978854747472005),(818,7969898751338826875015),(819,1153060608667254963),(820,98967322034233),(821,15503532182),(822,8590901349),(823,85765463941141),(824,62128917241941),(825,1532070),(826,1013428677843796115),(827,14430134425),(828,3318111),(829,8707908163811694452869),(830,128654404558998),(832,12147925139),(833,623995533130310267332200071364),(834,3514697),(835,16779190494),(836,756685010740740136),(837,12685058222),(838,1026900988382969956),(839,900800198816596040),(840,80273342496852),(841,132506655170758),(843,47834460495913),(844,9003029041897000100018),(846,8412616116498780954676),(848,2064501),(850,14429888665),(851,3514711),(853,1134987379439861884),(854,126455783997608),(855,6678144743631204556820),(856,8389574769),(858,1080944183911415920),(859,963850593599782998),(862,1008896484806754356),(863,3023201),(864,1035908187637710950),(865,5903665252851260653701),(866,1126034062429536443),(867,3449189),(868,3481957),(870,15100870713),(871,3121511),(873,21270183535851542844617151759216427081),(875,2007206),(876,684627416702812184),(877,8264830478787793682528),(879,1044962122311188615),(880,1008886589873487968),(881,2596457951153752811171401085616176),(882,140749435166880),(883,12101519022650443767878),(884,810728206269186100),(886,3121461),(887,16980025504),(888,12581201935207095877700),(889,58830314766360),(890,1008927271132332084),(891,1482918),(896,72846082639502610793832584),(914,1867893),(930,9445818463007362384041),(943,711649014467035166),(953,1540282755446382614),(977,16913301621),(989,15302295669),(991,11400610314489684574244),(1001,12101573072442572177416),(1005,227806659411186194648897060872),(1044,846776247090651269),(1045,12618104422856248696854),(1046,3416421),(1047,972895731106570441),(1048,3383639),(1052,762606125262424593148619759641),(1053,1067421288924741716),(1054,1134995625105686558),(1056,13208400242012121243718),(1057,139104597278908),(1059,88520954478622),(1062,16980345013),(1064,1013428127148458119),(1067,3416405),(1070,1044962122311188649),(1074,1153060609204256956),(1077,1153054008375845024),(1078,1153060608666992819),(1080,140753663131817),(1081,70376663851064),(1082,77379369747892360352006172),(1083,140749300818073),(1084,11342626951),(1086,9445872513898734067869),(1087,3416373),(1090,103065206019002957306298388),(1091,210474592166826171374978236436),(1093,287232618107098182663197196308),(1094,3514709),(1095,11745435798),(1096,810736453881167924),(1097,88520954478676),(1098,963858841211764822),(1099,3383655),(1104,1044934630963486856),(1105,140753662976160),(1108,2596457951153051578161181973782553),(1109,7969898751338826875025),(1113,17181941982),(1114,140754468847838),(1117,1139539361270243502),(1118,2596457951153752739106110466129952),(1119,76473561146694288360972484),(1120,89464237146016167670128678),(1122,12544222866021097578525),(1124,128655344148625),(1125,16845750444),(1127,810733700538114069),(1129,134153036538020),(1130,38690238296523319187750941),(1131,14429864095),(1133,38690238449674296438202388),(1135,1098977826827509908),(1137,77380587570812985120686244),(1138,14429888671),(1139,106390194929471083625316381),(1140,130869356172006858332340249),(1141,2352987320683521464206593913700372),(1142,137451571470490),(1143,17181941998),(1145,16980025508),(1146,9445818464106941358256),(1152,9445813961052774465680),(1153,8302007728900404797638),(1155,118761685827731),(1156,77380144848956314797605031),(1157,16779059415),(1158,103915996954748),(1159,140754267414687),(1160,12544240880419607183380),(1161,13356122247),(1163,1728662),(1164,14429864089),(1165,17181917295),(1167,1153054011462779037),(1168,103065538357668497993728060),(1169,77380144799408473029337248),(1170,1035925782709731481),(1171,1153058959198576818),(1172,11946737687),(1173,972865490711134341),(1174,15503605935),(1175,16912482422),(1176,103366240837765),(1177,1013428677844287686),(1178,1126026915335430311),(1180,12544348967910376710164),(1182,17247944820),(1183,8590884951),(1185,2596457951153752788644606385995844),(1186,1153052361994322086),(1187,140754267021487),(1189,77380144857962415681773744),(1191,68727396532337),(1192,1153054011462951072),(1193,17181876462),(1194,9445858998149230952582),(1195,140753663410348),(1196,1031423832416747653),(1197,16040476847),(1198,140754468356271),(1199,13208400242012121243686),(1200,8590901333),(1201,16980304031),(1203,8590647381),(1204,9003029036947452944562),(1207,139103925936302),(1209,68727060750421),(1210,8855247872038827368500),(1211,12544348966810663952413),(1212,1135011022027219100),(1213,17181819059),(1217,12148007065),(1218,9261364533069014925476),(1219,77380587633871627382005948),(1220,140752387948716),(1221,9298185943824139460677),(1222,62871559003799854209179781),(1223,2072798),(1225,1482775),(1227,7584096312),(1228,1531287651155091523),(1229,139104597409980),(1238,134153036538004),(1239,139104396099806),(1241,16980517086),(1243,1135025313731870844),(1244,7785472056),(1246,6913040440),(1249,103915996545052),(1250,16980025492),(1254,138547122937940),(1255,9445818460808339390640),(1256,13134604257418516668484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080349,get4 s2080349 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080349 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2542151c1b50545 0x6d44b746dd836a 0x1bee0da88ba8df3 0x2322003c1b5000d) (w 0x6d40054707836a 0x360da800c8017 0xd7a21ec1b50879 0x6d40f6435f836a)) (q (w 0xd6e0da835a83db 0x247a19fc1b5067d 0x6d40474709836a 0x61e0da8186811f) (w 0xb721d9c1b50765 0x6d40ea42dd836a 0xb560da82d483ab 0x12aa0ddc1b50375))) (q (q (w 0x6d433e44ab836a 0x15dc3218090836b 0x190a048c1cd0b1e 0x37436d467d8aee) (w 0x1c2e345826e8db7 0x173c16885211219 0x8a4345470f8bd2 0x17a40c2856905a6)) (q (w 0x1b6e36d82788ad3 0x200c3d582550832 0x1a5c27280630e5a 0x1c6a048c091039a) (w 0x1066423872d02f2 0x1ab238ec1271015 0x1d32391c2550dca 0x173a399c17b030a)))) (q (q (q (w 0x17bc36e45698ad2 0x246048864c8e6b 0x1eaa39ec6cd0c99 0x25cc38e43438686) (w 0x10fc34b87438f56 0x1cf408481cd027e 0x1c374473d839a 0x1d6638e87aa8eaf)) (q (w 0x1eaa3aec2af05a1 0x14123b4c80d138a 0x139421f8441131e 0x1cf40e6813f0d2e) (w 0xac413680fc827f 0x203435e87ab0ed2 0x73434b8063027e 0x193439e8091091e))) (q (q (w 0x2034387881c8123 0x4fe4c787b681fb 0x1b02136c00d0d55 0x1a5e003800d0016) (w 0x139604884e50e3d 0x47235ec1090e71 0x163c2bb8593024e 0x1c7e093881a8e1f)) (q (w 0x17ea39ec1710ea5 0x10fc387476984aa 0x19f633e876c8e1f 0xb423b7c51b0d15) (w 0x95437287718d16 0x97c1a184190bd2 0xf6407f864c8687 0xde442086d50d4e))))) (q (q (q (q (w 0x2664176854306ea 0x15dc1dc83c9078a 0x13c42ee40ff8b1e 0x150c176849109de) (w 0x1c0c01483d905b6 0x111c35986790c76 0x2442c785770772 0xde442040298916)) (q (w 0x1b242c9802906ea 0x1a5434d8831112e 0xa62c7857701fe 0x3fe0b985e90eb9) (w 0x3f20b9c7690e3d 0x164c0b985d5107a 0xa407ec58f0aee 0x228c3a94029887e))) (q (q (w 0x21aa07fc0ff02f2 0x1cec3b584e9055e 0x12b207fc0b501fe 0x9442e7851101aa) (w 0xf2434a88970ab2 0xee42c985d301fe 0x1d64245858f0aee 0x8ec48640d584be)) (q (w 0x175441e82d305a2 0x15dc06a85930ba6 0xa420180fd0b1e 0x1c3c2728343087e) (w 0x35615082dc8053 0x3f62f485e71015 0x664156855b11a5 0x3fe12a83250b9a)))) (q (q (q (w 0x3f407f41738bd2 0xbb64a7880c85b7 0xb6c0b9858f0aee 0xa4220843f09ca) (w 0x4240f787b68053 0xb7216dc0290d7a 0x173416983438b52 0x10641bcc5e906eb)) (q (w 0x228c3da44038e5a 0x1d6c3d585d502f2 0x259c2e982ff0f6e 0x10fc272858f0806) (w 0x25da16dc2db0052 0x257c38c86d110ae 0xb7439881b305aa 0x14442fd827b12b6))) (q (q (w 0x17342e785670b52 0x1ce439687210bd2 0x100e1dc858f09ca 0xb4c168823b0545) (w 0x604274c5e9088f 0x233c278c7ab09df 0x6cc4af4543816e 0x144c288827b0f5e)) (q (w 0x17343da85cf0ace 0x225c17f87b70baa 0xf244b386950ba6 0xb6c22084030a86) (w 0x15dc1dc84e50052 0x139a014c43f0b1e 0x35427a42db8122 0x24f206ac76b10ee)))))) (q (q (q (q (q (w 0x472201c58f0aee 0x1e7c3b685d30bee 0xa4048810912ce 0x13d6120898889cf) (w 0x24432683750069 0x139c20c89670ba6 0x106601480fb087e 0x228432c876f059d)) (q (w 0x139e125806109a6 0x1dc22a1c5e90ad1 0x6142acc2d30476 0x20322eec71d0ad3) (w 0x17742b4c5d50ad2 0x177616d89670ba6 0x5415d83051009 0x1a1c1ec83450ac6))) (q (q (w 0x4ec0a3812500d6 0x202c31988310272 0x1c4c34f869500ce 0x2ec4bb829b12e6) (w 0x22440c287330306 0x10fc2c783b902be 0x111422080fb0046 0x228c40540158886)) (q (w 0x253c092c0fd00cf 0x174c2ea80668273 0x10fc00a837912ce 0x90416040158882) (w 0xb4c16880678b52 0x61420885cd026e 0x3ec00a880d0bd2 0x110421f85dd05b6)))) (q (q (q (w 0x52a00ac0290832 0x3fa014c5fd055a 0x6e434540ff8ba6 0x10fc07f8966828f) (w 0x1d5a15dc4e501ff 0x127a182c00d0016 0x158c106834589f6 0x1734167814b0ab6)) (q (w 0x175439b824b099e 0x174c27287390e5e 0x133c0ce834486f3 0x52c2ad8563068b) (w 0x1eb42ea85cd0f6a 0x174c1bc82ff0f6e 0x163c27282bb12ce 0x1ad215dc015087e))) (q (q (w 0x78c3b580e100ae 0xb2c116844107f6 0x17342e885e901fa 0xb7413a868b0ace) (w 0xb640d0858b0bfa 0x10fc1e888130c92 0x163c220867c81c3 0x614014880284eb)) (q (w 0x19c4176402986b6 0x10fc2a1858f0aee 0x9d643b827485db 0x3842f3824b0052) (w 0x386056843f05da 0xdd2176c109104d 0x1d4c0bd82ed01fa 0xbb621f87b50176))))) (q (q (q (q (w 0x22441bcc0bb0e65 0x92c13a82d307b3 0xb6c07082ed0bce 0x19c413ac0150576) (w 0x15dc4a787b685db 0x25cc20844198b1e 0xbb420c80bb01f6 0xb6c00a80e104ea)) (q (w 0x17dc3b640e18576 0x174c2208109023a 0x68408b81ea84eb 0x200c12584cf0052) (w 0x15a42ac81851016 0x22441ba40298ba6 0x16da014c0290ba6 0x167c03580690132))) (q (q (w 0x4ec22284430e26 0x60c40586870536 0x57c0c28733108e 0x203407d8023087e) (w 0x18cc2e98375030a 0xa444686ff0d3e 0xf2421f896704ea 0xdd2014c5770772)) (q (w 0xa42ea880d030a 0x259c2e9843f04ea 0x5415d82db01c2 0x95c16e401586b2) (w 0x16241588273048a 0xb4415282dc8053 0x178c3ad817510ee 0xac443880d480d3)))) (q (q (q (w 0xb74169406b8bc6 0x178c04cc2d1054a 0x105a070c89101ab 0x96c14b827b02a2) (w 0x9b209dc1b503fa 0x1eaa0a8c0070016 0x20a2122c72d016e 0x3b40dc86ab054e)) (q (w 0x95413e827b01e2 0x3c6245849481db 0x95e39b80b70f69 0x233c38c80bb0e41) (w 0x1cc03a850a84db 0x94a039c1430b8a 0x118c00a427589a6 0x1d52152c58f0aee))) (q (q (w 0x1562076c76d01da 0x17a42ac42a78302 0xa9421f87428577 0xa9400a84150dea) (w 0xdd60cf86da85db 0x1e52087c10f0571 0x1794130879d05be 0x43c13c832505de)) (q (w 0x139439f80c502fa 0x5cc12a80910b1e 0x5420a82ed0846 0x18643cf40c5887e) (w 0xbb406281730122 0x253c3da40c5887e 0x15dc1e8818107fa 0x1eac20a843f0b1e))))))) (q (q (q (q (q (q (w 0x542118741054a 0x108c3a083b3018a 0x31415287ab002a 0x31621f80c5027e) (w 0x163c087c2ff0e59 0x5420e80c502e7 0x986073887882fb 0x2f605e80c30dc1)) (q (w 0x2443c9858f0271 0x108c3a6817d02f6 0x30e2bb8015083a 0x30c15283591019) (w 0x4e627787188187 0x30c09c81ef0189 0x263c39c417d89ca 0xa962c7864683df))) (q (q (w 0x15dc0be842303de 0x5f60628015087e 0x13a415cc3b30e7d 0x232a176c1850122) (w 0x19c16942ef8482 0x19e2f482d10b9a 0x31412f85ad05da 0x61404882b9087e)) (q (w 0x1042176c0c302fa 0x118421f82ed131e 0xbb60be80fb0186 0x5f60be81850185) (w 0x19a192c98f0f3d 0x10fc0488325131e 0x31409b80c304be 0x5f400a82ed0846)))) (q (q (q (w 0x162c0d088d2802b 0x170409e861a8187 0x259c16185d301a2 0x162415880a1015a) (w 0xb0a050c0ed0b42 0x2d435740c581a2 0x42432d84e50142 0x6fc1af83888143)) (q (w 0xa042b081f501db 0x5541c7827d036a 0x4fc3ad87b708ba 0x28608484e50142) (w 0x174c08e89c310e1 0xadc438413d938a 0x4f43db88cf0f6a 0x174c2ed80ad016a))) (q (q (w 0x28406b89670586 0x28608484e50cb6 0x5f61ad811d12cd 0x3543db42ed81aa) (w 0x28427282ed064b 0x27c09e40a18212 0x9ec0de896701f2 0x1d5412a827902e2)) (q (w 0x105427283d1109a 0xe220b8c41f083a 0x8ec12582ed8bf6 0x210c16783850ac2) (w 0x1d042f182b7071e 0x13940b8813f0f6e 0x28420e841f082a 0x1054426817c82e3))))) (q (q (q (q (w 0x10742728171064a 0x4ea050c0150142 0x4ee167823b0482 0xad413680c50369) (w 0x16842f1813b056e 0x1ce406a83d10e72 0x13942c7810905fe 0xadc09d40c584be)) (q (w 0x1c642d0833f0bc6 0x163c1e882ff0e72 0x31420f841d09ca 0x1d02050c0150142) (w 0x4f43db87b50be2 0x1a2062c5db0ba6 0x1a607d850500d6 0x4741c9806d09cd))) (q (q (w 0xb3a035c5d30f6e 0x1ed4036c24b0956 0x174c0c1806b0052 0x1564192406b8bb6) (w 0x58c235806b027b 0x2b435c80c500d2 0xb0c2e985db1062 0xb6c2c789671056)) (q (w 0xa3432641718212 0x31405c80010cc6 0xb6c0488023015a 0x607d89670212) (w 0x106a05cc2790f6d 0x5ec235806b04f2 0x4405c80d502be 0x193414686610bea)))) (q (q (q (w 0x41e488570d76 0x176c03480db01b2 0x4240b880d112ce 0x24401185770772) (w 0x4f2000c2db01f6 0x107c4b385d310ea 0xb6c0008415083a 0x1d5403687528003)) (q (w 0x354384811c8023 0x175c2e9801102f6 0xe0c2e440118bb6 0x1a618f83810047) (w 0xb0c01a80bb0021 0x1ae048864d12ce 0xb3c0f5820d0369 0xe4c12584d300c2))) (q (q (w 0x2e62eb85d3023a 0x15841c2822d01d9 0x263c13e838f0502 0x57c0c1846b0172) (w 0x354451811c8173 0x231442b86bb0172 0x2e62e983b90022 0x22cc477838508bd)) (q (w 0xb6c05c8966818b 0x164a035c06b01a2 0x101c2c785770022 0x1ac20e841f0122) (w 0x28400a80018002 0x34005800e8023 0xa9c12b400f800e 0x51c13d406b9016)))))) (q (q (q (q (q (w 0x2e612582cf0143 0x76a06cc2550ea6 0x1ac27787ab0496 0x2d405c873680d7) (w 0x1ac136825501b2 0x174c16184e50022 0x2032035c01512ce 0x2e627787ab057a)) (q (w 0x2e413680290ea9 0x1ac2ea865b016a 0x544b382c3015a 0x13c2014c4e50022) (w 0x159c487406b9326 0x1eac06b827d0eb6 0x259c2e989930e42 0xa6008802901a2))) (q (q (w 0xb4409d8343059d 0x13942e983d1055e 0xb3a05cc4e509e2 0x1564345813b05de) (w 0x35e12a827b0372 0x6d419a803900d1 0x1be415a87a50732 0x11e423b803d008a)) (q (w 0x354082813b0e1a 0xba40b085a1030e 0xf2c298813f0f6e 0x9b43a087ab1272) (w 0x215c05c80d70e42 0x174c35486a30c5a 0xee41e889671056 0xf6272858f0aee)))) (q (q (q (w 0x264c21185e10e41 0xf4068806b0c36 0x139400880150052 0xf60c984928053) (w 0x6e40c283750e15 0x1a612a827b0ab2 0x1edc169824b12e9 0x22443d580e10bd2)) (q (w 0x4342ac406b85b6 0x1ac201827900d2 0xa6008802905b6 0x492034c01102e6) (w 0x1ae4bb85d50e66 0xce419a84d30769 0x6341da833c8173 0x2e605c831f0996))) (q (q (w 0x200c03f81a30049 0xba405c87e105d6 0x4341a7834b0796 0x3141ec81830226) (w 0x1ac406833f080a 0x98406e86e100ae 0x174c351885701c6 0xf4406889671056)) (q (w 0x97c2c785770772 0xfea012c0910f26 0x1ae399874d017a 0x134c1ea83030fc1) (w 0x25cc34a880b1062 0x1e4c2c783b912ee 0xad4167407f8122 0x1fc40685e30173))))) (q (q (q (q (w 0x15c0cd81eb00d6 0x9740df86e1100a 0x98413e82810482 0x2443c983d1036a) (w 0x4400a8069004a 0xbc0f140258052 0x1407c85030362 0x25740da825d0cce)) (q (w 0x1be415a82c90372 0x168406a82fd0276 0x105422984510896 0x25dc16181ef0e72) (w 0x1a8c09c88570176 0x259c41582890ba6 0x163c1dc83d10c9a 0xdba034c4e504be))) (q (q (w 0xc0c17e872705ea 0x11e4228844b08ea 0x1b6439882150426 0x6fc16782d30b9a) (w 0x9042b3825d037a 0x17a40da827d0502 0x1a4068864d0512 0xa401284e5002a)) (q (w 0x1ce412080b880d7 0x174c09c8977036a 0x1a8c42b859305fe 0x1a4068806b07aa) (w 0x542c785770772 0x1a627280250052 0x174c035c8a3041d 0x15dc15c8593129e)))) (q (q (q (w 0x3ec00880910b1e 0x1a401480bb030a 0x974329407f804a 0x174c2ea806a8173) (w 0x3ec19f841080d7 0x2ec03f80bd830a 0x1a401280290022 0x3ec035896680ff)) (q (w 0x1ae04882b9030a 0x3162f4824105a5 0x193401a8185036a 0x1ac21182c301a2) (w 0x9400880150122 0xcfa00ac07f00d2 0x1fe3cf806b830a 0x114412d82ed0b95))) (q (q (w 0x19c4bc82c11196 0xcfc16888a3018a 0x24403f89670ba6 0x5405e8137030a) (w 0x94014825f0022 0x132c42e401180d2 0xa5c0fe40158d82 0xb9c00a868e804b)) (q (w 0xa61d08484802b 0x205a033c5ef0e11 0x13740d981bf095a 0x3fc3cc406989be) (w 0x1fe00887b10122 0x1b5435389930ee5 0x163c03f86f700d2 0x443d880910f32)))))))) (q (q (q (q (q (q (q (w 0x25dc17f86f280ff 0x9ec03486d110ae 0x175c2b3898f1046 0x10fc4c785cd1046) (w 0x259c2e980910f32 0x441dc858f00fe 0x108c14d892080d3 0xa9414a40bd92ee)) (q (w 0x201c2778751017a 0x1fc1dc84e109b6 0x442bb80910f32 0x354255813a80ff) (w 0x176c411881f0b42 0x1a403f80010bae 0x174c048879907a2 0x14b2000c01112ce))) (q (q (w 0xbd419a40118d7e 0x95405040698746 0x24618f833680ff 0x184a050c5170975) (w 0x356251849f0042 0x1d0206bc6f10789 0x60422340d9856e 0x38620a83ba81b7)) (q (w 0xf206bc2eb01ad 0x19fc373403d8d8e 0x3b6262861c81c7 0x3e62fd84510711) (w 0x3e207fc3a50a79 0x232c2e584f504b6 0x374073868e81f3 0x254c0dc822e820b)))) (q (q (q (w 0x15842ad827b0b9a 0x2642d0813a8213 0x65444283c8824b 0x11e02383948273) (w 0x22ca09dc5330299 0x4f62d085cb070a 0xd20a6c16f0c55 0x182c3564171850a)) (q (w 0x8b41c4417384f6 0x6c610681aa82fb 0x76e17b81a90945 0xbcc0ea839d0a79) (w 0x127c24e85a303da 0x7be143803483ab 0x752107c2dd03d1 0x161c30b81d30ac6))) (q (q (w 0x14841c741d589ee 0x8ee29084ba845f 0xe2212bc6bb08d1 0x8bc37c42618452) (w 0x75626681d4845f 0xa3612a895d0799 0x34003800b0d1d 0x74e0e981ec852b)) (q (w 0x6ee0fe81bb0475 0x7f211dc2f3117d 0xe7c04942a789fe 0x4f41c488ee8573) (w 0x7f428485c2857b 0x148427142c38556 0x2ac20983c085b7 0xbb61f9860e8157))))) (q (q (q (q (w 0x76a177c4550b29 0x17540f941db8b16 0xbde2ba848883e7 0x228a033c18100cd) (w 0x108c24143038bce 0x2f62bf80bc864b 0x49219ac5811115 0xbac48841258bc6)) (q (w 0xdd630286d08687 0x17042e185a5054d 0x147429d42a78556 0x159c14142ab873a) (w 0xe564c38864870b 0x1e9215cc0870571 0x6ea1cec7470176 0x6fc13d856b04b6))) (q (q (w 0xe7e2d185bc8377 0xb4a008c01108e1 0x8bc42143b982fe 0xf162bc87a68777) (w 0xb5a1eac1c503f9 0x21721ecc427085a 0xa0a1fdc2e705c6 0x160c13443fd84b6)) (q (w 0xd1c1a5845e84d3 0x2e606e80b88807 0xc6215ec22d0579 0x15b413d44058702) (w 0x62402f81e8880f 0x195c13444118372 0x119218ac0b3062a 0x8840d644138896)))) (q (q (q (w 0x6b6158825511e6 0x120220bc525092d 0xe242e744198736 0x109e1b1878e8837) (w 0x634213828d0f4d 0x1b4000858f0ba6 0x42e985db0fe6 0x1662146c0010fd6)) (q (w 0x163c14684278d9a 0xa943d344438e4a 0x224c1ec8729109a 0x1c942218099027a) (w 0xa3423080010ba6 0x16f428182d68887 0x4f44c783d90896 0x161c2e985a107b3))) (q (q (w 0xa36000828d0886 0xb4a06cc2b101b1 0x72413d44438306 0x111e2f58614888b) (w 0x6aa107c673041d 0xe0c1c4401d803a 0xe141f8822d096e 0x6ae2e685cf0aca)) (q (w 0x7fa0d6c5890359 0x3ac30641ff85d6 0x113c1f983e8870b 0x12e40fc81fc88a7) (w 0x158c2d385a901a6 0x179c289835d0b96 0x242c2b2845281a7 0x1ec2ab833483f3)))))) (q (q (q (q (q (w 0x26e203dc19505d6 0x6fc0f744538aee 0x117e2af83e888bb 0xfba0eec1dd059d) (w 0x1bb42db446187fe 0x15fc05d842304ce 0x10944bb44638536 0xc6a212c57d0176)) (q (w 0x43d4446b8bfe 0xa2439544838f4e 0x1ca42bc82a48913 0x122e0008483054b) (w 0x1a42225c44b0b99 0x168c22544938002 0xa34439449d8bda 0x26436687ed0b1e))) (q (q (w 0x161c1ec44ad8bda 0xf662d085ed095a 0x32e4e286810195 0x60406583d10915) (w 0x182c13d43d987b2 0x69416781d3049e 0x23cc12a82b10bda 0x19143f4448b830e)) (q (w 0xad400e43d987b2 0x140c1b785c311c6 0x762f683a305e6 0x1be2179c44d0831) (w 0xbac4e843a3911e 0x113624485988833 0x191a092c6450249 0x189443f82670a96)))) (q (q (q (w 0x12b61448107820e 0x161414c83a301a2 0x2d406587a9024a 0x36c04c874b02be) (w 0x42f686450e56 0x27143d4409987b2 0x32e00080ad016e 0xac424582110359)) (q (w 0x2642f6858911e6 0x10542c383ba81b7 0x9a41e487fb0ff2 0x42a585490b1a) (w 0x166442b887f0b0a 0x1ea42c287910c4a 0x1efc13441258002 0x6b617f854b0a8e))) (q (q (w 0x42c02181870e21 0x2643c886cd024a 0x406d872b0196 0x10c43b1412587b2) (w 0x1cac0ec874b02c2 0x49609283d90002 0x140c3fc86210359 0x12742f6813d0252)) (q (w 0x32c04c87910d9a 0x36c3d485850e56 0x49427583d90002 0xf2c27586008133) (w 0x32e42b882d0b86 0x36e24683d5097d 0x18fc42b802b0791 0x10b400e402b8aee))))) (q (q (q (q (w 0x1ac3228098803b 0x4a400082d680d7 0xb8c17289328133 0x58622488b2824b) (w 0x16e20c3c5770789 0x12e20ecc5b50a82 0x171a108c51f0626 0x249a01dc6930076)) (q (w 0x8240fe88cb0526 0xb5e1cc82d305a2 0x1c1a1ccc25b03d9 0x15c1fd43c584b6) (w 0x2e40df81e70a5e 0x79e00087ea8173 0xf2e03d85530685 0xf5622c84550609))) (q (q (w 0xfd4243412b8256 0xfee2bb85f287b3 0x185a216c45907dd 0xfc2218c5a10bbe) (w 0x159428c84878636 0xc6a245c5cd0b9e 0xbc41e4437b86f6 0x17a422783d885e3)) (q (w 0x10740ff825687b3 0x2dc1e542578722 0x12762bb86908797 0x173a178c57705e1) (w 0x17a4227831b0706 0x9542c484ae896f 0x1376145801289b7 0x1fc13d81dd11a5)))) (q (q (q (w 0x21415141dd84aa 0x127624e8592810b 0x9e4140845d0dd1 0x12742c686c101d6) (w 0x113c22ec6550bb6 0x12761a88349069a 0x12741f483f508b9 0xd441a682e505c6)) (q (w 0x1fc061445d8692 0xa2c14486890dd2 0x11ca24ec45d0db2 0x19fc35d87d30206) (w 0xbac1c8841d03fe 0x21f414486e88207 0x1d7c0b28101082a 0x3c2d085e312c6))) (q (q (w 0x40c2c083cf0d56 0xd241a8834d05d6 0x1a341c8845d0db2 0xb1400a4101893a) (w 0x1604171828b0d12 0x1a4424e868d0202 0x77200ac45d0db2 0xa24374890b0ab6)) (q (w 0x52080c6cd0bd2 0x1b6408086550bb6 0xd241a8834d08ba 0x19542ed80158b36) (w 0xd441a4834d089e 0x17544c786aa8203 0x4a200ac101002a 0xd241a680150926))))))) (q (q (q (q (q (q (w 0x17a4084410186a2 0xf3e2be86d28213 0x38e1c881ff01c5 0x18420ffc4490bfd) (w 0x150406b445d830a 0x9e206bc54f0a9a 0x1ada01bc255006e 0x109224ec0dd01ce)) (q (w 0x8f415144258536 0x9f412d81fc847b 0x1386189890289bf 0x2f2224c4490c81) (w 0x118a05ec5510aae 0xa2405e84250a9e 0x7c05182e2817b 0x28e2f289ce803f))) (q (q (w 0x14f207fc50101fd 0x1a231c4f9099e 0xc12047c08f0612 0xdf6204837d06c2) (w 0xf5a272c9010b95 0xea418243d78092 0x3bc37444e78742 0x92402944e981ee)) (q (w 0x35c0e886e280a7 0x17641c8841d0472 0xb3a0e8c4ed0af6 0xb3a11cc5cb04c2) (w 0x5ec16942618732 0x35e06b83ce89e3 0x8f6169823d05a1 0x4ae1ae81970255)))) (q (q (q (w 0x5b402ec29900b9 0x13c41678443083a 0x10fc22d87ab0f6e 0x1734485835f03da) (w 0x9f42b3856104b6 0x5b600087a901d6 0x19a42bb89b90f5d 0x1eda0cbc16d039a)) (q (w 0xf5c3a0819100fa 0x1eac47a84c10d3a 0x1c84334844f07aa 0x1e94289835d02da) (w 0x43d481970256 0x65c28985cf039a 0x5b61d283768257 0x64611f86f903a5))) (q (q (w 0x65e14f861f0635 0x1c843ad83f701c9 0x164a072c16f02ce 0xdf44c7416f830e) (w 0xb34042815a83a7 0xd02042c6690492 0xbb4182415b87ee 0x2142cd42ed8736)) (q (w 0xfdc20787b70baa 0xdf4186840b07d2 0xd3c1da833b02fe 0x1ea417681d3086a) (w 0xd843da87a70002 0x19a40f087ac810b 0x1754239859b03e6 0x594042875a83c3))))) (q (q (q (q (w 0xfa41fb872103c2 0xc343d584350816 0x1e9c00087a905da 0xd841be84150716) (w 0x2163da81d30f6e 0xec40f0c34f0869 0x21604281d306c2 0xdfc241855d09c1)) (q (w 0x21423d847f06fa 0x448587a885db 0xbb4182840d0f4e 0x1192042c361010a) (w 0xdf423f84e7081a 0x179c23242ed810a 0x1034042837d0683 0x74c1b082ed086a))) (q (q (w 0xeb432187aa810b 0x1ac43da42ed8ae6 0x1ebc2c682ed06bf 0xbb60e987b7010a) (w 0x16340e980510f6d 0xdea028c0850f5e 0x139c14f840b03fe 0x1442eb87ab08f6)) (q (w 0xbb404281d30f6e 0x2143d7858d06be 0x14624181d30f6e 0x1eba042c26b05e1) (w 0x7520e9c58d070a 0x6420eac5eb0df2 0x1441cf41918bd6 0x5b429e82ab060a)))) (q (q (q (w 0x13340c885eb03aa 0x1d6a028c58709ee 0xeec3d7419192c6 0x178c2e641d58b1a) (w 0xa7e16287ae84d7 0x9ac1ea823b091a 0x120c2ed81870b42 0x8ee02887b50b0e)) (q (w 0x8ec155c06b0f55 0x58409e83048477 0x134424185ed003a 0x16340b7401d8476) (w 0x176c11d84c30f5e 0x1443da801d0f56 0x1d0413683fa803b 0x58602c83c280a3))) (q (q (w 0x1ebc0b7c58d0c9d 0x482176c30d0477 0x57c24183bf02c2 0x1c840b2819082c3) (w 0x26320b0c48302c2 0x1cc09680cd0e0e 0x1d421983a70282 0xc14043815c80e7)) (q (w 0x1d0406c875b00e6 0x3940b581650e1a 0xfdc1ee83db0e42 0x1594294801d02c2) (w 0x120c1de83bf0abe 0x1c415c407582be 0x1cc080830500aa 0x1d0406c875b01e6)))))) (q (q (q (q (q (w 0x74390816b02ca 0xefc2af85650a52 0x394386815f077a 0x120c03a83e507c6) (w 0x1ce241807501d6 0x87a03ac6770905 0x1d04136841f06b2 0x1e9c1db801d0f76)) (q (w 0x263c21983d4810f 0x193c066c48303aa 0x176c0398075010e 0xaac00e87ad0abe) (w 0x120c417830480e7 0xf542e6407580e6 0x1d603a85a30906 0x120c00e82ed0f59))) (q (q (w 0x1eb2043c06b0f56 0x1ac3d5801d0c9e 0x4411882ce81b3 0x8cc288870d072e) (w 0x1d6c080838f02ca 0x258c1178149120e 0xfa43d78721087e 0x21c06c858d03a6)) (q (w 0x176c039848300ea 0x462f1806b0f56 0x1eac00e823b0f59 0x5c080401d80d6) (w 0x12cc0e4812f066e 0xff414b817f0286 0xb0c386856106da 0xe2c1cb81d50962)))) (q (q (q (w 0x239c23884150e82 0x1ac3d585db08da 0xd9429085a10f4e 0x5e2f1801d045e) (w 0x144066856104f9 0xf8400b86bb10ae 0x15244c7843f07aa 0x5943d3838f01b2)) (q (w 0x120c00883f70e42 0x120c0c8806b0f56 0x46241801d061a 0x4ac3c384d3088d) (w 0x1e9c00887b50bbe 0x263c1ea83a509fa 0x4600887b50906 0x5e28c8459135d))) (q (q (w 0x27200ec5e70a79 0x1462f5814b0956 0x1ce12e80ef04fd 0x20203ac5a70b99) (w 0x16341e940818bce 0xc641c081d6810f 0x33618886de813b 0x9e206cc1c50505)) (q (w 0x123412a85bf0152 0x2a60fb81fb0b16 0x15bc18585a70019 0x85413b80a501aa) (w 0x694251849f06ce 0x95424681c503fa 0xa0a052c0a90b16 0x2960528255013e))))) (q (q (q (q (w 0x69424f821504ed 0xb6c0fe40f38b16 0x123405480a501e6 0xf044b440a584aa) (w 0x13ec1a7827703fa 0x76c24f831901aa 0x2a62c580030352 0x9dc28682a903f9)) (q (w 0x127c06a82f901e6 0x6a40ed80a90946 0x12e427181c905c6 0x162c12a848d0976) (w 0x1bec01240a9814a 0x12bc2d085210156 0x162c12a848d086e 0x33417d40258152))) (q (q (w 0x1a0c24f81a90082 0x15bc1e0834b0a1a 0x162c12a848d1196 0x2a42898025014a) (w 0x35406682e0804b 0x69407984a30042 0x2942c58255091a 0xc62012c0250157)) (q (w 0x12f401c82e303b6 0x940e2852301b2 0x2a40528255091a 0x2a608086b4804b) (w 0x1432066c3170dbd 0x127c00382a90a2a 0x8402082f904ee 0x862c5848d05c2)))) (q (q (q (w 0x6a400a85130d69 0x7f434c80210946 0x12f425c81c50156 0x334052858b04aa) (w 0x143200ac48d004a 0x15bc0e280a10b76 0x1c34c83bd03fa 0x127c06a82f904ee)) (q (w 0x2ac17181a90946 0x334052858b04aa 0x54189830d091a 0x12d437b4015804a) (w 0x63c3cf4021802a 0x28600087fe804b 0x256c06d40a58fe6 0x237c150868b0157))) (q (q (w 0x842c58255135a 0x3562d485ae819b 0x111206cc28b0e6d 0xab405540db84aa) (w 0x2a411082a10d16 0x33406d8279013e 0x54260858b04aa 0x32405440158042)) (q (w 0x439540218182 0x2ec192409f8e52 0x2cc0b440ab91aa 0x3362a482fe8183) (w 0x17ec2f4844f0835 0x178c09e40db8522 0x4b62f4841681e7 0xf62097c0eb0939))))))))) (q (q (q (q (q (q (q (q (w 0x169c2254141830a 0x5761f982f28293 0x5b20b0c3bd03fd 0x11640a74169899a) (w 0x1b62f1806c829f 0x95a0b6c5810831 0xa141e541918bb2 0xc60738030834b)) (q (w 0x2aa06ac56301a9 0xa1418a40ab8536 0x6b62ba81ac8353 0x12b20e9c4b70639) (w 0x89c04540b38166 0x1cda049c0970126 0x23b204bc7390baa 0x4c62d582a30262))) (q (q (w 0x75e2f285a70825 0x2a2051c35d0145 0xb9423741db800e 0x3bc24341f785c6) (w 0xa6c41c40098012 0x7bc05541ff8afe 0x8ce22785fe844f 0x8ee3fa80011001)) (q (w 0x117a12bc30d1039 0x1554474427788d6 0x6540d2807b0d3e 0x155419a41a5816e) (w 0xb740f2427f910e 0x197a154c1a105b2 0x68c0f542ab80b6 0xae64bc860a8347)))) (q (q (q (w 0x8242728357049d 0x1732104c2d305a2 0xc7a127c5a708ae 0x179c4e742c3898e) (w 0xb6e08e859a85b3 0x7c216ec11d0b25 0x157c04441f18ab6 0x3a41fb86648113)) (q (w 0x4352880081d3 0xad401942ed8fea 0xabc05782d08067 0x123c00987f70302) (w 0x2d43a580b70f52 0x5c40d242f18516 0x1ac3fb4171839a 0x5c43d484dd034b))) (q (q (w 0x119a179c48f1002 0x119a17dc3430a92 0x1ffc27684910a8e 0x1b24085815f0e6a) (w 0xbec34f869b0c5a 0xbcc02482eb0b02 0x1ea424780130fee 0x126178828b02e2)) (q (w 0x83a178c0150ff5 0xdb4287420f837e 0x18d43da4217842e 0x16842e081d50956) (w 0xda41ea41d58bc6 0x14625580511336 0x16b41b483d5027d 0x2194117829e827f))))) (q (q (q (q (w 0x1443da85db027e 0x1460c385e303aa 0x4fe1cb816708e5 0x1eac3d281d10f4d) (w 0x22aa0e8c1cd0d9a 0x8740ad41d58306 0x11a4239843f01ca 0x3ac0ea870d072e)) (q (w 0x1074241830707ee 0x19a427681d10f4e 0x73436687ab0bb6 0x18a4288838e81cb) (w 0x8dc02386850dd6 0x11e00887a50bb6 0x11c3868183067d 0x443d287a705d6))) (q (q (w 0x1eac33480e50f6e 0x1eaa008c1cd0d9a 0x1edc008806b132e 0x1754008859a808f) (w 0x113c2414011808e 0x3964ad86ac808f 0x8120e8c55f04ed 0xd1c0f041d580b6)) (q (w 0x4d60cd813483c3 0x2e2102c1c90dd1 0x19ea05cc4c5033a 0x82c19580650036) (w 0x2e40f280ed0486 0x131401c81bb033a 0x1e9a00dc1bf0446 0x1eac02887b70206)))) (q (q (q (w 0x164c2c787a91216 0x6c3dd87ad0b36 0x1b5c3da87a50cd6 0x1962fd8567037e) (w 0x174c2ea80330f6d 0x13243da86d700ca 0x15c390824103ca 0x24fc3d44065837e)) (q (w 0x6fc12081e28173 0x1ba412e827a81db 0x3b401780650207 0x2e2032c66b037e) (w 0x9742e986e901ee 0x83410385fb059e 0x6c3dd80650336 0xc9c2e840658cd6))) (q (q (w 0x96c0fe85af0a42 0x1942fd85670ad6 0x40a032c66b037e 0x132c0e081bb026a) (w 0x6fc335801b00ca 0x19626080d28037 0x1b1205cc5e90291 0x1eaa076c1fd1196)) (q (w 0x174c2e7844f0bae 0x161c02887aa8207 0x63c3db405180d6 0x1eb4241866900a2) (w 0x6c3c387b50022 0x4d649a83f080a3 0x69c09a833307a9 0xa041a985670ac2)))))) (q (q (q (q (q (w 0x1eb4246827d0cee 0x6c3c387b50022 0x46241805101d6 0x44028c5e70255) (w 0x4600d87870f4e 0x9f4140825d0409 0x46241801109d2 0x56a00dc187053e)) (q (w 0x1443c3412b8cee 0x63e3da87a70606 0x8220d1c05b0345 0x7062f484ef047a) (w 0x7e42b3830901b5 0x1443d340db9216 0x17540c742058f0e 0x63e00d806b0f6e))) (q (q (w 0x743c384d303a5 0xda4028860907d2 0x159418287a70906 0x173c2e682470a32) (w 0x63c23a847d12ae 0x174c0a484e70022 0x1ac3db85d50f6a 0xdd404640518036)) (q (w 0xfcc0d987ad0d3a 0x232c240827b068a 0x14442ad85630ace 0x108c081890b089e) (w 0x1ebc3d3848304da 0x1440a484e70022 0xb3c4bc8741030a 0x174c2ea87b50496)))) (q (q (q (w 0x1ac0c0801b0f6e 0x1edc2ea87b5040a 0x1212008c01b00d6 0x139c0288011008e) (w 0x1edc2ea87b50292 0x4600d85d300d6 0x1edc3da806d0409 0x443d585d70bb6)) (q (w 0x132416c40118036 0xe2c200401b8496 0x146c29b853b09d6 0x11e2f382990d16) (w 0x42028c58d05e1 0x1ac400410385fe 0x1ffc2ed87f70baa 0x74e36689b8831f))) (q (q (w 0x12fa102c35b0021 0x232c0e28283064e 0x14042e585630ace 0x144c1ae81b70a72) (w 0x1fea103c3a9090a 0x20042b9820703a6 0xc0c2e9818f00d6 0x11440144207831e)) (q (w 0xa40a481288053 0xa60c785d3040e 0x10bc21484f30251 0x152c2a484248253) (w 0x15cc094874b0b32 0xa418187e90d9a 0x174c0c7806b1002 0xa439a80108053))))) (q (q (q (q (w 0x252c2024029831e 0xd74349803b0102 0xe6449241298a26 0x1a2c008418f85a6) (w 0x175c19f8800840f 0x1fea014c0290fee 0x1b40c681ef137a 0x10e43fc884d0022)) (q (w 0x82e23387e88413 0x146c0ba83cd0cd2 0x3cc4c785cb057e 0x6343fd858d00da) (w 0x174c03585a10412 0x176c0d242098052 0x28a0d2c2090ffe 0x42051c3ad098e))) (q (q (w 0x92c167807f089a 0x15cc2e9858d03a6 0x1fdc44a85d50ffe 0xa40d288010bae) (w 0x1e4402487e88413 0x1fe423c87df0036 0x1fec09480810146 0x22543ff872b0412)) (q (w 0x20042eb85d50fee 0x6e01485d3034a 0x2732014c2b10021 0x107c3fa4049851a) (w 0x7ec1dc82c08253 0x1ab4112838f03ea 0x82613d80e502e6 0xf2203ac45500e9)))) (q (q (q (w 0x2dc303421d883a 0x7fc32b80c08447 0x7fe06981728183 0x802112c0010fe5) (w 0x119c3f9420186d2 0x37c07480a8846f 0x258c08e40df86aa 0x37e1fb80de847b)) (q (w 0x802121c6ef0239 0x9ac4cd813d0812 0x8062f188430b42 0x9de0fe88cb052d) (w 0x29414bc6a50021 0x206c2c68236853f 0x1e7406c8015046f 0x13440a382a88563))) (q (q (w 0x10420a3c2b10186 0xaa6157868b0592 0x622158c0730149 0x14e0cf882900a6) (w 0x43ff80ef04f1 0x6f402980a90fe6 0x14e0a282a90dee 0xac40ef868104dd)) (q (w 0x67c47982dc83bf 0x132c40d858d0aea 0xa7c0a3881300a6 0xaa63f2880b0022) (w 0x2a2158c0370021 0x77a154c2b10552 0xa7c02982a900fe 0x1372029c7e50022))))))) (q (q (q (q (q (q (w 0x14c3ce80d90c96 0x1cdc0a388130aea 0x202c3f28011053e 0x77e0f782da80a7) (w 0x204c100c5870401 0x18942a5887f04d2 0x5fc38a814d0b32 0x7bc3ce8579056e)) (q (w 0x99c1288208829b 0x5fe12f8299045e 0x204c134854b05fd 0x1e742bc817f0402) (w 0x334462417f83de 0x1fcc0bf865d111a 0xc3c0a687530ba6 0xc3c0a681890b36))) (q (q (w 0x14c0f7814503be 0x1fca066c80b0e6e 0x536413811d0156 0xa0433b838707d9) (w 0x1ffc07583f7071e 0x5ec3a9814d044a 0x202c3f281ef019a 0x23bc08e40cd80a6)) (q (w 0x46c1c485930ba6 0x223c1fb880b0af2 0x3ac335881b0b1a 0x1fcc05080eb122e) (w 0x90405782ce829b 0x132c0dd40af8566 0xadc057813d0472 0xa3c2e9811d0b42)))) (q (q (q (w 0x34405940af8512 0xa642bc815f0746 0x209c08e80aa8167 0x2cc0e782ce82ff) (w 0x624124817f0b5a 0x5143f980af0ea6 0x3340a687370512 0x14e40587e500a6)) (q (w 0x202c057c28905b5 0x2a2059c053067e 0xfdc074892b0c7a 0x3a605280cd81d6) (w 0x14c3f280b30e6e 0x206c3b4879c8167 0x164c2cd858d01b2 0x1f940a388130aea))) (q (q (w 0x51406f80a4828b 0x14c05980110486 0x3a2029c80b0fca 0x235c05040b382ea) (w 0x55c22d81348143 0x209c1118299059a 0x2842b685670502 0x202c00087ff047a)) (q (w 0x37e00087ff12c6 0x724074c9b91035 0x28412a801101be 0x36414087370aee) (w 0x2863f980b30f3a 0x209c11289630ffd 0x9f400882510182 0x5dc38a804304f2))))) (q (q (q (q (w 0x1e7406c80a10e7a 0x40a021c0b30e6e 0x6fc40d858d04f2 0x2cc39b80430502) (w 0x3d405240438ed6 0x1f94029876b0086 0x209c2b980e88087 0xc340fc405380d6)) (q (w 0x3bc054405380a6 0x14c3ff40a181ee 0x36c0524053844a 0x2ce265820e814b) (w 0x10c02980a50d99 0xaac28740438fca 0x134c12981a303aa 0xeb42f7806b0496))) (q (q (w 0x296227895680a7 0x9e414082b909bd 0x36e13081728183 0x37e263830d0435) (w 0x392074c43b02b9 0x113c48585cf0ace 0xfcc06f80530bde 0xd3c0744053875a)) (q (w 0x26e440e40df868e 0x163c2c687fa81cb 0x40e12380fe81d3 0x1d2a09ac289065d) (w 0x4d400d87e9044e 0x16c0598090826b 0xbd41a3800309a6 0x24403381348123)))) (q (q (q (w 0x1ac029823b075a 0x194416180688123 0xd1c00183f900b2 0x1413c406985ea) (w 0x244008873502f2 0x160298069013e 0x17bc0a484f3000d 0x1d22002c043000a)) (q (w 0x262029c74b0002 0x10c2f7814909e6 0x241c224808e80d3 0x2a048c3f301de) (w 0xfcc07b81610a4e 0xfcc04881248167 0x1a600280690166 0x19d2048c0f710a1))) (q (q (w 0xfcc048834901de 0x2ce07783488123 0x4d63fd80010fdd 0x1c0421340a38146) (w 0x51e0938010828b 0x15cc0a2847705fe 0x26e20a2c06b0476 0x1b74008814d8512)) (q (w 0xe4017809f028a 0x8ec2b985ef01ce 0x74a017c58d00d6 0xe6035823b0ae6) (w 0x40c0ac84770295 0x134c231830304ea 0xbc18f80390496 0xeb42f780a30952)))))) (q (q (q (q (q (w 0x40c0da402f868e 0x4d201cc5ef09a6 0x1ac11d85731372 0x6dc01780390d9a) (w 0x10c00280690122 0x5242798294800b 0x17bc22785f90bde 0x43ef80430302)) (q (w 0x1f8a017c0050fba 0x15cc22780811372 0x43ef806b0fce 0xb3a01cc6cd0fba) (w 0x114c3f1406980fe 0xa2405e84eb0e8a 0xe412580690022 0x17bc393802f0e8e))) (q (q (w 0x1f7403587e70086 0x24241b8402f800a 0x8541df80730752 0x3040fb8295048e) (w 0xb4449581210892 0x3ac1fa80311246 0x1f7c017818500ce 0x17bc00287dd0002)) (q (w 0x212002c04300d6 0xab43f3839d0bae 0x91c1678299056a 0x212017c747083e) (w 0x175c3a3841f073a 0x4344ac84d88063 0x9f4023807f020a 0x95436e815f0592)))) (q (q (q (w 0x107c2bb85d70062 0x1f9a018c2990e8e 0x36a018c0310956 0xc6018803990e2) (w 0x11e07580010fbd 0xbe1a985e7005d 0xc2033c29b0109 0xbe023802f0bce)) (q (w 0xbc0bd85e70e11 0xbe02180050fc2 0x1f72018c2d701a5 0x1b406d402f805e) (w 0x17ac0c680478956 0x175c147872680d3 0x1f8402180690fce 0x22a2042c02f000a))) (q (q (w 0x175c016854b0a8a 0x179c43840918512 0xb3a051c2af013f 0x28c2f381ff0276) (w 0xb3a051c255055e 0x5540c4824d00ba 0xd6c0938279087e 0x1d1c0b584210bce)) (q (w 0x1f9c04280110146 0x1f84017872700d2 0x1ce2017c0050086 0xd740ab406985da) (w 0x1b82042c2cf10e2 0x254201805501de 0x14e426682170a1e 0x1fda051c3af0a76))))) (q (q (q (q (w 0x62407580bd83ce 0xb2428d822b0146 0x21415782ad0d16 0x9e401b827b02aa) (w 0x95407e835b024e 0x175c14e88bc8147 0x3060af82ed0ae6 0x25420180550165)) (q (w 0x14e426682170a1e 0x3040c483af0a76 0x255421f81550b3e 0x179c1ad812704f2) (w 0xab4157829904aa 0x70c0dc82a103da 0x28c345822d0456 0x9ea02ac25504f6))) (q (q (w 0x179c01b80a3810a 0xbc002804300aa 0x4421e801104aa 0xa340d2402f8086) (w 0x15627680d6806f 0xc0421f83b707d1 0x189420a80ca8167 0x3062c0810b0fb6)) (q (w 0x2cc2ec841d00a9 0x70202ac19101c6 0x5c440a40b38302 0x1ec2a9827e8197) (w 0x125a03dc2eb032a 0x2c0ed40d78a3e 0x116445a40db801a 0x10cc06d40e38a3e)))) (q (q (q (w 0x8c0e840fd8856 0x42011c55b08be 0xd42cd4103855e 0x42e2298796820b) (w 0x1e743cf878f031a 0x41401a85db0bae 0x4361108010820b 0x1e4c01a806b0049)) (q (w 0x2040854025820a 0x43c8844f006a 0x1e4c012879d0f1e 0x116c4ab4025820a) (w 0xd3c22a8196806b 0x42e2ad8984820b 0x24fc0c380150e49 0x17a40a74121851a))) (q (q (w 0x66400841278282 0x4ee1388010826b 0x420a2c2790021 0xa84008415584e6) (w 0x566156801082af 0x420aec26f0021 0x97c06740c98192 0x2fe05f8010819f)) (q (w 0x42063c0c70021 0x162c00841618b12 0x5ce0cf801082d7 0xb020bbc2550021) (w 0x684008417984be 0x61e12f81ae82ff 0x420c8c6ef0021 0x260c00841979262)))))))) (q (q (q (q (q (q (q (w 0x67e37d80108333 0x420d0c25f12f1 0x213400841a3938a 0x6be4e18010834b) (w 0x42009c0130021 0x97c12241b591ca 0x70639180108377 0x9b203fc07f0021)) (q (w 0x1c2c00841c384be 0x30e0618010839f 0x420e8c2bb0021 0x77400841d38ab2) (w 0x6c612f81b083ab 0x420edc4dd0021 0x8400841dd89b6 0x5600a80108043))) (q (q (w 0x420efc2ed0021 0x22400841f183e2 0x14602880108113 0x412008c0690021) (w 0x3440a2406987ea 0x2ac105854911d6 0x2d40af85770036 0x14c21181850e56)) (q (w 0x1fa4035823b0302 0x1fc042810880a7 0x17ec158827b03aa 0x1b3424481770bd2) (w 0x744029c18500a6 0x108c03340ab8d9a 0x68407c817880cf 0x31418182d105a6)))) (q (q (q (w 0x2ac24485e90766 0x14e366805300d6 0x14c055c01b0b35 0xe2205ac7f700a7) (w 0x11542e440c592b6 0xcc41f440f98b4e 0x540ed41098656 0xce2f1803282f3)) (q (w 0x113c0a0836108b9 0x75620e80b483a3 0xb3a097c12f0289 0x22520ffc5e7047e) (w 0x1b2407842018936 0x7560ea87e881e3 0x15dc028801b0b25 0xa642ce40518fd2))) (q (q (w 0x10fc0af817b059e 0x204018835d031a 0x2002018c0b50bce 0xc407484ab0402) (w 0x179c01880390ffe 0xc0c0c740b58ffe 0x1ffc2f38031016a 0x2004048874a8063)) (q (w 0x2aa05ac6f90546 0xc439587910516 0x146c4bd82908157 0x2ac04f807f016a) (w 0x1ffc2f380530fee 0x16c2018c0310e56 0x179c11a407f8ae6 0x2ae0508144813f))))) (q (q (q (q (w 0x50a05ac5e509e5 0x23a0a1c0710192 0x14a0c7c32d06de 0x3c434d40538002) (w 0x3c62c0826305d6 0x92100c0150e5d 0x3f404d40c38186 0x161c13583bb027a)) (q (w 0x4a43aa409b8ba6 0x15244a14129853a 0x4fa104c5770a8a 0x68c400842103e6) (w 0x1fe400d812f018e 0x5ec3a5876300a2 0x66444a81830e22 0xf40e7413f8062))) (q (q (w 0x3a403f892d0dfa 0x5dc2ba85450a8e 0x31c27681d505be 0xc419f812f1002) (w 0x4fc02887f90036 0x31c075811e807b 0x1fe0f5802480a3 0xfb2058c2cb0161)) (q (w 0x8a418d82d30222 0x2c42e585250a42 0x16404481f1040e 0x31c0288019032e) (w 0x14608a81448033 0x22606380eb0231 0x14404481130289 0x55200cc03d0032)))) (q (q (q (w 0x4ba028c1610052 0xda44cd40198032 0x2260b08029034a 0xe00c8003025d) (w 0x9200cc13304ed 0x8743f740b182fe 0x215c2c985490b1a 0x11b42b985d70d76)) (q (w 0x175c49f80028223 0x1e400181e703be 0x1460aa857100a2 0x1e60fe8947059d) (w 0x1d82028c17700a1 0x81208ac7eb0882 0x40014119830a 0x4ce0f38002825f))) (q (q (w 0x77c001858f0935 0x4ce09980510052 0x4fe2f481d30381 0x4cc0c28207125a) (w 0x4fa028c05102ee 0x402099c1850952 0x14406380bf0562 0x2fe190802f00a3)) (q (w 0x1fac02485910cd9 0x80a063c0030266 0x5d41188391022a 0x1054275883b02be) (w 0x6944cd8191059e 0x1240ef80290bc6 0x1f7400181330fd6 0x126c3f6816b017e)))))) (q (q (q (q (q (w 0x4cc3f58591018e 0xa600180010006 0x1fca024c04b0049 0x12e09780510232) (w 0x77c025849b0fd5 0x1fbc001858f0242 0x14e2001c12f0052 0x158c1a0402986c2)) (q (w 0x202025c4590422 0x3ac0c4405188b2 0xacc05fc2d304fa 0x140429c83ab059e) (w 0x7141f38282818f 0x15942b380c701da 0xd742e5855b0ac6 0x179c07c80510caa))) (q (q (w 0x146040845b0a26 0x6ec3f540c7817a 0x4560f784668203 0x4660f7807b0049) (w 0x862090c4fd0ca9 0xfd4093412f848e 0x4ce2ef84d6824f 0x191422a81db0241)) (q (w 0x177c4d9843110ca 0x4861e88161002e 0x14fa09fc5a10729 0x4cc1534155899e) (w 0x177c05441338152 0xbdc0c6869682eb 0x2a40ba813302c2 0xd241a8834d004a)))) (q (q (q (w 0x3c24a80e10d1a 0x45405d85470a92 0xfdc347811905d6 0xd441a684930d6e) (w 0x1a340ca85750692 0x124c35b81f7004a 0x119c348400f8d22 0x45636080e18b1a)) (q (w 0xd4404c83f703ed 0x92099c34d0692 0x26e4360417589a6 0x4cc36c8289004e) (w 0x26417380a9052a 0x16141a6834906a2 0x46434641338d22 0x2a4255843100da))) (q (q (w 0x4cc34880b70d56 0x12940d884308233 0x2a40aa858709ee 0x4ce35582e105ce) (w 0x46417e800f0d55 0x4cc1a6834906a2 0x1aac03680a8801f 0xc32d400f801e)) (q (w 0x4661bc800280db 0x9ea099c3f503a1 0xefc004415582ee 0x2962f280a48013) (w 0x63a0bfc28b08a5 0xa240d6418f8652 0x66612080248323 0x920cdc19b0049))))) (q (q (q (q (w 0x92c0124135826a 0x69626780248347 0x920d6c4c50049 0x132401241b189a2) (w 0x70626580248377 0x9202fc05f0049 0x15c012406180c2 0x13e027802480af)) (q (w 0x920b9c1730049 0x6fc01241b98372 0x6760ce8024837f 0x9202dc05b0049) (w 0x79401241bd837a 0x73e0f18024838b 0x72a012c1e90049 0x7340c341cb839a))) (q (q (w 0x4462eb8110830f 0x3c17282e703b9 0x130408a400f8d56 0xa5c36c41158152) (w 0x69408a82870516 0x2c425141158152 0x1a4c36040b182d6 0x38617180a901c2)) (q (w 0x2c2012c1a30049 0xb9c070828b0512 0x2c636c811505c2 0x1b020b5c1bf0979) (w 0x175c0e6c16b04b2 0x7dc1fa86910caa 0xd24171800f05ce 0x2c408a834d06a2)))) (q (q (q (w 0x4541438002822b 0x732058c0e10162 0x5d419c40e185ce 0x45c03f411580c2) (w 0x73600086b6822f 0x1adc092c3f50249 0x1f437041d18926 0xc007828703a2)) (q (w 0x9640dd86c083a3 0x175c17180a901c2 0x744348800f01c3 0x1b84092809883a3) (w 0xd241a8834d03a2 0x1b6414284528133 0x9c34741258132 0x1b0417380a902e2))) (q (q (w 0x9e04c86d9024a 0x9e01380b10d19 0x1b040df81bb0105 0xb9c05484670b1a) (w 0x9c04c86d90512 0x144c17184b8804f 0x2a40dd82e70152 0x9e01386908107)) (q (w 0x51a058c691039a 0x2a605880a9089e 0x1b64007828b01c1 0x1a4405486e10132) (w 0x1b8403e800e8133 0x1a440e680990152 0x9ea03ec1bd001f 0x69429e4099837e))))))) (q (q (q (q (w 0xea427c81a30bde 0x3860cd81ce8153 0x4960de80f70501 0x1640268323001d) (w 0x1952026c0eb023e 0x16631c808f085a 0x6cc2b3891b0119 0xa02047c28104fa)) (q (w 0x762073c0e7037a 0x200c275803f0d9e 0x1dc03f81b1031e 0x7c26f80cf0332) (w 0x6cc0dc830104ba 0x18e402c83ed04fa 0x3ac02680e70502 0xcec14d85d50846))) (q (q (w 0xc3a687eb101a 0xa040dc81fc803f 0x38201fc27d04b6 0x3b4007819900ae) (w 0x15842b5856d04ba 0x16604c80e7037e 0x16bc25d81c10139 0x7ec29085670ad6)) (q (w 0x26407381bf03ea 0x374191405980b2 0x202c028880480ef 0xcf41ef833680a3) (w 0x4fc22a8654813b 0x8bc0718587131e 0x37622a85cc819f 0x6a2070c0bd0b42)))) (q (q (w 0x23042a581b31252 0x3f4015874d0b32 0x13ac29585c3082a 0x40414381950322) (w 0x15841c280990e5a 0x1954044813f0abe 0x258c3b287eb01c2 0x200c2ba822f01c6)) (w 0x175440680bd019e 0x15c5d31016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,1253428),(2,15100411976),(3,119860593524869),(4,8486502191234996043923),(5,119860593524871),(6,119860593524883),(7,9798992004),(8,138546787024920),(9,68912350773724520380702745),(10,15504023604),(11,139104395911375),(12,539798683209772298571596660882),(13,14362353750),(14,1085497268139327664),(15,23021148765463648673381155978563737920066173009960),(16,1080950232232017972),(17,77380292395882359444660424),(18,1085495064686297128),(19,968354193227153461),(20,77380144857966263704068272),(21,8855477610053299609696),(22,70376663457817),(23,7516782644),(24,14362214486),(25,16980541613),(26,1153054010187808927),(27,16980295809),(28,140753663475900),(29,132506655170695),(30,117658012532788),(31,11543953448),(32,108312969494662),(33,16107044936),(35,140754468872422),(36,84121834545192),(37,1085495069049020623),(38,972895730502148244),(39,110510113611816),(40,1008924521548005472),(41,15101247573),(42,534855081346283545791690350665),(43,84121834528808),(44,127007955558440),(45,110510113595432),(46,6973432263148254756896),(47,110510650499112),(48,110511187370024),(49,15099961385),(50,16175128805),(51,4722929479555867713556),(52,8486515704233505390745),(53,2072801),(54,8321925144),(55,12101501001654058819601),(57,14429765779),(58,17181663447),(59,1253523),(60,1153058956178309292),(61,30528513220555479965835284),(62,91819019894824),(63,1044931881580167208),(64,16175128798),(65,1040411787265081384),(66,1153054008375828614),(67,15301869671),(68,16980222004),(70,1612349146651205670),(71,1612429414154166373),(72,563003283292266521),(73,515045321926098099812703469702),(75,1135039057694302232),(76,15503605800),(77,626473226597605946225998790785),(78,70125925753893649177411720),(79,16779190447),(80,131955824976004),(81,1153054008375918726),(82,132506252402860),(84,1085493419378843688),(85,131955824820276),(87,1135039054002692121),(88,80273342496821),(89,16107970717),(90,16175079631),(92,1843419),(94,15034138720),(95,633893007892914809178542014608),(96,348491184375750779617608543650092337496072),(97,125906698272808),(98,1080995317645164722),(99,132506655129696),(100,86321663090740),(101,623990693146725068796143673369),(102,1080982121559097497),(103,77380587548294987252424800),(105,16175136999),(106,1130530513351966886),(107,140752992346319),(108,1080947480969289769),(109,131956026753228),(110,140754267365591),(111,77380550627777544346738844),(113,1153060608331669711),(114,1135033558257008696),(115,10268762152),(116,15436791927),(118,1099002567986626732),(120,31133566511757490439618580),(121,2072783),(124,140753462059223),(127,77380144830927622167199917),(129,12684861492),(130,1035948325315731656),(131,287220225067776487843801776148),(132,4787215710103102958647505293967497),(133,1130533264211607716),(134,1098981675117879348),(135,1008889887334334517),(136,69517846750760452009230356),(138,72845750530553640209555496),(139,70124191530241297738801192),(140,725163659089322005),(141,972895731106570390),(142,138554572284001),(144,76473450389646100771708953),(145,8590270489),(146,14429511720),(147,123709488226457),(148,138548934877277),(149,122060220735641),(150,15101190319),(151,8892393596405767504012),(152,120409074024605),(153,123709488210073),(154,95118829191208),(156,19275854690057908903513061305759375380),(157,1098981675118133300),(158,17181941967),(159,1153060609204003004),(160,123709488234649),(161,66497856775238581174181940),(162,1228852),(163,16175054900),(164,17181712603),(165,16175055020),(166,63778587058201),(167,1153040266292764879),(168,1135026966690889852),(169,8590958695),(170,1359924),(171,12685107252),(172,12684992564),(173,999917328870744217),(174,103365100077108),(176,16980549684),(180,9445818459157327061168),(181,1044962122311188520),(182,13134568225872584286281),(183,62129320009825),(184,3726625148993387438105),(185,90718635196456),(186,132506789158952),(187,1466420),(188,8522832658500157775897),(190,1080995317645164711),(191,56630553419801),(195,1026911433608568873),(197,8590901301),(198,16980517095),(203,103363288014900),(204,11879686184),(205,95118829854760),(206,125905692565544),(207,139100905914420),(208,1135011021691519029),(209,16174686248),(210,132506789388328),(213,1153053460902109334),(214,128108608659496),(215,103912170749980),(216,128108474212392),(218,14429708340),(219,132506654974153),(220,11745419304),(221,132506789404712),(222,11208286248),(223,15503515688),(224,128108608430120),(225,702645110458195989),(226,1044931881714614312),(229,1035923583015108649),(235,132506655138011),(237,8412152194057900466201),(240,138553499295951),(246,16174760113),(249,1589839395522650204),(252,123709488177350),(254,12483674284),(255,16174776495),(256,1040415083517607960),(258,16174546996),(259,12685000756),(260,38690238449674296438202436),(267,138554371768461),(271,2596435660676447550407540109213716),(273,316950432567971496792972238873),(279,16980435133),(281,1013428677844287623),(283,131956831289400),(285,16913186940),(295,17181663391),(299,9298127397583772942438),(300,8590778453),(306,8590368809),(315,846774598158876826),(326,16979599447),(327,8590368793),(331,14429659188),(337,12685000861),(338,83568722870325),(344,1105972),(350,9445872508402451398823),(354,8590884967),(355,591805161919245383289701458056),(362,1153045211477557405),(364,1085495069048963248),(367,68727396507749),(375,120410953269398),(379,56631627259945),(383,7919280153),(397,1035941177416278150),(399,1035945575865442438),(415,2072736),(430,16175128753),(433,7919280169),(441,17181819046),(442,1616842849465696276),(452,1080995317645164718),(454,316950432568012042933312421917),(455,2072814),(457,9298059812248247607377),(482,12013936785),(483,12544222866020157857817),(515,1728678),(536,139104396026044),(553,6912909368),(560,67708037221171845160698006),(563,7919542328),(580,963853888912826421),(581,633898146381248673390720630918),(588,64878971002905),(592,1062977070777794724),(595,1071984270166614182),(597,16980517053),(623,11678351510),(632,140749300801689),(666,77380144857964065217847501),(715,6912647193),(717,1048632),(729,1013428127752831126),(737,1153060608667254972),(769,14429765785),(785,15237542086271545425958),(787,9445818460806728720560),(791,1049465172316979241),(792,240188780772708476631948460052),(795,569519521424225367597751271558),(802,16980386007),(803,64878971101209),(805,7785340984),(810,1008926177124515936),(813,83571205636120),(823,85765463941141),(827,14430134425),(848,2064501),(865,5903665252851260653701),(875,2007206),(880,1008886589873487968),(892,16980091054),(899,12483698833),(977,16913301621),(1067,3416405),(1078,1153060608666992819),(1081,70376663851064),(1083,140749300818073),(1094,3514709),(1125,16845750444),(1131,14429864095),(1133,38690238449674296438202388),(1143,17181941998),(1146,9445818464106941358256),(1157,16779059415),(1161,13356122247),(1164,14429864089),(1174,15503605935),(1175,16912482422),(1186,1153052361994322086),(1200,8590901333),(1201,16980304031),(1221,9298185943824139460677),(1223,2072798),(1243,1135025313731870844),(1244,7785472056),(1254,138547122937940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080349 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1ec3968119067d 0x2643f5828702e2 0x1954044813f0ac2 0x8bc071898f08aa) (w 0x1f8405e80cf1006 0x175440685d30056 0x3cc32a402b9016 0xaf4301407b8112)) (q (w 0x2f42e980cf871e 0xac40585d5101a 0x1d42c6807b021e 0x203405e802b100a) (w 0xae2e9880b0baa 0x2f4294859700a1 0x1ee063803880a3 0xac255802b0ba6))) (q (q (w 0x108c175837481c3 0x200c3f5808f0176 0x1fc0ba81a50fc2 0xa1c07386e100ae) (w 0xa8c106874d1372 0x96c04f81ed03fa 0x1dc075827d0ace 0x31c40285730006)) (q (w 0x23c028872c811f 0x55424c81b880a3 0x16342b98051040e 0x23c39680c7100a) (w 0xac40514051901a 0x14403d408f82ee 0x81c0dc815480a3 0xac02880bc80f7)))) (q (q (q (w 0x10c2015c0e10ba6 0x107c31840a38956 0x152409c40bd8176 0x2ec20f85990a96) (w 0xb3a063c2870aea 0x72c14140e18346 0x4bc13b818d014e 0x21b41b580e1030e)) (q (w 0x28c27e80890b86 0x168404f84ab001e 0x29c06e800c814f 0x29e00b85a1001e) (w 0x16e0ba805b0139 0xbba04ec31b08c1 0xef40ad80eb0636 0x174c02340dd88aa))) (q (q (w 0xd7401485c281c3 0x1c014c4fd0956 0x29c070851301f2 0x174c146801b002e) (w 0x3e4014800a814f 0x29c02380170a26 0x5e2e9828d0036 0x1634014c2ff0e71)) (q (w 0x174c01c40a7903a 0xc5c0e4894481c3 0x8ec2e980e10a26 0x38601580170bae) (w 0x3560e3831701a9 0x20742c684f10051 0xacc11f809f01aa 0x4dc07082a3035e))))) (q (q (q (q (w 0x175c00b823b0ba6 0x49411d40298056 0x31c0ed801081ab 0x1262008c001102a) (w 0xd8c03640c78aee 0xec40e858d018e 0xa43aa80d50022 0x4601580170bae)) (q (w 0x13c0ba81bd0049 0x5c00889cc804b 0x3e40a840118056 0x2732014c513036e) (w 0x72a01dc02b002e 0x159c04f85cb0a26 0x1ce430180eb04fa 0x131c069404f8476))) (q (q (w 0x27e1458453103a 0x5c440a806501c9 0x2072032c28b0aee 0x1f9c032817902fe) (w 0x13c032c001013e 0x5c2eb85d30076 0x53a01dc0110056 0x23d40a8862707fe)) (q (w 0x144c0dd82d901f2 0x14ea027c23b0346 0xb3a04fc519029e 0x22341e382ff035e) (w 0x20544c5816d0d96 0x16340d184eb09f2 0x81c01c40c78fce 0x23d428d864701ab)))) (q (q (q (w 0xffc082809f02a2 0x163411d85770346 0x27e07d804f103a 0xd9c02d89b709bd) (w 0x3fc1d2814b0a7a 0x1d411d405b8346 0x23d428d805a81c3 0x189c11d80e102a2)) (q (w 0x4ea02dc09f0346 0x8c2b38159026a 0x146422c85d10296 0xf1c0d780388047) (w 0x35204fc67f10ae 0x1c5c1d585390a36 0x544063809f00de 0x1f9c40e81a30046))) (q (q (w 0xffc17f823b020a 0x16c0d281751316 0x3ec027881d0b1a 0x146c0dc83728047) (w 0x174c01187f4809f 0xac00b803b0bae 0x16e0d081fe8047 0x2fa037c113007d)) (q (w 0xb3c16982930306 0x13c402d887703fa 0x3740a8405b8346 0x5d4313802901fe) (w 0x10fc05e40298346 0x694075898b0916 0x8340c1807f0726 0x1db40b182cf05a6)))))) (q (q (q (q (q (w 0x13c4014875510ee 0x1dc00740298346 0x34a014c02900ae 0x8ec02d80290376) (w 0x8c03687390fea 0x174c00b80110076 0x26a008c02b0bae 0x16842e98587027e)) (q (w 0xf141674017845e 0x30402280990e2a 0x5c40982eb02e2 0x59402185d3045e) (w 0x47401b89630ed6 0xa2401580110bb6 0x114c40d4023816e 0x442ed82890046))) (q (q (w 0x1d406d40238056 0x1cdc0118089027a 0x176c08e80370ba6 0x263a011c0110056) (w 0x158448c402988aa 0x64c0e2403b827e 0x2ec116822901e2 0x1d4c47782f7083e)) (q (w 0x8bc15b881b09aa 0xa406d803b0df2 0xa600183211026 0x33a01dc22d0c05) (w 0x10c2e98029002e 0x44011811d006e 0x474079802b0bb6 0x443f9802b0022)))) (q (q (q (w 0x6a008c02b0bb6 0x5e008828d0c8a 0x8e22782330c6d 0x1f9a014c4c10a69) (w 0xae00b80430baa 0x8ec00085d50fe5 0x1fd201bc0170036 0x8da022c81d08a6)) (q (w 0x5f42e7405b8baa 0x113c2e6856704f6 0x1b62e98011006e 0x26e3fa80cb0e71) (w 0x1cda04fc1711025 0x29c2ea881b029a 0x66416782070af2 0x113c2e985cd1196))) (q (q (w 0x5c0368127025a 0x112036c0370022 0x16c0088063002e 0x116036801100c6) (w 0x174c2e685670131 0x1140088037089e 0x4cc0a480da80b7 0x5c04b406d824e)) (q (w 0x69c17c810a812f 0x27c3f940b78a0e 0x25c00b809b0baa 0x25c103810c812f) (w 0x28429080ed016e 0x158c2b2856701b6 0x6ac06b85cf0ab6 0x16c03685cd0172))))) (q (q (q (q (w 0x174c01b844f008a 0x2c2015c02b0022 0x1a4003800d0016 0x3a022c133024e) (w 0x1e006800b000e 0x68c16c88f50742 0x2e28981d70376 0xb4c07483630345)) (q (w 0xea42e981850282 0x4405c80b5000e 0x108c1ba400d8056 0x1cbc38c81c3011a) (w 0x41a007c7290e62 0xba400782890cde 0x29c23e81b306de 0x1444011827b01a2))) (q (q (w 0x159c24585010426 0x49405285cf0aca 0xea42e9844f1216 0x1c054800d0d42) (w 0x4405c802b016a 0x3e0af8299002e 0x3c00d80010549 0x13c16782d305aa)) (q (w 0x34008802b0ba6 0x3dc48985b2801b 0x7431780b70162 0x15942b380a50a02) (w 0xea4227890b0012 0x2605c80b5000e 0x24007c0e906c5 0x260158011001a)))) (q (q (q (w 0x68c12380a5001d 0x26008802b0012 0x23d429c84f90c5d 0x1ec10381ed0a36) (w 0x174c004808f02ae 0x2e405a80070752 0x6a004c02b0022 0x18c22787a30c96)) (q (w 0x144c00580810052 0x2e405a80070012 0xac00b80110ba6 0x2e29480048013) (w 0x173c18685670189 0x3622781f91216 0x2c02d400f81be 0x6e00880090642))) (q (q (w 0x119c0fc858d04ad 0x10c01b85d50fea 0x18c0048321002e 0xc8400580110036) (w 0x2c2004c0110012 0x164a005c04900ae 0x5e2c680118012 0x66c03e401b8af2)) (q (w 0x244c04e401d8502 0x17441f7856d0706 0x2012011c45b07d6 0x3a42c9402984b2) (w 0x4607480108057 0xde22d80f50355 0x166a024c00912c1 0x2412c40578012))))))) (q (q (q (q (q (q (w 0xe3c01d838880b7 0x1242c6881d01e6 0x9c00586c28077 0xc092807701d6) (w 0x2ec033400b82f6 0x2c3a740278012 0xec001802700b6 0x3d42b380228077)) (q (w 0x4f4003402391ae 0x62033c5e30112 0x57403f80210332 0x5cc0cb81b909aa) (w 0x2ac13d80c301de 0x4940bb807b028a 0x16c14787308033 0x2401180190043))) (q (q (w 0x8e01d83ff020a 0x2412c80471039 0x1a6011803b8bce 0x1b601f801d00fd) (w 0x58c1c6843f0915 0x1d9c3a7812501d6 0x68c27888770006 0x8c004805b0bce)) (q (w 0x1a42d6805100d2 0x1ce2034c0230bce 0xa8a023c5e7008e 0x179c38c8039009e) (w 0xa2414c822280fb 0x2402d87310072 0x1ec04740818bce 0x1a401d85e70102)))) (q (q (q (w 0x8e00480290046 0xa602d806b1039 0x9c02d80b30e9d 0x40c16840298052) (w 0x6201dc5e90302 0x17a40148075006e 0x9c03e40198046 0x241478027808e)) (q (w 0x51c01180450032 0x66011844f0032 0x6400dc01b0fdd 0x414033892e8047) (w 0x24011800307fe 0x8e00c87ef0b1a 0x1ac35080170fdd 0x62a00bc0190046))) (q (q (w 0x66004801701d2 0x42011c0010061 0x21a008c577002e 0x5e004807b0186) (w 0x4600c80110fde 0x9ec08681b9033d 0x5840bb827d0142 0x740cc81168033)) (q (w 0x3ac066804d007e 0x8200ec07707ee 0x760d8801d0012 0x42010c009051d) (w 0x154c311401d803a 0x87c35c881d0a92 0x24094846d0222 0x7c40240298aee))))) (q (q (q (q (w 0xe24180838f0052 0xfb40af843f015a 0x13408d81b30372 0x180c07580cd0256) (w 0x18400583f70cee 0x2e00883210086 0x84398816f0e5d 0x16341448872803f)) (q (w 0x7c402872d1006 0x10c00e800b0012 0x32005c0110642 0x2c2f481f90612) (w 0x3a4024400b8022 0x5bc40a400b8016 0xb14407400d903a 0x164a00ec5770012))) (q (q (w 0x3400e84ed11b6 0x2b42bb80090252 0x341628804801b 0x30c0b9815d0192) (w 0x2403d80190156 0x15dc00883210086 0x64007400d8016 0x4400685e90076)) (q (w 0x242bb802b0016 0x1fbc00b801b0017 0x424250400b8016 0x52c0ce84fb00fe) (w 0x5a40038455077a 0x179c0ba81a30c4e 0x93c07f8006801b 0x3e2f38627006a)))) (q (q (q (w 0x18403b80eb00d9 0x68c0ba8027002f 0x83403781148033 0x18403b807f0082) (w 0x179c169802502ea 0x64011401b8346 0x6600580110a52 0x17c04a82170a79)) (q (w 0x340458189075e 0x5d40d18627001e 0x3a4016400d8bce 0xa8c00c80fb001a) (w 0xe402782d30956 0x68c0088009004a 0xc84002800b0bce 0x3600585290022))) (q (q (w 0x1ca400b831f0035 0xa8c3fa87490122 0xe4255804f0fd6 0xc840068025000a) (w 0x5d40d186270a52 0x1600585e70022 0x141908529005d 0x1e2002c0110016)) (q (w 0x2e2f1822f0066 0x96c005828f0e71 0x26430186d70ace 0x2e0028009037e) (w 0x1c9c39b80550e5d 0x16b40d680af001b 0x6640cd81c4801f 0x3c253852101da)))))) (q (q (q (q (q (w 0x101c2b5808307fe 0x49403986030dae 0x2c00281bf0132 0x180c147872c8017) (w 0x14004800b037e 0x2642b5816a8017 0x1400581c1061a 0x2c02c80048017)) (q (w 0x4244859a801f 0x2e005800f0012 0x179c07c804b000d 0x14a401140078a26) (w 0x144c2f388f5000e 0x1400581a30376 0x2642b3890a800f 0x1e002800700a6))) (q (q (w 0x262005c3ff0019 0x14003800d82ee 0x6fc3018058800f 0x460108728801f) (w 0x1c008800f0009 0x1c0068004800f 0x141438056800b 0x196a006c003000f)) (q (w 0x1400380090246 0x48c396400f801a 0xa2c0a987308023 0x34004859b0012) (w 0x174200bc005001e 0x156c174838b058e 0x4340cb820908e6 0xc3427682df03e6)))) (q (q (q (w 0x24b4005872f040e 0x5dc00a80ab04f6 0x5c006841d0012 0x240918007001e) (w 0xd84049400b800a 0x1c409881e1086a 0x1c6438287070286 0x58c0b382cd032e)) (q (w 0x2ac496871b040e 0xa2c0bb81b50562 0x166c00ac15f000a 0x1c004800b001a) (w 0x2e00b800f0b5a 0x7cc2cd828b0401 0x5402b40198012 0x10fc001801908da))) (q (q (w 0x2420e80170016 0x3c2d68005000e 0x2c00180108017 0x2e00280070012) (w 0x14007c06300ad 0x3642cd400b8016 0x1c00280090006 0x48c39540038016)) (q (w 0x1c0008009007a 0x1ca2001c0050006 0x2e004800d0246 0x196a001c0050006) (w 0x28c032400d852e 0xc4006828b0026 0x1400180010a52 0x203425581208023))))) (q (q (w 0xc4002800d0022 0x3600185290002 0x21421f815f00b9 0x3dc2f38147040a) (w 0xc0bb814504f6 0x24132800c8023 0x1c0084009800a 0xc2f38051083a)) (q (w 0x14a401880090b5a 0x1400780010006 0x400580048003 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h52 h60 h81 h91 h92 h96 h106 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2080349 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4131,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),(R u37 Z2285 37),Z3327⟩,⟨Z318,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2482,Z3654⟩,⟨Z579,Z1765,Z2795,Z3881⟩,⟨(R u96 Z819 96),(R u101 Z1995 101),(R u57 Z2954 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4155,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1132 21),Z2345,Z3403⟩,⟨(R u65 Z437 65),(R u96 Z1527 96),Z2590,Z3716⟩,⟨(R Z616 u92 92),Z1818,(R u127 Z2850 127),Z3923⟩,⟨Z924,Z2045,(R u127 (R u121 Z3132 121) 127),Z4036⟩⟩,⟨⟨Z155,(R u96 Z1219 96),Z2389,Z3512⟩,⟨Z491,Z1551,Z2674,Z3763⟩,⟨Z721,(R u37 Z1875 37),(R u57 Z2915 57),Z3944⟩,⟨Z972,(R Z2112 u106 106),Z3207,Z4083⟩⟩,⟨⟨Z187,Z1300,Z2435,Z3582⟩,⟨Z543,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨Z778,(R u101 Z1933 101),(R u121 Z2934 121),(R Z3970 u106 106)⟩,⟨Z1022,Z2203,(R u127 Z3293 127),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u101 Z2304 101),Z3335⟩,⟨(R Z349 u69 69),(R u60 Z1410 60),Z2487,Z3663⟩,⟨(R Z590 u44 44),Z1796,Z2799,Z3897⟩,⟨Z825,(R u101 Z2000 101),(R u121 Z2979 121),Z4020⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1159 85),Z2359,Z3436⟩,⟨(R u65 Z447 65),Z1533,Z2594,Z3724⟩,⟨Z634,Z1847,Z2859,(R Z3929 u106 106)⟩,⟨Z929,Z2051,(R u127 (R u121 Z3144 121) 127),Z4040⟩⟩,⟨⟨Z161,(R u96 Z1225 96),Z2409,Z3522⟩,⟨Z502,(R u96 Z1646 96),Z2680,Z3780⟩,⟨Z746,(R u101 Z1890 101),(R u57 Z2921 57),(R Z3950 u106 106)⟩,⟨(R u91 Z982 91),(R Z2140 u44 44),(R u127 (R Z3258 u123 123) 127),Z4087⟩⟩,⟨⟨Z261,Z1312,(R Z2456 u44 44),Z3604⟩,⟨Z547,Z1712,(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨Z788,(R u101 Z1939 101),(R u121 Z2942 121),Z3976⟩,⟨(R Z1040 u92 92),(R Z2217 u123 123),(R u127 (R u96 Z3300 96) 127),(R Z4114 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4143,Z35,Z35⟩,(R u85 Z1109 85),(R u101 Z2316 101),Z3341⟩,⟨Z398,Z1470,(R Z2562 u52 52),Z3670⟩,⟨Z596,Z1801,Z2806,Z3908⟩,⟨(R u21 (R u1 Z849 1) 21),Z2028,(R u57 Z3013 57),Z4024⟩⟩,⟨⟨(R u65 Z117 65),Z1182,Z2371,Z3454⟩,⟨Z463,(R u96 Z1539 96),Z2620,Z3752⟩,⟨Z654,Z1859,Z2889,Z3933⟩,⟨(R Z934 u81 81),Z2058,Z3179,Z4044⟩⟩,⟨⟨Z178,Z1235,(R u127 Z2416 127),Z3546⟩,⟨Z512,(R u96 (R (R Z1655 u92 92) u95 95) 96),Z2689,Z3786⟩,⟨Z751,(R u101 Z1898 101),(R u57 Z2925 57),Z3955⟩,⟨Z1000,Z2170,(R u127 (R (R Z3263 u95 95) u123 123) 127),Z4092⟩⟩,⟨⟨Z284,(R Z1336 u92 92),(R Z2460 u44 44),Z3613⟩,⟨(R u91 Z555 91),Z1734,Z2770,Z3861⟩,⟨(R u96 Z806 96),(R u37 Z1959 37),Z2946,Z3983⟩,⟨(R u21 Z1050 21),(R Z2222 u123 123),Z3317,(R Z4119 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4149,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,Z2333,Z3382⟩,⟨(R u1 Z408 1),Z1500,Z2581,Z3710⟩,⟨(R Z612 u92 92),Z1813,(R u127 Z2840 127),Z3918⟩,⟨Z920,Z2034,(R (R u60 (R (R Z3076 u44 44) u52 52) 60) u188 188),Z4028⟩⟩,⟨⟨(R u65 Z129 65),(R Z1206 u32 32),(R Z2378 u106 106),Z3498⟩,⟨Z477,Z1543,(R Z2641 u123 123),Z3758⟩,⟨Z694,Z1868,Z2909,Z3938⟩,⟨(R u91 Z967 91),(R u57 Z2067 57),Z3184,Z4079⟩⟩,⟨⟨Z182,(R u121 Z1271 121),(R u127 Z2425 127),Z3566⟩,⟨Z525,(R u37 (R u1 Z1666 1) 37),(R Z2697 u124 124),Z3811⟩,⟨(R Z773 u95 95),(R u37 Z1909 37),(R u57 Z2929 57),Z3963⟩,⟨(R Z1014 u52 52),(R Z2194 u44 44),Z3278,Z4099⟩⟩,⟨⟨(R Z294 u69 69),(R Z1340 u92 92),Z2470,Z3639⟩,⟨Z560,Z1757,Z2791,Z3874⟩,⟨(R u96 Z813 96),(R u37 Z1972 37),(R u60 (R u57 Z2950 57) 60),Z3997⟩,⟨(R u85 Z1064 85),Z2267,Z3322,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1079 21),(R u37 Z2290 37),Z3328⟩,⟨(R Z323 u5 5),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2484,Z3656⟩,⟨Z582,Z1773,Z2796,Z3891⟩,⟨(R u96 Z820 96),(R u101 Z1996 101),(R u57 Z2955 57),Z4009⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4158,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),Z2348,Z3432⟩,⟨(R u65 Z440 65),(R u96 Z1529 96),Z2591,Z3718⟩,⟨(R Z617 u92 92),(R (R Z1839 u44 44) u52 52),Z2851,Z3926⟩,⟨Z925,Z2048,(R u121 Z3137 121),Z4037⟩⟩,⟨⟨Z158,Z1220,Z2395,Z3514⟩,⟨Z496,(R (R (R Z1575 u27 27) u32 32) u63 63),Z2676,Z3764⟩,⟨Z723,(R u37 Z1879 37),(R u57 Z2917 57),Z3947⟩,⟨(R u91 Z979 91),Z2135,Z3208,Z4084⟩⟩,⟨⟨Z188,Z1302,Z2438,Z3585⟩,⟨(R u91 Z544 91),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3827⟩,⟨Z781,(R u101 Z1934 101),(R u121 Z2939 121),Z3971⟩,⟨(R Z1036 u92 92),Z2209,(R u127 (R u96 Z3294 96) 127),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4137,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R u101 Z2307 101),Z3337⟩,⟨(R Z352 u69 69),(R u60 Z1414 60),(R u57 Z2490 57),Z3665⟩,⟨(R Z591 u44 44),Z1797,Z2802,Z3900⟩,⟨(R u21 (R u1 Z836 1) 21),Z2011,(R u121 Z2981 121),Z4021⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1167 85),Z2365,Z3437⟩,⟨(R u65 Z450 65),Z1536,(R Z2615 u52 52),Z3741⟩,⟨(R Z643 u5 5),Z1848,Z2874,Z3930⟩,⟨(R Z930 u81 81),Z2053,(R u121 Z3150 121),Z4041⟩⟩,⟨⟨Z175,(R u96 Z1226 96),(R u127 Z2411 127),Z3524⟩,⟨(R Z507 u106 106),(R u96 Z1648 96),Z2683,Z3782⟩,⟨Z747,(R u101 Z1891 101),(R u57 Z2922 57),Z3951⟩,⟨(R Z985 u81 81),(R Z2141 u44 44),(R u127 (R (R Z3259 u95 95) u123 123) 127),Z4088⟩⟩,⟨⟨Z262,Z1313,(R Z2457 u44 44),Z3606⟩,⟨(R u91 Z548 91),Z1726,Z2753,Z3831⟩,⟨Z790,(R u101 Z1940 101),(R u121 Z2943 121),Z3977⟩,⟨(R Z1041 u92 92),(R Z2219 u123 123),(R u96 Z3305 96),(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4144,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1110 85),(R u101 Z2320 101),Z3372⟩,⟨Z401,(R u85 Z1478 85),(R Z2563 u52 52),Z3691⟩,⟨Z598,Z1808,(R u127 Z2837 127),Z3909⟩,⟨Z883,Z2029,(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u188 188),Z4025⟩⟩,⟨⟨(R u65 Z118 65),Z1188,Z2375,Z3458⟩,⟨Z471,(R u96 Z1540 96),Z2627,Z3754⟩,⟨(R Z666 u69 69),Z1865,Z2892,Z3934⟩,⟨Z936,Z2060,Z3181,Z4045⟩⟩,⟨⟨Z179,(R u57 Z1254 57),(R u127 Z2418 127),Z3547⟩,⟨Z513,(R u96 (R (R Z1657 u92 92) u95 95) 96),Z2692,Z3789⟩,⟨Z754,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z3957⟩,⟨Z1001,Z2188,Z3264,Z4094⟩⟩,⟨⟨Z287,(R Z1337 u92 92),(R Z2461 u44 44),Z3620⟩,⟨Z556,Z1750,Z2776,Z3866⟩,⟨Z807,(R u37 Z1962 37),(R u60 (R u57 Z2947 57) 60),Z3990⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2254,Z3318,(R Z4120 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4150,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,Z2340,Z3385⟩,⟨(R u1 Z411 1),Z1519,Z2583,Z3712⟩,⟨Z613,Z1814,(R u127 Z2841 127),Z3919⟩,⟨Z921,Z2042,(R (R u60 (R (R Z3077 u44 44) u52 52) 60) u188 188),Z4029⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1213 96),(R Z2380 u106 106),Z3503⟩,⟨Z478,Z1544,(R Z2642 u123 123),Z3759⟩,⟨Z697,Z1869,Z2910,Z3940⟩,⟨Z969,(R u57 Z2074 57),Z3193,Z4080⟩⟩,⟨⟨Z183,(R u121 (R u91 Z1274 91) 121),(R u127 Z2427 127),Z3568⟩,⟨Z530,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3813⟩,⟨(R Z774 u95 95),(R u37 Z1910 37),(R u121 Z2931 121),Z3964⟩,⟨(R Z1015 u52 52),Z2197,(R u60 Z3281 60),Z4100⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2472,Z3641⟩,⟨Z565,(R Z1760 u106 106),Z2792,Z3875⟩,⟨(R u96 Z815 96),(R u101 Z1985 101),(R u57 Z2951 57),Z3999⟩,⟨(R u85 Z1066 85),(R (R Z2270 u106 106) u124 124),Z3323,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),(R u37 Z2291 37),Z3331⟩,⟨Z334,Z1408,Z2485,Z3658⟩,⟨(R Z587 u44 44),Z1785,Z2797,Z3895⟩,⟨(R u96 Z822 96),(R u101 Z1998 101),(R u57 Z2956 57),Z4013⟩⟩,⟨⟨⟨Z87,Z4159,Z87,Z87⟩,(R u85 Z1156 85),Z2354,Z3433⟩,⟨(R u65 Z441 65),(R u96 Z1530 96),Z2592,Z3721⟩,⟨Z619,(R (R Z1843 u44 44) u52 52),(R u127 Z2852 127),Z3927⟩,⟨Z927,Z2049,(R u121 Z3138 121),Z4038⟩⟩,⟨⟨Z159,(R u96 Z1222 96),Z2400,Z3515⟩,⟨Z497,(R (R (R Z1576 u27 27) u32 32) u63 63),Z2677,Z3776⟩,⟨Z724,(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57),Z3948⟩,⟨(R u91 Z980 91),(R Z2138 u44 44),Z3209,Z4085⟩⟩,⟨⟨Z189,Z1310,Z2449,Z3595⟩,⟨Z545,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z3828⟩,⟨Z784,(R u101 Z1936 101),(R u121 Z2940 121),Z3972⟩,⟨(R Z1037 u92 92),Z2211,(R u127 Z3298 127),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4139,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u101 Z2310 101),Z3339⟩,⟨Z363,(R (R Z1415 u27 27) u32 32),(R u121 Z2516 121),Z3666⟩,⟨Z592,Z1799,Z2803,Z3901⟩,⟨(R u21 (R u1 Z842 1) 21),Z2016,(R u60 (R u57 Z3001 57) 60),Z4022⟩⟩,⟨⟨Z113,(R u85 Z1168 85),Z2369,Z3439⟩,⟨Z459,(R u96 Z1537 96),(R Z2616 u52 52),Z3745⟩,⟨Z647,Z1850,(R Z2884 u52 52),Z3931⟩,⟨(R Z932 u81 81),Z2054,Z3158,Z4042⟩⟩,⟨⟨Z176,(R u96 Z1228 96),Z2413,Z3525⟩,⟨(R Z509 u106 106),(R u96 (R (R Z1653 u92 92) u95 95) 96),Z2685,Z3783⟩,⟨Z748,(R u101 Z1894 101),(R u57 Z2923 57),Z3952⟩,⟨Z989,Z2142,(R u127 (R (R Z3260 u95 95) u123 123) 127),Z4089⟩⟩,⟨⟨(R Z270 u5 5),Z1334,(R Z2458 u44 44),Z3609⟩,⟨(R u91 Z550 91),Z1729,Z2764,Z3833⟩,⟨Z792,(R u101 Z1941 101),(R u121 Z2944 121),Z3979⟩,⟨(R u21 Z1044 21),(R Z2220 u123 123),(R u96 Z3306 96),(R Z4116 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),Z2329,Z3375⟩,⟨Z402,(R u85 Z1482 85),(R Z2565 u52 52),Z3707⟩,⟨Z600,Z1809,Z2838,Z3914⟩,⟨Z898,Z2030,(R (R u60 (R Z3074 u52 52) 60) u188 188),Z4026⟩⟩,⟨⟨(R u65 Z126 65),Z1194,(R Z2376 u106 106),Z3460⟩,⟨Z472,(R u96 Z1541 96),Z2630,Z3755⟩,⟨(R Z669 u69 69),Z1866,Z2906,Z3935⟩,⟨(R Z957 u27 27),Z2061,Z3182,Z4046⟩⟩,⟨⟨Z180,(R u121 (R u91 Z1265 91) 121),(R u127 Z2420 127),Z3563⟩,⟨Z517,(R u96 (R Z1658 u92 92) 96),(R Z2694 u124 124),Z3791⟩,⟨Z757,(R u37 Z1906 37),(R u57 Z2927 57),Z3959⟩,⟨(R Z1011 u52 52),(R Z2191 u44 44),(R u60 Z3275 60),Z4095⟩⟩,⟨⟨Z288,(R Z1338 u92 92),Z2465,Z3633⟩,⟨(R u91 Z557 91),Z1751,Z2777,Z3868⟩,⟨(R u96 Z809 96),(R u37 Z1969 37),(R u60 (R u57 Z2948 57) 60),Z3993⟩,⟨(R u85 Z1060 85),Z2256,Z3319,(R Z4122 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4152,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),Z2341,Z3386⟩,⟨Z429,(R Z1522 u32 32),Z2588,Z3713⟩,⟨(R Z614 u92 92),Z1815,Z2842,Z3920⟩,⟨Z922,Z2043,(R (R u60 (R (R Z3078 u44 44) u52 52) 60) u188 188),Z4030⟩⟩,⟨⟨Z141,(R u96 Z1216 96),(R Z2381 u106 106),Z3505⟩,⟨Z486,Z1545,(R Z2644 u123 123),Z3760⟩,⟨Z710,Z1870,Z2911,Z3941⟩,⟨(R u91 Z970 91),(R u121 Z2102 121),Z3205,(R Z4081 u106 106)⟩⟩,⟨⟨Z185,(R u121 (R u91 Z1277 91) 121),(R u127 Z2428 127),Z3569⟩,⟨(R u91 Z541 91),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨(R Z775 u95 95),(R u37 Z1911 37),(R u121 Z2932 121),Z3967⟩,⟨Z1016,Z2198,(R (R Z3288 u32 32) u63 63),(R Z4103 u106 106)⟩⟩,⟨⟨Z305,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2474,Z3651⟩,⟨Z567,(R Z1762 u106 106),Z2793,Z3876⟩,⟨Z816,(R u101 Z1986 101),(R u57 Z2952 57),Z4001⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2273 u106 106) u124 124),Z3324,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),Z2299,Z3333⟩,⟨Z335,(R u60 Z1409 60),Z2486,Z3661⟩,⟨(R Z588 u44 44),Z1791,Z2798,Z3896⟩,⟨(R u96 Z823 96),(R u101 Z1999 101),(R u121 Z2977 121),Z4017⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4163,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1158 85),Z2358,Z3434⟩,⟨(R u65 Z443 65),Z1532,Z2593,Z3722⟩,⟨Z630,(R (R Z1844 u44 44) u52 52),Z2855,Z3928⟩,⟨Z928,Z2050,(R u127 (R u121 Z3143 121) 127),(R Z4039 u106 106)⟩⟩,⟨⟨Z160,(R u96 Z1223 96),(R Z2406 u63 63),Z3517⟩,⟨Z499,(R (R (R Z1578 u27 27) u32 32) u63 63),Z2679,Z3778⟩,⟨Z737,(R u101 Z1889 101),(R u57 Z2920 57),Z3949⟩,⟨Z981,(R Z2139 u44 44),Z3210,Z4086⟩⟩,⟨⟨Z258,Z1311,Z2451,Z3601⟩,⟨(R u91 Z546 91),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z3829⟩,⟨Z786,(R u101 Z1937 101),(R u121 Z2941 121),Z3974⟩,⟨(R Z1039 u92 92),Z2214,(R u127 (R u96 Z3299 96) 127),Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4141,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1108 85),(R u101 Z2311 101),Z3340⟩,⟨Z375,(R u21 Z1461 21),Z2541,Z3668⟩,⟨Z593,Z1800,Z2804,Z3904⟩,⟨(R u21 (R u1 Z847 1) 21),Z2020,(R u60 (R u57 Z3002 57) 60),(R Z4023 u106 106)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),Z2370,Z3445⟩,⟨Z460,(R u96 Z1538 96),(R Z2618 u52 52),Z3746⟩,⟨Z650,Z1854,(R Z2885 u52 52),Z3932⟩,⟨(R Z933 u81 81),Z2056,Z3161,Z4043⟩⟩,⟨⟨Z177,Z1231,(R u127 Z2414 127),Z3545⟩,⟨(R Z510 u106 106),(R u96 (R (R Z1654 u92 92) u95 95) 96),Z2686,Z3784⟩,⟨Z749,(R u101 Z1895 101),(R u57 Z2924 57),Z3954⟩,⟨Z990,(R Z2143 u44 44),(R u127 (R (R Z3262 u95 95) u123 123) 127),Z4090⟩⟩,⟨⟨(R Z272 u5 5),(R Z1335 u92 92),Z2459,Z3610⟩,⟨(R u91 Z554 91),Z1732,Z2765,Z3854⟩,⟨Z795,Z1957,(R (R u121 Z2945 121) u123 123),Z3981⟩,⟨(R u21 Z1046 21),(R Z2221 u123 123),(R u96 Z3310 96),(R Z4117 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4148,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),Z2330,Z3380⟩,⟨Z405,(R Z1496 u95 95),(R Z2567 u52 52),Z3708⟩,⟨Z602,Z1811,Z2839,Z3916⟩,⟨Z899,Z2031,(R (R u60 (R Z3075 u44 44) 60) u188 188),Z4027⟩⟩,⟨⟨(R u65 Z128 65),Z1201,(R Z2377 u106 106),Z3467⟩,⟨Z475,(R u96 Z1542 96),Z2639,Z3756⟩,⟨Z671,Z1867,Z2907,Z3936⟩,⟨(R Z962 u27 27),Z2064,Z3183,Z4048⟩⟩,⟨⟨Z181,(R u121 Z1268 121),(R u127 Z2424 127),Z3564⟩,⟨Z519,Z1659,(R Z2695 u124 124),Z3810⟩,⟨(R Z771 u95 95),(R u37 Z1908 37),(R u57 Z2928 57),Z3961⟩,⟨(R Z1013 u52 52),(R Z2193 u44 44),(R u60 Z3276 60),Z4096⟩⟩,⟨⟨Z292,Z1339,Z2468,Z3635⟩,⟨(R u91 Z558 91),Z1754,Z2790,Z3873⟩,⟨(R u96 Z811 96),(R u37 Z1971 37),(R u60 (R u57 Z2949 57) 60),(R Z3995 u106 106)⟩,⟨(R u85 Z1062 85),Z2258,Z3321,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4154,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),Z2342,Z3395⟩,⟨(R u65 Z434 65),(R Z1526 u32 32),Z2589,Z3715⟩,⟨(R Z615 u92 92),Z1817,(R u127 Z2849 127),Z3922⟩,⟨Z923,Z2044,Z3105,Z4032⟩⟩,⟨⟨Z149,(R u96 Z1217 96),Z2382,Z3509⟩,⟨Z488,Z1546,(R Z2646 u123 123),Z3761⟩,⟨Z718,(R u37 Z1873 37),(R u57 Z2914 57),Z3943⟩,⟨(R u91 Z971 91),(R u121 Z2106 121),Z3206,(R Z4082 u106 106)⟩⟩,⟨⟨Z186,Z1288,Z2430,Z3570⟩,⟨Z542,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z3817⟩,⟨Z777,(R u37 Z1913 37),(R u121 Z2933 121),Z3968⟩,⟨Z1019,Z2201,(R u127 Z3292 127),Z4104⟩⟩,⟨⟨Z309,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2475,Z3653⟩,⟨Z568,(R Z1763 u106 106),Z2794,Z3878⟩,⟨(R u96 Z817 96),(R u101 Z1987 101),(R u57 Z2953 57),Z4003⟩,⟨(R u21 Z1077 21),(R (R Z2275 u106 106) u124 124),Z3325,Z4129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
