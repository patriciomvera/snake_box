import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2713033 : Store4 := (node (node (node (node (node (lf 155653) (lf 846777897163456660) (lf 56631493189671) (lf 15771959336)) (node (lf 5570207763) (lf 4362592303) (lf 140203773452495) (lf 16644735096)) (node (lf 29139809902597) (lf 1695949) (lf 141304224555201) (lf 29139809902597)) (node (lf 4094042157) (lf 6376104027) (lf 3342667) (lf 4094042157))) (node (node (lf 1409392645) (lf 136902151184567) (lf 57731273498665) (lf 136351522422836)) (node (lf 188423) (lf 140200551833775) (lf 67076786634802) (lf 16107962464)) (node (lf 30239321546759) (lf 15906513101) (lf 3260685) (lf 30239321546759)) (node (lf 4228259887) (lf 139103322218709) (lf 3211631) (lf 4228259887))) (node (node (lf 11208417415) (lf 68723839311931) (lf 1925227) (lf 125357211287616)) (node (lf 180244) (lf 9445602264933327044768) (lf 8523833403) (lf 1966315)) (node (lf 1035927981531652230) (lf 16040845519) (lf 3326247) (lf 1035927981531652230)) (node (lf 35737416622097) (lf 69825498701903) (lf 98966515908636) (lf 35737416622097))) (node (node (lf 112710479126669) (lf 139100906021021) (lf 139104396091597) (lf 876611)) (node (lf 51678791516174) (lf 12027664488512300269574) (lf 69826371108926) (lf 51678791516174)) (node (lf 8560118009301034107016) (lf 52232641372183) (lf 3244351) (lf 8560118009301034107016)) (node (lf 106114751733905) (lf 53332690051153) (lf 15033172003) (lf 106114751733905)))) (node (node (node (lf 548871) (lf 34088551858198) (lf 4058752127208773959718) (lf 100067638165556)) (node (lf 1946329107) (lf 8523341883) (lf 9445818464107210014928) (lf 125358687682646)) (node (lf 55528894275589) (lf 1695939) (lf 3162371) (lf 55528894275589)) (node (lf 7315365933) (lf 1810525) (lf 3342673) (lf 7315365933))) (node (node (lf 11074084997) (lf 1116998273120780468) (lf 15638257893) (lf 14228570166)) (node (lf 5838659591) (lf 35738289143856) (lf 2039989) (lf 126459138850916)) (node (lf 56628540137479) (lf 8707854109071898083468) (lf 3178773) (lf 56628540137479)) (node (lf 7449468967) (lf 139103322218653) (lf 3252619) (lf 7449468967))) (node (node (lf 2751537159) (lf 35738221977629) (lf 1007723) (lf 136352327729216)) (node (lf 1269787) (lf 680003) (lf 68727731888189) (lf 16913358972)) (node (lf 26940786647049) (lf 53331750395921) (lf 3260715) (lf 26940786647049)) (node (lf 11215908654132681343016) (lf 6376087639) (lf 125354795368476) (lf 11215908654132681343016))) (node (node (lf 113261375774854) (lf 106115557073053) (lf 9298226494919463764140) (lf 16643981379)) (node (lf 106113677893777) (lf 15503777927) (lf 140754602934462) (lf 106113677893777)) (node (lf 385059) (lf 51682885550102) (lf 3195205) (lf 385059)) (node (lf 3959857203) (lf 6510313552) (lf 1966115) (lf 3959857203)))) (node (node (node (lf 1597573) (lf 855785096552431766) (lf 130857454854342) (lf 14228553780)) (node (lf 3556941829) (lf 8523341871) (lf 9445818464106941382832) (lf 16107880534)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 3252619) (lf 95119098552453)) (node (lf 12684992677) (lf 53332555702301) (lf 3277149) (lf 12684992677))) (node (node (lf 2617319431) (lf 4094124059) (lf 16712016103) (lf 15772074038)) (node (lf 5838659591) (lf 4362567728) (lf 1876181) (lf 138553766936676)) (node (lf 100617059377319) (lf 7449747535) (lf 3293467) (lf 100617059377319)) (node (lf 12819226791) (lf 139103053652125) (lf 9664225296) (lf 12819226791))) (node (node (lf 9740061023700435124228) (lf 68723839311901) (lf 68726792429645) (lf 1736899)) (node (lf 121506840682651) (lf 1459208065340948484) (lf 68727664771132) (lf 16913399932)) (node (lf 468400752277372936) (lf 132506252353741) (lf 3211569) (lf 468400752277372936)) (node (lf 132503030849705) (lf 140202833862871) (lf 139648446742556) (lf 132503030849705))) (node (node (lf 360314359609671688) (lf 9298010295745849426076) (lf 13503516619794991923246) (lf 17046683715)) (node (lf 123156108116112) (lf 1712327) (lf 141304359002337) (lf 123156108116112)) (node (lf 10994736881380318609442) (lf 15101255893) (lf 3162439) (lf 10994736881380318609442)) (node (lf 3959840787) (lf 59930162520101) (lf 98967321215016) (lf 3959840787)))) (node (node (node (lf 1089541) (lf 104465886920854) (lf 1071984270166769830) (lf 126455917625396)) (node (lf 1237015) (lf 106115691372719) (lf 1007667) (lf 125359358771296)) (node (lf 1026919682631049348) (lf 7315529805) (lf 3326211) (lf 1026919682631049348)) (node (lf 15906218125) (lf 139103322218715) (lf 3178861) (lf 15906218125))) (node (node (lf 4764917767) (lf 104466222637210) (lf 15638241449) (lf 12885450816)) (node (lf 118209782145159) (lf 141300197695665) (lf 8523849851) (lf 136354877866086)) (node (lf 127005875364007) (lf 5302181903) (lf 3309861) (lf 127005875364007)) (node (lf 16040452239) (lf 6510338139) (lf 15771762704) (lf 16040452239))) (node (node (lf 11342585993) (lf 95509714816837451367415836) (lf 13429788191944845393964) (lf 15033983072)) (node (lf 8117414155484147122316) (lf 8412670172895966150788) (lf 2089087) (lf 139654889193596)) (node (lf 101716168319113) (lf 6107619411) (lf 3162419) (lf 101716168319113)) (node (lf 97318390276241) (lf 1008928926708973774) (lf 12885426211) (lf 97318390276241))) (node (node (lf 1204243) (lf 69823350956091) (lf 132507192058031) (lf 15436775526)) (node (lf 811043) (lf 1044949476048404616) (lf 141304358904001) (lf 811043)) (node (lf 1925295) (lf 1843413) (lf 3195211) (lf 1925295)) (node (lf 32988906012708) (lf 486445941139210276) (lf 123156577386536) (lf 32988906012708))))) (node (node (node (node (lf 286725) (lf 1499191) (lf 61029808136231) (lf 136350717116456)) (node (lf 10134659219) (lf 69823350956079) (lf 9372022478413690945710) (lf 16913170556)) (node (lf 55528894308389) (lf 1679555) (lf 141303956250817) (lf 55528894308389)) (node (lf 7315267629) (lf 8255168603) (lf 3178833) (lf 7315267629))) (node (node (lf 2483200005) (lf 106115288703145) (lf 66527500754985) (lf 138550545711156)) (node (lf 450583) (lf 864796144299327662) (lf 2072825) (lf 136354475212896)) (node (lf 56628540153895) (lf 15906480325) (lf 3162383) (lf 56628540153895)) (node (lf 3288719375) (lf 123709890928797) (lf 3285391) (lf 3288719375))) (node (node (lf 13356032135) (lf 68723570860085) (lf 893035) (lf 12885778496)) (node (lf 1476558856) (lf 9445602263833815416992) (lf 2072701) (lf 16643981419)) (node (lf 1384489) (lf 16040714383) (lf 3162411) (lf 1384489)) (node (lf 35737416605737) (lf 6510338127) (lf 14228357148) (lf 35737416605737))) (node (node (lf 112710479093893) (lf 106115557138605) (lf 139104396091565) (lf 1925187)) (node (lf 51681207468054) (lf 12027736546106338197510) (lf 140203773386943) (lf 51681207468054)) (node (lf 385069) (lf 51682885648454) (lf 3277119) (lf 385069)) (node (lf 132504104607913) (lf 53332622934096) (lf 15301640227) (lf 132504104607913)))) (node (node (node (lf 548883) (lf 30239925518358) (lf 468430992672604198) (lf 105565196386356)) (node (lf 3556941843) (lf 4228309039) (lf 9445818464107210014896) (lf 126458199326806)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 3187075) (lf 88253503491431971867082756)) (node (lf 11879686309) (lf 68725987057755) (lf 3162451) (lf 11879686309))) (node (node (lf 11074117765) (lf 1116994424628740264) (lf 136905372803303) (lf 117659958689846)) (node (lf 5838921751) (lf 35738289143856) (lf 2072805) (lf 15301697636)) (node (lf 88858040197222780681601030) (lf 1695823) (lf 3277077) (lf 88858040197222780681601030)) (node (lf 7449600047) (lf 139103053717709) (lf 3187075) (lf 7449600047))) (node (node (lf 1140924421) (lf 68723839311925) (lf 1941739) (lf 138551351017536)) (node (lf 10404369013426366930962) (lf 811075) (lf 68726792364093) (lf 17046683755)) (node (lf 216195324652584968) (lf 1513254010252525584) (lf 3309867) (lf 216195324652584968)) (node (lf 11215841098488869093392) (lf 69825364418639) (lf 126454307012636) (lf 11215841098488869093392))) (node (node (lf 26939175854089) (lf 139101174472877) (lf 1957999) (lf 16644595832)) (node (lf 123705863938193) (lf 127008023109831) (lf 1153061708313116862) (lf 123705863938193)) (node (lf 483375) (lf 14967038151) (lf 3227973) (lf 483375)) (node (lf 3557187603) (lf 15101321377) (lf 16643981347) (lf 3557187603)))) (node (node (node (lf 1597575) (lf 104465954168998) (lf 130857454854310) (lf 117659824472116)) (node (lf 10182836931262867980292) (lf 96114251527134608856891438) (lf 9445818463007429755056) (lf 136353804124246)) (node (lf 99517145063557) (lf 1679437) (lf 3260675) (lf 99517145063557)) (node (lf 11611185293) (lf 68725987057693) (lf 3293533) (lf 11611185293))) (node (node (lf 4764803079) (lf 8254890043) (lf 15638257833) (lf 136351656640566)) (node (lf 5838921751) (lf 141300197744817) (lf 1876149) (lf 139653278580836)) (node (lf 100616656707719) (lf 5436465167) (lf 3178789) (lf 100616656707719)) (node (lf 11745419407) (lf 1826911) (lf 14228258832) (lf 11745419407))) (node (node (lf 11342520455) (lf 33538661785629) (lf 68726792429613) (lf 14362001475)) (node (lf 121506840682637) (lf 15369609413) (lf 563017030879117372) (lf 17047617662)) (node (lf 468400752277356552) (lf 16175079633) (lf 3244337) (lf 468400752277356552)) (node (lf 132504104607919) (lf 140202833862863) (lf 11274616867) (lf 132504104607919))) (node (node (lf 7674638247921714299016) (lf 1564735) (lf 13503584176538449985582) (lf 14363033686)) (node (lf 303139) (lf 1630345) (lf 141304359002305) (lf 303139)) (node (lf 1433773) (lf 1761493) (lf 3293511) (lf 1433773)) (node (lf 92484965266054652776169490) (lf 486445941139456068) (lf 11274838056) (lf 92484965266054652776169490)))) (node (node (node (lf 1409359877) (lf 106115288719541) (lf 130857387475110) (lf 12080472116)) (node (lf 188435) (lf 140200686117047) (lf 811091) (lf 126458870415456)) (node (lf 1368103) (lf 6241755205) (lf 3350935) (lf 1368103)) (node (lf 8707709976289488437388) (lf 139103053766869) (lf 3309933) (lf 8707709976289488437388))) (node (node (lf 4765048839) (lf 1548349) (lf 16712081641) (lf 14228652096)) (node (lf 117657878806662) (lf 9445602264933595545776) (lf 8389615707) (lf 138553901154406)) (node (lf 127005875298439) (lf 7449862223) (lf 3211559) (lf 127005875298439)) (node (lf 1450033) (lf 53332690001999) (lf 136349106503696) (lf 1450033))) (node (node (lf 9887797121271134789636) (lf 106115557187765) (lf 139104396091621) (lf 15301640259)) (node (lf 8117414157133615890572) (lf 1630279) (lf 69827176546398) (lf 8117414157133615890572)) (node (lf 8560118009301034123428) (lf 5839151123) (lf 3178813) (lf 8560118009301034123428)) (node (lf 132503030833321) (lf 1144037465621479630) (lf 548899) (lf 132503030833321))) (node (node (lf 1543675923) (lf 35738356211759) (lf 140203907735759) (lf 1736811)) (node (lf 1351717) (lf 876621) (lf 141304358772929) (lf 1351717)) (node (lf 128655344124076) (lf 2040021) (lf 3244363) (lf 128655344124076)) (node (lf 32988906012692) (lf 1062977070777794724) (lf 125355600674856) (lf 32988906012692))))) (node (node (node (node (lf 155655) (lf 34638307581975) (lf 495453140528414790) (lf 138549740404776)) (node (lf 10403111059) (lf 8523358271) (lf 132507192107217) (lf 17047388286)) (node (lf 55528088969221) (lf 1794253) (lf 141303419248833) (lf 55528088969221)) (node (lf 4094009381) (lf 14967070875) (lf 3211601) (lf 4094009381))) (node (node (lf 4630683653) (lf 136902151184565) (lf 66527500738601) (lf 139650057355316)) (node (lf 712727) (lf 1581121) (lf 2040037) (lf 138553498501216)) (node (lf 56627600613383) (lf 13758931085) (lf 3244303) (lf 56627600613383)) (node (lf 7449485359) (lf 139103322218701) (lf 3309935) (lf 7449485359))) (node (node (lf 1122313) (lf 68723570860061) (lf 909419) (lf 15772155968)) (node (lf 180232) (lf 565315) (lf 68727732019293) (lf 16644923512)) (node (lf 22542605918217) (lf 1712209) (lf 3195179) (lf 22542605918217)) (node (lf 35737416605713) (lf 8523620447) (lf 117658213859356) (lf 35737416605713))) (node (node (lf 5301739535) (lf 106115557138589) (lf 132507057627309) (lf 1597547)) (node (lf 51681207468046) (lf 15503843527) (lf 140754603065566) (lf 51681207468046)) (node (lf 368675) (lf 51682885648406) (lf 3350935) (lf 368675)) (node (lf 132504104607889) (lf 6510329948) (lf 15435874339) (lf 132504104607889)))) (node (node (node (lf 9518817198302440767492) (lf 34088551759894) (lf 128108608413863) (lf 12080144436)) (node (lf 1946329093) (lf 69823216672815) (lf 8892402629997261095088) (lf 14362173526)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 3195139) (lf 88255274378863047984037892)) (node (lf 12685025453) (lf 53332555816989) (lf 3277139) (lf 12685025453))) (node (node (lf 1006706695) (lf 1116998273120764072) (lf 16175145191) (lf 123157516910646)) (node (lf 5838659603) (lf 4362584124) (lf 2072789) (lf 15772450916)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 3244315) (lf 88859811084653856798556166)) (node (lf 11879702695) (lf 121510330736797) (lf 3219847) (lf 11879702695))) (node (node (lf 2751537157) (lf 35738221912093) (lf 1958123) (lf 139650862661696)) (node (lf 120409073885339) (lf 1614019) (lf 68727664902236) (lf 17047576702)) (node (lf 468400752277372964) (lf 16174948559) (lf 3326251) (lf 468400752277372964)) (node (lf 11215908654132681342992) (lf 8523604055) (lf 136349911810076) (lf 11215908654132681342992))) (node (node (lf 44531361898505) (lf 139101174472861) (lf 69826438291535) (lf 16912449603)) (node (lf 123708011454621) (lf 127008023044231) (lf 140203706269886) (lf 123708011454621)) (node (lf 876591) (lf 122609976533143) (lf 3293509) (lf 876591)) (node (lf 3959873587) (lf 9445746397716005126304) (lf 16912449571) (lf 3959873587)))) (node (node (node (lf 1597587) (lf 104465954168982) (lf 1071984270166769830) (lf 123157382692916)) (node (lf 117108525670547) (lf 106115691405495) (lf 1007715) (lf 138552827412566)) (node (lf 810742502202318980) (lf 5436448837) (lf 3285391) (lf 810742502202318980)) (node (lf 15906218149) (lf 12839366271999406604316) (lf 3342685) (lf 15906218149))) (node (node (lf 1543626759) (lf 8254906427) (lf 16175145189) (lf 138550679928886)) (node (lf 47832446984199) (lf 106115557171377) (lf 1745077) (lf 15435915366)) (node (lf 127005875314855) (lf 6375989319) (lf 3195173) (lf 127005875314855)) (node (lf 16040452263) (lf 53332690034775) (lf 117657408552976) (lf 16040452263))) (node (node (lf 9731907717) (lf 68723570810925) (lf 68726792233005) (lf 14362894422)) (node (lf 8117288054694580748428) (lf 13758931077) (lf 68726725247036) (lf 138555109113976)) (node (lf 97318121824421) (lf 16174948497) (lf 3260721) (lf 97318121824421)) (node (lf 132503030849681) (lf 140202699612375) (lf 12080021539) (lf 132503030849681))) (node (node (lf 7674638256168252850312) (lf 35738356244535) (lf 140203907735783) (lf 15034122336)) (node (lf 319523) (lf 1908945) (lf 141304358969585) (lf 319523)) (node (lf 1532077) (lf 1843415) (lf 3342663) (lf 1532077)) (node (lf 1482805) (lf 486445941139456036) (lf 14228455464) (lf 1482805)))) (node (node (node (lf 2483101701) (lf 101717107974313) (lf 1908841) (lf 15772057652)) (node (lf 3691175955) (lf 140200686117039) (lf 811059) (lf 15033262176)) (node (lf 30239724216359) (lf 7315497029) (lf 3178761) (lf 30239724216359)) (node (lf 1433647) (lf 121510733455517) (lf 3342701) (lf 1433647))) (node (node (lf 10134560903) (lf 35738222026805) (lf 136905372803241) (lf 117660629778496)) (node (lf 1543675913) (lf 9445602264933595545760) (lf 8389615675) (lf 139653412798566)) (node (lf 819750800968704134) (lf 16040730831) (lf 3227943) (lf 819750800968704134)) (node (lf 35737416622121) (lf 69825498701911) (lf 138548129792016) (lf 35737416622121))) (node (node (lf 86321394720901) (lf 106115557187741) (lf 132507057823949) (lf 15302418532)) (node (lf 6375858199) (lf 56630687948871) (lf 69827176546366) (lf 6375858199)) (node (lf 8560081976655523119240) (lf 12470404365078690807826) (lf 3277117) (lf 8560081976655523119240)) (node (lf 132504104607917) (lf 1144036915530088654) (lf 1736739) (lf 132504104607917))) (node (node (lf 1812111379) (lf 4362592311) (lf 140203907735727) (lf 1925332)) (node (lf 29140078370853) (lf 876623) (lf 141304224686305) (lf 29140078370853)) (node (lf 1417261) (lf 2040033) (lf 3260747) (lf 1417261)) (node (lf 29140413874196) (lf 1892455) (lf 126455112319016) (lf 29140413874196))))) (node (node (node (node (lf 286727) (lf 34088551858214) (lf 495453140528414758) (lf 139649252048936)) (node (lf 1220629) (lf 4228341815) (lf 132507192107185) (lf 123159664394326)) (node (lf 55528894341157) (lf 1925325) (lf 9482770506747171569856) (lf 55528894341157)) (node (lf 7315234853) (lf 122060556427418) (lf 3293521) (lf 7315234853))) (node (node (lf 4630814725) (lf 136902151184553) (lf 132506789404901) (lf 12214362166)) (node (lf 3691175943) (lf 35738356260913) (lf 2040021) (lf 139653010145376)) (node (lf 56628540203047) (lf 15906480269) (lf 3260687) (lf 56628540203047)) (node (lf 4228243495) (lf 123709890863261) (lf 3342703) (lf 4228243495))) (node (node (lf 1140924423) (lf 35738221977645) (lf 876643) (lf 16107700288)) (node (lf 163848) (lf 581699) (lf 68727732019261) (lf 16912449643)) (node (lf 26940786663433) (lf 53331750412305) (lf 3244331) (lf 26940786663433)) (node (lf 35737416572945) (lf 69825364451415) (lf 123155772080156) (lf 35737416572945))) (node (node (lf 9961593105863934074886) (lf 139101174472885) (lf 8855504637150434525356) (lf 1966147)) (node (lf 51681207435278) (lf 15503909063) (lf 140754603065534) (lf 51681207435278)) (node (lf 483373) (lf 47834259308566) (lf 3178821) (lf 483373)) (node (lf 3691421747) (lf 6510329936) (lf 876579) (lf 3691421747)))) (node (node (node (lf 1106053) (lf 101717107859607) (lf 131407143297191) (lf 13087703092)) (node (lf 3557007381) (lf 8523341879) (lf 9445818464107209818288) (lf 15772336214)) (node (lf 99517413531813) (lf 1925339) (lf 3227907) (lf 99517413531813)) (node (lf 15906250925) (lf 68725987057741) (lf 3178845) (lf 15906250925))) (node (node (lf 1543577607) (lf 4228358203) (lf 132506789404841) (lf 12214689846)) (node (lf 47832446984211) (lf 4362584112) (lf 2072757) (lf 136354743648356)) (node (lf 88859811120685952352403462) (lf 6376005711) (lf 3277083) (lf 88859811120685952352403462)) (node (lf 12819243183) (lf 139103053717661) (lf 98965710602256) (lf 12819243183))) (node (node (lf 2751602697) (lf 68723839311917) (lf 1941613) (lf 1736771)) (node (lf 1286173) (lf 1630403) (lf 68727664902204) (lf 16644964472)) (node (lf 468396903785332744) (lf 16174948557) (lf 3178801) (lf 468396903785332744)) (node (lf 106114751783081) (lf 140202833862875) (lf 138548935098396) (lf 106114751783081))) (node (node (lf 360297316978098184) (lf 139100905906333) (lf 69826438291503) (lf 16913031292)) (node (lf 123708011454609) (lf 8486466157489704943750) (lf 141304359002353) (lf 123708011454609)) (node (lf 876603) (lf 122060220711062) (lf 3342661) (lf 876603)) (node (lf 3691405331) (lf 6913040483) (lf 17046683683) (lf 3691405331)))) (node (node (node (lf 106662426886276) (lf 101167352037526) (lf 127558852591782) (lf 125356405981236)) (node (lf 99516339626117) (lf 140200686117051) (lf 1007699) (lf 139652339056726)) (node (lf 1026919682362613892) (lf 6241787981) (lf 3293443) (lf 1026919682362613892)) (node (lf 15906349229) (lf 12839492372788972978204) (lf 3318163) (lf 15906349229))) (node (node (lf 2617434119) (lf 12819341499) (lf 132506789388457) (lf 139650191573046)) (node (lf 118209782145171) (lf 106115557105825) (lf 2039929) (lf 15772467302)) (node (lf 100617059360903) (lf 7449731143) (lf 3227941) (lf 100617059360903)) (node (lf 16040583343) (lf 69825498701915) (lf 123154966773776) (lf 16040583343))) (node (node (lf 11342520453) (lf 68723570810909) (lf 13429720636300764741676) (lf 15033172035)) (node (lf 8117414157133615939732) (lf 15369674949) (lf 1153060608667254972) (lf 139654620758136)) (node (lf 101716705222821) (lf 132506252353681) (lf 3309873) (lf 101716705222821)) (node (lf 106114751766697) (lf 140202699579599) (lf 12214255651) (lf 106114751766697))) (node (node (lf 7674638256168252833928) (lf 4362592315) (lf 132507192058063) (lf 15302557796)) (node (lf 417827) (lf 1712265) (lf 141304358904033) (lf 417827)) (node (lf 1532079) (lf 2040023) (lf 3162443) (lf 1532079)) (node (lf 33538661720085) (lf 468429893160960036) (lf 117659019165736) (lf 33538661720085)))) (node (node (node (lf 4630585349) (lf 106115288719529) (lf 66527500755045) (lf 16107601972)) (node (lf 5838659603) (lf 140200551866551) (lf 679987) (lf 15772418144)) (node (lf 56628003282983) (lf 7315628109) (lf 3227913) (lf 56628003282983)) (node (lf 3288719399) (lf 139103053766813) (lf 3162479) (lf 3288719399))) (node (node (lf 10134610055) (lf 35738222026781) (lf 16175145129) (lf 123158187999296)) (node (lf 1476558856) (lf 9445602264933595480224) (lf 8523833435) (lf 1966187)) (node (lf 1035923583082487942) (lf 14966972615) (lf 3309863) (lf 1035923583082487942)) (node (lf 26941189333009) (lf 6510338135) (lf 92369446043676) (lf 26941189333009))) (node (node (lf 95118293082253) (lf 139101174472891) (lf 132507057823917) (lf 15435874371)) (node (lf 34086605471758) (lf 56630687883271) (lf 69827176415294) (lf 34086605471758)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3211583) (lf 8560118009301034123400)) (node (lf 132503030833297) (lf 1843297) (lf 14362001443) (lf 132503030833297))) (node (node (lf 3422724115) (lf 69823350956087) (lf 132507191861423) (lf 1966292)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 141304224686273) (lf 55528357437477)) (node (lf 3288703013) (lf 136354475983060) (lf 3293515) (lf 3288703013)) (node (lf 32988905898004) (lf 57731273252903) (lf 11275165736) (lf 32988905898004))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x80236dc27d0559 0x137a04bc0970226 0x1b7614781138972 0x1b7e14b829d02f5) (w 0xda2370c49709bd 0x127410546e3877e 0xf1436e46e58816 0x1b9e1c783e48dbb)) (q (w 0xd92374c4990411 0x79c10446eb893e 0x1342377c0b30ddb 0x23c0fd46f18972) (w 0x1b8e05286e28de7 0x19fc341845b0ced 0x1bde1f784048deb 0x15e237cc37b0c21))) (q (q (w 0x125c26d46fb8b5a 0x145628a85268dfb 0x5ea293c41f0d31 0x1b7c34241d783ae) (w 0x79c0fe46ff8cfa 0x1c0e25686808e03 0x12b437a47058946 0x12b4308470789ae)) (q (w 0x15fa385c4af0e13 0x5c417f854b0b2e 0x4ce09982168e1b 0x1532387c1e30575) (w 0xfda2a6c1710a36 0x9cc1574711893a 0x19ae33580168e27 0xec438ac46109ad)))) (q (q (q (w 0x1c5e09a84188763 0x5ea108c1310421 0x78c0b04719853e 0x1c7622784d68e37) (w 0x5c225fc4bf09bd 0x4d410b454b8a96 0x1c860f182c08e3f 0x122a391c6e106c9)) (q (w 0x1c9621f8161032a 0x1c9e21f81e302bd 0x19fa394c4a70ce5 0x1682395c68509ea) (w 0x1bee23882ff0df6 0x143a396c285055d 0x342a3872f8b52 0x34397857a8e63))) (q (q (w 0x79c0fc472f85fe 0x1cd624a83f48e67 0x81a39bc3bd06c5 0x9bc0bd473983ce) (w 0x146c28c426184c2 0x146e081814c8a33 0xaf239dc27f0e71 0x63c244473d852a)) (q (w 0xdac272418f8922 0x1cfe12582ac86d7 0x19fc244818f08d1 0xc3c25384a505e2) (w 0x139419f83d9060a 0xbc4248867e831f 0xf7c0c7474186f6 0x103c206835f0986))))) (q (q (q (q (w 0x63c1b58728831f 0x92c158418f881e 0xef4055836886d7 0x1d1605280c48e87) (w 0x92c3a081bb0561 0x1d261bd86848e8f 0x1d1a3a5c08701b1 0x18a23a3c40f081a)) (q (w 0x16ca3a6c1350dba 0x52c33f804f03ca 0x17d408d81bb0206 0x18ec207874d0e82) (w 0x184425286770e8e 0x1a1420684a70952 0x320a5c18f094e 0x11a20c7c5110a1e))) (q (q (w 0x103624584910642 0x169a207c04f0189 0xc74266450f8a9a 0x1cc639881708a23) (w 0xfca2a3c54702e1 0x15ec17f4741892a 0x1d1e12d817a8af7 0x137a3a6c0a30419)) (q (w 0x1424006474f8932 0xa6c27345098a16 0x1d4604c83688a17 0x3123a9c04f0b69) (w 0x9e42874755814e 0x136c26f81ab08e2 0x1d5e0f3820a8a1f 0x1d661b3849f0415)))) (q (q (q (w 0x1caa3adc2e70ce5 0x244063472b8e86 0x143c19883e68ebb 0xff426d836b0386) (w 0x140c31d867b0bba 0x19fc27a86850972 0x19fc27a8685077a 0x1cac31481350bea)) (q (w 0x52c254861105b6 0x52e3ad84a30d06 0x52a27ac49909a1 0x161c1a5414b86f6) (w 0x98c3a3450f8b2e 0xdec1be86748e57 0xac23adc14b0e8f 0xa1426f475f84a2))) (q (q (w 0x12741fa4761879a 0xc84245476383fa 0x126c20243218922 0x12a4308476586ce) (w 0x9a40bd44a9894e 0x16b42b4476784ba 0x1c323b4c5850ad3 0xb023b5c46d08de)) (q (w 0xa643b3476d83a6 0x1cf23b7c2c10586 0x7740e9817b0ece 0x7740bd473d8ede) (w 0xaf416182950532 0x1dce09c82128ee3 0x12423bac29b0425 0x323bbc43506a6)))))) (q (q (q (q (q (w 0x74c39545198a32 0xb0414c872a8ef3 0x12d433e477b8586 0xa8615087188efb) (w 0x85238cc3ef080d 0xfbc205477f8542 0x1d8625c87608f03 0x1a023c1c29b0429)) (q (w 0x97c0bd478586f2 0x5dc138478784d6 0x12e426e427182e6 0x1dec3bc87708f13) (w 0x98c0ee82c28ef3 0x1e2e1e681128ef7 0xbba241c44d0905 0xb3416c42cf859e))) (q (q (w 0xb662258466859b 0x1e0a177c44b08d1 0x110c22c44678436 0x115e221845688b3) (w 0x4ba095c0f50255 0x3d4096412f81ea 0x7ce07b81f2825b 0xb821aec2c906b9)) (q (w 0xb1c17142e1858e 0x42e079810a85c7 0xb42234c44508e5 0x111423842d1858a) (w 0x436079810c88e3 0x1c1a239c1db0e49 0xe4c1f247078986 0x1dae222876a8e4b)))) (q (q (q (w 0x3228bc5170019 0x144c006450d8a1a 0x144e2a18170801b 0x5c22a1c54502e1) (w 0x15640f941718a92 0x15162bb82fe83e7 0xbfa2a4c57905fd 0x15fc17f45598afa)) (q (w 0xbfe2c082fe8aef 0xd722bcc58d06b9 0x16ac291435d8b16 0x15c62d585708a47) (w 0x144a2bec5ab0b3d 0x16ac0f945138b56 0x15162d5854483e7 0x14d21aec5ab06b9))) (q (q (w 0x16b428645358b5a 0x150e2d685428a1b 0x147a2a4c5ad0a91 0x16a429b451f8b52) (w 0x14f62d4853c8a6f 0x14822b5c5a90ad5 0x168c2aa45218b46 0x362d1800c8aab)) (q (w 0x15620b8c5a302e1 0x165c29845598b46 0x15b62cb856c8a63 0x161a2b9c5970ae5) (w 0x165c2c9457f8b2e 0x145e2cb85168b03 0x15022bbc5970aed 0xc2400b45418aca))))) (q (q (q (q (w 0x159633280168613 0x5a181c303002d 0x197400b430d861a 0x162e32880168b0f) (w 0x5a2c6c66f002d 0x196400b45938caa 0x5e30780168b2f 0xc4200ac0150621)) (q (w 0x4c18840118022 0xc4608187628027 0x7e22cfc27d0ddd 0x1cc22d1c1030e22) (w 0x4042d4c1eb03d2 0x19aa2d5c1ff03f6 0x1b140088013002a 0x9f405982088b5b))) (q (q (w 0x194609a84168c1f 0x195622e83510911 0xab232cc1e703f5 0x924158465d850a) (w 0x60c18e870c8ccb 0x19be1fa83f70886 0x139427481b70545 0x92c12885c08547)) (q (w 0x1c4614c82c08b83 0x47e08f81250e61 0x12fa3b1c09d031d 0x23406344bf876e) (w 0x1e361dc83e48f07 0x1e3e23583b309c9 0x1e4607a80f30299 0x1e4e04e81ef0411)))) (q (q (q (w 0x15723cac09b0181 0x14aa0b8c25902e2 0x414168455d801a 0x145a3cbc3f307ea) (w 0x126410347998112 0x1e76090820a8f37 0x17602e805500ed 0x137a3cfc21b0429)) (q (w 0x28406247a18512 0xfd42f147a38092 0x1d8a3d2c0f301f2 0x28c1044763814e) (w 0x1ea61f7812e8f4f 0xb423d5c4490999 0x1eb60a983f9009a 0x9143d7c4bd09a1))) (q (q (w 0x6840d284dc848b 0x6840d284e08f63 0x1ed6235848e8f67 0x53a397c0a10e5d) (w 0x1ede02480c5006e 0x170a3dcc3730c75 0x1e6c3d847bb86e6 0x136a3cdc1a1033e)) (q (w 0x144c2a747bd88e2 0x941fc47bf839a 0xd2c2a285828f83 0x1f1635f86670f87) (w 0x15a42a482cb0f2d 0x11623cbc34b0b0a 0xdcc34247c78306 0x1f2e1b986288f93))))))) (q (q (q (q (q (q (w 0x1f3616885190add 0x1ee23e7c2c5004a 0x13bc27247d1838e 0x3140a3820a8fa7) (w 0x9601280c68fab 0x13a23ebc44707e9 0x11c426e47d989de 0x1f761b986828fb7)) (q (w 0x13e43efc29b09d1 0x1f8e24e840a8fc3 0x8323f2c4af0fb9 0x1eaa3f3c1a1033e) (w 0x3cc0a747ab8886 0x60426a47e981ea 0x1eba3f6c4530fd7 0x11441a547ef8482))) (q (q (w 0x155c25e857f099a 0x1fb43d581cd0f7e 0x123a2bfc3e9065e 0x13e432f844f08ea) (w 0x18e4338840907e6 0xb1c16282cb0cce 0x1eac1dc87c28813 0xfa41a28409065e)) (q (w 0xc543a084cc8cbf 0x67c32f474188a2 0x1d040dd857f034a 0x15b42ab457f87d2) (w 0x5a41fb81cd05a2 0x15fc00180f301f2 0x15fe1f487410fda 0xcbc3d5850f0a95)))) (q (q (q (w 0x143e3f783e90e82 0xb4432fc7690695 0xc07980f907ee 0x1fb42bf81bd0a1e) (w 0x15fe1f48741065e 0x24a1f8c3f10941 0x1ea41fb455d8aba 0x1cbc29f8105029e)) (q (w 0x189a3b4c7e90aee 0x1da43d4c67108ce 0xee405180a10f9e 0x1fa404c807b0fa2) (w 0x13c0df80c7018a 0xcbc1e287410afe 0xf943f287ab07d2 0xe601c840a8aff))) (q (q (w 0x6960d2819f0e31 0x10123b4c3ef07e9 0x9219dc3350676 0xdc01c4025809a) (w 0x1f4618a82d08073 0xfca3f4c4750921 0x32c07247ed87de 0x1f0608287c08fe3)) (q (w 0x19a3f9c5510399 0x59c14980e70666 0x15842928553039a 0x7340b382928a4b) (w 0x148c28a854f0ac6 0x38c070833300ce 0x134292818f00fa 0x19e3d180c50182))))) (q (q (q (q (w 0xfe228ac29b0575 0x1f6a291c31b063e 0x1c342a482790b42 0xfd43b48495088e) (w 0x15342ce45258a46 0x136a2b0c4430f8e 0x1a0a2b1c449088a 0x13cc32347c7896a)) (q (w 0x13fc369464789de 0x1572323c6470c9a 0x13e436c464d8142 0x191e32386d10c96) (w 0xfda369c4af0f8d 0x30424e81ef0f9e 0x1f5629187b70faa 0xb9c20847f58146))) (q (q (w 0x1fe623a842d0fef 0x3923fdc3ef0071 0x151c13b82ad0462 0x26c3fec7a3031e) (w 0xf841a387bc8fff 0x155402d81cd00de 0x14a4295857d0a42 0x157404980350ff6)) (q (w 0x41406280c700f6 0xe4c1c7817f0292 0x44a01ac4b90f62 0x15242a183c10512) (w 0x60c1f7812f0a76 0x943e083f70886 0x314063807b0aba 0x1edc25c87b1029e)))) (q (q (q (w 0xb4422983f880b7 0xf862a78567039a 0xf041f3833109b5 0x14ae22187d68a43) (w 0x15562298181099d 0x16c09182050fb5 0x734027814f018a 0x15142a4854f0b42)) (q (w 0x7d401a852b0a42 0x1ec41c9838b071e 0x128201ac4b90aaa 0x15140b7844703e6) (w 0x24c053852906ba 0x314063807b0aba 0xab202dc149020a 0x1c34265809384f2))) (q (q (w 0x148402d852b0a4a 0xe2c1c781f5006a 0x12e42aa87b10726 0x16e1b9864e806b) (w 0xfc2053c4b50bb9 0x1ec32641f3898a 0x52408280c5018e 0xe4c02d80a703ea)) (q (w 0xfc603d855c86bb 0x1ff4262c33307cd 0x149628c82ff0786 0x1492294c3730cf1) (w 0x16c1c5838f0136 0x14963db852b014e 0xab429d82770a85 0xfe41f784cb025e)))))) (q (q (q (q (q (w 0x134012814f07ee 0x1edc05385250a56 0x90413b82ac8a4b 0xf9c19980e08aab) (w 0x3862aa870d0786 0x304026855d00fa 0xe3c0fa8525018a 0xe4c053805b0716)) (q (w 0x81a292c7b70a56 0x152c0a3849d04ea 0x1f3428b80c707ee 0x70c0de852b07e2) (w 0x132c156457d813a 0x940a783f9040a 0x14943ea857d009a 0x7d40de81c30f6e))) (q (q (w 0xe4c02d80a7071e 0x8162bf87e506ba 0x684292c1a30fe1 0xbfc1f083c302d6) (w 0x3428c85090a5e 0x3629580a70136 0x4bc0e6853d0aa5 0xfe40cf83ef0306)) (q (w 0x134012814f07ee 0x194037400d801a 0x4bc29d8549068e 0x8401283f707de) (w 0x53c063807b0aba 0x7d4006804f037e 0xf9a006c52b014e 0xf842a283c300ce)))) (q (q (q (w 0x314027804d0a56 0x6840d180de8043 0x1342ae807d0042 0x1edc00680c50182) (w 0x1fd2006c0a703ea 0xd74102800d014e 0xe4c02d80a7006a 0x15fc3f2838f0716)) (q (w 0x861b98676801b 0x1243aa400d801a 0x540098586804b 0x60c3f540358022) (w 0x1eb408287fe80cb 0x159c06e83e70666 0x8bc3c8870d0a26 0xabc14082b1055e))) (q (q (w 0x1f414080e080cf 0x30402680490aba 0x1e440fa8067018a 0x19e158824f055e) (w 0x132c03384b50cf5 0xac41c7838b0726 0x4bc2a0856e80cf 0x54a037c7690f5a)) (q (w 0x19a070c105009a 0x2243ca406780b6 0x152c2ad851704b2 0x148c037416b8a26) (w 0x5ac07f8189029a 0xabc11787910f46 0x19ea037c0e10562 0xa0415740ff86e6))))) (q (q (q (q (w 0x5ac02d806e82d7 0x9f40fa806701fe 0xfc2033c00d055e 0x54406280c7006e) (w 0x12d42e1406f8f22 0x3ec1008265033f 0x46c060814d010e 0x86c3cf82130132)) (q (w 0x1f241e281128347 0x1f2c0d182730536 0x3436983930f72 0xc9416641a380ce) (w 0xb9c06d805d05f2 0x3a41aa81e5085a 0xdcc33f85b30cf2 0x15740f7820b0246))) (q (q (w 0x940fa80c1010e 0x1e443dd80a304ca 0x1bc3dc804f008a 0xe240fa80e100b6) (w 0x340d186d30726 0x5ac287405b80ce 0x1e5c2a284530c72 0x13c1a585830772)) (q (w 0xf94197800d0f22 0x16c1f487410f56 0x1cbc157863880bb 0x31c03d83b901ba) (w 0xcbc0708791018a 0xfa43a087ab07ca 0x17602d800d00ba 0x19e3e883150cbd)))) (q (q (q (w 0x102202ec05d0da5 0x79427c81450f6a 0xb2c2d8867107ee 0x1f142c2844f0a92) (w 0x13c033834b0f2e 0x1cba033c2a5068a 0x26404d80a30f52 0xf141dc8067018a)) (q (w 0x3843c887ab0e82 0x19e1f483e5065e 0x1be221844707e5 0x1f9206ec0a30415) (w 0x16c006805d00ce 0x16e23d84e4801b 0x115a006c00d0041 0x11c202ec5770b36))) (q (q (w 0x109401040678b4e 0x904049400d801a 0x6f40e1854a8127 0x68e14182ae81c3) (w 0x104a0dfc3c507c9 0x19ca0e6c4790272 0x164a006c00d096a 0x1a3c00a80110026)) (q (w 0x9661b98680840b 0x3600682cd8d26 0xc5627c86df09d1 0x13e40ee86df09cd) (w 0x10b423a8320864b 0xd7627c8475064a 0x15ea1dcc57505c1 0x10621dbc3c1076e)))))))) (q (q (q (q (q (q (q (w 0x1d321f0c47705ca 0xd241f443f184fa 0x7740e9817a8693 0x10260f282c287f3) (w 0x32287c4b909b5 0x1ca4006452b86ee 0x7040b5400d8a56 0x14ae0d282ae82d7)) (q (w 0xf9a03ec07d0195 0xec170433b8676 0x9ec09382068a5f 0x1d8c094820a840f) (w 0x15062a585470a2e 0x154e198832d0809 0x6ec0af433b8676 0x7160e282b08ab7))) (q (q (w 0x42a2bec1310425 0x1d6c209457f830e 0x92c26745838822 0x161e19f82ce8b0b) (w 0x97c3c383f90e21 0x11d419245b18ee2 0x18e622e8492864b 0x139a326c3c50e49)) (q (w 0x13fc2d844f389e6 0x1dec36f82bc8b63 0x10440a584128cbf 0x1cbe1df83e68297) (w 0x4fa3aac345091d 0x6b409f475b8082 0x1e561a984928ee3 0x1e5e1c583b507c9)))) (q (q (q (w 0x19612780650561 0xb1c3d1c0ab06cd 0x23c06047a98592 0x1ed61df83e48f5b) (w 0x1ede32783730ca5 0xb9420847b98f52 0x1ef621283f68f77 0x1cda3e0c47509c9)) (q (w 0x13aa3e2c2c9058e 0x1ef23e5c47b07a6 0xb2e16582c50206 0xfea3dec26d09ad) (w 0xb1c1b342d785ae 0x79c3d347cd8592 0x1f560e382ae8fa3 0x123a3ebc28f0fa1))) (q (q (w 0xb9c20c47db835e 0x1fae12581f88fcb 0x189a3f8c06100ed 0xd3424846278f72) (w 0x1fd60f386f28f73 0xd8a3fec1a908d1 0xd8e16482c7077e 0x4ba02dc3d300b5)) (q (w 0x64c08a47ff8a7a 0x194c05283669003 0x193c1b982c9058e 0x2016375820a9007) (w 0x4c00880150b15 0x18406a48078cfa 0x73c0eb4061874e 0xc7c1c082fe81ab))))) (q (q (q (q (w 0x106623a841883af 0x101420581a90255 0x9b427f84d69013 0x203615084e69017) (w 0x2ac407c6eb0411 0x16a62d481fa9023 0x9540fc818709a9 0x205619682e29027)) (q (w 0x205e07980f70fd5 0x20661e682850e45 0x17a22bec2990af9 0xd64170481b886a) (w 0x101c205846d0a8a 0x159c21685710bca 0xfdc22882d10bd2 0x206c25085e30f4a))) (q (q (w 0x1c00180f701ea 0x179c2ed80f901e6 0x4ca003c4b9083a 0x29440c40b98172) (w 0x15c637e83648267 0x177e2ef83730bb9 0x82a37ec04f018d 0x11d427348198156)) (q (w 0x15e62ac85789037 0x11ac40ec3b309d5 0x12e41de84da903f 0x13e423a840c9043) (w 0x1cac36f876c9047 0xb4232fc65f0ef6 0xc1fb83f508a2 0x1c82001c0f901e6)))) (q (q (q (w 0x205c2ea47218536 0x6ec3c8476d814e 0x10fc27c85d30576 0x1c2f7829b0bd2) (w 0x8ec3b685d9083a 0x3cc05385d503f2 0x12c42f1400781ee 0x17742b480030bdf)) (q (w 0x17841dd83e48ad3 0x132c2b3854506f2 0x178c3d284510006 0xd642f385db0962) (w 0x3dc0fc80f90942 0x177405385d501e6 0x194417987268007 0x10942f285d3026a))) (q (q (w 0xc25885e3083e 0x17ac003876d0bb2 0xe2f485dd06f6 0x1fca003c4250bdd) (w 0x1e440b481650ad2 0x17ac003814f009e 0x3cc07a85dd0442 0x1764001821f0ba6)) (q (w 0x20642eb40038eda 0xe07b80f50006 0x17840fc84c90f69 0x175407980f706f2) (w 0x11ec3dc4007814e 0x17740038002814f 0x1e23a85828007 0xb62079c23b0e39)))))) (q (q (q (q (q (w 0x1e1a07ac3270332 0xc5c1cb40f788fa 0x5961a283e681f3 0xc2f684ad0bb9) (w 0x1e21580068007 0x122c249833d0905 0xb6623184d682d3 0x177a19ec26d0761)) (q (w 0x13bc40d40038006 0xcf627f833c8993 0x1c62265c41f0f01 0x107c3fd4569883e) (w 0x18607580608b07 0x1da2075c44303ad 0x86c3bc41d7883e 0x175627c865e8ba7))) (q (q (w 0x1d021aec30706b9 0x109435445d7862e 0x14c33545d98846 0x40c1fb45db8c06) (w 0x2343cc45dd87de 0x107c2ee45df8006 0x135c07a80da8bc3 0x1ec01c873081eb)) (q (w 0x7f40fc81a1045e 0x79c39c820b029a 0x7e201cc0030246 0x79c01c814d0302) (w 0x6c0fe40398246 0x80c31381e70072 0x5362b582d08073 0x1240a745e38af6)))) (q (q (q (w 0x48c1054125824a 0xd6c04f83668bcb 0x17a61a983ec8bcf 0xd22f5c0ab0185) (w 0xc409540358d5a 0x31403d87ce8bdb 0xd9203dc003018e 0x12d434245ef813e)) (q (w 0x197e05588048c07 0x354335c1e30d81 0xf141df869681ab 0xf3414787228d53) (w 0xe9c1f6471d8166 0xf342b843ed86a2 0xf241b24723814a 0x15d417143c9814a))) (q (q (w 0xf9c18b83e485c7 0x1d06001876a8e63 0x47a2d5c0030b55 0xc337411f8006) (w 0x142600185088cdf 0x1462286c0030a19 0xc0c745198006 0x145e0018516831f)) (q (w 0x15322a5c0030a95 0xc2a3454d8006 0x144e00185128a8f 0x1c322a1c0030a85) (w 0xc070470d8006 0x1dae00187be81c3 0x1f3a0b8c00302e1 0xc2ae476d8006))))) (q (q (q (q (w 0x158600185608abb 0x15023b1c0030ec5 0xc2d445418006 0x145c29f812c8007) (w 0x15662ac85908b53 0xd922c8c5170a95 0x40c2fb40b18162 0x142428e47798d12)) (q (w 0x14b4292451d80a2 0x149628b818f0a96 0x4ae2a3853d0255 0x5400880130b2d) (w 0xd3c244452d8d3e 0x146417f477b88c2 0x1e4607482be8f03 0x1e66105849d080d))) (q (q (w 0x13ca3d2c10303f9 0xa40ad40f781ee 0x23c2e147b982be 0x15142c783948f7f) (w 0x13b615084ec8a8b 0x163e1e680a506c9 0x18023e7c37b0cf9 0x10943f9c6c103c6)) (q (w 0x11341a984888ff7 0x1aa408944898896 0xd7c139829b0d9a 0x205c3778630902f) (w 0x794360481784e6 0xdcc10248198b72 0xc2c296867d102e 0x12b4364830f060e)))) (q (q (q (w 0x10b424448178cfa 0xace15988170d82 0x1fec40bc4b10d59 0x209e21686c0904b) (w 0xace15984b50c39 0x113420980430821 0xace159867c9053 0x20623a6c1230e99)) (q (w 0x12b433e4819809e 0x18c43a687f29057 0xacc35b82730536 0x8141ba869e8567) (w 0x1b34089878b078a 0xc2c18782730566 0xace41586c9060e 0x542244c4890d81))) (q (q (w 0x12c433e47f38246 0x48c1098630905b 0x20b4356482f8236 0x20ce091865e9063) (w 0x180241ac08b0ed9 0x20bc0a848379032 0xacc0dd88370842 0x1872417c8310c02)) (q (w 0x54c31881030436 0x10840dd88370fe6 0x20be41788310c02 0x852418c1230a35) (w 0x1a7a41bc2130eb6 0x84a41cc67d06f2 0x20ba3adc79f0eb6 0x46c109482f8cd6))))))) (q (q (q (q (q (q (w 0x1a7a0a8c1511077 0x1134218814b06fa 0xd2218c82f0d6e 0x12c430e88250a36) (w 0xda404c867d0f3e 0x46c09a82db0c02 0xc1c0dd84130822 0x10c4362830f0616)) (q (w 0xacc27386cd077a 0x1adc22687f70d1e 0xb6c20a4825905e 0x2ac40283690236) (w 0x14b41de88250c62 0xc3c3fb868f0912 0x139c36683070616 0x1134159882f0d6e))) (q (q (w 0x2096006861c8913 0x1ada171c51905c5 0x1224413c82f104e 0x86416d87508913) (w 0x20f625686c88ea3 0x1adc22688270825 0x20640a8483f905e 0x4f441680350ff6)) (q (w 0x6ec300883f1052 0xacc24482b902f2 0x1b1441786b7104e 0xc1c185830f0862) (w 0x5460558758806b 0x46c09a82db0c62 0x1fdc34784130822 0x19ac01a42b3889a)))) (q (q (q (w 0x2be0578364806b 0x1a3a15cc77d0c39 0x92c41e430786e6 0xac401a86450cfa) (w 0xae401a86450376 0x6140c483f4806b 0xc2e20f88168573 0x47a187c4211061)) (q (w 0x1c4a08fc1e903d6 0xc1c33e44318376 0x42c29b8546860f 0x19ae25c84ce8913) (w 0x122a389c10303f1 0x112c22684f9085a 0x1134285477d806a 0x1fde40e83e68a17))) (q (q (w 0x112c226843f0915 0x20923fdc4f9006a 0x53c06281030156 0xd5435685b9009e) (w 0x122c247841d086a 0x48c225844d006a 0x142c31887fb0c02 0x142e3be86b709f2)) (q (w 0x123c28583530d3d 0xd4225844d09f2 0x24404585408a17 0x123c17a848a8efb) (w 0xbd601a844b089a 0xef418347fb8d82 0xd4246834507ce 0x142c366844b089a))))) (q (q (q (q (w 0x1d6e10d875a860f 0x191428283070d3d 0x7a40fc43078d82 0xf0423684da902f) (w 0x7f404882d08783 0x2066026875c88db 0x15ac23681eb031e 0xf92236c1030cc6)) (q (w 0xedc2bd881d8716 0x75c092845108da 0x198c22081030bc2 0x1f3c36284b90782) (w 0x1b04322850b0d9a 0x18c4139875a876f 0x341de88330226 0x180435b83b70c3a))) (q (q (w 0x10d421f842d0d5a 0x1a7c3648307083a 0x1b343fd850509fe 0x1b040bc86450a16) (w 0xc1e2c1851682f3 0x20221dbc5130b31 0xfbc2c183610156 0xfcc045857e86c3)) (q (w 0x11c168851907ee 0xd8406280c10036 0x14fc2b583730d1e 0x15dc17f857b0a72) (w 0x12c435683ef0676 0xe2c1c7867d0616 0x198c22083e907ce 0x1ada185c7cf0d8a)))) (q (q (q (w 0x1a7c2dc830b0566 0x12341a2835306aa 0x112c2268143087e 0x1cbc34742b3806a) (w 0x1782185c67d06e6 0xd86062858300f6 0xd8430e87450019 0xd8635687cf0d8a)) (q (w 0x13441da824b1049 0x1f0c25d838b07ca 0x175c19d8361009e 0x123421a86ad07de) (w 0x1134211830b068a 0xd4331844b0882 0xc2e3e786c50d82 0x123434783450e5d))) (q (q (w 0xc2c35b842d0ff2 0x112c22683df0a0e 0x1f3c26182a5006a 0x20e436082b30c02) (w 0xd636082f502f2 0xd601a882b0d91 0x63a0bcc1a90a99 0x1462090c5470242)) (q (w 0x133a04fc09f0152 0x1d62159c4bd0486 0x2ac17ac0330062 0x4b42a1853a8617) (w 0xa0c13c854a86c3 0x14041d487bc876b 0x112e1ab848e8883 0x183a226c3310e19)))))) (q (q (q (q (q (w 0x2ce1df80b30dd6 0x101a1a4c38f0691 0x53a236c1a70356 0xe608183ef0072) (w 0x141e02480a90185 0xd9a285c0a50181 0x14e604f851905be 0x53a2b5c3370a1d)) (q (w 0x17a407a457f8076 0x166607685010752 0x166225ec4bd099d 0x90425e459984da) (w 0x16e63ff8546897b 0x5ea2ebc13b082d 0xd410a82950532 0x6c01181528bd3))) (q (q (w 0x112422384a08c03 0x183e2168418888f 0x1e82037c06f0d55 0x11d420844c18982) (w 0x2032318c4270c3b 0xd41504645806a 0x198e12188168543 0x19f613b82810a8d)) (q (w 0x15fa347c1e901c1 0xbc0a7457f8066 0x15fe2bf8367006e 0x7fa015c02b1001) (w 0x1b7a129c0fd04a6 0xd40bd469f806a 0x103601a840c82f7 0x1caa130c03504c1)))) (q (q (q (w 0xd43b346ad806a 0x1b0601a876e8d6f 0x1e1a2e9c0350ba5 0xd43bf46c5806a) (w 0x4601a80108d93 0x52009c0350025 0xd418a4015806a 0xfe601a83f8862b)) (q (w 0xc922eac0350ba9 0xd42d84325806a 0x1b3601a873c8b63 0x13b236fc0351045) (w 0xd407b44ed806a 0x3de28285d2806b 0x1a82395c27b0a95 0x13a227dc4fb09f2))) (q (q (w 0xa5406a473d8542 0x1c423b3c2c3057a 0x1d9c12f86c501aa 0x1dbe24c81f88e23) (w 0x1dfe11e82470a95 0xfda3c3c76f09a1 0x10fc3ca47a187de 0x1f3e02380c48f7b)) (q (w 0x5ea3fdc2770e19 0x10fc0ae81d103b6 0x200605287ac8fff 0x1242406c5330219) (w 0x5ea40bc353087e 0x4d41094823852a 0x208e14c8822904b 0x1b32413c18703f1))))) (q (q (q (q (w 0x1ec415546cd8a0a 0x1ee408c815a8557 0x166625585988f63 0x1ada414c3f9057d) (w 0x73e3b386c1039e 0xbe2360c57d0d59 0x2ac06042cf859e 0x166e2cd84588ecf)) (q (w 0x73a415c2dd06d1 0xb4c1fd41cf81da 0x11f420642d388ba 0xaaa1fdc6b704d2) (w 0x11ac20a42838506 0xf2e1e5882a8557 0x19f21dbc3b708ad 0xd3c249482b831e))) (q (q (w 0x73e10f81ce905b 0x4d432882f302bd 0xb7c16e878085e7 0x1e0609485908ca3) (w 0xaba155c2db0555 0x9d439541c18382 0x20be00e81fe8e57 0xfd2418c05902c1)) (q (w 0x16aa419c3ef0206 0x3cc188483984a6 0x118c15040f383fe 0x11dc248483d8992) (w 0x35606a815e907f 0x1ec610f81310f61 0xe1a1a6c34d107d 0x11dc3dd4387819a)))) (q (q (q (w 0x6b60d6848a88ef 0x984137847d0c89 0x1da6210876884df 0xaaa0d6c1b50359) (w 0x12406242ab8236 0x3f607e81f88f77 0xb4a41fc3d506dd 0x10b41f042d3886a)) (q (w 0x16e278805a9083 0x11da2eec4210bb9 0x60c2b04477885a 0xf261ac83c88ac3) (w 0xb8a3f9c4230fe5 0x88c36042e3858e 0x1b3607686cc8d83 0x1c42390c4f90e41))) (q (q (w 0x13bc1374711843e 0xbce21982f284df 0x146a328c2c70ca1 0x13e41fd48438842) (w 0x1c8610f872087f7 0x7f21fdc26d07f5 0x107c2fe41018202 0x1af22ecc5d90bf6)) (q (w 0x1a6a422c6070846 0xb6c20b45278a4e 0xa8410948478e6e 0x212e08181fe9093) (w 0x7f2079c10301e5 0xc4097484d83d6 0x213e1bd867e825f 0x1a04428c3790d45))))))))) (q (q (q (q (q (q (q (q (w 0x215611e80e090a7 0x215e1f283bd0c8d 0x68a42cc33705c5 0xde430a41a3837a) (w 0x1094188485b8c22 0xe641d2880690bb 0x217e01982e28733 0x56c3dc81950231)) (q (w 0x6be0d7817a90c3 0x1052431c3890f69 0x136c139846b0ea2 0xef442384970dc2) (w 0xe841d485c28dc3 0x211e1bc86848ea3 0x1842432c19102f5 0x9342a5486786f2))) (q (q (w 0x41c001423f847e 0x7c1fb486983fe 0x21b61bc862890d7 0x106a437c1e903f5) (w 0xda42b882db08d6 0x21c61ad85a88837 0x14ec1ad84470a85 0x614117812d0b52)) (q (w 0x19640d3801d0616 0x1c04377820b0bd6 0x2ac101862703ce 0x20141558570825b) (w 0xa3443841858e86 0x189c408880506ca 0xac2117c0ab0406 0xa3612381ff02fe)))) (q (q (q (w 0x6161de80ab0309 0x82c01dc03b06d1 0x4cc31f42ab816a 0x21c6099863a8bd7) (w 0x21c220dc0a50835 0xcdc42f4871895a 0x24405e83690ae2 0x1cda42fc3bd0116)) (q (w 0x165440a80f906b2 0x10a407a40f98aea 0xcfc1a0841108ee 0x36c1c28327100e) (w 0x3b4220859901ae 0x35e2e1826d0ea2 0x216207ac1350835 0x126c26d87370afe))) (q (q (w 0x40c21283f5092a 0xef4261844f0dea 0xcfc431880a867f 0xef407a85f50cfe) (w 0x18a42e180d70cea 0x23c04383fd095a 0x21c4285808b0122 0x140435040d78e0a)) (q (w 0x3d643880d709fe 0x27c42b80f907cd 0x199c42f80c50152 0x24404783fd0986) (w 0x3d41de84ff054a 0x35e43880d70a16 0x1c2a07ac0a90f75 0xec11740d781ae))))) (q (q (q (q (w 0x35a01dc0ab100a 0x9e407040d78e3a 0xec207cc2b1055a 0xc2c2d4422f84de) (w 0xcfe256867e84f3 0x314118802d0a49 0x5f431d82ad055e 0x29407180e70792)) (q (w 0x204431482a10536 0x13243e082730766 0x193c33d868509de 0x23c06b833f095a) (w 0x35e285808b0122 0x38e180830507b1 0xd9206bc0d70e15 0x2ba118c3c706b2))) (q (q (w 0x2d43ce40af86b6 0x19e2a68066816b 0x1db21a0c1e70e25 0x15021ecc1ff03d6) (w 0x79c2f2441b820e 0x149608181d68853 0x16660f182230575 0x103a333c2731021)) (q (w 0x1a7c01a46f58156 0x113c3b4403584d6 0x1496292869a8e6f 0x1f023a8c5f90d32) (w 0xeac296479d879e 0x87c28a43ab8736 0xe609180388a2b 0xd323ddc273103d)))) (q (q (q (w 0x7540bd434d885a 0x4ee09d821283ab 0x85240ac1230f31 0x15641cb481f8132) (w 0x1c4c1ec85a28ab3 0x13404f43d98206 0x1e0e0268782813f 0x215e1f3832d0dc5)) (q (w 0x93612681c30561 0x11c626d81ab08e1 0x138226dc68f03f1 0x22c28c468f8522) (w 0x424435485f8122 0x9c1f948638eba 0x6b60d6872687e7 0xda213cc2790189))) (q (q (w 0x31a435c80507fe 0xa54109482f905e 0x177c11f40d581aa 0x21c612482ac847f) (w 0x21ce05482df06d1 0x8e22f7c35b0bdd 0x13e440d4239852a 0x3fc346481b8536)) (q (w 0x21d635b82ba81ff 0x21de1b784e30829 0x190e30d85850c85 0x21d609881e310e9) (w 0x1a0a08ec11d0241 0x4f2090c6a506f2 0x10e20984110086 0x19ca09ec0a30181)))))) (q (q (q (q (q (w 0x87c108487986ea 0x21ee1bc86728423 0x9ae231826b09ad 0x184443ec8010b85) (w 0xf3c3ef487f895a 0x113c22085c29103 0x40c07981d7011e 0x12bc06b86110cf2)) (q (w 0x110625684250a02 0x1a02441c1f510fd 0xea4441488586fa 0x17d433b88850882) (w 0x1c44257870906f2 0x1c22220c4ab0a02 0x3b42e184af0f5a 0x21e41bc8441014a))) (q (q (w 0x1094344444186f2 0x1042280c5f70d26 0x1fd2175c48105d6 0x6c060448184ae) (w 0xb7c0a84711818a 0x1fbc2a341518252 0x77c03b47f580ca 0x3bc03a487986aa)) (q (w 0x3f612a80fc9107 0x31401880330815 0x1f9c15745838b06 0x7b401885908fcf) (w 0x8241068711018a 0x174a3c9c7930fce 0x1e3c1b447e78a06 0x12b433a47658eca)))) (q (q (q (w 0x10f621e871a8f1f 0xab238dc00d0bed 0x14bc202425184a2 0xf1c0584405880e) (w 0x22c1ca851706b2 0x2c62c08091011e 0x86c23380410ee9 0xe56045850c86b3)) (q (w 0xfbc23681a50551 0x5240bf84888553 0xac415682350cde 0xfbc000800b0552) (w 0x51423487188017 0x12e42d385330216 0x40b8854d0a26 0x11b429540018466))) (q (q (w 0x131c1fa410b87de 0xae408581710002 0x111c1c1800b0466 0x304045807f0942) (w 0x1c4a000c3ef018a 0x108419d400b89ea 0x6540b4407f87de 0x16a20b8c1730316)) (q (w 0x60c158418b8116 0x95c0ff41898312 0x3ac2674233811e 0xd9c29c83350f0e) (w 0x127c0f586eb0122 0x3ae0fc81ff0932 0x1faa11ac1a704f1 0x1f3c0e542a983ce))))) (q (q (q (q (w 0x150c28b85510152 0xac415681a10a96 0x144c0f885088153 0x56a0f8c2d10ace) (w 0x7fa1c1c22303c6 0x1fa21e3c18102fe 0x1194416444789ee 0x1a60dc806888db)) (q (w 0x5ea1d1c3a30c21 0x3a420441b7836e 0x12440cb81b68813 0xafa0cbc2370926) (w 0x7b408e41b78d6e 0x9a423c840c83db 0xd3c31c44898d6e 0x1a61a180688943))) (q (q (w 0x137a1a1c4f90f81 0xa3e14780a30dd2 0x131e1e2828509c1 0xf9a284c3730c21) (w 0xf14147452b878a 0xb540318328851f 0x14ce0f287908a5f 0x11ee23d83d70fa5)) (q (w 0x85a238c47109bd 0x141422544df816e 0x160c2c8444b83ca 0xe5229cc3ef034a) (w 0x6340d743958122 0x74380418d846e 0x17120d7c75d0122 0x16063098567811e)))) (q (q (q (w 0x20aa2c8c01f05a1 0x63a31cc09b0142 0x144a337c09b0142 0x193a140c28104ee) (w 0x175a374c66d095a 0xac19442ed85da 0xca60e3875e8057 0x13540d083190e19)) (q (w 0x1943f782b1055a 0x132c3fe86f680cb 0x15f610f857c8baf 0xeaa1ccc3a10731) (w 0xa6410843a18742 0xeae113843c8423 0x65a21ec4350941 0x11140334197831a))) (q (q (w 0x5ce0b987b080cf 0x21d2250c08b1099 0x108401c475d843e 0x7c616281f08073) (w 0x160a3c3c7ab0fe9 0x1eac0324583883e 0x14e620f853880cb 0x1e460f1821f02b5)) (q (w 0xae22e802b05a5 0x33635b80cd0471 0x1e72321c4430c85 0x93c3c9479d89ee) (w 0x111e19284468f57 0xe0625d838109a1 0x84a3d8c17f07e9 0x1bca3e9c21b1046))))))) (q (q (q (q (q (q (w 0x12b433c46f384ae 0x15ae19a856a8fd3 0xcbe198832f0a1d 0x15720f0c1e11061) (w 0xbd438880c1015e 0x2be1c983bf018a 0xbd630284ad0be9 0xcc621181230dc9)) (q (w 0x15c2302c0450189 0x60415644038806 0x462372c793055e 0x1dd43c887b902e2) (w 0x11d40a5479183c6 0x1ee63ee86948f27 0x31a06ac13501a9 0xac204fc0c1013e))) (q (q (w 0xbba3f7c1c3049e 0x169a3fac199064e 0x15bc2c8417982f2 0x3d43b6807b013e) (w 0x7560ef81d480f7 0x11c22b7c5e70ab9 0x15dc2d283bd0972 0xff4306861b0a42)) (q (w 0x188c1c7838b0972 0x18941de83e501ae 0x182c2e082ac8aef 0x15de2bb885a8b23) (w 0x15dc2d2c5090c25 0xabc022855a8aef 0x20943058273018a 0x1c7c04c84330eea)))) (q (q (q (w 0x18522adc1350aee 0x3641c487b50746 0x170405443a38c26 0x5740c981910746) (w 0x10cc0a1860d0c36 0x1554062804502fa 0x182c38486230e22 0x11c0c745c18c26)) (q (w 0x76415785af0cfa 0x31438885c10376 0x26405b8083010a 0x182c09a860d0c36) (w 0x1e40be855b043e 0x1ac016851c83b3 0x21c1d180c901be 0x1c4406081930322))) (q (q (w 0x1140dd815d0b22 0x184c05280c5055e 0x188c21981430c1a 0xb630582730e12) (w 0x86401682e710ed 0x4d42bb807903b2 0xb6219855b043e 0x4d4174860f0c3d)) (q (w 0x1ffc30f406b8aee 0x1ac00b811100ae 0x5e09a8175005a 0xdb416d83690c25) (w 0x26427687170766 0xa8409a84330432 0x15dc23a8577002e 0x10b430e40178c3e))))) (q (q (q (q (w 0x142a016c61f0aee 0x1ae309860d0aba 0xd54246844f0979 0x1d7c2d781bb01c2) (w 0x186c28b806b0652 0x188c21684750c1a 0x17c430f85770e12 0x20ec0a7406b802e)) (q (w 0x3d4035804d020a 0x8b401682db0bce 0x184c2f88425054a 0xb600b86f90c42) (w 0x187c016881b0c15 0x12c4308402d8aee 0xb6284802d0c2e 0x39c07280ad0195))) (q (q (w 0xe2c29887c30666 0x1cbc39287310a96 0x71c0de855507ca 0x219c30a83bf055e) (w 0xdcc30987090c46 0x5f4306861b0c22 0xa6c150860b0be2 0x15dc00b802d04e6)) (q (w 0xb603283e8802f 0x1332032c7110ca1 0x1ae1c783e30632 0x1b8c05285ef00c9) (w 0xe3c1c580ad877e 0x5c30c861b0f6a 0x5e2d287090c46 0x216a064c4ff1051)))) (q (q (q (w 0x2941b44017802e 0x37e13d85128197 0x7e00f802702a5 0x2ac05787b50c29) (w 0x188c00b86090c1a 0xde42d286150e12 0x28c3d540178c22 0x60422640af8db6)) (q (w 0x12fc260873107ce 0xabc32e84c70f66 0x9cc3d34105850a 0x11d421380428223) (w 0x7943a987f28087 0x1ab400b41758376 0x10c3a6868a8303 0x111a0ecc62b0bee))) (q (q (w 0x5a174c353085a 0x99c00b43198966 0xca618d851084cf 0x1adc00b85810cb1) (w 0x812199c23b0d5a 0x1502102c3cf07a6 0xc7403d409d813a 0x19da03dc3f707ea)) (q (w 0x264376436d895a 0x7b60f781ec8747 0xf8e1bd87e70cfd 0x1a1433a86dd0d05) (w 0x18a411284af0baa 0xf8c427837d06f6 0x6c44324225802e 0x65c17b87270756)))))) (q (q (q (q (q (w 0x78c16082c3046e 0x65e21d8503044e 0x44c341826d10f9 0x1a7c35486730dfe) (w 0x21f433941b184e6 0xb0416181b104d2 0x6c61bb850306f6 0x19cc35488110c51)) (q (w 0x8de1398295052e 0x19cc2e183bd0e49 0x19e41878628852b 0x12940038677106e) (w 0x1a0c14a86850bea 0x8dc15e825f04ba 0x6c40dd81d307f2 0xddc281837b032e))) (q (q (w 0x61409186788363 0x19cc1de80ab100a 0x1e4c2f28678830b 0x65c2fa843b0156) (w 0x18a40c2868503ce 0x65c21d86730bea 0x1daa0c2c1b10442 0xdec0c24197878e)) (q (w 0x6161bb8225109e 0x1d1a0d8c2b50911 0x103c2d94185830a 0x23c2e180e90443) (w 0x17d433980a50182 0x8961bd818506ee 0x8de339871d0c51 0x170c3ae82730f15)))) (q (q (q (w 0x7d421d879106f6 0x19cc2528503044e 0xbba12ec37706f6 0xd3c17b848508e6) (w 0x5c40f080f084bf 0x1244241830105de 0x974067816904be 0x1364281822706fa)) (q (w 0x7d40f181730986 0x8dc179843b094a 0x89c1bb837b03c6 0x14c08c83aa82e3) (w 0xbdc0d641e1801e 0x5a60f1849302d2 0x6140b884a30d05 0x3c20b8c22506f6))) (q (q (w 0x50428a81ad8d6e 0x8de1be805900a6 0x7842c3832305f1 0xeac0ca831505de) (w 0x218424881b5046e 0xddc21d81e304be 0x89c00384a50a06 0x1a7c0d682ba832b)) (q (w 0xefc32f41ad86aa 0x145433986750c52 0xeac08d81ad0322 0x122c17b847d0e4e) (w 0x128c3a481950926 0x78c1bd837702e2 0x10ec112837d044e 0x12a40fa8503030a))))) (q (q (q (q (w 0x6161bb872882e3 0x1a420c8c171109d 0xde433f419586e6 0x16a41df82aa835b) (w 0x82c0d3878083c3 0x19fa112c1e70dda 0xe4c27a4227896a 0xb8a11bc6f304ae)) (q (w 0x1cc41968033015a 0xefc3cb86e307ce 0x65412ec711018a 0x1afc060867f0116) (w 0x2940ca425f8da2 0xcfc350867f04be 0x6541138016832b 0x87c21980d4832b))) (q (q (w 0x6560d6819481ab 0xc420d6c3d10e79 0x174430386b3011e 0x8ce11985c2844f) (w 0x11b212fc7bf002d 0x3ec119429583ba 0x19dc12b884a8467 0x7d412f85c30bea)) (q (w 0x95c11982d284af 0x36c21681b08467 0x21740eb80870cf2 0x14142fa86770206) (w 0xac22780db81da 0x8cc1d380630a5e 0x1a0c16a8353043e 0xb3a015c1f50882)))) (q (q (q (w 0x3c21f805701aa 0x8ca031c2d50602 0xd4c031802b0d9a 0xae22083750d06) (w 0x35605282210be9 0x3dc0d8c0ef0ce6 0xd4c031802b002e 0x42015c37906ea)) (q (w 0x141414d88810f96 0x112c3bb87f480c7 0x15403b807500d2 0xd4c28280ef03ca) (w 0x11ac391400f801e 0x141406a81e3102e 0x110400780698ce6 0xac03183790d0a))) (q (q (w 0x19ca007c19506ea 0x1a2015c25f0a16 0x1a1401580f701de 0x18e21a87948057) (w 0x112c3bb826905dd 0x1c8c139846b057e 0x19cc06a81e50f16 0x1a1401580ed039e)) (q (w 0x1a622086830a0a 0xa6c44087cb100d 0x6541bc850500d2 0x2dc181406986ea) (w 0x6c41f6802a81ef 0x17dc20785b48363 0x79444140d581aa 0x35410f87268443)))))))) (q (q (q (q (q (q (q (w 0x10401f803d0442 0xaa01ec09906a6 0xae28281cf0e42 0x174c21e8257002d) (w 0x35407781e500c2 0xfe22086830a0a 0xc5411d866b0d09 0x113c41183eb0576)) (q (w 0x10fc01587bd052a 0x20c01f821f03c6 0x141401e8303010a 0x11041bc86830132) (w 0xa5436484828057 0x10fc38f8211102e 0xc04282821f03c6 0x113c3fa80da807b))) (q (q (w 0xafc35b847d091e 0x95c07683a70d9a 0xd4c14d8467002e 0x141421e84410d06) (w 0x14141ee81b0807f 0x210a030c3050602 0x8642fb86890236 0x35408a80a505a6)) (q (w 0xfc0dd81e503ba 0x119c00b829b0cf2 0xd74015803d00c2 0xde4015803d00c2) (w 0x654007806906ea 0xae10f870e801f 0x19ac01ec18703fd 0x2041b2403f84aa)))) (q (q (q (w 0x186052825d0182 0x1e7a034c3c50cf6 0x162c05b811304e6 0x342fa80970172) (w 0x12d433982650436 0x12d41e280690966 0x5c0df8393033e 0x19d2034c0170f8e)) (q (w 0xdcc33a4081896a 0x5a04bc6870107 0x1a600780690102 0xaec2cc83250ee1) (w 0x15405b85968103 0x1fd4177807301c6 0xd54248848f086a 0xadc23e81b301e2))) (q (q (w 0x20413282630d5a 0x1f8423383590eea 0x1a9c14d84fb0baa 0x15407b40b78436) (w 0x1fd4177807301c6 0xd54248848f086a 0x17543f0846701e2 0x98c132821b09f2)) (q (w 0x6cc09b825b07f2 0x150a02ac6ad036a 0x11a42d0854908aa 0x12ec203840b066e) (w 0x13542688245092a 0x1b642e886bd0726 0x1543658671108a 0x208c0ce87730262))))) (q (q (q (q (w 0x2dc10d811b0d5a 0x1f4c13182650476 0x2043ba405584c6 0x180c14d84f906b2) (w 0x3c0ca806900aa 0x5c25780170436 0x19d40df868480ab 0x12b41c4800f00d3)) (q (w 0x13fc411846309ae 0x1ce14c86c5032a 0x1c1c0eb81030be9 0xe2426b84ad089e) (w 0x2060df819509fe 0x13fc039802b00aa 0x3c04187e9032a 0xae42b6859a816f))) (q (q (w 0x160c43183d905a2 0x40c1f781d7063a 0x181c35986bd0bc2 0x176402a84c3016e) (w 0x12ac27f80730056 0x1cc42ac40b7832a 0x200403f87b50792 0x1acc34b86bd077e)) (q (w 0x1a9c36586710c0e 0x1e3c3f480810986 0xac02a800f016e 0x65425584ff00e6) (w 0x2de18e88348103 0x177409287690dfa 0x17dc34487790b6a 0x40c250807a8173)))) (q (q (q (w 0xdb417a86e907de 0x176426187e90172 0x135c243841080f7 0x3c405d80d105ce) (w 0x85411c80850276 0x16c415d81e507f2 0xf6a05dc42d09fe 0x105c107836f070a)) (q (w 0x12b423b867305ce 0x8e405d80d7085a 0x66c00881168177 0xd5407880d3073e) (w 0x118c14a84d70926 0xfe4064817b069a 0xac25581f50176 0x3c040842d09fe))) (q (q (w 0x2060ca807300aa 0x217205dc42d0399 0x7d42fb86890b02 0x1a64419869a81a3) (w 0x176411381bf0bf2 0x154007838901a7 0x7f418e81f081ab 0x23c2c1878304a6)) (q (w 0x17441f781030bc2 0x6fc30386b30d7a 0xe8433a40db81fe 0x113c247847f01b6) (w 0xd54299887f01aa 0x67402a81f5001e 0x1cc01581d30176 0x3561c4819509fe)))))) (q (q (q (q (q (w 0xe2407883af00d1 0x5dc064800f01aa 0x65425580730102 0x113c00780d280d3) (w 0x12ac05d806909ae 0x13fc039802b0102 0x178a064c055032a 0xe441c680270676)) (q (w 0x16fc0eb83ef0fda 0x17fc2f985fd0bf6 0x23c2e540278bb2 0xdb408180f303ae) (w 0x176402a80c9004e 0x1cc01580810176 0x1a426b844f0956 0x3c3a8819509fe))) (q (q (w 0x20405d80550056 0x135c22784ab00e6 0x9e0ca84ff00d2 0xc6c260814d0a8d) (w 0x41c30381bf078a 0x75c3f688630206 0x14a42ec80ff07de 0x14942fc40c986be)) (q (w 0x14cc03d80210192 0x1a426b844f004e 0x12ac040819d0176 0x13fc02a800f0056) (w 0x20e2010c073032a 0x23c3d680c7005e 0x196c35585fb0b92 0xc74092876c804f)))) (q (q (q (w 0x7ac04783f50b96 0x1c4c2d181ff093a 0x218c434402b8206 0x16fc1f7808f0b06) (w 0xac2ff85f30bfa 0x9b411d85d9004e 0x342013c6c5033a 0x122c20a844f05ce)) (q (w 0x10b423c813901ae 0x74c13684ff004e 0x1540ca80210d8a 0x116c0b440278956) (w 0x87c21f81730176 0x8436281d3004e 0x65427f805503ea 0x68c3bf80f88043))) (q (q (w 0xae24c8584804f 0x1532034c3a909ad 0xac0fd4073849e 0x20614c877280f7) (w 0x19ca006c00d002d 0x11ac00386851042 0x129c34187470296 0xddc427842b0946)) (q (w 0x2ee1258658800f 0x189c10481ed0419 0x1cd42c240c98406 0x34e38d868681a3) (w 0x35612a8827099d 0x5a06dc27501bd 0x7943f840df84ca 0xdcc2fb40e381d2))))) (q (q (q (q (w 0x3de21687e481e7 0x18207cc3c50209 0x9f40574105877e 0x11f43ed84e6815f) (w 0x1b1c256867a822f 0x4e627f826a826f 0x1dba09dc08f0519 0x624158858502fe)) (q (w 0x43c00b414b848e 0x5361318016821f 0x5a0b4c201002d 0x88c00b4173896a) (w 0x61e10e801682ef 0x8aa0c4c1f50459 0x7d4114419b83ea 0x4560fa8114833b))) (q (q (w 0x9c208cc1f50231 0x1b4c00b419f83ea 0x6c62ea80168347 0x5a0d9c75b002d) (w 0xe0c00b41b58d82 0x73e0fa8642839b 0x5a0ebc71b002d 0x4f4315401781a6)) (q (w 0x10e021868a81a7 0x7ea080c0910201 0x7b611d826d0ace 0x19ca039c24100e5) (w 0x35c33c41f18e3a 0x8060c187b083eb 0x38a104c3750ce9 0xf5427240e3869e)))) (q (q (q (w 0x63c398857a841f 0xdc431542118122 0xc6400642158c52 0x92c40d863c801b) (w 0x137434b869108b2 0x16e42ce81a9034e 0xc408f85190d16 0x1a340a9851b003e)) (q (w 0x7a40f584990ca6 0x1c0431581ff0572 0x1e9424e83f7063a 0x17dc42e84250206) (w 0x78c27c8514803f 0x6a618f84568063 0xaea0f5c5210e19 0x1a520e9c4f903a6))) (q (q (w 0x92412585c500d2 0x36c40640698476 0x1404021869081b7 0x10e2fb84b70846) (w 0x198c15981030351 0x43c34f41a982ce 0x5dc0c081cd0576 0x1e820e6c1e309f2)) (q (w 0x107c1fa8701016e 0xce403840b787de 0x15d40e484050aa6 0x1e428b85190aae) (w 0x16402985b50b26 0x4240ae804500ae 0x73405b80fb020e 0x46c0938129087e))))))) (q (q (q (q (q (q (w 0x107c1f785690dee 0x78c0a1862b0ca6 0x1a2c23e846b0c7a 0x19ca02cc69108ea) (w 0x16434480718962 0x1a1c34f87f680b3 0x124443d845f068a 0x13e40f184370916)) (q (w 0x10fc20640798d22 0x42627c870b03c6 0x5340b4808701a5 0x1a440bb8109021e) (w 0x594248407980f2 0xecc0b24087887e 0x13ac1d9808681a7 0x1a1c03c81e70222))) (q (q (w 0x13e40f1805910f6 0x16631586910c7a 0x3a40f6819f0665 0x12dc0cd82c10576) (w 0x10d400b40798c56 0xe2c108408787be 0x1bf41a386950116 0x1a3403c85b503da)) (q (w 0x66c15d85f70ca6 0xf9404381e7096e 0x13e427583b307ce 0x1e631585f7004a) (w 0x44422f81e703ad 0x18ac24780790d3e 0x1da03cc4f90922 0x103c2da80ef0c0a)))) (q (q (q (w 0x13ac10280a3064e 0x13e4315848f0bee 0xfd203cc0790d0e 0x28c064868907e6) (w 0x4440be845f093a 0x1a3403c82730d3e 0x124420e85f70c56 0x1e627c848f089e)) (q (w 0x34c34383510409 0x76400b408789d6 0x103c2da83570fa2 0x21c139829d0146) (w 0x5e2fb862b09f2 0x18ac19281750d15 0x5c03c40878bee 0x28c3cc4017810e))) (q (q (w 0x11f434580430246 0x17dc00b846b08ea 0x1a4431e862b00b2 0x1a5411b85c4802f) (w 0x2e2021c6c50d6e 0x7a02cc5f70846 0x14cc2b380c7028e 0x1c4344871900b2)) (q (w 0x1a2c0d984230086 0xa6c27c846b08ea 0xa6c27c84e70bee 0x11f4273401f8d0e) (w 0x1a4427c800f003e 0x7e00b863d0536 0xc40da857d0085 0x5c0078687003e))))) (q (q (q (q (w 0x1a4a00bc6910c7a 0x1a4431e801702e2 0x7e24c84ce802f 0x197c3a184030075) (w 0xc604883bd0156 0x1ea01dc68d01f1 0x3d442f40438496 0xf240564059813e)) (q (w 0x1e61de857080e3 0x1ee0a2811f03f9 0x182043c4f70f95 0x17e417a85ff0776) (w 0xcc28c406186f2 0x2941b48711018a 0xf94398838b05fe 0xbd42f985ff0bde))) (q (q (w 0xefc03083790bf2 0x72a030c3790bf2 0x6842a7870d068e 0x1cc440e85550502) (w 0x1cbc0a5836b055a 0x18603080f2813f 0xe2c0c1809303d5 0x161414182b1071e)) (q (w 0x24e25c824b0de2 0x1bb2056c3c50981 0x98201bc739006e 0xd3c23083b1022e) (w 0x18603085f48173 0x1e12064c3a50e29 0xa9400b40d38322 0x24420d80b681df)))) (q (q (q (w 0x544143828b0116 0x12ac1b686ed027a 0x12b40fa870b03ce 0x34c07781370156) (w 0x80c3138375108e 0xde41ba81f10986 0x34e14386ee816f 0x3be40c8517004d)) (q (w 0x5c34b40f3824a 0x4260b08060802f 0xd0a088c3bf0ce9 0xd74296411787ae) (w 0x13e423a820f022e 0x18b43338686822f 0xd0c08b83b30536 0x45e27c847509ce))) (q (q (w 0x104c16d811b0eb1 0x47e23a80ab0822 0x49627384310641 0xa068c10301a1) (w 0xbc156813b0342 0x92406380c10562 0xdcc343402f811e 0x4ee1ba86a6824f)) (q (w 0x18a2064c4fd0191 0xe0440e413d895a 0x201c256858c828b 0x51e1848303061a) (w 0x73a0a8c43f00c1 0xa740e9415d8892 0x59627b81ac82c3 0x1bea0b4c443076d)))))) (q (q (q (q (q (w 0x110c02e4171888a 0x5d616285e280bb 0xa0a0c1c41f0bad 0xfbc2c1419f8972) (w 0x6ce0ed8060835b 0x182087c10f00c1 0x10dc03041b583c6 0x73621c80608393)) (q (w 0x1820e7c42f00c1 0x87c03041d38866 0x5de0bb806083af 0x1820aac15500c1) (w 0x14c03041d183a2 0x61e0c3806080a7 0x182098c13100c1 0x15c0304135826a))) (q (q (w 0x55e0ab806080af 0x1820acc15900c1 0x57c030415b82b6 0x4fe0a1813e80c3) (w 0x62208ac1430229 0x50c0cd415f8286 0x6261c5878c8287 0x105a0cdc1b500c1)) (q (w 0xdcc2c541d9826a 0xae01587ea83b7 0x7e41ec849f0afd 0x51c2b2810483c7) (w 0xde42cb81db0b26 0x3be07a80ee828f 0x63c07081a90f0d 0x16742d5808b0a2e)))) (q (q (q (w 0x92c02c80f51032 0x51e0a3858a8353 0x7f20f5c7bb0419 0x30e04880c3003a) (w 0xa40ac84df03b5 0x5660eb819a8053 0x23c124882f005d 0x66e0bb82ba805f)) (q (w 0x7460d981d102f5 0x1dd20edc4ef045d 0x1d5a0f6c13503ae 0x126c05587a30802) (w 0x7f606b87e883eb 0x198c0fd80230219 0x14d42a1824303d2 0x45e08b863e840b))) (q (q (w 0x78a10cc1b30211 0x73c03041e38206 0x109428d4061826a 0x876121886e8437) (w 0x87e1b3833506c9 0xa110c7e303f1 0xfd2001c0050116 0x134a002c453020e)) (q (w 0x126c24b83f503ee 0x19d42588526820f 0x1c44012850c83ef 0x6ac0f784690b42) (w 0x2054105820d066e 0x4fa012c1230662 0x77442485e90082 0xa6c15d8161036a))))) (q (q (q (q (w 0xe7c1c382a28083 0x75c020413f87aa 0x19e440a86288083 0x7be178883e83bb) (w 0x9cc3ef87d10c51 0x4e41cd84e90e16 0x1a7a09cc3d5062a 0xa6c299420d821e)) (q (w 0x89e087815a8447 0x18a2098c1310425 0x2de31d80b70882 0x124a114c2d90e79) (w 0x6ce0e4845f0366 0x132c37b81790305 0x60e213865482f3 0x51a076c0ed036d))) (q (q (w 0x4600a80130022 0x4e1a88465091d 0x18a200ac11b0ead 0x28c3724147801e) (w 0x6de101862704fa 0x89204ec28d0139 0x9d439580db060e 0xaa4125814b055a)) (q (w 0x89605287648393 0x11ec09f80b90021 0xe7c11440b989de 0x76c137801107aa) (w 0x14209fc4ef08f6 0x7fc060801d0142 0xcc1104051818e 0x14e4062810d0bda)))) (q (q (q (w 0x22c04885170cde 0x147c29b853d00a2 0x68413b867d0a96 0x1a0c05c85c28067) (w 0x14631d824b0492 0x3042a3801d0cdd 0x76063821d03fe 0xcc31c87cf031d)) (q (w 0x22c04880338cfa 0xdac0a581a1003a 0x4fc341824b0e7e 0x193c01785c30c52) (w 0x22c0e4401d8cf6 0x14405c81fb0d06 0x7410181e7035e 0x193c33d802f0b86))) (q (q (w 0x5a4021401d8c76 0x4340154043843a 0x155433e81690a6e 0xd2402180910296) (w 0x68410285510396 0x92c0a582b1055a 0x170c09f86830057 0x193c33d8629005e)) (q (w 0x5fc06d40438cea 0x7ec01182b1055a 0x79c31d867b03f2 0x107c021820300a2) (w 0x19e431d867f003a 0x167c314401d86ea 0x1ed418b80708087 0x19cc33d86790e5e)))))))))) (q (w 0x2e600e80518cea 0x1dfc15681c50cf9 0x14740c7851702d6 0x142c3a287110116) (w 0x19ec11282df014a 0x6dc4f10c9e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17282053283485685419283165918357798931),(1,262463237818372264577114202116),(2,4612154448320548741165),(3,2040039),(5,4612140932571314167849),(6,53332085735465),(7,123708011634809),(8,14631420108),(9,77380144857960215316136109),(10,91812912341014),(11,117656200593472),(14,631418941203226601753445572648),(15,68726724984883),(16,1144053406526529657),(18,311997463743345846187895103510),(19,14905541226988472541225),(20,64986515060305552884154408),(21,37782843023114081548017704),(22,309514329667076999896671723580),(23,477417848747499549),(24,38386973832958183658029077),(25,741807169896860651082556129473612278152256026186019389444),(26,1148557009375207613),(27,34088551882759),(28,3911173669917072728105),(29,7895778474032449994817),(30,490925348289355796),(31,572025875709927444),(32,633902378027481710916028260392),(33,954863182399676469),(40,126458871333076),(41,9195020328),(42,106115153993780),(43,9195003944),(44,1842020080779960361),(45,1148557009375469775),(46,32946918338680239438708780),(48,72846303856306410151280680),(49,9445818463007228567728),(50,262474421489161483201370308626),(51,4095636594410358423596),(52,633896635039470614642577350709),(53,563017030140936269),(55,125351507066948),(56,477438191860375628),(57,15089999660526313381934),(60,572017632325853206),(61,17614360195763416514307347751828004868),(62,10404369013426366930965),(63,463926293466570793),(64,1040437629144195247),(65,15034146912),(67,1148550411231813822),(73,38388006936217794929762357),(75,15033172054),(78,1182079702824743918615802531526479991309238276),(79,20771337609746078179342382980575698984),(83,9445881516150992003248),(84,17614035677213385455411782785823817732),(86,8523620411),(87,563008231967301687),(88,8214690355266556165292224770646037),(89,53332152950839),(90,391843407506776071),(91,139103322144832),(92,631418941535267995080217501736),(93,562985691240636436),(97,29140413759493),(100,1139543211977056444),(101,6308945990),(102,8080543201829485658269),(104,37782916828106973918961705),(105,47832715681845),(106,563017027187785773),(107,16980435031),(109,42374274372411011905673493678200889384),(110,3691397158),(111,106115556941876),(112,14905446628855839596585),(113,8892253987565024190600),(117,309516142871230884815804071958),(118,77379554359468629979152541),(119,314468809722737119636060708882),(121,21103644626026187005890030216103100434),(122,5838807047),(123,1085498367583903910),(124,572015433302425665),(126,562979093835259945),(127,876630),(128,29140413915141),(130,68726591070295),(131,309517654655852345189554626581),(132,8560118009300698333224),(133,468430992873889839),(135,95118829191208),(136,123159530168407),(137,69827377741886),(138,774709854475821097),(139,9408924972110693793856),(140,1026915284114505781),(142,2150098843603716459575852614696964),(143,9408924972660919296055),(144,16912449632),(146,77380661380312226703450177),(147,123159597285462),(149,262460819745340580137078677510),(150,3763527634444456624148),(151,10847144912193109417993),(152,855785096552505384),(153,8523538497),(154,127005875298344),(155,1015915),(156,77380661434357070627004609),(157,139652406165600),(158,16980033590),(159,9408979020803177111709),(161,1116994424627699753),(162,68725987041340),(163,1013426477343907894),(165,68723839246381),(166,106115557072948),(168,16175145000),(170,97317987590184),(171,101716705189928),(172,72846340790326953545629736),(173,8560118009300832780328),(174,105561505751093),(175,1116998273119723561),(176,9408924951217557668015),(178,9408924968811555643564),(184,33551455035463848864268334),(185,1744948),(186,3911115110478942609412),(187,106115287646248),(188,20937795367649191050651043086161362988),(189,12483674284),(192,106115557081140),(193,77380144857963515462033613),(194,2039894),(195,101717106917416),(196,8389402715),(197,2068969203677620443952951140073476),(198,12819341489),(199,1787965337157812228),(200,2040001),(202,240),(203,262462633281675482617090310160),(205,77378373754336014173110312),(206,1116998273120780341),(207,572025876515356719),(209,1015860),(210,468430992873758767),(212,20771337584978814101182180242961563689),(214,66527366520839),(215,3691421701),(216,9408924951217289035828),(217,9445818459157528158248),(218,132504104607784),(219,7114072119),(223,8523620444),(224,35738289037329),(230,15638241320),(231,132506789404712),(232,132503634845736),(233,15638257704),(234,132503634845841),(235,106115288719400),(236,1044962120432017448),(238,69521056867044042696106006),(240,138851324357924845425471696868562692096004),(241,31435797944138200921841705),(245,77380660794765648184262678),(246,1148544911525994536),(247,1148538315932835990),(248,117661972291639),(249,37782953708079925550268453),(250,463925193283657781),(251,1035951067718557792),(254,16979378263),(256,468429893160804397),(259,463906499438460975),(260,14430142560),(262,9408708777334387671080),(263,1153061708313092311),(264,17614238570641620622588729482119626758),(266,123707272642614),(268,72846340749789059206938664),(269,4464566958540355608614),(270,68723436593172),(271,47834259382294),(273,633902378027315074980700725393),(275,70124486732196270561460264),(280,69825095983126),(282,16949421679320322871501563660721078276),(283,68725986730013),(287,262463238002875734110222065670),(294,35737148137501),(296,68723839320093),(297,238715522013962260),(300,16644759672),(304,139100905914525),(307,139101174472756),(311,9408979020801432281245),(316,16949421679317904687820941075599736836),(326,35737685041172),(327,8523620407),(330,9445818460806594437293),(336,140200551833772),(340,562985691240636452),(345,68726724976693),(357,544991084745760809),(358,16643981398),(361,132506520756388),(363,1062977070777933988),(368,1468220762757849094),(372,1148550411634614465),(373,1148545463832207567),(374,1044962121572868231),(383,15053020595190753755202),(389,47832446869511),(394,1148550411030372524),(396,1876020),(400,9445818464106941358256),(402,1148550411634352305),(404,68727664648261),(407,69827377635407),(413,468430992672825423),(414,1139543210634780829),(416,454896551404675113),(417,1148550411634589889),(430,1148550411634450625),(432,262474118076930293647676858374),(433,6510272579),(437,68723839246384),(451,999920078253678749),(458,1769950940997263366),(460,139103322218702),(465,83017289097269),(474,14905541226988472623148),(476,1837515932202229766),(480,572024229798355023),(484,745559),(485,572013783364001814),(496,1085495069048955046),(504,4362526758),(509,631422266376491898638158921885),(516,77380144655277889709908113),(518,633901471333153050184327233708),(519,2751643665),(524,9408924972660920205478),(532,463901001746030614),(542,1153054011127603376),(568,13503588686185123004494),(573,1148557009375387855),(576,68723168157725),(592,3557064723),(596,2039860),(610,53332622827535),(612,1148557009375518910),(613,544992186539229222),(621,1000287590675154024491852832804),(633,1148557009173881022),(637,141304358510688),(643,47831507435527),(645,712724),(647,69827377872990),(651,1823994134176776196),(653,3837377660034230853670),(654,19948751844240868136501252),(657,468429892825489444),(661,8523620432),(663,8707854109071897763973),(664,3318043),(665,77380144655278989489971345),(672,17614360195764928077450771906454241284),(673,1769972931565568044),(674,262472305979671133941301526556),(675,1783483730447679532),(677,1819512527466643500),(678,1842030525603495980),(682,8389140539),(686,19949194611137382822494212),(688,4575283464424686755886),(689,8523702366),(692,544996034964398118),(693,69827377619015),(695,215422725472703844147861176324),(697,3318087),(700,262470492332655769768214151186),(706,563017030878896181),(711,8523538514),(719,47833118335029),(725,2150098844208105591415721020260358),(726,1117012568181407864),(749,9150242661430939549736),(750,463926291520200745),(751,1823994134915096582),(752,4464575992129231691817),(757,1008911878170869847),(759,6308945939),(768,468400752277233669),(787,1491011),(792,1148550411634647238),(796,32038969482774016138862596),(802,1153061708312797356),(803,141295700901952),(806,69827377766429),(808,262474421489161483201370275844),(812,32989040254996),(814,8523358268),(815,51682885427238),(817,68723436593188),(818,35737685065757),(821,69827377856572),(823,218257487486980),(830,1783483730917580844),(839,69826371108911),(859,106115557081245),(868,1148519072331563158),(878,69827377766455),(879,5172638443557316751253578446143660),(880,70126220757660545743331415),(881,6510272582),(883,68725987065933),(884,1015875),(885,51682885394454),(887,47832917008437),(888,69827377725500),(890,47832447131665),(894,2751627281),(897,16980574328),(898,2072696),(901,2072628),(902,262470492037476332793191841836),(904,180229),(905,454896551270432809),(910,8523538487),(913,8523726935),(914,68725987065885),(916,16711860310),(918,8523358256),(919,6510272592),(920,6510329933),(921,32989040255012),(923,1067409743313969188),(925,571992890495377446),(926,1153061707239055532),(927,68723839320117),(928,314470321470415540720478142508),(929,572010484829044791),(930,712712),(933,8117414155484147056661),(935,69825297104947),(938,9445818464107209556049),(939,30240126844950),(944,69827377684545),(945,1787965339640979460),(947,5838921748),(948,486445391383175204),(950,342311506240749574),(955,9445818464106740195504),(957,9445872508952140120269),(958,17614360195764928077464284904494039061),(961,2751700997),(962,16644841592),(964,69827377872958),(965,69827377684542),(967,16980377696),(971,68725987041367),(973,69822679752751),(974,1148550411634614491),(978,454892702778335252),(980,5839020087),(982,3557007382),(983,68725651243067),(987,704579),(988,16912449622),(991,116558701961237),(992,1153061708514517214),(993,32039854998555396720312336),(994,69825498636355),(996,17047412862),(998,5839020054),(1000,4161200181),(1002,35738288988177),(1003,8523276341),(1004,1148557009375445182),(1006,16913195132),(1012,16980426854),(1015,68723839180841),(1018,138554371768461),(1020,140203907670231),(1021,2150158270771006118245676999884844),(1024,5838905373),(1025,67),(1027,119860996194508),(1028,727940178971584252433408524294),(1029,9335137998564367016093),(1031,423386197889835030),(1033,563000534513369133),(1036,3557105669),(1037,1148550411634352311),(1038,68725987065947),(1039,104465954168855),(1040,572025879535558743),(1041,106115691372716),(1054,9408979020804653899959),(1056,132506654990502),(1060,1148519072331563174),(1064,136353737015392),(1065,16643981408),(1066,122105418783588687511167017),(1067,53332622893135),(1068,4095636590559383044100),(1071,1842008535035191302),(1077,3874280177923510427670),(1078,15100985398),(1080,35738289086493),(1081,56631157776391),(1084,8892109854234201129096),(1085,15101247574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713033,get4 s2713033 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713033 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xca086c1b70c51 0xdac38882ad0116 0x92c052850b0296 0x36c341864f0cf6) (w 0x1a0c05786790ce6 0x19e4327867b01b6 0x2e400e863b0ce6 0x19ec088809e8067)) (q (w 0x1a0c12586750c9e 0x19dc31d86730956 0x55c0aa8848813f 0xf3c403843d05a6) (w 0x6cc150873d010e 0x27c021835309ee 0xcc20f867f0cee 0x7431d86790ce6))) (q (q (w 0x6b41708808803b 0x43c10c403387de 0x30402280990d92 0x5e2021c187018e) (w 0x6da039c0730772 0xe3c01640878cf6 0xac40a282010e1a 0xb41278072805b)) (q (w 0xfbc08581ad0676 0x136418c86770aaa 0x19e4327867b0c76 0x74385868306be) (w 0x19dc00e8318805b 0x19d433c802d083e 0x42f7402d86ea 0x142c388855d06b6)))) (q (q (q (w 0x19ca000c1ad014a 0x43431d40738166 0xb742b740998cf6 0x33c05280010e22) (w 0x19cc0d6841f0c9e 0x80433e409f8cee 0x8fc0c782b1055a 0x27c2e18089011a)) (q (w 0xfbc02181ad0216 0x26418c8677083e 0x19e4016867f02a2 0x7431d867b0c9e) (w 0xb640f80c0803b 0x444021c73100e1 0x7ba044c6750cf6 0x13a40d982730746))) (q (q (w 0x10f400883d5062a 0x13e40a881b5014e 0x56c0298140811b 0x6d40a881610212) (w 0xcf409c801080a7 0x142a0409989f2 0xa1c341841f07de 0x82c04c8677034e)) (q (w 0x1efc045808d0fa2 0x28c06280c10036 0x13e40a881b5014e 0x193c33d801d032a) (w 0x6e31481e70cf2 0x19e400d80890ce5 0x9cc07685c28037 0x19cc23e86ef0902))))) (q (q (q (q (w 0x2dc1ba84910d06 0xa94314801b06a6 0x65427c81b502a2 0x8dc2e1401b803a) (w 0x4c433a86b70d06 0x75c0078041006a 0x65427c801b0536 0x834029401b803a)) (q (w 0x5dc27c81b50336 0xd54078403580aa 0x11f420684910eee 0x99c27c81b10302) (w 0x5dc01a814d01be 0x65400d8151036a 0x494008401b803a 0x7623d84ef041e))) (q (q (w 0x13e410782eb0021 0x11d40e7832108ea 0x3da01ac1b509f2 0x6c33f8475026a) (w 0x56c3b180148083 0x9ec13a81bb0a8e 0x67439f82b10296 0xaa405d80fb0046)) (q (w 0x74341824b002b 0xd431d80410c52 0x11d4327867b096e 0x7600d867f039e) (w 0x73c23a81350825 0xd600d867f0047 0x19cc01a811f0c51 0x6c33f81cf003a)))) (q (q (q (w 0x6c3fc867e803b 0xa840e88226806b 0x61c09a8213053e 0x73c08f4041839e) (w 0x10431480350ce6 0x6e00d801d0cfe 0x7615788550559 0x63c28b828d0cfa)) (q (w 0x31c04d80a1009a 0x1240c740358182 0x54c0d3812e8083 0x392029c1030a36) (w 0x1eba044c3c3098a 0x9cc438408d8486 0x18e22f80628133 0x1c2c3ec80990b85))) (q (q (w 0x1040624099827e 0x22c020c6390cfa 0x1cfc0a5802d0137 0x19ec25b881902be) (w 0x26434182a50c9e 0x18e2016c67f0036 0x27e06380c1009a 0x19ba057c35f0019)) (q (w 0x13606380c1009a 0x6c314802d015d 0x9cc39f800c805b 0x19fc04c8683005a) (w 0x6c314835f0cea 0x69403f87fa801b 0x1994438824d071a 0x1c2c25585c30cee)))))) (q (q (q (q (q (w 0x19ec33f8683027e 0xb633a801b0c9e 0x27c04cc8190135 0x13204dc7ef015e) (w 0x151c298808900fa 0xabc0de80e10e1a 0x6242aa87ef0136 0xf94398802d0e4a)) (q (w 0x193c33d800d0766 0x18a433c86750036 0x6c09183f0801b 0x6a2006c679001a) (w 0x142016c7ef037a 0x7543aa400d801a 0x1f5423185b30e5e 0x9cc14f84e30542))) (q (q (w 0x4fc2e1404d89de 0x9cc026867310e2 0x13bc38584c909ca 0x1fe4006404d88ea) (w 0x1f633980518cfe 0x134341867b0209 0x1f400d867f0cea 0x1ca006c629001a)) (q (w 0x36006867500a2 0x7a433281bd0ac1 0x8ec13787130b86 0x1da4227831d09ae) (w 0x12ac33b85e10206 0x13dc341805b0732 0x14600d867f001a 0x20640de80030081)))) (q (q (q (w 0x193c33d836b055a 0x5940be824b0036 0x19e4028867f001a 0x3ac0a4836a8007) (w 0x193c12580a50e8a 0xc33980510036 0x180431c40038cf2 0x71c3ea86fd081e)) (q (w 0x1ce1ba800c80a3 0x6c327867b00a1 0xd6c10f800080a3 0x151c2a5818f0bbe) (w 0x1c4403186770216 0x77c052850b01ea 0x19ec2aa80510b66 0x19fc00684f70c9e))) (q (q (w 0x19cc00d86790fde 0x1a0c27b873d00e6 0x19fc00680030e16 0x17bc03280ca8003) (w 0x201c18980a50792 0xf4c1e883cf0ce6 0x19ec33c80010766 0x63426b4001801a)) (q (w 0x19141cc80110026 0x13dc02d84c9107a 0x19da001c79d08ea 0x19cc189818303c6) (w 0x1f041e983d10022 0x11d400d84f70496 0x400186830f3a 0x4e33f800d0c52))))) (q (q (q (q (w 0x423a84f709c9 0x146314867f001a 0x1c4402082510ab9 0x29428580f50bde) (w 0xecc1e886730fde 0xc341801300a2 0x19ec33f86290002 0x21c00d800d0c9e)) (q (w 0xe01682b08003 0xc6402686830496 0x1fe4339864f0cf6 0x19e433f84250cee) (w 0x3600d80010846 0x19cc00680b30c51 0x108c33c867f0ff2 0x42006c01b0002))) (q (q (w 0x11d427b879d0306 0x4c00686748027 0x19e433b863105ca 0x6c0008423084a) (w 0x94c03d40018cfe 0x1efc2b48783018e 0x4fc33b846b0b86 0x193c33d84ab09e6)) (q (w 0x18ec14d801b0cfe 0x13e4274400d8002 0x431d829b0cfe 0xa5429781148027) (w 0xb621a82d308ba 0x19dc2f0807f02e9 0x441c48345005a 0xf5439883e507ce)))) (q (q (q (w 0x206400983b307ae 0x1a0c11b85c30312 0x19fc27c867b001a 0x6c000863b0cea) (w 0x431d867900aa 0x92006c4b706fe 0x108c32784d90146 0x19e400686290036)) (q (w 0xf5c1ae8010801b 0xd0c27c8475041e 0x19fc000863b001a 0x9cc088880e8027) (w 0x18a400986730156 0x431d84f909ce 0x206c33f800d08ea 0x431d867f001a))) (q (q (w 0x197c0f581dc801b 0x48c1ba86730156 0x108c33f84f90c52 0x3400d863b0cf2) (w 0x3431d800f0002 0x19fc00682e90002 0x302000c0010c76 0x360f38207013a)) (q (w 0x32009c3730001 0x360d78659047a 0x6e2a288130e19 0x960b3805d0565) (w 0xab401a81c30131 0x284108402d8562 0xd606380c50116 0x1c32020c1350831))))))) (q (q (q (q (q (q (w 0x962026c7410d1e 0xe74008405186ee 0x1c0c36a405b875a 0x18e066817a80bb) (w 0xd941c78451020d 0x3041df886b00e2 0x12c4357805d014a 0x1a4c35c86c30d02)) (q (w 0x1c942e6406580a2 0x14402e8693077e 0x3a40c9887880e3 0x12c08485bb0232) (w 0x6404880bf008a 0x17bc03886e70ca2 0x29436186e30792 0x1ae40da8151077e))) (q (q (w 0x17432481d70d26 0x12c402880650c66 0x30200cc6810d9e 0x6641a183850e96) (w 0xfec2d6848b00b6 0xd7423a80a70dbe 0x1b5c2e684b109f2 0x18cc3eb88010d02)) (q (w 0x19240da8151014a 0x1a4c00c80d70d9e 0x64c06c405d80a2 0x16c35b8823010a) (w 0x2041098217012a 0x176c32686810b9a 0x21040ad86d700ae 0x75c09a881b00c2)))) (q (q (q (w 0x6406b86d500ba 0x19243678151036a 0x202a00cc0510d26 0x1ada02bc3af0e6e) (w 0x794299848f0372 0xf2c37382fe80b7 0x16c27c87970dae 0x1d402f87f51046)) (q (w 0xd540f280e900ee 0x103c02c80450b76 0x173402b86d5018a 0x10a408186331002) (w 0x1ae434084b10d5e 0x192436786c30cd2 0x14434983bf014a 0x1bd42dd40578032))) (q (q (w 0x13e419283fb0812 0x1a0436b85cd0962 0x18cc0a187d71002 0x1b3c21680190c92) (w 0x16e028869300ae 0x1fd4246847900c5 0xcac03b85ad00be 0xd540f280e901c6)) (q (w 0x16402285bb05fe 0x12c437380c5081e 0x19343cb86810b9a 0x1b5402d881b0dae) (w 0x6402b80d7085a 0x1b3c3618669077e 0x14434980a50c92 0xefc351401990a6))))) (q (q (q (q (w 0x11602886930f0a 0x145c2a383b50381 0x3ca025c04b031e 0x1a4a02bc1030842) (w 0x12a02dc0510a16 0x22c02b404b808e 0x12c439851c80af 0x19740628247047a)) (q (w 0x35c35c8057014a 0x24402286c30cd2 0x1a0425886af0116 0x14434986d700b6) (w 0x4d4370404b8032 0x176328836880af 0x1b5c02587610da9 0x12e02886930032))) (q (q (w 0x10435c86e70ca1 0xda440e86c305b6 0x12c045809102a2 0x294367805b008a) (w 0x1c1436a859f0c66 0x6602886930032 0xe3c02c885705fd 0x19a440e801907ca)) (q (w 0x11402886930d86 0x1a0442887050daa 0x10602887290033 0xe3c048808b00b9) (w 0x29440e83e50182 0x19ec1be86750222 0x128c25386830cf2 0x1e00c8041000e)))) (q (q (q (w 0x4b200cc19f0b55 0xdc1b040318062 0x1063f486ba806f 0x1a52022c4ad0b9d) (w 0x2dc341404b895a 0x7e00f81fa80a3 0x1c02dc0010d09 0x18ac009863680bb)) (q (w 0x56c176802880bf 0x73c0da81d702b2 0x4c3454029826a 0x4c34a40618d7a) (w 0x15c31a40638db2 0x5c2018c0410062 0x44c1c5832f0356 0x6fc295806b0a1e))) (q (q (w 0x7ca02bc4b9078a 0x114c33540658af2 0x208434e406b84aa 0x1f1432b4071888a) (w 0x1ad4082869a80e7 0x1df203bc11700eb 0x194012407b83ce 0x198c159808d0716)) (q (w 0xa443c4402583d2 0x4c365406588de 0x4c338407d8d1a 0x1e3c352407f8ca6) (w 0x21609e86348103 0x7e12a803d003d 0x1cea01ec7c90d2d 0x1a2201bc27f006e)))))) (q (q (q (q (q (w 0x18aa043c6b30026 0xdcc044c63d0042 0x25600384d90fae 0x18ec01487d70c51) (w 0x1040ca80950ce6 0x4c3e440298f72 0xa404cc017012b 0xdd43504029800e)) (q (w 0x1e6c157409b8d22 0x9fc156823d006e 0xdd40ec862c806f 0x27604d82e7039e) (w 0x3243bd847904c1 0xecc1c3409f89fa 0x11ac23c817b09c2 0x6ec034849108c6))) (q (q (w 0x44396865d050a 0xd4c27e83e1013e 0x18ac34383a9026a 0xdc04e86950b8a) (w 0x3e4020809b039e 0x1a008c029005e 0x12b40004029812a 0x1c014802f8d2e)) (q (w 0x1a61bc8000806f 0x1c008803700c5 0x84314401181fe 0x200c00840218c76) (w 0xde1b982088023 0x20204dc87b0d0d 0x1a0c018808186f2 0x312018c04103a6)))) (q (q (q (w 0x8d43ab409d8616 0x2ac37780910116 0x27e00886e9025a 0x192c04f81ed0109) (w 0x7f402080310db2 0x9ec13c409f8022 0x1bbc048808b0eae 0x286374812d0156)) (q (w 0x28e04280230da1 0xc436c809f0142 0x4600881fd0082 0x4c1af87d70079) (w 0x4c010403d800e 0x91c32e409f800e 0xf40088373013e 0x1f7400380130f92))) (q (q (w 0x35c02586728143 0x1d5a025c0a10082 0x2ac048808b04f2 0x1a543368163025a) (w 0x1a5401886d90146 0x4405080410096 0xc61b9809e8023 0x193c1af80ff01f1)) (q (w 0xdc01e803106e6 0x1f7400380130f92 0x22626c80888097 0x12c02080d70fae) (w 0x194c01d409f800e 0x10406b809f0136 0x35c017403b8096 0x12c020803b000e))))) (q (q (q (q (w 0x40442c8078805f 0x79c05a80ab0e86 0x65a01dc3bd0bde 0x86c0f4874f0342) (w 0x1b84358811b0f4a 0x1bf4368842d0962 0xef400386830d8e 0x16541cb40798d2a)) (q (w 0x217c11883e50e62 0x10940a78049017a 0x1b84358811b0206 0x23c368842d0962) (w 0xef401d808500f2 0x1a0c33680410022 0xbc003804b0d2a 0x3ba01dc02f0242))) (q (q (w 0xec04083bd0bde 0x1a0c363866d0022 0xee025802f0d2a 0x1261a084b10d61) (w 0x12411d86470579 0x9cc2de804501d2 0x1bbc37a81430f5a 0x4425b82030156)) (q (w 0x1c02586950d06 0x116017864b0076 0x114042881b0da1 0x192c01d86d90082) (w 0x91c08e403b805e 0x1243ab82750116 0x19b405586ef0182 0x136a020c8190d8e)))) (q (q (q (w 0x14fc00e8053054e 0x40c21284a10a2e 0x206402084b10d62 0x1b1c336801101ea) (w 0x12c01786950d06 0xc2008c03b000e 0xa3c00b401d807a 0xbc0448006805f)) (q (w 0x7600e8017003a 0x4342871d0041 0x76003801d095a 0x861f7833b0065) (w 0xbe1b9864f01f1 0x4c3e4801d026e 0x194c07c401d800e 0x12dc256837e8063))) (q (q (w 0x76003801d07be 0x189c123823d00f5 0xce0f382070406 0x1ccc0bf827500f5) (w 0x3401982b1055a 0x79c10382030c4e 0x1e3c2568050801b 0xde00e80368067)) (q (w 0xcc099887b0f1d 0x4ea019c01d006e 0xde43c740138026 0x74019800700b6) (w 0xce3638042803b 0x740258695077a 0xde00e81210022 0xdc03183bf0065)))))))) (q (q (q (q (q (q (w 0x4600e80070022 0x443528069000d 0x4600e80370db2 0x76008880300ad) (w 0x5a019c0710209 0x52014c01d0052 0xa9400384b70406 0x1a4200ac0110496)) (q (w 0x17c04a86970046 0x1f40e98029002a 0x74003880300c2 0x1d5c0d381e0802b) (w 0x1bbc05580910116 0x8e0f3812d0f52 0x57431781ed0d95 0xf7c011810500ea))) (q (q (w 0x5600e80150022 0x76152815d0209 0x5a011c1cd05ad 0x16c36e802986e6) (w 0x217a01bc0070dba 0xbfc3e1803f008e 0x6241c7804d006a 0x6fc1e2852b015a)) (q (w 0x196c09584ca8077 0x2602682c70012 0x190422781b50919 0x2412a806b0cd6) (w 0x65423581510962 0x6241c7850f068a 0x1941e2852b015a 0xf0401b80ff037e)))) (q (q (q (w 0x4400a84b9000e 0x24327803a8013 0x5407f84b90782 0x2600380990022) (w 0xa940ae87b70125 0xfbc19d8024806f 0x113c0118087083e 0xacc045838f01f6)) (q (w 0x1fc10e808d0cc6 0x82011c00700b6 0x15cc29d802b083e 0xdc011854b0a86) (w 0xac40a5800d0342 0xa94125873f02ba 0x1c00a80110012 0x361ef80328013))) (q (q (w 0x17bc3b684b100dd 0xefc17d876707fe 0x1d5c09481050dc6 0x1c006805b0156) (w 0x8e37580c28043 0x1b42af829301cd 0x17bc1f3851d072a 0x31438880c105be)) (q (w 0xd8c1df816f02da 0x8408280a50dc6 0x4400a8009001a 0x260088009003a) (w 0x2404d8375012d 0x56007886c801b 0x5600a83790c75 0x18ea00ec37900b5))))) (q (q (q (q (w 0xdd431e4021828e 0x940078214804b 0x2400380970fae 0x3c0098016801f) (w 0x11c2007c009000e 0x15ac2d3851705be 0x8c06a854d0a96 0xa2414885630196)) (q (w 0xf3424f82c906b6 0x29425c858f0f16 0x5e052809c8027 0x8e3d4818b0259) (w 0x75c15d84b107f5 0x6d4000829b09f6 0x18fc35385c70c5a 0x6540038151002a))) (q (q (w 0x5600e80068003 0x1ec25880050d31 0x16c00a869d03ee 0x8c3b383fd03ea) (w 0x374061828b002e 0x79c3d486ef01a6 0x29440080130002 0x240088007001e)) (q (w 0x52c3e680a88003 0x5741258555014a 0x40458091054a 0x21ea000c50b0022) (w 0x4006400586ea 0xb2c2f080568003 0x13c01a4009800e 0x2432d800d8f86)))) (q (q (q (w 0xe2c0ba83c50962 0xcbc0df838f1032 0x2607f81270a56 0xcbc006400f8cea) (w 0xf14295838f0716 0x3fc007800d837e 0x1400080090c9e 0x92c00c40058022)) (q (w 0x9a004c507003e 0x161418f80090162 0x12e4010824b0de2 0x7c433d864f07be) (w 0x441bc835f000e 0x1a62004c0050002 0x12c403383290bba 0x19d407e856b0036))) (q (q (w 0x1bac1b482890522 0x200400683c90e46 0x12e4052878b079a 0x14004807300e2) (w 0x74002c0010022 0x92c0164009800e 0x1c03f807d0052 0x4008800700b6)) (q (w 0xc7c0f1400d800a 0x1c21280d10016 0x196c001400f8496 0x4400784b10496) (w 0x78a001c00d0002 0x1094081800b0a46 0x8ec1114007800e 0x1a6401c80070c5a)))))) (q (q (q (q (w 0x18fc27d84b100ee 0x65435385b70b8e 0x140088003020a 0x29420788010012) (w 0xd2a001c001001a 0xefc1f380590b12 0xbf417d86610d3a 0x4052840f0006)) (q (w 0x1402e8009001a 0x5ca001c4a90003 0x40d140058002 0x60008054800f) (w 0xba004c05b0d01 0x25c07f803101fe 0x2c002863a8017 0xa3c00086288017))) (q (q (w 0x36041800b06e6 0x3e006828f0d0d 0x3400780010c55 0x2e0c282cd0016) (w 0xcc003400d8e3a 0x2c2f580078016 0x34000862c8017 0x64400580070d46)) (q (w 0x1e1ba80018016 0x1e003887b0001 0x1a005c3790001 0x7c4010400d8266) (w 0xd7c000800d0016 0x2c3404007800e 0x6000837d000e 0xc00080050011)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h36 h42 h56 h59 h64 h79 h81 h100 h108 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2713033 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1335 u89 89),Z2610,Z4029⟩,⟨(R u1 Z415 1),(R u15 Z1561 15),Z2849,(R Z4121 u42 42)⟩,⟨Z897,(R u101 Z1889 101),Z3306,Z897⟩,⟨(R u21 Z1078 21),(R u37 Z2278 37),Z3670,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z40 1),Z1427,Z2651,Z4047⟩,⟨(R u15 (R u12 Z517 12) 15),Z1597,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4137 u56 56)⟩,⟨Z944,(R u101 Z1934 101),Z3376,Z944⟩,⟨(R u21 Z1131 21),Z2367,Z3820,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1504,Z2700,Z4071⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1657,(R u57 Z3118 57),(R Z4155 u56 56)⟩,⟨(R Z988 u81 81),(R u101 Z1998 101),Z3506,(R Z988 u81 81)⟩,⟨Z1190,Z2390,Z3944,Z1190⟩⟩,⟨⟨Z288,Z1536,Z2793,Z4091⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R Z1787 u36 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R u15 Z746 15) u16 16) u143 143)⟩,⟨Z1041,Z2188,Z3609,Z1041⟩,⟨Z1225,Z2437,Z3999,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2617 u179 179),Z4034⟩,⟨(R u12 Z460 12),(R u15 Z1569 15),Z2906,Z4125⟩,⟨Z903,(R u101 Z1894 101),Z3317,Z903⟩,⟨(R u21 Z1085 21),Z2329,Z3696,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1443 u76 76),(R u100 Z2676 100),(R Z4054 u42 42)⟩,⟨(R u12 Z521 12),(R (R (R Z1627 u16 16) u28 28) u160 160),(R u122 (R u121 Z2976 121) 122),Z4141⟩,⟨Z956,Z1957,Z3412,Z956⟩,⟨(R u21 Z1142 21),Z2371,Z3854,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1512,(R u37 (R u21 Z2720 21) 37),Z4076⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),Z3168,Z4159⟩,⟨Z1001,Z2026,Z3522,Z1001⟩,⟨(R Z1204 u56 56),(R u15 Z2395 15),Z3953,(R Z1204 u56 56)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1540,Z2804,Z4097⟩,⟨Z817,(R u100 Z1801 100),(R (R Z3260 u123 123) u125 125),Z817⟩,⟨(R u21 Z1049 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3633,(R u21 Z1049 21)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z4009 u56 56),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1388 u89 89),(R (R Z2641 u113 113) u123 123),(R Z4039 u42 42)⟩,⟨(R u12 Z473 12),(R u15 Z1573 15),Z2910,(R Z4129 u56 56)⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),Z3322,Z921⟩,⟨(R u85 Z1107 85),Z2344,Z3746,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1455 21),(R u100 Z2681 100),Z4060⟩,⟨(R u15 Z530 15),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u122 (R u121 Z2980 121) 122),Z4146⟩,⟨Z967,(R u37 Z1961 37),Z3447,Z967⟩,⟨(R u85 Z1166 85),Z2375,Z3904,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1516,Z2770,(R Z4082 u42 42)⟩,⟨Z701,(R (R Z1734 u36 36) u42 42),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4163 u56 56)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2051,Z3546,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1215,Z2414,Z3960,Z1215⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z1551,(R Z2829 u56 56),Z4101⟩,⟨(R (R Z825 u76 76) u79 79),(R u108 (R u100 Z1849 100) 108),Z3293,(R (R Z825 u76 76) u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z2250 108),Z3642,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u57 Z1254 57),Z2548,Z4017,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1393 u89 89) u123 123),(R Z2645 u123 123),Z4043⟩,⟨Z512,Z1584,(R u57 Z2925 57),Z4133⟩,⟨(R Z934 u81 81),(R u37 Z1908 37),Z3327,(R Z934 u81 81)⟩,⟨(R u85 Z1112 85),Z2358,Z3810,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1496 u89 89) u125 125),(R u100 Z2689 100),Z4065⟩,⟨Z558,Z1650,(R u57 Z3106 57),Z4151⟩,⟨Z980,(R u37 Z1971 37),Z3495,Z980⟩,⟨(R u85 Z1171 85),(R u15 Z2386 15),Z3913,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1525,(R Z2777 u56 56),Z4086⟩,⟨Z722,Z1763,Z3211,Z4167⟩,⟨Z1029,(R u57 Z2076 57),Z3553,Z1029⟩,⟨Z1220,(R Z2430 u79 79),Z3987,Z1220⟩⟩,⟨⟨Z406,Z1557,Z2839,(R Z4117 u42 42)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1867 100),Z3299,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1068 85),(R u108 (R u100 Z2260 100) 108),Z3663,(R u85 Z1068 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),Z4025,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1341,Z2613,Z4031⟩,⟨(R u65 Z434 65),Z1562,Z2858,(R Z4122 u42 42)⟩,⟨Z898,(R u101 Z1890 101),Z3308,Z898⟩,⟨(R u21 Z1080 21),(R u37 Z2290 37),Z3689,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z43 1),Z1431,Z2656,Z4048⟩,⟨(R u15 (R u12 Z518 12) 15),(R Z1600 u79 79),(R u122 (R u121 Z2973 121) 122),Z4138⟩,⟨Z945,(R u101 Z1937 101),Z3382,Z945⟩,⟨(R u21 Z1132 21),Z2368,Z3823,(R u21 Z1132 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1507,(R u37 (R u21 Z2710 21) 37),Z4073⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1658,Z3158,Z4156⟩,⟨Z989,(R u101 Z2000 101),Z3517,Z989⟩,⟨Z1193,(R u15 Z2391 15),(R Z3950 u42 42),Z1193⟩⟩,⟨⟨Z291,Z1537,Z2794,Z4092⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R Z1788 u36 36),Z3257,(R (R (R u15 Z747 15) u16 16) u143 143)⟩,⟨(R u21 Z1044 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3610,(R u21 Z1044 21)⟩,⟨Z1226,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4001,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2618 u59 59) u179 179),Z4035⟩,⟨(R u12 Z462 12),(R u15 Z1570 15),Z2907,Z4126⟩,⟨Z904,(R u101 Z1896 101),Z3318,Z904⟩,⟨(R u85 Z1103 85),Z2332,Z3697,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1444 u76 76),Z2678,Z4055⟩,⟨(R u12 Z522 12),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u122 (R u121 Z2977 121) 122),Z4142⟩,⟨Z957,Z1958,Z3417,Z957⟩,⟨(R u21 Z1144 21),Z2372,Z3866,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1513,(R u101 (R u85 Z2736 85) 101),Z4077⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1678 1) 37),Z3178,Z4160⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R Z2034 u36 36) u56 56),Z3524,(R (R Z1010 u28 28) u148 148)⟩,⟨(R Z1205 u56 56),Z2399,Z3954,(R Z1205 u56 56)⟩⟩,⟨⟨Z359,Z1541,Z2806,Z4098⟩,⟨Z818,Z1808,(R Z3261 u125 125),Z818⟩,⟨(R u21 Z1050 21),(R u108 Z2201 108),Z3635,(R u21 Z1050 21)⟩,⟨(R u57 Z1245 57),(R u108 Z2468 108),Z4011,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1389 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),Z4040⟩,⟨(R Z484 u42 42),Z1575,Z2911,Z4130⟩,⟨Z923,Z1905,Z3323,Z923⟩,⟨(R u85 Z1108 85),Z2345,Z3747,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1456 21),(R u100 Z2683 100),Z4062⟩,⟨(R u15 Z531 15),Z1641,(R u122 (R u121 Z2981 121) 122),Z4147⟩,⟨Z970,(R u37 Z1962 37),Z3488,Z970⟩,⟨(R u85 Z1167 85),Z2382,(R Z3907 u42 42),(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1517,Z2771,Z4083⟩,⟨Z712,(R u100 Z1750 100),(R (R Z3183 u58 58) u190 190),(R Z4164 u56 56)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z2054 100),Z3547,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1217,Z2416,Z3981,Z1217⟩⟩,⟨⟨Z402,Z1553,(R Z2830 u56 56),(R Z4114 u42 42)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 (R u100 Z1853 100) 108),Z3294,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1060 85),(R u108 (R u100 Z2251 100) 108),Z3649,(R u85 Z1060 85)⟩,⟨Z1256,(R (R Z2562 u58 58) u178 178),Z4020,Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1421,(R (R Z2646 u113 113) u123 123),Z4044⟩,⟨(R u15 (R u12 Z513 12) 15),Z1586,(R u57 Z2926 57),Z4134⟩,⟨Z936,(R u37 Z1910 37),Z3328,Z936⟩,⟨Z1128,Z2361,Z3816,Z1128⟩⟩,⟨⟨(R u1 Z104 1),Z1500,(R u100 Z2690 100),(R Z4068 u42 42)⟩,⟨(R (R Z560 u76 76) u79 79),Z1654,(R u57 Z3111 57),Z4152⟩,⟨Z982,(R u37 Z1972 37),Z3500,Z982⟩,⟨Z1182,Z2387,Z3915,Z1182⟩⟩,⟨⟨(R Z272 u5 5),Z1527,Z2790,Z4087⟩,⟨Z723,Z1765,(R (R (R Z3232 u59 59) u64 64) u191 191),Z723⟩,⟨Z1037,(R u57 Z2080 57),Z3598,Z1037⟩,⟨Z1221,(R Z2432 u79 79),Z3989,Z1221⟩⟩,⟨⟨(R u1 Z408 1),Z1558,Z2840,(R Z4118 u42 42)⟩,⟨Z883,(R u37 Z1876 37),Z3300,Z883⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u108 (R u100 Z2263 100) 108),Z3665,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2590 u113 113),Z4026,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1358,(R (R Z2615 u59 59) u179 179),Z4032⟩,⟨(R u65 Z443 65),(R u15 Z1563 15),Z2888,(R Z4123 u42 42)⟩,⟨Z899,(R u101 Z1891 101),Z3310,Z899⟩,⟨(R u21 Z1081 21),(R u101 Z2317 101),Z3690,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1433,Z2662,Z4049⟩,⟨(R u15 (R u12 Z519 12) 15),Z1606,(R u122 (R u121 Z2974 121) 122),Z4139⟩,⟨Z946,(R u101 Z1938 101),Z3385,Z946⟩,⟨(R u21 Z1133 21),Z2369,Z3824,(R u21 Z1133 21)⟩⟩,⟨⟨Z141,Z1510,(R u37 (R u21 Z2716 21) 37),Z4074⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z3166,Z4157⟩,⟨Z992,Z2011,Z3519,Z992⟩,⟨Z1196,(R u15 Z2392 15),Z3951,Z1196⟩⟩,⟨⟨(R u15 Z309 15),Z1538,Z2795,Z4093⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u100 Z1797 100),(R (R Z3258 u123 123) u125 125),(R (R (R u15 Z748 15) u16 16) u143 143)⟩,⟨(R u21 Z1045 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3613,(R u21 Z1045 21)⟩,⟨Z1228,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4003,Z1228⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2630,Z4036⟩,⟨(R u12 Z470 12),Z1571,Z2908,Z4127⟩,⟨Z906,(R u101 Z1898 101),Z3319,Z906⟩,⟨(R u85 Z1104 85),Z2333,Z3703,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1446 u76 76),(R u100 Z2679 100),Z4056⟩,⟨(R u15 Z525 15),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u122 (R u121 Z2978 121) 122),Z4143⟩,⟨Z959,(R u37 Z1959 37),Z3445,Z959⟩,⟨(R u85 Z1156 85),Z2373,Z3868,(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1514,(R u101 (R u85 Z2742 85) 101),Z4078⟩,⟨Z654,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4161⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2043 100),Z3525,(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1206 u56 56),(R u15 Z2401 15),Z3958,(R Z1206 u56 56)⟩⟩,⟨⟨Z360,Z1542,Z2823,Z4099⟩,⟨Z819,Z1811,(R (R Z3263 u123 123) u125 125),Z819⟩,⟨(R u21 Z1052 21),Z2214,Z3639,(R u21 Z1052 21)⟩,⟨(R u57 Z1248 57),Z2485,Z4013,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1390 u89 89) u123 123),(R Z2643 u113 113),Z4041⟩,⟨Z492,Z1580,(R u57 Z2923 57),Z4131⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),Z3324,(R Z930 u81 81)⟩,⟨(R u85 Z1109 85),(R Z2351 u42 42),Z3749,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1462 21),(R u100 Z2685 100),Z4063⟩,⟨Z532,Z1643,(R u122 (R u121 Z2982 121) 122),Z4148⟩,⟨Z971,(R u37 Z1969 37),Z3489,Z971⟩,⟨(R u85 Z1168 85),Z2383,Z3908,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1518,Z2773,Z4084⟩,⟨Z719,(R u100 Z1751 100),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4165⟩,⟨Z1016,(R u100 Z2056 100),Z3548,Z1016⟩,⟨Z1218,Z2420,Z3983,Z1218⟩⟩,⟨⟨Z404,Z1554,Z2837,(R Z4115 u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 (R u100 Z1861 100) 108),Z3295,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1062 85),(R u108 (R u100 Z2254 100) 108),Z3651,(R u85 Z1062 85)⟩,⟨Z1288,(R (R Z2563 u58 58) u178 178),(R Z4023 u42 42),Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1422,Z2647,Z4045⟩,⟨(R u12 Z515 12),Z1588,(R u57 Z2927 57),Z4135⟩,⟨Z941,(R u37 Z1911 37),Z3351,Z941⟩,⟨Z1129,Z2362,Z3817,Z1129⟩⟩,⟨⟨(R u65 Z116 65),Z1501,Z2691,Z4069⟩,⟨(R u12 Z567 12),Z1655,(R u57 Z3112 57),Z4153⟩,⟨(R Z983 u81 81),(R u101 Z1987 101),Z3501,(R Z983 u81 81)⟩,⟨Z1187,Z2388,Z3916,Z1187⟩⟩,⟨⟨Z284,Z1529,Z2791,Z4088⟩,⟨(R u15 Z743 15),Z1782,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u15 Z743 15)⟩,⟨Z1038,(R Z2086 u42 42),Z3602,Z1038⟩,⟨Z1223,(R Z2434 u79 79),(R Z3995 u42 42),Z1223⟩⟩,⟨⟨(R u1 Z411 1),(R u15 Z1559 15),Z2841,(R Z4119 u42 42)⟩,⟨Z894,(R u37 Z1880 37),Z3304,Z894⟩,⟨Z1076,(R u108 (R u100 Z2266 100) 108),Z3666,Z1076⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2594,Z4027,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2616 u59 59) u179 179),Z4033⟩,⟨Z459,(R u15 Z1565 15),Z2889,Z4124⟩,⟨Z901,(R u101 Z1892 101),Z3313,Z901⟩,⟨(R u21 Z1083 21),(R (R Z2325 u105 105) u125 125),Z3694,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1438,Z2674,Z4051⟩,⟨(R u12 Z520 12),Z1608,(R u122 (R u121 Z2975 121) 122),Z4140⟩,⟨Z954,(R u101 Z1941 101),Z3386,Z954⟩,⟨(R u21 Z1140 21),Z2370,Z3825,(R u21 Z1140 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1511,(R u37 (R u21 Z2719 21) 37),(R Z4075 u56 56)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z3167,Z4158⟩,⟨Z995,Z2020,Z3521,Z995⟩,⟨Z1199,Z2394,Z3952,Z1199⟩⟩,⟨⟨(R Z323 u5 5),Z1539,Z2802,(R Z4095 u56 56)⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u100 Z1799 100),(R (R Z3259 u123 123) u125 125),(R (R (R u15 Z749 15) u16 16) u143 143)⟩,⟨(R u21 Z1046 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3632,(R u21 Z1046 21)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4005,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1375,Z2639,Z4037⟩,⟨(R u12 Z471 12),(R u15 Z1572 15),Z2909,Z4128⟩,⟨Z920,(R u101 Z1901 101),Z3321,Z920⟩,⟨(R u85 Z1106 85),Z2343,Z3742,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1449 21),Z2680,Z4059⟩,⟨Z528,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u122 (R u121 Z2979 121) 122),Z4145⟩,⟨Z962,(R u37 Z1960 37),Z3446,Z962⟩,⟨(R u85 Z1157 85),Z2374,Z3901,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1515,Z2753,(R Z4081 u42 42)⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4162 u56 56)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2049 100),Z3545,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1213,Z2411,Z3959,Z1213⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z1546,Z2824,Z4100⟩,⟨Z823,Z1817,Z3292,Z823⟩,⟨(R u21 Z1057 21),(R (R Z2222 u105 105) u123 123),Z3641,(R u21 Z1057 21)⟩,⟨(R u57 Z1251 57),(R u57 Z2490 57),Z4015,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1391 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z4042⟩,⟨Z502,Z1583,(R u57 Z2924 57),Z4132⟩,⟨(R Z933 u81 81),(R u37 Z1907 37),Z3325,(R Z933 u81 81)⟩,⟨(R u85 Z1111 85),(R Z2354 u42 42),Z3756,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1475 85),Z2686,Z4064⟩,⟨Z554,Z1646,Z3052,Z4149⟩,⟨Z979,(R u37 Z1970 37),Z3491,Z979⟩,⟨(R u85 Z1170 85),Z2385,Z3909,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1519,(R Z2776 u56 56),Z4085⟩,⟨Z720,(R u100 Z1752 100),(R Z3208 u125 125),Z4166⟩,⟨Z1026,Z2057,Z3550,Z1026⟩,⟨Z1219,Z2425,Z3985,Z1219⟩⟩,⟨⟨Z405,(R u15 Z1556 15),Z2838,(R Z4116 u42 42)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u108 (R u100 Z1862 100) 108),Z3298,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1066 85),(R u108 (R u100 Z2257 100) 108),Z3661,(R u85 Z1066 85)⟩,⟨Z1305,(R (R Z2565 u58 58) u178 178),Z4024,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1425,Z2649,(R Z4046 u56 56)⟩,⟨(R u12 Z516 12),Z1592,(R u57 Z2928 57),Z4136⟩,⟨Z943,(R u37 Z1913 37),Z3353,Z943⟩,⟨(R u21 Z1130 21),Z2365,Z3818,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1503,(R u100 Z2692 100),Z4070⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z1656,(R u57 Z3117 57),(R Z4154 u56 56)⟩,⟨(R Z985 u81 81),(R u101 Z1995 101),Z3505,(R Z985 u81 81)⟩,⟨Z1188,(R u15 Z2389 15),Z3943,Z1188⟩⟩,⟨⟨Z287,Z1530,Z2792,Z4089⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1785,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R u15 Z745 15) u16 16) u143 143)⟩,⟨Z1040,Z2170,Z3608,Z1040⟩,⟨Z1224,Z2435,Z3997,Z1224⟩⟩,⟨⟨(R u1 Z414 1),Z1560,Z2842,(R (R Z4120 u42 42) u56 56)⟩,⟨Z896,(R u37 (R Z1888 u5 5) 37),Z3305,Z896⟩,⟨(R u21 Z1077 21),(R u108 (R Z2272 u76 76) 108),Z3668,(R u21 Z1077 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2604,Z4028,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
