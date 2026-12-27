import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12215148598) (lf 57349) (lf 57349)) (lf 10920688686960707141640) (lf 9445602264933595545776) (lf 141304291885248)) (node (node (lf 110511187435657) (lf 1884355) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 14966989007) (lf 3309875)) (node (lf 204807) (lf 1107989974287311026) (lf 8634112179769926238370) (lf 3539287)) (node (lf 4362346527) (lf 139100905906333) (lf 1007715) (lf 100065222246416))) (node (node (node (lf 1409359877) (lf 2064419) (lf 1409359877) (lf 1409359877)) (lf 385059) (lf 11953940561512800755716) (lf 3211529)) (node (node (lf 96217938911367) (lf 16913301604) (lf 96217938911367) (lf 96217938911367)) (lf 4362477613) (lf 663569) (lf 3277117)) (node (lf 119309428007061) (lf 136902151184565) (lf 16711999717) (lf 3457381)) (node (lf 106113677861009) (lf 69823216607263) (lf 17114783927) (lf 98966247473176))) (node (node (node (lf 319495) (lf 100067638165556) (lf 319495) (lf 319495)) (lf 7315267629) (lf 14564270279) (lf 3277083)) (node (lf 172051) (lf 3691421747) (lf 16644776088) (lf 3227973)) (node (lf 51129237069845) (lf 8254873627) (lf 909419) (lf 3539313)) (node (lf 29140078338053) (lf 140200551833775) (lf 8523833403) (lf 98966515908636))) (node (node (node (lf 40134926016521) (lf 12214689846) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488437388) (lf 5436448837) (lf 3260711)) (node (lf 29139004465157) (lf 1387141674136125460) (lf 139103053766813) (lf 3244363)) (node (lf 10551816850933027127310) (lf 11658630518499183001628) (lf 8523735087) (lf 3342715)) (node (lf 10846892702916925472774) (lf 1441187618913386528) (lf 210015244730430) (lf 100066161770526)))) (node (node (node (node (lf 1161947396767268868) (lf 13422362659) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1333091880732491784) (lf 9445602263833815416992) (lf 3187075)) (node (node (lf 15944059559941) (lf 17047249022) (lf 15944059559941) (lf 15944059559941)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 3506485)) (node (lf 253959) (lf 106115288719541) (lf 59930162274341) (lf 3408225)) (node (lf 2214797329) (lf 35738356244511) (lf 2056439) (lf 125353990062096))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 5302198343) (lf 3522833)) (node (node (lf 927837191354310790) (lf 16644882552) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288670225) (lf 114912791199888) (lf 3211583)) (node (lf 972878684850651272) (lf 106115288604825) (lf 16711999657) (lf 3260781)) (node (lf 417827) (lf 106115691405471) (lf 3080313) (lf 109961363914776))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 4094009357) (lf 647245) (lf 3522847)) (node (lf 14161191059) (lf 92484965266054652776169490) (lf 14967087323) (lf 3211591)) (node (lf 103914386186381) (lf 16845889723) (lf 1958123) (lf 3252619)) (node (lf 88255274414894044026257412) (lf 9371810785588751548590) (lf 16980598971) (lf 109961632350236))) (node (node (node (lf 79791760605864921497911300) (lf 139650191573046) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719375) (lf 7315628109) (lf 3408169)) (node (lf 83417800140907063963435012) (lf 103915996881045) (lf 140202699514015) (lf 3359055)) (node (lf 122608365592719) (lf 103916399665309) (lf 140203773255855) (lf 3408255)) (node (lf 100616656707719) (lf 106115691389105) (lf 140203773386943) (lf 125354929586206)))) (node (node (node (node (lf 1597573) (lf 1884195) (lf 1597573) (lf 1597573)) (lf 11342766217) (lf 1859779) (lf 3260675)) (node (node (lf 112710479126669) (lf 15772221512) (lf 112710479126669) (lf 112710479126669)) (lf 3288719401) (lf 663631) (lf 3424567)) (node (lf 1253401) (lf 106115288719529) (lf 13134568224772871192612) (lf 3514795)) (node (lf 88521357631641) (lf 69823350956087) (lf 2056371) (lf 136349106503696))) (node (node (node (lf 11074084997) (lf 109962437656616) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 927851487757353094) (lf 3326231)) (node (node (lf 82209907429028706310520840) (lf 16644923512) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 106114751766697) (lf 186923151294484) (lf 3375425)) (node (lf 10404369013426366930962) (lf 9150449853405433594024) (lf 15369576617) (lf 3285391)) (node (lf 1466531) (lf 140200686117047) (lf 16712130745) (lf 15771828248))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (lf 11879686285) (lf 1695949) (lf 3293473)) (node (lf 1677893651) (lf 12550856883) (lf 1810525) (lf 3375433)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 7315693645) (lf 3449251)) (node (lf 125906229502117) (lf 35738356260897) (lf 1153060609606910140) (lf 15771861020))) (node (node (node (lf 110510650499207) (lf 15436611648) (lf 110510650499207) (lf 110510650499207)) (lf 7449468967) (lf 15906480269) (lf 3522857)) (node (lf 86321931657349) (lf 846776247694688404) (lf 23623073872) (lf 3473749)) (node (lf 999903581619609742) (lf 106115557138589) (lf 7449747505) (lf 3539327)) (node (lf 127005875364007) (lf 106115557171377) (lf 9445881521099197104318) (lf 136350046027806)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 4899512325) (lf 3416479)) (node (node (lf 25840603766799) (lf 15436906596) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605737) (lf 663629) (lf 3359035)) (node (lf 18143619751945) (lf 136901614297257) (lf 1062975421309026468) (lf 3309923)) (node (lf 106113677910169) (lf 69823216705591) (lf 17114800375) (lf 86871619387416))) (node (node (node (lf 73735) (lf 15771959336) (lf 73735) (lf 73735)) (lf 1053944579064430754) (lf 1477224663142154308) (lf 3473689)) (node (node (lf 7674638256168252850316) (lf 17047576702) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 797232803100295312) (lf 2801734) (lf 3506497)) (node (lf 102815008776339) (lf 4228358203) (lf 126459139653800) (lf 3441009)) (node (lf 55528357437477) (lf 105015911309471) (lf 16711884985) (lf 86871887822876))) (node (node (node (lf 22541666164741) (lf 13087719478) (lf 22541666164741) (lf 22541666164741)) (lf 15906218149) (lf 1794255) (lf 3326245)) (node (lf 29139004497941) (lf 33538661834789) (lf 761933) (lf 3490121)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 139104127590573) (lf 3187075)) (node (lf 8412526037914533249156) (lf 1441187619047702576) (lf 2089087) (lf 10603487262))) (node (node (node (lf 110510650499205) (lf 16913006656) (lf 110510650499205) (lf 110510650499205)) (lf 11879702671) (lf 7449747535) (lf 3260715)) (node (lf 702645114753925252) (lf 4228309031) (lf 193520221159456) (lf 3408215)) (node (lf 2214846493) (lf 139101174472861) (lf 1657385143260282928) (lf 9663963152)) (node (lf 8486322024707295297670) (lf 141300197695665) (lf 141304359002305) (lf 11275624488))))) (node (node (node (node (node (lf 155653) (lf 12885426211) (lf 155653) (lf 155653)) (lf 1333091880732508196) (lf 9445602264933595545760) (lf 141304291852480)) (node (node (lf 110512261177481) (lf 1925315) (lf 110512261177481) (lf 110512261177481)) (lf 12819226767) (lf 14966972615) (lf 3375413)) (node (lf 450585) (lf 1107986675685277862) (lf 1876069) (lf 3359067)) (node (lf 2214830105) (lf 9298023808194401632412) (lf 1007667) (lf 105562780467216))) (node (node (node (lf 2483101701) (lf 2064547) (lf 2483101701) (lf 2483101701)) (lf 483375) (lf 125907840344261) (lf 3293449)) (node (node (lf 113810124955783) (lf 139653278580836) (lf 113810124955783) (lf 113810124955783)) (lf 3288702993) (lf 114912858284177) (lf 3309885)) (node (lf 828750302635262088) (lf 101716973658265) (lf 15504023753) (lf 3506533)) (node (lf 1335331) (lf 96111964126363120197550110) (lf 16577781943) (lf 100065759117336))) (node (node (node (lf 581639) (lf 105565196386356) (lf 581639) (lf 581639)) (lf 4094009381) (lf 14564270277) (lf 3326235)) (node (lf 221203) (lf 3959857203) (lf 1794139) (lf 3260741)) (node (lf 33537319477269) (lf 94905178124558541550665754) (lf 876643) (lf 3359091)) (node (lf 55528894341157) (lf 140200551833759) (lf 13946306040904549089338) (lf 100066027552796))) (node (node (node (lf 40134926082057) (lf 15772074038) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 6241787981) (lf 3309863)) (node (lf 1946329093) (lf 1387137825643986964) (lf 139103053652125) (lf 3260747)) (node (lf 122608365609119) (lf 106115557187765) (lf 13503584176538449985582) (lf 3416479)) (node (lf 10846928735012479320070) (lf 106115691421881) (lf 210015244632126) (lf 105563719991326)))) (node (node (node (node (lf 1106053) (lf 13423108168) (lf 1106053) (lf 1106053)) (lf 11342766245) (lf 1614019) (lf 3195139)) (node (node (lf 9887797121271134789636) (lf 125357748158536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1450033) (lf 1712209) (lf 3522869)) (node (lf 450591) (lf 101717107974313) (lf 1603340847750594628) (lf 3440993)) (node (lf 4362346521) (lf 69823350956091) (lf 2023635) (lf 15436218384))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 4899528711) (lf 3178773)) (node (node (lf 1187857) (lf 2064614) (lf 1187857) (lf 1187857)) (lf 4362477585) (lf 119860928987282) (lf 3244351)) (node (lf 972878685320454280) (lf 136902151184553) (lf 15503794345) (lf 3309933)) (node (lf 811043) (lf 140200686117051) (lf 3080313) (lf 125354526933016))) (node (node (node (lf 11208351879) (lf 15436513332) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 745551) (lf 3211553)) (node (lf 12013756563) (lf 12282405043) (lf 14832853203) (lf 3227975)) (node (lf 121506572230797) (lf 12550824091) (lf 1925347) (lf 3375481)) (node (lf 99517413531813) (lf 9371810785588751483038) (lf 17114816699) (lf 125354795368476))) (node (node (node (lf 79791760605869319544422404) (lf 13087801408) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 7449485359) (lf 15906513101) (lf 3424553)) (node (lf 86321931657363) (lf 846777897163571364) (lf 139652943790286) (lf 3375445)) (node (lf 855771900802187406) (lf 139100906021045) (lf 1076488969238724782) (lf 3441023)) (node (lf 127005875314855) (lf 141300197744825) (lf 9445881521099734106334) (lf 15436333086)))) (node (node (node (node (lf 1204359) (lf 1884323) (lf 1204359) (lf 1204359)) (lf 11342749833) (lf 1613893) (lf 3293443)) (node (node (lf 112710479093893) (lf 136352864600136) (lf 112710479093893) (lf 112710479093893)) (lf 35737416622097) (lf 5436465169) (lf 3473719)) (node (lf 2214797333) (lf 106115288719513) (lf 1603340847750348836) (lf 3539297)) (node (lf 88521357631633) (lf 35738356146207) (lf 1859763) (lf 16912613392))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 1646665) (lf 3375385)) (node (node (lf 79724190736521) (lf 2064491) (lf 79724190736521) (lf 79724190736521)) (lf 106114751766673) (lf 22817767444) (lf 3408193)) (node (lf 87421711769747) (lf 9150418326558640242840) (lf 16711753897) (lf 3342703)) (node (lf 1859747) (lf 106115691307167) (lf 17249018073) (lf 136349643374616))) (node (node (node (lf 40133315338247) (lf 16912908340) (lf 40133315338247) (lf 40133315338247)) (lf 15906250925) (lf 1679555) (lf 3326241)) (node (lf 29139004465171) (lf 12282388627) (lf 761947) (lf 3408201)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 7315693613) (lf 3473785)) (node (lf 125906229436549) (lf 35738356162593) (lf 1153060609606779068) (lf 136349911810076))) (node (node (node (lf 92919001325703) (lf 12885778496) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 8707854109071898083468) (lf 3162411)) (node (lf 99516339658901) (lf 846777897163456660) (lf 193520221159456) (lf 3490133)) (node (lf 999903581552459918) (lf 139101174472885) (lf 7315529777) (lf 83572547584016)) (node (lf 127005875298439) (lf 141300197728441) (lf 9445881518900173848766) (lf 16912728094)))) (node (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 385069) (lf 6778626117) (lf 3547567)) (node (node (lf 87420906365063) (lf 15301697636) (lf 87420906365063) (lf 87420906365063)) (lf 26941055115281) (lf 663625) (lf 3178813)) (node (lf 1261025489527668744) (lf 136901614297241) (lf 16040911015) (lf 3342691)) (node (lf 106113677910161) (lf 69823216705567) (lf 16712130791) (lf 10200834072))) (node (node (node (lf 2617319431) (lf 136350717116456) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 1477220814650114056) (lf 3522841)) (node (node (lf 7674638256168252850312) (lf 16913465464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 864788446912512144) (lf 136903761928345) (lf 3522881)) (node (lf 981886983818403986) (lf 4094124083) (lf 136354744303784) (lf 3457393)) (node (lf 29139809902597) (lf 140200551866551) (lf 1153058410315055288) (lf 10469269532))) (node (node (node (lf 40134925950981) (lf 109963377180726) (lf 40134925950981) (lf 40134925950981)) (lf 12684992653) (lf 1925327) (lf 3162407)) (node (lf 1946361877) (lf 29140480991253) (lf 761885) (lf 3539273)) (node (lf 1302559) (lf 33538661785629) (lf 1067481769849749676) (lf 3219847)) (node (lf 1368103) (lf 1441187619047702560) (lf 69827243663423) (lf 10940039198))) (node (node (node (lf 92919001325701) (lf 139650862661696) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 7449731143) (lf 3309867)) (node (lf 810733704834072708) (lf 1396149973036711974) (lf 1859683) (lf 3424599)) (node (lf 2214846489) (lf 103915996946589) (lf 1657385143260282928) (lf 10939924496)) (node (lf 1384489) (lf 141300197695649) (lf 141304358969537) (lf 12080021539))))) (node (node (node (node (node (lf 286727) (lf 12886237248) (lf 286727) (lf 286727)) (lf 1333088032240467976) (lf 9445602264933595480224) (lf 141304157634752)) (node (node (lf 110512261243017) (lf 16644595832) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 16040845519) (lf 3391797)) (node (lf 253971) (lf 1107989974287311014) (lf 59930162520101) (lf 3318163)) (node (lf 2214830097) (lf 1564735) (lf 811059) (lf 13087408144))) (node (node (node (lf 4630585349) (lf 17046683683) (lf 4630585349) (lf 4630585349)) (lf 483363) (lf 918844288368394372) (lf 3326217)) (node (node (lf 113811198828687) (lf 1884267) (lf 113811198828687) (lf 113811198828687)) (lf 35737416572945) (lf 114912724066449) (lf 3326269)) (node (lf 972865490711117960) (lf 136901614280873) (lf 15504023721) (lf 3539301)) (node (lf 303139) (lf 96114251527134608856825886) (lf 2039929) (lf 105563317338136))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 3020201997) (lf 14564335817) (lf 3440925)) (node (lf 417811) (lf 3557187603) (lf 8255152219) (lf 3293509)) (node (lf 51129505521685) (lf 12819341499) (lf 1007723) (lf 3391859)) (node (lf 55528894275589) (lf 140200551768223) (lf 17114833147) (lf 105563585773596))) (node (node (node (lf 79790579942186610048679940) (lf 136351656640566) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719399) (lf 6241755205) (lf 3326247)) (node (lf 3557007381) (lf 11363464594523139899412) (lf 121510666272924) (lf 3293515)) (node (lf 105014032031887) (lf 106115557187741) (lf 140203773452495) (lf 3359103)) (node (lf 100617059377319) (lf 106115691421873) (lf 1720444884832075838) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 15301640227) (lf 1204357) (lf 1204357)) (lf 11879653543) (lf 1630403) (lf 3227907)) (node (node (lf 86321394720901) (lf 15436677192) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622121) (lf 5436465225) (lf 3359031)) (node (lf 450567) (lf 101717107974297) (lf 1603340847750594596) (lf 3473761)) (node (lf 4362346513) (lf 35738356211759) (lf 2023603) (lf 9664552976))) (node (node (node (lf 9463472261) (lf 105564391079976) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 1468216364308684806) (lf 3211543)) (node (node (lf 44533509398543) (lf 17047535742) (lf 44533509398543) (lf 44533509398543)) (lf 106114751783081) (lf 6241689621) (lf 3326271)) (node (lf 7969822190145161560200) (lf 136902151184537) (lf 16711983305) (lf 3342701)) (node (lf 1351843) (lf 106115691372719) (lf 3080313) (lf 15436283928))) (node (node (node (lf 13355835527) (lf 12080472116) (lf 13355835527) (lf 13355835527)) (lf 11879686309) (lf 876623) (lf 3244321)) (node (lf 14161240211) (lf 12550840499) (lf 14967070875) (lf 3293511)) (node (lf 121506840682645) (lf 9224227824150620029082) (lf 2056427) (lf 3408249)) (node (lf 99517145063557) (lf 9371806279240076607646) (lf 141304224653501) (lf 15436316700))) (node (node (node (lf 84122371432583) (lf 109964048269376) (lf 84122371432583) (lf 84122371432583)) (lf 4228243495) (lf 14832738501) (lf 3457321)) (node (lf 99516071190675) (lf 846777897163571348) (lf 122610177917086) (lf 3391829)) (node (lf 999887088878043278) (lf 139100906021021) (lf 7449976913) (lf 3473791)) (node (lf 127004935774343) (lf 141300197744817) (lf 9445881521099734106302) (lf 10604077086)))) (node (node (node (node (lf 1335431) (lf 876579) (lf 1335431) (lf 1335431)) (lf 12416589993) (lf 5167980613) (lf 3326211)) (node (node (lf 112711552966797) (lf 16913072200) (lf 112711552966797) (lf 112711552966797)) (lf 4362477615) (lf 5436448841) (lf 3506487)) (node (lf 1677893641) (lf 136902151184567) (lf 15906676963) (lf 3162467)) (node (lf 106113677910173) (lf 69823350956079) (lf 1728691) (lf 139647641436176))) (node (node (node (lf 11074183301) (lf 15436415016) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 44535120453701) (lf 3408153)) (node (node (lf 6493974569610265067656) (lf 2064619) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 22817570836) (lf 3440961)) (node (lf 102815008792731) (lf 9150449853405433495704) (lf 136354878750920) (lf 3375473)) (node (lf 1351717) (lf 140200686117039) (lf 17249018041) (lf 16912678936))) (node (node (node (lf 40134925950983) (lf 139650057355316) (lf 40134925950983) (lf 40134925950983)) (lf 12684992677) (lf 1794253) (lf 3178789)) (node (lf 1946329107) (lf 6863008549520194945170) (lf 6241869853) (lf 3424585)) (node (lf 8117414157133615939732) (lf 35738221977645) (lf 13429720636300764741676) (lf 3506553)) (node (lf 6641602578041397330052) (lf 35738221944865) (lf 1139548160517701820) (lf 16912711708))) (node (node (node (lf 110511187370119) (lf 15772155968) (lf 110511187370119) (lf 110511187370119)) (lf 11879702695) (lf 1695823) (lf 3195179)) (node (lf 99516071190661) (lf 1499191) (lf 23623073824) (lf 3539285)) (node (lf 1318945) (lf 106115557073053) (lf 202317522370640) (lf 85771570872336)) (node (lf 6715398561535624495238) (lf 106115557105825) (lf 9408965512754617893054) (lf 139648580960286)))) (node (node (node (node (lf 873787397950718084) (lf 16643981347) (lf 873787397950718084) (lf 873787397950718084)) (lf 368675) (lf 5167947781) (lf 3383707)) (node (node (lf 96217938927759) (lf 15772450916) (lf 96217938927759) (lf 96217938927759)) (lf 3288703017) (lf 5436416017) (lf 3195197)) (node (lf 119307817394325) (lf 106115288703145) (lf 16577781927) (lf 3375461)) (node (lf 88521223381137) (lf 69823216672815) (lf 16712130743) (lf 10939990040))) (node (node (node (lf 4764803079) (lf 16912810024) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 1477224663142154248) (lf 3195163)) (node (node (lf 7674638256168252833928) (lf 139654620758136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 864788446778294416) (lf 16644776136) (lf 3547567)) (node (lf 981886983952621714) (lf 8254890043) (lf 1925227) (lf 3482023)) (node (lf 55528894308389) (lf 140200551866527) (lf 2056315) (lf 10940022812))) (node (node (node (lf 22541666230281) (lf 125356540198966) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 1925339) (lf 3211559)) (node (lf 1677893637) (lf 33538661720085) (lf 6241755165) (lf 3162443)) (node (lf 4228128799) (lf 11658630518499585654812) (lf 1957999) (lf 3277179)) (node (lf 30239724216359) (lf 11806208975238779502624) (lf 210015244730478) (lf 92369580261406))) (node (node (node (lf 110511187370117) (lf 13423370312) (lf 110511187370117) (lf 110511187370117)) (lf 12819226791) (lf 5302181903) (lf 3326251)) (node (lf 204819) (lf 855785096552530086) (lf 1594332548917125154) (lf 3473751)) (node (lf 35736342749201) (lf 139100905971885) (lf 202317522141232) (lf 92368640737296)) (node (lf 26940786663461) (lf 141300197630113) (lf 141304224751809) (lf 12080930868))))) (node (node (node (node (node (lf 286739) (lf 1597475) (lf 286739) (lf 286739)) (lf 1333091880732508168) (lf 9445602264933327044768) (lf 3162371)) (node (node (lf 7379454313395251101828) (lf 2064579) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452239) (lf 16040714383) (lf 3473717)) (node (lf 450579) (lf 1107989974220161190) (lf 55531981545509) (lf 3375457)) (node (lf 4362346525) (lf 35738356244535) (lf 203417839222834) (lf 109960827043856))) (node (node (node (lf 2483200005) (lf 17046986878) (lf 2483200005) (lf 2483200005)) (lf 876603) (lf 1630279) (lf 3244301)) (node (node (lf 927837190414786694) (lf 1925350) (lf 927837190414786694) (lf 927837190414786694)) (lf 4362477609) (lf 114912791199944) (lf 3162431)) (node (lf 972878685320454292) (lf 136901614280857) (lf 16711999689) (lf 3178861)) (node (lf 319523) (lf 106115691405495) (lf 3080313) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 109963242962996) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 7969930299079227113608) (lf 3359007)) (node (lf 10403094675) (lf 3959873587) (lf 1558312547454246938) (lf 3342661)) (node (lf 85837127663781805736230924) (lf 12819325083) (lf 1941739) (lf 3424627)) (node (lf 88255274378863047984037892) (lf 7084410014100092207262) (lf 16980599003) (lf 13087506460))) (node (node (node (lf 79791760533807327459983364) (lf 16912924726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 7315497029) (lf 3375401)) (node (lf 3556941829) (lf 1387141674136010772) (lf 140202699612319) (lf 3342667)) (node (lf 122608365592731) (lf 139101174472891) (lf 140203773452463) (lf 3383707)) (node (lf 96218610196615) (lf 141300197744829) (lf 141304358756543) (lf 109961766567966)))) (node (node (node (node (lf 1335429) (lf 15302156388) (lf 1335429) (lf 1335429)) (lf 12416524455) (lf 1728707) (lf 3252619)) (node (node (lf 95118293082253) (lf 13422649416) (lf 95118293082253) (lf 95118293082253)) (lf 26941189333009) (lf 5436465225) (lf 3408183)) (node (lf 10256632915856673882118) (lf 136901614297269) (lf 1603336999258325028) (lf 3490145)) (node (lf 87045020344130017658339344) (lf 35738356211743) (lf 2056419) (lf 15771762704))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 127007083520135) (lf 3277079)) (node (node (lf 26940249612297) (lf 16643981419) (lf 26940249612297) (lf 26940249612297)) (lf 106114751783057) (lf 22817767492) (lf 3350935)) (node (lf 10404368998033204142098) (lf 136901614182553) (lf 16711983273) (lf 3211631)) (node (lf 1368227) (lf 106115691372703) (lf 3080313) (lf 10201423896))) (node (node (node (lf 891803995215036551) (lf 15772057652) (lf 891803995215036551) (lf 891803995215036551)) (lf 12685025453) (lf 1486246157188972620) (lf 3277089)) (node (lf 1220629) (lf 12148170899) (lf 14698569883) (lf 3342663)) (node (lf 121508719730829) (lf 1548349) (lf 1941613) (lf 3424633)) (node (lf 125906229469349) (lf 1581121) (lf 1153060609606910172) (lf 10469859356))) (node (node (node (lf 92918464454791) (lf 125357211287616) (lf 92918464454791) (lf 92918464454791)) (lf 3154436111) (lf 15906611405) (lf 3506473)) (node (lf 99516339626131) (lf 828761849185206420) (lf 6241787937) (lf 3424597)) (node (lf 999903581619609754) (lf 106115557138605) (lf 7449976881) (lf 3506559)) (node (lf 100617059360903) (lf 141300197744801) (lf 9445881521099733975230) (lf 15771877406)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 11879653513) (lf 6778593349) (lf 3350935)) (node (node (lf 918828892453707908) (lf 139651399532616) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719377) (lf 5436448841) (lf 3522871)) (node (lf 2214797321) (lf 101717107875993) (lf 15906676901) (lf 3228003)) (node (lf 88521357598865) (lf 69823350956063) (lf 1126035161941164210) (lf 85772107743256))) (node (node (node (lf 13221666949) (lf 11275165736) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 40136939708425) (lf 3424537)) (node (node (lf 7674566190327676371080) (lf 17046683755) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 864788446912544936) (lf 186923151294484) (lf 3473729)) (node (lf 120407194837147) (lf 9150449853405299277976) (lf 136354878750888) (lf 3408241)) (node (lf 29140078370853) (lf 140200686117023) (lf 141303956054201) (lf 139648178307096))) (node (node (node (lf 40133315338245) (lf 105565330604086) (lf 40133315338245) (lf 40133315338245)) (lf 11611185293) (lf 1925325) (lf 3309861)) (node (lf 3556941843) (lf 1482805) (lf 6241869853) (lf 3457353)) (node (lf 8117414157133615939724) (lf 35738221977629) (lf 139104127590605) (lf 3539321)) (node (lf 8412490009117514285188) (lf 11806208975238779502624) (lf 1153060608667254972) (lf 139648446742556))) (node (node (node (lf 84122371432581) (lf 136352327729216) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 5436465223) (lf 3244331)) (node (lf 99516339626117) (lf 3691405351) (lf 23622975520) (lf 3359063)) (node (lf 35736342749213) (lf 139101174472877) (lf 202317522370608) (lf 86871082516496)) (node (lf 8486285992611741450374) (lf 141300197728433) (lf 141304359002361) (lf 11274616867)))) (node (node (node (node (lf 1089541) (lf 16644333688) (lf 1089541) (lf 1089541)) (lf 483373) (lf 6778560517) (lf 3178761)) (node (node (lf 113810124972175) (lf 136354743648356) (lf 113810124972175) (lf 113810124972175)) (lf 35737416605713) (lf 5436416017) (lf 3244349)) (node (lf 101715094446217) (lf 106115288703129) (lf 9076870067985174806694) (lf 3391845)) (node (lf 106113677893785) (lf 69823216672799) (lf 17114783975) (lf 92369177608216))) (node (node (node (lf 122887) (lf 139649252048936) (lf 122887) (lf 122887)) (lf 4094042157) (lf 1477224663142137864) (lf 3244315)) (node (node (lf 1204243) (lf 17047715966) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 14564262040) (lf 3178821)) (node (lf 1286173) (lf 8254906427) (lf 893035) (lf 3506545)) (node (lf 55528088969221) (lf 105015642808479) (lf 8523833435) (lf 92369446043676))) (node (node (node (lf 40133852274697) (lf 15436529718) (lf 40133852274697) (lf 40133852274697)) (lf 15906218125) (lf 1053962173398220994) (lf 3227943)) (node (lf 3556974613) (lf 1387141674136125476) (lf 6241755165) (lf 3195211)) (node (lf 4228112411) (lf 11658617006051033448476) (lf 8523735119) (lf 3309947)) (node (lf 30239321546759) (lf 1441187619047604256) (lf 1720444884832075838) (lf 98966650126366))) (node (node (node (lf 92919001391241) (lf 15302418532) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 12322920481182758518798) (lf 3277107)) (node (lf 253977) (lf 9076653869361651925158) (lf 15504023779) (lf 3490135)) (node (lf 2214846481) (lf 139100905971869) (lf 202317387923504) (lf 98965710602256)) (node (lf 22542605918217) (lf 7121298999747529801888) (lf 141304291885304) (lf 12214255651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170a222c445094d 0x163418245c38a8a 0x1d4438542fd85fa 0xc02460c637060b) (w 0x73417948c38596 0x3cc0ea48c581ee 0xed411c48c781e2 0x1d8c38f43ab8756)) (q (w 0xdc418f82ec8e3f 0x232e3b386f69193 0x1d9c34648cd8da2 0xe740ee82fa919f) (w 0x195433b81c70452 0x181c30686090c1e 0x17142e748d18012 0x23563b3876491a7))) (q (q (w 0x54609980ef02a1 0x235e16982d10275 0x20b2330c7310cc1 0x234a46cc877065e) (w 0x214442988550bee 0xc8c18f882c91b7 0xea41d9823891bb 0x237e0cc812a8767)) (q (w 0x174a470c5bd0bc9 0x1baa471c5c50bf2 0x12e437b88e58ece 0x23a63b186b291cf) (w 0x21e2475c32d11b1 0x21ea476c5fb0bee 0x23be47688bf0bfa 0x236447583291075)))) (q (q (q (w 0x1ca6398872891b3 0x1c1a475c37311c5 0x23ce3b288f18ece 0x1d0c2c348f589ee) (w 0xc9c41d47438c3a 0x17e443b48f78646 0x23e647788bb117a 0xc0247dc3c305f9)) (q (w 0x1bb247ec5a10786 0x240638488ff8ec6 0x1ea43d5852d0f65 0x20b418b88569207) (w 0xc4c194882a920b 0xc443d24905920a 0x241e48287a30f3e 0x12e4478c8f10ded))) (q (q (w 0x1c3e388870e9213 0x243627b890b8d72 0x23a4342490f87ba 0x21ec47e88569223) (w 0x1e9419587b29227 0x1bba195c8d90f3e 0x51c25b86450ea2 0x12de48084f2828f)) (q (w 0x23743cf831d0f49 0x20a419788508c8b 0x17142e846ef91ee 0x23de1c885e091b3) (w 0x18f248ac7670d61 0x6443e2463d8eb6 0x1ee248bc12b11be 0x18b40874919833e))))) (q (q (q (q (w 0x246e0c8816a8c5b 0x8e248ec58d05d9 0x12ec428491f8562 0x6440b64921908e) (w 0x249616082e29247 0x143a493c7670e69 0x16442e849298b02 0x210c19488289257)) (q (w 0x1c1437248dd91ba 0x24b6114844f0cf6 0xbb2497c59d0b75 0x11f425c4931859e) (w 0x24d60e582f29267 0x101a49bc3730ba5 0x19f249cc199076e 0x1d3233ec2290c2e))) (q (q (w 0x16ac49dc6850ec6 0xc0249fc925127b 0x7a417e49418b42 0x10024a2c3af1287) (w 0x251e1b981cb0756 0x143a4a4c2d30601 0xdfc2e9494b8b0a 0x253e2e48238929b)) (q (w 0x4924a8c38507bd 0x6443ee49538322 0x255e48583de92ab 0xc5c420495989ee) (w 0xc34415495b9052 0x18c24adc95b0646 0x93411c46318c2e 0x257e3b1868492bb)))) (q (q (q (w 0x221640f88850039 0x258641b831710c1 0x258e18b832f10c9 0x259637987110d11) (w 0x25a625a896785c6 0x1cf4378496b8582 0x143c25a896d8e42 0x25c61bf82ec92df)) (q (w 0x8e24b9c1e505f9 0x24543b243bb8776 0x25d648883e0922b 0x175a4bbc7110de5) (w 0x1d443a749798a9e 0x25ee2d486b50e9f 0x23fc3a6497d87be 0x26062d584b512ff))) (q (q (w 0xc0a4c1c5bf0bc1 0x174a2c5c58b0b2a 0x1684181459589a2 0x19ee33d8228930b) (w 0x1d924c3c5990b75 0x1f9400e4927924e 0xb2c4b847e58fb6 0x67c1bc840892e3)) (q (w 0xa9c4ba82e69313 0xc3c3d14975837a 0xc9c420498b8f42 0xbea4c5c98b0636) (w 0x1d8c334498d8722 0x80c342c685131f 0x26460de82a705be 0x13aa4c9c0f10259)))))) (q (q (q (q (q (w 0x5ac24184cd899a 0x6043cc499582e2 0x1bee3a886fa932f 0x266647b84b90ed6) (w 0x266e0c0839707bd 0x1c2c36ac7510da9 0x267e27b843d133b 0x1a424d0c5c50bd5)) (q (w 0x1832348c76b0ea2 0x268e00486770e92 0x12e24d2c37d0471 0x269230ec61d0dee) (w 0xb0416f46f786d6 0x269e3a486e0934b 0x1b4a4d4c2cb05dd 0xbea4d5c6ed0ec6))) (q (q (w 0xe0411c49ad8582 0x23cc2f049af86da 0xf224d8c39709ee 0x5b60b8816d068e) (w 0x12ba1a3c6170c29 0x8e230ac6190dda 0xbbc17683b904aa 0x165a30bc2cb1186)) (q (w 0x1c3c27849b385a2 0x1bfe38886fe936b 0x25c2498c0ef1261 0x16f42f049b781de) (w 0x6f410149b9870a 0x26f616882389377 0x26b24dfc0f712e1 0x39425949c18722)))) (q (q (q (w 0x242c1ed49c389b6 0x242427a49c589ea 0x21bc20b886c938f 0x272e48084f49393) (w 0x2446170891107b5 0x8e24e6c49b09f1 0x1c4436c45cb8b96 0x18ea4e7c66f0db3)) (q (w 0xdd41d9463b8c36 0x27460ca8409080e 0x12ba4e9c4a109ed 0x36c3e049d5882e) (w 0x27660ca840293af 0x1836307860d0011 0x1bb2307c8e70965 0x1bb4259498f931e))) (q (q (w 0x277609a816e93b7 0x277e42384171091 0x278642e841710b5 0x6bc0f889bd0601) (w 0x279616582ea93c7 0x165a182c3050cd5 0xb2c427466b8692 0x19c630d867093cf)) (q (w 0x10f234bc61b0d2d 0x186c34549e98936 0x268e4d182288d17 0x26a24f5c1d113c9) (w 0x19dc11449a9861e 0x1b86370844e8cef 0x8e24f6c3630471 0x1cea1b4c37b06d2))))) (q (q (q (q (w 0x27be386873b8e7a 0x10e24f8c4f90afe 0xa9c4dd49f3882e 0x27de38f866893eb) (w 0x1aec2bf861b0e81 0x27ee01a82ec93f3 0xb8a4fec25505d9 0x1cf436b49ff81be)) (q (w 0x275a501c6391403 0x32c16a49d781be 0xb56501811a8197 0x27924d5c9ab0969) (w 0xb544f44a03861e 0xc3c46142d580c6 0x281620984b493d3 0x12ba503c5830bc1))) (q (q (w 0x181c0044a0989b2 0x18644ed46078c12 0x186626d84b28c13 0x1cf433649db8faa) (w 0x13d231cc6390cdb 0xec42f64a0b89b6 0x283e34589fe941b 0x27fa2e5c54d0b95)) (q (w 0x12ba508c1a50352 0x272c2594a138826 0x37c50bc18b142b 0x18de3a886369433) (w 0x1bd250dc2d10699 0x186e35d84b30c36 0x1bb250ec5c50bd9 0x17d2376c3e111d2)))) (q (q (q (w 0x23c427b48e98786 0x287e48584f891e3 0x27ca510c17509ed 0x136c3ea49f38da2) (w 0x1c4439185129447 0x289637c84b88e23 0x1b5c39e86fd0971 0x1a343b386668daf)) (q (w 0x289e4e987808d1b 0x28a626d84b71385 0x204515c1970255 0x28be06784b2945b) (w 0x29a518c0510245 0x2140964a3384fe 0x27b251ac4bb065e 0x9541c149ed86de))) (q (q (w 0x1774493857684ab 0x28de33882028707 0x28d251cc7670e39 0xe5c2f04a3b8322) (w 0x28fe18d8300947b 0x290617185850a19 0x81a054c27f0151 0xabc4f6427f80c6)) (q (w 0x1f0a521c4070806 0x145c1754a4581b6 0x16242c68a478ba2 0x9341754a498b76) (w 0x292e12985d10b22 0x15f251cca390ec9 0xeb411c4a4d924e 0x159c11c4a4f874e))))))) (q (q (q (q (q (q (w 0x9ec12782b894a3 0x280a529c4070806 0x12d24fdc2cb13f6 0x22d44f64a55882e) (w 0xdd411c4a5786e6 0x104c28c4a5986ca 0x29764e484b494b7 0x21e2489c9130fc5)) (q (w 0x3fc4894a5f8dee 0xb340eb82ea9227 0x1cd42be4a61845e 0x10241d68a5894c7) (w 0x25b42854a65880e 0x29a62a785d094cf 0x12d23b2c8e50ec9 0x147a472c43313be))) (q (q (w 0x29ae0ed855d084e 0x1c82379c7110de5 0xbc09347118e7a 0xd1412a402f8256) (w 0xbca12ac2ef05da 0x9d4203472181e6 0xdbc4f683b30e7b 0x102415983b294db)) (q (w 0x2741444a6f8806 0x27b453683b3055e 0xbb2536ca6f06de 0x33c2e98a718b22) (w 0x29ce25784b509a2 0x6d42c88a690a25 0xbfa534c2f305da 0xe9c11c4a7583e2)))) (q (q (q (w 0x29e609a834c94ef 0x29ee2d083b105fd 0x25fe2d3897f0965 0x22d253ec1d1113d) (w 0x9dc4ae4a7f8ba2 0xbb417982cd12bb 0x164c1754a818812 0x2a1624f843e9507)) (q (w 0x222c9c59305dd 0x1cf417f4347868e 0x26c05d473d875a 0x2a261a283ca950f) (w 0xbfa1ddc3c10775 0x17141e085ed0502 0x9f41814a8b8b42 0x178a13ec2cb1186))) (q (q (w 0x9f411c4915922a 0x2a3e2c485c9151b 0x2a22548c5a31185 0xbba544c8c304fa) (w 0x1d342d349fd93fa 0x1aee35e86ba9527 0x230a54ac27505f9 0x16f42ea4a978776)) (q (w 0x2a2254dc54f1533 0xb2c176827d0c2e 0x2a5e2d08a969513 0x2a761d885a11185) (w 0x1bda244c09f0911 0x1e4a54fc2cb1516 0x12c05a4aa18552 0x3242cb40b5808e))))) (q (q (q (q (w 0x297e43a8a5e9547 0x2a961bb83670471 0x2a9e552827b1439 0x101a554c5910bd9) (w 0x10f254ac3ad152a 0xebc17e48cd919a 0x192635e86489557 0x25f2379c6f3095d)) (q (w 0x269c3604aad872e 0x23f2360c421089e 0x42c43349a78596 0xef42f74aaf8fe6) (w 0x1742558c5cb0472 0xbb454085910a8e 0x17ca540c3730806 0x217a2f8c5f10b12))) (q (q (w 0x22822f9c7eb0216 0x75a559c895082e 0x2a2019c03304ae 0x12c51940a98096) (w 0xce0d6803284af 0x14022b5c5490ad5 0x103421845018822 0x10c620784aa881b)) (q (w 0x7d2205c40b0849 0x6bc0fc41f5835e 0x7de0d781f683f3 0x75a212c5470ab5) (w 0x6b40ea41d7835a 0x7660d681d883ab 0x32a255c59d13d1 0xc2454e40cb8696)))) (q (q (q (w 0x156e18689a68697 0x23224aec1ad12b9 0x14fc2aa48c981e6 0x78e0d381e28aab) (w 0xb220f0c1a703c1 0x6b446342c98352 0x158e2a08562918f 0x71a27ec54309f9)) (q (w 0x6940e441c7834a 0x27a618789fa8393 0x292a4fdc59d147d 0x168c4f14a3386fa) (w 0x244e081891293c7 0x29ba11ac23514c1 0xfdc5534a3f8336 0x29860cd8a6c9497))) (q (q (w 0x185a4a3c1ad128d 0x694468461784fa 0x184e309800891a3 0x22305c60b0011) (w 0x19cc11440098c22 0x19ce33a82288c23 0xb22114c6790451 0x1a0416446758cfe)) (q (w 0xd0e34c83428593 0x113a33cc6dd089d 0x1b8c227467f8dbe 0x1a66372844e8d03) (w 0x11fa227c6e7089d 0x1c0c263447f8dd2 0x1b7638b84fc898f 0x13f236fc71b09f9)))))) (q (q (q (q (q (w 0x1c5427e46e38e32 0x1b963a2858689fb 0x170a2c3c7470b0d 0x1d842e146e78eba) (w 0x170e3af85c28dd3 0xd0a323c7670c8d 0x1d9c23f43438ece 0x131e3b384c688ff)) (q (w 0x161a372c7630dc9 0x1af431445878ea2 0x1a9e3ac86a68c53 0x184232dc7590cb5) (w 0x1d6433c46118eb2 0x13f63ac84fc8cf3 0x182a34ec75b0d39 0x1d6c339460b8eb6))) (q (q (w 0x19fe3ad867e8ce7 0x1b2a32fc7490cbd 0x1d2436e46bd8e92 0x1b0e39886c28d97) (w 0x8a2004c7310011 0x1cc434042298e62 0x188e38286228d03 0x1b12328c7050ca1)) (q (w 0x1c1436646c58e0a 0x184e38286128d9b 0x1ab234cc7050d31 0x1abc32c46ad8d5e) (w 0x190e35786428cb3 0x1892332c6af0cc9 0x1abc35246258d5e 0x194e35786528d4b)))) (q (q (q (w 0x72357c8830039 0x201c00e440f881e 0x1046208801c8dbb 0x72229c4530039) (w 0x21fc00e4703905e 0x1c5643e801c8e0b 0x7238bc86b0039 0x222400e4719910e)) (q (w 0x1cc642c801c8e37 0x723a2c8810039 0x211400e47478f4e 0x1d463c2801c8e93) (w 0x117a00ec7c70039 0x4422f401b8036 0x5e00b845e8023 0x140222fc81b0d5d))) (q (q (w 0x6c406545018366 0x1abe0d186dc8197 0x2512208c1b30821 0x6ac36f46dd8622) (w 0x1b8e0d586e28dbf 0x1b2a27ec1ab09f9 0x1fe438146cb8356 0x1c1640787048e07)) (q (w 0x1c5a38ac80b0e29 0x208c38c4717900a 0x1c6e413871a8e33 0x1d12398c8010e61) (w 0x1e743a347459026 0x1d263fe87488e8f 0x723a8c77b0ea1 0x278c17e401d8f7a))))) (q (q (q (q (w 0x1d6e0c089b08eb3 0x251a3aec3e51495 0x6f4520475f863a 0x1d8e4bd83e08ec3) (w 0xb7a3b3c1bd0a25 0x268a3bdc1bd1296 0x6ec3c2c2c50586 0x75a3d3c2e705c2)) (q (w 0x1f1e17789fd0062 0x1dee4af871f0ef5 0x4400b801b1109 0x9742e948079162) (w 0x24ec170482f884a 0x211616085a98b52 0x1d8a42cc3bb1281 0x105c44b486b86ae))) (q (q (w 0x734177487d9146 0x7a4207487f8596 0x20bc2e7440f8b16 0x107c04481468b17) (w 0x51e1da84068113 0x29da1dacaa50eba 0x102420182af0566 0x20be1d684068ebb)) (q (w 0xbaa1dac3b50805 0x8d41668881806a 0x28cc13b8239046b 0x220e54084090806) (w 0x221e179803302b1 0x1092444c49b087d 0xbac4a2c46f04b2 0x16242c685d10ba6)))) (q (q (q (w 0x252e47f84b4928f 0x175c2e98253129d 0x25ee2e285ee929f 0x75a441c3731105) (w 0xbac176803504b2 0xd62eb85d30b22 0xbb24d1c1db0405 0x8e211ac2cd046a)) (q (w 0x2f24d8c2b3055e 0x126422749e380a2 0x30c0974a418922 0x10942c885d48187) (w 0xcc047809105e2 0xb3453c403382b2 0x14fc2a08576825f 0x69c0d282029497))) (q (q (w 0x29be269844e94db 0x207c45889b10f21 0x218c40089b094ef 0x1c4c27b4a818f02) (w 0x1a643958554953b 0x260c47984f48e57 0xebc1804aa789a6 0x2ade26984ae956b)) (q (w 0x25e255cc4d309e9 0xedc3f0497989a2 0xec43fa4abb90d2 0x109255dcabb075e) (w 0x28ba55ec5d108de 0x27c05c4a2f89a2 0xd7c11486a0957f 0x290426a84f49583)))))))) (q (q (q (q (q (q (q (w 0x2b161cf85e29587 0x1432563c46f0ba5 0x14242bf4ac98372 0x2a6e54d85dc9597) (w 0x23405e4acd8aea 0x170426c892c959f 0x178c2f084f10abe 0x1e405e4ad19306)) (q (w 0x17e44bd4079811a 0x1c60388a86817b 0xffa569c54f0ae9 0xc241804ad58612) (w 0x2b561d78ad495af 0x178256cc49909f1 0x1434406439b8736 0x55a56dc1a50356))) (q (q (w 0x15cc27c413d827a 0x1e4038888495bb 0x99c13585de80e3 0x99c13585e28bbf) (w 0x2b7e2fc88d884d7 0xbcc17882cb0669 0x144e0148512866b 0x2b86165830905d9)) (q (w 0x113a571c3c312f5 0x7c437b4ae58c62 0x2ba62a1850c95cf 0x6bc45c8ae71159) (w 0x69c0d2820495cf 0x16406e811a95d7 0xdcc1b887d495db 0x2bc61b98ae095df)))) (q (q (q (w 0x144a579c0630409 0xdcc4f24513837e 0xd2c45f4af58612 0x15042ee4af795ea) (w 0x17042f04af98a8a 0x142a57ec38b15f7 0x18c21e4aff88d2 0x13dc23c85dc9603)) (q (w 0x2ba629f8ae89607 0x1c1256bc2cb15ad 0x2c16008801b002e 0x2c1e0df80590411) (w 0x18e608d86390411 0x2c261b9882314ad 0xf7a585c3850bc1 0x150c2854b0d8726))) (q (q (w 0x8d411c450b8a7e 0x2c4635e86e0961f 0x2c4e14682990cf5 0x13dc4cec99d087d) (w 0x1c60c98070962b 0xf7a587c6f7161d 0x13844034915922a 0x17242ea4b1789c6)) (q (w 0x27944f481d69633 0xdfc3e84b1b861e 0x136c06d8a14963b 0x2bac4fb850e963f) (w 0x178a4fbc1a50356 0x242c27a4b218ee2 0x2c962fb88d89647 0x17142e984d10c29))))) (q (q (q (q (w 0x2ca626884f4964f 0x2984521828513d9 0x2c524f6c19b147e 0x17ac45c4a43893a) (w 0x6b41754a618a9a 0x15245304b2b8362 0x5360a680f894c3 0x2cb608d88c109ed)) (q (w 0x2cbe2c889450ba1 0x2caa4cec99d09e1 0x1e22598c7bd06e2 0x14024f6c89d13da) (w 0xdfc07c45018a96 0xbb2599c9a913ca 0x9642ea48819102 0xa16142856a966b))) (q (q (w 0x13d2563cac71649 0x25343e14b378e1e 0x177259cc4d109b6 0x2c6a479c4f511e6) (w 0x29d259dc30f153e 0x9645014a75877e 0x171454f8b3b0ba2 0x245259dc30f0bee)) (q (w 0x52c05b4915872e 0xa4e1498b0c8297 0x2a4a586c1e505fd 0x1c3c3aa4a9391fe) (w 0x2cfe1b982ec967b 0x2d06004862f021d 0x2d0e0c4849d09ed 0x2e405d802d012d)))) (q (q (q (w 0x2d160c38a0a812f 0x17b25a3c0f305d9 0x168450e4b498ad6 0x2d3621885969697) (w 0x2d3e2ea84d112fd 0xed25a8c2530571 0x175a1dac3b10b42 0x3cc3df4b5196a2)) (q (w 0x261e2fd898696a7 0x2d562d38b3d09ed 0xed25abcb3d0b4d 0x17e450e43b58bf2) (w 0x2d5624d8b5496b3 0x28525adc5fd0b75 0x27c25aec4db030e 0x1c0a5afc2ab0942))) (q (q (w 0x1b45154b61859e 0x2d8e5ab8a0a9457 0x2d9630386bf0841 0x1efa5b3caf11079) (w 0x17044964b6986f2 0x178c2f0847b0ac2 0x2dae46588d50972 0x100a5b6c37507fd)) (q (w 0x134450a4b6f876e 0x1bce20b86f296e3 0x13da5b9c1871451 0xefc4fd4b758302) (w 0x3c403b812296ef 0x2dee077870296f3 0x2a2c28d84850ad5 0x16841d88b5912f6)))))) (q (q (q (q (q (w 0x146c2b54b7d94f6 0x2aa453d451b8502 0x2742554c1f10ace 0xd1a1b2c3651362) (w 0x274622780fd0202 0x157c214893308fd 0xd9451f447f9196 0x2dfe2cc897a86cb)) (q (w 0x2e060cd89b107fd 0x16242e482591519 0x2a364f285d30bae 0x2e0e4f283a712b9) (w 0x12d25c2c6d10879 0xdec4f54a6794ce 0x12c620b84b093d7 0xbea5bdc0f716f5))) (q (q (w 0x1d2a5c3c1a70352 0x1ec4c94b89919e 0x2e2e4b282e09327 0x1d2a5c6c74b0b55) (w 0x2e3e2d5861d8c3a 0x2e4619181cf05e5 0x175a5c9c0e505c1 0xde42e94b9586f2)) (q (w 0x17425cbc5f90b8a 0x2e662ac85c506ee 0x3c40ac802d0249 0x28963728a249737) (w 0xb825cec32705d9 0xbb25cfc7430d06 0x1fc0914ba18642 0x17dc5bf4ba3832e)))) (q (q (q (w 0x2e96334820896ff 0xcb45d3c19f024d 0x17ac14285ee9753 0x136c27c42858b32) (w 0x4941fd81288bd7 0x2eb61d983fe9757 0xb825d7c2c10dc9 0xc7c07d4bb18582)) (q (w 0xbba07dc12b024a 0x33c0924bb3839e 0x2e2e5c584b4976b 0x15f25dbc39107b1) (w 0x1cec2bd4bb9854e 0x2c8634b8b208af7 0x4aa5ddc8f50bc5 0xe141ec4bbd80ea))) (q (q (w 0x2f062fb85ba977f 0xb825e1c1eb0605 0x3b41774bc5857e 0x2140954bc7839e) (w 0x2f2e19f83d89793 0x23a25e6c65f03c5 0xf0c18348e98b42 0xc2c1764bcf8b42)) (q (w 0x4be1de812e97a3 0x2f4e0e782cd05d5 0xbfa48fc2ad123d 0x5e44e54bd58b46) (w 0x26ca5ebc4db1386 0xdfc3e249b38b46 0x1226251848897b3 0x10f45edc11709ed))))) (q (q (q (q (w 0x265e0c5899697bb 0x2c6611c89af1631 0x2f7e06b80e7068d 0x4400b801b0e8d) (w 0xeec5a54be18f62 0xd161a282389697 0x2f8e12b831305f9 0x13da3c2c78505c1)) (q (w 0x27f25f2c49d02fe 0x20425e4be781ea 0x2d025f4c123024e 0xb9c16082c50056) (w 0x17425a0c4ad05c2 0x184a2c7c58f06f2 0x15aa5f5c67b021a 0x1cf2243c287090e))) (q (q (w 0x11dc216473d8b22 0x26343468a6c97db 0x20942fb882097df 0x2fce081879a97e3) (w 0x14844084bf58976 0x33c0cb812297ef 0x25dc08584b50fb2 0x14403087230ef2)) (q (w 0x203420b89f70a1e 0x27de0d581a517ee 0x20825fcc6990b85 0x68c5444bfb8bfa) (w 0x2b925fec59d102e 0x1364269810f0abe 0x1dac27888f70bba 0x6a43a185870e0e)))) (q (q (q (w 0x20540d58007000a 0x2bac3fb40058eb6 0x12bc40684370a4a 0x14844064ae593aa) (w 0x12b42ea854f0a22 0xb7c1a78ae509a2 0x1ffc4088bfd0ff6 0x1c7c465898d0972)) (q (w 0x1a5c338868b11fe 0x69c38987090e0e 0x33c0d581a50352 0x126c00285bd0bb2) (w 0x273c21f40059006 0x1445d187f715d6 0x5d40c681230ef2 0x13c427b87d9095a))) (q (q (w 0x202424d800516ea 0x200c08885b70976 0x14460678bfb1042 0x44409380051441) (w 0x1624d80cf1042 0x1fdc3ff82a717dd 0x69c002832f0636 0x492002c8030352)) (q (w 0x8041ef805102ea 0x1a4c467866d0d62 0x1ffc153898d0722 0x69c197831b0fee) (w 0x274a2dbc1a50352 0x1de41cb82ab12ae 0x5d40c8819d0fb2 0x8041828b449443))))))) (q (q (q (q (q (q (w 0x1fdc51082a70f76 0x69c0028809010a 0x4a40288127034a 0x1606788030b6e) (w 0xa9c3bc807f0fed 0x144400242018556 0xf62002cbf117f6 0x26341c888cf0d62)) (q (w 0x582288c1a9034e 0x2ab41cb8131015a 0x6742e186410ef2 0x118c3dd86990d02) (w 0x13d45058ab908ee 0x232c38784b916ea 0x1d2c3aa86490dca 0x6a42d587570e9a))) (q (q (w 0x205411281ab000e 0x161c3b585e0800f 0x2ccc12c85d50b7a 0x20844df89b706fe) (w 0x285458f84d10f76 0x8e406788030316 0xe141dc8617075e 0x3fc255827d0fb2)) (q (w 0x6ac40b81a30352 0x2b6088830f0b3a 0x118e187859d04f9 0xbac1dd81cb1675) (w 0x68c40b84630dee 0x2a8a2c3c30f0596 0x1abc28083498692 0x72c0f481eb0472)))) (q (q (q (w 0x167416588170346 0x2b6056879a8b6f 0x161c41286af01da 0x118c37b89e905da) (w 0xc3c16581a3102e 0x2a3408e814c8c2f 0x68c2fe8b5b0812 0xbb44f4859d102e)) (q (w 0x1eea320c30f0596 0x190440180cf16ba 0x2c3c12686170026 0xbac2ce83030b6e) (w 0x118c37b82ed13d2 0xc3c16581a3102e 0x16dc07980ac8b6f 0x1bdc1768587104a))) (q (q (w 0xb2c0d1881708c6 0x2b62558bf7061e 0x2082231c3ad1619 0x148c40840ad815a) (w 0x16de20b850e8b0f 0x2bca30bc1ab034a 0x2042320c1a5034e 0x19043fb86818a4a)) (q (w 0x1d5c33885871012 0x202429588108b0f 0x169c3a6871f0c2e 0x1d3438f86168c83) (w 0x1a044064a218b4e 0x2b440e86410d03 0x2a361538a6c8c83 0x19c43208aa38fee))))) (q (q (q (q (w 0x2b440e85a70eae 0x1eec26d897e955b 0x200c57888c9019e 0x1e6c41082cb155a) (w 0x2df2556c0ad103a 0x29b415388030bf2 0xb2c2d787570ce2 0x207432087f71042)) (q (w 0x19c45464ae5815a 0x2bce2d78aeb8eae 0x2b941848b0f9006 0x2b440e86410fee) (w 0x17742688a9895cb 0xdcc2b9856f09e2 0x14342a78af31006 0x2354387880d14da))) (q (q (w 0x1d542c386710e3e 0x16bc3ab874d0e96 0x1fdc5568ae5104a 0x20740d581a50c82) (w 0x29b2056c821015a 0x185c40445878552 0x3d443f4641901a 0x3d4357487f8616)) (q (w 0x153c28646af81da 0x3cc30c87ba9533 0x16bc3a688ff019e 0x2ca42ea4619903a) (w 0x2b9602e811a955b 0x13e2579c5291021 0x40c3ff4b2982ea 0x42c3ec4b33815a)))) (q (q (q (w 0x1ffc1b984090332 0x200a5bec28b015a 0x19b45368b7d054e 0xc9c57987f70d26) (w 0x20225becb330f36 0x16642dd8bf513ee 0x6a40d3898d104a 0x2fbe0cc840293ef)) (q (w 0x1f644fb880306e6 0x2df45c3810b070a 0x2b43ff8af30fee 0x27de599879b064e) (w 0x10242018a330765 0xdcc40b81a30332 0x2b45f987fe9667 0x2fc6312806696fb))) (q (q (w 0xc8c18f8b0f0fed 0x2c3e4fb881d16fa 0xe142d58b89170d 0x6a40d3898c96fb) (w 0x27dc2d5881c9713 0x200c1b9840097eb 0x2c3c5368a8d0516 0x1a5c5c383850ce2)) (q (w 0x2b43ff8bf50eae 0x200c59987d897f7 0x2b43ff8b89073e 0x2b743b1439f961e) (w 0x134440187bb030e 0x173c1a7837306fe 0x694286854f11b2 0x1c3c3a6871f0356)))))) (q (q (q (q (q (w 0xe7c41285c50eaa 0x1a5c05687ff170e 0x27dc40e8bf50eae 0x79c3578ba295bb) (w 0x80415582190ef2 0x1eec0c387630516 0x68c1a786f706fe 0x20340e78b0f102e)) (q (w 0x1f645fd87f715ba 0x1d5c34b8b87071e 0x1ffc4fb881d17ea 0x28bc2e94201815a) (w 0x1d3447f82011722 0x20942e28bfb0fee 0x2b43ff8b87073e 0x20345fa87570d2e))) (q (q (w 0x2f4c48f420195ba 0x80440183730802 0x2fec3fb8add101a 0x1d5c34b8b87070a) (w 0x1ffc40b81a317ea 0x1ffc5f98b0f015a 0x17dc30c41a3815a 0xd3c2ea42018346)) (q (w 0x1d8c268854f073f 0x12840c684f90afe 0x8045d146198556 0x1f643388a8d0fee) (w 0x1d5c34b8b87071e 0x1d4c39d86190ef2 0x1ffc2d387550e1e 0x200c2fb881d015a)))) (q (q (q (w 0x2fcc0d185c50bf2 0x2fca100c0ad0ffe 0x2a343fb82010646 0x20742d387570ce2) (w 0x1ffc2fc85f71006 0x2fca100c1a3015a 0x1abe05687ff063e 0x17f41928aa31005)) (q (w 0x19b43a585af103a 0x1a4e0d18693119e 0x1a4c4c686af1005 0x69c0d480ad0ffe) (w 0x2632349c201104a 0xe440d481a71642 0x1ffc0d185fd1006 0x1a8c1af46af815a))) (q (q (w 0xf7c4c181870d32 0x233c34b86b10ee2 0x6a40d3898d0a22 0xb5c40a8225043a) (w 0x154405687ff0722 0x17f44018adb0ade 0x148440681a30abe 0x1a5c5c345118d5e)) (q (w 0x200c1c885110e4a 0x68c05687ff0bfa 0x175426884f08347 0x2e1c2ed86e48a23) (w 0x1a5c3a681ab0352 0x68c40e85a70eae 0x1ffc10088251022 0x12843bc45db815a))))) (q (q (q (q (w 0x1abe14582b50afa 0x5d40cd89d30ef1 0x1abc53687f68ef3 0x2df440e46af8516) (w 0x80441288110346 0xffa40bc0ad0ffe 0x1f6435788170ef2 0x200c1b985db158a)) (q (w 0x2354387873b1712 0x1d543a986970ce2 0x20742d387570e96 0x209434988110346) (w 0x2b605687ff0402 0x17ba0d1c3231745 0x6645d642018b3e 0xc741b18bd28bb7))) (q (q (w 0x1a4e21a84f086c7 0x48a056c0ad1041 0x24f450846af80e6 0xb8a3bcc0ad0ff6) (w 0x109240bc5ab1276 0x1a02412c47104be 0x21409146819442 0x12f2340c6811012)) (q (w 0x24ee0938123010a 0x812340c6811039 0x48c0d281a700a2 0x1fdc2d587570ce2) (w 0x200a340c81d0d02 0x1a042d5831315d6 0x24f640e87790f36 0x161c4fbc18f09ed)))) (q (q (q (w 0x19441d285bf1482 0x1a6c35186a50d4e 0x2e1c1e7810b06ba 0x1fdc49e87ff0662) (w 0x20541128221043a 0x1c3c33881ab0e86 0x1d5c34582df0eaa 0x270c34081a50b56)) (q (w 0x1de43cd80ad0ff6 0x8760d488cf103a 0x131426c849117f1 0x205411284f509ee) (w 0x89626c8ad88443 0x2e1c4e083d10441 0xc5c19487ff1006 0x1a2c38782df043a))) (q (q (w 0x1a042d587570eaa 0x1d0c46781a5034e 0x1de43cd81ab0352 0x69e05687fb103a) (w 0x64440180070fb1 0x205a003c175033e 0x2b43fd81a50352 0x1eec00381a7019e)) (q (w 0x1fec3bc879b1386 0x1a82003c81d015a 0x69e1ae84210d86 0x2a4c40e80071719) (w 0x25dc4e14007903a 0x1484320421d8d12 0x1d0c38e88110a4e 0x6ae0d581a90b7a))))))))) (q (q (q (q (q (q (q (q (w 0x2752110cbf7000d 0xde43dd43a592da 0x12d426880e50ba6 0x105c391897713aa) (w 0x161e05687fb0c2e 0x6ac2c382211019 0x2042110c821000e 0x1c11088090a4e)) (q (w 0x161e57987f68443 0x17442a78bf715b5 0x257c38f82df069e 0xa9c0d58a6d0cd2) (w 0x8844018af30fee 0x2b43fd81a50352 0x1e6a0d5c821000e 0x6a450882e3000a))) (q (q (w 0x1605687fb034a 0x14343866d14d9 0x17f44018587054e 0x1600381ab1042) (w 0x1b92003c32917dd 0x62c27a40ad8b7e 0x6a623b84b8834b 0x12ca0d5c2d114f1)) (q (w 0xcb45ad422192ca 0x185e0d084088b0f 0x2e62320cbb505c5 0x16645e046518bf2) (w 0x1c8e2d18a748d03 0x1aba3bcc323178d 0x1714563479b862e 0x5f60be82928f77)))) (q (q (q (w 0x1caa149c5f90ebd 0x203c4f6472b8a7e 0x1f660c089148ebf 0x2223fbc5a31551) (w 0x60c58f408981c6 0x1ffe2fb8b268ff7 0xaee15d822b0579 0x1eea15ec2cf0ef1)) (q (w 0xf043fb47798bee 0x11fe247847e8f77 0x2bd23fbc1bd127d 0x4c0a648038396) (w 0x29bc257414d8016 0x1254246805517be 0x202600284390876 0x203626984d9089d))) (q (q (w 0x175c408c82502b1 0x205e0e282e2902b 0x2d9240ec4171339 0x25941734821800a) (w 0x1744268834f0966 0x13844a648258b9e 0xc3c49749158b8e 0x12d45ef880c927b)) (q (w 0x2b8a4f6c00513aa 0x158433d4a118b42 0xb1416185dd0c26 0x154c28482e30b06) (w 0xcec17d4a21800a 0x17e4100433b8672 0x227458242018b8a 0x17142d08596945f))))) (q (q (q (q (w 0x29be2fc8b9494db 0x13e253ac323168d 0x4ea546c5a7167a 0x5ce0b881730322) (w 0x3a2549c2710ac5 0x3a600286070c56 0x12e2315c3231275 0x8f40e44aa38852)) (q (w 0x2b162b385f49553 0x2942563c1e70431 0x29462cf851f0a92 0x128444889b10f0d) (w 0x6c3a84ad98936 0x2b6e3c780170022 0x3a256ec5f71341 0x2b8e0818107021a))) (q (q (w 0x2bae1d7831105f9 0x2bce13282710af9 0x1d34345871f0ec1 0x2c1606f85ad0eae) (w 0xd12587c2cb17a1 0x54c0aa828304b6 0x178a141c16f1246 0x154c4964345949a)) (q (w 0x14287850d08ce 0x29362df85dc88cf 0x2b4258fc6cf0859 0x143d34ad1800a) (w 0x181e00286068f4f 0x182a004c0050011 0x141a3460b800a 0x1836002860c868f)))) (q (q (q (w 0x19ea309c0050c25 0x1433e467b800a 0x19de00286768cfb 0x19ca308c0050c21) (w 0x141144673800a 0x24b6002892c8453 0x2b02589c0051625 0x145b54ac1800a)) (q (w 0x274600289d09643 0x1e12593c0051681 0x145ef4785800a 0x160028bea9667) (w 0x2cf6294852f1131 0x22125a0c80d1429 0x24425a3c0eb01e2 0x2d961cb8a070302))) (q (q (w 0x2dae309866303c1 0x34c0b0803f068d 0x582069c0e10282 0x35c5998131007e) (w 0x11e4227864301a6 0x150427a84f7044a 0x1ae438786b10c8e 0x17044c185e30302)) (q (w 0x6041ed83970bc2 0x24b201fcb65072e 0x37c48840d3853e 0x506599844e81c3) (w 0xa7e298849b1125 0xf6a321c52b1151 0xe5c01f87710d76 0x79411c403f8302)))))) (q (q (q (q (q (w 0x16242c885c90606 0x2d96303861e9223 0x1fc095406980d2 0x1ecc3c88b7d833a) (w 0x126c1a24b878fa6 0x2e3624d857c9713 0x1b9a5cac4d31429 0x1b9e46a87430bc6)) (q (w 0x22145ccc0730255 0x166c45649939326 0xd1c2274bad8b32 0x3040218477176b) (w 0x12e427880290836 0x1bec38784b3095e 0x1da43b5876f11fe 0x138c2708be09783))) (q (q (w 0x12342148438978f 0x15942648be097a3 0x17e42cf8b5912f6 0xdcc56f88eb08de) (w 0x42c3cc4adf8f5a 0xec408587a297a7 0x2b7c5efc3b70f32 0x13442ea87b495bf)) (q (w 0x2fbe0de82e297d7 0x2fce12f825d02b1 0x10125fac30d04f9 0x1b7a12ec25d04a6) (w 0x18b25fbc42b1666 0xc2c4f2462d8c16 0x2fee06080e897f3 0xc044dec1e51379)))) (q (q (q (w 0x2ff618c859d05fa 0x26f617e89bd10b1 0x2ed25c9c3571725 0x168c5e14bff882a) (w 0x151c2a68a7e9787 0xf961f283ed1803 0x147a601cb5b1169 0x175c45a4c0583d6)) (q (w 0x15342e84c0789a2 0x151c6034c098a8e 0x126024840c980f 0x1ec2605c1bd0411) (w 0x1af42164c0d81e6 0x28dc3ab46bd8dc2 0x37c4bf4a378b5a 0x10fc0da8a5a981f))) (q (q (w 0x1d5433886d90412 0x152c2a385ad0eae 0x304e1f88c009823 0x22d260ac5f91169) (w 0xbf44314c178bfa 0x306e4da873e9833 0x3022609c3f91825 0x2c246044c1d8bfa)) (q (w 0x22d260fc233116a 0x40c4314c2195ea 0x30961bc84e49847 0x1f421f8c3f114fd) (w 0x22d2613c5a901b2 0x17e46044c2996b2 0x30ae11988b51612 0x300a616cc1d1169))))) (q (q (q (q (w 0x300e453859b1826 0x76c0de89e717a9 0xb9a4f3c2070412 0xde40de87d101b2) (w 0x307c60e884f069e 0x279c334895f116a 0x148451783e50516 0x18c22d845708ba)) (q (w 0x224445385291072 0x36660185b30b72 0xb04104868505bd 0x213c1a785b9837a) (w 0x218c45a8c1f183a 0x18c60185b301b2 0x14842948a2f1072 0x117422d84570516))) (q (q (w 0x229c2938891114e 0x1a162cf85ec81b3 0x20e402f82b50f1d 0x1202fcb01087a) (w 0xd1c58f443d8732 0x8dc40d8ad89603 0x11746118be095b3 0x213a58fc45708b6)) (q (w 0x80c4dd81b51842 0x76c1f882fc97ab 0x19c42a3828b17aa 0x15341f285a70eae) (w 0x20e451780d91162 0x116c22b852b0a46 0x9fa1f8c8a708ba 0xad428f883903b6)))) (q (q (q (w 0x2d0c02f878f084e 0xa2c1f8889115b2 0x1d5c33885a30a96 0x169c3aa870f0db2) (w 0x3644588549114e 0x115c22d845d17c2 0xfe417e405f963e 0x213a1f8c05f07ca)) (q (w 0x148c51789bb13ca 0x80c13f81b51122 0xfc40ed820d1072 0x19c41fc83f70516) (w 0x17c45385af0eae 0x11745f080d91162 0x2d3a02fc45708b6 0x2c7a06cc5470a9a))) (q (q (w 0x15342e7405f80be 0x134445a827f8a8e 0x224460b8417095e 0x3074612827e87e3) (w 0x16ac45888b50bfa 0x205a13fc45d08ae 0x6643098123019e 0x42c1cc87ef0cf6)) (q (w 0x167c45c8107021a 0x1a5c17d868b0a7a 0x35c30543f98582 0x10f2310c0670c42) (w 0x41c0db81bb073a 0x1f4221ec20305f6 0x211445a837901ca 0x2d0e1f28403069e))))))) (q (q (q (q (q (q (w 0x19c434b853d0879 0x144221ec2c10eae 0x151c2a685ff15b2 0x176413f87550e1e) (w 0x6845a1843307ee 0x17c11982310572 0x843108c131162 0x1a2c08881ff124a)) (q (w 0xae421e81df0156 0x9fc3ab82330462 0xfde41c828b00be 0x234437185c10dc9) (w 0x6dc0dd81070c26 0x77c1fb8209037a 0x1d3429e828b087a 0x19c441c82c10d2e))) (q (q (w 0x28ba1fbc27f0eae 0x115c290852707e2 0x23fc453845d08b6 0x30a21f8c27f0e9a) (w 0xfc41fb88b90b3e 0x306445383e50a92 0x48a1fbc3e51826 0x252422f462181e2)) (q (w 0x146401b81229293 0x6f402881a1113a 0x80c10382b9036a 0x152c2a382330462) (w 0x1d5c33881db1072 0x7cc4a4828b04fe 0x229c1fb851d0626 0x22e201bc3e500be)))) (q (q (q (w 0x218c2a4843d1852 0xfdc0ed851d006e 0x229c1f2828b1072 0x1424171403784fe) (w 0x109c0918439019e 0x152c2a483f90a3e 0x48a1fbc2c10d16 0x182a1fcc925019e)) (q (w 0x10f60f0865d020e 0x714284843f00a6 0x229c2b083f707f2 0x14e2a9849f0d16) (w 0x2a321fbc59f16b1 0xff41fa85d709a2 0x17c2a3805302ea 0x7ec3aa86d90eae))) (q (q (w 0x22c410b820d042a 0xfdc45c857d0a52 0x224424f857f116a 0xa2c15a8adb0a56) (w 0x28bc13f87530e76 0x115c22e80370a4a 0x15241f288a708b6 0xdc10a820d1832)) (q (w 0x168c56b403787ca 0x213c1f288a700a7 0x3d422f4215806e 0x12c0b943e581da) (w 0x3b409d43f98026 0x187413f43fd81e6 0x175445a449f884e 0xbb406784b309a2))))) (q (q (q (q (w 0x8cc2a6858d1612 0x175228ec31f0a8e 0x115c2a688b509ca 0x3cc30ec54708ba) (w 0x2c2402f8037109e 0x2b6601b884f0466 0x2b6409183f505e5 0x11c41c8203036a)) (q (w 0x147c0ed820d03ea 0xc7c33888ff0a3a 0x85442787570e9a 0x8cc2a4803704fe) (w 0x229c02f828b0a96 0xd3c6004037893e 0xdc11882b680bf 0x16bc45841f58466))) (q (q (w 0x281c17d42158a52 0x1d5c3a5869711aa 0xfd660687d084ff 0x7d42948b8f1161) (w 0x90c339449f884e 0x16fc0f084670cba 0x1042af85610b02 0x2edc57e85e311ee)) (q (w 0xa2c29e839104fe 0x1aec292889d03f6 0x23543a6871f0eae 0xdc43a82150e96) (w 0x168c602403783ea 0x22e210ac54b0a92 0x206c1188a51006e 0x854431854b046e)))) (q (q (q (w 0x127c0fa820d03ea 0xc5c17e4037914e 0x127e1e884f683eb 0x1436121824b0a19) (w 0x19a28ec1bb0411 0x62c4ac4ad996ca 0x2d0e1e184ec95b7 0xfd25a7c18b07bd)) (q (w 0x3ac22f43f5830e 0x2d9615f82de96b3 0x29fa5eac58d05d5 0x19f43994a7f869e) (w 0x30060678a148e67 0x17b21fac18b07e9 0x283a530ca611686 0x13d447987130b06))) (q (q (w 0x2d0e309866291e7 0x13c2601c529114d 0x300c41c4c058936 0x303659183e09807) (w 0x279a609c527114d 0x2b6c1c28a9d0ce2 0x126c153810310c6 0x2a724f3c18b00c6)) (q (w 0x279c29c4a9d8ce2 0x279e44881fb0a06 0x227456dc521114d 0xfc443a8c0313ce) (w 0xe144ac49e79826 0x22d42cc85f7143a 0x21d460182a70a92 0x304c448849b07e2)))))) (q (q (q (q (q (w 0x5a40a780b8982f 0x287456e88d90b9e 0x151c2a4854d0bee 0x1f4445a8599006e) (w 0x6040c3878f0fde 0xfc443a8175031a 0x304c22d8457094e 0x27d44274169982e)) (q (w 0x218c17e84ab03b6 0xfc443a83850722 0x25640b488b91806 0x224424d8a9d113a) (w 0x21d460182a71826 0x5a6453852107e2 0x15462a985511259 0x28ac093802f16b1))) (q (q (w 0x53c4f1881c92b3 0x16cc60485cf09a2 0xdc2a3854d12b2 0x126c22d8457094e) (w 0x279c3d88c131122 0x1fbc0c6878f02ea 0x5a40c387d10302 0x227445a83f110ea)) (q (w 0x62c4e2416995b6 0x17b41f18c2c87e3 0x5a42da85b11172 0xfc21f1c5490a9a) (w 0x15242d885ed070a 0x23641a783e310ea 0x151c2e784d11172 0x22d40b485b50a9a)))) (q (q (q (w 0x22740de82de87e3 0x1acc4af88a70a42 0xa9c02f82c107b2 0x218c41c884f00bf) (w 0x1ec418d832f064e 0xe141f1887507e2 0x15242a688b90bda 0xf8e0b485b10b6a)) (q (w 0x1ec40b483151845 0xb040c580e087e3 0xc94431884f0722 0x21d43d883e30632) (w 0x16d4604834f07e2 0x304c44840e182d2 0xf8435c870f139a 0x30241a787b10316))) (q (q (w 0x15342a385cf09a2 0x20e415381690b6a 0x22d41f8887501c2 0x213c1c8805e81c3) (w 0xc9c43a88631072 0x384196831b065e 0x17e0b485b507c6 0x22c41a78379184d)) (q (w 0x168450640e180be 0x252a0b4c5490a9a 0xa6410443e3882e 0x107c28743f18372) (w 0x13442e745b1837e 0x1b84080860c8b6b 0x1f424acc0fd0a7a 0x46410449cd86ae))))) (q (q (q (q (w 0x278e2af857c8233 0xe54546867d1481 0xd3c1258c070716 0x1d8c30183df1572) (w 0x176429e83cf0316 0x1d5438787570d76 0x17c45887b10b5e 0x15342b6851093cf)) (q (w 0x142408c4a0d8a8e 0x15f427784af0966 0x23fc3ab8671141a 0x1cec3aa870f0e9a) (w 0x17c45885af0ea6 0x1ec40c187d106f2 0x1b0208cc9e710ea 0x16fc25784b301ba))) (q (q (w 0x1264248856d0bba 0x1ec429e84f10936 0xde408c85d509a2 0x151c2a681830fa2) (w 0x1d2c46a874d11fe 0x1ec42d787550e1e 0x279c43a805f1162 0x15b613682068233)) (q (w 0x1f44506c3790ba9 0x13d45058a8d89a2 0x1c3c08c85470a9a 0x22c445a85af0eaa) (w 0x4664f3887500be 0x1c3c2a3854d0a21 0x17c45885af0eaa 0x1ec40c187d106f2)))) (q (q (q (w 0x1d5438784f710ea 0x144602f88b10b5e 0x279e33b81df0c19 0x46415385730a21) (w 0x36208cc8b51072 0xde402f88b10226 0x62c43a81830fa2 0x2bb44ac40d9916a)) (q (w 0x1d5c31d80d91572 0x15dc2af87550e1e 0x1d4c39d857f0932 0x17c45887b10b5e) (w 0x16fc2e0892c81b3 0x126424885710bba 0x60c54645118a7a 0x153428884f709e2))) (q (q (w 0x1c3c3a588d50a8e 0x22c43d885af0eaa 0xa7414888b500be 0x46406c82a710ea) (w 0x13441cf40d99072 0x15340c584f507c2 0x1c3c3ab86bb0a8e 0x22c43d885af0eaa)) (q (w 0x5a4611411980be 0x22e408c88750bf2 0x25fa08cc7b101b2 0x46445a42918226) (w 0x1fbc1db84008233 0xccc160810b01c2 0x17e4427816910c6 0x22e401b88b51856)))))))) (q (q (q (q (q (q (q (w 0x36602f87b101b2 0x38607e8101068d 0x46415380d910e9 0x109c10a40d99072) (w 0x175a08cc4b9114e 0x230a1cfc4d1069e 0x126c5ee45118616 0x85429584271122)) (q (w 0x1d5438786d901b2 0x17c45887b10b5e 0x85652084f681b3 0x36658f80d9114d) (w 0x29820b4c5f902d1 0x117422d85490a9a 0x14622b8c8b90b42 0x17523d8c54b0a8e))) (q (q (w 0x13e426884dd163a 0x13762a3854d0932 0x25661ca838b0cf5 0x95c1f281a303ed) (w 0xbf40b885a307f2 0x116c11b82331186 0x95e06c830d08ba 0x68c0918073014d)) (q (w 0x364191845b0466 0x11740b6816f07fa 0x8cc11b83c901b2 0x5b623d844e814f) (w 0xf261db810b0fdd 0x151c2a68a7f176d 0x95a1fcc7570d76 0x25f43c78385032e)))) (q (q (q (w 0x17c45880d913a6 0x1f444b888b484af 0xc3412b818707ea 0x266c3f783f910c6) (w 0x3641e782a70c06 0x1d5438787570d76 0x17c45888b90b5e 0xdcc464861c84af)) (q (w 0xfe645a82cb01b2 0x77c25c8b1117d9 0x9fc4c184990922 0xffc268838509e2) (w 0x14f42a683730baa 0x1d5438780370a8e 0x42c3f78199063e 0x3643a588d51196))) (q (q (w 0xff42688c0487fb 0x218c45a83730baa 0x153412b887507f2 0x117422d84eb0a8e) (w 0x22e42d787550e1e 0x95e41c805f1162 0xc8c1658bc3114d 0x1e3a1fcc0d904ae)) (q (w 0x11ec112897d01a6 0x9c425c8175032e 0x9fc2f18983014e 0x218c08583910fde) (w 0x14f41e78afd07f2 0x117422d84eb01b2 0x1c3c3a588d51196 0x22c445c85af0eaa))))) (q (q (q (q (w 0x18aa053c25700be 0x18740cf80d381e6 0x95c05388751612 0x29e02f80d90466) (w 0x1e424585b509e1 0x1e3c099809b08be 0x15340c3818d0fa2 0x1d8a12bc0370a8e)) (q (w 0x1c3c2a384f5073e 0x17c45885af0eaa 0x5c412b816e873f 0x2c8424c8ad084af) (w 0x260c1ec856106aa 0xfe646a853d0bc6 0x129c22f8077159d 0x1e3c12b809b0266))) (q (q (w 0xe7c0c3818d0fa2 0x36401b845b08ae 0x22c42d787550e1e 0x22d40b7817100be) (w 0xa9c30183f9070a 0x1aec22e845b09d6 0x213c3aa870f0eae 0x16bc3a583cf014e)) (q (w 0x20e445c805f1162 0xe7e25e812484af 0x266a1fccab91259 0xa9443543fd854e) (w 0x6440cb87d10f1e 0x36402f88b102ea 0xff43f7825708bf 0x16bc3ab86bb1072)))) (q (q (q (w 0x213c02f88b11172 0x232c08c4257814e 0x70416f41198e96 0x1974339860b06aa) (w 0x4342f1827103c2 0xb044e08391020e 0x70646a8afd0a7a 0x7ec0e0811910c5)) (q (w 0x1d5c345869704ae 0x22c445c85af0e96 0x706053884f00be 0xc044a48b7911ad) (w 0x2f8c02581f70b46 0xebc0b8816f05fa 0x117422d82330626 0x120b7c0d90332))) (q (q (w 0xb7c01381b701ae 0x1d5c345853d108a 0xb0402f88b10b5e 0x41c0dd80048467) (w 0x1a6c1ae8143127e 0x17c458853d0c22 0x80a002c39d0732 0x95e0db829d05f2)) (q (w 0x1a6c27b8ac306b9 0x95c33e8611000a 0x1c3c3ab86710a7a 0x17c45885af0eaa) (w 0xe640e080a7109e 0x8ca002c8b9073a 0x22e4002839d0732 0x119a002c0a7109e)))))) (q (q (q (q (q (w 0x14f4291889d037a 0x21140a287d08467 0x13442ea834f06f2 0x151c2a68c0516aa) (w 0x22440a2c05f1162 0x1704453847b0466 0x22d40ee84b90b02 0x26b42f189830bc2)) (q (w 0x13ac0b78863000a 0x1d5c34b845d08b6 0x2354465874d0e3e 0x16bc3aa870f0e96) (w 0x22c4053884f1172 0x20e40e0887500be 0x1f440bc8a0a800b 0xffc20385ff06f2))) (q (q (w 0x1e3a0b7c05f006e 0x3640ba81a113a6 0x36418987ef02de 0x22c42d787550e1e) (w 0x1fbc085886300be 0x229a0b7c1c110ea 0x8ce2f185610466 0x129c2688a0d012d)) (q (w 0x115c2a68231180a 0x224401b854708b6 0x147c05480d90342 0x2f943c788a70b46) (w 0x109c23d82331122 0x22d425c85810b82 0xe142f189830bc2 0x1fbc085886302de)))) (q (q (q (w 0x116c2a48839000a 0x232c3a6871f0a96 0x1d54387874b11aa 0x17c45888b90b5e) (w 0x70443a80a7109e 0x22c408c85ae800b 0x14ac453409780be 0x1c3c0a288b48153)) (q (w 0x218c05488910eaa 0x70443a8005012e 0x22c42d780a7109e 0x1104320400580be) (w 0x1445e78a51057e 0x6f44fa820903b6 0x206c1188523113a 0x156c427854b046e))) (q (q (w 0x1ec204bc2a701b2 0x8c406788c7140a 0x7543d840a781b2 0x494222844300f2) (w 0x18643c78081014e 0x115c2a682310a6e 0x23fc06c803708b6 0x1cec3aa870f0e9a)) (q (w 0x17c45885af0ea6 0x22c40c3886a80f3 0x25c03c40a980be 0x16bc3ab868b0ce2) (w 0xa9c05487d108be 0x156c03cc84f1072 0x16841c285f509da 0x116c22e85490a9a))))) (q (q (q (q (w 0x17c458800501b2 0x3044028839e812f 0x17c45880d9014e 0x2e3a08cc8911072) (w 0x6f43bd8209086e 0x2d541e88119113a 0x1f4404b88910936 0x19c415386050152)) (q (w 0x16bc3a688ff0eae 0x213c43a883908be 0xe142fa84ed0ab6 0x11742a4854d0b42) (w 0x17642b880d908b6 0x25e02f88b1000a 0x33c07889cd05c1 0x51630c878f1746))) (q (q (w 0x23f44a482bf0c0a 0x25c0fa831703d2 0x1d4c345870f0e76 0x213c2d787570eaa) (w 0xe142fa84ed0ab6 0x117422d85490a9a 0x168402f88b101b2 0x21d400285d90ae2)) (q (w 0x60415383de812f 0x156c0e0c7ef02df 0x1e4002423381b2 0x14ea03cc05f1162) (w 0x1e4448849b0232 0x23fc15380a90fa2 0x8cc427845f0e9a 0x25c2d787570d76)))) (q (q (q (w 0x22c4002883910ea 0x1aec0e088b500be 0x22c441c85af0eae 0x1e604b887500be) (w 0x103c4db8b630fa1 0x206c2a6887f0b2e 0x168402f88b10a96 0xb2c06c8317000a)) (q (w 0x156c3f78181116a 0x1e443a800501b2 0xafc0a289488233 0xf0c0fa88fd03d2) (w 0x1e418b85a10a9a 0x1c3c3ab868b01b2 0x16bc3a9873b0eaa 0x17c4588119109e))) (q (q (w 0xfe203cc00510ea 0x124411f829506a2 0x2dd44be83db044a 0x14f403c87ef0302) (w 0x1c3c3ab86bb012e 0x46442785af0eaa 0x22d443a805f1162 0x25e03d862080f3)) (q (w 0x1403c81691169 0x12bc0148ae280f3 0xdfc2ea84d112fe 0x151c2a681870fa2) (w 0x218c2d7874d11fe 0x213c02f88b100f2 0x1d8c1a78aac8233 0x1c3c2a3854d0232))))))) (q (q (q (q (q (q (w 0x17c45885af0eaa 0xfd40d14119854e 0x135458e414581b2 0x1244268892d0baa) (w 0x14f42a684f709ea 0xa841c384dd0a8e 0x1aec3b183db04ce 0x16bc3aa870f0eae)) (q (w 0x17c458807910c6 0x26c1f281a282d3 0x134427c848b0176 0x5140b4834f0baa) (w 0x20e43c7819700fe 0x151c2a681190c32 0x1c3c42780d9006e 0x1fbc3a9873b0eaa))) (q (q (w 0x1e443185af0216 0x21d445a805f1162 0x466002884f1856 0x33c05387f71139) (w 0x29e41c805f1162 0x1e3c02f8be901b1 0x1d3447f80a7031a 0x1fbc22f82d70662)) (q (w 0x1e443185ad0216 0x20e415380a90fa2 0x17c45888750232 0x2a6248880c814f) (w 0x19f429e84f509ee 0xf7c1aa8351071a 0x21d415380a70ec6 0x1c3c3ab86bb0a7a)))) (q (q (q (w 0x1e443185ad0eaa 0x17c45888390232 0x101461288d2814f 0x151c22e84570bf2) (w 0x4343064145806e 0x51445a4169820e 0x36405383c90332 0x1e4431810b0fde)) (q (w 0x208455b40a7800a 0x15fc24c849b1482 0xd1c15082470386 0x41c0b4810d0cee) (w 0x23fc29e8387071a 0x9c3a9873b0e9a 0x1d5c34582e105be 0x1e443182c10b5a))) (q (q (w 0x51602f88b10232 0x26b414a810d0879 0x1a5c35d814507b2 0xb7c01380a703f6) (w 0x16b43ab868b05c2 0x46403c88630582 0x4aa0a2c05f1162 0x83c108852b097a)) (q (w 0x64421388a714a2 0x5141ab87d10972 0x206c118810b0fde 0x1406c854b046e) (w 0x218c2d6874b1196 0x17c458811900f2 0x13b42f8405f814e 0x117422d85491272))))) (q (q (q (q (w 0xca460a80d9006e 0x36402f88750792 0x29c03c8863000a 0x26b40fe82de800b) (w 0x17e0ef8612806f 0x15f203cc48b088d 0x2fb421680a788f6 0x3f4080860b0d92)) (q (w 0x6e433d40d98972 0xf402282068233 0x10c5fd4045885a 0x1d2c46584b9028b) (w 0x6fc10441a38b5a 0xac10441c18042 0x1145f680a683eb 0x12e402183470d9e))) (q (q (w 0x1d2c46587570ce2 0x1162d687530e76 0x112053c14307b1 0x25642f14045820e) (w 0x12ba0a1c4210d8a 0x1d0a0fec41b15fe 0x8462a282270cea 0x12e2113c4c50e85)) (q (w 0x8ce27b823197da 0x1d2c46582a701b1 0x107c20b87530e76 0x16b43a688ff096a) (w 0x384367823281b3 0x105c20f818b0202 0x232c3a688ff096a 0x16b43aa870f0e96)))) (q (q (q (w 0x8462a182108467 0x13d423b84d30dc1 0x8de27b84b9044a 0x91e30680090422) (w 0x95e0c588cb0202 0x16b43aa870f0e96 0x8cc06880dd05ae 0xe7e20d84ae8467)) (q (w 0x2f62119c1030465 0xd2c3e243c986e6 0x17521edc7d70f86 0xf9643d85c515a6) (w 0x238c456805310d1 0x14e1e483e51576 0xe8c08b826b0ad9 0x17742f184f70b82))) (q (q (w 0x14e268805307eb 0xfe62d183af15ad 0x8cc1fec4db00a5 0x1c3c46a87570ce2) (w 0x3fc3a9873b0eaa 0x11dc30586a90966 0x105c20f8b0108f6 0x4043a688ff096a)) (q (w 0x1d2c46584b901fa 0xfe43f9443d8b5a 0xfe6455886710f2 0x10f607f8233087a) (w 0x814104826503c5 0x11dc23d80528883 0x23543ab8671101a 0x1d4c39d87550e1e)))))) (q (q (q (q (w 0x16b43a588cb0972 0x2fb4279405381fe 0x23fc119805313aa 0x12e43aa870f0e9a) (w 0x1b3c08980db1196 0x2410886a901c2 0x37430582d70e96 0x16b4080843d01fa)) (q (w 0x14e11980ff07f2 0x14a21ec0e11019 0x107c21e40538206 0x20d2221c4b3096a) (w 0x1f741d78ad70b46 0x20ac119882d01fe 0xedc100405380a6 0x14e08180528403))) (q (q (w 0x1d0c0e4821f0591 0x197432b84c50882 0x1b7c031842913a2 0x384410860b0c26) (w 0x12e408080fd0206 0x21b2119c4651196 0x21c411984190a46 0x12cc25a887310de)) (q (w 0x1d5c338874d11fe 0xb2616b85ad0e96 0x11162ea85bd0bb9 0x8ca22bc18b15d9) (w 0x3f408180090422 0xb5c22b82118202 0x18ec25984b50592 0x1d3447f87570ce2)))) (q (q (w 0x78a119c5ad0e96 0x2aa40e482070436 0x44c12341c98882 0x14c16b823301ba) (w 0x3f408187550e1e 0x16b43a588cb0202 0x2fb423d83fc8467 0x197c36686ab085a)) (q (w 0x9401584410cc6 0x19c416b82110832 0x1d5438788d50eae 0x40408187530e76) (w 0x1d2c46584b901fe 0x23fc25984b5079e 0x123c5ad0e9a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,235),(3,77378373754336013704224921),(4,220453289377796),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,972878685320454277),(25,42041460300838040539006814173208412305),(26,633901773084911518939671339176),(27,6288309566936781686715703032684585),(31,571992890830921759),(34,4464436355250673491972),(36,113263121064073),(41,815243899651792921),(47,14942110420226847948804),(52,21762140573662811898560516),(56,5030552625516973389041000359534712),(60,7969898772232433369169),(68,30528771416412520993398789),(75,6789163015433608175749),(83,96716463925149483609071637),(84,224307486367825),(86,1878070870179274802),(90,6494006103054195196039),(94,9408979023552426025150),(97,1270064574955225115),(101,100067639189659),(105,9150400305011962912921),(108,4464566965136955482132),(112,27447730180),(116,15717068780756244143063044),(125,534848433545741433865466085508),(140,122105418945716624359235621),(151,77078245219249011094184093),(158,4462669911486872350414054800638092),(160,32039854985043496782700550),(161,519972560380954587627480715107343937142788),(162,2619671861042153168900),(163,77380661164109754017374368),(165,547232367410423296172934414472),(166,995384038536683655),(168,56826191963905616159858828),(180,26642669572),(182,15053043121985788936263),(183,1441187619047546911),(185,549711270910478344306996428942),(190,1441187618040832017),(209,4464346268413108330500),(210,193520221036569),(211,16616891588725547927190913084222046212),(212,22951895119),(213,75564874335441879613825181),(224,10920927381589449678853),(227,10773348923201055662084),(228,49187399595452568969180517674487169028),(234,810742502202318980),(235,1026915284316102788),(236,1026919682362613892),(240,1324083581899038726),(241,1324087980348203014),(250,10920783266401373716485),(251,1035923583082487942),(252,1035927981531652230),(254,1603468391099416653),(256,9408979015306088816799),(264,8377368057037973725753358749474820),(266,1837662169127927840),(270,20737073181),(272,20737392660),(274,23622950944),(275,1860040528415645746),(276,1806001728584532012),(280,1540410298392444934),(281,7084364968204119121945),(282,8412562077158187901096),(283,1783618989437304864),(291,626455997227465170172739002388),(298,623979815286658158755778363540),(299,1022644860320170146985150660612),(302,9445800424966601416864),(309,210015244132399),(318,1107986675685302447),(319,1697926882668240934),(321,38884422116383384638206448489983058068),(322,77380661420850670529659086),(328,66526627766297),(329,631425893227580086235621040293),(335,1117018613011644497),(349,105564995911824),(350,1031423831812808851),(362,2693539909277646528532),(382,104465954168998),(386,2892073),(405,833231906056503320),(410,614076294861681134167680811156),(413,1396149423549374502),(417,124826092160020613624643610),(418,572017631184797744),(419,224851335888900),(420,74357276694911356073320595),(421,140200686051509),(433,1031430430090764457),(434,633896029395834120409508454545),(436,8633927506343123763357),(449,572024230268207152),(461,1720444884831658015),(463,186923755470925),(466,196269604307017),(469,9408893426020367302818),(473,8633945526239057166495),(474,631425893227580087885358186656),(477,9408893424920318804130),(484,1139514621720789020),(493,6678423985498255441948),(497,229254952984596),(498,7464553198301697593706603067605056),(504,10920927390935567114248),(506,4259921503334790441552983854188223995735949337),(507,9408979019154983493822),(508,1135006616195088414),(517,112163609419908),(518,113263121064070),(519,63777626210742465494925444),(520,124804368744580),(530,130307430383788),(536,14631461010),(542,477432693026660356),(544,89471357580214822426968070),(545,12544263407213568270356),(546,115461750888668854173556846),(551,1837526928123871308),(553,923326993851793540),(561,74356059178275094828277929),(563,7220800292717316084018185115123748),(575,227057674608713),(579,16040902799),(580,71939277553794800009076881),(591,1585311053662117949),(597,136901949841589),(600,1531279404817784852),(603,187472907206688),(611,1860053722488070170),(614,139652943691931),(638,26106167395),(640,15436906723),(645,195720251220036),(646,1603336999258267693),(648,1107989974220185769),(649,13134568224769045602309),(653,16040706215),(654,10920711208807335788549),(680,32947139749155317058322478),(682,1639370194458083372),(685,1148518522441425049),(689,1648386740299874350),(693,131407076245678),(701,1914090322020401200),(707,9335174032858675683481),(709,9445872513899271258316),(711,9445872506202622533789),(713,1022418282630906004),(714,1153060609606516829),(724,544968543817842708),(728,1603336999258103813),(731,1603336999258365988),(732,30527590802285351592599560),(737,1819523526945357882),(741,1148555905367113890),(749,4746561748935957752424567479197849),(751,1720444884831576111),(757,193519415459869),(761,15436529822),(771,213856219611140),(772,27985149972),(773,216055242866692),(774,218254266122244),(775,6174588948),(776,1751958533056086060),(777,222652312633348),(778,27985150020),(779,77378373745326615895941265),(780,111234163051921928396218385),(781,21542699028),(784,6789122481387425824901),(785,3318025),(786,3350793),(788,3547409),(789,9150400305011962880148),(790,1992383481144800231428),(792,3350807),(795,3449113),(796,14508622630536774728974344),(797,3547417),(798,3219739),(801,136352932110456),(802,833265441161150488),(803,3383583),(804,3547423),(808,1148557008569901229),(809,3350817),(812,3350821),(813,3186983),(815,3252519),(816,3285287),(818,3350823),(821,9076816013242425368754),(822,3481897),(824,3547433),(825,1769972931565568044),(827,1783483730447679532),(828,1751958535203831884),(829,1819512527466643500),(830,1842030525603495980),(831,1769972933713313868),(832,1148557009912266936),(834,9445881521099197178046),(837,3547445),(838,2548009),(840,3137847),(841,1585317651268821061),(843,3547447),(844,1824016129241759820),(846,3219773),(850,3350845),(851,3187007),(854,3350847),(855,6789163015433339699335),(861,3547457),(862,32039854985043498058178566),(864,262473514794756239832910438404),(865,3285317),(866,3318085),(869,26643038307),(870,3318087),(874,3449161),(875,2695238),(876,3514697),(878,869295344739147911),(879,27381235811),(880,1783483732595425356),(881,27112800355),(882,229256362475570),(883,1022659369090410668445915365426),(884,1837537925454839866),(886,1535763211088166944),(887,833250051756556328),(889,486444291267829796),(891,9335106447525834768546),(893,3449175),(895,3514711),(897,756685010740740136),(898,1026900988382969956),(903,3514721),(904,3481957),(906,900800198816596040),(907,864771401797632064),(908,138548264091780),(909,1143994578694602878),(911,3416421),(912,6936804533563037032601),(913,8523224525002509770911),(916,3285357),(917,4021840617514677665836),(920,819735405523927094),(921,1652879341253935148),(925,3481969),(926,633901169285962898889598427296),(929,227057339220018),(930,126453636186244),(931,684627416702812184),(932,810728206269186100),(935,3449209),(936,657604719426961424),(940,8634116662475946909868),(941,572024228254588959),(942,5192876272810820787439669213397137),(943,633894216007104708911106392080),(944,107605761626495690282967060),(946,3137877),(947,13134568224770857803817),(956,1148557009912176828),(957,15385039458423552778281),(962,6247244619348885847475056300572676),(973,6752269527285920596103),(979,6247244619348885847475057709973510),(989,77380661335251488196714671),(995,68915560935102388437680265),(1004,572017630178050079),(1010,711649014467035166),(1019,4464566959640202780692),(1021,237593),(1023,15385733114483678085188),(1025,9334921796642577686697),(1027,1117012568181407864),(1028,6896831385946566913314194855370773),(1030,224307486367822),(1032,71637267518359673010102420),(1034,633901773084911518938060529812),(1035,11363649242107861958661),(1038,454914145268604936),(1040,30225949719762040749342724),(1042,77380587633867216986079252),(1047,77378373727311667630825632),(1058,544968543952085012),(1068,77077654905422054654574754),(1086,1144039663100477509),(1088,846777897163571333),(1089,42540427894171886084087061399695802528),(1090,1116972980930379896),(1091,4624934140076169162931527503552660),(1092,180324806459400),(1120,2892057),(1122,6936804533563372576901),(1124,869294245831483545),(1125,3383639),(1126,1544778657552711688),(1127,3383607),(1128,3456788386828941752405645341575308781704757252),(1129,1153061709319864540),(1130,3383679),(1132,1153061709319864508),(1133,8707854093673433071668),(1134,833250047998459944),(1135,7969862735736350122120),(1136,1720513054888542270),(1137,1148557007965921468),(1138,12544812889798481444884),(1139,2793542),(1140,9408965508355497320607),(1141,1148557007965921461),(1142,141304358969408),(1143,141303955308608),(1144,23018995744),(1145,38387453470820997590679577),(1146,25703350304),(1147,1720444884831707191),(1148,141295700869184),(1149,1148519072331514015),(1150,1148519072331612319),(1151,3416405),(1152,2892117),(1153,684613120769458200),(1154,833250047998476328),(1155,833201119059836952),(1156,2891846),(1157,2892097),(1158,21542600736),(1159,2951771819858194726944),(1160,626473528607488226524034048162),(1161,7084378484500895105049),(1162,1153060607526084765),(1163,65288783377165563067891740),(1164,7121168378863580069916),(1165,7010478906672380321934),(1166,1112492474403037332),(1167,8633945523490613698722),(1168,8006697660043565269044),(1169,8191070527389791625358),(1170,1387138925356941332),(1171,3137905),(1172,1603349094087557156),(1173,1153060608666992819),(1174,32039854985043497118449708),(1175,1153058408301527223),(1176,846777897163399315),(1177,22951878671),(1178,6936804533563641110676),(1179,9445872513898734166197),(1181,9150413815810844991636),(1182,1153058408301519029),(1183,544965795038658580),(1184,1148522370933645490),(1185,855785096552456327),(1186,130307430523045),(1187,77380587620352029118365877),(1189,27984953364),(1190,9445872513898734067869),(1191,633901773306272447823716139170),(1192,1441256888481480736),(1193,7969709598505209856136),(1194,6198831174628346757150),(1195,1589806406750830624),(1196,14905541226988472623148),(1197,833250047327371304),(1198,1053947328648847525),(1199,3416373),(1200,833250050884157480),(1201,833258850064728118),(1202,2793781),(1203,1535756613347213332),(1204,306273915075067924),(1205,306275014788022292),(1206,2924885),(1207,454917442997878804),(1208,9334881264245931221140),(1209,855785096552505513),(1210,30527775292244086355132436),(1211,3514709),(1212,1153060605445120093),(1213,9445881522749001416894),(1215,8120926228),(1216,8120729620),(1217,210015244476478),(1218,1148519072331612326),(1219,1148554808674230456),(1220,77380587377133459179020441),(1221,1121498015665127448),(1222,11437553318590417354790),(1223,2793769),(1224,30527775292244086959185958),(1225,5030572427419408971849792916439160),(1226,9371842310234642309262),(1227,86871619674145),(1228,572024227583500343),(1229,1441221704109391903),(1230,414375151082700808),(1231,360328107061936136),(1232,9445881522749001547998),(1233,1333157302144147492),(1234,1387141674270367780),(1235,1148519072331636895),(1236,1121496924677243028),(1237,22079373332),(1238,1396149973036736550),(1239,9335106447525364908189),(1240,8633945523490613641361),(1241,9224412492627606724791),(1242,28790456400),(1243,9334881264245931221139),(1244,210023566794879),(1245,10920927384338698674214),(1246,631420149206582906963197501602),(1247,9334881264245931221125),(1248,11437553318590417379366),(1249,22817447965),(1250,414366904007229472),(1251,6174588960),(1252,1026930679088717888),(1253,22884876320),(1255,2695465),(1256,3911115110478942248964),(1257,23622582289),(1258,186923755470921),(1259,98966515687445),(1260,77378373754336014710857885),(1261,186933889433620),(1262,8191210155471317229725),(1263,1026930678283411508),(1264,1026930678417629238),(1265,1657394487230062640),(1266,846777897297813668),(1267,2150079035656061487387155575750660),(1268,1121499673590669445),(1269,8449437548707872874653),(1270,841831266974871998401536761862),(1271,3023201),(1272,486439342659993632),(1273,1855538577183154246),(1274,10920927390936103985190),(1275,871596833267687265493795930128),(1276,176478864670768),(1277,1121500773102272665),(1278,828761849185280148),(1279,1387137825643986969),(1280,3481929),(1281,1121499673590669476),(1283,210015244238899),(1284,22817644612),(1285,23622582301),(1287,1950087779065298969),(1288,9445881522747390484639),(1289,22818627676),(1290,6174277652),(1291,50581897158676),(1292,50581897388057),(1293,9224227824150620070042),(1294,9445881522749001547966),(1295,176477790928928),(1296,520002634509167614065730326336866690842628),(1297,16912711773),(1298,67076786536498),(1299,1585367134056661024),(1300,43984022143005),(1301,7969822189595405721735),(1302,7969898764533369086097),(1303,1026940575633997924),(1304,828750302635261961),(1305,9445872477612233072813),(1306,9187383865151929393300),(1307,544961945942671396),(1308,3137893),(1309,75263048623324056102576276),(1310,1720444884831707167),(1311,633896029395852146902847185041),(1312,224307486343249),(1313,328800158341013512),(1314,819740897712480277),(1315,633901773896608790579537944754),(1316,633901773859715317825550090421),(1317,24696938544),(1318,210015244632155),(1319,8633945526239795445922),(1320,631419243840446821342454792354),(1321,633897540553135672388972970128),(1322,186923755315220),(1323,869298644079460514),(1324,8633945525139679756445),(1325,1062975421308764229),(1326,12544812900801583775764),(1327,7084401004151521427520),(1329,226506777952304),(1330,5192876272810673208979631618916509),(1331,486444291670442004),(1332,7221171720671603680784827072421956),(1333,9076838540031285583911),(1334,9408979012556504359090),(1335,9408979018054733668509),(1336,1130506872912519316),(1337,102768140539723291307712580),(1338,6936791021115223023769),(1339,9150454357554480742416),(1340,75564874335441879278280861),(1341,9408708773487305965734),(1342,9150400307211321409636),(1344,7121280982050014674960),(1345,1022420481855627428),(1346,1477220814515478536),(1347,62870636594538024132477063),(1348,5152341176556097520720912282042516),(1349,77380661434325732129390767),(1351,626473528607488226524638052514),(1352,1040435979876753589),(1353,1648386740299874343),(1354,9445602261634725044384),(1355,77077654905422054855901346),(1356,1603411766250586148),(1357,115461750816593663855804525),(1359,5192928284428055190603983178080418),(1360,138548129177641),(1361,22951878729),(1362,9335106449725394895010),(1363,69825095778336),(1364,10773348927599706152964),(1365,869295895434543263),(1367,16912924830),(1368,5192928282312435154891671529078943),(1369,138553767559237),(1370,9076667380160534036639),(1372,23623065632),(1373,869299739899117598),(1374,77380587633862830215102636),(1375,62871780364728738858016908),(1376,32038784983802034472189980),(1378,77078245480481981489201327),(1379,55617081744409742328004743),(1380,13134568224772871004201),(1381,13577258545797690425381),(1382,945897420524478472484675240016),(1384,945892580172107037657658671148),(1385,202326045212752),(1386,58337607596435821894566047),(1388,21761550277852453192908804),(1390,9408979025203304448222),(1391,9408978994412616089624),(1392,869298094457921684),(1393,247726568686919684),(1394,10330361346455935025169),(1395,76776124449311196661997694),(1396,195720251220004),(1397,869295344739205279),(1398,1261030437799796741),(1399,106115557138460),(1400,1139516820879220884),(1401,202315508604967),(1402,1139516820879220900),(1403,869295345544495230),(1404,25636626539),(1405,210015244238907),(1406,210015244263483),(1408,2878016373705731522564),(1409,14094897809210108141600),(1410,4464598510126361813017),(1411,10920927381589449711621),(1413,210019539738746),(1414,74355948497810652570968233),(1415,846777347407683732),(1417,14905446628855839596585),(1418,360328106927718408),(1419,9335169515514481582200),(1420,626468995135826796303411855517),(1421,75264044833085625088704680),(1424,124826276825636228139827244),(1425,21542699040),(1426,1148557009912430780),(1427,762599174271021216754804391942),(1428,193524851769424),(1429,103366442524835),(1430,360305564053569544),(1431,77380587534779787907588261),(1432,869295895300300828),(1433,224853684822022),(1434,9335178522162772680869),(1435,28790456352),(1436,77380587633837538762530870),(1437,5172640921855320734684142732902562),(1438,16711491684),(1439,9334921797192333541524),(1440,1837526927318188052),(1441,162179173105668),(1442,23622852637),(1443,9150292209824074612856),(1444,633902378359595182179011248302),(1445,633902378470239620021729198242),(1446,9224480046622554079378),(1447,1441187619047604249),(1448,633901772789619492524257509520),(1449,6678478043542895001628),(1451,2891897),(1453,9335174032858675683512),(1454,4362313748),(1455,486439341653229585),(1456,6678527591384127406120),(1458,1387207095547764772),(1459,7121267470700773539880),(1460,9334921799940239065116),(1461,1697280620208058318852),(1462,58337681387912967379746973),(1463,77380661164111953577377951),(1464,14831321108),(1465,43984827621405),(1466,193519415730207),(1467,9187302805307445731481),(1468,6789122481387425898629),(1469,6678478045741919027240),(1470,7969822195093232361617),(1471,1148557009912316094),(1472,4746561749540568281227065086435473),(1473,579414276103857388564816240817),(1474,1855527031841275912),(1475,614083548268970799760117268496),(1476,572017630715035696),(1477,306277763567206420),(1478,202317522083888),(1480,8449455562006065258644),(1481,1387144422915194909),(1482,6107168788),(1483,1148557007965921437),(1484,7969822195093433688199),(1485,66498889919009148548358277),(1486,9187325324955051303060),(1487,4501446939737518915604),(1488,9187347846801680384148),(1489,6789163014883583885457),(1490,1873523836016951304),(1491,7969862735736215904404),(1492,9187451432340278157460),(1493,9482599337519362506888),(1494,16712130686),(1495,1878068121399910453),(1496,1387141674270367764),(1497,8449437547608159887508),(1498,32039854985043494433767428),(1500,1657385141381111849),(1501,572017631184797728),(1502,7969898764533436194951),(1503,1441256888481579056),(1504,1724936938177921114),(1505,1040432681274720425),(1506,1387207095547764756),(1507,9335047910074916995096),(1508,7969898764534040232089),(1509,11806470185666434523184),(1510,1787958741967364102),(1511,1148518522240155807),(1512,180325209153604),(1513,86871619592216),(1514,1112492474403037348),(1515,3557023773),(1517,193519415402505),(1519,1148524020670595096),(1520,981897982155882520),(1522,193518945689617),(1523,6789217068525815013509),(1524,9150413810862572863633),(1525,9224434989731129565208),(1526,1468218013576126470),(1527,11363649242107862130708),(1528,123615321494837635043082244),(1529,8744747577974843482260),(1530,1107986125795221657),(1531,3689794711241959579669),(1532,846777347407683748),(1533,1918587497650908610564),(1534,75264266203021708254060706),(1535,262470492037462823640892489732),(1536,9999974432),(1538,23623073865),(1541,10920927384338698674184),(1542,414366903872913440),(1543,66526627930137),(1549,24763924560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c3f983091555 0x94015820503b6 0x12cc25a82470422 0x23fc3ab867105ae) (w 0x1d2c07f81030e9a 0x195c0e442478b5a 0xb26305865d0c26 0x16b416b87570ce2)) (q (w 0x8cc12380dd022a 0x14c08180fd0202 0x91e2e187428467 0xff643388eb10d1) (w 0x115e1028aa9040d 0x116e01284371041 0x116c22ec18b0235 0x14c25c80fd0202))) (q (q (w 0x1d2c46587570c76 0x23fc25984b508ca 0x46a22fc5ad0e9a 0x4d40b544d5804a) (w 0x2dec13a804b0472 0xebc56a82fd13d6 0x20ac3ee830915c2 0xdc43fc810301fe)) (q (w 0x3fc3ee8195000a 0x12c26d87be8097 0x20cc259845f105a 0x16b43a688ff00a6) (w 0x183411b404b8466 0x232c41b81010226 0x16b43aa870f0e96 0x8cc02580d101ba)))) (q (q (q (w 0xd7411486a08097 0x3fc08183f480a7 0x153c14585788453 0x21542fc8a6f080a) (w 0x6541d783790452 0x105c5f6847b1086 0x1b3c40686a901b2 0x19c4070860b0422)) (q (w 0x1d5438788d50eae 0x40407e87530e76 0x21343a588cb0972 0x3fc3ef81031082) (w 0x1f0442984d1096a 0x1d3447f84b309b6 0x199422040d98b5a 0x11ec5664211889e))) (q (q (w 0xde447188550422 0xac0c584ef1086 0x1f0406c805915da 0x134c26c84db10a6) (w 0x18ec25984b509a2 0x1d3447f87570ce2 0x12e43a9873b11aa 0x4042d6874b1196)) (q (w 0x13da02cc103109a 0x38422780d988ee 0x16406e884d0226 0x232c3aa870f0972) (w 0x2822108c5ad0e96 0x23fc55c82110836 0x1c3c02c81130e9a 0x195c0e485ad0eaa))))) (q (q (q (q (w 0x45430586130cba 0x1d5c338805901ba 0x16b408080fd0206 0x11dc5ed844080b3) (w 0x182c29f880d0cba 0x107c58281bd01c2 0x1d5438787570ce2 0x12e408080fd0206)) (q (w 0x12cc25a874b1196 0x16b43a688ff01be 0x14fc2a085748423 0x113a114c7530e76) (w 0x3f407088210852 0x99402942338202 0x81410482c3047e 0x8cc01589ff05ce))) (q (q (w 0x46c0c584ef0452 0x134c26c821108b6 0x270c06f84b3096a 0x12e407e810100b2) (w 0x1d5c34586710c76 0x1d2c465874d11fe 0xb9a029c04b0b5a 0x5b202cc3550386)) (q (w 0x25642f085e3098a 0x8461e88a0682db 0xd72114c18b046d 0x17041d185a90436) (w 0xfd62ee85e30b06 0xfd441f8ad314dd 0x2fb423d8229105a 0x1b3c40686a90d46)))) (q (q (q (w 0x38430586130c1a 0x1c3c46a841f082e 0x13443a9873b0eaa 0x12e44e187bf096a) (w 0x12cc41e874b1196 0x3f42d6874d11fe 0x37c07f81030202 0x14c02588371052)) (q (w 0x113c35683a28453 0x1774503847b04e6 0xb0c1a788e3107e 0x27fc173882d0b06) (w 0x8cc08d802b0316 0x40407f822908b6 0x12e441e810301fa 0x12d4268846509a6))) (q (q (w 0x20a441b80df0966 0x23fc46588d500a6 0x1d343a5863b0d16 0x12e02585ad0eae) (w 0x78c029c1b90405 0x2bf4331816d1626 0x9b41af83d882db 0x80c0f182230436)) (q (w 0x141c2208067054a 0x1d0c34e86650c4a 0x10b406286c90d9e 0x221a10dc0431602) (w 0x8a618f80f306e2 0x1b8432a865f0391 0xc344b842338cf2 0xbdc22b427381e6)))))) (q (q (q (q (q (w 0x19940e442a58e86 0xfd627e86df0caa 0xfd43a184c50465 0xa92119c2c9018a) (w 0xa9636f8657098a 0x2ed2164c30d1309 0x7221fac4190852 0x1afc363865b0cb2)) (q (w 0x184c15241c98842 0x116c20c83f5068e 0xa962328043020e 0x292a22fc29d1641) (w 0x180c4a644dd854e 0x1ed426d879709a2 0x14f623d86bc89e7 0x176427985bd0bba))) (q (q (w 0x1af22a3c4d30b4a 0xa9c2bf854988ee 0x1edc2e28beb0a9e 0x1e941bf85470a97) (w 0x12c3d087b50f2e 0x10c3a9873b11aa 0x16b43a588cb0972 0x215a2a3c4db09a6)) (q (w 0x153643c87c504e6 0x11ec27b83d30bc5 0x2bf4146892d08ee 0xe545e68676851b) (w 0x81c35e847b0bc6 0x153457e83f1051a 0x19ec0dc820487e3 0x178c1ce839905f2)))) (q (q (q (w 0xd1c309880d08f6 0x1d5c33883f1020e 0x10c3aa870f11aa 0x16b43a588cb0972) (w 0xa321f8c4db09a6 0x188c0b6428d8532 0x6341ca80670c4a 0x11dc23d84f70bc6)) (q (w 0x1d5c338854d0d7a 0x10c3aa870f11aa 0x16b43a588cb0972 0x19e1f884db09a6) (w 0xbe433b81b9146d 0x178c057839d0732 0x203423b847b09ee 0x41c56c83470c1a))) (q (q (w 0x1c3c46a83f100ce 0x232c25c80430eaa 0x2ee2033c5ad0e96 0x1af4057c47708f6) (w 0x1d4c39d80671086 0x232c25c804308ca 0x107c26985ad0e96 0x9cc4344067882e)) (q (w 0xcf45e5416d8fae 0x2bc34c821b0b86 0xa662a682a70437 0xf9643c83c907c9) (w 0xf921f8c33d0e85 0x203423b847b1772 0x1aec14c8107068e 0x1d4c39d87570ce2))))) (q (q (q (q (w 0x12e4021846509a2 0x134c2d6874b1196 0x19c20b841f09b6 0xa9c022821a8533) (w 0x151c03382991086 0x1aec025841f082e 0x1d4c39d87570ce2 0x1d2c46584b908ca)) (q (w 0x11626d84d30b5a 0x1b043188003021d 0x23dc23d8067901a 0x119427985bd0bba) (w 0x17643d284d30086 0x10dc15282328437 0x10c23284190852 0xa344cd821a8467))) (q (q (w 0x1e942d284d308ca 0x1e5c3d2837f0a96 0x235435d87a10f6a 0x1d4c39d87550e1e) (w 0x136c269804308ca 0x19c446584b90466 0xa662d6874b0eae 0x11ec10282f90bc5)) (q (w 0x116c41086bd0056 0x19a152c043020e 0x1b1a033c4d308ca 0x72621081c917e2) (w 0x6340e4802503e9 0x266c033847709ee 0x1d5438786bb051a 0x134c11982a50086)))) (q (q (q (w 0x235446584b908ca 0x16b43ab86710e96 0x19c2a6884280cf 0x134c23288d5054a) (w 0x232c25c823309b6 0x16b43a587570ce2 0x11ec56940678532 0x171435e85d508ee)) (q (w 0x210c43c83c910f6 0xa9c10441f58086 0x1b04012802b051b 0x2bc14cc4d308ca) (w 0x114119806703ea 0x1cec3ab86710096 0x12e423284d10ea6 0x134c2d6874b1196))) (q (q (w 0x14f4222404589b6 0x2bd44df81d704b2 0x19ea033c5030612 0xe742c0854f1592) (w 0x178c2ee84450732 0xd1c309880d08f6 0x2bbc03387a3020e 0x13443d087b50f2e)) (q (w 0x19e26d84d30086 0x2be26980430d79 0x8a43e18a910f99 0x13dc2f18175070a) (w 0x2354057847708f6 0x136c26888cb0972 0x14a0fac31f0a06 0xbe41ff86770516))))))) (q (q (q (q (q (q (w 0x5d41c28399073a 0x11dc23d84f70bc6 0x41c1a3860d101a 0x2354577831f03ea) (w 0x136c46584b90086 0x1d64129844480a7 0x212c2f1838507fe 0x2104057831308f6)) (q (w 0x134446584b911aa 0x136c3e08379033e 0x28da057c00510a6 0xbe433b81b90536) (w 0x178c0c78399073a 0x193423b847b09ee 0x41c1a3860d101a 0x19c02980af0216))) (q (q (w 0x1c7c3ab86710096 0x1d5438788d50e9a 0x1d2c46584b90086 0x14e1e784db0b5a) (w 0x1e843da8adf0f6d 0x2be0cf822880cf 0xec418041f58faa 0x23ac3eb42298626)) (q (w 0x1f021f2c0af0faa 0x214c42a8547972e 0x14c03383e50a97 0x12c281841f082e) (w 0x11426d846509a2 0x1eb41d7875880a7 0x1441081050f32 0x76c52782fc8adb)))) (q (q (q (w 0x6d42b68025040a 0x1e8c1848af513d6 0x1e843d587b50f2e 0xae22b6c0050f3a) (w 0xffc1d1825304c6 0x5d41c2833f088a 0x13dc2f185dd0156 0x11ec35381c907f2)) (q (w 0x1b0408286bf08ee 0xf3c02188210842 0x1f0a055c4b9054a 0x7261ff82fd033e) (w 0x7241c2853d0bc5 0x824102828b03b6 0xc7c05580250056 0x10c152856d15de))) (q (q (w 0x15643ac40ab8972 0x1f7c4258445075e 0x2084360810508f6 0x1442484b90086) (w 0xffc1c2845e8393 0x9401582090516 0x67c1bc83130392 0x2ac42987c11082)) (q (w 0x10c46a82a50ada 0x2322055c8cb0972 0xf3c1ed83fd0596 0x1554394864e8393) (w 0xa74152c575031e 0x11ec10484f70552 0x208435e802b08ee 0x724085810708b6))))) (q (q (q (q (w 0x1c3c3ab86710096 0x13443a9873b0eaa 0x232c25c804308ca 0x136c26985ad0e96) (w 0x2ac033854b079e 0x12c02280530466 0x1d5438787570ce2 0x16b43a588cb0972)) (q (w 0x136c269846509a2 0x2ba422d8204808b 0x218417882f7036a 0x3cc1bf82bf018a) (w 0x22cc3e7874304e6 0x15142a187af109a 0x119402184db008a 0x232c25984b50972))) (q (q (w 0x1d2c33888ff0e3e 0x12c2d687570e9a 0x14e2a687a4808b 0x19a055c3471019) (w 0x219a062c05307ca 0x2a3a0e4c8bf0696 0x26e42014233800a 0x2c2c18042f18ba6)) (q (w 0x8e217bc5890b7a 0xc0c1d383ad035e 0x2ed21d1c0050602 0xf9607184d709be) (w 0xff601080270411 0x1d0a164c2cb0591 0x1eda22fc5450a86 0x2b8443344df82da)))) (q (q (q (w 0x11ec2ba454b95de 0xa3c33b454d88ee 0xfd417c8982851f 0x19c420b841508ae) (w 0x184c32b88d50eae 0x1d2c46584b90086 0xd5417344578b5a 0x8fc173456d836e)) (q (w 0x17041cd4571836e 0x15c413586768737 0x11ec2df844e8af3 0x116a2d4c5e30bc2) (w 0xb9c10485850a1a 0xe8433b81b705c6 0xe861cd85790b52 0x23441fa83991305))) (q (q (w 0x24940de81b71042 0x1a2c34b82c1020e 0x12e402188d50eae 0x12d4232874b1196) (w 0x16b43a688ff0966 0x2fdc2df87428a1b 0x35c20b841507ea 0x12e421b84568af3)) (q (w 0x115e2d6874b1196 0x143649281bb0a19 0x1d5c34586710741 0x12d423288d50e3e) (w 0x18343a688ff0966 0x232c25c8043068e 0x10c31685ad0e96 0x16b43a588cb0972)))))) (q (q (q (q (q (w 0x16d61d784028743 0x2bea2e1c4370881 0x6dc46845f18732 0xb141d046058582) (w 0x1a2c0de841f05c6 0x1d3447f84b50eae 0x6f4302461d8b5a 0x19dc32f84408c0b)) (q (w 0xb0c13285710c47 0x9417182050412 0x1d5c34586710376 0x1d2c46584b90086) (w 0x16b43a688ff096a 0x1d5c345850c8c83 0x5e4316450d8b5a 0x193e0608a0b01c6))) (q (q (w 0x1e8a029c0531085 0x110232bc7a115e2 0x13da317c62f0cc2 0x196e2d4847702ba) (w 0x43c1cd829d0c45 0x9c1fe826b0c5e 0x19c432781a30042 0x2be43aa870f0eae)) (q (w 0x232c25c804311aa 0x18be06085a70e96 0x12bc278845717d9 0x2fec1a384db0d9e) (w 0x1d54387874d11fe 0x12e402188d515f2 0x3042d3874b1196 0xa7433e44578c5e)))) (q (q (q (w 0x13642f085a90b82 0x814257826b05f2 0x84014802707fa 0x12c022862f08ae) (w 0x1d3447f87570ce2 0x235457c88cb0972 0x178222bc5a70e96 0x178a317c5c10672)) (q (w 0xd74103895904e2 0x24b4352843704d6 0x2be440686bd0d32 0x9ae31784d909a6) (w 0x11ec2148143034d 0xb14170862f04d6 0x19c40dd81b70742 0x12e402187570d16))) (q (q (w 0x136425a89c31196 0x1d3447f84b30c3a 0x169c3a588d515f2 0xb1432083a08287) (w 0x1d5c345814305c6 0x169c3a588d515f2 0x136432d880c8287 0x11842d441a795f2)) (q (w 0x13d4278826b82ba 0x2ccc31681a7095e 0x23fc0a180e701ae 0x2be43aa870f0e9a) (w 0x232c25c804311aa 0x80a0a1c5a70e96 0xe4417c835d047e 0x13646028b008743))))) (q (q (q (q (w 0xe842f185a908f6 0x1a7c2f8860505be 0x14340738b330c1a 0x270c0a182c1020e) (w 0x19c434b804b08ae 0x1d3447f87570d16 0x235457c87550e1e 0x1d2c46584b90086)) (q (w 0x152c42941438b4e 0x2c4c1c983d88743 0x1d0c16182d90cee 0x20841fa86e3098a) (w 0x6f4316860d0c26 0x115e02184650376 0x5f42e18ad90411 0x184c33b865d1626))) (q (q (w 0x10c316860d0c16 0x82413286228a1b 0xb0c2868025040a 0x10c2b6845705c6) (w 0x14362d0822888af 0x152e21486990dc5 0x10a42a58699048d 0x170e2d08306848f)) (q (w 0x17c63e1837910ad 0x28745a583b11009 0xeea30ec0050b42 0x190600283b1100a) (w 0xa3a234c4690aa9 0x2b64102428f8536 0x183433b828f04ca 0x155656c84408537)))) (q (q (q (w 0xe261c483930ced 0xd2c17e83130f41 0x9bc0b046418c82 0x99c0b0426d84da) (w 0x19c4136820304d2 0x19940f142678c92 0x89a134c429089e 0x6f423283f50dc6)) (q (w 0x117c49284b3096a 0x77433b42278582 0x1194410426d8406 0x1ba2137c4b3096a) (w 0x2492262c4c5067a 0x9ba32dc0e70376 0x196c30987f7044e 0xd44589826c844f))) (q (q (w 0x9b616082df06aa 0xbee17d833f0e85 0xb641a8845f048d 0x2dd427884d3164e) (w 0x10dc21a84150412 0x197e46584b90086 0x12d459984dd1019 0x1a2c338865f095e)) (q (w 0x1c3c3a688ff0eae 0x10c3a9873b0eaa 0x1d2c46584b90852 0x88c123465f8b5a) (w 0x10541fa8269058a 0xafc2cf822884d3 0x117c43988a510c2 0x9a613487af116e)))))))) (q (q (q (q (q (q (q (w 0xb04083845f07e9 0x9a620a804304d2 0x81c13484d309e1 0x1d5c3388437086a) (w 0x232c25c87550e1e 0x9a632f85ad0e96 0x1f3c4398b971165 0x2ccc4068437916e)) (q (w 0x9a425784b509a2 0x1d3447f89c30cbe 0x232c25c84290086 0x12ba134c5ad0e96) (w 0xfc4170465f8d26 0x152c1fa82c5048e 0x167c11488608a97 0x21cc45282bf0582))) (q (q (w 0x117e3d788b708be 0x2034599854b0969 0x152e21484d309b2 0x9a4153845f0cbe) (w 0x1d5438787570d16 0x12e4021874d11fe 0x9a62d6874b1196 0xd441e884fd0dcd)) (q (w 0xb8427b86bf0d86 0xb1423b847b0842 0x1aec22b82990006 0x1c3c3ab868b0ce2) (w 0x1d2c46584b90eaa 0x12b426c84d30b5a 0x10c08382268533 0x89c26e8298844f)))) (q (q (q (w 0x1d3447f87570d16 0x232c25c87530e76 0x12b413485ad0e96 0x208422d851c844f) (w 0xcf437187428533 0x1b140db86a506ba 0x108417082e30d8e 0x170a001c003058a)) (q (w 0x22dc43988610762 0xb0c0ed82650c46 0x15c41718205057e 0x116c14c81bb0cb6) (w 0x12b411380031042 0x270c3ab868b0ce2 0x12e4021874d11fe 0x9a42d6874b1196))) (q (q (w 0xbe41ec400389b2 0x9b410382dd044f 0x6040c6862d15b2 0x1a2c33886bb046e) (w 0x18343aa870f0eae 0x10c06080e70c26 0x16b43a588cb0972 0xa642268b008533)) (q (w 0x1d2c46584b90086 0xa9c07380c10b5a 0x23fc00184b504d2 0x78a14cc5ad0e9a) (w 0xb6c098820304ce 0x582133c6710586 0x1d0c3748341067e 0x1b9a133c64904ce))))) (q (q (q (q (w 0x8240f182db0446 0x5740bf8ad9040e 0x24338862d04ce 0x182c32e860d0c7e) (w 0x2c44fb415d8182 0xb7c4d6808b03fe 0x1ba4262833f043e 0x574160810b0e86)) (q (w 0x11dc23d847d0dc6 0x184c314868b0d2e 0x304306864d0c4e 0x22e46584b90086) (w 0xb0c16d828f0aa9 0x576305865d0c1a 0x1ba410f84690ae9 0x1b8c396815d0e86))) (q (q (w 0xda0aec0c10c26 0x1d0c37484c5067e 0x22c371815d0582 0x10dc406847708f6) (w 0x39c59986130532 0x136400184b50182 0x19c434b84d109a6 0x1d5438787570d16)) (q (w 0x23fc4e187530e76 0x232c25c80430e9a 0xe13485ad0e96 0x39c410846109e1) (w 0xc25984af0182 0x1d3447f87550e1e 0x1d2c46584b90086 0x12c0a182690b5a)))) (q (q (q (w 0x9c338828c8007 0x16ac0d187570042 0xc02284db0096 0x22e47584de806f) (w 0x210442486510c81 0x14c1d0808b10aa 0x11ec15284f68117 0xaa444486bd08ee)) (q (w 0x76c045810b053a 0x1cec10482050972 0x19c446586d90e1e 0x1d4c0008021004e) (w 0x68c3ab874b0eaa 0x134c067804b0b5a 0xc02284ad09b2 0x136c2688037086e))) (q (q (w 0x112458040018286 0xa402186931042 0x232c38784af0972 0x1d2c3aa80c111fe) (w 0xc02285ad0e9a 0xf6c3e040018002 0x12e401481448007 0x1d2c47f88cb095e)) (q (w 0x193a01bc5a70e9a 0x232c38784b90086 0x22e2d3874b0eaa 0x1b3c4dd8bed15e5) (w 0xd1c309867b0536 0x105c12582c50586 0x1d8417182e7083e 0x5160de8ae9096a)))))) (q (q (q (q (q (w 0x8dc0aec1810c59 0x1d5c345867104da 0x184c30687550e1e 0x1d2c46584b90086) (w 0x42c22041ff8b5a 0x15f41548ad9031e 0x11dc23d842909ee 0x270c3aa870f101a)) (q (w 0x1974306864d1666 0x39c06b81ff0c16 0x232c25c8043028a 0x23fc3a9873b0e96) (w 0x2ba43ab86710d16 0x6f42d6874d0e3e 0x81e5f684f083ff 0x1d5438781ff13aa))) (q (q (w 0x1cec0a28b330d9e 0x1d3447f871f0ea6 0x43ab86710d16 0x232c25c80430096) (w 0x21520a2c5ad0e96 0x14c06283a114de 0xd841a140c58006 0x18f434e86730186)) (q (w 0x42c17c818f0c96 0xaa42b984f7018a 0x16142c0854f054e 0x144c10282650482) (w 0x8401381c10b62 0x136c25681a30a16 0x50c02584d109a6 0x11406780010a06)))) (q (q (q (w 0x1c7c3ab8671028a 0x1d2c3aa870f0e9a 0x1b3c10340c38b5a 0x2754257841f068e) (w 0x11406080010186 0x1c3c3a688ff028a 0x232c25c80430eaa 0xda000c5ad0e96)) (q (w 0x10ac1fa40458116 0xe4102408b882a 0xd3c5df40418082 0x16841d880bc8187) (w 0x31642e886f017b 0xbfa0a1c2d90e85 0xb9a0a2c1b1035e 0x17ba0d1c1b706b6))) (q (q (w 0x10ea0e0c5a10762 0x29ea0ffc42b00aa 0x17140e042058626 0x70642a88411086) (w 0x70210fc0d507c9 0x88e42a88430bf2 0x906014808b1601 0xeaa132c021087d)) (q (w 0x1411c4267800a 0x9a600283b28473 0x1d62136c0050525 0x144d7428d800a) (w 0xa4e0028368851f 0x299214cc00514b1 0x144ae429b800a 0xbe600283ba854b))))) (q (q (q (q (w 0x2a9219ec005147d 0x1437b433f800a 0xd0e0028ab08683 0x2a7a1adc0051511) (w 0x1454b4361800a 0xe86002885886d3 0x220a008c0050021 0x143ae43ab800a)) (q (w 0xeee002894e8767 0x5a1edc0051361 0x1400d4017800a 0xf960028b3a8037) (w 0x2e021dac0050769 0x141b24421800a 0x10de0028b8286cb 0x247a21dc0051695))) (q (q (w 0x1458c4441800a 0xa0e0028282889b 0x2ff222bc0050bb5 0x144de445f800a) (w 0x16002891088c3 0x212a17dc2c705f5 0x1f7c42188550402 0xb1e16383f08403)) (q (w 0xffa1f8c0c10c59 0x443a4447d8516 0x13f6153857e89bb 0x1cc2289c38d0cf5) (w 0x8044294205840a 0x147659583aa8403 0x12d2111c22310a5 0x6443f04555843e)))) (q (q (q (w 0x2fcc212457184e6 0x176e0ac85d508e2 0x1cc2311c5c506fe 0x462313c0110036) (w 0x5c3a241198c26 0x188a31ec0110036 0x2311c0f30322 0x12c3cf400183f6)) (q (w 0x20c22346418002 0x210c60787a48107 0x215460787b68c93 0x196e0868b328c9f) (w 0x137232fc2670805 0x99a26ec01b002e 0x198620184090562 0xbba339c10b0fb9))) (q (q (w 0x63a177c1b1035a 0x6bc1024675852e 0x640d8800f002a 0x23f42c885ee840b) (w 0x19da33cc5a10786 0x276233ac64d0cea 0x1f0c55d87e10be2 0x1a7622083fe8d27)) (q (w 0xbb413682cd0881 0x9b61b98b2b05e6 0x99c351c441080d 0x17e4330837706ce) (w 0x1aa6067897e8d4f 0x1a355c1991231 0x743f28379076e 0x1a9c00c800f002a))))))) (q (q (q (q (q (q (w 0x3e19485f90d56 0x20fc2d286a90c55 0x110200ac1990002 0x1aa62048403074e) (w 0xd9c19f8441105d 0xf1411c46ad8d52 0xc3418586408d7f 0xa842a9857e8d87)) (q (w 0x1b1603f87868543 0x1b1e1a883550cf5 0x1b02371c1eb0ad5 0x3943d04247848e) (w 0x1eaa360c9d70f2e 0x2b12373c84901be 0x1f2a374c59f078a 0x65c3ba46f79386))) (q (q (w 0x6743bb47298322 0x3823acc7290f72 0x2e44311475d81ba 0xf2441687e30f8a) (w 0x25543df476391d6 0x67430c87768f1f 0x1d8a3bbc5c50322 0x1d8e47587c501e6)) (q (w 0xbfa3d8c9a70fe5 0x109417c845303d2 0x175459581cb039e 0xdfc4db89bf17f2) (w 0x1f462e285a10596 0x2c323f7c07d0e05 0x2c3c1bd829305f2 0xbe414989348fef)))) (q (q (q (w 0x1494425481b8782 0xac083860c9043 0xb0432d82e3096a 0x23fc3ab868b021a) (w 0x6443f1482f8e9a 0x8141da48398d56 0x21662928870909f 0x200442b86a710cd)) (q (w 0x20ac05e882c90c7 0x8f4058486b907a 0x73c5fc423d848a 0x24740e583a2848b) (w 0xee411c487585e6 0x149445643b9877e 0x1a7609a869c90ff 0x1e923d8c7b110cd))) (q (q (w 0xc7442b406780ce 0xc44324431d8d86 0x220e320831d1082 0x22460ba8b5709e9) (w 0x244a3d8c0ff0f61 0x227643182cb0696 0x1ff432486a710a5 0x19044418067113a)) (q (w 0xa440ae48839122 0x12e427a80290086 0x23fc465870f095e 0x1d343a587550182) (w 0x57644185a712fe 0x23ac42b87d10f89 0x136c26886410f62 0x210c2a388528523))))) (q (q (q (q (w 0x19c26d84d10522 0xc44421429182ba 0xa4418ec31d1082 0x1f443cb42918c82) (w 0x135425a45478f46 0x151a26ac75d01c2 0x1e843d187b50d86 0x11dc40645478c82)) (q (w 0x62c3aec4d509ee 0x232c38784b90a8e 0x1d2c3aa863b11fe 0xa442d387570e9a) (w 0x5760ae84d109b6 0x1182148c2b116d9 0x151e1d884010562 0x17e42a3837708c1))) (q (q (w 0x1e8c3ce87b50762 0x43248c0f120e 0x151a324c2d70c82 0x1ed43cb85f906f2) (w 0x151e3d1879d0f4a 0x3843678bed09ed 0xfd40ba811b004a 0x1ec607e84b90202)) (q (w 0x11842208b6d0fa9 0x25040a282d10d4e 0x21c2441c5a11576 0x220c3f188fb03d6) (w 0x3fc25a87b110c6 0x18ec47f88cb0e1e 0x1d5c3a6874b0eaa 0x19042a380df0b5a)))) (q (q (q (w 0x192426c84db09a6 0x2e5c433454782ba 0x1e23d8c3110f86 0x1e608d84f700a2) (w 0x218e436852b10e1 0x12d425c808b0f62 0x1d2c07e88ff1196 0x241c2d680df0e9a)) (q (w 0x134426984db0a8e 0x57432080010c92 0x192607383f08a8f 0x13d4073818107e1) (w 0x10c3aa870f12fe 0x16bc3a588cb0972 0x260421a86bc8f63 0x13dc23b880d1666))) (q (q (w 0x220e26c84d30972 0x1e8c47d81eb0f59 0x14c456587aa9123 0x229e20b854a913b) (w 0x83c17182bf179d 0xf5445387a9113a 0x22443248981164e 0x220c0c084ef132e)) (q (w 0x1a2c32087a30f62 0x1cec3aa870f0eae 0x10c3a688ff0ea6 0x16bc3a588cb0972) (w 0x303a3d8c15d0a8e 0x12e43d8818b0eba 0x18ec47f88cb0e1e 0x1d5c3a6874b0eaa)))))) (q (q (q (q (q (w 0x5760ae85470b5e 0x1dcc2a3c4a109e1 0x17e41bc8405056a 0x1e640ca86410f6a) (w 0x16be3d289c30f2e 0x16bc2688b970f69 0x42c5ef89c30f2e 0x1d343aa88ff0e1e)) (q (w 0x40c3d280670b5a 0x13d40c380368b5f 0x15a424440378966 0x8e45f087a909d2) (w 0x11c409a81371112 0x5640aa8bf30042 0x1e7406784ad17f6 0xdfc2e284d10baa))) (q (q (w 0x1e5c0c987a10f6a 0x14ac3d6456989b6 0x1ec6045875d8f52 0x18643b985691302) (w 0xdc26987b50b8a 0x23fc08681070c82 0x1d5438786d90e9a 0x42c3cc87530e76)) (q (w 0x232c25c84270206 0x5742d785ad0e96 0x1dcc04187a8806f 0x104c0c6848b086a) (w 0x130425784f509e2 0x1d72041c4270b4a 0x15a632d880d0852 0xf54453889d0f51)))) (q (q (q (w 0x15a449288451302 0xdc041888309de 0x232c387873b0972 0x1d4c086868b11fe) (w 0x1d5c3a6874b0eaa 0x57408185af0b5a 0xd2c41640378c82 0x20e00088291056)) (q (w 0xa022c04512fd 0xe0888053033e 0x1120aec1c910a5 0x1a9c0ae41c98222) (w 0x136c02982050006 0x448380830392 0x1fbc25e40038222 0x67c0918127008e))) (q (q (w 0x12cc4e180cf0f7e 0x1d3417e82d311fe 0x16b42d083b10452 0x241c2d2882b105a) (w 0x24ea023c1110002 0x1c3c27a805382ea 0x169c4bf8755019e 0x121427640838b4a)) (q (w 0x11820e4c97b143a 0x20c023422985f2 0x11e0888001120e 0x20f43df819f0769) (w 0x241c3fc882b105a 0x67c14844618222 0x219c3ea83b10452 0x12843ba4291840a))))) (q (q (q (q (w 0x5d40cf81a109ee 0x1d5438782910d4e 0x44448382050b4e 0x1e0a102c00108c2) (w 0x67427b82918942 0x94c10c456982ea 0x1c5c0f485d504b2 0xe0409180f101d6)) (q (w 0x12f407581268b5f 0x1ec03980850e2e 0x1c3c11485690b5e 0x20142d285a70eaa) (w 0x21e442b87c50b8a 0x134426d8461040a 0x44838003008e 0x12843be40038222))) (q (q (w 0x63a023c19917d2 0x23744e182058942 0x1f7427a84f1008e 0x183432680cf105a) (w 0x44425984af0052 0x2e5c3df40478b4a 0x11c26884db107a 0x41c08688ff0e1e)) (q (w 0x16b43a687550216 0xdc0018001105a 0x11861948082808f 0xd1c28384c50e85) (w 0x12d4262c02b04de 0x48c0678925108a 0x1a2c3a58433010a 0x169c3a688ff0eae)))) (q (q (q (w 0x229c4f645078582 0x22542a5c54b0852 0x1f5406988530a0e 0x232c00786ab0972) (w 0x41c086868b11fe 0x1d5c3a6874b0216 0x136c19485a50b4e 0xdc001804708c2)) (q (w 0x18343268204801f 0x39407384f509e2 0x41c08688dd0e1e 0x25fc04187550216) (w 0x81608880010b4e 0x11863e2883901a5 0x11c01b82050005 0x40858762808f))) (q (q (w 0xbec28282de840b 0x19d423481e10676 0x15d40c782a3052e 0x13dc326865d0afa) (w 0x2904306860b08f6 0x196c073872d101a 0x43426d84d30002 0x1d5c34586970582)) (q (w 0x1d4c39d87550e1e 0x232c25c81070216 0x24fa14bc5ad0e96 0xb0442284b5098a) (w 0x16b43a688ff0e96 0x152c08382970547 0x1d3447f88cb0972 0x4343a587570d16))))))))) (q (q (q (q (q (q (q (q (w 0x21e410288430b5a 0x11c00184d109b6 0xe00780370222 0xa423b84351601) (w 0x25fc27884af0182 0x1d54387874d11fe 0x1d2c46584b90086 0x206c288400f8b4e)) (q (w 0x1f5442985a101e6 0x256c41e882310ce 0x1efc1398828808f 0x67451342059056) (w 0x16943e880d302ea 0x13dc250877e852f 0x212217dc175033a 0x8dc3068559083e))) (q (q (w 0x1f7c0c081050baa 0x12d43a481e911f6 0x24ec06780f101d6 0x1ff4114838105f6) (w 0x10c2d282971082 0x2fe214bc5c50972 0xda41be82fb8396 0xa5c3e187c10f7a)) (q (w 0x11e4ad8047040a 0x214c14bc19101a5 0xcee41e8aaf0faa 0x1c0c0b984e9002d) (w 0xf143be808d013a 0x4cc09b82390c32 0x5642ab8bf3026a 0x3cc31185d502aa)))) (q (q (q (w 0x20a43ee878f06fe 0x2362e287f90f7e 0xdf62d2877701a5 0x211c262c52b1095) (w 0x141e25a808b0a0b 0x179c288c09d1235 0x6440aa8283051e 0x79c050804e8ad3)) (q (w 0x8e45f985d48b5f 0x4cc3a485af051e 0x14422f3c7fd026a 0x179c0aa828f078a) (w 0x211c04286190efe 0x3a4010801f1112 0x109c36c80cf095a 0x171408384b90086))) (q (q (w 0xdf43ef81910ffa 0x169417a833b011a 0x11c08587530e76 0x44400784d109b6) (w 0x1d2c46587550e1e 0x42d3874d11fe 0x12e426981070a0e 0xbd419d808d06fa)) (q (w 0x232c023810b0b4a 0x136c3a688ff0e96 0x1d4c39d800f09a2 0xc2d387550e1e) (w 0x1f321bec001006e 0x7404d804f03da 0x18ac03f80ed01ea 0x1ee430c87290eea))))) (q (q (q (q (w 0x1714046837d0f82 0x11c17a810b0676 0x1d3447f80010b4a 0x1d4c39d87550e1e) (w 0x1d2c46584b9084e 0x3c26d84d10b4e 0x2d22023c0370006 0x19e42c881eb09d2)) (q (w 0x16841e188fd11f6 0xf4c0f089ac811b 0x274a0f6c57d052a 0x60411b433b831a) (w 0x30407386490c1a 0x15f21bec4b90086 0x13bc59383d50a7a 0x136426980430302))) (q (q (w 0x13da1e9c8ff096a 0xf4c25c83d58a92 0x134c3a9873b06fa 0x1d3447f854b09b2) (w 0x12e402187570d16 0x3c023874b1196 0x1d5438780370222 0x7b201bc0030b4e)) (q (w 0x290411b865d08f6 0x2ccc306860b101a 0xdc08382a301ce 0x1d5438786970002) (w 0x152c26987530e76 0x1d5c345874d11fe 0x1d2c46584b90086 0xc00780470b4e)))) (q (q (q (w 0xde52287a28007 0x2002023c1330505 0x7b60d881af130a 0x1e5c07780f70e8d) (w 0x1e2415e8750846f 0x1ee039807f00f6 0xa0e3f389d50fd1 0x1552151c1e90e31)) (q (w 0xaf626b84290116 0xb7a1bec02b04dd 0x26b20e1c3550386 0xf4e2b18a93071a) (w 0x4f226bc0170c4d 0xe9c11c413d81d6 0x2bac1058af68a0f 0x40c43480ff0fea))) (q (q (w 0xffa105c001107e 0x8365758195041a 0xde407f87f51576 0x193c26d88bf0fae) (w 0x40c43483110416 0x4001883f0f6e 0x112105c00310f6 0x11642a84df09b6)) (q (w 0x5406984db0fad 0x11408587f50332 0x82c08885a5117e 0x215443d8001107e) (w 0x2f5c3fa40158006 0x21ec0cf81990fae 0x144620f8bb4808b 0x12f429ec52b1159)))))) (q (q (q (q (q (w 0x3ac38d80730256 0x25fc26d87d701e2 0x54022893b019e 0x21ec000883f0652) (w 0x562d2820b0006 0x62c27a84d51019 0x82e04e80b6808b 0x1b0c1658bc31159)) (q (w 0x21a4000883f10aa 0x225a194c0030206 0x13040c588a700f2 0x232c25c84270b4a) (w 0x1edc06f84b50826 0x135643f887c80f3 0x1e460745558866 0x1a2c47f870f0652))) (q (q (w 0x1d2c3aa81010c76 0x1edc2d687570e9a 0x2f0a00ac0150006 0x6443eb40798596) (w 0x21400784db0246 0x54000883f112e 0xca6001810b0fea 0x87c3eb81910c55)) (q (w 0x12e41948429001e 0x43408588cb0fea 0xc8c2d285ad0e96 0x33c000883f002a) (w 0x136c00745e78006 0x44445f85e709be 0x1f5a26fc003002a 0xc8c19484db01e6)))) (q (q (q (w 0xc000883f002a 0x16b43a688ff0966 0x23fc25a855509be 0xc41f85ad0e9a) (w 0x22fa194c4df0002 0xca400784db02da 0x20fa00ac003002a 0x5b600180010a7a)) (q (w 0x1d5c345854b001d 0x12e4021874d11fe 0x21542d6874b1196 0x5b444b8003002a) (w 0x2d9c41540038006 0x20f200ac0011052 0x1d438182cf167e 0x1f740cc812300fa))) (q (q (w 0x441486410216 0x2d8200ac0cf002a 0x48c464807d00ea 0x136c3df80f3033e) (w 0x1d3447f84b30c82 0x20a400a80010b5a 0x282c3df40158002 0x12f40938175033e)) (q (w 0x1d5438786410b4a 0x33c0b6c0010b5a 0x5b426d8b528653 0xca425986410002) (w 0x23743a688ff002a 0x190441688290b5a 0x195c3da40158002 0x11dc227416d8f4a))))) (q (q (q (q (w 0x13dc55c822501c2 0x274a089c11301ba 0x1bc1ff877302ea 0x9a405081e7009e) (w 0x73422082390e8e 0xbcc16682cf0396 0x1e643da837305da 0x1e94322816d0216)) (q (w 0x33c089879d0f42 0x1d5438780150002 0x1d2c46584b9084e 0x14ac42f406f8b4e) (w 0xca61fc8af103cf 0x215c43c89710f89 0x22544b8885a89bf 0x3fc26f83290f92))) (q (q (w 0x1e43d6416d82da 0x11ac10984468653 0x2bd440185d5084a 0xbdc19480ff07f2) (w 0x2bbc0f382cb048a 0x169c3a588d50006 0x1c52109c8630826 0x26fc07787e70dba)) (q (w 0x1f2444a885b01fe 0x5b410987a910da 0x12e421385a50982 0x134425a874b1196) (w 0x23fc03784b309b6 0x5418e85a70e9a 0x274419487a282db 0x232c0b68aa30832)))) (q (q (q (w 0x134c25a84650e96 0x1d3447f806f0966 0x5b600a831d0b4e 0xde43ef83af0419) (w 0x214c3e0884101fe 0xc740b688430f42 0x1bc25984db002a 0x5b62d3874d11fe)) (q (w 0x5b408181070f61 0x1bc25a84b309a6 0x1d2c47f88cb0972 0x1be00a85a70e9a) (w 0x5b61b98a71126d 0x9a2106c0510431 0x84e00384090562 0x1d543ba870f13a5))) (q (q (w 0x5d404185a709b6 0x141a18ec19f0342 0x200c4a18329875a 0x237418e801487f3) (w 0x153218ec06f0002 0x1834370847b1536 0x41c29887cb083e 0xfe407d87c3097a)) (q (w 0x10c25a801d00e6 0x1ef406780ed01ea 0x34c49d84b90faa 0x23fc46588d50e76) (w 0x1d343a5875315de 0x134426c84d309b6 0xc2d280830b4e 0x1bc00088dd063a))))))) (q (q (q (q (q (q (w 0x42c23040d3802a 0x215c2d2808309b6 0x136c04140fb961e 0x3ee07d83c90107) (w 0x3ec07980830f89 0x1bc46e801510f2 0x1f02069c0d30002 0x446e819f0106)) (q (w 0x169449d40fb9086 0x34c07d800111ba 0x12f218ec01500de 0x1d24039812b098a) (w 0x20c3e080f101d6 0x3ec00088dd0b4a 0x34c18e801500de 0x1be13881e0802b))) (q (q (w 0x782041c41917fd 0x9fc2d482710cca 0x20f410283910bc6 0x23545a2800f09b2) (w 0x190400087550e1e 0x1d2c46584b90086 0x34e00180150b4e 0x10b425a849704c9)) (q (w 0x19fc30586cd083a 0x9c40f0865d0cc6 0x178c13f85bf08f6 0x41c888f7020e) (w 0x1b6446a874d11fe 0x232c25c80430eaa 0x3ee00185a70e96 0x78606880dd068d)))) (q (q (q (w 0x1eb4132c5250f55 0x11e00c804684ff 0x204c45583410489 0xc7619180791132) (w 0xc8c18e83bf12e5 0xd0413b8218863b 0x914039894303d2 0x1f6c3f487e5039e)) (q (w 0x3b4191831d0fe6 0x24a403d421981ea 0x2c54087849d147a 0x4a40ba8021004e) (w 0x24ec5fd84ad0c62 0x2d14007880d097a 0x1d3438f85a50182 0x10c3aa870f11aa))) (q (q (w 0x34c19181110972 0x1d2c4658aa30866 0x1ee00180150b4e 0x12d421a805309ed) (w 0x1d3447f85a500f6 0x232c25c87550e1e 0x34c19185a70e96 0x2dd410c87c280a7)) (q (w 0x12d420b8435168a 0x23fc02980cf01e6 0x12e43aa870f0e9a 0x542d3874b1196) (w 0x5d41ea405381a6 0x3c26c84d31276 0x10c3aa870f0b4a 0x169c3a588cb0972))))) (q (q (q (q (w 0x3e02980d30646 0x2d143e4852b0f99 0x1c3c029800f01e6 0x542d380d30eaa) (w 0x1eb43618078801f 0x1c3c02280538f46 0x18ec3a688ff0eaa 0x1d2c4658aa30eae)) (q (w 0x1b7c056407b8b4e 0x5403d80d2815b 0x1b0c4b8407b801e 0x44c3d187970f6a) (w 0x23fc25a80cf168a 0x12e43aa870f0e9a 0x542d3874b1196 0x3fc029410f801e))) (q (q (w 0x14c0d283f080a7 0x1d543878029095a 0x232c25c804301a6 0x3c00a85a70e96) (w 0x95c3164053821e 0x107c22e821a81a7 0x6961e785a5004a 0xb2c27986c305ed)) (q (w 0x23541e785d90f46 0x8662d285a70e96 0x3fc07e81a501a5 0x43c029897f0432) (w 0x1d5c31d800f00f6 0x10c3aa870f11aa 0x169c3a588cb0972 0x5407d8003002a)))) (q (q (q (w 0x14e2c085e0801f 0x9c17e850f070a 0x20845fd81eb1092 0x235438f82bd1096) (w 0x10c00788411052 0x12bc3a588cb0972 0x1d3447f84b50182 0x256c08880030b4e)) (q (w 0x441485050002 0x44c3d0407b801e 0x1d3447f84b500f6 0x12e400787550e1e) (w 0x1ee2d3874b1196 0x20a4262882113bd 0x3e007807b0002 0x12e4022818b01b1))) (q (q (w 0x5407d800e808b 0x5614c869c801f 0xf6203dc3851285 0x15842bb40d38bbe) (w 0x69619f8402821f 0x8660d88bc31025 0x10c3168347034d 0x12e406f80d701ce)) (q (w 0x232c46a870f096a 0x1d343a5875511fe 0x69e00780030b4e 0x2c0210dc85914b9) (w 0x21bc20f8a210a9a 0x1e9407e88710a4a 0x1d5c345800f0006 0x10c3a9873b11aa)))))) (q (q (q (q (q (w 0x169c3a588cb0972 0xb8a12bc1a7095a 0x19641aa82c5038e 0x2dd44068b270c5a) (w 0x1a2c256800f0002 0x10c3aa870f0eae 0x10d455184170832 0x169c3a588cb0972)) (q (w 0x1c142928744857b 0x2fc017812b00e6 0xc5c088862d0d56 0x134c26d808b020a) (w 0x105c25e82bd0436 0x12b42d284330832 0x1d3447f8111034e 0x1d2c46584b90086))) (q (q (w 0x127c170421b8b4e 0x11ec2ee85e30b06 0x12b426986bd08ee 0x1c5218ec04308ca) (w 0x2e6c09582d300e6 0x22341bc819f1786 0x12f443688950f92 0x1ec3a243d5862e)) (q (w 0x11ec07880eb0bc6 0x134c0cf86bd1276 0xf5429588710f9a 0xc744e1831709a2) (w 0x1c3c25c80430436 0x1a2c47f88cb11aa 0x1d5c3a6874b0eaa 0x3c00185a50b4e)))) (q (q (q (w 0x8e203dc1a708ca 0x274413f421b84b2 0x106420b8aa309a6 0xf44593427f88ca) (w 0x11ec5ba84f70bc6 0x134c02286bd08ee 0x11625c804308ca 0x101c1ff833f0bfd)) (q (w 0x5d41c2828b12e6 0x11ec27b85e30afa 0xc4435e821908ee 0x169402284d304ae) (w 0x1a2c31d84650bb2 0x23543a688ff0eae 0x1d4c39d87550e1e 0x232c13f84b90086))) (q (q (w 0x1ec00785ad0e96 0x1cc2022c003034e 0x2fc0cf8b9b1732 0x12e404587c30be2) (w 0x12f446584d309b6 0xaf43a5890510ae 0x42d284330b4e 0x11443381a709a2)) (q (w 0x79c42d407b8222 0x1ee022807b03cf 0x12e4269808b03cd 0x16b43a588cb01fa) (w 0x69c022807b0f46 0x160c0af84c6808b 0x2a8c2bc80830b52 0x235406b84af082a))))) (q (q (q (q (w 0x232c25c80431666 0x192436782070966 0x1c3c25c80431666 0x1d2c3aa88ff1196) (w 0xc2d3897f0e9a 0x1160078045181e 0xb8c1708243038d 0x22c40682c50cb2)) (q (w 0x134c5518419082e 0xe1423e407b895a 0x11dc23d85e30afa 0x24140cf83790d7a) (w 0x20f403d831d105a 0xc26c84d3034e 0x23543ab868b0c82 0x1d4c39d87550e1e))) (q (q (w 0x1d2c46584b90086 0x1d3447f89c30f7e 0x4022800f0b5a 0x2ccc135864880f7) (w 0x12bc25984f509e2 0x12c007800300f6 0x1c3c46a874d11fe 0x232c25c80430eaa)) (q (w 0x11602285ad0e96 0x12e4d6806f0bc5 0x105c04183470159 0xe742d4406f8832) (w 0x90c1a3860d0cee 0x1b8203dc62f0056 0x203426c84d3105e 0x16b43a588cb1546)))) (q (q (q (w 0x1ea056c045001e 0x12d417182e108ca 0x8fc058407b8582 0x8f416f40b18492) (w 0x13dc33b818f0162 0x11dc499839d0732 0xb0426c880d0b52 0x187c035864d0972)) (q (w 0x39c32d860d0c0e 0x41c056807b01ca 0x408184b901f6 0x23fc314868b021a) (w 0x1d2c46a88cb0e9a 0x1d5c08587550e1e 0x11400780030b5a 0x12e42bc820680d7))) (q (q (w 0x12bc259865b0d9e 0x23fc08682c100d6 0x1c3c3a588cb0e9a 0x3c00185ad0eaa) (w 0x23542ee4003808a 0x15042a285a70e96 0x7ac452400f8006 0xc41b8303008b)) (q (w 0xb2c361806b8002 0x22dc42688610b42 0x226a007c003001e 0x20dc45284170a4a) (w 0x2eca03dc0010006 0x142c25a889b019e 0x2294295888e815b 0x1b9415f80ad00f6)))))))) (q (q (q (q (w 0x169c3a688ff0e3e 0x1ebc19185430a8a 0x20dc426800f0206 0x22da007c0010006) (w 0x15042ee806b0b42 0x218415f874b11aa 0x169c3a686e50582 0xc00785430a8a)) (q (w 0x17745e788b680d7 0x25843d780ff0fda 0xb04430804500d6 0x1d2c37288d5057e) (w 0x15042a285a70e9a 0x400188370a86 0xab414c4001801e 0xe0cf86a90536))) (q (q (w 0x6b43fe89a9103d 0x1f4c06d87b2801f 0x22f42d087f6808b 0x27bc2be406b8596) (w 0x2b6067835a80f7 0x22a2058c9711175 0xd6a07dc00100f2 0x33c00780fb0b3a)) (q (w 0x3ee2ec83cf0002 0x12e20afc5291095 0x44e37f870f0226 0x3ec0afc15f10a1) (w 0xf0445f40fb8002 0xbb414981e505fe 0x44b8806b0b3a 0xda445e406b8596)))) (q (q (q (w 0x69e06782cb13fa 0x16744fe83690159 0x33c00082cb034e 0x40af40ad879e) (w 0x3c07d80ad034f 0x22ea056c001019e 0x33c43b80fb95e2 0x25c41b8887883cf)) (q (w 0xd6a103c2cb05da 0x86616589fd0746 0x33c00781e70b3a 0x14cc25f41e78bb2) (w 0x79e0f3815e847b 0x8fe45e834b10ed 0x295a124c36910f5 0x27f4124825788c6))) (q (q (w 0xb2c11f859d05da 0x2b40f3815f019e 0x2b600080cf001e 0xbea058c0010161) (w 0x79e1df83b90526 0x79c11fc0ff0fe1 0x1ecc44281e905fa 0x2c407980ef01ee)) (w 0x1f4a058c001103e 0x2c4000824996ba 0xb1815a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,633883637574137177382560440473),(2,76473819184913245789298850),(3,77378373754336013704224921),(4,220453289377796),(7,824248351939559476),(8,119860593524869),(10,32071479511750318217087240864049373339),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,972878685320454277),(25,42041460300838040539006814173208412305),(26,633901773084911518939671339176),(27,819740904289386517),(31,571992890830921759),(32,162730472669191),(34,1116978479696379925),(35,549711874266461908909560070291),(36,113263121064073),(37,7748648080280028531641671039123462),(41,210015244542014),(44,11363649248705133256724),(47,14942110420226847948804),(51,684616416888258584),(52,21762140573662811898560516),(53,455617249491749862538482974846),(55,8458079273532137294039709288382470),(56,5030552625516973389041000359534712),(60,1040432681274745001),(61,194071184932912),(65,32039854985041848588976134),(68,30528771416412520993398789),(69,3911115107729827995666),(70,77380661123576807480959135),(75,6789163015433608175749),(83,96716463925149483609071637),(84,224307486367825),(85,3911128621273931890692),(86,828762948091936789),(87,68916889154720540321357977),(88,74960190042184382899822644),(90,6494006103054195196039),(94,1148557008100139191),(97,1441256896803119152),(98,77078356079876674463203382),(101,100067639189659),(105,945882908765622169971961856047),(108,193519348670496),(112,27447730180),(116,15717068780756244143063044),(125,9150454355905481965688),(135,1657394489108856879),(137,235852357902357),(140,2150185499406134381288769466712068),(151,77078245219249011094184093),(158,36558191914900458294591936927297085580),(160,32039854985043496782700550),(161,15237560097918792671269),(162,1107989974287311011),(163,77380661164109754017374368),(165,547232367410423296172934414472),(166,995384038536683655),(168,56826191963905616159858828),(174,1135013217425604660),(175,98967388880948),(180,26642669572),(182,77380587498735597457416340),(183,1441187619047546911),(185,549711270910478344306996428942),(190,1441187618040832017),(209,11363433064927097757716),(210,633901771793504323591487111328),(211,12080980020),(212,22951895119),(213,75564874335441879613825181),(224,633901772863370411977147334708),(225,11363649248705133297709),(227,10773348923201055662084),(228,77380661434359819338760350),(234,810742502202318980),(235,1026915284316102788),(236,1026919682362613892),(240,224851805773830),(241,1324087980348203014),(243,57732960210173972947656861),(246,140200081907766),(250,623990696688986379089479933980),(251,1035923583082487942),(252,1035927981531652230),(254,1603468391099416653),(255,1477220814515675143),(256,8191165085933495549982),(258,76470756885714495001133084),(259,6789226077373263413312),(261,62870599701049876713406600),(262,6789194545579406163977),(264,14093884465204995448865),(265,5192774760216294470220711923540121),(266,1837662169127927840),(268,76775866172376166591381652),(269,1067455377946484898),(270,20737073181),(271,3911128621274670211078),(272,20737392660),(273,8191165085933495566388),(274,23622950944),(275,11806208974138932330535),(276,9408668240540165546146),(280,1540410298392444934),(281,76473819184913246393303202),(282,8412562077158187901096),(283,6678405983748827086872),(284,102266259734690),(286,136903761666200),(287,136350046027801),(288,262470492037453816441839173638),(290,1031427681043259561),(291,4605275403423801239675995776197698001194860548),(292,1116978477548445716),(298,623979815286658158755778363540),(299,4989950664482009283945738056048802),(302,9445800424966601416864),(306,1040424432856498200),(307,1148524020670759074),(308,869299742987010207),(310,77078355922229802220986516),(311,102762384340328391255310340),(313,1139511323186667673),(318,1107986675685302447),(321,12544812900799302303774),(322,77380661420850670529659086),(326,1040435979876753580),(327,1139514621251829917),(328,105562780606528),(329,851279847053607069),(331,9150400305011895804057),(332,869298643609600157),(333,633883637574137181230851162269),(335,1117018613011644497),(336,1657380193578786861),(337,9297983264801363738756),(338,105015844151461),(349,105564995911824),(355,1860040526267899959),(356,1148518522441482393),(362,2693539909277646528532),(375,101167217795220),(376,7748514370367727743964420370595967),(379,14094442976987919564927),(380,1148522920622260386),(382,104465954168998),(386,2892073),(404,869299743725289634),(405,833231906056503320),(410,614076294861681134167680811156),(413,23622852625),(414,77378373745326614956466321),(415,1139516821281816738),(416,1139514621721690274),(417,633902378211913112409670434975),(418,572017631184797744),(419,224851335888900),(420,74357276694911356073320595),(421,140200686051509),(429,628947895979257966596365500564),(432,633902378470018916152197423266),(433,1031430430090764457),(434,77378373727300121617735825),(436,9408668240540769550498),(446,841829452516190867991543562246),(449,572024230268207152),(452,14610298723676822274079),(461,210015244214303),(463,186923755470925),(464,9408668240540568223906),(465,9076667380160534036652),(466,196269604307017),(469,5192923325110599020957758645354656),(473,633883637721715641268445642897),(474,77078355922229802355146912),(476,860288145685758111),(477,77380587498732848208527522),(484,1139514621720789020),(489,906265805156997944005959802933),(493,869296994543485073),(497,229254952984596),(498,631425893781140035533712720034),(506,262470491963675848448988561414),(507,9408979019154983493822),(510,1333091880732368901),(517,112163609419908),(518,113263121064070),(519,63777626210742465494925444),(520,124804368744580),(528,477902286077402023408285507729),(530,130307430383788),(536,14631461010),(539,58337718299419912026103985),(541,77380661434355418943291554),(542,477432693026660356),(544,869296994543542434),(545,12544263407213568270356),(546,115461750888668854173556846),(550,76473265944715673285705885),(551,1837526928123871308),(553,923326993851793540),(555,477901681466873220910678270105),(557,30225949715258441121996806),(559,9187334333253415149730),(563,7220800292717316084018185115123748),(564,1639370194458222636),(575,227057674608713),(579,16040902799),(580,71939277553794800009076881),(597,136901949841589),(600,1531279404817784852),(603,187472907206688),(614,139652943691931),(618,1144024267857313861),(619,981897982156128310),(622,981897982156111924),(638,1657384041869484073),(640,15436906723),(645,195720251220036),(646,1148524020133937305),(648,262473817026211143490002370566),(649,122105418783589787358388268),(653,16040706215),(654,5192923325110599038973807294742688),(675,23623073809),(676,32039854998554296940290054),(678,202317387915335),(680,32947139749155317058322478),(685,1148518522441425049),(689,1648386740299874350),(692,349852647469084756942318556027249721770129),(693,131407076245678),(694,11363487112520941248532),(696,76471236537145840095379486),(700,68623971410881299545259902030397480966),(701,1914090322020401200),(707,9335174032858675683481),(709,9445872513899271258316),(711,9445872506202622533789),(713,1022418282630906004),(714,1153060609606516829),(724,123324527485179921810645054),(727,7305698876043176247431),(728,1603336999258103813),(730,77378373745326616365760671),(731,1603336999258365988),(732,30527590802285351592599560),(737,1148522370866495654),(741,1148555905367113890),(749,626473226154834526316784754836),(757,193519415459869),(760,9334903781686459678748),(761,15436529822),(770,421971238626475815890386589443662727397380),(771,213856219611140),(772,27985149972),(773,216055242866692),(774,218254266122244),(775,6174588948),(776,1751958533056086060),(777,222652312633348),(778,27985150020),(779,77378373745326615895941265),(781,21542699028),(782,77380661434355418943291456),(784,6789122481387425824901),(785,631425893006340754539904475289),(786,3350793),(789,9150400305011962880148),(790,1992383481144800231428),(791,210015244230715),(795,3449113),(796,14508622630536774728974344),(797,3547417),(798,126458468614348),(801,136352932110456),(803,3383583),(804,1992487067235167412230),(808,1148557008569901229),(809,3350817),(815,633902376256405123706685505696),(816,633902376256405123706484179104),(821,9076816013242425368754),(822,3481897),(824,3547433),(825,92369580384296),(827,1783483730447679532),(829,1819512527466643500),(830,1842030525603495980),(832,1148557009912266936),(834,9445881521099197178046),(837,3547445),(838,2548009),(840,3137847),(841,42540427792647504272580475207966507036),(843,3547447),(844,1824016129241759820),(849,633883637795511625312764182688),(850,3350845),(853,869283249036443676),(854,633901771793477301443631530144),(855,6789163015433339699335),(861,3547457),(862,32039854985043498058178566),(863,9408699767386824523935),(864,98966516727829),(866,7379458821942680289296),(867,14905446628856040955950),(869,26643038307),(874,3449161),(875,2695238),(876,3514697),(879,27381235811),(880,1783483732595425356),(881,8818471509373396263079),(882,229256362475570),(883,1026919681288339477),(884,9408965504507206557855),(886,1535763211088166944),(887,833250051756556328),(889,486444291267829796),(891,1531349228101337141),(893,3449175),(895,3514711),(903,3514721),(904,3481957),(906,900800198816596040),(907,864771401797632064),(908,138548264091780),(909,1143994578694602878),(911,3416421),(912,6936804533563037032601),(913,8523224525002509770911),(916,725166961448943632),(917,4021840617514677665836),(921,1652879341253935148),(925,3481969),(926,633901169285962898889598427296),(929,227057339220018),(930,126453636186244),(935,3449209),(940,725163654659670032),(941,572024228254588959),(942,92918933684248),(943,633894216007104708911106392080),(944,107605761626495690282967060),(946,3137877),(947,13134568224770857803817),(956,1148557009912176828),(957,15385039458423552778281),(962,6247244619348885847475056300572676),(967,6198831172421740118044),(973,6752269527285920596103),(979,6247244619348885847475057709973510),(989,77380661335251488196714671),(995,68915560935102388437680265),(1004,572017630178050079),(1010,711649014467035166),(1021,237593),(1023,15385733114483678085188),(1027,1117012568181407864),(1028,6896831385946566913314194855370773),(1030,224307486367822),(1032,71637267518359673010102420),(1034,633901773084911518938060529812),(1035,11363649242107861958661),(1038,454914145268604936),(1042,77380587633867216986079252),(1052,5940558740992907526172),(1063,631425891714906540893229228086),(1077,9408839369072419717160),(1082,477901681466904751056946012308),(1086,1144039663100477509),(1088,846777897163571333),(1090,1116972980930379896),(1091,4624934140076169162931527503552660),(1092,180324806459400),(1120,2892057),(1122,6936804533563372576901),(1124,869294245831483545),(1125,3383639),(1126,1544778657552711688),(1127,3383607),(1128,3456788386828941752405645341575308781704757252),(1129,1153061709319864540),(1130,3383679),(1132,1153061709319864508),(1133,8707854093673433071668),(1135,7969862735736350122120),(1136,1720513054888542270),(1137,1148557007965921468),(1138,12544812889798481444884),(1139,2793542),(1140,9408965508355497320607),(1142,141304358969408),(1143,141303955308608),(1144,23018995744),(1145,38387453470820997590679577),(1146,25703350304),(1147,1720444884831707191),(1148,141295700869184),(1149,1148519072331514015),(1150,1148519072331612319),(1151,3416405),(1152,2892117),(1153,684613120769458200),(1156,2891846),(1157,2892097),(1158,21542600736),(1159,2951771819858194726944),(1162,1153060607526084765),(1163,65288783377165563067891740),(1165,7010478906672380321934),(1166,1112492474403037332),(1168,8006697660043565269044),(1169,8191070527389791625358),(1171,3137905),(1172,1603349094087557156),(1173,1153060608666992819),(1174,32039854985043497118449708),(1175,1153058408301527223),(1176,846777897163399315),(1181,9150413815810844991636),(1182,1153058408301519029),(1184,1148522370933645490),(1186,130307430523045),(1187,77380587620352029118365877),(1189,27984953364),(1190,9445872513898734067869),(1192,1441256888481480736),(1193,7969709598505209856136),(1195,1589806406750830624),(1196,14905541226988472623148),(1199,3416373),(1201,833258850064728118),(1202,2793781),(1203,1535756613347213332),(1204,306273915075067924),(1205,306275014788022292),(1206,2924885),(1207,454917442997878804),(1208,9334881264245931221140),(1209,855785096552505513),(1210,30527775292244086355132436),(1211,3514709),(1212,1153060605445120093),(1213,9445881522749001416894),(1217,210015244476478),(1219,1148554808674230456),(1220,77380587377133459179020441),(1221,1121498015665127448),(1222,11437553318590417354790),(1223,2793769),(1224,30527775292244086959185958),(1225,5030572427419408971849792916439160),(1226,9371842310234642309262),(1228,572024227583500343),(1229,1441221704109391903),(1230,414375151082700808),(1231,360328107061936136),(1232,9445881522749001547998),(1233,1333157302144147492),(1234,1387141674270367780),(1237,22079373332),(1238,1396149973036736550),(1241,9224412492627606724791),(1242,28790456400),(1243,9334881264245931221139),(1245,10920927384338698674214),(1247,9334881264245931221125),(1248,11437553318590417379366),(1249,22817447965),(1250,414366904007229472),(1251,6174588960),(1252,1026930679088717888),(1253,22884876320),(1255,2695465),(1257,23622582289),(1258,186923755470921),(1261,186933889433620),(1262,8191210155471317229725),(1263,1026930678283411508),(1264,1026930678417629238),(1265,1657394487230062640),(1266,846777897297813668),(1267,2150079035656061487387155575750660),(1268,1121499673590669445),(1270,841831266974871998401536761862),(1272,486439342659993632),(1273,1855538577183154246),(1274,10920927390936103985190),(1275,871596833267687265493795930128),(1276,176478864670768),(1277,1121500773102272665),(1278,828761849185280148),(1279,1387137825643986969),(1280,3481929),(1281,1121499673590669476),(1283,210015244238899),(1287,1950087779065298969),(1288,9445881522747390484639),(1289,22818627676),(1290,6174277652),(1291,50581897158676),(1292,50581897388057),(1293,9224227824150620070042),(1294,9445881522749001547966),(1295,176477790928928),(1297,16912711773),(1298,67076786536498),(1300,43984022143005),(1301,7969822189595405721735),(1302,7969898764533369086097),(1303,1026940575633997924),(1304,828750302635261961),(1305,9445872477612233072813),(1306,9187383865151929393300),(1308,3137893),(1309,75263048623324056102576276),(1312,224307486343249),(1313,328800158341013512),(1315,633901773896608790579537944754),(1316,633901773859715317825550090421),(1317,24696938544),(1318,210015244632155),(1320,631419243840446821342454792354),(1321,633897540553135672388972970128),(1322,186923755315220),(1323,869298644079460514),(1325,1062975421308764229),(1326,12544812900801583775764),(1327,7084401004151521427520),(1329,226506777952304),(1331,486444291670442004),(1332,7221171720671603680784827072421956),(1333,9076838540031285583911),(1334,9408979012556504359090),(1337,102768140539723291307712580),(1338,6936791021115223023769),(1339,9150454357554480742416),(1340,75564874335441879278280861),(1342,9150400307211321409636),(1344,7121280982050014674960),(1345,1022420481855627428),(1346,1477220814515478536),(1347,62870636594538024132477063),(1349,77380661434325732129390767),(1352,1040435979876753589),(1354,9445602261634725044384),(1356,1603411766250586148),(1360,138548129177641),(1361,22951878729),(1363,69825095778336),(1367,16912924830),(1369,138553767559237),(1370,9076667380160534036639),(1372,23623065632),(1373,869299739899117598),(1374,77380587633862830215102636),(1375,62871780364728738858016908),(1376,32038784983802034472189980),(1379,55617081744409742328004743),(1384,945892580172107037657658671148),(1386,58337607596435821894566047),(1388,21761550277852453192908804),(1390,9408979025203304448222),(1393,247726568686919684),(1394,10330361346455935025169),(1395,76776124449311196661997694),(1396,195720251220004),(1397,869295344739205279),(1398,1261030437799796741),(1400,1139516820879220884),(1401,202315508604967),(1402,1139516820879220900),(1404,25636626539),(1408,2878016373705731522564),(1409,14094897809210108141600),(1411,10920927381589449711621),(1417,14905446628855839596585),(1418,360328106927718408),(1419,9335169515514481582200),(1421,75264044833085625088704680),(1424,124826276825636228139827244),(1425,21542699040),(1426,1148557009912430780),(1428,193524851769424),(1429,103366442524835),(1430,360305564053569544),(1431,77380587534779787907588261),(1432,869295895300300828),(1433,224853684822022),(1434,9335178522162772680869),(1435,28790456352),(1436,77380587633837538762530870),(1438,16711491684),(1440,1837526927318188052),(1441,162179173105668),(1442,23622852637),(1443,9150292209824074612856),(1446,9224480046622554079378),(1447,1441187619047604249),(1448,633901772789619492524257509520),(1453,9335174032858675683512),(1454,4362313748),(1455,486439341653229585),(1458,1387207095547764772),(1460,9334921799940239065116),(1461,1697280620208058318852),(1463,77380661164111953577377951),(1464,14831321108),(1465,43984827621405),(1466,193519415730207),(1467,9187302805307445731481),(1468,6789122481387425898629),(1469,6678478045741919027240),(1470,7969822195093232361617),(1471,1148557009912316094),(1474,1855527031841275912),(1475,614083548268970799760117268496),(1476,572017630715035696),(1477,306277763567206420),(1478,202317522083888),(1481,1387144422915194909),(1482,6107168788),(1485,66498889919009148548358277),(1486,9187325324955051303060),(1487,4501446939737518915604),(1488,9187347846801680384148),(1489,6789163014883583885457),(1490,1873523836016951304),(1491,7969862735736215904404),(1492,9187451432340278157460),(1493,9482599337519362506888),(1494,16712130686),(1495,1878068121399910453),(1496,1387141674270367764),(1500,1657385141381111849),(1501,572017631184797728),(1502,7969898764533436194951),(1504,1724936938177921114),(1505,1040432681274720425),(1506,1387207095547764756),(1507,9335047910074916995096),(1508,7969898764534040232089),(1510,1787958741967364102),(1511,1148518522240155807),(1512,180325209153604),(1513,86871619592216),(1514,1112492474403037348),(1515,3557023773),(1520,981897982155882520),(1522,193518945689617),(1523,6789217068525815013509),(1524,9150413810862572863633),(1527,11363649242107862130708),(1530,1107986125795221657),(1532,846777347407683748),(1533,1918587497650908610564),(1536,9999974432),(1538,23623073865),(1541,10920927384338698674184),(1542,414366903872913440),(1549,24763924560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2c20784110cd5 0x8640f380ef01ee 0x9f418181af03d2 0xf3c16585d90956) (w 0x1aa0f3c0b10b3a 0x22b2035c001001e 0x72c1b4426b8a52 0x7a4149871b1406)) (q (w 0x3dc13e8303035e 0xb2c0f3806b01de 0x72035c0b10b3a 0x2d743ea401d96ba) (w 0x3d4076801c83cf 0x9fe04184b4803b 0x140406482330b2d 0x280c12280f90396))) (q (q (w 0x740f3834113d2 0xc0c0d781e90432 0x2b42ec807904fa 0x1ac058859d0596) (w 0xbb41a08254803b 0x79e07f87f2815b 0x8ce45f83c30f6a 0xa8c181425581da)) (q (w 0xa8c07a82328547 0x6bc056834104aa 0x12ac2ce827d0606 0x1c6a119c2cb079e) (w 0x140411482390692 0x27a450182450396 0x6bc0f480ad0466 0x1e4255827d0606)))) (q (q (q (w 0x2c42ce806b003a 0x21d200ec2cb079e 0x72c194406b8596 0xc0c17e8bd50163) (w 0x1ac077888503d2 0x207c43b8371118a 0x2012035c2cb0002 0x2c438b42339662)) (q (w 0xc0c14981e91406 0x3dc11984ab04fa 0x1ac2ce820701de 0x1ae00e82cb027e) (w 0xdbc52b832912e5 0xd3406388848163 0x25cc17e823903d2 0x72c1d183290b12))) (q (q (w 0x3ec058888117f2 0xb2c000881f10ee 0x31e16582568163 0x1404064866b0471) (w 0x280c12287170396 0x1e40568a5f13d2 0x7a40d7827d0956 0xb2c058859d0606)) (q (w 0xe8c0e58a0280f3 0xc0c0d78079018e 0x7403580b10b3a 0x6443cd401d8596) (w 0x400e815e80d7 0x1e625d8bc8803b 0x7418c830b10a1 0x172c097401d8002))))) (q (q (q (q (w 0x27452b40b18472 0x1e4415a83ff0176 0x31e40f848b0942 0x3d41748ac71109) (w 0x12da064c12301da 0x12da077c9d50936 0x139c40340f7893a 0x1c7c0fe85a881f7)) (q (w 0x1c242c0834711fe 0x2f044e385e101c6 0xe445ae8b45154e 0x4ea097c18709b6) (w 0x9e40b8816b09ce 0xf1449d80c901da 0x19ec1c3890e8193 0x2d7c04485530c26))) (q (q (w 0x65c3c884a10556 0xd041b582630192 0x224c042881f069e 0x1f4c26d818701de) (w 0x18aa044c001052e 0x1f4c26d81871802 0x16ba064c001052e 0x271c11c8885084e)) (q (w 0x72c0e682cd059e 0x12cc06782f305da 0x128427c870911fe 0x22406481970f22) (w 0x22f40778893010a 0x61c083810d025e 0x207c14b87d309b6 0x25343e940898002)))) (q (q (q (w 0x1eca064c4d109b6 0x2194044813b8206 0x1e42044c0011176 0x42c3f8415f8556) (w 0x4432808903d3 0x1e441f68a868113 0x13c40c2848b018e 0x23fc039870909ea)) (q (w 0x3d426d84b3110a 0x84c3e980cf01da 0x1ecc0cc82970c56 0xdcc08581030fe2) (w 0x219445d808910ee 0x22600e8001103e 0x31e23f84291709 0x8e20fec37f0e41))) (q (q (w 0x23fc50942078ab2 0x13e42a787090a32 0x2e8c3c884a116be 0x1f4c0c384db0b26) (w 0x61c60081cf03fa 0x73c0fe87d309b6 0x11b420542338002 0x156429885d50a32)) (q (w 0xbac22b80f50b22 0xd8c22082f31506 0x1ecc119887706e6 0x22ec08581030fe2) (w 0x2194044889f039e 0x22600e8001103e 0x22aa003c269000d 0x136c60241cf8a52)))))) (q (q (q (q (q (w 0x9160e780888467 0x21bc3f485fb0ebd 0x9560c3818502f2 0x95e26d818701dd) (w 0xa5e3e6827990e2 0x95c42b42a3911a 0xa8a156c85b0f86 0xdcc0fe82b58a52)) (q (w 0x110420442bd85e6 0x2cac175811d059a 0xad41b98b5b0bfa 0xdcc15142b583fa) (w 0x7f415a859b17aa 0x217a151cb3d057a 0x254c2f942b58a52 0x29a44b68a72857b))) (q (q (w 0x1cc2d982bc85f7 0x29d4167874505f6 0x105c0e6829706fe 0xdcc2fe82fa839b) (w 0x22400e8417039a 0x109459241cd848a 0x42c3f342978ef2 0xa8c0e6888c857b)) (q (w 0x27520e6c089048a 0x1cdc15042cf9202 0xa8638e871f1642 0x2754185c9011809) (w 0xc8e12b87d6863b 0x73604485290399 0x14a4119c2330f99 0x105c25a88ff0e12)))) (q (q (q (w 0x1f9c2fe80068693 0x1f245ae810b10da 0x3cc17482b50692 0x72c0d681cd019e) (w 0x7404482450546 0x6b62948898800f 0x6b20e5c9091809 0x2242978089000e)) (q (w 0xbea003c0890a66 0x40c3d641ad86fe 0x7415a8529039b 0x4ba003c0070112) (w 0x2852044c0d5021a 0x2c82122c4d102ea 0x160423342a392b2 0x11fc3688bd085d3))) (q (q (w 0x1e00381a68693 0x21920d3c5251151 0x1bbc00e83250276 0xc960fd8001000e) (w 0xc9442081030f41 0x400e80070dde 0x23f43f8400783f6 0x3cc0d6401d81fe)) (q (w 0x3ee27480fa835b 0x261a192c41714e5 0x4743304363897e 0x9a2136c37304da) (w 0xdbe2e884030ab2 0x34a1b8c1c512d5 0x1640e28785072a 0x1da437a868b05ce))))) (q (q (q (q (w 0x34e25a894b0d66 0x22ea00ec2bf0039 0xa5408743c18002 0xf560678a66821f) (w 0x12d44b781430dd5 0xfc609988848287 0x22321fcc3b908bd 0x2d7a205c5290a66)) (q (w 0x242c1f0440f831a 0x63415584f90823 0x10b60728b5c883b 0x12e20e7c1cf0781) (w 0x25945c944358b52 0x1faa22ec2c11386 0x64404b445f8a52 0x1e2c24d841c88c3))) (q (q (w 0x2034257441d911a 0x119e2af892c88c7 0x28a2236c2d31109 0x245c0ba81970522) (w 0x21b425d80850256 0x48c51a86c4810b 0x11f62af8b008523 0x222421c803d13d9)) (q (w 0x13dc02b818e892f 0x23fc50087091112 0x2ccc1a384b50de2 0x134c40683f50ca6) (w 0x10a424d84db09b2 0xfd625084f880af 0x270c26d81831395 0x127e1de89dc893b)))) (q (q (q (w 0xc5c114822b0119 0x8c611884f0811b 0x270a18bc3bf060d 0x6843e9879101ee) (w 0x28a207bc175033e 0xa6420443bf830a 0x11b45e144b7833e 0x2bac301446d812e)) (q (w 0x42ec88a903d6 0x23ec0f585348983 0x140c00084c1117a 0x1306281853483d7) (w 0x67c4c9801308d9 0x12f42ec84c10c06 0x7ac3f88bd70fa6 0x125a236c001000e))) (q (q (w 0x23fc36a84c197a2 0x126c5ba87090e16 0x7ac3f8846d11f2 0x44498417000e) (w 0x290a0f5c0010f66 0x2e1c028846d831a 0x1f4c3f881910256 0x43d9842d0216)) (q (w 0x131e4d58888898b 0x24ec02884df819e 0x21dc0f4819911be 0x105c00087b3098a) (w 0x1c0f58865097a 0x12a0f5c0011126 0x233c262c8d50cba 0xb8c20c86830c16))))))) (q (q (q (q (q (q (w 0x13ce1c882c112d6 0x7ac0d3c1a7113d 0x432141eb8002 0x9bc01584b489f3) (w 0x14164af88ff05c6 0x141e0c682ab07bd 0xf620f5c4f903d5 0x1cec57944f993f2)) (q (w 0x27040258b6b0eda 0x12e305865d0722 0x14403f846d0f21 0x1fc40c880cf024a) (w 0x1c22e87d30216 0x2aa236c4170002 0x4345e884f1020e 0x23fc0e28a010e12))) (q (q (w 0x11b425a896b0de2 0x2ae24d8007082e 0xb841718355038d 0x11b6269808a838f) (w 0x232c4bb84b90966 0x19540e386830d12 0x2ac0d341c78c0e 0x7ec1958893097a)) (q (w 0x43d981eb12c6 0x144620d851083d7 0x15fa1b8c41f06e1 0x13642d445258e76) (w 0x1bfc3b884af0972 0x1a3c34a869711fe 0x63448685068a63 0x232c38482308a6b)))) (q (q (q (w 0x14d229ec6eb11fe 0x182c26245358942 0x1bd437581c50d2e 0x4341c884b512d6) (w 0x14f425941c5820e 0x432181ea898b 0x19f45ca821483d7 0x34a10ac35507a2)) (q (w 0x14442c285830286 0x184c4ac40d3858a 0x144614a857e8287 0x1c2440b843d09e9) (w 0x110c37a88ff0d16 0x12e221ec18b01be 0x144433d40d981b2 0x12d430983510a12))) (q (q (w 0x16440b82e113fe 0x1c3434588ff0e76 0x124427b87130e12 0x3f40c580df087a) (w 0x83c2e140598202 0xf0c02c82bf11fa 0x219430180ff0fe2 0x1c00083cf0206)) (q (w 0x1450d420f83d6 0x25cc1588441002a 0xc441d7819507fe 0x3fc43287f1002b) (w 0x83c43b83790206 0x12743e9881f039e 0x83e000800703d6 0x1c2414fc29f09ed))))) (q (q (q (q (w 0x290447842b191fe 0x9422d80e10972 0xa7a21ec10101fa 0x10f408d863b0e26) (w 0x12d42598465113e 0x37c0c58b950562 0xde400a429f913e 0x21943f8829f10ee)) (q (w 0x1f4c107810301fe 0x73c00381eb093a 0xb9200ac001103e 0x25940f5c96f0b0a) (w 0x2ccc406420f896a 0x1ac432381608563 0x18fc04c817d0262 0x2a9c309860d0cf6))) (q (q (w 0xe5c084835506a2 0x6443c887f1007e 0x10b43e98175033a 0x26607380d7117a) (w 0x494098c6430979 0xe4429a879100fe 0x33c04c893b12c6 0x1fe0008007117a)) (q (w 0x221403981310255 0x24ec04bc09701d6 0x4003842d0fa6 0x178c348804a8133) (w 0x134c4068a410abe 0xd1c1c8800703f6 0x182c36484c50263 0x41c20b841f02c3)))) (q (q (q (w 0x7ec4b181c5021a 0x1fc00088bd000e 0xc0411583ca82fb 0x16242c885c9000a) (w 0x285443284d10ba6 0x1fc401f810b069e 0x5f404c81750322 0x22f421687d300fe)) (q (w 0x440f81cf000e 0x144a002c3cf002a 0xf1450e407f870e 0x268204cc59f0ace) (w 0x138407d88070aca 0x264147881509c6 0x207c0e788a90b3e 0x1f4c0028503002a))) (q (q (w 0x258c08587f101ca 0x1c00080cf1276 0x8ec1c4853482fb 0x21944b1860d0452) (w 0x1e443f8810b0212 0x1f4c0be819d0322 0x1c06b80e501ce 0x5f60028001103e)) (q (w 0x1fc45eb80970fa5 0x21944b1893b011a 0x54000881f000e 0x224c25e80aa812f) (w 0x404b86430002 0x153c4694097800a 0x1cec259857f09a2 0x13dc384870d11fe)))))) (q (q (q (q (q (w 0x6743c882ab0942 0x2343f88bd70fa6 0x1f4a055c175103e 0x42c22e87f10322) (w 0x5f404b80ab10ca 0x73c0038001000a 0x1c241fa4005802a 0x136c3c8809791fe)) (q (w 0x1f4c0ba81a11386 0x219400186ad0157 0x1a8a0bec001103e 0x84c1bb836704d2) (w 0x42c3f882138332 0x1443b832b02fa 0x207c0e7800703f6 0x1600087b3002a))) (q (q (w 0x69a0bec55911b1 0x722002c001000a 0x156427081a785f2 0x1f4a114c8d90ba6) (w 0x126459042e597ae 0x17721e5c98309e2 0x34c2af849111ea 0x4045ca80590b06)) (q (w 0x1c1fac0df0316 0x794371443d800a 0x13a402c82bf179e 0x168450883c30bda) (w 0x73c21e88bd0b8a 0x21940038005002a 0x12743e941e58002 0x140f2823e887b)))) (q (q (q (w 0xdf417341e58002 0xdf64af88ff1296 0x1400081e5053d 0x7960028103000e) (w 0xa7e4e184db012d 0x66c0ca87910fa6 0x207c18886ad02ea 0x40c4324311847e)) (q (w 0x79443b83110883 0x1c0008015000a 0xcbc03c4005839e 0x14a43d640158322) (w 0x2e8c294878a8623 0x1194383833a88cb 0x192402184b91196 0x56e19780cf02b6))) (q (q (w 0x19ec2b082950fb1 0x4241aa83510c26 0x56c22f4295807e 0x1414a831102b7) (w 0x119600380e701ae 0x119424cc52910e1 0x11960e780050bfa 0x267a262c52110bd)) (q (w 0x2fc58a8b950116 0x1e2c3a28051031a 0x22345d1806b0246 0x11840c885330a52) (w 0x4aa035c0050632 0x1d1403980bf8b66 0x118424d806b01d6 0x14a43e6888d0322))))) (q (q (q (q (w 0x10b400285330632 0x1cac087406b800e 0x12441a3867d083e 0x1cd425a84f71482) (w 0x136459086eb0e0e 0x2e5450a835506a2 0xfc1cb8109020a 0x117a039c0070302)) (q (w 0xcea035c00500d6 0x1ee25082ab00f6 0xad4002806b0621 0x1264232800500e6) (w 0x9ac0e780050bfa 0x1ae00281cf0bee 0x14c2039c52110e1 0x31c025868f00de))) (q (q (w 0x19459982c10936 0x43408386070c3e 0x7ec03583910a6a 0xa44087c00701ce) (w 0x1d64002832f019e 0x1c21683910a6a 0x2342148c06b0216 0xd541a880230d2e)) (q (w 0x7145c584c70dea 0x41c27982c1096a 0x1ac0868291038b 0x1a3a155c1fb000e) (w 0x106402581310c12 0x7ec24d82ab0097 0x1c0358107021a 0x16cc5be41318522)))) (q (q (q (w 0x1e409887c90f0e 0x1419785350eb2 0xe44003842d0216 0x43c3ae407980d6) (w 0x4340e2810f80f2 0x4c60fd800700d6 0x1eb4098841704c9 0xdc40b0413180f2)) (q (w 0x434083810f0262 0x1eaa087c00700d6 0x1eb408781318a42 0x1c1a03cc00500f2) (w 0x72c4ce810f8af2 0x144063880d180a 0x1284091886d02c3 0x1f143c188391476))) (q (q (w 0x33c0728b331746 0xcac08680070582 0x1f8c3d2800103f6 0x17f4035810b00f2) (w 0x30120e2c005039e 0x232c38484b900ae 0x2972132c6eb11fe 0x10cc43882650a42)) (q (w 0x1e943f181c5010a 0x43408380790656 0x1c0fd80010216 0x1ac0e780050bfa) (w 0x1440c68b1480f3 0xcbc5d181230f2a 0x5444b849b0322 0x1f5c3db810b0fea)))))))) (q (q (q (q (q (q (q (w 0x1c03588ef08ba 0x73c00280790bee 0x5426a4085819e 0x1fd43db845d0fae) (w 0x1c03588ef0216 0x140e785f700f2 0x20342784085810a 0x2804384834717a2)) (q (w 0x131c37888ff0046 0x41c08684b512d6 0x105c0e340238936 0x43408380230832) (w 0x1fd400a8897010a 0x1edc22e810b0fae 0x1ac160807911de 0x73c2fb800703f6))) (q (q (w 0x11fc13f4015800a 0x13dc384870711fe 0x1522035cb950936 0x1c2425c84f7044a) (w 0x1e637588ff1196 0xd4450383950429 0xdf428288d50e26 0x46c31a86330c76)) (q (w 0x1e425a826f004a 0x4040358b9507ea 0x5406f818b01fa 0x73c2fb826b000e) (w 0x17f424c4015800a 0x560028015039e 0x1bf447f8a01092d 0x56a03cc4170df2)))) (q (q (q (w 0x37c07380d7052a 0x1e2a042c005000e 0xe4429a85f31746 0x14a4067808505ea) (w 0x37c1888005065e 0x1b7a042c005000e 0x106420b815b868e 0x216a0e2cb8b173e)) (q (w 0x8ec15141c78a66 0x136426983f90d32 0x1c245ba8c050fd6 0x12d41a486eb11fe) (w 0x217c2978899082e 0x21400285291026 0x40403542258936 0x24ba035c18b01fa))) (q (q (w 0x102c002427f8632 0x12a112c2250523 0x126c011810d020e 0x894003808503f6) (w 0x2165e085a88097 0x12e002804b0815 0x162c1c08455034d 0x3bc38484d10ffe)) (q (w 0x2343f5818116ea 0x1f3420b849b0b8a 0x22643d688ad1026 0x2365d6852f0a52) (w 0x14a404682791131 0x23615a83cf0a5e 0x12fc2dd83190569 0x10cc5d6808d0222))))) (q (q (q (q (w 0x12c00a81cf000a 0x8f413f408d8522 0x9641068888834f 0x174414b86d304a6) (w 0x171414781f90ffe 0x7e629484170a06 0x54c09984610e89 0x1abc2e7858b08e2)) (q (w 0x129c05c420d8322 0x1344271814f083a 0x13a4143827b041a 0xa5c5bf8a1d069e) (w 0x1abc0fc822b078a 0x204c3e687eb0322 0x10cc2e2832f0a52 0x102c1888b3d0a06))) (q (q (w 0x105c01140b9819e 0x2eb413580b9167a 0xbd4025845d0216 0x73c0028015011a) (w 0x12e002840b000e 0x2e606581331699 0x12e04681030095 0x2363d184bf04fd)) (q (w 0x126c3e681751451 0x21c440980030d5a 0x10cc046852910be 0x542d281fb0656) (w 0x25c3c3408d800e 0x5d40d084db1386 0x202c00186ad0f92 0x9fc29984bf10da)))) (q (q (q (w 0x54003808d038e 0xe2d281fb0656 0x17ca003c10b0fd1 0x14a443888130426) (w 0x542d281fb0656 0x14a43d6800305ea 0x236081885e8007 0x25e08881a70a52)) (q (w 0x49a001c0150006 0x6ec3024015819e 0x6f420b89688197 0x27b40838264829f) (w 0x105c0858349021a 0x69e41a85211066 0x16fc465808b0971 0xb845c581c50d06))) (q (q (w 0x12cc23684b4838b 0x1a2446589770972 0xb1c06541c78d06 0x32e37a86eb0d2e) (w 0x134c2e0808b1449 0x270c25984b506ba 0x181c36f869b0196 0xb8c12181bb068e)) (q (w 0x41c08681c5038e 0x118a045c2c1029e 0x25dc25c8aa30af2 0xb0434186891196) (w 0x125421f41c79666 0x2a8c2df8579089e 0x232c3a18a010972 0x2ccc16086eb0de2)))))) (q (q (q (q (q (w 0x1f3429087ca83f3 0x20c3b48982841b 0x1be40684af00de 0x10a424688cd0971) (w 0x7e4201838500de 0xb04355812300a2 0x42c06b80e5019e 0x1eb2037c10d1666)) (q (w 0xde403781318262 0x2ccc07286df041a 0x2a8c4f6406f821a 0x19a433388ff1196) (w 0xd3c204828b0412 0x48c02881c705be 0x39406782c10d56 0x16ea0e3c417037a))) (q (q (w 0x7e625f87ad0b36 0x42c08681c700dd 0x69c045843303f2 0x259c259406f8006) (w 0x71e2938830834f 0x87410641f9906a 0x84e1a7837905c2 0xb8c0dd815b0195)) (q (w 0xb0437a868b05c2 0x102414582088197 0x12d435580250056 0x84c06589c304de) (w 0xae16085050cd2 0x32e3e485270f99 0x100c2e9838511c1 0x1af423d80cb06f2)))) (q (q (q (w 0x1aac26884d309b2 0x25dc25c89c30966 0x1a0c34488cb11aa 0xb0401581bd05c6) (w 0xae086810b020e 0x1ea40adc5270f59 0x13c418282088377 0x1e1c44584a1037a)) (q (w 0xeec19e84d10a42 0x144405888d0fce 0x42c5d481230976 0x67c201828b04ee) (w 0x39406583791312 0x7e40dd802b019e 0x1d9a015c00300de 0x12b42eb806f8a9e))) (q (q (w 0xcb40dd421389a2 0x9944f6421d8056 0x105c0858349021a 0x1eb406b85210f56) (w 0x22c10e802b065a 0xac2d2832b043a 0x92c317835c8057 0x1c4416f8767043b)) (q (w 0x1bac378868b11aa 0xb0426889d50dea 0x27b2112c417037a 0x1b4c3448bd112ee) (w 0x20541a7877b05be 0x20e4303869b044a 0x6f420b810b021a 0xc41682c10a06))))) (q (q (q (q (w 0x33c438852710da 0x3943e280d701ce 0x894290886e844b 0x149c045886c844b) (w 0x20b4438822510e2 0xae01587a50006 0x2d6c3d68527097d 0x8963d1859d062a)) (q (w 0x8f642f852710b5 0xd14135c04308f9 0x1e1c250817f138e 0x1f9c1dd83b309a2) (w 0xebc2c384bb1016 0xe1413b823d0b3a 0x26240cf828b0806 0x9e619680cb06f2))) (q (q (w 0x134413fc2cf09e1 0x3012148c49b050f 0x2ccc47f880d0e12 0x1e425c842b13da) (w 0x1e620b849b0692 0x39407380d704f2 0x217c290885c852b 0x267455382408547)) (q (w 0x1840bf855f0856 0x13443c483450396 0x1fa440a83b30936 0xebc1c280cf101e) (w 0x2672120c3790806 0x1842c785190826 0x126c3c5855909a2 0x204c1d983290776)))) (q (q (q (w 0xe9c15282410a42 0xa2c20182770546 0x8341bc8989033e 0x35c13c832d052a) (w 0xac11280e501ce 0x148403c88328483 0x904151c835052b 0xac001822504f2)) (q (w 0x90606b80e701ca 0xeec3f3817f16e1 0xecc13b83af0f0e 0xde44c4819f0806) (w 0x2a540d242799016 0x28543f38175075e 0x9e43e484db17ae 0x16742c384bb1016))) (q (q (w 0x2a120d2c32d047a 0x2a0430b427980c2 0x172413c82f70f02 0x153c1a785d10b22) (w 0xcb40de876703d6 0x1bac46a86f50d16 0x12d437887111402 0x2da417842a5882e)) (q (w 0x13dc26884db02ea 0x1c24152849b180a 0x12d437588ff11aa 0xa960d2832d082e) (w 0x1492155c30b0965 0xbc42eb876d0a9e 0xa2c24d82ab09a2 0x8341bc8989033e))))))) (q (q (q (q (q (q (w 0x136c15542b5865a 0x69415282b5058f 0xc01582250482 0x89625d8538834b) (w 0x90642d852d10b9 0xa96290807910dd 0x7ac3b386a50439 0x1c4423f84db101a)) (q (w 0x1bc4155868b11aa 0x29740de86f50dd6 0x1484152886f1392 0x16ec25d886d10e2) (w 0x20b442b831b0b3a 0xc01581a50f4a 0x17b41db8bd28057 0x194413341a58b8a))) (q (q (w 0x12142b285390bde 0x1a0418a87a3034a 0x2f1c0dd8433097e 0xb5c360837911c6) (w 0x6962cc85c50f3a 0x4c20f5c5210f59 0xc543d182c1029e 0x6ec21983630376)) (q (w 0xc3cf87b7034a 0x94c46c41a58056 0x100c405889704ce 0xde44c4819f0976) (w 0xcb45d680cb0b0e 0x8760cf865e8377 0x228c24d8a311039 0xeec26888ad0a42)))) (q (q (q (w 0x26240cf840304ee 0x33c41387d706f2 0xa9619680e50376 0x134415ac3a50ecd) (w 0x105c46c88e30a9e 0x99c2b385ec859f 0x1f343de82f1867e 0xc162e2837706f2)) (q (w 0xc2e4c48253052d 0xc4646c832d0f7e 0xc44167830b0419 0x872185c8d9065a) (w 0x140c290820d1026 0xc1446c830b0ab2 0x6c45a6420d865a 0x138420182670032))) (q (q (w 0x87647185c5033e 0x139413384c912f5 0x194428a821d0f7a 0x23643bc88e30a72) (w 0x834152421d865a 0xa9600180e50376 0x100c134810b0fe9 0x26240cf85d104a6)) (q (w 0x209c3eb886906f2 0xa942c485990b3a 0x1d82152c32d01ca 0xbc2182c8d90a9e) (w 0x1484445830506ee 0x161c25d880b111a 0x132414243058b8a 0x238c185c4e508b2))))) (q (q (q (q (w 0xc12188c5c50ef2 0x1bd4378868b0e22 0x12ec41888971386 0x6ee5d681bb0b0e) (w 0xc164b78585029d 0x1484451887d037a 0x20fc18cc8ad0866 0x1c062432b8376)) (q (w 0x19cc4354007859e 0x13242f783b7000e 0x238c18884e50a42 0x83a003c5c50ef2) (w 0xbc2062c417037a 0xddc2e28899101e 0x9ec5948406841f 0xcfc133849b0bda))) (q (q (w 0x83c38485211026 0x17144e184db11fe 0x1fe4178420f86ee 0xddc10780c5106a) (w 0x83409f8007069e 0x872003c5c5065a 0xcaa106c311027e 0xc15281bb000e)) (q (w 0x69601581a5175a 0xad20ddc52710e1 0x83e436886f1392 0x17142f6848512f5) (w 0x1344039820e843b 0x171446c85d30a9e 0x83e001882d0376 0x18743f1810b10ad)))) (q (q (q (w 0xa3c43885670132 0x3943e2820f0702 0x1bc46c420f900a 0x314378834f0e22) (w 0x21b443789c914ba 0x21ec10781bb00e6 0xc01581a5105a 0x174429689448057)) (q (w 0x5b41798ba10b22 0x1e843d4832106e6 0x174428b894480df 0x5b41798ba10b22) (w 0x16942c3892106e6 0x6641e641a5865a 0x8bc12984090802 0x11bc29684250456))) (q (q (w 0x2e842e985d1108e 0xdcc425420f865a 0x166c2ce820f04f7 0x1bc0d285890b1a) (w 0xd2037c02b019e 0x1e7429683ab048a 0x1e841b983210f52 0x9a415e8240848b)) (q (w 0x10242818a33086e 0x202c1b983ab0806 0x69425d8921023a 0x69619685a50b0e) (w 0x166c120c9471095 0x4741b782bc854b 0x211c405885b1492 0x162419682a50a5a)))))) (q (q (q (q (q (w 0x16342c4820f0b3a 0x166c13d81a50b3a 0xc0378245034a 0x12fc5ad406f8056) (w 0xc841b9891d034b 0x67c40a420f8f42 0xc7426884db0f82 0x2cbc5ce42459092)) (q (w 0xcb4122816d05e6 0x91620b82fa82db 0xbcc5ce85171255 0x5b4290884b054b) (w 0xc74424416d865a 0xad4290884a856b 0xde41b987c109b6 0x10cc107816d057b))) (q (q (w 0xc8421981a482db 0x251c25f8a48834b 0x1e841908373034a 0x13441dd41a58866) (w 0x9dc28e87fd056a 0x291a107c4090806 0x28cc11c85c9059a 0x83c290884b1656)) (q (w 0xaf4201840904ee 0x83e1968587023a 0x292408e836f0be5 0xcb4120884b1656) (w 0x83c2ce859b0b12 0x694107859b04f6 0xac001806f02da 0x88c085820080df)))) (q (q (q (w 0x139408e84c905e6 0x94c12c89890812 0x238c1068521052e 0x12ec2ec88d90ef2) (w 0x47619685990b0e 0x99c2f685671095 0xddc1b987fd067e 0x17142cc8067023a)) (q (w 0xac001806f0bb2 0x6b426d87c480cf 0x148443789c9063a 0x1be193886d10e2) (w 0x174c15280f30615 0x14842e283270ef2 0x210c0dd806e82db 0xae01580670f4a))) (q (q (w 0x19e07289671385 0x1be01585fd0375 0xd1c384810513ed 0x16c40688ff0ca6) (w 0x297426d806100aa 0x1e418e84c70692 0x21b424d886f1392 0x69607282c6820b)) (q (w 0x21c441685210209 0x17f4421806f11de 0x1e0a037c0030056 0x5d40ce8b1500c2) (w 0xf243e280f3110e 0x272418e84d109b6 0x21b424d882d10de 0xc9c2fe85270a42))))) (q (q (q (q (w 0x17f43d2806f10e2 0x13c2015c02b0006 0x1c2410487610ae6 0x23fc338868b0e22) (w 0x12cc08b86f50de2 0x1be0de80df11e6 0xacc2e48abd0775 0x41620283db055e)) (q (w 0x20ac4f08063098d 0x80606f810310b6 0x43426381e11019 0x277c03182b50692) (w 0x8044148841108e 0x2d6c19083150a42 0x4440018527097e 0x62457241e18056))) (q (q (w 0x6244e988c10403 0xac0f0808c8313 0x1f341b2878a841b 0x12740c488130fd6) (w 0x16d2107c0df01fe 0x1efc3ee8379032a 0xc5424e80ff041e 0x17f40158003041a)) (q (w 0x40c415420d83c2 0x8ac0fb8302841f 0xeac58d8035029a 0xdcc59582cb15e2) (w 0x212c01ac3150bfa 0xc542dd84bf0a5a 0xc0f0820d011a 0x5362fe802b0222)))) (q (q (q (w 0xc120f0c58512dd 0xf6a106c1bd082e 0x66c1d9840706ce 0x2340154223875e) (w 0x5360a6859d0b36 0x90608080fd0105 0x1bc434587110ec1 0x17c4471427b8dea)) (q (w 0x9ec4e184b309a2 0x17140de88250a9e 0xc0215ac86910ba 0xaf62c880ff1576) (w 0x9ec20083b11145 0x153c21284b304a6 0x174c2e884d108de 0x9ec4e187cc858f))) (q (q (w 0xb3e0de88250a9e 0xcfc178c28105f9 0x187407f8abb028a 0xddc1bc82cf1146) (w 0x12fc29382bd058e 0x40c15a83150b76 0x37c0a685fd0222 0x132426b41458056)) (q (w 0xad62e285d30ef2 0x1bd434581a30f4d 0x68e4e182630202 0xad41a785f1067e) (w 0x1944133897b043a 0x37c2fe88691002 0x14b425f42b58206 0xb1e18a85bb057b))))))))) (q (q (q (q (q (q (q (q (w 0x17f40888145056a 0x15aa0a2c02b029a 0x87425f852705e2 0xc541d885bb0bda) (w 0x20fc2e281031056 0xac0888003028a 0xaa0a2c14d0bfa 0xaf452442b58206)) (q (w 0x1372167c5fd0642 0x99c4bd821d0992 0x1ff43bc88e30ca2 0xb3e2fe82cf10aa) (w 0x139217dc259052d 0xec426481c9032a 0x1de44718315076a 0x21543fe88410382))) (q (q (w 0x4fc34941c18bfa 0xd4434831101fe 0xc842dd84bf0a4e 0x7062fe81110382) (w 0xbe418a82f10c39 0x21543fe8841067e 0x17f40e0837706e6 0xdcc16388408383)) (q (w 0xc15a81c1059e 0x5342fe802b0222 0x40c4344145828a 0xac0a285990b3a) (w 0x9ec2594145829a 0x8340dd886c829b 0xac06f8003105a 0x1cc4374003828a)))) (q (q (q (w 0x1a7a001c1450006 0xb0c20f835d0c1a 0x27fc25a87610496 0x1a2c47f871f05ce) (w 0x6f406f87710ed2 0x19c42b7820880e7 0x1bc37a827b022e 0x6f406f84b3142a)) (q (w 0x160c507874080df 0x157c24885dd0aea 0x6f406f827b0886 0x6ee34582e6822f) (w 0xf141a0817d0685 0x26dc38b417d92f6 0x1fec43887c503e6 0x9f4181834113d2))) (q (q (w 0x40c42b830f0596 0xc42188050056 0x40c42b4003828a 0xac0a280030b3a) (w 0x100c12982668007 0xde40cf898911b2 0xdcc136811c8057 0xb6c104411d909a)) (q (w 0x1dc43b486710dca 0x14410b85e5106e 0x100c091828b070a 0x1f3c1bc819f1312) (w 0x15042a280cf01ca 0x148445241458a86 0x85e20b8a668383 0x223c0a281c11136))))) (q (q (q (q (w 0x14fc19685870976 0x1e320a2c5fd0a86 0x20dc18a82230312 0x37c04b88610fda) (w 0x5143d7810301fe 0xc43985fd1032 0x91420b83d4812f 0x150c29f81c11136)) (q (w 0xd40818860828b 0x12ec293852d0f5e 0x2d6c0a2888f0a66 0x25c426832106e6) (w 0xd600188730bfa 0x85c44d852f000d 0xac44787cf01ca 0x14fc19685870976))) (q (q (w 0x21cc2fe85431032 0xa042b540078006 0x17b410e851a8057 0x1fb455d831511f6) (w 0x17f408180ff10c2 0x47204bc8b70b8a 0x1ebc1968587000e 0x206401a88b7012e)) (q (w 0x1e00188730bfa 0xc003859b1149 0x1e53c82388007 0xd63cf84bb1061) (w 0x232c0c787070a8d 0x182c25c89c70c96 0x88440b40979602 0x41c04b411d81ce)))) (q (q (q (w 0x11d40858097821a 0x1384271811d100e 0xb0403387d309a2 0x21440de831310ca) (w 0xc00087b3063e 0x1fc40b2804e828b 0xe144d6810b03b6 0x109412f825d02ae)) (q (w 0x233c209844708d6 0x9ec341842f096a 0x3ac2a782e3110a 0x33c08f80f10242) (w 0x67c0a288150bae 0x22a403387d306f2 0x140c18988650582 0x1ecc18f8851037a))) (q (q (w 0x14ec21980030002 0x4002883b0a06 0x11d404b41458006 0x1384271811d100e) (w 0xb0403387d309a2 0x25a0abc003037a 0x25e0738b33101a 0x12e425a841f1601)) (q (w 0x1a0c34488cb12ee 0xb04033809705c6 0x28411c4097837a 0x254049845302e6) (w 0x4cc09b880709d6 0x207c0aa8159026a 0x107c0b486768127 0x12d41cc839d053a)))))) (q (q (q (q (q (w 0x1cec4bb85e30afa 0x1a0c343868911aa 0x124404980cf05c6 0x41c04b84750abe) (w 0x1fc43d98157021a 0xb0403387d30216 0x4002883b037a 0x1e410640938006)) (q (w 0xfac1fd83f30126 0x20ec0a288f90bf2 0x219418f8851000a 0xc00087b30626) (w 0x227c29188928143 0x445480a1028b 0x132440341658006 0xcfc46c88e308de))) (q (q (w 0x25ec1fb821d0ace 0x5a640f865104ce 0x4340928b3302c1 0x3943e9819f0936) (w 0x10cc04584bd019e 0x5a40b0c8bd02ca 0xb04002883b1152 0xc4c432831f10a2)) (q (w 0x4050889f0f66 0x51445441658006 0x63e001800102d3 0x72c602810f095d) (w 0x2ccc02880c7101a 0x35c0868bab04ca 0x22c24d84bd019e 0x23e4085818f0866)))) (q (q (q (w 0xb04002883b02ca 0xc4c432831f10a2 0x28400180010f66 0x43e2a686bc8143) (w 0xb04050859f02c1 0xc7c189885110ca 0x1441d88a90f66 0x175a050c0030002)) (q (w 0x1fc4134825302ae 0x100c4c4881f0216 0x1f4c1bc87b3033e 0xc0de82c100ce) (w 0x6642da41578002 0x23fc1cf8b2082c3 0x175c384870709a2 0x8ec1298aa709ee))) (q (q (w 0xe14194817f0942 0x26241d984030f22 0x5843f8881f033e 0x59417287f082cb) (w 0xca4146416182c2 0x207c0b08377031f 0x13245a841619152 0x68419f81c90802)) (q (w 0x2f41d887bb0332 0x168c0b088bd109e 0x207c3d9815710ca 0x4002883b1152) (w 0x22120abc0a10006 0x3d4076830303e6 0x42c4328af10596 0xeac4a381990fe2))))) (q (q (q (q (w 0x140ab885106e6 0x4454881f0f66 0x3d628180a10006 0x19c0678ba70fa5) (w 0x12f400082c1029e 0x1f4a0a7c1bd0866 0x1f4a0abc165034a 0x3de07b819f09b6)) (q (w 0x55c03c834f0189 0x219407b83b5117a 0x1441d881f029e 0x280413c40c58002) (w 0xc940d086f10f22 0x31442883730756 0x207c3d980f5082e 0xc00080051076))) (q (q (w 0x7a2062c5030142 0x100c2048a3304d2 0x1fc207ac373103e 0x3d607a810b0332) (w 0xc45480c50289 0x54155414f8002 0x9dc1dd84d102af 0x1f4c1bc89890806)) (q (w 0x12f440f80f7034a 0x7441d141618866 0x21941658af50b46 0x53c0b0885101ea) (w 0x31444f80a10f66 0x31600180011152 0x1e4417180cf17d1 0xd143b882a90d16)))) (q (q (q (w 0xde404983850bc6 0x25c3e9855f0922 0x2840de810700ce 0x664160810d0bf2) (w 0x1441d810b0fe2 0x43d980c511f2 0x148c44f40678006 0x224c45480670127)) (q (w 0x1882033c0010006 0x7cc169888500fa 0x25e2d182fd0602 0x124407ac5611259) (w 0xe6c4c185e30836 0x1c1c3b784af09e2 0x1be446586ff11fe 0x15842af82e8829f))) (q (q (w 0x5861cd85e30bc2 0x39426d81851429 0x25c11787d314ee 0xebc0b2c3ff051a) (w 0x11242258084830b 0x2160738b331602 0x2354388898302c1 0x2120e0c6eb0de2)) (q (w 0x12cc08484b901ae 0x764130414f829e 0x1e445f4808f01e2 0x15341a2854f0552) (w 0x12e435e855f0922 0x5843b586fb0212 0x134c590871d0e6a 0x8ec0e0814f09b2))))))) (q (q (q (q (q (q (w 0x5941c283ed0652 0x6143f88bd70fa6 0xb5c44988a9103e 0x1441d81bd0a06) (w 0x67c055414f8002 0xf9c1bb828c8157 0x235438483ca82c3 0x59625786eb11fe)) (q (w 0x2ac0b0814f0125 0x22a43d9806710ca 0x224c06288f90142 0x9aa033c0010006) (w 0x107c25c857d0182 0x1854465873b0966 0x1c24383870d11fe 0x2bc3e940ab89e2))) (q (q (w 0x2aa057c4d109b6 0xa2c53b80ab8942 0xaa4055414f8002 0x12cc3b285a88157) (w 0x2fa41a380cf0c1e 0x106c20f810d020e 0x115c432823b02ca 0x140c057881f075e)) (q (w 0x21920b0c3ff070a 0x12ca0b2c7f10216 0x2bd406781b50382 0x5843f8816515e2) (w 0x2bc1b983ff070a 0x68400080050a06 0x2bc0a780ab0f22 0x1441d8503046a)))) (q (q (q (w 0x2192055c3730002 0x24a057c10b1522 0x224c03388510156 0x23e405088a90f66) (w 0x19e0008003018a 0x105c26380510255 0x2ebc432407980f2 0x1b2c2c885bd0e46)) (q (w 0x153c37085d5089a 0x1cec5c6857f0abe 0x22a440f86f90dfa 0x41c43240ab8936) (w 0x12e42158057051a 0x6943e988a90156 0x1fc426984d909a2 0x137a02bc0030002))) (q (q (w 0x14640ac80610826 0x1564126825114ee 0x2192055c379045e 0x2ac02b810b051a) (w 0x1441d828b07da 0x13fc0d287d306f2 0x13444548079113e 0x10cc25e80f702ae)) (q (w 0x28406288f900ce 0x15e00180010f66 0x5643280150115 0x1e44047813d02b1) (w 0x175438385c717ca 0x8ec2ac87f11642 0x5419483af074e 0x134c02b83ff070a))))) (q (q (q (q (w 0x227c0ab84d109b2 0x6943e9837900f2 0x20ec40f87b301ee 0x447c80a1000a) (w 0x3140338433097a 0x3cc09340158006 0x40ab84db0fa6 0xfbc05787f080af)) (q (w 0x5442880570332 0x3140338433097a 0x43d988a90142 0x445740158006) (w 0x20ea00ac003002a 0x65411f4057800a 0x4d42e48a1a80cf 0x3fc0c487f114ee))) (q (q (w 0x1d82045c0df00f3 0x23fc38f84b312f2 0x22c21e40a192be 0xb5c0fd833307d2) (w 0x19c21e408b8222 0x1fc41d784050157 0xb5c199808b01fe 0xc00a811103f6)) (q (w 0x1bd431d82008117 0x1fc40cd89c30f22 0x37c03387d301fe 0x21941d7823e80cf) (w 0x22c03384030206 0x12033c003002a 0x19c41d8003115e 0xc2422040678006)))) (q (q (q (w 0xc03388510117 0xebc3f840af802a 0x2194062c0ff1522 0x2bc00a80030206) (w 0xc03388511152 0x1f4c24e885080cf 0x19c057c37306f2 0x239a033c0150006)) (q (w 0x11142af84430d7a 0x136426981170a9e 0x3f4037807309a2 0xc457889f0202) (w 0x1a037c49d01be 0x1e2d1830703e2 0x22a4449852300dd 0x22c00188f910a2))) (q (q (w 0x19e0338003002a 0x11041d7807907fd 0x2ac07f87d30fe2 0x5442880df093a) (w 0x2bc4220406f8006 0x2b542204073819e 0x1e63c8819b14ee 0xbb409a813901f1)) (q (w 0xea4166834d1102 0x6243f880790b92 0x1bc039811101fe 0x19e001801500ce) (w 0x1be001852b1075 0x22a403780af00cd 0x19e0018893002a 0x8043c8819b0209)))))) (q (q (q (q (q (w 0x207c44f80a10c6a 0x2362037c3b101be 0x1fc407d806f0aae 0x1102037c0bd01fe) (w 0x132c21840738696 0x19e000806680f3 0x18c26380c70481 0x15c15584d30936)) (q (w 0xc457885101be 0x19e0008067002a 0x40c43283090189 0x19c00a80031152) (w 0x68c3e940678002 0x1bc1a78379067e 0x207c457810310ca 0x22bc02b885101be))) (q (q (w 0xc47c88bd00e6 0x560008067002a 0xc00a800110ed 0x1e1dc80068007) (w 0x70c0ee862f0cf5 0x1a2c3b789c105be 0x12e438086ff0d2e 0x47430981a7010a)) (q (w 0xb040868391037a 0x2544034015820e 0x2c5c0aa8159026e 0x19e0218b0080af) (w 0x1a0c46588d50869 0xb041b882e3068e 0x8e2037c391020e 0x5442f40738356)))) (q (q (q (w 0x13842ea4015914a 0x6f437940858b8e 0x2561de86be8117 0x1bf447f8a011011) (w 0x203421484b90df2 0x41c0e28b33095a 0x22a055c2c1021a 0x2c942e9854f09a2)) (q (w 0x7fc4f6408b8b8a 0x105c36c897717a2 0x2f613d88a2815f 0x222a062c527112d) (w 0x153c0a680c78a4e 0x285207bc0c5164a 0x12cc37588d50422 0x6f4082c2e7034e))) (q (q (w 0x45e25986f50d16 0x3de07b80c70006 0x6c00b85270e29 0x5bc3f340118022) (w 0x19c25c40178a4e 0x13a400b86b11196 0x8742b2838515ba 0x11d42cd8003018a)) (q (w 0x82401d8ad8802f 0x1c040c6867113ea 0xa9c0de84b9138e 0x11d4063801b80ce) (w 0x37c07380d70022 0x6f406340678006 0x1bd41a7868b05ce 0x19e03384b301ee))))) (q (q (q (q (w 0x16144568a991649 0x1bc438881bd034e 0xc6c2dd40f78966 0x4e607b8898823b) (w 0x12cc37a868b0209 0x4f60de8898820b 0x4e60018139020a 0x4e41a7813d05cd)) (q (w 0x4e625986f50d16 0x1e2c040819d0249 0x2c9425d854f081e 0xc44688ad0f5a) (w 0x4762ce811c827b 0x4f606f80cf0279 0x543d684bb0239 0x4f400ac0df111a))) (q (q (w 0x8c209ec8990006 0x2ccc465870f0d9e 0xb7c0ef86830d12 0x47442f82c11322) (w 0xc44687ad0976 0x5360de834f01be 0x2cda0a7c2250239 0xf643f086b90302)) (q (w 0x8741478385078a 0xd3c0a784d71002 0x53409e414f8b32 0x138427180670272) (w 0xf143f4415789a2 0x16640a7821d0216 0x1b9c451828f054e 0x4f40ab880f145e)))) (q (q (q (w 0x138427180670272 0x2da09ec00309a2 0x5444c414f8946 0x138c0338139027a) (w 0x4e600184d109c2 0x175c3bc854f0179 0x10ec2b3828e817b 0x6f442e880f1146)) (q (w 0xe0417082e70582 0x171c033413d869e 0x1a2c09e85d3017a 0x31a033c4b30dea) (w 0x19e0018067022e 0x2f62e985c50189 0x153c4ba84ef09f9 0x3140abc5c50b9e))) (q (q (w 0x1cec00180bd069e 0x31c05e813d0d0e 0x12e4525810e817b 0x19a437c87370082) (w 0x136426982a70142 0x153c087c1bd0006 0x13bc4f141618bae 0x10c15389750d7a)) (q (w 0x106c26984b915f2 0x235439d8977096a 0x1a0c34386891196 0x6f40b0834f05ce) (w 0x2f406381618006 0x6ea033c13900ce 0x12cc07b86f5069e 0x171445640bd837a)))))))) (q (q (q (q (q (w 0x55c45640f78ba6 0xb9c343873b017a 0xc07b834f037a 0x1e9c02184b8817b) (w 0x1cd434588cb0ada 0x28742ae85770e82 0x98c14284ed078a 0xa3c2a7845108aa)) (q (w 0x174c2e7858b069e 0x228c15385c50b32 0xc05e889b101e 0x59639b857682af) (w 0x175c2a7810f022d 0x157c2a8410f8006 0xe2c1ca84fd0afa 0xa9c4ba83d909de))) (q (q (w 0x1a0c46a84d315f2 0x257c35986870e76 0xb9c34489770966 0xc087834f037a) (w 0x153c2de8382821f 0x226208bc5d70ba6 0x4e40338157021e 0x59c0b1815280cf)) (q (w 0x43e50e8add09da 0x640d881b31699 0x11c40878567051e 0x174c2e7858b08aa) (w 0x33c00b80c50b8a 0x19c402040178b36 0x1c940a9cb330033 0x157c00d8213101a)))) (q (q (q (w 0x35c07381170a82 0xc15381bd01be 0x157c60d857c82af 0x6e153801b0922) (w 0xf6402083910c91 0x12b43bd86b30cd2 0x55c1a7803f0036 0x31c0de82a7002e)) (q (w 0x35c07380df0006 0x8240c68ad8802f 0x1acc33483e10082 0x53425681638ef6) (w 0xa9c1a781bd01ae 0x3dc06f80e70006 0x3de09c8067002e 0x17a424380b91235))) (q (q (w 0x42c142810f0fd2 0x2174228845508e2 0x166408e85cf0b16 0x1b9c45184bb0b8a) (w 0x140406780f71116 0x2e609c8067002e 0x39c0ab834f02c5 0xa9c0de80df01ae)) (q (w 0xc00a84ad0006 0x19c00b80b91132 0x153c13d40158272 0xd3c1ab87d7164a) (w 0x1bd434581bd05ce 0xd5c0c383e0802f 0x1aec00b87cb054e 0x149c3e440178dea))))) (q (w 0x19e00180171386 0x6f408284d102c1 0x19c06380030173 0x134405e4067802a) (w 0xc00b84b30dee 0x1f2a00bc0030172 0xc0338017085a 0x17802a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,2072640),(2,16644382826),(3,5071174386037333283627667668852893),(4,220453289377796),(7,824248351939559476),(8,9187519000081872814152),(10,42540427931310086782961052935600381993),(11,42540427931310086782961006205081034772),(12,238047019171847),(13,21103543184258238592639232565005402116),(14,77078171414256114628714521),(17,3911038543786309754900),(21,131407076245671),(23,972878685320454277),(25,42041460300838040539006814173208412305),(26,9187455922190305001496),(27,819740904289386517),(31,571992890830921759),(32,162730472669191),(34,1116978479696379925),(35,549711874266461908909560070291),(36,113263121064073),(37,11342266433),(41,210015244542014),(43,42041865914367792177240710894931050616),(44,3911164642926474444825),(47,14942110420226847948804),(52,21762140573662811898560516),(53,4685950416419264077844),(55,21103644618590386483956825675750604806),(56,5030552625516973389041000359534712),(57,5071072874954111864430727431184541),(60,14832787602),(61,7382507537),(63,14905446628856175190060),(65,32039854985041848588976134),(66,1139540462795194525),(68,38387305937407402905411605),(69,5192928284428608588376957721681961),(70,15436529689),(73,1117019714670755940),(74,1148522919883980959),(75,41210753603660162154266581907375595640),(76,9445881522747994398879),(80,1032519373351361719088923877396),(83,96716463925149483609071637),(84,224307486367825),(85,314468809944129570969322168361),(86,3894695592613393962026910663016596),(87,15827783852333533143081),(88,631406246227570903356657623197),(90,6494006103054195196039),(95,9482747951359733211272),(97,1441256896803119152),(98,1144051210052943944),(99,1121523316109901896),(100,77380587633873822646468701),(101,136899667230748),(105,21103644618594618203985858791590756358),(108,193536998367264),(112,27447730180),(116,15717068780756244143063044),(119,55531511816224),(122,314470321581096006262918168620),(125,9408956492908697215096),(130,4685887361625629163540),(135,2854842515468065415177016859740487920745873548),(137,235852357902357),(139,77380587498732844852559920),(140,2150185499406134381288769466712068),(151,314468810239241444601131843590),(152,136899399024664),(157,136349643374647),(158,419270416474482931232578195555664833880084),(160,32039854985043496782700550),(161,314468808911066858046737137668),(162,1117019709234774088),(163,77380661164109754017374368),(165,547232367410423296172934414472),(167,62569327476830355533693064),(168,56826191963905616159858828),(169,15976722369219876126741),(173,136902687784984),(174,1135013217425604660),(175,1116971880478679089),(178,228705801437232),(180,136347495727176),(182,633902378470289156869186822297),(185,549711270910478344306996428942),(190,5192928284428498092626627888693407),(196,22541666254865),(199,8523265057949247439010),(212,22951895119),(214,633901771461422383023252086852),(227,1121523312083140648),(229,6174613574),(230,15436283959),(231,2064553),(234,810742502202318980),(235,1026915284316102788),(240,454900949182611476),(241,1324087980348203014),(242,136350784110657),(243,16912728089),(244,136350046027831),(245,136904566833176),(246,140200081907766),(250,623990696688986379089479933980),(251,1035923583082487942),(252,136900472537128),(254,9334881263145278742681),(255,1477220814515675143),(258,76470756885714495001133084),(259,9335119980315284979874),(261,62870599701049876713406600),(262,454903698095939604),(263,100066832744473),(266,7139670643421085623090189223444500),(267,486444291670482964),(268,76775866172376166591381652),(269,1067455377946484898),(270,9445881522749001294014),(271,3911128621274670211078),(275,11806208974138932330535),(276,348491518001475304880847076119080573583517),(281,193529482805321),(282,8412562077158187901096),(283,6678405983748827086872),(284,102266259734690),(286,136901412061238),(291,4605275403423801239675995776197698001194860548),(292,1116978477548445716),(298,631424684080359010320183992349),(299,55530236682269),(311,102762384340328391255310340),(313,1139511323186667673),(316,1477220814515675153),(317,12581165902558564524052),(318,1107986675685302447),(319,55531511873609),(321,12544812900799302303774),(323,121502813519945),(326,1040435979876753580),(327,1139514621251829917),(328,14831886409),(329,851279847053607069),(330,5050891970386986155480712762163221),(331,9408979025202096079020),(332,869298643609600157),(333,633883637574137181230851162269),(335,29139205857297),(336,7241134697313885695397507575062590),(337,616544919134493607743560417301),(338,5192923331458787757523917549543572),(341,6174613524),(342,7379562420678303719478),(344,3911128621276280823814),(349,105564995911824),(350,136904567365784),(356,1148518522441482393),(362,2693539909277646528532),(375,101167217795220),(379,14094442976987919564927),(380,1148522920622260386),(381,77078356174460521566142629),(382,104465954168998),(395,9076622340865188479135),(396,76775976591571348730748948),(398,6778749001),(401,9371648620262333161537),(410,614076294861681134167680811156),(413,23622852625),(416,1139514621721690274),(418,572017631184797744),(419,224851335888900),(420,69824290562116),(421,140200686051509),(429,628947895979257966596365500564),(432,633902378470018916152197423266),(436,9408668240540769550498),(440,454893802491117573),(452,14610298723676822274079),(461,210015244214303),(464,9408668240540568223906),(465,9076667380160534036652),(473,633883637721715641268445642897),(476,860288145685758111),(479,43984022118417),(480,2064632),(489,906265805156997944005959802933),(493,869296994543485073),(497,229254952984596),(498,631425893781140035533712720034),(504,74959267587872811111186552),(506,4685950431812427096089),(510,1333091880732368901),(518,113263121064070),(519,59379802447889),(520,1589806406616612896),(528,477902286077402023408285507729),(534,4362510365),(536,14631461010),(544,136351656640537),(551,1837526928123871308),(557,30225949715258441121996806),(563,314470321581096005162198482988),(564,1639370194458222636),(575,227057674608713),(580,71939277553794800009076881),(591,9408839379524223492253),(597,136901949841589),(600,1531279404817784852),(603,633883637574105654933947916441),(608,841898362542431637697884356661),(610,136904567078966),(611,40136737980424),(614,139652943691931),(619,981897982156128310),(636,3984857043629741932592),(638,1657384041869484073),(640,15436906723),(643,175926223028241),(645,195720251220036),(646,1148524020133937305),(666,4362584081),(680,32947139749155317058322478),(685,1148518522441425049),(689,1648386740299874350),(692,349852647469084756942318556027249721770129),(694,11363487112520941248532),(696,76471236537145840095379486),(700,68623971410881299545259902030397480966),(701,1914090322020401200),(709,9445872513899271258316),(714,1153060609606516829),(724,123324527485179921810645054),(728,1603336999258103813),(731,1603336999258365988),(732,30527590802285351592599560),(749,626473226154834526316784754836),(757,193519415459869),(773,216055242866692),(775,6174588948),(776,1751958533056086060),(777,222652312633348),(778,27985150020),(781,21542699028),(785,631425893006340754539904475289),(786,3350793),(790,1992383481144800231428),(795,3449113),(796,14508622630536774728974344),(797,3547417),(798,126458468614348),(804,1992487067235167412230),(822,3481897),(824,3547433),(830,1842030525603495980),(832,1148557009912266936),(834,9445881521099197178046),(837,3547445),(838,2548009),(843,3547447),(844,1824016129241759820),(861,3547457),(862,32039854985043498058178566),(867,14905446628856040955950),(874,3449161),(875,2695238),(876,3514697),(884,9408965504507206557855),(886,1535763211088166944),(893,3449175),(895,3514711),(903,3514721),(904,3481957),(906,900800198816596040),(908,138548264091780),(909,1143994578694602878),(911,3416421),(913,8523224525002509770911),(916,725166961448943632),(917,4021840617514677665836),(921,1652879341253935148),(925,3481969),(926,633901169285962898889598427296),(930,126453636186244),(935,3449209),(940,725163654659670032),(941,572024228254588959),(956,1148557009912176828),(957,15385039458423552778281),(967,6198831172421740118044),(995,68915560935102388437680265),(1010,711649014467035166),(1023,15385733114483678085188),(1027,1117012568181407864),(1030,224307486367822),(1032,71637267518359673010102420),(1034,633901773084911518938060529812),(1035,11363649242107861958661),(1038,454914145268604936),(1086,1144039663100477509),(1090,1116972980930379896),(1091,4624934140076169162931527503552660),(1092,180324806459400),(1124,869294245831483545),(1125,3383639),(1127,3383607),(1130,3383679),(1132,1153061709319864508),(1133,8707854093673433071668),(1138,12544812889798481444884),(1140,9408965508355497320607),(1142,141304358969408),(1147,1720444884831707191),(1148,141295700869184),(1149,1148519072331514015),(1150,1148519072331612319),(1151,3416405),(1153,684613120769458200),(1157,2892097),(1158,21542600736),(1159,2951771819858194726944),(1162,1153060607526084765),(1169,8191070527389791625358),(1171,3137905),(1172,1603349094087557156),(1174,32039854985043497118449708),(1176,846777897163399315),(1182,1153058408301519029),(1184,1148522370933645490),(1189,27984953364),(1190,9445872513898734067869),(1192,1441256888481480736),(1195,1589806406750830624),(1196,14905541226988472623148),(1199,3416373),(1204,306273915075067924),(1207,454917442997878804),(1208,9334881264245931221140),(1210,30527775292244086355132436),(1213,9445881522749001416894),(1219,1148554808674230456),(1221,1121498015665127448),(1222,11437553318590417354790),(1223,2793769),(1224,30527775292244086959185958),(1226,9371842310234642309262),(1228,572024227583500343),(1229,1441221704109391903),(1230,414375151082700808),(1232,9445881522749001547998),(1233,1333157302144147492),(1234,1387141674270367780),(1238,1396149973036736550),(1241,9224412492627606724791),(1242,28790456400),(1245,10920927384338698674214),(1247,9334881264245931221125),(1249,22817447965),(1250,414366904007229472),(1251,6174588960),(1255,2695465),(1258,186923755470921),(1261,186933889433620),(1264,1026930678417629238),(1266,846777897297813668),(1267,2150079035656061487387155575750660),(1272,486439342659993632),(1273,1855538577183154246),(1274,10920927390936103985190),(1277,1121500773102272665),(1278,828761849185280148),(1280,3481929),(1288,9445881522747390484639),(1290,6174277652),(1291,50581897158676),(1292,50581897388057),(1294,9445881522749001547966),(1295,176477790928928),(1297,16912711773),(1301,7969822189595405721735),(1302,7969898764533369086097),(1308,3137893),(1312,224307486343249),(1317,24696938544),(1318,210015244632155),(1320,631419243840446821342454792354),(1321,633897540553135672388972970128),(1322,186923755315220),(1325,1062975421308764229),(1329,226506777952304),(1333,9076838540031285583911),(1334,9408979012556504359090),(1342,9150400307211321409636),(1349,77380661434325732129390767),(1360,138548129177641),(1361,22951878729),(1367,16912924830),(1369,138553767559237),(1370,9076667380160534036639),(1372,23623065632),(1375,62871780364728738858016908),(1376,32038784983802034472189980),(1384,945892580172107037657658671148),(1388,21761550277852453192908804),(1393,247726568686919684),(1395,76776124449311196661997694),(1396,195720251220004),(1398,1261030437799796741),(1401,202315508604967),(1404,25636626539),(1408,2878016373705731522564),(1409,14094897809210108141600),(1411,10920927381589449711621),(1417,14905446628855839596585),(1418,360328106927718408),(1419,9335169515514481582200),(1421,75264044833085625088704680),(1424,124826276825636228139827244),(1425,21542699040),(1426,1148557009912430780),(1429,103366442524835),(1430,360305564053569544),(1433,224853684822022),(1434,9335178522162772680869),(1436,77380587633837538762530870),(1440,1837526927318188052),(1441,162179173105668),(1442,23622852637),(1443,9150292209824074612856),(1447,1441187619047604249),(1454,4362313748),(1458,1387207095547764772),(1463,77380661164111953577377951),(1465,43984827621405),(1466,193519415730207),(1467,9187302805307445731481),(1468,6789122481387425898629),(1469,6678478045741919027240),(1471,1148557009912316094),(1476,572017630715035696),(1477,306277763567206420),(1478,202317522083888),(1482,6107168788),(1485,66498889919009148548358277),(1486,9187325324955051303060),(1490,1873523836016951304),(1492,9187451432340278157460),(1494,16712130686),(1496,1387141674270367764),(1500,1657385141381111849),(1501,572017631184797728),(1502,7969898764533436194951),(1506,1387207095547764756),(1510,1787958741967364102),(1511,1148518522240155807),(1512,180325209153604),(1515,3557023773),(1520,981897982155882520),(1523,6789217068525815013509),(1527,11363649242107862130708),(1530,1107986125795221657),(1533,1918587497650908610564),(1538,23623073865),(1541,10920927384338698674184),(1542,414366903872913440),(1549,24763924560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5400b80e50195 0x2842a78164802b 0x540fc40178bae 0x19e29388ac802b) (w 0xa32050c5f7112e 0x28e457440b98772 0x6f41fa80bd95f2 0x476001889901ef)) (q (w 0x47429380f71115 0x43403740f78006 0x1be0de810509b2 0x14d403d839508cd) (w 0x15f42af86bc80f7 0x19b439d84b90082 0x47634186871196 0xe5c1aa8b210d61))) (q (q (w 0x47209cc03f1336 0xa9c4ba82e709de 0x16cc515411d837a 0x56407880eb0e2a) (w 0xc6c0c880b9011e 0x1ea442d87e70f0e 0xd4403d85271016 0x134408e834f06aa)) (q (w 0x1364269813900de 0xa9c0de80bd020a 0x1d1203dc00301ee 0x49c0178bbd01d6) (w 0x644446831b0976 0x1ec3d687eb10be 0x1364269806f0272 0xa9c0de8105017a)))) (q (q (q (w 0x2262037c00301ee 0x1be037807b818e 0x107c583898f0969 0x1be03780a0818f) (w 0x1bc001842d0195 0x1a344d6406f802a 0x3de1c681dd13ea 0x26444af86b3044d)) (q (w 0x43430986c705be 0x3dc16081bd054e 0xc06b80e7029b 0x58606f864882af) (w 0x1dc2020c6690081 0x158423340198032 0x160400c85dd02c7 0x1dec287835506a2))) (q (q (w 0x4e40b080410e3e 0xa9c25684d909a6 0x35c0de80bd029a 0x39c00d801981ce) (w 0xc00dc0df01ae 0x5403780a100f6 0x1724103401583f2 0x13a40158a1c8083)) (q (w 0x28441e188fb0a42 0x1ca015c5990636 0x1be2ea85590772 0x173a039c5c50451) (w 0x223203dc55709c6 0x2f629680a18a42 0xa9c1ef8aed0285 0x520a1c63b0d76))))) (q (q (q (q (w 0x11a42bd4015817a 0x28543938a410e1a 0x184433e8215172a 0xd441aa839507a2) (w 0x157c5a040bd8006 0xd5405e83d10cfa 0x2f600183950716 0x212a0b0c5b3024d)) (q (w 0x2a20b2c8470a4e 0x2bb427a84f701c2 0x1ad435c86370e1e 0x5600a81648153) (w 0x38408b855f1019 0xd3c50a80c709a2 0xa9c0c580a907c2 0x90c10441178006))) (q (q (w 0xf7c1f0861312b2 0x1ae43378101022a 0x62c08980d101ba 0x2cb2068c003054e) (w 0x12ca06ec18b00c6 0x1a2c47f813d0b2a 0x1a22089c7410e6e 0x173c09e84d1136a)) (q (w 0x44c2bf854f164a 0x83445187cb0b8a 0xc24d8b73054e 0x10cc29c41138a42) (w 0x217c1a78bb0822b 0x1fac2e2802b0ba6 0x12cc5ba84d1115a 0x1cfc34588ff0e1e)))) (q (q (q (w 0x4f600187410e6e 0xf1448781810fd5 0x28741a7828f070a 0x22b43e68813164a) (w 0x15f42a7855d175a 0x44c08a813d0afe 0xa9c5b980dd0262 0x44e001820d0936)) (q (w 0x2bcc02a8b4303c5 0x19bc39f89f50412 0x22dc0de8157015e 0x126c06b80e71146) (w 0xac2057c003054e 0x7fc5e884f11496 0x1dec36987090e6e 0x126c20b808b069e))) (q (q (w 0xa3a045c003054e 0x59640a813d8132 0x2dd40ba84d10fd2 0x59e40784f709e2) (w 0x157459280c31439 0x15fc2be80c38a9e 0x1c4c38686bb0e76 0x2bc04587cb02ce)) (q (w 0xa9c24d80e5019e 0x22e290859b0006 0xd3c2084167822a 0x1fac039818116ea) (w 0x15fa015c8130056 0x174c2a784d11836 0x18f2039c5c5164a 0xf145bf821d09ce)))))) (q (q (q (q (q (w 0x42c3f58073051e 0x171403d802b10be 0x2eb445687cd1026 0x22c0b385030262) (w 0x37c072849b054e 0xb52015c0030226 0x4f42e940738316 0x13c45ba84d10fba)) (q (w 0x1302045c5c50ff2 0x1c2447f849b082e 0x20ca089c70b0daa 0x22c089813d8a42) (w 0x126c5b987bf106e 0xac41f88350006 0x174c02085d68057 0x126c06e4041851e))) (q (q (w 0x59e29087ab0117 0x21744fd868b1789 0x13f405583850e82 0x174c2a7834f09f2) (w 0x226c268849b0b9e 0x83400182ab054e 0x1cec2a784fc82df 0xbdc147876d0bae)) (q (w 0x6162c8831b0e46 0xd14083855f0105 0x21741c88023021a 0x4e43f4816f030a) (w 0xa9c26884d909a6 0x226c40782ab0936 0x14843e5820d0006 0xc216820d02ce)))) (q (q (q (w 0x126c06e87ac8107 0x11fc2b6892c82cf 0x1cd41c5816f8d16 0xd3c27e84f90e82) (w 0xa9c2e785d30a9e 0x41c20c8612830b 0x2ac011810d0d8e 0x6142c88b7710be)) (q (w 0x10409c82630fd6 0x136426988a51026 0xaac24d82a709a2 0xc106889902ce) (w 0xc21680830f9a 0x7c418b40838056 0x6600c831c82cf 0x12bc2bc82c10c91))) (q (q (w 0x10ac35d88ff1336 0x72c38987090e0e 0x7fa0cac0df180a 0x113c599842b0dae) (w 0x12b426c84d30692 0x6444d8199832a 0x11fc4f941a3854e 0xa0d2c429091e)) (q (w 0xac04185210346 0xa9c45281988347 0x20c01581a30006 0x13dc08988328107) (w 0x20dc24d818b0a42 0x66600180830f3e 0x34c345881700c9 0x203401c86f50c4a))))) (q (q (q (q (w 0x69426384b50676 0xaac26984170226 0x44441b813d0073 0xc01580830332) (w 0xa52032c083106a 0x20c0328835106e 0x1484456402b8056 0x20e2fb831880cb)) (q (w 0x134c0ff8bd10281 0x13c4069c4ad09b2 0x1ce439f86d50e1e 0x148405741138936) (w 0x20e2fb8083115a 0x1cd41c5839502dd 0x2be5c683450e82 0x4c624d80dd0261))) (q (q (w 0x2be24d82a7015d 0x506395895909f1 0x217418d80b90476 0x157c34c86c70156) (w 0x4e43f480af0ac2 0x126c153889b101e 0xaac26c84d30262 0x2be20b7c003041a)) (q (w 0x2e34057873511aa 0x14840b740af854e 0x50634c814082df 0x1a1c17e866d1345) (w 0x8ec0db856d0772 0x1fac42f831b0282 0x1b1c055816f1026 0x15842af81390d32)))) (q (q (q (w 0x134c09880af0a82 0xa9c24d82ab09b2 0x24b2057c20d0006 0x11fc2b68415149a) (w 0xe54345894b11aa 0x1d0439b87350716 0x4c6153857d068a 0xee411c82d113f5)) (q (w 0x2be05780828273 0x113c36d81b702a5 0x134c069855f0e56 0x6545dc857f09b2) (w 0x6424d82a70226 0x249c52540198006 0xc153801915f2 0x11fc2af8a628033))) (q (q (w 0x6405740d3891e 0x20d2041c02b0106 0xe441980af8a42 0x20fc001883700d6) (w 0xa8c041802b0bee 0x17dc0418837107e 0x30c27e402b8056 0x1bc435d873b1772)) (q (w 0x16642fb82a70dea 0x1ae28188e48073 0x126c01c852111c9 0x20a442a884b0006) (w 0x43a041c0150056 0x1154238828f0ace 0x174c2c587c108a2 0x275426884db11b6))))))) (q (q (q (q (q (q (w 0x1ff401c85211092 0x21542cc85f70b8a 0x33c001884b0936 0x5401588290106) (w 0x154c4ac8ad08107 0x1c245c684fd0ac2 0x23fc34c88d50e76 0x136426986eb0de2)) (q (w 0x34c426831d00d6 0x2122035c49b054e 0xc03580c38a42 0x262c05c406b9096) (w 0x2dd2087c7fd1082 0x1b42089c99b1216 0x1444ac88891642 0x262c08781230476))) (q (q (w 0x2222087c7a1109a 0x840a0c3fd139e 0x1a640c8810f15c6 0x136c26c84d30f82) (w 0x34c4268417063a 0x44c3ef87a1019e 0x34406182a70936 0x212c001884d00d6)) (q (w 0x30e33883fc80d7 0x10fc10f86db17f6 0x20a087c417103a 0x54015882900d6) (w 0xd5c0c386ec8057 0x7402c406b9386 0xcdc457810310ca 0x7642883cf0222)))) (q (q (q (w 0x201c07d856511d1 0x1662e284e109c6 0x11ac04d80a30951 0x10bc0f98447009e) (w 0x20445a3811f0242 0x153c13d84b50826 0x25c2ea8191113e 0x24410540838322)) (q (w 0x3ec3c88081094a 0xa3c4ba86e9031a 0x6442e2881f069e 0xf0c02c8082812f) (w 0x41c0a640838b8a 0x25c041886506e2 0x22bc44f801d0f66 0xa9c03587d31126))) (q (q (w 0xac00188511076 0x7601588930a46 0x1adc1ef83930429 0x604337866d0e1e) (w 0x2f341c4408386a2 0x107c56c40978726 0x23fc17184b5058a 0x14d41ef86b312be)) (q (w 0x26c1c780968137 0x20c4fa82090076 0x6f44ba835501fe 0x1fc40498181054e) (w 0x20ec44988af003a 0x76015800310a2 0x138c252809108e5 0x22a2041c5570846))))) (q (q (q (q (w 0xac45e802b003a 0x1642e285da803b 0x2f3c4af8b648137 0xa3c1f081f10d66) (w 0x207c0c8809b069e 0xee01d80968147 0xf7c4fa820906aa 0xa9c35d867107c2)) (q (w 0x4245994097837a 0x1c4c5ba8ab91482 0x22bc05187f1012e 0x37c3d980cf054e) (w 0x140c00180e50fa6 0x2da04bc865037a 0x2740a480fb094a 0x59414785690dd2))) (q (q (w 0x1fc404080590136 0x5d40c681810f22 0x140c0ab8865012e 0x22f42e2881f115e) (w 0x1f4c06f87b3019e 0x20ec049800301ca 0xf82051c02b10a2 0xd3c250818d121a)) (q (w 0x155c04185d50f22 0x171427480fb162e 0x224c05188a88213 0x5a00ec02b003a) (w 0xd3c1aa835102c6 0x134426c84d3023a 0xc15381bd020a 0x180c44988af0126)))) (q (q (q (w 0x22a400183cf0bb2 0xac00e88511076 0x5c00d8144802f 0xc428801d1076) (w 0x5e01588a90056 0x106416c82470c65 0x46c5ca842909b2 0x1cc50c84c70c72)) (q (w 0x83415380630316 0x1fc200dc00306a2 0x134402c8a150302 0x1bc07d86e8803b) (w 0x1cfc3878b750fe2 0x17542a7855709fa 0x74031c5c5103e 0x14d43c8401d8006))) (q (q (w 0x2d1c363806d071a 0x41c093812b0c26 0x22bc011810d0832 0x1fc40c88433097a) (w 0xcc41ab87d30216 0x6c3d9801d10ca 0x227c45783cf0936 0x22f400b883b041a)) (q (w 0xc1ab87d3069e 0x296a00dc02b10a2 0xafc0058b8b03aa 0x17342418307081a) (w 0x7c42fa8a1d0a3e 0xe0414782f90ace 0x1714219881f003a 0x83444f84ff0b3e)))))) (q (q (q (q (q (w 0x1ac3e980170936 0xc428883b054e 0x2a8c1e9401d8056 0x1064083860b0e5e) (w 0x1cec5c68023021a 0x1a0c34388cf1196 0x7443282c105c2 0xc1538851115e)) (q (w 0xac45e883b002e 0x6e01588a90036 0x136426980f51711 0xd5406982ab017a) (w 0x59a00ec00306a2 0x7400d40238b46 0x20ec10688af054e 0xac00b800310a2))) (q (q (w 0x3342678430803b 0x6142c8802280d7 0x1fc443280410ac2 0x1f4c26884d909a6) (w 0xfc05586030262 0xf3c216849b0556 0x83444f881f115e 0xd3201fc0030bb2)) (q (w 0x10616889b300d6 0x5c00d801d007d 0x22a401588511076 0x64404d401b8056) (w 0xc0c08096803b 0x33c281801d0fe2 0x3943e980df0f66 0x126c031401d85ea)))) (q (q (q (w 0xec104403f80b2 0x1aec33883df0406 0x126c0c08b750e26 0x227c01f87f1054e) (w 0x1f4c45782f5003a 0xd5416e834f01ca 0x644093401d8006 0x10cc25e810b0fe2)) (q (w 0x37c3d980cf002e 0x214400d80e50fa6 0xf3c015833110ca 0x20ec00e803b8006) (w 0x6c42888bd002e 0x7601588a90056 0x20ea031c06d1109 0x6c00b801d0032))) (q (q (w 0x2dd200ec02b10a2 0x1fc424d81810822 0xaea01fc2a7007e 0x1340928289033a) (w 0x120c2068049097a 0x159c0f885f514a2 0xe041b6828f05f2 0x13fc01f859f0b8a)) (q (w 0x20ec40f83cf0a76 0x1ecc06784330006 0xec07287d301be 0x5c00d801d117a) (w 0xac454802b10a2 0xee14980b0803b 0xd6a01fc53f0aa1 0x164417b404985de))))) (q (q (q (q (w 0x1ae17780ac809b 0x116a039c37f1261 0x3ac023403d807a 0x24e57c85a8808f) (w 0xc0a037c28f00dd 0xf9438d809783e6 0x1cc4df82cb0b36 0x1484187837f1656)) (q (w 0x14841f280c48137 0x28c293880a8147 0xf9419188a28147 0xf5a055c30f1656) (w 0x1bd43fa86bb02ee 0xbfc25a8723070a 0x1f5c573887d0682 0x2b61a782cb104e))) (q (q (w 0xa9c05681ed07c9 0xc3c17a859b0156 0x26e29084330136 0x20fc3fc852107c9) (w 0xac00180a30136 0x28e50b80028137 0x15943cc84e91341 0x28c3d180110216)) (q (w 0x1de426885f70b36 0x17141bf8915129a 0xf7a008c3270bee 0x285c3cb81870c36) (w 0x13244bd8385054e 0x1de42e984d109ca 0x2ae2fb85c50006 0x2004056c0990681)))) (q (q (q (w 0x2c607f81030fc2 0x42c1a080990f31 0x2ac05887a30f3a 0x166c19380110157) (w 0xbec59240118bee 0x2542058c37f03fa 0x2d743e440bd8d76 0x149c25f80b1019b)) (q (w 0x31400180110d02 0x4b2008c1c70a42 0x6b407980c58b66 0x42c02887590fae) (w 0xc9c444827904ae 0x1bc450081030f6e 0x10cc451887d096a 0x148400188690022))) (q (q (w 0x12c424d803881eb 0x253426880a30f56 0x28e2fb85c50006 0x28c2fb859b0155) (w 0xf3c156885c8147 0x1fa40568b248157 0x136c4f8810b0a9e 0x295440787cb04aa)) (q (w 0xa9c2fb849b0072 0xc9c05880ab0006 0x148421980030146 0x1efa051c01101ea) (w 0x1e7c19381ad04ae 0x17dc00184170206 0x28c415883f027a 0x46015809b0022)))))))) (q (q (q (q (q (q (q (w 0x2c9204dc2f503d9 0xf941b082f90ab2 0xc3c2fb83010136 0x22b404dc2cb0b3a) (w 0x2852051c0110056 0x1714001818b1672 0x25343cb40ad8bee 0x1e8a07ac4d109b6)) (q (w 0x1e7a056c1cd015a 0x22b2082c82b0206 0xac00880a3015a 0x136c4a687c8815b) (w 0x61c606411d89a2 0xd3c1bf82a70f92 0xd408e853902da 0x44419386810976))) (q (q (w 0x17dc2e28003015a 0x2b60158011115a 0xf8435c870f0bd5 0xd3c1bf87cd030e) (w 0x4540b682a70936 0x23400185f70f5a 0x28c0568835115a 0x2c02008c02b0022)) (q (w 0x2bb425c84f708ee 0x1dbc31d86fb0e1e 0x2c6a046c7710ed6 0x285429084d1166a) (w 0xd044f2808d009a 0x3f413e8303035e 0x1674187818b0202 0x8da051c0030596)))) (q (q (q (w 0x2d743cb8971012e 0x25e165859d061e 0x2b61398b5d0195 0x4400180a3012e) (w 0x23402640a38056 0x96404284310b2e 0x27940c585011636 0x4c07c81af0682)) (q (w 0xc1e780490222 0xc0c0fb800b0bb2 0x1674187827d0596 0x7441dc87ea8017) (w 0x6bc1a089e50016 0x3f413e83030956 0x167418780ff0202 0x2b43d6400b8596))) (q (q (w 0xac051800b0006 0x2d743e1400b8022 0x216081823c8027 0x1f92046cb5d0f99) (w 0x49c03e80750322 0x3cc039810b0252 0x2343d683270976 0x28b43c540758006)) (q (w 0x1fac29a83270976 0x1d203ec3910f5a 0x2c042823d0a4e 0x1b438a40758056) (w 0x1e1c0918077011b 0x14d407980730322 0x1f9c1938391019a 0x2143d480030216))))) (q (q (q (q (w 0xac008800b047a 0x7cc5bd400b80ea 0xc0c5ae88350f7e 0xc3c2ce82cb0092) (w 0xc10785d9079e 0x2165ae820480eb 0x1f7429a8a2d0ef9 0xc9c04283910216)) (q (w 0x20c403a879f006a 0xac16b80030016 0x22c001400b8022 0x1341a085d4806b) (w 0x134427e8b770a9e 0x266c24d87bd0f72 0x9cc1658257063a 0x235439d8003054e))) (q (q (w 0x1bd437586f10d76 0xc01a809714aa 0x1aec4a889fa809b 0xa9c0c38b450e26) (w 0x25c139804d0f96 0x14e41658003006a 0x1c4a026c5210866 0x8cc4fd8187017a)) (q (w 0x1eb413982a70f9a 0xb5c4c582cb009a 0x221a026c003006a 0x3cc290885d0522) (w 0x1d642f837f0ae2 0x126c15381130026 0x262c001804d0f46 0xd1a009c03505ae)))) (q (q (q (w 0x131c026c80d00b6 0x1eac04bc417063a 0x34c086810703d6 0x1742051c7af054e) (w 0xc42d981d704b2 0x14d43ac81270246 0x2e742c880030722 0x4fc1bf80f303fa)) (q (w 0xc05183270216 0x2d12018c0350026 0x2b63e5818712ae 0x4340838541012e) (w 0xa9c06983911712 0x16fc01f8216817b 0x178c2f085610b02 0xfe52a86eb11aa))) (q (q (w 0xc00980310179 0x41c04b40318a42 0x34c4528899021a 0x1b43a24097854e) (w 0x7f4039812303a6 0x61c4ab407381e6 0x65c03987cd0466 0xe4429a87eb0f16)) (q (w 0x1ce00182a70216 0x28c1938031012e 0x4e0018013006a 0x16c44b781dd0231) (w 0x160c2c085c1131a 0x10a42e0803e8063 0x232c46a84b90bc2 0x1c2201aca550dd6)))))) (q (q (q (q (q (w 0x148427b883307c6 0x126c042879f0316 0x20d400982d70006 0xd4419403f8026) (w 0xfc1c880130a42 0x2c00988350006 0x12a005c02b0022 0xc0058533111e)) (q (w 0x4e285804a8023 0x4a01ac89b0095 0x105c52a86f10e22 0x46008800b0006) (w 0xc008852f0069 0x22bc0f2400b8016 0x6c008c00b0006 0x16242c883068027))) (q (q (w 0x424041815e8037 0x50c389403581f6 0xfe0c58b4506b2 0x9d400d80c91429) (w 0x4cc09a80710472 0x201c251809f02d6 0x24540c9881f0106 0x6c04588928037)) (q (w 0xfc3e98ac10476 0x227c1c28339072a 0x45c1ef83e10f22 0x180c15381890152) (w 0x3fc08087f101fa 0xf3c45787b30316 0x22f4432801305ae 0x92200dc0030016)))) (q (q (q (w 0xc005801304e6 0x6c0f2883a807f 0x219400188af007e 0x2c09d801b8016) (w 0x1c4401888f6807f 0x1bc420f869711aa 0x11d458086f50dd6 0x134458b860f0966)) (q (w 0x1ca4079837f102a 0x14d4083810d0fa6 0x4c457860316ba 0x140c01f84330722) (w 0xc1e7810b0fe2 0x20ec005801b117a 0xc45781e50016 0x148c45440318016))) (q (q (w 0xc60058031113e 0x2e6c092813300c5 0x1344079837f02aa 0x4c5ae82ab0fa6) (w 0x14d43c88197097a 0x42c3f8803f0722 0xc01888930036 0xd7a00dc00b117a)) (q (w 0x1f4c350803b0476 0x22a426d80090046 0xb5c40f8a15018e 0x21942ad87b30596) (w 0xd414088e88013 0x134426d87d300de 0x227c50a85c5103e 0x2d3c1f083390012))))) (q (q (q (q (w 0x2f3c15388af0152 0x156c3d9818b0596 0x2c00d88650026 0x1ecc07e81010006) (w 0x2194009883b0ab6 0x29b2004c01b0016 0x7cc2ea850100f2 0xbac44281d104b2)) (q (w 0x1ac1a08be701da 0xb245fa83691282 0x3fc3d9830d04e6 0xb2c2d080090fe2) (w 0xf3c005881f10ca 0x6c2e280130006 0x13a42b284888013 0x12e43118b17084e))) (q (q (w 0x232c45487d30f22 0x28543758187031a 0x6c009800b0966 0x1f4a011c0030a06) (w 0x8c26884db0c46 0x140c00d80130016 0x2941e281728047 0x4dc2ac88070076)) (q (w 0x175424f804708e2 0x64401a815902aa 0x136c3e980f306fe 0xc62e2881f09a2) (w 0x27c251814b1245 0xfe0408191162e 0x42c3f8802302d1 0x224c00481030f66)))) (q (q (q (w 0x8d410d40098016 0x2a2c1b082eb11b2 0x440044023861a 0x95c53e89e48013) (w 0x2fd41b487d30682 0x168440f830d04e6 0x4406e87b28023 0x4c001800b0936)) (q (w 0x158a008c0090036 0xe1c1c684290e66 0x12e45c684fd0496 0x232c39d83e107be) (w 0x1c4c383870d0d76 0x11e24d82a709ee 0x24405980fb1245 0x1dc44281510266))) (q (q (w 0xdfc079812500da 0x61c0c687d30f22 0x12f4023806382ea 0xc21985d9115e) (w 0x40c3d9810b0fe2 0x2c008886500d7 0x26004801b0026 0x3bc3e984d10c45)) (q (w 0x20ea008c50304ae 0x22bc0f2800b0012 0x8a004c0030016 0xc3c10c400b8596) (w 0x24067800f0b3a 0x3e219801505ae 0x21a443080d11055 0x3c0ad80138206))))))) (q (q (q (q (q (q (w 0xc3c02440158012 0xc1e780cf0b3a 0x43c02d80e88037 0x34c29087ab04ae) (w 0x304086849b054e 0x1e7c3db87a30f5a 0xc00987af0f52 0x54015801b05ae)) (q (w 0x42c03e40138012 0x149c033885f0222 0x3c009802b0006 0x27d402f86c6801f) (w 0xf3c024401581ee 0xc6c067859d0006 0x6e00980090056 0x16c44384d11039))) (q (q (w 0x1f5c5fd837f0322 0x44406788a304ae 0x20fc24d82d70006 0x17e0c380468047) (w 0x4343fa80650045 0x225c43483270216 0x1d6c15089288047 0x134c26c81b5072e)) (q (w 0xc7424d81fd00ea 0x218442e89e1055a 0xc19383cf10b6 0xdfc498808c80cb) (w 0x2fec0658123003e 0x14d409787870e52 0x33c44787e71116 0x42c19382d70222)))) (q (q (q (w 0xc1c8810d0182 0x134424d899c80cf 0x16440eb82590baa 0x2e7400f841900b6) (w 0x4fc1bf81fd17f6 0xc9c16b8111019e 0x16c5fd406f821a 0xa9c24d8257021e)) (q (w 0xd140698541015a 0x444037849b054e 0xc1c8810d05ae 0xca02dc06500ce) (w 0x1efc3be803386fe 0x95c3c7853509a2 0x20cc0858391063a 0x33c02d88311056))) (q (q (w 0x1484039405b8006 0x2bc19384c50142 0xf7a011c02300b6 0x6c011405b814e) (w 0x24009800f0056 0x2406887b2801f 0x5a009c83b115e 0x20ec00488510032)) (q (w 0xe6c58983dc802f 0x10c3168613072e 0x1c1c4e386bb11aa 0x61c26d834f0e26) (w 0xbb407180d5168a 0xc3413982cb0fa6 0x22bc00480cf05ea 0x19a200cc1110006))))) (q (q (q (q (w 0x107c1fe84d10c2a 0x65c3e98bfb0066 0xa9c29a87910112 0x22bc00480cf113e) (w 0xe4408682d70222 0x64432810b0fe2 0x20ec45e8013002e 0x16a00dc00f0006)) (q (w 0x271435d83531626 0x61c26d86130e26 0xfc2011c0e3168a 0x9d44ca816b009e) (w 0x2ec04782b704ee 0x201c04f84a3016e 0xae0c880810106 0x1e4401581411125))) (q (q (w 0x180c1538535122a 0x2fec00f80290042 0x1fc400d80230fa6 0xe4408580c1021a) (w 0x5c16b801910ca 0xc1e780130222 0x3c457883b117a 0x36c3de400f8012)) (q (w 0x64c55f40138f3a 0x8742458781078e 0x62c15389f1081e 0x97c1f287a309ae) (w 0x8ac116822f04a6 0x1de414b84d10a9e 0xdfc48a894d11b2 0x17dc2cc83cf0b8a)))) (q (q (q (w 0xdc00983e4802f 0x1ffc5d24017802e 0xa40138021054e 0x4fc1bf800315c6) (w 0x66001801705ae 0x13944f884c31481 0x23643bc85d30a9e 0x1eb200dc5f70b8a)) (q (w 0xd1c00d83410132 0x1e640718187054e 0x4343d780f50f2e 0x171406081030216) (w 0x6400985f70006 0xf7a009c003002e 0xa9c10e83851646 0x1ec48a859909ae))) (q (q (w 0x17dc2e2894d09a2 0xdc04d87a30316 0x176400e80030012 0x1e64274817c802f) (w 0x40c3ce8be10216 0x16642e2891500f6 0x11c48140198bee 0x40c3d78797030e)) (q (w 0x140c04d80170032 0x7400180090026 0x8d2009c00f0bb2 0xd1c00d401786d6) (w 0x26407181870682 0x4743f387c9054e 0x662fb85c5111e 0x8e446c825905e5)))))) (q (q (q (q (q (w 0xa0a00dc2ef0682 0x126c01c87b909b6 0x304085810d0032 0xc05580cf05de) (w 0x2c429c801b0132 0xbbc2fb800b002e 0xc9c34084bb019e 0x229402f87cc8033)) (q (w 0x217c44680030bb2 0xa94290837f06c2 0x1a0417784bb0032 0x240678013064e) (w 0x3c2fb85d9003a 0x7404d81048027 0x66009800f0bb2 0x42c3ee80990a71))) (q (q (w 0x2c00b882b0036 0x1a0425d80af0ff2 0x17dc0098019064e 0x176400e8009019e) (w 0x2cd4003400b801e 0x171407f87f100b2 0xdfc19a87b3103e 0x2406783cf008a)) (q (w 0x74165800b0006 0x2c29b800f0bb2 0x2c3d9810310ca 0x8e40f88306800f) (w 0xbe42d084ff0082 0x207c2e282cb1152 0x1c0e8844106fe 0x1ecc022837f066a)))) (q (q (q (w 0xc1e78009019e 0x2c00785d9003a 0xb2c4fe8368800f 0x240678013861a) (w 0x5e40f85d9003a 0x6342508a1f0a0d 0x12f403180108033 0x643c8803f1126)) (q (w 0x167c2b285f5070a 0x2c5c27484d10b8a 0x7444f86230a6e 0x3c00380030bb2) (w 0x5c43281e90016 0x46005800f000e 0xd6435d807f00b5 0x184c27a8c0d0e26))) (q (q (w 0x354071810d030e 0x663e982a709b6 0x2400b88650022 0x20ec457800f0006) (w 0x4a008c0070016 0x30c3894013903e 0x4fc16b84f515c6 0x53a00bc83b054e)) (q (w 0x6e02b808f013e 0xec1e2809d02e1 0x6343c880810036 0xdfc40f8035002e) (w 0x219408587f10322 0x33c2ec801d0026 0x224c01880030012 0x219408587f100d6))))) (q (q (q (q (w 0x2406780070026 0x176400e883b0022 0x640058003001e 0x20ec003801310ca) (w 0xc00e800b115e 0x3c2ec8009019e 0x2354029850e800f 0x2633486670e3e)) (q (w 0x1c29488a50095 0x1400340038006 0x60008003115e 0x2e40d881af0605) (w 0x120405d40038b46 0x5c2002c09f02e2 0x274002816b099a 0x10e45358b8c800b))) (q (q (w 0x19a436987371376 0xc544c340078936 0x3e18a8ab48017 0xa62008c1dd13cd) (w 0x44294013855e 0x6652985ec802f 0x12da00dc49b1771 0xeca00ec19f028e)) (q (w 0x6a2009c29b0026 0x122010c4f71196 0x8e16589fd0742 0x4013c5210781) (w 0x20f400d88948053 0x3e2ce800e8037 0x8a015c2ef0431 0xa7c3c9402385de)))) (q (q (q (w 0x148445040318faa 0xd600787f28067 0xde00b83210b75 0x25a201cc6711815) (w 0x3fc01a403b83c2 0x18ec3898020806b 0x1c4c06c403f8c66 0x2fbc42940418e02)) (q (w 0x22ec13780690956 0xe1425a85ab004a 0x1dbc58185e30b06 0x1bac3a584b90dfe) (w 0x11dc23c8493091a 0x10434584f70042 0x214c5f7883c8043 0xf445d84ab0a52))) (q (q (w 0xe142c184b50b56 0x11ec4558bbb0bba 0x23543a784b908ee 0x1c1c38588ff1196) (w 0x10434580210e12 0x96081815c8043 0x3f401f80210235 0x149c1e040218202)) (q (w 0x9fc1a4880c807b 0x2acc24d89691666 0x149c45088b3112a 0xf0401388a1037a) (w 0xb0441e810d1156 0x6f4019402790a6 0x2dba01fc83d0782 0x10643c88f9065a))))))))) (q (q (q (q (q (q (w 0x1694459834f002a 0x1442dc4015917e 0xcb400e81230516 0x89c4fa401d8bf6) (w 0x1acc00e8879054e 0x208c00a89a512be 0x1b1a00ac191117e 0xb7c1a7804101ee)) (q (w 0x64400a866912be 0x39407387d50c26 0xb042d288b3019e 0x149c5594015917e) (w 0xb04281801512d2 0xfc0838aaf0066 0x20f408681030f6a 0x561e088ab05ea))) (q (q (w 0x764ea82b114a9 0x5642980270029 0x170434b80111319 0x12e44cc87010b06) (w 0x23540494011820e 0x275413f86eb092a 0xd1c0088429101a 0x4341c881bf0372)) (q (w 0x13444434011820e 0x6c14987370c2a 0x2acc411855d0ace 0x16443e38122804f) (w 0x221c1bd80950d0a 0x644013827f09a2 0x126c12b87d501e6 0x149c29088951142)))) (q (q (q (w 0x208c08187b5064e 0x1fcc1e088ab002a 0x13410440278216 0x2acc008827f0012) (w 0x126c29080d31142 0xe4444a810d020e 0xa9c01388bf007a 0x22ac1e0883d1166)) (q (w 0x134426d81f48013 0x228444a831d0023 0xdc2908527097e 0x5416b800910f2) (w 0x261e088ab0b36 0x22ac18e85271129 0x1ed2013c3c11142 0x21e401380110206))) (q (q (w 0xc9c0b04011802a 0x40c3da80f30322 0x42c3f980150782 0x9e26d87d50012) (w 0x3cc0c880510189 0x126c12b87d5103a 0x1ed41938527112a 0x42c3f980270206)) (q (w 0xf0400a88a10022 0xf0429080091156 0x3cc4ed40099156 0x6840184011819e) (w 0xae200ac175033e 0x100c12780190e7a 0x143200cc3b1080e 0x101c00c83db05a2))))) (q (q (q (q (w 0x208c1a58853002a 0xec41e083150b3a 0xd2013c00910ce 0x101c00c83db05a2) (w 0xf0418a859d1046 0x1ed400488670762 0x66c0f34019804e 0x943da40318f6a)) (q (w 0x2c15e88a0804b 0x9406f8639037a 0xc43c98aa100ba 0x9c3da801902ea) (w 0x21e441e85d911da 0x2e00488670782 0xf0400b82cb0069 0xdd400188aa8033))) (q (q (w 0xebc01a82d10842 0x60c0bd87d50fe6 0x1e4c1e083151046 0x219c00c80df0312) (w 0x1c62001c83d0012 0xbf414c801f03de 0x20341d7842101c2 0x843f982d305a2)) (q (w 0x136407f80350faa 0x1e4c0018a1509b6 0x22cc00c80df0312 0x21e418a883d1046) (w 0x22fc00488670782 0x1dc38c40038016 0x2252002c1ef000a 0x23fc2938709180a)))) (q (q (q (w 0x2d426d89c303ee 0x4e414c825b0faa 0xebc17e8421000a 0xf6c16983c1062a) (w 0x208c004886705a2 0x1c6403680be800b 0x2f5c3ea801316f2 0x208c16980050fe6)) (q (w 0x2443383c1062a 0x225418e8032800b 0x2ea40ac84bb09a2 0x2d438c81f701d6) (w 0x1f545bc808f06ea 0x1fcc1d682b317ae 0x3c18083a30606 0xf0418a859d000a))) (q (q (w 0x21a002c00910ce 0x3ac5d481230976 0xa1c0ac400d801a 0x63c29083751142) (w 0x12ec01688951156 0x208c078802f0246 0x1c62007c3c1062a 0x5fc58a400d801a)) (q (w 0xebc29087f31566 0x18445581f305fa 0xf0418a883d112a 0x4e250800910ce) (w 0xc5400984bb1779 0x4e00488670782 0xf0418a800f0019 0x1e4c250800910ce)))))) (q (q (q (q (w 0x341df87d4801b 0x143c984a10026 0x361d789fa800b 0x1c2401588ff0021) (w 0x343f9817909ea 0xb2c46487d509b6 0xf0418a859d002e 0x3400a8004801b)) (q (w 0x219c00580030f6a 0x8a001c8790012 0x167426d87d501e6 0x219c1878003079e) (w 0x1b6a002c3c10012 0x2e0ff80550072 0x1c4400384fb0b6d 0x105c0de86f111fe))) (q (q (w 0x1b1c138801a800f 0x19c43bd873f1376 0x2f4436d86d30db2 0x2c3098007003a) (w 0x14e401d80e701ae 0x16744598433082e 0xa9c1e0800910ce 0x20f445081bd0006)) (q (w 0x225429388aa800f 0x22aa003c3c1000e 0xf04003c0070a42 0x22fc47e87f28017) (w 0x219c00b82cb061e 0x3cc5118a14801b 0x3fc01187b5019e 0x5c18783cf0b3a)))) (q (q (w 0x6041e0800910ce 0xf04005800d0006 0x1418e400b8012 0x149c4508895097e) (w 0x219c00b893d0052 0x2c2ec86010012 0x22ac1e08003079e 0x40e783c1000e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h33 h42 h43 h47 h48 h51 h56 h58 h59 h62 h64 h112 h116 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3986,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1010 u28 28),Z1654,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z185,(R Z4090 u51 51),Z185,Z185⟩,(R u85 Z1168 85),(R u101 Z1986 101),Z3560⟩,⟨(R u43 (R u11 Z521 11) 43),(R Z1390 u75 75),Z2537,Z3724⟩,⟨(R u48 Z787 48),Z1546,(R u57 Z2923 57),Z3902⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4013 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1049 21),(R Z1735 u33 33),Z3352⟩,⟨⟨Z343,(R Z4146 u62 62),Z343,Z343⟩,(R u56 Z1197 56),(R u56 (R u48 Z2031 48) 56),Z3602⟩,⟨Z607,Z1433,(R u116 Z2675 116),Z3780⟩,⟨Z820,Z1573,(R u121 Z3038 121),Z3923⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4034,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u21 Z1080 21),(R u116 Z1852 116),Z3446⟩,⟨(R u11 (R u1 Z408 1) 11),(R u57 Z1239 57),(R (R (R Z2272 u106 106) u107 107) u112 112),Z3635⟩,⟨Z678,(R u21 Z1467 21),(R u37 (R u21 Z2716 21) 37),Z3832⟩,⟨Z900,Z1597,(R u57 Z3118 57),Z3944⟩⟩,⟨⟨⟨Z160,Z4059,Z160,Z160⟩,Z1128,(R u37 Z1906 37),Z3503⟩,⟨Z476,(R (R Z1311 u28 28) u58 58),Z2365,Z3665⟩,⟨(R Z748 u47 47),(R Z1526 u62 62),(R u56 Z2815 56),Z3872⟩,⟨(R Z959 u51 51),(R (R Z1632 u28 28) u64 64),(R (R (R Z3234 u47 47) u59 59) u64 64),Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3993,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R (R Z1015 u28 28) u52 52),Z1658,Z3318⟩,⟨⟨Z258,Z4102,Z258,Z258⟩,Z1180,Z2009,Z3569⟩,⟨(R u43 (R u11 Z530 11) 43),Z1421,Z2560,Z3759⟩,⟨(R u48 Z795 48),Z1556,(R u121 Z2935 121),Z3910⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u43 Z1770 43),Z3399⟩,⟨⟨(R Z352 u69 69),(R Z4151 u51 51),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u56 Z1201 56),(R (R Z2061 u112 112) u120 120),Z3608⟩,⟨(R Z615 u75 75),Z1437,(R u116 Z2682 116),Z3814⟩,⟨(R u21 (R u1 Z847 1) 21),Z1582,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3928⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1084 21),(R u37 Z1873 37),Z3467⟩,⟨(R u65 Z441 65),Z1256,(R u101 Z2304 101),Z3644⟩,⟨Z705,(R u85 Z1488 85),(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨Z908,Z1601,(R u121 Z3138 121),Z3949⟩⟩,⟨⟨⟨Z164,Z4064,Z164,Z164⟩,(R u21 Z1132 21),(R u37 Z1913 37),Z3509⟩,⟨Z480,Z1331,Z2428,Z3680⟩,⟨Z770,Z1532,Z2852,Z3882⟩,⟨Z970,Z1637,Z3257,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4003 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u116 Z1025 116),(R u101 (R u65 Z1704 65) 101),Z3323⟩,⟨⟨Z288,Z4109,Z288,Z288⟩,(R u56 Z1189 56),(R u56 (R u48 Z2019 48) 56),Z3575⟩,⟨Z565,Z1425,(R Z2566 u58 58),Z3763⟩,⟨Z804,Z1560,(R u121 Z2941 121),Z3915⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4022,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R Z1813 u107 107),Z3430⟩,⟨⟨Z376,Z4157,Z376,Z376⟩,Z1219,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3614⟩,⟨(R Z643 u5 5),Z1442,(R u116 Z2689 116),Z3823⟩,⟨(R u85 (R u65 Z873 65) 85),Z1586,(R u116 Z3087 116),Z3935⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,(R u85 Z1105 85),(R u101 Z1889 101),Z3473⟩,⟨(R u42 Z463 42),(R u121 Z1274 121),Z2329,Z3652⟩,⟨Z718,Z1501,(R u56 Z2765 56),Z3861⟩,⟨Z927,Z1609,(R Z3206 u122 122),Z3956⟩⟩,⟨⟨⟨Z174,(R Z4072 u51 51),Z174,Z174⟩,(R u21 Z1142 21),(R u101 Z1941 101),Z3515⟩,⟨Z496,(R Z1339 u122 122),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3712⟩,⟨(R Z775 u75 75),Z1538,(R u56 Z2869 56),Z3886⟩,⟨Z980,Z1643,Z3261,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1036,(R u42 Z1727 42),Z3331⟩,⟨⟨Z308,(R Z4141 u51 51),Z308,Z308⟩,Z1193,(R u56 (R u48 Z2025 48) 56),Z3589⟩,⟨Z576,Z1429,(R Z2592 u122 122),Z3773⟩,⟨Z809,Z1566,(R u121 Z3026 121),Z3919⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4029,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z1839 u44 44) u52 52),Z3436⟩,⟨⟨Z403,Z4161,Z403,Z403⟩,(R Z1231 u120 120),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3618⟩,⟨Z656,(R u21 Z1449 21),(R (R u116 Z2696 116) u120 120),Z3828⟩,⟨Z896,Z1591,(R u116 Z3098 116),Z3940⟩⟩,⟨⟨⟨Z155,Z4052,Z155,Z155⟩,(R u85 Z1109 85),(R u101 Z1895 101),Z3496⟩,⟨Z471,Z1293,(R u48 (R u42 Z2340 42) 48),Z3658⟩,⟨Z723,Z1514,Z2797,Z3866⟩,⟨Z933,(R (R Z1628 u28 28) u64 64),Z3211,Z3961⟩⟩,⟨⟨⟨Z180,(R Z4077 u62 62),Z180,Z180⟩,(R u85 Z1158 85),(R u37 Z1961 37),Z3522⟩,⟨(R Z507 u106 106),(R u11 Z1358 11),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3718⟩,⟨(R u48 Z781 48),Z1542,(R u56 (R Z2882 u52 52) 56),Z3898⟩,⟨Z988,Z1650,Z3294,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3987,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1011 u28 28) u52 52),Z1655,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z186,Z4094,Z186,Z186⟩,(R u85 Z1169 85),(R u101 Z1995 101),Z3563⟩,⟨(R u43 (R u11 Z522 11) 43),(R Z1391 u75 75),Z2541,Z3733⟩,⟨(R u48 Z790 48),Z1550,(R u57 Z2925 57),Z3903⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4014 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1050 21),Z1750,Z3357⟩,⟨⟨Z344,Z4147,Z344,Z344⟩,(R u56 Z1198 56),Z2044,Z3603⟩,⟨(R Z612 u75 75),Z1434,(R u116 Z2676 116),Z3782⟩,⟨Z830,Z1574,(R u121 Z3040 121),Z3924⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4035,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u21 Z1081 21),(R u116 Z1858 116),Z3449⟩,⟨(R u11 (R u1 Z417 1) 11),(R u57 Z1242 57),Z2276,Z3637⟩,⟨Z683,Z1470,(R u37 (R u21 Z2719 21) 37),Z3833⟩,⟨Z901,Z1598,(R Z3129 u62 62),Z3945⟩⟩,⟨⟨⟨Z161,Z4060,Z161,Z161⟩,Z1129,(R u37 Z1907 37),Z3505⟩,⟨(R u42 Z477 42),(R (R Z1312 u28 28) u58 58),Z2375,Z3666⟩,⟨Z760,Z1527,(R Z2832 u51 51),Z3875⟩,⟨(R Z962 u51 51),Z1633,(R (R (R Z3236 u47 47) u59 59) u64 64),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u116 Z1019 116),(R u101 (R u65 Z1692 65) 101),Z3319⟩,⟨⟨(R Z272 u5 5),Z4106,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1182,Z2011,Z3570⟩,⟨(R u43 (R u11 Z531 11) 43),Z1422,(R (R Z2562 u52 52) u58 58),Z3760⟩,⟨(R u48 Z796 48),Z1557,(R u121 Z2937 121),(R Z3911 u51 51)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R u43 Z1774 43),Z3412⟩,⟨⟨Z353,(R (R Z4152 u51 51) u62 62),Z353,Z353⟩,(R u56 Z1202 56),(R (R Z2112 u106 106) u107 107),Z3609⟩,⟨(R Z616 u75 75),Z1438,(R u116 Z2683 116),Z3816⟩,⟨(R u21 (R u1 Z849 1) 21),Z1583,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3932⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4043 u51 51),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1085 21),(R u37 Z1879 37),Z3470⟩,⟨(R u65 Z449 65),(R u121 Z1265 121),(R u101 Z2307 101),Z3645⟩,⟨Z706,(R u85 Z1490 85),(R u101 (R u85 Z2745 85) 101),Z3858⟩,⟨Z920,Z1603,(R u121 Z3144 121),Z3953⟩⟩,⟨⟨⟨Z165,Z4066,Z165,Z165⟩,(R u21 Z1133 21),(R u101 Z1934 101),Z3510⟩,⟨Z486,(R Z1336 u122 122),(R (R Z2429 u107 107) u112 112),Z3707⟩,⟨(R Z771 u75 75),Z1533,(R Z2855 u120 120),Z3883⟩,⟨Z971,Z1639,Z3258,(R Z3974 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4004 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u116 Z1031 116),Z1712,Z3325⟩,⟨⟨Z291,Z4111,Z291,Z291⟩,Z1190,(R u48 Z2020 48),Z3577⟩,⟨(R u11 Z566 11),Z1426,(R (R Z2567 u52 52) u58 58),Z3764⟩,⟨Z805,Z1561,(R u121 Z2943 121),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),Z1818,Z3432⟩,⟨⟨Z380,(R Z4158 u62 62),Z380,Z380⟩,Z1222,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3615⟩,⟨Z645,Z1444,(R u116 Z2693 116),Z3825⟩,⟨(R u85 (R u65 Z875 65) 85),Z1587,(R u116 Z3095 116),Z3937⟩⟩,⟨⟨⟨Z148,(R Z4048 u62 62),Z148,Z148⟩,(R u85 Z1106 85),(R u101 Z1890 101),Z3475⟩,⟨Z465,(R u121 Z1277 121),(R u48 (R u42 Z2330 42) 48),Z3653⟩,⟨Z719,Z1503,(R u56 Z2766 56),Z3862⟩,⟨Z929,Z1614,(R Z3207 u122 122),Z3958⟩⟩,⟨⟨⟨Z175,Z4073,Z175,Z175⟩,(R u21 Z1144 21),Z1957,Z3517⟩,⟨Z497,(R Z1340 u122 122),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3713⟩,⟨(R Z776 u75 75),Z1539,(R u56 Z2875 56),Z3895⟩,⟨Z982,Z1645,Z3262,(R Z3979 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1044 21),(R u42 Z1729 42),Z3339⟩,⟨⟨Z331,Z4142,Z331,Z331⟩,Z1194,(R u56 (R u48 Z2028 48) 56),Z3598⟩,⟨(R (R Z591 u28 28) u44 44),Z1430,(R u116 Z2627 116),Z3774⟩,⟨Z811,Z1569,(R u121 Z3027 121),Z3920⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R (R Z1842 u44 44) u52 52),Z3439⟩,⟨⟨Z404,(R Z4165 u62 62),Z404,Z404⟩,(R Z1233 u120 120),Z2269,Z3619⟩,⟨(R Z669 u69 69),(R u21 Z1452 21),(R (R u116 Z2699 116) u120 120),Z3829⟩,⟨Z897,Z1592,(R Z3101 u122 122),Z3941⟩⟩,⟨⟨⟨Z157,Z4053,Z157,Z157⟩,(R u85 Z1110 85),(R u101 Z1896 101),Z3498⟩,⟨(R u42 Z472 42),Z1296,(R u48 (R u42 Z2342 42) 48),Z3660⟩,⟨Z724,Z1517,(R Z2802 u120 120),Z3868⟩,⟨Z936,(R (R Z1629 u28 28) u64 64),Z3226,Z3962⟩⟩,⟨⟨⟨Z181,Z4078,Z181,Z181⟩,(R u85 Z1159 85),(R u37 Z1970 37),Z3524⟩,⟨(R Z510 u106 106),(R (R Z1363 u28 28) u59 59),Z2488,Z3719⟩,⟨(R u48 Z784 48),Z1543,(R (R u56 Z2883 56) u64 64),Z3899⟩,⟨Z989,Z1651,Z3297,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3988,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1013 u28 28) u52 52),Z1656,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z187,Z4098,Z187,Z187⟩,(R u85 Z1170 85),(R u101 Z1998 101),Z3564⟩,⟨(R u43 (R u11 Z525 11) 43),(R Z1392 u75 75),Z2548,Z3756⟩,⟨(R u48 Z792 48),Z1553,(R u57 Z2927 57),Z3905⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4015,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1053 21),(R Z1760 u106 106),Z3359⟩,⟨⟨Z346,(R Z4148 u51 51),Z346,Z346⟩,Z1199,Z2050,Z3604⟩,⟨(R Z613 u75 75),Z1435,(R u116 Z2677 116),Z3783⟩,⟨(R u21 (R u1 Z836 1) 21),Z1577,Z3052,Z3925⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1082 21),(R u116 Z1861 116),Z3454⟩,⟨(R u11 (R u1 Z420 1) 11),(R u57 Z1245 57),(R u37 Z2284 37),Z3639⟩,⟨Z684,(R u85 Z1475 85),(R u37 (R u21 Z2720 21) 37),Z3835⟩,⟨Z903,Z1599,(R u121 Z3132 121),Z3946⟩⟩,⟨⟨⟨Z162,Z4062,Z162,Z162⟩,(R u21 Z1130 21),(R u37 Z1910 37),Z3506⟩,⟨(R u42 Z478 42),(R Z1313 u58 58),(R (R Z2377 u106 106) u112 112),Z3668⟩,⟨Z764,Z1529,Z2849,Z3880⟩,⟨Z967,Z1634,(R (R Z3237 u47 47) u59 59),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4001,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 Z1022 116),(R u101 (R u65 Z1698 65) 101),Z3321⟩,⟨⟨Z284,(R Z4107 u51 51),Z284,Z284⟩,Z1187,(R u48 Z2016 48),Z3572⟩,⟨(R u43 (R u11 Z532 11) 43),Z1423,(R (R Z2563 u52 52) u58 58),Z3761⟩,⟨(R u48 Z797 48),Z1558,(R u121 Z2938 121),Z3912⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4019,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),(R (R Z1788 u33 33) u51 51),Z3424⟩,⟨⟨Z363,(R Z4153 u51 51),Z363,Z363⟩,Z1213,(R u42 Z2135 42),Z3612⟩,⟨Z617,Z1439,(R u116 Z2687 116),Z3817⟩,⟨(R u85 (R u65 Z862 65) 85),Z1584,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3933 u51 51)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1103 85),(R u37 Z1880 37),Z3471⟩,⟨(R u65 Z450 65),(R u121 Z1268 121),(R u101 Z2317 101),Z3649⟩,⟨Z710,Z1496,(R u101 (R u85 Z2746 85) 101),Z3859⟩,⟨Z923,Z1605,Z3199,(R Z3954 u51 51)⟩⟩,⟨⟨⟨Z172,Z4067,Z172,Z172⟩,(R u21 Z1140 21),(R u101 Z1936 101),Z3512⟩,⟨Z488,(R Z1337 u122 122),(R (R Z2430 u107 107) u112 112),Z3708⟩,⟨(R Z772 u75 75),Z1536,(R u56 Z2862 56),Z3884⟩,⟨Z972,Z1641,Z3259,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u116 Z1033 116),(R u42 Z1723 42),Z3327⟩,⟨⟨Z293,(R Z4112 u62 62),Z293,Z293⟩,(R u56 Z1191 56),(R u48 Z2022 48),Z3578⟩,⟨(R u11 Z567 11),Z1427,(R u116 Z2568 116),Z3765⟩,⟨Z806,Z1562,(R u121 Z2944 121),Z3917⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4027 u51 51),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),Z1819,Z3433⟩,⟨⟨Z400,(R Z4159 u62 62),Z400,Z400⟩,Z1225,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3616⟩,⟨Z647,Z1445,(R (R u116 Z2694 116) u120 120),Z3826⟩,⟨Z883,Z1588,(R u116 Z3096 116),(R Z3938 u62 62)⟩⟩,⟨⟨⟨Z151,Z4049,Z151,Z151⟩,(R u85 Z1107 85),(R u101 Z1891 101),Z3488⟩,⟨(R u42 Z466 42),Z1282,(R u48 Z2333 48),Z3654⟩,⟨Z720,Z1511,(R Z2778 u62 62),Z3863⟩,⟨Z930,Z1620,(R Z3209 u122 122),(R Z3959 u62 62)⟩⟩,⟨⟨⟨Z176,Z4074,Z176,Z176⟩,(R u85 Z1156 85),Z1958,Z3519⟩,⟨Z499,Z1341,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3715⟩,⟨Z777,Z1540,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3896⟩,⟨Z983,Z1646,Z3263,Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1045 21),(R u42 Z1730 42),Z3341⟩,⟨⟨Z334,Z4143,Z334,Z334⟩,(R u56 Z1195 56),(R u48 Z2029 48),Z3599⟩,⟨Z604,Z1431,(R u116 Z2629 116),Z3775⟩,⟨Z814,Z1571,(R u121 Z3029 121),Z3921⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4032 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R (R Z1843 u44 44) u52 52),Z3443⟩,⟨⟨Z405,Z4166,Z405,Z405⟩,(R Z1234 u120 120),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3620⟩,⟨(R Z670 u69 69),(R u21 Z1456 21),Z2700,Z3830⟩,⟨Z898,Z1595,Z3105,Z3942⟩⟩,⟨⟨⟨Z158,Z4057,Z158,Z158⟩,(R u85 Z1111 85),(R u101 Z1901 101),Z3500⟩,⟨(R u42 Z474 42),Z1305,(R u48 Z2344 48),Z3661⟩,⟨(R u11 Z730 11),(R Z1524 u62 62),Z2806,Z3870⟩,⟨Z941,(R Z1630 u64 64),(R (R (R Z3232 u47 47) u59 59) u64 64),Z3963⟩⟩,⟨⟨⟨Z182,Z4080,Z182,Z182⟩,(R u85 Z1166 85),(R u37 Z1971 37),Z3525⟩,⟨(R u43 (R u11 Z516 11) 43),(R Z1388 u75 75),(R (R Z2511 u33 33) u51 51),Z3721⟩,⟨Z785,Z1544,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3900⟩,⟨Z990,Z1652,Z3303,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3990,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1014 u28 28) u52 52),Z1657,Z3317⟩,⟨⟨Z190,(R Z4100 u62 62),Z190,Z190⟩,(R u85 Z1171 85),(R u101 Z2000 101),Z3568⟩,⟨(R u43 (R u11 Z528 11) 43),(R Z1393 u75 75),Z2551,Z3758⟩,⟨(R u48 Z793 48),Z1554,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3906⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1057 21),Z1765,Z3375⟩,⟨⟨(R Z349 u69 69),(R Z4149 u51 51),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u56 Z1200 56),(R (R Z2058 u112 112) u120 120),Z3606⟩,⟨(R Z614 u75 75),Z1436,(R u116 Z2681 116),Z3810⟩,⟨(R u21 (R u1 Z842 1) 21),Z1580,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3927⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),Z1866,Z3460⟩,⟨(R u65 Z437 65),(R u57 Z1248 57),(R (R Z2299 u41 41) u47 47),Z3641⟩,⟨Z697,(R u85 Z1487 85),(R u101 (R u85 Z2736 85) 101),Z3837⟩,⟨Z906,Z1600,(R u121 Z3137 121),Z3948⟩⟩,⟨⟨⟨Z163,(R Z4063 u62 62),Z163,Z163⟩,(R u21 Z1131 21),(R u37 Z1911 37),Z3508⟩,⟨(R u42 Z479 42),(R (R Z1314 u28 28) u58 58),Z2424,Z3670⟩,⟨Z766,Z1530,Z2850,Z3881⟩,⟨Z968,Z1636,Z3247,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u116 Z1024 116),(R u101 (R u65 Z1703 65) 101),Z3322⟩,⟨⟨Z287,Z4108,Z287,Z287⟩,Z1188,(R u56 Z2017 56),Z3574⟩,⟨(R u11 Z533 11),Z1424,(R (R Z2565 u52 52) u58 58),Z3762⟩,⟨Z798,Z1559,(R u121 Z2939 121),Z3913⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4021,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),Z1801,Z3427⟩,⟨⟨Z370,Z4156,Z370,Z370⟩,Z1216,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3613⟩,⟨(R Z640 u5 5),Z1440,(R u116 Z2688 116),Z3820⟩,⟨(R u85 (R u65 Z868 65) 85),Z1585,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3934⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4045,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1104 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3472⟩,⟨Z459,(R u121 Z1271 121),(R u101 Z2320 101),Z3651⟩,⟨Z717,Z1500,Z2753,Z3860⟩,⟨Z924,Z1606,(R Z3205 u122 122),Z3955⟩⟩,⟨⟨⟨Z173,Z4071,Z173,Z173⟩,(R u21 Z1141 21),(R u101 Z1939 101),Z3514⟩,⟨Z491,(R Z1338 u122 122),(R u48 Z2450 48),Z3710⟩,⟨(R Z773 u75 75),Z1537,(R u56 Z2863 56),Z3885⟩,⟨Z979,Z1642,Z3260,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u116 Z1034 116),(R u42 Z1726 42),Z3328⟩,⟨⟨(R Z298 u69 69),Z4113,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1192 56),(R u56 Z2023 56),Z3579⟩,⟨(R u11 Z570 11),Z1428,(R u116 Z2580 116),Z3769⟩,⟨Z808,Z1563,(R (R u121 Z2945 121) u122 122),Z3918⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),Z1822,Z3434⟩,⟨⟨Z401,Z4160,Z401,Z401⟩,(R Z1230 u120 120),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3617⟩,⟨Z648,Z1446,(R (R u116 Z2695 116) u120 120),Z3827⟩,⟨Z894,Z1589,Z3097,Z3939⟩⟩,⟨⟨⟨Z154,Z4050,Z154,Z154⟩,(R u85 Z1108 85),(R u101 Z1892 101),Z3495⟩,⟨(R u42 Z469 42),Z1288,(R u42 Z2336 42),Z3656⟩,⟨Z721,Z1512,Z2796,Z3864⟩,⟨Z932,(R Z1627 u28 28),(R Z3210 u122 122),Z3960⟩⟩,⟨⟨⟨Z178,Z4076,Z178,Z178⟩,(R u85 Z1157 85),(R u37 Z1959 37),Z3521⟩,⟨Z502,(R u11 Z1355 11),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3716⟩,⟨Z780,Z1541,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3897⟩,⟨Z985,Z1647,Z3291,Z3981⟩⟩⟩,⟨⟨⟨⟨Z35,Z4012,Z35,Z35⟩,(R u21 Z1046 21),(R u42 Z1732 42),Z3351⟩,⟨⟨Z335,Z4145,Z335,Z335⟩,Z1196,(R u56 Z2030 56),Z3601⟩,⟨Z605,Z1432,Z2646,Z3776⟩,⟨Z815,Z1572,(R u121 Z3036 121),Z3922⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4033,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u21 Z1078 21),(R (R Z1844 u44 44) u52 52),Z3445⟩,⟨⟨Z406,(R Z4167 u62 62),Z406,Z406⟩,Z1235,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3632⟩,⟨Z671,(R u21 Z1462 21),(R u37 (R u21 Z2710 21) 37),Z3831⟩,⟨Z899,Z1596,(R u57 Z3117 57),Z3943⟩⟩,⟨⟨⟨Z159,(R Z4058 u51 51),Z159,Z159⟩,(R u85 Z1112 85),(R u101 (R Z1904 u69 69) 101),Z3501⟩,⟨(R u42 Z475 42),(R (R Z1310 u28 28) u58 58),(R u42 Z2347 42),Z3663⟩,⟨(R u11 Z736 11),(R Z1525 u62 62),(R u56 Z2814 56),Z3871⟩,⟨Z944,(R (R Z1631 u28 28) u64 64),(R (R Z3233 u59 59) u64 64),Z3964⟩⟩,⟨⟨⟨Z184,Z4088,Z184,Z184⟩,(R u85 Z1167 85),(R Z1983 u47 47),Z3559⟩,⟨(R u43 (R u11 Z519 11) 43),Z1389,(R u121 Z2516 121),Z3722⟩,⟨(R u48 Z786 48),Z1545,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3901⟩,⟨Z992,Z1653,(R (R Z3311 u112 112) u120 120),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
