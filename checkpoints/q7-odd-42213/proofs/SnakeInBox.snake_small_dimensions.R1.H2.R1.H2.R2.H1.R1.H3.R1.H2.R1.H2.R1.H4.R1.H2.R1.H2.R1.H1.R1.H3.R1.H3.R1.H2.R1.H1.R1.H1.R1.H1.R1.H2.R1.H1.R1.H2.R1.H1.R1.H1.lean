import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2611936 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 116557896908816) (lf 141838207991812) (lf 141838207991812)) (lf 53330676293649) (lf 1153027620231151776) (lf 132506789404841)) (node (lf 756688309476966532) (lf 1044931881915941000) (lf 5302181903) (lf 1024053)) (node (lf 83418980840616371454885892) (lf 106114751766673) (lf 972895731106496662) (lf 3449251)) (node (lf 972861642219094152) (lf 33538661785629) (lf 6376087639) (lf 3227973))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 1315079681447600132) (lf 6912860231) (lf 1135039063399170220)) (node (lf 1171471) (lf 12684992677) (lf 7583965263) (lf 139105067180221)) (node (lf 117110136283269) (lf 1387141674136010772) (lf 14832853147) (lf 3473689)) (node (lf 51129505521685) (lf 139101174472861) (lf 1585320401457348688) (lf 3391829))) (node (node (node (lf 79187223900077411688054791) (lf 1736788) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 56628540203047) (lf 1477237857751449608) (lf 140203907735727)) (node (lf 7674638256168252850316) (lf 11879702695) (lf 132506252353681) (lf 141304358756543)) (node (lf 3691175955) (lf 105015642742935) (lf 53332555702301) (lf 3424553)) (node (lf 8117288054694580748428) (lf 4362592303) (lf 9445746397715736690848) (lf 3514795))) (node (node (lf 22541666164741) (lf 1035923583082487942) (lf 7315628109) (lf 13577312604388730732592)) (node (lf 14161240211) (lf 35737416605713) (lf 990910679573217428) (lf 141304224555201)) (node (lf 13745439023113) (lf 16845889723) (lf 139103053717709) (lf 3359031)) (node (lf 6509830173) (lf 1144019871287689390) (lf 1612345848116068390) (lf 3539313)))) (node (node (node (node (lf 9798992004) (lf 117657945423896) (lf 9798992004) (lf 9798992004)) (lf 106113677893777) (lf 1613893) (lf 68727060930637)) (node (lf 86321394720901) (lf 1532077) (lf 14966989007) (lf 16980599003)) (node (lf 99516339626131) (lf 132504104607913) (lf 119311441764505) (lf 3383707)) (node (lf 3959660571) (lf 95509714816837451367415836) (lf 8523604055) (lf 3375433))) (node (node (node (lf 13221601413) (lf 123157382692916) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 56630687948871) (lf 62129856897071)) (node (lf 96216999387271) (lf 15906349229) (lf 62128917192781) (lf 1153060609606910172)) (node (lf 7822230220957683957892) (lf 103366241173652) (lf 16846119067) (lf 3391773)) (node (lf 85837127537679366701088780) (lf 139100905906333) (lf 1585320401457250336) (lf 3490135))) (node (node (node (lf 13355786375) (lf 138552827412566) (lf 13355786375) (lf 13355786375)) (lf 10847144912193109417990) (lf 745551) (lf 131407143362735)) (node (lf 1543675923) (lf 11745419407) (lf 14698586323) (lf 1153061709118554302)) (node (lf 5838921751) (lf 104465886920854) (lf 105181121517887267174711324) (lf 3162411)) (node (lf 6375563287) (lf 8523341883) (lf 15906709701) (lf 3457383))) (node (node (lf 1677860873) (lf 57727649128487) (lf 14027432077) (lf 8892402629997261095088)) (node (lf 29138736029715) (lf 62125695639569) (lf 1761367) (lf 1157564759124213952)) (node (lf 1261021641035644936) (lf 1548349) (lf 8265136760400524181660) (lf 3522871)) (node (lf 4362346513) (lf 1441187619047702560) (lf 1071984270166999238) (lf 3187075)))) (node (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (lf 123705863905425) (lf 1459212463857246212) (lf 16980517101)) (node (lf 112710479126669) (lf 3288703013) (lf 16040714439) (lf 16846119099)) (node (lf 99516339658901) (lf 12282405043) (lf 119311374647448) (lf 3326223)) (node (lf 120409073885339) (lf 103916399665309) (lf 140202833862871) (lf 3539273))) (node (node (node (lf 7231862348606289805445) (lf 117659958689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148056197) (lf 118211393151111) (lf 69826438291503)) (node (lf 113261375774854) (lf 3288719399) (lf 62128917192721) (lf 1153060608667254972)) (node (lf 30238247673875) (lf 1499191) (lf 68725987057755) (lf 3490079)) (node (lf 103914654638235) (lf 9298010295745849426076) (lf 123710025179297) (lf 3293533))) (node (node (node (lf 13355901063) (lf 1884262) (lf 13355901063) (lf 13355901063)) (lf 100616656707719) (lf 1794255) (lf 1144045712428351662)) (node (lf 10134659219) (lf 16040452239) (lf 981902380739747986) (lf 141304359002353)) (node (lf 118207768879239) (lf 4094124059) (lf 139103053766869) (lf 3309867)) (node (lf 10551960966120767406094) (lf 106115691405495) (lf 129757943185572) (lf 3285391))) (node (node (lf 92918464454791) (lf 10920940892388331913224) (lf 15906611405) (lf 2056419)) (node (lf 15944596496389) (lf 97318524493969) (lf 188022327394326) (lf 3187075)) (node (lf 84122774184073) (lf 33539064504349) (lf 6510338139) (lf 3375425)) (node (lf 35736342732825) (lf 106115691421873) (lf 1071983720075411622) (lf 3416479)))) (node (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (lf 1008911880453062808) (lf 14295801989) (lf 139104396091565)) (node (lf 112711552966797) (lf 7315365933) (lf 16040714383) (lf 68726792364093)) (node (lf 117110136316053) (lf 12282388627) (lf 6376104027) (lf 3277077)) (node (lf 119859250954395) (lf 106115557138589) (lf 1144037465621479630) (lf 3293515))) (node (node (node (lf 1543626759) (lf 139650862661696) (lf 1543626759) (lf 1543626759)) (lf 56628003282983) (lf 126457663250566) (lf 140203907735783)) (node (lf 82209907429036952849055752) (lf 3154436111) (lf 132505178595473) (lf 210015244632126)) (node (lf 5838675991) (lf 170427993604118) (lf 53332555767885) (lf 3211559)) (node (lf 121506840682645) (lf 69823350956091) (lf 9445746397716005191888) (lf 3408225))) (node (node (lf 13745036271623) (lf 127005875364007) (lf 6241787981) (lf 13577312605488510992432)) (node (lf 10403111059) (lf 62125695688745) (lf 121510599237829) (lf 141304358904001)) (node (lf 819738705199775878) (lf 12685107379) (lf 139103322218709) (lf 3375413)) (node (lf 1318945) (lf 140200686117039) (lf 1892455) (lf 3441009))) (node (node (lf 92919001325701) (lf 1044931881915957412) (lf 5436465223) (lf 1859763)) (node (lf 46730922074117) (lf 132503030849681) (lf 119311441649815) (lf 3260675)) (node (lf 119307280490633) (lf 68723839311925) (lf 69825498701903) (lf 3506497)) (node (lf 53330676293661) (lf 141300197728433) (lf 7047274537) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 1179664) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 9445602264933595480224) (lf 16175145129)) (node (lf 1155085) (lf 385069) (lf 7449862223) (lf 696373)) (node (lf 86321931657363) (lf 132504104607917) (lf 999917878962077846) (lf 3482023)) (node (lf 972865490711134344) (lf 68723570810925) (lf 8523604059) (lf 3293509))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 6912925767) (lf 1957999)) (node (lf 1140973575) (lf 11611185293) (lf 62128917192783) (lf 141304224653501)) (node (lf 6641530511650192507012) (lf 103915996995749) (lf 16846151899) (lf 3490073)) (node (lf 51131384602653) (lf 103915996946589) (lf 12986944728738600452128) (lf 3359063))) (node (node (node (lf 9597689991) (lf 138552693194836) (lf 9597689991) (lf 9597689991)) (lf 56628540137479) (lf 1477237857751433224) (lf 132507191861423)) (node (lf 7674638256168252850312) (lf 12819243183) (lf 1080987069898670284) (lf 140204578824415)) (node (lf 5838659603) (lf 104465887019174) (lf 68725987057693) (lf 3457321)) (node (lf 8117414157133615939732) (lf 69823350956079) (lf 9445746396616225063072) (lf 3539297))) (node (node (lf 1677795333) (lf 1035927981128999046) (lf 14027432133) (lf 141303419363565)) (node (lf 7748434236364146507923) (lf 62126769446957) (lf 972894631594852500) (lf 141303419248833)) (node (lf 10330320810210796666888) (lf 12550824091) (lf 121510330736797) (lf 3424567)) (node (lf 2214797329) (lf 1581121) (lf 131407277777095) (lf 3309941)))) (node (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (lf 123705863938193) (lf 5704884293) (lf 62129722466349)) (node (lf 95117487743109) (lf 1532079) (lf 16040730831) (lf 16980598971)) (node (lf 117108525670547) (lf 132503030800529) (lf 123709622509721) (lf 3490055)) (node (lf 6107144219) (lf 106115557187765) (lf 123710025195735) (lf 3424585))) (node (node (node (lf 11074183301) (lf 1474612) (lf 11074183301) (lf 11074183301)) (lf 12148088997) (lf 56630687883271) (lf 69826572574799)) (node (lf 113809185431687) (lf 15906218125) (lf 7584096337) (lf 1153060609606910140)) (node (lf 7822230220957885309060) (lf 99517749035156) (lf 9224371956933029675162) (lf 3490077)) (node (lf 85837127663781805736280084) (lf 7084401006900703232156) (lf 1585320401323032608) (lf 3539287))) (node (node (node (lf 10134610055) (lf 139652339056726) (lf 10134610055) (lf 10134610055)) (lf 100617059377319) (lf 181425459019852) (lf 140203773255855)) (node (lf 1812111379) (lf 16040452263) (lf 14295916691) (lf 1153061709118423230)) (node (lf 100615582834835) (lf 855784546461073558) (lf 105181121531399715324264476) (lf 3195179)) (node (lf 6375530511) (lf 69823216672815) (lf 15637979301) (lf 3539303))) (node (node (lf 2751602697) (lf 10920940892388331929636) (lf 14832738501) (lf 9445818464107209818288)) (node (lf 46730922074131) (lf 62126769446929) (lf 52232641372183) (lf 1157564758318907584)) (node (lf 1261025489527685128) (lf 35738222026805) (lf 1826911) (lf 3391803)) (node (lf 6509830161) (lf 11806208975238779502624) (lf 1071984270166999206) (lf 3219847)))) (node (node (node (node (lf 2483134469) (lf 117658213859356) (lf 2483134469) (lf 2483134469)) (lf 123708011454617) (lf 14295867589) (lf 16175177933)) (node (lf 112711552868493) (lf 4094042157) (lf 13893165199) (lf 1144052860663316666)) (node (lf 117108525703317) (lf 12550840499) (lf 123159866687640) (lf 3457297)) (node (lf 120409073868947) (lf 139100906021045) (lf 140202833862863) (lf 3162443))) (node (node (node (lf 1105927) (lf 1490998) (lf 1105927) (lf 1105927)) (lf 810742502202318980) (lf 127007486173319) (lf 69826438094895)) (node (lf 1187857) (lf 4228259887) (lf 101553901350691461298487312) (lf 2089087)) (node (lf 47830433718291) (lf 34638307581975) (lf 53332555816989) (lf 3522847)) (node (lf 86322065875085) (lf 1564735) (lf 141302345490593) (lf 3342685))) (node (node (node (lf 13356032135) (lf 1966192) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 14631420108) (lf 1974385)) (node (lf 10403094675) (lf 8781505959783715618958) (lf 1744981) (lf 141304359002337)) (node (lf 118209782161559) (lf 4228341787) (lf 121510733455517) (lf 3326251)) (node (lf 10551960982613844508694) (lf 140200686117051) (lf 127558517031076) (lf 3309935))) (node (node (lf 92919001325703) (lf 128104984289445) (lf 15906480269) (lf 2056403)) (node (lf 29139004497941) (lf 132503030849705) (lf 1540282755446259734) (lf 3195139)) (node (lf 119307280507029) (lf 68723570860085) (lf 53332690001999) (lf 3408193)) (node (lf 53328528777241) (lf 106115691421857) (lf 1908841) (lf 3539325)))) (node (node (node (node (lf 4630814725) (lf 98967321215016) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 116561924366468) (lf 16980484301)) (node (lf 774704907479523460) (lf 11879686309) (lf 8781650092566125265038) (lf 1711436585126035516)) (node (lf 99516339626117) (lf 837769598330101906) (lf 6241869851) (lf 3375385)) (node (lf 119859250946194) (lf 139101174472885) (lf 1144036915530088654) (lf 3342667))) (node (node (node (lf 2617368583) (lf 117661971955796) (lf 2617368583) (lf 2617368583)) (lf 30239321546759) (lf 7047094281) (lf 132507192058063)) (node (lf 6493974569610265067656) (lf 7449468967) (lf 132506252353741) (lf 210015244501054)) (node (lf 30238247673863) (lf 1396149973036613654) (lf 68725987057749) (lf 3309863)) (node (lf 121508719763613) (lf 35738356211759) (lf 8302034753247350751392) (lf 3440993))) (node (node (lf 22541666164743) (lf 127005338427527) (lf 7315529805) (lf 111225344864161882050265136)) (node (lf 12013723795) (lf 62126769446959) (lf 121510599237781) (lf 141304358772929)) (node (lf 963853893275631750) (lf 12685107355) (lf 123709890928797) (lf 3391797)) (node (lf 2214830105) (lf 140200551866551) (lf 61029808136231) (lf 3457393))) (node (node (lf 92919001391241) (lf 8560081976655523119240) (lf 6376005711) (lf 1728691)) (node (lf 46732801155093) (lf 106114751766697) (lf 122609976533143) (lf 3293443)) (node (lf 720660063086346376) (lf 35738221912093) (lf 6510338127) (lf 3522881)) (node (lf 35736342700049) (lf 141300197728417) (lf 7584161833) (lf 3506559))))) (node (node (node (node (node (lf 1204357) (lf 85772107743256) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 1153027620231053472) (lf 131957033582760)) (node (lf 24740957921293) (lf 163831125229612) (lf 100949364644900102929432590) (lf 204517484953652)) (node (lf 99516071190675) (lf 132503030833297) (lf 999917328870719638) (lf 3514795)) (node (lf 972865490711117960) (lf 68723570810909) (lf 69825364418639) (lf 3342661))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 5839052807) (lf 69826572574823)) (node (lf 3154255887) (lf 15906218149) (lf 6510223437) (lf 141304224522429)) (node (lf 7822122132367603810436) (lf 103915996881045) (lf 14967070875) (lf 3522841)) (node (lf 51131384569877) (lf 139100905971885) (lf 1585320401457348640) (lf 3424599))) (node (node (node (lf 10134560903) (lf 139652204838996) (lf 10134560903) (lf 10134560903)) (lf 10846928735012546469894) (lf 647245) (lf 140203773452495)) (node (lf 7674638256168252833928) (lf 16040468655) (lf 1080978823360118928) (lf 140204578824383)) (node (lf 3691175943) (lf 104465887019158) (lf 68725718556701) (lf 3506473)) (node (lf 8117414157133615939724) (lf 8523358271) (lf 1892579) (lf 3359079))) (node (node (lf 2751537157) (lf 1035927981531652230) (lf 14832771277) (lf 9445818464107210014928)) (node (lf 1220629) (lf 35737416572945) (lf 990909030104334484) (lf 1157564759124345056)) (node (lf 10330320810210796666888) (lf 16845856923) (lf 139103053717661) (lf 3473719)) (node (lf 4362346521) (lf 11806208975238779502624) (lf 128108608413863) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 1245208) (lf 1409359877) (lf 1409359877)) (lf 123708011454621) (lf 5167947781) (lf 1639371844329504812)) (node (lf 112709673787525) (lf 12483674284) (lf 14027448463) (lf 17114816731)) (node (lf 117110136283283) (lf 132504104607889) (lf 123709622493337) (lf 3211535)) (node (lf 10404369013426366930962) (lf 106115557187741) (lf 140202833862875) (lf 3457353))) (node (node (node (lf 13221666949) (lf 139650057355316) (lf 13221666949) (lf 13221666949)) (lf 11342749829) (lf 12027736550504854511622) (lf 69826572574767)) (node (lf 113811198713999) (lf 8707709976289488437388) (lf 6510223377) (lf 1153060609606779068)) (node (lf 1237015) (lf 846776247694688404) (lf 1810525) (lf 3522845)) (node (lf 85837127663781805736230924) (lf 9298023808194401697964) (lf 123710025212121) (lf 3178845))) (node (node (node (lf 13355835527) (lf 1835104) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 1695949) (lf 1080995317645164718)) (node (lf 1812127763) (lf 12819226767) (lf 14698602707) (lf 1153061708313116862)) (node (lf 118207768879251) (lf 1531963) (lf 123709890978005) (lf 3244331)) (node (lf 6375858199) (lf 8523341879) (lf 15906414757) (lf 3178861))) (node (node (lf 2751668233) (lf 10920940888539839889416) (lf 15906480325) (lf 9445818464106941382832)) (node (lf 29139004465171) (lf 91882494582086001678942224) (lf 188022797295686) (lf 1157563658807279808)) (node (lf 1261025489527668744) (lf 35738222026781) (lf 53332690034775) (lf 3277117)) (node (lf 6510092321) (lf 1441187619047604256) (lf 1044962122311188646) (lf 3375485)))) (node (node (node (node (lf 4630618117) (lf 123155772080156) (lf 4630618117) (lf 4630618117)) (lf 123708011454609) (lf 117111747289221) (lf 16175177901)) (node (lf 95118293049477) (lf 7315267629) (lf 16040845519) (lf 2072701)) (node (lf 99516071190661) (lf 12148170899) (lf 123159866671256) (lf 3358995)) (node (lf 102265051635858) (lf 139100906021021) (lf 140202699612375) (lf 3244363))) (node (node (node (lf 1543577607) (lf 117660629778496) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 127008023044231) (lf 13503521126143398363182)) (node (lf 82209907356971112272592904) (lf 3288719375) (lf 132506252353743) (lf 69826438225983)) (node (lf 1677910023) (lf 170428463505446) (lf 51133398294557) (lf 3178789)) (node (lf 103914386186381) (lf 35738356244535) (lf 123709890961617) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 2064508) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 1679437) (lf 62129856946225)) (node (lf 12013707411) (lf 1450033) (lf 1531274456545656852) (lf 141304359002305)) (node (lf 118209782145171) (lf 1414164371881811994) (lf 139103053766813) (lf 3178801)) (node (lf 10551960982613844508686) (lf 106115691372719) (lf 129757540286628) (lf 3342703))) (node (node (lf 84122371432581) (lf 128104447385737) (lf 8707854109071898083468) (lf 2056371)) (node (lf 46731190542357) (lf 106114751783057) (lf 1540282755446259734) (lf 3227907)) (node (lf 88520954929289) (lf 35738221977645) (lf 69825498701911) (lf 3440961)) (node (lf 35736342732817) (lf 141300197744801) (lf 7584161895) (lf 3359103)))) (node (node (node (node (lf 9463472261) (lf 116559507521576) (lf 9463472261) (lf 9463472261)) (lf 29140078370853) (lf 1630279) (lf 16980484269)) (node (lf 918828891648401540) (lf 12685025453) (lf 1712209) (lf 141304224768189)) (node (lf 117108525670533) (lf 1482805) (lf 14967087323) (lf 3408153)) (node (lf 1286173) (lf 106115557073053) (lf 1843297) (lf 3359055))) (node (node (node (lf 2617434119) (lf 126458065109076) (lf 2617434119) (lf 2617434119)) (lf 56628540153895) (lf 1477237857751449668) (lf 132507192058031)) (node (lf 7674566190327676371080) (lf 4228243471) (lf 123709085556881) (lf 1720444884026638398)) (node (lf 47830433718279) (lf 1396149973036613654) (lf 53332555767837) (lf 3326247)) (node (lf 103914386137229) (lf 4362592311) (lf 9445746397716005191840) (lf 3473761))) (node (node (lf 1677795335) (lf 127005875298439) (lf 5436448781) (lf 13577312605488510795824)) (node (lf 14161207443) (lf 35737416605737) (lf 121510330671253) (lf 141304224686305)) (node (lf 1253401) (lf 16845873339) (lf 139103322218701) (lf 3506485)) (node (lf 2214830097) (lf 140200551833775) (lf 1612349146718330950) (lf 3482023))) (node (node (lf 684626317392527492) (lf 1044928033423917192) (lf 7449747535) (lf 137454121795762)) (node (lf 29139004465157) (lf 97318390276241) (lf 999917878962176198) (lf 3326211)) (node (lf 7969714099905612644488) (lf 68723839311917) (lf 8523620447) (lf 3547567)) (node (lf 53328528744465) (lf 869299194305052832) (lf 16175145191) (lf 3539327))))) (node (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 1153027620096835744) (lf 1941613)) (node (lf 42333143965709) (lf 1433773) (lf 14027448519) (lf 17114833147)) (node (lf 117108257235091) (lf 106114751733905) (lf 123709622509781) (lf 3547567)) (node (lf 1946378259) (lf 95509714830349899919622172) (lf 6376054863) (lf 3293511))) (node (node (node (lf 11074117765) (lf 117659824472116) (lf 11074117765) (lf 11074117765)) (lf 11611218085) (lf 6912794631) (lf 62129856897103)) (node (lf 9961593105863934074886) (lf 12684992653) (lf 7583965261) (lf 139104127525053)) (node (lf 7822230220957885309074) (lf 103366241173668) (lf 14698569883) (lf 3326235)) (node (lf 85835946946058649289785356) (lf 139100905971869) (lf 12986944728738600452128) (lf 3473751))) (node (node (node (lf 11208302727) (lf 1753174) (lf 11208302727) (lf 11208302727)) (lf 10847144907794660253702) (lf 745549) (lf 140203773452463)) (node (lf 1204243) (lf 12819226791) (lf 14430150867) (lf 1153061709118554334)) (node (lf 5838659591) (lf 100617260679318) (lf 105181121531399715726983196) (lf 3522857)) (node (lf 8117414157133615890572) (lf 69823216705591) (lf 15235326117) (lf 3424615))) (node (node (lf 22541666230281) (lf 1384489) (lf 15906513101) (lf 9445818464107210014896)) (node (lf 15944596496403) (lf 62126769446953) (lf 990910679573102740) (lf 1157564759124345024)) (node (lf 1261025489527685140) (lf 9224227824150620029082) (lf 139103053652125) (lf 3506487)) (node (lf 6509830169) (lf 1441187619047702576) (lf 131407143297191) (lf 3449251)))) (node (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (lf 106113677861009) (lf 5704818693) (lf 1639378441399271468)) (node (lf 95118293082253) (lf 1417261) (lf 14966972615) (lf 17114816699)) (node (lf 86321931657349) (lf 8855234388183685070992) (lf 123159866687700) (lf 3293455)) (node (lf 120407060603027) (lf 139101174472891) (lf 123710025162959) (lf 3490121))) (node (node (node (lf 13221798021) (lf 105565330604086) (lf 13221798021) (lf 13221798021)) (lf 12148121765) (lf 127008023109831) (lf 69826438291535)) (node (lf 113259362508934) (lf 1433647) (lf 7583965201) (lf 1139548160517701820)) (node (lf 1677910035) (lf 103366241058964) (lf 53332555817045) (lf 3359007)) (node (lf 88521223397525) (lf 9298023808194401632412) (lf 123710025212065) (lf 3277149))) (node (node (node (lf 11208417415) (lf 139653010145376) (lf 11208417415) (lf 11208417415)) (lf 127005338443943) (lf 1794253) (lf 1144046262788145326)) (node (lf 1234000593027235859) (lf 16040583343) (lf 14430134419) (lf 1148555359906676926)) (node (lf 100615582834823) (lf 4228358203) (lf 139103322218715) (lf 3260715)) (node (lf 10551816850932691550222) (lf 8523341871) (lf 129757943185604) (lf 3309933))) (node (node (lf 84122371432583) (lf 10920940892388331929608) (lf 13758931085) (lf 9445818463007429755056)) (node (lf 46731190509587) (lf 106114751783081) (lf 188022797295638) (lf 3162371)) (node (lf 88520954929301) (lf 68723839311931) (lf 69825498701915) (lf 3350935)) (node (lf 18143888220177) (lf 1441187618913386528) (lf 1071984270166769830) (lf 3391869)))) (node (node (node (node (lf 2483200005) (lf 1277980) (lf 2483200005) (lf 2483200005)) (lf 1008894837687255184) (lf 13758931077) (lf 139104396091597)) (node (lf 112711552835717) (lf 4094009381) (lf 14966972559) (lf 8389500989)) (node (lf 117108257235077) (lf 12550856883) (lf 1794139) (lf 3522835)) (node (lf 119857237680274) (lf 106115557138605) (lf 140202699579599) (lf 3260747))) (node (node (node (lf 4764803079) (lf 1572928) (lf 4764803079) (lf 4764803079)) (lf 30239724216359) (lf 117661570228358) (lf 13503584176538181550126)) (node (lf 82209907429036952849072136) (lf 7449485359) (lf 123709085573265) (lf 210015244632158)) (node (lf 3691192343) (lf 170428463505430) (lf 68725718605853) (lf 3227941)) (node (lf 103914654638229) (lf 4362592315) (lf 123709890961569) (lf 3375457))) (node (node (node (lf 1122313) (lf 2080894) (lf 1122313) (lf 1122313)) (lf 100617059360903) (lf 5436448837) (lf 13577312605488510992464)) (node (lf 14161191059) (lf 35737416622121) (lf 117112149942421) (lf 141304358904033)) (node (lf 118209782145159) (lf 12819341499) (lf 123709890928845) (lf 3211569)) (node (lf 10551960982613844475918) (lf 140200686117047) (lf 129757942939812) (lf 3375473))) (node (node (lf 92918464454789) (lf 792726454291169416) (lf 1695823) (lf 1859795)) (node (lf 29138736029701) (lf 132504104607919) (lf 122610110881991) (lf 3252619)) (node (lf 119307280507017) (lf 35738221977629) (lf 6510338135) (lf 3473729)) (node (lf 53328528777233) (lf 106115557105825) (lf 62129454243881) (lf 3383707)))) (node (node (node (node (lf 10000343173) (lf 1376296) (lf 10000343173) (lf 10000343173)) (lf 1315075283132653572) (lf 5839118407) (lf 15906480301)) (node (lf 918828892453707908) (lf 15906250925) (lf 6510223439) (lf 139105067180253)) (node (lf 117110136348821) (lf 33538661720085) (lf 16846135515) (lf 3424537)) (node (lf 33537051025429) (lf 139101174472877) (lf 53332690051153) (lf 3178833))) (node (node (node (lf 4764917767) (lf 131955623329876) (lf 4764917767) (lf 4764917767)) (lf 56627600613383) (lf 1477237857080344584) (lf 140203907735759)) (node (lf 7674638247921714299016) (lf 7449600047) (lf 132505178579089) (lf 141304358887647)) (node (lf 47832447000599) (lf 105015642841239) (lf 68725987057741) (lf 3375401)) (node (lf 6936696433977169445004) (lf 69823350956087) (lf 9445746397716005126304) (lf 3490145))) (node (node (lf 13745036271621) (lf 819750800968704134) (lf 6241755205) (lf 13577312605488242360368)) (node (lf 12013756563) (lf 62125695672361) (lf 990910679573217476) (lf 141304224686273)) (node (lf 18143619768341) (lf 12819325083) (lf 139103322218653) (lf 3522869)) (node (lf 4362346525) (lf 864796144299327662) (lf 1612349146718330918) (lf 3506545))) (node (node (lf 756683911430455428) (lf 1044931881915957384) (lf 6375989319) (lf 1024085)) (node (lf 46731190509573) (lf 132503030833321) (lf 999917878962176150) (lf 3350935)) (node (lf 972865490711134356) (lf 68723839311901) (lf 69825364451415) (lf 3178821)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 15638257833) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21660ef83bd07d1 0x205a42dc42309d9 0xda41bb86af0aca 0x217e3f387ba90bb) (w 0x218e2d288618e3e 0x1aea432c3110689 0xf641464867879a 0x1e8c27943d387a6)) (q (w 0x21a60b5871b0e12 0x11bc04e486b8aee 0x21be2bb84f290db 0x1e8a438c3990651) (w 0x1f242f048738fee 0x13cc381c7a70e06 0x21d621185f9047a 0x1c6c43bc7f70ec1))) (q (q (w 0x59c43dc33710f3 0x219a43fc0fb10fb 0x1fc43f748818afa 0x221633c85ea9107) (w 0x1ae2443c13f02cd 0x184435448898c4a 0x652446c6891117 0x66a0d7c1af01a6)) (q (w 0x223e0e081c706b6 0x13bc448c8730e35 0x1c043fc86ba9127 0xb9440f48958f4a) (w 0x225e03780731006 0x1aa444cc67309c1 0x22760a483369137 0x1fd244fc6870d51)))) (q (q (q (w 0x52427848a18fee 0x229644a84ee9147 0x21ba453c1490b12 0x1fc4394486f8272) (w 0x1ab2454c7b90e53 0x1382455c6870daa 0x1fc43b948ad8232 0x22c634386ac915f)) (q (w 0x1eda459c39b1155 0x22de3fa88b58fee 0x1b5441b48b98b52 0x1e8245dc85510ae) (w 0x22d43d147a18fe2 0x17b245fc4ed117b 0x1f043df48c184a6 0x16a4462c7791187))) (q (q (w 0x232634386aa918f 0x1dc2465c3bf0d75 0x1b4c45848cd8fee 0x234643b8770919f) (w 0x2112469c2fb0519 0x1d8419a48d587a6 0x6a445485aa91af 0x14b430386ae8353)) (q (w 0x23663fb87d69153 0x236e41581191081 0x1aaa46ec6110d61 0x1c1439548df8cea) (w 0x23863db85a88e57 0x112c3a887b50f31 0x9441a348e3850a 0x239e18a832891cb))))) (q (q (q (q (w 0x120427648e9821a 0x23ae18483fe8903 0x1d4a476c39b0d59 0x13823a9c2850dfe) (w 0xe9c35648ef898e 0x23ce345828c91e3 0x138247ac3b307d9 0xc4419448f78aca)) (q (w 0x23ee14d828c91f3 0x1ac247ec7f10eb5 0x24062b388ff8c2e 0xd22481c3a70651) (w 0xf6c14649058496 0x242646687f4920f 0x208e41482131045 0x1f122d9c5b30d59))) (q (q (w 0x184433247c58fee 0x243633d83469217 0x16e2487c6890a55 0x184433349118aba) (w 0x1d463a882849227 0x1fd248ac559119d 0x157c47847f591b2 0x245e484888891b3)) (q (w 0x246638487a309dd 0x24762d4891b8f6e 0x2472481c3111205 0xe84203491f8aea) (w 0x23441f44921840a 0x24960fb85a69247 0x173a493c41909c5 0x235a494c46308ce)))) (q (q (q (w 0x104c26f48d78e12 0x24b61df83349257 0x24be1df89230669 0x6123f7c8af0fdd) (w 0x1f9c3ba48af821e 0x1c1c3d549318e82 0x19f2499c76909ea 0x7e449749358d22)) (q (w 0x24ae2b0892a926f 0x1fe449cc7e70f49 0xfb249ec4ed1277 0x25060f6893f878a) (w 0x1eec4a1c7e70f15 0x16a44a3c441128b 0x252e34386c69293 0x1fe43b1c7e70ec5))) (q (q (w 0x253e35d8335129b 0x43a687e50de9 0x1bc43bf841092a3 0xa324a9c44b0f26) (w 0x1f9c3a04955874a 0x25561c9895492af 0x1c0638087a509d9 0x16a43d2c8b50ec1)) (q (w 0x7b41de8577067a 0x1c243b08338916b 0x2566188832a8e13 0x17424adc57509d9) (w 0x8bc193495d8c36 0xe541d4828c92bf 0x258e45b86ba92c3 0x25961e2857d0b52)))))) (q (q (q (q (q (w 0x38a37ec6ff0df9 0xc5c33e46ff862a 0x1a46266869112cf 0x1d9c4b4c7c10f51) (w 0x239e08488e692d7 0xd144b6c3b30d75 0x25c618b828c92df 0x201a4b9c6890cf9)) (q (w 0x23141f448078d06 0x22fc2d249758b4a 0x25de25585aa917f 0x25e6336829f0cc9) (w 0x13c24bdc8bd0b49 0xcec3b387050f52 0x1c143b3833892fb 0x1a3c14647058f52))) (q (q (w 0x21ae09c886a8f53 0x1d143c7c7c10f1d 0x12ac137844112ff 0x24ba4c0c2e70bf6) (w 0x1c1c392498386fe 0x5aa4c2c16d0e4b 0x12c42d44987825a 0x262e07a880e9313)) (q (w 0x1bd637b86f50001 0x1bde16382c107fd 0x263616382c10805 0x5aa431c86302d9) (w 0x133449a498f80ce 0x1bc43e6860c926b 0x19a24c8c44b0f26 0x25c41a24993893a)))) (q (q (q (w 0x39426a499584b2 0x26661888326932f 0x1d1a3a0c85f0e81 0x1c1c3b447478e0e) (w 0x217e127828c8ed3 0x266e25585fb0881 0xa12383c7070ebd 0x8bc4cc475f92a2)) (q (w 0x26764a285aa92a3 0xa124cfc4ab0879 0x1b421f474d8e9a 0x1e563ca844a9343) (w 0xa324d1c38b0519 0x1f6a4d2c3a30722 0x269e3de87db8fba 0x1c724d4c5ab0cc2))) (q (q (w 0xca23adc75b0fe2 0xf3443f49ab8542 0x1f743c6487f826e 0x262a4d6c7210f1b) (w 0x37c18d498b81f6 0x26be4d6816c8637 0x71a4d8c1e710fd 0x187435749b38112)) (q (w 0x26de3ba83ec936b 0x266e03689af1335 0x26be0b688610b55 0xcea4dcc61d0ba1) (w 0x21e40b549bb826e 0x1e8438e49bd8676 0x1bc43778000937f 0x1bc61e689ba8ddf))))) (q (q (q (q (w 0x1d0a382c70509e1 0x26ee39087438fba 0x16924e0c89109e1 0x4b427949c38a7a) (w 0x271e1d98864938b 0x21aa4e4c13b02d5 0x1f9c38f486b83ce 0x59c4e5c7750e3f)) (q (w 0x273e1de833a939b 0x25ee2ba897b12b5 0x5b24e8c6870d91 0xa6c4dc49d380c6) (w 0x1e8e46687a293ab 0x174a466c4c709fd 0x1b40b549d78832 0x276e4e5816a93b3))) (q (q (w 0x3dc0b649dd87de 0x13cc45e85a893bf 0x278e4d6816a93c3 0x19f24f2c41909cd) (w 0x1f0a4f3c4cb0632 0x23142d54985930a 0x22d60a488b493d3 0x130a4f5c4ab13c1)) (q (w 0x27b606180bb08d2 0x1d863b087f70e7d 0x229a4f7c4cb11ed 0xd8c33e48a7879a) (w 0xd6c1d6436586ca 0x27c617583ea875b 0x1efc3e0877907dd 0xb941f747bf8b56)))) (q (q (q (w 0x268e1cb89a293e7 0x19624fac2310655 0x18b416c86b70fea 0x27e620484e693ef) (w 0x138a4e6c9cd07dd 0x7c41f749fb898e 0xf1435d49fd86fe 0x5244be49ff8b12)) (q (w 0x19b423386669403 0x281609b89bc9407 0x9bc503c9bb02d9 0x9ba504c06d0bf6) (w 0x28362fd8a0b80da 0x101420082f51345 0x100430e83d2941f 0x2846343839b0d56))) (q (q (w 0x1004203830107a5 0x19d414d83269427 0x59250ac29f0d56 0x12bc2204a179122) (w 0x286e31286b69433 0x28760c4818b11c5 0x1fe23fac7f50cbd 0x17142f64a1f8fce)) (q (w 0x288e04781c69443 0xc3a512c6470519 0x101420082c5053a 0x28a62c784fc944f) (w 0x1402515c2310011 0x22516c155099e 0xa6c1974a2f82aa 0x16c42804a31880e))))))) (q (q (q (q (q (q (w 0xe741464a338a0a 0x26b40b2438d871a 0x14c1a3439d8882 0xac00449ad80a2) (w 0xc44194899901a2 0x28de248864e946b 0x238a51cc2a3038d 0x17aa51dc62f0c62)) (q (w 0x1f9c3ec4a3d8b8a 0x28fe11a85de8fcf 0xcaa520c0470305 0x290e08a81850042) (w 0x1012433c58910cd 0xf541c64a4585ee 0x1f1a523c405080e 0x1f743e447c7943e))) (q (q (w 0x12d42c785c08f93 0x28c052875e943f 0x74c0eb8189030e 0x172c27140a583ba) (w 0x292620e85f08ebf 0x292e0c1801f02fd 0x1e2a526c111065d 0x1f9e330878b8fce)) (q (w 0xca2527c2c10809 0xc0c1464a518cea 0x100420383d107aa 0x295612c834294a7) (w 0x13ba52bc3d10519 0x16dc27f4a599276 0x297628388cc94b7 0x236252fc6110d55)))) (q (q (q (w 0xb0c47d4a618dc2 0x298e52c886691f7 0x23ea532c0490bd9 0x101c194832f0626) (w 0x29a608c84e294cf 0xc9a535c0230ba5 0x10242214a6d8cf2 0x29c6257844294df)) (q (w 0x1012539c6790655 0x131c5344a75858a 0x29e616286c894ef 0x27a53dc4670b85) (w 0x1bf40004a7d88e6 0x6b40428a1c8dfb 0x2142042c1dd0356 0x162c2814a7f847a))) (q (q (w 0x1014167866a9503 0x17f42f64a8385ee 0x1ac2214a858b8a 0x2a2617b89a2950f) (w 0x2a2e1ea8a4f0685 0x268a546c25d068d 0x101c2028a8f87aa 0x25f6211897c9523)) (q (w 0x241a1f0c35707c1 0xb2c1a1490787ba 0x1a1c1ee86c91527 0x21941638346952b) (w 0x242435e4a978622 0x1a2c54b828c9213 0x197c3c584409533 0xf8254dc4af0c4a))))) (q (q (q (q (w 0xcaa1f0c865152e 0x189432c49ab9356 0x2a7e31186ce953b 0x1dea550c11513e9) (w 0x1ff41f5877b8efa 0x2a961e283ea9547 0x2192553c2c10691 0x29644ff4aa9920e)) (q (w 0xf841944aab8b12 0xa9435843e18622 0x2abe1eb8864955b 0x2a561888a9512a9) (w 0x20fa558c7a90d91 0xd0a559c80105d2 0x15642704ab5809e 0xe7c1c7828c956f))) (q (q (w 0xa1c14583b09573 0x2ae416289d08763 0x2af62e285e89577 0x2a9e1ea8aa70809) (w 0x1c0255fc02309c5 0x27fa380c7f90b12 0x2b061e28aa39546 0x1ea2399c77d0e65)) (q (w 0x2b0e36686cb0c82 0x2a265488a8914a5 0x2a461cb8303080d 0x1aa4562c6710ba9) (w 0xe6c5338400958f 0x21b6014886c94cf 0x29da18dc3630635 0x44443843638a12)))) (q (q (q (w 0x28561d28a1490e3 0x2aea240c5850901 0x17d454d4a7787f2 0x1bee37d80009537) (w 0x2379c6f30001 0x1c2c02040018df2 0x1be638a80ce8083 0xa12067c717019d)) (q (w 0x1d2c142470b8e92 0xa163a782848e2b 0x112a1aac76b06a9 0x1e5c22547178f26) (w 0x1d2e3cc844a8e93 0x1212225c79b0895 0x1f8c34244858f3a 0x1cbe3fb872e8d0b))) (q (q (w 0x121237cc7f70df1 0x1fc41aa44858fee 0x1c4e3ee871286ab 0x1cc2391c7c10e45) (w 0x1f0402047318f82 0x1cb63be872c8083 0x1c2a067c77d019d 0x1fa438b470b8fd2)) (q (w 0x1bce3f586f28e2f 0x1cda38ac7eb0e29 0x1f943c047378fca 0x63e880008e9f) (w 0x1d22142c7d10509 0x1ed438747498fa2 0x1dae3da87828e1f 0x1ec23bec7b50f0d)))))) (q (q (q (q (q (w 0x1ed437d47818f6a 0x1d2e3da874a8df7 0x1c9a388c76f0e21 0x1dbc39e47278ede) (w 0x1dbe4ca83488e7b 0x29da3c1c1ed12c9 0x1b54508478787e2 0x227446883e48f27)) (q (w 0x52c0044797877a 0xef444e4799829e 0x1e763b483368f37 0x164c22947b18ffa) (w 0xaa435647b58b1a 0x1f461e6889c8f83 0x1a3c4d583af0651 0xc5419547dd8cea))) (q (q (w 0x241c1a247e38456 0x1b2c16783de8fcb 0x1d2a3f4c6871296 0xcaa2c0c5870b02) (w 0x16e22c3c3110452 0x132c00447eb896a 0x1be60c386f88fe3 0x10123cbc3770f2d)) (q (w 0x1e1e55c878707b2 0x100417a830114ad 0xf5420247f7880e 0x1fdc55c82f512cb) (w 0x1e1e3c38400932b 0x2ea508c1ff12ed 0xc9a52bc2c3059a 0x12ac2214a778056)))) (q (q (q (w 0x5b44df84d49577 0x110a4dfc53d01ea 0x15ac282499d933a 0x1ab414f88f29593) (w 0x1a1c36548f38d62 0xc0417a828c9597 0x2b3e09886f4959b 0x1aea568c3b307f9)) (q (w 0x12a42254ad38ade 0x19d43574ad58946 0x2b66339850095af 0x198256dc0f102d9) (w 0x169256ec5ab1152 0xccc1374adf8ae2 0xfba570c16b0667 0x2b344014ae385ce))) (q (q (w 0x1d1c3928ae095cb 0x1d2c3e7860e95c3 0x1f3e45b85a48c1f 0x22de297856f15a6) (w 0x1692573c131066d 0x2bae2978ae98ade 0x59a576c52f15bd 0x114a577c0eb025e)) (q (w 0x2b2c24a8af18b2a 0x1a2c3564af393a2 0xa16142876c95eb 0x438c43898712) (w 0x1c662998ae88003 0x17823b6c46f013d 0x15f435e4ae9847a 0x47c2704af7879a))))) (q (q (q (q (w 0x11c43564af98aca 0x2bce34388c915e6 0x11c457dc55108a5 0x2bf634388c90d5a) (w 0x2b2a57fc0e70df5 0x12a42d54b018daa 0xf261e486ba8953 0x16c581c13502d5)) (q (w 0x2b3e09d8ace960b 0x1aea583c137066d 0x55c5174b099142 0xacc15b86b8945f) (w 0x2c3636a88c89617 0x1e7a587c0e502d9 0x1b444a547178e2e 0x2c4616589548f3f))) (q (q (w 0x1782000c0010201 0x3e40b64101807e 0x120c2ee4b1380c2 0xe6c47c448388fe) (w 0xf601e8100962b 0x2662080c49f0f29 0x39c2a44b178736 0x1d2437a87af01d6)) (q (w 0x19d43564b198f2a 0xe6c58ec32d1637 0x2c861dc86ba963f 0x1ada591c4c709c9) (w 0x2c962bc85a908fa 0x22593c0c90001 0x1b40b64b29805e 0xdbc1db83e89657)))) (q (q (q (w 0x2cbe12c834a965b 0x9b24e4c05b1391 0x10245914b31802e 0x5b44dd82709667) (w 0x2cce0728b32966b 0x2cde263811f09c9 0x252a59cc3c107d9 0x18644644b3b8c7e)) (q (w 0x22c259fc3a5167b 0x1f5431a4b418da2 0x2d16430816a9687 0x2d1e16b82dd0ea1) (w 0x2d2631e82590bd5 0xffa5a5c6d1167d 0x25142214b4d87aa 0x9ba5a7c5a9128b))) (q (q (w 0x205a498c3ed1262 0x28bc27f4b5186fe 0x2d563bd83e896a7 0x16aa5abc4c70a09) (w 0x2c3c5914947928e 0x2d3c3e184090e4a 0x2c844714b0f8b52 0x1c7c3ba83e89643)) (q (w 0x2d6e4e5816c96b3 0xfb25aec8a10d79 0x155422949099212 0x1a2c3574b5f8ace) (w 0x2d8e43b833696c3 0x2b0a53fc5f114fd 0x110a5b2c6d907a6 0x2ac25b3c7210f1a)))))))) (q (q (q (q (q (q (q (w 0x1b6418182f707a6 0xe6408f88f89563 0x2dae11e826c96d3 0x1ada5b6c74304e1) (w 0x21e43784b6f8c46 0x18ec2294b7182d6 0x2dc609b8b7096e7 0x1aaa440c94d1101)) (q (w 0x1f3c35d4b758d16 0x255430c86aa8f9f 0x1440ac4b77851a 0x2c4c37a4b7989fa) (w 0x1d2a582cb0515de 0xcea589c5790ade 0x15bc3ca487990f2 0x235c39f4b7b8af2))) (q (q (w 0x2d765ae87b691af 0x5aa502c3bd1409 0x2dfe1378b7d9376 0x8d438f8987068d) (w 0x261e1f689310eea 0x1f0c3bd8ae107d9 0x1b3a570c2e70b52 0x150c2d24b818922)) (q (w 0xc0c17b828c9707 0x2cfe59f83d2970b 0x4925c3c6750655 0x107428241b98372) (w 0x2e2e43085a89713 0x10d42804b8d82da 0x25164a285a0971f 0x16aa5c8c399065d)))) (q (q (q (w 0x2d8c3b84b9395aa 0x2e5e0868008972b 0x26da5ccc3130659 0x1d0413749b78e3e) (w 0x2e7608684e29737 0xca2498c23d1261 0xb3c3264a7794ee 0x2de65bc84fe973f)) (q (w 0x2248bc91707d9 0x1c943e54ba1899e 0x2e9604881c69747 0x2e9e30b8561113d) (w 0x2ea62be83c51211 0xcda5d5c4dd0659 0x2ebe09b8bad877a 0x16a25d8c41d09f9))) (q (q (w 0x11e42ee44838906 0x120e241847d88fa 0x3025d9c3dd0685 0x16a25dac0c3003a) (w 0x92c1a14bb78af6 0x273e09b89ce9773 0x178c5ddc4910871 0x123c27d84368bc7)) (q (w 0x3640cd44fb80a2 0x2efe06e84d0977b 0x16a25e0c4ab0b41 0x2f160fe8bc3895a) (w 0x304061801d013d 0x270e0fc89c2978f 0x1b6c1e983971461 0x2f263708a669463))))) (q (q (q (q (w 0x1aa22d9c5af0b65 0x2f363088bcb8dba 0x1fa5e7c55909cd 0x2f460c18129000e) (w 0x1e1a5e9c29f061d 0x2f4c358478787ae 0x2e144b24bd3880e 0x294e529838f1572)) (q (w 0x2ac25eac7db0cbd 0x108c54d4ab18c72 0x163c02484389537 0x114a5ebc4ff0a02) (w 0x11c5324bd98976 0x2f6e48d85a494cb 0x1ac25eec61d0d55 0x1b543c34bdf8c3a))) (q (q (w 0x2f8636a89d08f0f 0x612529c6df14a5 0x21cc42d4be380ea 0x54c486850097cb) (w 0x2f9e2478438921b 0x16aa5f4c6250d79 0x10025f5c65f134e 0x2fbe5488bed87a6)) (q (w 0x2fc60bf80450309 0x17425f9c4c909c9 0x13925fac615045e 0x19ec3578bf78b9a) (w 0x16a25fcc3290cea 0x17425fdc1ed0aee 0xb3c5494bfd8b8a 0x2ffe09089f49527)))) (q (q (q (w 0x131c2804c018622 0xc4455a88649807 0x177e3e385de956b 0x9823e3c42309e5) (w 0x15944554c05809e 0xb5432c4c078742 0x302e29687ce9813 0x1212606c29f07fd)) (q (w 0x21cc315841f0902 0x121608d89f48903 0x2a6a607c39712bd 0x141c4774c1180d2) (w 0x305643984f09827 0x23ea60bc2c50d99 0x110260cc99907a2 0x15643584c1b8f12))) (q (q (w 0x307e2b584ee983b 0x2f6a4cac2151329 0x13c2610c5310ada 0x171433e4c23827e) (w 0x137c01684e0984b 0x26fe0f989be984f 0x16aa457c079115d 0xc545944c2983e6)) (q (w 0x59a615c32f0652 0x7fc0b34c2d81e6 0x30c61de83ec985f 0x30ce2ba83bf1129) (w 0x1eaa4e1c5751385 0x7ac4c4479d8f3a 0x15dc0f08bda9313 0x22b261bc149186b)))))) (q (q (q (q (q (w 0x13042df48ad8a1a 0x1b3a61dc6dd1873 0x8ac1974c3d8d0e 0x310631c86c6987f) (w 0x1b32621c7fb0d75 0x311e31f8c458b26 0x17c2624c3a10d61 0xe843564c4b8c8a)) (q (w 0x313e2b286ae989b 0x1a1c628c39f0d55 0x1cdc10f4c538c3a 0x315625b85c0843f) (w 0x1402448c89102cd 0x5fa62bc4ff091e 0xef43e74c598426 0x186c3584c5b83fe))) (q (q (w 0x13d644884f498bb 0x2246270846b09c5 0x169262fcb9507d1 0x79c2d24c6183da) (w 0x319617283ec98c7 0x16fa633c3cd160d 0x155c2734c69841a 0x13f402884fe98d7)) (q (w 0xef40f683ec98db 0x74c398876698df 0x31c609b8baf077a 0x1402639c6110ba1) (w 0x1a40b54c75809e 0x1b1c5cf86ca98ef 0x1c1611e8704973f 0x310a63cc07304fd)))) (q (q (q (w 0x23da398c1d30e62 0x310e26385090226 0x1ab263dc35b0d59 0x31ec0ca4c7d873e) (w 0x31fe3398c6c98f7 0x1ac2638c1e518e1 0x84c2de4a7b94f6 0xe640e14c818dc2)) (q (w 0x7941f44c83841a 0x38a643c3bd190b 0x5340828315099e 0x322e26584e09913) (w 0x19aa5bac61116e9 0xaac3104c8d8586 0x32462e285d2991f 0x23b2649c58b121d))) (q (q (w 0x122c3664c958dc2 0x31b40044c978912 0x52449987d09933 0x24ce33986a88fa3) (w 0x326e231846709be 0x197a64ec3bf066d 0x188264fc2eb095e 0x13346364ca18552)) (q (w 0x32964a187749947 0x1972653c2e70cbd 0xefc35c465d8fb6 0x32ae45c86bc9953) (w 0x32b625f80910189 0x297a657c3a711b9 0x199a658c687074e 0xfa2659c66f0916))))) (q (q (q (q (w 0x10e427e4cb583f2 0x46428488ee996f 0x32e626684fe91df 0x237247ac8f50695) (w 0x1b443544cbb8dba 0xd2265ec6870c22 0x156426f4cbf87ae 0x330e369889e9983)) (q (w 0x94c1a34cc58ab2 0x332608c832a998f 0x332e011802d0301 0x243602380491219) (w 0x2322666c44f0b31 0x4141954c0d981a 0x164c59d4ccf8456 0x334618883469677))) (q (q (w 0x2e82669c22b12b1 0x2e8628184ff086a 0x33561158313064d 0x199a469c2ef11a5) (w 0x1ac44b0863d05e6 0x3366017823299af 0x91266dc5cf0542 0x9162ee85e10576)) (q (w 0x2d8266ec5c51181 0x1bfa5b0c28d12c2 0x324a37fc4cb021a 0x2742649c54f099a) (w 0x4fc19b4cdf920e 0xa32671c87719c3 0x1ab435482a906ae 0x30b60ed8c2c99cb)))) (q (q (q (w 0x76013801d04ed 0x339e015801f04ed 0x33a625681eb0b51 0x3372675c61f0ba9) (w 0x12643264cdd8bfe 0x15d427742d185a2 0x1d9c4b484ee8933 0x227644e814919db)) (q (w 0x1dc4677c8a113fd 0x2d665ac816699e3 0x33ce036842310d5 0x1aea67ac3d51771) (w 0x4e45554cf78afa 0x94406c815a99f3 0x33f60ef83e899f7 0x242a51ec2591479))) (q (q (w 0x271c35d490b8dba 0x19c0b649c79142 0x3406486818299ff 0xcaa496c7611259) (w 0x8bc4dc4d038cf6 0x341e31c89d09a0b 0x177a684c119187d 0x197a2efc8890c4a)) (q (w 0x11b420d4d0b8956 0x4b420e8ac89a1b 0x343e2a185aa9593 0x3352688c4ad0b55) (w 0x7bc0b64d138716 0x12ac2a185a09a2b 0x268c1e98a449a2f 0x10da522cbef1522))))))) (q (q (q (q (q (q (w 0x2fbe46085eb0922 0x12a268cc3170685 0x1b4452f44a98a72 0x347633984e49a37) (w 0x347e09f8c330931 0x2ae2690c20f0809 0x12242e14d238c82 0x349e22c85489a4b)) (q (w 0x13ba694c3d717c1 0x1e40c24d2b825a 0x34be017841a9a5b 0x19ba698c6190d61) (w 0x29ea699c6170976 0x13042e04a7b8aba 0x141c55b4d358422 0x188c4c94d37898e))) (q (q (w 0x60c1fa83489327 0x323e2398c8e9a73 0x341a629c6d518a5 0x119464d4d078da2) (w 0x32c63688cb09937 0x1be2446c5511119 0x77c3cb46f981da 0x1f7634387dc8f2f)) (q (w 0x2ea269dc4b517b1 0x1b645224ba983da 0x2cfe36c8b3e948b 0x12024cac6e11329) (w 0x180466b44818b0a 0x49c002812a99af 0x4ae18a8cce824f 0x2b82240c4a10901)))) (q (q (q (w 0x88c58b4ae183fe 0xc00381b8999f 0x14bc29c844a8373 0x2bfe0788afe9a7b) (w 0x2fda657c55f195d 0x1ab43588b1d0ce6 0x2c7608f83a70aca 0x34fe11f805b04d9)) (q (w 0x30e26a0c6d31295 0x8f419c4c398dae 0x1a242aa88f09a87 0x297c33885d09a8b) (w 0x11b43584d478c22 0x34be2358d2e9a93 0x352e211813309e1 0x59a288c5110b79))) (q (q (w 0x108c2ee4d4d9126 0x3546343867c9a9f 0x354e30c83a50d61 0x4a26aac13309dd) (w 0x13c26abc0070006 0x4845cb4d598846 0x356e1488220972f 0x5fa5f1c11517c5)) (q (w 0x6126aec14d020a 0x323a6afc50d0426 0x275c2ea80310c06 0xcbc539839b0832) (w 0x358608c80790452 0x358e2be85771095 0x13ba45ec8bd09e5 0x9da6b2c1490b12))))) (q (q (q (q (w 0x1cc469828d049a 0x8ac19583150012 0x46468483970716 0x28942f84d099ac2) (w 0x349669285bc944b 0x14126b0c55f0d5d 0xaec32f4d678b22 0x141c66042b18562)) (q (w 0x22e645c8a1a9ad3 0x35ae02280490a05 0xcea3fac7f50d79 0x1ada6b6c3cd0292) (w 0x16144714d6f8afe 0x12dc22945858afe 0x18743544d71897a 0x35d633b84e49ae7))) (q (q (w 0x4e46bbc1e502d5 0x16a422c85a49af3 0x35f624f88e29af7 0x211a642c3c51909) (w 0x33da6bfc80d0a12 0x1d243d74cf7878a 0x7523d7cd270e93 0x166201cc1d30072)) (q (w 0x51c2774d278a3a 0x360e44283469b03 0x94c6c2c5ff0bd5 0x2d543fe4d878b8a) (w 0x33de1e28cf716ab 0x1cc0c14d8983da 0x22be45787990012 0x2e0a6c5c6fd0895)))) (q (q (q (w 0x55427f4b8383f2 0x11ac6a44d8d899e 0x348e6918be09a93 0x363e13f802104f1) (w 0x170a6c8c6750d51 0x71a6c9c2130a16 0x23326cac2ab0552 0x22c05d48cd82a6)) (q (w 0x35326cbc075159a 0x366e0f28d998272 0x3676143828b0755 0x367e2b9856d0f29) (w 0x25c231ac2b70c69 0x25c61a487e50496 0x21626d0c9070d9d 0xef419b885991a2))) (q (q (w 0x368e2058d8a91a3 0x106c011802d0309 0x369e09084e49b4b 0x36a6338867906cd) (w 0x6fa6d5c2351491 0x8d42f841bf813a 0x36be02484369b5b 0x17a26d8c5fd0bd5)) (q (w 0x6126d9c5eb00a6 0x9ba6dac18301a2 0xcd26dbc3350ec2 0x1c940b44db9847a) (w 0x36f613083429b77 0x30161a18c050689 0x2ad655a83111b79 0x30b26dec1171abd)))))) (q (q (q (q (q (w 0x45c0c24dbf8e46 0x29be0368a6e9b83 0x17c41a5841d1389 0x370e016841a938b) (w 0x37162e88cd90b9d 0x602520c04f1481 0x13ca6e3c14d020e 0x1dc2619c5751866)) (q (w 0x37261f68b099612 0x35a26e5c55b0b7d 0x131c6134d69898e 0x108c60a4dcd8ab2) (w 0xdac1ba87529b9f 0x374e5f287709ba3 0xdbc6eac37d11c5 0x37660ff83ec9baf))) (q (q (w 0x7946edc13910d1 0x377e03682709bbb 0x1f5263ac05318e9 0x14c21c47d58ea6) (w 0x378e31488e29bc3 0x338218fc31f07dd 0x46419449239246 0x379e3e28d4e9bcb)) (q (w 0x4fc1df87b10d79 0x176c4a74de98aea 0xefc6f485751866 0x12ac470494f827e) (w 0x30ce10d832091c3 0x37a62be81e71171 0x37ae25585750b41 0x37b61f689cb1af1)))) (q (q (q (w 0x286a6f7cb5b07dd 0x60a49ec423127a 0x13421c4df180de 0x37ce0158232809b) (w 0x1ada6fac13102cd 0x1f326fbc5790c5e 0x1c5c25947cd8e16 0x110c22f85aa8967)) (q (w 0x1bcc3ab4717894a 0x37e6176806300ba 0xf9a6fdc06d0885 0x4f437e4dfd85ce) (w 0x18b43a64dff8266 0x380e02884369c03 0x16a2702c2e307cd 0x14e42d54e0795aa))) (q (q (w 0x91c38a87389c13 0xf0c1dc8750848f 0x383601181849c17 0x3122707c02309cd) (w 0x2792708c6e10abe 0x8d419d4e13823a 0x385e011841a9c2b 0x16aa70cc2990cc1)) (q (w 0x1b4c5654e1b8a5a 0x2c5c01581249c3b 0x19c1384e1f962a 0x32be36e8cae80cf) (w 0x356e1368d5b04dd 0xe1a710c2eb0cc1 0x157c2884285850a 0xd2a1c3c20d0dc2))))) (q (q (q (q (w 0x1b8420188f3131a 0x388e08889028a23 0x38961cd86e1080d 0x17b2713c3d70689) (w 0xf541464e2984ba 0x38b61a28e2b87a2 0x9c2598c00d1661 0x389200bc00d002e)) (q (w 0xdd41904e2f8426 0x2c6c2884e31843a 0x2c6e1e386ba8a23 0x1aea719c61d0ba9) (w 0xaec32d4e35869e 0x2af215dc2d904de 0x1d3271bc5fd0c72 0x1d3271cc2df05b2))) (q (q (w 0x92271dc3b70782 0x107c211844b0e7a 0x1cf63258d408493 0x2b1a0cfc19f07c9) (w 0x184446e83691866 0x38f61eb8b009867 0x87610e83810641 0x36c271fc6390d91)) (q (w 0x1b2a6d8c5c50c72 0x19c42e74e4187ae 0x39163238d409c87 0x1002723c5fd0b9d) (w 0x1982518c2131462 0x6841f44e4985ce 0x171472341a1834a 0x392e0fb85aa9c8f)))) (q (q (q (w 0xc441eb8a8b1809 0x2a263718a889c9b 0x1b1a727c3bb0ea1 0x61c0674e518ce2) (w 0x394e1cb83d2819f 0x2fb272ac405080e 0x395417782fb1346 0x1b5459f88ea97db)) (q (w 0x344c4694b3f8736 0xf444694e259c4a 0x259272ac4070802 0x39541c78ab911a6) (w 0x395e18987e892cb 0xd0a72cc61d1191 0xa3418b836719f6 0xf4122497192e2))) (q (q (w 0xc60448030807b 0x1d42122c5ff1921 0x2552648c36b06ea 0xe9c61f4cfb8c82) (w 0x8ac72b832a9cb7 0x397e03d81849cbb 0x2662458c9611161 0x8ac1224e618456)) (q (w 0x399636d8bec9cc7 0x5aa458c6d31161 0xf74672405980b2 0xbcc17f828c9ccf) (w 0x39ae09c8c2c9cd3 0xffc17782fb12e1 0xa84358497187ae 0x42408d80089cdb))))))))) (q (q (q (q (q (q (q (q (w 0x239618888e48213 0x199a737c61b1b21 0x39c6300863905fe 0x335a739c311198d) (w 0x19e44604e758c22 0x11e42254e77998e 0x16a45758d7b1bfe 0x57e2ba815f01f2)) (q (w 0x368a23cc60304fd 0x3e437e4da3881e 0xb0c13b4dff81d6 0x28dc6c34e7992aa) (w 0x180473b4e7b99ba 0x180c3088e429cef 0x2ae45e94e439116 0x39f622c843c97a7))) (q (q (w 0xe3273fcb850805 0x395672a8a4705de 0x2032740ca370bd5 0x197a741c81701ea) (w 0x4b45554e85934e 0x13bc0af84ec9d0f 0x2aa20afc9691186 0x38b41f04e898f32)) (q (w 0x268a745c3111356 0xc9473c4cf599ea 0x33d61888cf49cf3 0x9fa50dc7fb1435) (w 0x1c044ff4daf9b5e 0x3a1c73988510846 0x1c061158b17106e 0x92c3808bb310ad)))) (q (q (q (w 0xc4442a8e6112aa 0x1e9c3e48d4e8e03 0x39825d9cd590c4a 0x19fc3804cf599ea) (w 0x18f42f547019056 0x39ce25e84529a9f 0x308a688c2011a21 0x7b45ed47038e06)) (q (w 0x170a611c1490aee 0x190c3354e878982 0x3a3e02380089d1b 0x3a46240841f1835) (w 0x3a4e30886030ba1 0x39ba74acd5910a1 0x164c2c684530aba 0x1b4c115832b1cba))) (q (q (w 0x9dc73c8c169cbb 0x255430d824d0f6a 0x1a1c11588cf0d52 0x234c7174e6f8da6) (w 0xe9c5264d139a26 0x39e630e828c949b 0x2aaa74bc9b90519 0x344c41b8aab8292)) (q (w 0xc9c1c987e89d33 0x39bc2ae87b51cae 0x397408a800900e6 0x20cc74c88570da6) (w 0x3976689812b0456 0x255466a8a6d1d2d 0x39be13e82810582 0x213474bc53d186d))))) (q (q (q (q (w 0x20cc52688171cba 0xefc5ac4e5d8456 0x20dc40b8e8303e2 0x20341b4839b074e) (w 0x17fc4b48e949d33 0x106c19b85d30ece 0x358441b861b077e 0x19d418a812514c2)) (q (w 0x3a641978a6d064e 0x8ac33f885509a6 0x2142092c80d027e 0x174c42985ff1766) (w 0xcbc536802d1d26 0x203409f822b1d32 0x49633f8855024a 0xda41cd88d1106d))) (q (q (w 0xa342c9873c94c3 0x153c2ae861d08a6 0x298466a88cf1192 0x1a1c36988d9102e) (w 0x19fc42a812510ae 0x496419880d027e 0x205a39ec20907f9 0x298609f83a714c2)) (q (w 0x12ac2bb81e71239 0x29845368e9310a6 0x2134406813f0456 0x21544198e5d024a) (w 0x1742092c7010cfe 0xcba380c5d31a1a 0x1fa24d2c111134a 0x1fa619783930736)))) (q (q (q (w 0x39ba530c77b0fc1 0x36ec3d54bb38456 0x17440168d0c99ab 0x10a44f04d0d8ba6) (w 0x2f6a6b0c5730946 0xb546084dbb83ce 0x298653083ec9823 0x20aa6ddc5771b75)) (q (w 0x17bc4284125824a 0xbac4db816a9cbb 0xb6c1f64e6f80d2 0x3a560f8887c9d27) (w 0x3a6619b87a51421 0x11025b3cb6702d5 0x7ec7374e9b8f1a 0x3a7654b89549cdf))) (q (q (w 0x1c6a72ac20d1ca9 0x1cc0044dcf9b9e 0x4ac3018bb300f2 0x3a7e3228d408257) (w 0x214a750c5ff1a19 0x29b46864ea38256 0x1e746ac4ea5987e 0x12447348dae8f3b)) (q (w 0x331c73b8317110a 0x191421b4daf84a6 0x3a9e34181249cef 0x22754c57718c1) (w 0xb041324eab935a 0x3abe11a83389d5b 0x22762bb83bd1139 0x1832758c3190011)))))) (q (q (q (q (q (w 0x15d449e460d8f9a 0x87e10f8e3a8f9b 0x20ca759c6f51c75 0x12ec2e14eb5914e) (w 0x2d6e5ad83e89d6f 0xd1a75cc1e502cd 0x25ac3cd4ebb8296 0x10a46c548a39146)) (q (w 0xb3c1a444298856 0x213275ecd871cf6 0x20dc45d86e10aea 0xb8c1f74ebf8d2a) (w 0x153c2ae84529d83 0x3b1624584529d87 0x22c2727c3b51c9d 0x16246cd48b18abe))) (q (q (w 0x3b2671e88569d8f 0xffa765c56b0b12 0x3b3618486191c56 0x3ae24b8c68712e1) (w 0x2bb42144eb98272 0x1ab2214c4ed0952 0x269c2d44ecf92c2 0x296457b49a78cae)) (q (w 0x23ca52cc5750292 0x1d041384af78586 0x3b460358a708e83 0x1b2c769cc5307a5) (w 0x1b2424a8aca9dab 0x1f6c6854ed78d0e 0x263e0fe898e9db3 0x356276dccd509dd)))) (q (q (q (w 0x76c6a64cd599aa 0x301276ec1390b12 0x1932602c3430dee 0x18641e94edf8596) (w 0xe7c1cd8cd89dc3 0x232266cc5cf0ba2 0x114a771cd071dc2 0x22ac2388ee58a3a)) (q (w 0x3b5c3238ab91192 0x314c1e98acb17c2 0x3ba6341882a9dcf 0x38aa775c25d0011) (w 0x44453349d593aa 0x30dc40b4a67840a 0x1e647164eed94ce 0x299c74b88169ddf))) (q (q (w 0x2a841178eee9d2f 0x3a5c4198311162e 0x3bbe40686831056 0x275620089d5080d) (w 0x2ae47158a751479 0x27562e289d5073e 0x38bc2008c191d69 0x84c341882b0736)) (q (w 0x3b9c42b8eef109a 0x238a53ac851101a 0x4b44324eef8c5a 0x30d661b8c351066) (w 0x21c43b48e151109 0x13bc31188170f56 0x20cc0a48a59186e 0xcca52cc3b31c56))))) (q (q (q (q (w 0xff4419805705aa 0x4b41d988650306 0x21cc45084ef0d76 0x37ac3e187b70e8e) (w 0x239c5f88a2a8667 0x14f440b8111149a 0x30d2199c39b0666 0x8141fa88170a7a)) (q (w 0x143c341882b0666 0x22ec75f8853109a 0x207c53a86df0dc2 0x13a42698ea7101a) (w 0x3b8433343338d2a 0x29d655886391a0e 0x2c54432816f13a9 0x3bb4682883314b2))) (q (q (w 0x205c29e85750b8a 0x13520b7c5f314ce 0x352420d49d5801e 0x18442e885cf0462) (w 0x17cc2fd88530b8a 0x344c0b7884c94b3 0xe6c2698a59103e 0x30fc1158d0c82df)) (q (w 0x17cc2fd881f0b8a 0x29d40b78856986b 0xe6c61a88530dbe 0x203442886831056) (w 0x5be19985f309a6 0x36ba199cb751709 0x29d6129827f02ea 0x2f8261fc8d304fd)))) (q (q (q (w 0x2f867698ab90c8e 0x305a682c6470bd5 0xffc2b4830f0a3a 0x21260bc213041e) (w 0x20ca042c1ad010e 0x21341178e971c56 0x19d41ff8e2f064e 0x21e5ba8a5f170a)) (q (w 0xecc41981490f39 0x84c71784011832 0x21c42987cd109a 0x297c2388c16810f) (w 0x22ac3c98c531da6 0x21c42b86871192 0x21e53384d304ce 0x207c09285f51d45))) (q (q (w 0x5bc341882b010e 0xe6c7744087901a 0x1f344264087810e 0x1b7c37088bb10a6) (w 0x21e0b78695010e 0x17b2092c2c51479 0x2c5475a416f9d02 0x38ac1a1479381ca)) (q (w 0x299e30d88c88f3b 0xe1e26983871d05 0x13a41c385771099 0x1d6c19043878ad6) (w 0x199c31e8ab88eb7 0x1b43c98eda982f 0x21c7748589027e 0x17e452c885098a7))))))) (q (q (q (q (q (q (w 0xb540ec8b3494b3 0x8bc71583ff0802 0x2c5c10d806d0736 0x296462988330f26) (w 0x3ba41cd808709a6 0x17cc1158ea494b3 0x134c52c881f1d4e 0x13ba52ccee90736)) (q (w 0x1e4c09c81e7142e 0x17d4428479380da 0x3a9c61acc35142f 0x214c4268793103e) (w 0x296436f86e11d7e 0x3ba41cd808709a6 0x33541c388748f27 0x57409f8ee710a2))) (q (q (w 0x6e451a438780da 0xe6c58a8aaf0f0e 0x2cfc42941b99166 0xe1c40f8ea7186a) (w 0x3ba41cd81b91066 0x1a5426988bb10ae 0x21e3c9808702ba 0x39a41ac83570685)) (q (w 0xd6630c8e708373 0xe1e146885f1a09 0x1ab2043c087106d 0x186414647938aaa) (w 0x1a2c5a486b114b3 0x199a59fc6ad0ce2 0x199a61ac619053a 0x190466f4c538582)))) (q (q (q (w 0x199266ac9610752 0xb2c6294d058c86 0x18fc77286ca98a7 0x186430b8cdf120e) (w 0x1b4434388c90d5a 0x371414d85d09a27 0x1a242aa86ae8537 0x38562af88ce9b8b)) (q (w 0x337a5fec5fd17f9 0x19344e84e698c8e 0x39c63458e7893a3 0x159e30d85670d51) (w 0x2fa273cc74b1c15 0x183a4a6cdb9129a 0x16c0b5445b88b6 0x7fc0368b8c80b7))) (q (q (w 0x266e0ff899a97d3 0x25843568e710d61 0x274676b89d09ce3 0x37be03681f11bdd) (w 0x39b630e8e6d1371 0x3242740c2a10ba9 0x25fc55d4e9785b6 0x28f200bc00d002e)) (q (w 0x189c6f1497f8c8e 0x3a8e46383ee9bc7 0x1d1443988c30851 0x26ca214c5770e7e) (w 0x13ac4e6473f821e 0xb9c0ff899b17d2 0x14940cd44eb8956 0x38429384d08337))))) (q (q (q (q (w 0x38618b896706ce 0x2332268c0290ed9 0xc4455045278a12 0x23362838dcc8edb) (w 0x34ca4b3c6d31675 0x14246e349b38dba 0xfc61f88c189543 0x3b42067c0ed019d)) (q (w 0x15f44c440ed8bf6 0x2cee3688cd49313 0x395a518c6db1461 0x1b7c7664c198622) (w 0x25be33a896e99ab 0x25c2699c4a11d21 0x18046d749718daa 0x92621282489b5f))) (q (q (w 0x2fe2473c3a711cd 0xe9c08f832f0aca 0x365e1078d9697f3 0xcda6ddc1391b75) (w 0x1c6a6e3c8770766 0xef45004dcd8e12 0x395e43d88869403 0x197a748c4870bd1)) (q (w 0x1a2c52c445b88b6 0x258452cc6ad0d62 0x7ec034816c9d4b 0x36bc2488e029d9b) (w 0x21a6d7cd8719ba 0x380e42b880d1d8e 0x2f6c3db812d138d 0x205c29e81f91386)))) (q (q (q (w 0x215c2ba8ee91c46 0x20cc4268e03010e 0x3b460f2880c938f 0x3baa76dcb2b103d) (w 0x8bc54c4ee1820a 0x3a741888a5f064e 0x1b74701876d0f32 0x271e4e388331dd2)) (q (w 0x1de447ac23511e9 0x35343918a09025a 0x380e40f8edb05ce 0x380c1158ea119a5) (w 0x134c49e88510b8a 0x1612669c8570622 0x1ad414b8ca7094e 0xfb41f783b90786))) (q (q (w 0x1c8c59a87db0ef2 0xb9c03685fb0e42 0x334a35ac81f1db6 0x20cc42b80870b12) (w 0x20344e388531dd2 0x334e043880d03ca 0x1e641f08ee1068d 0xf8c49e88510eda)) (q (w 0x21c4e388530622 0x3ba44198cd310ae 0x215c45388570b12 0x2ecc4ae8e16938f) (w 0x18f44aa4bb39cc6 0x106c25d8d490cca 0x17145fe85cf0462 0x334e30886dd0bfa)))))) (q (q (q (q (q (w 0x17d442885c51765 0x337a5d9c22b0be6 0x2d2c3688d1319f6 0x20cc44e80869697) (w 0x33ee77489c71696 0x21d44268cd310a1 0x20cc269814919f6 0x33ee77489c71696)) (q (w 0x2144211823d1401 0x33ec2b58c411403 0x20cc3688687010e 0x3ba44e388531696) (w 0x366c095880c99f7 0x214c67d881f010e 0x108c4514cfb9dd2 0x33ec2b58c4110a2))) (q (q (w 0x214c3688b4b1066 0x271c3438ee9010e 0x2aa44aa895e9147 0x20324afc311152e) (w 0x2aa25a5c0871b36 0x2a543cc8327045e 0x3ba41888b4b0eda 0x39625a5c9c70da6)) (q (w 0x1b2c1ee890712aa 0x59a5a5cb4b0ad6 0x1c4c3bb4cfb83e2 0x257c77440b98172) (w 0x18da689c12d138e 0xeec20f86378faa 0x342c7248299076a 0xfbc1f6885b09da)))) (q (q (q (w 0x1ef43bd88730fb6 0x17ec2d487c30f6e 0x20ca3eac4ab05ce 0xaea689cd130292) (w 0x1d0c3ed82490c1e 0x2cd4390840b052e 0x28242b9856d16ce 0x13ac03681671336)) (q (w 0xb9c2fd81ff17d2 0x1db43cc42bb8956 0x1a5415d880d12be 0x228c4e38ee9010e) (w 0x2d2a15dc8331a26 0x20cc15d884d0da6 0x207c4e386871dd2 0x16841d388a88577))) (q (q (w 0x1f6c3db88171c92 0x1f543d3887303f2 0x12ac04385fb09de 0x1a1c3598ee90aee) (w 0x207c68988a3138e 0x1da45d644eb8576 0x344c04384ef0f56 0x3a7c500456d8576)) (q (w 0x233c2a7855d08a6 0x77c5ca83e506d2 0x205c2b6856b077a 0x13ac42686d311b2) (w 0x207c1738d130576 0x271c3438ee9010e 0xe4c5cc42bb9146 0x17144dc8d0d070e))))) (q (q (q (q (w 0x17cc2fa88510456 0x134c45182bb1d4e 0x24da15dc9c71dd2 0x1edc7034387847a) (w 0x13bc5ed88730a5e 0x37fc39289c889d7 0x4fc27784eb0f56 0x15b671a838889d7)) (q (w 0x37641f482d705ba 0x1de43fd83c503fe 0x203407d80f502be 0x15d440f82bb0d2a) (w 0x2d1c1f5415f810e 0xfc37d83c50792 0x25ec5ed877b1142 0x14f41b487c30f6e))) (q (q (w 0x3fc07789c303f2 0x388c18888170652 0x21c2ba82bb01ca 0x215c0af8ee91d6a) (w 0x368201fc81f109a 0x191c1a585f109f6 0x1714070828d04b2 0x34fc58c40e1920e)) (q (w 0x10a46b0852f0a72 0x3ac07c81391b76 0xc4407088510bee 0xaec269869509d2) (w 0x214c1d381ff0d0e 0x13aa070c0871962 0x214c07088330aee 0xcbc10d8cb1045e)))) (q (q (q (w 0x203474181ff074e 0x3ba404382bb01ca 0x36c2070c81f007e 0x3a22077cd07058e) (w 0x3fe188876d1356 0x20ca0afc07502f9 0x39407080ff113a 0x21c01f8ee90576)) (q (w 0x33b46b6403f909a 0x1c0a070c5890292 0x25f2214c23d0846 0x18b448444eb847a) (w 0x67e0cf81d289f7 0x20ac1d38a5111e1 0x203474180fb0abe 0x14be01f82bb01ca))) (q (q (w 0x18fc33582c30d99 0x3b0c4aa8593096a 0x14e63088cbd1192 0xb5476184b50cd5) (w 0xda454c83e5179a 0x1db44d583290f32 0x3823eac6110622 0x188c3ea8833047a)) (q (w 0x1e9c3bd87c90bba 0x17e4211885b0f56 0x16241e28cd310a2 0x205c0ef853910ae) (w 0xaec07284d3195e 0x3ba4297881f007e 0x1ccc0cf40e1810e 0x77c27787ab0ef6)))))))) (q (q (q (q (q (q (q (w 0x1b2c7618ce4833f 0x67c2b58e451d3e 0x5241de84eb10a2 0x3fc46c8833102e) (w 0xfc15d80e50d0e 0x214c1738ee90a5e 0x21e043881f01c2 0x1db419487991d39)) (q (w 0x215c45388330622 0x14bc15d80e5010e 0x1e8c27740879dd2 0x7942c483c507da) (w 0x1b4c42b880d0272 0x207c370883705ce 0xfc04386dd10a6 0x67e3ed876481c3))) (q (q (w 0xf82297c88910a1 0x229c419876d0f32 0x215c15d80e501c2 0xfc04386e10da6) (w 0xb6c3a9403f9dd2 0x39472d408785c6 0x386774803f0576 0x384741812b007d)) (q (w 0x214a070cee90576 0x3a9c77480e11766 0x1aaa01fc03f09a6 0x18e44838619186a) (w 0x38634386d11a0e 0x2ff2095c4630835 0x241a15dc5c519b6 0xd663688d0706b2)))) (q (q (q (w 0x188c1a583b30d79 0x4b42f685ef0cf2 0x22844ad84ef083a 0x335a29cc57510e6) (w 0x1e8e36e86110abe 0x1f564aa8af50519 0x1d4244ec6710d59 0x353227dce0b09f6)) (q (w 0xdd427d41338266 0x205a27dce9706d6 0x228e1b483771c2a 0x1af46bd849f1cf1) (w 0x22842ba8d6f17d2 0x5b439287c30e36 0x2fa2454c1ff00da 0x215c2ba88a91326))) (q (q (w 0x17f430880e10536 0x146412440e18b8a 0x284438b8be90562 0x17ec4cd84ab1412) (w 0x38c4070885305ce 0x23f43c687db0f86 0x5b438e87210e4a 0x38641981ff00da)) (q (w 0x17f430882bb1975 0xd2435a8d2a8493 0xfb445183b310ae 0x8d4439877907de) (w 0x3b6c504871b0e46 0x92442981e505ce 0x2104070884d0ab2 0x20ac40f8833007e))))) (q (q (q (q (w 0x3a142d440e1901a 0xaee08589ee8563 0x59a35ac3d71dad 0x159462448a390c2) (w 0x23265f088aa9153 0x199c446841316e5 0x17f430885cf0536 0xfc42088530b8a)) (q (w 0x1b42558b8c8537 0x257e715876e926f 0x15dc4068937103d 0xa6e40681e70536) (w 0x214c40f8ebf126d 0x38441b829b0dbe 0xac273429b901a 0x20340f3829a92f7))) (q (q (w 0x21042ac82488537 0xbd44794249807e 0x181c56348f38806 0x2cd433084090436) (w 0x1b417484af01da 0x2654426497d8bf6 0x1e344be8803106e 0x20dc37087210fb6)) (q (w 0xfc420884d0ab2 0x207c12488531db6 0xf544794249909a 0x200c40b83a11ce2) (w 0x156441981e303b6 0x76441b884d0dc2 0xa6c124803f1082 0x386070880d1066)))) (q (q (q (w 0x227a124c06d1309 0xa3214dc6870f82 0x3a5c1f647c184b2 0x2616705897d87d2) (w 0x17524c9cc1f0b75 0x38aa4e1c61b0826 0x2bdc20349c78c3a 0x126442b49ef8802)) (q (w 0x15dc6cd88369403 0x15442b0845294a3 0x2a66161828c8ac3 0x214a57aceb9106d) (w 0x29444264af78956 0x2d2e2b28e7494a3 0x17145ccc25317dd 0x2ece6428856975b))) (q (q (w 0xd6659f835906d2 0x156446789ff10ad 0x3532467c03f1082 0xecc34386cb0ad6) (w 0xda46428b5910ae 0x1c8c4508779119e 0x4e475c81e50e36 0x367473d48cf906e)) (q (w 0x12bc74d872097b7 0x215a5f4cecd00d2 0x20dc46786d31d8e 0x335433748cf94a2) (w 0x247c24e8af70612 0x25c6274897110ae 0x85c61f80711759 0x25944b883a1071e)))))) (q (q (q (q (q (w 0x85e274884d04a6 0x22ec42984ab123d 0xf8c34a82170dbe 0x4e40f385ff109a) (w 0x2a4c51b4217909a 0x227433a85eb1182 0x3ac2460c2530d5a 0x24141a18d8f008a)) (q (w 0x2ae41f983f7187e 0x94c6d788c1071e 0x1b844b285591192 0x13a442082170bfe) (w 0x3844678833007e 0x85e1718e0a81c3 0x1b4c458829b1cd1 0x6d405d48b18ab2))) (q (q (w 0xdb41bd8750836b 0xfa410b83ee9183 0xdc41c08750842f 0x25c62c48918919f) (w 0x261410b82831921 0x94c2ff8538842f 0x188c52484ec930b 0x2032524c6bd09db)) (q (w 0x4fc48c40e181c2 0x2bde43b879a94a3 0x20dc5d6ceb90e36 0xa441f74bef81c2) (w 0x2942148c3750642 0x17fc13d4a518aea 0x1ff435d4c1f8436 0xecc67085890ed2)))) (q (q (q (w 0x21042ac86e111e6 0x39ac40b4c35807e 0x7644018c350742 0x5a4034813f02ce) (w 0x21cc6b24c35827e 0x30d661a871b187f 0x213409f81e702cd 0x294438d4c49986a)) (q (w 0x30d661a884d1892 0x3b5c0f983b31cad 0x205c2ac8561109a 0x22ec42b8c071192) (w 0x2fbc1f18841186a 0x38401f813f0d2a 0x3b5c2b040e19056 0x30d62ac88c897df))) (q (q (w 0x392224cc8730931 0x3844064c498956 0x32162b28ece81c3 0x2042658c6490be1) (w 0x12442294bdb97b6 0x217c20985ed0bd6 0x19cc345868909ca 0x2712669c5ff0b8a)) (q (w 0x25b4338867516de 0x1ab24b6c8731142 0x17147368bdb19a6 0x334a4e2c5ff0ab2) (w 0x13245fb4b6f8ab2 0xb14532845304f6 0x361c73d8b990922 0x2e662ff85c519ba))))) (q (q (q (q (w 0x217c5cc8cf9105d 0x1ab43548567072a 0x17fc73689c516de 0x1acc07284e90b8a) (w 0xe562ac80e101e6 0x3cc1ca87a3102d 0x205a1cac84d01c2 0x82c61d456781e6)) (q (w 0x20be20984528f47 0x1b409c88931af1 0x162442fc837103e 0xe5601f8841072a) (w 0x214c4c281ff11c1 0x224e2ba8833106e 0x204229cc2530a71 0x15941ac48119696))) (q (q (w 0x14e43b88817106e 0x3cc44986011022 0x35e21acc39501c2 0xd6442f453980da) (w 0xfc42083950aea 0x174212886886b3 0x1bec6788216872b 0x162409c81e5072a)) (q (w 0x3a407b883710a6 0x1b74426481181c2 0x1aba408c3591022 0x353c2f589610cc6) (w 0x23da331c6730cee 0x205c2b286630a26 0x18042ce84e904a6 0x1bac07980e51066)))) (q (q (q (w 0xfc42086b30b3a 0x198c2ba885e8cc7 0xd6607083591022 0x23ca331c20d13dd) (w 0x71c6ca886d1c56 0x83428948118742 0x19cc27288f71022 0xe842b288a90d5a)) (q (w 0x13a44198841102e 0x38407980e5007e 0x2464470481186b2 0x214c42681e70272) (w 0x2aec28989f890bf 0x217a449c06d0bf6 0x204437086df1d7e 0x282a1acc35907c6))) (q (q (w 0x4f402d4811846a 0xe5609e839480b7 0x25b21acc3591055 0x1ff44ff485f84b2) (w 0x4fc47bcc9d0ed2 0x28024b6c359106e 0x15d409f86b3112a 0x198a44ac84d079a)) (q (w 0x2254331c3a10dc2 0x205c01f88410aca 0x384079835912da 0xc7c13843599056) (w 0x22560fd8c76863f 0x12662d484990f6d 0xfbc1f483b9168d 0x22c6458885692db))))))) (q (q (q (q (q (q (w 0x21324c2c4c9105d 0x3cc1ac88171162 0x2052458c83301c2 0x248a40ac819186a) (w 0xda441b81e5077a 0x205c42688571c2a 0x206607080f306b2 0x301c2b28663109d)) (q (w 0xd644588819102a 0xfc42080e101e6 0xa6c7348c848cc7 0x215a40ac6870aca) (w 0x2cec480481986b2 0x224c66e881e909f 0x27843dd841d1286 0x7fc09c857717f6))) (q (q (w 0x301c42988370956 0x1594072859d09d2 0x38433188190ace 0x2ebc3d28bfa9127) (w 0x214c41988370956 0x198c2b38c071126 0xfc420881901c2 0xda43b88c868cc7)) (q (w 0x1ab441b883319c6 0x159460388150766 0x205c34386d11a0e 0x384079835910ae) (w 0x38601f88410cc6 0xc7e3bd8747063d 0x20aa1accb8b02d5 0x182c700466381c2)))) (q (q (q (w 0x38e425386610cbe 0x360437a44a78f2a 0x16a438c81008c17 0x198c40641019af6) (w 0x17ec00c80168cbf 0x662a088e2802f 0x198e25582e71d45 0x1e9612987991d79)) (q (w 0x17142c484ed0d6d 0xfbc3b888731142 0x207c12e82e703be 0xddc3d288570012) (w 0x205c4298107022e 0x22ba276c65f0226 0x12542dd46b7840e 0x110c2f8849d105e))) (q (q (w 0x9740be80570092 0x14342738409029e 0x2066014888e8f4b 0x12bc31187df194d) (w 0x1e9440185f10f1e 0x9742fd806f0092 0x1e64004881f02fa 0x81c40c86b70cee)) (q (w 0x138426584c9102e 0x214c2ac850d09ce 0x215c4b887708d6f 0x4b41d981df07d2) (w 0x206612983470686 0x3b43d282111005 0xecc1f387751286 0x1e64004825d0696))))) (q (q (q (q (w 0x17ec28684e70812 0x1064429881f05ce 0x132435b83771032 0x139c33d86770996) (w 0x21342ac850d09c2 0x27ba076c4ed0cbe 0x84c3708aa71572 0x45c3cc8559106e)) (q (w 0x20da276c65f01da 0x20e235bc50d18b2 0x1e962b58c810b12 0x20dc3cc82131c19) (w 0x14342768bcf0d6e 0x3b642680ed0cbe 0x16241e281df1b91 0x3b6076882a89db))) (q (q (w 0xf9c19082d5183d 0x359235bc77b0e0e 0x95403986b70f56 0xb9c3cb46b7877e) (w 0x205c1bb86b7103e 0x215c42988330012 0x39408381170226 0x205c44b87968d6f)) (q (w 0x332c10388330012 0x2f3c0bf81810996 0x143407686b7156e 0x2a405d46b78cbe) (w 0x206637089ee8f2f 0x15ac1e681491149 0x215c41b88331902 0x197c286855901da)))) (q (q (q (w 0x20ca35bc82b0d6e 0x4b4076885711ee 0x298c41948398d6e 0x3b441c87a510ae) (w 0x4b432f850d0ab2 0x2f62076c84d0d6e 0x15642e18d25111a 0x29d235bc6dd0a1a)) (q (w 0x94c35b8b3f0372 0x6e636e85590c02 0xf141bb8cf107d1 0x76442b8837102e) (w 0x3b435b82070426 0x1d4c5a147a58cbe 0x1e963d2884c9073 0x208417281b91035))) (q (q (w 0x1ffc2748aab09da 0x1adc103880f0422 0x20a435b88230cbe 0x197c07687a5105a) (w 0x6e601f884101db 0x101420382c71571 0x154426484de89db 0x1ffe7698ed68f4b)) (q (w 0x366a384c23d0e11 0x2f84771480f81e6 0x2086244866a9037 0x7cc411c0f31a99) (w 0x4e44114829827e 0x20b630089129047 0x5246708dbf0ecd 0x225e5d585d49127)))))) (q (q (q (q (q (w 0x200a077c0ef10a1 0xf4c69148a580d2 0x132433e48af873e 0x186414e866a9163) (w 0x32c63848f78912 0xa1c14483de8197 0x244e30d845287bf 0x5b2491c3cd1125)) (q (w 0x1594626475b8eb6 0x27164f1844092e3 0x222c7218689105d 0x27e610986b693c7) (w 0x1392500c67309bd 0x3a32531c5d51be6 0x29d61c78ab9170a 0x18fc66f88f71295))) (q (q (w 0x296655c8a5891ef 0x31da555c3d91889 0x16243e84b3f83de 0x2403787968fa3) (w 0x14341098d248f2f 0x2aae3258aaa9687 0x192412d84330be1 0x8ac33a83269697)) (q (w 0x48a5b7c39b11da 0xbd43cb4b8b81a2 0x309c55c84d1020e 0x1ab46b9897109c2) (w 0x114c34484c90f4a 0x2d0c2e18c9b098a 0x13462ac850d0426 0x1e96671871b1af1)))) (q (q (q (w 0x1ab42e486731981 0x33025ccc559183a 0x156441789131266 0x2eae1098a529267) (w 0x1e925ecc5931d3d 0x354c3ea47a5877e 0x2fde2c48ddc97b7 0x2ae2214c5f90851)) (q (w 0x83c5294c1f85ee 0x30ee3a58b46986b 0x316625285410b55 0xb5e1e182d707d9) (w 0x222c46e867119b1 0xc942724c718c22 0xbe41464ac7958e 0x221e0f9888685f3))) (q (q (w 0x1ab2640c25d0685 0x181c6244a019402 0x321608c84e49893 0xfbc1f482e31c9d) (w 0x13bc0a1860a9983 0x1d263a485488c17 0x277a56dc06115b5 0x228459249df80c2)) (q (w 0xdec16e83ee9997 0x175c2e2860499a7 0x1024303821b0baa 0x1ac543866104e2) (w 0x1bbc3bf4a8785d2 0x14cc2a08b188eff 0x16942998ad49633 0xf3c35e4ad58b52))))) (q (q (q (q (w 0x10141668ab8879f 0x1ec10780c3080e 0xeec74946bd860e 0x1d2c66accc11182) (w 0x33064608cc099af 0x110421e800f0821 0x3c3a78d9e801f 0x336e09f8d5899b3)) (q (w 0x338e07b80e90df9 0x298a4d0c4231341 0x18946f34a639d02 0x33c609c8c1499db) (w 0x2ee267ccaff1181 0x2ee633d8ab907e6 0x330267ec37719f9 0x33060f88cfb15fe))) (q (q (w 0x274a66dc87319b5 0x1ce439d86f315fe 0x1cee0ed816a8e73 0xba40334d078272) (w 0x255455687d480cf 0x2bfc4e986fa955b 0x2bfe23686ae93a7 0x1752689c9d30ea1)) (q (w 0x20da691c2310832 0x1c2c3aa4d2b8dbe 0xee4471475585da 0x9644aa8a348773) (w 0xecc43283431902 0x2fe440b81f1130e 0x23d450649878622 0x1c8439187430ef2)))) (q (q (q (w 0x82c2df48f585ce 0x131c28384fc9a7f 0x2af631d8abc9aa7 0x137a6acc82f1ad1) (w 0x342a6b0c4c7105e 0x8042d44d658bf6 0xef40f28dec9adb 0x17a4029825e9adf)) (q (w 0xb1c5274d798bd6 0xd6c0d88194949f 0x324c65c86ad01b2 0x211c2a785bd0d12) (w 0xd6c0d74d81807e 0x1a242648ab70a56 0x1a2435688410a9e 0x6be6c0854f0b7a))) (q (q (w 0x31ea295c0530695 0x2cbc1464d818d12 0x10e463e8b2f9c56 0x3640c980df0a0a) (w 0x11441068d81000e 0x13343448c930a9e 0x10e206cc6e10b16 0x1c0c980df165e)) (q (w 0xd6c28840df88a2 0x35cc71580df032a 0x324c0d7868909f2 0x37e2c5854f0dc2) (w 0x37c282815518f5 0x153c2668c930d12 0x1a2462686e10b16 0x36606c854f0dc2)))))))))) (q (q (q (q (q (q (w 0x37e412803f104d 0x211a0c9c58d1c81 0x208c41540d981b2 0x23b440b8589101a) (w 0x76437086890a9e 0x64c42b80d90426 0x21020cac6e10d12 0xb5454d435b807e)) (q (w 0x294c202880310a6 0x215c0368e2b132a 0x6540c986e110a2 0x57432f86ad073e) (w 0x1b84344854f11da 0x259440f451181b2 0x6560ca85110dc2 0x203442089f909a1))) (q (q (w 0xfc0ca84d18dc2 0x1a242a78c4d01b2 0x38ac20040d98dc2 0x65658b839b045e) (w 0x214c42b8ecb1279 0x1aa448986b510a2 0x197c1ad85591116 0x144637080d9032a)) (q (w 0x1b8433a8a8b1571 0x100c60888029047 0x215c4298e2b11e6 0x32ec30e880d10a2) (w 0x1a1c2ac88230d62 0xd6c37081950cbe 0x217c55645118a22 0x21440768c95162e)))) (q (q (q (w 0x2cfc434871b0846 0x16c471e885700d2 0x200c2ac81d90dc2 0x4e41068817042a) (w 0x3b62ce8ecb101a 0xe6c60e85cd1401 0x16c62ac86e1162e 0x2144034842310d1)) (q (w 0x16c640685b10cbe 0x16c2411c8d307fd 0x200c09c8ecb01da 0x144410a81d9101a) (w 0x1bdc1a140ed86b6 0x38ac1ff8333061e 0xc441cd86e1045e 0x2ada288c995162e))) (q (q (w 0x131c28388cd0246 0x2d4c2c789328b63 0x211c2638507119a 0x3b442086e101b2) (w 0x114c7618c5c81db 0x387c0aa8e2c8def 0x662412c311199e 0x5541a280e307a2)) (q (w 0x2f7a1e8c319099e 0x37842c784ff0b6e 0x209e37089651466 0xfcc413867317b9) (w 0x331c1a28e2d068e 0x2ae2413c6e112ca 0x1ab242fc3f3120a 0x19ec42f85b314b6))))) (q (q (q (q (w 0x1b844b288270cea 0xc5c19f88228b67 0xffc1b388d2867f 0x39540cb86ab138e) (w 0x65e370833f01b2 0x24112801d0559 0x38ac1a08bdf0d3e 0x65c34588d307fe)) (q (w 0x39541e881570dc2 0x762d980d90dc2 0x114c249849105a5 0x15742d785b709fa) (w 0x121c2338452832f 0x244a112c4fd0b72 0x8960cb82250b1e 0xcfe2f98d8f0011))) (q (q (w 0xd9e6c7807d04fd 0x109c29a86f91b45 0x29c423b839d010a 0x186c4298453095e) (w 0x200c66e88510c06 0x1e341b3882b102e 0x1c7438d87210e52 0x13e419f88a502ca)) (q (w 0xd0c0cb8d91044a 0x2ae45dc82af0496 0x741b483f307ee 0xf442d9812d02ae) (w 0x76441281271316 0x1b8472a8965132a 0x7607684d301b2 0x2032093c4910cd5)))) (q (q (q (w 0xfc423401d803a 0x7600e80ed032f 0x7407685111dd1 0x17143e085f0803b) (w 0x2a9c0a9859a81db 0x170c2628a7b1572 0x36437085bd1a4a 0x26545d582130f0e)) (q (w 0x1a0c42040d9803a 0x10041cd80df044b 0x3642858bd307aa 0x1b845d58965132a) (w 0x134206cc01d0426 0x740ae80d909a6 0x84c370819481b3 0x2a6c41e40df803a))) (q (q (w 0x2acc400806b0372 0xfc422883f103a 0x6540cb883a832b 0x1b844b2899501be) (w 0x1e1c06c85591756 0x6562ce801d0426 0x54c0bf8a4b17a1 0x265406f81950a16)) (q (w 0x3642ac855f12ca 0x76370801d0426 0x36627e86770be1 0x37e2e9867709f9) (w 0x36da0cac48708a5 0x894415433f80d6 0x326c26243678ab2 0x162c73988410d6e)))))) (q (q (q (q (w 0xd9c6c985bd1a4a 0x142c10986e11dd2 0x2ac218805486cf 0x240a88a4100de) (w 0x31521cec50b0dee 0xe7418743d18b1e 0x2f24161854f022a 0x2854199840113de)) (q (w 0xd9c717839b1aba 0xb0e370850b0426 0x295c25e8ce7013d 0xe7c55c86bd09da) (w 0x101c2028921030a 0x84c370830700f6 0x10e4540845286cf 0x11e44168d5702e2))) (q (q (w 0x293c712850b13f2 0xbbc20282cf1242 0x5c610982c30dc2 0x13146c9854f08a5) (w 0xb0c285836702e2 0x19c46c241718dc2 0xbbc20282cf149e 0x2f5c35482130dc2)) (q (w 0x4a40a68db5099e 0x15746c98c9b08ce 0x24842858e2502e2 0x84c16186e105de) (w 0x2fc40a680088253 0x84c285812902fe 0x4a46738d2c8253 0x84c37082ef149e)))) (q (q (q (w 0x6ba094c2c30a16 0x2ae453d41718b16 0x114c10986e10a16 0x142c37081710252) (w 0x233c06786fa8253 0x196c3f0872d010a 0x90412186ab0c0e 0x8d406c88510c4a)) (q (w 0x7744298503025a 0x181c312865a810b 0x33e12286ab10a2 0x214067819f0679) (w 0x200c42b881710a6 0xecc281812d1066 0x7441580df0be6 0x14b423b83671c4a))) (q (q (w 0x34942ac8da50abe 0x10042458d41093a 0x1134161840705aa 0x84c2e08487143e) (w 0x1b8428581290b1e 0xac46980e506c2 0x101c200800b1a5a 0x5441618ab90012)) (w 0x17042438503029a 0x4a42c782130dc2 0x858a16 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389360799403214108672004),(7,99143871166979902219583558),(11,4169401036213244305413),(12,240188478467435059386320781341),(14,139103321989303),(24,59243416400319521383055493),(28,10551960982613844508679),(30,886453928013460628651850924055),(31,16979255381),(32,129659876868988179732037639),(38,126457663250575),(44,10330320810210796642311),(45,10330568516987066195975),(51,89464680084040120937947153),(66,9335065929423644901529),(67,1842034374364053553),(82,708130114515592900495888490500),(92,97019248719316160239206408),(101,3468280650071422443539),(112,76473081297118850762317849),(118,8781690619463804051628),(119,1148557009375060070),(127,1148518522441375892),(128,119696643221686665118744605),(132,99516339626118),(146,1044962119425335471),(147,77380144848943670346965168),(148,9335065929424517472409),(149,116562259910788),(153,3468379716618840866835),(175,65287897906426778783719557),(183,76775645027646455489609894),(184,9445872500154771898583),(201,77380661420837475651690679),(202,119860794851527),(203,16980295765),(205,122608030015634),(208,11806335077677747380245),(212,240188175866838092727716053004),(215,9445872500154973249752),(218,467994533489602041545992814728),(220,9372085527155850346583),(223,4138077076589425978151056727736452),(267,122113314269304000203890720),(270,11363433064927097757716),(271,2398360480550706520068),(274,1736757),(291,30829748429675369062522886),(292,1589793210597842964),(322,37479061866046405432672284),(328,96725429056282854917668884),(333,1153061709319733421),(344,279807698175895012607363776544),(349,1139529467276009619),(353,9335065929423644852377),(360,131957436235919),(363,11806488200064071442464),(380,1085469776657350801),(397,100067639189659),(399,8782540869556344792471200375939080),(409,9445872508949119860913),(415,31434358953969869062979601),(426,1878035133500973082),(428,29319919473846178935914504),(429,16980279383),(433,968391031027835033),(434,124258908332187),(451,314467903397302783790098489373),(452,37478951172067865758367772),(454,106115557081245),(458,423386195876323335),(470,9298023808193998979227),(472,1135011022027219100),(476,314463973687462303789534789676),(484,210015244501051),(487,1720444884026638383),(488,77379554463065167384281233),(489,140200686117036),(495,105565935550637),(496,9371810781190369230996),(504,869299743725363377),(532,463918594066292761),(549,224306412503116),(557,61147003104704681321101670574748729388),(574,1612345848116158543),(576,1860056472676393039),(577,108211847831768195266109472),(578,99517748977797),(588,38386973864500975047540758),(595,8032745365302539733114416425025577),(596,12987016787981436035104),(601,33853465129440271045066768),(629,3800421126440300650518),(630,9445872482559699771552),(634,28412966809682178847457300),(637,1000293939306747561356342763552),(659,999917329071923353),(661,7342659925882862485639),(663,1720501510016475198),(668,1261055728781959193),(688,139103053717710),(691,85765463941141),(694,7748194942845085259225203839696924),(704,222657480679500),(706,38386900045993434027507756),(707,824258248953725061),(728,626465669888815059372287918226),(751,4685981958661636341798),(753,131407277514886),(773,1788117074863382532),(774,4132561606655657492524),(775,4575283472122610548780),(794,13503521126143398363185),(795,38085258954455229361668140),(814,15680241429891399680048),(815,1139537711398584407),(817,34155733495837676966060064),(834,222109670998068),(840,1017933926738911415),(858,9445881522746383933623),(859,9335137992516583030937),(887,213856219611140),(888,1396185707164516377),(889,216055242866692),(890,218254266122244),(893,222652312633348),(894,224851335888900),(895,959366236768223379),(896,1044959372592316548),(897,31435871731111196889497625),(898,3800421130838347161622),(899,3547445),(900,1860043274644168726),(901,213858904293420),(903,3318031),(904,3350799),(905,3481873),(906,216057927548972),(907,106397573658627413568126984),(908,12987079838376621506589),(911,3449113),(913,3514649),(914,3547417),(915,3350811),(916,3416349),(917,3514653),(918,3547421),(919,3383583),(920,4685896367174207094806),(921,3547423),(923,3252517),(924,89168609517391311655813126),(925,1261023840260243464),(926,7121298999746992775313),(927,66497856775238581711151237),(928,13023869716791220797448),(929,3481897),(931,3547433),(932,37480131907821365579317276),(933,222657145061452),(934,217707194990636),(935,3252549),(936,222105241501740),(937,224854020571180),(938,33852062992223840661471248),(941,18135842811238431282331656),(943,8597155632980245651604),(944,2548009),(945,3449143),(948,3547447),(949,3318085),(950,100617461899397),(951,1040435979809554582),(957,3547457),(958,3318087),(959,178671847522308),(960,3318109),(961,69825498579009),(965,3023177),(966,3481929),(967,3514697),(969,9445872513898667016349),(970,217709342736460),(971,435807790236709231395010084996),(972,100615582834820),(973,170430141308983),(974,869295345343234214),(975,1148557009375576286),(976,3416405),(977,76473450434700800018325649),(978,4685864843627626438664),(980,140204578291884),(983,307037240588872628475169177628),(984,210560637919254),(986,140202833862860),(991,29319845686888028388589600),(994,3383655),(995,1540287703718486038),(996,3481959),(998,572019281996030039),(999,4685909895569302077472),(1000,69824827408439),(1002,9445872497403442348204),(1005,3481969),(1006,9408969986663605567636),(1009,99517144924307),(1010,1148518522240204950),(1011,12138466566639385706544),(1012,633902378470167533840254664852),(1013,77380144799411771899838671),(1015,3121473),(1016,117112149426308),(1018,314470926191642825358326612016),(1019,9445602263833748177041),(1023,1153061709319626945),(1027,116558433525784),(1031,3468379734762661847065),(1032,10921224649951651635225),(1034,77380661434351572665950365),(1036,9335065932172424085664),(1037,9445881522748665946305),(1040,77380144857966263838302384),(1044,29319919505384022590332953),(1047,119861063303365),(1052,33854018585804027250196524),(1063,77380661434357069687218333),(1068,1400655222267109405),(1069,188023401332823),(1070,76473782525628764486344757),(1072,2892057),(1073,29319919527889374464344072),(1074,104465887043734),(1075,210015244443703),(1076,28412966809682178847457288),(1077,436896997308571656),(1078,108313439240333),(1079,1540284404713701401),(1080,869294245831483545),(1081,3383639),(1082,3800452665381587591190),(1083,3383607),(1084,1265545583842869270),(1085,154485544902678),(1086,2287643980713353723924),(1087,4685855830930679398425),(1088,170982581739575),(1089,3416445),(1090,1071984270166614182),(1091,84628386433217747979804692),(1092,1720444884228038718),(1093,1153060609606951132),(1094,1153060609002791125),(1095,66498963579883003948712076),(1096,972894631594926228),(1097,3210012722242485723161),(1098,1261043631469543441),(1099,584376011005927966967250436260),(1100,1130524467246309524),(1101,77380587570808037050065044),(1102,1153060608063275196),(1103,1153061709319864540),(1104,3383679),(1105,1589788262325731348),(1106,9663881225),(1107,8523538487),(1108,9445872506201683009693),(1109,1148557007965921468),(1110,8302025742199402438809),(1111,1148557009375207613),(1112,1126024166355148978),(1113,1148557007965921461),(1114,3579060207452061884454),(1115,4685909893919564873760),(1116,38387564200849228897583136),(1117,141295700901952),(1118,1589822351347335190),(1119,3579091739247999762464),(1120,1819489987679600669),(1121,3514721),(1122,2892097),(1123,1445708813008764960),(1124,1148557008704340161),(1125,1720444882952658999),(1126,1139534415213011077),(1127,1819487788119474205),(1128,292766964819140630),(1130,7822288786995836600404),(1131,163281637924902),(1132,9445872513899069612189),(1133,84122639433780),(1134,1153060609002799292),(1135,1153060608666992819),(1136,1855545175393943584),(1137,3320765255823988736044),(1138,824258248953741447),(1139,139100368904339),(1140,117110606307475),(1141,9445818439365111021737),(1142,9445872513898734166197),(1143,990910129817165977),(1144,9445872513898734067869),(1146,5699810238483231343325396603240473),(1147,77380661434357069821485239),(1148,103366375415956),(1149,105015844151461),(1150,3416373),(1151,9445872508950931939516),(1152,9445872508949925167261),(1153,1139511323186667668),(1155,140200551833772),(1156,38387453479834795660148768),(1157,9335137999664684212432),(1158,7969961814377993674887),(1159,9335052421375286984858),(1160,77380587521269540660576461),(1161,139104127500494),(1162,1148557008301629628),(1163,38387564200831634563792928),(1164,227055460081686),(1165,194070111248406),(1166,3579091736498750619670),(1167,4685909891720205828118),(1168,9445872482559699689625),(1169,4685864838129934114841),(1170,106389051217826614903808017),(1171,972894631594459269),(1172,127558517137613),(1173,1139529467276443853),(1174,1337638912679927846),(1175,4685765761687045324832),(1176,2109625634075198725154377962881032),(1177,77380587521267341637361870),(1178,1017933926738911410),(1179,34155733495824480947347476),(1180,3449175),(1181,3137879),(1182,572019281996005463),(1183,1441221704109391904),(1184,1441221706257014832),(1185,3449161),(1186,31435650401719606072344584),(1187,31435650392705809076453384),(1188,31435650401713008331194376),(1189,1153061709319880926),(1190,38387564200847577482453033),(1191,38387195238940657437827097),(1192,103366375415981),(1193,3320792278522472734724),(1194,139100905971886),(1195,3449129),(1196,100617461989524),(1197,1540300898059345990),(1198,1139538264241840292),(1199,1040437629076996246),(1200,139100905914525),(1201,194072325898302),(1203,1148557009375469775),(1204,3514711),(1205,2810167),(1206,122113314269277611589181472),(1207,14094442976435948740702),(1208,9445872513898264404125),(1209,1139534965237235890),(1210,29319919527907518889558048),(1211,1585329197751697440),(1212,9445818464106941382829),(1213,8117540287062857785477),(1214,122113314206227216940310560),(1215,1148545463831945391),(1216,34155733387751284634075144),(1217,38388006751547118584070173),(1218,117112150016197),(1219,344404141102974400810680002720861180338184),(1220,1585336895406874641),(1222,9445602263833211363488),(1223,10330613552982870114321),(1224,4132561614353581309996),(1225,846818997066093715233740349462),(1227,1531305793096949828),(1228,103366375415972),(1229,34155733387751284633968660),(1230,31435650392705808942235656),(1231,12101573076292473503812),(1232,99135754595085518851350553),(1233,106115557138606),(1234,815247201072816281),(1235,279807698323500492044639010848),(1236,279807093712985204193264795680),(1237,99517749108884),(1238,109413689344135),(1239,29319845686869884097691656),(1240,4685909890619016650777),(1241,9335137996365679403184),(1242,1139548159443697837),(1243,1265547233580154912),(1244,1139538264241578148),(1245,2433305),(1246,18740379517029239962648584),(1247,3579051193653321211912),(1248,154487222747158),(1249,1139534964834541732),(1250,31435023104301719850500104),(1252,10330424401798990340103),(1253,2629913),(1254,19647258394216945212899348),(1255,1396151622304055321),(1256,77380661434356521609183406),(1257,122414069556793613960232966),(1258,12544200348018799616005),(1259,1044959372659425413),(1260,1261030437799796758),(1261,1445673074249875464),(1262,19647258394216945212899336),(1263,10330415394599735599109),(1264,29319919505397767626555414),(1265,77380587593326034985533609),(1266,990910679572709509),(1267,1126024165952250003),(1268,1445708812874547232),(1269,34155733495849772264980502),(1270,594278926303732231058777817224),(1272,96718234826099057001496593),(1273,11806208974137992675345),(1274,99517748904069),(1275,38387564223371075324862505),(1277,972895731307806868),(1278,11806479192864883712025),(1279,210015244443713),(1281,9445818464106941358256),(1282,2398324448454615703560),(1283,1337586683192967176),(1284,34153925476212827893211156),(1285,10920940892388331929625),(1286,10920981424784978264089),(1287,9445602264933125587089),(1288,12987016787981905698841),(1289,9445881489759759761553),(1290,1153060604975915181),(1291,15435964521),(1292,12101573076290661130248),(1293,1927610467087081566),(1294,2878034374362090676251),(1295,77380144799408473029337248),(1296,127558852591782),(1297,66497856833787026402869393),(1298,77077544414117043620905126),(1299,633897844481704544924962390160),(1300,8302007728900404797638),(1301,99516876472454),(1302,972895730301067411),(1303,118209782145156),(1304,77077322904563873509220500),(1306,846777347407536262),(1307,1144046262788087982),(1308,66497856833789775383339156),(1309,38387490413869084560539692),(1310,1071984270166646959),(1311,1612380483202383975),(1312,972869339471618183),(1313,7969808689242353901701),(1314,1148550409084117152),(1315,9445602261084499345565),(1316,7748727289405614060789395989651518),(1318,1139510222534189209),(1319,1153027619224346784),(1320,15237582615368918556697),(1321,1139543209829392544),(1322,1040435979809603759),(1323,7047444454062500708488),(1324,9445872508950931841198),(1326,1013431976379195542),(1327,1153060609606951100),(1328,1661864000788758560),(1329,4787208281858330549579497157853352),(1330,1044962122310688903),(1331,1153061709319610556),(1332,7969952822025031950489),(1333,1044959369370869893),(1334,124807187701924),(1335,12101951378660031537177),(1337,124806717800596),(1338,633901773564598933446817489085),(1339,103366241173637),(1340,9445881521095975510191),(1342,1067447680156934276),(1343,71939425087195741988134951),(1345,77380144848943669407244448),(1346,132506654916774),(1347,61151141169389172906211152666357473297),(1348,8892344059559316725920),(1350,1040432131183132807),(1351,869299744128032949),(1352,9445818439364506919072),(1353,131403921899695),(1354,9445881522745175892149),(1355,100617462079638),(1356,105015844151468),(1358,111225861386506744800010288),(1359,1148555358832672879),(1360,968391028141875336),(1361,38386604799001366425370656),(1362,11806488200064943915040),(1364,1148518522441531542),(1365,9445881507353221144751),(1367,1148524020133961878),(1368,1148550411634352305),(1370,8486358058453056209064),(1371,9335065929974743187604),(1372,139101174472878),(1373,12101573076292473487368),(1374,1085495069048955078),(1375,7969952822021810364549),(1376,4685864843627962171424),(1377,9445881516150320775340),(1378,138004548583588),(1379,5192923327529446914987331302170805),(1380,968389374981496855),(1381,1153061709319749822),(1382,106115355779217),(1383,1787959290313760772),(1384,869298093987987519),(1385,1720444883154198590),(1386,123323420617480157859676189),(1387,1139540462862303411),(1388,1130522268155822230),(1389,10330361346456203501573),(1390,500954135271504611083693451522241779335200),(1391,1585320401323122720),(1392,18777455051249496808386898365258080264),(1393,11806425149670160670752),(1394,106115355779088),(1395,1396149973036507155),(1396,13208337187766832390185),(1397,12987079838376621940768),(1398,1585320401255964704),(1399,1261054627055607827),(1400,1148540514956067020),(1401,9445881522746920779964),(1402,1261113454618681364),(1403,227054990139447),(1404,9335025395928627847325),(1405,1139532216055480524),(1406,9445881522746786693308),(1407,9335178522163913728188),(1408,1148557008100139198),(1409,1261025489527570439),(1410,14647975849153043628057),(1411,170428463505433),(1412,176480139853886),(1413,210015244132399),(1414,1148557009039663292),(1415,36558131129543863999969552929543888904),(1416,1139542110049312935),(1417,1824027674583752780),(1418,1139516820879220884),(1419,1139516820879220900),(1420,2515258979330831625076551089963012),(1421,1720444882952609847),(1422,1153060607123431581),(1423,77380587498735597255950484),(1424,7748194933777994114737284432904236),(1425,990910129817288852),(1426,14094897809208430420000),(1427,25389360799404313821626372),(1428,108312969494662),(1429,1261030437799796756),(1430,1441220604597854240),(1432,10920940888539839766533),(1433,990910129816248341),(1434,257506036793989633953746812936),(1435,8117535783463230546077),(1436,1441187618108071968),(1437,9408979020801432281245),(1438,9445881522748665594029),(1439,1261023840260243473),(1440,1148557009375428796),(1441,77379554481078466382405785),(1442,1589788262325731336),(1443,1819489987478298665),(1444,8892375605650314944687),(1445,1040455772629491847),(1446,9445602263833748308143),(1447,31435650401713008196976648),(1448,85770296107069),(1450,1724914395572043808),(1451,999917329072046230),(1452,19647332235236435579551764),(1453,19647332235236435579535368),(1454,1589840494832894014),(1455,139103053660317),(1456,9335115471767049961629),(1457,227053312335894),(1458,1148550411030372524),(1459,31435023095294520595759112),(1460,959372835784401053),(1461,89464348038150891455676424),(1462,15680200863405396230152),(1463,9445872497404247711913),(1464,4685720713594600103944),(1465,1085498917339742412),(1466,1153060609002537147),(1467,77380587633869974691815598),(1468,67103352950441142543122578),(1469,1783495277937418316),(1470,1337586683192983560),(1471,257506036793998641153001570312),(1472,9408965499558397796542),(1473,12987070831177568362525),(1474,132504104681649),(1475,138000857333908),(1476,999917328870326343),(1477,6641530511650326749316),(1478,29319919473846178935898120),(1479,8523368657784918950023),(1480,869294244891959444),(1481,123323420617480157725933600),(1482,176475777458198),(1483,117110136283270),(1484,77380587557299986947023036),(1485,13023869716791220813832),(1486,7969952822025031950483),(1487,77380661420845722727334094),(1488,8523395679932774531204),(1489,2941209),(1490,66498484090639526938181777),(1491,9445881522748665798861),(1492,572017632325673008),(1494,391848905400328212),(1495,170428664832025),(1496,999917878962176071),(1497,1441291523097853977),(1498,7674638256168252850309),(1499,1585320400517718048),(1501,131407076188294),(1502,119859250946199),(1503,981902380739747991),(1504,1585329197751713884),(1505,1585320401456857105),(1506,1585320401456799761),(1507,515044718053547161499015979150),(1508,9335065917328211574932),(1509,9335178533710866424028),(1510,1139548160853287132),(1511,9335065929974743072916),(1514,15680241429891131244592),(1516,1148557008704381135),(1517,9445872508950931742894),(1518,1153060609606516909),(1520,1148557008704118973),(1521,7969808679346279424133),(1522,227056064118871),(1523,126458804101254),(1524,34155991642168315493908497),(1525,279807698175895011507852148768),(1526,9445881489759290073248),(1527,9445881522747323621566),(1528,972865490711117959),(1529,990912328840544404),(1530,1085495068713197741),(1531,4685864846377076596744),(1532,139102516584605),(1533,1585320400987488321),(1534,132506990731428),(1535,117110136520837),(1536,117110270763141),(1537,972895731307823254),(1538,633894820470041541673359917224),(1539,1148557007496159389),(1540,13577600837514064396392),(1541,8154032891064920555552),(1542,77380661434330680401559725),(1543,106115020243117),(1545,1013430876867567764),(1546,227054990180374),(1547,5192923329041194570895914067009712),(1548,77380661434346623454322867),(1549,1855540226450571272),(1550,9445872506202488479932),(1551,1139543209829441713),(1552,4612122917624860639254),(1553,436899747228819511),(1554,137454457340082),(1555,990910679573217413),(1556,12986944727638283100185),(1557,887312492832915590),(1558,1261037034668236822),(1559,10330613566177009647636),(1560,1441187618577842208),(1561,762648444787387575371703951380),(1562,9335137974922383663249),(1563,436899747228737565),(1564,77077913344508114605703313),(1565,27203708975713964821717033),(1566,1148557009174118590),(1567,227057674674231),(1568,9445881521099398504670),(1569,1139528917520195737),(1570,9445881514501254799550),(1571,9445881516150522241214),(1572,111229919670200761408036905),(1573,9408879933364501004454),(1575,9335178530960543547549),(1576,9445872513899807908013),(1577,9445818463007429484711),(1579,972895731106570390),(1580,1585320400316006429),(1581,38386973864503722820165657),(1582,1153060607593390268),(1583,2398355985748178763798),(1584,1585320401457348673),(1585,1585320401457348633),(1586,11806208975237504303121),(1587,170432825581593),(1588,77379554490089513994952861),(1589,8302007727800557535380),(1590,999917878962176135),(1591,1441205211435032624),(1592,77380587593332632524955816),(1593,1139543212446990500),(1594,972895731106242695),(1595,1261025489527685137),(1596,8560081976655523029127),(1599,1130525566757953671),(1600,1040435979809603719),(1601,68010194790009567702106260),(1602,8117526774614708363417),(1603,1441187618913443865),(1604,968373436022988947),(1605,990910679572709523),(1606,77380144857966262831538351),(1607,138554573168781),(1608,1819489987679658030),(1611,1153061706366836926),(1612,8191327264458146988164),(1613,9445872495206566863053),(1614,1396185707835744278),(1615,13577312605488242237457),(1616,1135039063399170237),(1617,999919528296767623),(1618,2695489),(1619,111225344864159681416273961),(1620,1720444884026400823),(1621,38387453493361538668937248),(1622,72845344589573134576918664),(1623,1139543211976859805),(1624,8523413689382341042342),(1625,9445818463007429746864),(1626,11806353092076257116189),(1627,69521425955105635693084806),(1628,999919528296767638),(1629,1139543211977179324),(1630,140204713058524),(1631,1148524020133838998),(1632,53174799185879753336284697128371142662),(1633,1148557009039925468),(1634,1148557009039925461),(1636,959366238378950809),(1637,15238595941778422620192),(1638,1144037465621381325),(1640,100617462005910),(1641,11806208965891655467037),(1642,122113314206227216470376477),(1643,6490650874821122007319212233850909),(1644,6652887870845875657039992180015174),(1645,1860043276791767065),(1647,9445881522748464226476),(1648,1396163717401862169),(1649,1842001386330562566),(1650,9445872513898734149806),(1652,193520556818449),(1653,1017926228882333860),(1654,15237582624166152822871),(1655,227057674674241),(1656,227054990180377),(1657,463924093771915289),(1658,106115154485417),(1659,572010483352567840),(1660,19647295278696244109811718),(1661,10330469431197724491796),(1662,1441187619047645213),(1663,10330361346455935025169),(1664,65289927183388373549236359),(1665,116010624778388),(1666,77380144848956864553672879),(1667,1261055726365909000),(1668,959372835650085017),(1669,13577312605488242499632),(1670,1044959372592316565),(1671,12987070831176628568093),(1672,1585320401322909713),(1673,5679218303971295205994973280485382),(1674,10330307299411780313096),(1675,12987070839973862948893),(1676,104466155495590),(1677,1148557009979580604),(1678,1130524467044843668),(1679,4685909891719199383577),(1680,9445602264932789985425),(1681,1062973771169046661),(1682,9445746396616225054880),(1683,1144037465621504206),(1684,1148557009173881015),(1685,141304224686144),(1686,7969754636150751002757),(1687,121510263562405),(1688,9445872508950931800237),(1689,4685981958660562739208),(1690,77380144799411771630887057),(1691,1139534415213011092),(1692,636366469308212113727013699720),(1693,132506252427473),(1694,1837521980522930254),(1695,77379554490089513994657937),(1696,1148557009174143198),(1697,1396172513025007638),(1698,1153060607526084765),(1699,9445872508951737106596),(1700,1153060606586691772),(1701,1540287703248216083),(1702,3468379716618840883220),(1703,8892375605650314879142),(1704,1148557008368713906),(1705,1013431976379195590),(1706,1540282755445891091),(1708,9335065931074389057742),(1709,732948758678933967724783665156),(1710,7969961813278951940243),(1711,8301994206003069091976),(1712,8117549295912655429838),(1713,139652338819167),(1714,13577312605487772336169),(1715,9408852905719624155286),(1716,1139534415213011140),(1717,999917878961578119),(1718,12986944728737795022865),(1719,3210026233041032257544),(1720,123709689569425),(1722,1022438075987951764),(1723,1261043631469543432),(1724,71939646596776408078729384),(1725,1585320401457225760),(1726,29319771904421380357472300),(1727,119311306506264),(1729,8781695141205171814550),(1732,69825498456124),(1733,3320765255821304053764),(1734,999917878961954963),(1738,8744747577974843482260),(1739,58337533764408135539343493),(1740,423386195876323348),(1742,864795044384989340),(1743,1783478785128718412),(1744,9408965508355497320620),(1747,8117526774614708363397),(1748,1022421581635739802),(1749,1071983720074371111),(1750,1071983720075411495),(1752,140203907670182),(1753,1071984270166999175),(1754,972865490711109768),(1756,1396172513494884393),(1758,8301994206003068993669),(1760,7969952794534355206277),(1761,116561924366485),(1762,1139540462795194525),(1763,227061969379350),(1765,77379554490085665703985309),(1766,154485075001366),(1767,154488296628246),(1768,1842007985816510510),(1769,176478529241175),(1770,309512213530320782689804173358),(1771,37782252628212986168188974),(1772,11806353092076257017881),(1773,3468379737510031597576),(1775,10920940892388331913241),(1776,126457663250599),(1777,34156250045217882449068076),(1778,959370086871089305),(1780,4685981958111478022169),(1781,12987079847173117673559),(1783,19647258394221893283684372),(1784,7969714099905612619911),(1786,10330424396850718212115),(1787,1720444883556900943),(1788,2271751207637107473953484406128649),(1789,12101532530699741241369),(1790,11806425149670295044137),(1791,1842018978516606982),(1794,11806425149670295044141),(1796,12986944723789992796192),(1797,1819524072808636460),(1799,8117540287059636330629),(1800,1139540463197888669),(1801,990910679572783237),(1804,111225344837124888237309997),(1805,1585388571379499040),(1806,1148557008301703358),(1808,111225344855152482161532945),(1809,1139511323186667673),(1810,9335065917328211648672),(1811,1148524020133937302),(1812,8560329705973257527431),(1813,106115691372716),(1814,869295345343234198),(1815,9335065917328211706009),(1817,1139534963693428900),(1818,1720444882952626235),(1819,140203907670214),(1821,217707664891948),(1822,1148557008100139191),(1823,9445881521099398504638),(1826,9408979015306290380975),(1827,132506990731460),(1829,12986944727638283100177),(1830,633902377621486702610177392800),(1831,1819489987813892140),(1832,1153061708313157854),(1833,1148524020670898357),(1838,1071984267951915110),(1839,7969754636150751002769),(1840,103366375415977),(1842,9408852893623049855136),(1843,77380661434362018496241847),(1847,4169256928720676110353),(1848,1153060607593136285),(1851,9408915964910768808070),(1854,12101532537847171039300),(1855,77380144655278989490208928),(1857,85772108210197),(1859,77380144799410672119316625),(1861,1144014922813980820),(1863,91819019935876),(1864,8781695141208057848015),(1866,19647332212716788175257620),(1868,279803768724115274511576932374),(1874,9445872508950931685533),(1876,1585320401323089985),(1877,896316943107244164),(1878,1035927981732978822),(1879,170435509936150),(1880,100617327526020),(1881,2398360480549229871108),(1882,12214853719),(1883,77380144799410672119685280),(1885,824256599484997779),(1888,11806425149670160703520),(1889,139103322218702),(1890,131406270963916),(1892,1139532764468928638),(1896,10201079841),(1897,140204712665279),(1898,9445881522749269852353),(1899,1153061709319626942),(1900,15680241429891131383856),(1902,572004983378223124),(1903,1080995317645164711),(1911,314470926228473254314601037868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611936,get4 s2611936 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611936 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac1778a4f04ed 0x2404280791a5a 0x121c2818151029a 0xb0c094858f0b82) (w 0x216370850b0426 0x2d12067cad90d51 0x27540b640d980da 0x1e843e1872501f2)) (q (w 0x10bc2f440df8f72 0x340b341298c8a 0x10ac381400d82d6 0xefc62f419f8486) (w 0x90e340885483bb 0x1baa122c5911c39 0xb0e35886af0d0e 0x36c21b3c2150185))) (q (q (w 0x137a1cece3700a6 0x275a215c82f0aae 0x138223cc23114e6 0x14c422544d1972e) (w 0x144608f8c1289f3 0x133c18c815501c5 0x153e33d84fc8a6b 0xfa22d7c4af150d)) (q (w 0xddc6c445b39612 0x1bde1bc8d888d7b 0xf9a37cc3171709 0x108c4f5478786f2) (w 0x20066f186568f83 0x216a40ec1fb13e5 0x15dc3e048238afe 0x209e3088bfc904b)))) (q (q (q (w 0x3502416c45f1cf9 0x2f9c280483d8b22 0x142426381530a4e 0x211630d85d4907f) (w 0x2f0a42fc6871a35 0x12ac68741f783ee 0x23ce2b58bb091a7 0x10e2482c4390a09)) (q (w 0x15ec2d04965890e 0x26565308d0a9317 0x271e3668c3d0dd9 0x2cd24eac3c70d71) (w 0x139a4f5c1ff05ce 0x164452e49ef8ab6 0x28061e6894c93f3 0x16f2519c68d173d))) (q (q (w 0xfba525c58b0a9a 0x33fa527c2eb03f6 0x156c2884a5b83f6 0x29865768b928a23) (w 0x1bea3b1c763066d 0x1aea075c0eb01f2 0x141c26f40f98f62 0x29ee54980ec94e3)) (q (w 0x36542ea82a11471 0x27be28689ee8543 0x31b251cc58f18d9 0x14a42294a818b16) (w 0x2a1e2e2842f0cfa 0x2a2e37f84cb06c9 0xfc54dc67f10a9 0x1c841738b6c954f))))) (q (q (q (q (w 0x17f429c885300da 0x1a344584aad8be6 0x2ace55388409163 0x6ba597c5fb10a5) (w 0x27644064b538da6 0xb9c1f787750e3e 0x11ac57f4b6d90a6 0x45c2714aff8ce2)) (q (w 0x23960a788e4970b 0x1bca5c9c14f0011 0x3ec6cc46f381d2 0x1a6c3f78ae2973f) (w 0x27ca3f7c37f03e2 0x7a41f749f38402 0x1a741944bab85ca 0x255c6ef469d8cea))) (q (q (w 0x2df41384bb18eea 0x129429f85aa96fb 0xd6603683589773 0x25ea55ec42f1579) (w 0x123405d402f805e 0x184c2e7497b818a 0xe3617a838c9787 0x265617385fb1329)) (q (w 0x2f4625689e913e5 0x27825e9c2e70f0d 0x6525ebc573093e 0x16f42e0854d0aae) (w 0x1474247882e97bf 0x2f9e2638ba10a02 0x304624884950a05 0x28a25b5c06d16d5)))) (q (q (q (w 0x155c75b4a29885e 0x2e762658b9c9827 0x1d5c09e805905d9 0xacc3a887150df6) (w 0x71a02cc3ef07d2 0x10420e0c1c1075a 0x7d41f742b388ae 0x162c65c41f586fe)) (q (w 0xeb62a984e085db 0x27ba018c4190061 0x43427044118226 0x8c3f844578996) (w 0x10445f8818509c2 0x319238ac2070ab6 0x534280475783d2 0x30f62098c6a93df))) (q (q (w 0x1b22519c4511465 0x8447434a27944e 0x315672885f0989b 0xa32632c9630b4d) (w 0x22844444c6b859e 0x31f62d587b718f7 0x245a091c0030245 0x15143f74917878a)) (q (w 0x12bc0f18b668fdf 0x24fe0f2893e9927 0x19bc33682a918d5 0xbdc3284c6b86ae) (w 0x325c2e046518cca 0x199637c83fe8b83 0x2982124c24912ed 0x194433746f98ea6)))))) (q (q (q (q (q (w 0x291c1c687f68ca3 0x1fde5828794871b 0xcce17b8ab90665 0x35427f85230cf9) (w 0x36c33e40d581a2 0x1384271851f17ce 0x3562e284c701aa 0x36e41786131c8d)) (q (w 0x352271c8a30b55 0x4b45ab40d5800a 0x18c02e86f49147 0x10642638b84948f) (w 0x38dc1ce843694c3 0x2f9e36c8c40970b 0x17c05a801102d9 0x17e3a7800e8023))) (q (q (w 0xcca05ac4b11249 0x1b5476a43338dbe 0x310636a87fe924b 0x32562be81e70b51) (w 0x2962663c44d1999 0x165c3cf4a598dbe 0x17f455e479f8c7e 0x110c01b842c957b)) (q (w 0x127c2d04037887a 0xa9c04f442d8af2 0x110e1e68caa887b 0x333618c8155068d) (w 0x383a55fc117157d 0x15ac4a44ccf822e 0x337628084ff083a 0x249a673c57111c5)))) (q (q (q (w 0x258c6304927898e 0x15f46314c618afa 0x48e003812298c7 0x31da67fc12d14b9) (w 0x2dec0804c7783fa 0x1104159843e9a17 0x343e20c8b228567 0x37641f783c11ba9)) (q (w 0x2e9a68dc1ff165a 0xb3c4a54ba78da2 0x34b634386cb19ca 0x2eda6a0c20b0b75) (w 0x1b446964d57893e 0x360627b86ce9ae7 0x177a6c2cd7f09c1 0xb3c3274d87877e))) (q (q (w 0x36461df83ec9b1f 0x2aa4082822f12b1 0xa4237841a9b27 0x1bce07b86f288df) (w 0x2a661ab829d1531 0x329c13786231b59 0x123c5c04d9985ce 0x23423a4b81886e)) (q (w 0x4d4759408d882a 0x4d437a4d9b825e 0xedc3854da3825e 0x111c2a3470b8782) (w 0x8bc38044478a96 0xb3c1a545478b8a 0x1c0612c8a3d0a97 0x219251ec35711f1))))) (q (q (q (q (w 0x35e06b8a3d01ba 0xd8447c80d110c9 0x171406b867d06ba 0x1fbc42940d78622) (w 0x205c41b880d103e 0x4342a340dd9082 0x8bc2e882a9065a 0xc442e28259051a)) (q (w 0xd1a002c0d7000a 0x151e002831101a2 0x8bc2e882a90659 0x28f633f88408fdf) (w 0x1fbc6d2ca930519 0x35c00285eb0a8e 0x27d2002c3110b8a 0x1fba06bc2311a1a))) (q (q (w 0xc442e2822f1a1a 0x9744d685ec8a8f 0x1400483110b8a 0x35e18885c501ae) (w 0x13244178bc308a5 0x1441a583610cfa 0xa3418885e7086e 0x35c2e28b4917ea)) (q (w 0x97451545e78c76 0x2f0e4eb80089693 0x17b45a4c25d1692 0x35c2e280050bce) (w 0x241188bc28bcf 0x17145a485ea9787 0x174a5a4c0d7000a 0x19f411787ef09ae)))) (q (q (q (w 0xd2c51b86c5120e 0x9742f680510e02 0x1418885c51786 0x2d242f38b4901ae) (w 0x17140028bc281af 0x179e21a8e2889af 0x114c1c9863b0c41 0x2ca420b832d0ba2)) (q (w 0x1b162e28009005a 0x24d43628a2b0ba5 0x17a412c8547051a 0x135c00283110bda) (w 0x1b162e280d70bce 0x9646a786a10c41 0x24d4266828d0cfa 0x343420b832d08a6))) (q (q (w 0x2411885d30ba2 0x135c00283110a8e 0x1b1421785c50bce 0x17f4429400581ae) (w 0x13344b940d7800a 0x114c20b884489af 0x2ec449f45478462 0x215c406881f05ce)) (q (w 0x333400446c5906e 0x171426b85470e03 0x10d400285e50622 0x121475547ef885e) (w 0x142f28311199a 0x181c06e8854908b 0x1794188834281bb 0x17fc06e4973800a))))))) (q (q (q (q (q (q (w 0x1fbc42280050bfa 0x8c420b85d481bb 0x17942e280dd0e02 0xab206ec435000a) (w 0x268c117861f012e 0x38ac1f88ccd1d56 0x25cc06e831107aa 0x175204bc0050bca)) (q (w 0x27d453b802d1942 0x17146668eab0462 0x142f285fd0622 0xfc61738dee81bb) (w 0x207c41b88171d06 0x276c5714417901a 0x372515c06d108b 0x1c0204bc7ef012e))) (q (q (w 0x179421a80970eda 0x56c1a34097800a 0x3aaa06ec311135a 0x56e188876d1d76) (w 0x20d407a81f116b1 0x240c01f88131012 0x38ac48383690d26 0xecc18889ab0652)) (q (w 0x34406e40f586c2 0x11445df867d01ea 0x26b41a38437025a 0x56c18885c50686) (w 0x25e04b80050bca 0x203440f8aad106d 0x210207ac5ff108e 0x2a3c1a14097812e)))) (q (q (q (w 0x37618880dd11d2 0x207c42b806d17ed 0xd0c1438907101a 0x56c20e85ff0622) (w 0x10fa1b0c0050bca 0x207c03683e7194a 0xb9c40f443f901a 0xaa42ea8409087e)) (q (w 0xecc1ab828d045e 0x17141b4836112e6 0x56c20e85ff0be6 0x35e06b80050bca) (w 0x374154c21b01e9 0x142f2815b012e 0xd8647a816c86af 0x211c06b83571331))) (q (q (w 0x17940ad80dd106e 0x114a06bc097000a 0x343c691851f08e2 0x13942b1819881bb) (w 0x2a1c294815b8826 0x240aa86ff1516 0x131c5cb867d01ba 0x25c06b8435085e)) (q (w 0x56a04bc3110b8a 0xb0a06bc529098e 0xea430e8b150aca 0x165c07686930332) (w 0x141c06b8453092a 0x2a2c51685050a52 0x142fe81550dfe 0xc44263867d012e))))) (q (q (q (q (w 0x11c465040d78b8a 0x8c4691832d0d3e 0x1b0c6c740dd9a1e 0x14142f8834b092a) (w 0x3720adc15704ba 0x43406b40dd8242 0x19f40ad80dd0012 0x17f418885c5098e)) (q (w 0xcb206bc097000a 0x152a06ec22f074a 0xc4414680ed04b2 0x29ec4d140ed812e) (w 0xc4447c89ab0716 0x29ec146415b812e 0x23a44d5835d06af 0x279c08680970622))) (q (q (w 0xc441ab43a98b8a 0xda45b64357812e 0x4e40f2821b065a 0x203440f883701ea) (w 0x17fc2fe8311108e 0x33aa06bc0d7000a 0x53c06b40f5845e 0x17c432789070696)) (q (w 0x142fe831104ba 0xd5c145844d012e 0x56c2e2841301ea 0x35c4fa800881af) (w 0xd0a06bc3a90622 0xc44145864f120e 0x9742f88da504ba 0xc4406b81210012)))) (q (q (q (w 0xea404b80050bfa 0x171420980f5089a 0x38ac4d1895081af 0x114c4588d8e8517) (w 0x1b42f9898686af 0x207c2fe885305ce 0x205a21fc0050bfe 0x27f40ec884d1b96)) (q (w 0x1ff43bd83ed1bb2 0x10fc37388550d72 0x207c429885705ce 0xd5c24a86450916) (w 0xecc167828b106e 0x35c2fe85ff0622 0x171412e85f10c46 0xc441a18005012e))) (q (q (w 0x2a3206bc80d04ba 0xc4406b82cf829e 0x35c600800881af 0x2a4c14540d78752) (w 0x9742f883111902 0xa2a1abc0970b8a 0x29ea1d4c865152e 0x29dc1c589a3072e)) (q (w 0xd5c1d480d10012 0x56e04b831102b6 0xd942948d670d25 0x28b429a867d0a2a) (w 0xb3c0044357899e 0x3b21b2c3110eda 0x3a2a1d4c3910746 0x17140aa83571b26)))))) (q (q (q (q (q (w 0xd5e06b80970622 0xc444d587e507c1 0x196434b83e6887f 0x17c41a586230766) (w 0xf8408283648a3f 0x1db43cc83651b26 0x2d4420b436582b6 0x14a641b88531082)) (q (w 0x14a41d482a90659 0x215406b831106ae 0x17f40ad85ff06ca 0x241c36242a9800a) (w 0x8bc004825d0696 0x17cc188821b0462 0x17fc1b285fd10a6 0x105a1abc15b000a))) (q (q (w 0xd5c19683690752 0x35c42083110552 0x17fc1b285fd10a6 0x276a154c15b000a) (w 0x2df21d4c93f03ca 0x4b44ac821b03ca 0x214c17385f30552 0x1b40ad88370bfa)) (q (w 0x17fc40f8365101a 0x11bc2ea42a9800a 0x12c32c80bd0c0e 0x424311820b008a) (w 0x86c40b85f1109a 0x200c11a849d0956 0x282c6cc8ddf13fa 0x1e343ed87790b5e)))) (q (q (q (w 0x5a439087230e86 0x214c17385c5025a 0x12e072881f00da 0x1de450582350a3d) (w 0x1c8439187430fb6 0x2f642982e70622 0x12c05e81e502d9 0x203403682a901ca)) (q (w 0x207c41b885506ca 0x17fc2fe85f30b8a 0x56c06b8097000a 0x79403683608097) (w 0x17fc40f831101ca 0x56c41b85fd10a6 0x2f60028365101a 0xcb433e84cf06ad))) (q (q (w 0x37407683930d16 0x211c18885c5017a 0x12c06b8841007e 0x1d0c40885f0817b) (w 0x5ac42b87210c8a 0x242a381e50752 0x2f4096815502ae 0x2034423806d09ae)) (q (w 0x20dc1b2803f05ce 0x1714420881f10a6 0x17fc2fe85f30622 0x56c06b8097000a) (w 0x8bc71940058096 0x12e4838d18807f 0x207a04bc82f0b9d 0x65c42040bd965e))))) (q (q (q (q (w 0x3b654d884081af 0x42612e84331895 0x56e08381170011 0x7d212ec31711f5) (w 0x8541e841f585ca 0xd5e0798d148553 0x16e56d805b0de9 0x18447238d2f104d)) (q (w 0xca418a800886c3 0x34fa1b2c32f0462 0x82c61c43d18982 0x16a42988d7c882f) (w 0x1402219cd7b0b4a 0x1b4c69644398872 0x135e2ab845288df 0x1b5435a451f8a9a))) (q (q (w 0x152e36d8aaa8a53 0x365a2f2c58d16a5 0x80c39f464f8512 0x1a5e2af87a28d27) (w 0x2cf223cc12108f1 0x1a340c9469f8da2 0x1ad62668a808327 0xa2a361c4cf13dd)) (q (w 0x1b5440d428b87aa 0x1b9e36888f68d8b 0x2682018c11d0061 0x2a6463546ff8bf2) (w 0x1cfe0a78d008e03 0x33b23d1c6df14e9 0x1b7c63847ef8bea 0x107e20f8bd69023)))) (q (q (q (w 0x1ac240dc5f916d5 0x11643d74835958e 0x1ebe0348c9288b3 0x129a458c20117a1) (w 0x99c2d744a78bf6 0x323c6ca81c08b5f 0x23de43681c091eb 0x19a42f582c11af1)) (q (w 0x25464838ac29207 0x19c43d482c10bd5 0x1ea636d8c688583 0x11ba221c57d0885) (w 0x4ec6ff446f8b22 0x38224b9c16d02d6 0x37fc6fa4987894a 0x25cc031805d0dfa))) (q (q (w 0x1c0aa890492e7 0x157c1d381c6800f 0x18445628a5e920b 0x164463649a18dbe) (w 0x276e36e8c1c935b 0x7c41df8b551951 0x27be0858c8a93cf 0x8c4115812b1205)) (q (w 0x17f47238bfd0b8a 0x12dc2c785ba8257 0x113463f8cb68b77 0xf142d949038ce6) (w 0x28de4b08c4e945b 0x3660ff80d91421 0x5aa53ac2111cbd 0x8f46c34a7790f6)))))))) (q (q (q (q (q (q (q (w 0x1742540c5f714f7 0x1d8419d4a878cee 0x1dfc1594761941a 0x2a2e2fb8a9c8eff) (w 0x1c6c39287c31995 0x13242a688ac951b 0x2afc0108d028a9b 0x159459b4a8f8232)) (q (w 0x2a766b185a49527 0x218a555c39f1819 0x4e4422486380da 0x2ab61b78c5e908b) (w 0xbe255fc41509cd 0xf1463042f9860a 0xdfc2a187be860b 0x22f475447bf83f2))) (q (q (w 0xefc65a48bd8aee 0x64e36d81929587 0x37fa563c5431851 0x291c0b6816b026a) (w 0x2bbe577844b0f2a 0x2bba58ac49f0b51 0x2bbe57689871aae 0x2bba087c10f02bd)) (q (w 0x102c6fd415f83ce 0x13ce09c84f28817 0x29f2205c4a50815 0x11c1324a7d8556) (w 0x2ca62ad8d4095df 0x27a026c4930099 0xbd452b80c308d2 0x3b4c580409f850e)))) (q (q (q (w 0x2916522882a8927 0x20aa4d1c9a31055 0x1894158439b8736 0x1ad451c84528563) (w 0x17142fe8bf49473 0x292e2838a4a94af 0xd52580c68d0d95 0x15dc1ac4355878e)) (q (w 0x1b7448843c783ce 0xd761ae828c9223 0x2bc2597c089017d 0x7c44db4af18b2e) (w 0x1441549b799f6 0x2cf65c78008800b 0x23345a4c1070011 0x2afa5a9c4c7156e))) (q (q (w 0x5445c74abf8aae 0x1f763ee882a96d7 0x210a5b6c3111991 0x28ca421c849154e) (w 0x42c00448498b2a 0xb1c1324a33823a 0x22064408c6684cb 0x249634385911249)) (q (w 0x27ea5d8c5951971 0x199460249fb9856 0x11c02283488ccb 0x2da65b4882a977f) (w 0xb4a5bbcb771055 0x112a5e8c2570152 0x32444b64bd78ae2 0x1634580496d85ae))))) (q (q (q (q (w 0x27de4fb88e28b1b 0x1d4a5fbcd5500b5 0x7944224bfd86fa 0x29561ea8a54908b) (w 0x271259eca2f1679 0x3374096835911e6 0x231c4a0435980da 0xf5c55548f38afa)) (q (w 0xf1e09c83c69283 0xcb2555c57d10c5 0x22600c315021a 0x43e0be810f00de) (w 0x5f6415811f1721 0x28aa5c8c13f19f5 0xfba515c1f106fe 0x220c3bc869b052a))) (q (q (w 0x30161be871d0e46 0x2fea556c3b51559 0x30a657b8c0d8f6e 0x52461cc3bd18bd) (w 0x31860a880089897 0x3152622c6451889 0x2e8262ac645090e 0x27ec4154c6998c2)) (q (w 0x31a40a68ba093f7 0xf340f087ce9743 0x394c5074c698afa 0x4b462b4a0f9426) (w 0xeb626483ac9427 0x30a2194c3291055 0xc8c3574c298956 0x1a242a884c9184a)))) (q (q (q (w 0x15460f688f28647 0x2cfa479c37f1bf9 0x7c44c14b3f90f6 0x260e3158caa83e3) (w 0x252a635c1371aed 0x16924a5c6450b2e 0x18cc6554b5d96ba 0x31c62b088c88c67)) (q (w 0xf344b1c9631929 0x3946ba4c818afa 0x2a961758aa49917 0x2ed24f7c55b13dd) (w 0xe644154bb585f2 0x110e31284428733 0x1002649c11d1a1d 0x20aa60fc405183e))) (q (q (w 0x47c41545118a22 0x244625d8910823f 0x32a6308882f1c8d 0x32363208c8d0d91) (w 0x139a2b9c5731629 0x20aa273c5630826 0x219441541118222 0xc5618a882a90cb)) (q (w 0x2afe2868117157d 0x20aa62ecc5d08a5 0x88c41543a38746 0x21c6438882a8447) (w 0x20aa193c3271055 0xe2c415432b8656 0xe5e1cb882a8717 0x20aa08cc1191055)))))) (q (q (q (q (q (w 0xcbc415432d865a 0x46e08d882a865f 0x20aa082c1051055 0x454415410d821a) (w 0x486090882a822b 0x20aa114c2291055 0xc741d543118622 0xc4e189882a8757)) (q (w 0x20aa1c8c3911055 0x8ac41543938726 0x8be117882a8457 0x8ca118c2311055) (w 0xc944154233863a 0xe9e1d3882a864b 0x20aa1d2c3a51055 0x266441548f191e2))) (q (q (w 0x25664ac882a9333 0x20aa18dc31d0635 0x2abc4154a919522 0x29a6534882a955f) (w 0x20aa1b1c3631055 0x26ac4154a15942a 0x25564aa882a9357 0x20aa1f0c3e11055)) (q (w 0x28d44154a95952a 0x2aa6554882a946b 0x20aa54bca971055 0x27d44154a439486) (w 0x29b6536882a93eb 0xec2539ca731055 0x2be441543b1863a 0x161e2c3882a95f3)))) (q (q (q (w 0x20aa3f1c7e31055 0x2cdc4154b17962e 0x23e647c882a966f 0x20aa459c8b31055) (w 0x2c444154b1f963e 0x236646c882a9623 0x20aa641cc831055 0x23b44154c2b9856)) (q (w 0x22b6456882a91db 0x20aa644cc891055 0x33244154485890a 0x23be477882a9973) (w 0x20aa657ccaf1055 0x34244154cc99a8a 0x33766ae882a9997 0x20aa5f1cbe31055))) (q (q (w 0x2e5c4154b1d963a 0x2ad655a882a972f 0x20aa675cda71055 0xc746ce476d8eda) (w 0x3406717882a99db 0x20aa684ce231055 0x33444154a319462 0x3456745882a99a3)) (q (w 0x20aa60ccc191055 0x39844154d199c9a 0x34be732882a9a47 0x20aa5f6cbed1055) (w 0x2f244154d3f9c4a 0x2a26544882a9793 0x20aa4d2c9a51055 0x293441547e98fd2))))) (q (q (q (q (w 0x2fe65fc882a949b 0x20aa473c8e71055 0x379441540ff81fe 0x2dbe5b7882a9a83) (w 0x20aa070c31d01c1 0x1f544154897912e 0x6e618e81b88fab 0x20aa531c31d14c5)) (q (w 0x2f6c4154835906a 0x11e623c882a97b7 0x197a268c4d11055 0xc745c5465f863a) (w 0x16c618e85b09717 0x70222bc4571055 0x321441541c1863a 0x2396472882a990b))) (q (q (w 0x20aa34ec69d1055 0x23a44154b9d973a 0xa2e145882a91d3 0x20aa21fc43f1055) (w 0x2f0c4154cf599ea 0x3d607a882a9787 0x23da2a3c5471055 0x2fd441548f7863a)) (q (w 0x37606e882a97eb 0x20aa091c31d0245 0x2ffc415436586ca 0xfe01f882a97ff) (w 0x20aa18ec31d11e9 0x4ac415454d8a9a 0x23d6482882a8257 0x20aa482cb871055)))) (q (q (q (w 0x340c4154a939526 0x2a3e547882a970f 0x20aa5b6cb6d1055 0x295c4154c019802) (w 0x283e507882a94af 0x20aa191c3231055 0x229c46a482b981e 0x3ad442b483b9076)) (q (w 0x1102607c84711ab 0xd5a681c26f1b56 0x158c229435780d2 0x1b6c2e045538aa6) (w 0x36822b1c59307ae 0xc4c33e45c18c46 0xe44196467d8d1e 0x14840cc43918626))) (q (q (w 0x1a3e2838d608a43 0x113433f88410a3e 0x345c4264d45889e 0x1aec3fd88c31a8a) (w 0x1c5628687149a2f 0x3164299874b0d09 0x7e45c188bf0ae6 0x21cc3db842309a6)) (q (w 0x35163b687988d0b 0xc444d58e2b0692 0x2ba42f08833046a 0x20dc665881f0bf2) (w 0x1f24211884d0d0a 0x34464c45e18f4e 0x164426388cd156e 0x2ff2068c50713f2))))))) (q (q (q (q (q (q (w 0x1194229468586de 0x8f449747a78a3a 0x45e08b89e48f93 0x1dd4439871f17ed) (w 0x35ec590492f8ee2 0x2a3445087c30e32 0xb5c669871b0e4a 0x4ce073813293cb)) (q (w 0x2142546ccbd10a5 0xafc32c85f7000a 0x20cc35787530c0e 0x37641b4837706da) (w 0x2b8c56a84a319ae 0x14b42998a8d05ce 0x334c2d285a91af6 0x215c5c188550d0e))) (q (q (w 0x1c944f287db0f86 0x4cc497805b0e42 0x1b1c1fa86ce80b7 0x1a342ca86c6857f) (w 0x19d46e1832c8ea7 0x237452f89a108d6 0x276a235c39b0dbe 0x35ec3ca492f8c22)) (q (w 0x315c176882e93b7 0x279626385071ad2 0x2a6a546c21117c5 0x95c51a8ad58736) (w 0x33d455a88650686 0x20cc18880050516 0x250636a894084af 0x2ad650f8ec30b85)))) (q (q (q (w 0x317a574c6df183d 0x83c1fe4b2186ee 0x21dc6dc42f585ea 0x2fde3128ca69707) (w 0x32d416b8cd30771 0x44419443b983f2 0x23ac3324bfd874e 0x6629980188ccb)) (q (w 0x20c2475c4b11c95 0x114a418c139026e 0x14429544c98992 0x96e12d8d4e8a57) (w 0x397260fc10d0655 0x255264cc235047a 0x215a352c6a51a0a 0x8d46e64cd7914e))) (q (q (w 0x28bc4324cf582ce 0x355630d82429a0b 0x23f40d380130641 0x1c2438d40138e52) (w 0x1a1c3608e668e13 0x311e36b8c468d83 0x35b26aec22f0659 0x15f41e44d61895a)) (q (w 0xc8e19188269acf 0x2c826b6c4ab1955 0x2d52590c3bd0292 0x35b25aac9ff078a) (w 0x6444874d6d83fe 0x128432b4191899a 0x1bc0a8817a899b 0x2c7e1188b1e9aef))))) (q (q (q (q (w 0x13f42dc89030329 0x55428241958ce6 0x265c1964155899e 0x265e64689609207) (w 0x211a47fc55d11fd 0xcc441881d91a9a 0xbbc64c881e9af3 0x21dc19c823505a6)) (q (w 0x59c43e871b0766 0x163c6bc4339851a 0x1b842ac8d250ad6 0x187434583389933) (w 0x1b8460e86ad1732 0x33d416943398ab2 0xce41f983f71572 0xce60ec83311062))) (q (q (w 0xce44668b8b0a05 0x16e4246848b090e 0x34941068b431932 0xce607286e10ab2) (w 0x215c4238edd102d 0x1ab41f98ed70ace 0xce42708673098e 0x1b842ac8d25041a)) (q (w 0x152c55c89148673 0x159c43e83cd10ae 0xcc40ec820d1062 0x16fa1f9c3390a0e) (w 0x215c1d98593192e 0x211c40b89231126 0xce428386e10ab2 0x335c42343f387e6)))) (q (q (q (w 0x141c1f98c070acf 0x1f1c42343398672 0x2d0c19c880c87e7 0xce611286e10ab2) (w 0x164e28381711265 0x16e62f98ec31021 0x19cc344882f14c5 0x184465d8bcd0ce2)) (q (w 0xce44238ec306b6 0x1b844f180d686b7 0xd6e19c8ec306b6 0x33a3e3c58b08a5) (w 0x185c4d9866b0bc6 0x114c0918b8b1936 0x5c455b83a105ee 0x131c283892f14b2))) (q (q (w 0x1b847618225119a 0x33e1ad80850672 0x229c42b861b1989 0x373c616435b908e) (w 0x203440b8851027e 0x1a244b888470cbe 0x1b8419c835b08a6 0xd6e19c86e10b26)) (q (w 0x164e420887f10ad 0x186c356868908a5 0x76c40b8e110742 0x1b8476189250b26) (w 0xd6c403835b0672 0xd6e1ad8841032e 0xd6c76182131031 0x21406b45938672)))))) (q (q (q (q (q (w 0x41c3cb45e386b6 0x10f42648acd156e 0x170c08b8c9b098a 0xe8455c85e30a1a) (w 0x84c7618593071e 0x1b8419c80cf06b6 0x285408c883a819f 0x65c6808bc90802)) (q (w 0xe6c37080850426 0x122c7484339819e 0x33c2ac8b6e86b7 0x29da1c7c8410dc2) (w 0x1b441881db079a 0xcc4404884b1026 0x2c741cd89150672 0x207c66b80cf0dc2))) (q (q (w 0x33c1cd8915071e 0x28e4004438f9082 0x23342838d4908ae 0x23b4339838f1ad2) (w 0xe6c37088410ab2 0x28a40ca438f819e 0x31720cac6730b1e 0x654067839b0dc2)) (q (w 0x1b840b880cf11da 0xc541cd8328832b 0x200c1e68b3e88af 0x1326406881710ae) (w 0xce440681370ffe 0x5c422982a90abe 0x65637081950aba 0x1b8469f85b716dd)))) (q (q (q (w 0x28322aec195019e 0x4b411e81691376 0x121c2f8850510a2 0x163c17485bf0916) (w 0x19cc4c6845310a6 0x39c4657889d0c36 0x157c70888f11992 0x2034036839b0dc2)) (q (w 0x157440f80cf0672 0x122c2438a7e8b27 0xba44c685bf1412 0x114c42987d50b1e) (w 0x32ec344861d0c36 0x1b8447686b1113a 0x7bc2ae881f0736 0xce44068593102e))) (q (q (w 0x4b426445e3819e 0x126a3cbc6730a0a 0x2dc32d80a10c46 0x214c30384af05d2) (w 0x1b43cb8a5f0d56 0x200c406881703de 0x214c10d89a08143 0x110442884af1036)) (q (w 0x1024050841d085e 0x16d476184d50ffe 0x1f6c2f1852d0b5a 0x1e8438987430f1a) (w 0x7bc0b6871d0e42 0xe6c3708593102e 0x207c406806d032a 0xce41c7855d1006))))) (q (q (q (q (w 0x2c7c04e40a1819e 0x157c70884730556 0x2840728e8311ea 0x33c19c838f0dc2) (w 0x22cc09b84c88143 0x654050820d0b6e 0x2860678339101a 0x17e44288abd0b71)) (q (w 0xa3205bc81f017a 0x6562268bc7015a 0xecc09b887b02d1 0x16fc2af8e830802) (w 0xe6c370858f096e 0xce4406806d071e 0x2dc0508215103e 0x244a050c0cf0aba))) (q (q (w 0x3b0c47686b10d12 0x33c1cd86e10142 0x2840cb838e8143 0x186c3da8d2c8143) (w 0x2de2ac86d3198a 0x4640178799087d 0x1fbc428402f96da 0x207c53a8802819f)) (q (w 0x1aba0b4c2e705d6 0x35c421e8a7d0d12 0x2ee06180bb097a 0x2fba0cbc1df1641) (w 0x1ab2155ccbd0da2 0xce634389d119da 0x79c09b83cd10f9 0x277c37d896c871f)))) (q (q (q (w 0x1dc0388008887b 0x12cc02f449b903e 0x348c40f405f8f2a 0x10cc6ab8ce68967) (w 0x4c409d86ee8867 0x17ac73b85ec8277 0x215c49e8850896f 0x19ec5ff44c9908e)) (q (w 0x206a2aec41519d6 0x342a2c9c06d140e 0x59c62c8063159e 0x16b639188c302da) (w 0x1c82115c22b103d 0x28240b685db1db2 0xb9c2fb806d1336 0x12bc71045b583fe))) (q (q (w 0xe2c2908c888b6f 0x23bc61580090732 0x300a2dcc11906c6 0x5440c085db8092) (w 0x16e22f1c5090232 0x211c1b185e30832 0xa06140881e8cb7 0xcba3cbc67513e9)) (q (w 0x3b23eac1150462 0x45442682131792 0x3374004465b8cb6 0x207a3f7c2130a16) (w 0xe6419747e38fc6 0x196c3f7884c900f 0xa2c682465b908e 0x202633c83288fdf))))))))) (q (q (q (q (q (q (q (q (w 0x19dc40481790a01 0x54421a85f100aa 0x170c2388a8282f3 0x345c42986e31a76) (w 0x20cc40b8857079a 0xbdc20345019346 0x5e442848118dc6 0x12bc3fa86230c4a)) (q (w 0x207c42980bd05d2 0x17cc542865082f3 0x8f446b82708ca3 0x2a1419388510436) (w 0xb5423883130ca2 0x2a4420385c3051a 0x5e43718d3b1022 0x200c4198857079a))) (q (q (w 0x10c03780571482 0x114c280881f0092 0x15ac2c585910b1e 0x1cfc08880731ad6) (w 0x21545f881510306 0x213410980850a16 0x16e2037c8470cb6 0xc541954179951e)) (q (w 0x4444034471820a 0x54c14588648a03 0x196e0a98aae8ca3 0x115a39fcd7706c9) (w 0x178c4fd4457820a 0x95a403c1190a12 0x205c12bc53d18d2 0x331c0cd81be9023)))) (q (q (q (w 0x19ec18980490a0a 0x2ff439f817b045e 0x95c40b81110a02 0x115c00481510b3a) (w 0x215c40388410faa 0x66c10288108337 0x1bc42b88071082 0xc4c47d419b908e)) (q (w 0x140443884070802 0x201c51e41bf840a 0x211c0cd885504af 0x28f42f185b88337) (w 0x28f222bc39b10aa 0x2f8c40145b98a12 0x1cfe2a18c688bc7 0xe6442a87d5902e))) (q (q (w 0x1944419819b0736 0x66e42b806f108e 0x3182328c153152d 0x2eec367414d829a) (w 0xc4fa86750a9e 0x153e1cb83d3022a 0x1b2c6b583fb0305 0x13fc33984cf0012)) (q (w 0xe5c1e9854f029a 0x290402182d28a9f 0xfe41fd86bf0306 0x845c38438900f) (w 0x10e608a80030302 0x289c1fc86bf05a5 0x98c48280af148a 0x1e4010807502ea))))) (q (q (q (q (w 0xc1cb83d31346 0xba45ea4021822a 0x2d440f87bd0bee 0xb2c42982770962) (w 0x241436486230c82 0xfdc40182310a86 0x840c2820f07f6 0x165c22b81150872)) (q (w 0x196c428854f0ad6 0x205c1cd88551346 0x861cb83d30732 0x6141fd87970d91) (w 0x84323839707a6 0x28f2057c1151346 0xe6c42a80af02f2 0x19cc36440af8006))) (q (q (w 0x5340048b8f100e 0x16540cc8c89015e 0xe5c1e9838b0732 0x2be4d180210c8e) (w 0x1b3433a83fb1485 0x191c0578ba10d9e 0xe5c1e989a30042 0x1bc1cd88550b72)) (q (w 0x211a010c8470336 0x2bca037c02104ae 0x1bc42a88bb1da6 0x66c01086b307c6) (w 0x83c6f84021908e 0x12ac4638c6e80df 0x2be0f6885305ce 0x8427484d30a1d)))) (q (q (q (w 0x2d2c2a940b597e2 0x10245f284e510a2 0x17ec2d089450f6e 0x21b4642417590a6) (w 0x1ac0ba852d038e 0x1b3c2b580b51082 0xb1442986e50962 0xff417a82f715ca)) (q (w 0x4441468021109a 0xf6466b40b5840a 0xc4c117828d016a 0x6fc40486750cf6) (w 0x2fe41cc88710a02 0x8442088db1066 0x23ac0358740816b 0x2f417a880305d2))) (q (q (w 0x335c36c83d310a6 0xca205ec54304ce 0x2a9c01041758cea 0xa3453c83fe82f3) (w 0x5d4189822f07a6 0x2f440b4185865e 0x8bc1b2828d016a 0x332c40f81851176)) (q (w 0xc4442688331082 0x86c01083e30626 0x5e41978a310d66 0x1ccc05240b58652) (w 0x2f646a8020814b 0x20ca05ac0b511f2 0x283c60741798faa 0x616109802109d2)))))) (q (q (q (q (q (w 0x14345478bf100fd 0x61455982131abe 0x1b6c46a41858042 0x2f20c2c021030a) (w 0x2f610981851a5e 0x30da0c2cad50169 0x213441988170a86 0x841cd88550732)) (q (w 0x210205ec0b5017a 0x17844ad4185830a 0x13a407f88571ac6 0x21442118399102e) (w 0x2d40c289a314aa 0x213401080bd0622 0x1b6c5f68d18830b 0x66e2c4893c8333))) (q (q (w 0x2a2442988510042 0x268c52a819910ae 0x6141098311016a 0x19fc46d40b5817a) (w 0x2d408c80d710aa 0x207a010c02109d2 0x1a04010407380e6 0x31424680b0816b)) (q (w 0x83c14383010c9e 0x149c423407580ea 0x114a058c56b0aea 0x44c38a40bd8856) (w 0x31d465f8832830b 0x21520dfc00902a2 0xd2434083d519ca 0x349c29188331a72)))) (q (q (q (w 0x31b463a8c570b32 0x60c10981bf0042 0x6fe550800902a2 0x31e212bcd2b1119) (w 0x1fd416a82770b96 0x253431285f5103e 0x215c1e6825710a6 0x213425683e30b2a)) (q (w 0x1bc40181830426 0x227a037c56b02a2 0x166422986d508da 0x21542b084df00de) (w 0x6fc2478053016a 0x21440a881830426 0x14e0a88c0316d6 0x13fa037c27d103d))) (q (q (w 0x19b2029c15100a6 0x18e45c28ab1090e 0x2d62fe86d91c6e 0x165c094867117cd) (w 0x98e0a98aa8837f 0x276213ec61918a1 0xb4e0ff83ef1396 0x10fa17ac1150b0d)) (q (w 0x2417bc14b020a 0x203447283e305ea 0xc062f1800885eb 0x3fa1cbc14b029e) (w 0x7640f4839702e6 0x44440b4173901a 0x3344130804702f6 0xbd40ef8173152e))))) (q (q (q (q (w 0x5ce0f281d9101a 0xbd60ef81e51009 0x205a0b9c00502e5 0x4441f0439783be) (w 0x5ce1cb817307c6 0x5dc0ec81e90601 0x53e0b9814f0296 0x7640a78d4502f5)) (q (w 0x53e76883970222 0x3820b9c6dd11fd 0x12243d340e182ba 0x36e22680da82ef) (w 0x1e72180c2090719 0x133c003438d8622 0xe5e2868b52800f 0x30c21eac48918a9))) (q (q (w 0xc03a43d983ca 0x27e166809e80eb 0x4a1f0c1e91549 0x84017401381fa) (w 0x43e101810e805f 0x5d21fbc6a70d49 0x5d633a89ab06ba 0x207a17dc2fb103d)) (q (w 0xbfc40f42fd85fa 0x88e111881e85ff 0x207a177c2ef103d 0xc2440f4307860e) (w 0xd76301881e8613 0x207a1fcc5ff103d 0xc2c40f43fb8c02 0xbce179881e8617)))) (q (q (q (w 0x207a178c2f1103d 0x1ec40f427384e6 0x1e603c881e80f7 0x207a03bc077103d) (w 0x8a440f407180e2 0x92e125881e8453 0x207a126c24d103d 0x95440f424f849e)) (q (w 0x94e129881e84ab 0x207a113c227103d 0x9d440f422d845a 0x946128881e84eb) (w 0x207a13cc279103d 0x9fc40f427784ee 0x9ee13d881e84ff 0x98212fc26704bd))) (q (q (w 0x99c119426184ce 0xc3e133830e8467 0x1fa215c2670c09 0x99c040407f84ce) (w 0x16e0ff805a8103 0x2b7a133c6530b5d 0x8ac2e944398a62 0x123612985ec88af)) (q (w 0x97a247c3d70cc9 0xc446a0425f858e 0x12c61ae8456858f 0x1e4a01ec7390079) (w 0x316a267c6890742 0xbcc14645018afa 0x3124161450f85fe 0x148e1f1884d10a6))))))) (q (q (q (q (q (q (w 0x13ca2a7cd2b11b9 0x1f1a2c3c8470846 0x1b4442745a18b1e 0x105408e84e48b5f) (w 0x11345af8841098e 0xee01d80a6882b 0x16e630984130bad 0x19ba2f0c4c714e1)) (q (w 0x1dba2f1c3090dc6 0x1234715843700a2 0x186c121822a886f 0x214c2e785d30bf6) (w 0x17cc22780db0b8a 0x1c8c57a448d8826 0x20dc1bc83210eba 0x178c2e7c0e5101a))) (q (q (w 0x19c46ba8bcb10aa 0x184c10d822b012e 0x17e442984bb0b72 0x211c2468851142e) (w 0x1784227844d0be6 0x123628685570826 0xc24371835d0cdd 0x19c435482428bc7)) (q (w 0x180637082428bff 0x180e40188a51431 0x113404b86010bfd 0x18162398557089e) (w 0x17fe23985570bfd 0x229425781e31389 0xf4c2cd46199006 0x186410a85bf080a)))) (q (q (q (w 0x175413982270272 0x1234227844d0bfe 0x2144211850d101a 0x155c20985e1108e) (w 0x11cc23485e310a6 0x11d2139c6010c0a 0x155c20984bd1aaa 0x10162118cf087a7)) (q (w 0x108c301878910a2 0x184c2f1447390a2 0x1c41b3459b8976 0xbbc04d80090152) (w 0x2ffc4d18399021a 0x19e45368a731056 0x11d4139822b0baa 0x11ca139c4130aae))) (q (q (w 0x123422782731ae2 0x1784423850d101a 0x166c42985570826 0x132c08684e484e7) (w 0x31403b80710012 0x11cc10a830707a6 0x9cc233861b191e 0x211c246859b10a6)) (q (w 0x20342ab84130bc2 0x66c42b40778a1a 0x10a4419819904e7 0x854428850d101a) (w 0x7442a86810333 0x143440684291066 0xd9e2f0884710a2 0x283411a8d550719))))) (q (q (q (q (w 0x180c17487910e8e 0x187c42983671006 0x20cc211848d0c26 0x143440680770852) (w 0x104c2f0884710a2 0x86c03343678aae 0x10ac3c885d70e8e 0x19e40186530c06)) (q (w 0x9c1198b690135 0x6cc6d48e7e871b 0x9404d820d037a 0x38ac1c685d51aea) (w 0x2e8c2ee41b38dc6 0x205c4cc862306ae 0x26415182a70cd6 0x1b8c23a81b30606))) (q (q (w 0x200c03388530976 0x10a44198423091a 0x2144286880d00ee 0x155c20985e1108e) (w 0xec4130409986ce 0x2e2c20181230696 0x35d4371830d1512 0x175c2ea842b0cf2)) (q (w 0x48e10a801d0a1a 0x8cc544819910a5 0x2440498e2b0246 0x85425e808d08ea) (w 0x10a441983670132 0x104c2f0884700ee 0x2144286880d0aae 0x25c6458b3480ef)))) (q (q (q (w 0x1134429842b05ce 0x2660368413089e 0x110429b847d00bd 0x1f143c6837f035a) (w 0x1c6c39088550e52 0xc940b681730e3a 0x108c2ce845501ca 0x17a091c65300da)) (q (w 0x216c220853708f6 0x1ca4439878d035a 0x5b438e871b0e42 0x1c9429c405f8846) (w 0x1bf43c282b30f22 0xdfc02f80f101ce 0x132c00488550066 0x48c68e84e51796))) (q (q (w 0x86c11980990ca6 0x1234269859d08aa 0x1b403b88370846 0x211c428850d101a) (w 0x2662ab84130bc2 0x39442a837f00bd 0x10ac6ba8bcb0ca6 0x2642eb85d5158a)) (q (w 0x24404982f5102e 0x115404684750106 0x214424684d30b3a 0x155c20985e1108e) (w 0x20340368077106e 0x17e25e80b30a1a 0x9c411f801b0efd 0x24e44ab8d4b1416)))))) (q (q (q (q (q (w 0x250c37f806d0846 0x2362c087508037 0x2114596886906fa 0x19643148ed10272) (w 0xb9c00d87750fb2 0x184c30d885310aa 0x134c22a805f0c0e 0x1dc41b8423091a)) (q (w 0x2144286880d00da 0x155c20985e1108e 0x24e30385b680bf 0x211c428842300ce) (w 0x2df2033c803106e 0x47c196821b0272 0x7d41bc88170622 0x20741b4817310aa))) (q (q (w 0x19c42982e503f6 0xb9400d87750fb2 0x10a4419805f1006 0x203424684d300da) (w 0x178442388510a1a 0x1dc41b85570826 0x2f2c2e7885480bf 0x19c46ba821b0456)) (q (w 0x184c1ae80970bae 0x211c286844f089a 0x1dc2ab84130bc2 0xd4c689406780be) (w 0xfa409e82e305b6 0x352c0b381a707de 0x1cac3b982f5102e 0x23f404888730e46)))) (q (q (q (w 0xc8440187590eba 0x20c211880d17d2 0x180c6528a4e8133 0x205c04881239006) (w 0x8ac1bc809901e6 0x266211880d0436 0x352c0b38b910079 0x1dd443987c50e3e)) (q (w 0x20ca01ec4230ee2 0x19e4096813f068a 0x4f44e08cfa827b 0xcc01e83e90766) (w 0x394211810d0012 0xbd440b868106fe 0x945f488030122 0x2642ea8d7501ca))) (q (q (w 0x108c286880d091a 0x17c41b884710a2 0x104c2f0806710a6 0x9642a80770aae) (w 0x22940fd81391389 0xce24e8d711006 0x11d40128cc304e5 0x20dc03388530066)) (q (w 0x2034428842300ee 0x104c2f088470a1a 0x96227848d0aae 0xd341d786810965) (w 0xcc04684f28067 0xb8c16d8cdb1066 0x1fb43bd887313fa 0x20dc40b84230fe6))))) (q (q (q (q (w 0x12cc419403390aa 0xd341da8681075e 0x3a01ec855106e 0x12843b586570f16) (w 0xf447187511bc6 0x27f41f482e305b6 0x215441b881706fe 0xf631384cc801f)) (q (w 0x291c0b680f10565 0x352c01e87950e9e 0x21cc4a1871f0fb6 0x3c3b887750eee) (w 0x1a6c29b88170846 0x20dc40b837f0066 0x2e1c272400f90aa 0xce340822b023e))) (q (q (w 0x3a01ec11f038d 0x143440684d30066 0x3b4442a85e1108e 0x94303861b0c3e) (w 0x2144286848d08aa 0x19c429805f106e 0x3e03b85570826 0x115a012c2510685)) (q (w 0xce1fc80971aaa 0x3c22785c5089a 0x384121405f8826 0x28ac40b4067901a) (w 0x270c1978855023e 0x2df44ee821b06d2 0x19c0028833027e 0x123402f806d05ce)))) (q (q (q (w 0x155c20985e1108e 0x214c2e2850d101a 0x17e227800f01b6 0xc4c19b8acd15a1) (w 0x1b6c433885680ef 0x86c5be82d5080e 0x228443b8077064e 0x85409f816b0e36)) (q (w 0x215c4ea858480ef 0x10742f88a250c46 0xb7c11a84f109de 0x21cc10d8b7d04da) (w 0x1c843a1871b1142 0x202046c13f02d6 0x31406080a90aba 0xabc04685d5191e))) (q (q (w 0x1dc1c589a3159a 0x2842e280f508aa 0x12f402f8837042a 0x214c3ed82671006) (w 0x12343a1844f01b6 0x4fc0b587210f1a 0x211c00780051066 0x1b42ab84130bc2)) (q (w 0x30202fc50d101a 0x19a021c0c50086 0x104c2f088470a1a 0x17c03bc00f0aae) (w 0x113c209844d0066 0x8ca019c00f0b8a 0x175423a82a3004e 0x2360ed881680bf)))))))) (q (q (q (q (q (q (q (w 0x205a04cc80d023e 0x139426581db111e 0x36c30d8c8f0132 0x203401981d9089e) (w 0x104c00780770a1a 0x78c401400f8aae 0x143440680330122 0x104c2ab800f08ea)) (q (w 0x14344068033011a 0x205c1cc803c801f 0x200c0fd81ef106e 0x1dc0078d7108d2) (w 0x113c406803303b2 0x17a007c50d0aae 0x5fa019c4bb0c26 0x1e46de403d820e))) (q (q (w 0x36d45c9818280bf 0xf60a5803c80ef 0x23603b8bbf0011 0xd1c1d986791491) (w 0x94c48c812d0692 0x2204cc8a110e6 0x14a060c07700e6 0xdd470240e180e6)) (q (w 0x4f603d818281eb 0x186c4ae822716c1 0x1b417389308333 0xc7454341a78bea) (w 0x10641b141b389c2 0x78e1ae827e837b 0xfe42e2822d13ad 0x7ee00a81ac83eb)))) (q (q (q (w 0x131c001890d00a5 0x8fe2638c6c80a7 0x1664138c4951041 0x8fe3088333047e) (w 0xe00184c701c1 0x1da070c11513e9 0x8a419740779b82 0x1142ed4229822a)) (q (w 0xa04756806e84e7 0xd1c12e827e854f 0x92c146425d8692 0x1f9448383170692) (w 0x17e422d8a8a8567 0x8ac4ac42df8c4a 0x9fe1fd827e8607 0x22c03a431784a6))) (q (q (w 0x52c18c8e2680eb 0x9d423880088117 0xcd213ac07300f2 0x1ba192c2dd1c9e) (w 0x18c435c425d84ba 0x352c52343358786 0x49e2438126866f 0x32321a4c3091241)) (q (w 0x299c354895508ca 0x34b21a6c6870c2e 0xa021a9c5950aaa 0x934023828d0446) (w 0x305c1b088dc808f 0x88e19985fd0c22 0x93426d827304ed 0xc4c00486ad16ee))))) (q (q (q (q (w 0xcbc19381210cea 0x9ce184839b1802 0x31ca1abc4890a09 0x93c6a743678ce2) (w 0xe6c355438b87f6 0x1654489889e871b 0xec662084930ac2 0x1faa1e1c94b18e1)) (q (w 0x3b0c69643d38b1e 0x110669889508807 0xd7411583f71a8d 0x185417f866e889f) (w 0x8ac2eb42ff86ba 0x26b465b445b86ba 0xcc17f44658b22 0x11d408c86770136))) (q (q (w 0x20bc61e861309be 0x81c25d8abf189a 0x283a019c50d1826 0x5d415f409b842a) (w 0x12445cb8bdf0a96 0x141c6a98465135a 0x114a0bac591098e 0x22c2b1808d157e)) (q (w 0x64c1eb850d0426 0x31142c684528117 0x1f6126807c811b 0x114a023c04704f1) (w 0x17c06041939826 0x17e2868213007a 0x141c50f8a4b0325 0x23c17e82ac8183)))) (q (q (q (w 0x89c2e84193844e 0x1e400442bf8c3a 0x33f217fc07305fb 0x87e0f68291043e) (w 0x11a6128807104ed 0x366c239c6fb12f9 0x9440ab8cd088eb 0x11f654a84b288f7)) (q (w 0x3862043c0870895 0xbf414042938526 0x26941c882f3008e 0x8ac238835d0222) (w 0x121e24f898a85fb 0x114a244c67b0659 0x10c06180910156 0x244422940439ae2))) (q (q (w 0x14fc34c88008157 0x128c5db40c38a62 0x16542aa8440891b 0x1e7c2d78b3b08a6) (w 0x18740c944418da2 0x102433c89028327 0x128e30385d70ba2 0x12ee3ca86090d35)) (q (w 0xa02266c68711b1 0x2a6413b44db85e6 0x299c22943418682 0x13be36a8c411092) (w 0x130a278c3070e79 0x3144bd82ad08ce 0x143c18b42ad811e 0xd0c0a583db05fe)))))) (q (q (q (q (q (w 0xfec12988851b06 0x2d7c2b443178c72 0x124c4648a670b2a 0xf6e36a894b17c2) (w 0x114a1fdca9f0cad 0x18e436c8753037e 0x119e351832e837f 0x114a249c6471b65)) (q (w 0x1e7c368834d0ea6 0x130e1898326869b 0x100a0dfca03037d 0x972201c5910da6) (w 0x288425b804900a2 0x14612985c507f2 0x9760a483bd1729 0x32fa25bc46d1941))) (q (q (w 0x195a279cd291dbe 0x1a1c303861d0b82 0xd2c16582608a6f 0x2e92130c52b0d9e) (w 0x186c66142cb8406 0x152e33e828c8a57 0x12a42468aed0fed 0xe8e1d18d5c8953)) (q (w 0x24d22aaca6d1a19 0x1b4c266455d8626 0x10ce5dc8432899b 0x100e41e8c110805) (w 0x356a1edc3db09dd 0x2cc409d81610e6a 0x58617383d88277 0xfb21ecc3d71a41)))) (q (q (q (w 0x97a2b1cbd3029e 0x2aa12fcdb1073a 0x164436b8967035e 0x1b2c34684528157) (w 0x6be2c886d7188e 0x25522b4cb050e99 0xd3642f834d0c82 0x1bec0758131185d)) (q (w 0x16060348df881d7 0x1d245178b891059 0x131c269819d023a 0x181c6048b2e8b0b) (w 0x141451b849b145e 0x131c248864b02aa 0x2fa0aac6230d0e 0x193424d8091058a))) (q (q (w 0xb440aa800708a6 0x2fe0978474800f 0x2e9c3cf8afb1ae5 0x3784027850482ab) (w 0x8ac1ae827a85a3 0x1414027804508eb 0x1b6c0ba40458862 0x10c610489ec82eb)) (q (w 0xc2248cc930011 0x186c04b4031845a 0xc6c487809788a6 0x17143438561184a) (w 0xf0e36a83c28637 0x2c8a2c6c5091741 0x267c00484090216 0x28bc282841d086a))))) (q (q (q (q (w 0x10d4758410b898e 0x94c51785050696 0x295c127854a8b37 0x1cea2a5cdb10b8a) (w 0x1b541d845af826e 0x17064178b228b7f 0x131c28481191121 0x754066818c8b9f)) (q (w 0x1b7c1a440cd83ae 0xd2610283fc831b 0x238a2ebc4ab17ed 0x35921e7ca3b079e) (w 0x57a2edc62d05b2 0x1dd43bc871f1186 0x15e43158d6c82bf 0x3bbc2bc89828bbb))) (q (q (w 0x1c1c14845e19956 0x32f442b42918ef6 0xad439980cc8bc7 0x18c41e789090ffa) (w 0x18bc65540cd8506 0x2d82141c579093e 0x120a0c9c6110326 0xafa15ac7c30f96)) (q (w 0x18443578b610ce2 0x1a44229448392c2 0xafc4bf8199051a 0x114a2fac5c50252) (w 0x1bac57881290322 0xafc7388199051a 0x21e461741918b8a 0x190c49484528333)))) (q (q (q (w 0x17fe33786670ce2 0x18066b98ba715e1 0xdd46e88e0b0c65 0x127c3d987811b12) (w 0x18163a485490af2 0x35841ba836b0ea9 0x1dec46183e907da 0x15bc56987fd0ff6)) (q (w 0x22942568b0e8c13 0xabc0c946139006 0x36241b486530c12 0x7fc2b78613078a) (w 0x310c406860110ae 0x18c43aa41939082 0x32ac1ba836b0166 0x15f46c485510c26))) (q (q (w 0x310c40683c503fe 0x210430088570ca6 0x186615b88388c2b 0x1544655837506d6) (w 0x18542be83c51b12 0x64c3028445094a 0x20340ff819d0d2a 0x180442b86531886)) (q (w 0x64e29686831082 0x16a43db88a11bed 0x258a30ac49f0af2 0x215a30fc3bf0afa) (w 0x210425286010f06 0x1822314c52d0d06 0x194c24182af078a 0x20340ff860110ae))))))) (q (q (q (q (q (q (w 0x114a241c5f31886 0x120c30240db81b6 0x180442b81930c52 0x7fc0ce86950a5a) (w 0x1a0c4208c43101a 0x1c2c6e88ec08327 0x1f0c3bd897d0782 0x1eb43d98781091a)) (q (w 0x67434a87490a92 0x20340c9885303fe 0x120e34188411886 0x21dc074877108e5) (w 0xef409b8b0710fa 0x1714094831a88e7 0x17403184728637 0x2034429813716ce))) (q (q (w 0xc6c50b44739886 0x131c19884730be6 0x2d5a18dcaf110a6 0x161420e8d0f145e) (w 0x11ce222852d105a 0x1f7c1f4853710b9 0x11cc3c8878f0ef6 0x2bc434388530d2a)) (q (w 0x1f7c1fd453788aa 0x11cc29b878f0766 0x118434388530d2a 0xc6c419845515e2) (w 0x12ac241845508be 0x7fc0c9885710a6 0x1a0c4208c43101a 0x17cc2fa8a1687f7)))) (q (q (q (w 0x117c18d883307f6 0x7fc296848308aa 0x215c2558c43101a 0x64c42986831082) (w 0x20345d788328637 0x1c44f643fb9886 0x28cc0db82f10152 0x186c2e082c3146e)) (q (w 0x1a1c2ce83e3089a 0x122c00340a99082 0x1c3c16d80a6800f 0x25f41f6803903aa) (w 0x114c00386cf0766 0x1a1c1fd80a915e2 0x1f0c39987690ef6 0x12ac2d487bd0fb6))) (q (q (w 0x7fc30980b310a6 0x1e4208c43101a 0xb6c31b8607134d 0xfb407a836b10ba) (w 0x1dec42b868707d2 0x2cf201cc5a90f86 0x19e418c85f109ee 0x166c51786bf0696)) (q (w 0x19144e340a984a6 0x2a420a8af108a6 0xecc1de8833102a 0xf8c00385d90072) (w 0x20340ff84c70b3a 0x210442b84ab1886 0x4a404b400790a6 0x1c2f98a170b8a))))) (q (q (q (q (w 0x112428b85190a36 0x210429688570636 0x1e0c988530d06 0x2144312857d1ad9) (w 0x250c01b4039878a 0x325427d87bb0efa 0x12ac0ff857d1b12 0x13a42ee874908be)) (q (w 0x214c01c85d9033a 0x1a544208c43101a 0x1c0c98683078a 0x15424b85988073) (w 0x55c21a80710216 0x10245918a33023a 0x1df4419803704a6 0x22844a182171196))) (q (q (w 0x1edc3dd88510ef6 0x16a430988b90f86 0xe422485170ade 0x167429684e90956) (w 0x2104621880d03fe 0x1acc0c988530d06 0x13dc4874007800e 0x2427085c1031e)) (q (w 0x17b421784351466 0x7d42e28191049e 0x214c00385f3142e 0x14b442084c70326) (w 0x1e341859d07c6 0x7e456185ad0ef1 0xe662b882e806f 0x180402ac6bd10ad)))) (q (q (q (w 0x59a04bc81700e3 0x1c941488cfd1b36 0x2e343e180630ef6 0x3cc0fc856b0b52) (w 0xddc09b88d08153 0x1c1c10f83208167 0x2e343e180630ef6 0x3cc0fc83770b52)) (q (w 0x27341db808681eb 0x4c3b9408796b2 0x7346d181c9196a 0x3d42bd8795010e) (w 0x3cc25581f906ee 0x214c40b84e91afe 0x2ec401c4013812e 0x131c26f8c27029a))) (q (q (w 0x2e2c05484fe8073 0x309c2708039101a 0x205c42b84ab0026 0x1af404b8853098e) (w 0x22009c841102e 0x21e263810716d6 0x14f42a085330025 0x1e003852d102e)) (q (w 0x30e2009c1131b09 0x1c1214097826e 0x2a61fc85d0800f 0x1f0a06dcabd01b5) (w 0x1b449b85a9063e 0x214c2fd82e70956 0x154207ac1ff0c02 0x152424f8781168e)))))) (q (q (w 0x17ec30c410b8e92 0x12945a78cab0aa2 0x4761e2844508be 0x17c473882591065) (w 0x36c2e286eb015e 0x3d4428859d07c6 0x145c2cc8495085e 0xdd41b5811d0216)) (w 0x134c0ff859d1b12 0x3d442b8851102e 0x14b434088550ad6 0x57c00700da))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25389360799403214108672004),(1,65289927318514504312086568),(2,15503646772),(3,7932536851990615334952),(6,1261025489527685125),(7,123709622493389),(8,693328631907169929454030012421),(9,66498779337622248556773400),(11,4169401036213244305413),(12,29319882571365127322697757),(13,1042376948950021310358063751193),(14,139103321989303),(16,12953264180),(18,855784546460819496),(23,8117540287061985271860),(24,7859020120265487065128),(25,5192893613643958084440151568261273),(27,314466088827959220380264243220),(28,9408830388271578783897),(29,9961593105865477586959),(30,7969952807179208827027),(31,1139534963693428788),(32,129659876868988179732037639),(33,557138910629564697202163515527),(34,4888610424845006650152507872280616),(35,70124560519167615516966952),(37,1148520721599004838),(38,15436669071),(40,1148544912935280680),(41,65289927318514506325500039),(42,1143967636028563485),(44,29233155003406809704853298819714185436689856610308),(45,982953711112097327789247799321),(47,8301994206005082398760),(51,127003794268213),(55,1044926384022028328),(56,5132046383321661308627506975645725),(57,84121834545192),(58,869289846107152517),(59,7969952807179208827016),(60,84121834528808),(61,84122371432488),(62,52896666505286962776145960),(63,648593671881523241),(64,684622468900487209),(66,1139534415212847257),(67,69823436044575705507471492),(69,9408852904618971553945),(70,9445881510652964077758),(73,13577871053491303620625),(75,292766964819165209),(76,124830114095201073207369768),(77,9445881507352281227316),(79,477902587829124472164515381380),(80,139103321989175),(82,1072084486065494701316231012356),(84,1062976520820391976),(85,9408979020803848470743),(87,37056591627962602989394161418006396953),(88,7859137218253240934495),(89,292764215905853465),(90,1148550411634524353),(91,140204712927445),(92,97019248719316160239206408),(93,42041399453605602031719395905256882308),(94,8302016736649616703694),(95,53171411904630072552577125444015407108),(96,9445818456958974992544),(97,500916415587225365402830603433848907186220),(101,3468280650071422443539),(102,25760382595489226053896558349919545527977566797852),(103,1860113098464960599),(104,1148557008301646037),(106,8523382169133892935827),(107,16980295892),(108,34155733486830476436119574),(109,1085494518420791509),(110,1139508573870653492),(111,13023815693936053395461),(112,97866803617844),(117,8215069165220513699564082417418244),(118,2064596),(119,1148557009375060070),(122,347130055557386422096261875468692711874585),(124,572008833883758614),(127,1148518520562286644),(128,119696643221686665118744605),(130,84122639949876),(132,9408879933364500881543),(133,172884047397395421240873758081636544880668),(134,117107988783156),(135,65287787225962336526418065),(136,86321931657268),(138,84122639835188),(139,990910679572750469),(140,117108257234996),(141,86321663090740),(142,1416236171431194538055580910577790060067029000),(143,117108525670452),(144,117107988668468),(145,43525498938700157164159001),(146,1044962119425335471),(147,9445818463005751959728),(148,9408884439714182652111),(149,72846562344937013403631668),(153,3468379716619109343251),(157,6003850750833714470338859465105429),(158,7969714099905612619816),(166,118207768879236),(167,100609676443681),(170,9408979020803647135957),(173,117108257235078),(175,176478126514201),(176,11806425149669825126425),(180,68010047035894848035495985),(183,76775645027646455489609894),(184,9445872500154771898583),(185,1139543211977056444),(186,77077507516134644235378740),(187,14967087313),(188,819740902612246625),(190,959372834509135924),(194,123709353599129),(198,9335137974920638832680),(202,515045625116864774940935815313),(203,391848905400557597),(204,240180014953576495066407682068),(205,69826572509271),(207,3837386685925652897799),(208,11806335077677747380245),(211,279805581116707001826910928921),(212,240188175866838092727716053004),(215,9408924968811555815614),(217,2810220604639177159488268379147661565448323125),(218,467994533489602041545992814728),(220,9372085527150213128245),(222,968391028141760564),(223,5192928280801425499393309978140848),(224,5111711971772292256281481385705525),(238,4685765761687045275670),(241,1085464278360719400),(248,38388006751547118584045593),(250,127007888285736),(251,1585320401456832529),(253,703177750153868048357413519365),(270,11363433064927097757716),(273,9445872508951670194369),(274,1736757),(275,11611185192),(276,846760851511083048),(277,11073388584),(278,11074052136),(279,11611185204),(280,11074052148),(281,774709854475821097),(287,348491351847953542196158116166552958541959),(289,2064437),(290,1148557008301646014),(291,30829748429675369062522886),(292,34155733486817281692606484),(293,100617059360808),(294,96218475716648),(295,127005338427432),(296,100616522227752),(297,127005875298344),(298,127004801294376),(299,1139543211574468672),(301,8892375605650314879111),(302,176477455261751),(303,9408924972108479905833),(304,42374213537564627163338301114913308713),(305,9408807852128613900340),(306,1035932929870848134),(307,111233277801785856627122193),(312,9445818463006825767088),(313,5192923329040419722055532677595176),(314,1049422835011190824),(315,792724804889280552),(316,1044931881714614312),(317,8560081975006121230376),(318,9445872513900143452333),(319,8892371071810090893352),(320,1044931881580167208),(321,4685936918815461326880),(322,37479061866046405432672284),(325,106115691372596),(328,15975173130948329078804),(329,13577312602188096708653),(333,1153061709319733421),(336,68312426258419626032734356),(339,70126183859667699789512744),(340,77379554463065167384551569),(341,1148557009375371454),(342,39881383598817348051967330852317307016),(344,2576145825548512415943817095938080),(345,1148518521837371432),(346,15938455310677658165280),(349,1139529467276009619),(351,1139538264241578024),(352,77078282337941882249027756),(353,76473413590753348012212412),(355,959370087005102132),(357,66498484090637877402304657),(359,1040432131183157383),(360,69521425950599287017889927),(361,29318849472626708401299478),(363,11806488200064071442464),(367,61147063979169079613332033557783478313),(374,1013430327178879126),(375,106114751782952),(376,97318524297256),(377,132503030849576),(378,85772108046369),(379,864791744037937204),(380,132503634845841),(381,106114751766568),(382,1085453832127152168),(383,84122438541352),(384,1153027619761135761),(385,100615246479400),(386,69825498677313),(387,106114751537192),(388,132504104607784),(389,132503030603816),(391,8855234388183684874281),(392,12282388532),(393,12550823988),(394,12013690932),(395,9408924972107942797352),(398,5111761502976050173704969630416949),(399,8782540869556344792471200375939080),(401,76473450484245343655075892),(402,122112945055167462204842022),(403,103366039732276),(404,103366039601204),(405,97867541938228),(406,846774597487591476),(407,103365100077108),(409,139104395731121),(410,1720444883556638767),(411,14648255082228632199177),(412,42540468506036443022952400717771669557),(415,31434358953969869062979601),(416,57733181580107307199561768),(420,7121298999746992775321),(422,1148557009375387700),(425,9445881522747189420189),(426,15385156547615750807578),(427,7933045822529713258646),(428,4381532852078096414519323231780889),(429,1044962122311278799),(430,16175145000),(432,1139543212379840724),(433,968391031027605556),(434,103364026220596),(435,1139548710609158308),(451,314467903397302783790098489373),(452,37478951172067865758367772),(453,1085494518957334568),(454,9445872513899807907892),(455,572010482681192468),(456,842263300809064500),(457,139100906020916),(458,423386195876323335),(459,9335065929424986906758),(460,106115556941876),(461,139101174472756),(462,140203907670151),(465,801735851965055028),(466,139100905906228),(467,139100905775156),(468,4685765755087962161160),(469,7084401006900166230069),(470,986407079945412756),(472,9445881522746920968385),(476,53171695937603870008635611007513075741),(481,9408979015305619218625),(483,436896997979791385),(484,210015244501051),(487,7748194936498224836867085530775596),(488,77380144799411771899355281),(489,77380144799410672119767247),(490,9445881510651890360486),(492,77380661164109204261380241),(493,631425893449080645402697932988),(495,105565935550637),(496,11806488226453558624273),(504,34154552751081376004120596),(505,1540348727217864726),(507,626470506219318860588716105780),(508,15638257704),(513,9408979012007151460502),(514,227056064061465),(517,99135754568062822179479577),(520,1013427027301343385),(523,77077913344508114605678737),(527,436896997912608790),(532,463918594066292761),(533,131957033582633),(534,1585336894333091919),(536,4868332964280801698196205312524424),(537,106390084248986847541559328),(539,4706091024657542326580500145471528),(540,1585335794821455904),(542,53174799220542074362465852181838970886),(543,864791743836618804),(544,9408979020803177111709),(545,38387564200849227957854240),(547,12839492374438441811996),(549,224306412503116),(551,633901773564531379452405776424),(555,1044959371517657128),(556,37480131907821365780660252),(557,1085497265722130472),(562,77077507516135194125549774),(563,9482765994895569223732),(564,6752301054681798467624),(565,9335137985368415305780),(567,1148557008301686999),(568,90170222338100),(570,8892123368331013423144),(572,127557644099636),(573,968374534258720808),(574,9445881522744772165672),(576,1860056472676393039),(578,97867072053300),(579,193520556802127),(580,950362886475251764),(582,1585329197751590944),(583,77380661380307826039554231),(584,8117535783460613013638),(585,9408884439714182324359),(588,38386973864500975047540758),(589,80274080735272),(593,841869351348310657406776025140),(595,980559736975407674567556546601),(596,871594416633681794125422395417),(600,1085491768163991592),(601,103366374359080),(603,1135039063399112893),(605,980563363679079543260559556668),(609,103366643712052),(612,1144040763551522910),(614,1148557008301170740),(615,1153060607526183069),(616,8117540287063797055540),(619,1013431426824708302),(621,8892375574859828232232),(625,29319845686869884097708052),(627,972894631258988692),(629,3800421126440300650518),(630,9445872482559699771552),(631,77078356133924275756736700),(632,7121298999745717608488),(633,631425893449107662051384680598),(634,28412966809682178847457300),(636,15053106167432971141196),(637,1000293939306747561356342763552),(640,4685909894467978453017),(647,132503634845736),(648,1013428127953821748),(655,123709890928846),(656,121508518396059),(657,7464553204347507427549738885980201),(659,999917329071923353),(660,1148557007093506231),(661,1148557008301686989),(663,1720501510016475198),(666,968374535534575763),(668,1261055728781959193),(675,9335070434673411792948),(677,9408924972109753909288),(678,1013430326977044532),(679,1139543211641372736),(680,572010484359241776),(681,121510330744989),(682,8560244116687334580276),(686,1017933926738911284),(688,139103053717710),(689,792336938111085706143752126505),(691,17047404599),(692,693272113813509267138646638617),(694,7748194942845085259225203839696924),(697,1585320400987480096),(704,277313379838514095941587451913),(707,1540348727217864729),(710,8523395679382884524164),(713,31131869181592187378540564),(720,123710025162956),(726,1062190940680545106213036302356),(727,1261038134179864584),(728,626465669888815046177879900213),(729,4685896368825488080928),(730,34155954870277359087591444),(731,13577312604388730609681),(732,1085495067840979108),(733,68010194893611054184792209),(735,1148557007630540993),(736,8117549295362765340820),(743,968391031631585332),(747,911162256478245238453016469545),(749,13577375657531822956585),(751,4685981958661636341798),(752,172882219708903692861479512153239513825312),(753,139104395952254),(754,1148557008301678808),(755,8560329705974398378119),(767,633901169101689139327107727535),(768,9408979020803512918229),(769,12101712692829194076185),(773,1788117074863382532),(774,4132561606655657492524),(775,4575283472122610548780),(777,4462662491400873231986527679283225),(778,572013784035090464),(783,4685909887870908686361),(794,13503521126143398363185),(795,38085258954455229361668140),(808,968374536943902772),(814,15680241429891399680048),(815,1139537709519003701),(817,34155733495837676966060064),(830,1148542163887808564),(834,1842040971433844782),(839,8302025744948517314766),(841,8117414155484079988869),(843,9335137992517186986129),(846,1157564209300668468),(847,1148557009375166637),(858,1013430327178879111),(859,9335137992516583030937),(862,572010483352510493),(864,9408979010907908071607),(865,972895730300821651),(866,1148557009375518913),(883,9408979020802640289975),(887,213856219611140),(888,1396185707164516377),(889,1769943792292634630),(890,218254266122244),(891,572025878662881333),(892,7139687984254112194573736949940256),(893,222652312633348),(894,224851335888900),(896,9445818460806795747517),(897,31435871731111196889497625),(898,3800421130838347161622),(900,1265568123831263254),(904,3350799),(905,3481873),(907,106397573658627413568126984),(908,12987079838376621506589),(911,3449113),(913,3514649),(914,3547417),(915,3350811),(918,3547421),(919,3383583),(920,4685896367174207094806),(921,3547423),(923,3252517),(927,572025878662799389),(929,3481897),(932,37480131907821365579317276),(933,222657145061452),(934,217707194990636),(936,222105241501740),(939,1441187619047546897),(941,18135842811238431282331656),(943,8597155632980245651604),(944,279793189258058012312113192982),(945,231451358846998),(948,3547447),(950,100615582687284),(957,3547457),(960,3318109),(961,69825498579009),(963,11806479192865823432752),(966,3481929),(967,3514697),(970,217709342736460),(972,100615582834820),(973,170430141308983),(975,1148557009375387855),(976,3416405),(977,76473450484232698465886397),(978,4685864843627626438664),(980,77077323035185856701276317),(983,4169432572404678443025),(984,210560637919254),(986,140202833862860),(991,4612122911576070422557),(992,34155954870293305093259286),(994,3383655),(995,1013432526134952140),(996,38387195094810625283792928),(998,572019281996030039),(999,4685909895569302077472),(1000,69824827408439),(1005,3481969),(1006,9408969986661927780404),(1009,81373725884456),(1011,12138466566639385706544),(1012,633902378470167533839113682996),(1015,968380035038740532),(1016,117112149426308),(1023,1153061709319626945),(1031,3468379734762661847065),(1037,10920936392636995239961),(1038,11806208974137992618001),(1041,1540300898462031959),(1042,4169428084752130506774),(1043,139104396042404),(1044,29319919505384022590332953),(1045,106114818875444),(1047,119861063303365),(1050,633901773380059437864664465460),(1055,8486470664936548933766),(1057,138552828133500),(1068,1400655222267109405),(1069,188023401332823),(1071,140204713058492),(1072,2892057),(1073,29319919527894322736472084),(1074,104465886789684),(1076,28412966809682178847457288),(1077,436896997308571656),(1079,1540284404713701401),(1081,3383639),(1082,3800452665381587591190),(1083,3383607),(1085,154485544902678),(1088,69825498374169),(1089,3416445),(1090,1071984270166614182),(1091,84628386433217747979804692),(1092,1720444884228038718),(1093,1153060609606951132),(1094,1153060609002791125),(1095,66498963579883003948712076),(1098,1261043631469543441),(1099,584376011005927966967048994868),(1100,1130524467246309524),(1101,77380587570808037050065044),(1102,1153060608063275196),(1103,1153061709319864540),(1104,3383679),(1105,999917329072046103),(1106,9663881225),(1107,8523538487),(1108,9445872506201683009693),(1109,1148557007965921468),(1110,8302025742199402209332),(1111,1148557009375207613),(1112,3579082717203525869585),(1113,1148557007965921332),(1114,3579060207452061884454),(1115,4685909893919564873760),(1117,141295700901952),(1118,3579082729298825060374),(1119,3579091739247999762464),(1120,1819489987679600669),(1121,3514721),(1122,2892097),(1124,1148557008704340161),(1125,1720444882952658999),(1126,1139534415213011077),(1127,1819487788119474205),(1128,292766964819140630),(1129,12987070839973862440989),(1134,1153060609002799292),(1135,1153060608666992819),(1136,1855545175393943584),(1137,3320765255823988736044),(1139,139098758209588),(1140,117110606028852),(1143,990910129816936500),(1145,96718677764131257546252317),(1146,76472859846120726573711412),(1147,41875144485144063628145144922815725621),(1150,3416373),(1152,9445872508949925167261),(1155,140200551833772),(1157,9335137999664684212432),(1160,9335137992517187469517),(1162,1148557008301629628),(1163,4685981958109330276384),(1164,227055460081686),(1165,194070111248406),(1166,3579091736498750619670),(1167,4685909891720205828118),(1171,972895731307413637),(1173,1139529467276443853),(1174,1337638912679927846),(1175,1139543211977121980),(1179,34155733495824480947347476),(1180,3449175),(1181,3137879),(1182,572019281996005463),(1183,1441221704109391897),(1184,1148557006153900205),(1185,3449161),(1186,31435650401719606072344584),(1187,31435650392705809076453384),(1188,31435650401713008331194376),(1191,38387195238940657437827097),(1193,3320792278522472734724),(1194,139100905914420),(1196,100616321007668),(1199,1040437629076996246),(1202,126457864577158),(1204,3514711),(1205,2810167),(1207,14094442976435948740702),(1209,15090697706923012390937),(1210,29319919527907518889558048),(1211,1585329197751697440),(1212,9445818464106941382829),(1213,7637744768020833730696),(1214,122113314206227216940310560),(1216,34155733387751284634075144),(1218,117112150016197),(1219,1585320400853245984),(1220,1585336895406874641),(1223,10330613552982870114321),(1224,4132561614353581309996),(1225,846818997066093715233740349462),(1226,34156213124694392430731296),(1227,5192928284428645720630111487107229),(1228,103366375276596),(1229,34155733387751284633968660),(1230,31435650392705808942235656),(1233,106115557081140),(1235,279807698323500492044639010848),(1236,279807093712985204193264795680),(1238,9408852906269715611783),(1239,29319845686869884097691656),(1240,4685909890619016650777),(1242,1139548159443697837),(1243,19647332181191590783664148),(1244,1139538264241578148),(1246,18740379517029239962648584),(1247,3579051193653321211912),(1248,154487222747158),(1250,31435023104301719850500104),(1252,10330424401798990340103),(1253,2629913),(1255,1396151622304055321),(1257,122414069556793613960232966),(1258,1720444884026351671),(1259,1044959372659425413),(1260,1261030437799796758),(1261,119696643086577026762129440),(1262,19647258394216945212899336),(1264,29319919505397767626555414),(1266,1139534415213011094),(1267,38387453349227657217417241),(1268,1445708812874547232),(1269,2292169806059659504054935750869000),(1271,1013428677709635731),(1272,96718234826099057001496593),(1273,11806353092076122742801),(1275,172882219932034958511728357933156462329897),(1276,1148541614467752086),(1279,210015244443713),(1280,4685981958111276490793),(1282,2398324448454615703560),(1284,34153925476212827893211156),(1288,12987016787981905698841),(1289,972895731106570263),(1290,1153060604707446836),(1291,15435964521),(1293,1927610467087081566),(1294,2878034374362090676251),(1297,66497856833787026402869393),(1298,77077544414117043620905126),(1300,8523409190731657134287),(1301,37783101119874337782046742),(1302,572008834085126176),(1303,118209782145156),(1305,117108525670534),(1306,846777345394130996),(1308,8302007728900404772999),(1310,1736829),(1311,1612380483202383975),(1315,218254735982601),(1317,9445746396066402181280),(1318,1139500876215558196),(1320,15237582615368918556697),(1321,1139543209829392544),(1322,1040437629077045423),(1323,132506654711860),(1324,1139543211641413806),(1325,10330469437794794242065),(1326,1013431976379195542),(1327,1153060609606951100),(1328,972895731307454597),(1330,1044962122310688903),(1332,7969952822025031721012),(1333,1044959369370869893),(1334,124807187562548),(1335,12101951378660031537177),(1337,124805576818740),(1341,38387564205356125113475113),(1344,4685981958109330333737),(1350,8302007694811181654068),(1353,9335020892328060756020),(1355,100617059221556),(1356,12819341489),(1357,2064469),(1358,12987651859851130929184),(1361,38386604799001366425370656),(1363,712789),(1365,38386973855468483804078100),(1366,4611978784842451255318),(1368,1148550411634352305),(1369,1736791),(1370,633901773564549398249499918496),(1371,9335065929974743187604),(1372,139101174472878),(1373,12101573076292473487368),(1374,132506655056079),(1376,4685864843627962171424),(1378,138004548583588),(1379,12987070831176628543513),(1380,968389374981496855),(1381,1153061709319749822),(1383,1787959290313760772),(1385,1720444883154198590),(1387,1139540462862303411),(1388,1130522268155822230),(1389,10330361346456203501573),(1390,500954135271504611083693451522241779335200),(1392,18777455051249496808386898365258080264),(1393,11806425149670160670752),(1395,1396149973036507155),(1396,1139543209829449888),(1397,12987079838376621940768),(1399,1035927981531652233),(1400,140202699579596),(1403,227054990139447),(1404,9335025395928627650612),(1406,9445881522746786693308),(1407,1139535514053419196),(1408,1153061707239350462),(1409,1261025489527570439),(1410,14647975849153043628057),(1412,176480139853886),(1413,210015244132399),(1414,1148557009039663292),(1416,1139542110049198132),(1417,1824027674583752780),(1418,1585320401457242144),(1419,1139516820879081524),(1420,2515258979330831625076551089963012),(1421,1720444882952609847),(1422,1153060607123234868),(1425,990910129817288852),(1426,14094897809208430420000),(1427,25389360799404313821626372),(1428,68010268680586249578455185),(1429,1261030437799796756),(1430,1441220604597854240),(1433,990910129816248341),(1435,8117535783463230349364),(1436,1441187618108071968),(1437,9408979020801432281245),(1438,69823436044574058253271172),(1440,1148557009375428796),(1442,1589788262325731336),(1443,1819489987478298665),(1444,959350843269759108),(1446,9445602263833748308143),(1447,31435650401713008196976648),(1448,85770296107069),(1450,572004985794428960),(1453,19647332235236435579535368),(1454,38387453493361539474243616),(1455,139103053660317),(1456,9335115471767049961629),(1457,227053312335894),(1458,1148550411030372524),(1459,31435023095294520595759112),(1460,959372835784204340),(1461,8523368657784918974599),(1464,4685720713594600103944),(1465,1085498917339742412),(1466,1153060609002537147),(1467,77380587633869974691758132),(1468,67103352950441142543122578),(1469,1783495277937418316),(1470,257506036793989633953746829320),(1471,257506036793998641153001570312),(1472,9408965495159814340742),(1473,1860043275114045481),(1474,1148550411634524366),(1475,116009483796532),(1477,5756068781163868618805),(1479,8523368657784918950023),(1483,117107988676660),(1485,13023869716791220813832),(1486,972894630654926900),(1487,3468379745757778149401),(1488,8523395679932774555780),(1492,572017632325673008),(1493,1441187618913329169),(1494,391848905400328212),(1495,170428664832025),(1497,1441291523097853977),(1498,72845455315073572302602373),(1500,1585335794821341216),(1502,119859250946199),(1503,104465886683271),(1504,1585329197751713884),(1505,8560307180824805031988),(1506,1585320401456799761),(1510,1139548160853287132),(1511,9335065929974743072916),(1512,71938096854073946101915783),(1515,1837521980657090636),(1516,1148557008704381135),(1517,9445872508950931685428),(1518,1153060609606516909),(1522,227056064118871),(1525,279807698175895011507852148768),(1528,972865490711117959),(1529,990912328840544404),(1530,1085495068713132084),(1532,139102516387892),(1533,1585320400987488321),(1534,1139508572796952628),(1535,117109934825524),(1536,959370085729984564),(1538,10367633169960086642720),(1539,1148557007496159389),(1541,8154032891064920555552),(1542,1855536378629718081),(1543,17047404726),(1544,1076479072627450006),(1545,77380144799408472895103136),(1546,227054990180374),(1548,77380661434346623454306356),(1549,1855540226450571272),(1551,959364588171845684),(1552,4612122917624860639254),(1553,436899747228819511),(1554,137454457340082),(1555,990910679573217413),(1556,508960090045816887),(1559,10330613566177009647636),(1561,762648444787387575371703951380),(1562,9335137974922383663249),(1565,27203708975713964821717033),(1566,1013428677710028948),(1567,227057674674231),(1569,1139528917520195737),(1570,9445881510652964102334),(1571,1148550411231813822),(1573,391848905736118304),(1575,9335178530960543547549),(1577,9445818463007429484711),(1579,972895731106570390),(1580,1585320400316006429),(1583,2398355985748178763798),(1585,1585336894333091865),(1586,38386973864503723826855968),(1587,170432825581593),(1589,1261043633482833928),(1590,999917878962176135),(1591,1441205211435032624),(1593,1139543212446990500),(1595,1261061223655587857),(1597,1860056472676524094),(1598,314470925933356882029489668128),(1599,1130525566757953671),(1600,572010484359159833),(1601,68010194789996373361197108),(1603,1441187618913443865),(1608,1819489987679658030),(1610,1585336894332993561),(1613,9445872495206566863053),(1614,1396185707835744278),(1615,13577312605488242237457),(1616,1135039063399170237),(1617,999919528296767623),(1619,111225344864159681416273961),(1620,9335137995815453892814),(1621,38387453493361538668937248),(1622,72845344589573134576918664),(1623,1139543211976663092),(1624,8523413689382341042342),(1625,9445818463007429746864),(1626,11806353092076257116189),(1628,959364588171894836),(1629,1139543211977179324),(1630,140204713058524),(1632,53174799185879753336284697128371142662),(1634,1148557009039925461),(1638,118209782268051),(1639,8117540287059971874949),(1641,11806208965891655467037),(1642,122113314206227216470376477),(1644,6652887870845875657039992180015174),(1647,9445881522748464226476),(1648,1396163717401862169),(1649,1842001386330562566),(1652,193520556818449),(1655,227057674674241),(1657,463924093771915289),(1659,572010483352567840),(1660,19647295278696244109811718),(1661,10330469431197724491796),(1662,1441187619047645213),(1663,1013431976379195415),(1665,54504352009753514187822073206347735048),(1667,1261055726365909000),(1668,1139511321576022068),(1670,1044959372592316565),(1671,990910129816895621),(1672,1585320401322909713),(1674,1144014920733589556),(1675,532376179027004774756190240797),(1677,6490680587498127771642427137720345),(1679,4685909891719199383577),(1682,9445746396616225054880),(1683,1144037465621504206),(1684,1148557009173881015),(1685,141304224686144),(1689,4685981958660562739208),(1690,77380144799411771630887057),(1691,1139534415213011092),(1694,1837521980522930254),(1697,1396172513025007638),(1699,9445872508951737106596),(1702,3468379716618840883220),(1703,8892375605650314879142),(1704,1148557008368713906),(1705,1013431976379195590),(1707,193520556695584),(1708,9335065931074389057742),(1709,732948758678933967724783665156),(1711,8301994206003069091976),(1712,1585320401457127441),(1715,210015244525627),(1716,1139534415213011140),(1717,999917878961578119),(1719,3210026233041032257544),(1720,123709689569425),(1721,1148557009375445212),(1723,7932820611758059298951),(1725,1585320401457225760),(1727,119311306506264),(1728,77078245444445487419154622),(1730,8117526774611486359576),(1732,69825498456124),(1733,3320765255821304053764),(1734,999917878961954963),(1736,11806488200064608370720),(1738,8744747577974843482260),(1741,2398360480549699772420),(1743,1783478785128718412),(1745,218254736023556),(1753,1071984270166999175),(1761,116561924366485),(1762,1139540462795194525),(1763,227061969379350),(1766,154485075001366),(1769,176478529241175),(1770,309512213530320782689804173358),(1771,37782252628212986168188974),(1773,3468379737510031597576),(1775,10920940892388331913241),(1780,4685981958111478022169),(1781,12987079847173117673559),(1787,1720444883556900943),(1789,12101532530699741241369),(1791,1842018978516606982),(1797,1819524072808636460),(1801,990910679572783237),(1805,1585388571379499040),(1811,1148524020133937302),(1813,106115691372716),(1814,869295345343234198),(1818,1720444882952626235),(1819,140203907670214),(1821,217707664891948),(1822,1148557008100139191),(1823,9445881521099398504638),(1826,9408979015306290380975),(1827,132506990731460),(1847,4169256928720676110353),(1848,1153060607593136285),(1857,85772108210197),(1863,91819019935876),(1866,19647332212716788175257620),(1868,279803768724115274511576932374),(1874,9445872508950931685533),(1877,896316943107244164),(1879,170435509936150),(1882,12214853719),(1888,11806425149670160703520),(1889,139103322218702),(1890,131406270963916),(1892,1139532764468928638),(1896,10201079841),(1899,1153061709319626942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611936 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37ea0c8c0db10a5 0x1d2422f84610fce 0x15c42bd85fb05ce 0x35cc07a88530b3e) (w 0x1a0442a80070a5a 0x1542057c0af09a6 0x6440c9c2e70956 0xdac08e810b0a2e)) (q (w 0x215c2be8d8906ea 0x134c0ff8681015e 0x2be003885100da 0x42c22c845f169d) (w 0x1dec392843c8217 0x1ff409a812f023b 0x42c28d8ad30e62 0x36241e2836b0506))) (q (q (w 0x42e2fc806d03fe 0x14b42b580f510ae 0x1c340885509a6 0x1e445374191815e) (w 0x16d4072831f1646 0x3d4429859f05ce 0x21540ff852d1ae6 0x1c2fc806d0d02)) (q (w 0x42e2be810a81eb 0x17e417384ab0561 0x3d408588568393 0x134c34080070322) (w 0x2b8c42940af815e 0x86c39188270ef2 0x7fc036875b02da 0xee207ac0f306ee)))) (q (q (q (w 0x18043bc8857056a 0x5b442987230e4a 0x7fc03685f90b6a 0xddc07980f510a2) (w 0x14b405785410a66 0x8943408855000e 0x329c313860e815f 0x23f43ed821d0cc2)) (q (w 0x12ac57187730eee 0x17e40fc837705ce 0x3d4038885281eb 0x214442a8c43102e) (w 0x39404385410a66 0x35fc6c28c27102e 0x13a442084c71886 0x1a0442a80070a5a))) (q (q (w 0x892003c0af101a 0x148a003c00709a6 0x16a41b487bd0fb6 0x12ac2fd859d0cc6) (w 0xefc63d407190a6 0x296c4e5881c815f 0x1b740db80c081eb 0x317a085cd37125e)) (q (w 0x4b42b583bf09f6 0x2e3c63688331da2 0x244298b3d0f02 0x233415d810b088e) (w 0x141c263819d0d2a 0x646003884d1082 0x6de4668a2f13c9 0xefc3b88ed112f9))))) (q (q (q (q (w 0x21440db8833015e 0x215c42987810322 0x1a54068810b088e 0x1c4268841033a) (w 0x272c59540d18486 0x29ac13d410b87da 0x5bc0048125045a 0x94c1fc85c50bce)) (q (w 0x10c0448008824b 0x10e24d820b12f6 0x10c062809108a5 0x10e24d820b1ae2) (w 0x4a044c68301a1 0x89426384e902ba 0x892044c52d0112 0x28b442b40919886))) (q (q (w 0xbd41bb856b0b22 0x141c11240c5902e 0x5c41e9845281a3 0x8920b8c6dd1222) (w 0x2cc4198d8d0b62 0x2240628817101a 0x3441218007109a 0x2102059c007109a)) (q (w 0x162c2c786dd0066 0x1a0c28581710b42 0x316108813c8067 0x162c2c78d590449) (w 0xb5405d880281a3 0xfa41f38c9f03b2 0x13431287710fae 0x214450b83bf015e)))) (q (q (q (w 0x35ac5b588330a06 0xe5c29388cd02a2 0x142c1bb8841098e 0x205c01980d110a6) (w 0x22429686830067 0x90c003884d0166 0x16841e28d16809b 0x532057c8530ad6)) (q (w 0x151442089f9022e 0x13442b846f10aa 0x22440b80b30a16 0x1e2968007109a) (w 0x13644586110bfd 0x2262be81e7126d 0x71a059c8c30951 0x23c24d81c501a6))) (q (q (w 0x13c47158227055a 0x37a205dc209060e 0x213442980d18956 0x10bc12c8cb081a7) (w 0x186c22980d310a2 0x22a4267854f1ce2 0x14b441b83a1113a 0xd5c3d140d3800e)) (q (w 0x10644178a2f024e 0xccc4458c330d12 0x1c296854f0c22 0x224429413d898e) (w 0x1c7447e813d0113 0x1c41b806d02da 0x34c40b81f301e6 0xe3a069c80d109a)))))) (q (q (q (q (q (w 0x2204419413d81e6 0x34e406884d01a6 0x2aec3c687bd1929 0x2240728b230812) (w 0x12ac2fd806d0a5a 0x1da4633408990a6 0x2034044884c82e3 0x22600380d31a56)) (q (w 0x20ca069c2ef1699 0x12ac06981919902 0xe84738854f10a6 0x716003852d106e) (w 0x49609282531999 0x7f42be8613142e 0x1acc42680bb1006 0x14b40c888530742))) (q (q (w 0x34ac42984ab106e 0x2ee4268007038a 0x222c1ae86890099 0x1366958a590612) (w 0x20cc0928de910a1 0x13442984ab071e 0x1acc00388370a5a 0x2ec40b80f3109a)) (q (w 0xec2044c80d0112 0x22405dc8571176 0x89434a8007106e 0x64615c82468113) (w 0x5aa044c0890485 0x20ca0e2ca47159e 0x1a3a00ec0a1003a 0x340a0e6c58b0b1e)))) (q (q (q (w 0x90a0eac7430f1a 0x85e41b81fd803a 0x226044821d800e 0x361461380031691) (w 0x13a442084c71afe 0x20dc296868302ba 0x2802001c089000e 0x14c41980bb0afa)) (q (w 0x41c043800910a2 0x131c6bf8d85184e 0x57429684e91082 0x215400388370112) (w 0x2134001868310a6 0x21e0a68c568007 0x35fc61384df105e 0x1a2440b853d1082))) (q (q (w 0x153c44583a10ce6 0x20dc0ae852d09d2 0x22442a80031a56 0x4a001c84d000e) (w 0x150c4208817098e 0x13a442680030a76 0xe044815d0a5a 0xa003c0850485)) (q (w 0x34442b4003843a 0x203442888530b7e 0x20ca009c84d044a 0xf0c42b813d024a) (w 0x205c4268013044a 0x1f0a009c243101a 0x214c001897702e2 0x21340f38c0710ae))))) (q (q (q (q (w 0x15f450d8850810b 0x20cc63188c3024a 0xc6038857010a 0x4c1128853109a) (w 0x1582009c243101a 0x1341ae86111966 0x1361f18d2b0612 0x2162078063137d)) (q (w 0x4c121804d0449 0x229425689ae8027 0x18c05f40899006 0x138c148816d006a) (w 0x1f0c3bd872503fe 0x20dc42984ab1422 0x2c0a05fc003109a 0x324476040d180ba))) (q (q (w 0x1bd44be83c11c76 0x3dc07480d10df6 0x1dec39281ff017e 0x20dc4298a110f86) (w 0x20340098003109a 0x1e7c2b08600817f 0x16942b5815481a3 0x1c9434087c310aa)) (q (w 0x121c5eb41258006 0x32d209ec5a518b2 0x1f0c3bd82911b36 0x18c09786fd027a) (w 0x49467d816d006a 0x7fc00186bd10ae 0x89441b80f306ee 0x21344068013102e)))) (q (q (q (w 0xc2804035817e 0x5562b28600827b 0x4f40b8c8570486 0x265a09ec84d106e) (w 0x114c30b8901097e 0x1b443cf868706a6 0x22442a89b110ae 0x4f442080fb0cfe)) (q (w 0x213441b81ff0006 0xadc09785808113 0x1c941f6816702da 0xdd45ae87c30ef6) (w 0x36241e2857d18c6 0x3ee329800303fe 0x16043a68da302d5 0x1dec392893f056e))) (q (q (w 0xdd41b58b5d0f86 0x36241e2857d18c6 0x3ec07b80e903fe 0x194c42688370006) (w 0x215c220824281ef 0xd4044883301ee 0x4e4068013017e 0x205c0f980f30491)) (q (w 0x4c426880d0006 0x2ccc4ce403590a6 0x17ec255806d0492 0x2034001856503ce) (w 0x214c1218013109a 0x215a01ac225006a 0x1c9409287c318c6 0x4c001806d02da))))))) (q (q (q (q (q (q (w 0x3cc42681f3006a 0x2aaa044c817101a 0x2fe0aa885703ce 0x90a07bcbb91321) (w 0x4c01a8089017e 0x2fe001880d109a 0x90c2b283a10a9d 0x2d1463140fb906e)) (q (w 0x4d408e412583ce 0x7fc63181250f86 0x3ec001806d02e2 0x203404480bf01d2) (w 0x89401a8013109a 0x49c13884fc8027 0x237452f8b5f0ce6 0xd61d086110666))) (q (q (w 0x292c28f8d710b85 0x22610a85070552 0x34dc4668b8b13c9 0x2fe1218013044a) (w 0x34dc0e68c6d1465 0x157c42084c70a0e 0x90c05f86830026 0x2fe06a80088027)) (q (w 0x13fc2b08599022e 0x35fc2638b8f18ae 0x319207dc4e902ba 0xc2be83cd03c2) (w 0xe429884d0956 0x54c02980fb107d 0x35fc35980031066 0x13a4009815d1082)))) (q (q (q (w 0xec411240038d06 0x1a5400188571176 0xe1218837102e 0x5742748d7f0449) (w 0x284c46840538026 0x210426380390ac2 0x14c34183770026 0xe462b856081f7)) (q (w 0x4c0a98841098e 0x14c07d88330d06 0x90c42686bd10ae 0x9da001c003102e) (w 0x1c41b4039860e 0x156401940078026 0x1a0442a86831082 0x2342029c0130006))) (q (q (w 0x89407dc9f9025a 0x14c42b800706ee 0x20cc40b8003000e 0x2bc0db885480a7) (w 0x89400380130a4e 0x1e02988170006 0x54c00189f90449 0x215a001c01300a6)) (q (w 0x19aa001c003000e 0x226c608850302ee 0x18440ad814d024e 0x114c11f8a610666) (w 0xc69582571256 0x35fc26386b3106e 0x13a4009815d1082 0xac04f40078486))))) (q (q (q (q (w 0x101c0bd82771572 0x83c03d84ed15d2 0x1a0c003402b8612 0xc0688242800f) (w 0x1e112800710ae 0x2dac06d8a61017d 0x131c274815d1afe 0x1b8c060822480a7)) (q (w 0x4c00382130006 0xcc42b4007906e 0x142c00180ab0ab2 0x1c12184d30026) (w 0xc06880548067 0x21341218817000e 0x2441128033044a 0xbfa001c2430026))) (q (q (w 0x1e0c1817f0206 0x4e0a281410de9 0x6fa019c62303a9 0x15655886d90c72) (w 0x24611c8b0b04dd 0x27e2c784d70399 0x2ae004815118ad 0x2be13c8aef0501)) (q (w 0x213205fc06710a1 0x192421b40d183fa 0x94c0b785eb050e 0x27da081c5c507f2) (w 0x45e2ba85310a7e 0x70208ec00f08a5 0x10642ea82a1004e 0x9e5198009063a)))) (q (q (q (w 0x214a05ec11d0179 0x197c08ec8510336 0x215c001884710aa 0xf2c11b8760824f) (w 0x49a097c2d9027e 0x21cc19b41278d02 0x221c4e28d9f0e36 0x7cc211813f1052)) (q (w 0x188c4d3413d81e6 0x20cc71e8d290ad6 0x150444f8607027a 0x205c0f988470a5a) (w 0x12ac00180d7180e 0x21ba09ec01d109a 0x4f44bb87b710e6 0x205c426842303e6))) (q (q (w 0x301c00e8851142e 0x215445d865f01ae 0x49c3598853108e 0x4f64068003106e) (w 0x4f20a0c00f1879 0x2fc423413d8d02 0x338c6a640bf8006 0x5161ca841f0896)) (q (w 0x2092054c5c50151 0x211c0a8c1ff0272 0x203405f88530006 0x2dc42640bf827a) (w 0x114a05bc127017e 0x17140a080270212 0x10c40140278ab6 0x10e42982d505d6)))))) (q (q (q (q (q (w 0x211c55980b70485 0x21845e240b78006 0x127c6c540bf98ee 0x168c0c5818708ba) (w 0xe142a181ab035a 0x174031804d10aa 0x20dc05b80f302ca 0x15dc40681e70272)) (q (w 0x90a079c003108e 0x108c3e88857180e 0x42641b8003108e 0xe842b280d31d49) (w 0x42441982431a56 0x20dc05b80f3102e 0x1edc5538cf31082 0x1eac43987250e5a))) (q (q (w 0x15dc40688510b0e 0x211c0338003108e 0x85c42640f38006 0x3b12079c0f30213) (w 0x2234333866f1936 0x74c15e80a6824f 0x35ec3a4851b03a2 0x29e2bb841f117a)) (q (w 0x29c6108d7b0289 0x1bcc39987b70e1a 0x13d43d5887300d2 0x21bc4358395173e) (w 0x108c09c8577101e 0x7fc001884710a2 0x19c40680f3109a 0x2d02033c003108e)))) (q (q (q (w 0x16242f140699676 0x19c06b8559016e 0x29e001884710aa 0xabc3da8c911765) (w 0x82c1858cad0df6 0x3a4752877b0d2e 0x1eac02b88a500c6 0xe5443484f5102e)) (q (w 0x3b4409c880f0b0e 0x35c2ac880d01e6 0x108c05b80670dba 0x211c42a865f10a2) (w 0x376a033c0a70006 0x29c033806d1da2 0x215432f88510846 0x203400180f3108e))) (q (q (w 0x272c4c740678d02 0x247c42b40a7903a 0x2de2558003108e 0x3a60018577108d) (w 0x214446487ff0ac1 0x2dc36a80e90f82 0x211c42a80d7106e 0x2c476440b78006)) (q (w 0x2dc42940b18ad6 0x3ce3cc817a816f 0x205a09ec07b0d26 0x257a0a2cc0703c2) (w 0x214445388330f32 0x215c0e387cd011e 0x301c1d085650d26 0x7ac40b88030226))))) (q (q (q (q (w 0x19c05b81d903c2 0x215406b8847106e 0x20da05bc8530006 0x55600180d7009a) (w 0x49c31e84d914b1 0x184472385fd0cce 0x35c43a88510666 0x33a20b2c003108e)) (q (w 0x20cc61a88031236 0x211c2ba806702ca 0x22bc24741658006 0x25a407483f282e3) (w 0x5c44198d430ece 0x59442b86c510a2 0x215405b8d2b02aa 0x5e205bc8370006))) (q (q (w 0x1a0405b40e9840a 0x59618683d8816f 0x20cc3db8ce91006 0x108c1f9870510e6) (w 0xc423857700ce 0x2f9460d41718db2 0xaca0bbc4230bf2 0x4b40a488331282)) (q (w 0x524423417f90aa 0xab20c3c0030307 0xbfc4018817054a 0x7640f581e10d5e) (w 0x16a433a83190a5a 0xd1c1cf82fb1782 0x264129895f0f6e 0x1f3442881871066)))) (q (q (q (w 0x167409688530956 0x5fc42b88550aee 0x62e001884700ce 0x1edc04c8be510a1) (w 0x524401883319d2 0x62c695818d0056 0x21542bb817f10ae 0x19c05b812d106e)) (q (w 0xae3408003108e 0x5de256806b02ed 0x60e0018183016d 0x78440b81131445) (w 0x230c67485a91006 0x25bc1a287fb07ea 0x18744da86b115ae 0x35c255839f0162))) (q (q (w 0x1f34428895f00ce 0x214c001884710ae 0x7ec4a2418b825a 0x1d4437d806501fa) (w 0x50c0a381e10792 0x1cb445087db0bb6 0x205c3e187b70f7a 0x62c29685651782)) (q (w 0x1f34428895f051e 0x12ac423812d10ae 0x35c05888530bf6 0x13ca058c0670006) (w 0x2c44a0852912be 0x20dc42a81831066 0x1a0401580b7025a 0x108c2fc89488163)))))))) (q (q (q (q (q (q (q (w 0x214413e895e8287 0x1edc450896f0286 0x200c03584ad19d2 0x34ac5298c3503b2) (w 0x215c2ba883710aa 0x4b403386810287 0x61c4198003108e 0x51e05b802b0162)) (q (w 0x200c2b5817710a1 0x59433a86cb1c7e 0x51c36c8e2707ae 0x211c05881871066) (w 0x4b441b80670006 0x45a015c02b016e 0x12043db40b18d32 0x150429985a90e96))) (q (q (w 0x12ac2ba81a3119e 0x14cc1e585e0816f 0xe0405b81a30a82 0x2de255857506e2) (w 0x2ef416684510861 0x23c0bd835f051a 0x81403d830709e2 0x200c3db8988822f)) (q (w 0x70c08b81491232 0x205c1028113038e 0x20dc033852d016e 0x15d42ce802b06d2) (w 0x211c4298aa71082 0x1eda05bc8570006 0x214c05b8deb187e 0x2de001884710ae)))) (q (q (q (w 0x8d4428807b04fd 0x33a419e83f31006 0x1da449c88c30292 0x1aec3fe87f90ff6) (w 0x215407483fd0766 0xcc405b830902aa 0xac1b4883700ce 0xc42388570aea)) (q (w 0x1f340818850816f 0x3a6423885710a6 0x7641d98c0b14b1 0x34ac52983ff01a6) (w 0x20dc184857510aa 0x1ec03a80f281a7 0x210467481131006 0x1aec3fd86831186))) (q (q (w 0x8141a483b31c56 0xc240698385102e 0x19c05b883301d2 0x15d40158369106e) (w 0x1d6001884710ae 0x126203dc0030acd 0xc423857503b2 0x68c48e40b78956)) (q (w 0xb3a069c4ab0aea 0x254047807f15ae 0x71c4af817b1b2a 0x19ec52a830e80ff) (w 0xa471584e507fa 0x1fc3cc8693012a 0x34c40b8113038e 0x19c296818b016e))))) (q (q (q (q (w 0x1d40158369106e 0x1f34428807b1066 0x215406b885710a6 0x6a2014c003108e) (w 0x25142068015143a 0x784305806501fa 0x176c149874d050a 0x228424087db1c6a)) (q (w 0x37ac3db87bd10e6 0x12ac2ba802b0052 0x211c42980750bf6 0x1f3a00ac8570006) (w 0x7ac1d98d330162 0x814401840100d6 0xe0c37288170602 0x5434a838506e6))) (q (q (w 0x20dc03388530bf6 0x15d42ce802b06d2 0x1d4001884710ae 0x7da00ac07b1066) (w 0x81440188171236 0x50c5298c35025a 0x215c2ba883710aa 0x1ec41980150d02)) (q (w 0xc423806700ea 0x269c16c8636802b 0x5240f088751352 0x75a014c5fb0aee) (w 0x3b5c1d9833d0322 0x10943e187690e66 0x15dc4f087c10b4e 0x14a4419817f028a)))) (q (q (q (w 0x12ac01484ab10aa 0x181c455852d10a6 0xdc423b8847161a 0x20cc60388170702) (w 0x1acc45d8afd0a52 0xc06b802b06d2 0xa600a883710aa 0x554428814902e1)) (q (w 0x14a441980290d8a 0x215445d80d715fa 0xda441b8003108e 0x1a0400a86b30056) (w 0xa61198826802b 0x12ac2ba80991819 0xae42387cd10a2 0x196429819310ad))) (q (q (w 0x1d61738b090ac5 0x5442980650055 0xc03d883310ae 0x15d46e98cb48057) (w 0x215c35e801480cb 0x200c101813c80ff 0xda43db85651ac2 0x1bdc6c48cef10aa)) (q (w 0x5455388410226 0xc42388570aea 0x205c033807b1066 0x23144f9407b80fe) (w 0x362442b40959ac2 0xb942a84099802a 0x23c01440b1895a 0x200c1018693038e)))))) (q (q (q (q (q (w 0x1ec01588570162 0x35c089856506d2 0x5404c837910aa 0x19c03f88170006) (w 0x208c49d8ad28053 0x1edc54e8bfb08b2 0x7b41e28cef0506 0xde4553802910a2)) (q (w 0x215c00a807f0132 0x285a014c003108e 0x216a015c85300a2 0x1ee43988470aee) (w 0x1edc03d805110a1 0x214c255805197f6 0x540cb88330052 0x22fa03dc003108e))) (q (q (w 0x158203fc1f90a86 0x1a1c6b986c70c7e 0x1a7c66f408f8da2 0x32f42b086e70c7e) (w 0x1fc42a80998da2 0x214421186831082 0xa4033807b062e 0x540cb88330aee)) (q (w 0x25d203dc003108e 0x23c1d986c10a5a 0x210434088550556 0x1ec3318aa710a6) (w 0xddc2bb81971066 0x211c00a802903f2 0x30a4419407b8006 0xc423801500ff)))) (q (q (q (w 0x54014805110a6 0x214c2558003108e 0x15dc0f6807080a3 0xc42380d70aca) (w 0x54028807b102e 0xda462540518486 0x211c06b85651682 0x1ec40b80510486)) (q (w 0x5441980030052 0x1a200ac01503da 0x205c01482430aca 0x89400a805100f6) (w 0x1312014c109002b 0x170c6928c9b1ae2 0x65c40b40518ab2 0xa4034c003108e))) (q (q (w 0x65c42340719066 0xc607407b8006 0x170c23187b4811f 0xeb402140b78b7a) (w 0x1b4c42a878713de 0xef443b8771016e 0x1044089808f0f36 0x20cc423850d0ab6)) (q (w 0x1c410380030052 0x8940338015109a 0x20cc03d80288087 0x215c36b80b680e3) (w 0x1e6c3b487fd13fe 0x205c103855b0822 0xc423850d00e2 0x20cc00a884d00ce))))) (q (q (q (q (w 0x211c55980430052 0x6e406740298006 0xc423801510ae 0xac0498cc48087) (w 0x1dc43bb87db0086 0xc02f883710a6 0x19c00a884d0052 0xeac129804a8057)) (q (w 0x1b4c48a83390536 0x27c41f083b310ae 0xddc42985590056 0x17c41b881703be) (w 0x213401480671082 0x8444018243002a 0x19c420850d00ee 0xae00a884d0052))) (q (q (w 0xacc144852109c1 0x5a40718ac110ae 0x41c265814b0632 0xddc0ef802b05fe) (w 0x214c0018847102e 0x210402f88370a1a 0x19c00a884d0052 0x1dc0a582fe8057)) (q (w 0x14340158207000e 0xa400a884d1082 0x892003c68300ce 0x54426806700be) (w 0x9440f1402b8052 0x12e286818102b6 0xfcc00580a50f55 0xb84025812d0f32)))) (q (q (q (w 0x2f943b883eb05aa 0x6e41e2858910a2 0xc423809910ae 0x84440181d9000e) (w 0x1dc103881706ee 0x5442680290a1a 0x90c015883700ce 0x132c55b8242800f)) (q (w 0x143400382ff020e 0x2acc0338015109a 0x342003c003108e 0x6144204029802a) (w 0x19c4238069154e 0xc4198015109a 0x90a015c029106e 0x10c42a404b8d6e))) (q (q (w 0x162467e80750ee2 0x215c0158007078a 0xa441b8003108e 0x333c004402990a6) (w 0x143401e8d5f17e2 0xf6089855b040e 0x132403a81b910a9 0x5400383c50b12)) (q (w 0xc42388570056 0xa440b803d106e 0xac00a884d00ce 0x90a014c84110a6) (w 0x17ec2db8607198a 0x77c57187770fb6 0xddc0038015109a 0x1b4c2f28050807b))))))) (q (q (q (q (q (q (w 0x200c10882430087 0x14344298817007a 0x19c014808b106e 0x21040158015109a) (w 0x223c15181b2807b 0x9c087842b11ee 0x384c4f783ad0f32 0x156c20881130086)) (q (w 0xa4045803d040e 0x213403388410a1a 0x1a0c0158007002a 0xf141728aa2804f) (w 0x84441b880306ee 0xc42381d90426 0x54426800700ce 0x2a9c0258840800f))) (q (q (w 0x5442680670053 0x1c0018847004e 0x211a003c81710ae 0x26406b40298052) (w 0x304c3da8d34807b 0x10e10886d70a1a 0x9c003803d0485 0xa2003c0030056)) (q (w 0x9c0038003040e 0xe0338015109a 0xa042e882fb0c41 0x56178827a800f) (w 0x9e29f84a5128d 0x2ba014c01b0ee9 0xd9c445402b850e 0x4e44e08538807b)))) (q (q (q (w 0x18fc4bc89068097 0xd746a34051988e 0x10e45dc83ce80bf 0x19e6fb81e70afa) (w 0x1c645898b150e95 0x32a2034c1f918b2 0x14412f4071957a 0x2e142fe84b5188a)) (q (w 0x79459c40518dae 0x79416b856880eb 0x1ee29f84f880ef 0x2ada045c2ed013d) (w 0x31ca047cbcf130a 0xc115835d14e6 0x1a446083b88127 0x4643f180aa80d3))) (q (q (w 0xc0de84c70a12 0x10bc3618008813f 0x54c68a40a596d6 0x6f404385608157) (w 0x215428484c711de 0xe9c62740878006 0x93c44240b78006 0x32ac428862307f2)) (q (w 0x12ac2ba87cd077e 0x10745128850819f 0x22d44f087c1046a 0x33c42b81490aee) (w 0xe9418981f90956 0x8ac526881712aa 0x156445640cf8006 0x214c41980cf109a))))) (q (q (q (q (w 0x2e1c195832f14e6 0x464115809312b2 0xf1403240938006 0xda4001800510a2) (w 0x20cc68482c7102e 0x308a032c003114e 0x3fc65e88330a5a 0xc032811910ae)) (q (w 0x215c07f807e819f 0x33c032811910a6 0x2142032c003108e 0xef442b84eb17b2) (w 0xbc41988a70292 0x21342868559011e 0x211c08c809300ca 0x215404388370006))) (q (q (w 0x1572017c0030042 0x21e14680658006 0x2af41c584b1105e 0x23e00185c514ae) (w 0xe740fa87f10a95 0x299413d40938006 0x299400440cf84aa 0x11b4650800711d2)) (q (w 0xfe405481f508ae 0x346001822b0b8a 0xcb2069c6df04e5 0x1a8461240e389ba) (w 0x1aba074c3151802 0x3a2071c00301c6 0x299403740e98006 0x22079c3f904aa)))) (q (q (q (w 0x11ec1818bff021a 0x2be207ec0030622 0xc08f83a70912 0x184419180708207) (w 0xc5fc40718006 0x159444c80b6820f 0x34e00180d28213 0x1e52087c02f1019)) (q (w 0x230c5698c59038a 0x39c07888a10e3e 0xdc3b887750ef2 0x38c40b8369196a) (w 0x19c433c8283016e 0x23c22d8c7310a2 0x7fc1df861106ba 0xc115883710a6))) (q (q (w 0x20cc429834d10ae 0x249a071c00301fa 0x187c41941138242 0x38c255883701fa) (w 0x5208bc855021e 0x9345b3880300ae 0x172414681370f5e 0x2dc24889b50812)) (q (w 0x159408f8a930722 0x8ac60080fd1066 0x68450840158006 0x1c8c461877119f6) (w 0xef45d7876710ee 0x3f44198139826e 0x1a1c50b8015102e 0x20dc0ff80e30956)))))) (q (q (q (q (q (w 0x2154087811710ae 0xe9c09c8816802b 0x38c07e8833002a 0xc42a8837021e) (w 0xa342498008802b 0x7d433e89b901d2 0x542e283f90152 0x2154263811710ae)) (q (w 0x215a00ac0030456 0x20cc42884ef0886 0x34c42984ab01fa 0x3cc001822b0736) (w 0x205c09081f30012 0x30045fc8a6d065e 0x8ac42a80150736 0x28e200ac003021e))) (q (q (w 0x35a408680090826 0x213469b88cd0a0e 0x2154263801501a7 0x8f45b840158006) (w 0x20dc0ff806d01c7 0x21441a68857021e 0xc00a885500e2 0x127417c866881d3)) (q (w 0x190c2be87830c26 0x172c345845316c2 0x37141d1832d0826 0x47c1d38a93016e) (w 0x43c41b81ff0aca 0x17e41a688570c22 0x5442a807110a2 0xc07488330622)))) (q (q (q (w 0xbe424e8194816f 0x1a2c209878308a6 0x18443578b230d12 0x3ce001834d10ae) (w 0x218c318813519f1 0x14b45ae8975024a 0xf14058880301e6 0x1b401782190afa)) (q (w 0x20dc0ff859d002a 0x21441a68857021e 0x37405b881700e2 0x215407488330622) (w 0x316403440b18006 0x1f0c15a80910e32 0x1c9445087430ef2 0x17e438d87210e46))) (q (q (w 0x25d41418b1880d3 0x7fc2be83c5026a 0x276407280b106d2 0x205c0348adb02da) (w 0x1c442b8851016e 0x540368855069a 0xc087883703fe 0x6943bd83b88123)) (q (w 0x15bc5f587e10a82 0x72431285d70af2 0x17ec17381ff0b6a 0xcc3bb40b18956) (w 0x20cc1df8d91132a 0x2c442885c5000a 0x1acc3758b1d102e 0xb9c0ff859d00da))))) (q (q (q (q (w 0x214c25585fb106e 0x2b245bf40338006 0x1b411e8ae11302 0x12ac2fd82e703fe) (w 0x14b44618a108163 0x171c6ef84e50e8a 0x2de2fd82e70436 0x15ac09682610a09)) (q (w 0xcb41b4866305a6 0x354406e8907016e 0x39405888330622 0x7fc26388510b6a) (w 0x2c6001868705ce 0x86c21a88a316f9 0x2de001832f06ca 0xdec23f82370031))) (q (q (w 0x266c50489af06da 0x2b8417381ff07e2 0x662fd84ab00da 0x2dc1b4813705a5) (w 0x2b842b5801901ca 0x205c05880051066 0x12ac0198857020e 0x24442982e70bf6)) (q (w 0x1b441b885503fe 0x34c001810f002a 0xce0018855098e 0xa345a680e31065) (w 0x19c40f98897045e 0xe3446f8851102e 0x153c42b8b1d16ea 0xd3469580710666)))) (q (q (q (w 0x1b41cd83e30c22 0x1c6001801d109a 0xc58b82310fdd 0x2c62558c808123) (w 0x20cc00e884d10a6 0xbc40680710122 0x2ec42a8033002a 0x5601983e310aa)) (q (w 0x43417980470011 0xd745ff89550726 0x214c18884b30606 0x8ac4a787cd1066) (w 0x294447040338006 0x14413883310a6 0x15d40ff803310a2 0xf2019c0030456))) (q (q (w 0xc11586dd06ba 0x1c62ac811d007b 0x213403880051d69 0x211c017880d0066) (w 0xce0018855002a 0x217c09383930a1d 0xc308835d0da2 0x1c40a8885280e3)) (q (w 0x2144002807e8123 0x144c03888530122 0x211c017880d0b3a 0xcc42b8855002a) (w 0x3302038c003106e 0x67c60a87710e36 0x4fc4288a170846 0x1ed415788331c8a))))))))) (q (q (q (q (q (q (q (w 0x255423e881710a6 0x1b4c2668cbd0a56 0x1c44268559122a 0xbc406803310ae) (w 0x20dc42a8015108e 0x47c08440338006 0x382c2d940718006 0xb5c0b689d319f2)) (q (w 0x1f0c3bd872519a6 0xe5402d81330202 0x16e0ff806d0aea 0x20cc4aa842901dd) (w 0x16c42b809910be 0xc3088071102e 0x214c25583c680b7 0x1674289805b00ff))) (q (q (w 0x54423802f101a 0x16e019883710aa 0xb54428802907dd 0x242c33585f30bfa) (w 0x20d441784b50c86 0xbd41b486730d12 0x32bc65d8bcd17b6 0x203426986110dba)) (q (w 0x20dc00a8847005e 0x16c42685590066 0x2b8a014c00310aa 0x1f6432c82df0532) (w 0x6c312857f0eea 0x140a78851127a 0x17ec0368d3305ce 0x33e44ee40918006)))) (q (q (q (w 0x205c17a823b136e 0xefc0978bf90ec2 0x134c0488833027e 0x1b442a8015108e) (w 0x214c173802f101a 0xc41b80330052 0x1dd400d88508123 0xbd43da8ae31c8a)) (q (w 0x1334295836912aa 0x17ec0488857122a 0x1564014885305ce 0x20dc019805b109a) (w 0x211c017880d09a6 0x6e0018855002a 0x22cc2d4857510ad 0x138c392852d0f86))) (q (q (w 0x12ac09f81f3110e 0x214c419881701ca 0x1342598103065e 0x74426839b0456) (w 0x3943af40298006 0x15d40f9889710c6 0x215c40b86710ce6 0xe3446f81270a5a)) (q (w 0xccc2a7885f00e2 0xe6c1f186111a56 0x1fc001801d109a 0x7442685130052) (w 0x203442a88470036 0x2dd200ac015005e 0x328a00dc0030726 0x11c422980090a3a))))) (q (q (q (q (w 0x27c28488ef037a 0xc2e780030456 0xa0410a807c803b 0x30423c8279015e) (w 0x23c1ae83090dc6 0xa6001801d0456 0xbe423801d1019 0xd7417e8bf5075d)) (q (w 0x126c40140338006 0x4b40ec820102f6 0x15d41df80f90b66 0xcbc2388369106e) (w 0x2034001822b0232 0x13c0c0402f805e 0xa74004807304ee 0x29a418983af0832))) (q (q (w 0x2e1c195818508e2 0x1a5408c850d065e 0x136001822b002a 0xbe017884d101a) (w 0xbc027c0211019 0x315c2a9402f8006 0xc263850911de 0x1c61bf838680b7)) (q (w 0x2144038805b102d 0x540de814d00a6 0x29469340538006 0x17ec53d88510b1a) (w 0x23bc0de805310a6 0x167435984c70a12 0x20dc01788470006 0x354052882e80a7)))) (q (q (q (w 0x14242638b6b0012 0x16e00181bd06c6 0x205c1bf81df0f91 0x16c42688510a22) (w 0xbc4238003002a 0x2034453883700a6 0x174a017c003009e 0x1a541fc80a9096e)) (q (w 0x13e001822b002a 0xcc41b8c2910a5 0xcbc423884d0626 0x740268cb914e6) (w 0x46400a86950456 0x13fa00ec0030042 0x173c0de8af1029a 0xc4238d7f098e))) (q (q (w 0x15cc61d83ec8067 0x1dc43db8d7b165a 0x2bdc2bb81ed1842 0x1361de8149109a) (w 0x2ca442988f3102d 0x1d5c40180431ae2 0x15342868021106e 0x1ed41de825d0006)) (q (w 0x20dc026814110ae 0xc08c80150042 0xc11889d68087 0x215c0218032809b) (w 0x26a00ec02f003a 0x2032017c0030db6 0xc5460f401d803a 0x10e001817c8067)))))) (q (q (q (q (q (w 0x72029c0030225 0x1ff4033405b826e 0x1d9c3b4837d1186 0x16c5568c9d18be) (w 0x7fc00a808f10a2 0x375a033c3bf003a 0xcd456983e91772 0x1c9445087790f86)) (q (w 0x1c630a871b0e46 0x5e2033c0671099 0x5403388370086 0xc115884d0662) (w 0x2402282d080cf 0x40188475018e 0x3402b805d114a 0x74269816b02ce))) (q (q (w 0xe44287808f098e 0xc1158817023e 0x355c1208dd48063 0x2ee44e78c870872) (w 0x21dc3bc87c303fe 0xc438d87230e4a 0x23c428805b155a 0x8ac1ae85b915e2)) (q (w 0xc00e81ff002a 0x8d442c89ce8063 0x11600a837f003a 0x15c452830b08e9) (w 0x16c0b5407d8006 0xc4022807d03fe 0x1832022c01d10a6 0x32d45dc83b50776)))) (q (q (q (w 0x220c3bc87c30d36 0x1c743918725180a 0xc42a1837f008a 0x214c00e801503fe) (w 0xc240158b648063 0x215c5788031106e 0xd742dc808f00ce 0x2134115833110a6)) (q (w 0x2134058802b8006 0x30c5084031803a 0x1d9c1be87db1186 0x12ac5d780970eca) (w 0x16c5568a1703fe 0x2134015801d03fe 0x2c02022c851002a 0x20bc578862107be))) (q (q (w 0x2a4094845708da 0x5434a85c507f2 0x215c02280030456 0x1a541f186ed0062) (w 0xac00a86530662 0xc1c75782768063 0x4dc0b58057114a 0x2b1c3e187690e4a)) (q (w 0x20dc021881703e6 0x213401584ab0062 0xc115801d002a 0x168467f81dc8057) (w 0xbd4115835d0b72 0x20dc1bf801d02ba 0x205c00a83310052 0x211c429802b0a22))))) (q (q (q (q (w 0x1c0460040298006 0x26b46a9800912ca 0xa442b86d7035e 0xd742dc808f0b42) (w 0x14c263822b10a6 0xc423802b0a0e 0x36cc28f84d08053 0x21442e283f91452)) (q (w 0x744f386230c4a 0x541bf8507098e 0xc60018511102e 0xdfc01880fb10ad) (w 0xac2888817002a 0xc60018029108e 0x4dc1e687b11111 0x344428817510ae))) (q (q (w 0xa43298031106e 0x5434a88470056 0x2014c003003a 0x2eb4065839500c6) (w 0xc0ff857710d6 0x238a000c84d09a6 0x1f40b58027180a 0x2ab438182350482)) (q (w 0x4fc0ff841f1842 0xa5434d40278846 0x1ee43bd888300b2 0x39c56387bf0f86) (w 0x5ac0068c2f0876 0x150c09f81ff155a 0x3dc34d400d86fe 0x1c9460288830f86)))) (q (q (q (w 0xdfc013800d0e3a 0x214421180010a86 0x347c42b88530126 0x7fc00a841f1842) (w 0x213400e8029027e 0x1edc5dc8cd88003 0x108c3e08c150f12 0x362558a1710a2)) (q (w 0x300414f80cf0011 0x13c22b846d0c42 0x17141fc80a903ea 0x7fc0008653001a) (w 0x8ac00a869509a6 0x213400e8029027e 0xc01940018006 0xa047478278801b))) (q (q (w 0x341ae830908f2 0x12ea013c0030456 0xcbc0b58369148e 0x39407387251106) (w 0x107c27187c30f72 0x214c25589771842 0x205c0f98543004e 0x213400088370086)) (q (w 0xa409f822b002a 0x2252000c003003a 0x105c40183bd10f6 0x156c45388570f6a) (w 0x2d4462f402b827e 0x574768813f0056 0xef400e8029002a 0x41ae822b0b72))))))) (q (q (q (q (q (q (w 0x25ac19b40018006 0xdf40b5874d19c2 0x2ab45b18c5f0e36 0x90400a83bd027e) (w 0xa400e84230e06 0x21440008853142e 0xbac311865c8057 0x200c2f78721095e)) (q (w 0x15c24d804902d6 0xa7c5e1825504f6 0x181c23686211802 0xfe4054804f08ae) (w 0x5434a802b0b8a 0xa400e813f0456 0x3b44001800110a6 0xe2000c01d02ba))) (q (q (w 0x1e240b5860300ae 0x1c0c11a8c150e36 0x4fc50b88510846 0x11b453280068057) (w 0xfe405484571786 0x3400a86950b8a 0x9da003c0030456 0x200c11a83070936)) (q (w 0xac21181ef0e06 0x214c0038a1710a2 0x10c013800d102e 0x8ac0148001106e) (w 0x22000c003003a 0x1940c7828d04b6 0xe642a985c10386 0x17f40268a57023e)))) (q (q (q (w 0x1e0018abd0b8a 0x9e283808b14b9 0x26f40b6892d0275 0x1b411e85f900e2) (w 0xa600183bf03fe 0x314c00485cd0019 0xa3431e8d4f1b66 0x154c23c806517e6)) (q (w 0x2af452b85fd01b6 0x1ba401488510b8a 0x47c00a86950d66 0x41f18511109a) (w 0x2812014c003003a 0x7fc000806d047a 0xc00e8511109a 0x1a346c083ac8057))) (q (q (w 0x36c71b863904be 0xa442b802b10a2 0xc08f80010662 0x79c384816a8053) (w 0x1444426806d026e 0x2fa015c003102e 0x200c42b81370afa 0x1c2fe820900aa)) (q (w 0xa441b802b10a2 0x205c288884d0002 0x2cda003c003003a 0x1c9420487c31c36) (w 0x4dc0f3816b16ce 0x214c2fd84ab0006 0x205c288884d000e 0xc00e800100da))))) (q (q (q (q (w 0x4dc6e685ae800f 0x8f400e800700da 0x165436740298002 0x36c31c825f0d1a) (w 0x1c39f80148057 0x1c942d74031908e 0xac42989770f86 0xa4428803110ae)) (q (w 0xcc400a81f30a86 0x1c00e800100da 0x8f40f84029908e 0x28c21380408057) (w 0x3c46ad87350dde 0x1d0c391816301ce 0x4dc37887650ece 0x224060880303b2))) (q (q (w 0x17e411e806d0dc6 0x177c42940318006 0xac41b83cd0062 0x32015c5f9047a) (w 0x1d943a1881b0436 0x8f462383b30676 0xce1de81a68063 0x214c0198175106d)) (q (w 0x4b40ac81db0062 0x215c4fc89ad08ca 0xcc400a85d90056 0x131c000801d02ba) (w 0xa44268507000e 0x2e5a003c003108e 0x147c05e84e10d6a 0x141c00388511452)))) (q (q (q (w 0x211c2638029109a 0x173433440078006 0x2e040068b9d0582 0x38dc12f835b0012) (w 0x1344538857073a 0xcc452b85fd0c76 0x421488510b8a 0x144c27383ad08a6)) (q (w 0x57400384e90b3a 0x1fc001811f003a 0xa6000801d000e 0x14442b806d0f49) (w 0x2144014884d09d2 0x400e80070852 0x19b42928b728057 0x27418684c107a2))) (q (q (w 0xe641068c83038e 0x13401588370dc6 0x21442e28a570bfa 0x400e80070852) (w 0xa442681410ab6 0x35ba015c003023e 0xc6429806d05ce 0x1d82019c8a7000d)) (q (w 0xf541d982e9046a 0x1ea40468803098a 0x215c3da86db005e 0x214c01888370066) (w 0x21342ad81410056 0x214409f811f0052 0x400e80070852 0x1f745c040298006)))))) (q (q (q (q (q (w 0xe7471b825f172e 0xcc40198857016a 0x1c214885109d2 0xc0148001003a) (w 0x155c25e89928057 0x8546e3808d001e 0x200c469884d0db6 0x1e343ed87c304ce)) (q (w 0x1c8439288730e86 0x2144036816b0e36 0x28ac41b85fb0852 0x400a802b10a6) (w 0x1c09f8029102e 0x76c0198857003a 0x600e8029102e 0x1e00181190155))) (q (q (w 0x9e40378a99177d 0x14c517400f84a2 0x9da00ec507004e 0xa2c4d18bbf05de) (w 0xc12884b30456 0xb1c1b48b54804f 0x8441b814f10ae 0x46407f8007108e)) (q (w 0xc40680011066 0x9454c8468800f 0xd7441b88530246 0x108c00780270be6) (w 0x2ffc42383690012 0x8ac07e84b3001a 0x20cc00288510622 0x3600180070002)))) (q (q (q (w 0xdbc39380cd0d09 0x33dc29f853100f6 0x18542be83c5060a 0x540a7800510a2) (w 0x4419801d109a 0xdfc67b400f8006 0x74426814f001e 0x540008833108e)) (q (w 0x4437e400f8006 0x4d40e5871f0e26 0x1ddc2bd807b0192 0x22c405380f50eea) (w 0x462568bab012a 0x6ec25c80ad1769 0xc08f8d0f0aa6 0xb240d881b4804b))) (q (q (w 0x24040834b0a6a 0xbe45e88025145e 0xda432080111006 0x541c8832d051a) (w 0x74426800d02ba 0xe8c483814f000e 0x4419811f0622 0x30ec68d40118006)) (q (w 0x1c5c21c8d57165a 0x1d0c3c788c30eee 0xd2c11a826d0e8a 0x4410d8231145e) (w 0x214400685f900da 0x21340a78007000a 0xe8c4838015003a 0x4419811f0622))))) (q (q (q (q (w 0x1f0c21940118006 0x1c9460283c1076e 0x150c1bf816d16b6 0x2ffc517843e804b) (w 0x4440b802501ca 0x54429800f10ae 0x2134006806d0622 0xf8c0038847003a)) (q (w 0xc0008833029e 0xc09a8b26801f 0x14c421089528023 0x3644e28b670a7e) (w 0x12ac00b87bf0022 0x53c00782e70b6a 0x17e4036801509a6 0x21340028851001a))) (q (q (w 0x44198847003a 0x28ba007c003000e 0x20dc4158e2d17fe 0x20cc1888847001e) (w 0x12a007c0030002 0x3c003800d0846 0x4419800510a2 0x101438d40118006)) (q (w 0x20dc5b488171a0e 0x34036800f0022 0x4419800510a2 0x2032000c003000e) (w 0xbcc0238009020a 0x29cc4aa8393005a 0x1844639845b14da 0x1e001835d0456)))) (q (q (q (w 0x360048079054d 0x1e000800701d9 0x9344aa84c30519 0x1cc140806f142a) (w 0x93c4aa400f8006 0x3403c822900de 0xc238800f0012 0x14f40fc8c7c801f)) (q (w 0x214c40b83bf0956 0x2144420883310ae 0x2154526800f07f2 0x1c375822b0002) (w 0x46001859d07c6 0x4400ac0011479 0x5e00080ec8023 0x9344d489550945))) (q (q (w 0x1cc140806f05aa 0x1e841158471001a 0x7600185ab0f72 0x165c2ca8a730a8d) (w 0x99400486cf022a 0x188c16a8277049a 0x8ac23886570cc2 0x9da012c0030d0e)) (q (w 0x8ac16a8655147e 0xef41f540278006 0xda44aa8025004e 0x1edc3e287c30ef6) (w 0x21442d587bd0fb6 0x7e400e82751066 0x8ac52688170a7a 0x9e00180011082)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,213),(1,53),(2,15503646772),(3,16173563928),(6,574473698178397806022343311400),(7,77380587552772744329502760),(8,76773504849475856534667288),(9,218256749289476),(10,125),(11,252),(12,279803767727946046988370518036),(13,140754468872379),(14,23112581839827952554036153026293516420707434954784),(16,12953264180),(18,275393588003041728619909662051486132134656022596419624),(19,23295503702324383786174808800213800689479715397672),(26,77380587593323836096389277),(27,314466088827959220380264243220),(29,9961593105865477586959),(30,1139543211977179176),(31,1139534963693428788),(47,9445872508948784119848),(52,5699671566529516691902520805793800),(55,1044926384022028328),(57,84121834545192),(58,1441187618108071961),(59,6491064357977065360639935411200025),(66,436895895045480453),(67,1017933926738804908),(80,139103321989175),(84,129757875568680),(89,1062237182683630356459887525913),(92,97019248719316160239206408),(98,8302007694811517296680),(107,16980295892),(111,13023815693936053395461),(112,97866803617844),(117,8215069165220513699564082417418244),(133,19647332181198188323217428),(136,86321931657268),(138,84122639835188),(141,86321663090740),(149,72846562344937013403631668),(166,118207768879236),(167,100609676443681),(175,176478126514201),(176,11806425149669825126425),(183,76775645027646455489609894),(185,1139543211977056444),(201,572019281593114665),(204,240180014953576495066407682068),(273,9445872508951670194369),(277,11073388584),(279,11611185204),(280,11074052148),(290,1148557008301646014),(293,100617059360808),(294,96218475716648),(295,127005338427432),(305,9408807852128613900340),(314,1049422835011190824),(317,8560081975006121230376),(321,4685936918815461326880),(325,106115691372596),(351,1139538264241578024),(353,76473413590753348012212412),(357,66498484090637877402304657),(363,11806488200064071442464),(378,85772108046369),(379,864791744037937204),(385,100615246479400),(386,69825498677313),(392,12282388532),(393,12550823988),(394,12013690932),(402,122112945055167462204842022),(403,103366039732276),(404,103366039601204),(406,846774597487591476),(407,103365100077108),(415,31434358953969869062979601),(416,57733181580107307199561768),(422,1148557009375387700),(426,15385156547615750807578),(428,4381532852078096414519323231780889),(430,16175145000),(432,1139543212379840724),(452,37478951172067865758367772),(461,139101174472756),(467,139100905775156),(468,4685765755087962161160),(493,631425893449080645402697932988),(507,626470506219318860588716105780),(508,15638257704),(513,9408979012007151460502),(517,99135754568062822179479577),(534,1585336894333091919),(549,224306412503116),(551,633901773564531379452405776424),(555,1044959371517657128),(557,1085497265722130472),(563,9482765994895569223732),(565,9335137985368415305780),(568,90170222338100),(578,97867072053300),(582,1585329197751590944),(595,980559736975407674567556546601),(601,103366374359080),(614,1148557008301170740),(621,8892375574859828232232),(625,29319845686869884097708052),(663,1720501510016475198),(682,8560244116687334580276),(694,7748194942845085259225203839696924),(713,31131869181592187378540564),(726,1062190940680545106213036302356),(733,68010194893611054184792209),(794,13503521126143398363185),(808,968374536943902772),(841,8117414155484079988869),(846,1157564209300668468),(890,218254266122244),(892,7139687984254112194573736949940256),(893,222652312633348),(904,3350799),(911,3449113),(913,3514649),(914,3547417),(919,3383583),(920,4685896367174207094806),(923,3252517),(929,3481897),(934,217707194990636),(939,1441187619047546897),(945,231451358846998),(948,3547447),(950,100615582687284),(957,3547457),(972,100615582834820),(976,3416405),(995,1013432526134952140),(1005,3481969),(1012,633902378470167533839113682996),(1043,139104396042404),(1057,138552828133500),(1074,104465886789684),(1083,3383607),(1104,3383679),(1115,4685909893919564873760),(1121,3514721),(1125,1720444882952658999),(1139,139098758209588),(1146,76472859846120726573711412),(1155,140200551833772),(1163,4685981958109330276384),(1183,1441221704109391897),(1185,3449161),(1194,139100905914420),(1209,15090697706923012390937),(1219,1585320400853245984),(1228,103366375276596),(1239,29319845686869884097691656),(1252,10330424401798990340103),(1253,2629913),(1258,1720444884026351671),(1261,119696643086577026762129440),(1268,1445708812874547232),(1269,2292169806059659504054935750869000),(1288,12987016787981905698841),(1291,15435964521),(1303,118209782145156),(1306,846777345394130996),(1310,1736829),(1318,1139500876215558196),(1323,132506654711860),(1327,1153060609606951100),(1334,124807187562548),(1344,4685981958109330333737),(1350,8302007694811181654068),(1355,100617059221556),(1357,2064469),(1363,712789),(1369,1736791),(1370,633901773564549398249499918496),(1378,138004548583588),(1381,1153061709319749822),(1383,1787959290313760772),(1387,1139540462862303411),(1388,1130522268155822230),(1390,500954135271504611083693451522241779335200),(1393,11806425149670160670752),(1395,1396149973036507155),(1397,12987079838376621940768),(1400,140202699579596),(1407,1139535514053419196),(1410,14647975849153043628057),(1413,210015244132399),(1416,1139542110049198132),(1417,1824027674583752780),(1421,1720444882952609847),(1426,14094897809208430420000),(1429,1261030437799796756),(1443,1819489987478298665),(1453,19647332235236435579535368),(1456,9335115471767049961629),(1467,77380587633869974691758132),(1468,67103352950441142543122578),(1469,1783495277937418316),(1473,1860043275114045481),(1485,13023869716791220813832),(1488,8523395679932774555780),(1492,572017632325673008),(1518,1153060609606516909),(1534,1139508572796952628),(1548,77380661434346623454306356),(1589,1261043633482833928),(1591,1441205211435032624),(1593,1139543212446990500),(1597,1860056472676524094),(1599,1130525566757953671),(1600,572010484359159833),(1603,1441187618913443865),(1614,1396185707835744278),(1615,13577312605488242237457),(1619,111225344864159681416273961),(1623,1139543211976663092),(1641,11806208965891655467037),(1642,122113314206227216470376477),(1668,1139511321576022068),(1670,1044959372592316565),(1672,1585320401322909713),(1694,1837521980522930254),(1715,210015244525627),(1723,7932820611758059298951),(1736,11806488200064608370720),(1761,116561924366485),(1775,10920940892388331913241),(1791,1842018978516606982),(1821,217707664891948),(1847,4169256928720676110353),(1857,85772108210197),(1866,19647332212716788175257620),(1868,279803768724115274511576932374),(1877,896316943107244164),(1889,139103322218702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611936 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x175414686070049 0x39426a8409007e 0xc9c536832f0626 0x285c00e8275004e) (w 0x1ef43ed87b90f42 0x205c29e81f90b56 0x4420822b149a 0x3a00ec0030956)) (q (w 0xfe40548d0d08ce 0x214c00b801d0b8a 0x1c11580010022 0x1e4068003108e) (w 0x4640b853d0609 0x1ac1728b9b1a21 0x200c1018d76803b 0x214411e85f9003a))) (q (q (w 0x2b5c004852d06c2 0xe9c5fe88e70462 0x18440008111149a 0xc1442b401d8006) (w 0x4420853d069a 0x5c001801d102e 0x203442380071066 0x960c98852803b)) (q (w 0x14ec0f689e918dd 0x12ac000884110aa 0xb9c637402790a6 0x14f41d388168053) (w 0x7b400185ab15ba 0x1ddc3bc87db1186 0x215c01386870052 0xb9c2fd84ab004a)))) (q (q (q (w 0x74420883310a6 0x1ba003c001000e 0x8441b401d849a 0x1e0018007101a) (w 0x29b403984db12a9 0xd744138c73001a 0x96001822b08e2 0x1e00380011565)) (q (w 0x9e1968aff1b85 0x275411e8b250c69 0x7fc6c88b47064a 0x7fc6c882e70fa6) (w 0x2bac4b9844a8053 0xb62aa832e8057 0x31cc22d8679004d 0x5442a8611074e))) (q (q (w 0x214c000822b06ba 0x22842b640278006 0x1c6c16e8b5b0ad6 0x2cac085806d18fe) (w 0x245b082af0a2a 0xc9c24280e5045e 0x1abc56b83bf0d3a 0xe9c47388570d62)) (q (w 0x2154423834d0c22 0x1674296853b154e 0x674000884102ba 0xa2004c00303fe) (w 0x1c8c43b88a10ef2 0x261c0158b130e36 0xa60ff85a5085a 0x9a458d840b16f5))))) (q (q (q (q (w 0x3ac1928b470dea 0x250c6c88ae71392 0x1dec3b487251142 0x1f0c3db87bb01be) (w 0xd3442b83bf0052 0x545538855108e 0x442081ff0012 0x1c419802710a6)) (q (w 0x145401a40098006 0x5c00080d70dbe 0x5742ce8009106e 0x3272004c853000e) (w 0x3644585874d159e 0x1d9c3fd837b06da 0x2142d680370ef2 0x9e0f980011082))) (q (q (w 0x2a9c42a834d108d 0x19fc00180011082 0x4420802710ae 0x164c428402790a6) (w 0x1b7c111821b0456 0x2a6c001800108d6 0x9c41b81f310a6 0x57400088411d06)) (q (w 0x1c4198009102e 0x79c39180b28013 0xec3888d3c804f 0x1cbc3e181cf091a) (w 0x59c0cc871b0e4a 0xa61de813703fe 0xcb433d831516f1 0x186c578802901ca)))) (q (q (q (w 0x1454329852d0586 0x39bc42a859d02ba 0x31bc16d83bd026e 0x320442b883702be) (w 0x1c00484ab1066 0x44208aa7108e 0xe241a88e990006 0x321c63782e305b6)) (q (w 0x210409b815f077a 0x8ac00488330002 0xe9c0ce8007106e 0x3352014c00310aa) (w 0x4c43e186fb0ef6 0x26bc2718a1100ba 0x205c741853d010a 0x57441b81ff0052))) (q (q (w 0x20cc0008841000e 0x215a014c0090956 0xae1cd83db1902 0x1c32988330052) (w 0x215400484ab0b3a 0x44208aa7108e 0x3944f540298006 0x19ec19383290436)) (q (w 0x167428a83a706b2 0x2a9c42388550956 0x17ec03680011082 0x7fc0ae80290012) (w 0xbe0018007106e 0xbc40b8e830031 0x20cc0008841106e 0x1c0ae80290012)))))) (q (q (q (q (q (w 0x167401588548033 0x194c4208aa7108e 0x6400184ab0002 0x540048833000e) (w 0xc000802c800f 0x6600088408013 0xf476184b5089d 0x1c012880b0dba)) (q (w 0xc19640258006 0xae00181148053 0xc4a016c0030621 0xc110402f8006) (w 0xce001822e8063 0xe6a01ac0030461 0xc1d340378006 0xee00189988073))) (q (q (w 0x255201fc00310c9 0xc51a40418006 0x1160018a968087 0xe22023c00316ed) (w 0xc58840498006 0x1360018cae8097 0x3422027c0030ed9 0xc60c40518006)) (q (w 0x15600187e880a7 0x1202bc0030515 0xc09540058006 0x16e00188f480b3) (w 0x44202ec00314ad 0xc08d40638006 0x19e0018a8c80cb 0x115a037c00307ed)))) (q (q (q (w 0xc11540718006 0x86001802080f3 0x98a03dc003029d 0xc328407d8006) (w 0x206001847080ff 0xc0a042c0030965 0xc17b40898006 0x23600180e08117)) (q (w 0x1332047c0030699 0x1cc00e40038006 0x204004800d0082 0x94429400d80f2) (w 0x130455a401d90aa 0x9628586dd0422 0x9440182e5067d 0x8f41df884d0bf2))) (q (q (w 0x1c00c8aa7108e 0x8441b801d10aa 0x215a00ec853101a 0x2a9c4238025811e) (w 0x74039c01910aa 0x7600c867f10a6 0xa32040c0071099 0x402e80590c7a)) (q (w 0x184436e801b10a2 0x6433f805990aa 0x2200ec081003a 0x2a41fc800f0d46) (w 0x1f1c5d0400980f2 0x18c28586930596 0x74429400f8b76 0x3b0c25a806e803b))))) (q (q (q (q (w 0x1e436e803d00be 0xf6040885506ba 0x1761df81370ec5 0x1c6a01ec0150079) (w 0x3a0c17a8b2b1706 0x44208855009a 0x1cc02c83bf02ba 0x74040803d002a)) (q (w 0x406b8842803b 0x2a6a02cc015007b 0x7402fc8370142 0x214c04080011082) (w 0x534062401d9066 0x1f5c64f880300ce 0x142c00685f318f6 0x2034428801d0c4a))) (q (q (w 0x203441b83bf0012 0x5404088550142 0xefc297801c8013 0x20442a80a1106e) (w 0x3402e87f8801b 0x2442a80a1106e 0x4420867f0102 0xa3401780288013)) (q (w 0x93c0438452801b 0xbe2f485eb085e 0x36025824f0019 0x340b782c504f5) (w 0x343442a82bf005e 0x1744236841b0046 0x194c359800100f2 0x17141fc8071003a)))) (q (q (q (w 0x260008a3d0012 0x20dc0048a810039 0x20442a80a110a2 0x21540508836801b) (w 0x1d5c0f480b88047 0xbe173806b095e 0x20c017800f1005 0x18c2af803900b6)) (q (w 0xd52007c50b040e 0x4c64e402f8312 0x160c5d084a70016 0x228443b88cb0ad6) (w 0xfb43bb87db0ee2 0x2e17383bf03be 0x17ec250862b194d 0x2c1b6802e8027))) (q (q (w 0x1dcc3bb87db0026 0x3c40b81df07da 0x3442a880d0a16 0x7417383bf0102) (w 0x4dc1d4400b8012 0x2400e82e700da 0x5404080230016 0xac0a6400980b2)) (q (w 0x1644369840300aa 0x1e44068a9b0a16 0x1c42680011082 0x2e0048857108e) (w 0x213442b8003002d 0x3a52001c0070012 0x1b4c56583b3026e 0x3a0c40b88571536))))))) (q (q (q (q (q (w 0x57400080091082 0x1644005800300be 0x1c426884710ae 0x2a9c00080091082) (w 0x532001c0011082 0x1b4c2018053011a 0x210454d85910a16 0xf8c003884d0002)) (q (w 0x20dc423800910ae 0x2104553880d0042 0x272c63540098002 0x2134420805f02c2) (w 0x1b40008007003a 0xe41980090006 0xd02003c2e7122d 0x1141a18a2f003e))) (q (q (w 0xb442a80410496 0xc044808500f2 0x19fc01e80190cfe 0x2b6402340098032) (w 0x22c285807f1d56 0xc016804f0f32 0xea005c6dd0036 0x42006c0410066)) (q (w 0x2134001801900a2 0x230c58289da801f 0x1dd43bc862f0e3e 0x22dc2be893f1752) (w 0x37fc5954011878a 0x1cc469e8725026a 0x359c1a883050ffa 0xf140af83e90afa)))) (q (q (q (w 0x1dc03480488027 0xb5c1f482dd0026 0xf140af80110506 0x214403d800900da) (w 0x20344268003000a 0x3e00c8855001e 0x46429802510a9 0xf1435c400f801e)) (q (w 0x200c260866b0c46 0x184436e82d505ca 0x3a0c595871b1142 0xf8c005880d009a) (w 0x24001807b0032 0xa46e18ac48027 0xda410d817314be 0xf1400983e51bbe))) (q (q (w 0x184436e802d0002 0x1d0c00288510bf2 0x2cac39187790e42 0x2c406804d1d06) (w 0xc03d801907c6 0x3c42988550012 0x1c428400b8022 0x2c001807b000a)) (q (w 0x3403e40078012 0x1be2006c00300fe 0x1c9429e8cd30f86 0x3940328167102e) (w 0x4b451780350052 0xfb41a78075005a 0x1de4571836905ce 0xc03d8019004e))))) (q (q (q (w 0x215c006880d0016 0x3e0048855000e 0xa5c01887371c75 0x8d4137826b00c2) (w 0x2b8c1d9800f0696 0x9c3bc874507da 0xb9c00c807b005a 0xc00288510bee)) (q (w 0x34406800b0012 0x213442a800710ae 0x241c0208bdc800b 0x14369824507ba) (w 0x1c42a88570d0e 0x16400c867f0006 0x10c01b8a9a800b 0x211c02b803f02ae))) (w 0x640028003106e 0x11566 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h44 h58 h59 h60 h64 h79 h92 h100 h114 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2611936 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3907,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z797,(R Z1655 u92 92),Z2680⟩,⟨(R Z191 u100 100),(R Z1041 u92 92),(R u37 Z1971 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨Z484,Z1222,(R Z2220 u123 123),Z3333⟩,⟨(R Z615 u92 92),Z1517,(R u15 Z2395 15),Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z908 u17 17) u50 50),(R u36 Z1771 36),(R Z2803 u117 117)⟩,⟨Z300,(R u85 Z1107 85),(R u36 Z2017 36),Z3193⟩,⟨Z505,(R (R Z1309 u25 25) u28 28),(R u101 Z2311 101),Z3436⟩,⟨Z684,Z1542,(R (R Z2456 u44 44) u64 64),Z3708⟩⟩,⟨⟨⟨Z113,(R (R Z4121 u60 60) u124 124),Z113,Z113⟩,Z954,(R (R u36 Z1843 36) u44 44),Z2841⟩,⟨Z403,(R u85 Z1156 85),Z2057,Z3247⟩,⟨(R u15 Z524 15),Z1384,Z2344,Z3510⟩,⟨Z719,(R u15 Z1561 15),Z2486,Z3763⟩⟩,⟨⟨Z155,(R Z985 u81 81),(R u37 Z1913 37),(R Z2885 u64 64)⟩,⟨(R u65 Z450 65),Z1196,(R Z2166 u122 122),Z3306⟩,⟨Z567,(R u85 Z1488 85),Z2372,Z3572⟩,⟨(R u15 Z781 15),(R Z1603 u79 79),(R (R Z2618 u49 49) u59 59),Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3930,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z817,Z1712,Z2767⟩,⟨Z284,(R u85 Z1062 85),(R u101 Z1986 101),(R u121 Z3137 121)⟩,⟨Z491,Z1226,Z2253,Z3341⟩,⟨(R u15 Z621 15),Z1525,(R u15 Z2401 15),Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4041,(R u65 Z68 65),(R u65 Z68 65)⟩,Z923,Z1782,Z2813⟩,⟨Z332,(R u85 Z1111 85),Z2025,(R Z3205 u122 122)⟩,⟨Z510,(R (R Z1337 u92 92) u122 122),(R u101 Z2322 101),Z3452⟩,⟨Z693,Z1546,(R (R Z2460 u44 44) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4131,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z962 u17 17),(R u37 Z1879 37),Z2851⟩,⟨(R u1 Z408 1),(R u85 Z1167 85),(R u121 Z2096 121),(R Z3259 u123 123)⟩,⟨(R u15 Z531 15),(R (R Z1392 u92 92) u123 123),Z2354,Z3517⟩,⟨(R u15 Z737 15),(R u15 Z1569 15),(R u114 Z2579 114),Z3789⟩⟩,⟨⟨(R u36 Z159 36),Z996,(R u101 Z1935 101),Z2908⟩,⟨Z462,Z1201,Z2170,(R Z3313 u124 124)⟩,⟨(R (R Z589 u28 28) u44 44),Z1500,Z2377,Z3579⟩,⟨(R u15 Z785 15),(R (R Z1629 u28 28) u64 64),(R Z2641 u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3945,(R u1 Z40 1),(R u1 Z40 1)⟩,Z821,(R (R Z1737 u33 33) u50 50),(R u114 Z2790 114)⟩,⟨Z288,(R u21 Z1077 21),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨Z497,(R u121 Z1265 121),(R (R Z2273 u100 100) u124 124),Z3390⟩,⟨Z654,Z1532,Z2414,Z3660⟩⟩,⟨⟨⟨Z87,Z4055,Z87,Z87⟩,(R u114 Z929 114),Z1809,Z2824⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1130 21),Z2031,(R Z3210 u122 122)⟩,⟨Z515,Z1341,Z2332,Z3465⟩,⟨Z700,Z1551,Z2468,Z3747⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4151 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,(R u101 Z1895 101),(R Z2858 u117 117)⟩,⟨(R u65 Z434 65),(R u85 Z1171 85),(R Z2112 u97 97),Z3292⟩,⟨Z547,(R u21 Z1455 21),Z2361,Z3524⟩,⟨(R u15 Z746 15),Z1580,(R (R u114 Z2589 114) u122 122),Z3823⟩⟩,⟨⟨Z173,(R Z1015 u28 28),(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨Z470,Z1214,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3318⟩,⟨Z593,Z1506,(R u15 Z2386 15),Z3614⟩,⟨Z789,Z1634,(R Z2646 u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3960,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z826 u79 79),(R u114 Z1758 114),Z2794⟩,⟨Z293,(R u21 Z1085 21),(R u101 Z2000 101),Z3178⟩,⟨Z501,(R u121 Z1277 121),(R u37 Z2278 37),Z3417⟩,⟨(R (R Z668 u69 69) u79 79),Z1538,(R Z2432 u79 79),Z3668⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4078,(R u1 Z99 1),(R u1 Z99 1)⟩,Z943,(R (R Z1814 u97 97) u100 100),Z2837⟩,⟨Z379,(R u21 Z1141 21),Z2047,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u15 Z519 15),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2340,Z3500⟩,⟨Z710,Z1557,Z2482,Z3759⟩⟩,⟨⟨Z146,Z980,(R u37 Z1907 37),(R Z2881 u64 64)⟩,⟨(R u65 Z443 65),Z1189,Z2154,Z3299⟩,⟨(R Z559 u79 79),(R u85 Z1478 85),Z2367,Z3563⟩,⟨Z777,Z1588,Z2594,Z3828⟩⟩,⟨⟨Z181,(R Z1037 u92 92),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨Z474,Z1218,Z2205,Z3323⟩,⟨Z606,Z1513,Z2390,Z3618⟩,⟨Z793,Z1647,(R u36 Z2657 36),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3915 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z814,Z1656,(R u114 Z2686 114)⟩,⟨Z247,(R u21 Z1044 21),(R u37 Z1972 37),(R u58 (R u57 Z2956 57) 58)⟩,⟨Z486,Z1223,(R Z2221 u123 123),Z3335⟩,⟨(R Z616 u92 92),Z1518,(R u15 Z2398 15),Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z920,(R u36 Z1773 36),Z2806⟩,⟨(R u15 Z305 15),(R u85 Z1108 85),Z2019,Z3199⟩,⟨Z506,Z1319,(R u101 Z2316 101),Z3437⟩,⟨Z687,Z1543,(R Z2457 u44 44),Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4122,(R u65 Z115 65),(R u65 Z115 65)⟩,Z956,(R (R u36 Z1844 36) u44 44),Z2842⟩,⟨Z404,(R u85 Z1157 85),(R Z2058 u100 100),Z3251⟩,⟨(R u15 Z525 15),(R (R Z1389 u92 92) u123 123),Z2345,Z3512⟩,⟨Z720,Z1562,Z2487,Z3764⟩⟩,⟨⟨(R u36 Z156 36),(R Z986 u81 81),(R u101 Z1932 101),Z2887⟩,⟨Z455,Z1197,(R Z2167 u122 122),Z3310⟩,⟨(R Z586 u28 28),(R u85 Z1490 85),Z2373,Z3575⟩,⟨(R u15 Z782 15),Z1606,Z2626,Z3848⟩⟩⟩,⟨⟨⟨⟨Z35,Z3931,Z35,Z35⟩,Z818,(R u36 Z1723 36),Z2769⟩,⟨Z285,(R u85 Z1066 85),(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨Z492,Z1227,Z2256,Z3347⟩,⟨(R u15 Z622 15),Z1527,Z2409,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4047 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z924 114),Z1785,Z2814⟩,⟨Z333,(R u85 Z1112 85),(R u36 Z2028 36),(R Z3206 u122 122)⟩,⟨Z511,(R (R Z1338 u92 92) u122 122),Z2325,Z3456⟩,⟨Z694,Z1547,(R (R Z2461 u44 44) u64 64),Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4132,(R u65 Z125 65),(R u65 Z125 65)⟩,Z967,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2852⟩,⟨(R u1 Z411 1),(R u85 Z1168 85),(R u121 Z2100 121),(R Z3260 u123 123)⟩,⟨Z541,(R Z1393 u123 123),Z2355,Z3519⟩,⟨(R u15 Z742 15),Z1571,(R u114 Z2583 114),Z3792⟩⟩,⟨⟨(R u36 Z160 36),(R Z1011 u28 28),(R u101 Z1936 101),Z2909⟩,⟨Z463,Z1202,Z2188,(R Z3315 u124 124)⟩,⟨(R (R Z590 u28 28) u44 44),Z1501,Z2382,Z3591⟩,⟨(R u15 Z786 15),(R Z1630 u64 64),(R Z2642 u123 123),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3951,(R u1 Z41 1),(R u1 Z41 1)⟩,Z822,(R u114 Z1755 114),(R u114 Z2791 114)⟩,⟨Z289,(R u21 Z1078 21),(R u101 Z1997 101),(R Z3155 u117 117)⟩,⟨Z498,(R u121 Z1268 121),(R (R Z2274 u100 100) u124 124),Z3395⟩,⟨Z663,Z1533,Z2416,Z3661⟩⟩,⟨⟨⟨Z88,(R (R Z4062 u60 60) u124 124),Z88,Z88⟩,(R Z930 u81 81),Z1810,Z2826⟩,⟨Z353,(R u21 Z1131 21),Z2035,Z3211⟩,⟨Z516,Z1358,Z2333,Z3467⟩,⟨Z702,Z1553,Z2471,Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4162 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,Z971,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2859⟩,⟨(R u65 Z437 65),Z1180,Z2117,Z3293⟩,⟨Z548,(R u21 Z1461 21),Z2362,Z3525⟩,⟨(R u15 Z747 15),Z1583,(R (R u114 Z2591 114) u122 122),Z3824⟩⟩,⟨⟨Z175,Z1028,(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨Z471,Z1215,(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨Z595,Z1507,Z2387,Z3615⟩,⟨Z790,Z1635,Z2647,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4017,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,(R (R Z1760 u97 97) u100 100),(R u114 Z2796 114)⟩,⟨(R Z294 u69 69),(R u85 Z1103 85),Z2009,(R (R Z3182 u61 61) u64 64)⟩,⟨Z502,(R Z1282 u81 81),(R u37 Z2285 37),Z3432⟩,⟨(R (R Z670 u69 69) u79 79),Z1539,(R Z2434 u79 79),Z3670⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4114,(R u1 Z100 1),(R u1 Z100 1)⟩,Z944,(R u36 Z1837 36),Z2838⟩,⟨Z400,(R u21 Z1142 21),Z2051,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z520,(R (R Z1366 u28 28) u59 59),Z2341,Z3505⟩,⟨Z713,Z1558,Z2483,Z3760⟩⟩,⟨⟨Z149,Z981,(R u37 Z1908 37),Z2882⟩,⟨(R u65 Z446 65),Z1191,Z2156,Z3300⟩,⟨(R Z560 u79 79),(R u85 Z1481 85),Z2368,Z3564⟩,⟨(R u15 Z778 15),Z1592,Z2613,Z3829⟩⟩,⟨⟨Z184,Z1038,(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨Z475,Z1219,Z2214,Z3325⟩,⟨(R Z612 u92 92),Z1514,(R u15 Z2391 15),Z3619⟩,⟨Z794,Z1648,(R u36 Z2666 36),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,Z815,(R Z1657 u92 92),(R (R Z2698 u100 100) u124 124)⟩,⟨Z261,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1983,(R (R u58 (R Z2972 u50 50) 58) u60 60)⟩,⟨Z488,Z1224,(R Z2222 u123 123),Z3337⟩,⟨(R Z617 u92 92),Z1519,Z2399,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4039,(R u65 Z66 65),(R u65 Z66 65)⟩,Z921,(R u36 Z1774 36),Z2811⟩,⟨(R u15 Z308 15),(R u85 Z1109 85),(R u36 Z2022 36),Z3200⟩,⟨Z507,Z1331,(R u101 Z2317 101),Z3439⟩,⟨Z690,Z1544,(R (R Z2458 u44 44) u64 64),Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4123,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z957 u17 17),(R u37 Z1873 37),Z2849⟩,⟨Z405,(R u85 Z1159 85),(R Z2060 u100 100),Z3252⟩,⟨(R u15 Z529 15),(R (R Z1390 u92 92) u123 123),Z2348,Z3514⟩,⟨Z721,(R u15 Z1563 15),(R u121 (R u114 Z2516 114) 121),Z3784⟩⟩,⟨⟨(R u36 Z157 36),(R Z988 u81 81),(R u101 Z1933 101),Z2906⟩,⟨Z459,Z1199,(R Z2168 u122 122),(R Z3311 u124 124)⟩,⟨(R Z587 u44 44),(R u85 Z1493 85),Z2374,Z3577⟩,⟨(R u15 Z783 15),(R Z1627 u28 28),Z2630,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3937 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z819,(R u36 Z1725 36),(R (R Z2776 u50 50) u53 53)⟩,⟨Z286,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1988 101),(R u121 Z3143 121)⟩,⟨Z495,Z1228,Z2262,Z3384⟩,⟨(R Z643 u5 5),Z1529,Z2411,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4049,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z925 114),(R Z1791 u33 33),Z2815⟩,⟨Z336,Z1128,(R u36 Z2029 36),(R Z3207 u122 122)⟩,⟨Z512,(R Z1339 u122 122),Z2329,Z3458⟩,⟨Z697,Z1548,Z2462,Z3742⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4138 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,Z968,(R u101 Z1889 101),(R Z2855 u117 117)⟩,⟨(R u1 Z417 1),(R u85 Z1169 85),(R u121 Z2102 121),(R Z3262 u123 123)⟩,⟨Z542,Z1447,Z2356,Z3521⟩,⟨(R u15 Z743 15),(R u15 Z1572 15),(R u114 Z2586 114),Z3810⟩⟩,⟨⟨(R u36 Z161 36),(R Z1013 u28 28),(R u101 Z1937 101),Z2910⟩,⟨Z465,Z1205,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3316 u124 124)⟩,⟨(R (R Z591 u28 28) u44 44),Z1503,Z2383,Z3602⟩,⟨(R u15 Z787 15),(R (R Z1631 u28 28) u64 64),(R Z2644 u123 123),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3952,(R u1 Z42 1),(R u1 Z42 1)⟩,Z823,Z1756,(R u114 Z2792 114)⟩,⟨Z290,(R u21 Z1080 21),(R u101 Z1998 101),Z3158⟩,⟨Z499,(R u121 Z1271 121),(R (R Z2275 u100 100) u124 124),Z3401⟩,⟨(R (R Z665 u69 69) u79 79),Z1536,Z2420,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4069,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,Z1811,(R Z2829 u53 53)⟩,⟨Z375,(R u21 Z1132 21),Z2045,Z3231⟩,⟨(R u15 Z517 15),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2336,Z3488⟩,⟨Z705,Z1554,Z2472,Z3756⟩⟩,⟨⟨⟨Z139,(R (R Z4165 u60 60) u124 124),Z139,Z139⟩,Z972,Z1905,Z2863⟩,⟨(R u65 Z440 65),Z1182,(R (R Z2139 u41 41) u44 44),Z3294⟩,⟨Z554,(R (R Z1470 u25 25) u61 61),Z2365,Z3545⟩,⟨(R u15 Z748 15),Z1584,(R (R u114 Z2592 114) u122 122),Z3825⟩⟩,⟨⟨Z178,Z1031,Z1957,(R u121 Z2941 121)⟩,⟨Z472,Z1216,(R (R Z2196 u41 41) u59 59),Z3321⟩,⟨Z596,Z1511,Z2388,Z3616⟩,⟨Z791,Z1642,(R u36 Z2653 36),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4023,(R u65 Z62 65),(R u65 Z62 65)⟩,Z894,Z1765,(R u114 Z2797 114)⟩,⟨(R Z296 u69 69),(R u85 Z1104 85),Z2011,Z3188⟩,⟨Z503,Z1288,(R u101 Z2304 101),Z3433⟩,⟨Z671,Z1540,Z2435,Z3680⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,Z945,(R (R u36 Z1839 36) u44 44),Z2839⟩,⟨Z401,(R u21 Z1143 21),Z2052,(R (R Z3236 u59 59) u64 64)⟩,⟨Z521,(R (R Z1367 u25 25) u59 59),Z2342,Z3506⟩,⟨Z714,(R u15 Z1559 15),Z2484,Z3761⟩⟩,⟨⟨(R u36 Z150 36),Z982,(R u37 Z1909 37),(R Z2883 u64 64)⟩,⟨(R u65 Z447 65),Z1193,Z2161,Z3304⟩,⟨Z565,(R u85 Z1482 85),Z2369,Z3569⟩,⟨(R u15 Z779 15),Z1597,(R (R Z2615 u49 49) u59 59),Z3830⟩⟩,⟨⟨(R Z189 u100 100),(R Z1039 u92 92),(R u37 Z1961 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z476,Z1220,(R Z2217 u123 123),Z3327⟩,⟨Z613,Z1515,(R u15 Z2392 15),Z3620⟩,⟨Z795,(R Z1653 u92 92),(R u114 Z2674 114),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,(R Z1658 u92 92),Z2753⟩,⟨Z262,(R u85 Z1060 85),(R u101 Z1985 101),(R u121 Z3132 121)⟩,⟨Z489,Z1225,Z2250,Z3339⟩,⟨(R u15 Z619 15),Z1524,(R u15 Z2400 15),Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4040,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u114 Z922 114),(R u36 Z1775 36),Z2812⟩,⟨(R Z323 u5 5),(R u85 Z1110 85),(R u36 Z2023 36),Z3204⟩,⟨Z508,(R (R Z1336 u92 92) u122 122),(R u101 Z2320 101),Z3449⟩,⟨Z692,Z1545,(R Z2459 u64 64),Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4130 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z959 u17 17),(R u37 Z1875 37),Z2850⟩,⟨Z406,(R u85 Z1166 85),(R u121 Z2093 121),(R Z3258 u123 123)⟩,⟨(R u15 Z530 15),(R (R Z1391 u92 92) u123 123),Z2352,Z3515⟩,⟨Z723,Z1566,(R u114 Z2577 114),Z3787⟩⟩,⟨⟨Z158,Z989,(R u101 Z1934 101),Z2907⟩,⟨Z460,Z1200,(R Z2169 u122 122),(R Z3312 u124 124)⟩,⟨(R (R Z588 u28 28) u44 44),Z1496,Z2375,Z3578⟩,⟨(R u15 Z784 15),(R (R Z1628 u28 28) u64 64),Z2639,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3944,(R u1 Z39 1),(R u1 Z39 1)⟩,Z820,(R u36 Z1727 36),(R (R Z2778 u50 50) u53 53)⟩,⟨Z287,Z1076,(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨Z496,Z1231,(R (R Z2270 u100 100) u124 124),Z3388⟩,⟨Z651,Z1530,Z2413,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4050,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z927 114),Z1808,Z2823⟩,⟨(R (R Z348 u69 69) u79 79),Z1129,(R u36 Z2030 36),(R Z3209 u122 122)⟩,⟨(R u15 Z513 15),(R (R Z1340 u92 92) u122 122),Z2330,Z3460⟩,⟨Z698,Z1550,Z2465,Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4140,(R u65 Z128 65),(R u65 Z128 65)⟩,Z969,(R u101 Z1891 101),(R Z2856 u117 117)⟩,⟨(R (R Z429 u25 25) u41 41),(R u85 Z1170 85),(R u121 Z2106 121),(R Z3263 u123 123)⟩,⟨Z546,(R u21 Z1449 21),Z2358,Z3522⟩,⟨(R u15 Z745 15),(R u15 Z1573 15),(R (R u114 Z2588 114) u122 122),Z3816⟩⟩,⟨⟨Z172,(R Z1014 u28 28),(R u101 Z1938 101),Z2911⟩,⟨Z466,Z1213,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3317⟩,⟨Z592,Z1504,Z2385,Z3613⟩,⟨Z788,(R (R Z1632 u28 28) u64 64),(R Z2645 u123 123),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3958 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z825 u79 79),(R u114 Z1757 114),Z2793⟩,⟨Z292,(R u21 Z1081 21),(R u101 Z1999 101),(R u58 Z3176 58)⟩,⟨Z500,(R u121 Z1274 121),Z2276,Z3410⟩,⟨(R (R Z666 u69 69) u79 79),Z1537,Z2425,Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4076 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,(R (R Z1813 u97 97) u100 100),(R Z2832 u53 53)⟩,⟨Z378,(R u21 Z1133 21),Z2046,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u15 Z518 15),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2339,Z3491⟩,⟨Z709,(R u15 Z1556 15),Z2474,Z3758⟩⟩,⟨⟨⟨Z141,(R (R Z4166 u60 60) u124 124),Z141,Z141⟩,Z979,(R u37 Z1906 37),(R Z2880 u64 64)⟩,⟨(R u65 Z441 65),Z1187,Z2152,Z3298⟩,⟨Z558,(R u85 Z1475 85),Z2366,Z3546⟩,⟨(R u15 Z749 15),Z1586,(R (R u114 Z2593 114) u122 122),Z3826⟩⟩,⟨⟨Z179,(R Z1036 u92 92),Z1958,(R u121 Z2942 121)⟩,⟨Z473,Z1217,Z2201,Z3322⟩,⟨Z600,Z1512,(R u15 Z2389 15),Z3617⟩,⟨Z792,Z1646,Z2654,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4031 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z906 u17 17) u50 50),(R u36 Z1770 36),(R u114 Z2798 114)⟩,⟨(R Z298 u69 69),(R u85 Z1106 85),(R u36 Z2016 36),Z3192⟩,⟨Z504,Z1305,(R u101 Z2310 101),Z3434⟩,⟨Z677,Z1541,Z2437,Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4120,(R u1 Z103 1),(R u1 Z103 1)⟩,Z946,(R (R u36 Z1842 36) u44 44),Z2840⟩,⟨Z402,(R u21 Z1144 21),Z2053,Z3245⟩,⟨Z522,Z1379,Z2343,Z3508⟩,⟨Z718,Z1560,Z2485,Z3762⟩⟩,⟨⟨Z152,(R Z983 u81 81),(R u37 Z1910 37),(R Z2884 u64 64)⟩,⟨(R u65 Z449 65),Z1195,(R Z2164 u122 122),Z3305⟩,⟨Z566,(R u85 Z1487 85),Z2371,Z3570⟩,⟨(R u15 Z780 15),(R Z1600 u79 79),(R (R Z2616 u49 49) u59 59),Z3831⟩⟩,⟨⟨(R Z190 u100 100),(R Z1040 u92 92),(R u37 Z1969 37),(R u58 (R u57 Z2952 57) 58)⟩,⟨Z477,Z1221,(R Z2219 u123 123),Z3328⟩,⟨(R Z614 u92 92),Z1516,Z2394,Z3632⟩,⟨Z796,(R Z1654 u92 92),(R u114 Z2677 114),Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
