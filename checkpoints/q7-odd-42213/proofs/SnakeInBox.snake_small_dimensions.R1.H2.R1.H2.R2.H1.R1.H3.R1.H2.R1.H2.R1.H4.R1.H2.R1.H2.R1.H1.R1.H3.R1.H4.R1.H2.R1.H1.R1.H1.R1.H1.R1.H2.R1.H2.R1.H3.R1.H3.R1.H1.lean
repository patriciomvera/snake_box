import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2694931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (lf 88521223381137) (lf 1597507) (lf 1925347)) (node (node (lf 84122371432581) (lf 98966650126366) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 14027432077) (lf 1126035161941164210)) (node (node (lf 29139004497941) (lf 131953475846196) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 1761367) (lf 3424537)) (node (node (lf 1269787) (lf 138553766936676) (lf 1269787) (lf 1269787)) (lf 4228358203) (lf 6376054815) (lf 3342661))) (node (node (node (lf 4630618117) (lf 100065222246416) (lf 4630618117) (lf 4630618117)) (lf 1466531) (lf 1630279) (lf 130307497500845)) (node (node (lf 112711552868493) (lf 12080930868) (lf 112711552868493) (lf 112711552868493)) (lf 1044931881915957384) (lf 100949364644900102929432590) (lf 8389369917)) (node (node (lf 12147957909) (lf 13087801408) (lf 12147957909) (lf 12147957909)) (lf 106114751783081) (lf 15034138776) (lf 3309861)) (node (lf 1286173) (lf 68723839311925) (lf 193520556802128) (lf 3490125))) (node (node (node (lf 2617319431) (lf 98966247473176) (lf 2617319431) (lf 2617319431)) (lf 99517413499013) (lf 5436399685) (lf 132507191861423)) (node (node (lf 113811198713999) (lf 1335403) (lf 113811198713999) (lf 113811198713999)) (lf 4094009381) (lf 6510223437) (lf 141304224555201)) (node (node (lf 47830836371475) (lf 15435874371) (lf 47830836371475) (lf 47830836371475)) (lf 7084346957107568115856) (lf 68725987057693) (lf 3326251)) (node (lf 720662262378037388) (lf 4362592311) (lf 1062977070778040516) (lf 3408225))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 88859811084653856798556166) (lf 1794255) (lf 9445818464107210014928)) (node (node (lf 7674638256168252850316) (lf 126455112319016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3154436111) (lf 1080987069898670284) (lf 3482023)) (node (node (lf 100615985488007) (lf 15772336214) (lf 100615985488007) (lf 100615985488007)) (lf 99517749035156) (lf 16980353181) (lf 3473719)) (node (lf 105014032031887) (lf 864796144299262110) (lf 9076843046387410583718) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 123708011454621) (lf 1630403) (lf 62129722662957)) (node (node (lf 684626317392527492) (lf 117658348077086) (lf 684626317392527492) (lf 684626317392527492)) (lf 1333091880732508196) (lf 15906611405) (lf 1024101)) (node (node (lf 10182836931262867980292) (lf 12214362166) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 62126769446959) (lf 188022327394326) (lf 3293467)) (node (node (lf 10404369013426501148690) (lf 15436021862) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819325083) (lf 122610245099679) (lf 3375433))) (node (node (node (lf 9463472261) (lf 123154966773776) (lf 9463472261) (lf 9463472261)) (lf 55528357437477) (lf 5839052807) (lf 1957999)) (node (node (lf 774704907479523460) (lf 12886237248) (lf 774704907479523460) (lf 774704907479523460)) (lf 1433773) (lf 14027448463) (lf 1153060609606910172)) (node (node (lf 12147925125) (lf 126456722931776) (lf 12147925125) (lf 12147925125)) (lf 132504104607919) (lf 1558297154291458074) (lf 3309863)) (node (lf 51131384569877) (lf 33538661785629) (lf 15101304993) (lf 3359063))) (node (node (node (lf 4764917767) (lf 13087473688) (lf 4764917767) (lf 4764917767)) (lf 8412490009117514285188) (lf 1477224662940811272) (lf 1974385)) (node (node (lf 113811198828687) (lf 983075) (lf 113811198828687) (lf 113811198828687)) (lf 11879686285) (lf 7584096337) (lf 141304157438144)) (node (node (lf 47832446984199) (lf 1597547) (lf 47832446984199) (lf 47832446984199)) (lf 12282405043) (lf 15101305051) (lf 3211569)) (node (lf 990878240020267148) (lf 4228341791) (lf 1062977070777794724) (lf 3514795))) (node (node (node (lf 2751537159) (lf 13087506460) (lf 2751537159) (lf 2751537159)) (lf 96218610196615) (lf 1053962173398220994) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 11275272232) (lf 1543675923) (lf 1543675923)) (lf 91277957943850287122137102) (lf 1761491) (lf 3293453)) (node (node (lf 7895918115861830975622) (lf 125359358771296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 170428463505446) (lf 53332690034775) (lf 3277117)) (node (lf 8191210140627843104910) (lf 175926223028284) (lf 128108608659625) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 8264866511433774596240) (lf 6778626117) (lf 110016824868412175078228012)) (node (node (lf 756688309946753156) (lf 10604077086) (lf 756688309946753156) (lf 756688309946753156)) (lf 97318121824421) (lf 5436465223) (lf 16577781943)) (node (node (lf 99516339626131) (lf 125356540198966) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446957) (lf 14967038103) (lf 3440925)) (node (node (lf 102814874558611) (lf 983147) (lf 102814874558611) (lf 102814874558611)) (lf 1126004372998078618) (lf 1004422578034032798) (lf 3490121))) (node (node (node (lf 10000375941) (lf 131951059927056) (lf 10000375941) (lf 10000375941)) (lf 88255274378863047984037892) (lf 98531217821735768159698950) (lf 7584211023)) (node (node (lf 9961593097067841052678) (lf 14362001443) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 1925295) (lf 16040845519) (lf 140754468831452)) (node (node (lf 30238247673875) (lf 12885884992) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833321) (lf 16846119067) (lf 3457321)) (node (lf 10478164998020038606868) (lf 95509714830349899919622172) (lf 9445746397716005126304) (lf 3539287))) (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 30239724216359) (lf 647245) (lf 13577312605488510795824)) (node (node (lf 10035244958226898321416) (lf 98967321215016) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 15906218125) (lf 101553901350691461298487312) (lf 3195139)) (node (node (lf 87421443301511) (lf 983107) (lf 87421443301511) (lf 87421443301511)) (lf 12282388627) (lf 15101305037) (lf 3375413)) (node (lf 10551960982613777399830) (lf 106115691405495) (lf 196819964190758) (lf 3457383))) (node (node (node (lf 2751537157) (lf 126454307012636) (lf 2751537157) (lf 2751537157)) (lf 127004935774343) (lf 7315529805) (lf 2023635)) (node (node (lf 10403094675) (lf 12080144436) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 14430134419) (lf 3440913)) (node (node (lf 1261021641035644936) (lf 131956428636256) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105015642742935) (lf 6510338135) (lf 3440961)) (node (lf 88521357631633) (lf 141300197744817) (lf 128108541542568) (lf 3375481)))) (node (node (node (node (lf 1409359877) (lf 9663963152) (lf 1409359877) (lf 1409359877)) (lf 303139) (lf 15369609413) (lf 139104396091597)) (node (node (lf 86321394720901) (lf 138549069316126) (lf 86321394720901) (lf 86321394720901)) (lf 792726454291169416) (lf 6375989319) (lf 16980598971)) (node (node (lf 99516339658901) (lf 131953610063926) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446929) (lf 9076798001593970114710) (lf 3490079)) (node (node (lf 120409073901723) (lf 16107110512) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 1585320401457348688) (lf 3244363))) (node (node (node (lf 13221798021) (lf 86871619387416) (lf 13221798021) (lf 13221798021)) (lf 125905692598437) (lf 127008023044231) (lf 7449731119)) (node (node (lf 96216999387271) (lf 15302156388) (lf 96216999387271) (lf 96216999387271)) (lf 1417261) (lf 1712209) (lf 25636356158)) (node (node (lf 47830836387863) (lf 15033172035) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 53332555816989) (lf 3195179)) (node (lf 86322065875085) (lf 35738356244511) (lf 130307766132933) (lf 3293533))) (node (node (node (lf 11208417415) (lf 10201530392) (lf 11208417415) (lf 11208417415)) (lf 56627600613383) (lf 1679555) (lf 141303419363561)) (node (node (lf 97316511015049) (lf 13087604776) (lf 97316511015049) (lf 97316511015049)) (lf 4228259887) (lf 132506252353741) (lf 3293443)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136010772) (lf 123709890863261) (lf 3506485)) (node (lf 122606352326811) (lf 106115691307167) (lf 131407143297191) (lf 3342701))) (node (node (node (lf 2751668233) (lf 138548935098396) (lf 2751668233) (lf 2751668233)) (lf 127005875298439) (lf 100344827939109294114897932) (lf 2056371)) (node (node (lf 1220629) (lf 125356405981236) (lf 1220629) (lf 1220629)) (lf 12819226767) (lf 1810581) (lf 3277077)) (node (node (lf 153933305774088) (lf 15301697636) (lf 153933305774088) (lf 153933305774088)) (lf 1107986125593821334) (lf 6510338079) (lf 3547567)) (node (lf 106113677910169) (lf 140750441922720) (lf 893035) (lf 3506553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893785) (lf 565315) (lf 2056427)) (node (node (lf 92918464454789) (lf 100066161770526) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663461) (lf 14832738501) (lf 1024121)) (node (node (lf 29138736029701) (lf 12080578612) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622121) (lf 52232641372183) (lf 3473689)) (node (node (lf 32437673631771) (lf 15435915366) (lf 32437673631771) (lf 32437673631771)) (lf 4094124059) (lf 123710025195679) (lf 3211591))) (node (node (node (lf 2483200005) (lf 105562780467216) (lf 2483200005) (lf 2483200005)) (lf 1859747) (lf 5839118407) (lf 139104127393965)) (node (node (lf 95118293049477) (lf 12214255651) (lf 95118293049477) (lf 95118293049477)) (lf 1044931881915941000) (lf 14027448519) (lf 68726792364093)) (node (node (lf 99516339626117) (lf 117660629778496) (lf 99516339626117) (lf 99516339626117)) (lf 97318524493969) (lf 1794139) (lf 3326245)) (node (lf 33537051025429) (lf 35738221912093) (lf 15101321425) (lf 3359055))) (node (node (node (lf 4764803079) (lf 100065759117336) (lf 4764803079) (lf 4764803079)) (lf 125906229502117) (lf 4765294601) (lf 131407143362735)) (node (node (lf 96217938911367) (lf 1925283) (lf 96217938911367) (lf 96217938911367)) (lf 7315234853) (lf 7583965261) (lf 141303419248833)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827497320616) (lf 68725718491165) (lf 3440943)) (node (lf 8117288054694580748428) (lf 4362592303) (lf 1062977070778040484) (lf 3440993))) (node (node (node (lf 13745036271623) (lf 98966515908636) (lf 13745036271623) (lf 13745036271623)) (lf 88859811120682653817520134) (lf 1925327) (lf 9445818464107210014896)) (node (node (lf 7674638256168252850312) (lf 11275165736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 1008921229322190992) (lf 3514795)) (node (node (lf 118208171532423) (lf 131955757547606) (lf 118208171532423) (lf 118208171532423)) (lf 12148048020) (lf 139103053652125) (lf 3506487)) (node (lf 7010483411371519295630) (lf 860289795624386718) (lf 9076870068535266164902) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 1728707) (lf 68727060930637)) (node (node (lf 756683911430455428) (lf 123155906297886) (lf 756683911430455428) (lf 756683911430455428)) (lf 1333088032240467976) (lf 15906480269) (lf 1024053)) (node (node (lf 86321931657363) (lf 13087719478) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 1540282755446259734) (lf 3326235)) (node (node (lf 87421711769747) (lf 138553901154406) (lf 87421711769747) (lf 87421711769747)) (lf 16845889723) (lf 122609976598687) (lf 3408201))) (node (node (node (lf 10000343173) (lf 125353990062096) (lf 10000343173) (lf 10000343173)) (lf 29139809902597) (lf 6912794631) (lf 7584211047)) (node (node (lf 918828891648401540) (lf 548899) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532077) (lf 14966972615) (lf 140754468946156)) (node (node (lf 6641530511650192507012) (lf 12885778496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849681) (lf 14967087323) (lf 3326247)) (node (lf 51131384569869) (lf 68723570810925) (lf 17248821457) (lf 3424599))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (lf 8412526037914533249156) (lf 180324605132808) (lf 62129856716849)) (node (node (lf 927837190414786694) (lf 1335416) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 6510223377) (lf 141303352131776)) (node (node (lf 84023517546408279781031942) (lf 1925315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550840499) (lf 16980353243) (lf 3244337)) (node (lf 990879889489035404) (lf 4228309039) (lf 1892455) (lf 3539297))) (node (node (node (lf 13745036271621) (lf 117658213859356) (lf 13745036271621) (lf 13745036271621)) (lf 127005338443943) (lf 1679437) (lf 9445818463007429755056)) (node (node (lf 1812111379) (lf 138549740404776) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 1794259) (lf 3211535)) (node (node (lf 7896026205551422750854) (lf 126458870415456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 170428463505430) (lf 6510338139) (lf 3350935)) (node (lf 8191210140627843072142) (lf 1441187619047702576) (lf 132506789404841) (lf 3506545)))) (node (node (node (node (lf 1597587) (lf 83572547584016) (lf 1597587) (lf 1597587)) (lf 8265006124671624773784) (lf 5167947781) (lf 139104396091621)) (node (node (lf 1155085) (lf 15771877406) (lf 1155085) (lf 1155085)) (lf 92919941079177) (lf 6376005711) (lf 16577650871)) (node (node (lf 10537312403) (lf 126456051843126) (lf 10537312403) (lf 10537312403)) (lf 35737416572945) (lf 16577650887) (lf 3490077)) (node (node (lf 120407060603027) (lf 1925240) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 1843297) (lf 3539273))) (node (node (node (lf 11074117765) (lf 9664659472) (lf 11074117765) (lf 11074117765)) (lf 88255274414894044026257412) (lf 127008023109831) (lf 7584210991)) (node (node (lf 9961593105863934074886) (lf 14362632278) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532067) (lf 14966972559) (lf 7449862207)) (node (node (lf 47830433718291) (lf 138551351017536) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 9224371956933029675162) (lf 3506473)) (node (lf 10478164998020038557708) (lf 95509714816837451367415836) (lf 15504023779) (lf 3359067))) (node (node (node (lf 13355786375) (lf 10201423896) (lf 13355786375) (lf 13355786375)) (lf 56628003282983) (lf 745551) (lf 1657386792661942320)) (node (node (lf 10035389090457605750796) (lf 100066832859176) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1062946280693858444) (lf 132506252353743) (lf 3227907)) (node (node (lf 100615985504407) (lf 1597560) (lf 100615985504407) (lf 100615985504407)) (lf 12550824083) (lf 16980386013) (lf 3391797)) (node (lf 10551960982613777399822) (lf 106115691405471) (lf 196819494158374) (lf 3506535))) (node (node (node (lf 22541666230281) (lf 15771861020) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360903) (lf 6241755205) (lf 2023603)) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (lf 12819226791) (lf 1728709) (lf 3522833)) (node (node (lf 153933305790484) (lf 15033368672) (lf 153933305790484) (lf 153933305790484)) (lf 855784546461073558) (lf 53332690001951) (lf 3473729)) (node (lf 106113677910173) (lf 141300197744801) (lf 131957033582760) (lf 3424633)))) (node (node (node (node (lf 2483101701) (lf 10939924496) (lf 2483101701) (lf 2483101701)) (lf 319523) (lf 13758931077) (lf 139104396091565)) (node (node (lf 112709673787525) (lf 11274616867) (lf 112709673787525) (lf 112709673787525)) (lf 1044931881915957412) (lf 7449731143) (lf 16846119099)) (node (node (lf 10537345173) (lf 12214796342) (lf 10537345173) (lf 10537345173)) (lf 91880723694654925561987088) (lf 1843415) (lf 3522847)) (node (node (lf 981886983952629915) (lf 138554572243056) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860085) (lf 193520556818524) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 10200834072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517145063557) (lf 1035945575865442498) (lf 110620845065368920025317422)) (node (node (lf 113809185431687) (lf 15435874339) (lf 113809185431687) (lf 113809185431687)) (lf 3288703013) (lf 6510223439) (lf 210014103650366)) (node (node (lf 30238247673863) (lf 15033983072) (lf 30238247673863) (lf 30238247673863)) (lf 132504104607913) (lf 68725718605853) (lf 3244331)) (node (lf 121506572230797) (lf 4362592315) (lf 130307766132901) (lf 3342685))) (node (node (node (lf 13355901063) (lf 138548666662936) (lf 13355901063) (lf 13355901063)) (lf 56628540203047) (lf 1794253) (lf 132507057856721)) (node (node (lf 6493974569610265067656) (lf 117659019165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719375) (lf 123709085556881) (lf 3326211)) (node (node (lf 100615985488019) (lf 125358687682646) (lf 100615985488019) (lf 100615985488019)) (lf 12148162724) (lf 139103322218653) (lf 3522869)) (node (lf 122606352326807) (lf 105015911309471) (lf 9076870068535266394310) (lf 3211631))) (node (node (node (lf 84122371432583) (lf 10603487262) (lf 84122371432583) (lf 84122371432583)) (lf 6715398561535624495238) (lf 14027432133) (lf 1859795)) (node (node (lf 15944596496403) (lf 126455917625396) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 1613973) (lf 3277079)) (node (node (lf 10805780631) (lf 15772450916) (lf 10805780631) (lf 10805780631)) (lf 1107989974220062870) (lf 6376087639) (lf 3178821)) (node (lf 106113677910161) (lf 1153027620231053472) (lf 909419) (lf 3539321))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 106113677893777) (lf 581699) (lf 1941613)) (node (node (lf 92919001325701) (lf 105563719991326) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663433) (lf 15906480325) (lf 991333)) (node (node (lf 29139004465157) (lf 138550545711156) (lf 29139004465157) (lf 29139004465157)) (lf 62125695688745) (lf 188022797295686) (lf 3490073)) (node (node (lf 50029859676187) (lf 15772467302) (lf 50029859676187) (lf 50029859676187)) (lf 4228341787) (lf 123710025162911) (lf 3227975))) (node (node (node (lf 4630683653) (lf 13087408144) (lf 4630683653) (lf 4630683653)) (lf 1351717) (lf 6912860231) (lf 8855504637150434525356)) (node (node (lf 112710479093893) (lf 12215148598) (lf 112710479093893) (lf 112710479093893)) (lf 385069) (lf 14966989007) (lf 1711436585126035516)) (node (node (lf 10537312389) (lf 123158187999296) (lf 10537312389) (lf 10537312389)) (lf 132503030849705) (lf 6376104027) (lf 3211559)) (node (lf 51131384569883) (lf 68723839311917) (lf 17248821471) (lf 3178833))) (node (node (node (lf 1543626759) (lf 105563317338136) (lf 1543626759) (lf 1543626759)) (lf 125906229436549) (lf 5436399625) (lf 1080995317913600174)) (node (node (lf 113810124955783) (lf 16107044899) (lf 113810124955783) (lf 113810124955783)) (lf 7315365933) (lf 5436448785) (lf 141304157569248)) (node (node (lf 47830836371463) (lf 876611) (lf 47830836371463) (lf 47830836371463)) (lf 8855234388183685070992) (lf 12839492374438441861196) (lf 3457327)) (node (lf 990879889489084564) (lf 4362592287) (lf 1044961022799544484) (lf 3473761))) (node (node (node (lf 22541666164743) (lf 100066027552796) (lf 22541666164743) (lf 22541666164743)) (lf 88859811120685952352403462) (lf 1794243) (lf 8892402629997261095088)) (node (node (lf 7674638256168252833928) (lf 15771959336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243471) (lf 1080987069898670224) (lf 3547567)) (node (node (lf 118209782210711) (lf 14362280022) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 9298167940976811278492) (lf 3522871)) (node (lf 8191075032088930599054) (lf 1581121) (lf 9076870067985174806694) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 123708011454617) (lf 1859779) (lf 68727060930605)) (node (node (lf 756688309476966532) (lf 125354929586206) (lf 756688309476966532) (lf 756688309476966532)) (lf 1333091880732508168) (lf 8707854109071898083468) (lf 827445)) (node (node (lf 99516071190675) (lf 117659958689846) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 1540282755446259734) (lf 3375389)) (node (node (lf 102815008792731) (lf 16107044971) (lf 102815008792731) (lf 102815008792731)) (lf 12550824091) (lf 1008928926708973774) (lf 3424585))) (node (node (node (lf 11074084997) (lf 126453501706256) (lf 11074084997) (lf 11074084997)) (lf 55528894308389) (lf 56630687948871) (lf 62129856897103)) (node (node (lf 918828892453707908) (lf 1335363) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925293) (lf 16040714439) (lf 140754468946140)) (node (node (lf 1237015) (lf 15772155968) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 16846135515) (lf 3375401)) (node (lf 10478020865789331144716) (lf 68723570810909) (lf 15101206689) (lf 3473751))) (node (node (node (lf 9597689991) (lf 123155503644696) (lf 9597689991) (lf 9597689991)) (lf 8412526040113556504708) (lf 180325276237832) (lf 1657386792662171728)) (node (node (lf 1187857) (lf 16912449571) (lf 1187857) (lf 1187857)) (lf 11611185293) (lf 7583965201) (lf 3162371)) (node (node (lf 87421443301523) (lf 16107044931) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 14832853149) (lf 3309873)) (node (lf 1302559) (lf 4228309023) (lf 61029808136231) (lf 3359079))) (node (node (node (lf 22541666164741) (lf 123155772080156) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707719) (lf 5436448837) (lf 2056439)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 1728659) (lf 3293455)) (node (node (lf 1253401) (lf 15033262176) (lf 1253401) (lf 1253401)) (lf 170427993604118) (lf 53332690034719) (lf 3375425)) (node (lf 8191210140077751713934) (lf 175926223028272) (lf 132506789388457) (lf 3539313)))) (node (node (node (node (lf 873787397950718084) (lf 85771570872336) (lf 873787397950718084) (lf 873787397950718084)) (lf 8265006124671490523280) (lf 6778560517) (lf 132507057823949)) (node (node (lf 42333143965709) (lf 131951999451166) (lf 42333143965709) (lf 42333143965709)) (lf 128104984289447) (lf 7449747535) (lf 3080313)) (node (node (lf 12147925139) (lf 12214689846) (lf 12147925139) (lf 12147925139)) (lf 62126769446953) (lf 14430036119) (lf 3522845)) (node (node (lf 102815008776339) (lf 16912449643) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026781) (lf 53332690051153) (lf 3162443))) (node (node (node (lf 13221601413) (lf 138548129792016) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 118211393151111) (lf 7449927759)) (node (node (lf 9961593105864873598982) (lf 15033720928) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1925307) (lf 16040714383) (lf 25636487262)) (node (node (lf 17044108140551) (lf 14362001475) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607917) (lf 1810525) (lf 3522857)) (node (lf 88521223397525) (lf 1564735) (lf 8634112179769926238370) (lf 3178845))) (node (node (node (lf 11208351879) (lf 15771828248) (lf 11208351879) (lf 11208351879)) (lf 30239321546759) (lf 12175328519692063703106) (lf 1657386792527724592)) (node (node (lf 10035389090457605750792) (lf 105564391079976) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1433647) (lf 123709085573265) (lf 3252619)) (node (node (lf 118208171548823) (lf 16912449603) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 15101304989) (lf 3424565)) (node (lf 10551960982613777367054) (lf 106115691372719) (lf 1612349146650951718) (lf 3539303))) (node (node (node (lf 1677860873) (lf 131951865233436) (lf 1677860873) (lf 1677860873)) (lf 127005875364007) (lf 7315497029) (lf 2056419)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (lf 11745419407) (lf 14161584277) (lf 3178773)) (node (node (lf 1261021641035644936) (lf 138553498501216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1107989974220161190) (lf 6510338127) (lf 3506497)) (node (lf 123705863954589) (lf 106115624206496) (lf 131957033566376) (lf 3449251)))) (node (node (node (node (lf 4630585349) (lf 92368640737296) (lf 4630585349) (lf 4630585349)) (lf 1351843) (lf 15369543813) (lf 139104127590605)) (node (node (lf 95118293082253) (lf 11275624488) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 5302181903) (lf 1135045110511911098)) (node (node (lf 99516071190661) (lf 138550679928886) (lf 99516071190661) (lf 99516071190661)) (lf 91882494582086001678942224) (lf 1761433) (lf 3178789)) (node (node (lf 981886983818403986) (lf 16912449656) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 1585320401457348688) (lf 3293515))) (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (lf 125906229469349) (lf 963883583311200390) (lf 132507192058063)) (node (node (lf 96217938927759) (lf 15436374118) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 7583965263) (lf 141304224686305)) (node (node (lf 47830433718279) (lf 15301640259) (lf 47830433718279) (lf 47830433718279)) (lf 132503030800529) (lf 68725987057741) (lf 3260715)) (node (lf 121506840682645) (lf 35738356211759) (lf 128108474179749) (lf 3318163))) (node (node (node (lf 13356032135) (lf 86871887822876) (lf 13356032135) (lf 13356032135)) (lf 56628540137479) (lf 1925325) (lf 141303419314385)) (node (node (lf 7674566190327676371080) (lf 123156577386536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449485359) (lf 132505178579089) (lf 3350935)) (node (node (lf 118208171532435) (lf 126458199326806) (lf 118208171532435) (lf 118208171532435)) (lf 12148162708) (lf 16980353229) (lf 3359031)) (node (lf 105014032031895) (lf 105015642808479) (lf 9076870068535266394278) (lf 3244399))) (node (node (node (lf 92918464454791) (lf 10940039198) (lf 92918464454791) (lf 92918464454791)) (lf 8486285992611741450374) (lf 14832771277) (lf 1859763)) (node (node (lf 29138736029715) (lf 12080472116) (lf 29138736029715) (lf 29138736029715)) (lf 16040452239) (lf 14832672917) (lf 3375385)) (node (node (lf 10805780617) (lf 131956697071716) (lf 10805780617) (lf 10805780617)) (lf 9076653868811560468630) (lf 52232909938719) (lf 3227973)) (node (lf 123705863954577) (lf 1153027620231053472) (lf 1941739) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 123705863938193) (lf 1614019) (lf 62129722662989)) (node (node (lf 92919001391241) (lf 13087522846) (lf 92919001391241) (lf 92919001391241)) (lf 10920688686960707141640) (lf 13758931085) (lf 991285)) (node (node (lf 10182728842672787832836) (lf 105565330604086) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416622097) (lf 188022797295638) (lf 3522841)) (node (node (lf 10404369013426366930962) (lf 131956831289446) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1414164371881811994) (lf 123710025097375) (lf 3293511))) (node (node (node (lf 4630814725) (lf 117657408552976) (lf 4630814725) (lf 4630814725)) (lf 29140078370853) (lf 6912925767) (lf 9298240007368015970476)) (node (node (lf 112711552966797) (lf 12885426211) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318609442) (lf 16040730831) (lf 141304224768237)) (node (node (lf 12147990677) (lf 125357211287616) (lf 12147990677) (lf 12147990677)) (lf 106114751783057) (lf 6241869851) (lf 3227943)) (node (lf 33537050976269) (lf 68723839311901) (lf 141302345490641) (lf 3211601))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 2617434119) (lf 2617434119)) (lf 6641602578041397330052) (lf 180325276237892) (lf 1076488969238724782)) (node (node (lf 113811198697607) (lf 16107462768) (lf 113811198697607) (lf 113811198697607)) (lf 11879686309) (lf 62128917192781) (lf 141304157569216)) (node (node (lf 47832447049751) (lf 1925187) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827497320592) (lf 12839492372788972978204) (lf 3178801)) (node (lf 990879889489084556) (lf 4228341815) (lf 1062975421309026468) (lf 3490145))) (node (node (node (lf 1677795335) (lf 105563585773596) (lf 1677795335) (lf 1677795335)) (lf 100617059377319) (lf 1925339) (lf 9445818464107209818288)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 1080987069898653840) (lf 3383707)) (node (node (lf 118209782145159) (lf 138552827412566) (lf 118209782145159) (lf 118209782145159)) (lf 34638307581975) (lf 1826911) (lf 3391803)) (node (lf 8191210140627843104918) (lf 1441187619047702576) (lf 132506789404901) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (lf 123708011454609) (lf 1613893) (lf 62129722466349)) (node (node (lf 756688309946753158) (lf 126454441230366) (lf 756688309946753158) (lf 756688309946753158)) (lf 1333091880732491784) (lf 1695823) (lf 16577781975)) (node (node (lf 10268876947) (lf 123157516910646) (lf 10268876947) (lf 10268876947)) (lf 35737416605713) (lf 14967038151) (lf 3391773)) (node (node (lf 120407194837147) (lf 16108052592) (lf 120407194837147) (lf 120407194837147)) (lf 16845856923) (lf 1008928926708908190) (lf 3457353))) (node (node (node (lf 13221568645) (lf 15771762704) (lf 13221568645) (lf 13221568645)) (lf 55528088969221) (lf 56630687883271) (lf 62129856897071)) (node (node (lf 1171471) (lf 1597603) (lf 1171471) (lf 1171471)) (lf 1532079) (lf 13893165199) (lf 139105000063196)) (node (node (lf 17044108140563) (lf 131954281152576) (lf 17044108140563) (lf 17044108140563)) (lf 97318390276241) (lf 14967070875) (lf 3424553)) (node (lf 10478164980977407000588) (lf 68723570745373) (lf 17248821409) (lf 3490135))) (node (node (node (lf 10134560903) (lf 125354526933016) (lf 10134560903) (lf 10134560903)) (lf 1368103) (lf 180325276221448) (lf 1657386792662171696)) (node (node (lf 44533509398537) (lf 16912769148) (lf 44533509398537) (lf 44533509398537)) (lf 15906218149) (lf 62128917192721) (lf 3187075)) (node (node (lf 100615582834835) (lf 16107724912) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 139103053766813) (lf 3326257)) (node (lf 10551960965571011592206) (lf 4228243487) (lf 196819964190790) (lf 3424615))) (node (node (node (lf 1677795333) (lf 125354795368476) (lf 1677795333) (lf 1677795333)) (lf 127005875314855) (lf 6241787981) (lf 2023651)) (node (node (lf 10134659219) (lf 105565196386356) (lf 10134659219) (lf 10134659219)) (lf 11879702671) (lf 14698602707) (lf 3326223)) (node (node (lf 13745439023113) (lf 15772418144) (lf 13745439023113) (lf 13745439023113)) (lf 1396149973036613654) (lf 53332690001999) (lf 3408193)) (node (lf 88521357631641) (lf 175926223011888) (lf 131957033582820) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 86871082516496) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 11953940561512599404548) (lf 132507057823917)) (node (node (lf 9887797121270329483268) (lf 10604183582) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104984289445) (lf 5436465167) (lf 16980599003)) (node (node (lf 86321931657349) (lf 15772074038) (lf 86321931657349) (lf 86321931657349)) (lf 62125695639569) (lf 16577650839) (lf 3359007)) (node (node (lf 120407194820755) (lf 16913358972) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311931) (lf 1585320401457348688) (lf 3195211))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 127007486173319) (lf 7449927727)) (node (node (lf 87420906365063) (lf 15301640227) (lf 87420906365063) (lf 87420906365063)) (lf 1053944579064430754) (lf 8781650092566125265038) (lf 25636487230)) (node (node (lf 30238650343447) (lf 14362894422) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833297) (lf 68725987057755) (lf 3162411)) (node (lf 121506840682651) (lf 35738356244535) (lf 1876069) (lf 3277149))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 56628540153895) (lf 1695949) (lf 141303419363565)) (node (node (lf 10035389090457605734408) (lf 11274838056) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3288719399) (lf 132505178595473) (lf 3260675)) (node (node (lf 100615582834823) (lf 16913031292) (lf 100615582834823) (lf 100615582834823)) (lf 33538661720085) (lf 139103322218701) (lf 3473717)) (node (lf 88521357615247) (lf 106115691372703) (lf 128108608413863) (lf 3309933))) (node (node (node (lf 2751602697) (lf 10469965852) (lf 2751602697) (lf 2751602697)) (lf 127005338427527) (lf 7315628109) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 123157382692916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 1810629) (lf 3227925)) (node (node (lf 153933305790472) (lf 126459138850916) (lf 153933305790472) (lf 153933305790472)) (lf 1107989974220161174) (lf 53332689936415) (lf 3522881)) (node (lf 88521357598865) (lf 140750441922736) (lf 1925227) (lf 3473785)))) (node (node (node (node (lf 2483134469) (lf 98965710602256) (lf 2483134469) (lf 2483134469)) (lf 1368227) (lf 1026932878448541828) (lf 139104127590573)) (node (node (lf 112710479126669) (lf 12080021539) (lf 112710479126669) (lf 112710479126669)) (lf 1044928033423917192) (lf 7449862223) (lf 2072701)) (node (node (lf 10268876933) (lf 12885450816) (lf 10268876933) (lf 10268876933)) (lf 91882494649641645491191824) (lf 1843353) (lf 3227941)) (node (lf 981886983952621714) (lf 35738221977629) (lf 193520556818512) (lf 3342667))) (node (node (node (lf 1543577607) (lf 92369177608216) (lf 1543577607) (lf 1543577607)) (lf 125905424130181) (lf 1035941177349128326) (lf 132507192058031)) (node (node (lf 113810124972175) (lf 1925155) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 62128917192783) (lf 141304224686273)) (node (node (lf 47832447000599) (lf 15302418532) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607889) (lf 53332555702301) (lf 3309867)) (node (lf 121506840682637) (lf 35738356211743) (lf 130307497435301) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 10940022812) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88858040197222780681601030) (lf 1695939) (lf 141303419314353)) (node (node (lf 7674638247921714299016) (lf 125355600674856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243495) (lf 132506252353681) (lf 3449251)) (node (node (lf 118209782145171) (lf 14362173526) (lf 118209782145171) (lf 118209782145171)) (lf 99517749035156) (lf 14832738461) (lf 3424567)) (node (lf 122606218076311) (lf 864796144299327662) (lf 8781695141208057757862) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 92369580261406) (lf 92919001325703) (lf 92919001325703)) (lf 8486322024707295297670) (lf 15906513101) (lf 1728691)) (node (node (lf 15944596496389) (lf 15772057652) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715618958) (lf 120960373522580) (lf 3408153)) (node (node (lf 720660063086346376) (lf 15301804132) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 6376054863) (lf 3293509)) (node (lf 123708011454623) (lf 140750441808032) (lf 1958123) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21da4cfc4270a09 0x26861cf86af0ac2 0xdce1b9867306f5 0xdee38087f50f85) (w 0xd241bb49a38b36 0x269e1e686b8934b 0x161c0f5805b096d 0xabc17682f1033e)) (q (w 0x1b9c3d4850a9353 0x15cc4d5c1770dfa 0x26be24380aa935b 0x1ea24d8c5730a15) (w 0x26d63c489b39012 0x1eb437087d10ba5 0x95c4dbc50b0dc3 0x20243ae49b9884e))) (q (q (w 0xdac4dec6fd1377 0x269a4e0c173137f 0x200c40049c38af2 0x19403680029003) (w 0xf2c1288368938b 0x1cec11882a7138f 0x1b4c36786d50e3a 0x17724e4c0030d9a)) (q (w 0x5ca4e5c6730cfa 0x18ac35b49cd827e 0x2b405d80de939f 0x26cc37e49d188d2) (w 0x5dc4eac50713a7 0x1b7c40586b893af 0x51c1b546df8f56 0x276e404880693b3)))) (q (q (q (w 0x141a4eec1470a11 0x51c2c089df8dbe 0xd441a7819c93c3 0x26c609c89b093c7) (w 0x279637388070d75 0x2404482861311f1 0x27a633686a893cf 0x25d449981ff1131)) (q (w 0xf4c1ec82b693d7 0x1c3e401870e93db 0x20243f849ef8f82 0x7fc49849f1900e) (w 0x1e5a4f9c973112e 0x7e444549f58ffe 0x20243df49f7841a 0x167c4fdc80713f3))) (q (q (w 0x1b9c40386b893fb 0x1d52500c76d13ff 0x1efc2cf47558fea 0x1f443f487ac9407) (w 0x281e30985c0940b 0x14144fcc9f90f51 0x27964f287be9413 0x1dd4505c7c90f8d)) (q (w 0xdda507c59f141b 0x1b8c4074a118d26 0x28564fe86b89427 0xada50bca0f07dd) (w 0x87411a823d12f6 0x286e1e086b89433 0x201c373876d07d9 0x287e4dd876c943b))))) (q (q (q (q (w 0x78a510c3ed06d2 0x15c42ce4a2383de 0x2896339835c8b3b 0xda2513c32d056d) (w 0xfb2170c2e505c2 0xcec1ff4a298782 0x28b63ae83689457 0x1682517c3b507d9)) (q (w 0x1aba4f7c1af13de 0x1f8a518c5350c0a 0x28d63e68a339012 0x1ac251bc1211205) (w 0x19e43554a398c26 0x1c4e37187129477 0x240251ec23d06b5 0x1ef43ce4a3f8242))) (q (q (w 0x290615384550e7e 0xd72521c26d06f1 0x291e08a8a45869a 0x1d02524c49d0a09) (w 0x14123a0c2a70dba 0x9b41b94a4b8842 0xd441bb4a4d87ae 0x294634c82b6949f)) (q (w 0x1aea529ca0f07d9 0xb1c15b4a558c56 0x2966401875294af 0x1f1e3e38a131435) (w 0x254e46589530029 0x158c52dc6190d61 0x297e0c5801494bb 0xd72530c26706e5)))) (q (q (q (w 0x29960938a638692 0x1ae2533ca1d0d75 0x87c14f4a69943a 0x18143584a6b843a) (w 0x1fce3fa87f294db 0x20243e64a6f8ee2 0x29ce34b853294e3 0x201a39fc73f054d)) (q (w 0xcc433548079466 0x28744e74a338c36 0x1b9c3d4850694eb 0x167c53cc7bf14ef) (w 0x21f4443801494f7 0x29f63498378910f 0xfa253dc57114f5 0xf041f44a1f943e))) (q (q (w 0x28b63738a2c94ff 0xda2510c3c11441 0x1b9c3ae8a818782 0xbcc17583f49507) (w 0xf0450f8368950b 0x1cbc3fa8770943f 0x2a26297858c950f 0x2a2e0f581e30956)) (q (w 0x1d9428686e50f61 0x2a3e34d8680951b 0x1ea4548c5710a09 0x27d43ed4a938dce) (w 0x14124fac63b08aa 0xda43b186e30f5e 0x1eaa371c3c10ae2 0x2a5640587ab8fea)))))) (q (q (q (q (q (w 0xf141f64a978a0a 0x1b9c3d485049533 0x2a6e3fa878c8f53 0x2a7e2268a9d8f86) (w 0x1fd43af4aa18b3e 0xda4551c80b0ebf 0x51c41c4aa58d72 0x2aa603b8812954f)) (q (w 0xc39d87ef0da5 0x2ab62648a029557 0x17042e282cf0c4d 0x171427d8362955f) (w 0x1fd43974ab1847a 0x13fa559c7e50e5f 0x1ea43c44ab58a6a 0x9c1454ab7888e))) (q (q (w 0x2aee1a4835e9573 0x14ca55ec0830545 0x1a0255fc18f0a9e 0x167a560c3530d32) (w 0x27ec35c4ac38d66 0x28562bc8a14958b 0xe241ef4ac7878a 0x1b6a1c4c1eb03ca)) (q (w 0xd3407b46db8dba 0x2b261a786808dbb 0x15e44078a0b0b2d 0x1f243d74acb9386) (w 0x2912567c763159b 0xed435c4a458222 0xada569c37715a3 0x13242cf4ad5869e)))) (q (q (q (w 0x2b6650683e895af 0x28242cd4adb8b36 0x2b7626485a09413 0x26b2567cacf06d9) (w 0x1f243c849ad8272 0x1c1a570c73315bf 0x2b8e0bc87078dca 0x5da572c1f307fd)) (q (w 0x133c2cf4ae7825a 0x1b54369800295d3 0xbcc17583f695d7 0xbcc17583fa95db) (w 0x268e4d1817895df 0x5da578c18d03cd 0x15e44444af380e6 0x13bc5474af58ae2))) (q (q (w 0x2bde3a087e0951f 0xdda57cc4b90cc9 0x2b5610f827515aa 0x1cd257dc34906b5) (w 0x1b943b247358dca 0x2bf613582b68ecb 0x1e457fc4c90899 0x1b96372875a9603)) (q (w 0x2bea3adcaab054d 0x2a742d04aab8486 0x2c1626484469607 0x112a39dc73b054d) (w 0x1e6422a4b0780f2 0x1f9e3f487e68f33 0x63c2994b098f8a 0x1d4c40186fe9617))))) (q (q (q (q (w 0x2c36016808c8ea7 0x1c0c3c7c7e90f1d 0x72a588c179161f 0x1dc41f64b138132) (w 0x1e403a881c962b 0x1e45888afe962f 0x2c661bd85a095ff 0x1b4c4e24b1b82f2)) (q (w 0x187c2e14b1d8daa 0x2c8609b836e963f 0x2c8e1b789bd02ed 0x1b3636786cd0005) (w 0xfd2367c3cd1641 0x2b3c2844b2587ae 0x1cc63f48730964f 0x284c35a4b298e06))) (q (q (w 0x4b428547af8f5e 0x2cb609d81769657 0x1b5436989c50006 0x1b560fd83f48da7) (w 0x1c024e2c13f06d9 0x2cbe3b887018fea 0x2822598c3ed02e6 0x4fc48c4b338ae2)) (q (w 0x2cde09c8882966b 0xb9c31d83bb15ed 0x5e257bc6b50d72 0x192c2cf4b3980de) (w 0x2cf63fe871c9677 0x5da59fc41d0b89 0x2d0e1f78b41965e 0x1bf45a2c07902ed)))) (q (q (q (w 0x2d262b8859a968f 0xa2a5a5c10302f1 0x1d741b64b4d845a 0x62c0e246e78dce) (w 0x2d4604e80e0969f 0x72c0e2809914bd 0x167a52fc4fb09ee 0x5da5a9c50b13f2)) (q (w 0xcdc0704b55961e 0x2d661eb81ea96af 0x2d6e1e285790d71 0x236a5a6c0791699) (w 0xd443404b5d8ae2 0x14dc5994b5f89da 0x2d860c580f69667 0x13b41a88b638226))) (q (q (w 0x2b8e57187ca96cb 0x21d25a4c7bf1691 0x28342d04b67862a 0x36c24084e096d3) (w 0x20243964b6b81c6 0x38a3aec75d16db 0xf344f04b6f810e 0x2dc60c781c493c3)) (q (w 0xe361c7838d0d01 0xfba5b9c12d0a11 0xcf45b74b758626 0x1ad4403864e96df) (w 0x20a25bbc633060a 0x2acc1464b7980e6 0x2df61d383ee96f7 0x2dfe2c083c50d71))))))) (q (q (q (q (q (q (w 0x2e06334847f0cc5 0xa345c1cb2902f1 0x1e41464b8580f2 0x2e262c0850a970f) (w 0xb1c1ad4b8b884e 0x2e3616586ab0cf2 0x11325c7c9d302e1 0x2f40714b91899a)) (q (w 0x2e5631586b49727 0x60e0c181851481 0x202a5cbc8070ca5 0x284c35c4b998fea) (w 0xaac1f04a138e0a 0x2cf439b4b9b8552 0x254a59ec2a70466 0x1f243e94b9d82be))) (q (q (w 0x2e8620785c6973f 0xd6a5cfcb9f0f21 0x2e8e155834b0492 0x2c3e2268b0f02e1) (w 0x2e9602d805d06f1 0x2bec077803712a5 0x19125d3c34906ba 0xb340e54ba9895a)) (q (w 0x18d431b8a409757 0x193c51a85ce975b 0x2ebe2d985dc946b 0x194a5d8c7f50fc9) (w 0x16044d34bb38fc6 0x2ede31585ce976b 0x1f3a5dcc62b0c9d 0xcd44f64b999732)))) (q (q (q (w 0x1f425ddc3f907fe 0x2db43e647d18fd2 0x2db621085e48f9b 0x2ef64b385811131) (w 0x2efe127812d06f1 0x19543c6cbb10f19 0x2ec603b84cd089e 0xfe41ff833313d9)) (q (w 0x2f0e05e82fe9783 0xada5e2c67906b9 0xffc1e883d5066a 0x9d41ba4bc787f2) (w 0x2f2e4d987f09793 0x141a5e6c4210ba5 0x154c3564bcf9796 0xf4415b4bd18d82))) (q (q (w 0x2f560c6839097a7 0x7125ebca950a0d 0x16413d4bd9831a 0x1aaa5edc2f306e2) (w 0x109c4b14bdd8c26 0x2f8631585d097bf 0x178252bc2ed14ad 0xd2c52b4be380a6)) (q (w 0x2f961ff835d06c6 0x1e463e487910899 0xd6a5f3c02f0b89 0x103c2274be98cfa) (w 0x2fb6266844e97d7 0x2b25f7c67d06bd 0x1b6c0014bf18916 0x179c34785e08db7))))) (q (q (q (q (w 0x1dc2274bf38b66 0x2fde21385d497eb 0x7aa5fcc9e1112d 0x9141af4bfb817a) (w 0x2ffe17b837497fb 0xd244d282f306f1 0x300e33686aa9803 0x18ac329878d0899)) (q (w 0x1a444d24c05899a 0x1c002816a980f 0x93c1da83729813 0xc5418988309817) (w 0x1dde3bc8776981b 0xf741b982f503d5 0x304601981ca981f 0x2dfa609c4270ba5))) (q (q (w 0x1ac25ebc58117ae 0xc5c42b4c15859e 0x15406d4c179026 0x27b41fe4c1980a2) (w 0x1fd43e74c1b83fe 0x1fd62c088808f9f 0xdca60ec5b30bb5 0x1de438d4c1f87ae)) (q (w 0x308653783ec8e37 0x28765bf83c51439 0x308e44c81471239 0x1aa4612c6750b8d) (w 0x19e42fe86aa984f 0x2f961fc835d17ca 0x30a644781471225 0x5ae1a4834d02d5)))) (q (q (q (w 0x30ae01982cd0491 0x2f6a4d7c035135d 0x8746154bdb843e 0x1a76301869c9857) (w 0x10ea323c5ff0c8d 0x102421f443b8812 0x16d620685b4887f 0x107a21ec4090879)) (q (w 0x87c13d441f880e 0x9fe10f827e84f7 0x191213ec21f04f9 0x17f431246458bfe) (w 0x189e2fe86268c4b 0x91a124c21d0491 0x8741254247843a 0x93610e824c8497))) (q (q (w 0x2ea252bc21d14ad 0x4641ae4ba98bfe 0x18462fc8610985b 0x97a131c21b04c5) (w 0x86c132425f8436 0x98610d826084cb 0x10c220bc403082d 0x17ec31d4431880a)) (q (w 0x8c610c82308c77 0x2932119c2190465 0x4e45c54a4d82c2 0x2b563488ad49717) (w 0x2f025d1c2b31745 0x15fc5244bc183f6 0x2ec618b8bb09493 0x26a25d6c5fb1759)))))) (q (q (q (q (q (w 0x101c52f49a985de 0x274600789d094bf 0xa4e4c2191391 0x1b4400146d98db2) (w 0xe36b80028da3 0xa9a36bc737054d 0x1cf415347378e72 0x1ce63a282e8854f)) (q (w 0xe1a174c74305d1 0x1e5422a43878ece 0x1d0e3cb84548e7b 0x11523a2c79b08a9) (w 0x1e7c22a47678f3a 0x11e63d0847888ab 0x14a2250c7a30941 0x202438b45298f66))) (q (q (w 0x128640484a08e2f 0xe1a294c8090a51 0x1fa439c43879006 0x1c163e487048e73) (w 0x11e238cc7c90e31 0x1de438a44798f92 0x1bce3bc86f28e2b 0x1cf236bc7fd0dad)) (q (w 0x1ffc368473d8ffa 0x1cde3ff87368da3 0x1bda3a1c7ff0e85 0x1fbc38f46f78fde) (w 0x1c9e3f787268e3f 0x1e123bcc7ef0ef9 0x1f7c001477d8fde 0xa9e3ef82a68007)))) (q (q (q (w 0x1ba23a2c7df0e89 0x1ef437646e98f7a 0x1c263de87088ddb 0x1e1a3bfc7bd0efd) (w 0x1ef43dc47858f7a 0x1b663de86d88f0f 0x1bba3b3c7bd0ecd 0x1dac39146ef8ed6)) (q (w 0x1c2e3b5870a8e47 0x1d3a395c76b0e55 0x252c00a474f8ed6 0x117e22f80148ed7) (w 0x52205c40b0029 0x252400a4407880e 0x100620080148f2b 0x52204c4090029))) (q (q (w 0x116400a440d881a 0x1196232801488b3 0x523cbc8d90029 0x248400a479b927e) (w 0x1e7e4ab80148f3b 0x523d0c94f0029 0x242c00a47a3926e 0x1ee64a180148f67)) (q (w 0x523dec8490029 0x23cc00a47c99276 0x1fa641280148fbf 0x11a200ac8690029) (w 0x22bc23440138026 0x2600484688fdf 0x1fba007c00f08d1 0x230c3b544699186))))) (q (q (q (q (w 0x16d611185b48ed7 0x10023cac8c10f29 0x88c2064401915a 0x1e5e44e8796881b) (w 0x1e723cdc8b90f35 0x233c3cf479d9152 0x1e8646387a08f3f 0x1eca3d1c8b30f45)) (q (w 0x22f43dc47b3914a 0x1ef641e87bc8f73 0x1f7a3e4c8b50f91 0x206c3f447df9142) (w 0x5642f80148fd3 0x26a23f7cad506e5 0x7c452f47fd8016 0x200e00289d08fff))) (q (q (w 0x20260ab814f0f39 0x24007801312a5 0x53c4a9481b9326 0xefc4ec482582ae) (w 0x217e34885e09093 0x1d941b5486984de 0xd8a457c811115b 0xf344ec48c1847a)) (q (w 0x240431588fa9187 0x23ce11d835e91b3 0x1a0c485c6851301 0x24de34388f89243) (w 0x2acc32a493b8d0a 0xdac09b8896927f 0xc9c1998bd29287 0x166a4a4c3ff07f2)))) (q (q (q (w 0x103c27f494b8a6a 0x59c60c8378929f 0x18a435b49578d26 0x274633a85e51353) (w 0x36a52fc4211601 0xd6a559c2ed05f2 0x2e8c1a58ad5806e 0x2e3417682b71747)) (q (w 0x2f4e5f283ff07f2 0x30661b18c2b0395 0x113a617c4c9089d 0xb3c3124b039606) (w 0x1ab41ad84891863 0x30ce33686730d56 0x1ac435682cb14a1 0x94c12c875a94a3))) (q (q (w 0x30d6314864e8eb7 0xd7401b82cf0491 0x1ac4356867906b6 0xd2c5d1835c986f) (w 0xccc19382b69747 0x30ee0988aea9873 0x174261ec3b507e9 0x31063158c3f84ae)) (q (w 0x1152621c56b0d71 0x1aba622c4bf098e 0xd843128c478cf2 0x72c615809d013e) (w 0x312e303864c9893 0x192c622856b0d69 0x1acc6258454989b 0x31342cf85750ad6)))))))) (q (q (q (q (q (q (q (w 0x1ada625c3c70e82 0x3fc0bc4c4f8c96 0x1952629caeb18a3 0x166a518c5a11462) (w 0xd9c146456d8ada 0x2b0c3294c5582ee 0x315e18a83ee9587 0x31662fc85fb0c9d)) (q (w 0x316e10d82190511 0x1a5c2c484ef157d 0x13c40ae80f6957f 0x4440c5834d18bb) (w 0x1cd43838c5498bf 0x22340fd882a98ab 0x1f2c3f68ac298c3 0x1bea632cc5518c7))) (q (q (w 0x11c633c14b0006 0x2e9e0b38ba698d3 0x1f5e3b387d70c21 0x1b6a635c13b0db5) (w 0x166a636c06d00ca 0x4c41b549fb93f6 0x8bc12a86db18df 0x31bc636828f051a)) (q (w 0x5941eb837698db 0x225c638c6930692 0x1cc43fb4c739236 0x31de2b5859a98eb) (w 0x2efe1448bbf02e5 0x168432a853514d9 0x3e4112836098f3 0x31f634c86ac98f7)))) (q (q (q (w 0xece1d982a70ed1 0x1c040bc8c7b051d 0xb444d74c7f8e5e 0x1abc0e584ff1892) (w 0xd82640c561024e 0x158409381cb1856 0x15840938c489907 0x3202624c82710d6)) (q (w 0x1be2640cc830cf2 0x42409d80038006 0x5dc1478c6f0046 0x1c1c3b28c5502f2) (w 0x321603c86f98e6a 0x14e463b4c8786aa 0x322624380ac98ef 0x1fec645c07918a9))) (q (q (w 0x323e09b8176991b 0xa3c12a806d0db5 0x31b43eb82c30512 0x14e429f849f08aa) (w 0x195432985a10b3e 0x1a7c6468c6f0992 0x1f9c64387350eca 0x1fec3fc8a0b0fee)) (q (w 0x3fc6344c878d2a 0x5e40bb828d01f6 0x2442634c7350e0e 0x3e45df4c8d8d0a) (w 0xd2457d835d044a 0x321c6464bbf8d26 0x1fdc3f38c5918b6 0x1fec3838735177e))))) (q (q (q (q (w 0x7c44334c878d2a 0x324e34289269923 0x107a648cc911045 0x12141b08c958072) (w 0x1ab435884ff0cf2 0x325e2748561024e 0x326609880fb02e5 0x2c7662a8b1d0e75)) (q (w 0x1aea64dc4851929 0x24f264ec3cd0af2 0x1152643cc870d0a 0x1a144ad4c9f98da) (w 0x31b2643cc871943 0x176a651c7650e6a 0x328c3c98a5f0bea 0x28c456184550cea))) (q (q (w 0x2324324828118ee 0x195430389511322 0x1a3c318862912fe 0x28c6329862b1312) (w 0x1152561c3c71639 0x32645618c431946 0x1f2c3df870713b6 0x181c31986311462)) (q (w 0x232432a86530c12 0x28c64bf89511322 0x15d422a8c8b1945 0x31dc2d0859f0a7e) (w 0x28c43f687eb1416 0x25444c888c90992 0x133c2274a3192fe 0x1be410287931066)))) (q (q (q (w 0x2544464835500f2 0x103c14086491902 0x21dc2b0812709fe 0x21dc64b86cb09d2) (w 0x1be632485931462 0x28c63838735177d 0x2b0e2c585891035 0x15e42cf8a310f95)) (q (w 0x1f2c3f68c789463 0x31cc365807918d2 0x132453288771462 0x19244a888c90b26) (w 0x321c4b286f91236 0x28c607d86d88df3 0x2400780130f39 0x31e604c80e4963b))) (q (q (w 0x1932643c25506d9 0x27406d4c8b8c0a 0x31c44884ca5816e 0xf2435c4ca7924e) (w 0x19409a81768793 0x30ee09d8c3a9953 0x192e2cf864b0d69 0x168420780f91569)) (q (w 0x1e4264844f02f2 0xa1412a8c52956b 0x314e29f879906d2 0x313462783c70e81) (w 0x1c1c2748ab4989b 0x1fe45058adf0ff6 0x314c2d04ab58d2a 0x243464c8c4d1896)))))) (q (q (q (q (q (w 0x15d42bc8889164a 0xc14180864b18ee 0x1fec3838765061a 0x1fe450587f113b6) (w 0x22c434a87f70fce 0xc54491895f126a 0xa0455a895b1892 0x22c637c83170c92)) (q (w 0x312610281f3102d 0x7ec44485790c95 0x22c455a8923104e 0x276c37c8315062e) (w 0x1a543fc8a0b0fe2 0x22c61e6836a8c97 0x13e43584ab5826e 0x59c4ab837707e6))) (q (q (w 0x30ac1248953059e 0xd7457d81150252 0x31aa4abc6930692 0x5e464c817701fe) (w 0x2c0412a84309897 0x29c43c783691882 0x312c37e87031376 0x1df439f83c700f2)) (q (w 0x15d43cc876708aa 0x23242d0859f0a7e 0x313e63b89511322 0xf1c1b482851895) (w 0x20443a087650e0e 0xc341828c4d188a 0xc341828c77189e 0x313e4a889911192)))) (q (q (q (w 0x13fc28c855d1585 0x5dc20780f9025a 0x13a403c844f02f2 0x1b3c142817698a7) (w 0x297c6298897026e 0x310462689890d1e 0x1c1c53889db1536 0x1f2c3df87c30eca)) (q (w 0x2644464830d060a 0x8146404a5f92a2 0x259452f8c4e989b 0x21dc18089571236) (w 0x20cc4b284e9189a 0x1be418a8931062e 0x192e32582810c92 0x107a37cc3b507f5))) (q (q (w 0x72c27f8487006a 0x192c4904487824e 0x297e344897e92af 0x192c4ab8c4d933a) (w 0x5740b189528c97 0x2e760b38b9c92af 0x313e16c82dd0d6d 0x31ae16c82dd0d75)) (q (w 0xa2a640c0f902f1 0x1c1c0328177008e 0x1b5c3a34cab8e6a 0x199a657c31f195b) (w 0x1cf43d249a99352 0x32c61e383688f4b 0xdb25e1c3dd1785 0x1c1c3b28177050a))))) (q (q (q (q (w 0x32ce0128178850b 0x1e7a65ac3b70e7d 0x115265bc16702be 0xb5c1b7474f8e9e) (w 0xc0844cb985b2 0x32ee11283628007 0x174265ec0490ba5 0x173a65fc2dd05ae)) (q (w 0x5e224fc499093e 0x1b46594cc180f2 0x32f60238cbc9967 0x1d2a661c7070ff5) (w 0x1e4145474b95d6 0x331e25d8798998b 0x247448386bf1231 0x1edc07d85469993))) (q (q (w 0x332e3cc874515d6 0x25544a686bf123d 0xd8433c86ac923f 0x333e2fd86b4999b) (w 0x1a52668c3bb0d71 0x334e0bb8cc39986 0x74a66ac4e909fd 0x1cec1dc83e90706)) (q (w 0x319c1dccca915d6 0x335e03c844c9953 0x33662cf84950d69 0xeec1f44cdb8aea) (w 0x337e074800299bb 0x15dc1dc84970b3d 0xee636d8c6708aa 0x113a670c039080d)))) (q (q (q (w 0x163c28c4ce38996 0x24440a58693039a 0xa2c22b845b04ae 0x5c0118431083e) (w 0x3a466f86fb0efa 0x1d143cc812d0092 0x12ec210817702f2 0x103c03c844f0896)) (q (w 0x1c1c39a8adf19aa 0x1fec3fc84e9024e 0x14dc2a0869510de 0x25e41aa85930a7a) (w 0x14d4342893d116e 0x12ec6218a408297 0x15e466883c508d6 0x223420f8079089e))) (q (q (w 0x33540f88039081e 0xa040938c8306c2 0x1bee49e88b712f2 0xee2641c1150f35) (w 0x1e40bc80e901fe 0xee649e88b712f2 0x113438e84bb0e79 0x1940248cab0466)) (q (w 0x14fc5a283b90002 0x282c37d886f0a72 0x1c1c38d89db15be 0x1fec3f887f90eee) (w 0xc0c18586951056 0x24f44bc83550626 0xee648883490a6a 0xdc358861b0491))))))) (q (q (q (q (q (q (w 0x249c57d8a630d7e 0x14d414089110772 0x13a40f884868773 0x1b6465a83e88df7) (w 0x1e40bc80ff0352 0x4ec44686fb10de 0x1c1c5a281370262 0x1a5441587fb0eee)) (q (w 0x25e418983030616 0x32d629a893d116e 0x1154575806d1895 0x326466d813b0f32) (w 0x1c1c4ed8a0b168a 0x1a543fd87f10ff2 0x325c43785390a7e 0xee465a89270d7e))) (q (q (w 0xee649e88b712f2 0x1946558c7b02f1 0x1945964c7b8e0e 0x52c1dc8980965b) (w 0x52e325868512fa 0x13042258cb3082d 0x13a428c842100f2 0x325e0968b448773)) (q (w 0x3a41198cab0db5 0x1c8c0bb81791966 0x10843c080790896 0x1a4c64b85190772) (w 0x1c1c49e88b706aa 0x8c1454c9789d2 0x25dc0bc82571933 0xee436c868f00da)))) (q (q (q (w 0x24f445b812d0262 0x1cfc3c08285165a 0x1cd445b89790e82 0x158437d43b98e0e) (w 0x2604437888d1957 0xa141cb8395026e 0x24441dc83b707d2 0x20ac1858303192e)) (q (w 0x2b7c3fd87770626 0x16842b386950ff2 0x1a543fc8a0b0b36 0x325e2bc859a8773) (w 0x223434a87f91416 0x1a3c28c4ca7994e 0x95c3cd89770872 0x8c437828b18be))) (q (q (w 0x5c03681791896 0x2cb449e88b70db6 0x4dc4468131025a 0x15ac26084549967) (w 0x13a449e89791966 0xa14659c4930ace 0x1cd4505859b0b42 0x1a543fd87f90e0e)) (q (w 0x1e6a142c3b9194e 0xee60048013001e 0x52e342814b0509 0xa3a142c40f19a9) (w 0x337a653c22f00da 0xa340bb8179008e 0x1fdc34a4cb598b6 0x1a4c4d24ce58e62))))) (q (q (q (q (w 0x33a6094879e99cf 0xa3a675ccc302e5 0xa3a676c69518ea 0x33c60bc8cef9652) (w 0xa12679cadf0ff1 0x9e41be4cf581f2 0xa3c07c8cba99ef 0x7cc0cf4cbb82f2)) (q (w 0x13a409384fe99f3 0x338610e8ce099f7 0xfbc537ca6f0d29 0x33fe0b2837c99fb) (w 0x32ee38387351975 0x1ae258ec92d1639 0x6ec0704d018aea 0x3c2c584d703ca))) (q (q (w 0x382681c163016e 0x12da682c0bf09ae 0x2fc26b863d0866 0x93c1be4d078b16) (w 0xa241608b3c9a13 0x32ec1be806d049e 0x2234349834902ca 0xf041e283c31222)) (q (w 0x1cd41f683b50702 0x33f434a87fb0eee 0x25e40a58355124e 0x244259ec685116e) (w 0x22dc1aa8bbf190a 0x321639a8707127a 0x95c685c7e10c75 0x31541468c4b0d6e)))) (q (q (q (w 0x24f445b8c8500f2 0xadc16a87350e0e 0x1ab430d869919b6 0x1afc4bd88b90d62) (w 0x1c1c5df891112fa 0x32cc5a24c858e6a 0x1cd43838bbf1222 0x14d42d0859b0ff6)) (q (w 0x1fec3418981190a 0x1fe450587f113b6 0x52c3428b3d0d2a 0xdec0bb414b8c96) (w 0x1b6c63b8454967b 0x33725dfc0e919be 0xc2c39f4c85872e 0x49c1b14cb38606))) (q (q (w 0x18fc13a85dc99bb 0x2400787a29a1b 0xfda687c9610026 0xf5c1fb4d1187aa) (w 0x52e0a58ca09a27 0x167c54eca9d089d 0x345e3bb8c849a2b 0x34661f68a870519)) (q (w 0x1c1c39a8c691969 0x168458187cb082a 0x27ec50d4c6980f2 0x346e1d38876996b) (w 0xfa268ec14b14bd 0xeec1ca8d1f8eee 0x14fc2268a410f26 0x1bec28c88770842)))))) (q (q (q (q (q (w 0x25444c888c909d2 0xc0c18588330a6a 0x1bee03c89310626 0x113421084e90a31) (w 0x165437d8cbb0f26 0x15ac2ba856700f2 0x168237dc579112e 0x9642e94a9f953e)) (q (w 0x10cc4c480ff0db6 0x33542ae854b1036 0x112c07c80e9081e 0x1c0454d817702f2) (w 0xfa43b6877114e2 0xeec6558877072a 0x2a7c26084551482 0x232427485190842))) (q (q (w 0xc0c03c89511322 0x348618988330616 0xeec1e183a30e7d 0x2efa691c3ed07de) (w 0x5dc0bc828d008e 0x348c3b887010e5e 0x112c655841510ee 0x1e4c3e588330ece)) (q (w 0x32ec21084cb0982 0x13a4690851918d2 0x15e444b81650df6 0xd542b385750ad6) (w 0x24c44a889911192 0x1e44bf8d1d133a 0x52c4b2891b0d26 0x280650083e88df7)))) (q (q (q (w 0xeec2a38bbf872a 0x31a639e8a410f6a 0xdf4690c24f0515 0x9243c98b9b0e6a) (w 0x103c11280390896 0x32ac0938cfb06c2 0x12ec634853910ee 0x14642108aa108de)) (q (w 0x25444c888c90502 0x14d41a48693133a 0xc4c419830b0606 0xeca5cdc4e91262) (w 0x7441f481a50706 0x1c041e287170ee2 0x5940bb88970dfa 0x6964c888c9025a))) (q (q (w 0x103c3838c8119a9 0x167c68a83838f96 0xd8422b8c948e2f 0x32ac0938cfb0b1e) (w 0x31a4291853910ee 0x2e6c38b846f0976 0x25444c888c90b26 0x20cc29a8349133a)) (q (w 0xc0c18581a50626 0x6961aa893100f2 0x329c14680471995 0x1c04397817702f2) (w 0x1ed42a38d230ee2 0x2e6e03c873d0ece 0x225c63f83c51629 0x2e6c29c88771956))))) (q (q (q (q (w 0x26744a889911192 0x12ec419807912fe 0x1f2c2cf846f0996 0xd2403c81a51976) (w 0x127405941a59262 0x1243688ca90dd6 0x1ddc5818a9f082a 0x5dc0bc80e90e36)) (q (w 0x1e42cd87cb0e0e 0x31fe6688a40893b 0x30ac0e481810a51 0x319a64ac56106c2) (w 0x254446483c518f6 0x5e4074891b0692 0x31ee03c870702ee 0x31ec1f481a30a51))) (q (q (w 0x1c1c0bc877701fe 0x325443b41a380f2 0x12ec2608c7f0346 0xc0c18580f9093a) (w 0x32ec4ed81790626 0x166c3e587bf0e0e 0x246c1a486fb034a 0x25444c888c90502)) (q (w 0x34744ce893112ca 0x68e0a5807912fe 0x696380877107d1 0x290424ecc4b072a) (w 0x21da294c53f08aa 0x20cc29486fb9956 0x232418983030616 0x1e449889511322)))) (q (q (q (w 0x113c2398b9a8a53 0x16542948cbb0f26 0x26744a889911192 0x24c41e0807912fe) (w 0x15e444b856b0aea 0x1e6463786d28a53 0x105420887650e0e 0x1e42d08b030f96)) (q (w 0x290424e86fa8da7 0xc4c181830b1066 0x264422a80791192 0x1cbc636449d92a2) (w 0xfb43b687711376 0x1b4c2608455093a 0x15ac2bc88970a52 0x25444c888c90aea))) (q (q (w 0x24c41e0897f133a 0xc2c1818c68893b 0x32ac3b289428a53 0x14e462188771022) (w 0x232418988330a52 0xf044ce89511322 0x26ec3978c9e8a53 0x20443b687711886)) (q (w 0x12ec2948cbb07da 0x232429a871708de 0x1e44bf89511322 0x14a624e89310782) (w 0x32d237dc9db1435 0x25940d1849d0a52 0x68e0a58d1d1262 0x206a24ecb2f02f1))))))))) (q (q (q (q (q (q (q (q (w 0x1aba294c5630a9e 0x26ec1b545638d32 0xfb45cdc76d1287 0x1c0c3c7844e98d3) (w 0x31ee21985e498db 0x108464ac4150895 0x4c409d851915d6 0x31543e54c9f825a)) (q (w 0x315603c85a10da6 0x26ec3c78c9f06d9 0x115462586fd0e06 0x93c43b853f0f32) (w 0x19041fd82ff03e6 0xadc40d83290192 0x19dc34c869713da 0x1ab430c861b0cda))) (q (q (w 0x232446585350d62 0x1e44a889931322 0x2cb42184c4b8d7e 0x1c1c5388c3f0efa) (w 0x1f2c3df86b30f32 0x2c0c2d086d30822 0x15ac2ba8079153e 0x1f363e6828a8da7)) (q (w 0x25444c888c90da5 0x15e444b8c731896 0x26742b385750ad6 0x192c4cc81a31a3a) (w 0x1b4e0a5897f12ca 0x18f464fc55d1035 0x19ac33386970be2 0x27b430d86ab0d62)))) (q (q (q (w 0x20cc653c1fb07f6 0xc0436984b90996 0x1afc4c988cb0502 0x26640d18d1d133a) (w 0x52c2bc88970c96 0x32a620884548da7 0x25444c888c918a9 0x31562b5857512fe)) (q (w 0x328c30d88111351 0x7ec1fd83b513da 0x13044198455067e 0x1b4c62a84b90996) (w 0x15e444b8c731896 0x232c2b385750ad6 0x25444c989911192 0x267435f897f12ca))) (q (q (w 0x52c4cc81a31a3a 0x2e9c1bc46d38c96 0x1c0c398828b049e 0x2bec07c822502f2) (w 0x26a6349834914c6 0xfec29c81f310ed 0x123c56189ed1896 0xca434b86191036)) (q (w 0x1a64358861b056e 0x264c35f85350d5a 0x284c0bb4ba79196 0x2e9c44b83cd026e) (w 0xa2a5d3c07912ca 0x26241128c4b84ae 0x314c339868f06c2 0x3e409b8421112e))))) (q (q (q (q (w 0x2a6c0bc8177089a 0x1f2c3e187070e6a 0x5da629c0790b32 0xf3409b8c55937e) (w 0x328c65388969947 0x12e42658833067e 0x26a448d8ba718a6 0x34744ce86bf0da6)) (q (w 0x264c465828100f2 0x52c4cc896512fe 0x206a0a5c1a30c96 0x1f342e941a388d6) (w 0x1b4e398828e8c97 0x1f3619f81fb07f5 0x1ad24d4c6891339 0x1bbc0594ba78c52))) (q (q (w 0x26f436740b383aa 0x250a377c13702ee 0x270a4dec6fd079a 0x1b3e3678c539546) (w 0x135c2b281f101b9 0x1aaa651c461017e 0x27ec35c4ca78d32 0x32ae24e83ec93f7)) (q (w 0x107a65ac40f0895 0xf041b54cbb8012 0x1bf4691c9bb1a3b 0x15d42b587669a4b) (w 0x15d42b587989a4f 0x34ae3b283689a53 0x1cb2696c9db0d6d 0x2a0c3964a2d945a)))) (q (q (q (w 0x34c640886ba9a5f 0x5da699ca0d0b35 0x128c2704b299652 0x34de2a0859a9a6b) (w 0x34e619a8329056d 0x34ee110821d06b5 0x14623c1c7830861 0x34fe0968d3d8842)) (q (w 0x35060bc837b0b3d 0x5254eca9d0b2d 0x21726a1c1270252 0x35160938d4302c6) (w 0x263c009800f0f41 0x35263b28ab49a8f 0x350a6a5c1150811 0xbdc13d4d43822a))) (q (q (w 0x2c526a6c5e10bb6 0x18042da4b158e02 0x31a61e08c688b6b 0x353e1e2857914cd) (w 0xd726a8c2571a31 0x1c1c3ea4ad595aa 0x355604f81ca9aa7 0x355e19580bd01c1)) (q (w 0xd725e4c3dd1791 0x2dc06d4d59824e 0x357627e83609ab7 0x22226afc57913f5) (w 0x1d741454d61826e 0x338e03a8ce29ac7 0x12ec22384990b3d 0x359e03381769acb)))))) (q (q (q (q (q (w 0x98265fccbf07d9 0xefc1b54d698e4e 0x121420f4d6b826e 0x127e24f859e9adb) (w 0xa72656ccad0639 0x96c1b44d6f80c2 0x9741b64d71877a 0x1cfc39d86d91876)) (q (w 0x125424885ce9ae7 0x38224fc49f1aeb 0xfba6bbc0e30052 0x15dc2cf4d79861e) (w 0x35ee50587f88aef 0x9826bec4cb0b3d 0xa40564d7f8292 0xdca014c0e101c6))) (q (q (w 0x360e1278d81825a 0x1aa26c2c6c117c9 0x184c3544d878d7a 0x362e3f3864c9b13) (w 0x1722602c4271809 0x1445f14d8d8c0a 0x363e2138aa097c7 0x166a6c8c57910fd)) (q (w 0x35ec2cf4d9394f2 0x365635f8bc69af7 0x365e3298b090b41 0x141a6c5cd8b0f89) (w 0x276c5da4d99828e 0x367630f86ae9b37 0x13fa6cfc2cb0d5d 0x1a1c4684da189d6)))) (q (q (q (w 0x185c12185c29b47 0x369e2b9859e9b4b 0x5fa6d4c5b30b85 0x2ffa6d5c1170102) (w 0x5843cb4bff85f6 0x4543cb4dad82b6 0x109c2854daf8252 0x36ce02c827c9b63)) (q (w 0xdd407780590f2d 0x14d44fd4db586ee 0x36e609f85069b6f 0x141c099813d0db5) (w 0x29242504dbb88aa 0x12864d986310846 0x28162858a050b9d 0xfd2403c8070c99))) (q (q (w 0x3642524c1fb1872 0x7cc0ce4d9187ae 0x30126dec1ed03d6 0x1d45f64dbf80ea) (w 0x370e4d985089b83 0x1ac26e2c7890899 0x2e6435b4dc78aa6 0x372e10789489b93)) (q (w 0x76e0ed81df0385 0x14220efc21b06d1 0xd346704dcd827e 0x5ca6e7c36306ba) (w 0x373c27f4dd18202 0x374e1df83ec9b9f 0x37562b883c10dbd 0x7aa456c8ad0f61))))) (q (q (q (q (w 0x2a4c3f84dd785fa 0x51c2b98d929527 0x376e34388f09bb3 0x2b7c20184051609) (w 0x29fa6eec6950ff2 0x1fcc34a4ddf873e 0x37345e586949bc3 0x1af426f85b09797)) (q (w 0x25366ee894c9bc7 0x1ae26eec0c903d5 0x10142254de5901e 0x33cc34a44038806) (w 0x100e03c84031bcf 0x371c6f4c5bf09fd 0x37b620188d69bd7 0x37726f5c5531bd5))) (q (q (w 0x15843574ddd8b0e 0x1fc44d98dcc9bdf 0x37ce2028bca9be3 0x14244e9c9d302e5) (w 0x37de1df89fa9beb 0x5fa286c9d30a19 0xfa24e9c1f7010e 0xc4c1f64df99736)) (q (w 0x74438c87629bf7 0x37f609b8d6b077e 0x14626ffc4b10c89 0x184c2e14e0182c6) (w 0x381603a81769c07 0x286a371c2570dc5 0x2bc0f54e078ae2 0x1c646f24e09876a)))) (q (q (q (w 0x10d428c471983a2 0x1a64298819c9bcb 0x38364f683f49c17 0x202a707c7f10d29) (w 0x8240e24e119bc2 0x38561df83e89c27 0x24d270bc33b0cd5 0x2426484851b1be6)) (q (w 0x2426484851f108d 0x189a653c613194d 0x16cc2e24df385a2 0x386e36086ac9c33) (w 0x230e0a38a8d1185 0x1dc2546c13f1a39 0x24244a84e1d9536 0x387e18a86529213))) (q (q (w 0x34c2328c7e70ca1 0xf0435b4d318eca 0x388e4fe86ba9c43 0x392712c571133d) (w 0x37b2713c4dd013e 0x129c3314ded8bda 0x29bc1f444a78cd6 0x32b2714c3c114df)) (q (w 0x2542455c9451156 0x357435749458806 0x170c2e486750cfa 0x37b44a288d7047a) (w 0x1a144aa893d0c26 0x25446ed89510d06 0x25444848939129a 0x25362b3859e928b))))))) (q (q (q (q (q (q (w 0x25164a2851d108d 0x17c2656c6410cc5 0x2a4c34a4ddb8502 0x242449c84051527) (w 0x24264a2893512a2 0x7124a2c5730b35 0x112a6f6c2030232 0xd245fe4de79bce)) (q (w 0xdf2716c11f1c57 0x12e42d84a2f945e 0x38c635e8a389c5f 0x24d2719c69306f9) (w 0x147c28e89391526 0xde2549c951080a 0x4841af4e3584de 0x38e60908a629c6f))) (q (q (w 0x38ee11e810d06bd 0xe4271ec72704c9 0x100c4234195832a 0x8f457d44039526) (w 0x24f420188d71c7f 0x242434388f10d0a 0x2b344078b7e9c83 0x391611e8aba9c87)) (q (w 0xd6a723c2f10c89 0x289a724c23d0696 0xc941504a278642 0x1a441ba4e4b84d6) (w 0x11dc29284549c9b 0x2b263488ac89c9f 0x39461e383cb1481 0x97a729c039048d)))) (q (q (q (w 0x97e2e785d305c6 0x1ac272ac5b310d1 0x158c15b4e578d7e 0x3c00987bc8ac7) (w 0x1b7272cc8550012 0xada36ec4ed022a 0x396e1ee83db1b3a 0x26ec72ec13f06d5)) (q (w 0x263c0048d469cbf 0xdc01582989a8f 0x8dc197829c9cc3 0x18842e34e638106) (w 0x39562f48e549ccb 0x1c7c0a48c870461 0x8c639f873b0db2 0x141a38fc5710a0d))) (q (q (w 0x321e0a38763159a 0x20444e749d993b2 0x276c5bf4e678eca 0x26da735c76d1cd3) (w 0x4745fe49b7884e 0x39be2bc89b69cdb 0x26b20d2c1a502e5 0x2a7a738c079084e)) (q (w 0xc4c6554e738992 0x2f8445d4cab80e6 0x86c66248bb918a 0x17b445d42198432) (w 0x86c10c889b0bd2 0x1fc453887fb0e6a 0x23ce09488f29177 0x2322521c1671485))))) (q (q (q (q (w 0x1a1445b4be18d06 0x232457d823d198b 0x39de090835c9ceb 0x2f5a73cc31718b5) (w 0x9d45d74bd78272 0x8666728218975f 0x20ea73dc5710d69 0x226c4648e390432)) (q (w 0x1f442e84e759cea 0x19fc1af4e7d8ec2 0x155c31286aa9cff 0x3a0e4dd8e0e9d03) (w 0x229c10d8e859502 0x228c36088c91d0f 0x28f444d4e899cea 0x154c35686790432))) (q (q (w 0x20ec7448685116e 0x141a10cc8c90a3e 0x90c58f4a3d959e 0x229e74288a6959f) (w 0xfdc1da8e8303bd 0x22fc10b8e49144e 0x33144648e751146 0xc041fb42179192)) (q (w 0x1cd40ef8c5b076a 0x226c34a87fb0eca 0x232473a88a3042e 0x232473a88a31d0e) (w 0x206418086d4842f 0x2ac236ace7918b6 0x2fa4090883b1176 0x1b5444d823d1182)))) (q (q (q (w 0x77c1da83cd10f6 0x1a543fd87650e6a 0x228c4648685116e 0x86436541df9cea) (w 0x77e0ef8649042e 0x231435f88a71191 0x39d4451821b03be 0x2a8c35b41df842e)) (q (w 0x86663a828a842f 0x383210dc4cb0b41 0x2f8446646d583f2 0x12b421e41df83be) (w 0x18a432648198bba 0x21ee40c88689077 0x189244dc6871191 0x13fa451c48b05a2))) (q (q (w 0xc8c5c948a78cee 0x22ee1e283e8916f 0x2eba45fc46f0a8d 0xd3c5ea48c58d22) (w 0x233625c859e9193 0x37fa551c12d0a0d 0xa2a558c5db04d6 0x190c2ed4baf80c2)) (q (w 0x13643354be18866 0x18a457c4c5b8c32 0x2e665cc8b94998b 0x77e0ef889b113d) (w 0x37ca423ca93108d 0x1afc52e489b8916 0x2a4e3488bc8913f 0x392a521c6931485)))))) (q (q (q (q (q (w 0x17e47274bc98bd6 0x35160778d449be7 0x1f5a3fec4610ff9 0x1b046e547d78bf2) (w 0x274633689d09b97 0x1282651c4571945 0x7c468144a18afe 0x23c00280909a07)) (q (w 0x139c22b84e4811f 0x177c33785e28123 0x139e1a68e3a89cb 0x2bea250c4bd0941) (w 0x3fc51845df846a 0x19dc6f445e383be 0x28c635686b1199a 0x49c5e2cbc50d59))) (q (q (w 0x1e45544dff8ac2 0x228e45181ca9553 0x1941454e0d8d62 0x153c3564e3b84b2) (w 0x12143584e4b8d2e 0x39d625c844c9c9f 0x109c73cc1330a11 0x3a1e4ea81729d0b)) (q (w 0x77c18e88ab0e95 0x22ae1c083688e97 0x173a744c2dd0ba1 0x4fc0ba4e8b884e) (w 0x2f3e5e786949d1b 0x1ac21dcc97b0771 0x4cc2834e8f8c36 0x3a4e21385089d23)))) (q (q (q (w 0x6726a5c1291a95 0x3a560f581ed03de 0x8ca74bc14306d9 0x24844ce4e998576) (w 0x3a7634189929d37 0x8ec1b14e9f932e 0x159427f4ea18242 0x116423284071d47)) (q (w 0x3a9e3448a189d4b 0x1504565c4cb1595 0x267443b891b1066 0x107c7514ea9912e) (w 0x1e6c34289529d47 0x22340a38d929d57 0x3ab6342891112b6 0x225c48d8d9912c9))) (q (q (w 0x166c3df89b31d5a 0x1b12757caf51b33 0x13fc20f84850d5e 0xc8436a8eaf0a6a) (w 0x230428e8ea10562 0x19fc33c8a631a76 0x4841b1823506ba 0x3ac634289929d5f)) (q (w 0x34ec75782b71432 0xd8c11a835d0696 0x3a9c4cb4eaf8242 0xffc5f28321144e) (w 0x15044ce4ea786c6 0x14d4356892110ee 0x80c0fc8af51b32 0x19e469d88c11d4e))))) (q (q (q (q (w 0x484531835d0696 0x25ea6ccceaf0a3a 0x4844608ea79d62 0x2dbc32e82a09d5f) (w 0x2b2c419465d810e 0x14d475688971236 0x19fc460841f09fe 0x2bd40908a6306ba)) (q (w 0x132c5a94acb8a3a 0x25944c48833084e 0x2f240bf812d1242 0x1974565845900fe) (w 0x23041fa8a8505f2 0x4841ae834d1a76 0x147457a86bf0676 0x82c4908ea88cbb))) (q (q (w 0x3a8435f865d0406 0xd2c15b8a631182 0xcec75786d506ba 0x4841b182351b32) (w 0x1184751465d9a76 0x3a9402f843b08ae 0x3a8e57a8eac9597 0x109c2cc89f90a15)) (q (w 0x262441984cb028e 0x3a8c44b891b12ca 0x2bd456586ad0a6a 0x5ec0be82f91792) (w 0xfdc57682030416 0xadc36a865d1456 0x8d46cc833b1d5e 0x19e433f834d0696)))) (q (q (q (w 0xd7469d8a6306c6 0x147475081211182 0x5f62c0850682f7 0x1a144b4465d828e) (w 0x2304565c97313f3 0x25d20bdc17b0242 0x4c3f44d998d06 0x3a86417800f0012)) (q (w 0x16c2751c55b0d5d 0x194a2acc4d90ab2 0x1f5a752c2d705c6 0x3aa63268653057e) (w 0xf9a756c9fd1729 0x1aea1f3c3c11736 0x51c1b74b97972e 0x15ec35a4b9b879a))) (q (q (w 0x5f609c817c9d5f 0x15f609c857d0a0d 0x77c2bd857f1481 0x136c26a80089d67) (w 0x3ade33d84fe9d6b 0x166a75cc13902ed 0x2bda75dc59f08de 0x77c0c14af783be)) (q (w 0x2eb60ef8bac8307 0x1b323adc1df0eb5 0x77c36846cd83be 0x1b6e0ef86da8da3) (w 0x1b62575c1df15d5 0x77c39f46d983be 0x1d060ef87408e7f 0x1b5a39dc1df0e75)))))))) (q (q (q (q (q (q (q (w 0x77c39b46d783be 0xa9e0ef82a68e6f 0x31fa633c1df18cd 0x77c5204c7f83be) (w 0x32ce0ef8cb29483 0xeca657c1df195d 0x77c66543b383be 0xe0ef80029997)) (q (w 0x30ea66fc1df19bd 0x77c6b94c3b83be 0x36ee0ef8dba9ae7 0x8c2728c1df1ca1) (w 0x12ec52041df83be 0x3af628e89648463 0x1ca41304ebf90b2 0x1d143db4ec18db2))) (q (q (w 0x74a3dbc8bf0e8b 0x1cfa022c1d1008a 0x3ac0e848bf8db2 0x2bac3ee4ec381d2) (w 0x2a4424d84290c76 0xc3c5204ec5933e 0x3b1e0a28506861f 0x16cc13785e90bb9)) (q (w 0x2be61808af89d93 0x2042765c4cb1069 0x2d6e1e28b5b1a3e 0x3b3616782c70cc9) (w 0x194a767c4c9172d 0x15c435d4ed18992 0x2400787c89da7 0x115276ac96f0026)))) (q (q (q (w 0xedc6594ed78db6 0x72a76cc3e907de 0x393a0ecc1c903b2 0xb414d44838906) (w 0x19e43544e4f8542 0x3b7616881ca9db7 0x139457ec21f15f9 0x3b8616583fa9dbf)) (q (w 0x3b8e2bf84230a09 0x1782772c1391d0d 0x1a3c1388ee78872 0x15bc2b487989dd3) (w 0x3bb616e863a9dd7 0x13fa71ac6911c69 0x19f41c84eef8252 0x93c5b643918cea))) (q (q (w 0x3bce13785e49de3 0x265a77ac6871325 0x180c3554ef78d06 0xfc477cce9f0bfa) (w 0x3bee3488ec887e3 0x16c277ec0530879 0x1dc67645918b22 0x177402e85da99db)) (q (w 0x3c0630085ff1dff 0x17fc13c8ba50bc9 0x10e47004f038c02 0x3c1611683b89c03) (w 0x1daa783c68711fd 0x2c82784c14f02ae 0x28b45c34b2184ae 0x8945d04a2d84ae))))) (q (q (q (q (w 0x1a0c35589969743 0x3bda785c5fd0c06 0x264c77c8f0d8d7e 0x170c2e585f29e1f) (w 0x17f41448f11844a 0x3962789c8e50c02 0x170c01c8f0900f2 0x119c231845d0be6)) (q (w 0xdcc2e586010bfa 0x93c4728257122e 0xe42f985c08073 0xe62e586010bfa) (w 0x3c4c01c8f11051d 0xfc430085fd0602 0xe6472897b1e1e 0x1fdc788c6951325))) (q (q (w 0x290201cc0390e62 0xf341b74f138c1a 0x564449891704ae 0xa3278ac12d02aa) (w 0x36cc1bb4f1784ae 0x3ac401c4db386ea 0x194c6f087e48073 0x3c2c3608ed5099e)) (q (w 0x118c19c8ea10602 0x263c315845d08ce 0x264c4cb80390676 0x3c2e21384468073) (w 0x180c27486930d01 0xe278cc3490c02 0x108427240399d3a 0x1d419c882e9e37)))) (q (q (q (w 0x3c7666b844d11ca 0x3c7e07e83c703bd 0x17941be84211655 0x2e842254b2b8d22) (w 0x17f42fa8079051e 0x3c1a5d0c8e50c02 0x264c1f88e4d0692 0x2392790c039130a)) (q (w 0x3c841278295170e 0x1a543fd87350602 0x118c2338e591326 0x37bc4394f2188ba) (w 0x3c8e34283b890e7 0x3a34113822b1e3d 0xd6c4b088ff1cba 0x10842f286730d1e))) (q (q (w 0x94414782251742 0x2e1c03c85b7049e 0x17fc18088e50bea 0x197c4a386010bee) (w 0x1fec39a87070eca 0x261434a87f915be 0x3c8448b8ef90072 0x118c2338e591326)) (q (w 0x17a4791465f88ba 0x118c23389930cbe 0x197e01c898508ba 0x1a3c48b89c512c1) (w 0x13942ed8869049e 0x263c2668f1d0842 0x17fc19c833b1d42 0x1fec3b2865f0c02)))))) (q (q (q (q (q (w 0x261434a87f915be 0x119c72c89930072 0x23fa4e2c45d08c6 0x272c1ad85c31e0a) (w 0xa34147824f044a 0x1cd44e288e500f2 0x17fc18086950ff6 0x39644c986010bfa)) (q (w 0x261422e846308ce 0x170a32fc65f0072 0x180c35449c5844a 0x394c2e04ba18bfa) (w 0x17f41568e538b86 0x6040f34f058c02 0x3c7e0a185069e3b 0xcfc75080770519))) (q (q (w 0x118c22e83010bea 0x3c443fd873508ce 0x26947848e6d049e 0x393413788e50d22) (w 0x197c77a88ff0692 0x117601c898507e2 0x11742ed84211711 0x5640a989611126)) (q (w 0x17fc34889a5025a 0xe44c283f10c02 0x3c443f889b30cbe 0x1daa0accef511fe) (w 0x3a5222ec10d023a 0x1dae005805b00ae 0x2e2608c810d0339 0x7ac06580d902fe)))) (q (q (q (w 0x118c15a82b103ce 0x197c0fc83f108ce 0x10f432f81550a1e 0x3bd447f40d988c6) (w 0x366c48b40d981b2 0x258478881590fe2 0x197a06cc0d91126 0x224a06cc0d90a3a)) (q (w 0x14144ee85670ed6 0x5643f889171366 0xfc423382b51e22 0x10e44b084210cbe) (w 0x36601c898501b2 0xa341058077105d 0x239402c805102fe 0x176c127829504f6))) (q (q (w 0x180415885ff0bca 0x36401c89850602 0x3bd447f812102b2 0x3c443fd87350cbe) (w 0x3bd447f8121144a 0x1af477b40398cbe 0x17fc06cc4df0cc2 0xd041a189930bfa)) (q (w 0x55601c82b1055a 0xa3403c851d10a9 0x56634a87fb0e6a 0x56414ac4630879) (w 0x93c4c988e50602 0x17fc30085dd1e02 0x51c721850a82b3 0x15c2908e951126))))) (q (q (q (q (w 0xa542b8800b00b6 0x245c1ef89610b1a 0x10840ac86910d1e 0xac42338463056a) (w 0x5544b78039125a 0xa560a38c6882b3 0x7ac0f681f10339 0x16402a82951126)) (q (w 0x9ec4b0858d0016 0x1a44347891707be 0xad42ff85db09ca 0xc04300846708c6) (w 0xac4156834102aa 0x31a20aac039125a 0x37542854295827e 0x5640aa43f18ae2))) (q (q (w 0x566610869482ab 0x3a9a32fc68512f5 0xd0c0aa86618bce 0x55601c82b1055a) (w 0x1dae0aa85e91d4d 0xac44bd8a190b85 0x180630085fd056a 0x23fa4eecd2b0ff5)) (q (w 0x286634386850c02 0x5563b5899302aa 0x20bc19e89cf131d 0x1dae4ed8155130a) (w 0xdd2634c4271b85 0xe743a04d9b8692 0x26cc4cf4e438726 0x286650c89929cdb)))) (q (q (q (w 0x25ea74acaeb1a51 0x3a8647f8f050d1a 0x2a02753c0791a31 0x1fec3b28ef584ae) (w 0xe5c1d28a409e03 0x17fc06c896e9e0b 0xab41a183410bfa 0xe44c98a190562)) (q (w 0x3a40118c6681b3 0xa3c0bb817904b2 0xd0603c8f17051a 0x1a4c1bc83491d41) (w 0x14041a088551e2a 0x1c1c39a87771532 0x1fec3b289470602 0x264c50c88e50d2a))) (q (q (w 0x5544c28039125a 0x3a8477a89169d43 0x239434a87fb0eca 0x264c50c8155130a) (w 0xa3a50cc039125a 0x38944b04ea18456 0x1a543f889b31432 0x5544c2899301b2)) (q (w 0xed4096837c81b3 0x3bd609c89aa9433 0x264c1e0830102b1 0xd6a784c039125a) (w 0x1e41474f118ce6 0x1a1c78c88fe9e2b 0x264c47fcf09122e 0xdcc1da81589e13))))))) (q (q (q (q (q (q (w 0xe449689930602 0x3c8604c80dc9e33 0x4b434a8c690fe1 0x264c0aa89851e32) (w 0x3602784cf0912c2 0x1dac3f84d81876a 0xd1c06683430d2a 0x264c01c82ad0562)) (q (w 0x24b478489170782 0x17b432f42ad8072 0x366156899301b2 0x2394156cf010d29) (w 0x2614784891701b2 0xe4496899302aa 0xe41278c128073 0x261434a87f114e2))) (q (q (w 0x23fc4b0403982aa 0x17421f40398072 0x5563178a4081b3 0x264a1a1c35707dd) (w 0x282c56b40398072 0x18ac73d880f068f 0x22bc35d465f8ae2 0x1dae2b8813f0782)) (q (w 0x15c41f885cd1549 0xfc609f83c10ed6 0x2eda47fc53515b9 0x1e443e94f09884e) (w 0x202c3d5899e8f23 0x3ab278cc5711cf6 0x13242ce4f238af2 0x34ce69983ee8b3b)))) (q (q (q (w 0x3c9630486071481 0x2cbe1f68b2f1d71 0x2e52793c49d07dd 0x354254bc427152e) (w 0x2b8c56e4d518782 0xc541e08a2c95c7 0x29d43bb8c62945b 0x10fa631c4c907de)) (q (w 0x1bc61d4f2980ae 0x3cb661d873a9e57 0x264c4c78f0d1259 0x3cbe1da8c429e1b) (w 0x3cc62ba86350d69 0x337a77ccf0d1df1 0x15ec2824f0d804a 0xc2c1474f33884e))) (q (q (w 0x1e942684f358452 0xd440ad8b628f4b 0x10bc2e94b6389da 0xe544394f3784b2) (w 0x17f430183bb07d2 0x113c23985a090e7 0x32cc1a04f398982 0x251c2fb85791a4e)) (q (w 0x166c29a86ae8683 0x180c71288730682 0x26cc39a87770bfa 0x3ce43fd87070fe2) (w 0x1a543fc8adf1416 0x3be44c988e500f2 0x265c35e896f10aa 0x26121a0c98f1d3a))))) (q (q (q (q (w 0xd064c783410cc2 0x167c02480251d29 0x199425c8cd7089e 0x5e40748f390682) (w 0x1c1c56f8a0b02ee 0x1e434a87fb0ff2 0x17dc2ff86bd12de 0x263c01c89470bfa)) (q (w 0x3a744cb899310aa 0x69c1d9434191ca 0xe0416083c306ae 0xfb40bc828f01ae) (w 0x1c1c39a86f307de 0x17dc34a87fb0eee 0x20bc55483131326 0x12e44728e9d09be))) (q (q (w 0x17fc1a086671df2 0x21544c780390bfa 0x168429a8ba08cc3 0x25bc34a87f91416) (w 0xd0433384b90cc2 0x263c01c85fd0bfe 0xe674e89971326 0x25ec2f686011e0d)) (q (w 0x1b443a443419326 0x17fe18e806f00ce 0xe44c78eb10681 0xd061dd86b68073) (w 0x17f430185530d5d 0x264c77b896f0c03 0x5e403686d88cc3 0x21ce03c844e90ab)))) (q (q (q (w 0x25ee099813d0db5 0x1fc25d0c6330e75 0x10f24ffc69513fe 0xafc3264e2580b6) (w 0x276c5ca4e958ca6 0x1a541a387f89d3b 0x36e64d98db8868f 0x18064b78601132d)) (q (w 0x1aba4b7c3090e7d 0x282c2fe860311fe 0xe44c986950ff2 0x264c3418601132e) (w 0x98439b87248073 0xf0c1dd873e8c03 0x265e5388e0e91ff 0xa340a4801b15d5))) (q (q (w 0xb8c1b78e970512 0x1d0c3ed863b1dda 0x1d944a385f70f32 0x1fc065401b8e6a) (w 0x118c15889d302fe 0xe240f38b890072 0xad41ef803908ce 0x156c35840cb8562)) (q (w 0xd40e542b18d82 0x1abc29a859c856b 0x282c2fe86031d3e 0x264c33086950ff2) (w 0x3c0c22e835c8713 0x15c44cf89850d22 0xd2401c89b30cc2 0x11764c986950fe2)))))) (q (q (q (q (q (w 0x2a4424d8ebb0035 0x3c041e086bb1886 0x1fec2b8845d122e 0x282c3f889db1366) (w 0x264c33086950ff2 0x24b200dc8e50712 0xe244c7801b1e1e 0x1a5473687f08037)) (q (w 0x29a4187882e8713 0x2a440fb849b1d76 0x1aec62180cb05c6 0xf04096889313ba) (w 0x117448b8d230cba 0x251c2fb83e519a2 0x118c2c9858d0072 0x26cc2b8850108ce))) (q (q (w 0x1fe450587f113b6 0x6c4c986610d2a 0x32c0bd892c8197 0x19842c980390036) (w 0x290200dc9931e0e 0x52457540cb892a 0xb7c17385d0861f 0x118e162865488bb)) (q (w 0x1462233c4c90b2d 0x147401c449b80a6 0xa7200dc01b12c2 0x26cc38f4039849a) (w 0x17f668482888bef 0x1b6a301c6d911fd 0x15ec66846618292 0x156c60c482f88aa)))) (q (q (q (w 0xa3c16b82649127 0x1cc14748e58516 0x24b63608c36922f 0x251e48e8c1f1131) (w 0xa324b0c64d1319 0x24424c2c28b1d32 0xb04147498f94c6 0x1adc2e6836e9327)) (q (w 0x2e2618c865493a7 0xa9e1d882a70ed1 0x298a1d8c5cd0d69 0x1b041ff47698232) (w 0x316618a8c589a13 0x1782707ce3d0e75 0x19b45694e3d84f2 0xf5410f82b695a7))) (q (q (w 0x6c1bb837907a2 0x326600c8c989d2f 0x8e00c8023051d 0xd6274cc20d1a11) (w 0x179274fc227073a 0xf1c35c4eb18c7e 0x3be630f85c69def 0x210a781c0b700bd)) (q (w 0x1ae2783c84114c6 0xc1439d4f0f8702 0xe541f44f3b861a 0x115439582649e7b) (w 0x2d279fc423084e 0xd844774f4185ca 0x1af435f89249e87 0x89c1d483589e8b))))) (q (q (q (q (w 0x10a4034844a9e8f 0x3d2e12b85d49e93 0x3d364878afb11ed 0x1e7a04bc0970359) (w 0x19d42e0415782ae 0x3d462f385c09e9f 0x3d427a9c1a907d1 0x279c4808f518b66)) (q (w 0xada7aac8f911f6 0x6c40142b78036 0x27b600d89ec9007 0x2aba3f7c01b0fdd) (w 0x6c5dd4aaf8036 0x2f1e00d8bc69777 0x2f0252bc01b14ad 0x6c60d4bc18036))) (q (q (w 0x2600d80089837 0x25225e9c01b17a5 0x6c52849498036 0x30e600d8c3894a3) (w 0x4a007c01b001d 0x6c68140138036 0x32ee00d8cba9a07 0x365269cc01b1a71)) (q (w 0x6c5244d958036 0x372e00d8dca9493 0x289a72dc01b1cb5 0x6c2b14a278036) (w 0x3ad600d8eb48ac7 0x3b7a36ac01b0da9 0x6c57e4edf8036 0x2bf60a6879e8037)))) (q (q (q (w 0xb340558c390da9 0x72c1b1818d0066 0x20e26f6cd3b1bda 0x27de4fb884d03fe) (w 0x1f7a7abc6c3178d 0x5841b94f598012 0x3d76531890e9eb7 0x1cfa7afc3150ca9)) (q (w 0x4c3d94f61877a 0x7d44494f638012 0xcac31f8bc29127 0x18ac70f4bc384ea) (w 0x4c00787b89ecb 0x7cc40a4f678012 0x1422648cc9103f6 0x3c7ac45098842))) (q (q (w 0x185c2e14f598026 0x4c3cb4f698472 0x11d43264f6b8012 0x392434c8e809edb) (w 0xc845c68a2714a2 0x289a515cd091456 0x34261ff83f907a2 0xea740ccbd04bd)) (q (w 0x17a470c4f6f8132 0xe4c1ce873e9c33 0x3dce1d388609ee3 0x20527bac15b0f35) (w 0x205a7bbc1ef03ee 0x205e7bb885d0402 0x36a7bbc23d1c31 0xcc415b4f79817a)))))))))) (q (q (q (q (q (q (w 0x63415b4f7b864a 0x72c0e2809d1efb 0x3e060ff88829eff 0x3e0e1ee83db056d) (w 0x234c430876911a1 0x9a4061805e9f0b 0x3e2676e86ae9f0f 0x24727c5c3510fbd)) (q (w 0x3c7b5415782ae 0x3d8e0078f629ed7 0x194a7c6c3d1056d 0xd2471a462f8c5e) (w 0x2f665ec82b69f1f 0x3e4671a867d10d1 0x28aa7c0cf81121d 0x87457d4a2b8d82))) (q (q (w 0x5840ad879c9f27 0x3d6e1368f5a9f2b 0x34227cbc0610531 0x27b27ccc6c103fe) (w 0xf547c64f9b865a 0x28ae69d8a2a9f1b 0xa6415085ed0499 0x56c0b087c89f3b)) (q (w 0x3e8631986b69f3f 0x3e8e57d82351f05 0x3b227d2c3dd14c1 0x3b263488e551752) (w 0x3e9e2c185871eb1 0x3ea635e84d30b61 0x2bc67c18af1056d 0x3e0a7d5c6330c9d)))) (q (q (q (w 0x19d433e837d1f12 0x2ea41ee8dd69f13 0x3e426ebc8690bba 0x184c7a74f918bd6) (w 0x111a7a7cd890bda 0x34e41fd4fad88de 0x5840ad89529f5f 0x206640c85e09f63)) (q (w 0x194a7d9cba90bb9 0x4f436c4fb59612 0x3ee64078b949f6f 0x3a2a7ddcefd0541) (w 0x2c7a7dec7ad0fa2 0x5444a94fbf8472 0x18fc2ee414d829a 0x135426d881a9f83))) (q (q (w 0x1b863708dcc9f87 0x206a6eccdd9112d 0x161c7d44fc58b0e 0x3f1e32086669f53) (w 0x141a7e4c5711b25 0x4fc7e5c5711baa 0x3f3e02889529f9b 0x3712652c07d1949)) (q (w 0x36227e8c4a10846 0x17b42e14fd38d7a 0x187c15b4fd58c26 0x2fa458f82b69faf) (w 0xa7c15182eb1c92 0x3f6e10283f49fb3 0x17727eec7770fd9 0x3f627efc6b70c52))))) (q (q (q (q (w 0xada7ecc23d14d6 0xd741b1834b046a 0x32961978ca49fc3 0x36fa789c60b1e25) (w 0x3f741f64fe38602 0x3f960c7881a9fbb 0xc6458acb1502ed 0xc241f64fe780ea)) (q (w 0x31b663681769fd3 0x10327f5c78f0899 0x3f647ea808500fe 0x3fb611e84e70bda) (w 0x3eea456c8ad1d25 0xd3c4e584ad1ef6 0x38d61378e351f22 0x3eaa749c07f0f41))) (q (q (w 0x19c0ba4f918612 0x30d661a85dc9f57 0x139257ec15115f9 0x103c6c64fbb8c52) (w 0x3b5e2148ed69b1b 0x17427f7c66f0b89 0x3ef44cf45d19b92 0x3ef65d284089b93)) (q (w 0x1e7a4dac9b50a0d 0x37127f8c15b02c2 0x16826e2c4271b86 0x134c40d4ff3899e) (w 0x1d418c8f269feb 0x3fe61ee837c9fef 0xff27fdcbf91235 0x12741f443fd85f2)))) (q (q (q (w 0x3ff60a78378893b 0x3eea0e1c18f0385 0x9bc2f74fbb8842 0x400618c83ec9fff) (w 0xada801c7e70ca9 0x4002802c32f0646 0x1b2a800c4cf141e 0x15c44b950078c92)) (q (w 0x225a804c9310d82 0x10f42f2500b8b02 0x3d861db8f60a01b 0x3b92807c32114a1) (w 0x404e44b90118b02 0x19f41a78fc1056d 0x40563488f8306fa 0xfda80bc2c1054d))) (q (q (w 0x132c22650199f1a 0x301618c8c04a037 0x167a80ec13902e5 0x231a584c64d1612) (w 0xfe280fc21d1faa 0x3e6e0ff83ff1f36 0x10f2176c2ed14a1 0x1dc5f6502180ae)) (q (w 0x408e2658bf497db 0x16a65e985a9186d 0xde2812c7e71da1 0x2e3c283502781de) (w 0x33be6778174971f 0x36ce1ba8aed1b65 0x332a772c5731dc9 0x190c15b44bf897e)))))) (q (q (w 0x2f565ea82b6a053 0x1aac1fb861b13d9 0x40b60ff887ea057 0x2902817c0c3056d) (w 0x1642f050318c66 0x40ce4f0884280b3 0xa8281ac9e1121d 0xa6a535ca6b144e)) (w 0x8f47df8a270036 0x25ca81bc5b31c92 0xbc446250398cbe 0x2077))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,1040433780048076967),(17,1333091880732368901),(20,515044718053547161499015979150),(28,4706083583113257583045430704406660),(34,10551960982613777399815),(44,74357498236005667501695111),(71,92369178460297),(72,131956429430928),(75,47193029724323313617874886896212115460),(89,67962582286406772106685809587392741382),(101,2251609936497483573855380341899308),(108,126457663250599),(165,8412530502476195242009),(166,716156463525953656),(170,18777597050402363529304283675741339692),(171,76167972019532010070442038),(172,66524816064560),(181,7896021713497137275014),(189,1008912431551160473),(190,188022327074841),(193,2150128559605231334346751075393563),(202,9224227823600260079763),(209,119860592836685),(210,2398355985746165415956),(225,66499000473372251483439244),(236,8228238736214193242252),(237,67405731727066671241920652),(239,3456759802112935745219127549122165059881156612),(267,20871757886),(268,1697879602057478152),(269,193520556802065),(280,2150175605558518084890695901233196),(281,10773348927599370608644),(291,810742502202318980),(292,1026915284316102788),(293,1026919682362613892),(294,1026919682631049348),(303,108209708004933900502892550),(304,10847144907794660253702),(305,10847144912192706764806),(306,10847144912193109417990),(317,819750800968704134),(318,1035923583082487942),(319,1035927981531652230),(322,120960708673605),(330,391848905400516633),(339,307041168638452088749129302044),(342,544992184123187241),(344,1139540463197888669),(346,8117454689530262225029),(347,102266259734690),(368,170427993677839),(372,126941269622481847775969294),(374,9445872497404113461410),(391,119989097627488584571437060),(416,210014103412795),(417,11806208970290171781141),(419,66528037576798),(441,104465886920854),(445,2892057),(449,13024392226159095652360),(451,1878035133500973082),(452,66527366463575),(454,1108009767241474203),(456,124807321968794),(472,1720431688813174823),(473,307041168527758110209454997532),(476,1026940575633997924),(484,210013029621791),(499,292766964819296278),(504,3800466176181140906009),(510,9445602257236141539471),(512,80273342496835),(513,8120721449),(515,887298196832829572),(516,896305396087570564),(517,950348591616016516),(518,124804368744580),(523,1459221259950268420),(527,125358017388676),(536,12027736550504854511622),(541,126458200178887),(542,117661570228358),(543,126457663250566),(554,15053020595190753755202),(556,923326993851793540),(558,196819494101039),(559,932334193106534532),(561,13577312588992682000429),(562,986377388634980484),(563,1585329197751713884),(564,119860593524899),(572,129661279064764051601522700),(577,140754468577477),(579,8412706204990445977757),(589,74357129229057799958372487),(590,2398355985746165399560),(591,1612482187558133839),(592,227056735150159),(595,9445818463007429746864),(607,11327897825714056946699801665292157669775748677636),(626,1071984270166769830),(627,1031423831812808851),(644,188029843726358),(646,3468379737509561810964),(660,1139532215585316984),(684,77380144799411770892746909),(689,9335115471767049961634),(694,1585320401323122719),(699,1585320400517718047),(702,1540281106178498585),(712,5192853998051469872759626200776862),(718,1585329197751697495),(724,633901773084934039686385828002),(730,15436906723),(744,60480052248614),(751,100617462063273),(753,14942159953224739758086),(763,227055661408278),(766,6004202366610951594332700509806628),(767,18610530701354691351287750754771795977),(768,262474118076930293647676858374),(769,262463238002884740209226858500),(776,13429788191944442740780),(786,1080994217999302828),(787,1135039063399170220),(791,13577312601638340788271),(797,13503521126143398363182),(802,131957436039342),(803,131407076245678),(805,3800344553700622368776),(808,15680241429891399680048),(814,188022327271455),(815,62129319977047),(816,123615875086332472095555588),(846,138555311210682),(870,1751936540138848260),(871,436879402975092761),(872,1769950938648330244),(873,1914056232663285768),(874,7121235940555177058457),(875,1751958533056086060),(876,1823994134176776196),(877,1842008532686258180),(878,99516138307731),(879,23019110462),(880,3800421130838347137049),(881,31133418915278655752429609),(882,3547445),(883,227052842434582),(884,3318029),(886,3318031),(887,247718872306884616),(889,3547409),(891,3252501),(892,1153027619291398207),(893,227055459901495),(896,3449113),(898,3514649),(899,3547417),(900,3318043),(901,3350811),(903,3416349),(905,3514653),(906,3547421),(907,66498852615657145986392072),(908,423372451913875478),(909,3547423),(911,188022998622230),(913,3350821),(915,3252519),(917,3350823),(919,3449129),(920,3481897),(922,3547433),(923,1769972931565568044),(924,128452426897000134244352014),(925,1783483730447679532),(926,14352044320389790793794),(927,1819512527466643500),(928,1842030525603495980),(929,14499618272979467206722),(930,12876304794493026664514),(933,18610368442077862137924355328336510980),(935,11252991316006586122306),(937,2531609),(938,3449141),(941,2150190453584585897409895756611588),(942,2548009),(943,3449143),(946,3547447),(947,14942340130748496445506),(948,100617461932185),(949,4058720593213074628633),(955,3547457),(956,3252549),(958,3252551),(959,3318085),(961,14462706768234515324934),(962,3318087),(963,3318109),(966,3023177),(967,3481929),(968,197367706468360),(970,80273342496875),(971,756685010740740136),(972,14610298737421724516418),(973,1026900988382969956),(974,864771401797632064),(975,1134987379439861884),(976,1080944183911415920),(977,963850593599782998),(978,2271892347914856037619194541916176),(980,227055460081734),(981,3449175),(983,23019241566),(985,819735405523927094),(987,2515281262251981717995589676318748),(988,1035908187637710950),(990,684627416702812184),(995,194070111068215),(996,1008886589873487968),(998,9445818439365110784145),(999,3449191),(1000,3481959),(1003,307042076661112988414421516332),(1007,810728206269186100),(1011,3481969),(1012,657604719426961424),(1015,1040435979809554582),(1017,3449209),(1018,810734800721338420),(1022,557135889458790364289495687303),(1023,7268746835602909044870),(1024,3416445),(1025,4422080338314117699579800034803847),(1027,1724940787072729168),(1028,7084373967159050666048),(1035,725163654659670032),(1036,74357498236005668575559814),(1037,119860593524856),(1042,824242854582845560),(1047,8276168936519639868079556853768251),(1053,1657456062096048208),(1059,548888),(1060,1396163717603188767),(1066,1002816059063685925770140729350),(1071,8560329705973257527462),(1076,8560329705973257527465),(1081,1477224662806372377),(1085,4990047236500344315675665480597638),(1091,711649014467035166),(1097,626466576951970530033415725204),(1101,138554573168781),(1103,1139543210634780829),(1105,72544293960510360868069524),(1107,138003474841748),(1109,1396149423549374502),(1110,463918594536169494),(1111,210560637919254),(1112,170427993546774),(1115,62870599741582824055120008),(1117,175926223011871),(1119,262463237744553761983627837444),(1120,125906229469332),(1121,423386198426705951),(1122,8781695141208258961583),(1124,9224227823600595624093),(1126,193528073035870),(1132,1080990366486618164),(1138,732949363068065805943653335046),(1145,99517749076101),(1151,1819512527936544812),(1156,1491011),(1157,138553766936697),(1163,10920688686960572833809),(1167,1157493281471881280),(1168,16913301625),(1174,76472970819353782246613160),(1179,125356406153316),(1181,15302295673),(1183,1337631218984419376),(1185,227053312335894),(1186,1585320401323089951),(1187,76169447826614099730939934),(1188,9445602261083559821457),(1189,193528878342238),(1190,193529012559952),(1191,120960373129285),(1193,80273342496888),(1195,968361341193584760),(1200,13577884562641187070032),(1207,122105677222655503525879852),(1213,15089828501747556081668),(1218,732948758531360015135107252228),(1223,1026920230775717942),(1225,10920747237604623458312),(1227,2941049),(1231,188023401332823),(1232,76473782525577637195653173),(1233,3579091739243838603272),(1234,1107989974220185750),(1235,210013029589023),(1236,16912416869),(1237,3468379737509561810952),(1238,3579060201952221798408),(1239,108313439240333),(1240,12618009843414641926169),(1241,3383639),(1242,180875971715094),(1243,463922444504449046),(1244,3800452665381587591190),(1245,3383607),(1246,154485074944022),(1247,154485544902678),(1248,279253415144636436),(1249,210013230915615),(1250,1062977070778040357),(1251,170427993677865),(1252,421967749281312230811706925688909971111940),(1253,1071984270166614182),(1254,1261055728110739476),(1255,210014305050686),(1256,14094443002827449352254),(1257,115463853218432584549589014),(1258,154487692648470),(1259,423386195406536712),(1260,423386197889835039),(1261,3383679),(1262,207262103035942),(1263,51682885484566),(1264,5838921759),(1265,981885336094474395),(1266,194071185047614),(1267,8744567407048492089396),(1268,1153060609405583580),(1269,9297884160865784561694),(1270,869299742987010207),(1271,29319845686868234897358860),(1272,3137913),(1273,725145517147291678),(1274,2271904730338006202848682145497134),(1275,869283245211238424),(1276,125359358943328),(1277,53332622934078),(1278,210562987049040),(1279,8120942654),(1280,51681409089596),(1281,226505905651792),(1282,4058747618660606066710),(1283,9335137996365948010692),(1284,436900847076171846),(1285,3514721),(1286,2892097),(1287,176478126587984),(1288,968378385771675798),(1289,18858360894),(1290,53331683164191),(1291,3579091732649453518896),(1292,9076622340864583655447),(1293,210013029670967),(1294,47833118277663),(1295,35738154885158),(1296,35737819283494),(1297,57429843203460139597349006),(1298,16577372308),(1299,869296994543542434),(1300,175926222970928),(1301,9335065917328211648672),(1302,4169428067157797052441),(1303,792355980832859738610583740464),(1304,9445872502353861976212),(1305,77380587593332631719485609),(1306,4169459615997910106160),(1307,84122639728692),(1308,1153060609002873052),(1309,140754468831411),(1310,423386197419933718),(1311,1080948033208582196),(1312,262470492037476332793191841836),(1313,968374537145360519),(1314,12147990675),(1315,1482899),(1316,7121298998646541639825),(1317,188029843783767),(1318,869295344739147911),(1319,1107989974219931795),(1320,9445872497403173912738),(1321,3579091732649453535280),(1322,1720437186975481918),(1323,105015844151461),(1324,3416373),(1325,1153060609002799309),(1326,1153060609002676381),(1327,15301845112),(1328,855784546259771542),(1329,12282405012),(1330,12282405021),(1331,495447640419844144),(1332,51681409089584),(1333,8560158547195238596744),(1334,140754468700269),(1335,66524816064572),(1336,3383655),(1337,9335052421375286984858),(1338,508963387104280624),(1339,227055460081686),(1340,194070111248406),(1341,53332153073686),(1342,968374537145335958),(1343,175926223011895),(1344,170428664832038),(1345,227053513662502),(1346,106114617499808),(1347,2629929),(1348,1008928926440472731),(1349,554661822473859659052858130574),(1350,1396163717603188761),(1351,9076816018191838306482),(1352,188022998622278),(1353,1040432131183337631),(1354,3137879),(1355,62129319952471),(1356,175926222913567),(1357,3449161),(1358,3579091739247529984008),(1359,436899746759098376),(1360,436900846270726152),(1361,188026622558295),(1362,51681207705638),(1363,5829855722268025618455),(1364,83572547723273),(1365,125906363785389),(1366,226506979418206),(1367,76171182117838041390874820),(1368,4990067043843388858169645962961063),(1369,7047444454062500708488),(1370,170427993546777),(1371,423386199097917508),(1372,10920783262552881692677),(1373,100617461989524),(1374,8560081976655388745861),(1375,1139531116677685405),(1376,9335160511064274591891),(1377,1004420928095117432),(1378,23690199102),(1379,53331683188767),(1380,9224412492627606724791),(1381,15302656096),(1382,3514711),(1383,9335097462319832539309),(1384,25637150814),(1385,14094442976437827977310),(1386,12148162693),(1387,193521630584926),(1388,194068164886588),(1389,3579091739246523301948),(1390,193521630584924),(1391,3514697),(1392,2695465),(1393,4169401060401426366472),(1394,1153027619291390109),(1395,153941761531912),(1396,1585329197751713809),(1397,1787965337157812228),(1398,140750441799847),(1399,1153027619224346784),(1400,4503148070659668846165739286274198),(1401,1261030437330010129),(1402,117658348167263),(1403,945820043848148902110520942636),(1404,8892402629997260054577),(1405,12282405028),(1406,9297875169613139968124),(1407,4169401048307872243732),(1408,12101573072442370629657),(1409,436899746759081992),(1410,1477242806694625348),(1411,1477219165248233497),(1412,4169459615997507649616),(1413,75566055071195379098968221),(1414,756695457309204614),(1415,2951794317512816099336),(1416,180871340654600),(1417,8117288054694178070661),(1418,2398355979149095649288),(1419,92368640614409),(1420,154487894016080),(1421,3579082725447514095624),(1422,981897982156210240),(1423,9335097462319832473764),(1424,93695551328666361425813529),(1425,2287643984011888607240),(1426,869295345208918175),(1427,391851654179504150),(1428,163279154626568),(1429,56829324605287432133439569433671221335),(1430,1261038134985170951),(1431,26296534932597334048186376),(1432,2398355979149095649300),(1433,563003285842878534),(1434,8855256872091256037399),(1435,6715326459403781218327),(1436,153933305774085),(1437,12987016795678822875185),(1438,194065480204296),(1439,1044961022799282309),(1440,176473294159880),(1441,2398346971949840908296),(1442,153934379556886),(1443,226502146990102),(1444,226505905635415),(1445,1261037034399662085),(1446,10920927384338228887577),(1447,8117288055794293702803),(1448,62870636653085369849487502),(1449,3579091736498750930966),(1450,180871340670984),(1451,72845455256526777146785932),(1452,67102504256071074493677710),(1453,53330676514847),(1454,963862685744357416),(1455,1126035161940942995),(1456,63475173286816934754680979),(1457,100615985537171),(1458,824246153520529555),(1459,8855139752659871146012),(1460,176478126571600),(1461,594278926303732231058777817224),(1462,9076870067985174544455),(1463,72845455238512379174199438),(1464,8117553768722198667412),(1465,188026622500934),(1466,1441187618913329169),(1467,508966137829384233),(1468,8264789916147530276873),(1469,1661854653530554376),(1470,1441220604597764125),(1471,210012559908895),(1472,9445818464106941358256),(1473,163279154610184),(1474,216195324652494868),(1475,1333091880732508185),(1476,13577312604387119996945),(1477,1540287703248265241),(1478,1153060604975915181),(1479,3468379712770348843016),(1480,1477242804882251784),(1481,62870636662092569238446216),(1482,210014305050718),(1483,4169459608299785142320),(1484,197369921331294),(1485,1396163716931960863),(1486,968374535333118072),(1487,2941257),(1488,14610330274165867102252),(1489,125356876406952),(1490,1107994922022486151),(1491,25637544030),(1492,131957435981998),(1493,8117346605888185802900),(1494,33551491928950896100589612),(1495,1333140808999944228),(1496,508966136084504593),(1497,1855545176266244144),(1498,210012559826975),(1499,196820165517382),(1500,1657386792527913008),(1501,9445818439363231744159),(1502,1135024764445753439),(1503,423374103261962269),(1504,1153027618351866001),(1505,8892371075658985758865),(1506,1153060607593193620),(1507,9445818439364641046688),(1508,1085494515534733448),(1509,544983388365709337),(1510,196825936879654),(1511,66526762426390),(1512,139104999973057),(1513,633901773084789917900367741088),(1514,619027450186946443479996424349),(1515,47833118138393),(1516,544746211905130189792035971220),(1517,105014636109975),(1518,1153060609606951141),(1519,1080981565830127687),(1520,74357498236005668643004591),(1521,9076843046387410083975),(1522,77380587377131808972079252),(1523,8560320698771720708229),(1524,15235195044),(1525,180333128056840),(1526,1477242804748230673),(1527,124806717800596),(1528,1067447680156934276),(1529,8892371100950437871782),(1530,1477224662806372369),(1531,1612349146651090982),(1532,86869472370743),(1533,67102393539577835217404049),(1534,1031423832416747653),(1535,1108016912255041711),(1536,1107986125795221654),(1537,140754468921580),(1538,4169428079253095849992),(1539,1040435979809628310),(1540,963870386419851397),(1541,100615380787239),(1542,1080943079768596521),(1543,8191178623676855869590),(1544,8117310574342186369157),(1545,196819494297638),(1546,1153060607593128101),(1547,8855121781692070961176),(1548,68916889100670197430460564),(1549,77379554359460933129224351),(1550,9076870068535266418886),(1551,869295344537821334),(1552,207262304419888),(1553,9297978755151536250903),(1554,1130533264211607716),(1555,77380587570812985120686244),(1556,8486322015906839584791),(1557,125355601207437),(1558,99517748977817),(1559,1477242806694608904),(1560,1080994217999302821),(1561,9445872512250809188533),(1562,7464535870769364074423167623200816),(1563,9445872501804106162344),(1564,869296994543485073),(1565,14647012062339038109700),(1566,106114684551231),(1567,1612349146650828841),(1568,1612350795918270505),(1569,210013231210558),(1570,123314603042287727034376258),(1571,139104060407987),(1572,869283249304879120),(1573,10920936392636995239944),(1574,16913301624),(1575,25635987503),(1576,1261023840260128773),(1577,170980568129567),(1578,279253415144636424),(1579,1441214007528095785),(1580,1657386792460492841),(1581,77380587593332632860598448),(1582,7932901679850289528979),(1583,968373436358566035),(1584,8412584580857035210768),(1585,4169428084750654341168),(1586,2292152469761101051449611259158536),(1587,212945636025492529259076435972),(1588,227056064061462),(1589,210013029539887),(1590,360325355262885896),(1591,1396149973036507155),(1592,968380035039142047),(1593,7932969245937045520414),(1594,3088681),(1595,193520556793885),(1596,62870636594536924620849285),(1597,74357719596934553157623974),(1598,140754468700347),(1599,63472786966907651102848931733105393708),(1600,153941627314184),(1601,8412530531066719535204),(1602,175930249584699),(1603,1400671166997651487),(1604,887303695062114436),(1605,1657454962584436816),(1606,125356540370998),(1607,1261038134314082312),(1608,725166955476254736),(1609,125357211459648),(1610,1477236207812411397),(1611,193520556802079),(1612,1333088032240345093),(1613,130307430326437),(1614,1720435537305067551),(1615,1139532216391024760),(1616,125358687854678),(1617,5111763974927156791759565879345288),(1618,52292277418492987725455495),(1619,1153060609002873019),(1620,123314344765348847867699266),(1621,2398355975300804935697),(1622,77380144848956864486310063),(1623,277330607695589446404865884176),(1624,170428262178854),(1625,14905446628855839596585),(1626,180333127974920),(1627,9298127387684947132540),(1628,1396146124343336982),(1629,1026940575633998021),(1630,196819493773319),(1631,13209309965286008930351),(1632,153934379556884),(1633,2302073),(1634,8892393620595224207441),(1635,119687567288490562035482690),(1636,9482446177196128600118),(1637,168797668150216573936684183442075429158916),(1638,9445872497403442266260),(1639,25636462686),(1640,210013029670971),(1641,66522131382280),(1642,120960709066900),(1643,1477224662940590105),(1644,1720568578212347983),(1645,210030344020047),(1646,12148048029),(1647,19949194611138482535448580),(1648,108312969494662),(1649,1477234008655077393),(1650,2433145),(1651,968378385771700374),(1652,9297974246605583335548),(1653,66522131382292),(1654,544961945942654993),(1655,14508622630532926236950536),(1656,1771072098453726330888),(1657,3088713),(1658,120960708026389),(1659,74357461157846294518218887),(1660,65893578449967793822720146),(1661,990910128676315293),(1662,66524816048176),(1663,74356870862035935812698271),(1664,210013231112254),(1665,40047476325349842108685269237264162951),(1666,72845418376549429549342860),(1667,8892371093253319286929),(1668,9445602261084029599904),(1669,15053047628335000698926),(1670,74357830281905344559374511),(1671,981902380337037398),(1672,1153027619761291439),(1673,1153027619761291423),(1674,436900846270709768),(1675,238052656554043),(1676,2398355979150169522184),(1677,702630269400129597),(1678,170428664832022),(1679,238048629997628),(1680,1333157301674344456),(1681,227053513662486),(1682,154485746229270),(1683,14942340134597927993410),(1684,14610298741271156064322),(1685,238048428613670),(1686,27716862014),(1687,163281839251494),(1688,170981440864318),(1689,3579091739246523285552),(1690,1080987069898653895),(1691,1585335794821480477),(1692,1085473625552068770),(1693,1482915),(1694,9076798001593969721415),(1695,9076798001593969074199),(1696,3579091732646768836616),(1697,99515802632220),(1698,7932915186250788618268),(1699,1080983771162443888),(1700,238047958655001),(1701,896315842521899142),(1702,609136625549358428175966994566),(1703,495449289687171103),(1704,3800322043399738040328),(1705,2941209),(1706,8117490718327281189009),(1707,72845455265533977341075596),(1708,12148162717),(1709,53198639737299335484866695),(1710,995403831692378276),(1711,53332488470559),(1712,7895918079571503816727),(1713,1400642026651025416),(1714,1585447395251576900),(1715,153933305790471),(1716,14647174186978827886598),(1717,1396151622303997977),(1718,130307430326404),(1719,8560081976655523119113),(1720,1396172513696210991),(1721,421967749342159459622661945971799740268548),(1722,196819494248527),(1723,7674638256168252850309),(1724,1441187618913361937),(1725,207264452165712),(1726,193520556818449),(1727,727939573918184966781059522583),(1728,100616454529047),(1729,104465885880343),(1730,76472859994752709356159124),(1731,9335178533710866424028),(1732,9445872513900143747292),(1733,1589832798251614288),(1734,1044961018638082117),(1735,3800466180030908203016),(1736,58337718276893112024162344),(1737,436900847076171798),(1738,9335137974922383736992),(1739,4169459609949858037808),(1740,138553498476640),(1741,1107989974220185766),(1742,1139548160047939757),(1743,1139548159443607725),(1744,120960977502356),(1745,98967321780264),(1746,8892375604550803300525),(1747,1585320400987488287),(1748,1062977070912282788),(1749,5903665252851260727429),(1750,6752265023136403062824),(1751,815243901531111464),(1752,1540287703718486038),(1753,633899657538392573542959300776),(1754,609123930057148854216512536616),(1755,121502545199166),(1756,1860038328989442073),(1757,56826646987983072070380302455355416580),(1758,4503234732205480656826965045690510),(1759,4169428079251955064849),(1760,1477242804748099601),(1761,227054990180374),(1762,463918595743858696),(1763,140754468831457),(1764,60480052510807),(1765,9335065917328345809041),(1766,1540278906014588953),(1767,990907378890342534),(1768,1261037034668236822),(1769,1441187618577842207),(1770,1544788004341030967),(1771,2743318369043808421330821929487246284421324950),(1772,5829711612579991445559),(1773,128108541542441),(1774,68009715161149554038136982),(1775,1441187618577883165),(1776,3448953),(1777,76473450434700800018350225),(1778,74357129229057803783684231),(1779,66525151657992),(1780,8744788136213368578196),(1781,77380587539285588034494612),(1782,4462635250676745166844456753897620),(1783,139105000063133),(1784,1697904892972556313),(1785,15053034108739421585474),(1786,391851652166107156),(1787,3579091739246523244575),(1788,292768064666525718),(1789,1441187619047546897),(1790,3468280650071825137689),(1791,140754468380829),(1792,74357461301979076927676551),(1793,9335137996365948010660),(1794,153933305790481),(1795,1720428389808480311),(1796,8191075032088661450767),(1797,1139548704904274066),(1798,633901773527669423096294776980),(1799,262474118076966323544475885574),(1800,3137657),(1801,8302025731200729170068),(1802,1441187618913443871),(1803,77380144848956864553558185),(1804,1040457421158686884),(1805,1139548159779504321),(1806,2695489),(1807,13577312605486631624745),(1808,210014103412791),(1809,495449291633590334),(1810,117661570228375),(1811,72845344589573134576918664),(1812,66524816048183),(1813,1031424932129702021),(1814,1031424932129742981),(1815,9445746397716004733009),(1816,1139543212245655772),(1817,7932955736241568268438),(1818,596757225156450573984237633686),(1819,99517749035161),(1820,12282405017),(1821,10920936384940078211079),(1822,74357498236005667501957255),(1823,125906363785385),(1824,991299),(1825,15089914069593136472110),(1826,1031424932129874068),(1827,131957436039345),(1828,125906632220841),(1829,140754468692125),(1830,1040435979809603750),(1831,1044931881915957381),(1832,262470492037476332793527459884),(1833,71335183677961894102401192),(1834,1040457421293019305),(1835,1139543212715376833),(1836,981897982155882520),(1837,626473226191728016115014844575),(1838,1396163717401862169),(1839,1860034479021023257),(1840,792726454291046533),(1841,8560068465856640852101),(1842,8449626711987856973988),(1843,170981642264638),(1844,227054990139423),(1845,176477455261727),(1846,227056064118871),(1847,3800466176179328770070),(1848,3800466176179530096665),(1849,508960090381402120),(1850,180333933281288),(1851,12148162713),(1852,1540278906014343187),(1853,210014103674967),(1854,170981440938022),(1855,116010624778388),(1856,108209708004933900502892567),(1857,2547833),(1858,1540287703248216083),(1859,423386195406536724),(1860,1612345294736187430),(1861,196819964190807),(1862,10330568524683177787400),(1863,1153060609002799277),(1864,1540282755445891091),(1865,72541784865505680842326128),(1866,1657386792661942317),(1867,9076667379610442629270),(1868,1139534413736312985),(1869,16913301628),(1870,227056735281246),(1871,11363487112520941248532),(1872,10920711208807335788549),(1873,1139548160517742749),(1874,1657386790648406055),(1875,2398355979150169522201),(1876,61147003104704680988997221355635703874),(1877,125354124558468),(1878,508963389252026448),(1879,210014103625815),(1880,74357830277398994273820838),(1881,262472003526792244406432153644),(1882,1013429776952729733),(1883,124809335308436),(1884,1261055726500126728),(1885,193520556818509),(1886,10268639318),(1887,8053768216),(1888,252559716987521837668862312452),(1889,10551960982613777358867),(1890,56826768724532771194585045016168775684),(1891,1540282755445940231),(1892,8855477612800871088297),(1893,1134986279256858705),(1894,8892402627796626940069),(1895,4169459609949992108080),(1896,1657386792662081584),(1897,1720435537305329726),(1898,1008926177124515936),(1899,2150158273491163044394182490865668),(1900,122113314174702019414515753),(1901,1153060608667254963),(1902,8744747577974843482260),(1903,71939646596761015184359593),(1904,9445800424966601416864),(1905,22951944271),(1906,436896994691325972),(1907,74357498236005668642668679),(1908,8560329705974398263431),(1909,119687567288493311217205314),(1910,13503521126143398363185),(1911,990907379897245829),(1912,9076870067985173766183),(1913,74357719596934552016576681),(1914,3468379737509964488712),(1915,210013029621815),(1916,9335083949869669654692),(1917,1071983720276615337),(1918,117661570228361),(1919,9076870068535266394247),(1920,1697913688730034217),(1921,59847953106111429574983815),(1922,2535563670948496279326200072478766),(1923,684628510845075480),(1924,196820165517399),(1925,1477237308465479748),(1926,20856405592772658254225414),(1927,210013029638203),(1928,16577372324),(1929,2535581007852476998544656895000622),(1930,1333091880732491801),(1931,10920936392637465042952),(1932,60480052535383),(1933,1071984270166507591),(1934,8191210140627843072027),(1935,1540282755446136851),(1936,62870046285209169761992837),(1937,508963389251911711),(1938,2292182188181463838263381710028846),(1939,2398346971949840891912),(1940,126457663250575),(1941,14647012062339038109705),(1942,2150098843603716468584700197396484),(1943,210019539492955),(1944,210013633912911),(1945,188023401308247),(1946,10920927390935567114248),(1947,1612345297286275079),(1948,1585447395251560456),(1949,14610330271413866733609),(1950,1441187619047694365),(1951,17614096576439003012277370320161398790),(1952,9961593115210722435078),(1953,7084351455208025882676),(1954,1157564208629153856),(1955,11363433064927097757716),(1956,1477228511097069575),(1957,13208364209364596613161),(1958,1008896482927362100),(1959,77380587593330983257538729),(1960,1085497268072390852),(1961,11806335077677747380245),(1962,59244006547491298290204724),(1963,8892344059559316570272),(1964,981897982156111924),(1965,855784545857036423),(1966,1008905832266203190),(1967,13577312604387119996969),(1968,14905446628856175190060),(1969,981897982156128310),(1970,13577312601638340927529),(1971,1035947774888738918),(1972,8892375604550803234985),(1973,981897982156013608),(1974,13577312605486631723077),(1975,59243416400319521383055493),(1976,14905446628856040955950),(1977,6198808639032118452264),(1978,68915523942520203527618660),(1979,1040457421158785193),(1980,53199193144132843315757192),(1981,1085469776657326242),(1982,6420241645857945133211),(1983,544746211536186300568700092561),(1984,7121262956101197283358),(1985,860288145685758111),(1986,6198795089199700967452),(1987,59848285192545700758487175),(1988,2821379143184480994498338360671455288979800212),(1989,6752319077325906935860),(1990,869299743725289634),(1991,1040432131384615062),(1992,1657386792527601711),(1993,12282405027),(1994,7084373970457585549376),(1995,792726454291169289),(1996,76472859994753809337565343),(1997,9445746381769663594655),(1998,596741507091464576815783280772),(1999,8264965591174996852832),(2000,210014304714799),(2001,7047480494406002557087),(2002,824254950418931862),(2003,8302039248048468779060),(2004,76473450434699699634307231),(2005,1261021641035644935),(2006,1477231810236170308),(2007,77380144655278989355794592),(2008,824246153117728888),(2009,609139043437913678974176051366),(2010,1589832798251384880),(2011,122406949266701350246432772),(2012,235303072489566),(2013,1044962118283944007),(2014,74356280534697629862477956),(2015,9335097462319832473769),(2016,74357830281905344559308966),(2017,1013429776952729720),(2018,8302039255746660786296),(2019,77380144848943670346776751),(2020,53332488675350),(2021,436896996973273110),(2022,436896996973273113),(2023,752181411314696312),(2024,508954592018030600),(2025,9335178533710396661980),(2026,9335137994716478775460),(2027,9335119980315284979874),(2028,9335097462316812542088),(2029,869299193499590801),(2030,202864257908784),(2031,115461492616243473594761278),(2032,815247201408401556),(2033,6530656365481761644561),(2034,7600977380114030616696),(2035,4169256928720676110353),(2036,1441214007528112175),(2037,233651590184968),(2038,9335137994713458876569),(2039,1112516666678870180),(2040,9297983259302731743356),(2041,1585329197751697425),(2042,8892344073304957091960),(2043,4169256927621164466193),(2044,74355690216367624021074070),(2045,100066162311255),(2046,9076622340864584392851),(2047,8855486619450369974439),(2048,4169401061503622692881),(2049,1914091971287842864),(2050,837766848812695697),(2051,141302278127729),(2052,9482765930569507987520),(2053,86869472436311),(2054,609138438938087858917432672390),(2055,77380587498735596987556002),(2056,47830836387860),(2057,711634717660880916),(2058,4888635188480499354405059534512278),(2059,307041168638452088749129244700),(2060,9445602261084499443874),(2061,1477234008789229576),(2062,1261055726500126740),(2063,9335083949867857633392),(2064,117661570228367),(2065,1477234008655208465),(2066,1914091971422199856),(2067,9076622340864584360083),(2068,8818584112559025389730),(2069,633901773896662836523308433567),(2070,8301904120267162320926),(2071,6862963503626974257287),(2072,2292187139941215097370564656316460),(2073,819738700903866392),(2074,1008906378532282399),(2075,626467786099367260074590675106),(2076,1008872294812803159),(2077,8560329707621518287023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694931,get4 s2694931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277a81ecfb30bc1 0x30e405549df8ae2 0x177c7c68e4ca07f 0x278a820c34904de) (w 0x410e0f581e30b06 0x1a441be827517a9 0x277e09f89de97ab 0x3e3273ece7d06d9)) (q (w 0x27b47d745df8bbe 0x403e80783faa08b 0x3e0609f81391f01 0x411e4b48f991119) (w 0x22023a9c75306b1 0x329c69c50499f32 0x6c32185dca097 0x1a5c34c8b1d056e))) (q (q (w 0x1e72826c8a90cda 0xd741bc810d04f2 0x43634883491012 0xada404cf8317a9) (w 0x34343588bd58c36 0x413e35686750d32 0x198a5c9c32b1725 0x232415b505185d6)) (q (w 0x414617b90509193 0x2e6e2c08c871735 0xb1e72982c70b85 0x153e34b854f0d5d) (w 0x1b8a643c24f1f75 0x3e0c0f54fbb884e 0x36a62f38da8a0a7 0x33c282acf830fdd)))) (q (q (q (w 0x1b647b8505780e6 0xb54520505984a2 0x3f5a82ec48f20b7 0x3e0c464505f8d32) (w 0x23fa464c6af0c3e 0x19d472950618ece 0x11c43eb50638d52 0x419e0328176a0cb)) (q (w 0x1ac2834c0791a81 0x41a282fc6ad20be 0x9d47fc506b8992 0x3c9e03c8f269ff3) (w 0x35da836c61f0d61 0x1acc3294eb59d6a 0x12843188bb2a0df 0xc247b84bb3897a))) (q (q (w 0x2b865708c2ea0e3 0x417a839c0190046 0x275475c50758ab6 0x18b40aa49d58272) (w 0x45e08b8b1282ab 0x67a589c6911ff1 0x1a4146419f8a5e 0x41de03d89529ff3)) (q (w 0x32406182fd2019 0x322601a8c88a0f3 0x316a479c34911e5 0x88c80f4c5b8d7a) (w 0x34363488d0ca03f 0x3f827aac69f1ea9 0x17e47894fe19a76 0x3c962fc8f249e27))))) (q (q (q (q (w 0x411a81bc5e9206d 0x17ec0aa50479172 0x41e617a907882ab 0x2b4a744c25b1d11) (w 0x1b042d44ad38cf2 0x3f4625e8fd08b53 0x413271ac5eb1c69 0x10a479f504d8cea)) (q (w 0x2bde6678af69e7f 0x37b27c4c66f1f11 0x146b64ded83de 0x19fc27f85bf1b9e) (w 0x15841ae86790d5e 0x329283dc12706c6 0x42c5a74ca583e2 0x3e6e3608f9a8217))) (q (q (w 0x3e2279fc4051e7d 0x4646f64f898446 0x41f603c8e8c9bdb 0x194a83fc13f137e) (w 0x34b43b65081a0ca 0x1a645ea4d2d87da 0xada5eac6ad0d62 0x232433a86991f7e)) (q (w 0x202c3d58a90a107 0x421e11e8fd4a10b 0x375a844c07502f1 0xdf26ebc26f0d22) (w 0x3f12845c66d0cf2 0x3247f245838b06 0x18742c181eb03ce 0x99c1ee908b1d46)))) (q (q (q (w 0x21dc2ad81f52106 0x38927e2c8cb073e 0x3bec72a8e35095a 0x330666088e89c4b) (w 0x2bc271ac8ff07d9 0x28ba578cf8317f6 0x130c7594bfb849e 0xf0c35982c11c3e)) (q (w 0x1dd41f683ef0776 0x1c0c3828cf10fce 0x23a4660831500f2 0x39f27f2c9511322) (w 0x1bf273ec2570c56 0x95c50f46e78dce 0x42360398b14a107 0x16c2570cae1051d))) (q (q (w 0x18cc533508f89aa 0x7d42c185b0a123 0x2e6e12b8b9aa127 0x35c284ac7e70ec1) (w 0x34c61e086371a62 0x35c618883090e81 0x1aea84bc6430879 0x15c454889dd190e)) (q (w 0x321e3f889db1366 0x19f41bb50998782 0xed435d509b8cde 0x139433e862906fa) (w 0x141c210812d0bc2 0x1a444d989db1522 0x31f415b509d8ae2 0x2f2477e8ede98fb)))))) (q (q (q (q (q (w 0x1ab25e4c2af0c7e 0x3e0c1be4edf8cea 0xfa450c8172a13f 0x4286346897e9433) (w 0x276c57b50a39206 0x429e3468902a14b 0x424647f90910e7d 0x4242854c1331d0d)) (q (w 0x2d82855c393073a 0x41c48554b6189da 0x42b609e8506a157 0x992857c8ff07d1) (w 0x12ec83042658082 0x3abc83486bb1d76 0x1f2c37e89db0ae2 0x418603c81790e0e))) (q (q (w 0x15c48308cc520d1 0x16cc2f38613058e 0x3cfa662c9511322 0x3ce48348ea50a4a) (w 0x2bfc2648b8515ba 0x3a7c6628999062a 0x29643c787e70f96 0x5e437f87030e0e)) (q (w 0x2a8a662c99100f2 0xfb41da83731fca 0x1c1412789b30eea 0xc546608b850dfa) (w 0x2f6433f8a929d3f 0x3ec420e812509fe 0x2662752c8cb20aa 0x25cc2a98e311d3e)))) (q (q (q (w 0x3316851891b198a 0x3a7e2a5855d1ed5 0x21644818cc511d1 0x3cfe7da859e998b) (w 0x1ac27dac37b02e5 0x18fc3344fe58ac2 0x42c62808520a0c3 0x3e343f750b38b26)) (q (w 0x42de71890a0a16b 0x294285cc5531206 0x309a85dc3fb064e 0x195420782250c0a) (w 0xc5c2668bed19e2 0x372c4b94bed80f2 0x2fb441988cb1262 0x428438187e70f1e))) (q (q (w 0x25cc2a989310d82 0x240c85c89991982 0x246c859897311d2 0x2b4a5f6ccc510b2) (w 0x330c0bc4c278ae2 0x23b285cc079198b 0x1a1c47750bd8d0e 0x430685c8beca17f)) (q (w 0x368a861c4451521 0xfea860cbed2182 0xde2862cbd50652 0x105a863c221043e) (w 0x1a1c48050c988e6 0x43363438840a197 0x41c61f4907107d9 0x431c82a50cf91fe))))) (q (q (q (q (w 0x4940e550558d22 0x2fc0f550c78132 0x38a869c58721a3 0x435605f81eb094a) (w 0x435e30e84190b8d 0x1ab452882752115 0x1a1c47b50d987f6 0x436410f908aa1b7)) (q (w 0x4e444083d70d5a 0x43663608553025a 0xbb61fc82ed07fd 0x2fb65f690c12199) (w 0xa6c72782cf0499 0x1ebe3d78504849b 0x395477d84210c52 0x327a860c57112fe))) (q (q (w 0x1a348604c9f8a96 0x4306481897317da 0x246a86ec5f70df9 0x1a4482750c1a182) (w 0x2ea286fc8cb209f 0x19e42ee88691626 0x9bc34886ad1dbe 0x435c2c18dd6a1c3)) (q (w 0x1a34112897f0b66 0x4e444b812d06b2 0x1bc1888602a1c7 0x1dbc0bc83ef07d2) (w 0x438c3ac8a590e0a 0x4f409989511322 0x26647fb883303fa 0x4282301c139112e)))) (q (q (q (w 0x154c86f50e38bd2 0x43862a990e0a1bf 0x21ee137869110f5 0x437c87081611dbe) (w 0x193286fc5530a02 0x438c86f50e58986 0x437e4819011112e 0x140928f8910f5)) (q (w 0x400c38150e784de 0x20cc8448319099a 0x26844048605194a 0x21dc46586750cfa) (w 0xaa401c4809873e 0x2f8c21b8ba91c8e 0x254c40485dd10d2 0x21dc0fa8b6521ce))) (q (q (w 0x9bc348839f1f8a 0xe64cc85531206 0x1af4280812d0c06 0x228c4d046039206) (w 0x21ec09286750b66 0x21dc0b08fb103ea 0x154c481839f0072 0xdf433e8dd68073)) (q (w 0x69474383b50ace 0x20cc0fe826f0d22 0x69635e89991fee 0x22dc322843d09c9) (w 0x1abc31285ab08ae 0x398c04186750b66 0x6940b08fb110f6 0xe47fb883303fa))))))) (q (q (q (q (q (q (w 0x154c13785010c06 0xe649886bd1332 0x13340d2cfeb0e05 0x229a301d08900ea) (w 0x228c0e586af006a 0x20262a981f5024a 0x404c48190e30071 0x2fb4860891b21be)) (q (w 0x3a1e2648a7a8073 0x3f163608553209d 0x4e42c08075171d 0x3e6c6e588971066) (w 0xe448d88cb2162 0xc046b7403997da 0x23fa5c7c3ef02f2 0x42743f84d6f8622))) (q (q (w 0x9bc34388f70d2a 0x16cc11f8b3e9fd7 0x1a143ef88f92007 0xe2809c16102b6) (w 0x207a7f5cbed1fd6 0x4054519908909be 0x28ce35e88a104de 0x28ce519812d02e5)) (q (w 0x22dc87085a71bad 0x3bf4844881f03fa 0x16cc51990131d92 0x330c77d8e55095a) (w 0x169e34385011276 0x23e44d985091ca9 0x4e480e86850dfa 0x142634385a71102)))) (q (q (q (w 0x1ab476f8fb313a1 0x142401c45a7876a 0xba2284cfeb17da 0xfb2174c3090c66) (w 0xed41ca83a312de 0x4b43bb837d1432 0x1cfa4b7c70702e6 0xfba50cc3950746)) (q (w 0x11e2519c3e91ade 0x11e630384110986 0x3abc22a860721c9 0xe641d4873e8c0f) (w 0x14242f4893a9adf 0x3e2a284c03917da 0x3e341b98e4d00b6 0x16cc72a8fbf2006))) (q (q (w 0xa947b84bed84de 0x1b64764d0cf1466 0xe428490bc9df7 0x14260b08b128073) (w 0x141277ec07d1e05 0x3e2e35d862916da 0xe442c80392199 0x1fec38381728073)) (q (w 0x1a5401c8fb3827e 0x404e08987de9fd7 0x2d3a827c13f1a45 0x273401c4b4f8226) (w 0x26ec68e8930a17b 0xe409f90bd0dfa 0xaec1f750bd9fd6 0x36e2860c39d06b2))))) (q (q (q (q (w 0x3e6c44b4db98ae2 0x273437e89b30cba 0x36e437e50cd9196 0x43344b989cd219f) (w 0x433601c8feb217a 0x23a43b1870520f9 0x4fc6928172a1bf 0xf344f982ec9a4b)) (q (w 0x164c1f290df1cba 0x397646585530d82 0x39744b990cf20f9 0xe48668feb11d2) (w 0x10846e64039a17a 0x1b2c2f590989cbb 0xdb4025850a9fd7 0x1a1c42c404b8292))) (q (q (w 0xe485ec8412133 0x34746bf8a808073 0x433632185e49aff 0x3f7e33686751fbd) (w 0x10f2867c5531c19 0x16c6eb50df801e 0x17a42d98e5510f6 0x177425690de9baf)) (q (w 0x13fc00d84190bc2 0x19b433b86990d2e 0x25ca86fc5e90b66 0x2e9c59550e18d0e) (w 0x276c56886750cf2 0x1a1c4bf4ad19366 0x41b486f86ac9657 0x292c72a4ba78aa6)))) (q (q (q (w 0x39562a990de9497 0x14043468ba71655 0x21da595c03901f2 0x2cac8704ba78d0e) (w 0x41b60808ba69657 0x1a3444681f51c19 0xaa475250e38aa6 0x232c44b907503ea)) (q (w 0x41b487186871236 0x41b62c0855301f2 0x13fa6f1c1fd1bc5 0x439633b86971976) (w 0x272a873c313051d 0x2a4c2d88edb0cb6 0x2f540fa82750c7e 0x1a1c48d88cb112e))) (q (q (w 0x159c2c0906d174e 0x196e2a980390202 0x1e41a1c343051d 0xc543fd87770e6a) (w 0x21dc43388750d2a 0x438c836c10110c2 0x1fc44d9817d01f2 0x101a871d0a10d2a)) (q (w 0x1064234800f0026 0x7d475250e9883a 0x275444b4ea58aa6 0x1e41548ea521d7) (w 0x246c46588e920ea 0x3a9683690e30d0e 0x32ec009840b09fd 0x32ee234800f0012)))))) (q (q (q (q (q (w 0x4032836c27517a9 0x41547d4867d02c2 0xaa434881f51526 0x43ac806c63f04ea) (w 0x232c4748bd500f2 0x154c28086871236 0x40432d8ea5174e 0x19477d465b8072)) (q (w 0x14825d3c0fd0206 0x196e2808b2b0cb6 0x196a595c26f2139 0x7c4706465ba166) (w 0x415656886ac9d4b 0x2e9c7648fb702ed 0x3f4081876d0dfa 0x41b610f906c9f6f))) (q (q (w 0x2caa83ac0791d71 0x3adc4344b2b8bd6 0x113c226840f0842 0x112c2078eb690d3) (w 0x1b6c01e842910f6 0x140443484c308aa 0x40c09e8efa90d3 0x104476b509d81fa)) (q (w 0x229a76bc44f089a 0x72c0538ea3083e 0x7d45ec88091146 0x3e2483c81ea9013) (w 0x1412451c177025a 0x63c75a4405880a 0xc8c57881e91f62 0xaa40fa88cb017a)))) (q (q (q (w 0x42740bb4ea387ba 0x3b5c3c987770e0e 0x3a8c41984cd00ea 0x7d46eb897f1012) (w 0x15ec2c0857f112e 0x3f408185010ace 0x26644a889910aa6 0x3e408088771196)) (q (w 0x42842d28dd69d47 0x40443b850103ea 0x19c21489aa9d6b 0x1b647358ec88853) (w 0x3ad444b81390852 0x254449889991d46 0x40c343891b1322 0x196c365803901fa))) (q (q (w 0x58484b85e09cd7 0x2a4c607867d1396 0x17a751c69104ea 0x10dc062827902c2) (w 0x2748748407011e 0x72c5a784ff0146 0x23245ec86770d2e 0x13fc20e84068147)) (q (w 0x303c33f835102c2 0x2022051c0a31526 0x7d405185f51d46 0x3eda464c5a50147) (w 0x225c09c858114ee 0x154c07c85011192 0x21dc46589511322 0x24c44cc88e90202))))) (q (q (q (q (w 0x1b2c73586871236 0x4382549c0390cb6 0x196e32d8a930d7a 0x3b12549c5930a41) (w 0x36ec7578c430786 0x196a735c5710976 0x187c72a465ba166 0xac410486ad1c1a)) (q (w 0x383610482ec8563 0x3b744d78f8d2175 0x8242904e558396 0x1ab433b84ff1caa) (w 0x232c43b85611fca 0x3e428086871236 0x395632d80390202 0x1f2a751c77b082d))) (q (q (w 0x148275ac0d70de6 0x140432d8e550d82 0x69c23c88f88cb7 0x28cc3cc8dd70352) (w 0x207c2f18aeb03fa 0x23c447e807500ce 0x395648080ff01f6 0x25ec47c8ca90895)) (q (w 0x21a40bb85e90a06 0x14042b3857b1caa 0x3ec47888fd01f2 0x140e56f890101fe) (w 0x1ddc38384a120aa 0x1a543fd87f10ff2 0x23bc5eb888104de 0x21a648088630aa6)))) (q (q (q (w 0xfb45c3812d1815 0x1ddc383873502ee 0x1a5418a87fb00f2 0xe4480886911a2) (w 0x196c477890311da 0x154c51c893a90d3 0x196c48188691817 0x7d46eb90ce90d3)) (q (w 0x76c33f8b129953 0x1aa4242848b09fe 0x3e9c5258ad11012 0x1fc44d98ca90ace) (w 0x2284280826f0d2a 0x93c5c341db8aa6 0x1fc42b3873520aa 0x1a5405183150ff6))) (q (q (w 0x140448081db11a2 0x23b4450803901f2 0x240c4778bd71102 0x28e434865b0aa6) (w 0x21a4051900d17a9 0x23b445085010aa6 0x196c4778bd71102 0x28c85988f68147)) (q (w 0x18cc50c40a38cb6 0x25ec2f186071466 0x292c47c8507027a 0x276c25087e70a06) (w 0x1fdc3bb87071366 0x1a543fd87f10ff2 0x2f5c44088f111fa 0x76e07f85531202)))))))) (q (q (q (q (q (q (q (w 0x178c281c13d20cd 0xfbc1f683a311fe 0xc543fd87770e0e 0x23f40ed88d10d2a) (w 0x22da0edc90111e2 0x18403a881f0b56 0x20241ee88a303ea 0x7d42a986911bae)) (q (w 0x169407c88a104de 0x140434a87fb0e0e 0x76c4318bd71102 0x154c0ed88631192) (w 0xe407c85010d96 0x2f5c44088ed1142 0x28c32d890311de 0x10a609e842883b7))) (q (q (w 0x28c0ed86bd2161 0x160482488f68147 0x2f3a0edc8a10ae2 0x22847cc88810272) (w 0xd1c47b480983b6 0x5da404c1db1012 0x160444081ff21b2 0x7fc440486980f2)) (q (w 0x21a4283813921b2 0x15c41a3486991a2 0x26cc43488f71147 0x1a543fd87f10e0e) (w 0x28c48188ed1012 0x2b42404c65b1202 0x1efc46648c984ea 0x23dc1268b2b0cd6)))) (q (q (q (w 0xcec0ed8fc517da 0x1afc450826f0bd6 0x1fec383886883b7 0x76c34a87f11366) (w 0x4f425d8cca83b7 0x3aec2cf8c770a0e 0x23f434f80ff0b36 0x2b42126c57111e2)) (q (w 0x218c2b086ad20da 0x76c47b8571049a 0x1fc43fc89b31416 0x28c40486bf0d2a) (w 0xe432d890311da 0x1a5c2758b0a8147 0x3c6c6e641db8ac2 0x38404f881b0c86))) (q (q (w 0x3efc5ec8323017a 0x232c85085b30bd2 0x76c7e181f50ac2 0x2b345bf88970ace) (w 0x34743b288110ec6 0x4fc7f3883310ee 0x9ac4b983c11332 0x20cc4b981f51efe)) (q (w 0x225c1e089991fce 0x34743b2881116fe 0x232c43b8561027e 0x34743b18acd0a0e) (w 0x1d8c566871f027e 0x4fc34389311a3a 0xa1c12a9058849b 0x1cc43b68357174e))))) (q (q (q (q (w 0xc543b089bb07ce 0x24c44cc88e91a3a 0x3e412686871322 0x4041b28909027e) (w 0x1c7a126c0fd0206 0x3fd48494287827e 0xa1c85b897286af 0x158468e8763159a)) (q (w 0x93434388771262 0x1fc2126c13f0202 0x4fc1f3c6951a46 0x93448188ef0cb7) (w 0x77a126c0a30072 0xac20efc22d044e 0x5da158c5610d82 0xf2c51e8ec10082))) (q (q (w 0x4fc6dc86fd13be 0x25cc2b883651212 0x172c28082810562 0x1d863608e0c8563) (w 0x20cc1fa83271efd 0xf3444b8af303e6 0x25cc09f89df076a 0x1bf446585610ec2)) (q (w 0x1d844b9857114ee 0x21dc2b082b111d2 0x4fc07c86871196 0x40c08080a3049a) (w 0xad2158c03901fa 0x13fc2908d6d0412 0x3f9451c86ad0cee 0x1afc34388770ac2)))) (q (q (q (w 0x3e428081010562 0x397a01cc24d0072 0x22040ff900f076a 0x1a543f889b30cba) (w 0xac62a986c11142 0x202634a8db90fe1 0x2342158c2b111ee 0x1fec3838869968a)) (q (w 0xe448182b10d2a 0xe6051813f049a 0x282c79c8e6b0b3d 0x28e2b88ccf15be) (w 0x1efa126cdb91559 0xe5484842b18bee 0x233651983150746 0xfbc1f483bb1965))) (q (q (w 0xd9448481de93bf 0x253e4a7844a83bf 0x12fa51ec13f166d 0x5dc2cf8ebb0086) (w 0x15cc4d8857d128a 0x1cd41a144bf8272 0x15747ac43438eee 0xb0c3eb457d8a96)) (q (w 0x25162bd85068587 0x26c639d87271afd 0x211c36686f5020d 0x194c3078ba0820f) (w 0x1e6479d84c30caa 0x1bd67638aea8c1f 0x3dfa083c019020d 0x31dc6634ad183e2)))))) (q (q (q (q (q (w 0x42f2579cebb0b3e 0x948394b378072 0x132418a8a169743 0x2cdc28f90e0942f) (w 0x2f3e84586ac974f 0x43a25f6c4b500bd 0x3f7c4e885f5086e 0x2fb42f249d18d2e)) (q (w 0x147c59b4bed886e 0x3725d3cba711ee 0xf344ec4ca9816e 0x331e343895293b3) (w 0xada6bfd0e111ed 0x1d046854dcd9626 0x1a6430d90449a17 0x3f5a6ebc6ad0d62))) (q (q (w 0xd3c82186af20f2 0x16cc348837d2116 0x19e434c8dcc9c1b 0x373635886ad0c3e) (w 0xfdc335861b1f19 0x39ae19d83f69cab 0x3b160bc8e6d0df9 0x3b1e2b081f31bad)) (q (w 0x43540f18a8903d5 0x19b47584a89817a 0x1ab47478edf18fa 0x3c6e11a835a9d63) (w 0x3c6a6aecd5d0b8d 0x39ac81589ed0cf2 0x7e45e94f3b8676 0x2e3482582489eff)))) (q (q (q (w 0x21264dd8848971b 0x3b5a7c4c0751065 0x2a6c0e88f1f030a 0x1f0c00b871b1366) (w 0x166412487cb0f7e 0x132c03b897f0c36 0x20cc5ee86ab091e 0x14d464f83cd028e)) (q (w 0xd8c48d820b0cf2 0x38e45f2835d178a 0x232c4c889510242 0x23a46ff88770ae6) (w 0x135c2f88e54830b 0x3e347478243193e 0x2f1c108833f07ee 0x172c5cd891b15f6))) (q (q (w 0x23a444b8dff1196 0xf3472f8b4683a3 0x18f433345998272 0x3e3464f861b09ae) (w 0x9e45d283f71d62 0x4a41088953067e 0xd245e38691022a 0x26242cc891b14c6)) (q (w 0x23a40c2885903a2 0x37fc44b88cb0b26 0xaa415583e2830b 0x7e40908be483a3) (w 0x344c56a8b8c8b33 0x2d1e79d8afb0692 0x37f2003c0071ad9 0x4b44db4b8d81d6))))) (q (q (q (q (w 0x26de1ba8377049e 0x5e25cdcf8d1b65 0x1d4c0bc41a5834a 0x2f1e1cf81010ea7) (w 0x11325f2c5610d59 0x1a5c8744b5596aa 0x1aaa72acd891e9e 0x30c61b186791862)) (q (w 0x304a76bc4b10ccd 0x2b541244f4f84ae 0x2d527d3c34915f6 0x179c25c896b084e) (w 0x243c3318667027e 0x22d415b8d110c82 0x213403c8d5d0486 0x1a5c2ae8ed51cee))) (q (q (w 0x329c51c86750cf2 0x184c45a8bdd2096 0x199c26b88289f6f 0x237a7e2c3010626) (w 0x7fc6eb4fd78d0a 0x240098469110e 0x157476a4fdf801e 0x32b415b4ff58a96)) (q (w 0x19d434c8fbf1ef6 0x22e2656c5ed0c26 0x16044614f7b8d0a 0x40364d98b8a9187) (w 0x3952807c7270fb9 0x109c3704cad995a 0x1a144be4e5584ae 0x154c34b8e1aa057)))) (q (q (q (w 0x351c30e8dc6a087 0x3d40ce4d47a086 0x1b8207ac1eb03d2 0x2f7e280825717be) (w 0x1ab433b8deb1999 0x10dc2f24deb8aa6 0x2462821c64304ee 0x410c4c38bdf1736)) (q (w 0x37ac094811508be 0x19e434c82b72196 0x1ab476f861f0cda 0x239c46388571b8e) (w 0xd6a5cdc5530a3e 0x2f7e356823d0cf2 0x371a822c0ef0255 0x1ab433c8f1b0c4a))) (q (q (w 0x391c2ee4f1b8aa6 0x33e40e4504987f6 0x397c37e8eb899f3 0x4166728836aa0ab) (w 0xa3a5e3c22d178d 0x102a606cc0d1552 0xf0482a446988d2 0x13944d98e5ca0cf)) (q (w 0x2c8c0bb824f0dfa 0x160477a4e5d827e 0x41ce1058d94a0db 0x41e603c813f02ed) (w 0x4246154832b0051 0x2bcc4cf82e31ad1 0xf040a486bb13ba 0x238c5ae88611a46))))))) (q (q (q (q (q (q (w 0x1fc44ed89b30a02 0x28626b4c7f91416 0x3a3c63e8ed905aa 0x12ec29a85390ece) (w 0x425e2cf859b1d76 0x168276cca191db1 0x42de260909d8a7e 0xef485ec30307d9)) (q (w 0x1dc8734ed99db2 0x3cf61dd8f3ca19f 0x22347bf9079109d 0x1fc438389b30cba) (w 0x237c45c86950ff6 0x3e485c884e9eff 0x3dfc488898f1c72 0x33f24c7c8f911be))) (q (q (w 0x2f5465982d51432 0x31dc25d85350ece 0x334475d859f0b36 0x1fc43fc89db1416) (w 0x21bc4c789270d2a 0x237c47c8dff0ae2 0x25a44bc88b9127a 0x21524b4c6870d0a)) (q (w 0x42f242ac5e32152 0x37843e1498f8786 0x282c4a58a389bc3 0x25a42b886950ff2) (w 0x25a47db8d7e9297 0xada6bfc94b11ba 0x3e7c1be4f7f8656 0xfb41da83c1121e)))) (q (q (q (w 0x2dfc144888b049e 0x1ddc39a89db1f8a 0xadc3fd87f10c82 0x89412282430d2a) (w 0x3fd434388f71aba 0x28e433686750cf2 0x35fc4928bdd194e 0x184c4a588b511ba)) (q (w 0x3fc665494b92d2 0x25a609f8b2d02e6 0x22526bfc20b2175 0x21d27dbc9190cba) (w 0x40aa7e2c9011bfe 0x13245f550bd868e 0x3b9407f84be97d7 0x3b96451892e897f))) (q (q (w 0x43662b8834711cd 0xed46bf84cb1061 0x166c2cf85350d72 0x1fc43fc89db1416) (w 0x5da6bfc695118e 0x3e43838a63166a 0x1a5403c90b90ff6 0x215c3438901166b)) (q (w 0x252c86c85711afe 0x252c7728571068e 0x31dc66d87669aff 0x1fe44ed8a0b1d76) (w 0x1a5418588ff0fe2 0x3b962b88cfd14de 0x309a870c2f30bb9 0x286c48c871f025a))))) (q (q (q (q (w 0x15c42cd85350d5a 0x1fc44ed89b31296 0x35fc34a87f91416 0x36bc8218f6a8e3f) (w 0x28c463e866d0d2e 0x309e2d9889d0d5a 0x35fe30284c91ebd 0x13fa38fc8a30e3d)) (q (w 0x17cc83148a38242 0x418e2e58bb90c0a 0x438e4368dff21b5 0x30c60908c311ced) (w 0x2de60fd8b7902ed 0x2ee2873c71f13f1 0x1a544b587f70fce 0x31f476a87c92086))) (q (q (w 0x19b434b81150252 0x28c4302861f0c3a 0x22d435886ad1dbe 0x3d744f0888aa1d7) (w 0x43b645a81210b32 0x16ec1b080f920f9 0x10842f284e50ce6 0x4fc1b6850b049e)) (q (w 0x1acc72f50ef8b66 0x1814327862921de 0x26cc3fd87070eca 0x1a543fb87e70fe2) (w 0x397e09f8e7d12d6 0x1cc1fd83271051 0x90c14789ed056e 0x19e434c8d5d044a)))) (q (q (q (w 0x25ac2d98e5f0d56 0x19744458b791cfa 0x1cd438388b5027e 0x1a543f889b30ff6) (w 0x1ce87590ed109a 0xa247c68d8302e5 0x3d74112824301f2 0x22d4039890f1e9a)) (q (w 0x1a543fd87350e0e 0x249447b90ed109a 0x360e1da836a80e7 0x19744458b7907f6) (w 0x1fec3838765027e 0x213434a87f11366 0x90c80c4b79a1da 0xc045bc890f1e9a))) (q (q (w 0x439c34388f700e6 0x252c4b888dd116a 0x562039c71f124a 0x3d720acc3c1062a) (w 0x42b442a4b798242 0xfbc3278a190d66 0x26cc3f383ed131e 0x1fc43fb87770e0e)) (q (w 0x2de442686950ff6 0x25b449c860502b2 0xf046104159862a 0x17f2610c6951273) (w 0x1fec7c18f9f0e6a 0x21345eb86951116 0x914610890f16f2 0x19e46ae82250486)))))) (q (q (q (q (q (w 0x564355866d0cea 0x22d434388f721d6 0x252c4b88073062a 0x438c873871f11ba) (w 0xccc59240738e3e 0xc447b041599f4e 0x36ea2fec3ef07d2 0x427238fd0c318a2)) (q (w 0x50437a4b25898e 0x1d142a346f58a0e 0x167c66d871e8e8b 0x1c7e2b88c771d76) (w 0x164c03986bf1925 0x1abc64d84fe9843 0x39dc1b186790cfe 0x25f43468901147e))) (q (q (w 0x282c2cd83470a6a 0x326e61086950ff2 0x30e435782cf0da9 0x406603d817e9cbf) (w 0x30ba64dc5711935 0x215a84ec071082a 0x198238fc98d0e3e 0x1b6a330c4051e3e)) (q (w 0x10143fd87650096 0x12e3f889b31e3e 0x42b6263853f0b2d 0x2d2a628c06d18a1) (w 0x56449d406d80da 0x20ac63089691222 0x31dc574888d19b6 0x249c42784bf0b36)))) (q (q (q (w 0x1c7c856868512f2 0x1fec383869f080a 0x282c3f889db1366 0x5662b886950ff2) (w 0x1fc425fc9db19b5 0x25da4b4c7f91416 0x21bc83d8b371d3a 0x1a543f8868512fa)) (q (w 0x3f5c6108c9b02b2 0x31644c641598ae2 0x308605e90909697 0x306262cc313122d) (w 0x31fa630c561024e 0x276c505898f18ee 0x1fe44b483a30eee 0x1a5477287fb0fe2))) (q (q (w 0x5647eb8c9b8ae2 0x3b96342893d12f2 0x286c4888769126d 0x3b94437857102b2) (w 0x1a543f889db0d0a 0x336c24890848ed3 0x20aa49bc5710b3e 0xd8c0f8822518b2)) (q (w 0x1a1c47c812718c2 0x223434a87fb0e6a 0x213c64d886f17ae 0x5644bc893d0ed2) (w 0xfba0acc6851fae 0x3aea3b4c3a30616 0x5662b881591bc2 0x1cc46a86bf21b1))))) (q (q (q (q (w 0x18a4332493d8b26 0x179c2d982c70d6a 0x1afc85f42c78c26 0x39b24bcc59300e6) (w 0xd9c2834c598ae2 0x321c02580710516 0x1fc44d987fb0e6a 0x3322025c5710d2a)) (q (w 0x894122804b021a 0x316449485e71b52 0x24f463b845512f2 0x247c0ac86130fe2) (w 0x19244b486bf1256 0x282c2c980730d3e 0x158a025c6950ff2 0x36a43328ecd0656))) (q (q (w 0x267c41189290bce 0x1edc75786290996 0x1fc44ed89b30096 0x22a448f81590c26) (w 0x14d44b486bf1256 0x15c42cf84b90b36 0x164c039869f0c92 0x42cc34a87f91416)) (q (w 0x1ad4173863a8097 0xd8c72f8fb6821b 0x39dc71c86790696 0x20c43438901147e) (w 0x1a543f889b30996 0x166c29a88c7125e 0x1a543fc8a0b0b3e 0x1c7a48fc571068e)))) (q (q (q (w 0x1c1c202859f0992 0x1fc44ed89b30ff6 0x247c34a87f91416 0x37b4480471f8ae2) (w 0x26cc1b286871f6e 0x247e43a86950fe2 0x27448f87ef1991 0x81408d81cb013e)) (q (w 0x1fbe43a85930d96 0x1fbc42b8b35166d 0x132c4cf8831130e 0x310c1da85350992) (w 0x25a43db8507025a 0x167c4ed859b199e 0x12c38f87f91416 0x10142c98073127a))) (q (q (w 0x1a543f889b30d3e 0x15c475d404b8ae2 0x1a543fc8a0b0096 0x17242d985f28097) (w 0x103c30282250b8e 0x1dc5fa8655051e 0x1b343bd471f862e 0x235435f88e68fdf)) (q (w 0x24f634388fa923f 0x267c4708e39058d 0x276c4d98d6911a6 0x326c0b688470fe2) (w 0x167c25c86cb199e 0xf940ac859300e6 0x211c3f889db0096 0x282c85b81a102da))))))))) (q (q (q (q (q (q (q (q (w 0x25a62b886950ff2 0x286c16383551f09 0x264c67e42c791c2 0x11141638af70616) (w 0x56425d8505133e 0x25a44d987fb0e6a 0x164c03983e50d96 0x12e402587f113b6)) (q (w 0x1a543fc8a0b0b3e 0x164c03990070ae2 0x12e859804b07ca 0x24ea0acc32b1511) (w 0xb1e025859302f6 0x14164888b2b12ed 0x18ea4b4c3cf0d75 0x267c7718261201e))) (q (q (w 0x277435d814905c6 0xa0464983c11a46 0x1fc44ed89b30096 0xb1e32482c70d2a) (w 0x141231dcc6b1431 0x1a543f88e6d0d0a 0x3f82163c2c70096 0x22dc3438901147e)) (q (w 0x1416043889503ee 0x17f450c83bd1fd1 0x42f24bcc767077b 0x1afc70b42c7858e) (w 0x17b43098fed217e 0x1fe4505859f0972 0x24bc0bd90ca9327 0x12c1a385931326)))) (q (q (q (w 0x191a4c9c695058e 0x21c5b788b7017e 0xcf47f5866503ee 0x28e43438881103e) (w 0x164c2f686131fda 0x20c24eec3e50d2a 0x27644c989dd0a0a 0xd1c25c84cb0a6a)) (q (w 0x282c025859f0b36 0x141616386950ff2 0x1a1c4768e2511f5 0x1fc44d98501133e) (w 0x192480f8fed0d2a 0x20c628282c70096 0x24644cf8a4b130d 0x1a543f889b3068e))) (q (q (w 0x1414163804b1062 0xb1e0a1830e8097 0xc3e2fd8e8b1305 0x14162fc85fb12c1) (w 0x105a2feca190bf9 0x762268447003a 0x12a418cb2512f1 0x4fc6e8404b8ae2)) (q (w 0x25e635f8f3a92c3 0x2b424c9c685109d 0x1afc73549dd89f6 0x3e0c7ad45df8bbe) (w 0xe262b88388947f 0x2b42025c04b2165 0x25da525c561024e 0x11ec2e049778d0a))))) (q (q (q (q (w 0x21243f8447b88fe 0x139c7498fd895ef 0x22e44bc4b2b90ae 0x418259ac88d124e) (w 0x3dd25b7cbd5064a 0x320c7f04bf59eb6 0x320e479826704da 0x252c643c51f1325)) (q (w 0x439264dc04b1e8a 0x5cc33480f90c82 0x316c2a98f810b5a 0x2c847b34cc98652) (w 0x134c7ef8f6b1ec6 0xfec1da82fb0cd2 0xca434b8c5b1992 0x24a2194c5530d5a))) (q (q (w 0xca446a89071caa 0x1fec3b2870717aa 0x252c2a98c9b0d2a 0x243a194c04b1e8a) (w 0x12c4b588dd055a 0x2c862a98c369297 0x24ec4a58c9b8d7a 0x12c4fc43298652)) (q (w 0xca67bd83289297 0xca2664c51f1295 0xab47a243298be2 0x25ac03988dd121e) (w 0x103c58340738096 0x2c1e2138b0699b7 0x184c03986bd1b8d 0xc4c75040738652)))) (q (q (q (w 0x1e9c3bc84d1082e 0x113423687430f32 0xca62bf857b0896 0x42e2268c04b21b5) (w 0x38e429047a781f2 0x318267ec4d10a02 0x33f40394d6983e2 0x37b62a98e3099fb)) (q (w 0x302e67e86bd1815 0x154c35e8e8f1f4d 0x1ce67e80731816 0x1ca605c42719b5) (w 0x1ce67e85531c62 0x20ba194c329133d 0x10546ba875b0db6 0x3cdc609830f1e6a))) (q (q (w 0x4f43f7430f88da 0x21bc6288177082e 0x2c1c66b846d061e 0x100c21380791d0a) (w 0x26cc3fd87350e0e 0x2b7c3f889db14e2 0x2352417c6950ff2 0x1a144464c13a05a)) (q (w 0x265e4cb8f4a99b7 0x3e467ed0b91099 0x13444cb8f5d16f2 0x12c21388dd0c56) (w 0x1cc025896b12e2 0x265e5388f0889a3 0x239c5bcc6950fe2 0x2e6e5cd8d469c2f)))))) (q (q (q (q (q (w 0x2de44974d4796f2 0x24ec49e8d471c4b 0x24a26a3c4d100e6 0x351c712c6c11c4a) (w 0x13426a3c4d100e6 0xed40f44b219642 0x1adc2b38c1310fe 0x18ac54b8b8b018e)) (q (w 0x3dac41f8daf18fa 0xfea063c553113a 0xc0460b83b5041e 0x1e9c3158bb90d6e) (w 0x2e6c08a819d018e 0x2c84518861d0c3e 0x181434b86991bfe 0x1fc44ed89b31b8e))) (q (q (w 0x147c34a87f70fce 0x13446a385531c36 0x3e344d240c780e6 0x41f40ba8913025a) (w 0x25dc518861f01f2 0x238445e885100f2 0x1a543fd8707018e 0x386c6e3866d0a3e)) (q (w 0x31e6a384d10aa6 0x22143d3c1fd0b61 0x208c54b8b8b0ace 0x211466b84b9099a) (w 0x1fe44d98adf0a3e 0x24bc21386950fe2 0x1cc06388d51252 0x1cc71284d10aa6)))) (q (q (q (w 0x3c2442b40c789a2 0x1a543f88a71105e 0x24ec6ff8e170a3e 0x20be06384d100e6) (w 0x387c75782b920c9 0x18ac25090631772 0x368c28f8857062a 0x1fc43fb89db0fce)) (q (w 0x16dc2a9869f0d2a 0x3c244734a31908e 0x2e2e3f88b2194e2 0xca621383291201) (w 0x2d2c201807916f2 0x1cd42db804b1716 0x2b7c3f889b30ff6 0x1a543fb87e70ff2))) (q (q (w 0x1344063882f1462 0x147c41f4a3180e6 0x304e28f88569737 0x11c43eb82c507dd) (w 0x12845dc8e1f1d5e 0x304c60bc3150c56 0x16dc34f88471736 0x1fc44ed87fb0eee)) (q (w 0x2e6e34a87f70fce 0x105c6a3c97b0f01 0xb0a6d1cc5102ee 0x18ac5dc828f1d5e) (w 0x368c43a8315097a 0x1e45838cd708da 0x1f9c5cd8b8b0806 0x1c1c39a89db15be))))) (q (q (q (q (w 0x1fec3f887f90fee 0x16dc34f84270d2a 0x1cc4178a311bfe 0x239a161c0c709a2) (w 0xc3c66b482f976e 0x215c7428079160e 0x25f47a789191c72 0x276c4d987fb0e6a)) (q (w 0x20bc20187f915be 0x109c34a87f114e2 0x1a543f88a711e12 0xc3e49d80c700e6) (w 0x102c606816115e1 0xb3401982250b4a 0x2d3c0e5836309fe 0x368c43a812703ea))) (q (q (w 0x335c207846d0652 0x304c0b68079160e 0x12c46388951232 0x1c1c21385b70aa6) (w 0x2b7c4d987fb0e6a 0x39a42018b4b0ff2 0x1fdc3f38b211e02 0x100c60b86950fe2)) (q (w 0x1ddc4ed87e71642 0x1a543fd87f10fee 0xb0c18785b70d3e 0xb0e06384d100e6) (w 0x147c428430f92ee 0x134626882c30653 0x28c67af8d8d10e5 0xf0c1b98eb31545)))) (q (q (q (w 0x244c1f683b50776 0x250447d8227151a 0x2a8e47083151306 0x3d24590c5e31431) (w 0x368c85c83ef131e 0x130c5518cdd10e2 0xa3c12782251462 0x16dc2688079170e)) (q (w 0x26cc56f87e7061e 0x1ddc3b287070e6a 0x1fec3f887f90fee 0x260c4c383150d2a) (w 0x31c16188e11282 0x38a039c0730be6 0x5841be40c7895e 0xc3e643894a8587))) (q (q (w 0x2442268cd3b1141 0x23e42ef8b3513c2 0x1cc34384d10d0a 0x2f2c4884a319926) (w 0x2a5c2138581208e 0x1cc025868512fa 0x25f66498a31061e 0x37c2518c1290f79)) (q (w 0x1d9409f83c113a6 0x274e3f889db0ff6 0x1f2453081151fc1 0x3e8c4798f5b1f3e) (w 0x1bc64a4aa3916a 0x5cc2f185fc966b 0x8d451f87a09697 0x23cc5318afb022a))))))) (q (q (q (q (q (q (w 0x231c48c8901112a 0x3e8c5fa8372918f 0x1a1c47c88f31906 0x1a1445c888d1222) (w 0xc3c34a8bd713a6 0x3f4a446c07312fa 0x192480f8553195a 0x370c1b385d49173)) (q (w 0x1af445c48f994e2 0x3fb45bc89709173 0x2234343884d11ee 0x147c4bec04b00e6) (w 0x2e6e3608bde9717 0x22e45c58b7910ad 0x25f6446807312fa 0x1b84746824f1f2d))) (q (q (w 0x1a543fd84270e0e 0x3d3451388c101f2 0x1a1c47b823d1c92 0x2de602588b5124a) (w 0x2a8e4458aa3121d 0x1a1c47b8bd713a6 0x2de60258b790d2a 0x23b454b8f990fe9)) (q (w 0x1fd62688b9b1202 0x1fd44778e3f120d 0x22e42a984271796 0x22344be868716f2) (w 0x178c59c47f580e6 0x2e2e39287290da2 0x2f5c4e98997118d 0x22e434a87f10d0e)))) (q (q (q (w 0x1fd4039888d16f2 0x22364bb87f592fa 0x12c3fa832912d5 0x6a40d384788653) (w 0x2bac2bd8a330f32 0x3ec03385070db2 0x69e0b981770032 0x45411a8a3f0f71)) (q (w 0x23cc7d28fe115f6 0x22f4096813f1226 0x154c5cd893c88f3 0x12c3fa896b111a) (w 0x3e845a548bd80e6 0x19c72289130782 0x25040b9817701f2 0x41ec43848f39306))) (q (q (w 0x1a1c47d847911e6 0x1c1c4ed8bd7111e 0x1a543fd87f10eee 0x22e44c388bd1252) (w 0x25ac0398329111a 0x7a2039c04b0fea 0x35344f684ab095e 0x3532194c0050482)) (q (w 0x245a23cc6730cfa 0x12c40f447f5862e 0x93c1da85e5096a 0xd2c1b6836b033a) (w 0x2236339867d069a 0x176c2ee805d0879 0x12c5d38072917b 0xeec1ca8a6e91e7))))) (q (q (q (q (w 0x23cc64d894a922f 0x250683e88d4927b 0x2c4a4bbd0431cb1 0x13fa4bec87f1b5a) (w 0xb3c33b86250906 0x1b046668e1b0d62 0x41e446a44838aa6 0x1c1c4798483108a)) (q (w 0x252c66486950ff6 0xf648244625927a 0x7924cbcaef2086 0x39645ed80550b0e) (w 0x31f477086230b4e 0x1ef441c89f7132e 0x1b0476f86b1107a 0x273470d86970cda))) (q (q (w 0x12c70d8e0b0cba 0x1fec383855300e6 0x1a543f889db1366 0x3e42fa894b1992) (w 0x23cc0938129022a 0x169c4a088448b4f 0x1fec383862501f2 0x169e49e8cc90d2a)) (q (w 0x3d0c312cc1518f9 0x22145a2812d1626 0xd542a980731d72 0x1e445487fb0e0e) (w 0x2c3232ec6950692 0xc0407280e1009a 0x30ac3fa828f1046 0x16ac2d78363044a)))) (q (q (q (w 0x24bc48380790cba 0xd542418f0711aa 0x1a543fd873511e6 0x169c49e894b1992) (w 0x211485c88d4809b 0x13407c892d0b4f 0x252c66488f30aa6 0x178c59c86d8809b)) (q (w 0x28641e18fe88cbb 0x4f4099865d1466 0x12844498861034e 0x238c46f88e710fe) (w 0x21ba449cbd71366 0xc54815486f8d0a 0x1fec39a8079051e 0x224c1b182250d2a))) (q (q (w 0x1fe43f888f3061e 0x1a543fd87070eee 0x134720893d1296 0x24e618a89389127) (w 0xd2413c8161145d 0x20e449c88430d22 0x215c3de8315143a 0x1a543fd8777107e)) (q (w 0xd2413c896e9273 0x4cc469865d0d22 0x218401e8173139a 0x1c1c4718daf11ce) (w 0x42e44a0c12701f2 0x3e408a81291272 0x390449e804d1126 0x1a543fd88f300e6)))))) (q (q (q (q (q (w 0x1a143cd404d9992 0xb0e13c82c29127 0x27da241c4831925 0x21148208a2b2066) (w 0x1cc0258cc9107a 0x24e602688f31296 0xace15982af17a9 0x83c72780530111)) (q (w 0x28ac19d8a6b1d62 0xacc00d8c9309a2 0x1cc2f586bd1d1e 0x23cc1aa894b0aa6) (w 0xace49c816d009a 0xacc47984831295 0x1d42668b0e8907 0x10845e589191042))) (q (q (w 0x31f41fb82fb0bca 0x1a64311801b144e 0x3b7c619820f1f02 0x28ac70d8f1b0d62) (w 0x12c36084d12082 0xd544a5855300e6 0x3e4649804d11e6 0xace49c82b30906)) (q (w 0x2f545b784d31791 0x17ac28f883d0907 0x24e635e85531d1e 0x1af474785eb0905) (w 0x88c43d88a48907 0x413c241887b801a 0x17ac49c86950fe2 0x252c2a980730a02)))) (q (q (q (w 0xaca241c2b3009a 0x366a49cc30f0cb6 0x4cc32e493d8d22 0x69c519813d1297) (w 0x244448c88650942 0x69e4d98909122a 0x23cc49c8a631919 0x24e67d986949223)) (q (w 0x286249ec26f1279 0xf44a5c1731296 0x24543d98865034e 0xed41e1893d1212) (w 0x24f632e873e834f 0xc247c78909122a 0x4b409e81330746 0x5cc48b8a6f07da))) (q (q (w 0x1a543fd87070eee 0x21740b08f8e922f 0x231c48b8d4310ca 0x49c80e8939034e) (w 0x244407c81150252 0x1fc43fc87770e0e 0x120c18786950ff6 0x134479835500e6)) (q (w 0x37a4357404d8566 0xd8c0d3c6790cfe 0x16fc1b042b39cee 0xacc290430f8d5e) (w 0xadc82187c88567 0xd341a58243048a 0x16cc73b8a2506c6 0xacc7fa8521116a))))) (q (q (q (q (w 0x23cc02680730a02 0x48467e42b38096 0x23cc46e82b301f2 0x40dc5d342b38096) (w 0x22d40268073124a 0x1fc3e444838096 0x2a8a273c4e71fb2 0x1a543f88bd7209e)) (q (w 0x120c47984e7109a 0x12c15985e92006 0x334a025c073009a 0x23544228079027e) (w 0x12c6f588f28567 0x69c1ae4483809a 0x1b0415941a786c6 0xace025851f0906))) (q (q (w 0x23544228cc320f9 0x22d64bb87bc89cf 0x309c3fd870720fa 0x187430f82b70d2a) (w 0x1ac433686990d2e 0x4a427386c11c36 0x16cc15980f9022a 0x12c479851f0aa6)) (q (w 0x41f2159c073009a 0x33343fd80f90e0e 0x20f445486950d82 0x154c159821d113a) (w 0xace02588f30a3e 0x1e72273c41d0b8d 0x3e5470648a982c2 0x3ae44428f8303fa)))) (q (q (q (w 0x2c4a463c5010342 0x22145258b4f1152 0x231c433820702fa 0x1fd41458823049e) (w 0xd841128243048a 0x1fc438387351366 0x1e41a486950ff6 0x1af446a8907125e)) (q (w 0x154c78384830d82 0x12c479851f06aa 0x5f61598073009a 0x2bec6da83d50c49) (w 0x235446986910692 0xadc85c88b48907 0x1a6434b861d0c3e 0x16cc70d86b10cda))) (q (q (w 0x22140968dcc9047 0x241c03c8eb902ea 0x1fec3838823108a 0x120e07c84830d2a) (w 0x396c4e886a70b8d 0x1b042d346a7876a 0x3e408a81290906 0x23cc28f855302fa)) (q (w 0xacc039804d0096 0x5f47c988a482fb 0x69a0bec8f30566 0x13402588f30aa6) (w 0xace12284e6834f 0x234c5eb834912f9 0x142441c4483907e 0x2d7c67b840a89cf)))))))) (q (q (q (q (q (q (w 0x1a641ed8ac91b5a 0x1a441a482b710fe 0x20fc469848317ae 0xf6e039804d0b66) (w 0x39c3de8e6909cd 0xb5413287250da2 0x30d2132c8430b96 0x1a6435786050b76)) (q (w 0x1a41278265056e 0xd24147828900e2 0x215c42183150d22 0x154c71880730b66) (w 0x1fec39a87f1044a 0x100c34a87f70fce 0x134121824507b6 0x250441f426591e6))) (q (q (w 0xfb2144c6950ff6 0xa2483e8857062a 0xf043fd87770e0e 0xd944848e310d2a) (w 0x1cc026851f0aa6 0x5f447981a701f2 0x1a9c1be42898096 0x287441c81611b9a)) (q (w 0x1a441a48279062a 0x210c13287bd10ae 0x4a408a85b3107e 0x38c434a87f113b6) (w 0x23cc28f81a70512 0x1342a9817d00e6 0x235c4a042658096 0x99485c86950ff6)))) (q (q (q (w 0x154c0d380f91c62 0x134025817d11e6 0x3e41b0417d80e6 0x87444e883d2172) (w 0x23cc28f817d0442 0xbc414e417d8096 0x6c15b8be31396 0xd341a5879d034f)) (q (w 0xc3c7bb42658ce6 0x1a4449c89068513 0xa2407c84f50d02 0x34ec826884504ca) (w 0x2e6c7bb8fbf2006 0x16cc11e90d70aa6 0x5f4479851f0bd2 0x996039804d0096))) (q (q (w 0xd341a581a7080d 0x437c18741a78ce6 0x69c02585530a02 0x3efc479823d1eee) (w 0x16cc0be85e92006 0x26c20d3c073009a 0x3e4453783a3072a 0x1fec3fb87650fce)) (q (w 0x2cac41b86950782 0x172c692828110a6 0x2e3a144c0f90bd2 0xf0c3bb87071296) (w 0x246434a89170ff6 0xa244218865122a 0xf41388e3f1212 0x3e408a8127080e))))) (q (q (q (q (w 0x3ddc80188b9034e 0x16cc11e85c30c0a 0x5f4479851f0bd2 0x994039804d0096) (w 0x20f432d887a834f 0x17a42808265034e 0x134025817d0a3e 0x1afc498404b80e6)) (q (w 0x1ce02590a2809b 0x26244cc9009152d 0x12c850417d809a 0x99636b8746834f) (w 0x10bc4d54289863a 0x2822032c13d00ca 0x3fc4bd84550a72 0x16640c2430f9d8a))) (q (q (w 0x246a1edc04b1196 0x24c4371842f9c72 0x109c4b9885907b6 0x120e025807311d2) (w 0x12ec260830f1355 0x21dc03c85711542 0x25cc4a8899111d2 0x1cc6ff84270096)) (q (w 0x157461b44838906 0x197c4cc44e79862 0x120c02589730096 0x35a418788768907) (w 0x12ec26084cb1066 0x1e444b89ab1542 0x246c71c88591ce2 0x264447485710dc6)))) (q (q (q (w 0x109c039897312a2 0x5f6025848302fa 0x2622187c4bb18fd 0x29020bec04b02fa) (w 0x147c42c44838776 0x3a2a27ac04b02fa 0x1ddc53883ed0d66 0x246a284c7930f12)) (q (w 0x3a3c27a8e551f4e 0x23a4039817d0aa6 0x38ba27ac04b1312 0x225c4198cd703fa) (w 0x41b46df85670a12 0x24b44988315152e 0x147c4cc885900f2 0x23a44c4842709ea))) (q (q (w 0x1cc0be85530096 0x1d9c47f86b689eb 0x3abc26184bd0c12 0x1f8c4068e1f0c9e) (w 0x18ac7848a710fa2 0x26244988999062a 0x25444c8897f11d2 0x5f427a86c10d7a)) (q (w 0x4fc4eb417d8096 0x2d1c42c891b00f2 0x232c2b8818507b6 0x3cd20c2c04b11d2) (w 0x1cbc5488c7f088a 0x1dc425d89b313b6 0x31dc2cf8ebb0eda 0x2f5416a87c7212e)))))) (q (q (q (q (w 0x25441e08db70ae2 0x37fc43b88cb1322 0x5da1edc5710096 0x23fc56d44f5a1ba) (w 0x263c42a8f351432 0x1f2c3bb87070e6a 0x2c4c5ea85350b36 0x225c27a812d027a)) (q (w 0x38e442c807913aa 0x15c41ed891b0692 0x26444a881851262 0x21dc474897f1196) (w 0x5f4039804b1bfe 0xf6e02590a6830b 0x1efc5318db91235 0x1e46a0859f01f2))) (q (q (w 0x266426484e710b2 0xf6c2b8804b11d2 0x25cc0c2804b12fe 0x1b6c30341858096) (w 0x1f9c3148f1f213a 0x176c4d989db1536 0x10dc3df87c30f8a 0x14d464f859d091e)) (q (w 0x92401e82cf0d5e 0x25fc4c8895112a6 0xf6e2b8804b11d2 0x225c0ce81f90651) (w 0x373c4ec854b193e 0x19fc1a683db000a 0x28941b186790cfa 0x28dc73b891b1746)))) (q (q (w 0xd5402588cb1c72 0xed460343298ae2 0x4b409f8c431236 0x26cc4ed85f71b76) (w 0x167c20884150f7e 0x216403c8d151fa2 0x15c4365907b0652 0x23a44bf899112a2)) (q (w 0x12c4b989990992 0x6140be85f500e6 0xca65e18ad080e7 0x2a843df84232149) (w 0x1edc5710b3e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949194611137382822494212),(3,130307430326419),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,1040433780048076967),(14,12102523333613684621382),(17,1333091880732368901),(20,515044718053547161499015979150),(28,9335092931777203462169),(34,10551960982613777399815),(37,16979533911),(38,1157564208629350464),(44,74357498236005667501695111),(50,3800452665380647936007),(54,1261037035473543173),(57,9335133490566961365079),(71,92369178460297),(72,131956429430928),(75,47193029724323313617874886896212115460),(81,4784029853368242547699010352811820169511895044),(89,67962582286406772106685809587392741382),(99,62871780468320326447669384),(101,2251609936497483573855380341899308),(108,126457663250599),(122,549711270910478344857154977934),(131,1033125766064871907334),(133,8117288055794293743763),(134,115465919294318281243607103),(139,8117288054694513614981),(165,8412530502476195242009),(166,716156463525953656),(170,279808000370424893023302664236),(171,76167972019532010070442038),(172,40047537162667575893057693577821429896),(181,7896021713497137275014),(189,1008912431551160473),(190,1139537164864127063),(193,2150128559605231334346751075393563),(194,9445872501804374491223),(202,9224227823600260079763),(207,1004404982089474194),(209,119860592836685),(210,360326454774497288),(211,139103522447413),(225,66499000473372251483439244),(232,105015575683230),(236,8228238736214193242252),(237,1139532766213562525),(239,421967749017621098016838501415330152333316),(267,20871757886),(268,1697879602057478152),(269,193520556802065),(280,2150175605558518084890695901233196),(281,10773348927599370608644),(291,810742502202318980),(292,1026915284316102788),(293,1026919682362613892),(294,4169401061505099030553),(303,108209708004933900502892550),(304,10847144907794660253702),(305,10847144912192706764806),(306,1373656164356964396),(317,819750800968704134),(318,1035923583082487942),(319,1035927981531652230),(322,120960708673605),(323,1540284404713578521),(324,277330607474187983474303238160),(330,391848905400516633),(339,307041168638452088749129302044),(342,544992184123187241),(344,194070312574998),(345,1062975421308903557),(346,8117454689530262225029),(347,102266259734690),(353,74357461157846294518292615),(355,14647106643980540108804),(368,170427993677839),(372,126941380316464785496784910),(374,9445872497404247556256),(391,519969070893764613792769714392812256346156),(404,4888632709275874734664434605785233),(416,210014103412795),(417,130868618288730361684992008),(419,66528037576798),(427,5192893613643958084435200611426424),(441,104465886920854),(445,2892057),(449,13024392226159095652360),(451,1878035133500973082),(452,66527366488151),(454,1108009767241474203),(456,124807321968794),(472,1720431688813174823),(473,307041168527758110209454997532),(476,1026940575633997924),(478,122113314206249757130022941),(484,210013029621791),(493,277329399987385562073420627976),(499,66524816007190),(504,3800466176181140906009),(510,9445602257236141539471),(512,80273342496835),(513,8120721449),(514,188022797295683),(515,887298196832829572),(516,896305396087570564),(517,950348591616016516),(518,124804368744580),(523,1459221259950268420),(527,125358017388676),(532,51682885181447),(535,99516070953014),(536,12027736550504854511622),(541,126458200178887),(542,117661570228358),(543,126457663250566),(554,15053020595190753755202),(556,923326993851793540),(558,196819494101039),(559,932334193106534532),(561,13577312588992682000429),(562,986377388634980484),(563,1585329197751713884),(564,65894242622850078675615876),(572,70126220825223339737153670),(573,1044961022799651021),(577,2150158270771006118245676999884844),(579,8412706204990445977757),(589,74357129229057799958372487),(590,2398355985746165399560),(591,1612482187558133839),(592,227056735150159),(595,9445818463007429746864),(607,227072774250575),(616,1335348),(626,1071984270166769830),(634,436896994288648200),(641,1261055727171215367),(642,202326246514768),(646,3468379737509561810964),(660,1139532215585316984),(679,139104060399773),(684,77380144799411770892746909),(689,9335115471767049961634),(694,1585320401323122719),(699,1585320400517718047),(702,1139532215585505332),(705,1013432525396369528),(712,5192853998051469872759626200776862),(718,1585329197751697495),(724,76472970819338938034225314),(730,15436906723),(744,60480052248614),(751,76473450290564168848580770),(753,14942159953224739758086),(766,1000352269977598010409148071965),(767,18610530701354691351287750754771795977),(768,262474118076930293647676858374),(769,508945242477723665),(771,67798376576657329583401236832008650818),(775,8032745361071041046989189721571369),(776,13429788191944442740780),(786,9445872497402972512418),(787,1135039063399170220),(791,13577312601638340788271),(797,1000371008069493576934296526877),(802,131957436039342),(803,131407076245678),(805,3800344553700622368776),(808,15680241429891399680048),(813,544983388030165017),(814,122414069709916001290829830),(815,62129319977047),(816,123625283051928447866822660),(846,138555311210682),(870,1751936540138848260),(871,436879402975092761),(872,1769950938648330244),(873,1914056232663285768),(874,7121235940555177058457),(875,1751958533056086060),(876,1823994134176776196),(877,1842008532686258180),(878,99516138307731),(879,23019110462),(880,3800421130838347137049),(882,3547445),(883,154485075001366),(884,3318029),(886,3318031),(887,247718872306884616),(889,3547409),(890,119998505593084561080967172),(891,3252501),(892,1153027619291398207),(893,227055459901495),(896,3449113),(898,3514649),(899,3547417),(900,3318043),(901,3350811),(903,3416349),(905,3514653),(906,3547421),(907,66498852615657145986392072),(908,423372451913875478),(909,3547423),(911,61151141169389175156961632586230472721),(913,3350821),(915,3252519),(917,3350823),(919,3449129),(920,3481897),(922,3547433),(923,1769972931565568044),(924,128452426897000134244352014),(925,1783483730447679532),(926,14352044320389790793794),(927,1819512527466643500),(928,1842030525603495980),(929,14499618272979467206722),(930,307041169708493860410606764060),(933,18610368442077862137924355328336510980),(935,11252991316006586122306),(937,2213847999418284015624),(938,3449141),(941,2150190453584585897409895756611588),(942,2548009),(943,3449143),(944,9335065932172423872669),(946,3547447),(947,14942340130748496445506),(948,1441187617906696221),(949,4058720593213074628633),(955,3547457),(956,3252549),(958,3252551),(959,3318085),(961,14462706768234515324934),(962,3318087),(963,3318109),(966,3023177),(967,3481929),(968,197367706468360),(970,80273342496875),(971,756685010740740136),(972,14610298737421724516418),(973,1026900988382969956),(974,864771401797632064),(975,1134987379439861884),(976,1080944183911415920),(977,963850593599782998),(978,2271892347914856037619194541916176),(979,77379554490089513994674321),(980,227055460081734),(981,3449175),(983,60479448473670),(985,819735405523927094),(987,2515281262251981717995589676318748),(988,1035908187637710950),(990,684627416702812184),(995,194070111068215),(996,1008886589873487968),(998,9445818439365110784145),(999,3449191),(1000,3481959),(1003,307042076661112988414421516332),(1007,810728206269186100),(1011,3481969),(1012,657604719426961424),(1015,1463706163987136516),(1017,3449209),(1018,10920981420936351916049),(1022,557135889458790364289495687303),(1023,7268746835602909044870),(1024,3416445),(1025,4422080338314117699579800034803847),(1027,1724940787072729168),(1028,544988887064698905),(1035,725163654659670032),(1036,74357498236005668575559814),(1037,119860593524856),(1042,824242854582845560),(1047,13208949713052497395752),(1048,479170744036687511012086748975743252226077),(1053,1657456062096048208),(1059,548888),(1060,1860034479222349855),(1071,8560329705973257527462),(1076,10330987421572742193174),(1079,125354795540508),(1081,1477224662806372377),(1091,711649014467035166),(1094,3456929962904943368284155977807455041161191446),(1097,1026900988382969977),(1101,138554573168781),(1103,1139543210634780829),(1105,990907379897245849),(1107,138003474841748),(1109,1396149423549374502),(1110,463918594536169494),(1111,210560637919254),(1112,170427993546774),(1115,62870599741582824055120008),(1117,175926223011871),(1118,74357719601440902302318798),(1119,262463237744553761983627837444),(1120,125906229469332),(1121,47833453879327),(1122,8781695141208258961583),(1124,124830852181167595464671319),(1126,1000352269977598026352737722397),(1132,1080990366486618164),(1138,732949363068065805943653335046),(1148,124825649622825273462874167),(1151,1819512527936544812),(1156,1491011),(1157,138553766936697),(1167,9482765956958927716392),(1168,16913301625),(1179,193520556761167),(1181,15302295673),(1182,46525129951315658936051423037645537286),(1183,1337631218984419376),(1185,227053312335894),(1186,188022595969046),(1187,76169447826614099730939934),(1188,9445602261083559821457),(1190,193529012559952),(1191,12102055019730140971016),(1193,80273342496888),(1195,968361341193584760),(1200,10330568524685056909337),(1204,1720435537103675423),(1212,76473450290563068531589279),(1213,15089828501747556081668),(1218,732948758531360015135107252228),(1223,175926222905385),(1225,125354527105048),(1231,188023401332823),(1232,76473782525577637195653173),(1233,3579091739243838603272),(1234,1107989974220185750),(1235,210013029589023),(1236,16912416869),(1237,3468379737509561810952),(1238,3579060201952221798408),(1239,108313439240333),(1241,3383639),(1242,180875971715094),(1243,74355948493304299130699863),(1244,3800452665381587591190),(1245,3383607),(1246,154485074944022),(1247,154485544902678),(1248,279253415144636436),(1249,210013230915615),(1250,1062977070778040357),(1251,170427993677865),(1252,421967749281312230811706925688909971111940),(1254,1261055728110739476),(1255,210014305050686),(1261,3383679),(1262,66498188879685052448088209),(1263,14906410421716555104297),(1264,5838921759),(1265,981885336094474395),(1266,194071185047614),(1267,8744567407048492089396),(1268,1153060609405583580),(1269,9297884160865784561694),(1270,869299742987010207),(1271,29319845686868234897358860),(1272,3137913),(1273,725145517147291678),(1274,2271904730338006202848682145497134),(1276,125359358943328),(1277,53332622934078),(1278,210562987049040),(1279,8120942654),(1280,51681409089596),(1281,226505905651792),(1282,4058747618660606066710),(1283,9335137996365948010692),(1285,3514721),(1286,2892097),(1287,176478126587984),(1288,968378385771675798),(1289,18858360894),(1290,53331683164191),(1291,4169401061503622676521),(1292,14905446628856040898589),(1293,210013029670967),(1295,35738154885158),(1296,35737819283494),(1297,57429843203460139597349006),(1298,16577372308),(1299,869296994543542434),(1300,175926222970928),(1301,9335065917328211648672),(1302,4169428067157797052441),(1303,792355980832859738610583740464),(1304,6678405983749633261592),(1305,14906410425567597305916),(1306,4169459615997910106160),(1307,84122639728692),(1308,1153060609002873052),(1309,140754468831411),(1310,819741999438700567),(1312,262470492037476332793191841836),(1313,968374537145360519),(1314,12147990675),(1315,1482899),(1316,7121298998646541639825),(1318,869295344739147911),(1319,1107989974219931795),(1320,9445872497403173912738),(1321,3579091732649453535280),(1322,1720437186975481918),(1323,105015844151461),(1324,3416373),(1325,1153060609002799309),(1326,1153060609002676381),(1327,15301845112),(1328,855784546259771542),(1329,12282405012),(1330,12282405021),(1331,495447640419844144),(1332,51681409089584),(1334,140754468700269),(1335,66524816064572),(1336,3383655),(1337,9335052421375286984858),(1338,508963387104280624),(1339,227055460081686),(1340,194070111248406),(1341,53332153073686),(1342,968374537145335958),(1343,175926223011895),(1344,170428664832038),(1345,227053513662502),(1346,106114617499808),(1347,2629929),(1348,37222724788103240020365959704943403144),(1349,554661822473859659052858130574),(1350,1396163717603188761),(1351,9076816018191838306482),(1352,188022998622278),(1353,14362542177),(1354,3137879),(1355,62129319952471),(1356,175926222913567),(1357,3449161),(1358,3579091739247529984008),(1359,436899746759098376),(1360,436900846270726152),(1362,51681207705638),(1363,5829855722268025618455),(1364,83572547723273),(1365,125906363785389),(1366,226506979418206),(1367,76171182117838041390874820),(1368,4990067043843388858169645962961063),(1369,7047444454062500708488),(1370,170427993546777),(1371,423386199097917508),(1372,10920783262552881692677),(1373,100617461989524),(1374,8560081976655388745861),(1375,1139531116677685405),(1376,9335160511064274591891),(1377,1004420928095117432),(1378,23690199102),(1379,53331683188767),(1381,15302656096),(1382,3514711),(1383,9335097462319832539309),(1384,66497340275412816878534801),(1385,1720513058646966366),(1386,12148162693),(1387,193521630584926),(1388,194068164886588),(1389,3579091739246523301948),(1390,193521630584924),(1391,3514697),(1392,34155733378734739530481672),(1393,4169401060401426366472),(1394,1153027619291390109),(1395,153941761531912),(1396,1585329197751713809),(1397,1787965337157812228),(1398,140750441799847),(1400,4503148070054836992469201363058833),(1401,119696643127111072944242717),(1402,117658348167263),(1403,1697904892637011999),(1404,8892402629997260054577),(1405,12282405028),(1406,9297875169613139968124),(1407,4169401048307872243732),(1408,12101573072442370629657),(1409,436899746759081992),(1410,1477242806694625348),(1411,12101528030948404568089),(1412,4169459615997507649616),(1413,75566055071195379098968221),(1416,180871340654600),(1417,8523220018653901873302),(1418,2398355979149095649288),(1419,92368640614409),(1420,154487894016080),(1421,3579082725447514095624),(1422,981897982156210240),(1423,9335097462319832473764),(1424,2150098845719558013830939430526982),(1425,2287643984011888607240),(1426,1585329197751574557),(1427,391851654179504150),(1428,163279154626568),(1430,1261038134985170951),(1431,26296534932597334048186376),(1432,2398355979149095649300),(1433,563003285842878534),(1434,1477236207812550661),(1435,1139537711398584407),(1437,12987016795678822875185),(1438,194065480204296),(1439,1044961022799282309),(1440,176473294159880),(1441,2398346971949840908296),(1442,153934379556886),(1444,226505905635415),(1445,3568500366793346693032449944603238202729480198),(1446,10920927384338228887577),(1447,990879889623326867),(1448,62870636653085369849487502),(1449,3579091736498750930966),(1450,360326454774513672),(1451,72845455256526777146785932),(1452,67102504256071074493677710),(1453,53330676514847),(1454,963862685744357416),(1455,1126035161940942995),(1456,6567757048903082606739),(1457,100615985537171),(1458,824246153520529555),(1459,8855139752659871146012),(1460,176478126571600),(1461,594278926303732231058777817224),(1462,9076870067985174544455),(1464,8117553768722198667412),(1465,188026622500934),(1466,1441187618913329169),(1467,508966137829384233),(1469,1661854653530554376),(1470,1441220604597764125),(1471,210012559908895),(1472,9445818464106941358256),(1473,163279154610184),(1474,216195324652494868),(1475,1333091880732508185),(1476,13577312604387119996945),(1477,89168609670513698986409990),(1478,28412155085388391460806675),(1480,1477242804882251784),(1481,72845455265533977341075592),(1482,210014305050718),(1483,4169459608299785142320),(1484,197369921331294),(1486,968374535333118072),(1487,2941257),(1488,4169401036213244305413),(1489,125356876406952),(1490,1107994922022486151),(1491,1139537711398125655),(1492,131957435981998),(1493,8117346605888185802900),(1494,33551491928950896100589612),(1495,1333140808999944228),(1496,508966136084504593),(1497,62128246087728),(1498,210012559826975),(1499,196820165517382),(1500,1657386792527913008),(1501,9445818439363231744159),(1502,1135024764445753439),(1503,423374103261962269),(1504,1153027618351866001),(1506,1153060607593193620),(1507,30527775260712291088408584),(1509,544983388365709337),(1510,196825936879654),(1511,77380587498733948122742934),(1512,139104999973057),(1513,633901773084789917900367741088),(1514,9445872508950931685538),(1515,47833118138393),(1516,544746211905130189792035971220),(1518,1153060609606951141),(1520,74357498236005668643004591),(1521,9076843046387410083975),(1522,140754468946077),(1523,8560320698771720708229),(1524,15235195044),(1525,1477288987256954888),(1526,609136323133350497794323972231),(1527,124806717800596),(1528,1067447680156934276),(1529,8892371100950437871782),(1531,1612349146651090982),(1532,86869472370743),(1533,792355980832859729808786325543),(1534,1031423832416747653),(1535,1108016912255041711),(1536,1107986125795221654),(1537,140754468921580),(1538,4169428079253095849992),(1539,1040435979809628310),(1540,963870386419851397),(1541,12101951378110745485337),(1543,8191178623676855869590),(1544,8117310574342186369157),(1548,68916889100670197430460564),(1549,77379554359460933129224351),(1550,9076870068535266418886),(1551,869295344537821334),(1552,596749970605233053198351302801),(1553,9297978755151536250903),(1554,1130533264211607716),(1556,8486322015906839584791),(1558,99517748977817),(1559,1477242806694608904),(1563,9445872501804106162344),(1564,869296994543485073),(1565,14647012062339038109700),(1566,106114684551231),(1567,1612349146650828841),(1568,1612350795918270505),(1569,210013231210558),(1570,123314603042287727034376258),(1571,139104060407987),(1572,869283249304879120),(1573,10920936392636995239944),(1574,16913301624),(1575,25635987503),(1576,1261030437598470149),(1577,170980568129567),(1578,279253415144636424),(1579,1441214007528095785),(1580,227056064143447),(1581,9335137996365679403184),(1582,7932901679850289528979),(1583,968373436358566035),(1584,9335079421529151504541),(1585,4169428084750654341168),(1586,2292152469761101051449611259158536),(1587,212945636025492529259076435972),(1588,227056064061462),(1589,210013029539887),(1590,360325355262885896),(1591,1396149973036507155),(1592,968380035039142047),(1593,7932969245937045520414),(1594,3088681),(1595,193520556793885),(1596,62870636594536924620849285),(1597,74357719596934553157623974),(1598,9445872497402972569762),(1599,63472786966907651102848931733105393708),(1600,153941627314184),(1602,175930249584699),(1604,108313439338637),(1605,1657454962584436816),(1606,125356540370998),(1607,1261038134314082312),(1608,725166955476254736),(1611,193520556802079),(1612,1333088032240345093),(1614,1720435537305067551),(1615,139103053660280),(1616,125358687854678),(1617,5111763974927156791759565879345288),(1618,6383334645262242160775),(1619,1153060609002873019),(1620,62870046294216368882516103),(1621,2398355975300804935697),(1623,277330607695589446404865884176),(1624,170428262178854),(1625,14905446628855839596585),(1626,180333127974920),(1627,9298127387684947132540),(1628,1396146124343336982),(1629,8412706209390170570900),(1630,196819493773319),(1631,13209309965286008930351),(1632,1261100262693740564),(1634,66522131365896),(1635,80273342496821),(1637,168797668150216573936684183442075429158916),(1638,9445872497403442266260),(1639,25636462686),(1640,210013029670971),(1641,66522131382280),(1642,120960709066900),(1643,1477224662940590105),(1644,1720568578212347983),(1645,125354929758238),(1646,12148048029),(1647,19949194611138482535448580),(1648,108312969494662),(1649,1477234008655077393),(1650,2433145),(1651,968378385771700374),(1652,9297974246605583335548),(1653,66522131382292),(1654,544961945942654993),(1655,14508622630532926236950536),(1656,1771072098453726330888),(1657,3088713),(1658,120960708026389),(1660,4462669912998029629435390536597644),(1661,990910128676315293),(1663,74356870862035935812698271),(1664,210013231112254),(1665,40047476325349842108685269237264162951),(1666,72845418376549429549342860),(1667,8892371093253319286929),(1668,9445602261084029599904),(1669,277332120402588641210264829996),(1670,8892375605650314944687),(1671,981902380337037398),(1672,1153027619761291439),(1673,1153027619761291423),(1674,436900846270709768),(1675,238052656554043),(1676,2398355979150169522184),(1677,702630269400129597),(1678,170428664832022),(1679,238048629997628),(1680,1333157301674344456),(1681,227053513662486),(1683,14942340134597927993410),(1684,14610298741271156064322),(1685,238048428613670),(1686,60477502111792),(1687,163281839251494),(1688,463922443028193327),(1689,3579091739246523285552),(1690,1080987069898653895),(1691,1585335794821480477),(1692,1085473625552068770),(1693,1482915),(1694,9076798001593969721415),(1695,9076798001593969074199),(1696,3579091732646768836616),(1697,99515802632220),(1698,7932915186250788618268),(1699,11990775497364351410180),(1700,238047958655001),(1701,896315842521899142),(1702,609136625549358428175966994566),(1703,495449289687171103),(1704,3800322043399738040328),(1705,2941209),(1706,8117490718327281189009),(1707,72845455265533977341075596),(1708,12148162717),(1709,53198639737299335484866695),(1710,71335072983983904251068580),(1711,53332488470559),(1712,7895918079571503816727),(1713,1400642026651025416),(1714,1585447395251576900),(1715,153933305790471),(1717,1396151622303997977),(1718,130307430326404),(1719,14905446626656480772125),(1720,15089945617330784911409),(1721,421967749342159459622661945971799740268548),(1722,196819494248527),(1723,7674638256168252850309),(1724,1441187618913361937),(1725,207264452165712),(1726,193520556818449),(1727,13577871053490833858601),(1728,100616454529047),(1729,170437120548886),(1730,76472859994752709356159124),(1731,9335178533710866424028),(1732,9445872513900143747292),(1733,1589832798251614288),(1735,3800466180030908203016),(1736,58337718276893112024162344),(1737,436900847076171798),(1738,9335137974922383736992),(1739,4169459609949858037808),(1740,138553498476640),(1742,1139548160047939757),(1743,1139548159443607725),(1744,120960977502356),(1746,8892375604550803300525),(1747,1585320400987488287),(1748,1085497268072390820),(1749,5903665252851260727429),(1752,1540287703718486038),(1753,633899657538392573542959300776),(1756,1860039978256883737),(1758,4503234732205480656826965045690510),(1760,1477242804748099601),(1761,227054990180374),(1762,463918595743858696),(1763,140754468831457),(1764,60480052510807),(1765,9335065917328345809041),(1768,1261037034668236822),(1769,1441187618577842207),(1770,1544788004341030967),(1771,633901773564526867603422183583),(1772,5829711612579991445559),(1773,128108541542441),(1774,68009715161149554038136982),(1775,1441187618577883165),(1776,2891897),(1777,76473450434700800018342033),(1778,74357129229057803783684231),(1779,66525151657992),(1782,139104396026081),(1783,139105000063133),(1785,15053034108739421585474),(1786,391851652166107156),(1787,3579091739246523244575),(1788,292768064666525718),(1789,1441187619047546897),(1790,3468280650071825137689),(1791,140754468380829),(1792,74357461301979076927676551),(1793,9335137996365948010660),(1794,153933305790481),(1795,1720428389808480311),(1796,8191075032088661450767),(1799,262474118076966323544475885574),(1800,3137657),(1801,8302025731200729170068),(1802,1441187618913443871),(1804,1040457421158686884),(1805,1139548159779504321),(1806,2695489),(1807,13577312605486631624745),(1808,210014103412791),(1809,495449291633590334),(1811,72845344589573134576918664),(1812,66524816048183),(1813,1031424932129702021),(1814,1031424932129742981),(1816,1139543212245655772),(1817,7932955736241568268438),(1818,14906410421716555005996),(1819,99517749035161),(1820,12282405017),(1821,10920936384940078211079),(1822,74357498236005667501957255),(1823,125906363785385),(1825,15089914069593136472110),(1827,131957436039345),(1828,125906632220841),(1829,140754468692125),(1830,1040435979809603750),(1832,262470492037476332793527459884),(1833,71335183677961894102401192),(1834,463918594066292761),(1835,1139543212715376833),(1836,981897982155882520),(1838,589329584920166268654061821960),(1840,792726454291046533),(1841,8560068465856640852101),(1842,8449626711987856973988),(1843,170981642264638),(1844,227054990139423),(1845,1153054008711561385),(1846,227056064118871),(1847,3800466176179328770070),(1848,3800466176179530096665),(1849,508960090381402120),(1850,180333933281288),(1851,12148162713),(1852,1540278906014343187),(1853,210014103674967),(1854,508963386433019926),(1855,116010624778388),(1856,108209708004933900502892567),(1857,2547833),(1858,1540287703248216083),(1859,62128917241878),(1860,1612345295138857007),(1863,1153060609002799277),(1864,1540282755445891091),(1866,1657386792661942317),(1867,9076667379610442629270),(1868,1139534413736312985),(1869,16913301628),(1870,227056735281246),(1871,1139532215585407016),(1873,1747451636101980164),(1874,5192923328738667914004297057206417),(1875,2398355979150169522201),(1876,61147003104704680988997221355635703874),(1877,125354124558468),(1878,508963389252026448),(1881,262472003526792244406432153644),(1882,13023761630398553096200),(1883,124809335308436),(1884,1261055726500126728),(1885,193520556818509),(1886,10268639318),(1887,8053768216),(1888,252559716987521837668862312452),(1889,10551960982613777358867),(1891,77380587593311188155621533),(1892,14906410425567597305909),(1893,1134986279256858705),(1895,4169459609949992108080),(1896,1657386792662081584),(1897,1720435537305329726),(1898,1008926177124515936),(1899,77380144848951916751347888),(1900,122113314174702019078856733),(1901,1153060608667254963),(1902,8744747577974843482260),(1903,140754468757724),(1904,9445800424966601416864),(1907,74357498236005668642668679),(1908,8560329705974398263431),(1909,119687567288493311217205314),(1910,13503521126143398363185),(1911,990907379897245829),(1912,9076870067985173766183),(1913,74357719596934552016576681),(1914,3468379737509964488712),(1915,210013029621815),(1916,9335083949869669654692),(1917,6490650879656382514373764449353732),(1918,59848063818106017361830023),(1919,9076870068535266394247),(1921,59847953106111429574983815),(1922,2535563670948496279326200072478766),(1923,684628510845075480),(1924,196820165517399),(1925,1477237308465479748),(1926,20856405592772658254225414),(1927,210013029638203),(1928,16577372324),(1929,309519165997544756919495245870),(1930,1333091880732491801),(1931,10920936392637465042952),(1932,60480052535383),(1934,8191210140627843072027),(1935,1540282755446136851),(1936,62870046285209169761992837),(1937,508963389251911711),(1938,279807395833728110513388732462),(1939,2398346971950914674708),(1940,126457663250575),(1941,14647012062339038109705),(1942,2150098843603716468584700197396484),(1943,210019539492955),(1944,210013633912911),(1945,188023401308247),(1946,10920927390935567114248),(1948,1585447395251560456),(1950,175926223003677),(1951,4169459609949992255536),(1952,9961593115210722435078),(1954,1157564208629153856),(1955,11363433064927097757716),(1960,1085497268072390852),(1961,11806335077677747380245),(1962,76471790025011701868167220),(1963,8892344059559316570272),(1964,981897982156111924),(1966,1008905832266203190),(1968,14905446628856175190060),(1970,13577312601638340927529),(1971,1035947774888738918),(1972,8892375604550803234985),(1973,981897982156013608),(1974,13577312605486631723077),(1975,59243416400319521383055493),(1976,14905446628856040955950),(1977,6198808639032118452264),(1980,53199193144132843315757192),(1982,6420241645857945133211),(1983,8892168410377017901201),(1985,860288145685758111),(1987,59848285192545700758487175),(1988,79172890468361),(1989,7748727293939270622022410609287230),(1990,869299743725289634),(1991,1040432131384615062),(1993,12282405027),(1997,9335065917327406284959),(1998,596741507091464576815783280772),(2004,76473450434699699634307231),(2005,1261021641035644935),(2006,1477231810236170308),(2007,77380144655278989355794592),(2008,824246153117728888),(2010,194065480204308),(2012,235303072489566),(2013,3800466176181140906025),(2014,74356280534697629862477956),(2016,74357830281905344559308966),(2017,1013429776952729720),(2018,9445872508393927114780),(2019,77380144848943670346776751),(2020,53332488675350),(2021,436896996973273110),(2022,436896996973273113),(2023,752181411314696312),(2024,62128246087688),(2026,9335137994716478775460),(2027,125355600846888),(2029,869299193499590801),(2030,202864257908784),(2032,99517480640660),(2033,6530656365481761644561),(2034,140754468831389),(2035,4169256928720676110353),(2039,1112516666678870180),(2040,9297983259302731743356),(2041,1585329197751697425),(2043,4169256927621164466193),(2044,1333091880732508167),(2045,100066162311255),(2046,9076622340864584392851),(2047,8855486619450369974439),(2048,4169401061503622692881),(2049,1044962122512277637),(2050,837766848812695697),(2053,86869472436311),(2054,1860043276791570457),(2056,47830836387860),(2057,6641535013599545688116),(2058,4888635188480499354405059534512278),(2059,307041168638452088749129244700),(2060,5903647236803349586055),(2061,1477234008789229576),(2062,1261055726500126740),(2064,117661570228367),(2065,1477234008655208465),(2066,1914091971422199856),(2067,9076622340864584360083),(2068,8818584112559025389730),(2071,6862963503626974257287),(2072,2292187139941215097370564656316460),(2074,1008906378532282399),(2076,1008872294812803159),(2077,8560329707621518287023),(2078,74357793388417197140197542),(2079,505137873562217585139392815236),(2081,9076838540037728886919),(2082,6641530511650326749316),(2085,77380587593330981445443746),(2088,9445818463007429484711),(2089,549700692145365843807275499662),(2090,3210012722241009295368),(2091,1771072098453726330897),(2092,6287809447624055307756440889163798),(2093,433311053604868139712348897324),(2094,512560070679870683213390626860),(2095,9445872502353861918882),(2099,3210026233039891406856),(2100,3579091732647842619412),(2101,4169401061502011777044),(2102,391851652568784904),(2103,13577312597240294400048),(2104,122113314206249757130080309),(2105,76473450290564167573381265),(2106,1261055727171264537),(2107,5645361291824506896504),(2109,16980025501),(2110,10330568524684251570196),(2111,3210012722241680384020),(2112,500916249433740749382317311395753122725932),(2113,463906499774046249),(2115,9335137994716478873769),(2116,153933305774097),(2117,1130507972356915350),(2118,19647332181198187853430801),(2119,77379554490089513927573649),(2121,633893310308972276954982228088),(2122,3023159),(2124,10200981528),(2125,124807321936022),(2126,12101573074643205824517),(2127,609121814252470065181958070422),(2128,15301804085),(2130,124825723405301817501294636),(2132,423386195406520339),(2133,122105677222671446914342965),(2135,14906410421716555104300),(2136,15033630807),(2137,10201342039),(2138,8523265057398753345686),(2139,193520556679197),(2140,66523205148692),(2141,633901772789642017668414570641),(2144,11807303351597028188180),(2146,633901773564526867605301248160),(2147,990879889489010821),(2148,1459221261091119108),(2150,74357461319989076585472166),(2151,1333101226581327889),(2152,67103020796430335752716433),(2153,68009715161141307633746065),(2154,512564606734553706001419346056),(2155,1139536614974398628),(2160,74357719601440902302130351),(2164,125908712800453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa220ad0a50f7d 0x14264c784e79432 0x26cc53b8661085d 0x115447f85090eda) (w 0x130420a8c770ece 0x8bc11483db0976 0x26444bf88e90ae2 0xc0c187422992a2)) (q (w 0x3cd485b859f18ee 0x276c3978a0b051e 0xc3e3b687710eea 0x31dc3b388ff0a11) (w 0xf6c25d84c1082a 0xc3c1edc7690ae2 0x25fc4c889510452 0x10ba114c57111d2))) (q (q (w 0x375478f44158782 0x10be2b885090db2 0x29dc50582c715e5 0x246c217876d0eea) (w 0x1c403484151c72 0x26444a885cb0452 0x28a034c57111d2 0xc3c4d989db045e)) (q (w 0x1e42b8876d0eea 0x1e427a813307b6 0x41ec43b806910b2 0x26444a8817d0b96) (w 0x240c02588e912fe 0x1cc324804d034e 0x1a60258973030a 0x13d2039c7c70b3d)))) (q (q (q (w 0x4fc58a40a380f2 0xf0446941858782 0x5f461b8b36834f 0x1a428f80690aa6) (w 0x24c40c2891a8453 0xd8a0c2c04b10b2 0x225c1128fb10252 0x276c3988b7f051e)) (q (w 0x4b40bb86fd0e06 0xc3e42c893111d2 0x1cc43ba8bfb170d 0xf6e18a87030e0a) (w 0x181c1f686b31199 0x1cd44ed87730fda 0x894147872d0e62 0x4f44bd83630bc6))) (q (q (w 0x3304628817701f2 0x26444a8830f07b6 0x6141a486911fa2 0x24c418a885900f2) (w 0x10be59b804b11d2 0xc3c44b83db20e9 0x10bc43b8c6103ea 0x6141a4869112fe)) (q (w 0x24c418a885900f2 0x12c47486bd1332 0x2cdc03482290d82 0x1a6034851f02fa) (w 0x14120c2c2070b61 0x2ff2103c98d0992 0xd0c0bc42298252 0x1a1c47e430f8e0e))))) (q (q (q (q (w 0x13d628d895e885f 0xfda282c63d1839 0x5941bb42918522 0x1adc2bc83b51122) (w 0x276c34985fb199e 0x257c4c886950fe2 0x13d4217896d0692 0xc5451a442f922a)) (q (w 0x10be217899089eb 0x2cba284c337056d 0x96c2e843bf877e 0x1a5c35645998796) (w 0x16c602589228b4f 0x2b7c0bb8d3f0899 0x17de3fd87f90e0e 0xf7a303c68711e9))) (q (q (w 0x1741be43df85f6 0x23d4343896480bb 0x1a9e6848bd28cc3 0x5f63538b3702f9) (w 0x2bec1218f8d07f1 0xfec7f188328d4f 0x26244cc8f8d2176 0x1ac4718861f10b2)) (q (w 0x1a9c59b804b0aa6 0x1b04684817d0d82 0x1a9e02588ca82fb 0x386c57d88c90c49) (w 0x1bf42138989174e 0x1b0403a8e051356 0x4e410788330aa6 0xf944f9858110b2)))) (q (q (q (w 0x1a9c0be804b0b26 0xdd43368bd082fb 0xfdc825834515da 0xd2436082431f1a) (w 0x16a47c98dcb15f6 0x1a344ad45a99f26 0x1a9e28d89648c4b 0x5f42d4851b0cc1)) (q (w 0x146c71f86068b53 0x16a62d4817d0d4e 0x181e4ad868512c9 0x5f628d85a902fa) (w 0x35a2d4c4ad0ccd 0x147c0be41ab8356 0x198633d85e482fb 0x1a9e251800f087d))) (q (q (w 0x1f7a371c9f10d6d 0x18c435d47c78d0e 0x640b9480d8aea 0xf046fc401982ee) (w 0x215636586b09047 0x284243dc6bf1781 0x1a640ca489187ae 0xaac1578344832b)) (q (w 0x9145f78b3e914b 0x22d629b84549153 0x5dc02080430ba5 0x57c07b4041997a) (w 0xda245cc4f106a2 0x1a343cd48c785ae 0x2326341879e8f37 0x184238fc4cd0e3d)))))) (q (q (q (q (q (w 0x2d6a308c7410fb2 0xe845ad47d9873e 0x23ce2658aa0919b 0x4040b98c690df9) (w 0x23d602588f49223 0x206248ac6131b51 0x36111821f001a 0x31fa10fc4731f59)) (q (w 0x1b8c34a4223857a 0x1a1c71b88a08dc7 0x20f4465821d0442 0x1e4626687909033) (w 0x370a48bc4a3087d 0x24b64ed89cf1b02 0x23fa49ccfdd1da1 0x20ec2f249419a4e))) (q (q (w 0x996132831a9077 0x13424a5ce9d0f71 0x1ada4b7c8cb0d0e 0xf2c7924977878e) (w 0x25f635b864d078e 0x2bc24c6c31907dd 0x17943dc499782ca 0xdbc314862b049e)) (q (w 0x4b40b287b30d6e 0x102c204840d0a32 0x1a3c3dc49b192de 0x147472c49cb939e) (w 0x14642b3834693a3 0x274e4b7840b0812 0x254a3afc75f06d5 0x2cec76a49d58d2a)))) (q (q (q (w 0x275e2b385850d76 0x221c4eb89cb0a31 0xfb41b5812d026e 0x1ddc3b289db1416) (w 0x27543fd87f10ff2 0x117c20484650782 0x272e4b7840b08b2 0x1aec3dc86291de5)) (q (w 0x25bc204840d14aa 0x29a418a87971c22 0x275e28d8ed493ab 0x14640b288870af2) (w 0x117c20484650ace 0x1a4c4b7840b08b2 0x3b524ecc9cb0f66 0x59428c858513a6))) (q (q (w 0x27644ea83c5110e 0x116422f840908ca 0x1a4c4a9896f0816 0x11644e889cb0f66) (w 0x272e4b7846508be 0x37cc1408ff30635 0x1cdc3a085f30e92 0xee430282bf0b82)) (q (w 0x1324768897d0c9a 0x10043ca840d0c92 0x116422f840708ca 0x1fc44ed862b12de) (w 0x1fdc3f387f91416 0x15ac4a987b90d2a 0x1ecc1e383cb0aea 0x275c4e5868f0d26))))) (q (q (q (q (w 0x25bc22c846508be 0xee4347894a8773 0xee64a986950fe2 0x35f47f985751be5) (w 0x21cc55c8c3a9297 0xc6c73e825700f2 0x1cdc3a087491296 0x3b4432682bf0e76)) (q (w 0x2b7c3fd87350992 0x1fdc3f387f91416 0x1e544eb862b0d2a 0x119422f89cb0802) (w 0x14743de896f08b2 0x275a18dc3cb078e 0x25bc22c846508be 0x147466987bc8e93))) (q (q (w 0x9c4e4494b92a6 0x4c45c3828b061a 0xf1c4a583670276 0x1d942db84010f2a) (w 0x1e461787fb0e6a 0x1ef434a87f915be 0x1f1a4a5c9530a3a 0x1ecc4a9812d134a)) (q (w 0xee41da894b02ee 0x1a543fd870700f2 0x1d244a9851d0f7a 0x19123a4c5e90f2e) (w 0x252e2f085db05ee 0x10244a587491d55 0x117c1dc8649081a 0x2b9c4d2474992de)))) (q (q (q (w 0x1fec383831b0f66 0x1ef41da80790d2a 0x1ee43cb83b90a3a 0x119422f881b0e92) (w 0x23224a5c96f08b2 0x272c58e89530d82 0x25bc22c846508be 0xdd41488afa92fb)) (q (w 0xc6c3d942918692 0x252c4a9897d0522 0x119422f89cb163a 0xee41da896f08b2) (w 0x394218dc7490f72 0x149423b8575057e 0x3fcc574864d0ca6 0x1fe43fb8a0b0fce))) (q (q (w 0x252e267862b0d2a 0x221c5e087e91036 0x1e5414887b3079a 0xed44e58b1d0802) (w 0x3b543a487b90772 0x119422c845f0636 0xc5c632429192de 0x2f043f480790992)) (q (w 0x14743de89cb163a 0x116422f831b1daa 0xa443cb896f08ca 0x36ca4bec3cd110e) (w 0xa444be87b30692 0x119422f89cb163a 0xee41da896f08b2 0x132479142918e92))))))) (q (q (q (q (q (q (w 0x272c58e8c71110e 0xc6c76a87490f72 0x25bc232845908be 0x1fa434c8a4892fb) (w 0x1e54324894b0d8a 0xed44e58b1d0802 0xc6c76a87490f72 0x25bc232845908be)) (q (w 0x1ecc1e688870522 0x1034340881b12fa 0x116422f83b90816 0x1fa2148c96f08ca) (w 0xd2c4a9894b1492 0x1ecc1e688870522 0x2c74200879512fa 0x1d243dc83b51396))) (q (q (w 0x116422f831b1daa 0x206c3e3896f08ca 0x25bc22c846508be 0xc6e45786b88523) (w 0xee61fc8a5707fd 0x26c23a4c8c912a5 0x221c3dc868f1d06 0x1adc2b385790c56)) (q (w 0x146c76a82910d72 0x119422f845912a6 0x1a543f889db12de 0x12c464429192a6) (w 0x3b745d585c68f8f 0x22be2aa84fe8fd3 0x17942ed826f0be9 0xa443e38d0e9193)))) (q (q (q (w 0x25bc232845908be 0x14c400947c792a6 0x252e2d984330d02 0x25f60bb8f0d02f1) (w 0x26c636e84ed0719 0x1e438183150da5 0x1b4e2f390751332 0x25924e4cbd7112d)) (q (w 0x1e8a4e5c93117ae 0x32fa4e8c08100f6 0x19742fe445d88ba 0x15bc3b345fd8262) (w 0x2756594828e93a7 0x275e260853d0b41 0xdb2282c4330a09 0x12a406d49d99ac6))) (q (q (w 0x27c610284a981ca 0x24e24fbc6150b81 0x2da45ba4a09862a 0x109c5934a118996) (w 0x12ec5a94a1d84ae 0x1b9c0bb4a358ade 0x38ca51fc06704ba 0x2d7c13782b70716)) (q (w 0x1a3c0af8d0d06a2 0x292e03c8c4a9493 0x19c03780e715d5 0x29ae33c80f694ab) (w 0x11e033804702ed 0x2202cc0591a99 0x17da551c55f0a9a 0x282c2218441129a))))) (q (q (q (q (w 0x15246d044418ff2 0xebc30686a48a93 0x42e0f7810a875f 0xfe41a58d390d89) (w 0x2ae6616894d87ea 0x43a2564c46d082d 0x122c2e44ae78b12 0x1cfa576c0ad1912)) (q (w 0x11842b24aef9a4e 0xdec5a2456588ae 0x1bec3b64b0d8b3e 0x2c3e68286468df7) (w 0x2c562658b192111 0x4aa58cc12d18d9 0x132470f4b1d800a 0x25f246cc90111b2))) (q (q (w 0x1e44398b87008e 0xc5426488f11082 0x1fb439a870711a2 0x322a593c7e51536) (w 0x2c9c46c4b298fd6 0x236647788d10c92 0x2af2593c6831209 0x2e7c2ea4abd8672)) (q (w 0xd9c35c4b2b9602 0x63c7ac4b2f8516 0x2cee18686549673 0x70247ac8f5164d) (w 0x1a3c2824b47831a 0x43a430a8f508a0b 0x2da67da85a096bf 0x16240cb8a6b0a65)))) (q (q (q (w 0x13a427d84f721d2 0x29ae64084fe8a67 0x30ba5b7cf55164d 0x1fe456f8b010882) (w 0x2344220c0790d2a 0x1474420868f09d2 0x2de6480851b11ee 0x1a3c2878ab10bc1)) (q (w 0xd1a287c5e90b66 0x2dfe4808ab18af2 0xd4c2358a8f1eb1 0x17743bd801b003a) (w 0x1bc03386290d9a 0x2b7c3f3844d0c9a 0x16dc47887f90fee 0x108407389010992))) (q (q (w 0x17043028e190472 0x1a3c28c84330a66 0x2dfc440815d09d2 0x210428d88f70a1e) (w 0x3ba480187df0a3a 0x1a545bc85e90b66 0x143e0ae85328037 0x2dbc28789c31101)) (q (w 0x172c2db851b11ee 0x1fc44ed85050c92 0x1f7c52488ed0d2a 0x179c7b48ee92006) (w 0x14ce45085b30036 0x16dc729868313cd 0x6c2f386490b66 0x31ac52049e78a66)))))) (q (q (q (q (q (w 0x3ce414783c91493 0x276c56f8a0b1aca 0x1fc43fc85790e6a 0x1a5447b88810ff6) (w 0x148c03c851b0a1e 0x36a420790e9044a 0x279c15c86170b82 0x14142d988fd11e2)) (q (w 0x14cc468801b0bce 0x172c2db8b6e8a1f 0x313c39d49e78c92 0x23b44bb877d0576) (w 0x18a4218828d0516 0x176c248824f04f2 0x1e4225887317e6 0x10743ef803d0872))) (q (q (w 0x276c56f89e7081e 0x1fec3f887f90e6a 0x172c28088fd0d2a 0x143c2f385b30d1e) (w 0x6e00d853311a2 0x22fa1d8c3b11931 0xa3464c82bb18d6 0x1a4c28c44918516)) (q (w 0x19c575450f82ca 0x17dc4f3c06f0a67 0x2de66f085a096df 0x14d425c855311ee) (w 0x725bfc903164e 0x195c3564b8f8ef2 0xf1435d46578d5e 0x162c7ac4b9b8af2)))) (q (q (q (w 0x5743ef4b9f8b12 0x2eae35f904a974f 0x2f525e1c5790b3d 0x179c2824bc98d7e) (w 0x43608686b88a0b 0x111c22780430861 0x265e0f889968087 0x165e2ba84bb0b2d)) (q (w 0x23b25e8c08318f1 0xf347114bd3879a 0x2f7e5758af297b7 0x276c1e48c431491) (w 0x1a5453787f1057a 0x29262bc83c514d2 0x1b6c07f86830f6d 0x11540bc817701d2))) (q (q (w 0x23441368f9c97df 0xae45f7806100f2 0xf3c1e68a4111da 0x240447e88f113fe) (w 0x1fec383803d000a 0x1a543f889db0792 0x81435f90c497eb 0x310c4318905076a)) (q (w 0x276c5fa85390a6e 0x15e445086950fe2 0x2924477833f0a6a 0x240447888fd0976) (w 0x207c75d859b0992 0x2fd65e185791afa 0x1a4c1a8815f06f1 0xa646708cd497f7))))) (q (q (q (q (w 0x2fec3ef80831cc2 0x2f244824c0d8a6a 0x304e29a88a10a82 0x30562bc83cd13f5) (w 0x2e9a60bc1252025 0x106449d4ba782c6 0x2c2e2a68b0a983b 0x2c58e4c279eb2)) (q (w 0x30ae61d8798963b 0x792618c69311d9 0x2dc6528f871efa 0x3352619c1f102c6) (w 0x30d660b88a10ffe 0x2de2619c8a11866 0x22046198c4b8a6a 0x338c40f8a0b1786))) (q (q (w 0x111c210844f00c2 0x1fe456f887311a2 0x240c28d88f70d2a 0x30aa630c51d1082) (w 0x31dc67590b71aca 0x143c4768c6110c6 0x113c223806f0842 0x2b7c27488fd11e2)) (q (w 0x1fe45058bc31102 0x240c28e88410d2a 0x3ffa615c51b11ee 0x2af660f8abd10f6) (w 0x34d445b8a5101c9 0xa7245bc8a10d96 0x245c630c5eb04de 0x22de45b833d01ca)))) (q (q (q (w 0x401406f8c611a69 0x3d64539819903ae 0x22dc12f88fb0866 0x4ac0188037157a) (w 0x16dc2878cd5163a 0x241420b80e711da 0x1de4575881f1876 0x110c29a85410e4e)) (q (w 0x34a4030807500de 0x167c468812d007e 0x33ac85b817916f2 0x23f447881a12172) (w 0x1fec38384e91142 0x2f0c44087f114e2 0x210434a87f91416 0x146c47b89030a3a))) (q (q (w 0xea0ebcc2b081e 0x27460b87df046e 0x265c0b28b65194a 0x15340e1403b9142) (w 0x2dfc2518c328387 0x70c7ac80bf01ba 0x1d440f81f100c2 0x1fe45058bc31102)) (q (w 0x240c28e88410d2a 0x75c431851b11ee 0x1f7c21a8c328887 0x2fc0f2818b0376) (w 0x2645d381f100c2 0x14744208075103e 0x3d642a68cd48377 0x2f0c44084430376)))))))) (q (q (q (q (q (q (q (w 0x240c34a87f91416 0x30ac207851b11ee 0x7920ddc1d710c6 0x58c05b84351672) (w 0x6ec27c8c171866 0x18403a881f03e2 0x1fe45058bc31102 0x240c28e88410d2a)) (q (w 0x75c431851b11ee 0x1a543fd870702f2 0x6ee481851d1082 0x21040dd90b911a1) (w 0x34120ddc9030a3a 0xf7c69c89ed013a 0x7940f584b7031a 0x7c434985170a26))) (q (q (w 0x18406e41d7817e 0x4b45d381750132 0x355c284444383e2 0x1f7c04c8d770a13) (w 0x14640c5818d086a 0x2fc0eb844303ca 0x147442084e91142 0x240c34a87fb0e0e)) (q (w 0x110c0f2451383e2 0x2740e1444383e2 0x2dc05e8c17056e 0x63c585869b0886) (w 0x22840f885131eb2 0x1c1c28e884109d2 0x12e448186950ff6 0x132c40f84c91202)))) (q (q (q (w 0x110e28d88f70376 0x1f7c21f803318c1 0x39407180b7017e 0x398c80a4513867a) (w 0x10fc34dc26f0bd6 0x228405b80bf0fbe 0x23fc63583ec916f 0x6b42ca83a31432)) (q (w 0x22dc06f8093035e 0x143c28981fb11de 0x30ec07380ed11da 0x184037833d15d6) (w 0x1d9c468812d007e 0x42e467581790f32 0x23c4221886318ee 0x147442084e911fa))) (q (q (w 0x1fec38a87070eee 0x1fe450587f113b6 0x130425c89030d2a 0x207c26489010976) (w 0x146c47b81bb0996 0x36410280c68887 0x1464606886304de 0x23b4575869315e6)) (q (w 0x4bc030806f0672 0x23440968137007e 0x42e4675817911de 0x15e45fa8a49192e) (w 0x12ec40f84431102 0x6ec25c84c10996 0x1fec3fc87071416 0x13a447e88f10d2a))))) (q (q (q (q (w 0x146c47b851d1082 0x12bc6de40c79206 0xd3c1a8843f08c2 0xf5c526889104de) (w 0x8145e841bb983e 0x1f7c1338c1310c6 0x110e19e815f181a 0x23bc22188b111d9)) (q (w 0x2404524881f11a2 0x35f45a284b90976 0x2f0c64b83471d76 0x23f4478857917ea) (w 0x282c3fd87070eca 0x110e09686950ff2 0x31dc0bb85330f31 0x12ec5e8886301f6))) (q (q (w 0x23f447884b90982 0x2dbc6944513802e 0x282c07d90b70b3e 0x27c47ac45338ff2) (w 0x14cc43180990386 0x23c419c81fb0a26 0x1c1c07c84e911fa 0x1a543fc8a0b0ff6)) (q (w 0x2e9c0418517025a 0x23dc06384431102 0x147442089030a36 0x145e15e83ec8a27) (w 0x381440f851310d1 0x143c47683e711de 0x4b428a84431102 0x1c1c28e884109d2)))) (q (q (q (w 0x146c47b86950ff6 0x2fc59c45139206 0x72a299c1eb03ce 0xec4cb84f7013a) (w 0x14cc1da8c6f11da 0x2d1446887651142 0x23c4001886300c2 0x207c00c817700ce)) (q (w 0x1c1c07c85131c0a 0x210448186950ff6 0x3c8201dc0c70a3a 0x73c3ef84b9015e) (w 0x22042bc8bf51786 0x1fe4505871b0076 0x3ac073886300c2 0x5dc03388f10006))) (q (q (w 0x1c1c702881f0032 0x146c47b86950ff6 0x31c28e88411206 0x15e41e28ec28077) (w 0x7c4102888111de 0x23c443180030076 0x5dc03380190e36 0x1fec3838e05103e)) (q (w 0x146c47b80c70d2a 0xee28e88411206 0x2bac057cd2915e5 0x19c01d80fb216e) (w 0x23f4478801902ee 0x1fec383851d1082 0x31c34a87f91416 0xee481851b11ee)))))) (q (q (q (q (q (w 0x3352075c19718b9 0x10cc34189050afa 0x143c20785d311f6 0x11c02488ed0896) (w 0x34a44408aeb1876 0x13a447e88f10af2 0x29c43fd870701f2 0x5bc79c80e90fe2)) (q (w 0x282c28e88410076 0x31c34a87f915be 0x73e481851b11ee 0x2bac0248cb519a9) (w 0x23c42cd8af30a6a 0x73c28d88f711fa 0x5bc07480f901fe 0x282c28e88410076))) (q (q (w 0x31c34a87f915be 0x1244be41cf9206 0x15f62658ce3089a 0x12ec1da8c430f31) (w 0x113437b81f10a66 0x4d402481091102 0x5bc47e88f10002 0x309a299c86301d2)) (q (w 0x23b409b888103ae 0x240428c866d0d26 0x112c61784b90842 0x207c299897d089e) (w 0x3ce40e788630afa 0x282c289803b02de 0x1fe438389db15be 0x31c34a87fb0fe2)))) (q (q (q (w 0x210427488a111e2 0x240c28d88f70a3a 0x3e460e8cd48077 0xec431855f1206) (w 0x112c3428416818f 0x2bac03381770092 0x3ec07f80af0ef2 0x1c1c56f8a0b018e)) (q (w 0x23c434a87fb0ff2 0x23dc28e884111fa 0xec23589030a36 0x14746628840818f) (w 0x34a44f381cf9206 0x147442088fd11e2 0xec235851b11ee 0x144e6f0890283af))) (q (q (w 0x4bc50589e7015d 0x220434a8ceb0ff2 0x11ac48188fd11e2 0x146c47b81cf0076) (w 0x14ce063851d1082 0x75c4f3851315e5 0x23dc0e788fd11e2 0x31c28e88410a36)) (q (w 0x23c428980ae83af 0x23dc01d846b11fa 0x97c47d457d8a36 0x2c417448698842) (w 0x2f3c3758a19076a 0x349c29a87431466 0xd1c56e89050aea 0x1a6c48086cb0d06))))) (q (q (q (q (w 0x10e413782630fbe 0x6ec47788690b96 0x282c4768c770a1e 0x4b4098877714e2) (w 0x1fec3f887f90fe6 0x15f4393869519d6 0x14cc0e681d701ce 0x42e446881cf00ce)) (q (w 0x13a445088fd11e2 0x146c47b851d1082 0x33401d846b1206 0x6c49d40b1818e) (w 0x240c28e88410037 0x22046f08bf48377 0x146c47b851d1082 0x401446c41d79206))) (q (q (w 0x13740c689011872 0x7c465480db03ca 0x10fc02b805303ae 0x147445085150376) (w 0x27c22b851b11ee 0x15e01d80b110c6 0x6ee47d89cf1201 0x6ec26e850901c1)) (q (w 0x7940f5818d076a 0x27c4508163016e 0x1fc44ed8c3503e2 0x218c2af89030d2a) (w 0x30c201dc03b0162 0x110c6758519026e 0x147442084e91102 0x31c481851b11ee)))) (q (q (q (w 0x6c01d405780ae 0x240c28e884100ae 0x2b7c1428ce28037 0x1a545bc87f90a6a) (w 0x1d426581cf01f2 0x1474420801b103e 0x6e481851b11ee 0x310c3418c130f6d)) (q (w 0x23f447883b507aa 0x218c8458be48077 0x2fbc2488c77049e 0x42e45a2813501d2) (w 0x2f5453088d100f2 0x1cd438388a10d7e 0xec29a83c90ff6 0x23c447e8a4911de))) (q (q (w 0x3aec25d83471202 0x1fc44ed8bc3192e 0x27fc5e98b270d2a 0x159c28885131082) (w 0x146c47b89030036 0x27c0ec40578a3a 0x21ec48240b1982e 0x382063c8a10a82)) (q (w 0x218c04f80b1016e 0x14d419f81fb018e 0x1aec17182228163 0x38a454183ed1886) (w 0x23b405888ef0782 0x1ddc2b388fd11e2 0x1a543f889db0ff6 0x2c6480846b1206))))))) (q (q (q (q (q (q (w 0x29bc3db87670c75 0x276c6218a690d06 0x1eda063c6950fe2 0x3863b383a51432) (w 0x17b4874909b0b81 0x1a0c48286191276 0x3841f78cb311a2 0x1fec3bb876718fe)) (q (w 0x2c4480858b0b12 0x35f440f84b90992 0x1a543f889db19a2 0x12ec06383c3076a) (w 0x15c4408b9f08d6 0x6c2b385110a26 0x23f4481851b11ee 0x1232063c8ef11e2))) (q (q (w 0x27c30c8d5713ba 0x14dc431890503e2 0x38629a88a118ee 0x199c35482f72115) (w 0x2c9c35f861917aa 0x384063833f0076 0x207c45085350162 0x1a543f889db1afa)) (q (w 0x240c2b385110a26 0x15c4408b9f08d6 0x240425d84b90036 0x166c28d88f70992) (w 0x144c2b3851b11ee 0x159c289859f0036 0x6e28d88f70036 0x15da01dc41d19a9)))) (q (q (q (w 0xf046fd40578976 0x31e17d86448163 0x386425810110d5 0x26e20d809b0919) (w 0x6ee097813515d5 0x9d446282fb06f9 0x3cc53141cf8d22 0x298c0778c0681e7)) (q (w 0x1a4407986810716 0xd82077c3490b66 0xadc12180f3822a 0x3bc008834904ea) (w 0x75c1a4902683af 0x90c1b041d98d22 0x7945ff82b683cb 0x3bc0eb85dd03b2))) (q (q (w 0xd242d986910022 0x3be34189668023 0x13ac87489f7001d 0x16c1be838b0d02) (w 0xadc1a485d9087a 0x342d98d0d1b4a 0x1d220ebc63d0d22 0x101a0ecc279048a)) (q (w 0x762111c5c5167e 0x178413c82230c26 0x342d9801103ae 0x88c67085c10d22) (w 0x16cc0eb85e104f2 0x75e348800d0022 0x9e420482450445 0x442d985dd0bb6))))) (q (q (q (q (w 0x1e820ecc691001a 0x88c12282638f8e 0x16c0e78ba885d3 0x16cc174827910be) (w 0x1a4400680110692 0x360ec81d703b2 0x1e44a982190d29 0x14745f987bd049e)) (q (w 0x8f412287970812 0x4411182e9044a 0x379a008c5b3001a 0x25bc00841cf80f2) (w 0x1a4421c8e3c8023 0x16cc006801103af 0x46341899a801b 0x116c1c5861d0d39))) (q (q (w 0x866341893283b3 0x88e03c8b4118ad 0x2e941bc83d702d1 0x5a61a486911c9a) (w 0xd247168ffd1f79 0x24c436988968717 0x17a44b2885911d2 0x212c0e7896487ab)) (q (w 0x272c44b444391b6 0x56c204449190b2 0x90c7c1837d00b6 0x420adc349048a) (w 0x342f389990096 0x5a652381688023 0x342f3801112c5 0x12c34188ea8023)))) (q (q (q (w 0x17a418a88e90a13 0x2dca288c011001a 0x1a543f889b30842 0x1a543fd8777145e) (w 0x1a4400685d70692 0x56c1ea45118a22 0x1a441c58169044a 0xf56006896f0bae)) (q (w 0x4a47d883db02f1 0xf541b0849101f2 0x144442c88e900f2 0xe2c0b485e90692) (w 0x344b785d70d22 0xb0451943618022 0x1e043bf87230466 0x3c5466b80271592))) (q (q (w 0x1fe43bb873515be 0x110c18a86950ff6 0x236c425895f12ca 0x17a41aa85b706c2) (w 0x175c348838b0842 0x46008800d12de 0x86649885b10431 0x175c1c581690022)) (q (w 0x46348800d12de 0xacc29684890011 0x56c0cd41698076 0x76427f85c70abe) (w 0x38cc4a585310832 0x10240af86dd1362 0x13a46a5868102d2 0x175c00884390866)))))) (q (q (q (q (q (w 0x25bc1a485b30d22 0xa443d04011801a 0x31e25880c682b7 0x9e428c85e51c66) (w 0x298a0b4c69102ce 0x5a4114815b022a 0x179c1a485b309d2 0xb0a0adc011001a)) (q (w 0x90c73241698d22 0x7664e489308337 0x34b2148caab1f19 0x1b8c4748999062a) (w 0x17a41da82910432 0x179431485e712de 0x442d9869104f2 0xd241ba800d02b6))) (q (q (w 0x38aa008c69104f2 0x179c00882630252 0x2a62006ca47001a 0x90c77c40119682) (w 0x86687485c082b7 0x295a161c68b1339 0x4545184361869e 0xf561898b7c8717)) (q (w 0x22941a282ef01e9 0xd16080817881eb 0x2baa1edc6230d61 0x4062221cc510a06) (w 0xd343e3415182a2 0x12261b1824506ba 0x8c20c2c4df0309 0x3aec2cd859f0a6e)))) (q (q (q (w 0x1ae417386b48463 0x12460c681e885cf 0x45a1c5c1210715 0x7f486941178402) (w 0x144e69d85de8a23 0x2242296c1291151 0xf4c0ca453382ca 0xf4e3498cfe832b)) (q (w 0x3b1a2bbc55b0ec1 0x17e4308457d8d7e 0x175e2fd8d0a8b83 0x2eea2ecc1f115e1) (w 0x108c51a45df8d86 0x17e618990568bc3 0x1bd2308c3132119 0x11bc3db4405880a))) (q (q (w 0x188e1e588c688df 0x28fa31dc6911191 0x118444646458276 0x1a06140871e88c3) (w 0x98a34dc3a51af1 0x15e45ed469d8012 0x1b767c683748da7 0x71a371c11d06c5)) (q (w 0x1932375c9ed013a 0x279c39d46f58b82 0x1c8e02588ea8e3f 0x1c9e2268ac90895) (w 0x1d262b4856f0e89 0x28a23b0c3c11159 0x1d741b747a18632 0x1fbc393436f970e))))) (q (q (q (q (w 0x4609c80108ebb 0x8f47248a270535 0x248411e89048f6f 0x1ddc05847df8d0e) (w 0x241412289208fdf 0x47608e835506c6 0x1bf438387cb097d 0x207e1898d188fe7)) (q (w 0x55a420c6291d9d 0x2304490414f829e 0x26d48114157933a 0x2de429a88a3081e) (w 0x15cc33f83491846 0x20d4765835d1132 0x25d40fc88eb0416 0x1a5242fc1570a3e))) (q (q (w 0x218e76585711af6 0x20403d8a470f3d 0x25d442f817f10c6 0x2de242fc99d0a3e) (w 0x196436248639d96 0x1d941b6824f0bca 0x218c5e086950ff6 0x14d42b2843d08f2)) (q (w 0x144ba8501119e 0x28744c5867d0ce6 0x10f61a4891d11d6 0x10f427f841d1215) (w 0x4b4280867f02d6 0x8a4490443d800a 0x147c42f8157087a 0x27840a7891c887b)))) (q (q (q (w 0x217c21e8afd1132 0x6ac5bc414f933a 0x1ddc379831316ea 0x1ec3fd88351d96) (w 0x291c475879f0d2a 0x24cc030887902ae 0x2de479c87488357 0x25544ca8ecb0b3e)) (q (w 0x1a543fc8a0b15be 0x1ec522879e887b 0x6ac0d08061087a 0x6ae404897480f7) (w 0x25d221ecaf70d29 0x14fc4e944798a3e 0x282c5bc859f0a4a 0x5fa292c6950ff2))) (q (q (w 0x4740f78afd00f6 0x259c090843d1132 0x267423c83e50a3a 0x14940fb8eca8acb) (w 0x1ddc03d8ed902fe 0x22643fd811d15fa 0x55c475843d0d2a 0x4844aa899510f2)) (q (w 0x11e41f2851d12ce 0x262a03dc565133a 0x93c3148a9116da 0xed41b48ed31cda) (w 0x26cc4ed8ab90ae2 0x1a543fd87f10eca 0x30b410186730cfa 0x233c03d8933029e))))))))) (q (q (q (q (q (q (q (q (w 0x267423c85930242 0x247203dc51d12ce 0x37ea03dc07b1c72 0x7dc0a8411d8eee) (w 0x55e1a48a7c829f 0x1b642f1813119d5 0x1c1c62887771db2 0x20c221ec6950ff6)) (q (w 0x3314035831d101a 0x1b5c36c85e30e8e 0x28a462186231432 0x1ddc3b289db1416) (w 0xe541d1813b0262 0xf9c3fd87f10ff2 0x1ae1e086951c52 0x3b043ee83151dd9))) (q (q (w 0x4ec1b289091876 0x10e4330851888f3 0x18a423c80170f3e 0xd04680824f0ace) (w 0xecc62f88ab1dee 0xaf41e08c6f10f2 0x4b44c5868f132a 0x11e648281371132)) (q (w 0x11e4035c43d00d5 0x259c1f3813b0d0e 0x38a41b28909132a 0x1ddc51487650c46) (w 0x26cc4ed82870ff6 0x1aa21ec6950fe2 0xd9448483e70276 0x311410f8b7880d7)))) (q (q (q (w 0x1e143f084311dda 0x1c94394872b0e86 0x22ac1a08d0104c2 0xa1c3fc8adf0766) (w 0x1fc44ed8c431366 0xf9c09d8687057a 0x28a431183651212 0x1fec1e087650eee)) (q (w 0x172c0358e290d2a 0x3bf441644318d06 0x3bb47b38319086a 0x1ee43a187e108d6) (w 0x98400b87250e56 0xd04680824f1d82 0x10f41d98abf1156 0x21c44708c5f0d06))) (q (q (w 0xa1c4ae888f11f6 0x1fc44ed8c431366 0x1a1c09b812d057a 0xd9448483e70276) (w 0x31bc3bb8a290c46 0x1a543fd83c10eca 0xa1e218806b1c52 0x166a1a0c56119f5)) (q (w 0x1e44d143e795ea 0xb9e2b882e68863 0x3dfa21ec3971bf1 0xf146af4479866e) (w 0x15963f788108a4b 0x12fa08ec11d0f95 0x12fe3b687751416 0x2a822b2c5651c0d))))) (q (q (q (q (w 0x2d5a32cc4bb0846 0x15042d04661813a 0x1cae25d859e8daf 0x23d2119c2331c75) (w 0x175200dc9030036 0x142a3a3c2d705ba 0x183459d47498272 0x1f761688bf08c1b)) (q (w 0x3eaa13fc05104fd 0xafc13247ef8276 0x3ca2132c64d0ca6 0x12040564809895e) (w 0xaa41938ab301c6 0xed457a89fa905b 0x2eac5d18d3890bf 0x83474c8a2b10c7))) (q (q (w 0x218e19d886290d3 0x217a440ca39186d 0x21a44ac83ff03f2 0x14d4459886307ee) (w 0x21a40bd86bf1102 0xaf4065485f9166 0x310c1e48ebb0b3e 0x282c45d8b9b18d6)) (q (w 0x1fc43fc877713b6 0x32e1e28a690ff6 0x33a2434c8a717c9 0x223e7f0888d948e) (w 0x1f7c57d8bcb1239 0x262c213807b10b6 0x17a43db47df8096 0x1ede02588cf0fbe)))) (q (q (q (w 0x223e138826b111d 0x12c44787b71241 0x109c32547b78fbe 0x1ec42d88eb00f2) (w 0x262c1278afb044a 0xd2456a879f04f2 0x3fc44a3464b948e 0x192c808891d1132)) (q (w 0xd245318ad501f2 0x192e03d885b123a 0x25d23efc62b1e7d 0x22460a5888f8a36) (w 0x1ec42d8cb70452 0x2242450c9670692 0x259c4508ce70522 0x23ac467891d0c96))) (q (q (w 0x216a325c07b10b6 0x3e4450c07b2172 0x22961da907e9147 0x27b41b182431121) (w 0x140403d885b119e 0x4dc4df8b449123 0x22a444888989153 0xed403d885b1146)) (q (w 0x27b412183629123 0x2292454c8cf177a 0x248428388a901f2 0x4fc1b58763159a) (w 0x1ec42d889112ce 0x224632588eb076a 0x1e7c490824506c5 0x292a452c88d069a)))))) (q (q (q (q (q (w 0x22941ae48a999ca 0x3ce405748a5911a 0x1a543fc8adf1416 0x228407f8c3b1157) (w 0x25d403c8955132a 0x2532450c07b10b6 0x228443c835d03e6 0x228c46781371132)) (q (w 0xfda450c07b10b6 0x17945f98e470d8a 0x262c12790430872 0x90c45489d9056e) (w 0xd8c33e834b044a 0x52c467835d144a 0x216c03c850112ea 0x146c45188a100f6))) (q (q (w 0x2294448864b11d6 0x28e09f80a29143 0x6ae03d81ab10b5 0x3fc2bd8aeb0c1d) (w 0x41f428383c701f6 0x1c1c4d987e706d6 0x1fec3f887f70eca 0x177c4cd86951fa2)) (q (w 0x26541f2889913d6 0x164c09f88cf12aa 0x183e03d885b00f2 0x1e430789bd1d71) (w 0x229401e88eb0356 0x192c4508967027e 0x40fa0d5c07b10b6 0x30641fa8419059a)))) (q (q (q (w 0x155410484ff0396 0xd741a5867f06c6 0x28c4ba460f824e 0x259c0d588790c1e) (w 0x224445280051142 0x1ec42d88eb119e 0x32c465740a38c96 0x16cc2f38da48357)) (q (w 0xe1e1e383868c1f 0x3fc3838c3b1689 0x22ac34a90b90ff6 0x1ff4071464b80f2) (w 0x15345b847fd89aa 0x228656c8adc9123 0x228e26e86190919 0xffa452c6f30f25))) (q (q (w 0x44c131486390c6 0x30ec69448a9824a 0x22b66298ab49157 0x22c637e89bb1569) (w 0x18dc12d8e890e71 0x1ce245bc3cb05c2 0xb8431b825b189e 0x1a1c00d42e18796)) (q (w 0x23162c5850e8e73 0x231e0f384b303c5 0x23260b3815f04c5 0x19aa468ca650035) (w 0x1afc2f386131756 0x23b6638873891b3 0x144e35f85131101 0xe3c27f800719f1))))) (q (q (q (q (w 0x1e0e486770a62 0x72613980b905fd 0x28e4b387b70145 0x1b8a1c7c07b10b5) (w 0x3aec3a242418482 0x1b8e025895c8a63 0x256a3dbc04b12b1 0x3dc44ef48ef8096)) (q (w 0x27942cd48f1931e 0x431c5a787c691eb 0x23de6938ec88f8f 0x23ee18b893f0fe9) (w 0x110a47ecb771481 0xd0c3c949019d22 0x1d021a1c0772046 0x133447d4903874a))) (q (q (w 0x24162c5851891f7 0x283c54c490b8866 0x52c00d493b8af2 0x24fe2bc84308297) (w 0x251e31e843309c9 0x6a079c34d01e5 0xe9c111494b99ba 0x10f61db843c8447)) (q (w 0x22862a083a71141 0x212642487bf1b4d 0x1ce264857100e5 0x3882368c6d10f05) (w 0x7ec0f5478393b6 0x67e0cf81c6929b 0x6a4aecad50035 0x1324424435d86ba)))) (q (q (q (w 0x1a5c2a586ae9093 0x268e09f8d6092fb 0x23aa234c00908d1 0x36e45a449b19ee6) (w 0x26f618a8b7c936b 0x38c06e82c90159 0x4c007869c8593 0x26fe3188e228d3b)) (q (w 0x9824e4cd290f32 0x41ec00d42618276 0x274e4f38d289397 0x11a24ecc1270035) (w 0x14e46c94469801e 0x4ec32e45698ad2 0x18e471149dd9432 0x1d8c382817493bf))) (q (q (w 0x152c2ae869c93cb 0x27c65628bc293d7 0x20424fbc579079a 0x22c40b94a1d9a92) (w 0x28be39e8ea29163 0x3942518c0f91d6d 0x11e46bb4a358c16 0x207458b901a947f)) (q (w 0x2916121835a903b 0x1b4a50eca1d1939 0x1a0c4744a498c56 0x298628488da949b) (w 0x3fc6658c3b1acd 0x33147958cea94cb 0x23b44694a6594ca 0x2de4694854114ca))))))) (q (q (q (q (q (q (w 0x132447188d7164a 0x1fec3838ab110fe 0x23a434a87f91416 0x23b65ae856b0aea) (w 0x28fa532d07b0e71 0x7c44cb87970556 0x2862155c89d16c6 0x1d1e1f483ed0e8e)) (q (w 0xed41b9824f0ba5 0x42dc63b87670e8e 0x123c47188d711aa 0x1fc453887fb0eee) (w 0x238434a87f91416 0x7ec5ac45d390c2 0x12bc40e82ab0ba6 0x108421984350946))) (q (q (w 0x1fe456f81650a1e 0xaae274858b0d2a 0x174e0718d770119 0x199c33486130be1) (w 0x15e469b88eb0d7e 0x128c2e981fb10fe 0x20240b68435095a 0xdcc4694435867e)) (q (w 0x137435345f1915a 0x7ec0f580e30b12 0x14c02d85f110fe 0xcfc21a80d9087e) (w 0x10844308809103a 0x1a543fc8a0b15be 0x2d7469b87228be3 0x1a543fc8a0b11b6)))) (q (q (q (w 0x38c4f38e74947f 0x21fc46981fb18de 0x27fc2bc8d291b22 0x10d41da843f00a6) (w 0x218451f90b70be2 0x1fec3b288e311ae 0x207419f88091416 0x108434a87f915be)) (q (w 0x14c48b443591d2 0x202404e8b5101b6 0x202448b85d28be3 0x27b40c781e28ba7) (w 0x13743538bc310fe 0x14c02d80e30972 0x10d410285f10ba6 0x2274404881d067e))) (q (q (w 0x282c56f842102da 0x20bc47486950ff2 0x1fc4538842111c2 0x218221ac8e90d2a) (w 0xf641fc45d38f8e 0x239c48f8dd6905f 0x236c2198e9f15ba 0x7ec52688eb0e46)) (q (w 0xf9444e8c9710fe 0x2b7c21a881d1416 0x23a421086950ff2 0x20be0fd882e93ff) (w 0x1e643a281bb1ba1 0x186459a8f6b0a46 0x2364333801b11be 0x15c46984b90a26))))) (q (q (q (q (w 0x20bc43f88ad1786 0x247c19f8bc90c7e 0x227447188d711ce 0x282c3fd870707ca) (w 0x2b7c10f8535103a 0x23ac47486950ff2 0x174c476859e80af 0x2ac4264887f03f6)) (q (w 0x236c219843900ae 0x10d440e8a0b0e46 0x108434a87f915be 0x15e4ff853511d2) (w 0x2ac43628bc110fd 0x20742c9889d0c92 0x1a543fc8adf0842 0x174e02b869f11d2))) (q (q (w 0x39ec1738cd913e9 0x235c46d8b5d05cf 0x282c3f889db11c6 0x432417c6950ff2) (w 0x1d0e2ca87430fb6 0x2d3c3cb47db8976 0x27d610288d9a18e 0x1f6c4fa8bc310fd)) (q (w 0x21842e9882f0872 0x87c02b85410a6e 0x172c40e89ff0a6a 0x276c56f8a0b086a) (w 0x23a434a87f10ff2 0x15e21088e311ae 0x235c065c5790195 0x15c46a869511c6)))) (q (q (q (w 0x21fc0f888d8886b 0x108429a881d086a 0x23a434a87f915be 0x352c39c45d38872) (w 0x359426487428e73 0x1ce466a840f088e 0x172c44e88e311ae 0x14d450587f113b6)) (q (w 0x1fe456f8421043e 0x14e421c88e90d2a 0x164c29085d310c2 0x94084444782da) (w 0x1bdc4f3844b02f2 0x32ea084ce791dd6 0x174e01d841b0386 0x1e5c55180991dde))) (q (q (w 0x10cc21c8c5f09d2 0x235c093810911b6 0x26cc3fd870711c6 0x1684260859b0fe2) (w 0x7c40d08a0b088e 0x1a543fc8adf103a 0x42600d842111d2 0x2a8c04c85d319a9)) (q (w 0x1a1c084412783e2 0x2954225410991d2 0x3354694840f19c2 0x235c4d883631d3e) (w 0x166c56f842111c6 0x42421c84330982 0x1fe450584470b42 0x15c46a88e90d2a)))))) (q (q (q (q (q (w 0x237c00681a68213 0x1ce40848a6f0d0a 0x227421c86870036 0x15c46a88e910fe) (w 0x111c64b88e914c2 0x23a434a87f91416 0x1d9c35987468213 0x41ec4304447a16e)) (q (w 0x173c24f801b088e 0x108447188d70d0e 0x1fc453887fb0eee 0x235434a87f91416) (w 0x424470856b11d6 0xaac06c444780ae 0xed40d3812d06e6 0x1d9c665874719d6))) (q (q (w 0x108447188d70a72 0x1fec3bb810911c2 0x10d443f87f114e2 0x239c75d872311b6) (w 0x167c25d859b068e 0x1a543fc8a0b088e 0x19c037805711aa 0xed42558490834f)) (q (w 0x11e404f83ed1ed6 0x2afc07180dd0602 0x1840d3886103e2 0x1ddc0848809113a) (w 0x108456f881d0ff6 0x236c475843510fe 0x12e41a388e70e46 0x1fe450584470b3e)))) (q (q (q (w 0x15e02b88d50d2a 0x15c2258cf502f1 0x236c223859b0a6a 0x1fec38384210e46) (w 0x1a543fc8a0b15be 0x43a47a840578d06 0x282c10d40dd8c26 0x46608c801a8213)) (q (w 0x69e0f681b503d5 0x6a0dac58b1ed5 0x313c329434d869a 0x41bc1f644358c66) (w 0x1fdc3f387fb0eee 0x12460258994888f 0x4302255c6bf1d1d 0x78437545d38202))) (q (q (w 0x7864f6833316a2 0x6a11ac2350035 0xd6c00d4333985a 0xd7e1af801a86b7) (w 0x6a375c9a50035 0xd8c00d41218242 0x4ae1aa812a86c7 0x6a091c1230035)) (q (w 0x45400d41118222 0x4a6094801a822b 0x6a11dc23b0035 0xd2c00d43498692) (w 0x8f611e801a8697 0x6a121c2430035 0xd541234245848a 0x92e1aa824a848f))))) (q (q (q (q (w 0x6a37bcafb0035 0x298c00d47239576 0x1d0e600801a8e73 0x6a3edcbfd0035) (w 0x31cc00d481d97d2 0x236662f801a905f 0x6a0b5c16b0035 0x33ec00d48df99ce)) (q (w 0x121e243801a934b 0x6a4d8cccd0035 0x350c00d49f59ab2 0x28fe6a2801a93ff) (w 0x6a460c8c10035 0x5ec00d4a25944a 0x29366ff801a82f7 0x6a52acd4b0035))) (q (q (w 0x3d7400d4a639e22 0x29f67c7801a94d3 0x6a541ce3f0035 0x361400d4a2b9456) (w 0x2aae5e2801a9547 0x6a559cacf0035 0x39dc00d4ab9a10e 0xe61aa80389577)) (q (w 0x6a55ecd5d0035 0x118400d497992f2 0xace159801a88c3 0x6a20ac4150035) (w 0xd5459b452d8a5a 0x2b3e1aa90449593 0x6a523ca470035 0xba400d42918522)))) (q (q (q (w 0x66e0cd801a85d3 0x6a0f2c1e50035 0xd5458e438b8716 0x1226244801a86ab) (w 0x6a114c2290035 0x3400d415b82b6 0x55e0ab801a801b 0x6a03dc07b0035)) (q (w 0x39fc00d43418682 0xe3e1c7801a95ab 0x6a431c8630035 0x28c00d485f90be) (w 0x3ce079801a8147 0x6a120c2410035 0x144c00d488d911a 0x2206440801a8a27))) (q (q (w 0x6a307c60f0035 0x1374072401b948a 0x2bc67fd8964948b 0x2bde1468ef10899) (w 0x2b8a57dc0750689 0x2c446174afd80f2 0xdb44e38f2c9617 0xdb64f2836c9623)) (q (w 0x89c1b483c71621 0xafc57742278456 0x194c4bb90b70b3e 0xc2451042bf8c9a) (w 0x104c585425b84b6 0x35cc520810300de 0x26ec4ed8c6f12ee 0x1324711856b0aea)))))))) (q (q (q (q (q (q (w 0x390c6f946538c56 0x1f8c1f48add0c9a 0x15d4329876d0f7e 0x96c49c8e230622) (w 0x96e26483c10c56 0x240a329c34b06bd 0x38241f64903872e 0x11f440d40d581aa)) (q (w 0x1c04480447d8a56 0x14ae3b687711366 0x14ac1f4876911fd 0x14e42b887670f32) (w 0x178c85449018a7e 0x23fc39d850315d6 0x1da44c78c510776 0x240425f87f307d2))) (q (q (w 0x3aec63f45038ae2 0x1fcc4ed87cb18ee 0x263c3b486fd0e0e 0x240607d90a88fe7) (w 0x264429587f30885 0x2162295c90112a2 0x7d42ac47f39326 0x27960a38e6e8ab3)) (q (w 0x25d64ba851b12cd 0x28860be851b0b61 0x2886510851b1219 0x243c0b2868711bd) (w 0x25d451089591116 0x140434380a29443 0xf2c510804b1266 0xf3e1da83c3079e)))) (q (q (q (w 0x8c2510c9cb12cd 0x147c0bd4aef9a4e 0xc9c10583f49617 0x2c4618b8cec864f) (w 0x2c444b1885f01dd 0x248c0908363044a 0x20b43418a2081df 0x82c4e880b9064e)) (q (w 0xadc75e80ef104e 0x914121834b0f46 0x22cc1b1835d148e 0x248c58588db0242) (w 0x5b43418ebe8173 0xc9e35f8bba81df 0x120a416c3191271 0x120e1f4898f0ed2))) (q (q (w 0x33b242fc34d16c1 0x1e8c0a788270626 0xd8c5238225048a 0x22244b280b90242) (w 0x22cc46088da9167 0x32c4ac48b38242 0x2e4459851f0d2a 0x2e64b2893512be)) (q (w 0x18ba2efc1ff0bbd 0x154c3db462f860a 0x28f44d1890c9167 0x13b427584689183) (w 0x1ede3db8d9888d3 0x3f0202ec05b00b9 0x268c55349d184ee 0x28861828d6e9347))))) (q (q (q (q (w 0x237a51ec29106e5 0x187416148df9192 0x6b400f8358954f 0x175a00fc70f14b2) (w 0x146c5304b0b85c6 0x2c466b9860094c3 0x35520dac5890369 0x33cc6714b1d8abe)) (q (w 0x29944754b278d2a 0x3f1c15b4a658d06 0x3a7c5bc82430972 0x19d433c8535157a) (w 0x2eac5ee8ca71472 0x2274473891f0c26 0x23ac1f28a6111ba 0x23b41a3491f8d06))) (q (q (w 0x298446e8a6510c2 0x23b4343891e91db 0x143c46948ed9fae 0x21fc03580570ace) (w 0x247e4718ab1068e 0x143c4f3856715e5 0x1c1c505887f02ee 0x1fec3fc80cb11a6)) (q (w 0x238c34a806b00ae 0x1244a74b3591ae 0x3ec59a816f18ce 0x1fe456f80f901fe) (w 0x1ac46982ab1d3e 0x2994430891f11ce 0x21fc28488db09d2 0x23b446a86950196)))) (q (q (q (w 0x235c53088dd11c6 0xada4a7c68311d6 0x1abc47f86990572 0x9e413988e10e8e) (w 0x26c3b387971e06 0x186407384bb088a 0x6d4633859f09ba 0x1bc58b80670ace)) (q (w 0x143c0b28ceb00c2 0x3a7c4a78179216e 0x282c43f82ab18ee 0x234c3bb870714e2) (w 0x1fec3f887f90196 0x239c34a806b00ae 0x238c47688d5123e 0x236c27488d7113a))) (q (q (w 0x237434188eb0a12 0x15e532886114c2 0x236c02b851d107d 0x132471140578a12) (w 0x15e02b88e8836b 0x1932155c4df0f4d 0x12f432644458992 0x1fc44ed84348a13)) (q (w 0x29ba21ac7f70fce 0x309435545178a2e 0x25bc4f6861f0486 0x155e2ab8a5a8e8f) (w 0x404070804b10ed 0x1e5e2c3908e81c3 0x14323d3cdb112c9 0x15dc44b80e10b02)))))) (q (q (q (q (q (w 0x109c02b88cb1f36 0x21644c4813f1caa 0x146c34389651592 0x48455140e18a3e) (w 0x1346070820d09a2 0x187c2bbc0690c0d 0x7fc28d8a2b1b8e 0x15da41fc6c101c2)) (q (w 0x3d42c3869d0c3a 0x20fc4f683fb2176 0x371c526896f0a36 0x1b042a986ad0d2e) (w 0x220407081ff1456 0x38436081ff1456 0x160450940f58aa6 0x216444b8f8902e2))) (q (q (w 0x33aa0ffc04b1346 0x7fc4b2884b1182 0x2aac1fb80f9076a 0xd945158a27041e) (w 0x154c356869909a2 0x25bc07a86c101c2 0x23041e68c5481c3 0xd94425888900f2)) (q (w 0x2fe20ffc0f509a2 0x38402b81ff0096 0xada070c51b01ea 0x3d622b80290182) (w 0x28a462780671641 0x20444e6817707d2 0x26ec3b287050eda 0x4fc1b289090ec6)))) (q (q (q (w 0x272c43b836b0782 0x2644498813f0782 0x147c303804b10b2 0x399c54641ff81c2) (w 0xaaa268c9990782 0x381428588330ace 0x225c3b186fd159a 0xf044f08a8d1286)) (q (w 0x4fc21384d10d7a 0x147c56488591312 0x24c40ff86250aa6 0x7fe0ff868701c2) (w 0x1d82155c6190ccd 0x2e645db44d1827e 0x189604380688aef 0x23c23b0c1371161))) (q (q (w 0x254a41fc06d0db2 0x36c02b808300fa 0x49a06dc301062a 0x1ca412f4127824a) (w 0x1e643d28b8e84bf 0x21fe50c90ae90c3 0x1fcc41e90990521 0x22063418858907b)) (q (w 0x207a44eca8300ad 0x4ec366481f80ee 0x12463348b18262 0x1cd471d883e9183) (w 0x292a469c7770e0e 0x2ba46ac0791706 0x5cc85b806f1876 0x235e3828a0b02f2))))) (w 0x243246dc4f90d59 0x1c0a46ec0e102fa 0x2e140bc85cd204a 0x238618a807915fe)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,19949194611137382822494212),(3,5091471663012079701370606724481164),(4,119860593524869),(6,127008962437172),(7,119860593524871),(8,3210026229191600709640),(9,119860593524883),(10,702641815212294172),(12,153933305790469),(13,125906028175412),(14,12102523333613684621382),(15,126032730542820661523546117),(17,1333091880732368901),(20,515044718053547161499015979150),(28,9335092916379678318617),(29,1031445275376517253),(32,1612442605138944007),(33,99143944944950097314693188),(34,10551960982613777399815),(35,153934245339143),(37,16979533911),(38,1157564208629350464),(43,1376296),(44,609136625549358428175966994583),(46,9076694405056833142919),(50,3800452665380647936007),(52,139103523110999),(53,36573917189971060633870361),(54,1261037035473543173),(57,508960090045816887),(61,138548733771828),(71,92369178460297),(72,131956429430928),(75,47193029724323313617874886896212115460),(77,8707854109071897665669),(81,9298122889581065871412),(87,119696643127111071736283165),(88,1441187618577784849),(89,67962582286406772106685809587392741382),(92,1031441972680376372),(99,131957436178623),(101,13909322466468246855711),(106,435606627913749041256376095984300446588936),(108,126457663250599),(109,3245547058904539065788997959163953),(110,9335137995816192131278),(112,139103321989175),(117,8080642276071874658451),(119,10268680278),(121,11007057972),(122,4219253760957356236317245979197585),(131,1033125766064871907334),(132,235851754471441),(133,990879339733262483),(134,14094960851357212065870),(136,86321663205428),(138,10000425012),(139,990878239953133701),(140,86321931657268),(142,1589806406750773265),(144,10268876852),(145,86321663090740),(147,7933027780640057204869),(148,10000310324),(149,5756068780064155664437),(165,8412152194057900466201),(166,716156463525953656),(167,716156463324733575),(168,5903674260050381250695),(170,279808000370424893023302664236),(171,968374536339898420),(172,40047537162667575893057693577821429896),(173,9335083949869669654580),(180,8523251546600273862791),(181,7896012694752540540980),(189,1008912430745722932),(190,139103321989303),(193,2150128559605231334346751075393563),(194,77380144799411771899355281),(202,9334921798841399500947),(205,8449626711987856973876),(207,552187755304267865441906606220),(209,119860592836685),(210,360326454774497288),(211,67102393467518591308046478),(213,51509856729003732233087007804929392656),(218,508967237542723646),(221,14647012049144898576388),(225,8080394567646874599564),(228,71938096854073946101915783),(231,544974042382540825),(232,105015575683230),(235,8560329705974398378119),(236,864777997927505945),(237,1139532766213562525),(239,421967749017621098016838501415330152333316),(240,4462645154197428393775879282729105),(242,1031422182813761588),(255,1139536065151549495),(259,202326246514785),(267,20871757886),(268,8707908163813708087502),(269,193520556802065),(271,180326148710470),(273,37783101119874337782046742),(275,6287809440369651736244738735775769),(276,125906027847732),(280,7139717697535322645810782765695020),(281,49187358562692026742142920777399328772),(282,95119098552372),(285,92919806599220),(286,125905424130100),(288,95118024548404),(289,125905692565556),(290,125905155432500),(291,774711505958502453),(292,1026915284316102788),(293,1026913085091250229),(294,4169401061505099030553),(301,2292174759634386079224632137130009),(303,122114716113743570834620422),(304,727939572737552810368399777815),(305,131951194325124),(306,61146779990770190921103793021832724496),(317,819750800968704134),(318,1035923583082487942),(319,1035927981531652233),(322,120960708673605),(323,299613529804854490137140461593),(324,277330607474187983474303238160),(328,8449478085502699847732),(330,391848905400516633),(339,307041168638452088749129302044),(341,77380587593335930254631088),(342,544992184123187241),(344,194070312574998),(345,1062975421308510260),(346,8117454689530262225029),(347,102266259734690),(351,4259943287051780640651900080055516010534780957),(353,16912416821),(355,14647106643980540108804),(356,515044717463179285298995593348),(368,15681453008141989371951),(371,520009944958900858198947247677957363826754),(372,594281345004146868788713799732),(374,9445872497404247556256),(391,130868618288730361685024776),(397,51681207705622),(403,9335137974920974434463),(404,4888632709275874734664434605785233),(409,97867072217140),(416,1139528916379344948),(417,240180921758612668779923152913),(418,1261037034668236808),(419,66528037576798),(420,12282388532),(421,12550823988),(422,12013690932),(426,702645114753835061),(427,5192893613643958084435200611426424),(429,11946721332),(430,11946590260),(431,97867541938228),(432,860288146155643045),(433,11007066164),(438,2029312998639262662664),(439,18740379562070184911118358),(441,104465886920854),(445,2892057),(449,13024392226159095652360),(451,1878034033922203674),(452,66527366488151),(453,81922609283096),(454,1108009767241474203),(455,138546787024920),(456,124807321968794),(471,14020088508101261893661),(472,945875654325134669166414045189),(473,307041168527758110209454997532),(476,1153027619962527904),(478,122113314206249757130022941),(479,26296534901072136656592904),(484,210013029621791),(487,558512880690389039),(489,7932955736241568268447),(490,11806479192864413949969),(493,1153060607593390253),(495,1076465876877131958),(499,1585384727182581852),(504,3800466176181140906009),(510,9445602257236141539471),(512,80273342496835),(513,8120721449),(514,14648255077280829923332),(515,887298196832829572),(516,896305396087570564),(517,950348591616016516),(518,124804368744580),(522,689116718047944756),(523,1459221259950268420),(527,125358017388676),(532,51682885181447),(535,7181353014),(536,3579091739244912386068),(538,207265525792815),(541,126458200178887),(542,562985691509088278),(543,126457663250566),(544,609131486839388890210349948953),(545,983009019209995691254937231378),(546,1657386792662171745),(547,13909353990567066345520),(554,15053020595190753755202),(556,923326993851793540),(558,1612464595371827247),(559,932334193106534532),(560,421988520639291050457201501006548221460502),(561,13577312588992682000429),(562,986377388634980484),(563,1585329197751713884),(564,14161658060),(567,307041169708493862060008423452),(572,1085469776657268881),(573,1044961022799651021),(574,1004424226965930104),(577,53171269989667405922270528088012300317),(579,8412706204989036666932),(580,1031405687521812532),(584,68177841971287),(589,74357129229057799958372487),(590,2398355985746165399560),(591,1612482187558133839),(592,227056735150159),(595,9445818463007429746864),(596,7637744768020833730696),(597,1139543211641413805),(607,21542740047),(616,463918594737496089),(626,1071984270166769830),(627,122113314174702019548659741),(634,34156213174254879589802025),(641,17614238568164833406926900441416704025),(642,1085494519158989007),(644,1657386792662171727),(646,3468379737509561810964),(647,8191322758108935544991),(648,8301967182756440096913),(649,9335137989766461972532),(651,1441218405574623277),(658,53332488495135),(660,1139532215585316984),(661,8052413747579061154962553893527577),(662,127558717841460),(664,58488547095799759462933123253595029532),(665,968380035039117471),(676,123709756571796),(679,139104060399773),(683,1153060609002840269),(684,77380144799411770892738717),(689,9335115471767049961634),(690,3579060199205053472785),(692,436899197472710678),(694,1585320401323122719),(699,62129319952454),(702,9335137974920974426269),(705,1013432525396369528),(712,5192853998051469872759626200776862),(715,193520556802127),(716,60480052191279),(718,1585329197751697495),(723,140754468700379),(724,77380144848943670346965168),(728,1139528366354800704),(730,15436906723),(736,37480722248663321169739820),(744,60480052248614),(745,96725429056282854917644313),(747,33854018585804027250196524),(748,549700692145365843257385468049),(751,1085491218207752351),(752,53332153065494),(753,14942159953224739758086),(760,69520577224711166858862737),(763,933481146750405785069199499272),(764,2398261396959851085841),(766,3568500366793346693032449944603238202729488390),(767,18610530701354691351287750754771795977),(768,262474118076930293647676858374),(769,508945242477723665),(771,15302574166),(774,13577366650331427348521),(775,1085494519158644788),(776,2398355975300804952081),(785,170427993694255),(786,9335079406134445023319),(787,1135039063399170220),(791,13577312601638340780073),(797,72544330867513709645316279),(802,56628540022791),(803,131407076245678),(805,299613529620247432313098706969),(808,15680241429891399680048),(809,102815344263220),(811,1139548160853401820),(812,436900846740561928),(813,544983388030165017),(814,122414069709916001290829830),(815,62129319977047),(816,72845455256526777952116878),(832,911223011752801763366369828881),(845,1441220604597739537),(846,131956026753228),(851,1035947775090065607),(870,1751936540138848260),(871,436879402975092761),(872,252565762797351157964002607108),(873,495449290693861407),(874,7121235940555177058457),(875,1585335794821365789),(876,1823994134176776196),(877,1842008532686258180),(878,74356059173768746019111074),(879,23019110462),(880,3800421130838347137049),(881,1139537163924217958),(882,3547445),(883,154485075001366),(884,3318029),(885,1107989974219931700),(886,3318031),(887,247718872306884616),(889,3547409),(890,61147003104704680988952183158996320300),(891,12282265652),(892,1153027619291398207),(893,176477925023799),(896,3449113),(898,3514649),(899,3547417),(900,3318043),(901,3350811),(903,3416349),(905,3514653),(906,3547421),(907,66498852615657145986392072),(908,423372451913875478),(909,3547423),(911,262463237744553761984097697801),(913,100616321007668),(915,12102523333613012975620),(917,193520556818511),(919,3449129),(920,3481897),(922,3547433),(923,1769972931565568044),(924,12282134580),(925,1783483730447679532),(926,14352044320389790793794),(927,1819512527466643500),(928,1842030525603495980),(929,1107986125392363572),(930,307041169708493860410606764060),(931,633901773121696923445282201652),(932,12617996332615759814681),(933,18610368442077862137924355328336510980),(935,11252991316006586122306),(937,2213847999418284015624),(938,3449141),(941,2150190453584585897409895756611588),(942,812118891499541243854078394372),(943,231451358846998),(944,30238650343444),(946,3547447),(947,14942340130748496445506),(948,1441187617906696221),(949,4058720593213074628633),(955,3547457),(956,3252549),(958,3252551),(959,3318085),(961,227056533643319),(962,3318087),(963,3318109),(966,3023177),(967,3481929),(968,1616854393330737160),(970,80273342496875),(971,77379554481075164693127313),(972,14610298737421724516418),(973,1026900988382969909),(974,864771401797632064),(975,1134987379439861884),(976,1441214007528054801),(977,963850593599782998),(978,2271892347914856037619194541916176),(979,12618536782715201241110),(980,227055460081734),(981,3449175),(983,60479448473670),(985,819735405523927094),(987,123159664599136),(988,1035908187637710950),(990,684627416702812184),(995,66496823753066853811929201),(996,1008886589873487968),(998,9445818439365110784145),(999,3449191),(1000,3481959),(1003,307042076661112988414421516332),(1004,436884901539864605),(1005,1031422181135917108),(1006,130302598029444),(1007,4169428084752600662064),(1011,3481969),(1012,567044850418962585529831628948),(1015,1261038133911388167),(1017,15302066200),(1018,10920981420936351916049),(1022,4564054720894298257203219592708231),(1023,7268746835602909044870),(1024,3416445),(1025,4422080338314117699579800034803847),(1027,1724940787072729168),(1028,15436669071),(1030,1720437186572705854),(1035,725163654659670032),(1036,1335320),(1037,119860593524856),(1038,15235055668),(1039,292768063391318033),(1041,35738154885142),(1042,824242854582845560),(1046,4169459609948045950993),(1047,7932969212397511671838),(1048,479170744036687511012086748975743252226077),(1053,7464535870466948025977983667634256),(1054,869299743725125656),(1055,53174799168548895386710690205729439750),(1056,8818052627323681226800),(1059,548888),(1060,4169401057655331938335),(1066,9335133494965008302272),(1071,5866771763054439981108),(1072,446469076742395287898642715249637266571280),(1073,77380587593311188155629620),(1076,9445872497404448841876),(1079,125354795540508),(1081,1477224662806372377),(1085,9335137974920974426257),(1087,122113314174702018474901533),(1088,10201571352),(1091,711649014467035166),(1094,1134989028707237940),(1095,138552894521440),(1096,986376289995956372),(1097,1026900988382969977),(1101,138554573168781),(1102,125906362728488),(1103,1139543210634780829),(1104,4612194978515957301277),(1105,76473450412173454421926028),(1106,2695441),(1107,138003474841748),(1108,131951932645510),(1109,2150175607069490846926199471661060),(1110,53330005188633),(1111,1013425378033901716),(1112,14351864157159685283844),(1113,1139532216121892960),(1114,1010196854899879905402200621122),(1115,15681344921750932480047),(1116,968374535534575763),(1117,175926223011871),(1118,74357719601440902302318798),(1119,262463237744553761983627837444),(1120,212947147625596995554257289220),(1121,47833453879327),(1122,7933045821429597528223),(1123,7637807818416556556438),(1124,1080982120351064196),(1126,563003284097769503),(1128,12282208308),(1129,71946615462312156465110916461809049618),(1130,3800276999706077503508),(1131,1062184593820041681650153889812),(1132,968361341596360756),(1133,140754468946069),(1134,1139534415145738326),(1135,8855405533766356074548),(1136,34155954870277359087591444),(1138,732949363068065805943653335046),(1143,1139536064412590180),(1145,436900845599203336),(1146,495449291633688638),(1147,6490650879657526347626970868097077),(1148,124825649622825273462874167),(1149,4169450571960519172113),(1150,153825576576375459767901216099077265391657),(1151,1819512527936544812),(1152,423386195674996755),(1153,15089999660526313381934),(1154,74356870952121123841761430),(1156,1491011),(1157,74357461270451130555687062),(1160,3800421121490753363990),(1162,1139543212379906212),(1163,126457864577158),(1168,16913301625),(1174,124828343131201107447701574),(1179,193520556761167),(1180,4169459609948045951024),(1181,436893148682518559),(1182,46525129951315658936051423037645537286),(1183,3579082704007440048148),(1184,262472608284849956900842233900),(1185,227053312335894),(1186,188022595969046),(1187,8892375605649576943782),(1188,9445602261083559821457),(1189,11007139892),(1190,67102504287595721525436558),(1193,80273342496888),(1195,968361341193584760),(1198,11946467380),(1200,10330568524685056909337),(1204,1720435537103675423),(1207,163),(1210,138546787385430),(1211,210014103363639),(1212,76473450290556470992035892),(1213,15089828501747556081668),(1214,16980476123),(1218,732948758531360015135107252228),(1222,1441214007528095761),(1223,175926222905385),(1225,125354527105048),(1227,549710363957796167558068674705),(1231,188023401332823),(1232,76473782525577637195653173),(1234,990910128676118580),(1235,210013029589023),(1236,16912416869),(1237,3468379737509561810952),(1238,3579060201952221798408),(1239,108313439240333),(1240,9445872497402301284404),(1241,3383639),(1242,436899747228737561),(1243,74355948493304299130699863),(1244,3800452665381587591190),(1245,3383607),(1246,11806479219254303727645),(1247,4169401061504629465150),(1248,279253415144636436),(1249,210013230915615),(1250,1062977070778040357),(1251,170427993677865),(1252,8032114009535053277331163523334206),(1253,16979828788),(1254,1261055728110739476),(1255,210014305050686),(1256,74357830281905344559308935),(1257,262472608284849956898157510665),(1258,1771072098453726347272),(1259,193522435891277),(1260,10537312308),(1261,3383679),(1262,381133864561195213698560981336115002925074),(1263,3579091732650393059375),(1264,5838921759),(1265,981885336094474395),(1266,3800466176180469678111),(1267,1787965337627672585),(1268,1153060609405583580),(1269,139104328851662),(1270,869299742987010207),(1271,29319845686868234897358860),(1272,436900846270660639),(1273,725145517147291678),(1274,11946663988),(1275,53331683106847),(1276,125359358943328),(1277,53332622934078),(1278,210562987049040),(1279,81922609283100),(1280,51681409089596),(1281,226505905651792),(1282,4058747618660606066710),(1283,9335137996365948010692),(1284,4169459609948045951017),(1285,3514721),(1286,2892097),(1287,176478126587984),(1288,3579082717203525869585),(1290,53331683164191),(1291,4169401061503622676521),(1292,14905446628856040898589),(1293,210013029670967),(1294,495449289015943193),(1295,35738154885158),(1296,1000289707807975867736719171613),(1297,57429843203460139597349006),(1298,16577101876),(1300,175926222970928),(1302,4169428067157797052441),(1303,262473514794756239832709087236),(1304,124809335308309),(1305,14906410425567597305916),(1306,20771479616327491572077829284180713516),(1307,84122639728692),(1308,1153060609002873052),(1309,140754468831411),(1310,69218124440399974285623348),(1311,7932780077155946315804),(1312,262470492037476332793191841836),(1313,968374537145360519),(1314,72845344589573133771571336),(1315,1204276),(1316,4169428084751660933151),(1317,10920936392636995239961),(1318,140754468184116),(1319,1107989974219931795),(1320,9445872497403173912738),(1321,3579091732649453535280),(1322,896305396288897076),(1323,105015844151461),(1324,3416373),(1326,1153060609002676381),(1327,15301845112),(1329,16577232948),(1331,495447640419844144),(1332,1008887686834339892),(1333,10331167588657244872712),(1334,140754468700269),(1335,66524816064572),(1336,3383655),(1337,9335052421375286984858),(1338,508963387104280624),(1339,227055460081686),(1340,194070111248406),(1341,53332153073686),(1342,1040432130579152948),(1343,175926223011895),(1344,170428664832038),(1345,125906363686964),(1346,106114617499808),(1347,2629929),(1348,37222724788103240020365959704943403144),(1349,554661822473859659052858130574),(1351,9076816018191838306482),(1352,188022998622278),(1353,14362542177),(1354,3137879),(1355,62129319952471),(1356,175926222913567),(1357,3449161),(1358,3579091739247529984008),(1359,436899746759098376),(1360,436900846270726152),(1361,76472859994742263861379124),(1362,51681207705638),(1363,1067479019526488117),(1364,83572547723273),(1366,226506979418206),(1367,76171182117838041390874820),(1368,66528037576735),(1369,9335097462319832473652),(1370,170427993546777),(1371,423386199097917508),(1372,9335137994716478775348),(1373,11946631220),(1374,71335072983983904049627188),(1375,1139531116677685405),(1376,9335160511064274591891),(1377,1004420928095117432),(1378,23690199102),(1379,53331683188767),(1380,1139537709519003701),(1381,15302656096),(1383,5756068781163868618805),(1384,66497340275412816878534801),(1385,1720513058646966366),(1386,116009483796532),(1387,193521630584926),(1388,194068164886588),(1389,3579091739246523301948),(1390,193521630584924),(1391,3514697),(1392,34155733378734739530481672),(1393,4169401060401426366472),(1394,1153027619291390109),(1395,8449613206687204286623),(1396,1585329197751713809),(1397,1787965337157812228),(1398,70126146921143557438939268),(1399,67299307004308901388319978416165470252),(1400,117659959279736),(1401,119696643127111072944242717),(1402,117658348167263),(1403,54504352029562670621589363097424175112),(1404,8892402629997260054577),(1405,1261037034668236817),(1406,4169401060402500149268),(1408,12101573072442370629657),(1409,436899746759081992),(1410,1477242806694625348),(1411,12101528030948404568089),(1412,4169459615997507649616),(1413,33854018585804027250180135),(1414,3579091732647842619414),(1415,4888652519338559649412119413268620),(1416,28317776252625949048966522005471942075505147166724),(1417,8523220018653901873302),(1418,436899743067701265),(1420,680087528761663496),(1421,3579082725447514095624),(1422,923325895078477969),(1423,9335097462319832473764),(1424,2150098845719558013830939430526982),(1425,2287643984011888607240),(1426,1585329197751574557),(1427,544988885789384721),(1428,1927670940226666576),(1429,279807698139001511263187812377),(1430,1261038134985170951),(1431,945875653992917618961164722184),(1432,2398355979149095649300),(1433,563003285842878534),(1438,194065480204296),(1439,1044961022799282309),(1441,2398346971949840908296),(1442,153934379556886),(1443,6899802946929463296140),(1445,3568500366793346693032449944603238202729480198),(1446,10920927384338228887577),(1447,990879889623326867),(1449,3579091736498750930966),(1450,360326454774513672),(1453,53330676514847),(1455,8892371100950639263949),(1457,100615985537171),(1459,8855139752659871146012),(1460,3579082725447514112020),(1461,594278926303732231058777817224),(1466,1441187618913329169),(1468,66526963794000),(1469,1661854653530554376),(1470,1441220604597764125),(1472,9445818464106941358256),(1475,1333091880732508185),(1476,13577312604387119996945),(1477,89168609670513698986409990),(1478,28412155085388391460806675),(1480,1477242804882251784),(1481,72845455265533977341075592),(1482,210014305050718),(1483,4169459608299785142320),(1485,1720435537305149471),(1486,968374535333118072),(1488,4169401036213244305413),(1493,9335137994714264248482),(1494,33551491928950896100589612),(1495,1333140808999944228),(1496,508966136084504593),(1497,62128246087728),(1498,210012559826975),(1500,1657386792527913008),(1503,423374103261962269),(1504,1153027618351866001),(1505,193520556703775),(1507,30527775260712291088408584),(1508,9335137989766461898914),(1510,196825936879654),(1514,9445872508950931685538),(1515,47833118138393),(1516,544746211905130189792035971220),(1518,1153060609606951141),(1519,7139670653093635900641845482405892),(1520,74357498236005668643004591),(1521,9076843046387410083975),(1522,140754468946077),(1523,8560320698771720708229),(1525,1477288987256954888),(1526,609136323133350497794323972231),(1529,8892371100950437871782),(1531,1612349146651090982),(1533,118209782268051),(1537,140754468921580),(1538,4169428079253095849992),(1540,963870386419851397),(1541,12101951378110745485337),(1543,8191178623676855869590),(1544,8117310574342186369157),(1546,53332488413215),(1549,77379554359460933129224351),(1552,596749970605233053198351302801),(1554,1130533264211607716),(1556,8486322015906839584791),(1559,1477242806694608904),(1564,869296994543485073),(1565,14647012062339038109700),(1566,106114684551231),(1567,1612349146650828841),(1568,1612350795918270505),(1569,210013231210558),(1571,139104060407987),(1572,869283249304879120),(1573,121504155836496),(1574,16913301624),(1575,25635987503),(1576,1261030437598470149),(1579,1441214007528095785),(1580,227056064143447),(1581,9335137996365679403184),(1585,4169428084750654341168),(1587,212945636025492529259076435972),(1590,360325355262885896),(1591,1396149973036507155),(1594,3088681),(1595,193520556793885),(1597,74357719596934553157623974),(1598,9445872497402972569762),(1602,175930249584699),(1604,108313439338637),(1606,125356540370998),(1607,1261038134314082312),(1608,725166955476254736),(1611,193520556802079),(1612,1333088032240345093),(1615,139103053660280),(1616,125358687854678),(1617,5111763974927156791759565879345288),(1619,1153060609002873019),(1620,62870046294216368882516103),(1621,2398355975300804935697),(1625,14905446628855839596585),(1626,180333127974920),(1627,9298127387684947132540),(1628,1396146124343336982),(1635,80273342496821),(1642,120960709066900),(1643,1477224662940590105),(1645,125354929758238),(1647,19949194611138482535448580),(1648,108312969494662),(1649,1477234008655077393),(1653,66522131382292),(1655,14508622630532926236950536),(1656,1771072098453726330888),(1658,120960708026389),(1665,40047476325349842108685269237264162951),(1667,8892371093253319286929),(1672,1153027619761291439),(1673,1153027619761291423),(1674,436900846270709768),(1675,238052656554043),(1677,702630269400129597),(1678,170428664832022),(1679,238048629997628),(1680,1333157301674344456),(1681,227053513662486),(1683,14942340134597927993410),(1684,14610298741271156064322),(1685,238048428613670),(1687,163281839251494),(1688,463922443028193327),(1689,3579091739246523285552),(1690,1080987069898653895),(1691,1585335794821480477),(1692,1085473625552068770),(1694,9076798001593969721415),(1696,3579091732646768836616),(1699,11990775497364351410180),(1703,495449289687171103),(1704,3800322043399738040328),(1705,2941209),(1707,72845455265533977341075596),(1709,53198639737299335484866695),(1717,1396151622303997977),(1718,130307430326404),(1719,14905446626656480772125),(1720,15089945617330784911409),(1722,196819494248527),(1723,7674638256168252850309),(1726,193520556818449),(1727,13577871053490833858601),(1729,170437120548886),(1731,9335178533710866424028),(1732,9445872513900143747292),(1733,1589832798251614288),(1735,3800466180030908203016),(1738,9335137974922383736992),(1739,4169459609949858037808),(1742,1139548160047939757),(1743,1139548159443607725),(1744,120960977502356),(1747,1585320400987488287),(1748,1085497268072390820),(1749,5903665252851260727429),(1760,1477242804748099601),(1761,227054990180374),(1762,463918595743858696),(1764,60480052510807),(1769,1441187618577842207),(1772,5829711612579991445559),(1773,128108541542441),(1774,68009715161149554038136982),(1775,1441187618577883165),(1777,76473450434700800018342033),(1778,74357129229057803783684231),(1782,139104396026081),(1783,139105000063133),(1786,391851652166107156),(1787,3579091739246523244575),(1788,292768064666525718),(1789,1441187619047546897),(1790,3468280650071825137689),(1792,74357461301979076927676551),(1793,9335137996365948010660),(1794,153933305790481),(1795,1720428389808480311),(1799,262474118076966323544475885574),(1801,8302025731200729170068),(1802,1441187618913443871),(1806,2695489),(1808,210014103412791),(1809,495449291633590334),(1811,72845344589573134576918664),(1817,7932955736241568268438),(1818,14906410421716555005996),(1825,15089914069593136472110),(1827,131957436039345),(1829,140754468692125),(1830,1040435979809603750),(1832,262470492037476332793527459884),(1834,463918594066292761),(1835,1139543212715376833),(1836,981897982155882520),(1838,589329584920166268654061821960),(1844,227054990139423),(1845,1153054008711561385),(1846,227056064118871),(1848,3800466176179530096665),(1849,508960090381402120),(1854,508963386433019926),(1856,108209708004933900502892567),(1858,1540287703248216083),(1859,62128917241878),(1860,1612345295138857007),(1866,1657386792661942317),(1867,9076667379610442629270),(1869,16913301628),(1870,227056735281246),(1874,5192923328738667914004297057206417),(1875,2398355979150169522201),(1876,61147003104704680988997221355635703874),(1877,125354124558468),(1878,508963389252026448),(1881,262472003526792244406432153644),(1882,13023761630398553096200),(1883,124809335308436),(1885,193520556818509),(1886,10268639318),(1887,8053768216),(1892,14906410425567597305909),(1896,1657386792662081584),(1898,1008926177124515936),(1899,77380144848951916751347888),(1900,122113314174702019078856733),(1901,1153060608667254963),(1903,140754468757724),(1904,9445800424966601416864),(1907,74357498236005668642668679),(1914,3468379737509964488712),(1915,210013029621815),(1917,6490650879656382514373764449353732),(1919,9076870068535266394247),(1921,59847953106111429574983815),(1922,2535563670948496279326200072478766),(1923,684628510845075480),(1924,196820165517399),(1925,1477237308465479748),(1926,20856405592772658254225414),(1927,210013029638203),(1929,309519165997544756919495245870),(1930,1333091880732491801),(1931,10920936392637465042952),(1932,60480052535383),(1934,8191210140627843072027),(1937,508963389251911711),(1938,279807395833728110513388732462),(1939,2398346971950914674708),(1943,210019539492955),(1944,210013633912911),(1945,188023401308247),(1946,10920927390935567114248),(1948,1585447395251560456),(1950,175926223003677),(1951,4169459609949992255536),(1952,9961593115210722435078),(1954,1157564208629153856),(1955,11363433064927097757716),(1960,1085497268072390852),(1961,11806335077677747380245),(1963,8892344059559316570272),(1968,14905446628856175190060),(1970,13577312601638340927529),(1974,13577312605486631723077),(1975,59243416400319521383055493),(1976,14905446628856040955950),(1980,53199193144132843315757192),(1985,860288145685758111),(1988,79172890468361),(1989,7748727293939270622022410609287230),(1990,869299743725289634),(2004,76473450434699699634307231),(2007,77380144655278989355794592),(2008,824246153117728888),(2012,235303072489566),(2013,3800466176181140906025),(2016,74357830281905344559308966),(2017,1013429776952729720),(2018,9445872508393927114780),(2020,53332488675350),(2021,436896996973273110),(2022,436896996973273113),(2023,752181411314696312),(2024,62128246087688),(2026,9335137994716478775460),(2029,869299193499590801),(2034,140754468831389),(2035,4169256928720676110353),(2039,1112516666678870180),(2041,1585329197751697425),(2043,4169256927621164466193),(2044,1333091880732508167),(2048,4169401061503622692881),(2053,86869472436311),(2054,1860043276791570457),(2058,4888635188480499354405059534512278),(2059,307041168638452088749129244700),(2062,1261055726500126740),(2064,117661570228367),(2065,1477234008655208465),(2068,8818584112559025389730),(2071,6862963503626974257287),(2072,2292187139941215097370564656316460),(2074,1008906378532282399),(2076,1008872294812803159),(2077,8560329707621518287023),(2078,74357793388417197140197542),(2081,9076838540037728886919),(2088,9445818463007429484711),(2089,549700692145365843807275499662),(2090,3210012722241009295368),(2092,6287809447624055307756440889163798),(2093,433311053604868139712348897324),(2094,512560070679870683213390626860),(2095,9445872502353861918882),(2099,3210026233039891406856),(2100,3579091732647842619412),(2101,4169401061502011777044),(2102,391851652568784904),(2104,122113314206249757130080309),(2105,76473450290564167573381265),(2106,1261055727171264537),(2107,5645361291824506896504),(2110,10330568524684251570196),(2112,500916249433740749382317311395753122725932),(2113,463906499774046249),(2116,153933305774097),(2117,1130507972356915350),(2121,633893310308972276954982228088),(2122,3023159),(2126,12101573074643205824517),(2127,609121814252470065181958070422),(2128,15301804085),(2133,122105677222671446914342965),(2136,15033630807),(2137,10201342039),(2138,8523265057398753345686),(2139,193520556679197),(2140,66523205148692),(2141,633901772789642017668414570641),(2144,11807303351597028188180),(2148,1459221261091119108),(2150,74357461319989076585472166),(2151,1333101226581327889),(2152,67103020796430335752716433),(2154,512564606734553706001419346056),(2155,1139536614974398628),(2160,74357719601440902302130351),(2164,125908712800453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2694931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdaa403c8070d6d 0x13345c44217842e 0x154c51c8ca091c7 0x2e465048e78d7a) (w 0x15a474c51d12ca 0xa4446f42a38546 0x23ae33e835c91bf 0x15a476c22506b5)) (q (w 0x4641b1423d847a 0x23c61a6835e8233 0x2252431c6bf10c5 0x295a48fc919182a) (w 0xccc1ff83f90696 0x374a08cc2030232 0x266418a84c9141e 0x9de13b85e48667))) (q (q (w 0x28dc0a88a4712a5 0x7e419f86d50482 0x122403442419196 0x1b1451b817b02a2) (w 0x232c5e082411332 0x54647481f90b26 0x1b5415b82eb0bc9 0x262412186290842)) (q (w 0x197c0348f3f1542 0x133c02b831700ee 0xd744cc817b0696 0xd8c0fc88cb064e) (w 0x15c42c988eb144a 0x5460a8883311d2 0x34e436a824314bd 0x2aec1a583b90d8a)))) (q (q (q (w 0x164c1b181f91196 0x5464b98151133a 0x23a4025807b0d06 0x19e41ae415182a2) (w 0x133e02588e88483 0x18a42108277056d 0x1b4c5a982430912 0x197c26480691312)) (q (w 0x15c410e88eb144a 0x25cc44b891b028e 0x133c1ae834b02f6 0x1ec474873906c6) (w 0x1a603d84cf1332 0x25c443a8541123d 0x225c4d3891a84ef 0x16742a088768913))) (q (q (w 0x15c4244880f1416 0x1a413b897311d2 0x1a603486830e72 0x272c03486c50231) (w 0x1a0c578406980d2 0x1ec39c88e90a02 0x8341b1821d1546 0x147c0a8406980d2)) (q (w 0xc6c489406980d2 0x30a208cc50b084e 0x202c3d58119133e 0x4662808af50d72) (w 0x3f0213bd0351115 0x2a1413b81190bce 0xed40e883e30492 0x1ce41a58d3907ea))))) (q (q (q (q (w 0x23ac512817b1576 0xb40a88069043a 0x1621f1c8e906c6 0x74408c82490bce) (w 0x34e402d83f5076a 0xd2c0b58c0904ee 0x5fc0bd8abb0e72 0x23a4280815107c6)) (q (w 0xd8c10e88eb144a 0x150460a405980d2 0x16e48d889710ee 0x7e410182770d06) (w 0x4661a488e900b2 0x12c48d8dd912e5 0x1ec35f86ad0a6a 0x1a412083490232))) (q (q (w 0xd74474805903f2 0xee41a5835c80b3 0x1a402c820d0d86 0x1fc02b405986c6) (w 0x166090805880d3 0x199a03fc5711d79 0xa7c02b41198c2e 0x162c2c48ed482a3)) (q (w 0xeec185874082d7 0x263c72183e907de 0x83630d86aa82f7 0x257210ec1b51331) (w 0x10cc34e42418692 0xa7e025886a84ef 0xb4a1dcc683071d 0x7121f1c855066e)))) (q (q (q (w 0x78a088c18b0222 0x42e402b4489816e 0x3e439c44cf912e 0x2b0415b44cf899e) (w 0x1bdc54182350b6a 0x57c278874314fa 0x133c5218241110e 0x225c02588890d26)) (q (w 0x57e1a4889910fa 0x155a120cab91125 0x12c48644cf8d7a 0x142e61286ae89e3) (w 0x281a2abc2011b55 0x3843d945b58bda 0x3e41af46d382fa 0x3f5440c80572172))) (q (q (w 0x254c3418687119e 0x338420382211d56 0x21a2110c40d04c6 0x2eac1fb44078ac2) (w 0x25bc73580570296 0x1b4c3e482630d7e 0x52c02b46d58f3e 0x1d0635f89790e8e)) (q (w 0x1ecc39c84f90a25 0x1b543a08887115a 0x25bc11082630d0e 0x1e7c02586d30f92) (w 0x1164232845f1036 0x331c02c451392de 0x119422f85131cb2 0x254a22cc96f08b2)))))) (q (q (q (q (q (w 0x14743d1845f8096 0x117c3cf44658f3e 0x1a4c03587b288bf 0x102c20487950a32) (w 0x42e412080568813 0x11943de8953081a 0x5da120c79f04c6 0x159c204812d13a6)) (q (w 0x13043838a0b0b36 0x1a545bc87fb0ff2 0x1f244a984010f2a 0x3ec22c879d0a36) (w 0xd0400a84650f7a 0x13fc29a845f0f46 0x102c3cf824101f2 0x1fea00ac22112de))) (q (q (w 0x1a543dc80fd11a6 0x15c7a882252172 0x98c2da86130b8e 0x884200840d0f2a) (w 0x11643ce89530f36 0x1e7c23287bd002a 0xe60b68038802b 0x11f20cac3530329)) (q (w 0x16140b54221894a 0x90622b8b5e82d7 0x25221a9c1fd0f2d 0xd2436e4401840a) (w 0x103631b85988813 0x1f1a174c96f05d1 0x15bc32c445983e2 0x30606087fc88bf)))) (q (q (q (w 0x77a00fc105003d 0x1c0e541df8456 0xd0e1898342800f 0x15a196c32d00ad) (w 0xcc402b432f865e 0x8de11b80568663 0x15a11ac23500ad 0xce402b43218642)) (q (w 0xcee19d80568673 0x15a232c5ed00ad 0x17ac02b447d8bd2 0xcf619e8056894b) (w 0x15a192c32500ad 0xa5c02b43238646 0x21e0438056852f 0x15a042c08500ad))) (q (q (w 0x1f402b40838106 0x8ee11d805680fb 0x15a133c26700ad 0x9ac02b426984d2) (w 0x9c6138805684d7 0x15a137c26f00ad 0x8fc02b42398472 0xa4e1498056847f)) (q (w 0x15a136c26d00ad 0xa6402b429b8536 0xa8615080568533 0x9ea02bc29d00ad) (w 0xa0413e427b8502 0x926140824884fb 0x92a123c281048d 0xa04047424b8502))))) (q (q (q (q (w 0xa7614085f4811f 0x22a289c2810be5 0xa04046408b8502 0xa063248680811b) (w 0x522b7c2910dd5 0x14dc2b640158d06 0x161611e85c48adb 0x2aea00ac01512a5)) (q (w 0x11942c245998692 0x17a662782888b6b 0x522f5c4ed115d 0x17a016c02d17f6) (w 0x2e2c74040bb8176 0x17ce19e8a448bdb 0x37da2fac4650cc9 0x18d42e746598af2))) (q (q (w 0x26646bf88548d03 0x28e2369c3e512e6 0x109c3a446d5809a 0x49427f46dd92ca) (w 0x115c29484e90836 0x185420c85c88837 0xbf417d81ec8a53 0x19ac32380f10b4a)) (q (w 0xcf40958acf0cca 0x422444b8833013e 0xd643ac8705203a 0x216422b89310742) (w 0x19aa095c0f909b2 0xbee19d86c308ca 0xbf633a86a90585 0x2e42354c6c10585)))) (q (q (q (w 0xbf2360c8331f12 0x116c22b82190d52 0x1e42375c48b0aa2 0x1d0678488331f12) (w 0xbf6245855105f9 0x20cc7c484cd16a9 0x1d0c10785908e87 0x8e460d88970272)) (q (w 0x115c17e85c7052e 0x147c42c88cb08b6 0x146c4b28989084e 0xbec4cc85510832) (w 0x1aa4375848b0902 0x136c553848c852f 0x246a17ec5510832 0x4b409f824f06e6))) (q (q (w 0x109c3158dc50baa 0x403444b89ed1312 0x262421387408903 0x136430a82fa8917) (w 0x8f440e85c685f7 0x10642a8848d052e 0xa5c7e1848a852f 0x259428f885908b6)) (q (w 0xa5e17d89990a36 0x13343c48a710901 0x232c4198f890d82 0x13fa240c989084e) (w 0x1f400a84ed022a 0xce417e80e50106 0x226c3108481041e 0x266414b847f0c3a))))))) (q (q (q (q (q (q (w 0x106428d896505f6 0xa5e28f88590aa2 0x7ac51e80b704f9 0x160444b8fb1181e) (w 0xfe411485a5152e 0x395448d88cb0692 0x83c4c4851f10b2 0x5f44ce868b05f7)) (q (w 0x395448d88cb1f1a 0x25944c4851f10b2 0x3fbc20442fd8a36 0x2e1c112824f154e) (w 0xc5c3c987350fea 0x144c17e88330d82 0x232c30a86211332 0xa5c72a891b084e))) (q (q (w 0x25944c4851f10b2 0x1fd217ec4190a36 0x1e4c2e48735044a 0x20cc32486c10a26) (w 0x91c46880a88813 0xe447d744818066 0xc405482090372 0x3e3424085c71d6e)) (q (w 0x354c2e740a98d86 0x21dc37b862915f6 0xcd405382cd0cce 0x1364361848d0152) (w 0x232c41984091332 0xa5c72a891b084e 0x25944c4851f10b2 0xbf42a884190a36)))) (q (q (q (w 0x17247ab8512814f 0xbec4cc40a9841e 0x3e3405482471eae 0x136c04d848d0142) (w 0x246c17e80a7041e 0x259446582971caa 0x21642a884190a36 0x33c2053c9890a3e)) (q (w 0x144c18a82191462 0x106422d84571332 0x35d443040a980f2 0xe9c0d9844d0a76) (w 0x26743878a710f1e 0x133c37f86fd0e06 0x164c23580f902f2 0x1e421389511322))) (q (q (w 0x124c43041b98c92 0x6cc4cf844d0a76 0x1c0c38789b30f1e 0x109c0bc86ff0dfa) (w 0x4b4127909e852f 0x41d40bb828b112e 0x1c9c3c987070e6a 0x3fc07d86db0f02)) (q (w 0x267401e83a7052e 0x361c33884ed0816 0x19240dc88a709fe 0x89412383490152) (w 0x26442db859308d6 0x24c421389511196 0x395448d8079014e 0x25944c4851f10b2))))) (q (q (q (q (w 0x2a62a884190a36 0x3e44ce83a7052d 0x144c75b8d870c92 0x2a42e485c7184a) (w 0x24c04f80a110ee 0x164c235809b091a 0x26244a889910b6e 0x154420c851b12ca)) (q (w 0x216403c80a71262 0x26e26d80cd0a3e 0xa3c12c80270eb9 0x1eac3978e85170e) (w 0x2a65838079084e 0x6e64cc8bb91311 0x6e2054ca9b0151 0x266418a80a90fca))) (q (q (w 0x16dc04d86050c2a 0x2164053893112a2 0x146c4b289890a3e 0x102430288e28137) (w 0x24c44b28989084e 0x4e405a41b99066 0x54112803d13aa 0x29437685eb06be)) (q (w 0x21dc39f834913b2 0x26741ea869b0742 0xfb41c082e5099e 0x125c189899116ea) (w 0x123404980d101ae 0x6e44cc84d90c2a 0x2a43b886f10fca 0x246c04d88330626)))) (q (q (q (w 0x25442db80791caa 0x25944c4851f10b2 0x24c42a884190a36 0x4ac4ce409b814e) (w 0x89411f823d1b0e 0x8642e486751d6e 0x136430a8465091a 0x259428f845b08ae)) (q (w 0x29c2a884190a36 0xe1449e40a58136 0xfa409e83110612 0x3a140b981ad07de) (w 0x1c14389876f10ee 0x1d6452c809f1366 0x180c1ac88330ea2 0x109c42c89511322))) (q (q (w 0x38744c640b58126 0x21dc04f88330d82 0x8f41d080b50202 0x2d62138859044a) (w 0x3a140b989cd0bd9 0x1dc44d98a710e02 0x246a068c4270eda 0x19bc096813f06ee)) (q (w 0xfa41da8df50cfa 0x45400a803d01a2 0xe9c07c842712a2 0x20cc04f88770d16) (w 0x3adc07c80310c06 0x147c42c80b50b8e 0x24c44b28989084e 0x146c05289990136)))))) (q (q (q (q (q (w 0x267405385510832 0x1bcc06a88968063 0x1e4c09681390eee 0x3e24360831916aa) (w 0x16b42d18fc31066 0x1c3c0d740b58972 0x79c0c081790dfe 0x7f443b8f8301fe)) (q (w 0x3014419809f0142 0x4b4099897b13ce 0x1e642b380931196 0x26442bf857b08aa) (w 0x160444b846b12a2 0x2272050c859152e 0x2846e1876d1d92 0x1d9c39e87b50a8a))) (q (q (w 0x2a5c2bf857b1236 0x1234018869f09a2 0x25444c8859308d6 0x2944cc80b50136) (w 0x262421380a71262 0x146c4b2851f10b2 0xc622d85510832 0xc2454b8c851d65)) (q (w 0x20143bb8b7d0622 0x24c443b89511322 0x227448d40a1933a 0x24c41db868b016b) (w 0x1e3400e40d1933a 0x55425e877f0c9a 0xc240688a410e7e 0x16dc5be83e90622)))) (q (q (q (w 0x21dc1d389511322 0x1422068c99d1262 0x3fc39340d58c5a 0x1e643bc89e702f2) (w 0x1c043f38e8501aa 0x1dc43b989b31536 0x26442db80d10eda 0x14ec43b842712a2)) (q (w 0x21dc1d380a10d4a 0x13fa050c99d1262 0x1a2c11e89d915aa 0x259428f88590142) (w 0x181430e899d0a36 0x26c4c4846b0062 0x154420c80a51332 0x2a9c2c24031814e))) (q (q (w 0x115c04dc47d0432 0x1064018845b0b66 0x216401c82c28143 0x276411188768073) (w 0x89486b8363133a 0x3448d813f13aa 0x28403c83150072 0x147c42c851b12ca)) (q (w 0xc412089990b66 0x30e461e40a188b6 0x225a052c34b06d6 0xc041fa89ed176a) (w 0x2941ad822513aa 0x1bf44ed89bb1196 0x66c107813f02ee 0x20cc05089310b66))))) (q (q (q (q (w 0x9044cc87e70502 0x1c0c3c7873108b6 0x3448d813f02ee 0x106428d89650062) (w 0x28628f885900f2 0x146c4b2851f0071 0x115c04d80a10062 0xc42d9845b0832)) (q (w 0xadc0c880148063 0x216a04dc27504f2 0x19f47c540a18096 0x4b41b98379076a) (w 0x26cc348826f14ee 0x8dc14c40a593b6 0x9b40b38372814f 0x3560be884281a3))) (q (q (w 0x11f42d9823f167d 0x64601081b28257 0x66e1e68137042d 0xdcc1bc83610541) (w 0x6be19882a2835b 0x62c0c6902f0029 0x2ee20d9c1e703d6 0x1c8a0dcc62b2102)) (q (w 0x14043db4217847a 0x1294150429792e6 0x1f46ad42e584de 0x6b60d6815085f7) (w 0xbf61e186370d6d 0x146219ac4a30b51 0xcd426b83619dae 0xadc11a82a28723)))) (q (q (q (w 0x33521dbc26900a2 0x1a204d0e90abe 0x19e446d4035806a 0xd82226c36306b6) (w 0x9ac7e04361866a 0x29c461f445b894a 0x4c00a44818fe2 0x1722004c009001e)) (q (w 0x36a2007c465047a 0xb4a009c2390c2e 0x122e11c809d065e 0x123630f82390b85) (w 0x2160348085198d 0xb3e16582cf0545 0x1bda1a8c3510109 0x1b648384493846a))) (q (q (w 0x9b40b38156892f 0x12f614b895882af 0x1152267cd7108a9 0xaf423144db9c86) (w 0xa8411e85ee88c7 0x31bc24b45098532 0x2fda24bc3651212 0x2fc004453b849e)) (q (w 0x35606a885a8a8b 0x6ba245c61f0915 0xce47ed41af846a 0xb4c23f84e08aa3) (w 0x39604e80e50952 0x1294192826b0541 0x1f40b18f028543 0x3fe223fc43904e2)))))))) (q (q (q (q (q (q (q (w 0x55437a425984b2 0x12a617a827c82ab 0x48e0918c1106bd 0x1f6a270c34b151d) (w 0xd240b388c913fe 0x5bc38e89848b23 0x12a22d1cc991162 0x164427405580aa)) (q (w 0x58c6f244a9924e 0x16a603a85fe8b4b 0x16b603e808304c5 0xd522e3ce891431) (w 0x152c00441a7834e 0x5404f82fa8b93 0x15a2eac1270012 0x17522f5c23d08ca))) (q (q (w 0x57400a45ed83e2 0x36402985088bff 0x44c66a40d9887e 0x10e45828015081e) (w 0x13a446485190842 0x17f62fe8b4a8a13 0x17ca301c2711dcd 0x223439c45f3813e)) (q (w 0x17c4287461582ae 0x18864cb81f10be3 0x335208fc11f0029 0x293c663462da1d2) (w 0x1d6c707466f9192 0x8c1c082c105be 0x315c5c38f1507da 0x61a011d0b9062a)))) (q (q (q (w 0x61e0ea81d301da 0x38a0e9c3d701a1 0x7560f88e270a8a 0xb064b781f9064d) (w 0x389c0ea84d70011 0x388421742df867a 0x1e1402145458bf6 0xc9e4b783268d37)) (q (w 0x367a354c4c91ec9 0x414a375c3f50cf2 0x135c05f86610b16 0x1bc64b781f102ca) (w 0x15ac260817b08a9 0x2eb44b48a408de7 0x1c4e0c688c68deb 0x1c7631983051da1))) (q (q (w 0x1cf62ba86310369 0x40c43a0c575137d 0x3a540aa47439c46 0x1ddc37290c082ab) (w 0xb7e0f882de8e8f 0xb5c695474980c2 0x18e435d8a671022 0x20ca31cc3c10aea)) (q (w 0x1aee84481790e92 0x204416d871b030d 0xa9431b86f514ce 0x12ec31a8e22830f) (w 0x1f5424f42a58aea 0x19d424642db8f96 0x25fc30986af0ac6 0x11ec004449f92de))))) (q (q (q (q (w 0x19ac33186750c82 0x18d6081874a88f7 0x35f435d839d0726 0x282c44b83e907da) (w 0x37f409887770e0e 0x34c418d8811101e 0x148c2b58c430a4e 0x19ae32283c10c92)) (q (w 0x34541ce8b8d0b51 0x15e45ad87611276 0xfa433689a08e93 0x1e4c09687770a32) (w 0x20cc7c48ce318da 0x19042fa84d70d4e 0x225c55f8ac31036 0x127c16a83250e92))) (q (q (w 0x1a344bf84650c26 0x1d14237846b08e6 0x1a7c4c482a50cd6 0x13a44a889910342) (w 0xf0428e88590c92 0x390c56c449f8a6a 0x12ec31c87bb0b3e 0xf043a285470aea)) (q (w 0xe4c16b86348c73 0xfb435d8d7d073a 0x1c1c505889707d2 0x37f4098813b0eee) (w 0xc6c5528811101e 0x148c2b58c430a4e 0x146231ac3c10c92 0x341c2198f891632)))) (q (q (q (w 0x1a3c55f8ac31036 0x24ec16e87488cd7 0x13043358897143a 0x18d431c846b08e6) (w 0x26440d0869f093e 0x216432484e912a2 0x1094340449f8a3a 0x59415c90148c6b)) (q (w 0x2d6c1f4889711fe 0x277a340c96f1322 0x1a041ce8e4311fe 0x18d44c484a504de) (w 0x1f2c3df877714e2 0x12ec3dd87870b3e 0x26443a285470aea 0xe4c144463592a2))) (q (q (w 0xfa41f68d7d073a 0x204440787771416 0x17b2340c56b1886 0x17b65b1833d0de2) (w 0x20cc7c484cb0e2d 0x1ddc3e7845c8d4f 0x310c34088111016 0x422a22ec6491322)) (q (w 0x2e7434c863f07c2 0x137420d89a10cca 0x9bc4a3881b0c32 0x2d6c22e8989094a) (w 0xcf42f68897078a 0xf94291856b0d4e 0xa221f0c51d10b2 0xe741c980cd0c6e)))))) (q (q (q (q (q (w 0x2d6c49d86a71c46 0x4282066c9910af2 0x169400a81250076 0x2afc5b18ac31036) (w 0x332144c69309d2 0x21641448897078a 0x175a066c6490a3a 0xe741c9828985ba)) (q (w 0xf145ad893b1c46 0x262433588970af2 0x11ac23984c1019a 0x246c1f0863508a2) (w 0x13a40d0869f093e 0x14d4324851d10b2 0x1efc4ed8f30819b 0xf8625d85750b3e))) (q (q (w 0xc044198621112d 0x24e441685670af2 0x25bc4c4862b036a 0x11463bb8ec8836b) (w 0x1d142a382db0f0e 0x108454d821e88bb 0x2b0c326850f0fca 0x225c22e846b08ee)) (q (w 0x18ac48d81b5078a 0x26440d0898904b6 0x6d626484e912a2 0x3f9c0958ea51065) (w 0x10cc28c812d12ae 0x2afc700869d1152 0x285423588971586 0x1a7c29a83c10c72)))) (q (q (q (w 0x13a44a889910342 0x21642c983e50d96 0x3344cc84c90a3a 0x1a6c7b8421f8d1e) (w 0x1f0c3198b5b1536 0x2b0c75d821d112e 0x13244c885010ace 0x10a10ec46b1332)) (q (w 0x42ac3e187851536 0x13242bc8b5b1786 0x9de13b850e84b7 0x87412d8897157e) (w 0x1cf43a2846b08e6 0x25444c881a10a02 0x26640da85cb09d2 0x87634f851d10b2))) (q (q (w 0x15d412dc47f0d4d 0x11ac20d8745002a 0x26440d0869f0a6a 0x106e28e885912a2) (w 0x2d8c20d8ac304ed 0x8741e28897157e 0x1a7c0da821f1236 0x266428e885909d2)) (q (w 0x12cc2c7421d819a 0x11fc03e850900be 0x22a409281670872 0x10c137840f19aa) (w 0x3b2450d87851236 0x1ddc4ed8a9b0d1e 0x1f2c3df87c31312 0x15ac2cf86a71d5a))))) (q (q (q (q (w 0x132410e84530a46 0x26442c985350a02 0x3344cc851d10b2 0x11742b58eac819b) (w 0x235c3ba421d8992 0x19d432b421f94fe 0x428423282190bea 0x1a9c30c84dd067a)) (q (w 0x159c56185890b16 0x140475f87d9112e 0x854829421990ee 0x9de4b7833d0662) (w 0x12b485086130be9 0x246c287843f122e 0xcc643b87d9112e 0x184c31686970d5d))) (q (q (w 0xcc41aa85a52142 0x1a4c2c9880904ee 0x87c48d850f02ca 0x25441cf83e50202) (w 0x1f6444b84e91322 0x4c850427790ee 0x9dc252826f202a 0x87c48d821902ca)) (q (w 0x140475f851d0202 0x225c1cf89511322 0x4e4b788770fb2 0x197437480ed012d) (w 0x1c543a38ec902e6 0x19c03787770e0e 0x3fdc2cf8d410f96 0x25e264839f0202)))) (q (q (q (w 0x108454d868d0039 0x23dc28787790ee2 0x246c04b85671a52 0x3afc080821f0992) (w 0xe7c4a889910a02 0x26643ec889709d2 0x21dc29f88770026 0x29fa009c0cd0a6a)) (q (w 0xb0a04bc39f0df6 0x11f42e140138026 0xadc1a78376819b 0x206a10cc96f1f06) (w 0x25fa120c5050482 0x11c00a8b4d0076 0x3e407e8c67007a 0x1c040368b4502f2))) (q (q (w 0x1e44a885010e5e 0x9de2c58ae680db 0x12ec3c38cb31275 0x3452198c7450a8e) (w 0x176a1aac4730982 0x106e365829d1dbe 0xf146a78b0b1d4d 0x1c6c02288e48873)) (q (w 0x11639288110e6a 0xa2439b8b9b143a 0x106c32484390606 0x26442c9897f045a) (w 0xf1403c83e51312 0x106e5ad8393073a 0x179482f82751235 0x9042d986cb0666))))))) (q (q (q (q (q (q (w 0x1a3c2c983e50836 0x12c4219896f1312 0x114c29185270b1e 0x2d6c1c983550662) (w 0x25444c88593039a 0x1a2c4ce85671312 0xcce00980790a6a 0x2d8c2cf806d0f85)) (q (w 0x18e43a2891b0976 0x1a2c43b89511322 0x106e44b85350026 0x13ec83588a31331) (w 0x7c404f8b1d01f2 0x225c56186a7087f 0x26742b388770666 0xcce29a80130d16))) (q (q (w 0x117618a84c91275 0x2e6c50e822d0089 0xc0c144897f0e6e 0x11744cc84390482) (w 0xcc422985230a4e 0xf141ce839306aa 0x2644345857916b6 0x4c4c4807912a2)) (q (w 0x21cc1878792808b 0xc542648cd5081e 0xa2603c89991152 0x1a9c683843f0011) (w 0x13a47008abf0512 0x11cc335430f8d1e 0x16542ba874508d6 0x3804144830f0ad6)))) (q (q (q (w 0x1a3c1998045112e 0x264400985351312 0x1a2c4ce84e912a2 0x11cc68a404590ee) (w 0x20fa144c33108de 0x4bc187c7770e0e 0x310c38c8811026a 0xe4c15282890a4e)) (q (w 0xa2603c8b5b078a 0x9dc2b1824b07c5 0x186426e88a31aae 0x11ac04f821d1332) (w 0x162c56181f1024e 0x159c3538289112e 0x26442c983e50a6a 0x21dc345899d12a2))) (q (q (w 0x27e4b780450026 0x1f7a093c5790511 0x23210ec3150992 0x19040ea84b700a6) (w 0xec19580c909ae 0x25bc55f8ad10c5a 0x69c4ed8f2e83ab 0x255c00a86fd016e)) (q (w 0x3e4092811302f2 0x754850411382da 0x41a4260841a824b 0x266409280f90226) (w 0x5b429a86a7043a 0x225c03c8877133a 0x2544022809f024e 0x44e009868b1322))))) (q (q (q (q (w 0x3e41a181251065 0x21cc3c9870702f2 0x6d43a2899908e6 0x44c2b585950aea) (w 0x1e404f8127112e 0x25444c880130a6a 0x21dc0b6868b133a 0x2662022c0450b96)) (q (w 0x1c1448a877518ae 0x2f1c0bc822512fe 0x4041cf80790ea6 0x1dd416d8482813f) (w 0x1e40bc87050e0e 0x27c4c489511322 0x14fc29c839f0202 0x1a2c4ce8013008a))) (q (q (w 0x1162808ebe8027 0x1f9c36940138026 0x13242c9859f0f8a 0xdc072409f9332) (w 0xbec0c585ad002a 0xaa40f88ad1038e 0xde4b7809d065e 0x13bc2c485f1132d)) (q (w 0x25ca089c96f03e2 0x4e00981258a36 0x40ec11f8be700ad 0x16cc0eb903d002a) (w 0x49e137869308fa 0x17ca022c16d0089 0x184c23d41a7810e 0x15e483541b59b12)))) (q (q (q (w 0x75e1918f7883ab 0x162c0f58515096d 0x2417782f10122 0xf6430e83fb2176) (w 0x392c82f81f30d62 0x18ac403409192de 0x71c07881ca847f 0x8e4072809d0b5a)) (q (w 0x81419c85511f1a 0x24444b40f192de 0x266426485351e46 0x9d4866409192e6) (w 0x206c04889890866 0x1a4c36a905f0c3a 0x24c476f8fe51c96 0x4c850896f0a6a))) (q (q (w 0x4c29a86d48123 0x159c2878896838f 0x2c0483581d50842 0x1c0c3c781c71332) (w 0x4284274807902f2 0x25cc04888770202 0x22b444b409190b2 0x14d417681c783e6)) (q (w 0xa0c3a9420592de 0x39446b7865506d2 0x41ac24c8d270fae 0x28e44cc84c91602) (w 0x1e3c3f38f47138e 0x1bf43818a591376 0x16dc03c81790dfe 0x40434f89511322)))))) (q (q (q (q (q (w 0x21dc29f85392142 0x14d4048891b040a 0x2164009893112e6 0x1d143c78f388123) (w 0x15ac2ba87030f86 0x14d4835817900da 0x75403c89511322 0x1a7c0ea889716c6)) (q (w 0x8161b281a11332 0x18b411cc5a50029 0x225c55f8b6304ee 0x30bc3c787c51786) (w 0x3e466a803b081e 0x1a4c2748535040a 0x42844cc84c900f2 0x1e3c3e58f38840b))) (q (q (w 0x15d438187070e8a 0x1e483581790ad6 0x266434f89511322 0x36744f6424b8342) (w 0x1694062866d03d6 0x9dc4ab862d002a 0x225c0f98abf169e 0x30bc3c98765156a)) (q (w 0x3e466a803b081e 0x13a429a80790496 0x246c00989311332 0x25cc850896f040a) (w 0x4c048804d10b2 0x1e3c210801c818b 0x34a4381850f0ef2 0x41ac0bc88970ace)))) (q (q (q (w 0x16dc03c84c903aa 0x7627489511322 0x33c43a98d271441 0x756080807920d6) (w 0x264400e897f045a 0x216443b810112a2 0x1e3c20b8042803b 0x1c0c3bc877d04ae)) (q (w 0x15d4694822b044e 0x41ac0ea81790ec6 0x16dc03c84c911ae 0x428408089511322) (w 0x21dc29f801d1236 0x2440268999018a 0x21644b980130a02 0x10e1908d10803b))) (q (q (w 0x2460f983d907f5 0x244062c9f7112d 0x266426480431236 0x24c482f86d50642) (w 0x1d8444b409192de 0x14d404890a083ab 0x22a401d40918026 0x1a4c1eb81d30cde)) (q (w 0x49c1378bfa840b 0x225c2bc86a6824f 0x3c64b980f1040a 0x816454803b0029) (w 0x15d42d281a30e89 0x25444c885670ad6 0x43542ea41a389d2 0xce42d6822793da))))) (q (q (q (q (w 0x25bc55f81f30916 0x14d40d186a6845b 0x27b456181b28347 0x19b43578d9d0c3a) (w 0x140b1822d0346 0x7cc55f8b4f040a 0x25bc0d0869f0a6a 0x14d4078891b018a)) (q (w 0x1344cc84c91262 0x2464b980130122 0xce42d68037044d 0x25bc0f98b4f157e) (w 0x5415a8cd4818b 0x24485040f19152 0xb440cf85088123 0xf441f98c471312))) (q (q (w 0x3441bc8b951f1a 0x2c002826d02ce 0x225c2bc86931332 0x1a5c0da400b92de) (w 0x2f2419d8d8908ca 0xdaa068c96f009a 0x18ac359836904c2 0x15d46938ea90e52)) (q (w 0x59c3198ea882cf 0x18c413241678aea 0x30ec4e487990796 0x1bc03a870702e6) (w 0x167c6a08ef70f96 0x1fac40784c902ce 0x25444c888d70ec6 0x26642db81010d3e)))) (q (q (q (w 0x367415b416792e6 0xdcc33c834f04ce 0x25bc1eb81650a66 0x67c0b3891a833f) (w 0x24443b85390a7e 0x4c49880d112e6 0x3c8c4c441678a6a 0x225c3b0891b024e)) (q (w 0x3444cc84c902ce 0x25cc00989310a6a 0x24604888770202 0xb3c015802f19a9) (w 0x99c2f78219188e 0x74c1b9866f04de 0xae1eb81650a66 0x216400e80912141))) (q (q (w 0xae349802a803b 0x18a440d826f18f5 0x3c8c32683db1312 0x10c34c8605056e) (w 0x169c35686b11dbe 0x1f143f386931332 0x20ea017c96f1786 0x19f462385150c0a)) (q (w 0x246349837506e6 0x5200ec01d0585 0x13a43478e010256 0x279c61d817682cf) (w 0x20cc7c488f28347 0x74e3478e00836b 0x5f6070817d1235 0x816398878f15ed))))))))) (q (q (q (q (q (q (q (q (w 0x24c410cc17d0585 0x4e022801d0026 0x158c33a8be10011 0x25bc34786af0a9e) (w 0x1c1c7c48344803b 0x7ec4198ff30f96 0x4040098761112e 0x89e42c88771332)) (q (w 0x435415b80bd16d5 0x123400a89ed032a 0xce423e85b30256 0x11fc850822d92de) (w 0x5cc4198061025a 0x1f2c3838afb02f2 0x4c3b08add112e 0x21dc11389990202))) (q (q (w 0x89e161897310b2 0xdcc33e80c70c75 0x1084096851906f2 0x26647c486c102e2) (w 0x49c85040c78d1e 0x992113c2271236 0x3a24383897715f6 0x1f2c3f5880f0fa6)) (q (w 0x132456e88d71b2e 0x25444c880130c56 0x26244cc83e50202 0xae0cf802a8497) (w 0x13240158f23112d 0x92c48d89891332 0x89c4b9885910ee 0x20240f6419f8586)))) (q (q (q (w 0x14cc2c5851913c6 0x3c8c44b816507ae 0x262448d86930992 0x13a42a589eb0496) (w 0x25cc42c88771332 0x4b448241ed833e 0x13243b08b69112e 0x13a434781010026)) (q (w 0x40a42f242278866 0x3e34726867d069e 0x2ec00a424b92de 0xa641258237173a) (w 0x2a6c06383390b5a 0x2b743e587c30e0e 0x246c137812717f6 0x13a44f58433044e))) (q (q (w 0x1a3c08089990026 0x216443b897303da 0x2c0a05dc2c3033e 0x20cc7c48ff30706) (w 0x2d3c0788163018a 0x287444b81f30992 0x266400989890c56 0x1a9a062c9730ac2)) (q (w 0x3c4700847f0ace 0x2ad444b81f3169e 0x4c56e87cb0eca 0x1a3c2b084e91332) (w 0x2622062c973018a 0x242063c5791f72 0xbc00580f107e6 0x1f9c063826f17f6))))) (q (q (q (q (w 0x1f1450589db1536 0x225c64b87bf0f86 0x31448d802b0992 0x26644b980130ac2) (w 0x1462005c8590176 0x2c161402b82ba 0x132c3e688328017 0xf940268b69005f)) (q (w 0x21dc0808761112e 0x7ec78e81b08123 0x2bec32e88331ade 0x1f14383871505c2) (w 0x4044a889910f96 0xbc2d040bb8c8a 0x225c1f2804d0176 0x235c40787630ec2))) (q (q (w 0x2ee08089511322 0x162c64f80d12141 0x4c405d40c587ca 0x24643b8091025a) (w 0x327c19a8c030a31 0x27045e4861b025a 0x2441da83d913da 0x13419d8013018a)) (q (w 0x4043b0889707ca 0x2464b784e910ee 0x119430984a7193d 0xf94026833b01a2) (w 0xcd433685188177 0x157464f86ab1586 0x27045e4861b025a 0x1341da83d913da)))) (q (q (q (w 0x3164b784e907ca 0x327a048c0910585 0x3e34255861b0722 0x134349833b07ee) (w 0x31e4b784e907ca 0xfdc7c68371014d 0xcec0638b9d0106 0x8444b783e5009a)) (q (w 0xcec1f2804d1a26 0x246c161896f1b2a 0x21644b989890122 0x2f427140918016) (w 0x251c5c0866905fe 0x29e252826b0c7e 0x1464127812d06d9 0x3e245618433128e))) (q (q (w 0x2f243e6855d193e 0x1a3c27480c5014e 0x134689891b094a 0x4044b7833b07ca) (w 0x2c048885910ee 0x84403e802c814f 0x9bc1728d950536 0xb64b784a50676)) (q (w 0x225c01687611235 0x216443b8101014e 0xb6161800b0122 0x2c048c1f3064d) (w 0x2644d740a7805a 0x101c2558007083e 0x15845f28fe50176 0x227c1f2804d01f2)))))) (q (q (q (q (q (w 0x1c05381d4800f 0x1e42c800b005a 0x2e7400a826d06f1 0x28ec16988b9046e) (w 0x186c0de81bf036e 0x36541fb8f8d0956 0x134003891b0d26 0xb4005833b07ca)) (q (w 0x1534004400792de 0x1c161400b8abe 0x3e242658b1a800f 0x3d84838402d9066) (w 0x1fbc098806f0db2 0x13245b4874702f2 0x2b743e587070eee 0x347409d8496814f))) (q (q (w 0x1ddc3b281030782 0x26640538add0f96 0x26444a889731262 0x29e00388590026) (w 0xb641c280ed0e3d 0x6c41f78b6902f2 0xe7c08083e90ba6 0x17541918a508177)) (q (w 0x2afc01b89970b16 0xb0c4b781f10ac2 0x1b64073812f112e 0x25444c88ec90d96) (w 0x266456e87cb0eee 0x1bc009893112e6 0xb45b48179007e 0x1b9438a80bb10ee)))) (q (q (q (w 0x2b743e587770e0e 0x25cc49889990992 0xde009899112a2 0x19c0bb80491ce5) (w 0xdc08180fd1df6 0x1f2c3bb87071236 0x25cc498899915ba 0x29c009899112a2)) (q (w 0x87a01bc859000e 0x24c41cf89511322 0x12642c88770202 0xfa42cd90b71281) (w 0x29643ba87cb0ba6 0xe7c37f87050e0e 0xfbc1dd85e8814f 0x1d543b785d307d2))) (q (q (w 0x1c34388870f13b6 0x1bc63380ed0362 0x29c0b98179007e 0x40458a839f0fb2) (w 0x25444c880130a02 0x24c443b80490c92 0xdc4b98859000e 0xb5c26084da807f)) (q (w 0xfa451485a10b2e 0x1dd43e58a811886 0x1c1438389bb13b6 0x1682024c3c10dfa) (w 0x1dd46948a0b0982 0x37e41f48adb1876 0x416c56840bb8782 0x165c419856b0982))))) (q (q (q (q (w 0x264410d859b0b42 0x2c42062c96f12a2 0x34745408c4f0276 0x1ddc3b289db1452) (w 0xe4c06287cb0f7e 0x40c07e80bb073a 0x158455f86bb01f2 0x225c024868b133a)) (q (w 0x25444c880130cb2 0x17b2063c9731262 0x4bc2d440d1957e 0xfb40b9817905ba) (w 0x23d43e587770e0e 0xf142bc8c97073a 0x34416140e796b6 0x4c01680e7112e))) (q (q (w 0x1122073c64912a2 0x1c1c54d8e051182 0x86c26587cb0f86 0x73406888331f12) (w 0x34648d89510a02 0x16a439d81bb02ed 0x1ddc3838a9905ba 0xe741c988f50f96)) (q (w 0x2d6c1e28579192e 0x158414280d081db 0x3f407688970586 0x4c07380f90206) (w 0x25cc49889511322 0xfc063891b0c92 0x1e42c8007006e 0x4c43b810115f9)))) (q (q (q (w 0x2664003897310b2 0x2bf467a8b02806f 0x4c2b084c900f2 0xb0c003897310b2) (w 0x24c201bc0371332 0x325c053889710f6 0x1c1c34587cb133a 0x4c016807902f2)) (q (w 0xdc00389511322 0x25bc42c810112e6 0x24fc44b402d90ee 0xb4161896f0afa) (w 0x21644b98007006e 0x1bca01fc9310026 0x1f2c053c5a10976 0x5e438287070eea))) (q (q (w 0x264400980790862 0x25cc42c803f12a2 0xd420f403f800e 0x1b5472b8cd517ca) (w 0xb0c44f8561009a 0x325a01ac93101f2 0x282c06240c7967a 0x20fc1ce83930eea)) (q (w 0x264402480bb165a 0x29c2cd404992a2 0x2d8c03687710f86 0x4c2b080491236) (w 0x1260e689511322 0xb0a036c4090011 0x4d418740498092 0x225c64b80c70f96))))))) (q (q (q (q (q (q (w 0x264400980790092 0x40c07e803512a2 0x2164016803f01f2 0x1e01b800712e6) (w 0x143c33f80551c65 0x25bc15b40139012 0xd64b789ec805b 0x30e201bc96f0ffd)) (q (w 0x25bc205403f92de 0x1564b785628093 0x3e0a053c96f14a9 0x25bc5ea40c592de) (w 0x39e4b78bd881a3 0x31f2076c96f0bb1 0x25bc5e440f192de 0x49e4b78ad08207))) (q (q (w 0x42d2097c96f20e5 0x25bc194413192de 0x6c64b78400833f 0x2eaa0dbc96f0521) (w 0x25bc23c41bb92de 0x6fe4b78862837b 0x177a0eac96f03c1 0x25bc51e41e192de)) (q (w 0x86e4b7856e83db 0x6ca07ac96f01e9 0x25bc46f41b392de 0x26e4b7809a844f) (w 0x1a125c96f076d 0x3b42003c0450a36 0x116315825716f6 0x9864e390950e39)))) (q (q (q (w 0xa62133c01303d5 0x82c1ff42758672 0xd41fc42838676 0x1dc18b8044850b) (w 0x53c2ab89528513 0x75c5a3802c8523 0xcbc11b80e4856b 0x812072c099056a)) (q (w 0x365c3e282058c52 0xad64bb873e846f 0x2b940f9832d0509 0x9964bb8264850b) (w 0x18bc182825316f5 0x99e0b28266856f 0x94e1298c4f0519 0xa8a167c8ad1109))) (q (q (w 0x3b213fc29b04fe 0x44e2c48113066e 0x24b210cc21912e5 0x109c3158a710a76) (w 0x5f481c898885a3 0xb4e00389651592 0x15c429b853d11f9 0x15c4216857685af)) (q (w 0xb960c6802c85b3 0x26644ce82d31261 0x3c2422887d485a7 0xb4c00389651322) (w 0x266454b857f0ece 0x25944ce8ac91312 0xb4e4a88991000e 0x2b7c3f18f6d1e15))))) (q (q (q (q (w 0xbb626187d314e2 0x109c31582d30b9e 0x26644ce8ac91312 0x2a5a169c00712ca) (w 0x2b244c482d30af6 0x1c4b28999133a 0xf2c128836e85a7 0xb4a128c305027e)) (q (w 0x16cc06642d38d16 0x1c2868964819b 0x25cc43b81010ae2 0x1c4b2817d0122) (w 0xbbe49882d310b2 0x254c46381c905c9 0x2fc3308d771f62 0xbbc16141c989ae))) (q (q (w 0x1c4b28989084e 0x115c269909285cb 0x1c01c896485df 0xfda172c2e505e3) (w 0xb4c161833b009a 0xb9409f891b07ae 0x1c4b2893110b2 0x40401781a485f7)) (q (w 0xb4c026809110ee 0xb9409f891b07ae 0x1c4b284271262 0x262417d885900f2) (w 0x24c410c82f10586 0x15a43b3825e805f 0x26444a890b70bc2 0x25840b88067084e)))) (q (q (q (w 0x225c42c81390202 0x2460038965005e 0x109c01788c3112d 0x3420b8c00712ca) (w 0xb0c02685610086 0x24443b81711236 0x1efc738893105a6 0x1eb44d987070fa2)) (q (w 0x21644c486dd0f62 0x259401788970ae6 0x1c4b28039000e 0x3e22017c9310432) (w 0x148201cc06105be 0x62400f4043800e 0x15ec1dd87090db2 0x29643ba85d311fe))) (q (q (w 0x4f409986ff0e0a 0x4044888afb093a 0x26244c88951073e 0x3e240e689651592) (w 0x154c2b38de31066 0x21641698043000e 0x15641ab401f805e 0x154c00f887703b6)) (q (w 0x159c16980430d7a 0x1c4b2899d2016 0x2463d486fc803f 0x2e4c32382ab0b05) (w 0x137c1a9833d1bc6 0x5e4419806103fa 0x21dc080809115f6 0x10c35e855310b2)))))) (q (q (q (q (q (w 0x2b244c4842705a6 0x7c0038965133a 0x160c0ed881a82e3 0x199c3148dc88313) (w 0xc940c4861909b2 0x154c0b880d105de 0x262416980430d7a 0x1c4b2899d1592)) (q (w 0x3dc445d4171803e 0x3443bb86d905aa 0x14343d8806f01fa 0x4e436e84291356) (w 0x26444a88171112e 0x1af42a98859005e 0x262421382d30086 0x1c4b2899d1592))) (q (q (w 0x2440bc402f803e 0x1c4b288770202 0x3b6c4db409190b2 0xf740c4861913d2) (w 0x3f635e855305de 0x34407e8ef5112d 0x1e472a891b0122 0x2624213801f005e)) (q (w 0x267456485530d7a 0x216400382d312ca 0x377200fc68b0086 0x29ec4b2402f87ba) (w 0x98a021c4c9000e 0x9ac138802d032a 0x4ac2d984e5163e 0xa4c0bf409188fa)))) (q (q (q (w 0x4ac04884e5029a 0x2662048c1f908fa 0x20940bf40438086 0x5207ec087022e) (w 0x244272810f04e2 0x4082048c12b08fa 0x38a080ca8b095e 0x12e4043820b07fa)) (q (w 0x35f42cf81031066 0x29dc7e487bf0a6a 0x24c402685710676 0x536003801f12ca) (w 0x198c31f84f70205 0x6ec3098f510bce 0x25944dc89892142 0x29e46be4171800e))) (q (q (w 0x246c09781899066 0x25942b8801f02e2 0x10c026814d000e 0xb2021c931133a) (w 0x1a2c021414d865a 0xc5c11b8ff28087 0x5fa0b8c4c900ee 0x12c40f541958236)) (q (w 0x2441fa8e47096a 0x11f424680350202 0x225c85081f90b66 0x266432f8989028e) (w 0x164c096899d12ca 0x5fa048c007003e 0x2945014101810a 0x197c4c480911236))))) (q (q (q (q (w 0x25942b889990992 0x39b44c44091800e 0x246c6be87bf014a 0x225c14181471066) (w 0x15c4048804d0582 0x7c0218931133a 0x246345800712ca 0x1dec30290c91761)) (q (w 0xcc20e86cd0a16 0x187c0554033802e 0xe1c2e041db8c3a 0x2ec415c878b08ee) (w 0x229c20789af185e 0x25fc01981db1bde 0x254441980770d1a 0x24413081490286))) (q (q (w 0x46c0e281810396 0x10c0a3889703f2 0x1584498801f12ca 0x49a0c0c99d000e) (w 0x1cc4597420b9512 0xd643a8875713b6 0xb1c038822b020a 0x15c429f85390f32)) (q (w 0x18c421187ae8433 0x6045a782908457 0x225c0fc812d0236 0x1c4b28043028e) (w 0x60629a801f1262 0x21dc2b8822b0431 0x10c4c889510302 0x606048800712ca)))) (q (q (q (w 0x1ae40bf8367175d 0x3bdc0ef835901f2 0x1d9439a86e513b6 0x60423387cb0f7e) (w 0x4b44c8857104c2 0x225c0fc81430122 0x1c4b28043028e 0x6064cc801f1262)) (q (w 0x1fc6ce89fd15a5 0xf5c37583768433 0x8ae098869103f2 0x22fa11bcad71331) (w 0x1f9c1e4909d0e3a 0x1f0c3e289db1536 0x5040a282370f7e 0x8644bf822b112e))) (q (q (w 0x1fc264899112a2 0x262409882b9003e 0x266400389650cbe 0x278c4634219825a) (w 0x8ae0fc83d706ee 0x1c408281911539 0x5141e4873f0db2 0x1c7411588970282)) (q (w 0x1f1438a89db0fce 0x119c43b87cb0f7e 0x14d464f854b0ac2 0x1a4409882b90432) (w 0x26444a8865f1312 0x26642648965025a 0x246c00f800700fe 0x10c498899d0302)))))))) (q (q (q (q (q (w 0xb0a03fc68b0122 0x7c0fc8141864e 0x1c4b28147112e 0x26241068130828b) (w 0x1efc4ed8ad31b1e 0x20cc03b84cb1afa 0x24c44ce804d025e 0x7c34581318ae2)) (q (w 0x246c0038965025a 0x10c048807f028a 0x118c15340439262 0x1eb436f87e7078e) (w 0x1a8c16b407f8a0e 0x1d9c25087be828b 0x35bc29f85390b3e 0x20ca0c0c4c90ae2))) (q (q (w 0x14d44a881170066 0x103c453403392fe 0x1dc18b8def15c2 0xca0c8c83303b6) (w 0x7c08d81cb0d1a 0x1c459740338a6a 0x118c39f81df0db2 0x1cd44ed87e71dee)) (q (w 0x1f2c3df87c50eca 0x98426485710b3a 0x6ca0efc1490286 0xf2c3a141b3806a) (w 0xea40c0853f0a72 0x60626485710732 0x984264857100fd 0x2444a889910302)))) (q (q (q (w 0x1fe00389650086 0x19b41c088410bc9 0x76c0c88def202e 0xc5c346897f0b66) (w 0x20cc045805300a2 0x524148817f0066 0x72c03f812d0286 0x60443b811b169e)) (q (w 0x10c4c889510a6a 0x278444b81f90ae2 0x244130801f1262 0x1c4b2865f1312) (w 0x77c1584033933a 0x26444a880330b3a 0x24400389650086 0x7e40a089990d16))) (q (q (w 0x24c400f89e1112e 0x3a1a019c00712ca 0x24449885350432 0x26744cc80331236) (w 0x27ba03fc00712ca 0x2a7420980210306 0x225c2028071020a 0x86464f854b0456)) (q (w 0xa9c0d08a77025a 0x3c3c38e84630e76 0x26cc4ed84a10fce 0x1fc2ce87bf0f8a) (w 0x7c4c88951133a 0x13242b880431262 0x197c4c486910122 0x246c00389651332))))) (q (q (q (w 0x5144fd40218066 0xfe403b83b51fa2 0x21dc0d882031066 0xeb41cd83ab0d8a) (w 0x25444cc80210d3e 0x10c498801f1322 0x1c4b285710b26 0x86019891b0122)) (q (w 0x4c4097812d0311 0x1a2c2b88931133a 0x244019891b0042 0x860038965003e) (w 0x98a019ca0f1bbd 0x2dac2518f030216 0x394191826b01c6 0x49c05e81f7010e))) (q (q (w 0x3b6c2dc90e08087 0x13fc51186730cfa 0x13b40c580f70c4a 0x2e5c148817f0c52) (w 0x49c05e8043062a 0xcc43b85610236 0x225c096883303ee 0x21247e590011312)) (w 0x15c400f865f0992 0x1c4b2899d0782 0x841f286cb1332 0x338b26))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,19949194611137382822494212),(3,14429388853),(4,14631420108),(5,14832746653),(6,127008962437172),(7,8892393618947298459688),(8,3210026229191600709640),(9,4665503919204100297630403827720233),(10,9798992004),(12,153933305790469),(13,125906028175412),(14,5132034007548636241069082120913053),(15,10201530421),(16,65977207750709),(17,3568522146194199704781758778431131044437704710),(20,515044718053547161499015979150),(21,74357129229057803179778195),(22,12483674284),(23,68009715129624356646543510),(24,125909182554232),(25,8854995667711586394165),(26,106115691282591),(27,887296548303675526),(28,596752991259494036345916170249),(29,1031445275376517253),(31,106115355779217),(32,1612442605138944007),(34,34155954870271861999345672),(35,153934245339143),(36,116008275722372),(37,16979533911),(38,1157564208629350464),(42,1139540462862188716),(43,8560081975006121230376),(44,12953264180),(45,6715326497341697884257),(46,9076694405056833142919),(50,3800452665380647936007),(52,84121834545192),(53,36573917189971060633870361),(54,8449590688689067106452),(57,508960090045816887),(61,138548733771828),(62,79723788034088),(65,79723788017704),(66,689131016530862120),(67,84122371432488),(70,684622468900487209),(71,83572548509737),(75,423374102792151069),(77,69822218365786768201179268),(79,626470203544687174569549111337),(80,684615321202122776),(81,9298122889581065871412),(82,15238051037009635106856),(83,109411407282228),(84,1042376646607885932362908114969),(87,119696643127111071736283165),(88,1441187618577784849),(89,67962582286406772106685809587392741382),(90,1031390288989814824),(92,1031441972680376372),(93,2150175606162427542832904564580356),(96,557135586046667267725002342535),(98,105015642783903),(99,3579082698509479231496),(101,13909322466468246855711),(102,1062976521021718568),(104,1153060609002799278),(106,8301904111468586385432),(108,72544035607002593332985896),(109,3245547058904539065788997959163953),(110,9335137995816192131278),(112,139103321989175),(115,66497340320449363042345108),(117,8080642276071874658451),(118,67102135271649454511538321),(119,10268680278),(120,1153060607593136300),(121,11007057972),(122,515045625116864774940935815313),(126,4462583247220571693805436729753640),(128,48362678163893039875399720),(129,1139543211641413806),(131,1033125766064871907334),(132,235851754471441),(134,14094960851357212065870),(136,8117288055794293694516),(137,4888630233094745395196537099960465),(138,10000425012),(139,990878239953133701),(140,77380144857962414540718253),(142,1589806406750773265),(143,84122639941766),(144,10268876852),(145,8117369121137342062644),(146,14429388896),(147,8117351106189076889745),(148,10000310324),(149,127008962027560),(165,8412152194057900466201),(166,869296994543583272),(167,716156463324733575),(168,1044926384022028328),(170,4103505915361204204084662943538458980602298414),(171,968374534258720808),(172,40047537162667575893057693577821429896),(173,9335083949869669654580),(175,6752219967892031258649),(179,69823915691447919261663272),(180,8523251546600273862791),(181,1004420928095117408),(184,609136323132927121492306894865),(189,15090877862453650563113),(190,139103321989240),(194,77380144799411771899355281),(195,211027136001348743023440463666500318997117475177619484),(202,720662262310944904),(205,60476830769177),(207,596756922519027675921940381841),(209,119996218070701036592578564),(210,360326454774497288),(211,72845344517513891003113512),(213,51509856729003732233087007804929392656),(214,74357498019799896817729576),(215,8892375573758436868136),(217,549703714459905872631067492484),(218,5313202778516258078745),(219,1031430430359216180),(220,61147003104702565368812894654262804524),(221,1139543212245393585),(222,132503634845841),(223,1139543209829204020),(225,8080394567646874599564),(227,58336611355128710860038169),(228,2687563779633877323870916231433446813343031416),(231,544974042382540825),(232,105015575683230),(233,8523395679382683246727),(234,544756488549490769625015885969),(235,52896408282395678191190056),(236,864777997927505945),(240,132506252222623),(242,1031422182813761588),(246,8449478081103512387636),(255,1139536065151549495),(258,8620633217875092848282526047084552),(259,202326246514785),(261,2497982946279023198574298361758750270859387016),(267,1031424929914322984),(269,9076829514694921470004),(270,4169428084752600539177),(271,2150175598304372799328918849134612),(272,122610379268216),(273,37783101119874337782046742),(275,72543998754043544495751220),(276,125906027847732),(278,23112671044177686798936878596576808366314305404968),(280,7139717697535322645810782765695020),(281,49187358562692026742142920777399328772),(282,95118829191208),(284,609133602644441528596545290372),(285,90718635196456),(286,125905154768936),(287,508966138433634366),(288,8892371100950639337592),(289,125905692565556),(290,125905155432500),(291,774709854475821097),(292,1026915284114505769),(293,70124560519169264784408616),(294,4169401061505099030553),(296,4169356004065664114713),(297,14094645594431802384392),(300,1333122117772058631),(301,38385921040764525872795282166681763865),(306,520012603435184742362957503947114392387600),(307,569519521387219274613153587241),(308,96218475716648),(310,100616522227752),(311,127005875298344),(312,127004801294376),(314,7121190900159715803176),(315,1031446924644360351),(317,819750800901324841),(318,1035923583015108649),(319,70126183859674299409661992),(320,111233277801849628905512977),(322,1153027618150522920),(323,299613529804854490137140461593),(324,4169428084749983096849),(328,393712388476550109485916627064),(330,391848905400516633),(331,15033172055),(332,792724804889280552),(333,1044931881714614312),(334,131957033566249),(335,1139528363938881564),(336,1085494515534463016),(337,1044931881580167208),(338,56631359037502),(342,544992184123187241),(345,1062975421308510260),(346,122115601589004097561149484),(347,4169428075403597389832),(351,4259943287051780640651900080055516010534780957),(356,515044717463179285298995593348),(359,7084261346376201723929),(360,1860087259002101847),(364,508963389251969103),(365,237501424607311),(367,72845824128356207287140392),(368,15681453008141989371951),(371,520009944958900858198947247677957363826754),(372,72544109497576520995094580),(374,13245271212161403379789),(382,210013633650735),(397,51681207705622),(400,106114751782952),(401,97318524297256),(402,132503030849576),(406,106114751766568),(410,9445818463005751959728),(412,106114751537192),(413,132504104607784),(414,132503030603816),(416,1139528916379344948),(419,66528037576798),(420,12282388532),(421,12550823988),(422,12013690932),(424,6752314559432829083688),(429,11946721332),(430,11946590260),(431,97867541938228),(432,42540285934638239735802494555430191254),(433,11007066164),(439,18740379562070184911118358),(441,104465886920854),(445,2892057),(452,66527366488151),(453,81922609283096),(454,1108009767241474203),(455,138546787024920),(471,14020088508101261893661),(472,945875654325134669166414045189),(473,307041168527758110209454997532),(476,138546585698328),(478,122113314206249757130022941),(479,26296534901072136656592904),(487,558512880690389039),(489,7932955736241568268447),(490,11806479192864413949969),(495,1076465876877131958),(496,6913007695),(499,1585384727182581852),(504,3800466176181140906009),(513,8120721449),(518,6912663599),(522,689116718047944756),(527,125358017388676),(532,51682885181447),(535,7181353014),(536,3579091739244912386068),(538,207265525792815),(541,126458200178887),(542,562985691509088278),(544,609131486839388890210349948953),(545,983009019209995691254937231378),(546,1657386792662171745),(547,13909353990567066345520),(550,140754468241460),(554,15053020595190753755202),(556,8117283551094349283441),(557,9076883578784056729640),(559,53332153065480),(560,421988520639291050457201501006548221460502),(562,132506789388328),(564,14161658060),(567,307041169708493862060008423452),(574,128108608659496),(575,8523364123394603802664),(576,1697917539570868265),(577,53171269989667405922270528088012300317),(579,8412706204989036666932),(580,57429880105955486069825671),(584,68177841971287),(585,100616924201000),(589,74357129229057799958372487),(590,2398355985746165399560),(594,132506789404712),(596,1026875694917255192),(606,15034138720),(607,21542740047),(615,2292174755704676234238833057022001),(616,463918594737496089),(624,9076816018191838306356),(626,1071984270166769830),(627,122113314174702019548659741),(632,1139528365683712054),(634,34156213174254879589802025),(641,17614238568164833406926900441416704025),(642,1085494519158989007),(645,9335115476717939490980),(647,8191322758108935544991),(648,8301967182756440096913),(649,131957033582633),(651,1441218405574623277),(658,53332488495135),(660,1085495068914720932),(661,8052413747579061154962553893527577),(662,127558717841460),(664,58488547095799759462933123253595029532),(674,210013902258241),(676,123709756571796),(679,139104060399773),(683,707149264204210309),(690,3579060199205053472785),(694,1585335794821455903),(705,1013432525396369528),(706,8560320698773867495464),(712,72543998754038044789473308),(716,12282175540),(721,49183464248426962298819205536252354581),(722,74357129229057803783757959),(724,2271793298505211346592743012057097),(726,1080944184649654312),(728,1139528366354800704),(730,8892362092100639424552),(739,8194979876983737725385889164959773),(740,139103053660364),(744,60480052248614),(747,33854018585804027250196524),(753,14942159953224739758086),(757,72846230033291969760231464),(763,933481146750405785069199499272),(764,2398261396959851085841),(766,435607954930828453739312737378324975919110),(767,968361341193601156),(768,262474118076930293647676858374),(769,74357498236005668642414632),(771,15302574166),(774,13577366650331427348521),(775,1085494519158644788),(776,2398355975300804952081),(778,9298127387683134537768),(785,170427993694255),(786,9335079406134445023319),(787,1135039063399170220),(790,8449599697538193670292),(802,56628540022791),(803,131407076245678),(805,299613529620247432313098706969),(808,15680241429891399680048),(809,102815344263220),(812,436899745752342559),(813,544983388030165017),(814,122414069709916001290829830),(815,62129319977047),(816,72845455256526777952116878),(851,66498852827340623265382425),(852,13577312601639481778217),(864,12101712696678088753177),(871,436879402975092761),(872,252565762797351157964002607108),(874,9335137994716075720768),(875,1585335794821365789),(876,1823994134176776196),(877,1842008532686258180),(879,23019110462),(880,3800421130838347137049),(881,1139537163924217958),(883,154485075001366),(886,3318031),(887,247718872306884616),(888,72845713664078841734471825),(890,519969071015459071414569056472053036974111),(891,12282265652),(892,1153027619291398207),(896,3449113),(898,3514649),(899,3547417),(901,3350811),(905,62568921770066171340759190),(909,3547423),(913,100616321007668),(915,12102523333613012975620),(917,193520556818511),(920,3481897),(922,3547433),(924,12282134580),(925,1783483730447679532),(927,1819512527466643500),(928,508960089576169534),(930,307041169708493860410606764060),(935,11252991316006586122306),(943,231451358846998),(946,3547447),(947,14942340130748496445506),(948,1441187617906696221),(949,4058720593213074628633),(955,3547457),(961,227056533643319),(967,3481929),(972,14610298737421724516418),(976,1441214007528054801),(978,2271892347914856037619194541916176),(979,12618536782715201241110),(998,9445818439365110784145),(1004,436884901539864605),(1006,130302598029444),(1011,3481969),(1012,567044850418962585529831628948),(1017,15302066200),(1024,3416445),(1025,4422080338314117699579800034803847),(1030,1720437186572705854),(1035,725163654659670032),(1037,119860593524856),(1038,15235055668),(1039,292768063391318033),(1041,35738154885142),(1042,824242854582845560),(1047,7932969212397511671838),(1048,479170744036687511012086748975743252226077),(1054,869299743725125656),(1059,548888),(1071,5866771763054439981108),(1072,446469076742395287898642715249637266571280),(1079,125354795540508),(1081,1477224662806372377),(1087,122113314174702018474901533),(1088,10201571352),(1094,1134989028707237940),(1095,138552894521440),(1096,986376289995956372),(1101,138554573168781),(1102,125906362728488),(1104,4612194978515957301277),(1106,2695441),(1107,138003474841748),(1109,2150175607069490846926199471661060),(1110,53330005188633),(1113,1139532216121892960),(1114,1010196854899879905402200621122),(1115,15681344921750932480047),(1118,74357719601440902302318798),(1122,7933045821429597528223),(1126,563003284097769503),(1128,12282208308),(1130,3800276999706077503508),(1131,1062184593820041681650153889812),(1132,968361341596360756),(1134,1139534415145738326),(1136,34155954870277359087591444),(1139,9335137992516649820246),(1141,15234924596),(1142,11945803813),(1143,1139536064412590180),(1144,90169886793780),(1146,495449291633688638),(1148,124825649622825273462874167),(1149,4169450571960519172113),(1151,1819512527936544812),(1152,423386195674996755),(1153,15089999660526313381934),(1156,1491011),(1157,74357461270451130555687062),(1162,1139543212379906212),(1163,126457864577158),(1168,16913301625),(1179,193520556761167),(1181,436893148682518559),(1185,227053312335894),(1186,188022595969046),(1189,11007139892),(1190,67102504287595721525436558),(1193,80273342496888),(1195,968361341193584760),(1198,11946467380),(1210,138546787385430),(1211,210014103363639),(1213,15089828501747556081668),(1214,16980476123),(1218,732948758531360015135107252228),(1223,175926222905385),(1225,125354527105048),(1234,990910128676118580),(1236,16912416869),(1237,3468379737509561810952),(1238,3579060201952221798408),(1240,9445872497402301284404),(1241,3383639),(1242,436899747228737561),(1245,3383607),(1246,11806479219254303727645),(1249,210013230915615),(1250,1062977070778040357),(1253,16979828788),(1255,210014305050686),(1256,74357830281905344559308935),(1258,1771072098453726347272),(1259,193522435891277),(1260,10537312308),(1261,3383679),(1262,381133864561195213698560981336115002925074),(1264,5838921759),(1266,3800466176180469678111),(1272,436900846270660639),(1273,725145517147291678),(1274,11946663988),(1275,53331683106847),(1276,125359358943328),(1277,53332622934078),(1279,81922609283100),(1280,51681409089596),(1282,4058747618660606066710),(1284,4169459609948045951017),(1285,3514721),(1286,2892097),(1288,3579082717203525869585),(1290,53331683164191),(1291,4169401061503622676521),(1292,14905446628856040898589),(1293,210013029670967),(1295,35738154885158),(1297,57429843203460139597349006),(1298,16577101876),(1300,175926222970928),(1302,4169428067157797052441),(1303,262473514794756239832709087236),(1305,14906410425567597305916),(1306,20771479616327491572077829284180713516),(1307,84122639728692),(1308,1153060609002873052),(1309,140754468831411),(1311,7932780077155946315804),(1315,1204276),(1316,4169428084751660933151),(1317,10920936392636995239961),(1318,140754468184116),(1321,3579091732649453535280),(1326,1153060609002676381),(1327,15301845112),(1329,16577232948),(1332,1008887686834339892),(1333,10331167588657244872712),(1334,140754468700269),(1335,66524816064572),(1336,3383655),(1337,9335052421375286984858),(1338,508963387104280624),(1339,227055460081686),(1343,175926223011895),(1344,170428664832038),(1347,2629929),(1348,37222724788103240020365959704943403144),(1352,188022998622278),(1353,14362542177),(1354,3137879),(1355,62129319952471),(1357,3449161),(1359,436899746759098376),(1364,83572547723273),(1366,226506979418206),(1367,76171182117838041390874820),(1368,66528037576735),(1369,9335097462319832473652),(1371,423386199097917508),(1373,11946631220),(1374,71335072983983904049627188),(1375,1139531116677685405),(1377,1004420928095117432),(1378,23690199102),(1379,53331683188767),(1381,15302656096),(1388,194068164886588),(1389,3579091739246523301948),(1390,193521630584924),(1391,3514697),(1393,4169401060401426366472),(1396,1585329197751713809),(1397,1787965337157812228),(1398,70126146921143557438939268),(1399,67299307004308901388319978416165470252),(1401,119696643127111072944242717),(1404,8892402629997260054577),(1408,12101573072442370629657),(1409,436899746759081992),(1410,1477242806694625348),(1411,12101528030948404568089),(1412,4169459615997507649616),(1414,3579091732647842619414),(1415,4888652519338559649412119413268620),(1417,8523220018653901873302),(1421,3579082725447514095624),(1422,923325895078477969),(1424,2150098845719558013830939430526982),(1425,2287643984011888607240),(1426,1585329197751574557),(1427,544988885789384721),(1428,1927670940226666576),(1429,279807698139001511263187812377),(1430,1261038134985170951),(1432,2398355979149095649300),(1433,563003285842878534),(1439,1044961022799282309),(1441,2398346971949840908296),(1442,153934379556886),(1447,990879889623326867),(1450,360326454774513672),(1453,53330676514847),(1457,100615985537171),(1459,8855139752659871146012),(1460,3579082725447514112020),(1466,1441187618913329169),(1478,28412155085388391460806675),(1481,72845455265533977341075592),(1486,968374535333118072),(1488,4169401036213244305413),(1496,508966136084504593),(1497,62128246087728),(1503,423374103261962269),(1505,193520556703775),(1510,196825936879654),(1515,47833118138393),(1518,1153060609606951141),(1519,7139670653093635900641845482405892),(1521,9076843046387410083975),(1525,1477288987256954888),(1526,609136323133350497794323972231),(1529,8892371100950437871782),(1541,12101951378110745485337),(1552,596749970605233053198351302801),(1559,1477242806694608904),(1565,14647012062339038109700),(1568,1612350795918270505),(1569,210013231210558),(1571,139104060407987),(1572,869283249304879120),(1573,121504155836496),(1574,16913301624),(1575,25635987503),(1576,1261030437598470149),(1579,1441214007528095785),(1580,227056064143447),(1581,9335137996365679403184),(1585,4169428084750654341168),(1587,212945636025492529259076435972),(1590,360325355262885896),(1591,1396149973036507155),(1594,3088681),(1595,193520556793885),(1602,175930249584699),(1604,108313439338637),(1606,125356540370998),(1607,1261038134314082312),(1608,725166955476254736),(1611,193520556802079),(1615,139103053660280),(1616,125358687854678),(1617,5111763974927156791759565879345288),(1619,1153060609002873019),(1620,62870046294216368882516103),(1621,2398355975300804935697),(1625,14905446628855839596585),(1626,180333127974920),(1627,9298127387684947132540),(1628,1396146124343336982),(1642,120960709066900),(1643,1477224662940590105),(1645,125354929758238),(1647,19949194611138482535448580),(1648,108312969494662),(1649,1477234008655077393),(1653,66522131382292),(1655,14508622630532926236950536),(1656,1771072098453726330888),(1665,40047476325349842108685269237264162951),(1672,1153027619761291439),(1674,436900846270709768),(1675,238052656554043),(1677,702630269400129597),(1678,170428664832022),(1679,238048629997628),(1680,1333157301674344456),(1681,227053513662486),(1683,14942340134597927993410),(1684,14610298741271156064322),(1687,163281839251494),(1689,3579091739246523285552),(1690,1080987069898653895),(1691,1585335794821480477),(1694,9076798001593969721415),(1699,11990775497364351410180),(1704,3800322043399738040328),(1717,1396151622303997977),(1718,130307430326404),(1722,196819494248527),(1723,7674638256168252850309),(1726,193520556818449),(1729,170437120548886),(1732,9445872513900143747292),(1733,1589832798251614288),(1735,3800466180030908203016),(1739,4169459609949858037808),(1742,1139548160047939757),(1744,120960977502356),(1747,1585320400987488287),(1760,1477242804748099601),(1773,128108541542441),(1782,139104396026081),(1783,139105000063133),(1788,292768064666525718),(1789,1441187619047546897),(1792,74357461301979076927676551),(1793,9335137996365948010660),(1794,153933305790481),(1795,1720428389808480311),(1801,8302025731200729170068),(1802,1441187618913443871),(1808,210014103412791),(1818,14906410421716555005996),(1829,140754468692125),(1832,262470492037476332793527459884),(1834,463918594066292761),(1838,589329584920166268654061821960),(1844,227054990139423),(1846,227056064118871),(1849,508960090381402120),(1854,508963386433019926),(1867,9076667379610442629270),(1869,16913301628),(1870,227056735281246),(1876,61147003104704680988997221355635703874),(1878,508963389252026448),(1881,262472003526792244406432153644),(1882,13023761630398553096200),(1883,124809335308436),(1885,193520556818509),(1887,8053768216),(1900,122113314174702019078856733),(1904,9445800424966601416864),(1919,9076870068535266394247),(1922,2535563670948496279326200072478766),(1923,684628510845075480),(1924,196820165517399),(1926,20856405592772658254225414),(1929,309519165997544756919495245870),(1930,1333091880732491801),(1931,10920936392637465042952),(1932,60480052535383),(1938,279807395833728110513388732462),(1939,2398346971950914674708),(1944,210013633912911),(1945,188023401308247),(1946,10920927390935567114248),(1950,175926223003677),(1952,9961593115210722435078),(1954,1157564208629153856),(1960,1085497268072390852),(1961,11806335077677747380245),(1975,59243416400319521383055493),(1988,79172890468361),(2004,76473450434699699634307231),(2008,824246153117728888),(2013,3800466176181140906025),(2016,74357830281905344559308966),(2017,1013429776952729720),(2018,9445872508393927114780),(2020,53332488675350),(2021,436896996973273110),(2022,436896996973273113),(2023,752181411314696312),(2024,62128246087688),(2035,4169256928720676110353),(2065,1477234008655208465),(2078,74357793388417197140197542),(2081,9076838540037728886919),(2088,9445818463007429484711),(2090,3210012722241009295368),(2092,6287809447624055307756440889163798),(2094,512560070679870683213390626860),(2099,3210026233039891406856),(2101,4169401061502011777044),(2102,391851652568784904),(2107,5645361291824506896504),(2110,10330568524684251570196),(2113,463906499774046249),(2116,153933305774097),(2121,633893310308972276954982228088),(2136,15033630807),(2137,10201342039),(2139,193520556679197),(2140,66523205148692),(2151,1333101226581327889),(2152,67103020796430335752716433),(2155,1139536614974398628),(2164,125908712800453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2694931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35f2021c571012d 0x41c224407195b2 0x39b43a8878906b2 0x108455b407f884e) (w 0x89403f898909ca 0x103c20f846500ae 0x26425c84eb09fe 0x2e4c16f83df05e6)) (q (w 0x21c10582af03ae 0x20cc19e8127034e 0xd942b8816d00e2 0x50c09680330782) (w 0x46c2b08fcb0292 0x10c43b81ef133a 0x25942c989e1112e 0x7c01083e5000e))) (q (q (w 0x2a04183860080e3 0x1ddc3b28e6d07da 0x20cc6be87cb0f7e 0x2d3c448808505be) (w 0x15c4038839d0726 0x3f2c0a480330782 0x7bc4ce811b0ac2 0x225c4c8804310ee)) (q (w 0x84003896513c2 0x91c48a4071803e 0x49c2ab86250552 0x7bc08d817f0ac2) (w 0x20cc08e8d7c80ff 0x1c47dd898900fe 0x4b444b804310ee 0x15c400f8fcb13c2)))) (q (q (q (w 0x267401083c112ca 0xce3458033000e 0x167c3df8a170149 0x10e2648571073e) (w 0x225c04381530329 0x2ba46d38833102e 0x13242b880a50f7e 0x21dc4b2865f1312)) (q (w 0x15c42b0809e80e3 0x1c4345899d12ca 0x197c4c4804310ee 0x246c010801f1332) (w 0x10e00389650066 0x9bc1bc83510359 0x47a038c691094a 0x5fc05b807f821e))) (q (q (w 0x12e40fb808701c6 0x35f42cf83011066 0x39b43b687bf07d6 0x1fc0bf40858ae2) (w 0x35f441981f7010e 0xdcc1368e6d0f7e 0x1c44c48085076a 0xe7c3ec889702a6)) (q (w 0x1c4b285710042 0x7c019891b0086 0x7bc5b1810080e3 0x3f203fc11b02a6) (w 0x15846be88330402 0x2334734899d0f7e 0x8408d807f112e 0x246c00389650ae2))))) (q (q (q (q (w 0x1c443b801f0066 0x1dc2658d8e80e3 0x1c62c896480ff 0x31dc49b8454810b) (w 0x1db43df817b216e 0x35f45068b74810f 0x42dc63b82e68117 0x24604389db0ae2)) (q (w 0x15c408684231521 0x26cc4ed817b0fc2 0x21404887cb0eee 0x26440218649010e) (w 0x2594010807112a2 0x20483b4085800e 0x21e651800a8103 0x24600f811b0395))) (q (q (w 0x49a04bc3dd02b1 0x21c048409f8ac2 0x63451140878b26 0x254c062802d016e) (w 0x27c0438099013a 0x46c5b18081012e 0x225c419881702a6 0x15c400f8b5b0116)) (q (w 0x1c4b280331236 0x8403880430b26 0x3ad2043c08510ee 0x1dc2658d7d0626) (w 0x67c0e588330126 0xc4c49d407783de 0x2fb4024408b8996 0x13fc75b84ed08d2)))) (q (q (q (w 0x26c48a8625083e 0x72c412809d048e 0x80458e8117038a 0x1dc44b808b1066) (w 0xcc48d85710d22 0x15844b280710086 0x21c1d0899d0236 0x21443b80070042)) (q (w 0xf745444049803e 0x63404f8081037a 0x54c0f78b4f038a 0x310a03bc11b0ac2) (w 0x369c2378f33152a 0x39a415287bf07ce 0x20cc03b8897078a 0x2674024898900fe))) (q (q (w 0x21443b80870742 0x26444a8804300e2 0x15c40108593003e 0xcc48d800712ca) (w 0x25cc28f801e800f 0x5f44984007800e 0xcb4313401f933a 0x273a010c2a30b86)) (q (w 0xce31589db11f2 0x2a7a021c5310b35 0x1dc2024c53d0982 0x19d470140718152) (w 0x137400440779b12 0x274587866280ff 0x20615483370c2e 0x2054030815d0459)))))) (q (q (q (q (q (w 0x30bc0b381d31922 0x17142078277164e 0x22b423e85b310ba 0x13a443a886710e2) (w 0xd9448488d6810b 0x1e3438006810f 0x24631885750d69 0x1be0378027185d)) (q (w 0x24e6be85670bed 0x169204bc56703a5 0x1b8c4c5409b8b16 0x3884070892a81cb) (w 0x3de2fd842f132a 0x3f64b388dd1245 0x1c9a080c3210299 0x52082c16f1a8e))) (q (q (w 0x38442d410783a6 0x132c04940d581aa 0x93c2108bf28127 0x894207828b039e) (w 0x1e430989151ea2 0x42e34a87fb0e6a 0x1fe450580750125 0x15b44eb86f480eb)) (q (w 0x1b62049cf310af2 0x1fec383873f0082 0x10634a87f114e2 0x2472086cfa90011) (w 0x16c4499410f89e2 0x349c3958766822f 0x37208dd0b718ee 0x15742e440dd8a0a)))) (q (q (q (w 0x3f607e8958823b 0x434208fc0c507a5 0x124421741278b16 0xec13b8238825f) (w 0x257a01dc4e921d2 0x3dc4b641318922 0x50602580fc81ef 0x50e31b83cf0d6d)) (q (w 0x22d20a2cded12c5 0x1c4c01641498a7a 0x2fc26b8661018a 0x224458e8008829b) (w 0x314244801482a7 0x63c0e1809d0132 0x3adc3f4409996c6 0x2c2c690e901da))) (q (q (w 0x286424140998132 0x120434a40ed8236 0x12c05c41598c56 0x2e6003851d00f6) (w 0x1c090823d06c5 0x18fc77f8ce082df 0x1540f781110cda 0x4460038def0ac2)) (q (w 0x1f2c2eb8777131d 0x166c24783a3072a 0x14d408e8adb11ea 0xe8c1ca905c82f7) (w 0x206c016853f0a72 0x1a5c34c89fb1402 0x44443b817b0d5e 0x183c48a8f510832))))) (q (q (q (q (w 0x262444b85e70b66 0x19242b8816d108e 0x26444f083c10c26 0x446003816f1f76) (w 0x4440bdc5991235 0x10545294111800e 0x5bc4cc83150992 0x259400381110ae2)) (q (w 0x44428f84bc8223 0x1ec28e80b91262 0x32d203dc00700b2 0x16d42d489770b9a) (w 0x19f462783b31502 0xd7c514851718de 0x1ddc3b289db15be 0x29bc3fd87f10ff2))) (q (q (w 0x26544aa869500d6 0xf04324807b10b6 0x138205cc007047a 0x43a40168111800e) (w 0x183c282845b0b6a 0x5fe003868f0b66 0x1ac05c89d910f1 0x1ec42d817f1316)) (q (w 0x2e60038967132a 0x7c40a990431315 0x20d45258015005a 0x89412182450696) (w 0xd7451288eb0162 0x23643bb873506c6 0x1a5407c88790ff6 0x226405c90b90c96)))) (q (q (q (w 0x216c4ca8955115a 0x2c6003896700f6 0x34378811300d9 0x8ca036c00702ca) (w 0x1da408d8c670e42 0x3a4036887918a2 0x282c0af883502ee 0x3e43bb87070e6a)) (q (w 0x1fec3fc80cb00ea 0x185434a80792172 0x247400686931316 0x26544aa85b70162) (w 0x259c274807b10b6 0x273c14340b1800e 0x185448e40b98782 0x111c4ed83150172))) (q (q (w 0x1a5426483470fe2 0x26544b380b11336 0x2c6003807b10b6 0x34280838901c9) (w 0x1ec42d8fcd021e 0x2c600380b10a02 0x188c1b58c6f13b9 0x1ddc3b287071452)) (q (w 0xf0434a8a6f0ff6 0x2c605889748227 0x60603d885b0cb6 0x6040c1c89d021d) (w 0x62600380b10a02 0x109c0bb80250209 0x1c1c03c8b072172 0x1a543fc8adf0ff6))))))) (q (q (q (q (q (q (w 0x43c00680e50312 0x16dc05885010302 0x1c4aa807b10b6 0x223447880148163) (w 0x14b414d82a300a2 0x1c11e84650676 0x2c9421a8154820b 0x1fe450584c918ee)) (q (w 0x223c31587f70fce 0x25542db862b12ee 0x1a543f889db10f2 0x266c4b3823d1296) (w 0x1c0588933020a 0x291c5f1801482ab 0x4ac2c284850042 0x1a3c2d9847d019a))) (q (q (w 0x24720c0c007047a 0x6044c58155113a 0x259c0588933020a 0x1d40d54105800e) (w 0x21e44ec835f0ce6 0x13a44ca89550c96 0x276c12982570eca 0x292c15d82250fe2)) (q (w 0x1fec39a80791e2e 0x192444780070d2a 0x31244ec815282ab 0x1d444c8879106a) (w 0x26544aa88ad0c96 0x223c003869509d2 0x5544c5868f0a0a 0x259c058893310b6)))) (q (q (q (w 0x266a0aac10500f6 0x13a4220418982b2 0x262c447868f1336 0x259c42d81550312) (w 0x32da082c10500f6 0x1a4c1a4821b0452 0x24cc4b38105123a 0x28a082c0070162)) (q (w 0x41405889330a02 0x171c1f640a3800e 0x2c61e0811b14fe 0x2114082c6bf0899) (w 0x1ddc5388a0b0162 0x1fec3f887f9106e 0x214433a86951bde 0x11940bf8e03109a))) (q (q (w 0x211c11e851b0c26 0x1c025884b10a6 0x293441888368163 0x2134365880d1886) (w 0xf0442b8853108e 0x212c28d8007108a 0x276c3fd87770096 0x1a543fc8a0b0fe2)) (q (w 0x18ac21a82be82ab 0x1fe450587f113b6 0x62626487f70fce 0x624428847d0c05) (w 0x2074531838b106e 0x35442683631396 0x2c442b869502aa 0x212c4298847047a))))) (q (q (q (q (w 0x1c03d80a30096 0x55c1c582168163 0x1ec42580b11086 0x2c600380a30096) (w 0x59a06ac4fd06bd 0x59e2e2827701e6 0x19f400380d50d5d 0x3c2328e030cea)) (q (w 0x1c11e800f8c26 0x293405c887481ab 0x15141f285930d96 0x12c34a87f113b6) (w 0x29344364189800e 0x62e28d80070d96 0x276c2a281130312 0x242402586950fe2))) (q (q (w 0x28c06a83e506ca 0x132413241898162 0x21443a862b05c2 0xd8c03a80f9010e) (w 0x164c10389cb14c6 0x1fec3b284e9047a 0x1fe456f87f113b6 0x1c34a87f70fce)) (q (w 0x56c190802c810b 0x169428c84fb01b2 0x66c445816b02c6 0x25c4274896b0c56) (w 0xd2c40e90d714c6 0xd8c094801506b6 0x5ae003823d01e6 0x11f41388be302a1)))) (q (q (q (w 0x4a400a816b02a3 0x3cc40e8a6306c6 0x146c003823d124a 0x2c405180d5010a) (w 0x1f42f540858312 0x5ae003832504d2 0x85c11481150029 0x626003834902ae)) (q (w 0x46c0c7ca191465 0x293422388650612 0x164c26486cb0b3e 0x1fec3bb89191212) (w 0x1c1f287f91416 0x64428d890e8323 0x34d428c41958d2a 0x16b409682c90ace))) (q (q (w 0x540fd80b7068e 0x4a4441882119d6 0x2ac486b807501f2 0x272c40e8a6306c6) (w 0x241c28d890f01e6 0x62448c8695032a 0x13a4042812f01aa 0x1c058823d0146)) (q (w 0x1ec4738520810b 0x356051804b010a 0x16ac19180c301c5 0x7d45a784590b5a) (w 0x209c4ec8a4d013e 0x24d408987a1053e 0x258c34a87fb0eee 0x256445980070096)))))) (q (q (q (q (q (w 0x1d946b588891526 0x27e02586950ff6 0xd8c43580f9010d 0x1fe404f81411396) (w 0x12c03d80d50d2a 0x4c4058823d0146 0x2140c18007010a 0x25f406e4085800e)) (q (w 0x19cc01d409f8c26 0x15844ec834106be 0xee00380f3157e 0x242473e88ab1d39) (w 0x9dc08340b186ca 0x17fa06ac4e9083a 0x3762c5812703a6 0xbac64480df0429))) (q (q (w 0x54046827d11b2 0x99c009805d122e 0x13a420e82770a1e 0x47c06281650d26) (w 0x231202ec0070692 0x17466a811d179a 0x13a40f2811f049e 0x1a543f88a710692)) (q (w 0x4a411340e3800e 0xd43e68aa8820f 0x20e411282430516 0x14d433a8c97157a) (w 0x1afc51c8bdd1476 0x214412b82ad108a 0x1fec39a8613013e 0x1c34a87f91416)))) (q (q (q (w 0x29c462088508283 0x50442b86950fe2 0x35413b802a82cb 0x2c1421089c31072) (w 0xae34784e9081e 0x312a0c1c38d0339 0x16240c1419b8992 0x58c0e9818383c6)) (q (w 0x20e40fd8035016e 0x335408a838b1786 0xac1a0815b0336 0x204c0b2868f0b66) (w 0x215c0aa82810992 0x1fec39a84e90282 0x282c56f87f113b6 0x1a543fb87e70ff2))) (q (q (w 0x6ec1fb402b800e 0x506421883d0d7e 0x20dc08d876910fd 0x263c41c80e313b2) (w 0x211c0a088450196 0x1fec3bb859310a6 0x214434a87f91416 0x1c0158843001a)) (q (w 0x21140838f068283 0x21440a088570d52 0x1f9c0158843001a 0x21405186950fee) (w 0x2132015c00700f6 0xae03d802b0a36 0x272c2d1825710e1 0x151485c8b450c96))))) (q (q (q (q (w 0x1cd438384030096 0x1a543f889db0ff6 0x192c4334141800e 0x556003892b1396) (w 0x292c4c1864b10e1 0x28ec33a8abd044a 0x1afc5268a3917ba 0x100c2db814102aa)) (q (w 0x184c34a87fb0e6a 0x38c0af4141800e 0x28c085859300f6 0xac85c80f907ca) (w 0x29ba0b2c007010a 0x46c3b48a1911fe 0x263c3fc8a0b0806 0x66e34a87fb0eee))) (q (q (w 0x67e00389cb10c9 0x794438805d0681 0x67c1a4815f02ca 0x32c85c80f90336) (w 0x164c34a840307ca 0xac0858141025e 0x1c03d80a3010a 0x6841d880028197)) (q (w 0x31445ef4165800e 0x103c0e7816510ce 0x3e4074813519aa 0x325c85c8b450a6a) (w 0x1cd438384030af2 0x282c3f889db0ff6 0x38a0b2c6950ff2 0x59444290b901f2)))) (q (q (q (w 0x5042c989071252 0x135c41040e38216 0xb43208d110cce 0x47403a8abd0486) (w 0x28ec358866d0cea 0x1afc0dd8ca717ba 0x596003861309d2 0x59409780cb01c5)) (q (w 0x1a5403d810b0282 0x32e05180850056 0x1b2c5148a4d16cd 0x38e003859307ca) (w 0xec2078c2f1129 0x2c201dc0070682 0x30bc037844508ea 0x89401d88750c56))) (q (q (w 0x1cd43f880791496 0x1fec45687f915be 0x1fdc3f382070c96 0xd02037c4030d2a) (w 0x261c4388c2f081e 0x16fc00e40b1800e 0xec20c85bd059a 0x276462483410396)) (q (w 0xd7a00ec0070ac2 0x49c122812d08c2 0x13a466a811d01ba 0x2dc0c1403b800e) (w 0x28fc4ff851901bb 0x56c01a803b022a 0x30bc0fd8421081e 0x21d442e88151602)))))))) (q (q (q (q (q (q (q (w 0x1a3c2d98075003a 0x38c0aa806f0162 0x1e427488ad0c96 0x1fec3b287770806) (w 0x1f9c10387f915be 0x7600386950fee 0x1b2c34984411f89 0x13a41f281950336)) (q (w 0x1fdc3f382070b26 0x1be003801d0d2a 0x24bc48386930881 0x2fac48c407589d2) (w 0x2c600388d10682 0x21942c886930435 0x2ac463340e3800e 0x261439c80471232))) (q (q (w 0x2d1439080f901d2 0x38c628811b2172 0x7403780750162 0x100c03c804b0b6e) (w 0x2b7c3fd87350e0e 0x1f9c10387f91416 0x32c00386950fee 0x76042802b0146)) (q (w 0x100c08989cb10d9 0x19d455e4047800e 0x3d145ee8a3b0d62 0x1cd45258225008e) (w 0x1c30986950ff6 0x21cc57c8f1480df 0x43a432082250b7a 0x153c02a835f081e)))) (q (q (q (w 0x79430985610682 0x3cf40204075800e 0x1d44368c510ed2 0x42e40bb80f901d2) (w 0x1c1c3bb840300f2 0x1fe456f87fb0e6a 0x146c085896b0d2a 0xfda03ac0070692)) (q (w 0x24947a281bb036e 0x50c037890f00ea 0x3dc28d810b12d6 0x1a543f889db003a) (w 0x28c02580850056 0x146c023406f800e 0x1a543f889db01ee 0x1c4e540478096))) (q (q (w 0x2c628d892480eb 0x3540e7815d1a79 0x1a3c274840f04ee 0x4b406e81d28197) (w 0x4540948175002a 0x1c34784e901f2 0x3354219811c81bb 0x56c01a80dd0076)) (q (w 0x5644b585b30196 0x323c414888b03f6 0x2c407089710502 0x1e4051804700ea) (w 0x1fec39a87070eca 0x1fdc3f387f915be 0x74042802b0d2a 0x315a01dc00700de))))) (q (q (q (q (w 0x25c40748041072a 0x5dc4c78c5112d6 0x1da4006851b2172 0x1ddc2018079032a) (w 0x1c34a87fb0e0e 0x29a2020c18b0162 0x146c003890f020e 0x7407b803b0082)) (q (w 0xac34a87f113b6 0x1bc051804b010a 0x164c03d8521003b 0x24d409881128057) (w 0xac07e89cb10d6 0x28c025801d1096 0x3c5201dc00700f6 0xd7c112869518ea))) (q (q (w 0x8a020c00713b2 0x3ec3bb873504b2 0x24d434a90b90ff6 0x394020886b062a) (w 0xec087800d0692 0x256407e8145062a 0x7442581310056 0x28c025807b010a)) (q (w 0x1c082401d800e 0x159c027849a8047 0xc841348b090532 0x3674623802d0c0a) (w 0xd6c1a5867914c6 0x2672015c007047a 0x7475f403b803a 0x3c4cc40418a02)))) (q (q (q (w 0x2b72007c007047a 0x28ec29a86051b16 0x1c264835f1362 0x235c594850a808f) (w 0x11c07c84fb09f2 0x26444c4862b0992 0x164c3658a4d10ee 0x10448d800f0c92)) (q (w 0xec11e81891212 0x59a023c007003a 0x225c02385b308fa 0x246c11e83c1142a) (w 0x3c26489310312 0x3e003801d0076 0x262431584f90055 0x8c4cc84c909d2))) (q (q (w 0x3cc1b1812912a6 0x254c0a88007047a 0x207453183630252 0xec00e800f01e6) (w 0x740928007047a 0x23545908a1e801f 0x35441818363044a 0xf0412b8b230276)) (q (w 0x23b2015c00700f2 0x3e427c88d5188e 0x272c43b80070056 0x10449889511322) (w 0xec04f89890c26 0xae003800f003a 0x1a9c25c81bd0cc9 0x190444b8579158e)))))) (q (q (q (q (q (w 0x1a6440d805d00aa 0x7941af84190b7a 0x27641a08def0a9e 0x24c42c9807b0ac2) (w 0xec04f86130082 0xac48d8349001e 0x3d2023c007003a 0x2b1c40d81bd0972)) (q (w 0x335434b86990832 0x2c8202ac6130d5e 0x31c2188637026a 0x15429a88f515b6) (w 0x15e41e2808b1066 0x264403d88970426 0x164c007807912a2 0x27c4c480411262))) (q (q (w 0xd240f2804710ee 0xec00e802b1236 0xcac06f4055800e 0x245c046827d042a) (w 0x23142d282670026 0x157408e8ac3015a 0x17408f80c509fe 0x7941228b9d00aa)) (q (w 0x3c274807b06be 0x1a4c01d809f0b26 0x74015891b0692 0x3b2009c007008e) (w 0xb6c1298c77216e 0x276c39887750f96 0x1bf438187050e0e 0x5e407c80128057)))) (q (q (q (w 0x262402388770056 0x25444c8803b013e 0x104498800f00f2 0x1ddc2414013803a) (w 0x365c3f6853f0352 0x18ac35485750ad6 0x132418a88e1043a 0x28241028772808f)) (q (w 0x246c02ac3c11452 0x262434785b3001a 0x1b2c5268877008e 0x164c03c89511322) (w 0x26642648931062a 0x7401d8013000e 0x740928041001e 0x14644ab88968027))) (q (q (w 0x199c12b82210dde 0xb468886411236 0xcd41598abd0486 0x262408e866d0cea) (w 0x1b5465386ab1476 0x184c026809f0376 0x1c03c83e509d2 0x178c4ed82b48083)) (q (w 0x11e52588d50e5a 0x435c0b18ac30a31 0x13a4339867d05d2 0x1fac754404d800e) (w 0x2b8c043856b0a7e 0x1341af80f920d6 0x10ac023822501e6 0x2cac44b8421084a))))) (q (q (q (q (w 0x11412b8a49061a 0x144c4a889910b6e 0x1e426482b70c56 0x26644c4807510ee) (w 0x21640be89730082 0xec007801300f6 0x89a023c007003a 0x13600386f7048a)) (q (w 0x10402680471235 0x4c007807b10b2 0x352023c01d0076 0x34542bc889711b2) (w 0x1be0038341081e 0x32441981fb03d1 0xd40168171033a 0x56c29a854b023a))) (q (q (w 0x354561834b09fe 0x13a407990d706be 0x16cc347817d12e6 0x327c3164085800e) (w 0x27e347890a8117 0x1624539819701a9 0x27c64f808b19aa 0x13a4042824512ae)) (q (w 0x25c4a94085800e 0x3e408a812920d6 0x1e4274806f010a 0x13448d89f7112e) (w 0x25cc02089990992 0x2164023800702fa 0xec009800f00f6 0xfc405a400f803a)))) (q (q (q (w 0x9344cc4013800e 0x262400689151236 0x1c11e85710026 0x1af423280768027) (w 0x2d201dc007047a 0x106003898909a2 0x54c07385ad0181 0x154c5a78037038a)) (q (w 0x16ac654403783fa 0x3cc4d885ad12a6 0x7f42a9803b047a 0xec01b8aed000e) (w 0x1614095823d0aa6 0x1c2d9847d1566 0x254c05b80da806f 0x276408a8b3115da))) (q (q (w 0x4ac11e803701f2 0x7f42d9847d1566 0x246c1e08fe71066 0x154c01d8999001a) (w 0x4fc4f08897000e 0x25cc020800d1236 0x259403d88590026 0x1c00e899d001e)) (q (w 0x2802009c01d1262 0x5e432e8b2111fe 0x1ddc3838769131e 0x14ac4808af30f96) (w 0x25444c885710852 0x1ec549403780f2 0x37b44b9403b801e 0xee00e899d0076))))))) (q (q (q (q (q (q (w 0x193c0dc82c518ad 0x18ac2bd87710fca 0x344c48a970152 0x3f4418a89510b6e) (w 0x2d0a020c00700f2 0x21dc12a8b311642 0xf0412889cb06de 0x2644020891b027e)) (q (w 0x2674007896512a2 0xc5403d885900f2 0x24c4009803b1332 0x246a009c007003a) (w 0x2c344c4813f001a 0x1c26485710cbe 0x4c0be85208077 0x3c00e807b133a))) (q (q (w 0x4e3418930801f 0x76007816f1101 0x420a020c0591101 0x1a0c0074047874e) (w 0x1be077800e809b 0xa4403bc00710bd 0x34dc43b80070242 0x225c419812d1416)) (q (w 0x1a0c2b2831b101e 0x27842b883c11c0e 0x4e0078013001e 0x1bc009851f052d) (w 0x4e0078881003a 0x4a00ec34d01d5 0x4e003800f0082 0x2cfa020c9030291)))) (q (q (q (w 0x3dba037c007048a 0x5ac00a841d0106 0x194c0f88081005a 0x119411e89d911b2) (w 0x3fc36d407b800e 0x3c34844408188aa 0x20e0038b271c0a 0x347a042c0071295)) (q (w 0x338c58187930d42 0x132c8448cdf004a 0x225c03d88331f12 0x3c1b28909026e) (w 0x262432288770782 0x1c009804d02fe 0x204404988968117 0x1d941d2807b1416))) (q (q (w 0x34746fc8f890ec6 0x24240458177087a 0x5fc4c4899106ca 0x21dc1e08013001e) (w 0x275c782407b809a 0x22dc045cc4307d2 0x29c44ed87750f96 0x1c0c38287071376)) (q (w 0xd94484807b0dfa 0x26241f083c11322 0x1ee026800f02fe 0x1dd43e582fd0115) (w 0x1bf4382870713b6 0x3fc05d408b87c2 0x1ec2a083a7043e 0x242434f83e50d92))))) (q (q (q (q (w 0x3c009899106ca 0x22203dc04d12e6 0xbd44ab8ac3129a 0x16c15783d90496) (w 0x9fc14d852d0546 0x1ec49880850676 0x25cc0b68365001e 0x1194294804d0026)) (q (w 0x2664003817f047a 0x345c267407b809a 0x273c305856b1022 0x262411f8a751d5a) (w 0x22626487411322 0x16cc23e80d50b09 0x228443b88d90112 0x24244fb83c1112e))) (q (q (w 0x1ec264800f06ca 0x226003804d12e6 0x273c326856b1469 0x24243158ead1e62) (w 0x276c3f383af06ca 0x1f043df87c51002 0x21dc4c485410dae 0x22449880850302)) (q (w 0x25cc03d86490992 0x264411e800f0d3e 0x259428d8007009a 0x4c7e6807b809a) (w 0x3ca044c04d12e6 0x3f3c14d4093800e 0x119419d852d0546 0x25e003823d0126)))) (q (q (q (w 0x13245b480f906c5 0x21dc2a080971332 0x25cc0448931010a 0x1ec09f823d001e) (w 0x2260038013009a 0x1bf40bb88910071 0xf0444b894303ea 0x1c4ec813f13c2)) (q (w 0x28c68d8df88147 0x4c03d800f027e 0x22602680890782 0x262403d84d10025) (w 0x18a432840a3809a 0x139438184cd0632 0x16b402981771066 0xba4138805700c2))) (q (q (w 0x121431380f30596 0x11f406685850c0a 0x3c34f80a30b66 0x1ec009813f047a) (w 0x1c02680891332 0x1b04030827480a7 0xcc37e878902ee 0x262421386e1049e)) (q (w 0x2f8c0104033827e 0x1614174848514c6 0x1a7c2d9847d019a 0x1c11e8093001e) (w 0x24c404b89990066 0x8f4026807b00a6 0x52010c0070026 0x4440c9802d13a2)))))) (q (q (q (q (q (w 0x2764005862d038a 0x16cc2f3806f0c1e 0xce003868f0a0a 0x27425b86430059) (w 0x135405f818d086e 0x384c22c81cb0b0e 0x83c4ec855502a6 0x34bc2d14053800e)) (q (w 0x95c0458b2302f2 0xf0403c83651212 0x16fc0494057800e 0x3f0477f905112a6) (w 0x4446d0802d0c7e 0x179c120800b0a5a 0x16cc282868f0c1e 0x16dc36480571312))) (q (q (w 0x27644c8800f0d3e 0xf94026851b12e6 0x15e00380130042 0x54c68181d5024d) (w 0x20cc25c833f163a 0x2b7c00a9023089e 0x337c3998017004a 0x1e41b289090b46)) (q (w 0x236412b851b12e6 0x21dc0f989d91122 0x186003813b025a 0xf1c728856b0461) (w 0xa344eb83690576 0x276c39887cb04a6 0x1bf438187071376 0x24241f088d502f2)))) (q (q (q (w 0x18412b807906ca 0x95c36788971322 0x1b9a030c51b12e6 0x255c0d9407b84ae) (w 0x2fc26b86611aee 0xcfc58e81531586 0x18403d8e051066 0x2764367889703e6)) (q (w 0x95c43b851b12e6 0x71c0194061800e 0x15c49880611312 0x25cc010800f0b6e) (w 0x13400988770a36 0x132403c80548067 0x26242d9868f062a 0x26640108013145a))) (q (q (w 0x13428d89730066 0x312437c85d080ab 0xa2431586c50602 0x1e434f804513ee) (w 0x8400782570992 0x2664009851b12e6 0x21dc02a89310066 0x7747704045809a)) (q (w 0xacc44d86270382 0x2c2af809f12ae 0x7cc46c80d5134a 0x1a7c4fb86c5112e) (w 0x132400789d909d2 0x146c4b980331332 0x16cc43b80551262 0x1c02680451312))))) (q (q (q (q (w 0x275c6948d368017 0x168c61d87331416 0xd94484817918a2 0xce003825700f2) (w 0xaec265874d063d 0x292c14685a10236 0x276c39887cb04a6 0x242437e87030e0e)) (q (w 0x11612b807906ca 0x1e4022803302ed 0x3c2db80470a82 0x134009800b1322) (w 0x1c844c240338042 0x10ac01285e30e6a 0x39cc58d8b030f96 0x95c01984c915ba))) (q (q (w 0x1e41b289090b6e 0x3c2a080130042 0x52012c0070016 0x380428c80a7003a) (w 0x904037858912ae 0x1a3c2d984e90bce 0x244368401d800e 0x3fc38389db165a)) (q (w 0x2b8c3e587bf01f6 0x744cc8add1ce6 0x1e41b2890900b6 0x150400981a10042) (w 0x944c4800b001e 0x2594092804d12ca 0x10dc272400b809a 0x2a00ec08d00a2)))) (q (q (q (w 0x96009816d2166 0x397437e86290f05 0xce1e0813f02ee 0x116003867313e9) (w 0x742ee8b9304f5 0x54a00ec8bd1dfe 0x137c022801d0c7a 0x225c30881f51066)) (q (w 0x5b41b290670782 0x1bc4ec813f00f2 0x25cc28085b30bce 0x2c72a8989004a) (w 0x1c02680210026 0x14bc31e8008803b 0xcfc26f81850cd2 0x82470981cb0156))) (q (q (w 0x1bc00e89310d86 0x26242d9860f0bce 0x84009800b1caa 0x944b980310aaa) (w 0x7600389d9009a 0x424c41988911f85 0x1a7c1e086c70c22 0xf942aa89d9027e)) (q (w 0xc541df889703ea 0x116003899900f2 0x26cc1b589451ca1 0x1e4c3c4860b0eca) (w 0x1fa420788731762 0x20cc05584cd0572 0x27847e8889700a6 0x1e44c883651212))))))))) (q (q (q (q (q (q (q (w 0x226c1598999027e 0x24c410485550396 0x25cc4ec8031008a 0x3c34f801d004a) (w 0x2c72a89890b66 0x1c02680210026 0x962a089b4803b 0x225c01281e112e5)) (q (w 0x179c019893113c2 0x39544c4801d10ee 0x4c01080790016 0x4152012c04d001e) (w 0x242482c4033879a 0x27144ea404586ca 0x11415c830d0c4e 0x130c4dd89b3128a))) (q (q (w 0x4fc0bb8c6d0dfa 0x2abc20780791fa2 0x26244c8869f0b66 0xec4b980311caa) (w 0x2c0128999001e 0x11e02680130042 0x2dc72882b90051 0xd2c4a9836b007e)) (q (w 0x10742de835f01e6 0x3f444c883651212 0x25144dd804713e6 0x12e426186fd1366) (w 0x24c403c8033112e 0xa04419813f0446 0x1c0c398878f0fce 0x3c01d89730062)))) (q (q (q (w 0x7443b80251332 0x13400980210016 0xc04014403f800e 0xd7c112824313aa) (w 0x152400480bf08c2 0x112c25c8421007e 0x225c72a898918da 0xc4111803313e6)) (q (w 0x7443b803b12e6 0xa0441986fd1376 0x944cc800f0fce 0x5dc38187310f1e) (w 0x2c09f802100f2 0xa6003804d0026 0x18a435b8a350c99 0x2d543068421096e))) (q (q (w 0x1bf44ed83651212 0x1e40bb87030fce 0x1141868cee807f 0x130c51780ff004e) (w 0x3f0c00480bf007e 0x20cc014840f0a92 0x1e3c3f389450502 0x1c0c4dd89b30e62)) (q (w 0x24242db81770dfa 0x3f4409f899106ca 0xcc44b80310b06 0x3c01d897300f2) (w 0x7443b80251332 0x13400980210016 0x193435985068013 0x24241b583c71e26))))) (q (q (q (q (w 0x1e47e8825106ca 0x7aa014c13f128a 0x12e4164804f1b06 0x2dc01885830052) (w 0x1e3c3f382811066 0x1c0c4dd89b30e62 0x4a483e89530dfa 0x27cc00480f9022a)) (q (w 0xcc44b803b12e6 0x944cc822300f2 0x7443b8021001e 0x134009800b027e) (w 0x1c2cc4009800e 0x54c047805e8017 0xbc13980c30876 0x27640e2818d005a))) (q (q (w 0x1c0b081f50aaa 0x134004817a8027 0x760268859000e 0x1c02680090169) (w 0x134391891a8043 0x9600389d90012 0xe5c38581871205 0x2d6c29e85370292)) (q (w 0xa62bc83c50a4a 0x433c29a81090e65 0x1b402e883319aa 0x941128029112e) (w 0x264443b89d903ca 0x840b6834912a2 0x344c483e107ca 0x246c28d8973001e)))) (q (q (q (w 0x1c026801d0012 0x4641b08646804b 0x9f408f8617066e 0x1c3498349001a) (w 0x19a42dd86668053 0xcac08f835f05ee 0x2a7c25c80290552 0x319c096803d0856)) (q (w 0x225c41980f901f6 0x28440bc8c51168a 0xe9c2a0802b16b6 0x264434f86c9004a) (w 0x8403c834912a2 0x74274800d1312 0x259428d897307ca 0x3c02680091236))) (q (q (w 0x960268999000e 0x318c1f080411b2d 0x132415b84c90c56 0x26440078025062a) (w 0x2624010807912a2 0x259428d8973001a 0x13400e80091236 0x8a45ce4025800e)) (q (w 0x94498801b1d2e 0x246c1a489650d26 0x6e0038009009a 0x3140a6832b0391) (w 0x27640f280770132 0x18a443b812d03e2 0x3c6401b89ab036a 0x164c28083490ae2)))))) (q (q (q (q (q (w 0x262421389ad112e 0x6c004891b001a 0x13400e802100f2 0x25ec5aa4025800e) (w 0xc5447084c91742 0x12422a80251332 0x26440078b3308be 0x74010807912a2)) (q (w 0x344c4801b084e 0x1c004804d1236 0x4c0918952804b 0x7d45b185550692) (w 0xd244ec81e5000e 0x1404010816d001a 0x2448d801d0036 0x1c026802512e6))) (q (q (w 0xa60cc881a8027 0xae189807107a9 0x7f40f385110051 0x11c435240298b06) (w 0x15ec3d288010a86 0x26ac5aa86ff0afe 0xa4016402f82ee 0xc461081e5018a)) (q (w 0x24026891b0692 0xa600381fd09be 0x35d44308413160d 0x29c43c786d91e66) (w 0x1c0c1dd8cb31366 0x127479381a50dfa 0x4f401480f902f2 0x20cc017812d0266)))) (q (q (q (w 0x4c43b83a70056 0x3c2db906d112e 0x8403c89511322 0x262400d8427003a) (w 0x25cc004891b001a 0x1c324804d004a 0x89409c89d4804b 0x2764009835f112e)) (q (w 0x2a43b889bd10ee 0x16dc0128999062a 0x1e41a48951001e 0x246c00689890042) (w 0x74026801b0012 0x2042184013800e 0x2ccc02480651202 0x1e42a0857107c2))) (q (q (w 0x41b444b4025884e 0x34840f6402983c2 0x3ec42368a2f004e 0x1e2444b8b0719ae) (w 0xb442bd85810e5a 0xa44cc8a971fa2 0x3c2db802512e6 0x8403c89511322)) (q (w 0x262400d8427003a 0x8a44688877001a 0x246c1a480131262 0x260038009009a) (w 0x1ddc505811b1db1 0x3e00383b8801b 0xd7a009c03507e9 0x1c1b1401b800e))))) (q (q (q (q (w 0x860038114803b 0xd22012c0070251 0x1c1a54027800e 0xae0038a368053) (w 0x121a017c007105d 0x1c0014031800e 0xce0038cde8007 0x257201bc0070295)) (q (w 0x1c512403b800e 0x1060038a4c807f 0x291a022c0071575 0x1c39c4047800e) (w 0x136003838a8093 0xe3a027c0070681 0x1c0df4051800e 0x15600389fe80a7))) (q (q (w 0x16202bc0070241 0x1c0af4059800e 0x176003823a80b7 0x124a02fc0070469) (w 0x1c0d74061800e 0x1b6003815680cb 0x362037c0070951 0x1c0914071800e)) (q (w 0x37c26b807e800f 0x249c342893080ef 0x1fca03fc00900f7 0x2430380090a3a) (w 0x2263418a5e8103 0x22b4646408b8012 0x24047ccdb0012 0x2e3403380028123)))) (q (q (q (w 0x323c00c81730352 0x1db437e8e150cb2 0x225c09b85791a46 0xe48480911236) (w 0x20400182cf120d 0x2482001c0091596 0x14744c940198012 0x2c9c41540678012)) (q (w 0x7c420786850012 0x13a42b0804f0062 0x1ac43740918012 0x1a543f889db0a8a) (w 0x323400c80910012 0x2bbc39f406b8012 0x2452f409193ae 0x107c00b80328127))) (q (q (w 0x4ec383846b02f2 0x2c0c63687930e8a 0x132c671856b0aea 0x103c0f888330d4e) (w 0x2afc02780310072 0x264427481a10ac2 0x30ea00bc009133a 0x1cec32e81770002)) (q (w 0x31bc6278a190b52 0x28a415e87650e0e 0x61e083e9072a 0x1f2c08d8c4f1431) (w 0xf041f48a290002 0x166c4558cb88003 0x42dc07f8f531432 0x1d9450580870236))))))) (q (q (q (q (q (q (w 0x21dc0008811101e 0x24c4cc8991002e 0x61e083e91452 0x42dc07f81a3015d) (w 0x21da019ca0b010e 0x1c046378033002e 0x1db43b887751376 0x26641e080930002)) (q (w 0x2424035891b1322 0x240018081006e 0xca000c0090c0e 0xc2001c08701f6) (w 0x403d40178ac2 0x2400b40018012 0x240008aca802f 0x2400589928003))) (q (q (w 0x11c01d80148063 0xee01b806d0073 0xc600480270062 0x8601080250029) (w 0x6a024c06d0092 0x2162027c02500ba 0x9c018800b0076 0xe2000c0090002)) (q (w 0x184062837304da 0x43034039804e 0x60048acb0012 0x64448e8c850121) (w 0xc4418485450172 0x111c3bb89db1416 0xd1c3fd87f10ff2 0x19c01b86950992)))) (q (q (q (w 0x2400089090c92 0x17f41bd811a8077 0x31bc0194067877a 0x1dc43ba89bb0e02) (w 0x4ec3af40338eda 0xc2408d80670f86 0xf040198a29077a 0x21dc02089a88067)) (q (w 0x26444bf8ebf0066 0x1924365803b1236 0x181c00480011212 0x1fc0048acb0012) (w 0x2401889f88003 0x25cc01b88588063 0x4024800b0062 0x600486070012))) (q (q (w 0x35c06980631e81 0xfb406781768063 0x2b143b686fd0b3e 0x4a019c3c11a46) (w 0x1afc1fb401383e6 0x17c01a403b8676 0x72011c0230076 0x17600a801d80ba)) (q (w 0x1ba026c047009a 0x241f280638d0a 0x1ae383800280cf 0x1b60048049011d) (w 0x17c362833b0025 0x4e43c8085050a 0xf6401a805f04fd 0xce423f83f50bde))))) (q (q (q (q (w 0xf40418c91102a 0x1fec383890907ca 0x17201ac0090d2a 0x1d4011803500aa) (w 0x4e02480470026 0x5600a80250039 0x1c1c3f382070005 0x1a543fd87f90fee)) (q (w 0x242400980190046 0x4033806d0092 0x1a0c0048049191a 0x4e02380148007) (w 0xe004800313f1 0x41f2803700c5 0x244fc80090006 0x3132001c0091942))) (q (q (w 0x1d400ac0030012 0x152c26b88028033 0x1da00ec11d0aba 0x1ac417c86970fba) (w 0x1f400e81030d5a 0x12400981d1000a 0x8c01d86bf0676 0x16401180530422)) (q (w 0xf3426489f0803b 0x744cc80491236 0x8e4b988970af2 0x13e408e803f0135) (w 0x96c4c4402589d2 0x4c01284c91d5a 0x26c0388518806b 0x1abc1bf866d0202)))) (q (q (q (w 0x74c0b186051e4a 0x1fb403587ea8077 0x18ac206803b0c9a 0x15ac2ba81d31312) (w 0x132401280350ace 0x26444a884e90026 0x266402c885912fe 0x8c00481cd005e)) (q (w 0x544b28973003a 0xc00c88770002 0xc4b98859006e 0x6004800100b2) (w 0x244bf804b001d 0x115438d80b28007 0x1ec450282e304ba 0x109c4f282a50996))) (q (q (w 0x14e429f8ac70f4e 0xd9448485710a02 0x24c41e088771322 0x3f240008897028e) (w 0x12c03a8897028e 0x53c026400f8002 0x39b43df8d7d1066 0x15c402b804b001e)) (q (w 0x14402588590002 0x400186890002 0x24c43448116801f 0x140400783f1124e) (w 0x112007c0090002 0xa84032802d0052 0x1a40264013894a 0x3c02589890026)))))) (q (q (q (q (q (w 0x14402588590002 0x12c4cc400f8002 0x1a240008051001e 0x45a001c0010006) (w 0x1d3a007c5011f9a 0xc7475d8945092a 0xb7456286df0b3e 0xf044118033057a)) (q (w 0x264449882950ed6 0x4fc1b289090ae2 0x4c341800e8027 0x142001c0010006) (w 0x2c48d400f8096 0x400788590027 0x1482001c08b0006 0x3e000850102da))) (q (q (w 0x186c12440038006 0x19fc6f7801b000e 0x242b080170cee 0x34407400783de) (w 0x1c43b8a1b1022 0x26442b889e1112e 0x4025802b1332 0x12c49888590026)) (q (w 0x4001884700a2 0x10c22187988007 0x2474d40079d76 0xe8c2818d32801b) (w 0x1cea009c5710616 0x1a00ac3c30776 0x276c3808a0b1886 0x1db43b88775097e)))) (q (q (q (w 0x24045df873b131e 0x4c00a80130ae2 0x26444a885710a56 0x24c40258932800f) (w 0x22c00780028027 0x3e05088588007 0x42c200ac10f1235 0x4001801980b2)) (q (w 0x400980730007 0x25fc4778980803b 0xb540c740238012 0x166c3b3853501e2) (w 0x131c3b687bf18ee 0x15c47568e9d05b2 0x294556402580c2 0x264443b80251312))) (q (q (w 0x34025804112a2 0xc32486cb0ae2 0x140400e80150026 0x2c00740258002) (w 0x10400388768017 0x94005800d0096 0xc32486cb0026 0x4280801d002a)) (q (w 0xe00080190116 0x600182970001 0x24000851b12b5 0xc28080228007) (w 0xe004897f0d06 0x392c08640078d0a 0x2005c6bd0ab6 0x3600389650a36))))) (q (q (q (q (w 0x2009c0071331 0x1c42c80158a3e 0x1af452e800a8033 0x767d880388017) (w 0x1db437e865d09cd 0xf1453b89010852 0x7444b85810272 0x7fc48d8027009e)) (q (w 0x34402082d510ee 0x1af40be85531262 0x26442808001133a 0x1c045800912a2) (w 0x2a011c00d0032 0x240ff400b83ea 0x140400180011352 0x9600680071236))) (q (q (w 0x40ec817d1351 0x64003800d0006 0x262460584fe8053 0x2a6c1be8b130ce2) (w 0x1dc412780f9025a 0x37ec40f8cab0c22 0x376a015c3dd004e 0x35dc62d808d02d2)) (q (w 0xcac05e8c211726 0x2c01384df03fa 0x17e2016c00907ba 0x23fc57585e3045e) (w 0x1da2017c3bb0e76 0xba019cf35150e 0xc00689010852 0x21cc4528030805f)))) (q (q (q (w 0x3acc2628411012a 0x23fc376802f0afe 0xc4c01583bb0066 0xb5443b802d1066) (w 0x1af42a980d10016 0x5b44a88991001a 0xa40f08931039a 0x1e400180250002)) (q (w 0x26a40118019000e 0xe00980070006 0x7444b8bd70019 0x7c0128027009e) (w 0x1c0008015001e 0x182471a400b801a 0xbb427a87670eee 0x3c24213857b0faa))) (q (q (w 0x25444c8862b152e 0x2c18a8bb312fe 0x40038003003e 0x32009c009001a) (w 0x35b453540118022 0x19ec3b886af0e02 0xed481e83ed0cea 0x58413c81691626)) (w 0x9c0018649000a 0x9434880010aa6 0x58012 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,224),(1,112),(2,5132024103723433789088169290047496),(3,121),(4,229),(5,1015848),(6,86),(7,83571205922840),(8,292760366138728456),(9,1015911),(10,153),(11,139102315085981),(13,11946721428),(15,123703380607040),(16,1220742),(18,182),(19,1499315),(25,3726535061606871834632),(45,824245601549139993),(68,1867901),(334,131957033566249),(556,8117283551094349283441),(753,14942159953224739758086),(899,3547417),(920,3481897),(955,3547457),(1107,138003474841748),(1149,4169450571960519172113),(1223,175926222905385),(1258,1771072098453726347272),(1334,140754468700269),(1424,2150098845719558013830939430526982),(1496,508966136084504593),(1579,1441214007528095785),(1590,360325355262885896),(1656,1771072098453726330888),(1760,1477242804748099601),(1818,14906410421716555005996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2694931 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x315c4c78b2102f1 0x4f443b87770e0e 0x370463680170f26 0x25444c8840f09e6) (w 0x540078079003e 0x2c0068001133a 0x5e0018007099a 0x1abc112860511f5)) (q (w 0x9401380030036 0x5c45380010aa6 0x4402d80050042 0x1e40098989004a) (w 0x7c18a8649053a 0x5400780031066 0x2c006899d0aa6 0x5e00480070002))) (q (q (w 0x660018a6d1761 0x6420788a70d59 0x8441980170b5e 0x94008805b000a) (w 0xa7403c80131312 0x2c00183150c92 0x7c2a98015001e 0x1c0068001133a)) (q (w 0x1dcc71a40178012 0x33c409e87310bc6 0x89401989d5051e 0x5c22c801b10ee) (w 0x4402d80050042 0xa7403c80131312 0x54007800b062a 0x44ce801f0aa6)))) (q (w 0x9c00680030c92 0x25fc4a88991004a 0x240448009000e 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h16 h28 h36 h44 h52 h58 h59 h63 h64 h92 h94 h106 h108 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2694931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,Z814,Z1659,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z178,Z3964,Z178,Z178⟩,Z989,(R u101 Z1935 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z471,Z4046,Z471,Z471⟩,Z1182,Z2170,Z3434⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,(R u21 Z1449 21),(R u63 Z2401 63),Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3902,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 (R u65 Z873 65) 85),Z1765,Z2798⟩,⟨⟨Z289,Z3984,Z289,Z289⟩,(R Z1040 u92 92),Z1983,(R u58 Z3177 58)⟩,⟨⟨(R u106 Z501 106),Z4066,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1213,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3495⟩,⟨Z671,Z1513,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3677⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3923,(R u1 Z91 1),(R u1 Z91 1)⟩,Z926,(R u36 Z1819 36),Z2842⟩,⟨⟨Z336,Z4007,Z336,Z336⟩,(R u21 Z1081 21),(R u36 Z2022 36),Z3306⟩,⟨⟨Z525,Z4089,Z525,Z525⟩,Z1229,Z2345,Z3525⟩,⟨(R Z718 u94 94),(R u63 Z1560 63),(R Z2588 u122 122),Z3759⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,Z959,(R u101 Z1895 101),Z2906⟩,⟨⟨Z403,Z4027,Z403,Z403⟩,(R u21 Z1141 21),(R Z2058 u100 100),Z3335⟩,⟨⟨Z555,Z4128,Z555,Z555⟩,(R (R Z1339 u94 94) u122 122),(R u106 Z2374 106),Z3577⟩,⟨Z764,(R Z1603 u127 127),Z2644,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,Z819,(R u101 (R u65 Z1698 65) 101),Z2766⟩,⟨⟨(R Z189 u100 100),Z3971,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1939 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z484 u42 42),Z4051,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1191,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3447⟩,⟨⟨(R Z644 u5 5),(R Z4151 u124 124),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1487 85),Z2421,Z3652⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3909,(R u65 Z62 65),(R u65 Z62 65)⟩,Z896,(R u36 Z1774 36),Z2806⟩,⟨⟨(R Z294 u69 69),Z3988,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1988 101),(R Z3205 u122 122)⟩,⟨⟨(R u106 Z505 106),Z4072,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1217,(R (R Z2299 u41 41) u61 61),Z3505⟩,⟨Z690,Z1517,(R u108 Z2474 108),Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3927,(R u1 Z103 1),(R u1 Z103 1)⟩,Z932,(R (R u36 Z1840 36) u44 44),Z2859⟩,⟨⟨Z346,(R Z4011 u124 124),Z346,Z346⟩,(R u85 Z1105 85),(R u36 Z2028 36),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z532,Z4093,Z532,Z532⟩,(R u121 Z1265 121),(R u106 Z2356 106),Z3546⟩,⟨(R Z722 u94 94),(R u63 Z1569 63),(R Z2593 u122 122),Z3763⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3948,(R u36 Z151 36),(R u36 Z151 36)⟩,Z968,(R u101 (R Z1904 u69 69) 101),Z2910⟩,⟨⟨(R u1 Z408 1),(R Z4031 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1154,(R u121 (R u106 Z2093 106) 121),Z3378⟩,⟨⟨Z560,Z4133,Z560,Z560⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2383,Z3602⟩,⟨Z774,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2677,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,Z825,(R u36 Z1724 36),Z2778⟩,⟨⟨(R Z193 u100 100),Z3975,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1016,(R u37 Z1959 37),(R u121 Z3040 121)⟩,⟨⟨Z491,Z4057,Z491,Z491⟩,Z1197,(R u108 Z2203 108),Z3454⟩,⟨⟨Z650,(R Z4156 u124 124),Z650,Z650⟩,(R Z1496 u94 94),(R Z2434 u127 127),Z3658⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3914,(R u65 Z66 65),(R u65 Z66 65)⟩,Z906,Z1791,(R u63 Z2814 63)⟩,⟨⟨(R Z322 u5 5),Z3997,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z515,(R Z4076 u124 124),Z515,Z515⟩,Z1221,(R u101 Z2322 101),Z3512⟩,⟨(R Z694 u16 16),Z1524,Z2485,Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3933,(R u65 Z117 65),(R u65 Z117 65)⟩,Z941,(R u37 Z1873 37),(R Z2883 u64 64)⟩,⟨⟨(R Z374 u16 16),Z4017,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u85 Z1112 85),Z2035,Z3319⟩,⟨⟨Z543,(R Z4097 u124 124),Z543,Z543⟩,(R u121 Z1277 121),(R u106 Z2366 106),Z3563⟩,⟨(R Z747 u16 16),Z1580,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3789⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3954,(R u36 Z157 36),(R u36 Z157 36)⟩,Z972,(R u37 Z1908 37),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z437 65),Z4036,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1159 85),(R u121 Z2106 121),Z3394⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4137,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1384,(R u63 Z2388 63),Z3616⟩,⟨Z805,Z1641,(R (R Z2697 u100 100) u124 124),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3898,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z836 1) 21),(R u106 Z1755 106),Z2793⟩,⟨⟨Z284,Z3979,Z284,Z284⟩,(R Z1036 u92 92),(R u37 Z1969 37),(R u121 Z3138 121)⟩,⟨⟨Z497,Z4061,Z497,Z497⟩,Z1202,Z2222,Z3465⟩,⟨⟨Z660,(R Z4162 u124 124),Z660,Z660⟩,Z1506,(R (R Z2457 u16 16) u44 44),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3919,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,Z1811,(R u63 Z2826 63)⟩,⟨⟨Z332,Z4002,Z332,Z332⟩,Z1076,Z2011,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z519,Z4085,Z519,Z519⟩,Z1225,Z2333,Z3519⟩,⟨Z702,Z1556,Z2579,Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3937 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,Z946,(R u101 Z1890 101),Z2890⟩,⟨⟨Z385,Z4021,Z385,Z385⟩,(R u21 Z1131 21),Z2051,Z3325⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,(R (R Z1309 u25 25) u28 28),Z2370,Z3569⟩,⟨Z754,Z1587,Z2639,Z3817⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3959,(R u36 Z161 36),(R u36 Z161 36)⟩,Z982,Z1931,(R u121 Z2941 121)⟩,⟨⟨Z459,Z4042,Z459,Z459⟩,(R u85 Z1169 85),(R u108 (R u106 Z2156 106) 108),Z3417⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4142,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R Z1391 u92 92),(R u63 Z2392 63),Z3620⟩,⟨Z809,(R (R Z1655 u92 92) u94 94),(R u37 (R u21 Z2710 21) 37),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z815,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z179,Z3965,Z179,Z179⟩,Z990,(R u101 Z1936 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z473,(R Z4047 u124 124),Z473,Z473⟩,Z1187,Z2188,Z3436⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,(R u21 Z1455 21),Z2412,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3903,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z875 65) 85),(R u36 Z1770 36),Z2799⟩,⟨⟨Z290,Z3985,Z290,Z290⟩,(R Z1041 u92 92),(R u101 Z1985 101),Z3178⟩,⟨⟨Z502,Z4069,Z502,Z502⟩,Z1214,Z2276,Z3496⟩,⟨Z677,Z1514,(R u108 Z2466 108),Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3924,(R u1 Z92 1),(R u1 Z92 1)⟩,Z927,(R u36 Z1822 36),Z2851⟩,⟨⟨Z343,Z4008,Z343,Z343⟩,(R u21 Z1083 21),(R u36 Z2023 36),Z3310⟩,⟨⟨Z528,Z4090,Z528,Z528⟩,Z1230,Z2349,Z3539⟩,⟨Z719,(R u63 Z1562 63),(R Z2589 u122 122),Z3760⟩⟩,⟨⟨⟨Z146,Z3944,Z146,Z146⟩,Z960,(R u101 Z1896 101),Z2907⟩,⟨⟨Z404,Z4028,Z404,Z404⟩,(R u21 Z1142 21),(R Z2059 u100 100),Z3337⟩,⟨⟨Z556,Z4129,Z556,Z556⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2375,Z3578⟩,⟨Z771,(R Z1605 u127 127),Z2645,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z820,(R u101 (R u65 Z1703 65) 101),Z2767⟩,⟨⟨(R Z190 u100 100),Z3972,(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1941 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,Z1193,(R (R Z2195 u44 44) u59 59),Z3449⟩,⟨⟨Z645,Z4152,Z645,Z645⟩,(R u85 Z1488 85),Z2426,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3910,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,(R u36 Z1775 36),(R u63 Z2811 63)⟩,⟨⟨(R Z296 u69 69),Z3989,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z506,Z4073,Z506,Z506⟩,Z1218,(R u101 Z2304 101),Z3506⟩,⟨Z691,Z1518,(R u108 Z2478 108),Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,Z933,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2869⟩,⟨⟨(R Z349 u69 69),(R Z4012 u124 124),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R u36 Z2029 36),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z538,Z4094,Z538,Z538⟩,(R u121 Z1268 121),(R u106 Z2361 106),Z3547⟩,⟨(R Z723 u94 94),(R u63 Z1571 63),Z2594,Z3764⟩⟩,⟨⟨⟨Z152,Z3951,Z152,Z152⟩,Z969,Z1905,Z2911⟩,⟨⟨(R u1 Z411 1),Z4032,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1156 85),(R u121 (R u106 Z2096 106) 121),Z3384⟩,⟨⟨Z564,Z4134,Z564,Z564⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u63 Z2385 63),Z3613⟩,⟨Z775,(R (R Z1630 u16 16) u64 64),Z2680,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z826,(R u36 Z1725 36),Z2790⟩,⟨⟨Z247,Z3976,Z247,Z247⟩,Z1018,(R u37 Z1960 37),(R u121 Z3041 121)⟩,⟨⟨(R u106 Z492 106),Z4058,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1199,(R u108 Z2204 108),Z3456⟩,⟨⟨Z651,(R Z4157 u124 124),Z651,Z651⟩,Z1501,Z2435,Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3915 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z908,Z1808,(R u63 Z2815 63)⟩,⟨⟨(R Z323 u5 5),Z3998,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1069 85),(R u101 Z1999 101),(R u63 Z3231 63)⟩,⟨⟨Z516,Z4077,Z516,Z516⟩,Z1222,Z2325,Z3514⟩,⟨(R Z697 u16 16),Z1525,(R u121 Z2516 121),Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3934,(R u65 Z118 65),(R u65 Z118 65)⟩,Z943,(R u37 Z1879 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4018,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1128 u94 94),Z2045,Z3321⟩,⟨⟨Z544,(R Z4098 u124 124),Z544,Z544⟩,(R u121 Z1280 121),(R u106 Z2367 106),Z3564⟩,⟨(R Z748 u16 16),Z1582,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3791⟩⟩,⟨⟨⟨Z158,Z3956,Z158,Z158⟩,Z979,(R u37 Z1910 37),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z441 65),Z4037,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1166 85),(R u108 (R u106 Z2145 106) 108),Z3399⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4138 u124 124),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R Z1388 u92 92),Z2389,Z3617⟩,⟨Z806,Z1642,(R (R Z2698 u100 100) u124 124),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3899,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z842 1) 21),(R u106 Z1756 106),Z2794⟩,⟨⟨Z286,Z3981,Z286,Z286⟩,(R Z1037 u92 92),(R u37 Z1970 37),(R u121 Z3150 121)⟩,⟨⟨(R u106 Z498 106),(R Z4062 u124 124),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1203,(R u108 (R u106 Z2250 106) 108),Z3467⟩,⟨⟨(R Z668 u69 69),Z4163,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1507,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3666⟩⟩,⟨⟨⟨Z87,Z3920,Z87,Z87⟩,Z923,(R Z1812 u100 100),Z2829⟩,⟨⟨Z333,Z4003,Z333,Z333⟩,(R u21 Z1077 21),(R u36 Z2016 36),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z520,Z4086,Z520,Z520⟩,Z1226,Z2339,Z3521⟩,⟨Z706,(R u63 Z1557 63),Z2580,Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,Z954,(R u101 Z1891 101),Z2897⟩,⟨⟨Z400,Z4024,Z400,Z400⟩,(R u21 Z1132 21),Z2052,Z3327⟩,⟨⟨Z550,Z4125,Z550,Z550⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2371,Z3570⟩,⟨Z757,Z1591,Z2641,Z3820⟩⟩,⟨⟨⟨Z172,Z3961,Z172,Z172⟩,Z983,(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨Z460,Z4043,Z460,Z460⟩,(R u85 Z1170 85),(R u108 (R u106 Z2158 106) 108),Z3427⟩,⟨⟨(R u108 Z598 108),Z4143,(R u108 Z598 108),(R u108 Z598 108)⟩,(R Z1392 u92 92),(R u63 Z2394 63),Z3632⟩,⟨Z811,(R Z1656 u94 94),(R u37 (R u21 Z2716 21) 37),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,Z817,(R u37 (R u1 Z1672 1) 37),Z2753⟩,⟨⟨Z181,Z3966,Z181,Z181⟩,Z995,(R u101 Z1937 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z476,Z4048,Z476,Z476⟩,Z1189,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3437⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,(R u21 Z1461 21),Z2415,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3905,(R u1 Z44 1),(R u1 Z44 1)⟩,Z883,(R u36 Z1771 36),Z2802⟩,⟨⟨Z291,Z3986,Z291,Z291⟩,(R u21 Z1044 21),(R u101 Z1986 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u106 Z503 106),Z4070,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1215,(R u37 Z2278 37),Z3500⟩,⟨Z681,Z1515,(R u108 Z2467 108),Z3689⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3925,(R u1 Z99 1),(R u1 Z99 1)⟩,Z929,(R u36 Z1825 36),(R Z2856 u127 127)⟩,⟨⟨Z344,Z4009,Z344,Z344⟩,(R u21 Z1085 21),(R u36 Z2024 36),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z530,Z4091,Z530,Z530⟩,Z1231,(R Z2350 u42 42),Z3540⟩,⟨(R Z720 u94 94),(R u63 Z1563 63),(R Z2591 u122 122),Z3761⟩⟩,⟨⟨⟨Z149,Z3945,Z149,Z149⟩,Z962,(R u101 Z1898 101),Z2908⟩,⟨⟨Z405,Z4029,Z405,Z405⟩,(R u21 Z1143 21),(R Z2062 u100 100),Z3339⟩,⟨⟨Z557,(R Z4130 u124 124),Z557,Z557⟩,Z1341,Z2379,Z3579⟩,⟨Z772,Z1606,Z2646,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,Z822,(R u101 (R u65 Z1704 65) 101),Z2768⟩,⟨⟨(R Z191 u100 100),Z3973,(R Z191 u100 100),(R Z191 u100 100)⟩,(R (R Z1014 u28 28) u52 52),Z1957,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z488,Z4055,Z488,Z488⟩,Z1195,(R (R Z2196 u41 41) u59 59),Z3451⟩,⟨⟨Z647,Z4154,Z647,Z647⟩,(R u85 Z1490 85),(R Z2429 u127 127),Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3911,(R u65 Z64 65),(R u65 Z64 65)⟩,Z898,Z1782,Z2812⟩,⟨⟨(R Z298 u69 69),Z3991,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1996 101),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,Z1219,(R u101 Z2310 101),Z3508⟩,⟨(R Z692 u16 16),Z1519,(R u108 Z2479 108),Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3931,(R u65 Z115 65),(R u65 Z115 65)⟩,Z934,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z353,Z4013,Z353,Z353⟩,(R u85 Z1108 85),(R u36 Z2030 36),Z3317⟩,⟨⟨Z539,Z4095,Z539,Z539⟩,(R u121 Z1271 121),(R u106 Z2362 106),Z3550⟩,⟨Z724,(R u63 Z1572 63),Z2613,Z3784⟩⟩,⟨⟨⟨Z155,Z3952,Z155,Z155⟩,Z970,(R u37 Z1906 37),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z417 1),Z4034,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1157 85),(R u121 (R u106 Z2100 106) 121),Z3388⟩,⟨⟨Z565,Z4135,Z565,Z565⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2386,Z3614⟩,⟨Z776,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2686,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z829,(R u36 Z1728 36),Z2791⟩,⟨⟨Z262,Z3977,Z262,Z262⟩,Z1022,(R u37 Z1961 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u106 Z495 106),Z4059,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1200,(R u108 Z2205 108),Z3458⟩,⟨⟨Z656,Z4158,Z656,Z656⟩,Z1503,Z2437,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3916,(R u65 Z68 65),(R u65 Z68 65)⟩,Z920,Z1809,(R u63 Z2823 63)⟩,⟨⟨(R Z326 u5 5),Z4000,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1073 85),(R u101 Z2000 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z517,Z4083,Z517,Z517⟩,Z1223,Z2329,Z3515⟩,⟨Z698,Z1553,Z2537,Z3742⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,Z944,(R u37 (R Z1888 u5 5) 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4019,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1129,Z2046,Z3322⟩,⟨⟨Z545,Z4099,Z545,Z545⟩,Z1288,(R u106 Z2368 106),Z3566⟩,⟨(R Z749 u16 16),Z1584,(R (R Z2619 u52 52) u59 59),Z3792⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3957,(R u36 Z159 36),(R u36 Z159 36)⟩,Z980,(R u37 Z1911 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4040,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1167 85),(R u106 Z2152 106),Z3412⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4139,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1389 u92 92),(R u63 Z2390 63),Z3618⟩,⟨Z807,(R (R Z1653 u92 92) u94 94),(R (R Z2699 u100 100) u124 124),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z862 65) 85),(R u106 Z1758 106),Z2796⟩,⟨⟨Z287,Z3982,Z287,Z287⟩,Z1038,(R u37 Z1971 37),(R Z3155 u127 127)⟩,⟨⟨Z499,Z4063,Z499,Z499⟩,Z1205,(R u108 (R u106 Z2253 106) 108),Z3488⟩,⟨⟨(R Z669 u69 69),(R Z4165 u124 124),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1511,(R (R Z2459 u16 16) u64 64),Z3668⟩⟩,⟨⟨⟨Z88,Z3921,Z88,Z88⟩,Z924,(R Z1813 u100 100),Z2838⟩,⟨⟨Z334,Z4004,Z334,Z334⟩,(R u21 Z1078 21),(R u36 Z2017 36),Z3304⟩,⟨⟨Z521,Z4087,Z521,Z521⟩,Z1227,Z2343,Z3522⟩,⟨Z710,Z1558,Z2583,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3940,(R u65 Z130 65),(R u65 Z130 65)⟩,Z956,(R u101 Z1892 101),Z2902⟩,⟨⟨Z401,Z4025,Z401,Z401⟩,(R u21 Z1133 21),Z2053,Z3328⟩,⟨⟨Z551,Z4126,Z551,Z551⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u106 Z2372 106),Z3572⟩,⟨Z762,Z1596,Z2642,Z3821⟩⟩,⟨⟨⟨Z173,Z3962,Z173,Z173⟩,Z985,(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨Z462,Z4044,Z462,Z462⟩,(R u85 Z1171 85),(R u106 Z2161 106),Z3432⟩,⟨⟨(R u108 Z609 108),Z4144,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1393,Z2395,Z3635⟩,⟨Z812,(R Z1657 u92 92),(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,Z818,(R u101 (R u65 Z1692 65) 101),Z2765⟩,⟨⟨Z184,Z3968,Z184,Z184⟩,(R Z1010 u28 28),(R u101 Z1938 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R Z481 u42 42),Z4050,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1190,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3439⟩,⟨⟨(R Z643 u5 5),Z4150,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1470 u25 25) u61 61),Z2417,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,(R u36 Z1773 36),Z2803⟩,⟨⟨Z293,Z3987,Z293,Z293⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),Z3186⟩,⟨⟨(R u106 Z504 106),Z4071,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1216,(R u37 Z2285 37),Z3501⟩,⟨Z688,Z1516,Z2469,Z3690⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3926,(R u1 Z102 1),(R u1 Z102 1)⟩,Z930,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2858 u127 127)⟩,⟨⟨Z345,Z4010,Z345,Z345⟩,(R u85 Z1103 85),Z2025,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z531,Z4092,Z531,Z531⟩,Z1232,(R Z2354 u42 42),Z3545⟩,⟨(R Z721 u94 94),(R u63 Z1566 63),(R Z2592 u122 122),Z3762⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3946,(R u36 Z150 36),(R u36 Z150 36)⟩,Z967,(R u101 Z1901 101),Z2909⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,(R u21 Z1144 21),(R Z2063 u100 100),Z3341⟩,⟨⟨Z558,Z4131,Z558,Z558⟩,Z1358,Z2382,Z3591⟩,⟨Z773,(R (R Z1628 u28 28) u64 64),Z2674,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,Z823,Z1712,Z2769⟩,⟨⟨(R Z192 u100 100),Z3974,(R Z192 u100 100),(R Z192 u100 100)⟩,(R (R Z1015 u28 28) u52 52),Z1958,(R u121 Z3039 121)⟩,⟨⟨(R u106 Z489 106),Z4056,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1196,(R u108 Z2201 108),Z3452⟩,⟨⟨Z648,Z4155,Z648,Z648⟩,(R u85 Z1493 85),(R Z2432 u127 127),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3913,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,Z1785,Z2813⟩,⟨⟨Z300,Z3992,Z300,Z300⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z513,Z4075,Z513,Z513⟩,Z1220,(R u101 Z2317 101),Z3510⟩,⟨(R Z693 u16 16),Z1520,(R u108 Z2480 108),Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3932,(R u65 Z116 65),(R u65 Z116 65)⟩,Z936,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z372,Z4014,Z372,Z372⟩,(R u85 Z1109 85),Z2031,Z3318⟩,⟨⟨Z541,Z4096,Z541,Z541⟩,(R u121 Z1274 121),Z2365,Z3551⟩,⟨(R Z746 u16 16),(R u63 Z1573 63),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3787⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3953,(R u36 Z156 36),(R u36 Z156 36)⟩,Z971,(R u37 Z1907 37),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z434 65),Z4035,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1158 85),(R u121 Z2102 121),Z3390⟩,⟨⟨Z567,Z4136,Z567,Z567⟩,(R (R Z1366 u28 28) u59 59),Z2387,Z3615⟩,⟨Z804,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2694 u100 100) u124 124),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3897,Z35,Z35⟩,Z830,(R Z1737 u42 42),Z2792⟩,⟨⟨(R Z270 u5 5),(R Z3978 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1028,(R u37 Z1962 37),(R u121 Z3137 121)⟩,⟨⟨Z496,Z4060,Z496,Z496⟩,Z1201,(R u108 Z2206 108),Z3460⟩,⟨⟨Z657,Z4159,Z657,Z657⟩,Z1504,(R (R Z2456 u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3918,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,Z1810,(R u63 Z2824 63)⟩,⟨⟨Z331,Z4001,Z331,Z331⟩,(R u85 (R Z1075 u69 69) 85),Z2009,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z518,Z4084,Z518,Z518⟩,Z1224,Z2332,Z3517⟩,⟨Z701,Z1554,Z2541,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,Z945,(R u101 Z1889 101),Z2887⟩,⟨⟨(R Z379 u16 16),Z4020,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1130 21),Z2047,Z3323⟩,⟨⟨Z546,Z4100,Z546,Z546⟩,Z1305,Z2369,Z3568⟩,⟨Z752,Z1585,Z2630,Z3816⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3958 u124 124),(R u36 Z160 36),(R u36 Z160 36)⟩,Z981,(R u37 Z1913 37),(R u121 Z2940 121)⟩,⟨⟨Z455,Z4041,Z455,Z455⟩,(R u85 Z1168 85),(R u108 (R u106 Z2154 106) 108),Z3415⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4141,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R Z1390 u92 92),Z2391,Z3619⟩,⟨Z808,(R (R Z1654 u92 92) u94 94),Z2700,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3901,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 (R u65 Z868 65) 85),(R Z1761 u100 100),Z2797⟩,⟨⟨Z288,Z3983,Z288,Z288⟩,(R Z1039 u92 92),(R u37 Z1972 37),Z3158⟩,⟨⟨(R u106 Z500 106),Z4065,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1206,(R u108 (R u106 Z2262 106) 108),Z3491⟩,⟨(R Z670 u69 69),Z1512,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3922,(R u1 Z90 1),(R u1 Z90 1)⟩,Z925,(R Z1814 u100 100),Z2839⟩,⟨⟨Z335,Z4006,Z335,Z335⟩,(R u21 Z1080 21),Z2019,Z3305⟩,⟨⟨Z522,Z4088,Z522,Z522⟩,Z1228,Z2344,Z3524⟩,⟨Z712,Z1559,Z2586,Z3758⟩⟩,⟨⟨⟨Z139,Z3942,Z139,Z139⟩,Z957,(R u101 Z1894 101),Z2903⟩,⟨⟨Z402,Z4026,Z402,Z402⟩,(R u21 Z1140 21),Z2057,Z3333⟩,⟨⟨Z554,Z4127,Z554,Z554⟩,(R (R Z1338 u92 92) u122 122),(R u106 Z2373 106),Z3575⟩,⟨Z763,(R Z1601 u127 127),Z2643,Z3823⟩⟩,⟨⟨⟨Z175,Z3963,Z175,Z175⟩,Z988,(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨Z470,Z4045,Z470,Z470⟩,Z1180,(R (R u106 Z2168 106) u122 122),Z3433⟩,⟨⟨(R Z612 u92 92),(R Z4145 u124 124),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1447,(R u63 Z2399 63),Z3639⟩,⟨Z813,(R (R Z1658 u92 92) u94 94),(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
