import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s1561413 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 34638307680295) (lf 122609976598687) (lf 3285391)) (node (lf 29138736029715) (lf 140200551833759) (lf 974947) (lf 100067638165556)) (node (lf 119307817394325) (lf 1695823) (lf 1148555359906676926) (lf 119307817394325)) (node (lf 1532079) (lf 12618104422856248672278) (lf 3408183) (lf 1532079))) (node (node (lf 11074183301) (lf 12685107379) (lf 123709890961569) (lf 3375485)) (node (lf 117110136283269) (lf 141300197744801) (lf 1024117) (lf 117661971955796)) (node (lf 8191210140627843072142) (lf 16040845519) (lf 3260675) (lf 8191210140627843072142)) (node (lf 7449468967) (lf 1008925627905638552) (lf 3522881) (lf 7449468967))) (node (node (lf 1122313) (lf 139100906021045) (lf 1958087) (lf 100065222246416)) (node (lf 84022336846697872777953286) (lf 13691822212) (lf 8523833403) (lf 84022336846697872777953286)) (node (lf 123705863954577) (lf 123159329751244) (lf 3408153) (lf 123705863954577)) (node (lf 3288702993) (lf 123709890928845) (lf 3342667) (lf 3288702993))) (node (node (lf 96217938927759) (lf 69823216672815) (lf 8523735087) (lf 1474612)) (node (lf 118209782210711) (lf 1794253) (lf 1153060609606779068) (lf 118209782210711)) (node (lf 3691307015) (lf 12544308438262509879316) (lf 3457321) (lf 3691307015)) (node (lf 12550856883) (lf 52232909938719) (lf 3211615) (lf 12550856883)))) (node (node (node (lf 9798992004) (lf 11437512784544503578646) (lf 9371954918371161129118) (lf 3408241)) (node (lf 46730922074117) (lf 9371810785588751483038) (lf 1007699) (lf 138550545711156)) (node (lf 972865490711134344) (lf 6375989319) (lf 17249067233) (lf 972865490711134344)) (node (lf 4094009381) (lf 999917878962176198) (lf 3522871) (lf 4094009381))) (node (node (lf 4764803079) (lf 1548349) (lf 9445746397716005191888) (lf 3473789)) (node (lf 30238247673875) (lf 1153027620231151792) (lf 958517) (lf 123159664394326)) (node (lf 53328528793625) (lf 1712209) (lf 3416479) (lf 53328528793625)) (node (lf 16040468655) (lf 53332555817045) (lf 3342663) (lf 16040468655))) (node (node (lf 1677795333) (lf 139100905971885) (lf 1941613) (lf 139647641436176)) (node (lf 118207768879251) (lf 1468220762757849094) (lf 16980598971) (lf 118207768879251)) (node (lf 1008911880453079192) (lf 5704933395) (lf 3522841) (lf 1008911880453079192)) (node (lf 106114751783057) (lf 9298167940976811344076) (lf 3424597) (lf 106114751783057))) (node (node (lf 927837191354310790) (lf 106115691405471) (lf 16040714415) (lf 1753174)) (node (lf 7896026202252887867526) (lf 5436448837) (lf 69826438225983) (lf 7896026202252887867526)) (node (lf 12282290311) (lf 121510330785941) (lf 3195179) (lf 12282290311)) (node (lf 11363464594523139899412) (lf 105785658228184424664121374) (lf 3440993) (lf 11363464594523139899412)))) (node (node (node (lf 4630683653) (lf 104465887019174) (lf 53332689952801) (lf 3506545)) (node (lf 10182981044251920580612) (lf 11806208975238779502624) (lf 679987) (lf 123157516910646)) (node (lf 1302559) (lf 7449731087) (lf 141304224555201) (lf 1302559)) (node (lf 11879686285) (lf 999917328870719638) (lf 3211583) (lf 11879686285))) (node (node (lf 4765048839) (lf 35738221977645) (lf 1859683) (lf 3383707)) (node (lf 30238247673863) (lf 1153027620096835744) (lf 7986667575) (lf 30238247673863)) (node (lf 53328528744465) (lf 663629) (lf 3547567) (lf 53328528744465)) (node (lf 8781505959783715618958) (lf 68725987057749) (lf 3457353) (lf 8781505959783715618958))) (node (node (lf 1677860873) (lf 35738356244535) (lf 8389501005) (lf 100065759117336)) (node (lf 100615582834823) (lf 5436399685) (lf 14020088513050675347548) (lf 100615582834823)) (node (lf 368677) (lf 14698586323) (lf 3326241) (lf 368677)) (node (lf 3691421747) (lf 53332690034775) (lf 3359063) (lf 3691421747))) (node (node (lf 7674638247921714299016) (lf 140200686117047) (lf 202317522370608) (lf 98966650126366)) (node (lf 18143619751945) (lf 14027432133) (lf 14093884496544365527102) (lf 18143619751945)) (node (lf 162730942447652) (lf 990910679573217428) (lf 3326251) (lf 162730942447652)) (node (lf 93091568025196665124454420) (lf 123710025162959) (lf 3539297) (lf 93091568025196665124454420)))) (node (node (node (lf 13221568645) (lf 855784546461073558) (lf 1585320401323032608) (lf 3449251)) (node (lf 117110136283283) (lf 1441187619047604256) (lf 2056371) (lf 117660629778496)) (node (lf 122606352326807) (lf 16040730831) (lf 3187075) (lf 122606352326807)) (node (lf 15906218149) (lf 14564384921) (lf 3408193) (lf 15906218149))) (node (node (lf 10134610055) (lf 11658630518499585720364) (lf 1603345246266867748) (lf 83572547584016)) (node (lf 47832446984211) (lf 5704818693) (lf 8523849851) (lf 47832446984211)) (node (lf 10625756950164884619280) (lf 663569) (lf 3277077) (lf 10625756950164884619280)) (node (lf 4362477615) (lf 12839492372788973043788) (lf 3195211) (lf 4362477615))) (node (node (lf 84122371432581) (lf 69823350956087) (lf 8389500973) (lf 123155503644696)) (node (lf 118208171532435) (lf 180325276237832) (lf 14020088509751603462204) (lf 118208171532435)) (node (lf 3557072901) (lf 1744981) (lf 3326247) (lf 3557072901)) (node (lf 3691405331) (lf 53332690001951) (lf 3490135) (lf 3691405331))) (node (node (lf 1543675923) (lf 105015911309471) (lf 1007733) (lf 117658348077086)) (node (lf 1261021641035644936) (lf 15906480325) (lf 1153061709118554334) (lf 1261021641035644936)) (node (lf 385069) (lf 1761367) (lf 3473717) (lf 385069)) (node (lf 99517749035156) (lf 123710025097375) (lf 3457381) (lf 99517749035156))))) (node (node (node (node (lf 1106053) (lf 34638307581975) (lf 140202699579551) (lf 3309935)) (node (lf 46730922074131) (lf 140200551768223) (lf 974931) (lf 105565196386356)) (node (lf 119307280490633) (lf 5436465223) (lf 17249067261) (lf 119307280490633)) (node (lf 12483674284) (lf 12618104419007622332438) (lf 3424567) (lf 12483674284))) (node (node (lf 13221666949) (lf 12685107355) (lf 141302345474257) (lf 3391869)) (node (lf 810731505810817156) (lf 141300197728433) (lf 8389566549) (lf 123159530176596)) (node (lf 1318945) (lf 14966972559) (lf 3293443) (lf 1318945)) (node (lf 91277957943850287122137102) (lf 6376104027) (lf 3547567) (lf 91277957943850287122137102))) (node (node (lf 1677795335) (lf 106115557138605) (lf 1958055) (lf 105562780467216)) (node (lf 84023517546408279781031942) (lf 1630279) (lf 13946306041455445753914) (lf 84023517546408279781031942)) (node (lf 106113677861009) (lf 1728595) (lf 3424537) (lf 106113677861009)) (node (lf 4362477585) (lf 139103322218709) (lf 3359055) (lf 4362477585))) (node (node (lf 113810124972175) (lf 69823216672799) (lf 1648386740299874350) (lf 1490998)) (node (lf 118209782145159) (lf 1794255) (lf 1139548160517701820) (lf 118209782145159)) (node (lf 1324087980348203014) (lf 12544308434414017740820) (lf 3506473) (lf 1324087980348203014)) (node (lf 12282388627) (lf 69825364451359) (lf 3318163) (lf 12282388627)))) (node (node (node (lf 1089541) (lf 11437512780695877238806) (lf 1843297) (lf 3441009)) (node (lf 46732801155093) (lf 1581121) (lf 1007667) (lf 139650057355316)) (node (lf 972865490711117960) (lf 7449731143) (lf 17249067201) (lf 972865490711117960)) (node (lf 7315365933) (lf 999917878962176150) (lf 3178813) (lf 7315365933))) (node (node (lf 1543626759) (lf 35738222026805) (lf 9445746397716005191840) (lf 3506557)) (node (lf 47830433718291) (lf 1153027620231151776) (lf 7852433461) (lf 139652339056726)) (node (lf 53328528793617) (lf 6510223439) (lf 3449251) (lf 53328528793617)) (node (lf 12819226791) (lf 68725987057755) (lf 3375433) (lf 12819226791))) (node (node (lf 1677795333) (lf 864795044787683500) (lf 1024109) (lf 1245208)) (node (lf 87421443301511) (lf 14430101703) (lf 17114816699) (lf 87421443301511)) (node (lf 1008911880453079184) (lf 6107619411) (lf 3326235) (lf 1008911880453079184)) (node (lf 106114751766673) (lf 1008927827197329612) (lf 3473749) (lf 106114751766673))) (node (node (lf 18143082831881) (lf 140200686117051) (lf 139654017433774) (lf 1835104)) (node (lf 1253401) (lf 6241787981) (lf 14093884496544902529118) (lf 1253401)) (node (lf 100067236438150) (lf 121510599237781) (lf 3244331) (lf 100067236438150)) (node (lf 11363716799950764785700) (lf 123710025195735) (lf 3473761) (lf 11363716799950764785700)))) (node (node (node (lf 9463472261) (lf 104465887019158) (lf 1585320401457348688) (lf 3539313)) (node (lf 10182981059645083369476) (lf 1441187619047702576) (lf 111830139851395718072385586) (lf 138550679928886)) (node (lf 52231030431767) (lf 100949364644900102929432590) (lf 17248821441) (lf 52231030431767)) (node (lf 15906250925) (lf 14564384981) (lf 3277119) (lf 15906250925))) (node (node (lf 9597689991) (lf 68723839311925) (lf 7315677253) (lf 3408255)) (node (lf 47830433718279) (lf 1613893) (lf 2105561) (lf 47830433718279)) (node (lf 53330676293657) (lf 6510223437) (lf 3383707) (lf 53330676293657)) (node (lf 1450033) (lf 68725987057741) (lf 3490121) (lf 1450033))) (node (node (lf 139273) (lf 69823350956091) (lf 8389500973) (lf 105563317338136)) (node (lf 118207768879239) (lf 5436399625) (lf 14020088513050675347516) (lf 118207768879239)) (node (lf 434213) (lf 14295916691) (lf 3211559) (lf 434213)) (node (lf 3959857203) (lf 69825498701915) (lf 3408215) (lf 3959857203))) (node (node (lf 7674638256168252850316) (lf 106115691307167) (lf 202317522141232) (lf 100066161770526)) (node (lf 10330320810210796666888) (lf 14832771277) (lf 14093884494345342271550) (lf 10330320810210796666888)) (node (lf 162730271342600) (lf 972894631594852500) (lf 3457327) (lf 162730271342600)) (node (lf 11363716799950764670996) (lf 140202833862871) (lf 3375461) (lf 11363716799950764670996)))) (node (node (node (lf 10000375941) (lf 1531963) (lf 141302345490653) (lf 3187075)) (node (lf 99516071190661) (lf 1441187618913386528) (lf 1859795) (lf 123158187999296)) (node (lf 122608365609119) (lf 14027448463) (lf 3195139) (lf 122608365609119)) (node (lf 15906349229) (lf 15101272277) (lf 3440961) (lf 15906349229))) (node (node (lf 11208351879) (lf 11658900736126696767532) (lf 1603345245595533348) (lf 1179664)) (node (lf 47830836371463) (lf 565253) (lf 8389615707) (lf 47830836371463)) (node (lf 88521357598865) (lf 6510223377) (lf 3211543) (lf 88521357598865)) (node (lf 4362477613) (lf 123709890978005) (lf 3244363) (lf 4362477613))) (node (node (lf 112161729912964) (lf 69823350956079) (lf 15906472108) (lf 138548666662936)) (node (lf 118209782145171) (lf 180325276221448) (lf 141304224522429) (lf 118209782145171)) (node (lf 11544076420) (lf 51132995510293) (lf 3375401) (lf 11544076420)) (node (lf 12282405043) (lf 69825498701903) (lf 3539287) (lf 12282405043))) (node (node (lf 10134659219) (lf 140200551866551) (lf 958547) (lf 123155906297886)) (node (lf 1261025489527685128) (lf 13758931085) (lf 1153061709118554302) (lf 1261025489527685128)) (node (lf 163831125229612) (lf 52232641372183) (lf 3506485) (lf 163831125229612)) (node (lf 846776247694688404) (lf 140202833862815) (lf 3506533) (lf 846776247694688404))))) (node (node (node (node (lf 1204357) (lf 11437260579116744491030) (lf 140202699514015) (lf 3342703)) (node (lf 46732801122323) (lf 7084410014100092207262) (lf 974899) (lf 116560312827956)) (node (lf 972865490711134356) (lf 6376005711) (lf 141304359002337) (lf 972865490711134356)) (node (lf 1417261) (lf 12618104422856248573974) (lf 3473719) (lf 1417261))) (node (node (lf 13221798021) (lf 12819325083) (lf 123709890896033) (lf 3416479)) (node (lf 954846693886673028) (lf 141300197728417) (lf 8389566517) (lf 138552693194836)) (node (lf 18144022437905) (lf 16040714383) (lf 3326211) (lf 18144022437905)) (node (lf 11879702695) (lf 14967087323) (lf 3211591) (lf 11879702695))) (node (node (lf 73735) (lf 139101174472885) (lf 1630375) (lf 116557896908816)) (node (lf 87421443301523) (lf 5839118407) (lf 17114833147) (lf 87421443301523)) (node (lf 123708011454609) (lf 5839167571) (lf 3473689) (lf 123708011454609)) (node (lf 532529) (lf 139103322218701) (lf 3375445) (lf 532529))) (node (node (lf 113811198713999) (lf 96114251527134608856825886) (lf 17114718415) (lf 1572928)) (node (lf 6715326495144419672198) (lf 14631420108) (lf 1153060608667254972) (lf 6715326495144419672198)) (node (lf 12282355879) (lf 12544308438262509764628) (lf 3522857) (lf 12282355879)) (node (lf 1482805) (lf 69825364418639) (lf 3375457) (lf 1482805)))) (node (node (node (lf 1409359877) (lf 11437512784544503480342) (lf 53332690051153) (lf 3457393)) (node (lf 46732801122309) (lf 35738356260897) (lf 811091) (lf 105565330604086)) (node (lf 1270064576834265106) (lf 5302181903) (lf 17249050849) (lf 1270064576834265106)) (node (lf 11879686309) (lf 972895731106496662) (lf 3309885) (lf 11879686309))) (node (node (lf 2617434119) (lf 68723839311931) (lf 9445746397715736690848) (lf 3539325)) (node (lf 30238650343447) (lf 9445602264933595480224) (lf 8523800663) (lf 139653010145376)) (node (lf 53330676293663) (lf 663631) (lf 3482023) (lf 53330676293663)) (node (lf 16040452263) (lf 68725718605909) (lf 3408201) (lf 16040452263))) (node (node (lf 73733) (lf 1135012671898730668) (lf 893005) (lf 86871619387416)) (node (lf 100615985504407) (lf 13893165191) (lf 2072701) (lf 100615985504407)) (node (lf 1351717) (lf 5839151123) (lf 3359007) (lf 1351717)) (node (lf 105564995961004) (lf 1135030266232520908) (lf 3490133) (lf 105564995961004))) (node (node (lf 6493974569610265067656) (lf 106115691372719) (lf 7449976881) (lf 2064508)) (node (lf 18143619768341) (lf 7315529805) (lf 14093884496544902529086) (lf 18143619768341)) (node (lf 3288637449) (lf 121510330671253) (lf 3260715) (lf 3288637449)) (node (lf 11363716799950764785684) (lf 140202833862875) (lf 3490145) (lf 11363716799950764785684)))) (node (node (node (lf 10000343173) (lf 100617260679318) (lf 1585320401457348640) (lf 3391859)) (node (lf 99516071190675) (lf 1441187619047702560) (lf 2056419) (lf 139650191573046)) (node (lf 86441664369572614550798358) (lf 14027448519) (lf 1157564759124213952) (lf 86441664369572614550798358)) (node (lf 12684992677) (lf 119311441764505) (lf 3350935) (lf 12684992677))) (node (node (lf 10134560903) (lf 68723839311917) (lf 7315431461) (lf 3441023)) (node (lf 47832447000599) (lf 630853) (lf 2097368) (lf 47832447000599)) (node (lf 53330676293649) (lf 794705) (lf 3244303) (lf 53330676293649)) (node (lf 4362477615) (lf 68725718556749) (lf 3539273) (lf 4362477615))) (node (node (lf 204809) (lf 35738356211759) (lf 7315497005) (lf 116558433779736)) (node (lf 118209782161559) (lf 180325276237892) (lf 14020088513050675216444) (lf 118209782161559)) (node (lf 303109) (lf 14698602707) (lf 3227943) (lf 303109)) (node (lf 3557187603) (lf 53332690001999) (lf 3424599) (lf 3557187603))) (node (node (lf 7674638256168252850312) (lf 140200686117039) (lf 202317387923504) (lf 105563719991326)) (node (lf 10330320810210796666888) (lf 15906513101) (lf 141304358756543) (lf 10330320810210796666888)) (node (lf 162730942447624) (lf 990909030104334484) (lf 3375413) (lf 162730942447624)) (node (lf 103366241173668) (lf 123710025162911) (lf 3391845) (lf 103366241173668)))) (node (node (node (lf 11074117765) (lf 4228358203) (lf 123710025179297) (lf 3219847)) (node (lf 117108257235077) (lf 106115691421873) (lf 1859763) (lf 138551351017536)) (node (lf 7010483411371519295630) (lf 14966972615) (lf 3227907) (lf 7010483411371519295630)) (node (lf 15906218125) (lf 14564368537) (lf 3473729) (lf 15906218125))) (node (node (lf 11208417415) (lf 106115557187765) (lf 1603345246266621988) (lf 86871082516496)) (node (lf 47832447049751) (lf 5704884293) (lf 8389615675) (lf 47832447049751)) (node (lf 106113677910169) (lf 123709085573265) (lf 3277079) (lf 106113677910169)) (node (lf 401453) (lf 139103322218715) (lf 3260747) (lf 401453))) (node (node (lf 9961593097067841052678) (lf 69823350956063) (lf 1957999) (lf 139648178307096)) (node (lf 100615985488007) (lf 181425459019852) (lf 1153060609606910172) (lf 100615985488007)) (node (lf 1368103) (lf 12544308438262509879364) (lf 3408169) (lf 1368103)) (node (lf 12550840499) (lf 69825498701855) (lf 3178845) (lf 12550840499))) (node (node (lf 12013723795) (lf 105015642808479) (lf 958515) (lf 138549069316126)) (node (lf 1261025489527668744) (lf 15906611405) (lf 1153061709118423230) (lf 1261025489527668744)) (node (lf 1433773) (lf 12618104422856248672326) (lf 3522869) (lf 1433773)) (node (lf 103366241058964) (lf 122610245099679) (lf 3539301) (lf 103366241058964))))) (node (node (node (node (lf 1204359) (lf 11437512784544503578662) (lf 8265145767599913156766) (lf 3375473)) (node (lf 29138736029701) (lf 9371810785588751548590) (lf 1007715) (lf 123157382692916)) (node (lf 972861642219094152) (lf 7449747535) (lf 141304359002305) (lf 972861642219094152)) (node (lf 7315267629) (lf 122610110881943) (lf 3506487) (lf 7315267629))) (node (node (lf 1543577607) (lf 16845889723) (lf 141302345474209) (lf 3441021)) (node (lf 1237015) (lf 869299194305052832) (lf 958549) (lf 139652204838996)) (node (lf 35736342749209) (lf 8781650092566125265038) (lf 3350935) (lf 35736342749209)) (node (lf 12819243183) (lf 1810525) (lf 3227975) (lf 12819243183))) (node (node (lf 1140924421) (lf 139101174472877) (lf 130857051930790) (lf 123154966773776)) (node (lf 100615582834835) (lf 5839052807) (lf 16980599003) (lf 100615582834835)) (node (lf 864779649745617040) (lf 6107603027) (lf 3490073) (lf 864779649745617040)) (node (lf 401425) (lf 139103053717709) (lf 3391829) (lf 401425))) (node (node (lf 113810124955783) (lf 106115691405495) (lf 17114718383) (lf 1736788)) (node (lf 7895918115861830975622) (lf 1679437) (lf 2089087) (lf 7895918115861830975622)) (node (lf 11745419399) (lf 121510330785989) (lf 3162411) (lf 11745419399)) (node (lf 33538661720085) (lf 69825364418591) (lf 3408225) (lf 33538661720085)))) (node (node (node (lf 2483200005) (lf 105015642841255) (lf 53332690051105) (lf 3482023)) (node (lf 10182836929063844724740) (lf 35738221944865) (lf 811059) (lf 116560447045686)) (node (lf 119859250946194) (lf 7449862223) (lf 17249050817) (lf 119859250946194)) (node (lf 12685025453) (lf 999917878962077846) (lf 3326269) (lf 12685025453))) (node (node (lf 4764917767) (lf 68723570860085) (lf 9445746396616225063072) (lf 3359103)) (node (lf 47830836387863) (lf 1153027620231053472) (lf 8523800631) (lf 139654889193596)) (node (lf 35736342700049) (lf 6510223439) (lf 3514795) (lf 35736342700049)) (node (lf 16040583343) (lf 53332555767885) (lf 3424585) (lf 16040583343))) (node (node (lf 1677860873) (lf 1564735) (lf 892973) (lf 98966247473176)) (node (lf 118208171548823) (lf 14430036103) (lf 68726792364093) (lf 118208171548823)) (node (lf 3557138469) (lf 14430150867) (lf 3211553) (lf 3557138469)) (node (lf 1466419) (lf 1826911) (lf 3539285) (lf 1466419))) (node (node (lf 7674566190327676371080) (lf 106115691372703) (lf 202317522370640) (lf 2080894)) (node (lf 13745439023113) (lf 7315628109) (lf 14093884496544902398014) (lf 13745439023113)) (node (lf 1333091880531165192) (lf 990910679573217476) (lf 3309867) (lf 1333091880531165192)) (node (lf 11363716796102272647188) (lf 123710025195679) (lf 3514795) (lf 11363716796102272647188)))) (node (node (node (lf 11074084997) (lf 104465886920854) (lf 1585320401457250336) (lf 3252619)) (node (lf 117108257235091) (lf 11806208975238779502624) (lf 2056403) (lf 116561118134336)) (node (lf 86441664369572614550798350) (lf 14966989007) (lf 3162371) (lf 86441664369572614550798350)) (node (lf 11611185293) (lf 15101272279) (lf 3375425) (lf 11611185293))) (node (node (lf 11208302727) (lf 68723570810925) (lf 1603345246266867780) (lf 3539327)) (node (lf 47830836371475) (lf 696389) (lf 2056315) (lf 47830836371475)) (node (lf 10625612834976808763408) (lf 6510223377) (lf 3178773) (lf 10625612834976808763408)) (node (lf 401455) (lf 12839492374438441861196) (lf 3162443) (lf 401455))) (node (node (lf 84122371432583) (lf 35738356211743) (lf 8389501005) (lf 117657945423896)) (node (lf 100615985488019) (lf 180324605132808) (lf 14020088513050138345532) (lf 100615985488019)) (node (lf 3557138469) (lf 14430134419) (lf 3309863) (lf 3557138469)) (node (lf 3959873587) (lf 69825498701911) (lf 3473751) (lf 3959873587))) (node (node (lf 7674638256168252833928) (lf 140200686117023) (lf 974965) (lf 116558836432926)) (node (lf 1261025489527685140) (lf 14832738501) (lf 140203773386943) (lf 1261025489527685140)) (node (lf 162730942431240) (lf 990910679573102740) (lf 3391797) (lf 162730942431240)) (node (lf 103366241173652) (lf 140202833862863) (lf 3424613) (lf 103366241173652)))) (node (node (node (lf 13221601413) (lf 12819341499) (lf 141302345490593) (lf 3309947)) (node (lf 117110136316053) (lf 141300197744829) (lf 1728691) (lf 139650862661696)) (node (lf 8191075032088930599054) (lf 13893165199) (lf 3252619) (lf 8191075032088930599054)) (node (lf 3288719399) (lf 15101272217) (lf 3506497) (lf 3288719399))) (node (node (lf 13355901063) (lf 139101174472891) (lf 1958115) (lf 98965710602256)) (node (lf 47832446984199) (lf 5704818693) (lf 8523833435) (lf 47832446984199)) (node (lf 106113677910161) (lf 123709085556881) (lf 3375385) (lf 106113677910161)) (node (lf 4362477613) (lf 139103053766869) (lf 3293515) (lf 4362477613))) (node (node (lf 113809185431687) (lf 69823216705591) (lf 8523735119) (lf 1294366)) (node (lf 118208171532423) (lf 1695949) (lf 1153060609606910140) (lf 118208171532423)) (node (lf 3691372583) (lf 12544200348022960848916) (lf 3424553) (lf 3691372583)) (node (lf 12148170899) (lf 69825364451415) (lf 3277149) (lf 12148170899))) (node (node (lf 1220629) (lf 140200551833775) (lf 1007735) (lf 139648580960286)) (node (lf 119307817394327) (lf 14832738445) (lf 1153061708313116862) (lf 119307817394327)) (node (lf 1532077) (lf 12617996332616565440534) (lf 3359031) (lf 1532077)) (node (lf 1499191) (lf 140202699579599) (lf 3211631) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x150c358c6190bd1 0x1ad60ed82128d67 0x98c35bc4b909dd 0xd141c046b9895e) (w 0x1344244835c8d77 0x14b431385cb0d7b 0x10f42fb85f90a56 0x60a296c44b056e)) (q (w 0x13ba135c26b04ea 0x17d213ac4830912 0x120c1bf46bf8c4a 0x14cc2e8837f870a) (w 0xe221c2c0fb0a7e 0x18c42e8453387fe 0x15fa361c5ab0d83 0x189431146c58c62))) (q (q (w 0x1344364c5e70d8f 0xecc366c4150d97 0x2d407b46cf88ae 0x1b4e24b84f88da3) (w 0x3ec1c086c10a7d 0x122c104405180a2 0x14bc31a858709de 0x14be2ea85d90a56)) (q (w 0x1b5624284910701 0x1b5e26e849706e1 0xd8236cc4c509b9 0x33c1c546db868a) (w 0x1b7e318862e8dbb 0x32c00446e18c42 0x14bc1c046e3818a 0x12bc1a280bd07ce)))) (q (q (q (w 0x1b9e36386088dcb 0x9a613482730305 0x1382139c13d0211 0xdc2374c4c50a0e) (w 0x18c42e246eb813e 0x18942cc46ed8ba2 0x142c281869c8ddf 0x1abc287869e8de3)) (q (w 0x131427046f18de2 0x1bd612286e88de7 0x18bc37bc6310bc9 0x1bee246843a8df3) (w 0x171a140c2810425 0x1bfe2f386fd8c4a 0x17b22e8c6f70ba1 0x1bde2cf85ed8bde))) (q (q (w 0x1bbc2bb4701882e 0x1c1630c85c88e07 0xdf4383c48909d5 0x1c2e26284de8e13) (w 0x165a386c25909dd 0x1414379470f8c62 0x30629d80c08de7 0x199a29dc6c50b2d)) (q (w 0x138a388c661013e 0x7a2389c3a70892 0x181a0f4c1f308fa 0x178c2df41f38c62) (w 0x1c560bd82dd0ade 0xc3618683110e11 0xd92188c24509c1 0x15c21afc35f08f6))))) (q (q (q (q (w 0x10ea1b2c17b0a4e 0x13240c14571891e 0x1b7620186dc8e13 0x15da38bc18d0305) (w 0x17bc2bd47198c4a 0x1c6e1b181ef0b9a 0x1c762fc860f0b95 0x60a38fc43b06c6)) (q (w 0x1c3c317427b84f6 0x17362f785cc8e1f 0x1392390c4ab0e35 0x12fc27747238892) (w 0x1c9e24f82148e4b 0x18ba2b7c56f02f5 0x18be27681f383e6 0xe94394c2f705c9))) (q (q (w 0x1cae216842f063a 0x22396c2750701 0x19e2069c0d30192 0x22371c0d30dc6) (w 0x189a063c0d1018e 0x964103472f8c32 0x1cce22584d28e63 0x1cd634b850b0d4d)) (q (w 0xa54311c6ef0c45 0x1cde312855c8ddf 0x7ac0b887398aee 0x166a39dc153038a) (w 0x175239ec55f0c32 0x97414c45d58c32 0x18642d7473f825a 0xb643a1c5e90e83)))) (q (q (q (w 0x13e23a3c4170e8b 0x18642c14749898a 0x14c31c45838c6a 0x1d3630b851c8e97) (w 0x157a3a7c2490305 0x1d4e30587518c32 0x7dc3a7c2410e9d 0x43a685ba8eab)) (q (w 0x1b2c209474d85ba 0x1b2636484d48d97 0xdf23abc1db03f1 0x16b23acc4ad07ae) (w 0x1cc23adc5c70c4a 0x96414c4731895e 0x1d7e11481f68ebb 0x12bc3b0c1d1040d))) (q (q (w 0x105c37c84ee8ec7 0xa1a37cc25d07ba 0x486090811f044a 0x10da143c5270a49) (w 0x17d41ae8525891a 0x60a293c5290b8e 0x7e40fb8279032a 0x176213cc1db0d6a)) (q (w 0x17662c385298bde 0x60a2fac15302e1 0x9643b1476583c2 0x1d9e25c84d48ec7) (w 0x1724295862709a1 0x12c41be452b86c2 0x1c0c14a45c9868a 0x10623b5c1ed0ed3)))))) (q (q (q (q (q (w 0x1b2420a476d866a 0x1dbe26581828d93 0x82a3b8c62309a5 0x114c26945d98bb2) (w 0x1dd636385408ee7 0x158c2d9c5ef0b65 0x152629885488eef 0x29c07d477981fa)) (q (w 0x1df615b835c8ef7 0x23bfc7050c4d 0x171a28ec51f0a3a 0x13c07d451f8e6e) (w 0x171e02a82d6809f 0x84a39bc07f0ebd 0x7d23afc1650eca 0x1ac42af476583b6))) (q (q (w 0x159629885648abf 0xb622c4c5310b11 0x1e0602a86b1866a 0x1062298c5310af9) (w 0x15ac0bd457d8e86 0x1e0e24384368ad7 0x60a2ddc5bb05b9 0x188c26c423d847a)) (q (w 0x1836307860c8c47 0x1e1e23a87858bd6 0xadc16a47898832 0x15dc31285408f17) (w 0x17d60e285f48aef 0x7da3c6c6bf0ab9 0x6540fb478f8042 0x12ac04581ee8f23)))) (q (q (q (w 0x16c630785b08f27 0x22c33047958a8a 0x1e663ca80fc8f2f 0x1da3cdc75b06c5) (w 0x1e64358479d8682 0x4cc33246b180aa 0x1e7e24584ee8f33 0xd723d0c6fd0a81)) (q (w 0x145c00047a3875e 0x183c2b045178a32 0x1e4a2b0c5450a33 0x1e8407b47938a62) (w 0x2c407d47a586c2 0x150e30c85428f4f 0x1eae07b87a98b36 0x8123d6c4c509f5))) (q (q (w 0x19ca102c20d090a 0xd3c1c5420d815e 0x5ac0ed87548f5f 0x1ec602a80fa8eab) (w 0x5ca3d9c08701f9 0x1e5407d47b582a6 0x1fc3bc85f08f6f 0x1bdc20c4779882a)) (q (w 0x15fc318855a8def 0x1b9613186e48aff 0x13423b4c76903d5 0x8dc26947b98896) (w 0x70c14d47bb88a6 0x1efe31587b88f7b 0x93211ec2430479 0x7cc2384195832a))))) (q (q (q (q (w 0x1f0623081b709d6 0x84a3d5c7ab0535 0x123c21c47c3819a 0x3f23e3c1ef0f8b) (w 0x1f2602a81750ac2 0x11c23e5c05502e9 0x72411e462f8c5e 0x12d23e6c2af0556)) (q (w 0x6340fa47cf872e 0x64c26f84990fa3 0x1f560f984728fa7 0xe6c25a47d789d6) (w 0x5f40bf82888fb3 0x1400180e68fb7 0x1d6e3ad82da8fbb 0x17da3e7c5130f9d))) (q (q (w 0x1cbe21e84d30e5e 0x1d943efc21f0499 0xfc41c447e18042 0x76c3c787648fc7) (w 0x1f961ab838c8f1f 0xd8237dc6fb06c5 0x13f2376c6bb0dda 0x129c1b147e787f6)) (q (w 0x56c0fa47e9856e 0xb5a3f5c17f03ba 0x186430547ed8d86 0x1fc630384728fdf) (w 0x17da3f9c3e70d71 0x1c7421b45f78c32 0x1fd622484de8c33 0xd8a3ebc4b90fad)))) (q (q (q (w 0x1fe61a287f7856e 0x9c427d84430421 0xadc225872e8ff7 0xe3422282148e5f) (w 0x1ffe28984b48ffb 0x4122fcc60f0bf1 0x652400c109002a 0x6560fc81f7043e)) (q (w 0x11d42d7c7ef0b5d 0x1fbe029833905b6 0x8f413481a5055d 0x72c13441a58486) (w 0x6c2401c2ab0562 0x69413481c900c2 0x1864018243047a 0x13840d2c49903ed))) (q (q (w 0xd741b183a700fe 0x12643fa843c8363 0x9a60fe81f7029a 0x108422d81930561) (w 0x1fd626f84e105fa 0x60a402c1650421 0x9c4108480784ce 0x5400b81fc9013)) (q (w 0x1c5e0d38716802b 0xac40fb81fd03ba 0x203604f83729017 0x203e26886e708e9) (w 0xb6a408c49d03e9 0xce416d48138566 0x205e1a7880c902b 0x240cc2f5085d))))))) (q (q (q (q (q (q (w 0x12e44074287850e 0x207602982da9037 0x85240fc8050479 0x87c144482182d2) (w 0x9ee13f827a9047 0x842412c1810499 0x9fc27d81ad835a 0x6ac10a4827898a)) (q (w 0x208c0d5c1db0d6a 0x1e440fc48238d6a 0x1e6e3cd82d68f23 0x1682414c4270215) (w 0x9ec35a45a18b46 0x20ae0c681cc8b47 0x7dc0d582791045 0x664272427983b6))) (q (q (w 0x20b60e386389047 0x1d3a417c2710d69 0x13fa413c1db104e 0xc05248318886) (w 0x9fc4024007800e 0x20d601e82109067 0x1cba41bc27d1009 0x5343ab472f8946)) (q (w 0x18e619c86389073 0x1dba41dc445071d 0x8fc0c1483d8352 0x126427d483f848e) (w 0x1bb61a286ec9083 0x13ea421c01906e5 0x188c14b48458886 0x71c32142978896)))) (q (q (q (w 0x1cbe25c872e908f 0x212627c8495088d 0x12dc104824f09f9 0x334140484b8916) (w 0x202c155428183b6 0x65c0ad480b848a 0xe5440b401d803a 0x1c36257870c832f)) (q (w 0x14ba3e9c2490fa5 0x4fc401452f895e 0x1b3e25086ce9007 0xc32296c4a10a59) (w 0x128c295430d87ca 0x1fbe0e387ee8a57 0x18214bc4a1052d 0x11fc4254061827e))) (q (q (w 0x1fd628887f4902f 0x2291c5230001 0x1484000451b8a36 0x14862b3817a8003) (w 0x5ea2b3c56902f5 0x15cc0d1417b8ada 0x15a62db82dc8347 0xb722b6c5b905b9)) (q (w 0x16fc16e45738b7a 0xb762e082dc8b6f 0x124a189c5c30625 0x187c26144938c2a) (w 0x1536318854c8987 0x124a189c6310625 0x183c0d144938c4a 0x151e2f785468347))))) (q (q (q (q (w 0x15a2290c61b0a41 0x187428d45698c36 0x159e30e85668a37 0x15522b6c61d0ad9) (w 0x185c2d345558c2e 0x630080008b4f 0x15ca0bdc60102f5 0x178c29145738c02)) (q (w 0x16de2f185b68a47 0x15622a5c5950a95 0x16542c745598b2a 0x15462ca85508b1f) (w 0xc322cac75f042d 0x12a439d430d895a 0x16f609686f88b73 0x10f22dfc1530f8d))) (q (q (w 0x15c40f545c182a6 0x5c0ad457182a6 0x15c22e1c1f90f22 0x15c625487190d7e) (w 0x14c42fb87c503d5 0x112c269862d0c4e 0x8222f1c4a502a6 0x1cca2f7c257017a)) (q (w 0x162410446018942 0xb9230ac6370c1f 0x13821f6c3ed07ee 0x125c30bc45b0336) (w 0x1b5c1b8837705f2 0x9340fb42f98786 0x132e24c84cb0f22 0xa1230dc27b0425)))) (q (q (q (w 0x13143a484fd035e 0x187e163851c8c3b 0x18961c0837f069a 0x1aea30bc61709b9) (w 0x63c41e46318a5e 0xabc15584fd09fe 0x10e236bc40304ee 0x121c2bc86f98bf2)) (q (w 0x54c25485e303d6 0x72c40347338896 0x1cee15882ab0392 0x20fc0e4826d055d) (w 0x122c399475f8e76 0x4cc3b645e38bc6 0x1f1e053838c8e67 0x7d2403c2290535))) (q (q (w 0x1fac0ee883d8042 0x1f4c0d381830fd7 0x1f4e40582b10556 0x1674306833508e9) (w 0x212e0e2844b0536 0x1b1c21c848709a1 0x1d32426c4a10d7e 0xb6a1a4c349068e)) (q (w 0xadc02a884f866a 0x199a429c6a510a3 0x1e841af485590a2 0x15f416d485781fa) (w 0x7f40a6843a8afb 0xd7c1ae807f091a 0x66422d435f894e 0x1bf435f835e90b3)))))) (q (q (q (q (q (w 0x216e17e885886bf 0x139427081930e11 0x21761c984b48e13 0x1f4a42fc4c509f9) (w 0x6640ad47d3848a 0x12640fa81f70042 0x7da430c4e509c2 0x60a0eec1dd0fd6)) (q (w 0x1c923f5c1cb0392 0xccc16e472587a6 0x125c1c64863865e 0x1064389847490cb) (w 0x3ec10181748e27 0x11cc274841690cf 0x21a63f5864089d3 0x219e2b2854910cd))) (q (q (w 0x13a62f8861309d1 0xb406180010a79 0x3ec0ba80890106 0x30e2b2854901fa) (w 0x22404180b1050d 0x3da058c0fd01f6 0xa1a29ec0a90106 0x14f405880490086)) (q (w 0x14f60ec82088163 0x9bc109486b8152 0x76c437c0e110db 0x10ce219849290e3) (w 0x124e1d483d30829 0x21ce26f82fd08b5 0x217a43ac4c909c1 0x21de283840304ee)))) (q (q (q (w 0xb02000c0010a71 0xbf42704539804a 0x21ee050837090f3 0xb6c0bb843508e9) (w 0x1c5243ec055066a 0x104c22f84c1075e 0x21fe39284f309de 0x220602a82b705b5)) (q (w 0xa9a441c50710bd 0xccc20c488584de 0x22260708674910f 0x1802445c0ad0411) (w 0x162c11c488d8972 0x9940bd85928b17 0x10041c7417b843a 0x223e283870a8b27))) (q (q (w 0x10f2058c0b105b9 0x76c0fb48918022 0x38c06d80089127 0x225e3c184d0912b) (w 0x24a44cc45705d2 0x22407e40018002 0x91433640938092 0x227624782089137)) (q (w 0xee2448c1551121 0x15cc28e85df0106 0x1264270489f8b76 0x8a414a48a183f6) (w 0x229622484dc9147 0xb623c1c78309a5 0x1e400048a78656 0x22ae01280089153))))) (q (q (q (q (w 0x5da3d3c0430f4d 0x22456c1550092 0x15840bb48af8142 0x93c27748b181fa) (w 0x22d60a6843c9167 0xba617482ed0a4d 0x6d60da81bb0add 0xbb620b874305b5)) (q (w 0x1cf614c873d02e9 0xd723a1c7450831 0x11fc2784347868e 0xa64387847f89e6) (w 0x824245870c89e3 0x1eda279c6c50dbe 0x16c416d40ad815a 0x1e9c164470f8a8a))) (q (q (w 0x17c42dd85490b4e 0x1d0c2be8419056a 0xf4e1e983db00aa 0xdc41b982f70581) (w 0x1d1600280990b4f 0x215a377c6ef0ecd 0x534206875700fe 0x14642d881731102)) (q (w 0x29c0ae80fb0a8a 0xadc0ed86b50422 0x1e3c2cd88a2881b 0x36c07d80090a86) (w 0x56a071c0a701c6 0x5ca3b3c7650f1e 0x1b223d3c0fd0ac2 0x1ca41b946c98972)))) (q (q (q (w 0x1dc414a472986e2 0x16a62d482c88ee3 0x172c451c5b10b8d 0x22e625784ec916f) (w 0xdbc1b983a70ef1 0xdc23bcc34f0726 0x1f1a45dc34f0726 0x140c38547c78586)) (q (w 0x15142d88780917b 0xe2c16180a701f6 0x22fe1a783930712 0x5d42b0c56101f5) (w 0x84435a815d014e 0x57410a48c183b6 0x230412780e30e7a 0x38e34781c503b6))) (q (q (w 0x1dec10a48c3917e 0x1cf42cd815d0a86 0x30c2da477b8532 0x30e0e283351102) (w 0x152414c811301f5 0x220417685b50b42 0x30c19a81c5056e 0x30e33280551186)) (q (w 0x44e3bc82b305d9 0x38e0718779866a 0x15407187790d2d 0xadc19a82ec81c7) (w 0x30c1e7805501c6 0x38e281885e8187 0x184c352844b08e9 0x1de6127886701c6)))))))) (q (q (q (q (q (q (q (w 0x1d443a0860d10f9 0x1a9a3a8c59b0b3a 0x1d4414c82590ef2 0xa623bcc335038a) (w 0x1d442da886790ce 0x1de419a81c51102 0x30c02a8665117e 0x17c42d088668ea3)) (q (w 0x44a3bcc1c5082e 0xbb2089c335079e 0x1de40898697056e 0x1543a883cf066a) (w 0xc541a040c38186 0x1f340d7823c8227 0x18609f880300c2 0x8a444d83b10d91))) (q (q (w 0x230420681b30552 0x1bea206c055094e 0x3f42a086fd0d7e 0x1d94449814d00fe) (w 0x90c0c146c9894e 0x103413682670d92 0x15f2206c055056e 0x22fc39a83b1056e)) (q (w 0xa2c378833500aa 0x9c441888088afb 0x1bee34786a703b6 0xe9c1d886f50d25) (w 0x1b2442885ad06be 0x9ac23384fe8e6b 0x1cd43a8c243047a 0x1bec02a82b70cde)))) (q (q (q (w 0x12643e881828df7 0x13fc27e82a908ce 0x2b442947358ea2 0xe9c1d886f50cfa) (w 0x29c1618390815b 0x7dc07d82d7093e 0xd7c03f85410b5a 0x2b43bcc2b710ae)) (q (w 0x1540ee873504ee 0x15f442e86fb0cce 0x30c2be87510186 0x15445f40ad8cde) (w 0x1bee35984168afb 0xf4c365473581fa 0x1a4a1e9c4a10972 0xadc3bc86c90762))) (q (q (w 0xf6c2a480b08d93 0xcd442982ed0b6a 0x1de41d483b1075e 0x1543648055056e) (w 0x198c0ed881e8163 0xec419a83d28d93 0x1b241e9c89b0896 0x15f433380b1053e)) (q (w 0x15f606180ad0a1e 0x7da364c85d0ccd 0xe9c3bc4751893e 0x2c602a80b110c2) (w 0x2c420683d30cc5 0x2b42be885d0d92 0x1bec07d40ad8186 0x30e167838c8163))))) (q (q (q (q (w 0xbc00043d381be 0x152407d80fd00f2 0x1d1c15b82bb0be2 0x79419a82ed082e) (w 0x137a017c3cf00aa 0x2b2206c49910b6 0x112c293402f805e 0x18ea056c4a70762)) (q (w 0xa8c00f801900ee 0xbdc0fe82c10226 0x22bc1b988bb1156 0xd3c1c98745059e) (w 0x22bc06f865e8547 0xbdc1d283cc8afb 0xe342be83731176 0xe4c3a282a30712))) (q (q (w 0x16b2151c50f069e 0x19b442a82b7015a 0x1e6428782a30cce 0x4c409481230816) (w 0x18432242a3805e 0x184324457d8cee 0x197a324c65f0dae 0x54443f46c98252)) (q (w 0x1f2c0bb840f02be 0x15941af86df0bd6 0x16d42d685ab0b62 0xcd402a82b71102) (w 0x6cc434824f095e 0x226c15882ab03ba 0xadc44085ad015a 0x19243648871066a)))) (q (q (q (w 0xa8c42e87990afa 0xbc09181290262 0xa8e25784f2805f 0xa6a279c4bb09a1) (w 0x15f611a84530c46 0xa62151c2590545 0x188e12c82a30b2e 0x192620a86ff06c1)) (q (w 0x22f2364c83d03ed 0xd5c00446d790f2 0x1f4641387668ef3 0x1f4426f81990ec9) (w 0x140c3e8c4c5104e 0xbe01786689007 0xe22296c3b10a59 0xaf435e481f8586))) (q (q (w 0x1bf4250845788ae 0x4c03946bd8d8e 0x8cc269401380ea 0xf041dd82e480e7) (w 0x20c61cc84b4904f 0x12d241ec50d0969 0xbfc02d48518a12 0x1bc03a81910036)) (q (w 0x112c25c862e8037 0x1d60ed821480b7 0x11ca0c8c39f1079 0xe7c42842ff8c1a) (w 0x214e28584b48c5f 0xe0242ac50f0969 0x1c9a2e8c4150ba2 0x141c3d6485782d2)))))) (q (q (q (q (q (w 0x219e02c810a90b7 0x21e606a87270719 0x15c09d80cb0211 0x11cc3c2841880af) (w 0x1066012815a8197 0x21f608280350215 0x9408582a503f9 0x1e440ad42a58032)) (q (w 0x1c52449c1f910ff 0x13bc18584610982 0x1b0436f837d08fe 0x22be225881a9137) (w 0x22fe09683d9082d 0x1df213ec27d0f85 0x119c27d477d894e 0x230e36083809183))) (q (q (w 0xe320d6c1af0359 0x20d435a48c5869e 0x1224461483583b6 0x12b420b85bd0bca) (w 0x119c42088089187 0x143c42e484182ca 0x2ac0598286918f 0x16ec16e86251193)) (q (w 0xb1418683129197 0xc3636f86c108be 0x1dba0f9c1f308dd 0x9ec27f84fd035a) (w 0x9ee1c987ae835b 0xc4e3b282670e2d 0xd8a38bc5ab05b1 0x5143af47af8c32)))) (q (q (q (w 0x149629283628ebf 0x3da466c0b50705 0x178a2bdc57b0a8e 0x8c1b848cf8466) (w 0x77c45548d186de 0x14ba455c1fd03ee 0x1b72469c3d704b2 0x13fa1cac34f072a)) (q (w 0x88c08748d587ee 0x183e30785da8447 0x235e14184670f59 0x143426282830fcd) (w 0xe2c18e838c8507 0x23661e388ba863b 0xdca445c1d11115 0x10ea46dc37105ee))) (q (q (w 0x14ca46ec5790bf2 0x70c14c48df8596 0x238e25c870c91c3 0xe2a445c2631115) (w 0xd3c1c98389007e 0xb2c1a787e2807f 0xdbc24b84dc91cb 0x1dca17ac2f105ea)) (q (w 0x9641044773846a 0x8a40e2829291cf 0x23ae0e2847291d3 0x3e2476c0a70411) (w 0xd541c547a18f42 0x23c6127829291df 0x12d2479c5030969 0xe9c45248f5873a))))) (q (q (q (q (w 0x11141c648a5886e 0x141436c48f7893e 0x27c0fc46d98786 0x64011810691f3) (w 0x23f6170840891f7 0x58a47fc4f50811 0xb3c3bc49018aaa 0x11aa3bcc38f0716)) (q (w 0x98438a41a98352 0x4b431e490384be 0x11dc1044905826a 0x234143447d88fa) (w 0x8940874907810a 0x12c436a8208821f 0x89636086c5016a 0x13740cd821f0305))) (q (q (w 0xcd43a1419b89c2 0x1d0e1ce880c89bb 0x7e2383c7070701 0xe5c4284909893e) (w 0x12e41eb84ea9217 0x1b6e1d886da921b 0x221a391c2290e45 0x1c743be4887875e)) (q (w 0xee617583b8921f 0xbd2488c1430561 0x12c42f742f585e6 0x170625485c08bdf) (w 0x1af2265c4c50995 0x131436b46bd876a 0x233625888cc8daf 0xba2293c4a70a4d)))) (q (q (q (w 0x8c15242e9894e 0xa96288875e8047 0x1e0a2dfc4a90b7d 0x128444c475f8942) (w 0x15f60df857c8f07 0x1c1a186c3e50619 0xf5c4614707895a 0x1d161a987449133)) (q (w 0x243236bc5030dad 0xbac17448c3895a 0x9fe13f884085d3 0xc323c1c2eb0f05) (w 0x1ec3f2430d865a 0xea41d782dc8fcb 0x1d2e02a874a9083 0x7ba346c8890d19))) (q (q (w 0x1d6c1ae488982b2 0x1d223adc345056e 0x241c420490d8a0a 0x244e255877d06c6) (w 0x237625488dd03dd 0xfa248ac0b501f1 0x10da1f4c56d0bc2 0x123423d82b5089a)) (q (w 0xe461aa83908bc3 0x23a48bc1a108c5 0x219a047c5170a6e 0x25408248678136) (w 0x21fc47c49198192 0xf64355487f813e 0xf5c33f491b87ba 0x18ea48dc91b0cf2))))))) (q (q (q (q (q (q (w 0x1d22095c65f0256 0x68423947498a06 0x1afc2df491d833e 0x248628a88f4923f) (w 0xe023eac7d508fd 0x1c521f0c0af07c2 0xa4a491c3df07ca 0x3ea492c62d0b42)) (q (w 0x1052493c0af024e 0x101a494c41705d6 0x12143cf4407874a 0xe4c1ce8656890b) (w 0x1214096876a8f3f 0x9741ee84ef08f2 0x45401581168ed7 0xee40428907021a))) (q (q (w 0xb742b4854b0bba 0x105420b8929060e 0x167c2f685970a9a 0x13bc260876b052a) (w 0x11fc09686b70e4a 0x1da2015c3dd04ba 0x974242812d02a6 0xae015847707ba)) (q (w 0xac31b85a10529 0x1a4a015c12d04ba 0x20f2086c6950e92 0xcd43ea4115872e) (w 0xc1e19a8472822f 0xa5414d82510369 0xcac16282d4836b 0x11941d282e485ab)))) (q (q (q (w 0xbf4283885b10be 0xcae122888f0dea 0x10741dcc36b0795 0x12d41d282b103fa) (w 0x1bd417e85070e92 0xcac13581990326 0xee220ac245111e 0x91425a81fd0fea)) (q (w 0xbf423282e48773 0x1054122888f0dea 0x1bb403f81fc883b 0x196432a83d9094e) (w 0x2f420e83bd077e 0x194437a83a70962 0x914447819904e2 0xcac13582770c9a))) (q (q (w 0x3942208390883b 0x7d40fe81df000e 0x131428383b910ba 0x91444786f505fa) (w 0x105427b841d0cae 0x9c413582770332 0x77e122888f0656 0x3020fac15303dd)) (q (w 0x60412540c18a36 0x1e4047418182fa 0xf541e885ba8497 0xcae0a9852c85fb) (w 0x74425880b50411 0xee60b584468723 0x105616d877702ed 0x7dc455849f1019))))) (q (q (q (q (w 0x3e220ec09f10fa 0x114c38a44778a92 0x13de02a881288a7 0x188a283c0b90701) (w 0x152e1eb8133016a 0xe2a2a6c1db10fd 0x1c0c14945698e4e 0x188e09982988bbb)) (q (w 0x195625d83ad09a1 0x181232cc05502ed 0x79c14d436586ca 0x1bb6291855683cf) (w 0x104a37ac2c30f01 0xdba381c33507ae 0x113438a4727879a 0x1ea4493444f889e))) (q (q (w 0x1b5430a47698532 0x238c3b5c52f0c2b 0x1ea62568259016a 0x1dfe268877f0ef9) (w 0x1c640a984a903d5 0x18023eac2930b32 0x4445447f5924a 0xadc1d683469027)) (q (w 0x5440dd8176868f 0x2ac04180f88377 0x55415f843a911f 0x113417484749153) (w 0x24ae02a82da85d3 0x24b62b581610a39 0x134625d83a309a1 0x24be25e822f09a5)))) (q (q (q (w 0xa4a498c4610ad5 0x11d2499c235037e 0x94c2b7493585d6 0x64085493784b6) (w 0x2f436a85ee9273 0x238236ac3d90bdf 0x5442b748e1826a 0x11ca49ec5b71277)) (q (w 0xeda182c30f060a 0x58a187c5730bbe 0xede0b98177033e 0x21822b9c03102e5) (w 0x220a2efc2450a22 0x12f4269493f84ee 0x8e40bc8264897b 0x146c29185910b1a))) (q (q (w 0x99615e87a28473 0x7a22c6c2c505b9 0x222c8c23102ae 0x8b425e47a3812a) (w 0xae4162874c9283 0x2406480856a8573 0x193c32d81df0cb9 0x250e138821283bf)) (q (w 0x1a4e357882f0d25 0x22ce25b88b30425 0x99e133826d0305 0x112445a49458426) (w 0x5da272c4e51142 0x11ba007c00d001e 0xb72450c3030616 0x11fc277830b097e)))))) (q (q (q (q (q (w 0x130410e84ee916b 0x6f40db856a928f 0xed41d685ba9293 0xb742ac81629297) (w 0x80c1494559858a 0xa60148572929b 0xe0c016802702e5 0xbbc49a40278052)) (q (w 0x8a44784029861e 0xc141d1802885df 0xc3e13888828053 0xb5e163804505ad) (w 0x14f22b9c4671219 0x24fc345453d8172 0x302441c6710d06 0x6dc23a40c180f2))) (q (q (w 0x85a478c46f08c6 0x71423a493581ba 0x253e12a856e927f 0x24ea290c5210b15) (w 0x4f432f458b8a46 0x8ac118856e9277 0xf161e282e492a3 0x217c23384650336)) (q (w 0x243628284c5121a 0x192a4a9c2c70705 0x2fc4a949558f2e 0x4ee09d863a92a7) (w 0x112c21e49578cbe 0x77e0ef8652887b 0x1a22060c08d0181 0x55c0f546898d26)))) (q (q (q (w 0x1d82349c23102af 0x245e231891704aa 0x24a4464830305b9 0x3b404484170926) (w 0x1274108430387ae 0x9140d28310893b 0x20c0448286834b 0x24a623084ec8623)) (q (w 0xfbe1f783f905c9 0x11ca4acc83f0555 0xc0c1be47858f0a 0xd1429485ed0d76) (w 0x251413c4303895a 0x6521bec1db0f22 0xd8a294c1f70e9e 0x234c35d49458f42))) (q (q (w 0xb1438b495b87ae 0x147417e4717861a 0x25762d0861285fb 0x129c134871d0361) (w 0x1b5c22d88bc8363 0x1bfe37f87028e3b 0x129c3d7495f8efa 0x258618882dc8f5f)) (q (w 0x114a23bc4770bb5 0x18641ae445188a2 0x173424387be88a7 0x112c251835d08a6) (w 0x1efe4ae82988c33 0x258e18685ab05a9 0x229625388a506b9 0x12c44a982c70fd9))))) (q (q (q (q (w 0x1fb63f688cc92cb 0x66a387c70f01f5 0x13140718749035e 0x259e15b845281c7) (w 0x1d324b4c3bd0789 0x150407c496b858e 0x25be2d6878a92db 0x35e06b80dd0011)) (q (w 0x1c524b8c45f0e29 0x18624b9c3b5075a 0x11c09b4619856e 0x16c42f3884f082e) (w 0xa1c1b185cb0dfa 0x210415c8551120e 0x12ac1a283af0752 0x244a023c2c5066a))) (q (q (w 0x10ca143c78b058e 0x16dc23a835d0986 0xba4208840f0456 0x1bf425582990526) (w 0x1614362860d0b2e 0x1c5215cc1d10412 0xae4128825504ca 0x12ac38c86fd0d26)) (q (w 0x245c237426583a2 0xaf429385810c12 0x210443182dd089a 0x183c35d42b98c0a) (w 0xbf644382fc85d3 0x12ac38f848f03e1 0x10ce0e888e68823 0x1c0a128c251129d)))) (q (q (q (w 0x1b042f385c9008e 0x11ba023c5c50dfa 0xa1a261c30d0c0e 0x174c2eb86fd0b62) (w 0x11d2143c2b7068a 0x1afc452428f851e 0x25a40cd45278dfa 0x131442f84650ae6)) (q (w 0x133434a8691021a 0x15cc1de819a821b 0x66e262885f121a 0x101620284650e91) (w 0x1c6a2a8c5d90701 0x15ce2558153056e 0x19aa2e4c1d1068a 0x17242ecc9550322))) (q (q (w 0x2e402345c983ca 0xa1c4a983811226 0xadc19a86e512c6 0x17241eb84ad068a) (w 0x157e2af8176808f 0x62e0c589470475 0x11a419083250241 0x20b431c84148477)) (q (w 0x54c15b82a50e96 0x194442a83590742 0x179c381441586f2 0x244c48386fd1082) (w 0x258c1438759058e 0xa1e15b8345066a 0x11c20a81910cd6 0x181602988148b93))))))))) (q (q (q (q (q (q (q (q (w 0x2442307c3371039 0x183c459864110d2 0x8a426f84990992 0x54c2e084110892) (w 0x171436f85cf0a62 0xd8c2e585f90b62 0xe0405384ab056e 0xadc1b185c50d82)) (q (w 0xf5c25684ab068a 0xd1437f83608c1f 0x191c0a1873a8c73 0x16c40f882290c0a) (w 0x173c2e5848f0a62 0xadc0a983630e3e 0x172430781910d22 0x11c20a84ab068a))) (q (q (w 0x17042c7818a808f 0x17e418688410822 0x172c31c85310dbe 0x1fa40a985cf0b8a) (w 0x1a6c1eb8287056e 0x12b402386530322 0x11e25584cd068a 0x11241d3890f0b81)) (q (w 0x50e15b870b0dd2 0x91c41f826b1181 0x19bc0a184c50317 0x123c2b94143868a) (w 0x12ac15b81530e3e 0x11c0a141f1868a 0xd144af40478cca 0x7f420681f68287)))) (q (q (q (w 0x6c20d2c661034a 0x50c34341b1856e 0x10361228660850f 0x108443041a5834a) (w 0xe84208c2450fa6 0x1056327837910aa 0x1a2c14383a70e11 0xac415581a70fa6)) (q (w 0x21540c88101081a 0x11c1ac81a5082a 0x4040fe8660834b 0x1c740c981990562) (w 0x77c0c588550e16 0x13340d284e7098a 0xb8c3ce4047808e 0xf2c0808193033a))) (q (q (w 0x1b5c27081b10e3a 0x40626283590e16 0x1992023c0470cc9 0x11e023818b8a1e) (w 0x1c22027c131009d 0x7240e584c910e6 0x21520c9c2ad0fd6 0x22c0f8419d8742)) (q (w 0x6c623b86ba834b 0xedc0bb85551291 0xabc11f87ea8393 0x4fe137813f0e76) (w 0x72e03f880b0f2d 0x72c21085df0f2d 0x1fe20e5c8550a1e 0x1a0405a80550f42))))) (q (q (q (q (w 0x104425a41df894e 0x6740e5850f03be 0x694075837906b2 0x172c2d8860483bf) (w 0xa9425383630c7e 0x12d40e58411056e 0x77c0ce83450a1e 0x3ac1bc8359034a)) (q (w 0x1c8c2df4047808e 0x11c332419d83d2 0x10c197889e808f 0x174420b88870926) (w 0x1524044834501f6 0x1aec36085e50bb6 0x1eba0d2c3d7095a 0x15dc07c41cb856e))) (q (q (w 0x2fc0b0855083bf 0xa1e233885a847f 0xa1a152c5e70825 0x91e41f824704d6) (w 0x1afc3be83a709c9 0x9ae15b84a70dfa 0x244a143c48503dd 0x16cc2e682d505ae)) (q (w 0x185a156c2b7068a 0x226c2cb42d59032 0xac39f825d0462 0x422015c3d7095a) (w 0x147c1b1432f819a 0x1d8215fc2bf115a 0x9540af85f50afe 0x16644a686ba86c7)))) (q (q (q (w 0x16e42ba87190d82 0x8fc291895103d6 0x54c0e284ab068a 0x8fe258836303a2) (w 0x584132855d0be9 0xf4415c8907017e 0xd14258823f07aa 0x714042808d099a)) (q (w 0xbfc2eb4265808e 0x2104431838108be 0x22c1a289070182 0x3061d483d7095a) (w 0xae62ae85d3004d 0x18d42b285d5004d 0x11844b840278c6e 0x8ac243802709d6))) (q (q (w 0x1afc2b8843b0462 0xea401580c10572 0x7141a2835b075e 0x12ac2568153047e) (w 0x9e046808507ae 0x15242f3809305f9 0x173c37e80b30156 0xae1a283610f4a)) (q (w 0x5bc02e806b0531 0x1b1428c81a30b2e 0x11840af87630b0a 0x148c28e89510a6a) (w 0x3ea02ec259038a 0x58c0b7406b8086 0x96c2ab89370312 0x3bc14c829b0a46)))))) (q (q (q (q (q (w 0x6942cf85630166 0xc0c2a580830112 0x11c0e284cd0266 0x15439a409387ae) (w 0x1bb40b140c18266 0x17d40bb891d008a 0x99415685630c22 0xcd4042808d02a6)) (q (w 0x1eb20b1c047038a 0x112422e88bd05de 0x58e0b181f082df 0x7c20d1c1330d61) (w 0x50a0b1c1630bb2 0x11c0f8866b004e 0x25540f8402782c6 0x1fc2013c0270322))) (q (q (w 0x58e196830d08be 0x24fa0dcc1b912a1 0x168430688eb02de 0x140c0e285cf0b96) (w 0x7c625387f882df 0x5be023833502de 0xba42e9848f0a4d 0x12c415b83450d76)) (q (w 0x9e01386608457 0x3c118c777109d 0x24dc45a400d801a 0x148c1bd88c90662) (w 0x22042e381bb111e 0xd1402a82bf128a 0xb5c25384ad038a 0x3b435d423f856e)))) (q (q (q (w 0x1b04308829b0052 0x16d42d585b30b42 0x129c0e288810eb6 0x1594007402980aa) (w 0xadc16d85b50496 0x96e380829a801f 0x68c060837b0f55 0x68e19a81c50266)) (q (w 0x1f2a132c4650da5 0x183449f42ad8aca 0x9642ee81ec8573 0x12c429e42bf83a2) (w 0xbf6257843285df 0xf8214ec29d0625 0x12a444442ff8696 0xc4e25388a88607))) (q (q (w 0xd1a1d4c4a50f75 0x128421e4347894e 0x1ce2528072875f 0x254a1f0c4a10f71) (w 0x4b444c440d8962 0x8ee232823a882b 0x22ca210c4a70e3d 0x129c22944338932)) (q (w 0x10462888410887b 0xba2229c32d0e2d 0xb1c2ac42e98962 0x1216256863088ef) (w 0x1f6210ec21d0471 0x12b44ad42398a1a 0x66e282819a8927 0x22c2015c02b0c91))))) (q (q (q (q (w 0x200c33744ab80aa 0x129c01544c9804e 0x19ac3258133068a 0x131402384e1074e) (w 0x235c3a7402b8a06 0x1eac05780b50ce6 0x11c32582290266 0x13ae02a891489cb)) (q (w 0x19aa080c1030201 0x714281802b09ca 0x8344a2402b808e 0x434253805507f6) (w 0x140c1a282b70ca2 0x11f43fb41038816 0x1bf4362885f049e 0x6c42a0853f079e))) (q (q (w 0xd1402a80b509d6 0x8aa086c4b10a06 0xfec3268257017a 0x40c086819b079e) (w 0x140c26280470056 0x140c08082688057 0x129c15b862f11e6 0x19ec1e785ee8203)) (q (w 0x9043a788d70c3a 0x17e430286470202 0x172c2c486c10b62 0xadc3f485cf0b8a) (w 0xac317866302de 0x140c023828b068a 0xae01384c90cde 0x1fa2080c787082d)))) (q (q (q (w 0x8fa081c5410dfa 0x15242b286df0b62 0x1fa42e785c50b96 0x13aa086c047068a) (w 0x1d3c27141038206 0x29c13e84490866 0xe0432f83a7127e 0xf5c0a1873f066a)) (q (w 0x7140ed84ad068a 0x1b7c306866b008e 0x17142e585a10d82 0x192c1a287e90b9e) (w 0x192a0a1c663021a 0x4360a18191021a 0x1d320a1c44f0395 0x1e2c3cd8331009a))) (q (q (w 0x172c2d884a7056e 0x57c2c5416f8fd2 0x130439883130842 0x50a0cdc48b090e) (w 0xdec104848f03ae 0x1c3423083df02de 0xbbc206819b09da 0x162436086df0bf2)) (q (w 0x1fa42e785c50b96 0xd140e28163056e 0x4340238259095a 0x862015c0270056) (w 0xd94231410d8932 0x1b7c38c82868287 0x5be0a9855d0ab6 0x192c26681a50cdd))))))) (q (q (q (q (q (q (w 0x696099864a8337 0x66e053866b0336 0x9e2049c0930d29 0x11c145807f0336) (w 0xd6c2f887328337 0xcd407d870f0a92 0x4cc04980b500aa 0x1340474093808e)) (q (w 0x2fc19a81c5001e 0x1974328849300f2 0x66c0f280470126 0x24e01580270cd6) (w 0x179432f8335117d 0x19bc25683810d82 0x29c1a283791236 0x11c1458279019a))) (q (q (w 0xac013866b00fe 0x134125419b8126 0x3ac0e28335001e 0x96424280bf03ca) (w 0x19bc331804707ae 0x24c013819b0cd6 0x200c331400f8056 0x66e05a864a8127)) (q (w 0x15415b83350e1d 0x24c0cd864b0266 0x24e0078027008e 0x7f20cdc24103b9) (w 0x1d3c0c1870b0332 0x198c05e865e8333 0x584005808e8363 0x16240fc820502b6)))) (q (q (q (w 0xba42ed81cf03b2 0xf3c0d8824f0702 0x235c233861d09f6 0x198c258819902fa) (w 0x13141a287d10336 0x3ac0f280470516 0xac049807f0a06 0x5da005c00f004e)) (q (w 0x1bdc470400f8462 0x19aa047c1350676 0x20dc3ee400b8016 0x66c3c8815b0306) (w 0xde40ed875706fa 0x198c013802b00fe 0x160444e843c8127 0x137c13583a70892))) (q (q (w 0x15aa0adc2b709c2 0x8240dd815f03ae 0x6662c0855d040a 0xa20cdc04512c9) (w 0x664198826b0452 0xc4428e83df05ba 0xadc229819b090a 0x22404180b500aa)) (q (w 0x12c403f8345099a 0x102c325804704b2 0x24c33781910a1a 0x9c005802b0322) (w 0x93c3a7815a8053 0x131428687e70506 0x8a42cf82908127 0x49c493815b0a8e))))) (q (q (q (q (w 0x714049865f04ae 0x1fc1a280b500aa 0x12c426280470a1a 0x64440186630c96) (w 0x2c01580270052 0x9e2e181068017 0x60a014c44f086d 0xbf2015c74f10ea)) (q (w 0x1afc0ce4047814e 0x7ba049c1530e32 0x41e0ea80ab0af6 0x22c20adc719123d) (w 0x6660e2805502a6 0x13bc0cdc9291245 0x113424581d3051a 0x1b7c2c881ef03d2))) (q (q (w 0x15742ad871902b6 0x4cc0cc419d82ee 0x1a2c26287128363 0x15241eb860d0be2) (w 0x3f406082290a8a 0x71402a83350346 0x6720d1c1330362 0x7143568055095a)) (q (w 0x19620cec1530952 0x14341e180930aba 0x54c0e28199033a 0xf0c16a86d88127) (w 0x664091866b0736 0x199c04984c50a06 0x201c37940938016 0x68c04941998b3e)))) (q (q (q (w 0x43446880d68127 0x8a433884e1092e 0xa6414d824f04ba 0x3f40ae85470b3e) (w 0x35e02a81c50f92 0x10ac33882f507dd 0xf0c0918127085e 0x151c0cc868a821b)) (q (w 0x15408680fd01ae 0x7141cd850d0786 0x68c04986850d0e 0x12aa049c64b0016) (w 0x71411c86910266 0x1a04328868f02a6 0x105a049c00b0126 0xf4423b40d78f0a))) (q (q (w 0x11343da8781082e 0x56c28c85b10be2 0x15042a28549036e 0xcd40a980fd1162) (w 0x4fc32f410d80aa 0x1e64331850f0c76 0x43608681290262 0xf3c1eb83d91105)) (q (w 0x19c409f863e8333 0x66439a81290262 0x1a0c2878055066a 0x24e049810d0d02) (w 0x2c33382390cd5 0x91c37440938126 0x24e049864a821b 0xb9209fc02106ed)))))) (q (q (q (q (q (w 0xa620ccc3bf078e 0x67649b82950372 0x24da0d1c1a70305 0x69e14a829b037e) (w 0x18941a585e10b75 0xf5c18681b18702 0xbc416041b98d82 0x69c0bc8950837f)) (q (w 0x111a0bcc523033a 0xb0c22e824f093a 0xe041bf870704ea 0x7d20cec6c10dbe) (w 0x150438c81a78952 0x198404981d109d6 0x10c0bc40938c96 0x10e040808701e2))) (q (q (w 0xb6c16c82b512d5 0x5e60a983b681e3 0x16ec1ba833109ed 0xe0431283430696) (w 0x1ae059806a8397 0x744114815303d5 0x14341cd82f883a7 0x7760f3817683ab)) (q (w 0x15142a385190b3e 0x75433541e781f6 0x7ae049807f03d3 0x10c0f3c1c503cd) (w 0x4cc3d885470b3e 0x15940bc40438cca 0x154c0f7c4170be2 0x204043851b066a)))) (q (q (q (w 0x3b407780b307ae 0x154c0bc40438086 0x1543c082c70a36 0x24a0bcc5ab0ab6) (w 0x1ec2021c1eb0086 0x6cc27481f58a92 0x20fc4ac82a90246 0x93c287819d02ca)) (q (w 0x1b04256838104ea 0xcd433186df07ae 0xcd40f741f983d2 0x3b428d855307ae) (w 0x21c0fc80b301de 0x5e403f81e90102 0x204043807f03d2 0x2c33380930086))) (q (q (w 0x3be256872c8087 0x96417e88d30b06 0x25240bb417987ae 0x1474297825f02a6) (w 0x19920f4c2c70396 0x74a0f7c0b502f2 0x11ec2da81930a62 0x8941c081cb049e)) (q (w 0xf5c05a84ad0d82 0x48c02a84530a1e 0x1e020c9c1310c76 0x12b42ad85ab03d2) (w 0x15422983d7016a 0x72c3ca87b083a7 0x12b40e986c10326 0x15422983d7016a))))) (q (q (q (q (w 0x179435f81b88327 0x64c1d387030bce 0x21c03f80b5095a 0x24c0f581ef0102) (w 0x198400586670086 0x64e02a81e68087 0x6e62d0856503b9 0x17c43c0837b082d)) (q (w 0x7140c981b90b6a 0x64e02a83350266 0x105c0e5c1f50be1 0x10e021866e83a7) (w 0xf6402a83350161 0x2be32f80af0252 0x66408681930cc9 0x101403f81d50cd6))) (q (q (w 0x2c4057866a8163 0x24c03f81d50086 0x1984021c00b0cce 0x7c00c806e8127) (w 0x242058c2c1015f 0x24c2048c5170a6e 0xcc423a847308aa 0x141a086c5bb1292)) (q (w 0x440064193869a 0x46049864a801b 0x3405f80790121 0x96a006c1c502f2) (w 0x148a049c335038a 0xf9c33a4045808a 0x776133859483ab 0x1b520f3c49f0421)))) (q (q (q (w 0xa120f4c6c50d82 0xb620bfc17d02fe 0x216426f41eb8f6e 0xdac0fb81fd0932) (w 0x12d41228861078e 0x7d615985c083df 0x5560aa82bb0875 0x11a40b382cd088d)) (q (w 0x28e03d80a282cf 0x21820fcc067064d 0x1854077420d848a 0x2f613180bd0a5e) (w 0xdf2077c18f0399 0x213a0e6c09f019a 0x1c5210cc04d0576 0x6c2112c1b7037a))) (q (q (w 0xaa0d8c37f058a 0x172015c74f1046 0x105a026c177009a 0x24202ec0530abe) (w 0x14c435f81a702aa 0x2ec05b848b090e 0x10542de85f10bce 0x172048c4a9117e)) (q (w 0x17609a81c3066e 0x213c49f843502ed 0x16c428c8335038a 0x3ec2a280b78c1a) (w 0x21820aac0b50177 0xa6c3b68229074e 0x2dc099859d0bd6 0x443258055038a)))))))) (q (q (q (q (q (q (q (w 0x4d431d422b8cd6 0x8ae47a822a8463 0x5bc05f80b90099 0x2f40e8800d0faa) (w 0x198c0b1825902f2 0x12b42548153038a 0x152c331400d87ae 0x14e2026c64b038a)) (q (w 0x7dc24f880d11b6 0x2e604f839d03fa 0xddc24f841911f1 0x2e412484db0dd6) (w 0x2205cc39d013e 0x1d3c3aa878f0132 0x76c41a821102ca 0x55434a416f8022))) (q (q (w 0x197402a8155809a 0x694127816f009a 0x1540d28154809b 0x7143bd41558c96) (w 0x76c0d2864b00aa 0x140c008804d02aa 0x55604b8008809b 0xcbc0668059020a)) (q (w 0x2444ab865f00ae 0x54c02e863b001a 0xf5c25680eb073a 0x2c3378661066a) (w 0x19ac02680b90a06 0x1360c5800d8456 0x3400881ef0cc9 0x8e402688f5009a)))) (q (q (q (w 0x461f380bc801b 0x136260825f09dd 0x108202bc2b70159 0x54c15b88dd0922) (w 0x75c22884d280b3 0x2460af892c80bb 0x18b4276846d00e5 0xafc2ba85310dbe)) (q (w 0x12e425281d103da 0x49c3b44073895e 0x112c23840ad84ae 0x2f6257888a8173) (w 0xef426382e10c2d 0x5be4ae893e82bf 0x4be09781270c79 0x4bc33a81250c85))) (q (q (w 0x1ed40cf8176824b 0x19a2097c15300aa 0x126c22341798016 0x135c23c84d88317) (w 0xf6c22f847e83df 0xa5429d847c8457 0x248a11fc2590dde 0x55a120c235045a)) (q (w 0x62438a4157846e 0x62623a817105d6 0x6240de81c50a41 0x96425c87f48313) (w 0x125c2208388848b 0x7da123c4fd09fe 0x9260f282290e22 0x1834125c44b127d))))) (q (q (q (q (w 0x1264107884484b7 0x1dbc11087fa841f 0xabc155818f0306 0x85a110c27104fe) (w 0x83e4a18271041e 0x1a92131c07b01cd 0x12343f44267919e 0x714122426980b2)) (q (w 0x9d646d82c084d7 0xc1a13ec3cf103d 0x15c15242838f7e 0x9a2143c3350762) (w 0x5b416d42698116 0x112c2d6860908ea 0xadc19a80570a5a 0xa46240843882db))) (q (q (w 0x1be214dc3ab09e5 0x1f1418142a5890e 0x56425487190d7e 0x180437380b882b3) (w 0x8d412842ab838a 0x15c2f341b5836a 0x1d0444042518eda 0xabe19a84170bd2)) (q (w 0xdca15fc3b508ad 0x8f40fb42d58726 0xde401742db83b6 0x14ac15285ca85d3) (w 0xfec07342a586c2 0x6b60ed85a3035a 0x1dfa081c3450205 0x15c4b742eb8946)))) (q (q (q (w 0xe743934057866a 0x3ec40980fc85e3 0x121c23c896685eb 0xf440442f98912) (w 0x7da17ec1db105e 0xe44000430d813e 0x14e41b942ef85de 0xcbe0fe831391b6)) (q (w 0x41a1a5c1350f79 0x1d0a083c08102a6 0x5da13ac39d04ea 0xb141c241778ac2) (w 0x9409f435b87aa 0xcdc37b834a827f 0x5c414813e8697 0xd3c16a4017813a))) (q (q (w 0x36406f800886c3 0x9401082d481b3 0x15843da4021869e 0xb2c3f1402580aa) (w 0xb56413813e81bf 0xd961a9809906e1 0x23441b984271271 0x1f418988f886d7)) (q (w 0x109c082887d0012 0x109c1bb407d86e2 0x1e4447c887d0832 0x1f424f83530012) (w 0x5c484836a80fb 0x3241c6401780fa 0xb7c17183cc80fb 0xe9c38883708193)))))) (q (q (q (q (q (w 0xe8c0c4435386b2 0x183431b83e111c6 0x16142c486c70a32 0x112c25c82050b02) (w 0x117c2308245045a 0x12bc12c81c500b6 0x1ae437083e08313 0x1424132436b8972)) (q (w 0x10dc24682ea84cb 0x12e41f086270bee 0xbe417543758942 0x1ff2175c44b068a) (w 0x8d44b942f983c6 0x16c122845f045a 0xdee2578259038a 0x1de21c0c0d30ef1))) (q (q (w 0xb0c0f540d981b2 0xe4c13d8389014e 0x1f1c3a34385869e 0xcd41c283cf03a6) (w 0x221c2c34f00aa 0x24fa1c8c38d059e 0xcec37d43bd8b5e 0x252a027c131009e)) (q (w 0x75c048433b8c3e 0xf6e47b8216879b 0x1ada1f7c26f10da 0xf82202c4ad0ed6) (w 0x6f423a43e18972 0x10860e3881a882b 0x22e2219c6d30a65 0x33c477443584b2)))) (q (q (q (w 0xd3c1c4443b8732 0xbd4495443d8726 0xf22035c05500d6 0xbcc08982e3087a) (w 0xf7409484168227 0xbd616f88fc85e7 0x8521e4c3e706d5 0x210a06dc1e301b6)) (q (w 0x1ec00443e7813a 0x22ec224c03f04f6 0x11361a7839311a2 0x114635f86c70ebd) (w 0x14920d7c1af08d5 0x1afc37e82b70896 0x684196871488ab 0x7143e5892b08e2))) (q (q (w 0x9ce067827288af 0x63e10f818f0345 0x20820d1c4a10535 0x186c13c40d181a2) (w 0x211a13cc1db0f22 0x5d63a58175038a 0x18e031833d00e1 0x902038c0710295)) (q (w 0x92c30084610f06 0xa040e6414b8972 0x20c044851c839b 0x61c269424b9296) (w 0x20c20c3c2350526 0xff421d42818a1e 0x64e25881928537 0x1321fec4a5125d))))) (q (q (q (q (w 0xd5c03e404d895e 0x9961fb826480fb 0x421abc4a30ca9 0x12940ab4011895a) (w 0xffe1ff843282af 0x9d2089c3170225 0x4d41a54275813e 0x676256819c8697)) (q (w 0x2092152c4a30549 0xe8c26a443382fa 0x27c00b43a38976 0x12404480f8802f) (w 0x8040c380908877 0x61e0ec81d70916 0x8120ebc37b07c1 0x61e12c8209030e))) (q (q (w 0x80609981cb0e65 0x1c821bdc3bd1101 0x221dec059091e 0x109c226446382d2) (w 0x15fc102441f883e 0x123c3c944678f96 0x54c13480590b9e 0x78c3e1408b8116)) (q (w 0x9a61b1895083c7 0x1d9207fc0ff0441 0x127c43f4363847a 0x3fc429427584ea) (w 0xd5a07fc9430a16 0x16942e6856d0c56 0xb41a482c90fd2 0x22b42e38331065a)))) (q (q (q (w 0x182423a87cb01f2 0x7142a0855d0b5a 0xadc25384550896 0x12f422b402d80aa) (w 0xadc253844b057e 0x18a435f86090b66 0x17ec2e683470bf2 0xb2618885a8857f)) (q (w 0x8b412989250979 0x8b44b9835c84a7 0x10dc2fd82bf0b9a 0x68422383490862) (w 0x574161803108ba 0x1f2c0dd85c70172 0x15742d68609115a 0x1540e2844b0942))) (q (q (w 0xafe16288a68343 0xd261a784490b4d 0xd0c16188b70ef9 0x2012218c38b071e) (w 0xf640e9426d84da 0x1b040d844378252 0x7641e644578d7e 0xf360ed88f883b3)) (q (w 0x48c128c3b104a1 0x11ae3d1889288d3 0x2f605e85830d71 0xe9c26781f506ed) (w 0x11b63cb866683eb 0x221fec3fd0e29 0x199a238c365027e 0x49c39e44738762))))))) (q (q (q (q (q (q (w 0xf5c027412780aa 0x57e286815e809f 0x21c0ac85ad109d 0xbaa0acc04b0576) (w 0xd0c1c442eb8762 0xa1c30c82c3079e 0x1aa02bc3b100ae 0x24fc2a2860b0e82)) (q (w 0xbc0998335016e 0x1ae0f280550896 0x21340ad807f03e9 0x1e020fac1530d7e) (w 0x16b43da81c90062 0x7260a980550aba 0xa1e23282cb07fd 0x19b21afc3a706bd))) (q (q (w 0x169a1c4c00b05d6 0xd820aac34f02aa 0x30c0aa88fb013a 0x10f20aac34f073a) (w 0x189c1e787410dea 0x112c19a83e10d96 0x23c21b0c4b90942 0x18342ff88cb095a)) (q (w 0x17942f5856d0d82 0xcd43a38417058a 0x7cc46143ff80aa 0x12d400b864a83e7) (w 0x1f64289866488ef 0x121633088cf08f7 0x18ac3af447788ee 0x12262e585cd0bf2)))) (q (q (q (w 0x534114872f0cdd 0x76c333875703ee 0x22245c66110a2 0x26c04a80c71042) (w 0x122c325809583b6 0x198c23b88cf0cc2 0x20e2063c7ff0cca 0x1afc22a83af00fe)) (q (w 0x192a22ac2b7094e 0x31e0638477873e 0x112c15b84890fd1 0x1a5c397869e8913) (w 0x15422a896c8917 0x1d2c3d344558d2e 0x1d940918145029a 0x144c14e823d0562))) (q (q (w 0x6ac10a815d0cca 0x1fc0ed82630d6a 0x1992003c0eb000e 0x8f422a414590da) (w 0x29c03d80a50f1e 0x3ac0038837028a 0x1fc33181db018e 0x5163e78664800f)) (q (w 0x8f20d6c5090359 0xdf424580e7106e 0x8a40028003035a 0x7dc4498791029a) (w 0x3ac0a280070eae 0x1633181db018e 0x574316856502e9 0x39c446882b00c6))))) (q (q (q (q (w 0xc01082d503ce 0x65400e82290866 0x224c18985c306fa 0x76c266875703ee) (w 0xe6c3ff88510e8a 0x1623d8004800f 0x3743ed87df0ecd 0x860ed88351042)) (q (w 0x2405080070cdd 0xe6c3a288510042 0x1e14580eb099a 0x1afc33382b7075d) (w 0x8440ae81710aba 0x13343ab8195029a 0x860e2828b03b6 0x19a433383450911))) (q (q (w 0xe3c222807481bb 0x49a073c3f501c2 0xb4353867704ba 0x1f6c3f04127838a) (w 0x39c093815d0422 0x133406e8379072e 0x8403f828b03b6 0x8a40638005000e)) (q (w 0x372073c6630f1e 0x1e3c11480e71216 0x14003802100fe 0xb206ec0c70cc6) (w 0x157437e866703e2 0x1ec10a815d0f96 0x8403f80dd014a 0x3ac00281c5000e)))) (q (q (q (w 0x1633181db018e 0x22c3334007890a 0x1433080070043 0x5e43334005818e) (w 0x143368115000f 0x1ee0458696805b 0x1433682390059 0xb6188858c800b)) (q (w 0xb6c27f811904c5 0x9fc40482210886 0x20bc28582fd04e2 0x22541c840a583b6) (w 0x198c06a8154818f 0x225417c80c681bb 0x3c615f80f081cf 0x2dc274859d0c45))) (q (q (w 0x4cc19a80550372 0xf3c3a34115838a 0x4661c6838b0586 0x29c0e9827d03d5) (w 0x99a093c0550232 0x1f0a03dc07b0116 0x51606a839907b6 0x1f603e844501b5)) (q (w 0x31e06388570011 0x87c22d83cb09c5 0xa243ed851505ea 0x20c410982a109ea) (w 0x21941c7849f06aa 0x20040b28445071a 0x138a06dc07d018e 0x1f6c1d2845b0302)))))) (q (q (q (q (q (w 0xa2428a82f50812 0xb2c41882a109ea 0x85c2b4849903c2 0x36c03a821510f2) (w 0x37403e80c71002 0x1d608880050cc6 0x4b41ee87010e7d 0x194c32e81c501b7)) (q (w 0x15c32d885511e6 0xe9447f4155866a 0x39c22288d1042e 0x217413d838d063a) (w 0x55433340e7869e 0x14331807501ce 0xe6432540758222 0x354325407580ea))) (q (q (w 0x9e203ac66300ea 0x35404a81ab05b6 0x11a433e40958c96 0x255a0aac855027a) (w 0x54c15b800f00a6 0x15a20b2c675038a 0x5c606a83991076 0x5940b8811b0289)) (q (w 0x199c063880102aa 0xe6406a80dd00fa 0x198c03a80950cc2 0x3841f740758c96) (w 0x1c6423681a680fb 0x54c02a81730aba 0x19840e7821702ba 0xe4c438886f04de)))) (q (q (q (w 0x31e1c98666812b 0xaba06ac50b041d 0xaa06ec12907ba 0xd8c2d6824306be) (w 0x24ac33086890de2 0xadc19a808b04a2 0x5f4145812901ba 0x198c03a80c703ba)) (q (w 0x198c03a80950cbe 0x25602b86ae8057 0x25406e80570cf9 0x25642a807d01aa) (w 0x128425c84730d95 0x1a9419a83dd0896 0x39c04a86770d4e 0x354015807d10aa))) (q (q (w 0xae03a80050cc6 0x1f608880e70ccd 0x3f204ac0e70ced 0x2dc3308545022a) (w 0x1a5c353802f0266 0x1e6408c40d580aa 0xcd402a80d5069e 0x145206ac8f306f2)) (q (w 0x37642e827b0806 0x1ec073c02f0cc1 0x25406a837901ba 0xd0c3f4407b80fa) (w 0x9e437e87fd00fe 0x220433085ad03b6 0x198c03d83350116 0xae0158075000a))))) (q (q (q (q (w 0xde403dc08b01cd 0xac1c9866700ea 0x4cc0e281768057 0xd3c093407d80aa) (w 0x1a5c09480958726 0x29c0a9807d0d1a 0x1d41748661066a 0x1d41bc807b0056)) (q (w 0x1e3c136823c80f7 0xf740e9407d83b6 0x1a9206ac3350252 0xcd40458129012a) (w 0x35435340958cfa 0xe1c187808b0cee 0x3840538855118e 0x67c018890081ab))) (q (q (w 0x1540f5802502ee 0x29c018c153066a 0x2542f1822f046e 0x198403a80e101aa) (w 0xac44a807b00fa 0xe4c0fa40dd8cc6 0x4a404581c90cee 0x112c2f1822f01ba)) (q (w 0x1f433080d5012a 0xac070889500f6 0x3c2015c0750cc6 0x158c36385b30346) (w 0x148c2ab83b70aba 0x19a402a80ab0166 0x112c0ac83350056 0xac334407582a6)))) (q (q (q (w 0x3c436181b080f7 0x10e40d180810902 0x1b1c426815b081e 0x54c0e480310d7e) (w 0x56402a83350952 0x178c11782370896 0x19b2018c07500f6 0x19a407581e50086)) (q (w 0x19a2018c02b0062 0x1ee3338075801a 0x1ec33288cf0cd9 0x5e4336407b8056) (w 0x1ec055c32b012b 0x12341de407b8056 0x117c337405980b2 0xecc1d581b70e2a))) (q (q (w 0x1824209847508de 0xe7442981f50bce 0x8bc11b844b066a 0x117c26140b38bc6) (w 0x15bc1d983ab0b6e 0x12b425c87c10d96 0x6cc08040d5866a 0x9c411082a90246)) (q (w 0x2cc06a865d0a16 0x178c1148237045e 0xf6433384a90896 0x19b419a80ab0cd2) (w 0x19fc48d80d48167 0x178c4298237045e 0x193433e839d0896 0x214c33740dd8952)))))))))) (q (q (w 0x39e325839d01c3 0x39c06ac3d701a9 0x112c2f18237045e 0x118c10b40e78952) (w 0x33409e81e31002 0x9bc073865b073a 0x19a400680b301ba 0x24d2055c0ab0cce)) (q (w 0xc405540b384de 0xc603d86630056 0x17cc2ea82190361 0x1adc0ce86350b56) (w 0x20d4410824f014e 0x241eb84ad02d2 0x19b444980990cde 0x1ee00681db00fa))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3099287203109908037636),(2,1843254),(3,16980295892),(5,16979255381),(6,16980287575),(7,436886550471802888),(8,69824827285535),(9,7674638256168252850309),(10,103366240837765),(11,9482639882564419362969),(13,66800826099900788803485832),(14,1351821),(16,14227513369),(17,77681453790995008613195909),(18,238711673119252502),(19,7969808689241884115092),(20,881448370435926785273295749166),(21,14429200438),(22,222855504344233872803036831750),(23,99512312578073),(24,6510002229),(31,122060220833927),(33,9334863232798682423321),(34,222652312657924),(35,11437661439067005837365),(38,1720444882952609847),(39,4685909891716514758673),(40,292182262238213470250569220113),(43,972895725401415765),(44,382843355278901268),(45,4686036009554215944240),(46,63140865403076392176900687118874337326),(48,1153027619626934417),(49,68009715098090362155139208),(53,6678284357968230621209),(56,4543774792309250213741099427659912),(57,314474551308705532734266056724),(58,16980295893),(61,76774648727799698406776919),(62,106115154485381),(69,5704687641),(71,436899745752399889),(72,2140070034721686568964),(73,436900845264011296),(74,14362312789),(81,810731505945059460),(82,9408803354027283095704),(86,26296534901072136656592904),(87,7674732831760427630725),(88,7674764377299790995598),(89,869295344537821319),(91,233652730994696),(92,202318529019952),(93,3578961101869296041992),(94,38388006882151508784439321),(96,3579091732649453232148),(97,972895731106103431),(99,14564384852),(100,138553499295951),(101,4058720595962860273696),(104,100617260572807),(105,118207768879236),(106,314474553190480614178612002860),(107,4058720597062371901472),(108,999917878961758340),(109,4685909887870908629023),(111,1013428677844287695),(112,14497095806),(113,1153061709319749852),(119,105565801291950),(127,1148524020133937305),(129,391859900516605972),(131,4280036467407403032595),(134,14611478700865866022970),(135,119859586490514),(137,9298167940976609992911),(139,4685968444013859553328),(144,5152281742740121736583994464714894),(146,864777999537676313),(147,65289927304950923972050969),(149,86871083065377),(151,162731278065689),(157,88521357598736),(159,990910679572848773),(161,4649079449018291306540),(165,7708226880855632782689982711783489),(171,1387177408264028205),(173,229255422582804),(175,16980386011),(177,69824827482160),(179,124258706907271),(182,8389402709),(183,176478864670785),(186,1333171053019660326),(189,38083524784862568542208030),(191,864796144030818462),(195,517282373127519312784527690604022929211396),(196,38388006751547119523643414),(197,130856045297830),(199,12819341489),(200,16980385945),(201,1540282755446136851),(203,968391031027835033),(204,139103053717710),(205,63473212966842433095885276023339040812),(208,1030003894753597160965345386521),(210,83569393803297),(211,169328347856916),(212,139654017433777),(215,139654017433791),(216,107607016050124852797030404),(218,122113314260270412535881760),(221,162732083355656),(223,14027366532),(229,194065949990934),(230,959367338091864217),(234,7084261362870956777536),(235,114852638899381180851216430),(236,247726020004995076),(239,1391626030229389320),(244,15237447501881062907935),(247,1711436585126035516),(248,186922815889428),(249,38388006954238242833752144),(250,126038486647600381344325685),(252,71939277558301698171330695),(256,436899745752096790),(258,1396149973036613654),(262,1153060607593291957),(268,22012502021),(270,2555742085427971398003617322549252),(273,119859452272786),(274,405366852517576753),(277,1720444883154100286),(280,79171347292193),(285,72240955538811803695046806),(286,106115557138606),(287,314474552304843223513463783446),(288,314474552415622775944287592494),(290,4686035980413802307632),(291,9445881505704557863102),(292,815249399357276221),(293,37782363340203722644037638),(297,38388006981259838450262064),(301,233654610165825),(306,140202833764559),(308,14905500672051569418293),(309,572025876515356727),(310,106115154460847),(313,7969961819875954598024),(314,117110136316036),(316,864791745917010068),(320,139102650900633),(321,4058720581118245339168),(323,1153061706836664527),(327,13577290070994813689889),(328,1603346896071262244),(331,37782326356634788933533728),(333,120410952949913),(337,15237582613718174720022),(338,37782916774054983438204948),(341,563017031013113916),(342,238047488950297),(348,233653469315137),(356,25995041419526863155535878),(363,180325745983495),(366,224306412503116),(373,68725987008597),(374,3579091732649654616072),(375,6287762404088583343475557809569796),(376,623989487689469876103349305497),(377,12987079838375883300889),(383,12618104421206980812825),(385,1387137825643855877),(386,202316515500080),(387,202317522280496),(390,959370086871089305),(392,1842018978516606982),(393,972894631594598548),(398,972895731106570390),(407,7969952822024495079572),(413,309513120556767426532599808004),(419,186925366075477),(420,999917878962200708),(421,436899745752383505),(425,7969952822022145548340),(427,1711436585126027349),(429,29319661214925547374821384),(432,64987621689287597072547865),(434,990910679572979859),(437,4686035996358868394015),(442,4686036004055450034244),(445,486435494369435673),(447,1540282755446259734),(448,999917878961709188),(450,7969961830866909134873),(452,6510272597),(456,7969961829221199396996),(458,1148536116774953113),(465,14020088509750731038780),(468,1711436586065240109),(476,8781668101465398689926),(482,1139534415615705294),(484,4686035995259021221919),(486,959367338091905177),(489,972895731106177159),(496,208915733127260),(499,7969952822022145908869),(500,38084705520614419095715870),(502,140202833862860),(510,7707625167041774001019491640000556),(511,2190740425975079336291638064652292),(514,38388006882169101574660118),(515,8265145769249180598430),(518,1540278906819895303),(520,1139534415347065013),(522,202317387923501),(524,13221855397),(526,7969952809929397239961),(527,1157548813722493089),(528,38388006981259840262373393),(536,549710667369743574253097746457),(537,138551351550127),(538,14093884496544365289527),(539,3579060207449779937302),(541,1261054626585821189),(542,122060220833990),(548,999917329071644804),(550,122060556394709),(551,490941842641600558),(552,1878069771338547260),(553,69824827482120),(555,126045754236906414467629060),(563,2287643989510319185942),(565,815249399357685892),(568,8117540287061851152518),(569,116556621946973),(571,15101272088),(574,1396180210076278806),(575,1720444884026638398),(580,562996688168910868),(613,1148555906575147156),(616,14020088509751603486811),(622,436899746087698440),(629,1261055728110739476),(632,38387453479834795660148768),(652,3481897),(654,218254266122244),(660,7084410011351044702356),(664,3547445),(673,3449113),(675,3514649),(676,3547417),(678,959367338091815044),(690,3547433),(691,216057927548972),(694,216060075294796),(699,2531609),(702,4612208486566060204064),(708,3547447),(713,7969961827575153287318),(720,3547457),(723,972894631594459268),(728,3481929),(731,222657145061452),(733,217709342736460),(737,99517748904073),(739,180324605132825),(742,3514709),(753,8389099573),(758,3514721),(763,3449189),(764,3481957),(768,208915598884924),(774,3481969),(780,68725651447890),(791,17114603673),(812,162730942431257),(857,2892057),(859,14093884498194169839678),(860,14093884498192558907423),(861,12618104422856248696854),(862,229256563695693),(863,3416421),(864,3383639),(866,3383607),(867,3416445),(868,103366241173637),(869,309521886338974382107604516944),(870,309521886338974382107604516896),(871,4612235510914549915680),(872,10330568524683647590420),(877,102763306875732796166021140),(878,9408812373322977501337),(879,3383679),(881,689133764974657566),(894,3416405),(898,3449173),(902,14093884496543291547703),(903,2951785314162053398536),(904,84122639433780),(906,3320765255823988736044),(908,3416373),(914,14093884494344469831742),(916,8043753310768959438996),(917,77379554463061318557016224),(923,99517748191253),(924,2531625),(926,2398355979149968146440),(927,11806488217657465503775),(928,3449161),(930,118761551470739),(936,116011094679700),(937,3023145),(939,100617461989524),(942,11806488200064608370720),(946,103366375415972),(947,103366375415980),(950,193520556802080),(952,309521886338974364513270726688),(953,14020088513050674995245),(954,3121433),(956,999917878961684612),(958,186923151433810),(960,180326417088537),(961,1711563579859804237),(964,3984933619668022067232),(966,2924841),(968,99517749108884),(972,105559626096665),(975,119311306506264),(980,38388006882169101775986713),(984,153933775577110),(985,10330415389651463372805),(986,162731277991944),(997,162730942447641),(998,9445602264933125587089),(999,15101255873),(1002,2398355985748044693552),(1003,38388006990268139162959920),(1010,972895730300788883),(1014,26297162157935633918795784),(1015,7248314385),(1017,14093884498192089145375),(1023,15101264065),(1024,972865490711134341),(1025,140204712583349),(1031,37783433390988083417710640),(1032,124807187701924),(1035,93701196901639459355156502),(1037,38388006981259840262373424),(1040,100617260548231),(1043,123709890928846),(1048,17181630617),(1049,140200014921903),(1054,16980386008),(1060,9445881514501053399206),(1061,563003284097826848),(1062,1878069771338743844),(1064,17114603736),(1065,17114529985),(1066,16980312257),(1070,17181630677),(1075,7969808679346279424133),(1077,11437512784544503373843),(1083,1148557007630377119),(1085,8117540287063797440645),(1086,972865490711117959),(1088,180325611864089),(1090,7121289989798958989471),(1094,208915733127228),(1096,1603345246266236933),(1097,99517748904068),(1099,114861087508183985142071364),(1104,202317387915335),(1105,233650919079961),(1109,887312492832915590),(1110,162730942341125),(1111,4686036008453496504368),(1117,120960709206164),(1119,12986944724889504325663),(1122,972895731307823254),(1126,12617964804669589348377),(1127,8389140533),(1128,990910679573217413),(1130,9445881514501254799550),(1132,1139528917520588948),(1135,1148536666665402575),(1137,14093884498192558989367),(1138,1013428677844312271),(1140,175934544551998),(1141,202317522141249),(1142,11437661434119002185778),(1144,13578452024990328553550),(1145,17114833112),(1146,17181614233),(1153,38386715538020300621275180),(1154,711647912471830561),(1156,116010624778388),(1164,7969961813278951940243),(1168,9372081019710147657881),(1172,14093884496544902135855),(1173,180325276221465),(1177,1441220604597878829),(1181,106113677860894),(1182,3320765255823988736037),(1184,14020088509751603241019),(1188,26575585329),(1189,1783494178157273166),(1195,88520953937936),(1200,27203967239144241109311494),(1209,37782363340203724858834988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1561413,get4 s1561413 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1561413 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1b3c15d83ab07fd 0xf5c25c82ed0d9a 0xcd402a844b0942 0x24a055c69f0d3a) (w 0x24e19a80c10e6e 0x24c1eb806b0d5d 0xd640ed807b0156 0xae43294093801a)) (q (w 0xf5c20b807b0bd6 0x19b432e83350896 0x248203dc00d0126 0x76c068846b00fa) (w 0x2214036812a8127 0x63441080350072 0x1d9c3b28009003a 0x9b4449823d0132))) (q (q (w 0x7609181db00fa 0x743cc81a50ca5 0x1b6006809300f6 0x4b432b81cd0cf1) (w 0x7600e8699005e 0x23d449084db08e1 0x1e7c06883cd061a 0x1ee0ed802f0cae)) (q (w 0x19e407a86b305e5 0x5a441080b3014e 0x1fc04c80550012 0x1f42a688930cae) (w 0x1aac19a801d00f6 0x199a00ec1db00da 0x7600e86690712 0x1982036c00b0ccd)))) (q (q (q (w 0x1fc152401d803a 0x76c3b281f7029a 0x117411280b880f7 0x22841e783d10a02) (w 0x86c24083830d76 0x5340c180a70872 0x1e4413c85290996 0xd7403f82bd0eae)) (q (w 0x1c142fb860d0db6 0x188431386290d82 0x112c03d822903de 0xec4251834503b6) (w 0x29203dc1db1066 0x19b203ec1db01fe 0x1ac325407b80f6 0x110c280406b8cca))) (q (q (w 0x4fc10880c9080e 0x7341ce85290996 0x1ac1e6809f0a9a 0x1ec0ed88330cce) (w 0x200c336880300fa 0xc4330801d0cd2 0x7600286630056 0x1600e80050cd5)) (q (w 0x7615b815300b1 0x1fb419682c712c1 0xed4225805506f6 0x19b41a28619075a) (w 0x71405c402b8016 0xeec06f87288063 0x1afc363889680b3 0xe4203dc44b0942))))) (q (q (q (q (w 0x25c04e807d81a6 0x115c3034093869e 0x179445f40998c12 0xb1c1bf409d83d2) (w 0x100c06c40a5817e 0x2ce1d483fc8157 0x19ac23b87ff0cd5 0x117425b82aa817f)) (q (w 0x50a060c4ff09fa 0x4e2064c25904aa 0x11840eb40cd87c6 0x714257825900b6) (w 0x8240ec820481a3 0x118422f802881a7 0x11fc0268487097e 0x1afc2cb86df0e1a))) (q (q (w 0x112c3f740298b32 0x96433240d98c86 0x235206ec0050cde 0x18bc33540e788ca) (w 0x37605f864b01ba 0x127c3bc809b004d 0x119418a8848804f 0x238c066871481e3)) (q (w 0x1b7c19883390532 0x18b4310880f0b42 0x159c06889730a9e 0x94c11a846108be) (w 0x12bc225824500b6 0x128433381c50972 0x19b400284b5002e 0x19ac1cf80dd0322)))) (q (q (q (w 0x11c08240178c96 0x1dc431681230b12 0x129425c844b0c02 0x1984119807300fe) (w 0x19b4002839f002e 0x192c06e866b0322 0x11e03c8090802f 0xe7c00b88510cdd)) (q (w 0x2fc332864b0cd6 0x234404b807c802f 0x42a039c34f1176 0x7c034834100e2) (w 0xf9c21980ef0006 0x9d41ca82f711be 0x1cc1a7809f065e 0x472034c0170816))) (q (q (w 0x246411180090066 0x4f4067880104e6 0x14c4316888c8067 0xcc33081d103da) (w 0xa9c082822900fe 0x197c09e829b019e 0xce2508399000a 0x18dc29881d1034d)) (q (w 0x62a038c4af0d6e 0xb3c1e98037806e 0x1c433089190012 0x4141c0807f079e) (w 0x4f406782731002 0x8bc448804680e3 0x17dc0d382070412 0x7442f185890a62)))))) (q (q (q (q (q (w 0x19843168627037a 0xe9c20e83e11036 0x19dc42e8073053e 0x112c19a893b00ae) (w 0xe6412781af00e2 0x5c00284af09ce 0xe9c03940478942 0x15c19a881b0cee)) (q (w 0x1e625083990896 0xeac1d986c70165 0x206c388860908be 0x128425c84750fae) (w 0x206a03ec3350896 0x112c03e83b1066a 0x4f408281b30942 0x20041308381079e))) (q (q (w 0x1e409e80cf00e2 0x11c01981b30352 0x1425784e70732 0x33c2c94033802e) (w 0x44c19180b0808f 0x1cc1a782f1087a 0x71c49d86770c7a 0xb2c023807900ae)) (q (w 0x102c01982df05c6 0xce1cc8281002e 0xe9c1d880730ccd 0xf741b580170732) (w 0xce00b80050066 0x2416780370185 0xde437189190212 0x15e02b8676806f)))) (q (q (q (w 0x19b41cc803301c1 0x215433640338502 0x25240b140718cca 0x64c026851d021a) (w 0x184c31b8219014a 0x1e61eb85b50bb6 0x1c403ec39d0ccd 0x25e003866c80e3)) (q (w 0x1994019809500e1 0xcc0b686a080e3 0x5a04fc017073a 0x27c03e80a585d6) (w 0x35203ec66500e2 0x5b400b409f8896 0x199403e88528163 0x1c40588666817f))) (q (q (w 0x240c0e08136819b 0x17b435b8475082e 0x18a431586df0c1a 0x12bc05980110c42) (w 0x153c23083d70972 0x460f9845f0ada 0x1c4413a802306ed 0x33447a80110cc2)) (q (w 0x1b2c1d383ab0766 0x12e4058800507ae 0x5c19a80bf0cde 0x1c403e844b0942) (w 0x199401986690cca 0x100421e40118c96 0x143c10640238596 0x16842db81b48067))))) (q (q (q (q (w 0x184c1d583b307aa 0xc1c14180cb01ae 0x8b416280c880e3 0xd2c2be84dd011e) (w 0x4d419b807100a6 0x219c13a40718386 0x127c1a9407d873a 0x212c0388249011f)) (q (w 0x1984250813b0cce 0x4d442540718246 0x5443386450452 0x31424f800907ce) (w 0x42c082887d0b86 0x14467866100e2 0x192c3348011002e 0x56334801705d6))) (q (q (w 0xe7433380a50cd1 0x1c4200ac0150c96 0x5c00a88cf05d6 0x56334864b0022) (w 0x4433483350139 0x23a038c005002e 0x19dc1248789073a 0x714425816d066a)) (q (w 0x54467866100e2 0x112c32580170022 0x1f40b6867680e3 0x1984091812d120a) (w 0x5c0088015119e 0x4200ac0710c96 0x69400b4071919e 0x2ac28a407d8022)))) (q (q (q (w 0xe6406788311002 0xa2c00b840b00fa 0x48c00a84cd0022 0x100c013407d8cbe) (w 0x102c41885150dba 0x1334008828b002e 0x9e00a80cf0732 0x714239824f052d)) (q (w 0x8cc00b84410a02 0x125c1ca86610022 0xe64201838f0dba 0x1dc2047c015019e) (w 0x19bc12c84b90896 0x198411984a5011e 0x9e0088005004e 0x145402b8069032d))) (q (q (w 0x9c03886611062 0xa2c00b840b0732 0x1f400a84cd0022 0x5bc14c40158c96) (w 0x95c22581c5066a 0x4400a812d000a 0x9e3368015802e 0x214046804504d1)) (q (w 0x54c00e87d5001e 0x7612c84af03a2 0x10402989570215 0x167447481fc8083) (w 0x10400780b7029a 0x71419a82b701b6 0x140c337866704b2 0x5c0028661096a))))))) (q (q (q (q (q (q (w 0x23cc33740418022 0x199c15b801d008b 0x9c00281c50082 0x197a020c011002e) (w 0xa8c2cb81c50e7e 0x10f433780a7079e 0xb2c46f8047063a 0x1cc46c83bf05ca)) (q (w 0x4400b8041069e 0x24f2020c027000a 0x121c23a84390666 0x1c34026844f08f2) (w 0x1b7c35f860d0e4a 0x16642ce846108be 0x71414c84f10b2e 0xda023c259095e))) (q (q (w 0x117400e866110ce 0x8c43338117056e 0x5c0238123025a 0x440028259038a) (w 0x199c15b801c806f 0xf3c1c0809b0cc2 0x5c0208005006e 0x9c0228011038a)) (q (w 0x1a008c0410126 0x9c008801780ea 0xe641ce80968023 0x4632580150022) (w 0x17200ac8ad0121 0x1b1c23e82091252 0x165c2cc86c50dbe 0x7612c84b90526)))) (q (q (q (w 0x10d432181c70171 0x14fc2a286df0c1a 0x1b1c1f040278972 0xde25c84350c66) (w 0x10633a83c90d31 0xe9c213823b006e 0x1fb2022c45d03fe 0x2422023c6a900aa)) (q (w 0x13643d80a1027e 0x1c3a029c06b0d39 0x2da02bc33500aa 0x2d407b854500aa) (w 0x15a02ec799005e 0x2d403f83770566 0x3ac029802f00ba 0xba02bc79906b2))) (q (q (w 0x26202bc057001a 0x54420a800f0576 0x1284225809f037a 0x97c02a83d7066a) (w 0x2d4007c3d7080a 0x19b433784af005e 0x1402b803310a6 0x127c44940338022)) (q (w 0xcc33540578b4e 0x17628c81748067 0x2d43d480510c85 0x8b400a4051895e) (w 0x24cc44681c50f96 0x1594363886b04b2 0x18dc31985a10b12 0x5aa00ac259095e))))) (q (q (q (q (w 0x172034c4470866 0x8141938585067a 0x1174223815d0076 0x543d484ed079e) (w 0x12e425780eb04b2 0x13aa01dc0b5059a 0x1a6202ec88d0eea 0x71400e407184d6)) (q (w 0x1ea41ef83e5095e 0x1740384073816a 0x1184173824080bb 0x1ea401d84ed05ca) (w 0x12bc3328259002a 0x17403ac6690972 0x17624d8351069e 0x543d4822d0335))) (q (q (w 0x614334866504b2 0x8a403a88110832 0x199203ac4b9095e 0x1ce03a807100e6) (w 0x1b7c15186b90ce9 0x15409280f30a7e 0x29c01a803900de 0xf4c061841f079e)) (q (w 0x1fc02e80730692 0x19bc25a851300ae 0x4441e88510cda 0xb9c17d81bf000a) (w 0x1741b782c105c2 0x134004805700fe 0x12d4336866f0a26 0xd94019883d10a2)))) (q (q (q (w 0xce3308011000a 0xe61b3836d065d 0x1fcc21f81f90cbd 0x199416680150076) (w 0x1124004866905ca 0x19b400880050142 0xec3a883728077 0x108c1e083bb0072)) (q (w 0x142433787450836 0x1b2201cc2290786 0x22ac1b9803b893e 0x162026c7450012) (w 0xda44494057869e 0x13aa02cc003093e 0x11401a801b004e 0x109c211845d064a))) (q (q (w 0x1fc1dd83c105ca 0x49411f8664804f 0x9c193805f00ce 0x1c405a80590b4e) (w 0xc172803f059a 0x108c1e083bb074e 0x19b4284866f0836 0xe400280110786)) (q (w 0x7141ef801c804f 0x2d425780d90f52 0x194077832e803b 0x7c00e8077015e) (w 0x141b982b30032 0x1d1400480a10022 0x10cc077401d8602 0x240508013009a)))))) (q (q (q (q (q (w 0x1941dc40138e8a 0x140ff8013063e 0x1a401d401385ca 0xee24d800503fe) (w 0x49411f81d500a1 0xc7c02684330242 0xd0c24d80130076 0x3a405a8045003a)) (q (w 0x284172805700e2 0x1d1401c80270012 0x44075800503fe 0x108c1e083bb074e) (w 0x1424337841b084e 0x3ea009c3c30cda 0x2d402a83e10eea 0x10b433781230cd2))) (q (q (w 0x14190831908ca 0x51a00ec66d0022 0x10b4193805f00ce 0x12842258420804f) (w 0x128445740398c86 0xca419e8039038a 0xfe00a88e28077 0xf3c1fc80458082)) (q (w 0x14337803b004e 0x74336801101d6 0x47c142404d859a 0x3c418d8167007a) (w 0x89c0878495084a 0xfb407384f9004e 0x140ff82cd009a 0xe9c00e801101d6)))) (q (q (q (w 0x1b1c25084d4804f 0x48c06c82950b32 0x18c07884470e56 0x10cc0c7817f02d6) (w 0x7c0fd824d0452 0x126425b82b30032 0xc4c1278227092a 0x99407384f906e6)) (q (w 0x74336800503fe 0x663a280090142 0x7632183390071 0x1b1c306814b0cd1) (w 0x1d742cc859d0d7e 0x7401b803f038a 0x19a43f9865e803b 0x740a08041002a))) (q (q (w 0x19bc01d842d0246 0x19b400880050032 0xfe4022866e802b 0x9c00a83cf07ee) (w 0xeec1d38011000a 0x1d141e1866d0782 0xeec17288e50026 0x1aa2009c7ff0782)) (q (w 0x12bc0074015805e 0x3e0028011016a 0x19bc42a866d0cd6 0x4c335401990a6) (w 0x4c0088019005e 0x2d410080528033 0x1433580eb005e 0xa8c29f401d8022))))) (q (q (q (q (w 0xbc02a869b01e6 0x169c00d807f024a 0x5240728003006a 0xf3c18b83230802) (w 0x237c21e80a70cde 0xb941a782cb063a 0x341df83c7002a 0xd640758745003a)) (q (w 0x4400c8013074e 0x1984019800503fe 0x58419682c88007 0x3e43e588810b8e) (w 0x172c2a485650b62 0x71402a82b70b9e 0xde4017866a8027 0x6e33080198022))) (q (q (w 0xe2434b81330175 0xaa00ec0b500aa 0x1a8c34d8103056e 0x1400d8015003a) (w 0x6e00186610022 0x7628e894b0c31 0x20c3f682c5058e 0x15408182b70112)) (q (w 0x205c3b9401f868a 0x19bc048850907f6 0x161c2b181870f96 0x4405a84b10b3e) (w 0x42013c1c5000a 0x7e002866d003e 0xab42da400b8016 0x302015c2d702c2)))) (q (q (q (w 0xa34337850907f6 0x3ec12782590067 0x2d42c4854905de 0xfa201ac0050022) (w 0xc43c184d10296 0x184c316892b0326 0xd42da85db0bfa 0x41a687ed058a)) (q (w 0x154056844b0816 0x1400881c50056 0x22443c688ac8057 0x112c0e280110056) (w 0x34c19680c88057 0x8d4456892b0062 0x14642d8860d1282 0x151436384510d8a))) (q (q (w 0xac27585410a7e 0x4400280b50962 0x322015c44b038a 0x6ec018886b060a) (w 0x18344a080270362 0x1b1c36286c10a32 0x14fc2a285470d7e 0x1405a84b10a82)) (q (w 0x112c0e2801100aa 0x23341688474804f 0xd41a685db0c26 0x440e280550002) (w 0x615d844b000a 0x119c0c4824f0065 0x3ec275800102c2 0x19dc01582bb004e)))))))) (q (q (q (q (q (q (w 0x1405a84a1015a 0x60e2801100aa 0x1a5c000806d0cd9 0x2e00d80030016) (w 0x14240af83c501c5 0xc2c164402787e6 0x183416c80fd11d6 0x16740b087410a86)) (q (w 0x15414c873d0b36 0x96c2ce402b838a 0x10ac19481230532 0x23b2018c1c50852) (w 0x10c424884830b02 0x199c15b861900f6 0x9c3368031074e 0x14241438011000a))) (q (q (w 0xfcc123824f07e6 0x48c01540278a12 0xae214842b0652 0x494217833f05c9) (w 0xfac014875d0246 0x96401583cf07ea 0xa60e284a7056e 0xcc406886c70341)) (q (w 0x112c02d837b08be 0x71415b8259095e 0xac1f880288063 0x29c009402984b2) (w 0xfc41a1838f06ba 0xe9c1e280df0596 0x19b4286815f0052 0xadc00880050062)))) (q (q (q (w 0x199c334866f094e 0xdd2009c669004e 0x4c33240278896 0x2e00d80030016) (w 0x4e25a85130031 0x20c023833b004d 0xadc1a284530112 0x3c35180550206)) (q (w 0x144c009866d002a 0x215442984b50cde 0x198400880050016 0xe5c33540038006) (w 0x1034016400b8006 0x1b041a381f1119a 0x150429f86fd0d7a 0x92c3be400f868a))) (q (q (w 0xb1c162834503e2 0x224041801c8027 0x4416382c5068a 0x112c1478488802b) (w 0x5436880f905a6 0xd1400985cb0c1a 0x1400880b5001e 0xadc45185d6802b)) (q (w 0xd1425880b50706 0x560028011002a 0xe8c10e845901a5 0x129c17f83df06ae) (w 0x6605a84b10d76 0xc4400c878305b9 0x17342fc862b1102 0x103416280130b96))))) (q (q (q (q (w 0x16042d685d3119a 0x3c05a843b068a 0x4a007c1030106 0x15400787ed0dfa) (w 0x141a28015056e 0x2c04a86690022 0x1c000866c801f 0x3c34b86a30d42)) (q (w 0xe6c33540018016 0x7a000c0030002 0x433580030822 0xc1cd86670cc2) (w 0x54432c40078cd6 0x1c334400b837a 0x6000866b0f9e 0x1984000802f0021))) (q (q (w 0x4c43e6863a800f 0x72c3b6400f8246 0x440038005016a 0x180c47840138002) (w 0x152403c85b70c1a 0xcd4225835b0a8a 0xecc1d580550f62 0x1405a800f0026)) (q (w 0xe84006866d0966 0x44075800706f2 0x1984000840b0006 0x18ec027866e801f) (w 0x10dc32f806104ee 0x12cc00280b5066a 0x40018011000e 0x1052007c00f0cc2)))) (q (q (q (w 0x19b2005c00b0ea6 0xd64330800d00d6 0x102c00180eb0742 0xbc000800f0022) (w 0x600086610022 0x60008379000d 0xc0a001c0c7002d 0x1e02587b30aee)) (q (w 0x44000808b0005 0x1e04380068007 0x1b140d380ed0415 0x1ed42ae855b0e32) (w 0x16ea006c05503a2 0x864495851d056a 0x1b7c2d887250456 0x80c0d385750af2))) (q (q (w 0xcd40e880a901da 0x69a007c4af001a 0xc25a401383be 0xdc40118198802b) (w 0x584007801300fe 0x19bc2578055001a 0x19a432f834f10ee 0x140e881290f32)) (q (w 0x3ac00081e50086 0x42007c0030022 0x19a4001800f070a 0x3ac00081e50086) (w 0x19aa001c6670022 0xe00180150a1a 0xc007c08b0001 0x3c00840038022)))))) (q (q (q (q (w 0x21c0248012801f 0x37c413844c802b 0xc3364017869e 0x6446780008033) (w 0x154009401b8cca 0x8242fc82908027 0x56c0d385810af2 0x74406180a702a6)) (q (w 0x56c2d68780803b 0x7400487e50586 0x4400285a700fe 0xd3c1c98001094a) (w 0x50a004c0190896 0x1e04209846f0612 0x16b42f38609025e 0x2c426822f0aba))) (q (q (w 0xd8419a81530bc6 0x112c00488d1074e 0xd3c1c980110002 0x56c2d640098032) (w 0x1fc16187810896 0x7405188c4803b 0x40f280eb0b4e 0x641c9834f0022)) (q (w 0x4a4097817a803b 0x7d400581270aba 0xcd422585e306c2 0x2400e88d1074e) (w 0x440008393069e 0x42004c28b0032 0x6c00480010042 0x197c05e866e8013)))) (q (q (w 0x5c1e783f507e6 0x3c33583970cce 0x19b40008011000a 0x2633480090006) (w 0x41c11b822f0121 0x129405a85e3004a 0x4400481d1000e 0x1962003c001000a)) (q (w 0x6f40a781570e72 0x8bc04080908017 0x3400580150026 0x2d425881d10bc6) (w 0x400280110012 0x1866d000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h28 h36 h44 h50 h56 h64 h78 h92 h115 h116 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have good : Claims4 f s1561413 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1352,Z2426,Z3823⟩,⟨Z462,Z1598,(R u57 Z2920 57),Z4034⟩,⟨Z604,Z1958,(R Z3263 u123 123),Z604⟩,⟨(R u85 Z1066 85),(R Z2193 u44 44),Z3574,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1478 85),Z2474,Z3873⟩,⟨Z505,Z1642,(R u57 (R u50 Z2951 50) 57),Z4114⟩,⟨Z775,(R u101 Z1998 101),Z3323,Z775⟩,⟨(R u21 Z1142 21),(R Z2271 u100 100),Z3619,(R u21 Z1142 21)⟩⟩,⟨⟨Z141,Z1533,(R u116 (R u115 Z2626 115) 116),Z3902⟩,⟨Z533,(R (R (R Z1761 u97 97) u100 100) u114 114),(R u57 Z3118 57),Z533⟩,⟨Z812,(R (R Z2058 u100 100) u120 120),Z3433,Z812⟩,⟨(R u56 Z1198 56),Z2366,Z3670,(R u56 Z1198 56)⟩⟩,⟨⟨Z334,Z1571,(R u56 Z2815 56),(R (R Z3944 u14 14) u78 78)⟩,⟨Z557,(R u101 Z1891 101),(R Z3207 u122 122),Z557⟩,⟨(R u20 Z944 20),(R Z2140 u44 44),Z3512,(R u20 Z944 20)⟩,⟨(R u121 Z1274 121),Z2395,Z3752,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1364 u28 28),Z2432,Z3827⟩,⟨Z474,Z1603,(R u57 Z2924 57),Z4048⟩,⟨(R Z616 u92 92),(R u37 Z1969 37),(R u124 Z3296 124),(R Z616 u92 92)⟩,⟨(R u21 Z1081 21),(R Z2217 u123 123),Z3579,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1500,Z2482,Z3877⟩,⟨Z515,(R Z1654 u92 92),(R u57 (R u50 Z2955 50) 57),Z4124⟩,⟨Z784,Z2011,Z3331,Z784⟩,⟨(R u85 Z1159 85),Z2330,Z3651,(R u85 Z1159 85)⟩⟩,⟨⟨(R u20 Z155 20),Z1544,Z2753,Z3917⟩,⟨Z542,(R (R Z1791 u33 33) u51 51),(R u121 Z3138 121),Z542⟩,⟨(R Z826 u78 78),(R u57 Z2074 57),Z3439,(R Z826 u78 78)⟩,⟨Z1216,Z2376,Z3710,Z1216⟩⟩,⟨⟨(R Z352 u69 69),Z1582,(R u115 Z2851 115),(R (R Z3951 u14 14) u78 78)⟩,⟨Z562,(R u37 Z1906 37),Z3231,Z562⟩,⟨(R u115 Z982 115),Z2150,Z3519,(R u115 Z982 115)⟩,⟨(R Z1309 u28 28),Z2406,Z3760,(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1389 u92 92) u123 123),Z2444,Z3831⟩,⟨(R Z481 u14 14),(R Z1627 u28 28),(R u57 Z2928 57),Z4056⟩,⟨Z724,(R u37 Z1974 37),Z3306,Z724⟩,⟨(R u85 Z1105 85),(R Z2222 u123 123),Z3608,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1511,Z2488,Z3881⟩,⟨Z520,(R Z1658 u92 92),(R u57 Z3015 57),Z520⟩,⟨Z795,(R u56 (R u36 Z2023 36) 56),Z3339,Z795⟩,⟨Z1180,Z2341,Z3656,Z1180⟩⟩,⟨⟨(R u36 Z159 36),Z1554,(R u56 Z2767 56),Z3924⟩,⟨Z546,(R u36 Z1819 36),(R Z3179 u64 64),Z546⟩,⟨(R u50 (R u20 Z896 20) 50),(R u121 Z2096 121),Z3475,(R u50 (R u20 Z896 20) 50)⟩,⟨(R u57 Z1239 57),Z2383,Z3716,(R u57 Z1239 57)⟩⟩,⟨⟨Z402,Z1586,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3964⟩,⟨Z576,(R u101 Z1932 101),(R Z3235 u64 64),Z576⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R Z2166 u122 122),Z3525,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨Z1313,Z2413,Z3764,Z1313⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1393 u123 123),(R (R Z2461 u44 44) u64 64),Z3861⟩,⟨Z495,(R (R Z1631 u28 28) u64 64),(R u121 Z2941 121),Z4069⟩,⟨Z757,(R u101 Z1987 101),Z3318,Z757⟩,⟨(R u85 Z1109 85),(R u124 Z2259 124),Z3615,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1521 u14 14),(R (R u50 Z2563 50) u52 52),Z3895⟩,⟨Z528,(R u36 Z1727 36),(R u57 Z3106 57),Z528⟩,⟨(R Z799 u14 14),(R u56 (R u36 Z2030 36) 56),Z3417,(R Z799 u14 14)⟩,⟨(R u56 Z1191 56),(R Z2354 u14 14),Z3663,(R u56 Z1191 56)⟩⟩,⟨⟨Z178,Z1560,(R u50 Z2771 50),Z3931⟩,⟨Z551,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3184 u64 64),Z551⟩,⟨(R u50 Z903 50),Z2117,Z3506,(R u50 Z903 50)⟩,⟨(R u57 Z1251 57),Z2389,Z3722,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z408 1),Z1591,(R u57 Z2915 57),Z3971⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1937 101),(R Z3258 u123 123),(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1044 21),Z2170,Z3568,(R u21 Z1044 21)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2417,Z3780,(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1358,Z2427,Z3824⟩,⟨Z463,Z1599,(R u57 Z2921 57),Z4035⟩,⟨Z606,(R u37 Z1959 37),(R u124 Z3291 124),Z606⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2194 u44 44),Z3575,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1481 85),Z2475,Z3874⟩,⟨(R Z506 u78 78),Z1647,(R u57 Z2952 57),Z4115⟩,⟨Z777,(R u101 Z1999 101),Z3325,Z777⟩,⟨Z1154,(R u37 Z2278 37),Z3620,Z1154⟩⟩,⟨⟨(R u20 Z149 20),Z1537,(R u116 (R u115 Z2627 115) 116),Z3903⟩,⟨Z538,Z1765,(R Z3129 u53 53),Z538⟩,⟨Z820,Z2064,Z3434,Z820⟩,⟨(R u20 Z1199 20),Z2367,Z3680,(R u20 Z1199 20)⟩⟩,⟨⟨Z335,Z1572,(R (R Z2832 u51 51) u53 53),(R (R Z3945 u14 14) u78 78)⟩,⟨Z558,(R u101 Z1895 101),(R Z3209 u122 122),Z558⟩,⟨(R (R Z962 u17 17) u51 51),(R Z2141 u44 44),Z3514,(R (R Z962 u17 17) u51 51)⟩,⟨(R u121 Z1277 121),Z2398,Z3756,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1365 u28 28),Z2435,Z3828⟩,⟨Z475,Z1606,(R u57 Z2925 57),Z4049⟩,⟨(R Z617 u92 92),(R u37 Z1970 37),(R u124 Z3297 124),(R Z617 u92 92)⟩,⟨(R u21 Z1085 21),(R Z2219 u123 123),Z3598,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z99 1),Z1501,Z2484,Z3878⟩,⟨Z516,(R Z1655 u92 92),(R u57 Z2956 57),Z4132⟩,⟨Z786,(R u36 Z2016 36),Z3333,Z786⟩,⟨(R u85 Z1166 85),Z2332,Z3652,(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1547 u78 78),(R u56 (R u50 Z2764 50) 56),(R (R Z3918 u14 14) u78 78)⟩,⟨Z543,(R u115 Z1808 115),(R u121 Z3144 121),Z543⟩,⟨(R Z827 u78 78),(R u57 Z2076 57),Z3449,(R Z827 u78 78)⟩,⟨Z1222,(R Z2377 u78 78),Z3712,Z1222⟩⟩,⟨⟨Z358,Z1583,(R (R Z2856 u117 117) u120 120),(R (R Z3952 u14 14) u78 78)⟩,⟨Z565,(R u37 Z1907 37),(R Z3232 u64 64),Z565⟩,⟨(R (R Z983 u81 81) u84 84),Z2156,Z3521,(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1310 u28 28),Z2409,Z3761,(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1390 u92 92) u123 123),(R (R Z2456 u44 44) u64 64),Z3832⟩,⟨(R Z484 u14 14),(R (R Z1628 u28 28) u64 64),(R u57 Z2929 57),Z4063⟩,⟨Z743,Z1983,(R u124 Z3309 124),Z743⟩,⟨(R u85 Z1106 85),(R u124 Z2252 124),Z3610,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1513,(R u50 Z2547 50),Z3882⟩,⟨Z521,Z1712,(R u124 (R u116 Z3095 116) 124),Z521⟩,⟨Z796,(R u56 Z2025 56),Z3341,Z796⟩,⟨Z1182,Z2343,Z3658,Z1182⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1557,(R u56 Z2768 56),Z3925⟩,⟨Z547,(R u36 Z1825 36),(R Z3180 u64 64),Z547⟩,⟨(R u50 (R u20 Z898 20) 50),(R u121 Z2100 121),Z3500,(R u50 (R u20 Z898 20) 50)⟩,⟨(R u57 Z1242 57),Z2385,Z3718,(R u57 Z1242 57)⟩⟩,⟨⟨Z403,Z1587,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3965⟩,⟨(R Z586 u28 28),(R u101 Z1933 101),(R Z3236 u64 64),(R Z586 u28 28)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R Z2167 u122 122),Z3540,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R Z1314 u28 28),Z2414,Z3775,(R Z1314 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1447,Z2464,Z3866⟩,⟨Z499,(R (R Z1632 u28 28) u64 64),(R u121 Z2942 121),Z4070⟩,⟨Z760,(R u101 Z1988 101),Z3319,Z760⟩,⟨(R u85 Z1111 85),(R u124 Z2261 124),Z3616,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1524 u14 14),(R (R u50 Z2565 50) u52 52),(R (R Z3896 u14 14) u78 78)⟩,⟨Z530,(R u50 (R u36 Z1728 36) 50),(R u57 Z3111 57),Z530⟩,⟨Z808,(R u56 Z2031 56),Z3424,Z808⟩,⟨(R u20 Z1193 20),Z2356,Z3665,(R u20 Z1193 20)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1562,(R (R (R Z2802 u114 114) u117 117) u120 120),Z3938⟩,⟨Z554,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3200,Z554⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),Z2135,Z3508,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R u121 Z1265 121),Z2390,Z3724,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1592,(R u57 Z2917 57),Z3972⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1938 101),(R Z3259 u123 123),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2188,Z3569,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1339 u122 122),Z2418,Z3782,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1362 u28 28),Z2428,Z3825⟩,⟨Z469,Z1600,(R u57 Z2922 57),Z4039⟩,⟨(R Z614 u92 92),(R u37 Z1960 37),Z3293,(R Z614 u92 92)⟩,⟨Z1076,(R Z2195 u44 44),Z3577,Z1076⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1487 85),Z2476,Z3875⟩,⟨(R Z507 u78 78),Z1648,(R u57 Z2953 57),Z4122⟩,⟨Z782,(R u101 Z2000 101),Z3327,Z782⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3644,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),Z1539,(R u116 (R u115 Z2630 115) 116),Z3907⟩,⟨Z539,(R u36 Z1770 36),(R u121 Z3132 121),Z539⟩,⟨Z823,(R u57 Z2067 57),Z3436,Z823⟩,⟨(R u56 (R u20 Z1200 20) 56),Z2369,Z3707,(R u56 (R u20 Z1200 20) 56)⟩⟩,⟨⟨Z336,Z1577,(R u115 Z2849 115),(R (R Z3946 u14 14) u78 78)⟩,⟨Z559,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3210 u122 122),Z559⟩,⟨(R u115 Z980 115),(R Z2143 u44 44),Z3515,(R u115 Z980 115)⟩,⟨Z1288,Z2399,Z3758,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1366 u28 28),Z2437,Z3829⟩,⟨Z479,Z1609,(R u57 Z2926 57),Z4050⟩,⟨(R (R Z643 u5 5) u14 14),(R u37 Z1971 37),(R u124 Z3302 124),(R (R Z643 u5 5) u14 14)⟩,⟨(R u85 Z1103 85),(R Z2220 u123 123),Z3603,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1504,Z2486,Z3879⟩,⟨Z518,Z1656,(R u57 Z3011 57),Z4140⟩,⟨Z787,(R u56 (R u36 Z2017 36) 56),Z3335,Z787⟩,⟨(R u85 Z1168 85),Z2335,Z3653,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R Z1550 u78 78),(R u56 (R u50 Z2765 50) 56),Z3919⟩,⟨Z544,(R u115 Z1810 115),Z3158,Z544⟩,⟨Z883,(R u57 Z2080 57),Z3460,Z883⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z2379 u78 78),Z3713,(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨Z400,Z1584,(R u56 Z2863 56),(R (R Z3959 u14 14) u78 78)⟩,⟨Z566,(R u37 Z1908 37),(R Z3233 u64 64),Z566⟩,⟨(R u20 Z1001 20),Z2161,Z3522,(R u20 Z1001 20)⟩,⟨(R Z1311 u28 28),Z2411,Z3762,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1391 u92 92) u123 123),(R (R Z2458 u44 44) u64 64),Z3835⟩,⟨Z488,(R (R Z1629 u28 28) u64 64),(R u121 Z2939 121),Z4064⟩,⟨Z747,(R u101 Z1985 101),(R Z3314 u120 120),Z747⟩,⟨(R u85 Z1107 85),Z2253,Z3613,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1515,(R u50 Z2560 50),Z3883⟩,⟨Z522,(R u50 (R u36 Z1724 36) 50),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z522⟩,⟨Z797,(R u56 (R u36 Z2028 36) 56),Z3385,Z797⟩,⟨(R u20 Z1187 20),Z2346,Z3660,(R u20 Z1187 20)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1558,(R u56 Z2769 56),Z3929⟩,⟨Z548,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z3181 u64 64),Z548⟩,⟨(R u50 (R u20 Z899 20) 50),(R u121 Z2102 121),Z3501,(R u50 (R u20 Z899 20) 50)⟩,⟨(R u57 Z1245 57),Z2387,Z3719,(R u57 Z1245 57)⟩⟩,⟨⟨Z404,Z1588,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3966⟩,⟨(R Z587 u44 44),(R u101 Z1934 101),Z3247,(R Z587 u44 44)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R Z2168 u122 122),Z3563,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2415,Z3776,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1449 21),Z2468,Z3868⟩,⟨Z500,Z1634,(R u121 Z2943 121),Z4077⟩,⟨Z771,(R u101 Z1995 101),Z3321,Z771⟩,⟨(R u85 Z1112 85),(R u124 Z2265 124),Z3617,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1527,(R (R u50 Z2567 50) u52 52),Z3897⟩,⟨Z531,(R u50 Z1729 50),(R u57 Z3112 57),Z531⟩,⟨Z809,Z2046,Z3427,Z809⟩,⟨(R u56 (R u20 Z1195 20) 56),Z2358,Z3666,(R u56 (R u20 Z1195 20) 56)⟩⟩,⟨⟨(R Z322 u5 5),Z1563,Z2806,Z3939⟩,⟨Z555,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3205 u122 122),Z555⟩,⟨Z936,(R Z2138 u44 44),Z3509,Z936⟩,⟨(R u121 Z1268 121),Z2392,Z3742,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z446 65),Z1596,(R u57 Z2918 57),Z3979⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1939 101),(R Z3260 u123 123),(R (R Z591 u28 28) u44 44)⟩,⟨(R u85 Z1060 85),(R Z2191 u44 44),Z3570,(R u85 Z1060 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2421,Z3783,(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1363 u28 28),Z2430,Z3826⟩,⟨Z473,Z1601,(R u57 Z2923 57),Z4041⟩,⟨(R Z615 u92 92),(R u37 Z1961 37),Z3294,(R Z615 u92 92)⟩,⟨(R u21 Z1080 21),Z2203,Z3578,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1488 85),Z2477,Z3876⟩,⟨Z512,(R Z1653 u92 92),(R u57 (R u50 Z2954 50) 57),Z4123⟩,⟨Z783,Z2009,Z3328,Z783⟩,⟨(R u85 Z1157 85),Z2329,Z3645,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z154 36),Z1541,(R (R u115 Z2646 115) u123 123),Z3909⟩,⟨Z541,(R u36 Z1774 36),(R u121 Z3137 121),Z541⟩,⟨(R Z824 u78 78),(R u57 Z2070 57),Z3437,(R Z824 u78 78)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z2372,Z3708,(R u56 (R u20 Z1201 20) 56)⟩⟩,⟨⟨Z344,Z1580,(R u115 Z2850 115),(R (R Z3950 u14 14) u78 78)⟩,⟨Z560,Z1905,Z3211,Z560⟩,⟨(R u115 Z981 115),Z2148,Z3517,(R u115 Z981 115)⟩,⟨Z1305,Z2401,Z3759,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1378,Z2439,Z3830⟩,⟨(R Z480 u14 14),Z1620,(R u57 Z2927 57),Z4054⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1972 37),(R u124 Z3303 124),(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1104 85),(R Z2221 u123 123),Z3604,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1507,Z2487,Z3880⟩,⟨Z519,(R Z1657 u92 92),(R u57 Z3012 57),Z4167⟩,⟨Z794,(R u56 Z2019 56),Z3337,Z794⟩,⟨(R u85 Z1170 85),Z2340,Z3654,(R u85 Z1170 85)⟩⟩,⟨⟨(R u20 Z158 20),Z1553,(R u56 (R u50 Z2766 50) 56),Z3923⟩,⟨Z545,(R u115 Z1811 115),Z3178,Z545⟩,⟨(R u20 Z894 20),(R u121 Z2093 121),Z3470,(R u20 Z894 20)⟩,⟨Z1235,Z2382,Z3715,Z1235⟩⟩,⟨⟨Z401,Z1585,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z3960 u14 14) u78 78)⟩,⟨Z567,(R u37 Z1913 37),(R Z3234 u64 64),Z567⟩,⟨(R (R u20 Z1010 20) u28 28),(R Z2164 u122 122),Z3524,(R (R u20 Z1010 20) u28 28)⟩,⟨(R Z1312 u28 28),Z2412,Z3763,(R Z1312 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1392 u92 92) u123 123),(R (R Z2460 u44 44) u64 64),Z3854⟩,⟨Z489,(R Z1630 u64 64),(R u121 Z2940 121),Z4068⟩,⟨Z748,(R u101 Z1986 101),Z3317,Z748⟩,⟨(R u85 Z1108 85),(R u124 Z2255 124),Z3614,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1518,(R (R u50 Z2562 50) u52 52),Z3886⟩,⟨Z525,(R u50 (R u36 Z1726 36) 50),Z3105,Z525⟩,⟨(R Z798 u14 14),(R u36 Z2029 36),Z3412,(R Z798 u14 14)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z2353 u14 14),Z3661,(R u56 (R u20 Z1189 20) 56)⟩⟩,⟨⟨Z172,Z1559,(R u50 Z2770 50),Z3930⟩,⟨Z550,(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3182 u64 64),Z550⟩,⟨(R u50 Z901 50),(R u121 Z2106 121),Z3505,(R u50 Z901 50)⟩,⟨(R u57 Z1248 57),Z2388,Z3721,(R u57 Z1248 57)⟩⟩,⟨⟨Z405,Z1589,(R u57 Z2914 57),Z3970⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1936 101),Z3257,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R Z2169 u122 122),Z3564,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2416,Z3778,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1475 85),Z2471,Z3871⟩,⟨Z501,Z1636,(R u121 Z2944 121),Z4078⟩,⟨Z772,(R u101 Z1997 101),Z3322,Z772⟩,⟨(R u21 Z1130 21),(R u124 Z2268 124),Z3618,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1530,(R u116 (R u115 Z2621 115) 116),Z3901⟩,⟨Z532,(R u50 Z1732 50),(R u57 Z3117 57),Z532⟩,⟨Z811,Z2052,Z3432,Z811⟩,⟨(R u56 Z1197 56),Z2361,Z3668,(R u56 Z1197 56)⟩⟩,⟨⟨Z333,Z1566,(R u56 Z2814 56),(R (R Z3940 u14 14) u78 78)⟩,⟨Z556,(R u101 Z1889 101),(R Z3206 u122 122),Z556⟩,⟨(R u20 Z941 20),(R Z2139 u44 44),Z3510,(R u20 Z941 20)⟩,⟨(R u121 Z1271 121),Z2394,Z3746,(R u121 Z1271 121)⟩⟩,⟨⟨Z459,Z1597,(R u57 Z2919 57),Z3980⟩,⟨Z598,(R u101 Z1940 101),(R Z3262 u123 123),Z598⟩,⟨(R u85 Z1062 85),(R Z2192 u44 44),Z3572,(R u85 Z1062 85)⟩,⟨Z1341,Z2425,Z3820,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
