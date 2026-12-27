import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s231610 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 5302181903) (lf 141304359002361) (lf 141838207991812)) (node (lf 117108525703317) (lf 119311441666201) (lf 3318163) (lf 117108525703317)) (node (lf 12684992677) (lf 59930430971941) (lf 117659824472116) (lf 12684992677)) (node (lf 16980091037) (lf 1007715) (lf 16980091037) (lf 16980091037))) (node (node (lf 13355786375) (lf 62128917192777) (lf 3252619) (lf 13355786375)) (node (lf 1677910025) (lf 1810525) (lf 3441009) (lf 1677910025)) (node (lf 1369121227842879504) (lf 130857454813350) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 17114325151) (lf 16712114389) (lf 17114325151) (lf 17114325151))) (node (node (lf 95118293082253) (lf 14430150867) (lf 3309867) (lf 95118293082253)) (node (lf 85837127537679366701088780) (lf 1826911) (lf 3473789) (lf 85837127537679366701088780)) (node (lf 846776247694688404) (lf 62129722662989) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1026932878649892996) (lf 2056315) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 12013707411) (lf 1540282755446358038) (lf 3424585) (lf 12013707411)) (node (lf 125906229436549) (lf 1843297) (lf 131951865233436) (lf 125906229436549)) (node (lf 16845889723) (lf 17114718383) (lf 16845889723) (lf 16845889723)) (node (lf 12101532530700077023240) (lf 9445872513900345131196) (lf 12101532530700077023240) (lf 12101532530700077023240)))) (node (node (node (lf 78582687194285503361908741) (lf 14027448519) (lf 17249067249) (lf 78582687194285503361908741)) (node (lf 99516339626117) (lf 136903762026697) (lf 3473761) (lf 99516339626117)) (node (lf 15906349229) (lf 130307497435301) (lf 139650057355316) (lf 15906349229)) (node (lf 69823216705567) (lf 2056437) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 1122313) (lf 132506252353743) (lf 3416479) (lf 1122313)) (node (lf 10330320810210796666888) (lf 53332555767885) (lf 3375481) (lf 10330320810210796666888)) (node (lf 11879686289) (lf 66528037642341) (lf 11879686289) (lf 11879686289)) (node (lf 17248526513) (lf 16980549813) (lf 17248526513) (lf 17248526513))) (node (node (lf 113810124972175) (lf 1744981) (lf 3522869) (lf 113810124972175)) (node (lf 104464276209806) (lf 69825498701903) (lf 3383707) (lf 104464276209806)) (node (lf 1098981675319459988) (lf 13429734148748914294828) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1468216364308684806) (lf 8523833403) (lf 1468216364308684806) (lf 1468216364308684806))) (node (node (lf 46731190542357) (lf 999917878962176198) (lf 3244363) (lf 46731190542357)) (node (lf 1368199) (lf 1585320401457250336) (lf 1474612) (lf 1368199)) (node (lf 68723570810925) (lf 62129722695761) (lf 68723570810925) (lf 68723570810925)) (node (lf 8560226109437932765320) (lf 9445872510601273245884) (lf 8560226109437932765320) (lf 8560226109437932765320)))) (node (node (node (lf 13221568645) (lf 13893165199) (lf 17249050865) (lf 13221568645)) (node (lf 47830433718291) (lf 123709622395033) (lf 3391845) (lf 47830433718291)) (node (lf 12819243183) (lf 9003056068993060733092) (lf 12819243183) (lf 12819243183)) (node (lf 12819325087) (lf 2056419) (lf 12819325087) (lf 12819325087))) (node (node (lf 84122371432583) (lf 8855446076609906966728) (lf 3383707) (lf 84122371432583)) (node (lf 118757524668552) (lf 68725987057693) (lf 3473785) (lf 118757524668552)) (node (lf 1482931) (lf 16712016101) (lf 1482931) (lf 1482931)) (node (lf 17181425840) (lf 2039929) (lf 17181425840) (lf 17181425840))) (node (node (lf 97316511015049) (lf 1531274456545656852) (lf 3326265) (lf 97316511015049)) (node (lf 53328528793625) (lf 69825364418591) (lf 3506559) (lf 53328528793625)) (node (lf 1556646) (lf 139104396091565) (lf 1556646) (lf 1556646)) (node (lf 118210990497927) (lf 17114816699) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 46732801122309) (lf 122060220809414) (lf 3375445) (lf 46732801122309)) (node (lf 1417261) (lf 141302345474265) (lf 1835104) (lf 1417261)) (node (lf 12685107381) (lf 13577312605488242360368) (lf 12685107381) (lf 12685107381)) (node (lf 7315529805) (lf 1720444884831944766) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 13221798021) (lf 53331750412361) (lf 17248952545) (lf 13221798021)) (node (lf 47830836371463) (lf 8265118743802991411352) (lf 3309933) (lf 47830836371463)) (node (lf 16040452263) (lf 15637995687) (lf 16040452263) (lf 16040452263)) (node (lf 2089151) (lf 1728691) (lf 2089151) (lf 2089151))) (node (node (lf 110511187435657) (lf 6107603027) (lf 3522845) (lf 110511187435657)) (node (lf 102815008792731) (lf 139103322218709) (lf 3375485) (lf 102815008792731)) (node (lf 1466515) (lf 136904835899593) (lf 1466515) (lf 1466515)) (node (lf 55530505183301) (lf 140754200461544) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 936845489248256136) (lf 9003002018649834291348) (lf 3350935) (lf 936845489248256136)) (node (lf 53328528744465) (lf 140202833862871) (lf 109961632350236) (lf 53328528744465)) (node (lf 171531867422744) (lf 69826572574767) (lf 171531867422744) (lf 171531867422744)) (node (lf 1646665) (lf 1711436586065690684) (lf 1646665) (lf 1646665))) (node (node (lf 99516339626131) (lf 123709622509769) (lf 3490133) (lf 99516339626131)) (node (lf 11879686309) (lf 1153045214430691536) (lf 2064508) (lf 11879686309)) (node (lf 12685058205) (lf 9445818464107210014928) (lf 12685058205) (lf 12685058205)) (node (lf 14832771277) (lf 1153061709118554302) (lf 14832771277) (lf 14832771277))))) (node (node (node (node (lf 1204359) (lf 7449862223) (lf 17249067261) (lf 1204359)) (node (lf 99516071190661) (lf 136903762043033) (lf 3375457) (lf 99516071190661)) (node (lf 11611185293) (lf 13134568226422340206660) (lf 125356405981236) (lf 11611185293)) (node (lf 139100905971885) (lf 1007699) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 11208351879) (lf 53331750363153) (lf 3326211) (lf 11208351879)) (node (lf 2214797333) (lf 53332555817045) (lf 3457393) (lf 2214797333)) (node (lf 1369155862660497452) (lf 127558517047462) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12819341489) (lf 16712114357) (lf 12819341489) (lf 12819341489))) (node (node (lf 918828892453707908) (lf 14698586323) (lf 3326251) (lf 918828892453707908)) (node (lf 990895282651873428) (lf 69825498701915) (lf 3506557) (lf 990895282651873428)) (node (lf 1098981675319574692) (lf 68727060930637) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1630279) (lf 8523849851) (lf 1630279) (lf 1630279))) (node (node (lf 945853788618653843) (lf 1540282755446259734) (lf 3490121) (lf 945853788618653843)) (node (lf 125355869642884) (lf 53332555735073) (lf 1294366) (lf 125355869642884)) (node (lf 1548349) (lf 1974385) (lf 1548349) (lf 1548349)) (node (lf 12101532530700077006856) (lf 9445872513900345000124) (lf 12101532530700077006856) (lf 12101532530700077006856)))) (node (node (node (lf 9463472261) (lf 14966989007) (lf 17249067233) (lf 9463472261)) (node (lf 117110136348821) (lf 119311307448473) (lf 3490145) (lf 117110136348821)) (node (lf 1433647) (lf 9003074085041039229124) (lf 139651399532616) (lf 1433647)) (node (lf 69823216607263) (lf 2007267) (lf 69823216607263) (lf 69823216607263))) (node (node (lf 40133852209159) (lf 123709085556937) (lf 3449251) (lf 40133852209159)) (node (lf 119307280490633) (lf 68725987057749) (lf 3408249) (lf 119307280490633)) (node (lf 16174686381) (lf 62129454227529) (lf 16174686381) (lf 16174686381)) (node (lf 12752224432) (lf 16443547861) (lf 12752224432) (lf 12752224432))) (node (node (lf 96217938911367) (lf 1531274456545771588) (lf 3211577) (lf 96217938911367)) (node (lf 122058542669978) (lf 69825498701855) (lf 3408255) (lf 122058542669978)) (node (lf 12752142502) (lf 139104396091621) (lf 12752142502) (lf 12752142502)) (node (lf 118211393167559) (lf 17114833147) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 46732801155093) (lf 122060287959250) (lf 3293515) (lf 46732801155093)) (node (lf 163831125229612) (lf 1585320401323032608) (lf 1638472) (lf 163831125229612)) (node (lf 68723570810909) (lf 13577312605488510992464) (lf 68723570810909) (lf 68723570810909)) (node (lf 181425459019852) (lf 2089087) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 11074117765) (lf 14966972559) (lf 17249050849) (lf 11074117765)) (node (lf 47830836387863) (lf 136904298930329) (lf 3424613) (lf 47830836387863)) (node (lf 16040468655) (lf 9003074083391570215076) (lf 16040468655) (lf 16040468655)) (node (lf 17114325179) (lf 2056403) (lf 17114325179) (lf 17114325179))) (node (node (lf 110511187370119) (lf 8855378520966094717072) (lf 3178765) (lf 110511187370119)) (node (lf 14496768136) (lf 68725718556701) (lf 3506553) (lf 14496768136)) (node (lf 12550840499) (lf 15638241481) (lf 12550840499) (lf 12550840499)) (node (lf 17181409456) (lf 25233924200) (lf 17181409456) (lf 17181409456))) (node (node (lf 97316510998665) (lf 9003002018649834406084) (lf 3178813) (lf 97316510998665)) (node (lf 53328528793617) (lf 123710025195735) (lf 1179664) (lf 53328528793617)) (node (lf 12752142502) (lf 139104127590573) (lf 12752142502) (lf 12752142502)) (node (lf 14430101703) (lf 1144052860663316666) (lf 14430101703) (lf 14430101703))) (node (node (lf 86321931657363) (lf 123709622509781) (lf 3391829) (lf 86321931657363)) (node (lf 3288703013) (lf 1013431976714764496) (lf 1867876) (lf 3288703013)) (node (lf 12685107357) (lf 13577312604388730732592) (lf 12685107357) (lf 12685107357)) (node (lf 6241755205) (lf 1720444884026638398) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 4764917767) (lf 62128917192783) (lf 9482770506747171700960) (lf 4764917767)) (node (lf 1253401) (lf 6241869907) (lf 3211631) (lf 1253401)) (node (lf 16040583343) (lf 15235342503) (lf 16040583343) (lf 16040583343)) (node (lf 12819226783) (lf 1126034062429536434) (lf 12819226783) (lf 12819226783))) (node (node (lf 900799099506311300) (lf 5704933395) (lf 3162411) (lf 900799099506311300)) (node (lf 120407060603027) (lf 139103322218701) (lf 3391869) (lf 120407060603027)) (node (lf 4094074917) (lf 1117024664621449416) (lf 4094074917) (lf 4094074917)) (node (lf 55531042054213) (lf 140754200461528) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 936845489248239752) (lf 1761367) (lf 3547567) (lf 936845489248239752)) (node (lf 1351717) (lf 140202833862863) (lf 116558702215196) (lf 1351717)) (node (lf 4228358203) (lf 1648379043718479918) (lf 4228358203) (lf 4228358203)) (node (lf 40136939708425) (lf 1711436586065559612) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 117110136283283) (lf 136904298930391) (lf 3359063) (lf 117110136283283)) (node (lf 12685025453) (lf 1876195) (lf 2080894) (lf 12685025453)) (node (lf 16980091061) (lf 9445818464107210014896) (lf 16980091061) (lf 16980091061)) (node (lf 13758931085) (lf 1153061709118423230) (lf 13758931085) (lf 13758931085))))) (node (node (node (node (lf 9798992004) (lf 7449731087) (lf 141304358969569) (lf 9798992004)) (node (lf 117108257235077) (lf 136904298930389) (lf 3408225) (lf 117108257235077)) (node (lf 15906218149) (lf 13134568226422340206628) (lf 131953475846196) (lf 15906218149)) (node (lf 139100905971869) (lf 811091) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 13356032135) (lf 62127843385361) (lf 3350935) (lf 13356032135)) (node (lf 1677893641) (lf 68725987057755) (lf 3482023) (lf 1677893641)) (node (lf 11879702673) (lf 130857051930790) (lf 11879702673) (lf 11879702673)) (node (lf 17248542909) (lf 16980549861) (lf 17248542909) (lf 17248542909))) (node (node (lf 87420906365063) (lf 14295916691) (lf 3211569) (lf 87420906365063)) (node (lf 990895282651824268) (lf 69825498701911) (lf 3539325) (lf 990895282651824268)) (node (lf 1098981675319574676) (lf 68727060930605) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 47834058006599) (lf 8389615675) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 1220629) (lf 119311441748167) (lf 3162443) (lf 1220629)) (node (lf 11745419399) (lf 1585320401457348688) (lf 116558836432926) (lf 11745419399)) (node (lf 68723570860085) (lf 62129856946281) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311039013061) (lf 9445872513899808129212) (lf 119311039013061) (lf 119311039013061)))) (node (node (node (lf 10000343173) (lf 16040730831) (lf 141304224751841) (lf 10000343173)) (node (lf 117110136283269) (lf 136903762026649) (lf 3514795) (lf 117110136283269)) (node (lf 7449600047) (lf 9003074085041039229092) (lf 139653278580836) (lf 7449600047)) (node (lf 1432179320012783646) (lf 2007251) (lf 1432179320012783646) (lf 1432179320012783646))) (node (node (lf 40133852209157) (lf 132506252353741) (lf 3482023) (lf 40133852209157)) (node (lf 10268868744) (lf 53332555767837) (lf 3424633) (lf 10268868744)) (node (lf 16174686353) (lf 66527500738633) (lf 16174686353) (lf 16174686353)) (node (lf 140750240579760) (lf 16443547829) (lf 140750240579760) (lf 140750240579760))) (node (node (lf 927837190414786694) (lf 1531274456545771540) (lf 3227961) (lf 927837190414786694)) (node (lf 122058542669966) (lf 69825364451359) (lf 3441023) (lf 122058542669966)) (node (lf 1556658) (lf 132507057823949) (lf 1556658) (lf 1556658)) (node (lf 13893181639) (lf 16980599003) (lf 13893181639) (lf 13893181639))) (node (node (lf 46731190509573) (lf 118761685926086) (lf 3342667) (lf 46731190509573)) (node (lf 1532077) (lf 123710025212113) (lf 1736788) (lf 1532077)) (node (lf 68723570745373) (lf 13577312605488510992432) (lf 68723570745373) (lf 68723570745373)) (node (lf 1794253) (lf 1720444884832075870) (lf 1794253) (lf 1794253)))) (node (node (node (lf 11074183301) (lf 16040714383) (lf 17249018097) (lf 11074183301)) (node (lf 47830433718279) (lf 136903761928345) (lf 3457381) (lf 47830433718279)) (node (lf 12819226791) (lf 9003074085041038983332) (lf 12819226791) (lf 12819226791)) (node (lf 1564847) (lf 2056371) (lf 1564847) (lf 1564847))) (node (node (lf 84122371432581) (lf 1728595) (lf 3522833) (lf 84122371432581)) (node (lf 118757524668552) (lf 139103322218715) (lf 3187075) (lf 118757524668552)) (node (lf 12148170899) (lf 16712081641) (lf 12148170899) (lf 12148170899)) (node (lf 1613893) (lf 141303956283609) (lf 1613893) (lf 1613893))) (node (node (lf 114910844559497) (lf 8117540287063797563540) (lf 3211583) (lf 114910844559497)) (node (lf 53328528777241) (lf 140202833862875) (lf 1245208) (lf 53328528777241)) (node (lf 8120606745) (lf 1957999) (lf 8120606745) (lf 8120606745)) (node (lf 14430036103) (lf 2072701) (lf 14430036103) (lf 14430036103))) (node (node (lf 99516071190675) (lf 136903762043093) (lf 3424597) (lf 99516071190675)) (node (lf 4094042157) (lf 1153045214564942040) (lf 1966192) (lf 4094042157)) (node (lf 16980091067) (lf 132507192107185) (lf 16980091067) (lf 16980091067)) (node (lf 7315628109) (lf 141304358985919) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 9597689991) (lf 53331750412305) (lf 3195139) (lf 9597689991)) (node (lf 1677910037) (lf 104576584825608357357961242) (lf 3342703) (lf 1677910037)) (node (lf 16040452239) (lf 16040648871) (lf 16040452239) (lf 16040452239)) (node (lf 17114325167) (lf 16980582645) (lf 17114325167) (lf 17114325167))) (node (node (lf 9887797121271134814221) (lf 6107619411) (lf 3195179) (lf 9887797121271134814221)) (node (lf 981886983818403986) (lf 139103322218653) (lf 3416479) (lf 981886983818403986)) (node (lf 4094074901) (lf 1941613) (lf 4094074901) (lf 4094074901)) (node (lf 55530236715013) (lf 136905574121688) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 1204243) (lf 47834326425623) (lf 3211591) (lf 1204243)) (node (lf 125906229502117) (lf 9371954918371161194702) (lf 117658213859356) (lf 125906229502117)) (node (lf 4228341787) (lf 17114734831) (lf 4228341787) (lf 4228341787)) (node (lf 57729796874309) (lf 1711436585126035516) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 86321931657349) (lf 123709622509721) (lf 3424599) (lf 86321931657349)) (node (lf 11879686285) (lf 1876069) (lf 109963242962996) (lf 11879686285)) (node (lf 12684992669) (lf 8892402629997261095088) (lf 12684992669) (lf 12684992669)) (node (lf 7449747535) (lf 1153061708313116862) (lf 7449747535) (lf 7449747535))))) (node (node (node (node (lf 1089541) (lf 100949364644900102929432590) (lf 17249067257) (lf 1089541)) (node (lf 117110136316053) (lf 123709622493337) (lf 3440993) (lf 117110136316053)) (node (lf 12684992653) (lf 13134568226422339960868) (lf 136351522422836) (lf 12684992653)) (node (lf 1564735) (lf 811059) (lf 1564735) (lf 1564735))) (node (node (lf 891803995215036551) (lf 62128917192721) (lf 3391749) (lf 891803995215036551)) (node (lf 2214797321) (lf 53332555816989) (lf 3252619) (lf 2214797321)) (node (lf 16174686383) (lf 1908841) (lf 16174686383) (lf 16174686383)) (node (lf 17248542897) (lf 16980549845) (lf 17248542897) (lf 17248542897))) (node (node (lf 96216999387271) (lf 14430134419) (lf 3326257) (lf 96216999387271)) (node (lf 34636696870927) (lf 53332690001951) (lf 3359103) (lf 34636696870927)) (node (lf 1098977826827436180) (lf 68726792429613) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 47833655336967) (lf 8523833435) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 46731190509587) (lf 122610110881991) (lf 3195211) (lf 46731190509587)) (node (lf 1433767) (lf 1585320401457348640) (lf 139648580960286) (lf 1433767)) (node (lf 68723570860061) (lf 62129856946257) (lf 68723570860061) (lf 68723570860061)) (node (lf 8560262142083443769540) (lf 9335178535360133824700) (lf 8560262142083443769540) (lf 8560262142083443769540)))) (node (node (node (lf 11074084997) (lf 14966972615) (lf 17249050873) (lf 11074084997)) (node (lf 7822230220957683957892) (lf 136904298930377) (lf 3539297) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 8707908163813707907236) (lf 139654083887216) (lf 11879702695)) (node (lf 1564859) (lf 2007219) (lf 1564859) (lf 1564859))) (node (node (lf 40133852274697) (lf 132506252353681) (lf 3547567) (lf 40133852274697)) (node (lf 14496768148) (lf 68725987057741) (lf 3449251) (lf 14496768148)) (node (lf 1080961229026328720) (lf 66528037642313) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 17181425852) (lf 16443416757) (lf 17181425852) (lf 17181425852))) (node (node (lf 82209907429036952849072140) (lf 1531270608053633044) (lf 3309881) (lf 82209907429036952849072140)) (node (lf 53328528793629) (lf 69825364418639) (lf 3473791) (lf 53328528793629)) (node (lf 1458342) (lf 132507057823917) (lf 1458342) (lf 1458342)) (node (lf 14430052551) (lf 16980598971) (lf 14430052551) (lf 14430052551))) (node (node (lf 46732801187861) (lf 122060287959238) (lf 3359055) (lf 46732801187861)) (node (lf 12483674284) (lf 141302345490649) (lf 1753174) (lf 12483674284)) (node (lf 11658617006051033448476) (lf 13577312605488510795824) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 14631420108) (lf 1720444884832075838) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 13221666949) (lf 1712209) (lf 17249018081) (lf 13221666949)) (node (lf 47830836371475) (lf 9150593986187843240136) (lf 3178861) (lf 47830836371475)) (node (lf 11745419407) (lf 16040927399) (lf 11745419407) (lf 11745419407)) (node (lf 1564831) (lf 1859763) (lf 1564831) (lf 1564831))) (node (node (lf 110511187370117) (lf 5839167571) (lf 3522841) (lf 110511187370117)) (node (lf 87421711769747) (lf 123709890928845) (lf 3219847) (lf 87421711769747)) (node (lf 1532083) (lf 16712016073) (lf 1532083) (lf 1532083)) (node (lf 46734412161093) (lf 141303956185305) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 936828446616682632) (lf 9003002018649834406036) (lf 3244351) (lf 936828446616682632)) (node (lf 53328528777233) (lf 123710025162959) (lf 1277980) (lf 53328528777233)) (node (lf 20938948632) (lf 69826572574799) (lf 20938948632) (lf 20938948632)) (node (lf 963883583378350214) (lf 1711436586065690716) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 117108257235091) (lf 119311441764505) (lf 3473749) (lf 117108257235091)) (node (lf 7315365933) (lf 1153045214564909264) (lf 2031736) (lf 7315365933)) (node (lf 12685058221) (lf 132507191877809) (lf 12685058221) (lf 12685058221)) (node (lf 7315496973) (lf 1153061709118554334) (lf 7315496973) (lf 7315496973)))) (node (node (node (lf 11208302727) (lf 62128917192781) (lf 3227907) (lf 11208302727)) (node (lf 2214797335) (lf 14967070875) (lf 3375473) (lf 2214797335)) (node (lf 1450033) (lf 130857454813382) (lf 1450033) (lf 1450033)) (node (lf 17114325151) (lf 16712114405) (lf 17114325151) (lf 17114325151))) (node (node (lf 95117487743109) (lf 5839151123) (lf 3244331) (lf 95117487743109)) (node (lf 1286173) (lf 139103053717661) (lf 3441021) (lf 1286173)) (node (lf 11363464594523139899412) (lf 68727060930661) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 954875284611965060) (lf 140754200363224) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 10403094675) (lf 1540282755446358086) (lf 3408201) (lf 10403094675)) (node (lf 125905692565637) (lf 9371950412022486253726) (lf 125354795368476) (lf 125905692565637)) (node (lf 12819341499) (lf 140203907735727) (lf 12819341499) (lf 12819341499)) (node (lf 12101532530700077023300) (lf 9445872513900345131228) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 99516339658901) (lf 136903762043081) (lf 3359067) (lf 99516339658901)) (node (lf 15906250925) (lf 59930430971973) (lf 116560312827956) (lf 15906250925)) (node (lf 16980091053) (lf 9445818463007429755056) (lf 16980091053) (lf 16980091053)) (node (lf 7449731143) (lf 1148555359906676926) (lf 7449731143) (lf 7449731143))))))
set_option maxRecDepth 65536 in
private def p231610 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5060a0838f0291 0xfc2288c1310299 0x8dc13045138786 0xf5c1c1824a8a2b) (w 0x10ac21684bf08ee 0xcac1838493092a 0x3ba216c33f0376 0xfc20c9c193033a)) (q (w 0x102c17c44938706 0x124625e84908a2f 0xf961f4838907c9 0x5121f4c2c704c5) (w 0x132423d451982f2 0x147625e84ba8a37 0x14861eb851f890a 0x4640a9452385ce))) (q (q (w 0xc3c1c5831482a7 0x47608e804c861f 0x70218ac39307ed 0x94c12b834b002e) (w 0x90c1d383cd07be 0x9641c682548383 0x95611b824c8487 0x96603a80830009)) (q (w 0x12e41a5c4c9098d 0xb441c9c3db07e2 0x72c13743a78786 0x4dc05e41cb85ae) (w 0x24c1f440bd8272 0x6440cd80ee879b 0x131c26484a88323 0xf2c20183e28337)))) (q (q (q (w 0x11ec264847087bf 0x13b414384f087d3 0x14962648482850f 0xd741fc4527898e) (w 0x14ae0d081508a53 0x11ca296c1a10299 0x149423d452f897a 0x10a424282ea8a4b)) (q (w 0x1234245453188e6 0x14ce1ce83ba8917 0xfb229ac4af08e9 0xf8229bc25f0706) (w 0x74413745398796 0x13b404384e883a3 0x127e264849e8a77 0x7ac220848108d5))) (q (q (w 0xe74283444181d6 0xe8c27445078752 0x80410285368a7b 0x8160cf81b08403) (w 0x110e07584250885 0x53229bc1990299 0xf3c077453f8272 0x15060988144879f)) (q (w 0x3e40774543875e 0x6160c281448a8b 0x11e2298c53104a1 0x12bc2564479891a) (w 0x152629784aa8a8f 0x131a2a5c3c707e1 0xeca24fc3ef093e 0xe241fd44c78a92))))) (q (q (q (q (w 0x4c41d481848a9b 0x153e0c081b2830b 0xef22a8c4af097d 0x43c0d545538742) (w 0x1cc0024555822a 0x1566057807d0aaf 0xb722adc07d0169 0x334064820f053e)) (q (w 0xb7614483bc853f 0x12bc23e455d8742 0x118625784608abf 0x158e0f08561890e) (w 0x10fc2b2c4a7083d 0x159423445678002 0xf4a2b2c1eb0002 0xe6c0a683d382c2))) (q (q (w 0x148417245698272 0x10a425d83da8a43 0x147e28f83da8ad7 0x97a0a3c131028d) (w 0x12f422f456d858a 0x15c60ef856f88e6 0x108a2b9c52707e1 0xd9c1f64423884a)) (q (w 0x12e426682e507ae 0x11f4218842b0906 0x3ba212c25f08f6 0xf0c1eb4431826e) (w 0xab4037824c8aeb 0x15e60c781ae8aef 0xb9a28fc51f05cd 0x3441e685258a4a)))) (q (q (q (w 0x99c0d084e309de 0xe241fb83f90582 0x70c15583b9077e 0x68626a831d0632) (w 0xc641dc83a109d9 0x3ba0d0c1a104cf 0x123423143cd87a2 0x10de217843687a3)) (q (w 0x6cc0d8817d0321 0x123629a84be88c7 0xcf40da83d704a2 0x22bdc30d0622) (w 0x15ea20fc421083e 0xe7c1854421873e 0x6860d084fa8afb 0x8dc12683e90ad9))) (q (q (w 0x77c10b83788aff 0xcf419f830109ea 0x10ac22f84bf07ae 0x94423984750852) (w 0x36c21084f30376 0x134c06c82ea8603 0xdec1bc812d042e 0x121425f83d7067a)) (q (w 0x11cc23a84290856 0x6ec216825109ea 0xee21bcc06b0556 0xc041bc84f3073e) (w 0x15fc27781cf09d6 0x70c03581a10786 0xaac18d831d0632 0xee20d0c4d504ce)))))) (q (q (q (q (q (w 0x6860d083190a7a 0x99e27e81bb0a05 0x532180c4430939 0x13ca1bcc0e70862) (w 0x15a2210c4eb0376 0x6400281bf03da 0x50a00cc57d061a 0x1ac27441bf8262)) (q (w 0x4dc0b0839a885b 0x58607380ef06f2 0x10ac23a842d04a1 0x1412218c3d7097e) (w 0x11ce281833f082a 0x13cc19f841509e9 0x62218c431093b 0x10b42bd4019873e))) (q (q (w 0xe7c00c8161020a 0xc6401282350862 0xf0c1f583d50636 0x6211ac249039e) (w 0x661cf83bd04ca 0x12fc1eb833d0862 0x8d412584750856 0xf5418d8319004a)) (q (w 0x9240e783c307d6 0x4141328160846b 0xe7c2be8311077a 0xc6411a81b50842) (w 0x8d615581cf0636 0x3aa132c42f0891 0x117c0ef442d8ace 0x12ec19582210852)))) (q (q (q (w 0x99c20a83d70a0a 0x99e15584fd08e6 0x8d60d0823509a9 0x58200cc0250031) (w 0x3740708005048e 0x51a070c39f0622 0x6d4184825100ca 0x12fc215847501c2)) (q (w 0xc64012833d07ae 0xf0c1cf82ab0636 0xc641f58019046a 0xf540e782490636) (w 0x38620384fa8033 0x94200cc1a10032 0xcac11081bb0ae2 0x101c285850f0a1a))) (q (q (w 0x10fc0754161882a 0xc46246824c8613 0x58218dc3810605 0x58615581cf0386) (w 0x10ac25f849d07ad 0x7aa1eac2ab08ea 0x1084128442988d2 0xf561e182ab07aa)) (q (w 0x5820b8c17101dd 0x640d081cf07aa 0xf5c28e845e82c3 0x88419f81bb03be) (w 0x137c27084d90656 0x5e42a043d58556 0xe8c1e181c307aa 0x6840e78235082a))))) (q (q (q (q (w 0x58403480650032 0x1294251401989aa 0xbac1b9848902c3 0x68400c80e0846b) (w 0x108600a81448033 0xe74215c40f0771 0x8c6118805a885f 0x10ae1ce83190855)) (q (w 0x6aa218c3530619 0x10ac27c443f832e 0xfe200cc0190893 0x61c288445f8332) (w 0x6600c84ee88d3 0x15fc2b680a30a49 0x70c0708237058a 0x13e40d082ab0032))) (q (q (w 0x14942b6401989aa 0xf2c1fc40e1858a 0x11ce11b856c8343 0x66276842b0031) (w 0x532003c007083d 0x65c14f442b871e 0x13bc16284fa853f 0x91409c839a88eb)) (q (w 0x84414f84e28737 0xb8404984a383a6 0xba406884a28977 0x132424184f50442) (w 0x70c25d826308f6 0x74c23a84ef05c2 0x105420381cd09d6 0xe8418c83b909aa)))) (q (q (q (w 0x9d41de41cd8032 0x7341d081d70947 0xb7401283190032 0x6618c80190742) (w 0xef20e6c28d0aa5 0x65c21542dd8506 0x13662ac84da8977 0x147a26dc2ab0562)) (q (w 0x137226fc16b019e 0x2bc0e780650afe 0x13642ac841507aa 0xe7c0e184db09be) (w 0xb2c1e183b50742 0x9425d84e309f6 0x13ba1dac4490032 0x6418c83bd0506))) (q (q (w 0x12ee16283d5876a 0x7f4086830106b5 0x144c07b836702ca 0xf5c1ed82e507da) (w 0x12bc25c8483099a 0x11cc23d847d0992 0xf540b2c2ab0786 0x7f622481c30976)) (q (w 0xa540eb8211053d 0x7341de84e50506 0x641708319004a 0xf5a0fec1fd076a) (w 0xb140b2429f8542 0x70c0b284ec8603 0x7340fe82cb0892 0xb7427780190632))))))) (q (q (q (q (q (q (w 0x13ec1da80190632 0x7f61cf83bc82cb 0x132029c0530159 0x101c0b242dd822e) (w 0x9ae1c6826a82cb 0x140a1dac3a30779 0xf0c1de839f04ce 0xed40e184070a12)) (q (w 0x73427f42678506 0x73c14183b504ce 0x59422480190632 0xf0c162842484cf) (w 0x101c20a85090a0a 0x140427f82ab046e 0x99c0b284490386 0x59618c8019039a))) (q (q (w 0x15020b8c17702e1 0x57c1bc42678746 0xe8c0a3810101de 0x59412c826701ce) (w 0x147a0a3c019004a 0xc04274415f81ae 0x13ec14181c309de 0x75c10783f709da)) (q (w 0xe241d18283052a 0x940e683b9077e 0x112400c831d0632 0xa4c1df4019828e) (w 0x95424683da828f 0x5960b5806f0566 0xdb20e6c3a10945 0x4940b841d7893e)))) (q (q (q (w 0x64a107c1b1035e 0x9560d781b30252 0x50a133c27b0775 0x3fc1f0839501f2) (w 0xed6159824c8603 0xa161d082850775 0x15bc0f143d5882e 0x5cc0774425849e)) (q (w 0x3ee0d881af01f6 0x9b2210c421037d 0xb641fd4247848e 0xfa412644498332) (w 0x5f407743e98a2a 0xc441ed447382e6 0x50a188c3c30566 0x3b6076813301c6))) (q (q (w 0x31223dc025029d 0x12bc250447d8206 0x6cc0ca8472891b 0x11cc2bc449f8362) (w 0x127c095812701de 0xaec11582f88943 0x6cc09581908457 0xb5c17b42bb835e)) (q (w 0xdc2ad42298452 0x5ac15983a685af 0x128e19f83d8874f 0x6641fc83170295) (w 0x9b418c814e895f 0x125625284948977 0x1296059800d015d 0xefa0fec33103f9))))) (q (q (q (q (w 0x43c0d844d9866a 0x6cc094819089b7 0x4a40d944dd835e 0x83c0ce819302e2) (w 0x65409580ee841f 0x13860d781b3031e 0x139624f812708e5 0x12b227ec0e70295)) (q (w 0xecc1ed84ff8aa2 0x146c25445018786 0x141615985008a07 0x9820cdc19b0765) (w 0x140e11b83b30a06 0x52a284c18f01dd 0x66c289450b8332 0x3400781408337))) (q (q (w 0x11262058448801b 0x14361d985490499 0x5c40df85450365 0x145608885448a1f) (w 0x1452191c0210645 0x6cc0a281490266 0x140e16885028293 0x5c2211c4230001)) (q (w 0x136c0a54525824e 0xe2422f44db832a 0x6c40ca817088bf 0x4540a7453d8366) (w 0xed208ac1310a22 0x12b2263c237098e 0x12ac1d9448d891a 0x15160878150895b)))) (q (q (q (w 0xfe22a4c1990a21 0x105c1dd4551879a 0x5d407745538746 0x1bc1da455982fe) (w 0x156408981a0876b 0x159e1ca83f88ab7 0x6c2089c4db0226 0xfa226dc1950a8a)) (q (w 0xd5419243e9846e 0x15a60cb81508a8b 0xff41fd835f0799 0x14f429284e0879b) (w 0x5dc09581b28a4b 0x5ec0a481ae8adb 0x15be16885128293 0x4e009810301c5))) (q (q (w 0x72a071c2150239 0x1fc28c411d84f2 0x8561d284308397 0x83a0c1c1830601) (w 0xb3c100420f8816 0xb3e15884de8403 0x20d4c1a90ab5 0x109c0044001883a)) (q (w 0xc0621d80ea8013 0x7aa075c43d01d5 0x119c0f5441d88ca 0x10c623581ea884f) (w 0x81a0f5c46d03d5 0x11fc14e420788de 0x81e2648206853b 0x2214ec4c90539)))))) (q (q (q (q (q (w 0x116c21c4009897a 0x10d622d84348873 0x1072180c4b50601 0x12dc000441d896a) (w 0x3ae25b80ea8003 0x1132213c4b7084d 0x1204218443b894e 0x10f622c84468863)) (q (w 0x60a223c45908a1 0xde40a841838752 0x7060f681c086f3 0x14a20d4c1a30351) (w 0x214002444d8712 0x71c20f407780ee 0x2161308263047e 0x8941d9848d06e5))) (q (q (w 0x6740d8423f865e 0x14220d4c5590352 0x6cc0d781250252 0x11660ca81b088a3) (w 0x116e2288559024a 0x50a0d4c1a9035d 0x560768133002a 0x6bc0c1811101de)) (q (w 0x312076c1490366 0xf5a009c1410026 0x124428e83050702 0x8ec11c85648223) (w 0xab403485308287 0xf8c07f83ce80d3 0x9d41dd414987ca 0xf2c1fd423b8742)))) (q (q (q (w 0x5ec1d480ec8797 0x4cc00a814481db 0x4a409280ee802b 0x4ce161854a824b) (w 0x51610d821f03d5 0x7aa10dc0150249 0xbac17482a90592 0x65c0a6421f828a)) (q (w 0x93a1f1c131079f 0xb0c173446580ca 0x66427344678546 0x124c126446b832e) (w 0x1214241852f0696 0x119c10f446d85ce 0x7ec0948042843f 0x7ee04582568087))) (q (q (w 0xd5c1e482a90881 0x4cc1f983f105ca 0x119e20183ca84af 0x106a0a2c4430289) (w 0x110e0d981ab0332 0x59e0b383c507b5 0x14e211ac2210469 0xd440c943c58806)) (q (w 0x11be218849886a3 0x150221ec43d03d5 0x6fa23fc3a902f6 0xfc2240c3a902f6) (w 0x3d41ec448d8792 0xc6c1ec4347868e 0x7ee12081fa8637 0x78a24cc2cb0335))))) (q (q (q (q (w 0x12d617484a78ac2 0x92a25bc56305d5 0x64c1e642398472 0x64c2a843cd8812) (w 0x12f6204812b024e 0xebc0bc808b0a81 0xc5618a82688117 0xf5a264c1c304dd)) (q (w 0x14bc28e824b05fe 0xb24161843089bf 0xb2620085388587 0x3ba200c2ab05cd) (w 0xfe2218c12b024e 0xb92273c51f0782 0xd6412b44a7894e 0x1ee03d800484af))) (q (q (w 0xfb2284c48b05cd 0x149e17385198a4e 0xf341af82c109cd 0x6b40b1817702e2) (w 0x13b40fd84d682ef 0x139e2a383b283f7 0xfd41e94529890e 0xfd619b83be87a7)) (q (w 0x10342994531882e 0x101620283ba881b 0x75a298c2910a61 0x14320ebc33f0786) (w 0x4740f7450d846e 0x13b4037850d09de 0xaf415c82b509ae 0x3fc19483e50542)))) (q (q (q (w 0x3bc27081b309ea 0x13a40ca818f0ab2 0x14c427b84f301da 0x12076c2910456) (w 0x2cc03a811d8066 0xccc186422b815e 0xd4c07c83e10722 0x63c2ac80ef0366)) (q (w 0x104c07683a5032a 0x2cc039811c81db 0x91a08ec2d7015e 0x13b41d384ef039e) (w 0x2cc019800500ee 0x47426b84a5015e 0xad60c3819909f6 0x8ac01b80830169))) (q (q (w 0x3b427c82b509d2 0x1205ac4e30522 0x129405980330a7e 0x156205ac0b50522) (w 0xb72076c1af09b6 0x3240a880cb0426 0xe4002805f032e 0x129405780b30066)) (q (w 0xdb202fc291016a 0x1205ac355064e 0xa8428640c9803e 0x11440c1812e8427) (w 0x5ec292853d09b6 0xa4c20641838826 0x23c001803a8457 0xe25280af0166)))))))) (q (q (q (q (q (q (q (w 0x654047c0ff025d 0xaf40d784e107ca 0x104c22d854f0302 0x3b60cb80ec8523) (w 0xa0d4c1990351 0x8403b40038492 0x90405780b304da 0x7b40e0823284db)) (q (w 0xbd4105826d05be 0xc27682b905f2 0x6cc04783e48007 0x23e22d84db0ab2) (w 0x5d42ac843108b1 0xcbc109417589c2 0x1bc0ba84f5011e 0xc13e828709de))) (q (q (w 0xa4426b80ed0352 0x8ac27b841308b6 0x13ac170818309d2 0x594277400380be) (w 0x13b4039824709ae 0x7c03b80050632 0xd540eb406f829e 0x23e0fe832509e6)) (q (w 0x17c19d82930165 0x51c1d984f681db 0x124427d84ab0816 0xcfc251831b0786) (w 0x105c1df41478376 0x1fc26b41838526 0xf5c27482b30282 0xc1c1c080db0276)))) (q (q (q (w 0x12b20d4c1630606 0x12fc0a381a90922 0x3b40c184f709ce 0xcfc02f84eb0376) (w 0xc27c84f509e6 0x51e14380b281db 0x51a076c2e101da 0xe7c1dd414785c2)) (q (w 0x3ea0d4c293082e 0x706205819909b6 0x61c0cb856f09c5 0x13ec07481d782a2) (w 0x1f41a580050382 0xecc26b84a900e6 0x2cc13e84ef098e 0x2b400184f900ca))) (q (q (w 0x3b40a381a909ee 0xcbc0c184f680fb 0x13ac27a807d064e 0x139426b407d80be) (w 0x3b629284e902ca 0xc27c83c30832 0x51e277841909c2 0x10641e180ed09c1)) (q (w 0x6c41a7819281db 0xd7425e41a986f6 0x7f60cc81b08383 0x82e03e84190382) (w 0x9f414380ed09dd 0x1f410584fb0166 0x1f600184f905c2 0x141426b84db08e5))))) (q (q (q (q (w 0x65c0d7420b82c6 0x14401d420b8416 0x1460d380cd003a 0x13cc19f81bb060d) (w 0x1440d5819101ba 0x13ac006814101b6 0x2c00e8004801b 0x31406180b7019a)) (q (w 0x13a40b284d7032e 0x45c0a8400b801a 0x141406684d708e6 0xbbc0058163034a) (w 0x13d4248820b05e2 0x13dc1d980ed0956 0xf0c03e82930156 0x2e02f800309f2))) (q (q (w 0x1cc002801f0ad1 0xc27c84c709ae 0x2bc03284a500fa 0xe3c1dd400d8016) (w 0x135a00ec417029a 0x8dc0b1817d0622 0x23c1c583ba80a3 0x13d401d801f0042)) (q (w 0x6cc15d84dd023e 0x740c3819100a2 0x19400684f7082e 0x13e402f80af094a) (w 0x2e005807d0006 0x4e418480070009 0x7c1bc814d01e2 0x61c0c5818902a2)))) (q (q (q (w 0x140c0cd8099012e 0x1bc057400785a2 0xeec274838f094a 0x105c14983c30aa6) (w 0x138c00384f70306 0xc27c807d0016 0x60c13e84ba800f 0x105c133838d071e)) (q (w 0x322005c00709de 0x12940a681510272 0x9f40cd8187001b 0x61c13e800c803b) (w 0x1072037c07d00a3 0xd242718497059a 0x3dc0db81bb0576 0x14041eb81e302c6))) (q (q (w 0xbd417b82a1042e 0x14741e184f50832 0xecc25983d10956 0x13240f0408f8582) (w 0x13ac13e807d0052 0xa7c179409780be 0x23c04b821706ce 0xb0403783ef0406)) (q (w 0x14741a583d1003a 0xecc25584a90966 0x13bc13e800b09ee 0xa402f84eb000e) (w 0xc27c83c300fa 0x84252803a800f 0x15aa005c2fb063e 0xfbc0d984cb02c6)))))) (q (q (q (q (q (w 0x2c1e1835506ee 0xbdc02882a1045e 0x2e13e841905ea 0xc8a00ec22d03dd) (w 0xd341874051803e 0x3e007801103de 0x4b40f7834d06fd 0x74028800f0076)) (q (w 0x9f4114800b05a6 0x13cc0a382fb0832 0x13dc197832d09ea 0x13ac00383270306) (w 0xc27c807d00be 0x7041ae81a8800f 0xcb427a800b89e6 0xc9c0c184f7065e))) (q (q (w 0x3e205805f09d6 0x19c03681c70859 0xacc0b381e1068a 0x135c112823f098e) (w 0x5c40bc84d30216 0xf44255851d041e 0x11ca008c3b30966 0x13a41da84d70226)) (q (w 0x47c11b81a30022 0x12ac297840b03fa 0x6640d740118766 0x13d4275840b0022) (w 0xa4c1cf8404803b 0x7f40e0801c8077 0x13e402f803b09ee 0x102c03e80290006)))) (q (q (q (w 0x7600384fb001e 0xcfc12a823f09a5 0x47c0e084f50022 0x13e403e802903fa) (w 0x13ec007840b0006 0x13cc02f84eb000e 0x102c2574011803a 0x60c2028389071e)) (q (w 0x13ec00884f70526 0x83418a4011800e 0x70402a82330412 0xbdc17a81f903fa) (w 0x44277827d05b2 0x17c00384fb0816 0x3e4189400780fa 0x13cc17d81930712))) (q (q (w 0xcf419f83fd07ee 0xdc41b981b506aa 0x102c17b821703c6 0x7c1924011823e) (w 0x90c279807705f6 0x6d40e18355067e 0x78c0f0837106e6 0x76014821705da)) (q (w 0x7428b82b703dd 0xa400882d505b6 0x12c41e88161023e 0x70427a83b30966) (w 0x13ac205800f03fa 0xa1c276807d00be 0xc27c82e1000e 0x1dc00f81d6801f))))) (q (q (q (q (w 0xecc254834b015e 0x14403b80ae8023 0xc9c19684f305f6 0x17c27584ef0022) (w 0x13b403e800309f2 0x13ec1708007050e 0x13b413684f7001e 0xf541708007050e)) (q (w 0xeea001c00709da 0x7c0a74007880e 0xfca007c0770166 0xba4241834b0a8a) (w 0x66427d4011858a 0x61c06b82230022 0x84275815109a6 0xe5c019801f0062))) (q (q (w 0x9b400784ef0166 0x135c03b800309e2 0xbec028400f8102 0x2ba008c32d09e6) (w 0x146c130400f801e 0xf0c167401d8906 0x7600e82e6803f 0xeea014c0e902a1)) (q (w 0x14a4174403b881e 0x6b41ba83c480a3 0x1560d0835f0ab2 0x132a00fc2cb003d) (w 0x5ac28983c30ad6 0x34059405f8562 0x19e20181a0801b 0xeca036c17f06f1)))) (q (q (q (w 0x10440ba406f865e 0x14203ec4f500ef 0xea028c32f0442 0x23e27c803b873a) (w 0xaac28f813d08d9 0xc42ab40978786 0x2bc252809989a6 0x25c26b80d30166)) (q (w 0x61c00784ed003e 0x7e0cb84e30596 0xc278803b09f2 0xee006819909f6) (w 0x13ec001801f09e1 0x135a00fc00d0332 0x25e06780d30132 0x474275805100f9))) (q (q (w 0x25c23682ad09ae 0x2cc05784a500ca 0x13dc00f84f90596 0x65c27d84e30076) (w 0x13c400681870332 0x3600784ed0006 0x134c08f822706e5 0x2ba007c2550366)) (q (w 0x7e00684e900fe 0x2ba01dc0310165 0xee01d807d84b2 0x25e2b68193035d) (w 0xee06b803b09a5 0x3404cc54909d1 0xecc1938010816f 0x88c17584870a8e))))))) (q (q (q (q (q (q (w 0xc401984d309d6 0x11a423640118162 0xec03e801100ca 0x840594011855a) (w 0x44160847504de 0x13b405b84fb00fa 0x34274801f09ae 0x149a008c00309e2)) (q (w 0xd0c18482c306b2 0x59c1ed83d702da 0xab410f84850a3a 0x105426c40218786) (w 0x13ec01d802109ea 0x23c27683a3000e 0x56422784470876 0x7c26b801109ee))) (q (q (w 0x13a400184f10136 0x21c0574007801a 0x1e00684e9000e 0x135a006c0370159) (w 0xaac15684f9030a 0x13c4003828b09da 0xcc05640118006 0xce07183fe803f)) (q (w 0x72c0b1815f09ad 0xee23f84f90a82 0x144c0cd84df0995 0xeb428884f3030e) (w 0xe41e184d30076 0x2b427c84fb08ea 0x1409a847f0a92 0xa2c2768237003e)))) (q (q (q (w 0xa5427b828109de 0x3400184f1000e 0x10c02b40118022 0x138c0f4804500b2) (w 0x35c067821709a6 0x97c17382e50386 0x89c27a403b89ae 0x35c0d782eb0812)) (q (w 0x11402584d302e2 0xb1c271819f019a 0x121401d82c108ea 0xc9c238852f0a36) (w 0x14156850d049a 0x20c03f807509ae 0x13c400880650156 0xa2c27682370006))) (q (q (w 0xa5427b828109de 0xca42794011800e 0x194189850d0087 0x2b4084810103ca) (w 0xdc27a844300b6 0x38c2018129007e 0xfec077800506ba 0x4e4011811707fe)) (q (w 0xe541c78397026e 0x138c296852b019a 0xb1423a82c708d6 0xa2c27684f10582) (w 0xa5427b828109de 0x33c1e784e2806f 0x14039806109ae 0xa60cb8028807f))))) (q (q (q (q (w 0x16a013c0e9004d 0x63c07781250082 0x9c011804702a2 0xa427180d309a6) (w 0x7a400b803f0076 0xb9c17281c3042e 0x14bc28d848504be 0x1434126832708e2)) (q (w 0x13b411b80650156 0x13dc14084ef0516 0x7fc0e44017852a 0xd2c00083f308ba) (w 0x11b400d848300e2 0x34c070801d05ce 0x65c0cc84e309f6 0x134c11b814d030e))) (q (q (w 0x2b402e81390072 0x7c27481d9000a 0x13b414084ef002e 0xdc00b800d0516) (w 0x4dc0a6400189e2 0x5e0d5800d824a 0xe5409780ff07cd 0x5440a685550037)) (q (w 0x10ac0d784110356 0x110200fc181002e 0xfc40ff83590792 0x146c1a5825f07e6) (w 0x6d423280c4804f 0xbec10a830b0206 0xc9c19484f306a6 0x9c23884a90766)))) (q (q (q (w 0xeca014c0f1046e 0xa425483a50086 0x3c403b84f5004e 0x66407784fb08ea) (w 0x7c0c38195031e 0xa8c27c84d70302 0xa8415582a9055a 0x13bc11b80110002)) (q (w 0xa5414084ed09ee 0x1c00184f10516 0x122c12b83f28003 0xecc25484b30696) (w 0x134c06980508023 0x13b404080c50082 0x604110832f0022 0x63c07780f1030e))) (q (q (w 0x65c27182cb032a 0x127a00fc19909f6 0x13dc207839d0292 0x7e0c08195003e) (w 0x31407e8053025d 0x5c00d814c804f 0x54200bc1810356 0x10ac0c080170aaa)) (q (w 0xd8c27584f1003e 0x74c02680cc802f 0xb2c13884e303aa 0x122c09282e50582) (w 0x12cc2aa8399026e 0xcbc1d98151029a 0x103c27d84f7052e 0x8840d781ab0806)))))) (q (q (q (q (q (w 0xa840c084f109d6 0x4200dc017057e 0x3aa008c221065e 0x440ab844b091a) (w 0x120c1a583f306b2 0x13ec16580f105ca 0x63c0cc84e301de 0x6c0c38197032a)) (q (w 0x5c15082bf09da 0x13ac11080070136 0x5e00184f10002 0x13a4283840f0a1d) (w 0x3c4008857709ee 0x14bc0ca818f01de 0x120c1a58493090a 0xb2c11080cf05d2))) (q (q (w 0x13ec0c3819709c6 0x1bc27b40118332 0x151c00884ed051a 0xb2c06782e9090e) (w 0x65c0cc84e309f6 0x35c02840118442 0x1b40d5800d09a6 0xb042338474801b)) (q (w 0xa3413b84f7001a 0x4a40d5400d8022 0x8442ac80ef009a 0xb2c27180cd022e) (w 0x9418e806709f6 0xb9200dc2c104e2 0x4dc00d801f8a52 0xa5c0a8814d0732)))) (q (q (q (w 0x4411083b1065e 0x13ac00684ed055a 0xf2c23a401b89e2 0x14bc24282e50582) (w 0x8dc28884e90aee 0x13dc141840f09de 0x3427682ad0036 0x1c00b84d70022)) (q (w 0x13c400084eb0442 0xb041fd400d8006 0x121427d82e5080e 0x59429783c10786) (w 0x4611b82b1076a 0x13bc008851109d1 0x4614684ed0506 0x138c27d80cf0041))) (q (q (w 0x10ec00881970332 0x55c276844f088e 0x1c04d83b1051a 0x13e400084eb0442) (w 0x4600184f1001a 0x13ec06782cb00a1 0x5e0cb819909c6 0x7b408380350461)) (q (w 0x4e405e81ab000a 0x1241bc814d0252 0x33406581510046 0x35c06784d309c6) (w 0x14a417282eb0582 0x4427b832f002e 0x8841b180bf0562 0x3427c800109d6))))) (q (q (q (q (w 0xca008c00309e2 0x534092841b072a 0x2e42398443035e 0x3340658023022e) (w 0xc74138401782a2 0x13ec1ca839907fe 0xb1c16584ef029a 0x13c4160801709c6)) (q (w 0x8841b1801f02a2 0x4426b800309e2 0x13ac27b832f001a 0x21421440178002) (w 0x5f401384428037 0x2040a8837901ce 0x5c15082ab09da 0x135c00184f106c6))) (q (q (w 0x5e00684f90022 0x664271849909f5 0xcbc00b8187032e 0x13ac00184f109ee) (w 0x5e00684f90002 0x101c19e857509f5 0xcc417d83b90616 0x6d40dd84f3073e)) (q (w 0x1214297851d0496 0x7e11b82ab05ca 0x6bc295810f08e5 0x101c0cc84e3093e) (w 0x13b400f8475058e 0x5c141828d09de 0x3427c801109ae 0x1c00184f10442)))) (q (q (q (w 0x812006c00109d6 0xb1c1e684e30256 0x4627782c108ea 0x66422683350771) (w 0x61c02f4017882a 0x127c0d884e909ae 0x88c269812d0a4a 0x5c27d8415003e)) (q (w 0x5c03b84f8802f 0x105427784ed0022 0x13ea008c283051a 0xf0c193832d0016) (w 0x14742a383db0766 0xac41728485090e 0x13840b184a109ae 0x4427b807709f2))) (q (q (w 0x61c02f84fa8017 0x6c40fe84e909ae 0x134c09685250942 0x1dc27c800b0446) (w 0x4275800d09ea 0x2e00184f1000e 0x17c274853b0a85 0x5e1248187034a)) (q (w 0xde41aa810906f9 0x12e4193834b07da 0x6ac0b183db0a02 0x13ec1e182b1002e) (w 0x85c20884f90812 0x5e11184d3025a 0x53407281390009 0x7e0d5847302a2))))))))) (q (q (q (q (q (q (q (w 0xf4c1d582fb0735 0x18c19680bb09e6 0x140cd82450272 0xd400f8031030e) (w 0x5c26b8081015a 0x13dc11184d3025a 0x13ec20884f90022 0xa8423e40178812)) (q (w 0xbec1a782e5061a 0x1344279848b0756 0x144c0778327065a 0x6540c781a50336) (w 0x13ec20884f9030e 0x5f40d5401f8812 0x7c27a83790256 0x4427b80170102))) (q (q (w 0x14ec2a0401f89ea 0x58c0b583ab09d2 0x147419683db09e6 0xac417284850a52) (w 0xf0c00b801f09ae 0x104420484f909f6 0xa5c12484f70016 0x13ac00684f50022)) (q (w 0xc27880070002 0x4dc21881b08017 0x8e42374017829a 0x7c410c81dd0692) (w 0x147424583d705ca 0x132c26880f10a5e 0x66c28980ef065a 0xaac0c38195031e)))) (q (q (q (w 0x37c186401f8786 0xde4074834f000a 0x544193832d09e6 0x14040b181aa8043) (w 0x4e4010c4310042 0x5341c78397026e 0x1dc27c82ab003e 0x4427b827709da)) (q (w 0x102400b401f89ea 0x7c27d40178332 0x3427a800b002e 0x13c4003800109d6) (w 0xaac010400b8006 0xe3c1cb81370272 0x13b403b814d09f2 0x11d42718277032e))) (q (q (w 0x4427b83eb0596 0xfec1ca814c8023 0x4427d81990812 0x3427a800b0582) (w 0x13ac003800309e2 0x34c27140018002 0x6bc12a819f09a6 0xc7c00c83208007)) (q (w 0xa8415881fa800f 0x3608d81528017 0x13a2008c08d00f5 0x426a81550116) (w 0x12240b0800e802f 0x13d419f822105d2 0xe841dc8003066a 0xac426b801709ee))))) (q (q (q (q (w 0x142a007c2ab09da 0x7e07383610ace 0x3c0be84730326 0xa2427582b109ae) (w 0x101c1dc83bb064e 0x135c00b84f70742 0x3e15582b109da 0x121423980030801)) (q (w 0x93422f852f001a 0x13a4277806b046e 0x13b41c783a304fe 0xcdc2ae83b9077e) (w 0x101c007800109aa 0xee41c78536801b 0x47c11a4021880e 0x7c2398003035a))) (q (q (w 0x66419a84f5067e 0x8419384eb080e 0x262006c00f001a 0x3400fc4f702aa) (w 0x14a2006c00109aa 0x2d41fc40218652 0x8427b83a30772 0xf040cc81ad023e)) (q (w 0x25c27a833f07ae 0x12240b084850a3a 0x3426b80d505ce 0x8e007800109aa) (w 0x102427b802109e9 0x49c0bb4021880e 0xf740ce833f09ea 0x1474011816302e2)))) (q (q (q (w 0x3541738021090a 0x426a800d09ae 0xd7427a4023801e 0x66419f83c107f2) (w 0x13a40b583dd07b6 0x121428e80210046 0x3426b80d505ce 0x3600084d5001e)) (q (w 0x3e0b9812508c5 0xc27184d309ae 0x135406880d901aa 0xcc41dc40038002) (w 0x101c011c39f0043 0x135a006c00d09e6 0xaac15884ed002e 0x1354006801e802f))) (q (q (w 0x4640a8400d8002 0x5fc2ac819300ce 0xd5408f836c804b 0x6642018067035a) (w 0x9e19e832709ea 0x584013835100a9 0xf7c15082e70912 0xe741dc80250592)) (q (w 0x3427c84030006 0xe00084d5003e 0xa841e0857305cd 0x34408283e507c2) (w 0x6540c784e301de 0x13ec0a68187032e 0x4c41d484810006 0x426a815509d2)))))) (q (q (q (q (q (w 0xd641e48144801b 0xfcc09983f105d2 0x12a4259834b0916 0x37427983290766) (w 0x138c07780d101e2 0x61c0cb8195031e 0x3420884f50a22 0x13a400184fb0902)) (q (w 0x3600084d502aa 0x138c26880d10a11 0x7e0c381970a26 0x6ac269812d09e9) (w 0xb9c17280d906d2 0x151c24583d70766 0x132c26684d10a3a 0x13e400b801f0786))) (q (q (w 0x135400184fb001a 0x4b420d40258002 0x3640d781ab09a6 0x13e400b801f05c2) (w 0xc27d84f7001a 0xd6a013c00109aa 0x13b2014c365043a 0xbfc00a8069075e)) (q (w 0x5600084d505fa 0x13c03280c70181 0xd241d681f70a82 0x134c014801509e6) (w 0x554274812d0862 0x13d4086800109aa 0xd9409181ab06ca 0x125c1d9818d02de)))) (q (q (q (w 0x111422a849b08a6 0xc0421c84350a8e 0x56c247848701d6 0x148c28f82e701ee) (w 0x144c1f6810d004e 0xf0c00b801f004a 0x13ec0aa800d09f2 0x426a84f70006)) (q (w 0x5c06a851e801b 0x5e427c84d70786 0x13a4006816302f6 0x426a84f702aa) (w 0x1a006c00309f6 0xd54279833105f6 0x6bc24e800785fa 0x149c00f852302c6))) (q (q (w 0xf0c28f800109aa 0x5600184fb001a 0x5e1ce840f0041 0x6ec12880a5094d) (w 0x71411e801a803f 0x12dc00e81bd0372 0x146c052809d03c6 0xb9c24384610906)) (q (w 0x4340ae818c8037 0xf1c099829d0a4e 0x97420f84570852 0x24c0488095038a) (w 0x123c21b80a9096e 0x8617384830696 0x8405081db04c5 0x120c28d81bd0372))))) (q (q (q (q (w 0x10a200dc01b05ce 0xe1411e83030682 0xb40e2801d010a 0x6c25381df0142) (w 0x7c276823b09de 0xcd427584f50442 0x13cc1dc8327066e 0x13e4207839d002e)) (q (w 0x124428d8461002a 0x121424184870a5e 0x13ec00084d505ce 0x10a200ac00d0006) (w 0xe1414d830303ea 0x5e1308085038a 0x13b427c840f0475 0x13a200dc2a9055e))) (q (q (w 0x128c00583070276 0x103c27c83c3067e 0x9241d0823b04ea 0x2e006800309f6) (w 0xe0c0a1835707d9 0x6c00584ed049e 0x11840ef801709de 0x124428e851b0696)) (q (w 0x294015802d0a5e 0x121424184870142 0x135411082e9096a 0x3400184fb0002) (w 0xcd427a400b802a 0x34193800b002f 0x24404a84228037 0x7621481eb010a)))) (q (q (q (w 0xde41f280ff0359 0x4cc26b81870302 0x81a00fc2a1054e 0x146c1ab81c50402) (w 0x7c27c40218696 0xd2c010801d054a 0x88417484830a36 0x8ec277833509ea)) (q (w 0xc27d800109aa 0x6f400a81f3001a 0x7e00d81bb09da 0x120c28d80210039) (w 0x88412082e909de 0x13e427a8253054a 0x7c2078415076e 0x6ec0de84ed0742))) (q (q (w 0x135400d81b503e6 0x3400184fb0002 0xa6200dc0150542 0x7e1dc83bf0742) (w 0x6f401082af0039 0x884195800b054a 0x103c20a84f909ea 0x426a851b003e)) (q (w 0x76400a800d05c2 0xc27d825b0036 0x13d420a801e8017 0x2c24182e90442) (w 0x34170800104b6 0x13e2005c01b03b2 0x73427682ab085e 0x3400d800b09de))))))) (q (q (q (q (q (q (w 0xcc40e6400b802a 0x103c27c82ab09da 0x1c1f6401b8046 0x88417484830696) (w 0x105427c84f50786 0xcc400f4021881e 0x840ec82e10002 0x2c27980150036)) (q (w 0x2e00184fb001a 0xee200dc1250365 0x13ac006839d066e 0xa241dd401f8016) (w 0x13e415584ed0742 0x13ac00a800d003e 0xcdc2ae401f8016 0x13e4010c2ab09da))) (q (q (w 0x2c275801f081e 0x79a005c00d002a 0xfa4277827f039e 0x15742768251036a) (w 0xf5c25f8535066e 0x561e1821705c6 0xf0c00a80210a41 0xd6421e8120802b)) (q (w 0xdac1b980f506ae 0x133c28e81610946 0x13a200fc3c30996 0x9941c38179027e) (w 0x64426283050356 0x3c41a380f501e6 0x5841b9811f0242 0x86c0d54021892a)))) (q (q (q (w 0x3c40b4819109d2 0x56c289402582c6 0x130425180250882 0xd6421384450042) (w 0x7c1e184d306ae 0xe8400f83ed09e6 0xa9415782ab09da 0x13ac110832b0a42)) (q (w 0x364279849d002a 0x344271809f0146 0x135400580d509ae 0xf0c20a84f50002) (w 0x13ec006840f09f2 0xd2c1f640158006 0xf640b1843e803f 0x133c0b0836f023e))) (q (q (w 0x22010c3c307da 0x107400e8433007a 0x98417281c50536 0x13442af848b04c6) (w 0x36c1f684cb099a 0xc3427584ef036a 0xbec2ae81cd0616 0xcf41a283430662)) (q (w 0x28c06a80d90042 0x344271809f014e 0xf0c00084d50016 0x1c1cf840f09f2) (w 0x3420a84f5002a 0x1572004c00309f6 0x2411084eb0672 0x54006841509ea))))) (q (q (q (q (w 0xce413f83bc8013 0x1464172822109d6 0xf0c15583e909de 0x12e200ec007073e) (w 0x742768009003e 0x13d41e18015000e 0x13ec207841509f2 0x27c051800d0006)) (q (w 0xe00084d50016 0x135c001800f09b9 0x138c06c84d301aa 0x426a800b01a2) (w 0xb2c1f184e28007 0xb2c271400789f6 0x260cc819709f6 0xff41ca83170a15))) (q (q (w 0x2e20383b907f6 0x5441cc801904e1 0x1534005400d829a 0x3423a400b880e) (w 0xc16080090016 0x13a42a480068013 0xc00484f702aa 0x442001c00109aa)) (q (w 0x194255814101b6 0xca419f850d0766 0xecc27f83d6800f 0x13bc22484fb0786) (w 0xe2400184f1000e 0x13e419f83af09da 0xeb427983290752 0x13ba003c3a309ee)))) (q (q (q (w 0x66c16882c104e2 0x65c23d84fb09c6 0x53400281870332 0x135c009808900f2) (w 0xca400382a10566 0xeb4279838f071a 0xebc27683a909f2 0x1382003c3a309ee)) (q (w 0x13c400384f50832 0x65427e40078006 0x1e1c7800702e2 0x1092004c11502e1) (w 0x2e19884f30376 0x360c785150365 0x105c007c1bf0a22 0x24003800309e2))) (q (q (w 0x1c004800e8027 0x9e40dd84ea801f 0xb4424884ef060e 0xcfc1d9819b0956) (w 0x138c06e84f30652 0x61c0ca819701de 0xc278851101b6 0x13dc0df854909f6)) (q (w 0x4e00380090026 0x4c00ac18f0a21 0x104c20c84f909ea 0x13b400184f1001e) (w 0x1e40e880048027 0xacc0dd84d709d6 0x124408884ef060e 0x66c25582c105a2)))))) (q (q (q (q (q (w 0x13cc194833f0766 0x65c07784e301ba 0x542888187032a 0x6fc2a0842101b6) (w 0x13e427b84f50262 0x13c420984170832 0x13ec00480070006 0x3400984ed0a92)) (q (w 0x14440048007037e 0x90423d8268800b 0xb0416884ef04e6 0x66a006c00309e2) (w 0x3406e84f30652 0x65c0c784e301de 0x442888187032a 0x13d409881bf0a82))) (q (q (w 0x105c20c84f909ee 0x13ec002800f0826 0x13c400380090a92 0x5ac1c940058006) (w 0x6ca003c3c30566 0x24c1f482a10292 0xe742ac827b09de 0xa14276806b081a)) (q (w 0x13dc00184f1082e 0x65c271819502aa 0x426a800509d2 0x78c23084cc8013) (w 0xbc112832b0a26 0x6c25084d309ea 0x6ec00384d702fa 0x13c420b828509da)))) (q (q (q (w 0x61c0aa84f70006 0x63c077819909f6 0x135400284e9032a 0xa3c1fa40078002) (w 0x13c420b800709d6 0x13a40aa84f70006 0x1e00084d5000a 0x105c003802309e5)) (q (w 0x55427b800309e2 0x426a800509d2 0x1c00484f8800f 0x105c1358266800f) (w 0x138c16884ef04f6 0x13dc0cc84fb032e 0x135400284e902aa 0xb0400184f10002))) (q (q (w 0x4ec18d4007800e 0x11e424a84c3060e 0x3ec26b400988ee 0x39c00482510566) (w 0x13b403584eb0376 0xe3c0a58327050a 0x13cc19f83bf000e 0x13c420b83bb073e)) (q (w 0x13a40aa84f70006 0xcdc00084d5000a 0xc2788417077e 0x14274815509ee) (w 0xefc00b800109aa 0x13dc00184f1082e 0x135400284e902aa 0xcd427b400d8002))))) (q (q (q (w 0x135400284e902aa 0x10ac1dc400f8002 0x13c420b8007001e 0x13a40aa84f70006) (w 0x1e00084d5000a 0xcac004c009049d 0xe7c27981bb067e 0x8dc14784eb00d6)) (q (w 0xa14276827b09de 0x13dc00184f1082e 0x135400284e902aa 0x3400384f50002) (w 0x6ec19f8008801f 0x8dc14784eb00d6 0xa14276827b09de 0xc9c006800709ea))) (q (q (w 0x13c420b800f0772 0x13a40aa84f70006 0x2600084d5000a 0xee4004833109e5) (w 0xc2788417001e 0x14274815509ee 0x2a004c00109aa 0x116c269802f044a)) (q (w 0x13bc27a8327046e 0x9ec00383b909d6 0x13e4206839d051e 0xa14276806b0012) (w 0x13a40aa84f7082e 0x13c400084d5000a 0x6 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok231610 : (runProg 5 (evenMask 217) (s231610,get4 s231610 0) p231610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h80 h81 h84 h91 h96 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3981 u20 20) u84 84)
  have u33 := (R (R Z4020 u20 20) u84 84)
  have u97 := (R (R Z4021 u20 20) u84 84)
  have u53 := (R (R Z4028 u20 20) u84 84)
  have u117 := (R (R Z4029 u20 20) u84 84)
  have good : Claims4 f s231610 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1971 37),Z3291,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z498,Z2258,Z3756,Z498⟩,⟨(R u85 Z1107 85),Z2554,Z4040,(R u85 Z1107 85)⟩,⟨(R u96 Z1542 96),(R u57 Z2923 57),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨(R u65 Z118 65),Z2028,Z3322,(R u65 Z118 65)⟩,⟨(R u28 Z573 28),Z2329,Z3828,(R u28 Z573 28)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R u115 Z2642 115) u123 123),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u91 Z1598 91),(R u121 Z2975 121),(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨Z287,(R u121 Z2093 121),Z3524,Z287⟩,⟨Z693,Z2382,Z3877,Z693⟩,⟨(R Z1335 u92 92),Z2765,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R Z1761 u97 97),Z3105,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2193 u44 44) u59 59),Z3654,(R u65 Z440 65)⟩,⟨Z929,Z2435,Z3957,Z929⟩,⟨(R u85 Z1488 85),(R u115 Z2850 115),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z1843 u44 44),Z3206,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩⟩,⟨⟨⟨Z61,(R u101 Z1985 101),(R u96 Z3299 96),Z61⟩,⟨Z502,Z2263,Z3761,Z502⟩,⟨(R u85 Z1111 85),Z2586,Z4049,(R u85 Z1111 85)⟩,⟨Z1569,(R u121 Z2931 121),Z1569,Z1569⟩⟩,⟨⟨Z141,Z2045,Z3331,Z141⟩,⟨(R Z587 u44 44),Z2340,Z3858,(R Z587 u44 44)⟩,⟨(R u96 Z1222 96),Z2658,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u96 Z1647 96),(R u121 Z2979 121),(R u96 Z1647 96),(R u96 Z1647 96)⟩⟩,⟨⟨Z335,Z2117,Z3570,Z335⟩,⟨(R (R Z771 u75 75) u80 80),Z2390,Z3881,(R (R Z771 u75 75) u80 80)⟩,⟨(R Z1340 u92 92),(R Z2776 u53 53),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z1788 u33 33) u51 51),(R u57 Z3118 57),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩⟩,⟨⟨Z472,(R Z2217 u123 123),Z3665,Z472⟩,⟨(R u115 (R u91 Z982 91) 115),(R (R Z2460 u44 44) u64 64),(R (R Z4017 u20 20) u84 84),(R u115 (R u91 Z982 91) 115)⟩,⟨Z1518,Z2871,Z1518,Z1518⟩,⟨Z1867,Z3210,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1997 101),(R u96 Z3305 96),(R u65 Z65 65)⟩,⟨Z516,Z2267,Z3776,Z516⟩,⟨(R u85 Z1157 85),Z2591,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u96 Z1582 96),(R u121 Z2939 121),(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩,⟨⟨Z172,Z2058,Z3341,Z172⟩,⟨(R (R Z615 u75 75) u92 92),Z2345,Z3862,(R (R Z615 u75 75) u92 92)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u115 Z2675 115),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),Z3052,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩⟩,⟨⟨Z385,(R (R Z2143 u44 44) u58 58),Z3587,Z385⟩,⟨Z784,Z2401,Z3885,Z784⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2794,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩,⟨Z1800,(R u121 Z3144 121),Z1800,Z1800⟩⟩,⟨⟨Z479,(R (R Z2222 u75 75) u123 123),Z3707,Z479⟩,⟨Z1076,Z2473,(R (R Z4025 u20 20) u84 84),Z1076⟩,⟨(R u96 Z1527 96),(R Z2884 u64 64),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u37 Z1908 37),(R (R Z3234 u59 59) u64 64),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2016,(R u96 Z3310 96),(R u65 Z71 65)⟩,⟨Z530,Z2271,Z3816,Z530⟩,⟨(R u85 Z1168 85),(R u115 Z2630 115),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R u121 Z2944 121),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩⟩,⟨⟨Z185,(R u57 Z2070 57),Z3458,Z185⟩,⟨Z647,Z2367,Z3873,Z647⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2687,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1724,(R (R Z3100 u92 92) u123 123),Z1724,Z1724⟩⟩,⟨⟨(R Z404 u80 80),Z2169,Z3613,(R Z404 u80 80)⟩,⟨Z795,Z2414,Z3949,Z795⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z2815,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z1818,(R (R Z3180 u58 58) u64 64),Z1818,Z1818⟩⟩,⟨⟨Z491,Z2254,Z3713,Z491⟩,⟨(R u85 Z1103 85),(R Z2487 u80 80),(R (R Z4032 u20 20) u84 84),(R u85 Z1103 85)⟩,⟨(R u96 Z1538 96),Z2906,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u101 Z1933 101),(R Z3259 u123 123),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u37 Z1972 37),(R u96 Z3294 96),(R u65 Z25 65)⟩,⟨Z499,Z2259,Z3758,Z499⟩,⟨(R u85 Z1108 85),(R Z2562 u58 58),Z4042,(R u85 Z1108 85)⟩,⟨Z1544,(R u57 Z2924 57),Z1544,Z1544⟩⟩,⟨⟨(R u65 Z126 65),Z2029,Z3327,(R u65 Z126 65)⟩,⟨(R u28 Z577 28),Z2330,Z3829,(R u28 Z577 28)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R u115 Z2644 115) u123 123),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u96 Z1634 96),(R u121 Z2976 121),(R u96 Z1634 96),(R u96 Z1634 96)⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z2096 121),Z3525,(R Z298 u69 69)⟩,⟨(R Z720 u80 80),Z2385,Z3878,(R Z720 u80 80)⟩,⟨(R Z1336 u92 92),Z2767,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z1765,(R u57 Z3106 57),Z1765,Z1765⟩⟩,⟨⟨(R Z455 u75 75),(R (R Z2195 u44 44) u59 59),Z3658,(R Z455 u75 75)⟩,⟨(R (R Z932 u81 81) u84 84),Z2450,(R (R Z3963 u20 20) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1500,Z2859,Z1500,Z1500⟩,⟨(R Z1844 u44 44),Z3207,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u101 Z1986 101),(R u96 Z3300 96),(R u65 Z62 65)⟩,⟨Z504,Z2264,Z3762,Z504⟩,⟨Z1129,Z2588,Z4113,Z1129⟩,⟨Z1573,(R u121 Z2932 121),Z1573,Z1573⟩⟩,⟨⟨Z150,Z2048,Z3333,Z150⟩,⟨Z606,Z2341,Z3859,Z606⟩,⟨(R u96 Z1223 96),Z2659,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u121 Z2980 121),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩⟩,⟨⟨Z343,(R (R Z2138 u44 44) u58 58),Z3582,Z343⟩,⟨(R (R Z773 u75 75) u80 80),Z2392,Z3882,(R (R Z773 u75 75) u80 80)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2790,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z1796,(R u121 Z3132 121),Z1796,Z1796⟩⟩,⟨⟨Z475,(R (R Z2219 u75 75) u123 123),Z3668,Z475⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2461 u44 44) u64 64),(R (R Z4022 u20 20) u84 84),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1519,(R Z2880 u64 64),Z1519,Z1519⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3211,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z1999 101),(R u96 Z3306 96),(R u65 Z67 65)⟩,⟨Z519,Z2268,Z3778,Z519⟩,⟨(R u85 Z1159 85),Z2592,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u96 Z1583 96),(R u121 Z2940 121),(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨Z176,Z2060,Z3372,Z176⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z2348,Z3863,(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨(R u121 Z1268 121),(R u115 Z2676 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩⟩,⟨⟨Z391,Z2164,Z3598,Z391⟩,⟨Z786,Z2409,(R (R Z3900 u20 20) u84 84),Z786⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2797,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R u115 Z1808 115),(R Z3155 u117 117),(R u115 Z1808 115),(R u115 Z1808 115)⟩⟩,⟨⟨Z486,Z2250,Z3708,Z486⟩,⟨(R u21 Z1077 21),(R Z2483 u80 80),(R (R Z4026 u20 20) u84 84),(R u21 Z1077 21)⟩,⟨(R u96 Z1529 96),(R Z2885 u64 64),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u37 Z1910 37),(R (R Z3236 u59 59) u64 64),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2019,Z3311,(R u1 Z103 1)⟩,⟨Z565,(R u37 Z2281 37),Z3820,Z565⟩,⟨(R u85 Z1170 85),(R u115 Z2636 115),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u96 Z1587 96),(R (R u121 Z2945 121) u123 123),(R u96 Z1587 96),(R u96 Z1587 96)⟩⟩,⟨⟨(R Z190 u84 84),(R u57 Z2074 57),Z3517,(R Z190 u84 84)⟩,⟨Z651,Z2369,Z3874,Z651⟩,⟨(R u28 Z1299 28),(R Z2699 u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z1726,(R (R Z3101 u92 92) u123 123),Z1726,Z1726⟩⟩,⟨⟨(R Z405 u80 80),Z2170,Z3620,(R Z405 u80 80)⟩,⟨Z883,Z2416,Z3950,Z883⟩,⟨(R u21 Z1449 21),(R (R Z2829 u51 51) u53 53),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z1822,(R (R Z3181 u58 58) u64 64),Z1822,Z1822⟩⟩,⟨⟨Z495,Z2255,Z3716,Z495⟩,⟨(R u85 Z1104 85),(R u121 (R u115 Z2516 115) 121),(R (R Z4033 u20 20) u84 84),(R u85 Z1104 85)⟩,⟨(R u96 Z1539 96),Z2907,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u101 Z1938 101),(R Z3260 u123 123),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u37 Z1974 37),Z3296,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z500,Z2261,Z3759,Z500⟩,⟨(R u85 Z1109 85),(R Z2563 u58 58),Z4046,(R u85 Z1109 85)⟩,⟨Z1545,(R u57 Z2926 57),Z1545,Z1545⟩⟩,⟨⟨(R u65 Z130 65),Z2030,Z3328,(R u65 Z130 65)⟩,⟨(R u28 Z579 28),Z2332,Z3830,(R u28 Z579 28)⟩,⟨(R u96 Z1216 96),(R (R u115 Z2646 115) u123 123),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 Z1636 96),(R u121 Z2977 121),(R u96 Z1636 96),(R u96 Z1636 96)⟩⟩,⟨⟨Z331,(R u121 Z2100 121),Z3546,Z331⟩,⟨(R Z723 u80 80),Z2388,Z3879,(R Z723 u80 80)⟩,⟨(R Z1337 u92 92),Z2768,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z1770,(R u57 Z3112 57),Z1770,Z1770⟩⟩,⟨⟨Z459,Z2198,Z3661,Z459⟩,⟨(R u91 Z979 91),(R (R Z2456 u44 44) u64 64),Z3970,(R u91 Z979 91)⟩,⟨Z1507,Z2860,Z1507,Z1507⟩,⟨Z1855,Z3208,Z1855,Z1855⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1987 101),Z3302,(R u65 Z63 65)⟩,⟨Z505,Z2265,Z3763,Z505⟩,⟨(R u21 Z1144 21),Z2589,Z4147,(R u21 Z1144 21)⟩,⟨(R (R Z1574 u27 27) u32 32),(R u121 Z2933 121),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩⟩,⟨⟨Z156,Z2051,Z3335,Z156⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z2342,Z3860,(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨(R u96 Z1228 96),Z2661,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u96 (R Z1654 u92 92) 96),(R u121 Z2981 121),(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z2140 u44 44) u58 58),Z3583,(R Z349 u69 69)⟩,⟨(R (R Z775 u75 75) u80 80),Z2398,Z3883,(R (R Z775 u75 75) u80 80)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2791,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩,⟨(R u115 Z1797 115),(R u121 Z3137 121),(R u115 Z1797 115),(R u115 Z1797 115)⟩⟩,⟨⟨Z477,(R (R Z2220 u75 75) u123 123),Z3670,Z477⟩,⟨(R u85 Z1062 85),Z2463,(R (R Z4023 u20 20) u84 84),(R u85 Z1062 85)⟩,⟨Z1520,(R Z2881 u64 64),Z1520,Z1520⟩,⟨(R u101 Z1891 101),(R (R Z3232 u59 59) u64 64),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z2000 101),(R u96 Z3308 96),(R u65 Z69 65)⟩,⟨Z521,Z2269,Z3780,Z521⟩,⟨(R u85 Z1166 85),Z2593,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R u121 Z2941 121),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩⟩,⟨⟨Z178,Z2064,Z3399,Z178⟩,⟨(R (R Z617 u80 80) u92 92),Z2358,Z3866,(R (R Z617 u80 80) u92 92)⟩,⟨(R u121 Z1271 121),(R u115 Z2678 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1712,Z3090,Z1712,Z1712⟩⟩,⟨⟨Z398,Z2165,Z3608,Z398⟩,⟨Z790,Z2411,(R (R Z3922 u20 20) u84 84),Z790⟩,⟨(R u28 Z1410 28),Z2806,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u115 Z1811 115),Z3158,(R u115 Z1811 115),(R u115 Z1811 115)⟩⟩,⟨⟨Z488,Z2252,Z3710,Z488⟩,⟨(R u21 Z1078 21),(R Z2484 u80 80),(R (R Z4030 u20 20) u84 84),(R u21 Z1078 21)⟩,⟨(R u96 Z1530 96),Z2889,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u37 Z1913 37),Z3241,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2020,Z3319,(R u65 Z115 65)⟩,⟨(R u28 Z568 28),Z2299,Z3825,(R u28 Z568 28)⟩,⟨(R u85 Z1171 85),(R u115 Z2639 115),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u96 Z1588 96),(R u121 Z2973 121),(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩,⟨⟨(R Z271 u5 5),(R u57 Z2076 57),Z3519,(R Z271 u5 5)⟩,⟨(R Z669 u69 69),Z2371,Z3875,(R Z669 u69 69)⟩,⟨(R u28 Z1300 28),Z2753,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z1728,(R (R Z3102 u92 92) u123 123),Z1728,Z1728⟩⟩,⟨⟨Z406,Z2185,Z3644,Z406⟩,⟨Z927,Z2429,Z3951,Z927⟩,⟨(R u21 Z1461 21),(R u115 Z2837 115),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z1830,(R (R Z3184 u58 58) u64 64),Z1830,Z1830⟩⟩,⟨⟨Z496,Z2256,Z3719,Z496⟩,⟨(R u85 Z1105 85),Z2541,Z4038,(R u85 Z1105 85)⟩,⟨(R u96 Z1540 96),Z2908,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u37 Z1961 37),(R Z3262 u123 123),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z1983,(R u96 Z3297 96),Z35⟩,⟨Z501,Z2262,Z3760,Z501⟩,⟨(R u85 Z1110 85),(R Z2567 u58 58),Z4047,(R u85 Z1110 85)⟩,⟨Z1553,(R u57 Z2927 57),Z1553,Z1553⟩⟩,⟨⟨(R Z139 u75 75),Z2031,Z3330,(R Z139 u75 75)⟩,⟨(R u28 Z582 28),Z2333,Z3854,(R u28 Z582 28)⟩,⟨(R u96 Z1217 96),Z2647,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u96 Z1641 96),(R u121 Z2978 121),(R u96 Z1641 96),(R u96 Z1641 96)⟩⟩,⟨⟨Z332,(R u121 Z2106 121),Z3551,Z332⟩,⟨Z738,Z2389,Z3880,Z738⟩,⟨(R Z1338 u92 92),Z2771,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z1774,(R u57 Z3117 57),Z1774,Z1774⟩⟩,⟨⟨Z466,Z2201,Z3663,Z466⟩,⟨(R u115 (R u91 Z980 91) 115),(R (R Z2458 u44 44) u64 64),Z3980,(R u115 (R u91 Z980 91) 115)⟩,⟨Z1510,Z2862,Z1510,Z1510⟩,⟨Z1865,Z3209,Z1865,Z1865⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1995 101),(R u96 Z3303 96),(R u65 Z64 65)⟩,⟨Z510,Z2266,Z3764,Z510⟩,⟨(R u85 Z1156 85),Z2590,Z4164,(R u85 Z1156 85)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R u121 Z2934 121),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩⟩,⟨⟨Z159,Z2057,Z3339,Z159⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z2343,Z3861,(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨(R Z1231 u84 84),Z2664,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u121 Z2982 121),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩⟩,⟨⟨Z377,(R (R Z2141 u44 44) u58 58),Z3586,Z377⟩,⟨Z781,Z2399,Z3884,Z781⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2792,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩,⟨(R u115 Z1799 115),(R u121 Z3138 121),(R u115 Z1799 115),(R u115 Z1799 115)⟩⟩,⟨⟨Z478,(R (R Z2221 u75 75) u123 123),Z3680,Z478⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2467,(R (R Z4024 u20 20) u84 84),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1521 u32 32),(R Z2883 u64 64),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3233 u59 59) u64 64),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2011,(R u96 Z3309 96),(R u65 Z70 65)⟩,⟨Z525,Z2270,Z3810,Z525⟩,⟨(R u85 Z1167 85),(R u115 Z2627 115),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u96 (R u91 Z1585 91) 96),(R u121 Z2943 121),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩⟩,⟨⟨Z182,(R u57 Z2067 57),Z3439,Z182⟩,⟨Z645,Z2366,Z3868,Z645⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u115 Z2681 115),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1723,Z3095,Z1723,Z1723⟩⟩,⟨⟨(R Z401 u80 80),Z2166,Z3609,(R Z401 u80 80)⟩,⟨Z792,Z2413,(R (R Z3943 u20 20) u84 84),Z792⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z2814,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨(R Z1813 u97 97),(R (R Z3179 u58 58) u64 64),(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩,⟨⟨Z489,Z2253,Z3712,Z489⟩,⟨(R u21 Z1085 21),(R Z2486 u80 80),(R (R Z4031 u20 20) u84 84),(R u21 Z1085 21)⟩,⟨(R u96 Z1537 96),Z2895,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u37 Z1915 37),(R Z3258 u123 123),(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2025,Z3321,(R u65 Z117 65)⟩,⟨(R u28 Z571 28),(R u101 Z2317 101),Z3826,(R u28 Z571 28)⟩,⟨Z1182,(R (R u115 Z2641 115) u123 123),Z1182,Z1182⟩,⟨(R u96 Z1589 96),(R u121 Z2974 121),(R u96 Z1589 96),(R u96 Z1589 96)⟩⟩,⟨⟨Z285,(R u57 Z2080 57),Z3521,Z285⟩,⟨Z671,Z2374,Z3876,Z671⟩,⟨(R Z1313 u58 58),Z2764,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z1760 u97 97),(R (R Z3103 u92 92) u123 123),(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2191 u44 44) u59 59),Z3653,(R u65 Z437 65)⟩,⟨Z928,Z2434,Z3953,Z928⟩,⟨(R u85 Z1475 85),Z2841,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z1839 u44 44),Z3205,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨Z497,Z2257,Z3733,Z497⟩,⟨(R u85 Z1106 85),Z2553,Z4039,(R u85 Z1106 85)⟩,⟨(R u96 Z1541 96),Z2911,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u37 Z1970 37),(R Z3263 u123 123),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p231610 ok231610)
