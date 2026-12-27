import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (lf 8560118009301034123400) (lf 927851487757353094) (lf 132507191861423)) (node (node (lf 13490069641) (lf 10469531676) (lf 13490069641) (lf 13490069641)) (lf 1450033) (lf 7449862223) (lf 17114816731)) (node (node (lf 14496727176) (lf 15436415016) (lf 14496727176) (lf 14496727176)) (lf 12416622761) (lf 139103053766813) (lf 3244315)) (node (node (lf 1297071879269613584) (lf 15772221512) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 69823216607263) (lf 66528037642313) (lf 3522881))) (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 8560262142083443769540) (lf 132507192107217)) (node (node (lf 87420906365063) (lf 105563719991326) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783081) (lf 62127843385361) (lf 14093889002893577273406)) (node (node (lf 837756402579759250) (lf 131953475846196) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107355) (lf 14966972575) (lf 3162407)) (node (node (lf 55528894341157) (lf 2064614) (lf 55528894341157) (lf 55528894341157)) (lf 35738356162593) (lf 132506789388489) (lf 3490121))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 1925325) (lf 2056439)) (node (node (lf 936845489248239752) (lf 442403) (lf 936845489248239752) (lf 936845489248239752)) (lf 1466419) (lf 14698569875) (lf 3195139)) (node (node (lf 51131384569869) (lf 12885450816) (lf 51131384569869) (lf 51131384569869)) (lf 106115557187765) (lf 15504023779) (lf 3457327)) (node (lf 30239321546759) (lf 869299194305118384) (lf 909419) (lf 3490133))) (node (node (node (lf 891803995215036551) (lf 13087408144) (lf 891803995215036551) (lf 891803995215036551)) (lf 7449468967) (lf 14832771277) (lf 25233924200)) (node (node (lf 12147925139) (lf 1925283) (lf 12147925139) (lf 12147925139)) (lf 1387141674136125460) (lf 6241869851) (lf 3178765)) (node (node (lf 4228112411) (lf 1884355) (lf 4228112411) (lf 4228112411)) (lf 7084401006900703232156) (lf 1062975421309026468) (lf 3506487)) (node (lf 10920940888539839889416) (lf 4899512325) (lf 139104396091565) (lf 3293535)))) (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (lf 876589) (lf 40136939708425) (lf 8855513644349823500462)) (node (node (lf 9887797121270329483268) (lf 15436316700) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622097) (lf 14966989007) (lf 139105000063196)) (node (node (lf 118759605043336) (lf 136350717116456) (lf 118759605043336) (lf 118759605043336)) (lf 136902151184553) (lf 139103053652125) (lf 3522845)) (node (node (lf 417827) (lf 139651399532616) (lf 417827) (lf 417827)) (lf 106115691405471) (lf 13282196222757233557544) (lf 3260741))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 8560262142083443769480) (lf 132507057856689)) (node (node (lf 113810124955783) (lf 125354929586206) (lf 113810124955783) (lf 113810124955783)) (lf 132504104607919) (lf 14027448521) (lf 1148555360443678910)) (node (node (lf 981886983952621714) (lf 12885426230) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845856923) (lf 14967087321) (lf 3309863)) (node (node (lf 99517413531813) (lf 16643981419) (lf 99517413531813) (lf 99517413531813)) (lf 70922862567457) (lf 128108474212521) (lf 3244363))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 1053962173398220994) (lf 2056419)) (node (node (lf 417811) (lf 548899) (lf 417811) (lf 417811)) (lf 3959873587) (lf 22817767444) (lf 3293443)) (node (node (lf 103914386186389) (lf 15436611648) (lf 103914386186389) (lf 103914386186389)) (lf 139100906021045) (lf 55531981545509) (lf 3277107)) (node (lf 127005338443943) (lf 106115490054320) (lf 1958123) (lf 3424599))) (node (node (node (lf 40134925950981) (lf 15771762704) (lf 40134925950981) (lf 40134925950981)) (lf 91277957943850287122137102) (lf 15906480325) (lf 136905708339384)) (node (node (lf 12147925125) (lf 16644333688) (lf 12147925125) (lf 12147925125)) (lf 103915996881045) (lf 12765696389844770185242) (lf 3244303)) (node (node (lf 104464276209806) (lf 1925315) (lf 104464276209806) (lf 104464276209806)) (lf 35738356244535) (lf 9076870068535266394278) (lf 3195197)) (node (lf 92919941079177) (lf 97926681079912863791333380) (lf 8855504637150434525356) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 876603) (lf 12101424440460528091144) (lf 62129856716849)) (node (node (lf 112710479093893) (lf 136349911810076) (lf 112710479093893) (lf 112710479093893)) (lf 62125695672361) (lf 16040714439) (lf 139104060407996)) (node (node (lf 10404368998033204142098) (lf 105565196386356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 6376087583) (lf 3244321)) (node (node (lf 1466531) (lf 131956697071716) (lf 1466531) (lf 1466531)) (lf 140200686117023) (lf 128108608659625) (lf 3211591))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 745549) (lf 8892402629997261095088)) (node (node (lf 18143082831881) (lf 131951999451166) (lf 18143082831881) (lf 18143082831881)) (lf 106114751766673) (lf 14027432137) (lf 9408965512754617893054)) (node (node (lf 51129237069845) (lf 15301640246) (lf 51129237069845) (lf 51129237069845)) (lf 33539064504349) (lf 122060556402896) (lf 3457321)) (node (node (lf 125905424130181) (lf 17046683755) (lf 125905424130181) (lf 125905424130181)) (lf 11806492703664705601568) (lf 136904835670185) (lf 3359055))) (node (node (node (lf 319495) (lf 85771570872336) (lf 319495) (lf 319495)) (lf 15906218125) (lf 7315529805) (lf 1126035161941164210)) (node (node (lf 1220629) (lf 13422362659) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 22952001606) (lf 3416479)) (node (node (lf 990895282651873428) (lf 136352327729216) (lf 990895282651873428) (lf 990895282651873428)) (lf 139101174472885) (lf 13134568226422340206628) (lf 3424565)) (node (lf 1384489) (lf 811075) (lf 62129722662989) (lf 3178845))) (node (node (node (lf 9740205152082650513412) (lf 139647641436176) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 16040468655) (lf 15906480269) (lf 2056315)) (node (node (lf 253959) (lf 17046986878) (lf 253959) (lf 253959)) (lf 846776247694688404) (lf 16846119067) (lf 3522833)) (node (node (lf 122058542669966) (lf 16644595832) (lf 122058542669966) (lf 122058542669966)) (lf 35738356211743) (lf 9076870067985174806694) (lf 3162431)) (node (lf 97318121808009) (lf 1026932878448541828) (lf 13503584177088541573198) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 12101532530700077006856) (lf 111225898279995991999184944)) (node (node (lf 25840603766799) (lf 10940039198) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446953) (lf 8781650092566125265038) (lf 69827243532351)) (node (node (lf 102815008792731) (lf 125356405981236) (lf 102815008792731) (lf 102815008792731)) (lf 8254906427) (lf 12913288357382577569822) (lf 3178789)) (node (node (lf 55528357437477) (lf 1884267) (lf 55528357437477) (lf 55528357437477)) (lf 1144019871287689390) (lf 136904835915977) (lf 3375433))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 4094009357) (lf 876623) (lf 1007715)) (node (node (lf 82209907429036952849072140) (lf 11274616867) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030800529) (lf 16174948553) (lf 70926621089857)) (node (node (lf 51131384602653) (lf 16107044918) (lf 51131384602653) (lf 51131384602653)) (lf 33538661785629) (lf 14899937488) (lf 3260715)) (node (node (lf 8412490009117514285188) (lf 139654083887216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421881) (lf 9150666052579047833768) (lf 3342673))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (lf 3288719375) (lf 7315628109) (lf 2039929)) (node (node (lf 3557007381) (lf 1884195) (lf 3557007381) (lf 3557007381)) (lf 33538661834773) (lf 16711885001) (lf 3383707)) (node (node (lf 2214846479) (lf 13423370312) (lf 2214846479) (lf 2214846479)) (lf 103915996946589) (lf 130307766132901) (lf 3359031)) (node (lf 26940786663433) (lf 1859779) (lf 139104396091621) (lf 3293533))) (node (node (node (lf 110512261111943) (lf 92369446043676) (lf 110512261111943) (lf 110512261111943)) (lf 12819226767) (lf 6376005711) (lf 13946306040904549089338)) (node (node (lf 14563844233) (lf 11274838056) (lf 14563844233) (lf 14563844233)) (lf 4228309031) (lf 6241755165) (lf 3211543)) (node (node (lf 35736342732817) (lf 17047249022) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956063) (lf 62129454227497) (lf 3375425)) (node (lf 6789194545579406164104) (lf 12027628456416746422278) (lf 132507192058063) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (lf 8560118009301034107016) (lf 1035941177349128326) (lf 140203773452495)) (node (node (lf 13490266249) (lf 13087506460) (lf 13490266249) (lf 13490266249)) (lf 35737416622121) (lf 6375989263) (lf 17114816699)) (node (node (lf 14497022100) (lf 11275165736) (lf 14497022100) (lf 14497022100)) (lf 136901614280873) (lf 16980353229) (lf 3277083)) (node (node (lf 1335331) (lf 131954818023496) (lf 1335331) (lf 1335331)) (lf 96111964126363120197550110) (lf 66528037642281) (lf 3547567))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 7969930299079227113608) (lf 132507192107185)) (node (node (lf 96217938927759) (lf 10603749406) (lf 96217938927759) (lf 96217938927759)) (lf 97318524493969) (lf 12396716465226540220488) (lf 14093889002892771967038)) (node (node (lf 981871590655615122) (lf 136351522422836) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325083) (lf 17114587295) (lf 3211559)) (node (node (lf 55528894275589) (lf 17047535742) (lf 55528894275589) (lf 55528894275589)) (lf 70922862583857) (lf 132506789388457) (lf 3539273))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (lf 11879686285) (lf 1794255) (lf 2023651)) (node (node (lf 1204243) (lf 1335350) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 119860928987282) (lf 3227907)) (node (node (lf 85835946946058649289785356) (lf 13087801408) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115557187741) (lf 1876069) (lf 3522863)) (node (lf 10846892702916925472774) (lf 106115624304824) (lf 876643) (lf 3539285))) (node (node (node (lf 1122313) (lf 109960827043856) (lf 1122313) (lf 1122313)) (lf 4228243471) (lf 15906513101) (lf 206716776947816)) (node (node (lf 99516339626131) (lf 16107044899) (lf 99516339626131) (lf 99516339626131)) (lf 1387137825643986964) (lf 8255168603) (lf 3244301)) (node (node (lf 6375858207) (lf 876611) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401697964) (lf 1062977070777794724) (lf 3522871)) (node (lf 10920940892388331929608) (lf 6778626117) (lf 132507057627309) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (lf 483375) (lf 44535120453641) (lf 9372026984762365821102)) (node (node (lf 9887797121271134789636) (lf 10469859356) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 62126769446959) (lf 16040730831) (lf 139105000063164)) (node (node (lf 1269787) (lf 16912810024) (lf 1269787) (lf 1269787)) (lf 16711688377) (lf 1135028616763637916) (lf 3522847)) (node (node (lf 811043) (lf 15436906596) (lf 811043) (lf 811043)) (lf 140200686117051) (lf 132506789404901) (lf 3293509))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (lf 3288703013) (lf 8560262142083443753096) (lf 132507057660081)) (node (node (lf 113811198828687) (lf 15436333086) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849681) (lf 132505178595529) (lf 1148555360443547838)) (node (node (lf 1286173) (lf 548918) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 14967087313) (lf 3326247)) (node (node (lf 125905692598437) (lf 16644923512) (lf 125905692598437) (lf 125905692598437)) (lf 70922862469153) (lf 136905372803273) (lf 3260747))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (lf 15906218149) (lf 1679437) (lf 2056403)) (node (node (lf 10403094675) (lf 1597475) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 22817570836) (lf 3318163)) (node (node (lf 121506572230805) (lf 12885778496) (lf 121506572230805) (lf 121506572230805)) (lf 139100906021021) (lf 57731139018789) (lf 3309875)) (node (lf 127004935774343) (lf 1597507) (lf 1925347) (lf 3490135))) (node (node (node (lf 40134926016521) (lf 131951059927056) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 13758931085) (lf 136905708208312)) (node (node (lf 810733704834072708) (lf 2064419) (lf 810733704834072708) (lf 810733704834072708)) (lf 846777897163571364) (lf 14967087323) (lf 3293455)) (node (node (lf 122056462254222) (lf 16107044931) (lf 122056462254222) (lf 122056462254222)) (lf 35738356244511) (lf 8781695141208057757862) (lf 3244349)) (node (lf 101716705222823) (lf 125907840344261) (lf 1957999) (lf 3195235)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 99135754491495030974873608) (lf 70926084186161)) (node (node (lf 918828891648401540) (lf 16912711708) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605713) (lf 16040845519) (lf 2089087)) (node (node (lf 10404369013426366930962) (lf 12080144436) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228358203) (lf 8523604047) (lf 3277089)) (node (node (lf 1859747) (lf 136354743648356) (lf 1859747) (lf 1859747)) (lf 140200551866527) (lf 136905372803303) (lf 3227975))) (node (node (node (lf 78582687194285503361908741) (lf 3539321) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4094009381) (lf 876621) (lf 1085498367919390896)) (node (node (lf 82208726765350394861289480) (lf 136350046027806) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132504104607917) (lf 132505178579145) (lf 70927023808625)) (node (node (lf 51131384569883) (lf 1884214) (lf 51131384569883) (lf 51131384569883)) (lf 35738221977645) (lf 122060556402896) (lf 3522857)) (node (node (lf 125906229502117) (lf 17047576702) (lf 125906229502117) (lf 125906229502117)) (lf 96718788228421268288176160) (lf 9150666052579048063176) (lf 3178833))) (node (node (node (lf 581639) (lf 9663963152) (lf 581639) (lf 581639)) (lf 1433647) (lf 6241755205) (lf 17114800375)) (node (node (lf 1946329107) (lf 13423108168) (lf 1946329107) (lf 1946329107)) (lf 12550824083) (lf 16711885001) (lf 3514795)) (node (node (lf 990895282651873420) (lf 16913006656) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115557073053) (lf 13134550210374361710628) (lf 3473717)) (node (lf 26940786663461) (lf 1614019) (lf 62129722662957) (lf 3195229))) (node (node (node (lf 9731907719) (lf 86871887822876) (lf 9731907719) (lf 9731907719)) (lf 12819226791) (lf 8707854109071898083468) (lf 8523833435)) (node (node (lf 450591) (lf 98967321215016) (lf 450591) (lf 450591)) (lf 846777897163456660) (lf 9224371956933029675162) (lf 3178773)) (node (node (lf 18144022470673) (lf 2064451) (lf 18144022470673) (lf 18144022470673)) (lf 69823350956087) (lf 1908841) (lf 3244351)) (node (lf 128104447385737) (lf 1630279) (lf 13503521126143666798638) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 114912455614661) (lf 111225344864161882050265136)) (node (node (lf 9961593097067841052678) (lf 92369580261406) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 62125695639569) (lf 1712209) (lf 69826438225983)) (node (node (lf 120407194837147) (lf 15436513332) (lf 120407194837147) (lf 120407194837147)) (lf 8254873627) (lf 17114587355) (lf 3260709)) (node (node (lf 29139809902597) (lf 1925350) (lf 29139809902597) (lf 29139809902597)) (lf 1581121) (lf 136904835915945) (lf 3408201))) (node (node (node (lf 13221568645) (lf 3277179) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 745539) (lf 1007667)) (node (node (lf 114908697059465) (lf 11275624488) (lf 114908697059465) (lf 114908697059465)) (lf 132504104607889) (lf 14027399313) (lf 1729453183866896448)) (node (node (lf 33537050976269) (lf 16643981366) (lf 33537050976269) (lf 33537050976269)) (lf 11658630518499585654812) (lf 14765719760) (lf 3309867)) (node (node (lf 8412526040113556504708) (lf 16913465464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421873) (lf 9150666052578913616040) (lf 3375445))) (node (node (node (lf 11208351879) (lf 9664118800) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 6241755149) (lf 206716776947816)) (node (node (lf 3556941829) (lf 1884323) (lf 3556941829) (lf 3556941829)) (lf 29140480991253) (lf 1794139) (lf 3178761)) (node (node (lf 6375612447) (lf 15301640259) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 1062977070778040516) (lf 3408183)) (node (lf 26940786647049) (lf 1613893) (lf 132507057823949) (lf 3342685))) (node (node (node (lf 11342520453) (lf 98966515908636) (lf 11342520453) (lf 11342520453)) (lf 16040583343) (lf 6375989319) (lf 17114833147)) (node (node (lf 14564139157) (lf 13087604776) (lf 14564139157) (lf 14564139157)) (lf 1396149973036711974) (lf 1567303803656044572) (lf 3227927)) (node (node (lf 1297054836638056464) (lf 125357748158536) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 69823216705591) (lf 66527500738633) (lf 3408193)) (node (lf 8560118009301034123428) (lf 127007486189767) (lf 132507192058031) (lf 3539301))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 385069) (lf 1646665) (lf 140203773452463)) (node (node (lf 7379454313395251101828) (lf 109961632350236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26941189333009) (lf 100949364644900102929432590) (lf 139105067049149)) (node (node (lf 118759605043336) (lf 15771959336) (lf 118759605043336) (lf 118759605043336)) (lf 16711622837) (lf 14832738461) (lf 3293467)) (node (node (lf 303139) (lf 136352864600136) (lf 303139) (lf 303139)) (lf 96114251527134608856891438) (lf 62129453998121) (lf 3178821))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 8560226109437932765320) (lf 132507191877809)) (node (node (lf 113810124972175) (lf 13087522846) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849705) (lf 12396576851988690042896) (lf 14093884496544365527102)) (node (node (lf 981886983952629915) (lf 16912908340) (lf 981886983952629915) (lf 981886983952629915)) (lf 16845889723) (lf 140202699612319) (lf 3227943)) (node (node (lf 88255274378863047984037892) (lf 16107044971) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738221944865) (lf 136904835899593) (lf 3162443))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 1925327) (lf 2023635)) (node (node (lf 172051) (lf 12885426211) (lf 172051) (lf 172051)) (lf 3959857203) (lf 6241689621) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 109964048269376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472891) (lf 59930162520133) (lf 3178801)) (node (lf 10846928735012479320070) (lf 106115624304816) (lf 1007723) (lf 3359063))) (node (node (node (lf 22541129293831) (lf 125353990062096) (lf 22541129293831) (lf 22541129293831)) (lf 7449600047) (lf 14027432077) (lf 136905775456441)) (node (node (lf 10537312389) (lf 16107462768) (lf 10537312389) (lf 10537312389)) (lf 1387141674136010772) (lf 6376087579) (lf 3293453)) (node (node (lf 86441664369572614550798350) (lf 1925187) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 9298023808194401632412) (lf 135805189808295) (lf 3359035)) (node (lf 10920940892388331913224) (lf 5167947781) (lf 139104127590605) (lf 3342687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876591) (lf 44535120437257) (lf 9372022478413690945710)) (node (node (lf 86321394720901) (lf 15771861020) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605737) (lf 14027448463) (lf 139104999932092)) (node (node (lf 32437673631771) (lf 139649252048936) (lf 32437673631771) (lf 32437673631771)) (lf 16711622825) (lf 1826911) (lf 3178785)) (node (node (lf 1351843) (lf 15301697636) (lf 1351843) (lf 1351843)) (lf 106115691307167) (lf 136904835916005) (lf 3342661))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 647245) (lf 1085498367919587536)) (node (node (lf 927837190414786694) (lf 10604077086) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751766697) (lf 16174948559) (lf 1148555359906676926)) (node (node (lf 18143888236565) (lf 1597494) (lf 18143888236565) (lf 18143888236565)) (lf 35738222026805) (lf 14967054545) (lf 3375401)) (node (node (lf 99517145063557) (lf 2064491) (lf 99517145063557) (lf 99517145063557)) (lf 11806208975238779502624) (lf 136905372803241) (lf 3293515))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 5436448837) (lf 2056371)) (node (node (lf 12013756563) (lf 1335363) (lf 12013756563) (lf 12013756563)) (lf 92484965266054652776169490) (lf 186923151294484) (lf 3326211)) (node (node (lf 846763051944411276) (lf 15772155968) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115557138605) (lf 59930162274341) (lf 3375413)) (node (lf 783718705347707014) (lf 565315) (lf 2056427) (lf 3539287))) (node (node (node (lf 9740061023700435124228) (lf 136349106503696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819243183) (lf 15906611405) (lf 1121531562716496056)) (node (node (lf 253971) (lf 2064547) (lf 253971) (lf 253971)) (lf 846777897163571348) (lf 14832853147) (lf 3326223)) (node (node (lf 122058542669978) (lf 16107724912) (lf 122058542669978) (lf 122058542669978)) (lf 69823350956091) (lf 9076843046387410583718) (lf 3277117)) (node (lf 97318121824393) (lf 125907571875973) (lf 69826572574799) (lf 3228003)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 12101532526851584983048) (lf 62129722499121)) (node (node (lf 918828892453707908) (lf 139648446742556) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446957) (lf 14966972559) (lf 70927023824991)) (node (node (lf 10404369013426501148690) (lf 13087703092) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094124083) (lf 6375989279) (lf 3293473)) (node (node (lf 1351717) (lf 16913301604) (lf 1351717) (lf 1351717)) (lf 140200551768223) (lf 132506789404873) (lf 3293511))) (node (node (node (lf 9463472261) (lf 3162491) (lf 9463472261) (lf 9463472261)) (lf 3020201997) (lf 647235) (lf 1085498367650955440)) (node (node (lf 82209907356971112272592904) (lf 16912728094) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751733905) (lf 16174948557) (lf 70927023808577)) (node (node (lf 33537319477269) (lf 876598) (lf 33537319477269) (lf 33537319477269)) (lf 35738221977629) (lf 14899970264) (lf 3195179)) (node (node (lf 125906229436549) (lf 136355548954736) (lf 125906229436549) (lf 125906229436549)) (lf 11806492703664705503264) (lf 9150666052579048063144) (lf 3211601))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 7315497029) (lf 16712130791)) (node (node (lf 3556941843) (lf 15301640227) (lf 3556941843) (lf 3556941843)) (lf 837768498751226002) (lf 1777865) (lf 3522821)) (node (node (lf 990895282651824268) (lf 139650862661696) (lf 990895282651824268) (lf 990895282651824268)) (lf 139101174472877) (lf 13134568226422339960868) (lf 3506485)) (node (lf 22542605918217) (lf 1630403) (lf 13429734148749316948012) (lf 3244381))) (node (node (node (lf 11342520455) (lf 10469269532) (lf 11342520455) (lf 11342520455)) (lf 11745419407) (lf 1695823) (lf 8523833403)) (node (node (lf 450567) (lf 11274731560) (lf 450567) (lf 450567)) (lf 4228309043) (lf 1810525) (lf 3227925)) (node (node (lf 35736342749213) (lf 2064579) (lf 35736342749213) (lf 35736342749213)) (lf 35738356146207) (lf 66528037642341) (lf 3277119)) (node (lf 128105521225897) (lf 5302198343) (lf 13503584176538449985582) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 119310502125765) (lf 111225898279995991730552880)) (node (node (lf 9961593105863934074886) (lf 98966650126366) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446929) (lf 62127843434569) (lf 14093889002893577404510)) (node (node (lf 120407194820755) (lf 12080472116) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124558541550665754) (lf 14967070879) (lf 3309861)) (node (node (lf 55528894308389) (lf 16108011632) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260913) (lf 128108608430249) (lf 3424585))) (node (node (node (lf 11074117765) (lf 3309947) (lf 11074117765) (lf 11074117765)) (lf 90673421238059478307602444) (lf 876635) (lf 811059)) (node (node (lf 792713258540826760) (lf 12080021539) (lf 792713258540826760) (lf 792713258540826760)) (lf 7084346957107568115856) (lf 16174948497) (lf 3162371)) (node (node (lf 51129237020685) (lf 2064438) (lf 51129237020685) (lf 51129237020685)) (lf 11658617006051033448476) (lf 1859683) (lf 3326251)) (node (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (lf 106115557171377) (lf 1925227) (lf 3391829))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 7315496973) (lf 206716776947816)) (node (node (lf 10182836931262867980292) (lf 1925155) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 33538661720085) (lf 6376104027) (lf 3211529)) (node (node (lf 52231030448159) (lf 15302418532) (lf 52231030448159) (lf 52231030448159)) (lf 139100905971869) (lf 1062977070778040484) (lf 3424567)) (node (lf 10920688686960707141640) (lf 5167980613) (lf 132507057823917) (lf 3162463))) (node (node (node (lf 13490004101) (lf 10469425180) (lf 13490004101) (lf 13490004101)) (lf 16040452239) (lf 7449731143) (lf 16980599003)) (node (node (lf 14564139145) (lf 109962437656616) (lf 14564139145) (lf 14564139145)) (lf 106115288703145) (lf 16980353243) (lf 3277079)) (node (node (lf 1297071879269629980) (lf 15436677192) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 69823216705567) (lf 66527500738601) (lf 3440961)) (node (lf 8560081976655523119240) (lf 127007083520135) (lf 140203907735759) (lf 3211625))))) (node (node (node (node (node (lf 548869) (lf 3342701) (lf 548869) (lf 548869)) (lf 483373) (lf 44535120453701) (lf 140203773255855)) (node (node (lf 24740957921293) (lf 125354795368476) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688745) (lf 14027448519) (lf 139104127525053)) (node (node (lf 14497022088) (lf 131952670539816) (lf 14497022088) (lf 14497022088)) (lf 12953526441) (lf 16980353181) (lf 3440925)) (node (node (lf 319523) (lf 16913072200) (lf 319523) (lf 319523)) (lf 96114251522628260181950494) (lf 66527500509225) (lf 3227973))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 8560262138234951729288) (lf 132507057856721)) (node (node (lf 96217938911367) (lf 109961766567966) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783057) (lf 12396716465226540220432) (lf 1148555360443678942)) (node (node (lf 981886983818403986) (lf 139650057355316) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550824091) (lf 140202699514015) (lf 3260711)) (node (node (lf 88255274414894044026257412) (lf 16108052592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 70922862567473) (lf 136904835899561) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992677) (lf 1925339) (lf 2023603)) (node (node (lf 221203) (lf 12886237248) (lf 221203) (lf 221203)) (lf 3557187603) (lf 22817767492) (lf 3260675)) (node (node (lf 85837127663781805736280076) (lf 125357211287616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103916399665309) (lf 59930162520101) (lf 3244337)) (node (lf 96218610196615) (lf 106115624272048) (lf 1941739) (lf 3408215))) (node (node (node (lf 40134925950983) (lf 15436218384) (lf 40134925950983) (lf 40134925950983)) (lf 7449468943) (lf 14832738501) (lf 136905708339416)) (node (node (lf 12147990677) (lf 16643981347) (lf 12147990677) (lf 12147990677)) (lf 103916265447589) (lf 8255135771) (lf 3211535)) (node (node (lf 122608365592731) (lf 1597547) (lf 122608365592731) (lf 122608365592731)) (lf 1564735) (lf 9076870068535266394310) (lf 3178813)) (node (lf 97318121824421) (lf 6778560517) (lf 139104127590573) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 483363) (lf 12101532530700077023300) (lf 1974385)) (node (node (lf 112710479126669) (lf 131951865233436) (lf 112710479126669) (lf 112710479126669)) (lf 26941055115281) (lf 14966972615) (lf 1139548160517701820)) (node (node (lf 50029859676187) (lf 12080037940) (lf 50029859676187) (lf 50029859676187)) (lf 1116998273120764072) (lf 8523604059) (lf 3211553)) (node (node (lf 1368227) (lf 15772450916) (lf 1368227) (lf 1368227)) (lf 140200686117039) (lf 128108608659657) (lf 3162439))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (lf 3288702989) (lf 630851) (lf 1085498367919587504)) (node (node (lf 927837191354310790) (lf 15771877406) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030833321) (lf 14027448465) (lf 1148553160883421374)) (node (node (lf 33537051025429) (lf 13422362678) (lf 33537051025429) (lf 33537051025429)) (lf 35738222026781) (lf 14832836817) (lf 3408169)) (node (node (lf 125906229469349) (lf 2064619) (lf 125906229469349) (lf 125906229469349)) (lf 11806492703664705601584) (lf 132506789159081) (lf 3342667))) (node (node (node (lf 4764803079) (lf 3342721) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 6241787981) (lf 1859763)) (node (node (lf 945853788618653843) (lf 1597603) (lf 945853788618653843) (lf 945853788618653843)) (lf 12550840499) (lf 778311) (lf 3350935)) (node (node (lf 990878240020267148) (lf 131954281152576) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115557138589) (lf 13134568226422340206660) (lf 3391797)) (node (lf 1035923583015338118) (lf 581699) (lf 1941613) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 16912613392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702671) (lf 14832738445) (lf 136904768684216)) (node (node (lf 450579) (lf 17046683683) (lf 450579) (lf 450579)) (lf 828761849185206420) (lf 14967070875) (lf 3408145)) (node (node (lf 999903581552459918) (lf 16643981379) (lf 999903581552459918) (lf 999903581552459918)) (lf 35738356211759) (lf 9076870068535266164902) (lf 3326269)) (node (lf 128104984289447) (lf 918844288368394372) (lf 69826572574767) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 12101532530700077023240) (lf 111225898279995991999184976)) (node (node (lf 1171471) (lf 10603487262) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 16040714383) (lf 69827243663455)) (node (node (lf 87421711769747) (lf 109963242962996) (lf 87421711769747) (lf 87421711769747)) (lf 8254890043) (lf 8523603999) (lf 3326241)) (node (node (lf 29140078370853) (lf 139653278580836) (lf 29140078370853) (lf 29140078370853)) (lf 864796144299262110) (lf 132506789404841) (lf 3342663))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 745551) (lf 1085497268139327664)) (node (node (lf 82209907429028706310520840) (lf 139648580960286) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132504104607913) (lf 14027432081) (lf 70927023743041)) (node (node (lf 51129505521685) (lf 1925174) (lf 51129505521685) (lf 51129505521685)) (lf 35738221912093) (lf 14899970256) (lf 3244331)) (node (node (lf 6641602578041397330052) (lf 16913399920) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806492703664571285536) (lf 8855486620552901755048) (lf 3293521))) (node (node (node (lf 9597689991) (lf 92368640737296) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 5167947789) (lf 17114783975)) (node (node (lf 1946329093) (lf 15302156388) (lf 1946329093) (lf 1946329093)) (lf 1482805) (lf 2040025) (lf 3547567)) (node (node (lf 1302559) (lf 13422362691) (lf 1302559) (lf 1302559)) (lf 139101174472861) (lf 130307766132963) (lf 3522869)) (node (lf 57727112241189) (lf 1728707) (lf 13429720636300764741676) (lf 3277149))) (node (node (node (lf 13490004103) (lf 10940022812) (lf 13490004103) (lf 13490004103)) (lf 16040452263) (lf 5436465223) (lf 8255135803)) (node (node (lf 1252030385236361222) (lf 105564391079976) (lf 1252030385236361222) (lf 1252030385236361222)) (lf 3691405351) (lf 6241869853) (lf 3326229)) (node (node (lf 35736342749201) (lf 17046683715) (lf 35736342749201) (lf 35736342749201)) (lf 69823350956079) (lf 62129454227529) (lf 3350935)) (node (lf 128104984289417) (lf 4899528711) (lf 140203907735783) (lf 3457381)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 114912455598217) (lf 111225898279994892218925104)) (node (node (lf 9961593105864873598982) (lf 10603642910) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 91882494649641645491191824) (lf 62127843418185) (lf 14093889002893577404478)) (node (node (lf 120409073901723) (lf 15772057652) (lf 120409073901723) (lf 120409073901723)) (lf 12819341499) (lf 17114587343) (lf 3326245)) (node (node (lf 55528088969221) (lf 16644882552) (lf 55528088969221) (lf 55528088969221)) (lf 70922862583869) (lf 136905372803301) (lf 3457353))) (node (node (node (lf 13221601413) (lf 3342715) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 12175328519692063703106) (lf 203417839222834)) (node (node (lf 936845489248256136) (lf 12080930868) (lf 936845489248256136) (lf 936845489248256136)) (lf 8855301943827497320616) (lf 8855378520966094717072) (lf 3187075)) (node (node (lf 51131384569877) (lf 17046683702) (lf 51131384569877) (lf 51131384569877)) (lf 11658630518499183001628) (lf 13060772240729089523746) (lf 3522861)) (node (node (lf 30239724216359) (lf 17047715966) (lf 30239724216359) (lf 30239724216359)) (lf 869299194305118384) (lf 893035) (lf 3473749))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 14027432133) (lf 25233981561)) (node (node (lf 10537312403) (lf 1335403) (lf 10537312403) (lf 10537312403)) (lf 1387141674136125476) (lf 8255152219) (lf 3326217)) (node (node (lf 2080595983) (lf 1884227) (lf 2080595983) (lf 2080595983)) (lf 139100905906333) (lf 1044961022799544484) (lf 3473719)) (node (lf 10920940892388331929636) (lf 6778593349) (lf 139104396091597) (lf 3211615))) (node (node (node (lf 11342585993) (lf 105563585773596) (lf 11342585993) (lf 11342585993)) (lf 8781505959783715618958) (lf 5302181903) (lf 16980598971)) (node (node (lf 12349243528) (lf 125355600674856) (lf 12349243528) (lf 12349243528)) (lf 12953526453) (lf 14832853149) (lf 3293463)) (node (node (lf 1297071879269629968) (lf 13422649416) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 69823216672815) (lf 57731139051561) (lf 3473729)) (node (lf 8560118005452542083208) (lf 1035941177416278210) (lf 140203907735727) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec233cc5c50cf1 0x89a4e0c17506e2 0x10921c5c38b071e 0x21043fa438f8b3a) (w 0x1fd62358092884b 0x1e644e1c8450f89 0x271e4228758938b 0x84c1bf81bf05f5)) (q (w 0x1b1438c8737034a 0x3435e86c30d7e 0x272e13e80ac9393 0x2736323864f0ad1) (w 0x273e322864b0d4d 0x53c0aa83210251 0x274e422884293a3 0x38e08b80e30299))) (q (q (w 0x23da393c80d0e4d 0x24624eac951061a 0x275e49089250bb2 0x23da4ecc6410d11) (w 0x89a4edc30105fe 0x26121c4c389071a 0x1a321c6c4d709aa 0x16c433749dd8cf6)) (q (w 0x1f1442287ba93bf 0x1d44416870693c3 0x278e420877a8e0f 0x24224f2c30b13a9) (w 0x27564ea89e5060e 0x27724f2c4b90a61 0x278426549e786a2 0x208431f49e189a2)))) (q (q (q (w 0xc1448448218db2 0x1ad435049e98602 0x19ec1ad868c93d7 0x27be1ca822693db) (w 0x1ef23a8c82d0ea1 0xc1c47a49f19082 0x1b643a649f39252 0x27de4f1874e93eb)) (q (w 0x27e6273831b0229 0x26224fdc4d51289 0x135445349fd89aa 0x23cc186892293ff) (w 0x19ec3454a0193d2 0x6bc4c782269407 0x1a82502c18d0352 0x21143bc4a0786e6))) (q (q (w 0x282e37c80f69413 0xeb43be875105c9 0x28362d5866e8ea3 0x226a507c2ad044d) (w 0xbea508c8a1060e 0xf22509c26304be 0x12e429d4a15856e 0x286626a8884942f)) (q (w 0x204a50dc2c305c5 0x17643484a1d908a 0x1b2e36586fe943f 0x276c488830711e5) (w 0x1cec3f187ac8dff 0x89a510c213087e 0x11fc2684a238bfe 0x289e2ff862e944b))))) (q (q (q (q (w 0xf1a514c3510d19 0xcac3464a2b8722 0x84c367873c945b 0x1d3c42088288e7b) (w 0x28c650d865f145f 0xf02519c39102e1 0xf061a881a90716 0x1a3251ac63d0aa5)) (q (w 0x19fc1134a3786ba 0x1bee41286fa9473 0x28ee487830111e9 0x28f6213845f0851) (w 0x1d3a51fc23f044d 0x25c40104a419082 0xc3449d497191d2 0x29162ef86909487))) (q (q (w 0x1f9c3aa4a478a12 0x292e1718a498f82 0x293e1618a4d8996 0x29463fb881b0f7d) (w 0x210a529c5530996 0x27dc1db4a099412 0x295e3f387c094ab 0x80a52cc3030cd1)) (q (w 0x7fa52dc1af056e 0x1a4252ec18d031e 0x20b44154a5f8b9e 0x298632e882b8efa) (w 0x27c44144a63876a 0x197c533c4cb14cb 0x29ae122822694d3 0x84a536c6b71369)))) (q (q (q (w 0x194c335473b8e76 0x29c6283853a94df 0x210a539c5230a71 0x72c1004a1d943a) (w 0x141c51b4a758b3a 0x13ac233844894ef 0x29e629c853b091e 0x29ee2f082af0c6d)) (q (w 0x82519c5231465 0xf22452c899114a 0x29541724a7d86ae 0x40252ac19d0532) (w 0xc144874a7f8102 0x2a0e1b982fa9503 0x1d3e3a788410e5d 0xa642bc82df03be))) (q (q (w 0x1f2c2684a85833a 0x1f22369c7610da6 0x20b43ce4761905a 0x1f2e33d86a68f93) (w 0xbec424882d0eb9 0x2094361475d8d42 0x89a543c00d0e6e 0x1f142684a8986b6)) (q (w 0xd2454446d98db2 0x2a2641287a88f8b 0x2a2e3de88410f35 0x1572546c5e50ab5) (w 0xb0c17d4a8f8bca 0xd2c1af82269523 0x5ac19183989527 0x1b3c3664a9582e2)))))) (q (q (q (q (q (w 0x1b443de84c68d9b 0x1b4612382268d9f 0x2a5e26383db0ab5 0x2a661b386710d41) (w 0x15e454dc19d03bd 0x2a7e1b98a90953b 0x154a550c0d90991 0x2512551c19d0afe)) (q (w 0x1122552c94707be 0x18d431784870bc6 0x91431645e387aa 0x1a0c1134aa78c6a) (w 0x1e863f387a09553 0xf241e383530711 0x2ab61ef84c69557 0x1b0e36286c30019))) (q (q (w 0x1b1648b83df1231 0x2abe49883df125d 0x1d8a399c6d70e65 0x72411347638dae) (w 0x1d5e36b87569563 0x2ace1f383e112f5 0x157a543ca870425 0x84a55ac19507b6)) (q (w 0x1ea421f47378e6e 0x2ade1a082268f53 0xd1e1ac8347044d 0x103a1acc81b1031) (w 0x13ca40cc3df0aee 0x2ae634085250236 0x207a55dc2991539 0x1b5e3c0861f0dae)))) (q (q (q (w 0x1e7a40fc24705d9 0x33416a479f9036 0x2afe54584ca957b 0x1a82560c5e70ab9) (w 0x1af40064ac38c76 0x206c39846bd8d7e 0x1cc62e68aa88d7f 0x1aa2554c3db098d)) (q (w 0x278c3de4ac58cf6 0x278e1c986b08f7b 0x155240cc7991031 0x1cb23f3c7e70ff2) (w 0x2fa3acc759108a 0xdc45484ac780fe 0x2b2e06884c89593 0x4224f1c68313c5))) (q (q (w 0xc143364acd8106 0x2ade1a68ab68cdb 0x186215cc2b9158d 0x17bc143869d143a) (w 0x2b3e26b8666958f 0x199a568c4d30ccd 0x135c3364ad38caa 0x2b5639981de8cdb)) (q (w 0x1a8256bc8450fe5 0x154256cc51706f2 0x2ada56dc2e30c7a 0x2b761e383c3054e) (w 0x191c345855905d5 0x2b7e337866b0c82 0x1a2c326823f05d5 0x6cc1c44ae1848a))))) (q (q (q (q (w 0x4340878a2095c7 0x2b5e56b8842821f 0x15b250eca1d0c39 0x2b9632a858d0a82) (w 0x1062573c605044d 0xf7c2654a8b9516 0xf2411f82f295d3 0x2bb628b89bc95d7)) (q (w 0x2bbe1a889af156d 0x2bc61a18353044d 0x132a579c5230d55 0x6e41754af5954a) (w 0x14c257bc219059e 0x271420a4af989ea 0x205e4168816938b 0xbba409c8130c39))) (q (q (w 0x20b607481090072 0x2bee28184b10a75 0x153a57ec40b0c39 0x27d44214aff94a2) (w 0x27d62e7868a9087 0xf0c1e482b30711 0x101436284ca9603 0x2c1625685389607)) (q (w 0x22d2583c3911139 0x1f02584c9bf0a2e 0x206c3fb47c18fce 0x41c01b81028fcf) (w 0x1fde07382f2806f 0x187c3cec8170f39 0x205e03584a10832 0x2adc1c4826b078d)))) (q (q (q (w 0xac41c44b0b869a 0x9fa586c3c30792 0x2c2c1c482a70146 0x2c2e586834d156e) (w 0x344346864d05d9 0x2c3e26384cb09ea 0x65432689f50aa9 0xf224fac2f305da)) (q (w 0x1a3423685e9048a 0x270c4134b118d16 0x2c5608c81509627 0x299632d8a650991) (w 0x1a2a58bc58712f9 0x1a2c4d74b198bb2 0x28fe1368a3e9637 0xf2417682f3059e))) (q (q (w 0x15c432486a8963b 0x193c1754b1f8cae 0x2c8e32b856c9643 0xbba592c4a10831) (w 0x118c29d464f8c9e 0x2ca625c8634964f 0x15a2366c6cd0019 0x1ac20c4b2b8cae)) (q (w 0x160c2be8990965b 0x24e407988b0965f 0x2cce05181709663 0xbba59ac4ad0c69) (w 0x2afc20a481f903e 0xa6414b886a957f 0x1e063c18780966f 0x21b259cc6870c65))))))) (q (q (q (q (q (q (w 0x1cc43544b3b852e 0x12e42ca8428967b 0x2d061c483c6967f 0x89a5a1c50d0a69) (w 0x253a5a2c355068a 0x1c2a5a3c85d0536 0x1f04263470b8f06 0x2d2627a8b428f83)) (q (w 0x2cfa506c4d31419 0x20ac1da4b3f87fa 0x17fc3984b4b8cbe 0x1e1a5a6c6af0d56) (w 0x2a261f4843f1512 0x2d3e35a86b91371 0x260a5a8c6b9136d 0x2d325a9c5870b06))) (q (q (w 0x195c2fb89e313de 0x2d56079893c93df 0xacc1e44b57916a 0x19242b04b59869a) (w 0xe4c3554b5b8d12 0x1a2a5aec731044e 0xbb458e864d0b8e 0x26fa58ec3510786)) (q (w 0x19043574b5f8d66 0x3cc49946ad8d5a 0xf7c4ca46af9156 0x9240dc4b61930e) (w 0x125c4e54b63807a 0x1fd601f87f49397 0xb525b1c18d16c5 0x172430642d58322)))) (q (q (q (w 0x100e1ea84028c1b 0xffa304c5c90c11 0xf5420043ff87aa 0xf5e1eb84c28803) (w 0xfba1f8c3d307e1 0x63c0e643ef87a6 0x73e0c781ce839b 0x17a2261c5c90c15)) (q (w 0x6340dc45e98b8e 0x6de0c681b68373 0x2af20ddc18d0375 0x63451f460b864e) (w 0x175e2df85d6947f 0x7122eac5bf0ba9 0x61c0e141c5830e 0xb360c482cc8387))) (q (q (w 0xfe21f4c3cd07d1 0x17042fa43f9879e 0x17c62e085f08beb 0x14fa2f9c5c10be5) (w 0x6140d2453f8b86 0x69e0c281a6834b 0x2b8253ac07914e9 0xf4c53c4abd86b6)) (q (w 0x178e10d85e294f3 0x2892111c22315ed 0xa6c40b4a258a26 0xf060c683c0902f) (w 0x324e4c1851391 0x1b0400646c98d92 0x36363800c8d83 0x84a019c6d50065))))) (q (q (q (q (w 0x1ce410946c78e6a 0x8f639f823c8427 0x9a236ac74104d1 0x1d2416642698e86) (w 0xb363a582cc8e6b 0x10fa18ec7650639 0x1e9c21f47398f4a 0x1d063d5843e8e7f)) (q (w 0x10fa3a1c7ad087d 0x1ec4242443f8f5e 0x13a63e784e8890b 0x14fa3a4c7ed0a7d) (w 0x1fac29f474b8fe2 0x1e963f7853e8ecb 0x18fa29fc7e90a7d 0x20ec33c463f9046))) (q (q (w 0x1eae41f86788f4f 0x19e23d6c83d0cf1 0x211418e4679906a 0x12164228484863b) (w 0x18fa274c84509d1 0x206c36a463f9082 0x1c263c187088dab 0xca378c7830de1)) (q (w 0x1e0c11e40338f06 0x9a63c18268847b 0x1c823b8c8370ee1 0x20dc3c74721906e) (w 0x1e3e41b87dc8f07 0x14fa39cc8370e71 0x20dc33c453f906e 0x1da641c87688cf3)))) (q (q (q (w 0x20023d7c8390fa5 0x20e436047b19072 0x1b1e41c86c68d83 0x1d9239fc8390e7d) (w 0x209437a47659072 0x1c9641287248deb 0x1e4a3c3c8250f0d 0x20943a44793904a)) (q (w 0x1c6e406871a8e93 0x323c4c80d0f11 0x2034109400d901a 0x1d0640687408427) (w 0x1baa372c7e30dc9 0x1f8c38246eb8fc6 0x1c563f187148e0b 0x1e523c5c7e30f15))) (q (q (w 0x1f8c3db47958fc6 0x1f3e3f187d88f6f 0x1b223e9c7e30fc1 0x1f8c3a146c98fc6) (w 0x1bb63bb86ec8e87 0x1caa38fc7770e3d 0x1ddc36f472b8eee 0x1bde3bb86f68dbf)) (q (w 0x1c5a3b7c7770edd 0x25a401047178eee 0xf4e1e980208eef 0x823ecc8cb0041) (w 0xf2c01047dd92ce 0xf561ea80208797 0x821ecc3d90041 0x257401047e191f6)))))) (q (q (q (q (q (w 0x1fa64ac80208fc7 0x823f5c9430041 0x25e401047ed92ea 0x1fc64b680208fdf) (w 0x82400c92d0041 0x2454010480d92c2 0x208e43080209037 0x1122010c8830041)) (q (w 0x233c224401f803e 0x5600a8448904b 0x209200dc01b0891 0x23843bb444991c2) (w 0x182e0c8860a8eef 0x1f723ecc1830fb1 0x23341e547dd91be 0xf660c983d88797))) (q (q (w 0x1e923a5c18b0e95 0x62c29f47a58316 0x1d960c587648a7f 0x1f823a4c18b0e91) (w 0x235c3f147e19176 0x1fa646987e88fc7 0x1fb23f5c8c70fd5 0x23c43f747ed91da)) (q (w 0x1fc647287f08fdf 0x2032400c8c31001 0x22fc40d480d91b6 0x208e42a88229037) (w 0x205a010c8770041 0xbf41e048178b0a 0x20960ce8ada8783 0x155241aca61076d)))) (q (q (q (w 0x28d416f4837833a 0x1dc59f4839833a 0x20f619a88929077 0x20fe2c3857d12f5) (w 0x66c16382c5150d 0x6e2420c2e505c2 0x207e177881f0072 0x20e652084251071)) (q (w 0x5400d801f12e1 0xfb421548459356 0xd8242ac5a10972 0x1a2431b867f055e) (w 0x21862d185d90d22 0x157416785dd06c9 0x6bc32782f305de 0x147c00d43658b46))) (q (q (w 0x93c34648838a36 0x8fc0dd48cb8bd2 0x72c2ce8a7503fe 0x197451782e0919f) (w 0xb4417748fb8586 0x20ac1d84915835e 0x1ad41bc865f1057 0x250e19a8834925b)) (q (w 0x3644acca670cc1 0x12e42d7842892bb 0x24b619a892c92c3 0x165c4b3c5f70c5d) (w 0x1aac13d839692d3 0x26224b6c67b0f96 0x24fa4bac99707be 0x24e24bcc37906e2))))) (q (q (q (q (w 0xa745314a2f81e6 0x29844e04a358d72 0x24842ba89189383 0x24c42ba893894c3) (w 0x26242bd899694c7 0x22a42bd88a694cf 0x15d42c0897a950f 0x24c42bd892e95b7)) (q (w 0x2bde35a89be95c3 0x2cfe4ca8575136d 0x14c2465c8cb0d11 0x24625b2c51f095a) (w 0x261a5b3c9170af6 0x1a7a5b4c9950af6 0x192433885710bd6 0x2db602082ea96d7))) (q (q (w 0x9b41138223059e 0x2c741e483c3157a 0x2dbe5b181548447 0x92c2f44b7185e6) (w 0x1a2c34682eb08da 0x132a5b9c6410c8e 0x91451c4b7593e2 0x1aaa122c6910d1a)) (q (w 0xd441114a398cf6 0x10412581b88447 0x1a3432682eb05da 0xa9c113424b8d22) (w 0x31c08842a78562 0xac617c81e2818f 0x18625bbc6710d19 0x77a5bcc5bf0b82)))) (q (q (q (w 0x21b25bdc187030a 0x2df647489ab054e 0x2dfe3a188050bad 0x77a5c0c0d10995) (w 0x2e162a48b83838a 0x227a52fc4f514bd 0x17a25c3c93f0722 0x1a325c4c68b08da)) (q (w 0x84c3b64b8b8cfe 0x11b4346476d867a 0x6c00f87ea971b 0x18ec17d4b8f802a) (w 0x5400d87ee9723 0xdf435047ef9366 0x95c12d869e86fb 0x2e561e684c69727))) (q (q (w 0x2e5e12b825b0d45 0x2e662e285c10d3d 0x1ffe39c87ff0ba9 0x2e6e2df823108a2) (w 0x2e4a3ffc5bf0ffd 0x2e4612b82551722 0xbea5cec02f0aa9 0x8c42ea4b9f86f6)) (q (w 0x2e7e1648b9e9743 0x1f125d1c5c30aa1 0x2e960c785c904ee 0x2e9e0c3818503c1) (w 0x224a5d4c35105e1 0x2e825d5c351069e 0x67c5ce4bad88a2 0x114c22c8554973b)))))))) (q (q (q (q (q (q (q (w 0xe0e1c1869e975f 0x2ec6178864d0d19 0x1cf44034bb386a2 0x1a725dac5bf1742) (w 0x27aa5dbc5c50b82 0x26c25dcc36d0cea 0x2eee4d6894b13ce 0x2e8a5dec4590a9d)) (q (w 0x1141e94ba38b7e 0x2f062f081b8977f 0x5400f801b0fc5 0x2f0e3d088308fc7) (w 0x2f161a888ed15dd 0x51a5dfc18d177d 0x25345c74bc78112 0x2f260ca8554971f))) (q (q (w 0xed25e5c44d0d9d 0x170c2a74bcd86ea 0x19d434f4bcf8b7e 0x2f4e2fe87ca97a3) (w 0x2f561ad85e11405 0x2f5e141828d0e75 0xacc154838b1679 0x2f6633e8844967b)) (q (w 0x89a5edc2310aa1 0x19fc2b6856704ee 0x1a4434685e10c92 0x2f7e33f868a97bb) (w 0x1a2a5f0c5fb0add 0x2f8e11387c50bc2 0x20025f2c01b177d 0x19242b34be78036)))) (q (q (q (w 0xd745d84be98d4e 0x26cc00f87ee97d7 0x2fb60cc85528fdf 0x2ada5f7c5eb0d45) (w 0x2c345858add04f6 0xacc154822695bb 0x173435389b29617 0x6440c682ea97e3)) (q (w 0x2fc62e48bf097e7 0x2fd643b834f17e5 0x269c00f801b0fe1 0x28f41f8842697ef) (w 0x10a401d8420947b 0x2db65b682ec97f3 0x1aa25c6cb8d1405 0x199a5fdc5ff072a))) (q (q (w 0xb441784bfd8ca6 0x2db45e082ea97ff 0x2f0632086470d16 0x89a144c2891799) (w 0x18c44f182af054a 0x295c26349e38bee 0x73c0fe4bcd8ff2 0x7f62cb89e2839f)) (q (w 0xf3c1e6840f12ad 0x3006414865e93c7 0x1bf407b4c0393e2 0x39c1764c05801a) (w 0x14842548538980f 0x5ac13c80ac9813 0x303628e8c0b82da 0x303e25484b1003e))))) (q (q (q (q (w 0x1f82606c4431819 0x40c08380e100ee 0x1f407481089823 0xe2c1a68aea9827) (w 0x305658e890a95d7 0x134260bc5d90d11 0x5c0424c198a1a 0xd6430b4c1b81d6)) (q (w 0x307e27a8534983b 0x2cf2610c4870801 0x21259ec6570bee 0x12f425a801b002a) (w 0x29be26b8a6e9847 0x309647f8575120d 0x2dca039c073020d 0x193c2af4bc19782))) (q (q (w 0x1af43c283e8984f 0x30ae23e83f89853 0x11f42f786751441 0x274c26886a30d42) (w 0x6cc2ae4c2d9386 0x16044834c2f8bba 0x30ce32a86689863 0x1f0261ac3df0d9d)) (q (w 0x15042ae47c187be 0x30e62cf8668986f 0x30ee2c685410ab5 0x17b41fa8a250909) (w 0x276461c44859386 0x9c457849d98bb2 0x2aac1c883c30d5a 0x30f63298a38944b)))) (q (q (q (w 0x18da61fc9e71215 0x2bfc2654c418972 0x310e14e861c95ff 0x1322622c4b90a71) (w 0x62417d4c4789ba 0x2c4c32f4c49830e 0x285617e8a149627 0xf241e18323147d)) (q (w 0xbb41688bbe9897 0x46c4514bbf85e6 0x126c2084c4d9102 0x126c29b4c4f8a6e) (w 0x314e07988a298a3 0x315627684ef0a69 0x135c29a4c5789ae 0x220408d8c5298b3))) (q (q (w 0x317652482e098b7 0x5c262fc5ff0d59 0x23e2630c6ad04fa 0x36462d4c63860e) (w 0x182262dc3cd14d2 0x195c13e89cb097a 0x28cc1c88af30d5a 0x3cc34a88a312ee)) (q (w 0xf3c4e1882109a2 0xc1c07f4c6587a2 0x161c03180d111f2 0x1eec20784110996) (w 0x14dc24d8c650f32 0x14d426a895718b6 0x110c1e683cf0586 0x13b462b896f09e2)))))) (q (q (q (q (q (w 0x25aa62dc92b09de 0x18c47c895b14b6 0x15cc2c3857b0b02 0xf341e7840f0822) (w 0x34458e89728823 0x10443cd89f10996 0x14d424d84d512ae 0x13bc1e688cd0a6e)) (q (w 0x316c48982ff09da 0x153a208cc5712de 0x173c2ec895b0af6 0x257a52dc3d1079a) (w 0xdc44bb88a313de 0x20cc3c083b106e6 0x316e4b288cd0cbe 0x17fc353865712bd))) (q (q (w 0x316e62d86b512ee 0xcac190824f044e 0x2594466868d0d12 0x319627684ef09e2) (w 0x1cf43f2851909a1 0xdcc1b48371052a 0xcac1d883b706de 0x258c4648435079e)) (q (w 0x16044f143718876 0x232624d84bb12ae 0x1e044e183710d19 0x13c432f8833104e) (w 0x31944b586b909da 0x4dc265437192e6 0x228c08d8881172a 0x20a44f883cd01e6)))) (q (q (q (w 0x3132633c6b90cbe 0x14da626c17702f2 0x319c4b58c69897a 0xdc4626cc4d10be) (w 0x31321b8c4ed09de 0x255a626c4ed09de 0xdc44954c678972 0x10444a08c5712de)) (q (w 0x10461fd856686e3 0x154a62bc6570c06 0x6bc1794c6b8afa 0x17dc3534c6d8602) (w 0x296c3444c6f8cae 0x5404889d098e3 0x7c4b283cb0246 0x3445a189e08123))) (q (q (w 0xf3c26a807d0202 0x161c47c49d1879a 0xf3c031807b082a 0x12b400a4b43879a) (w 0x31d64b584b518e7 0x14dc24d840f0b02 0xf3c32f88310f42 0x27444ab83cd12ca)) (q (w 0x31d429b49d18a1a 0x14344e889650d72 0xdc44a083cf09a2 0x18fc3e987ac93a3) (w 0xdcc1b482f50a32 0x2e5409f81370762 0x20cc414878113e2 0xf3421a8a690cbe))))) (q (q (q (q (w 0x7a21ac43b07a2 0x14dc4b584b5095a 0x134428684350d72 0x45c4408965079e) (w 0x314c0ab89d10796 0x10d649583711282 0x2d9429184b50121 0x2464b285350a76)) (q (w 0x24426a8c7112ad 0x25dc4b9896b0cf6 0x197c06886b50d72 0x27c421288270996) (w 0xf3421a87c71386 0x7f2048c94106e2 0x23e44af8a5b0cae 0x161c4bb897312d6))) (q (q (w 0x198445186b50d72 0x1f9c41480f30cbe 0x255c5ca87bf13e2 0x233426a85290a5e) (w 0x15a20fec4f512ca 0x17dc4b4855d03ce 0x23e44af85410cae 0x15cc2bd858712b6)) (q (w 0x1f9c4148a5b0cc2 0x10d65ca87bf13e2 0xc8c2fe851f0d59 0x29cc0918125003e) (w 0x140c21a89570972 0x25dc4b9896b0a0e 0x13d44b286b50d72 0x7c00a83ca8fa7)))) (q (q (q (w 0x11844e8c4ad12d3 0x85404a4a5b92ca 0x31d6283897296cb 0x13d463bc3cd0d9d) (w 0x7f43e98c0118f3 0xdc449589410122 0x14e424681708123 0xf0c29080fb1803)) (q (w 0xc8c4b98503002a 0xf2c09181270642 0x52e4b280cb0296 0x17644b585830cc1) (w 0x23e40ce895b0d16 0x286c4b983c3060e 0x1f0c4f887571052 0x13d41e680d9099a))) (q (q (w 0x244c17f83c298f7 0xc84194832318f6 0x31ee63a8881024e 0x161c4ab8c0918a5) (w 0x318e0818c630cc2 0x1a54285843512ed 0x1604268811712d6 0x135407989571146)) (q (w 0x7c32f866118c6 0x10d627a8965079e 0x25ca285c0d905c1 0x208441484350a06) (w 0xf443dd89f11386 0x13d41e684c70586 0x21448a895a886b 0x228c20a8add0af6))))))) (q (q (q (q (q (q (w 0x255c3df80f30f3e 0x40c03184d5172a 0x10d448982ff01fe 0xf3c0a58c7b0022) (w 0x13d41e68965119a 0x2d0c5e186608297 0x40403e89570b0e 0x161c20a44358796)) (q (w 0x31aa48ac3cd079e 0x2b761e883cd033a 0x24449583710295 0x134428685368297) (w 0x2d0e41389c3079e 0x2d0a631c3570d21 0xf3c2c3840f0936 0x2d0e41887a1079a))) (q (q (w 0x2d0e5a184d512ad 0x143407f8063189d 0x270c1e683cf09a2 0x255c41887a1104e) (w 0x31ae15b8a7c989f 0x132c06884d5189d 0xc1c41489f1079a 0x22025a1cb4311f2)) (q (w 0x10d445180d9022e 0x23e41e680f30996 0x40c17f83071226 0x27c4495814b1686) (w 0x27c45c080911052 0x25aa21ac3cd1052 0x23e42c1858718ce 0x2e0629d8103060e)))) (q (q (q (w 0x4a42ed8493003d 0x14b40b386370c6a 0x12d44e841678646 0xf1c0b3853713a3) (w 0x256c4b58307056e 0x161c2bd858111f2 0x15cc4b284d512ae 0x143406889e082cf)) (q (w 0xf3c0b385351702 0xdc421a8661079a 0xbca048c14b0122 0xbf4179414b9896) (w 0x20a43304167835e 0x1a2a5c0c425086b 0x312e2f3867b06aa 0x52627c67b14ed))) (q (q (w 0xc845ae8b8d0a4e 0x49c0918219043e 0x19ec3298965119a 0x13343de83b0971b) (w 0x319e1e680d9066a 0x31ee1e886711041 0x55463ec0350201 0x18443514c7f81ca)) (q (w 0x320633d8bfa8c23 0x194c33d839515e5 0x148423180149907 0x321626b8c590a76) (w 0x255c209857712b5 0xe43cc896b16b6 0x12d422f8afb00c6 0x126c00a810118f6))))) (q (q (q (q (w 0x321429d85210d12 0x244c16184d718b2 0x49c283835d0292 0x25941e783210252) (w 0x32140944149879a 0x141c348868d0cfe 0x23e2642c14912ca 0x244c5b68303102e)) (q (w 0x217c35b817918ce 0x255c52d84af12d6 0xdcc1e68c090a72 0x5427a84d70a42) (w 0x1a3434585030b9e 0x48c5c6832912ee 0x5246428881024e 0x25bc1b8892b12ca))) (q (q (w 0x48e4a083cb0122 0x49c0a4c64d14ed 0xdc4091860b064e 0xf0c13682448247) (w 0x1a3433f81291556 0xd5c4b288cd0a0e 0x25bc09183710616 0x12bc29c43278122)) (q (w 0xc8c18583c28653 0xc9c09383210c17 0x2444b783710246 0xc9e26b81028247) (w 0x9b453548178616 0x259446683c30792 0x1a2c305830b14b7 0x29ae281868c8c17)))) (q (q (q (w 0xca25b6c30505d9 0x5e4451885f0a42 0x1c1c0a2432982ea 0xb0c19a80d905c2) (w 0x22041948b6d1226 0x33408584f50a0e 0x7c26b868d0196 0x2594305894114d6)) (q (w 0x20843a682e08217 0xb0c19a80d9028b 0x2db4489432987a2 0x45c629460b8652) (w 0x32c066860b1102 0x33440b8940819b 0x33608580cb0ce2 0x136415382a10109))) (q (q (w 0xe2408183c701fe 0xd545a2830b024a 0xc844b288cd06ae 0x42e03f80fe810b) (w 0x2b4a092c0cb064d 0x13d4266460b8b32 0x19c43aa868914ae 0xf3406c832905c2)) (q (w 0xc1448982c30656 0x4941828361049e 0x250419081171102 0x32c008808518a6) (w 0xdc44958123019a 0x2742008c09112de 0xc2c337408592ca 0x148c629409189ae)))))) (q (q (q (q (q (w 0x48e2c98666819b 0x163456941258caa 0x4600889728653 0x49a1b8c5d90ab9) (w 0x11b42f482190a0e 0xcac346868b09da 0x1fcc3ab8c7b05be 0x256c0ce8aa30ff6)) (q (w 0x199c2cd858d11f2 0xb0c32a83d1079a 0x183c182891312e6 0x25aa10cc6550cd6) (w 0x182c4ab82190246 0x195400880171256 0x86627a8b948247 0x48e4af84d70245))) (q (q (w 0x802266c5d912e5 0x29a2383c075060e 0x49a4e8c0ff01a2 0xefa278c67f09e2) (w 0x287c4ad4a6b8712 0x2e3617f8b1c96db 0x16044ad8c1712d5 0x13544ab89e30af6)) (q (w 0x319e29b85350936 0x6c19180a902e1 0x319c2768503024e 0x14343cf80f31146) (w 0xf3c26589e10f7e 0x5c27883cd12ca 0xd4417f814a98cf 0x319c06880d91226)))) (q (q (q (w 0x300a0a5c88112ca 0x13b40fe8b950fa6 0x4dc5ca44ed89ea 0x1e044f883b10fa7) (w 0x1ad432f88331052 0x5c41b3839512ee 0x49c09080a709de 0x233419583210f8a)) (q (w 0x364489801712ca 0x5c278868d1102 0x13be0a5894109da 0x217c00d817918c9) (w 0x14dc63484ad096a 0x29a428686b912d6 0x250427684ef13c2 0x25941e788810296))) (q (q (w 0x48c4b78011079a 0x31c44b5414b9256 0x278c161858118f6 0x126c26a80dd12ae) (w 0x1f6c29b85350dee 0x2e5426884fb0a1a 0x27c421289c30f42 0x29a441488271062)) (q (w 0x2c00383cf0cbe 0x2e21d842f079a 0x316c1ca8c4d0251 0xd7c2ff80cd0d5a) (w 0x277419583211526 0x1ae44bb896b0cf6 0x2594466800b0d6a 0x141c0958011002e))))) (q (q (q (q (w 0x24ac091896f0296 0x4a660c85348017 0xf3c4138b431386 0x15040e58b22885f) (w 0x23e44ad84ed87fa 0x15d44bb895712be 0x1acc2b985810b06 0xf0a277c65f0cc2)) (q (w 0x2db2278ca5b0646 0x13bc47c896b0afa 0x10bc27883070cc2 0x2c4a083570d22) (w 0x141c091896f0022 0x2c9c348400b8296 0x48e16182e08023 0x161c3308bc31229))) (q (q (w 0x40417f80ea8297 0x2c4b9442f820e 0x13c629185368017 0x1bde4148c791685) (w 0x24564b585810cc1 0xf241e3827b1689 0x176418382b70c5e 0x15ec2c3895b11f2)) (q (w 0x233448a86610ae6 0x1bdc26a895712ca 0x143462846f792e6 0x270c3d084d113c6) (w 0xf3c33088271062 0x1bdc4a081fd09aa 0x6bc17749159256 0xfc0a7836494b7)))) (q (q (q (w 0x11a42ec83ef01d2 0x2c8e0d7855f0aba 0x65463d874d05bd 0x1764195855d0d12) (w 0x7f44b982c3143e 0x15042c0896b0ae6 0x24542bd895b12be 0x13544ab86f71282)) (q (w 0xc045914b439256 0x7f40058b431226 0x15cc49586f71282 0x161c47c858112d6) (w 0x15ec4ad895f0a82 0x7f626a8957122a 0x52a37bc2710c59 0x19ec60b414b80d6))) (q (q (w 0x21600d8084922b 0x14ec33e84b5095a 0x25cc4b285d90d12 0x126c29d4b2383fa) (w 0x257a5b6c9e31687 0x15f43304bc38b16 0x316e0fe8a16989b 0x198441887a116d9)) (q (w 0x256c62d89570af6 0x20a2591c1fd1646 0x1ad44bb4b6d98ee 0x319633f897298b7) (w 0x2adc6328b1912e5 0x23344b28b0b0552 0x319e00d896898cb 0x18dc31a846d0926))))))))) (q (q (q (q (q (q (q (q (w 0x14ac63284eb12ca 0xf1a295cb231786 0x2adc15281fb04e6 0x23e40d782fd142a) (w 0x12f44ab885f0296 0x233429585390972 0x52e5e181fd12ca 0x212295c5d917bd)) (q (w 0x25ca042c4ad12ca 0x11840424ab789fa 0x31c627a8b6c98cb 0x25dc2ec85f70c59) (w 0x197c35a895f12e6 0x250455b8c6518e2 0x52e5918bc30296 0x2bec28f888312d1))) (q (q (w 0x1ad44ab897312ee 0x31c4330865f0af6 0x259455b8c650a72 0x28541a8897292d3) (w 0x23e45b68c4c956f 0x256c4b48941156e 0x2c8c27a81fd0296 0x25a64b28c668297)) (q (w 0x257a42ac07d10a9 0x3440804ab78b1e 0x20a44f884cb1647 0x13be03b84ef079a) (w 0x2db62548ab70855 0x33a5e1c4fd09e5 0xf2c07082d10982 0x100c2a0855f036a)))) (q (q (q (w 0x2c4b48ab7084e 0x52c4b584ef16da 0x163c20140cf83fa 0x33c25884230856) (w 0x52c4b584ef16da 0x38408040cf83fa 0x13bc06783ed0796 0x33e0fe814b12d6)) (q (w 0x14344518c0f0a65 0x2e5426880f309ea 0x20a441389f11386 0x23e41e585830cc2) (w 0x33c041808100fa 0x2c4b283cf09de 0x52c4b581fd1256 0x13be2a0855e819f))) (q (q (w 0x2562451c5210a65 0x3444ad8575079a 0x2ade067814b12d6 0x250441a87d31101) (w 0xbfc195835d14d2 0xa6c16882ef05e2 0x1f447c885f0796 0x404041808100ee)) (q (w 0x27c42128553032a 0xf441e6865d1052 0x25021e5c9730aea 0xf2c3e9c6b9171a) (w 0x25ac0fe88cd12e6 0x2adc067895b0296 0x278c27a8b42819f 0x20c44f887a1172a))))) (q (q (q (q (w 0x255c2c0865b1052 0x7f446689730fa6 0xf2e067814b12d6 0x10d23e9c0630201) (w 0x3444ac443593e2 0x33c4ab85810796 0x33e1e6814b12d6 0x15ec4b58b1912b5)) (q (w 0x29e4215414b8b02 0x2b7447c808312c2 0x259458c84b912b6 0x52e0a589570ae6) (w 0x1acc0d2871b0f4d 0x10ec00385750b06 0x1c0a5896a800f 0xcac18b823312e6))) (q (q (w 0xb8433886610cbe 0x20843f388291436 0x1eec3df89f10eae 0xf3406884cb0f86) (w 0xf2e48982c307a2 0x132c3df87e70295 0x141c0a8414b879a 0x52a21dc0d91102)) (q (w 0x27c4414866118f6 0xf3421d84cb0f76 0xf2c48982c30016 0x52e49581fd019e) (w 0xf3421dcc5d0995 0x25040668c5a8e37 0x220428383570a6a 0x52c195871b01b2)))) (q (q (q (w 0x244c49582c303fa 0x141429d414b819e 0x52c4b948cd896a 0x256c26685628297) (w 0x24c2bd8573007a 0x12f44ab89e30fea 0x544126849b0972 0x22040a788cd0a76)) (q (w 0x2e5426584f501b2 0x20a441889f10f42 0x2c1e6814b0cbe 0x7f406783cb1226) (w 0x31f4049414b9256 0x232460c8532899b 0xeba266c3cf099a 0xa744bb87f586e6))) (q (q (w 0x23c299885f019a 0x93419584cd08ca 0x364440814f02a2 0x1e845ca84cb09ea) (w 0x20c43c089f11386 0x197c4198829104e 0x244c00583cd0d72 0x24ac0fe80cf0796)) (q (w 0x25ca047c14b12d6 0xf2c005815106ae 0x250449581fd019e 0x197a005cc75011e) (w 0x20a450d8661000e 0xcc419c87571042 0x1c6c3e187bb13e2 0xf441e680d90996)))))) (q (q (q (q (q (w 0x2c44040078586 0x24ac0a5896b000e 0x13ca003c0cf1226 0x1ab2005c51b0d02) (w 0x302a047c4890916 0x40402b848d0176 0x86429d405782d6 0x244c55187f914ae)) (q (w 0x16344ab895b060a 0xf441e6895f0b32 0x257a05dc00712de 0x2ec47c80cd8b36) (w 0x2ee003896f0cd6 0x2ec067c65512bd 0x199a05dc00712de 0x1c4b780bb019e))) (q (q (w 0x2b94556895a8177 0x27c40f181bd12be 0x104c3d1879b0e66 0x255c42f829b00d6) (w 0x12a4257848712d6 0x13d427e8969010a 0x15cc24d83cd079e 0x25cc05d85350cce)) (q (w 0x25bc067800712de 0x14746294085800e 0x24ac042848912d2 0x33433340858176) (w 0x21447c800712de 0x216003896f019e 0x25bc18680cf0cd5 0xbdc63d40cd800e)))) (q (q (q (w 0x25cc23184610d12 0x1e8c3cc873303c6 0x1614035829b0826 0xf341e780cd11f2) (w 0x12c44ab849b1256 0x12dc42f84b512d6 0x25bc26b80bb010a 0xa6430e4007800e)) (q (w 0x2ee1b3816c810b 0x207a066c0e70205 0xd7450f40cf8106 0x19ec1ae8b188297) (w 0x866255863483fb 0x4021e5c1950ac5 0x39c0a8441380ee 0x133625c842a88cb))) (q (q (w 0x41a279cb1309a1 0x5d4496471b80ee 0x6bc07082ee903f 0x2206041810690bf) (w 0x33c08248c989aa 0x233628f8bd2819f 0x1ca2495c249036d 0xfc2496c4a70f6e)) (q (w 0x25062108bf908d2 0x25660d782cf05d5 0x18ba4b4c2a1141d 0x1a4454985fb054a) (w 0x724152820092d7 0x124402c840293c7 0xfc2201c4210856 0x195c2b343f18086))))) (q (q (q (q (w 0x2ade200856a941f 0x2b7622c84dd087d 0x2c4e2fb86570add 0x91c5a1c045036d) (w 0x2e562ae8b6d8ab6 0x176450f86890c92 0x2fe61ae887e97a7 0xba4101826b03fd)) (q (w 0x36c3664c0b8f8a 0xc8c0934c0f81aa 0x192c3228af29833 0x12a4258801a8c97) (w 0x316e2c0899c98a7 0x93c62ec31f044d 0x2fda632c68d0d12 0x7e25fbc9a7002a))) (q (q (w 0x5aa01ac03d006a 0xc46024c199832 0xb8417282c3058e 0xd5c3454c05898a) (w 0x3d43644c678c92 0x125c3044c718e76 0x11dc1fc427d84fa 0x31de32a88d898eb)) (q (w 0x236263cc58d11b1 0xf7c2a94c7b8b36 0x236263ec18b030a 0x20bc3304c858b22) (w 0x31f44684c878d7e 0x3a43ec4c8991aa 0x12e43184c8b81c2 0x32362bd88d08c63)))) (q (q (q (w 0x1322647c4bd017d 0xa645bd4c91886a 0x30da64ac5831927 0x235446c81af0bb2) (w 0x235264bc5730af6 0x31dc3354c9998fa 0x239c5c08c989937 0x2e062b98c851936)) (q (w 0x1ccc5d38063020d 0x239c45c86611066 0x22044684c859936 0x2e062b98c851702) (w 0x41c03a8c8b0205 0x322c5df4c85990a 0x20ec2158c998f8a 0x238c25c808313c6))) (q (q (w 0x15ec2ba88d111b2 0x326c47388dd0306 0x302a64ecc851702 0x23443278b210106) (w 0x60c2ec8c970aba 0x3262605c1af11ba 0x7fc2af81c90396 0x234446c80830a82)) (q (w 0x6bc60588e30b02 0x23740c18c9d11aa 0x32145c08c9b11ce 0x17ec3e28bbe9817) (w 0x17643168c8b0ab6 0x238c25c85411076 0x160c46888d911aa 0x302c45c85870afa))))))) (q (q (q (q (q (q (w 0x23740c18b81190a 0x1f625c0cc9b11ce 0x13ac00a801b003e 0x14e429d849508de) (w 0x214c25e8c8f0182 0x238c0318281052e 0x321c64a8ba716f6 0x14ac11340c191ba)) (q (w 0x18b417381b30bf6 0x12e42a085d90aba 0x238c46888d911aa 0x15cc2c185870afa) (w 0x239c45c88c50182 0x2e04182830105fe 0x2bca060c8dd0306 0xd9c47788d90cae))) (q (q (w 0x18fc6248a830ce2 0x20cc41488970ec6 0x161c173c66101e6 0xc0417f88b9118a) (w 0x23440c58189030e 0x135c47388c109aa 0x323c47144958182 0x322c46280a1192a)) (q (w 0xa0407f8853078e 0x2dec1b3806300d6 0x1d8c3998c49174e 0x19840798833112e) (w 0xb9a3ecc8c10b0e 0xb9e0c58189030e 0x214e2c08c9711c5 0x285419289591621)))) (q (q (q (w 0xd441e489690786 0x22e442982e7118a 0x230446e81830fb2 0x135446884d711ce) (w 0x19a2060c4950182 0x6d41f742e798ee 0x17642ae855b0a06 0x2b02192c541143e)) (q (w 0x135c33541b38366 0x2a0c53788ee892b 0x2b123ecc189030e 0x2c462fb88538cae) (w 0xfba5c0c3671891 0xd341c54ba788d2 0x302e4238a06977f 0x1aaa63bc3010215))) (q (q (w 0x7245f04c858cae 0xbf41a0895897c3 0x30606088ea990f 0x100a10cc5fd0431) (w 0x164c46c44038936 0x325626b866e9917 0x1e9a64bc4d30cdd 0x160435983e90f12)) (q (w 0x235434485d911c6 0x19c4475820f000a 0x83e27a8aa8800b 0x17642a086890ab6) (w 0x160c46a88e311b2 0x2302554c5730afa 0x23141e28b819702 0xb7c140832b074e))))) (q (q (q (q (w 0x20cc399875716f6 0x23ac0c28aa90cc2 0x6244108671138e 0x2aa606088bd0316) (w 0x2314460839f1521 0x30445e8187060e 0xe7c1e188c496f7 0x23021cfc32b06ce)) (q (w 0xe7e5bd839f1892 0x1984419875705be 0x30445e81850312 0xd5c5c083c296f7) (w 0x135450b4b81860e 0x326646888e3142f 0x137c002857b0aea 0x132426584f508a6))) (q (q (w 0x22f45c0887501b2 0x13325c0c8eb0182 0x15ec468808309aa 0x114c26f83db000a) (w 0x15cc26484cb09ea 0x23542ec896a800b 0x285c468857b11b2 0x1406c88750a0e)) (q (w 0x2e0446286b911c6 0x2aa445c8b7b0ae6 0x271c47588dd0306 0x22f40c581891042) (w 0x1d5c16f40058182 0x132406c88749553 0x30445e84f50a0e 0x11c412885e896f7)))) (q (q (q (w 0x1d5c51682de9703 0x6140c4865f1066 0x2b32516c0c1117a 0x2dec5164acd89aa) (w 0x624410867111d6 0x1647380050316 0x28b62c185871931 0x29f41e1832312d1)) (q (w 0x54451688b9060e 0x60e46e818316f6 0x2dec46a8a171919 0x23bc471867b1632) (w 0x231246ec6b50d72 0x21d446e80d10306 0xb7c33080d90656 0x1d34413865f05c6))) (q (q (w 0x23ac0c28189000a 0x1647380c1117a 0x15f44718b1911a9 0xe7c45c41838b06) (w 0xb7c330832b0306 0x30445e81850312 0x208441486710cbe 0x1eec4f887630eae)) (q (w 0x62447380050f86 0x3222002c8eb0316 0x1fcc46c85990b1a 0x62c0c486711042) (w 0x294455641838ae6 0x1a341ab8874830b 0x2ab426584f501b2 0x31f41ef87f914ae)))))) (q (q (q (q (q (w 0x23521cfc0c1117a 0x60c2b9839f18f2 0x23620c1c8eb000a 0x140c188d10b32) (w 0x141858005192a 0x23bc3ad8a9e8307 0x61c338867b0c7e 0x30445e818b0312)) (q (w 0x62e32a8ace8313 0x1a321cfc00511b2 0x2bcc44b47f38a0e 0x2a7c564836711de) (w 0x324c39689c71892 0x15cc645866511c6 0x61c18688b9073e 0x60c4628189000a))) (q (q (w 0x30647580c1117a 0x238c3af86bf1925 0xe7c2b98c8b0fb2 0x3040c188c5000a) (w 0x22e463d82e68307 0x230400280c10306 0x30618383c2800b 0x4020c1c5230a69)) (q (w 0x122429d41878106 0x1ad41bc83b08313 0xe7e339863e85cf 0x297a244ca490991) (w 0x1141f747d98656 0x177c25a86368ff3 0x46281801090eb 0x291a44bc4bd0a71)))) (q (q (q (w 0x18c20c48b986ae 0x1e961e887a4917b 0x1d2a3a4c3d10e91 0xf4429f474b87a2) (w 0xf461e887648a7f 0x2eb21f8c46707e1 0x135441d47658c2a 0x215626a88549077)) (q (w 0x1192460c59713c5 0x16fc56e4465869e 0x217e180885e918b 0x2e6a468c59717c1) (w 0x5dc14448d58c2a 0x233e00788ce8513 0x308a46cc5bf16fd 0x19045b548dd895a))) (q (q (w 0x1216289848491c7 0x15ba473c59712d5 0x217a2b5c56b0c86 0x1e4467456f85a2) (w 0x217e2278bca80f3 0x2f4a467c4b911b9 0x127424248dd8b3e 0x109c0218a3c890b)) (q (w 0x23be2be898a91d7 0x52a4b5c19d1461 0x7c5f2414b8a0e 0x28b658b890093c7) (w 0x20e455687d9106d 0x198441489f1084a 0x2e040aa4a3d8af6 0x68c1714ac98d22))))) (q (q (q (q (w 0x2a2e54584c695bb 0x146144b1787be 0x2dee52482e496d7 0x1a2c27a832b0992) (w 0x32045ae4b7f8d12 0x2e6e283887e9703 0x140633e8501146d 0x1a425d6c5931291)) (q (w 0x19544a4446988d2 0x157423387f89797 0x27662ec89d90ab6 0x2eb65d683051929) (w 0xc56189831505f5 0x32125afcb5f136d 0x263c3f14bd38cf6 0x17841ad86908fc7))) (q (q (w 0x13f428187e297c3 0x93c6328b4c97cb 0x1f8c28d87cb0bfe 0x2f944ee86890bbe) (w 0x19ec46b898f119a 0x308e3a187a497cb 0x141c5644c29890a 0xc046034c4986ae)) (q (w 0x31e623185e8980f 0x3aa63dc57d1219 0x1462075c017001e 0x26c463ec73f0fbe) (w 0x9842fa4c8592ee 0x1af437980dc9913 0x11e420b4c8b800a 0x69a646c3f509a2)))) (q (q (q (w 0x15ec4c14c938456 0x1ac256dcadb1322 0x71c0fc4c998c0a 0x15c42e48ae69937) (w 0x7c4114ae78cae 0x208e434801b002a 0x322a0c4c1890a69 0x1a3a64ec0ef01ea)) (q (w 0x141429b4c9f8a0e 0x98430e4ca1896a 0x147c29b4ca384aa 0xe445794ca58952) (w 0x187411888d8994f 0x93462e4ca98c2e 0x5ac0a7815104f2 0x2874351414f82da))) (q (q (w 0x11542e98a2082d7 0x93600285530aa2 0x2876339850f0d39 0x132262ec79707f1) (w 0x144c5104c039806 0x52655c0050a1e 0x1a22656c4b7095e 0x32c64658caf8bce)) (q (w 0x2102087c005021d 0x1435e4841800a 0x36002800c8d7b 0x1b32360c0050d81) (w 0x1436146cd800a 0x1b2600286c88d87 0x1cf239dc0050e75 0x1439b473d800a)))))))) (q (q (q (q (q (q (q (w 0x1b1e00286c68e6f 0x2882109c0050425 0x145eb4a21800a 0x1db6002876c97af) (w 0x30b25dac0051769 0x146024c2d800a 0x303e0028c0e980b 0x262a002c00518e1)) (q (w 0x25c2638c59b0b4e 0x70a659c0df01ca 0x59265ac6c90e52 0x166c4ce4cb7813a) (w 0x1af436d4cb98b5a 0x694364871c9977 0x32fe28986a2997b 0x330632986551345))) (q (q (w 0x12ce2ef84b30c59 0x2f5a661c6cd087d 0x33161d883b706d2 0x11a2663c5d90c6d) (w 0x1934344446988ce 0x94412781549993 0x2ac60c78ab084a3 0xb465e4ccb8ad6)) (q (w 0x304a666c2df05c2 0xfd42684ccf85fe 0x303c3a54cd18a26 0x1b045054cd387ee) (w 0x85410f83609417 0x335e0628c8a99ab 0x142a66cc25b0be5 0x1ae44a9450b866a)))) (q (q (q (w 0x33761ee8cc299b7 0x337e2e385cd1635 0xadc48243bb8776 0x15d42be8ce1934e) (w 0x172425c862c99c7 0x17343454ce58b8e 0x195c5f84ce78b8e 0x16046704bf19366)) (q (w 0x1642004ce18b0e 0x79c20e856a99d3 0x171c2e4855d0ab6 0x34450d441d8b96) (w 0x18c54881d501fe 0x33b62c5856899d7 0x159a677c19d03c9 0x172c2e4856900be))) (q (q (w 0x1ea43c983f899e3 0x313456a88328f27 0x33ce07988ae95ab 0x337a67ac0f51985) (w 0xb543284cf7877a 0x148c679893685ab 0x325a67cc5c90d5a 0x2f141754cfb8b4a)) (q (w 0x6540ce891f05fe 0x33f6110828115aa 0x8844d78bc519cd 0xb7a680c91f19ff) (w 0x67416181e50e9e 0x340e32b86a88e9f 0x34160de83f30ad5 0x156a62ec6cd18b9))))) (q (q (q (q (w 0x422683c5cb0b8e 0x341c1ed84cb01a2 0x266c1838083083a 0x171c2e68688883b) (w 0xf7c26384f5135e 0x33944d34d099302 0x33844d989810d66 0x197c3308d030ae6)) (q (w 0x266c1dd85c90b9a 0x343618584949a17 0x342c4d58d0f8caa 0x1ac6774d0b9336) (w 0x16542c589810fc6 0x111c22284410ae6 0x78c68284169a23 0x126c4c08ce100d6))) (q (q (w 0x247c688862d19ca 0xadc411890519fe 0x26ac35989a70576 0xa0468189b31a1e) (w 0x111422085c90b9a 0x266c1dd85c7088e 0x20c43d088330e66 0x15744c742bb9a16)) (q (w 0x794682c195033a 0x156a687c5cb0b8e 0x86c689c55d1686 0x2c6a68ac5cb0b8e) (w 0x75458dc2df0656 0x24143ab85c70b9a 0x33f41618833056e 0x273449b8d150fc6)))) (q (q (q (w 0x2444d58d0f05ae 0x17242208445088e 0x20cc39982b7120a 0x2736140899b1a16) (w 0x27340de8d0503bd 0xadc48285c70502 0x342c41987330b96 0x338c68a898e939b)) (q (w 0x26ac16b82b7139a 0x107448249cd8122 0x338c2c18981131e 0x342c41489f119c2) (w 0x1072670c0911356 0x1076685882913e2 0xfcc2b581e70ab9 0x10744c084a1081e))) (q (q (w 0x171c2e48d0707b6 0x20c43d0899b0b96 0x111415a88231a16 0x2b7220ec441088e) (w 0x1cec36480ff01a2 0x26cc07780f506f6 0x1d5c4b285bd0cae 0x338e161876305f6)) (q (w 0x99467184010acd 0x72c49b82c305f6 0x20cc3b181bd03da 0xc1c2e485cb1336) (w 0x128430f85d30c3a 0xa0415a88231302 0xaec685882f06b2 0x269c670841d0fc6)))))) (q (q (q (q (q (w 0x11142208447139a 0x3c0dd81fe83db 0x7b42b58ab700b2 0x172c22285c90436) (w 0x338420e83071336 0x1664e689a705ae 0x32c09380e50eed 0x3cc457816901fe)) (q (w 0x20c03c80ad126e 0xad4183841d00b2 0x266c1dd82250442 0x269c6708445088e) (w 0x2c6a02cc2d7139a 0x24dc3f182c3033a 0x173402c89051a2a 0x171c22384450882))) (q (q (w 0xb5c68588330eae 0xd5c06c888c80b3 0x15cc15d88fb135e 0xeec1e180590656) (w 0x1f8a03cccf71356 0x11042c685991a12 0x27c44cd8447088a 0x16403c8d0b1052)) (q (w 0xfcc2684059926e 0x384074877680f3 0x6ee1fe8acd0197 0xafa02cc0591a01) (w 0x88410d85950b3a 0xcac17841ed80b2 0x12f431642bb875e 0x17602e8a948777)))) (q (q (q (w 0xafc2e385c90775 0x164110821b057a 0x39406f83d4857b 0xcac66f43bb8202) (w 0x137423c8cc2883b 0x134420780c5089e 0x16f41ef84cb098e 0x1dde034844192ca)) (q (w 0x322c27b84f90f51 0x27364b285bd0d86 0x3bc4e68a3d135d 0x110426584c707ea) (w 0x209c4e1882913e2 0xf7c62688310f42 0x26042b9806900ce 0x164c4d5893703da))) (q (q (w 0xafc15e858b131e 0x241411080590436 0xdcc06882ba8883 0x191c4d984cb0d6a) (w 0x6742b88ae7123e 0x78c0f281bd032a 0x89447085c90882 0x25342b982810b96)) (q (w 0x27c441987330f02 0x26ac49b8c4d1052 0x26041ef89050b26 0xaf42c5898f03da) (w 0x88402c821b057e 0x105403387768577 0x15cc1ef82bb07e6 0x20a44f881ed1302))))) (q (q (q (q (w 0x20c43d088271386 0x263c2c989ab189a 0x86c15f82bd0b16 0xaee482822100b2) (w 0xe5a15ec6b50fe9 0x198c4d542bf8a46 0x1572220c5730b36 0x894110898f140a)) (q (w 0x209a331c5cb0b8e 0x2b0c17d46d98db2 0x20cc413876313a6 0x26ba3fac65f0eef) (w 0x27362e486570f96 0x2a0c19582c105d5 0x79c4e689b3057a 0xaec14081bd03d6))) (q (q (w 0x1d8c3c08059129a 0xc040dd41e79066 0x3cc457805d156e 0x79c2b4856b0cae) (w 0x172c22282210b92 0x223202ec0590576 0xcd44d781bb993e 0x171c2e683af0656)) (q (w 0x1e0402c894d0502 0x26cc32b86b083cf 0x17242e6836706e6 0x20cc0f3891e8d63) (w 0x2534358865f00ba 0xf7c4e8405d80b2 0x7b44c081f503ee 0xaec02e8591131e)))) (q (q (q (w 0x17435a8bf080bb 0x100202ec059129a 0x7ac0f3c66b09a6 0x166c2b48cf10ace) (w 0x172402e89ab0caa 0x24dc15d85cb088a 0x7d636c865a80bb 0x165c4d589a70d72)) (q (w 0x1644a685730b36 0x1741f9850d0576 0x26ac35a84f283ef 0x15a432b86551366) (w 0x172402f81f709e7 0x143402c894d0b96 0x1b1a0fbc3f300ba 0x70c12687230466))) (q (q (w 0x17b42f786390ce6 0x2ee43518a0700a2 0x16f41b98777057a 0x14340e8828112ca) (w 0x16444c7857300ba 0x20a421288330f02 0x1ae4220882713a6 0x1644a68597134e)) (q (w 0x93615d859b1356 0x7de22281f70801 0x15ac573824d1365 0x89447085c90436) (w 0x1fd2126c9370b96 0x26ac220c3730d6a 0x159c50786551366 0x24dc12681bd03de))))))) (q (q (q (q (q (q (w 0x1644a685cb0b92 0x7be02e850d0576 0x111422081e71355 0x340a0f3c9370a1a) (w 0x15940f389b3057e 0x17242e681bd03d6 0x1644a682250442 0x7bc0fb83fd00ba)) (q (w 0x7dc0f684f30576 0x17428681ef07e6 0x1644a685cb0b92 0x83c34740599336) (w 0x173419589af0ab6 0x154202ec5cb0b8e 0xeba0f3c2330476 0x141c1b041eb93ee))) (q (q (w 0x7be366879683db 0x13220fbccbb00dd 0x2aa4426420f9646 0xaee09c8a64849b) (w 0xb7a15fc73d1021 0x33c40e64441832a 0xc244cd86550ad2 0xc262e485cb0442)) (q (w 0x89410d830503d9 0x17342e3868919ce 0x1a9a0f6c9af0612 0x17242e686530a46) (w 0x7b4619899a8437 0xc260ca82e483db 0x266a279c07f10d1 0x269c2b2c1ed0b26)))) (q (q (q (w 0x1fd632a866a8db3 0x337a470c4d71336 0x19944d986a90772 0x17242e681ed11c2) (w 0x86e10d83968773 0x26cc35482250442 0x17340f688e10cca 0xb7a1dcc3b90b92)) (q (w 0x16344c789cd833a 0xebc3bd8a411336 0x27de50483ae93a3 0x15944d3829913a1) (w 0x247c1b9841d0586 0xc144a68937120a 0x23841dc830b061a 0x86c56243b983da))) (q (q (w 0x253435b89af1366 0x199411282210b92 0x1b641dc81ed11c2 0x24120f6c8e10616) (w 0xa340f2421b8cc6 0xf9c2a943b98332 0x144c21f441d833e 0x198e3c083ac8acb)) (q (w 0x327a332c47709a1 0x1b662e385cd06ba 0x247a470c4bb0a65 0x1b0a4e8c88d0db2) (w 0x2742502c7370382 0x1a424e8c333066e 0x132417084f50656 0x2aa61ed8a689413))))) (q (q (q (q (w 0x1cea55bc44f0c3d 0xaea573c37706da 0x26ac1da83af026a 0x2840b442bb83da) (w 0x31dc07080cb024e 0x24144348447044a 0x1e0415d8299053a 0x25344d786d9111a)) (q (w 0x20cc33040cb99fe 0x33ca0b4c1ed1356 0x8941cc81690196 0x24dc1b986930442) (w 0x20aa065ccff129a 0xcac434866102f2 0x269c3198ce7097a 0x1642e385c90196))) (q (q (w 0x1b6444681ed1356 0x25344d7893706e6 0x33fc4a686b519fe 0x266a065c1ed1356) (w 0x12f443482971a22 0x171c2e4862f0c66 0xcd40dd416980b2 0x165c4cd41bb8656)) (q (w 0x17240b4862f120a 0x20cc39980590b8e 0x32c48f86b50cba 0x328a0b4c1ed1356) (w 0xcb40bd87370942 0x16f415e83b513a2 0xdcc41783590f02 0x13544c08763153e)))) (q (q (q (w 0x20cc3ab82c30a16 0x32c48f86b50cba 0x70a15dc1ed1356 0x1c3439182bb0516) (w 0x259435e86c10d86 0x19744198763153e 0x247c0f689ab0d6a 0xf8453442bb8196)) (q (w 0x13544c082bb01b6 0x1ad407780f501e6 0x32c48f81ed1356 0xa7427981008577) (w 0x1e0447d82bd01a2 0x26ac35a865d1066 0x74415d81bb03da 0x269c4d785c70b9a))) (q (q (w 0x6ee065891f02d2 0xcb40cd819d1391 0x33ac15e81e513a2 0x6ec482830f0532) (w 0xb0c1b980f501de 0x16f40b489a7126e 0x1ccc3b1878112ca 0x1ad432e88330eae)) (q (w 0x26ac065891f129a 0x5520b4c9af03da 0x65c57341bb8126 0xa5c03583af03ca) (w 0xe6623e843e8577 0x2822223c50718c5 0x20cc414875713e2 0x7b44d585c70cc2)))))) (q (q (q (q (w 0x111c44680d90586 0x32c48f85c7126e 0x266a065c169135e 0xe5c29187cb0cae) (w 0x89411085c919f2 0x5a606589b3135e 0x24dc67c839119e5 0x32e06589b302d2)) (q (w 0x26ac2c3857b0435 0x33920b4c57303da 0x86a110c0cb0ae6 0x8844d385750b06) (w 0x7b44d581691302 0x26020b4c0cb0ae6 0x160c2c389a70c62 0x26ac02c85c70b92))) (q (q (w 0x86e065857303da 0x3334110c22b05bd 0x27c402e80ef057a 0x20a407a87810eae) (w 0x15d44c7865f1066 0x5a448f82c312ca 0x24dc0f689ab0d6a 0x17606585730436)) (q (w 0x174112c62f134d 0x15cc02c85c70b92 0xc1c464405d8196 0x86e10d8905072f) (w 0x86c4c085810449 0x26ac02c85c70b92 0x166065857303da 0x17602c805d1299)))) (q (q (q (w 0x1d8c29186b11521 0x197c0798833115e 0x100467289a70d72 0x25340b4891f088a) (w 0x7b44d5893700b2 0x15a40de8a0f19e2 0x172c02e89b30cae 0x32c2b985c91336)) (q (w 0x1761ef883880b3 0x1b0a065c06b082d 0xec1f7416981ea 0x86e0e086c883db) (w 0x13ea112c47d0c39 0x13ce39c84458fa2 0x66439d45bd8a26 0x13c02a81e28b8f))) (q (q (w 0x11e430e404f87f2 0xcdc57340558902 0x14c66b45c9906a 0x198441389c309a2) (w 0x174c65545cb800e 0x1a6c30e861910be 0xdb65bc836d06ee 0x287441085ef1709)) (w 0x1cfc39580c90ce6 0x13c3c887970d82 0x173602983cd13a6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,262463237744594295481530728452),(3,67),(5,1148538865957093530),(6,1805979735667294212),(8,139102718107836),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,130868728892618215167950853),(26,6789194545579405975685),(27,14497022085),(39,807226369961993509482862608425),(42,111225898279992692591681584),(43,8191327261156189618324),(44,235),(46,126034354072496121615654953),(57,118759605018759),(60,22952861790),(66,911162558709727164256689332265),(71,140201759989950),(72,16712007873),(93,122056462254143),(96,106115624304809),(99,1270064574955225115),(101,99135754491495030974652433),(102,118759605313693),(103,68916741616798397803937940),(113,6936791010669057171596),(117,98966516703367),(133,101166412365969),(135,2150128559605231334346751075393563),(145,1387141674270367764),(146,136905372786904),(148,188031254069318),(162,4501446939737518915604),(164,139100369084573),(165,1139543212245295261),(167,579423041885843643565534822548),(179,8449478083853298245780),(180,1787965339640938500),(181,2596462900193605457090606491222064),(193,140202498261151),(194,196269604307017),(195,118760746066068),(196,14765719759),(197,16712007911),(210,10773348923201055662084),(211,10773348927599370608644),(217,9335097462319832539309),(219,810742502202318980),(220,1026915284316102788),(221,544755279439118144215819878532),(225,1324083581899038726),(226,1324087980348203014),(230,95668787273862),(231,574473697957081921931403395206),(243,13134550210374361653293),(245,11400664334043095466032),(246,112163609419913),(247,1472713363241877508),(250,576527279736995910),(251,21763099804354644795244548),(254,9408979020804116619421),(263,186931473350748),(265,1806001728584532012),(268,9408924972659309617328),(269,122406174453919455710953476),(272,11363464594523140005933),(273,626468390451434468412533047458),(274,911162558709700129464718516272),(286,130870204740245898366582796),(290,76473192157747075364536482),(293,76472970796818191319736488),(294,1724911646188912676),(296,1067474069576982676),(308,130870278536229392593764366),(318,131957436235919),(324,11806492703663698731025),(339,8633945523490613641361),(344,89464347858006906830659592),(348,1085481870748164238),(349,36906484864752656242797881522467237937995651031057),(350,96718751587136349269319728),(351,1652879341253935148),(358,14905230450026009223186),(362,75566940541927565508903058),(371,96718751587136349269131295),(388,1387199398966370324),(394,1396149423549374502),(398,124826092160020613624643610),(402,626470506219363908129392132277),(403,16711614612),(404,136904701681880),(419,8633927506343123763357),(428,3481969),(434,5111763976437244051550882002862228),(438,4650206290807966624812617752350180830123384880),(440,9335137996365948010660),(446,115457138711704185023717407),(449,520004296064489325491672697546132056031262),(452,8633945526239057166495),(453,9408893426020367302818),(454,14563606600),(455,69823140833611887920095368),(459,13490462889),(460,123314529255307582965866562),(463,1878070870179274802),(476,89464348029149190027550728),(477,7969889745239352082566),(480,631425893227580086235621040293),(485,1062977070777794597),(488,26374602851),(489,887298196832829572),(490,896305396087570564),(491,14631461010),(492,124804368744580),(500,11953940561512800755716),(503,112163609419908),(504,125359158239381),(508,1468216364308684806),(511,126457663258823),(512,113263121064070),(513,72241878047170969462145105),(520,74357719601440902302261449),(521,118760745894023),(526,13134550210374361489413),(530,3416421),(535,7969862720342314778756),(538,22885113960),(541,306277763567206420),(543,15053020595190753755202),(544,1387199398966370354),(546,1747447788750864412),(547,139104060186781),(548,119860593524899),(562,990898033041580186),(564,139101979844796),(578,1860056472676327497),(580,20737392660),(586,16712122552),(601,9335137999664684048585),(609,1144046262788145326),(614,8892375597402300121224),(628,15237560095721850101786),(630,77077581330140232613699719),(631,1044962122512498852),(632,140202498195615),(633,32039965719552235623956508),(640,139102919237789),(645,1387144422915194909),(661,1139543212245352635),(671,26106167395),(690,123315119551120691390152770),(693,1071984270166769830),(695,125906229469331),(734,314468810018006635750791594012),(739,122105418945716624359235621),(740,549917575168334748804420467714146749906973),(741,36573843389476818275966980),(742,169913210505056679441387626078499257310410275976842964398097375236),(746,1639371844329504812),(747,1639370194458083372),(753,72846562326915467196104877),(756,1080994217999302828),(760,1648386740367253582),(761,1648379043718479918),(762,1648386740299874350),(772,1080995317645164718),(773,136904701575369),(774,1144045712428351662),(776,945824880326240151319123312689),(799,229256362475570),(805,140201894068383),(807,1022418282630906004),(817,15975173135897138167840),(818,188022797246543),(822,136905708339381),(828,1751969532534800442),(854,140203706269886),(855,1884318),(862,1751936540138848260),(863,3481897),(864,1769950938648330244),(865,1787965337157812228),(866,1026930678283411508),(867,1769972931565568044),(868,1823994134176776196),(869,3318039),(870,1842008532686258180),(871,27985150020),(872,8633927509091902857378),(873,20871626822),(874,128452426897000134244352014),(875,97021019899522999416127536),(879,3350793),(882,3318029),(885,3318031),(886,3350799),(888,3547409),(890,3252501),(891,8892393620597372231855),(893,3252503),(895,101709120962600),(898,3318043),(899,8560158541697680457863),(900,3547421),(901,3547423),(906,3318049),(907,3350817),(909,118760746188935),(911,3350821),(912,3186983),(914,3252519),(915,3285287),(917,3350823),(920,1148555905367113890),(921,3547433),(922,14757656497436332810258),(923,1783483730447679532),(924,14352044320389790793794),(925,1819512527466643500),(926,1842030525603495980),(927,14499618272979467206722),(928,14794766178158820032578),(929,14942340130748496445506),(932,26643038307),(933,27381235811),(935,257522055762161382530610438152),(936,160950945671151468505186172948),(939,3547445),(940,2548009),(942,316951037953259041289128001574),(944,3449175),(945,3547447),(946,200118431785009),(948,3219773),(950,32038784983802034472189980),(951,3350845),(952,3187007),(955,113945981437170503245029414),(960,3547457),(961,3187015),(963,3252549),(964,3285317),(965,3318085),(967,3187039),(969,262470492037476336092599304198),(970,3318087),(974,3023177),(975,3481929),(976,3514697),(978,27112800355),(979,1801509128435875898),(980,14610298737421724516418),(981,1837537925454839866),(982,1819523526945357882),(983,3219805),(984,3219821),(987,3318097),(990,2793793),(992,3984965149814021496868),(994,9335106447525834768546),(996,3449161),(997,1148557009711120606),(999,3318109),(1001,14496727049),(1004,139095536541757),(1006,80273342496875),(1008,756685010740740136),(1009,1026940575633997924),(1011,3481957),(1012,900800198816596040),(1013,864771401797632064),(1014,138548264091780),(1015,1144034165945630846),(1016,1080944183911415920),(1017,139104999669917),(1018,136904701575352),(1019,846777897163456669),(1020,112163609419941),(1023,33853944744784538091667500),(1024,80273342496822),(1030,126453636186244),(1033,124524082295756912652320816),(1035,16711688340),(1036,15200626079025269907526),(1037,810728206269186100),(1039,4686017966014822866973),(1040,227057339220018),(1041,981897982155816976),(1042,881506399244266231986032812052),(1046,972878686729945221),(1050,38690090808144070703448096),(1051,107598382910851808959569961),(1052,126034354072493372836585513),(1053,132506654941319),(1054,1134992872366907445),(1055,1026930674324283433),(1056,51177427936563469212387987541813526534),(1057,3137845),(1058,1117012568181407864),(1065,1148557009174192318),(1066,132506520723589),(1071,27985059917),(1072,5132046386041928847735396098187420),(1082,1139543212446818480),(1088,118760746188969),(1089,1148546562806874247),(1099,132506051084433),(1105,990910679237648543),(1106,711649014467035166),(1116,1139543210634780829),(1118,12101681162682389569604),(1120,8892371076208741654664),(1122,15053034108739421585474),(1124,13490389161),(1125,9335178533160573698252),(1126,1148557009711145167),(1127,8892384605701603131529),(1128,9076883578782177681577),(1130,4021795576570601553969),(1132,32946918338680239438708780),(1134,76473745654667421699965096),(1136,999920078052466833),(1137,945862058632498914051732004926),(1139,5132046388158065644493244875423901),(1141,70126110225834137407889544),(1143,1035953266741813289),(1162,1148557009375502556),(1173,810740302977540228),(1174,10884083451182356987920),(1184,71637415128356456089854150),(1185,316949223900316223354356105245),(1196,8449455565305607004329),(1198,544992734080311325),(1200,8892303531561723437192),(1203,9408924974860010840240),(1204,8633945523490613698722),(1205,38690090794627773793378324),(1206,77078356160941473930887326),(1208,1116972980930379896),(1210,1144039663100477509),(1212,139642339319839),(1248,316949223900316227203116556317),(1249,3383639),(1250,12654934849062871531528),(1251,3383607),(1252,28318010464902690997973752619012672195767316824068),(1253,131401304367238),(1254,11363649245956354228265),(1255,140203706269907),(1257,3383679),(1258,101712879157288),(1259,1067452075250319412),(1260,626472924403049034315885772984),(1261,101716972797992),(1262,140204712886460),(1263,1121515067961442473),(1264,51681744683028),(1265,8634058124478226407589),(1266,1085489570752692425),(1267,1148557007965921461),(1268,101716973256744),(1269,115457101795697489711996990),(1270,1148557007965823149),(1271,631422266450292401673656877215),(1272,3416405),(1273,101709120978984),(1274,7221164273386175812283920135528516),(1275,14130782456952109105200),(1276,1270082716897075218),(1277,119309897105472),(1278,139652540383304),(1279,119307615404062),(1280,101712879058984),(1281,140204713017532),(1282,17613609726801645310645872814238875652),(1283,115457138711704185023766583),(1285,2435213428603421245444),(1286,136905372541112),(1287,9408911461862038323398),(1288,833252796777431070),(1289,1396146124410445839),(1290,1085473625686319273),(1291,16175038665),(1292,119307481186332),(1293,1387138925356941332),(1294,1720445434923434075),(1295,1139543212245614780),(1296,262470492037476332793191841836),(1297,77077913407565104177053858),(1298,631420150387215060626339782813),(1299,9408924974860010389679),(1300,1139548159443738805),(1301,1148524020201029791),(1302,1035937876733272169),(1303,16107044895),(1304,4722911448664683872276),(1305,140200685854862),(1306,36574175475913290428973073),(1307,1139548159443640477),(1308,1148557009710989502),(1309,101708449873960),(1310,76469022657594832114327593),(1311,1053947328648847525),(1312,3416373),(1313,101716167950390),(1314,1139543211641512124),(1315,1139543210634739869),(1316,2793781),(1317,1535756613347213332),(1318,306273915075067924),(1319,306275014788022292),(1320,2924885),(1321,3837377684774584614932),(1322,2596428234244067602451461721817108),(1323,3514709),(1324,1121531562716209321),(1325,8449437547608159887508),(1326,1044936279962443912),(1327,139100838273117),(1328,8855464075059792781364),(1329,1080989263015518262),(1330,576527279736979476),(1331,9371972920119112179817),(1332,70376864907284),(1333,579414275993158905325264584863),(1334,9150665995397530320961),(1335,17114800312),(1336,139102718132381),(1337,140202229760159),(1338,8523301086745796616327),(1339,139104999612573),(1340,1053961074020769989),(1341,9335137996364538290345),(1342,1139516820946288797),(1343,118760745894033),(1344,136901613240372),(1345,11437553318590417354790),(1346,279804976653788186214161260582),(1347,8412616104406569263134),(1348,2150183033198643116711202311913476),(1349,3837337142482669436936),(1350,9335097462319832735940),(1351,9335097462319832735908),(1352,1396149973036736550),(1353,9335106447525364908189),(1354,9371945894126522982542),(1355,12544848947193273139292),(1356,14094442980832518856798),(1357,89464348029142593159110694),(1358,89464680070535919931039782),(1359,11437553318590417379366),(1360,186923151171613),(1361,107598124629397786098835497),(1362,1026930679088717888),(1363,1085498367650955437),(1364,108310486261780),(1365,70729281719427357939589277),(1366,186923755470921),(1367,125357747904566),(1368,8634116660276118233255),(1369,125357747904517),(1370,1044961022798503973),(1371,911162558709718157058307104816),(1372,9408830389920510238877),(1373,89464680070542517336350758),(1374,1139511872942645421),(1375,3837251568591855321096),(1376,9335097462319832473764),(1377,14093889002891697963059),(1378,1148557009711120574),(1379,2596462902913799249707861398642729),(1380,76473413554722349822222484),(1381,22818234460),(1382,110513268007060),(1383,16712122600),(1384,136905708339401),(1385,136904768807128),(1386,36573843420999817516859428),(1387,3137893),(1388,14093889002893577035807),(1389,1080989268317249641),(1390,11363649242107861958661),(1391,76473745600617077198487733),(1392,1026930674324283446),(1393,579425156510034405670633357471),(1394,1121523316177813670),(1395,14905541226988472623148),(1396,186923755315220),(1397,631420149317294897153206141076),(1398,1144050652847792159),(1399,869298644079460514),(1400,8633945525139679756445),(1401,1148555360443285663),(1402,12544812900801583775764),(1403,1144052852475240513),(1404,122060287901789),(1405,139102718107849),(1406,7464243680950084929586951121928201),(1407,3984965149814424109076),(1408,72846414577305998371078303),(1409,12544812889798481444884),(1410,132506051084495),(1411,9408708777335394304030),(1412,139654889455711),(1413,8892384591956164354210),(1414,70729281737446154495582353),(1415,12544925484194662359108),(1416,1148557009375518910),(1417,9408924972660920205478),(1418,8117414171977157157012),(1419,3837377681476855341064),(1420,1139548160853319868),(1422,9334921797192333410452),(1423,9408911461310067622054),(1424,1022420481855627428),(1426,99136086640974748669059080),(1427,130306893611213),(1428,1085498367650898096),(1429,9408911461862038323366),(1430,99135754491495030840434705),(1431,1080989263015518249),(1432,16107421808),(1433,999903582626242705),(1434,1085498367650947248),(1435,1080943079768596521),(1436,76473450493247044613284016),(1437,9150233644881339097129),(1438,77077913385045457242562722),(1439,1135039062794510441),(1440,70729281719427358610702495),(1441,887308094182588581),(1442,9335106449725394895010),(1443,8855301925678172479529),(1444,14496292957),(1445,4722911454162846089248),(1446,77078097884006443725979810),(1447,1144046255405473857),(1448,1135039056150732865),(1449,1080973869852729385),(1450,2064415),(1451,2064542),(1452,1085473625417883821),(1453,9335115476717939490980),(1454,631423777607526361175199858847),(1455,1144052859924390009),(1456,138553767559237),(1457,125355601207437),(1458,918830541721149572),(1459,8412616116501197168692),(1460,1135032463845695593),(1461,247610980104290664207699984388),(1462,584377824689863841435209760933),(1463,68916889132195395157598356),(1464,564567155771016743521914953876),(1465,76473671863186975331123381),(1466,27984953364),(1467,139102986403963),(1468,13577380161132121882672),(1469,1535760461839237140),(1470,9150454357554480742416),(1471,9335178530949804883988),(1472,5172640920948884651433240422531231),(1473,6004321182858058023628419872620550),(1475,869299739899117598),(1476,76473782543651419803058348),(1477,139102986404027),(1478,1139516820744847508),(1479,981897982156210240),(1480,115463853331053361089617967),(1481,14093889002893576904751),(1482,71335183677961894706446504),(1483,14093889002891697856559),(1484,1720445434923409470),(1485,1139532214645030940),(1486,107598382910851807147368453),(1487,1396185707433091110),(1488,1639371844329504817),(1489,1603340298196131876),(1490,1139542110049312935),(1491,130305551278212),(1492,9334921795542864658580),(1493,106115557138460),(1494,1121528811252785216),(1495,13134550210374026240036),(1496,9335043396581295685780),(1497,9335043399330074755220),(1498,33853944681723146380099628),(1499,1720445434923409502),(1500,14093884495993535733819),(1501,990891432280416320),(1502,107598235323386772811522116),(1503,77077654945958850085691554),(1504,76473671809121789301661864),(1505,9335178523264364986522),(1506,106115557138606),(1507,386605299826214757733571640212996665507844),(1508,13134824933800324931652),(1509,136905775120448),(1510,23958618180),(1511,1603340298196131908),(1512,14093889002892771704891),(1513,1148557008704356542),(1514,1148557009375109293),(1515,14905446628855839596585),(1516,9335183041156771053688),(1517,107598235323386769858469924),(1518,42041825436218292447837640288003129506),(1519,139104060145851),(1520,1139543211641315501),(1521,626473226634512921529914081442),(1522,9408979023553701380196),(1523,70730204155725627308146742),(1524,77078097870501145153880262),(1525,9335043392731864080532),(1526,107598235323386771133538345),(1527,14094388903002306756670),(1529,103366442524835),(1530,869295895300300828),(1531,1080983771162443888),(1532,9334917296341484306460),(1533,9408965512754818834591),(1534,140204444549336),(1535,846776246755033235),(1536,999917878425141407),(1537,70376865103892),(1538,762599174271048242202402865158),(1539,846776247694729373),(1540,118761148981407),(1541,125733008178428533008769079),(1542,986375739904491654),(1543,1842008535035191302),(1544,65289410679069455187738664),(1545,972888032780132485),(1546,58337460013468885198209064),(1547,1139548160853319900),(1548,67103426629303007033049230),(1549,495230423574843420504071676036),(1550,128453091209504457738747984),(1551,14899937373),(1552,114912388505734),(1553,32040224014508261408079938),(1554,8855464068462723014696),(1555,70126147029240945290018964),(1556,68623971428222434803313331176362025026),(1557,1468234506250543110),(1558,562167740377468726448104565212956546547756),(1559,8892375604550803300525),(1560,8855193826645483528232),(1561,136904768807096),(1562,229254953140297),(1563,1062977070912282788),(1564,1121531563320582328),(1565,1121526065091354820),(1566,1148557009912316094),(1567,9408830375624912994344),(1568,1085497268139270320),(1569,911162558709727164256689332241),(1570,132506051084489),(1571,186923352809492),(1572,9335133490564880900244),(1573,1148557008569901229),(1574,206716307021865),(1575,140204712566941),(1576,14899970129),(1577,1053962173599522951),(1578,14698610843),(1579,9408884439714182586569),(1580,16711925980),(1581,1080990362527146057),(1582,23576710133423741717233668),(1583,1148550411030347951),(1584,1148539963522277535),(1586,76473782516625421978943650),(1587,1139540463332106397),(1588,132506051117201),(1589,9335137974922450903197),(1590,1031427680908943508),(1591,1148555360108077278),(1592,136904835407972),(1593,8892384605701603426437),(1594,1468218013576126470),(1595,99517144924305),(1596,1080994217999343788),(1597,9371702663459204046949),(1598,311992929939422357805041467422),(1599,990910677895061637),(1600,9408979023553700946079),(1601,1148557009911931039),(1602,76771438552926975259410462),(1603,1031430430090764457),(1604,1648386740299874343),(1605,19949194611137382822494212),(1606,12619050184275017670664),(1607,1085464276951482504),(1608,66527433555988),(1609,10773348927599706152964),(1610,16712007864),(1611,136904768561336),(1612,77078245480481981489201327),(1613,55617081744409742328004743),(1614,2435217944298347732996),(1615,1139548160517439645),(1616,132506050994333),(1617,111225898279992691584786471),(1618,140202498187465),(1619,1148555360443310239),(1620,500916914047738640329096488782097111679042),(1621,314468810017930061361778638892),(1622,1053962173599064197),(1623,1139548160047939757),(1624,9335178533160036696237),(1625,1116979029250982008),(1626,19948973304261589440970756),(1627,389327891109150983242244042177918917541894),(1628,136904835407984),(1630,247607956756593339174915981316),(1631,14093889002892771844158),(1632,16712130686),(1633,262470492037476332790507159556),(1634,8194885800189954724829349793832992),(1635,9335137996365947863216),(1636,139104060407987),(1637,589330189420618157237992784041),(1638,51177306242105847302383458256748167174),(1639,972888033384112261),(1640,188025011822665),(1641,30226798274494133749325845),(1642,864795044384989340),(1643,2435204420304856203268),(1644,1648379043718479921),(1645,1135012667871666289),(1646,2150158270770895451292580360273924),(1652,113263121064073),(1654,74357830308926942525276326),(1655,89464348029142593159110664),(1658,262470492037476332792990285828),(1661,136904567234744),(1670,16712122561),(1673,71335183677961894102401192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de42e686650449 0x892318c9c309a2 0x1b343cb804f18ea 0x20cc39984d100a6) (w 0x20bc1ac88271386 0x4d41d7404f8cc2 0x13ea32ecb4b044b 0x7bc63a4665886e)) (q (w 0x1c077804e83df 0x3bc07a86cc8d63 0x20ae5b584c68db3 0xbc2434cae7197d) (w 0x22361ae8c9f0ab2 0x22be1f18bbd098d 0x171410887351041 0x2d3c6278b508e6b))) (q (q (w 0x141c5f548fb911e 0x22d42918af6920b 0x22dc29087ee923f 0x247c1ae89dd148e) (w 0x247e35a84b90a6e 0x17dc49bc6570f95 0x259635c88fa929b 0xfe24c0c6b91271)) (q (w 0x148c634498f886e 0x269e482887c9337 0x144c4d5ccd917a1 0x1cdc4d7c6b515ce) (w 0x1cd62e187349367 0x26ae40589ab0e6d 0x2e3a4e8c3e3098d 0xd445fc4a098a42)))) (q (q (q (w 0x2c8e4ee893e9637 0x2ef64948b8586a2 0x46c25d8c531395 0x28cc0b685370d5a) (w 0x7124e5c0590a46 0x2f460f081e504aa 0x2ef25f5ca7710f9 0xd441254bf18a26)) (q (w 0x2f4e1c88bd297f3 0xb360d382070599 0x32a2627c1bd0ad9 0x16846634c638d66) (w 0x265c0a589b8993f 0x24e40fe893e9977 0x7120fec93110fa 0x69c0f18cc7840a))) (q (q (w 0xeb266fcbd11926 0x81c1028233070e 0x337a670cc93034e 0x1b0436487230e3a) (w 0x33963958bd099c7 0x2772673c3730d3d 0x1eb44104ceb86ba 0x33ce1ee8c5c99e3)) (q (w 0x32ec44a4cf7887e 0x1eac4104cf9937e 0x2e165c2893c99fb 0x33fe0f08c9303c5) (w 0x3406014840916d5 0xfa4681c42d18b9 0x341e21b8c5c9a0b 0x3172684c26103c5))))) (q (q (q (q (w 0x17245a54d0b879e 0x2ee435a8bd70b93 0x344635986169a1f 0x13ea68ac01f1035) (w 0x6c68a4d17887a 0x1c8c5e84d19802a 0x347612a8d1b8d8e 0xb92672cce5087d)) (q (w 0xe6268fc3330342 0x2b9c4f586a309be 0x1faa1ccc6c90d6a 0x55403b8b6317fe) (w 0x39c58d8c7f0202 0x251443f895313f6 0x2f5c31885f296c7 0xddc1fc8795101e))) (q (q (w 0x1ad44f58a1d140e 0x134402989d31772 0x24425ffc4371386 0x137c27b8bff16c6) (w 0xd644198733104e 0x114c27a8661105e 0x2ffe1ef83e70a86 0x1bc1d783b915cd)) (q (w 0x2f5c68781790272 0x1c21f87430dbe 0x24a2690c6b51772 0x285c4a74d2381de) (w 0x2f6c56a4d258d66 0xbe41bf873b0332 0x1a7465f86390cea 0x10fc23e89291a4a)))) (q (q (q (w 0x251469186c90d9a 0x134402989d3000e 0x2f6e1ef83e71386 0x1c39c8d210889) (w 0x18c614c8630888b 0x150c5578a171271 0x11f465f83730c62 0x1e045ed86b5088a)) (q (w 0x20a421288330e66 0x13d4417835913a6 0x270c268805308a6 0xf7c1f38661104e) (w 0x27c426584c917fe 0x2622222c6611052 0x21f41ae891f13ba 0x23ec62e80ed127a))) (q (q (w 0x14c27a80070d72 0xeba318c9c309a2 0x82c102825d067a 0x1bc14b81df038a) (w 0x1cac36f854917a2 0x1e443cb88210ed2 0x1c62e83f90192 0x270c268863100a6)) (q (w 0xcf40778c5c867b 0x14c27a800716c6 0xcf62a189c309a2 0x314c318c0151a29) (w 0x13540c4853b15f6 0x13dc19e86c5124a 0x209c21b84db09be 0x198441987330f02)))))) (q (q (q (q (q (w 0xf7c1f3854309ea 0x1c3c9433d80b2 0xf7c02984c908a6 0x198441489f10996) (w 0x165425c84208ed3 0x24cc47dc4d50f23 0x1ae448fcaaf1272 0x19ec5f54b6387b6)) (q (w 0x247a5ffc93f17d7 0x24a41ed8b63010a 0x13441f9882f06b2 0x150c33088271386) (w 0x25540c188a096c7 0x2144dc4d1593f6 0x34864ba8a17169e 0x2cc4465846314e5))) (q (q (w 0x19ec34484d5142e 0x17dc29187ca9a4f 0x25f445389830cae 0x1ae430b4d279a4e) (w 0x19ec34485cf1a4e 0xf7c2a18d151a42 0x34ae26a81829a53 0x34a45b089bf16ae)) (q (w 0x20bc1ac8b6301e6 0x11f423b854309ea 0x1324265833d0ed2 0x1344222882913e2) (w 0xcf633088271386 0x2484222c6b90109 0x2d8e3c889b88ed3 0xf6c4fe89751346)))) (q (q (q (w 0x1fb2696c3df0a86 0x40c08380e100ee 0x2fe45b084d5199e 0x333e2a1807785fe) (w 0x187423e86b10b99 0xd6441987330d66 0x209c4e184d1105e 0x17361ef83e70cc2)) (q (w 0x249c441851b0c61 0x12ec42c829b0b9a 0x248429d81890936 0x135450b853515f6) (w 0x150c66786c5124a 0xe444e545cd80b2 0x39c1a78b708c63 0x173419e434f85fe))) (q (q (w 0x132c264845309ea 0xcf6330882913e2 0x170c41080c918b9 0xf7c19e85c50872) (w 0x27c4265800707ce 0x270c26880531052 0x1ba19ec661104e 0x13ec6878cdf02f2)) (q (w 0x1c7c36f87d5131e 0x1e2c3c387210f06 0x274c1f487850f1a 0x270c268805308a6) (w 0x1c643928cde8d63 0x337a3c3c7390f52 0x1c7c39586cd01de 0xfd4204898f887e))))) (q (q (q (q (w 0x2dc66918b6a9397 0x333e41082f719fd 0x1b34364874b0e3a 0x263c26f892901de) (w 0x114c5b883f50812 0x1cac66f498f80a6 0x2dc629f874b0e32 0x1ac406484091042)) (q (w 0x1c56c8a071416 0x270c268805313a6 0x3bc3584d238d6a 0x14c229800716d6) (w 0x137c4e589c309a2 0x14c22980071a46 0x1c4c789c309a2 0x270c26888330e66))) (q (q (w 0x15aa358c661104e 0x25242c78d2517de 0x251c4a2892905f2 0x272e0de84d107e6) (w 0x2fbe36387230389 0x2fbc1b98c2b0d45 0x1ad41468bd70f2a 0x78412a89cb1772)) (q (w 0xf84014803103ca 0x274c41987330d62 0x270c268805309ea 0x2e0a358c661104e) (w 0x5e433c8ce10416 0x1bc4108bff052e 0xfe466f87a5086e 0x24f4487878b0192)))) (q (q (q (w 0x14c5b580ef01da 0x1e0c3908771000e 0x1e3436f871f0f0a 0x1e1a36fc45307d2) (w 0x3245b8882109be 0x137c667478399c6 0x10fc3c3c74b0e3a 0x1e0c07786cd0d92)) (q (w 0x263c36f83f50812 0x1b7e0298453000e 0x34544c7c0f31251 0x2fbe0fe893c96e3) (w 0x249c48c89151241 0x13dc5f74c2b924a 0x43c1b5816497df 0x13ec07b809d02ea))) (q (q (w 0x28843e886fb0dda 0x1c39c87a9087e 0xdac0868164813b 0x1b2c27d80f702ea) (w 0x1c8c39487af0d8e 0x2fbc04e847f17a2 0xa5c0f0825500a6 0x2760f28299051a)) (q (w 0xfe441087950f49 0x2d8a087c43709be 0x1b2e4d1898913fa 0x2cc426a84bb14e5) (w 0x349c60b8983166e 0x285c4db46ed8532 0x19ec37646fb930e 0x3cc14c86cb0df6))))))) (q (q (q (q (q (q (w 0x2dc414c8c2b013a 0xf84014803103ca 0x1ccc3c086df0006 0xf6c27a88330e16) (w 0x270c26883f308a6 0x2763588661104e 0x1ac61f083f51985 0x132a365c4d514fd)) (q (w 0x20a44f884c9013a 0x248204ec33d0cc2 0x24f236fc917142e 0xbfc1e486ed86a2) (w 0x1ebe14d84a48df7 0x337a36fc6fb0dbd 0x1e143c687210e3e 0x175c30b46fb87d2))) (q (q (w 0x1b7c390c6b30522 0x1e541fc8c7508fa 0xa0439187290f62 0x1bec01881e517a2) (w 0xf841fa87828dbf 0x20cc39988270dbe 0x13d4330882f06b2 0x24f236fc05308a6)) (q (w 0x2084338890f1452 0xfa406487850a7e 0x1b7c01484091a02 0x1344029845309ea) (w 0x1b7e33088271386 0x28a44c38a1716bd 0x11f43528cbf0ce2 0xbe417b810f0f26)))) (q (q (q (w 0x274c5b5803103c2 0x3bc680869309ea 0x1e1a37dc45300a6 0xf8435886cd0d92) (w 0x114c02980ef1a02 0x1acc1488c2c8f07 0xbe417b8921021e 0x245c0f281e1142e)) (q (w 0x1e0c5b586fb0062 0x1ccc36f80ef1a02 0x14c22984f51066 0x198441389c309a2) (w 0x1bee5c2890e8dbf 0x1e1e49e8bbd121d 0xf2237dc4f50df5 0x28ac45a479386a2))) (q (q (w 0x2cde17f8793137e 0x245c4938d2b1139 0x7941408b63966e 0x1e0c6808b6b0062) (w 0x1b7c37d80f301de 0x13d44198733000e 0x270c268805308a6 0x225236fc661104e)) (q (w 0xf1a066c9fd019a 0xbfc06683c9177e 0x33617f8bf500b2 0x21ec44e8631122d) (w 0x272066c0cd124e 0x27c426484cb0dbe 0x27619e86611052 0x2de2318c6b5176d))))) (q (q (q (q (w 0x26b236fc6b90532 0x26c436f89a5122a 0x20bc1ac89d30c62 0x20a44f884c909ea) (w 0x28fa37dc661104e 0x1e0e17583c30cfe 0x26b41a88a290f26 0xb0437d894b05fe)) (q (w 0x170c48e898d1042 0x13d419e809d0b8a 0x209c41489f10992 0xe6204ec0590cc2) (w 0x66456a433d8d9a 0x74c2a843998e6e 0xb2418e82fb0c72 0xe865eb83a1074a))) (q (q (w 0xebc1d2c3171041 0xbe417b85490e76 0xe840f181e5037e 0x221a1d0c3b90baa) (w 0x1bee33d8915146e 0xd3c44989e71129 0x1a3454c83c2946f 0x2ec42e78bc8947f)) (q (w 0x13e46614a998d22 0x241256ac0d709ee 0x21fc011814b0372 0x25141fa8ad50b96) (w 0x254c4a78be11a4a 0x1c35a86b31296 0x14c06284f501a2 0x198441389c309a2)))) (q (q (q (w 0x13d40688a98920b 0x20a4212809d098a 0x2fb439b4b718cc2 0x32fc34e837b0c72) (w 0x2b5412986c308fa 0x2dc458d87c501ae 0x27406284c5000e 0x13440298829084a)) (q (w 0x209c4e98bb71386 0x2dc602c88c70cc2 0x272c17c86110831 0x9401681e103ca) (w 0x20cc39984c509ea 0x1e8441389d31386 0x1872308c6611062 0x201c23b847d0e42))) (q (q (w 0x335c36684f915aa 0xd6406280070c22 0x270c2688053105e 0x198441389d3176e) (w 0x21fc1fa8ad48c23 0x253c50b814b128a 0x1c5b889470c22 0x14c04e80c509ea)) (q (w 0x270c4e98bb709a2 0x24a44a98661104e 0x282a308c09d120a 0x21f406b813705ce) (w 0x314003832b06ba 0x13d40688a9905cf 0x10944198781098a 0x270c26880531052)))))) (q (q (q (q (q (w 0x18443308827013a 0x154c0cc833c8e43 0x281c31c88af083a 0x31426280070e42) (w 0x14c414842513e2 0x24145db89c309a2 0x198441389d3013a 0x159c49947218c22)) (q (w 0x19c42ac869d0bd6 0x1a445d886410c92 0xb40f245598d1a 0x15644984567804a) (w 0x1e0427a80d105ce 0x14c1f989d31066 0x198441389c309a2 0x1c84308809d120a))) (q (q (w 0xa3415f8cd885cf 0x2b542e585670532 0x1a8c3bb847d04c2 0x1ccc062800706e6) (w 0x270c26880531066 0x209c4e98bb9176e 0xb9c49e42bf8cc2 0x2744828611057e)) (q (w 0xa0c1468d1a85cf 0x14c012802d0ace 0xfd456a8b1a8ab3 0x252c27a8d1513ba) (w 0x10644fd461192aa 0x1c8629b85350936 0x24a4079861112a5 0x134402980c5000e)))) (q (q (q (w 0x184633088271386 0x1ba457cbff1279 0x7145eb81e30172 0xfd40b2837506d6) (w 0x1cd456a847708fe 0x1b2400686dd0e46 0x4f40988a0b0d82 0x1c45780d7026e)) (q (w 0x1bc43858733018a 0x270c26880531066 0x2a62037c661104e 0x22be44a8cbb06ba) (w 0x21cc428899b111d 0x26da428c8af19d6 0x241645a886f1336 0x2dc6453899b10c5))) (q (q (w 0x2ef62e285c31041 0x26fa5b8ca1716e1 0xa644288bbf920a 0x3442e58567052e) (w 0x20cc39984c509ea 0x1bc0798829084a 0x285c4c44bc98cc2 0x33141fa8b4f17db)) (q (w 0x4dc27a89b115aa 0x2fbe06b86c9027e 0xfd456a8bcf1319 0x131427a891516e2) (w 0x148c1ca8b3297ff 0x23944358b310f8a 0x31414b829917fe 0x16427a89dd00a6))))) (q (q (q (q (w 0x1cdc0cc874a9667 0x1eb45de81df1042 0xda41b782f505f2 0x13dc09f8137075a) (w 0x35c36486c30d9a 0x2fba5ffc053018a 0x3cc41484251666 0x13445ff8053018a)) (q (w 0x20cc3c087331386 0x2efc0038661104e 0x2f245ff82970532 0xb9c308806f01e6) (w 0x1e0427a809d000e 0x270c26888330e66 0x2c3a173c661104e 0x2b8a599c35105fe))) (q (q (w 0xbcc1a783bf031a 0xbfc5d5889316ae 0x172c2b382811666 0x27426284f501a2) (w 0x20cc39982d705ce 0x164330882913e2 0x2cce2628b3295c7 0xfd45dfc4d5130d)) (q (w 0x26b417f8ad50206 0x13440298ae31666 0x209c06289f11386 0x1c33082e71052) (w 0x2b8e16b809d01a2 0x24a4599c1751a1d 0x274c16b87351416 0x1344029800d0d92)))) (q (q (q (w 0x2d1a5f7c0071386 0x2a944fd8a1714fe 0x83a5a3c543155a 0x131c031840913f6) (w 0x270c268882913e2 0x19cc358420f904e 0xbdc3a583dd1042 0x2d1c64981e11396)) (q (w 0x131c4e988330e66 0x1c74366882913e2 0x252c26880530d92 0x198441389c3041e) (w 0x1a9435985f29397 0x2d1e21b86730d42 0x10943588bdb07d1 0xbc06286cd0f1a))) (q (q (w 0x2b8c41489f1098e 0x270c2688053000e 0xb5c04e8661104e 0x10b46794bdb9296) (w 0x6fc17c8b4717b6 0x204410789cb03c6 0x335c4e98bef0d9a 0xbc00384d100a6)) (q (w 0x2b8c41489f1098e 0x34406288330e66 0x209c4e182d7013a 0x2f5c32e49cb8cc2) (w 0x18c45dc86b506e6 0x33fc5568c5c97b7 0x10fa65dc6c90e3a 0x2d1c67b4cbf87ba)))))))) (q (q (q (q (q (q (q (w 0x11d465d81bf05f2 0x140c27e820f171e 0x2fbc5ed894b1396 0x1b2436688110e66) (w 0x131c0178cd7018a 0x1c571882913e2 0x274c4e184d100a6 0x19844198781104e)) (q (w 0x254a4e5c2d7013a 0x274c39a8a0b1666 0x1344029800d0d92 0x1c33088271386) (w 0x2fbc5ed895297df 0x274c41987811396 0x131c01786c919ae 0x314571882913e2))) (q (q (w 0x14c00382d7013a 0x198441389c309a2 0xbfc5f98b1c9397 0xa1439b4bdb86a2) (w 0xbec09380ba850b 0xbc416082cf05a2 0x1e4a05dc1df032a 0x18c07f412785fe)) (q (w 0x654093828103ca 0x3441a882ff05e6 0x20cc39982d7013a 0x282a5f7c9cb0cc2) (w 0x270c268805316aa 0x32ee3308827000e 0x1ac40df82f9168d 0x1ccc1ef83dd19fe)))) (q (q (q (w 0x1b3440889d31066 0x134402986c90e3a 0x333e33088271386 0x3fc26a8063130e) (w 0x26b44f884c70206 0xbfc65d86611052 0x131c01789cb17de 0x198441480c513e2)) (q (w 0xb5c04e80d1000e 0xccc17249cb95c6 0xe745614ae3832e 0xc417182e503ca) (w 0x98439b4bef8052 0x1a8c16e833303be 0x282c5eb8379075e 0x36c06a86c30d92))) (q (q (w 0x2fbc19e4cbb800e 0x1ad42658ae308a6 0x2f5c19982bc867b 0x2fbe36186c90e6e) (w 0x335c50586c91665 0x31402980070ab2 0x18c66745599772 0x11f401780ff18ba)) (q (w 0xafc18786a3098e 0x31435a855906e6 0x27448e891101a2 0x1ccc4e580070cb2) (w 0x274c41489f11066 0x209c4e184d100a6 0x8b417242bf8cc2 0x19d41be4559832e))))) (q (q (q (q (w 0x15645cb873686fb 0x2e5e339843e9667 0x338635186a108fa 0x79431e81e71a01) (w 0x1cdc0cb82e305ca 0xdf45998ce10702 0x2f440ca8b5a9667 0x251457a84090bb2)) (q (w 0x1e444a44cf387b6 0x1acc4a78cf309aa 0x1d5c399833d1666 0xfcc4e984251066) (w 0x132c22983db09ea 0x1b0c41489f10992 0x14c36087230d9a 0x198441389c309a2))) (q (q (w 0x18c6318894a867b 0x14c003833d1415 0x274c31889c309a2 0x338219ec661104e) (w 0xe76141839d0e7a 0x1a8c339847d09e5 0x78a4f5c6b513d6 0x1c941f48409038a)) (q (w 0xddc57387370f16 0x1ad4285839d13d6 0x6740cb89291772 0xcf416382e305c2) (w 0x20cc3ab8733000e 0x18c44e184d100a6 0x132c229882713a6 0x198441489f10992)))) (q (q (q (w 0x82c1bd8b46867b 0x20445b589c90d62 0x286c366819d032e 0x1d5c3b182c301de) (w 0x134402989d31066 0x132c22988271386 0x198441489f10992 0x18c4003833d073b)) (q (w 0xcf6330882713a6 0x784162822d1a39 0x2d1e17182e503ca 0xcf40cd80291436) (w 0x20cc3ab87330996 0x1344029882913e2 0x209c4e986311386 0x8ec19d433d8cc2))) (q (q (w 0x33ce21285551072 0x1cdc16f83811585 0x32ea67bc76b0676 0x1e044948bb90d6a) (w 0x274c31888330e66 0x209c4e184d100a6 0x208265dc33d0cc2 0xf743588cd30ce6)) (q (w 0x792687c0d507be 0x334c0ce85550eca 0x113c27d84df1042 0x18c68784c70832) (w 0x34408180ff13f6 0x303c40387db01b2 0x2a7c0df8bee9a3b 0xb0c1878d1d1772)))))) (q (q (q (q (q (w 0x1e044e580070cb2 0x27c441987330ec6 0x20c43d08829084a 0x18c44e184d100a6) (w 0x36c330882713a6 0x32ec318c2bf01aa 0x338a15fc2bf067a 0x17ca19ec02f07be)) (q (w 0xdec33a86a508fa 0x13f468c4bef8416 0x173426a8afb1812 0x24742a183e30d8a) (w 0x16448780f3113a 0x15842a0891a9977 0x12e42d0842099c7 0x1024667442189aa))) (q (q (w 0x198441389c309a2 0x1b343c68cbb1a0a 0x13440298007005e 0x247433088271386) (w 0xafc04e890f018a 0xa6c0274ccf9396 0x29fc49088590d66 0xfd448b84d5142e)) (q (w 0x14c0038cd715aa 0x198441389c309a2 0x13d406280d1123a 0x45c00c881a9a3b) (w 0xf1412881510712 0x21ec140844706ae 0x347401180d70ace 0x227466784c709ea)))) (q (q (q (w 0x274068890f01e6 0x27c441987331396 0x16415f86611052 0x347611d85d4999f) (w 0x348e0ce882505ca 0x2d1e0cd8029168d 0x286c1cec19b0739 0x1a9412d8d089a4b)) (q (w 0x208416287370702 0x2f443a584df032e 0x348c5b58d010d62 0x1d5c3998b330d66) (w 0x114c4e984251066 0x20a44f884c90996 0x1c8c36688070d86 0x270c26880530d82))) (q (q (w 0x1c5058661104e 0x209c4e184d100a6 0x287c49c425b8cc2 0xc4c39b4b339262) (w 0x208456386a10e92 0x2ccc359868d0ce2 0x65c19586910b9e 0xb1c17182e1033a)) (q (w 0x13d4419875704b6 0x24d441489f10992 0x2d1c330882713a6 0x20cc3ab8733126a) (w 0x209c4e184d100a6 0x198441489f10996 0x286c5de839c84b7 0x209c003825b0586))))) (q (q (q (q (w 0x96e33088330eae 0xe7608084d5155d 0x2b1e1ce806317a1 0x150c33088330e66) (w 0x20dc3ec88389a13 0x67468487d9898e 0x1984414842513e2 0x36c6878d049a13)) (q (w 0x349e607878d01aa 0x2cce599835710f9 0x1cdc1c085ef0d45 0x13d459986b306fa) (w 0x65c16d8d27098e 0x1b0c06c882913e2 0x1c8c4e989351a12 0x34406a80db0d82))) (q (q (w 0x209c4e184d100a6 0x10245e843818cc2 0x20cc3998d051a57 0x1b043918d090f1a) (w 0x34460780d501b6 0x209c4e184d100a6 0xa445c1478d8cc2 0x1acc1be8cf7040a)) (q (w 0x1e3426384f51666 0x24d45058d090702 0x27c441987570e66 0x3441cd89d31052) (w 0x1b0439186c301b2 0x270c268805301b6 0x96c06a8661104e 0x2e40fb437d800e)))) (q (q (q (w 0x8e43c6c1e50703 0x1a9211cc007045a 0x8e419d837b0cea 0x31d462e847d08fe) (w 0x2cce00386c30ed6 0xb7c59983df1479 0x349a5c1c2c3033a 0x33de1618bbd000e)) (q (w 0x19d45f786b30d41 0x65c4e44bef86f6 0x2ddc4104d058586 0x341416f832b0e96) (w 0x33dc26384f517de 0xb0c0be8bbd1706 0x2044388837d01e6 0x35460786c30f2e))) (q (q (w 0x1c12d80d901b6 0x1bc43ab87330ec6 0x274c41489f11066 0x209c4e184d100a6) (w 0x333c15f839b0cc2 0xafe0ce8d0484b7 0xdf612d89cb1249 0x346a4e5c6b512a5)) (q (w 0x34922acc2550ab2 0x2dde33088330eae 0x96c4d6893d0c62 0x182318c00706fa) (w 0x45c04687ed0142 0x21bc27a815102aa 0x2ccc204806b098e 0x7940ef8063037a))))))) (q (q (q (q (q (q (w 0xe6c0be833b045a 0xcac45a88930c62 0x1dac5f782bf05be 0x1b0c3cb88110e22) (w 0x34406c80db181e 0x3cc16180ef16ee 0x96c1be89ad127a 0x274c26883f300a6)) (q (w 0x1d5c37889f11386 0x20a441387630e66 0x96e00386611066 0xdf633a83130d41) (w 0x2abc318c9151271 0x2a4c4ee4b33927e 0x186a5bbc8e5111e 0x2e0e14381e304c2))) (q (q (w 0x162c2fb8541141d 0x26fc4ca89a117df 0x1aec5998ccf96a2 0x175c162873b1706) (w 0x101c3d284df1042 0x34045b584050d62 0x1ccc413819d032e 0x198441783591066)) (q (w 0x1b241f9845309ea 0x33de366884f100e 0x97409c813302c9 0x2a7439d833b04be) (w 0x348c0f386b90c26 0x18f41628b6b104a 0x33dc17182e51a56 0x1b24403876b0e46)))) (q (q (q (w 0x282c36686c30d82 0x1d5c3858733000e 0x132c22984251066 0x14c41489f10992) (w 0x198441389c309a2 0xcac591893c8267 0x13d416382e1153b 0x14c5a381329647)) (q (w 0x209c4e184d11646 0x20a44f884c90996 0x198441987330eae 0x2c8e48a89a48267) (w 0x792099c9350265 0x2f5c1448d2b03ee 0x1b0436487370e46 0x14c0038a0b0d86))) (q (q (w 0x2e0c599893c968f 0x20842eb82c50e6e 0x1ac420387a509be 0x34045b58807080a) (w 0x65c36686c30d92 0x13d4003819b033a 0xa1c0274cf788a6 0x20940f385d50e6e)) (q (w 0x201c3918d2b16d6 0x1ccc36686c30d82 0x13242658453084a 0x1344029882913e2) (w 0x18f417288271386 0x20cc3ab82e3058a 0x15640f2404f8cc2 0xb14027802903c2))))) (q (q (q (q (w 0x1ccc0038cf705c6 0x20bc1ac88330eae 0x20a44f884c90996 0x209c4e184d100a6) (w 0x2cca027c1330cc2 0x43c20284070c3e 0x13d449885610b9e 0x137c410853d07b6)) (q (w 0xa0c0ce8195127a 0x1e241fa83e883cf 0x13ec3e887d70e72 0x1d2439b455988a6) (w 0x156426f81e71042 0x674003850b065a 0x14fc3b341e7832e 0x14fe26f88210676))) (q (q (w 0x78a3c4c3f51845 0x71405a8617053e 0x27c0be85d70bea 0x200c405872b0116) (w 0x1b9437587150e8e 0x101c3d287490e96 0x2084105810f0812 0x156421b84df0a7e)) (q (w 0x33c2087c453000e 0x14fe1fa87890e86 0x19e4372c7a51041 0x14fc1f487850f16) (w 0x79c08784f70662 0xb8c170819d032e 0x13c00182c701da 0x1bc43ab8733000e)))) (q (q (q (w 0x114c41783591066 0x20a44f884c90996 0x209c4e184d100a6 0x27449a81330cc2) (w 0x137c372404f84b6 0x1c06a86c9021f 0x4ce16d819d01b6 0x1ae44988c171271)) (q (w 0x334c4108671199e 0x285c4c841e787e6 0x135429d467992f6 0x1bae43589830976) (w 0x13ec21681e718b9 0x3640ce82db0266 0x35406d8661104e 0x1c0298c0f0fb6))) (q (q (w 0x245449f41e789ea 0x200c5bb8b4e9007 0x2dde02c86b91262 0x308e4d0858b1625) (w 0x2ddc4df899516a2 0x77c0de81c504a6 0x1eaa5bbc2c517ae 0xb7c410832d09be)) (q (w 0x3646698b77199f 0x20cc3ab8733104e 0x1b2460783f30cc2 0x35406d86c10e46) (w 0x200c33c4b7789ea 0x2ddc35c8981127a 0x20e2401c4f5000e 0x200c5d785551a3a)))))) (q (q (q (q (q (w 0x1984414842503ce 0x1c0298c0f100e 0x345a0f3c6b9098a 0x3640f388038866) (w 0x1c0298c0f0fb6 0x17d40ed861a83cf 0x1164227820b0832 0x137c35d84fb0f56)) (q (w 0x3641fa8cd31042 0x131442788110fb6 0xd5c4944b7785b6 0xa1c39b4cf190fa) (w 0x33c43464cf78522 0x24fc49e8d018cf6 0xa1614782849a0b 0x79c27a80d91a09))) (q (q (w 0x3416283888683cf 0x64c2a08a931111 0x1642ec8b190ac2 0x223c54987f29a13) (w 0x2ccc6828d0911ca 0x24f402c86b907b6 0x19c433b873704a6 0x334c1ee87a91042)) (q (w 0x209c06c840507ea 0xb6c0cb81950cc2 0x346e28388849a2f 0x34762ec85a10ac5) (w 0x2daa691c507111d 0x1b0c68b8d039a06 0x1c02980db01aa 0x20a44f881e7098e)))) (q (q (q (w 0x34ac6814d178cc2 0x20cc3998d171a4b 0x36c02986c10e46 0x79c263800701aa) (w 0x345e330882913e2 0x26b44d285071229 0x345c4d8888b131a 0x77a68bc6b901b2)) (q (w 0x15445eb85d5198e 0x20cc399863d058a 0x1b0439188070d92 0x6745d1800700a6) (w 0x2e2663c829084a 0x1cdc0fb8c7504be 0xcb40f281df0116 0xb7c1d383a90666))) (q (q (w 0xf7c1f18ba3198e 0x36435c8d17033a 0x20cc37887570e66 0x1b8c6078797084a) (w 0x36c06a80530d86 0x13440f384c7000e 0x20a44f888271386 0x2e0c39b41e78cc2)) (q (w 0x208433b86bb0bae 0x101c66983dd0f52 0xb6c0cb83f50812 0x2e0e283887c8753) (w 0x60465b4cc79a02 0x24fc663893c9a03 0x79e06c81e7198f 0xa1412a81f703c1))))) (q (q (q (q (w 0x345e00386c30e6e 0xa6c693c1f717a1 0x13c12d81e69a5f 0x13d41738c2a83cf) (w 0x5840a34d3184b6 0xcdc11a8d33875a 0x34940ba81a71926 0x1b0436487230e3a)) (q (w 0x131c0178cd71416 0xe6c0f380071a62 0x1e0402780c50d72 0x27c441987090e66) (w 0x270c26880531052 0x2c42692c661104e 0x11fc0b2891b06ce 0x2b5449389251242))) (q (q (w 0x96c00382e70262 0x14c419870b018a 0x198441389c309a2 0xdac1ba87369a6b) (w 0x97c0fb81e286d7 0x4bc39b81650132 0xdac0ba83ad065e 0x2f1a04cc0070d86)) (q (w 0xe9c5eb8297021a 0x131c55683e30132 0x5d437187351a6a 0x282c36186c9001a) (w 0x1c016819919ae 0x31435c839b03ce 0x1c2c3998781009e 0x20a44f888330e12)))) (q (q (q (w 0x209c4e184d100a6 0x243a086cd250cc2 0x4be1cd81e705ce 0x7dc19b80871a65) (w 0x31400381e50132 0xa5c693408782ea 0x282c3608723010e 0x131c556802f19ae)) (q (w 0x34940868ba3025e 0x10944e184d100a6 0x1ccc385870913e2 0x20a441380c50f02) (w 0x13c00386611066 0x102419e408783ce 0x4be3088910821b 0xb9e49e8bdb121d))) (q (q (w 0x340a19ec0d1025e 0xcf4263810d005e 0x1ccc029882913e2 0x270c26880071066) (w 0x18460628661104e 0x13c0688bdb1975 0x27c419e84c71252 0x79c30886611052)) (q (w 0x21e12d804f010e 0x25144a489fb0f21 0x23ec48d41e7929e 0x18461ed89210d8a) (w 0x24f23c8c3db123d 0x76c20c4087810e 0xdac27d83af089e 0x3640cb82dd0266))))))))) (q (q (q (q (q (q (q (q (w 0x13140038c0f0fb6 0xebc1ba81c48267 0xb1416c8bd703be 0x303c0998ccf03b7) (w 0x1f6c4018cd3000e 0x4ce06c8007181e 0x317416cc42d0cc9 0x4cc332c00706eb)) (q (w 0x1d5c3998781104e 0x196c41887a11066 0x1b243618a0b01b2 0x1b043918c0f0fb6) (w 0x1c062805301b6 0x102c6518aba8267 0xcb433285d50e6e 0x20e45d78bd10666))) (q (q (w 0x4cc0ce8bcf106e 0x10944198733098a 0x196c41783591052 0x201c3ed86c301b2) (w 0x36c3608723181e 0x4ce00380c500a6 0xdac33b8bd7075d 0xb745de88210d62)) (q (w 0xf74695819705b6 0x1c8c36486c319a6 0xc72332c0db0d82 0xcb45a348038c72) (w 0x199468148fb8666 0x1c06280db1416 0x76c16f466580a6 0x19940ce8ba311f6)))) (q (q (q (w 0x1e044138133098e 0x27c441987570e66 0x282c32d8829084a 0x36c36087230d92) (w 0x4ce00380c500a6 0x113c20c806b1a01 0xc6c27d820b0632 0x76e3ed84df0f56)) (q (w 0x97612e825f02c9 0x77c12c825702c9 0x97e385873304ba 0x1c2c12f8385196d) (w 0x97c270811284bf 0xb6c5e8806b0302 0x334c0ed8821058a 0x1344385873307ea))) (q (q (w 0x1ba43b98c0f1386 0x1c8c36187110e02 0x36400380db0d82 0x6040b24113898a) (w 0x596142825904ae 0x128c0edc0b5053d 0x9643d7861684b3 0x97e1c081e284b3)) (q (w 0x5660c08159016d 0x3140c0c7db06e9 0x97218dc00700a6 0x44c18d415982b2) (w 0x303c41887a11066 0x1c06280db1416 0x270c268813300a6 0x44e06c865b104e))))) (q (q (q (q (w 0x1cdc0b2815903c5 0x22c41084e70cee 0x34ac358819705b6 0x10242038cd307ba) (w 0x1c443718a0b01b2 0x36c36087230d86 0x340c00380c500a6 0x1c2c3998113098e)) (q (w 0x20a44f888330de2 0x1c062805301b6 0x270c2688133126a 0x3402089c65b104e) (w 0x1ac270820b0626 0x2f445d784fb19e6 0xfd41ef8aad00ba 0x1c44374842513e2))) (q (q (w 0xdd20acc19d0ed6 0x303c3ed80db01b2 0x6742a18ac682cb 0x5640b284c701a2) (w 0x1f6c36087230266 0x36c50586c3181e 0x20cc399870b01b2 0x1344029825b0226)) (q (w 0x13c06288271386 0x196c41489f1000e 0x113c4964113810e 0x10645e882970532) (w 0x172c012802d0ace 0x131c037891d15aa 0x4ce00383f5021a 0xdac5eb832f0761)))) (q (q (q (w 0x1c36486c30132 0xcdc41a409982ea 0x5d439a8099051a 0x1c2e58a0b001a) (w 0x1c2c3998781018a 0x270c26880531066 0x216204cc65b104e 0xa5c03789170d96)) (q (w 0x2640178567098e 0x314068825b0266 0x27c44198733009e 0x14c41887a11052) (w 0x196c41389c309a2 0x131a037c113010e 0x2661fa810d15aa 0x340a086c00704bd))) (q (q (w 0x5660298133800e 0x1e4212ec0071a0d 0x97e1f984770c3e 0x153412f825d087d) (w 0x1b340ac854307c6 0x1c029800d0e6a 0xcac4eb8a0282b3 0x57c49e814717b6)) (q (w 0x115422b861f0172 0x7dc0b98b6b089a 0x1c0298a0b03ca 0xe720afc93f1252) (w 0x794031815f0a86 0x185c3c8415982b2 0x153462e847708fa 0x1c741f98c930a86)))))) (q (q (q (q (q (w 0x1e420afc0070d92 0x1c36087231a5e 0x5640af81330a86 0x1cd404c833d098e) (w 0x34400385cb001a 0x1bc43848733018a 0xd6441489f11066 0x134402983f3105e)) (q (w 0x26632d88271386 0xbc26384f50f0d 0x27c4027825b0132 0x44c043865b1052) (w 0x43c358404f80de 0x1324265819d08a6 0x1be1618bbd1436 0x21e54881d50831))) (q (q (w 0x1eac27d8369089e 0x674669882109be 0x26626287db0586 0x43e0ef81bf0e6d) (w 0xb7c1d38333065a 0x284c13441138586 0x145eb836f037e 0x20841ee86b10cee)) (q (w 0x1bc04c8cd3098e 0x27c43b183f50be2 0x2ef441887a11052 0x1b3440886c9104e) (w 0x198441987570a16 0x5660cb819d0586 0x1324265845316d5 0x10b416c882a82bf)))) (q (q (q (w 0x56412ecc5d02e7 0x1ae42858113033a 0x27c441987570e66 0x209c1618bbd1052) (w 0x1b343ed86c30cc2 0x97e0ce8b768227 0x137c189c3170f55 0xc5432b8c4e8637)) (q (w 0x33cc2dd89bf1342 0x14f46698543147a 0x97c16f831b1042 0x196426286bb0c1e) (w 0x1d5c3b18829000e 0xd6441887a11066 0x209c16183f3105e 0x10143b5884f0cc2))) (q (q (w 0xc5c39b425f81b2 0xb7c41081bf045a 0xea43d281e103ca 0x97c2638aad0812) (w 0x20cc3ab873300de 0x20bc1ac882913e2 0x198441382c3177a 0x213c40386c90d86)) (q (w 0x97e00381130d9a 0xcf650d819d02bd 0x6021bac9fd0201 0x97c19e80d90d9a) (w 0x20cc3ab882913e2 0x34520c0c0070cc2 0xe0643f89530a0e 0x131a1c2c6870ac1))))) (q (q (q (q (w 0x6740c0839d9a06 0x198441489f104be 0x60600380ef01ea 0x1c36687db04b9) (w 0x22d4564887284bb 0x26fc56488948753 0x139e1e283a90722 0x14f645a850710e5)) (q (w 0xe444df85071129 0xa041e284e70a7a 0xc5c41085450c36 0x1aec1c0833b0c1e) (w 0x8e4273c5430656 0x317463a847d08fe 0xb7c12e8165098e 0x34406c817d0302))) (q (q (w 0x1dac089825f067a 0x1b0c3cb884f0e22 0x3cc07780070d9a 0x1bc43ab873301ea) (w 0xd6441489f11066 0x198441382c3105e 0x36c0cd8a1a8227 0x25ac037815e8303)) (q (w 0xac2037c1810d92 0xa6426383af0812 0x1e040ac82dd0132 0x20c43d087330ec6) (w 0x1bc06c81810d9a 0x20cc3ab882913e2 0x198441380ef01ea 0xcb45eb810e8133)))) (q (q (q (w 0x43e16182df0666 0xb0c5de87330132 0x1d5c0c086c90d86 0x209c07780f51066) (w 0x75454840998cc2 0x113c18c808682b3 0x131426f84fb0f56 0x78a043c0d90fb6)) (q (w 0x140df8a9104ae 0x10241ee843f0cee 0xfd40cb8087098e 0x8b420481e4810f) (w 0xc5c18d833b098e 0x364161808705be 0x95e65f84c6810f 0x2ef466980871041))) (q (q (w 0x792043c76b0586 0x1d9420c425f95fa 0xc542fa825f03b2 0x8ec67985d50416) (w 0x2ab402e8837175e 0x264043819d07be 0x1094399876307ea 0x20bc1ac88310f42)) (q (w 0x1dac3668811100e 0x1bc06c81810d86 0x20cc3ab882913e2 0x198441380ef01ea) (w 0x1b343ed817280bb 0x2660458258810f 0x345a0b9c263013d 0x97211dc22d062a))))))) (q (q (q (q (q (q (w 0x1c3c6425981b2 0x9740ec81da84bb 0xc5c41085450c2e 0x22c19d820b062a) (w 0xf8c23e847f0472 0x131c62e8c7502fa 0x6740b282df021e 0xb0c5de89f104b2)) (q (w 0x1b8c36687970d92 0x1b0c3b587470e22 0x1bc02e80d9000e 0x3bc00381810226) (w 0x1ccc3b180f501e6 0x27c441986f10eae 0x20bc1ac88271052 0x266c432405d8cc2))) (q (q (w 0x1be4cb89911152 0x44e45a89151161 0x21ac2f284af17ed 0x14dc482891516b6) (w 0x2d3a0b2c1130a46 0x1bc0b289bf182e 0x22a429189ee80df 0x265c46b89911316)) (q (w 0x3204455416580b2 0x190c0c985410f8a 0x2c642ec8ce3070a 0x76e1f98c2300b2) (w 0x2fdc5ae86070f95 0x267428185230cae 0x76c4db88e51662 0x15041c241db80b2)))) (q (q (q (w 0x26fc5a789a31632 0x19c4037816503b6 0xbdc35d84db1042 0x78c30d843f037a) (w 0x102420383dd016e 0x17d456a84c707b6 0x82411b8235013e 0x69c6498229040a)) (q (w 0x1ccc0798827032a 0x20a44f888330de2 0x2044330882f06b2 0x1b0c37486cd109e) (w 0x1b243d283f50e3a 0x2b52037c0f501de 0x102417b84c7177a 0x20820edc1e503be))) (q (q (w 0x22417b814713f2 0x131c20483dd03c2 0xe9c14b83ab1a62 0x1c24079839b0d72) (w 0x1e9436187010dc6 0xfd403781db0d92 0x96c02e809d0b96 0x20a44f889c309a2)) (q (w 0x3bc07a88330e66 0x1c0278661104e 0x247459b894a8113 0x208433b843e84b3) (w 0x1cdc26382c907ba 0x1aec143825915aa 0x213c36180f30112 0xa0436487a50d9a))))) (q (q (q (q (w 0x172c1fa806f03b6 0x134412d805d013a 0x1ccc41489f11386 0x209c07780f51066) (w 0x226003804f0cc2 0x22414682910d75 0x20cc399806f03b6 0x2742e5882913e2)) (q (w 0x1b34427825b00ba 0xfd4077800701ea 0x198441389c309a2 0x2f3c56a406f809e) (w 0x1bc044c3df155a 0x3d4077800707ea 0x172c414842513e2 0x270c268805d013a))) (q (q (w 0x13c12d8661104e 0x186c5ff86ba80df 0x11f45b585d7098e 0x1e5c62e8c75085a) (w 0x3bc366884f100e 0x2ffc1ce425f81ea 0x20cc3998781104e 0x3bc330882913e2)) (q (w 0x1342131c00701ea 0x198441389c318ba 0xac600380f501de 0xac423b847d0c35) (w 0x213c11b82630d76 0x97c07780f50d9a 0xd644e184d10b96 0x1ccc41489f1105e)))) (q (q (q (w 0x198441388330f02 0x10dc67e42b1800e 0x77c17b8c5d0f4a 0x1e0412f82070562) (w 0x20a44f888330e66 0x270c268882f06b2 0x1b342e58661104e 0x3d400380ef0d92)) (q (w 0xa5c14d86ba84bf 0xe6c35c8d308563 0x209c4e184d100ba 0xc5612d804f0cc2) (w 0x246c19ec657194d 0x2cdc49383a7913a 0x131c3388315025e 0x10b43d28b6b1042))) (q (q (w 0x7dc67f8c5d05ee 0x3cc12f82810562 0x20a44f888330e66 0x270c268805d013a) (w 0x213c12d8661104e 0x3bc364871d0d9a 0x1bc02780f5000e 0xbdc134873684bf)) (q (w 0x1baa134c2c905ea 0xaac13f431596e2 0x22941ca85ff0146 0x208c00d861117c6) (w 0x140c2248015003e 0x21ba13fc05909fa 0x2fda1d5c9870d96 0xc5427e850304fe)))))) (q (q (q (q (q (w 0x9fe268847507e6 0x150c1f983ab1a5a 0xeb40de817909a2 0xc6418b831105f6) (w 0x1b3407986710f56 0x10dc077800701ea 0x1cdc19783ac862b 0x7dc0df82f902f2)) (q (w 0x20842a481e503be 0x1b0c0688269062a 0x342c23f847d0872 0x3d43b1806f04be) (w 0x2ffc26386b901de 0x172c41987810e66 0x270c268805d013a 0x27c4003825b104e))) (q (q (w 0xc5602786611052 0x7dc17c81790759 0x66419b83b903be 0x3d40778007062a) (w 0x172c41987330f02 0x270c268805d013a 0x13c12d8661104e 0xeaa18ac25f00de)) (q (w 0x208427a86710d12 0x7942a68547098e 0x1ccc413800703ee 0x198441489f11066) (w 0x2e22a3c5cf01a2 0x24922ddc13d026e 0x83c07f82ff1976 0x134402e809d01a2)))) (q (q (q (w 0x131c12d88271386 0x13c330882913e2 0x173468a420f80c6 0x270c268805d01e6) (w 0x96c0278661104e 0x153410781e48b9b 0x9a42a385bb098e 0xc5435d861b0ba6)) (q (w 0x10e423b847d08fe 0x20cc37887331a16 0x20bc1ac882913e2 0x134402e809d0b96) (w 0x96c33088271386 0x3d4366884f0d86 0x1bc02780ef000e 0x19ec13f420f84be))) (q (q (w 0x150c1f983ab1a5a 0x6f40e9855509a2 0x2f5c18882c905f6 0x317421684391742) (w 0x1d8c07986b90746 0x34441484251066 0x270c268805d013a 0x201c3648661104e)) (q (w 0x83c158825f00de 0x1c07a86cd109e 0x74e12d804f01de 0x9a617d83191041) (w 0x140c5c781271975 0x27406883ab09fa 0x209c4e184d100ba 0x173412d804f0cc2))))) (q (q (q (q (w 0x270c268805d04b2 0x3cc12d8661104e 0x19ec19e427f809e 0x227419ec91b062b) (w 0x4bc0ca8bb3124e 0x9fc263855509ea 0x317423a842d0756 0xac40e986bb0c26)) (q (w 0x27c4079820f0502 0x2740688829084a 0x209c4e184d100ba 0x1b34427825b0cc2) (w 0x13c077800701ea 0x3fa037c25f00de 0x51a0e9c61105fe 0xebc410817f13f2))) (q (q (w 0x33fc05b82f905ee 0x2b542638409080e 0x8d41028209013e 0x1ba40ed81a70466) (w 0x1c7436187110e02 0x1ac20edc0070d92 0x2ef44108bd70cee 0x10241ee8cff05ee)) (q (w 0xe6c14c8d31098e 0x1b243d281db0e3a 0x172c03783f5000e 0x134412d805d013a) (w 0x1bc441489f11386 0x20cc3c087330e12 0x209c07780f301ea 0x51a104c04f0cc2)))) (q (q (q (w 0x8b4117820f82fe 0x27e433b8737050a 0x33fc0df82f71042 0x131c20483dd0d62) (w 0xa04104825915aa 0x3cc1fa87a503b6 0x1bc438487330f02 0x172c41489f11066)) (q (w 0x270c268805d013a 0x1c0412d8661104e 0x1b2438e86c30e22 0x13c07a800701de) (w 0x340c26841db80de 0x3bc33088271386 0x2472104c0f5000e 0x81c3d5422f9776))) (q (q (w 0x1e9417b81a71042 0x11dc23f810d04ba 0x13dc09b822f15aa 0x82426384f5027a) (w 0x20cc378873304c6 0x270c268882913e2 0x1b342e58661104e 0x1c07786c90e3a)) (q (w 0x34c41ce420781ea 0x3bc003839b0532 0x81c41489f101ea 0x134402e809d03b6) (w 0x13c33088271386 0xc54492420984b6 0x2cdc493889d1236 0x82409984c7025e)))))))) (q (w 0x3bc0ed82070502 0x20a44f880f501e6 0x270c268805d013a 0x13c12d8661104e) (w 0x267 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,262463237744594295481530728452),(3,67),(5,1148538865957093530),(6,1805979735667294212),(8,139102718107836),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,130868728892618215167950853),(26,6789194545579405975685),(27,14497022085),(39,6198651001502234492969),(42,111225898279992692591681584),(43,8191327261156189618324),(44,235),(46,415985938827786112420421214249),(55,50779644228778178227019780),(57,118759605018759),(59,8412706195644597207109),(60,22952861790),(66,911162558709727164256689332265),(67,6896266877128366585985555415220228),(68,484618584794857917140900228062493840392198),(71,140201759989950),(72,16712007873),(76,5585795632179773878652724285771379683868094728824985821417054081278959852476369534980),(78,50779349004306304832184340),(93,231996580133131007382659262664608509044050620888457254),(96,106115624304809),(99,1270064574955225115),(101,99135754491495030974652433),(102,544751954450185133898013589532),(103,68916741616798397803937940),(113,6936791010669057171596),(117,98966516703367),(133,101166412365969),(134,221518342828355277054247029325927264733150741308424196),(135,549962107977742960760864975076935606804516),(137,9408870922863422341150),(145,1387141674270367764),(146,136905372786904),(147,139101174407344),(148,188031254069318),(151,3894534641364864026726507506728981),(153,50779349004309606185639940),(162,4501446939737518915604),(164,139100369084573),(165,1139543212245295261),(167,579423041885843643565534822548),(172,93694038664126020339408905),(175,841829452516177347846678298628),(178,8412489986024212824094),(179,8449478083853298245780),(180,1787965339640938500),(181,2596462900193605457090606491222064),(185,9961593115210722435078),(192,1387138925356982277),(193,140202498261151),(194,196269604307017),(195,118760746066068),(196,14765719759),(197,16712007911),(210,10773348923201055662084),(211,10773348927599370608644),(217,9335097462319832539309),(219,810742502202318980),(220,1026915284316102788),(221,544755279439118144215819878532),(225,1324083581899038726),(226,1324087980348203014),(230,95668787273862),(231,574473697957081921931403395206),(233,564560506863314149469193805876),(243,7305793464276580106304),(245,11400664334043095466032),(246,112163609419913),(247,24483404498134713598263300),(250,576527279736995910),(251,21763099804354644795244548),(254,76471236379495110569017372),(263,47857968280384720754305672616322662412),(265,1806001728584532012),(268,9408924972659309617328),(269,122406174453919455710953476),(272,11363464594523140005933),(273,626468390451434468412533047458),(274,792320313167227023218662678549),(279,990861194435231796),(284,221518342828355277054510710555201892733420410266238980),(285,231996578839532597832327086958608307919112416952107012),(286,130870204740245898366582796),(290,76473192157747075364536482),(293,76472970796818191319736488),(294,1724911646188912676),(296,1067474069576982676),(299,1010261834662661672072936759362),(301,6198678032446518968361),(302,221518342828355277054247029325322801823343426721071108),(308,124833028297921364977139750),(318,131957436235919),(319,18818796274902703020636482744665904455961467494416),(322,14610298719827592028177),(324,11806492703663698731025),(339,8633945523490613641361),(348,1085481870748164238),(349,36906484864752656242797881522467237937995651031057),(350,96718751587136349269319728),(351,3456788386828252150479121295447848218536230916),(358,8194816467083355486296141260275716),(362,75566940541927565508903058),(364,191321265004572),(371,106112804634676),(388,1387199398966370324),(393,1837537925454839869),(397,1837537925454864445),(398,124826092160020613624643610),(402,626470506219363908129392132277),(403,16711614612),(404,136904701681880),(414,9408978994412549038132),(419,8633927506343123763357),(423,8412706195644597207197),(428,3481969),(434,5111763976437244051550882002862228),(437,14610298723676822274079),(438,4650206290807966624812617752350180830123384880),(440,9335137996365948010660),(442,1143995678340399176),(446,14093889002891697954875),(448,7084117217444230316060),(449,520004296064489325491672697546132056031262),(450,76473007717346079250292900),(452,8633945526239057166495),(453,9408893426020367302818),(454,14563606600),(455,69823140833611887920095368),(459,13490462889),(460,65799240225390101687173883797522685990),(463,1878070870179274802),(464,93413757681364962082408590205613923272135749539761533880223457528915198951432),(466,1860040526267899954),(467,9408965483613666050078),(468,594280135746114721848037195804),(469,138548397801488),(476,89464348029149190027550728),(477,7969889745239352082566),(480,631425893227580086235621040293),(485,1062977070777794597),(488,26374602851),(489,887298196832829572),(490,896305396087570564),(491,14631461010),(492,124804368744580),(500,11953940561512800755716),(503,112163609419908),(504,125359158239381),(508,1468216364308684806),(511,126457663258823),(512,113263121064070),(513,72241878047170969462145105),(520,74357719601440902302261449),(521,118760745894023),(526,13134550210374361489413),(528,1085493417768173764),(530,3416421),(535,7969862720342314778756),(538,22885113960),(541,306277763567206420),(543,15053020595190753755202),(544,1387199398966370354),(546,911160443089542838655633596457),(547,139104060186781),(548,119860593524899),(562,990898033041580186),(564,139101979844796),(578,1860056472676327497),(580,20737392660),(586,16712122552),(601,9335137999664684048585),(609,1144046262788145326),(614,8892375597402300121224),(627,11402979193740323301624275071734676825770069547924048620183042510209400860),(628,15237560095721850101786),(630,77077581330140232613699719),(631,1044962122512498852),(632,140202498195615),(633,32039965719552235623956508),(640,139102919237789),(645,1387144422915194909),(661,1139543212245352635),(670,121506638315548),(671,562167407644506987265062402662039135141938),(675,11053821664502520840891065583193368454376819048452),(684,2150183034105780180760295616249860),(690,123315119551120691390152770),(691,10920940892388331790341),(693,1071984270166769830),(695,125906229469331),(733,673467491848248150193405566990),(734,314468810018006635750791594012),(739,122105418945716624359235621),(740,67128610250040862891164607874255290397),(741,36573843389476818275966980),(746,1639371844329504812),(753,72846562326915467196104877),(756,1080994217999302828),(761,1648379043718479918),(762,1648386740299874350),(772,1080995317645164718),(773,136904701575369),(774,1144045712428351662),(776,8412607109301338153012),(792,9408979014206442307638),(799,229256362475570),(805,140201894068383),(807,1022418282630906004),(814,792320315233275877970602598421),(817,15975173135897138167840),(822,136905708339381),(828,1026941668836540488),(854,140203706269886),(855,1884318),(856,2150158270166432550494117516427270),(862,1751936540138848260),(863,3481897),(864,1769950938648330244),(865,1787965337157812228),(866,1026930678283411508),(867,1769972931565568044),(868,1823994134176776196),(869,13490094225),(870,1842008532686258180),(871,27985150020),(872,8633927509091902857378),(873,20871626822),(874,128452426897000134244352014),(875,97021019899522999416127536),(876,224854557515780),(879,111225640025577310529265705),(882,1860208755640926258),(885,1080984864364757008),(886,106115557138486),(888,3547409),(890,3252501),(891,8892393620597372231855),(893,77078356138422375543504924),(895,101709120962600),(898,3318043),(899,8560158541697680457863),(900,3547421),(906,3318049),(907,3350817),(909,118760746188935),(911,3350821),(912,812155769271630212992848101384),(914,3252519),(915,3285287),(917,3350823),(920,1148555905367113890),(921,3547433),(923,1783483730447679532),(924,14352044320389790793794),(925,1819512527466643500),(926,1842030525603495980),(927,14499618272979467206722),(928,14794766178158820032578),(929,14942340130748496445506),(932,26643038307),(933,27381235811),(935,257522055762161382530610438152),(936,160950945671151468505186172948),(939,3547445),(940,2548009),(942,316951037953259041289128001574),(944,3449175),(945,3547447),(948,61149356030105994762009228171599577129),(950,32038784983802034472189980),(951,3350845),(952,3187007),(955,113945981437170503245029414),(960,3547457),(961,5132071146352875615602809706528945),(963,990861191549468724),(964,262473515126851676355277938754),(965,3318085),(967,3187039),(969,1139516820946329776),(970,3318087),(974,3023177),(975,3481929),(976,3514697),(978,27112800355),(979,1801509128435875898),(980,14610298737421724516418),(981,1837537925454839866),(982,1819523526945357882),(984,3219821),(987,3318097),(990,2793793),(992,3984965149814021496868),(994,9335106447525834768546),(996,3449161),(997,1148557009711120606),(999,3318109),(1001,14496727049),(1004,8458646320798746945716399993430057),(1006,80273342496875),(1008,756685010740740136),(1009,1026940575633997924),(1011,3481957),(1012,900800198816596040),(1013,864771401797632064),(1014,138548264091780),(1015,1144034165945630846),(1016,1080944183911415920),(1017,139104999669917),(1018,136904701575352),(1019,846777897163456669),(1020,112163609419941),(1023,33853944744784538091667500),(1024,80273342496822),(1025,124825243609793222985269274),(1030,126453636186244),(1033,124524082295756912652320816),(1035,16711688340),(1036,15200626079025269907526),(1037,810728206269186100),(1039,4686017966014822866973),(1040,227057339220018),(1041,981897982155816976),(1042,881506399244266231986032812052),(1046,972878686729945221),(1050,38690090808144070703448096),(1051,107598382910851808959569961),(1052,126034354072493372836585513),(1053,132506654941319),(1054,1134992872366907445),(1055,1026930674324283433),(1056,51177427936563469212387987541813526534),(1057,3137845),(1058,1117012568181407864),(1064,3969877047651216275610167169165064354425700368),(1065,1148557009174192318),(1066,132506520723589),(1071,27985059917),(1072,5132046386041928847735396098187420),(1076,8195039304755601077921806696325164),(1082,1139543212446818480),(1088,118760746188969),(1089,1148546562806874247),(1094,626473226339342495603443867796),(1099,132506051084433),(1105,990910679237648543),(1106,711649014467035166),(1111,484604298616276921101322462759532886523932),(1116,1139543210634780829),(1118,12101681162682389569604),(1120,8892371076208741654664),(1122,15053034108739421585474),(1124,13490389161),(1125,9335178533160573698252),(1126,1148557009711145167),(1127,8892384605701603131529),(1128,9076883578782177681577),(1130,4021795576570601553969),(1132,32946918338680239438708780),(1134,76473745654667421699965096),(1136,999920078052466833),(1137,945862058632498914051732004926),(1139,5132046388158065644493244875423901),(1141,70126110225834137407889544),(1143,1035953266741813289),(1154,9408974505651764183056),(1162,1148557009375502556),(1173,810740302977540228),(1179,1148557009174192350),(1184,71637415128356456089854150),(1185,316949223900316223354356105245),(1190,1148557009375518942),(1196,8449455565305607004329),(1198,544992734080311325),(1200,8892303531561723437192),(1202,8855252377839759532060),(1203,9408924974860010840240),(1204,8633945523490613698722),(1206,77078356160941473930887326),(1208,1116972980930379896),(1210,1144039663100477509),(1212,139642339319839),(1216,1080934837189615670),(1223,12885426207),(1229,1148550410895876241),(1235,9334867742999473209372),(1237,539070742436028155750142846082224176349228),(1239,4505270542374598041357295416116996546366939180),(1241,36907332410166879160191833178629172649411968614444),(1248,316949223900316227203116556317),(1249,3383639),(1250,12654934849062871531528),(1251,3383607),(1252,28318010464902690997973752619012672195767316824068),(1253,1135012667871715449),(1254,11363649245956354228265),(1255,140203706269907),(1256,186923755470925),(1257,3383679),(1258,101712879157288),(1259,1067452075250319412),(1260,626472924403049034315885772984),(1261,101716972797992),(1262,140204712886460),(1263,1121515067961442473),(1264,51681744683028),(1265,8634058124478226407589),(1266,1085489570752692425),(1267,1148557007965921461),(1268,101716973256744),(1269,4259615216468468461198438954293855456258932764),(1270,1148557007965823149),(1271,631422266450292401673656877215),(1272,3416405),(1273,101709120978984),(1274,7221164273386175812283920135528516),(1275,14130782456952109105200),(1276,1270082716897075218),(1277,119309897105472),(1278,139652540383304),(1279,119307615404062),(1280,101712879058984),(1281,140204713017532),(1282,17613609726801645310645872814238875652),(1283,115457138711704185023766583),(1284,8228229753756299026496),(1285,2435213428603421245444),(1286,136905372541112),(1287,9408911461862038323398),(1288,833252796777431070),(1289,1396146124410445839),(1290,1085473625686319273),(1291,16175038665),(1292,119307481186332),(1293,1387138925356941332),(1294,1720445434923434075),(1295,1139543212245614780),(1296,262470492037476332793191841836),(1297,77077913407565104177053858),(1298,631420150387215060626339782813),(1299,9408924974860010389679),(1300,1139548159443738805),(1301,1148524020201029791),(1302,1035937876733272169),(1303,16107044895),(1304,4722911448664683872276),(1305,140200685854862),(1306,36574175475913290428973073),(1307,68916889154720540321103900),(1308,1148557009710989502),(1309,101708449873960),(1311,7748506932752857873161899050262622),(1312,3416373),(1313,101716167950390),(1314,1139543211641512124),(1315,1139543210634739869),(1316,2793781),(1317,1535756613347213332),(1318,306273915075067924),(1319,306275014788022292),(1320,2924885),(1321,3837377684774584614932),(1322,2596428234244067602451461721817108),(1323,3514709),(1324,1121531562716209321),(1325,8449437547608159887508),(1326,1044936279962443912),(1327,139100838273117),(1328,8855464075059792781364),(1329,1080989263015518262),(1330,576527279736979476),(1331,9371972920119112179817),(1332,70376864907284),(1333,579414275993158905325264584863),(1334,9150665995397530320961),(1335,17114800312),(1336,139102718132381),(1337,140202229760159),(1338,8523301086745796616327),(1339,139104999612573),(1340,1053961074020769989),(1341,9335137996364538290345),(1342,1139516820946288797),(1343,118760745894033),(1344,136901613240372),(1345,11437553318590417354790),(1346,279804976653788186214161260582),(1347,8412616104406569263134),(1348,2150183033198643116711202311913476),(1349,3837337142482669436936),(1350,9335097462319832735940),(1351,9335097462319832735908),(1352,1396149973036736550),(1353,9335106447525364908189),(1354,9371945894126522982542),(1355,12544848947193273139292),(1356,7221164283057729943153543209590852),(1357,89464348029142593159110694),(1358,120954735271990),(1359,11437553318590417379366),(1360,186923151171613),(1361,107598124629397786098835497),(1362,1026930679088717888),(1363,1085498367650955437),(1364,108310486261780),(1365,70729281719427357939589277),(1366,186923755470921),(1367,125357747904566),(1368,8634116660276118233255),(1369,125357747904517),(1370,1044961022798503973),(1371,911162558709718157058307104816),(1372,9408830389920510238877),(1373,89464680070542517336350758),(1374,1139511872942645421),(1375,3837251568591855321096),(1376,9335097462319832473764),(1377,14093889002891697963059),(1378,1148557009711120574),(1380,76473413554722349822222484),(1381,22818234460),(1382,110513268007060),(1383,16712122600),(1384,136905708339401),(1385,136904768807128),(1386,262471398731795987425350795270),(1387,3137893),(1388,14093889002893577035807),(1389,1080989268317249641),(1390,11363649242107861958661),(1391,76473745600617077198487733),(1392,1026930674324283446),(1393,11363487112520941248532),(1394,1121523316177813670),(1395,14905541226988472623148),(1396,186923755315220),(1397,631420149317294897153206141076),(1398,1144050652847792159),(1399,869298644079460514),(1400,8633945525139679756445),(1401,1148555360443285663),(1402,12544812900801583775764),(1403,1144052852475240513),(1404,122060287901789),(1405,139102718107849),(1407,3984965149814424109076),(1408,72846414577305998371078303),(1409,12544812889798481444884),(1410,132506051084495),(1411,9408708777335394304030),(1412,139654889455711),(1413,8892384591956164354210),(1414,70729281737446154495582353),(1415,12544925484194662359108),(1416,1148557009375518910),(1417,9408924972660920205478),(1418,8117414171977157157012),(1419,3837377681476855341064),(1420,1139548160853319868),(1421,1139514621720789020),(1422,9334921797192333410452),(1423,9408911461310067622054),(1424,1022420481855627428),(1425,9408979014206442307691),(1426,99136086640974748669059080),(1427,130306893611213),(1428,1085498367650898096),(1429,9408911461862038323366),(1430,99135754491495030840434705),(1431,1080989263015518249),(1432,16107421808),(1433,76472675558806929726283830),(1434,1085498367650947248),(1435,869294245697011742),(1436,76473450493247044613284016),(1437,9150233644881339097129),(1438,77077913385045457242562722),(1439,1135039062794510441),(1440,70729281719427358610702495),(1441,887308094182588581),(1442,9335106449725394895010),(1444,14496292957),(1445,4722911454162846089248),(1446,77078097884006443725979810),(1447,1144046255405473857),(1448,1135039056150732865),(1449,1080973869852729385),(1450,2064415),(1451,2064542),(1452,1085473625417883821),(1453,9335115476717939490980),(1454,631423777607526361175199858847),(1455,1144052859924390009),(1456,138553767559237),(1457,66498041314719864977784862),(1458,918830541721149572),(1459,8412616116501197168692),(1460,1135032463845695593),(1461,247610980104290664207699984388),(1462,584377824689863841435209760933),(1463,68916889132195395157598356),(1465,76473671863186975331123381),(1466,27984953364),(1468,13577380161132121882672),(1469,1535760461839237140),(1470,9150454357554480742416),(1471,9335178530949804883988),(1472,5172640920948884651433240422531231),(1473,139103052415004),(1474,990898033041326134),(1475,869299739899117598),(1476,76473782543651419803058348),(1477,139102986404027),(1478,1139516820744847508),(1479,981897982156210240),(1480,115463853331053361089617967),(1481,14093889002893576904751),(1482,71335183677961894706446504),(1483,123315119627687931564097602),(1484,1720445434923409470),(1485,1139532214645030940),(1486,107598382910851807147368453),(1487,1396185707433091110),(1489,1603340298196131876),(1490,1139542110049312935),(1491,130305551278212),(1492,9334921795542864658580),(1493,106115557138460),(1494,1121528811252785216),(1495,13134550210374026240036),(1496,9335043396581295685780),(1498,33853944681723146380099628),(1499,1720445434923409502),(1500,14093884495993535733819),(1502,27716837426),(1503,16913211464),(1504,76473671809121789301661864),(1505,9335178523264364986522),(1506,106115557138606),(1508,246385371446122141955693079240657439260693),(1509,136905775120448),(1510,23958618180),(1511,1603340298196131908),(1512,732949363141852782238491541510),(1513,9408979015306088816799),(1514,1148557009375109293),(1515,14905446628855839596585),(1516,9335183041156771053688),(1517,139101174407316),(1518,42041825436218292447837640288003129506),(1519,139104060145851),(1520,1139543211641315501),(1521,626473226634512921529914081442),(1522,9408979023553701380196),(1523,70730204155725627308146742),(1524,77078097870501145153880262),(1525,1148557005347536924),(1526,1144046811268235336),(1527,1148550411634647238),(1528,76472675473221492161380406),(1529,103366442524835),(1530,869295895300300828),(1531,1080983771162443888),(1532,76472970796820940098805928),(1533,9408965512754818834591),(1534,140204444549336),(1536,999917878425141407),(1537,70376865103892),(1538,762599174271048242202402865158),(1539,846776247694729373),(1540,118761148981407),(1541,125733008178428533008769079),(1542,986375739904491654),(1543,1842008535035191302),(1544,65289410679069455187738664),(1545,972888032780132485),(1546,58337460013468885198209064),(1547,1139548160853319900),(1548,67103426629303007033049230),(1549,495230423574843420504071676036),(1550,128453091209504457738747984),(1551,14899937373),(1552,114912388505734),(1554,8855464068462723014696),(1555,70126147029240945290018964),(1556,68623971428222434803313331176362025026),(1557,8117378109641878962228),(1558,562167740377468726448104565212956546547756),(1559,8892375604550803300525),(1560,8855193826645483528232),(1561,136904768807096),(1562,229254953140297),(1563,1062977070912282788),(1564,1121531563320582328),(1565,1121526065091354820),(1566,1148557009912316094),(1567,9408830375624912994344),(1568,1085497268139270320),(1569,911162558709727164256689332241),(1570,132506051084489),(1571,186923352809492),(1572,9335133490564880900244),(1573,1148557008569901229),(1574,206716307021865),(1576,14899970129),(1577,1053962173599522951),(1578,14698610843),(1579,9408884439714182586569),(1580,16711925980),(1581,1080990362527146057),(1582,23576710133423741717233668),(1583,1148550411030347951),(1584,1148539963522277535),(1585,4103510000078896115692321176743685211910930498),(1586,76473782516625421978943650),(1587,1139540463332106397),(1588,132506051117201),(1589,9335137974922450903197),(1590,1031427680908943508),(1591,1148555360108077278),(1592,136904835407972),(1593,8892384605701603426437),(1594,1468218013576126470),(1595,99517144924305),(1596,1080994217999343788),(1597,9371702663459204046949),(1598,311992929939422357805041467422),(1599,990910677895061637),(1600,9408979023553700946079),(1601,1148557009911931039),(1602,76771438552926975259410462),(1603,1031430430090764457),(1604,1648386740299874343),(1605,19949194611137382822494212),(1606,12619050184275017670664),(1607,1085464276951482504),(1608,66527433555988),(1609,10773348927599706152964),(1610,16712007864),(1611,136904768561336),(1612,77078245480481981489201327),(1613,55617081744409742328004743),(1614,2435217944298347732996),(1615,9335137994715271078064),(1616,132506050994333),(1617,111225898279992691584786471),(1618,140202498187465),(1620,500916914047738640329096488782097111679042),(1621,314468810017930061361778638892),(1622,1053962173599064197),(1623,1139548160047939757),(1624,9335178533160036696237),(1625,1116979029250982008),(1626,19948973304261589440970756),(1628,136904835407984),(1630,247607956756593339174915981316),(1632,16712130686),(1633,262470492037476332790507159556),(1634,8194885800189954724829349793832992),(1635,69273527959580),(1636,139104060407987),(1637,589330189420618157237992784041),(1638,51177306242105847302383458256748167174),(1640,188025011822665),(1642,864795044384989340),(1643,2435204420304856203268),(1644,1648379043718479921),(1645,1135012667871666289),(1646,2150158270770895451292580360273924),(1647,402943177485957362418561845933866406166532),(1648,67798375982450341819159346552366448702),(1649,8707894634869796667444),(1650,3300654586387896258065647927578591099392950278),(1651,115457138711704186097508407),(1652,113263121064073),(1653,1148557007965823133),(1654,74357830308926942525276326),(1655,89464348029142593159110664),(1656,1139514613868970012),(1658,262470492037476332792990285828),(1659,14610330271413866733609),(1660,9371761210253755842588),(1661,136904567234744),(1663,6004316231099598000573751083728900),(1666,1139536064882180124),(1668,626473226634490409028865523740),(1670,16712122561),(1671,562167573797939605874769175981462533611526),(1672,911162256773433679878044844112),(1673,71335183677961894102401192),(1674,8117432152834722758686),(1675,3300654586387531125167019565098061517612433412),(1676,8634058124478226268212),(1677,1139532215181967388),(1678,9335137994714801275044),(1679,11363649248705133256724),(1680,4103682881301886653501820660731505176434188329),(1681,1139542661952045084),(1684,33617359002358768160720066048470297900280310997022),(1688,31904879643266737697707007705035997225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3174044c3f50111 0x20a44f884250b96 0x27400380ef01ea 0x209c4e184d100ba) (w 0x4cc12d804f0cc2 0xdbc1b4839883b7 0x26da103c65d05f2 0x28ac1a88bc50552)) (q (w 0x6544fe89ff05e6 0x18c17f81e50206 0x81c0f381d30c22 0x10e423b847d0c3a) (w 0x1e0407983db03b6 0x20bc1ac88330e66 0x1bc36180d107e6 0x172c09980890a86))) (q (q (w 0x134412d805d013a 0x27c421288271386 0x3bc07a86611052 0x153a0e9c007009e) (w 0x6642a387371006 0x9740df82f905ee 0x11dc23f85bb021a 0x4f4098813715aa)) (q (w 0x74c2638bcf027e 0x1b0c41986f10e66 0x2742e581330112 0x270c268825b00ba) (w 0x20a44f88425104e 0x13c07780f50cc2 0x4b41d0410d800e 0x7dc1b4832f0762)))) (q (q (q (w 0x1b2414b829917ae 0x4b600386cd100e 0xa6c0f38b370c21 0x11d421c812d04fe) (w 0x3cc1ed83e318ba 0x20cc39987630f02 0x2242a1806f07e6 0x17404e85cb0266)) (q (w 0x209c4e184d104b6 0x198441489f1084a 0x1c02780ef01ea 0x4ba096c10d0502) (w 0x4fc09b8cc516c6 0x4b42638bcf09ea 0x1e04079810d0502 0x22403786c91066))) (q (q (w 0x17404e85cb0266 0x209c4e184d104b6 0x198441489f1084a 0x1c02780ef01ea) (w 0xe6c14c8d3080df 0x131c41987330ace 0x17404e806f005e 0x96c41389c309a2)) (q (w 0x13c330882913e2 0x249c278889c821b 0x3cc086812f166e 0x20cc39985670502) (w 0x1bc01784c709ea 0x270c268805d013a 0x20a44f8825b104e 0x106424d804f0cc2))))) (q (q (q (q (w 0x9401788310f42 0x134402e809d00de 0x1984413825b1386 0x266c490410d809e) (w 0x2f2442c8927113a 0x4b627a82970532 0x33609680cd025d 0xa0406b80f3021a)) (q (w 0x13d441987330ace 0x274037802f098e 0x209c4e184d100ba 0x198441489f104b6) (w 0xa5c19f410d809e 0x1dbc3db831d094e 0x2354403880509c2 0x185411885d5176a))) (q (q (w 0x4b626383f50832 0x4b427a82810199 0x10745ce8baf0c72 0x6fc17c82f7021a) (w 0x159c06b81e1098e 0x1bc012802f005a 0x1e84268805d013a 0x1ccc4f884251386)) (q (w 0x20a4413883101e6 0x1c02786611066 0x24544a7404f84b6 0xb8202ec953128e) (w 0x1ac4163853f074a 0xbe41d7406f8f12 0x251468e894e813b 0x28a402e8954819b)))) (q (q (q (w 0xe44588405d9856 0x4b619f831c821b 0x246c490810d1139 0x4be3188930821b) (w 0x126c065413189ea 0x285c29b886f130e 0x4c44db80cb98d2 0x4ce27a850d099e)) (q (w 0x1ba09ec2c517ad 0x4ca037c98707ee 0x27c426488310f42 0x2d6a099c6611052) (w 0x176450f832b0612 0x26fc4cb89b903a7 0x132c27a83db0266 0x27c441987570992))) (q (q (w 0x222a099c6611052 0x65468e41db8a0e 0xb141ee82df1a36 0x1b343648bd7087e) (w 0x56c0b180f1075a 0x76c1ed80d501b6 0x56e288851501b2 0x58e1ee83f70d61)) (q (w 0x2d343e5831f1445 0x156c0c682470c86 0x2c642ec85a11a3a 0x3422104c0590cf6) (w 0x65424d86330bfe 0x78c0f084170502 0x133c50580510096 0x56c2ec867b000e)))))) (q (q (q (q (q (w 0x2c6419582091a36 0x35406d850d000e 0x348c06c83db0cf6 0x131c06c89310c62) (w 0x3c460741318262 0x8c61ee815b887e 0x8c212cc4d51889 0x24f212dc5150a22)) (q (w 0x1d5c39987810262 0x1e8441489f11066 0x13c09986611062 0x12b433e87ee8263) (w 0x141c65085370d12 0x26e444a825f8bb2 0x36409889bf132e 0x4c6027850d0266))) (q (q (w 0xcd440287cf05b1 0xb945d785d50ffe 0x13244128c4715c6 0x141c50b4133833a) (w 0x9fe12c892e84c7 0x56e28a851102b5 0xac628683df04fd 0xc5621289f10fb1)) (q (w 0x20a418a82b11271 0x12c0f042b18cc2 0xac6158893c862b 0x14418a433f809e) (w 0x4c619f8130862b 0xcd4285813d075d 0x1d0457387d709f6 0x74c4d6413d8e86)))) (q (q (q (w 0x114c09e898d134a 0x132c57184f507b6 0xaec253433f8992 0x19c18a841705ba) (w 0x2a2460787b502c6 0x36c21f87430e7e 0xa5c0bd42bb81aa 0xb7457383af0762)) (q (w 0x540db4399832e 0x14dc1af867d095a 0x176450f8b5b182e 0x9644bd8d1b110a) (w 0x112c1ee839d80b2 0x1c15d83a187b6 0x208a15dc0d905ae 0x21942568c170cfa))) (q (q (w 0xfba1d1cc690a6e 0x19f412c853718e6 0x2cb41ce8679182e 0xb5c027850d0746) (w 0x131c27a88310f42 0x164330882913e2 0x131c279844b089e 0x1ccc28689350576)) (q (w 0xcfc06c88310f42 0x13c28785130d6a 0x1d5c41489f10262 0x1c33088330f02) (w 0x274215dc93d1272 0x354366843f175e 0x4cc5d1831501b6 0x143c28982bb033a))))) (q (q (q (q (w 0x1ccc02780070262 0x10944f888330eae 0x24c2098c6611052 0x1bc065413383a6) (w 0x1c09989ad04b2 0x18c44dc406f87b6 0x114c03789b71322 0x13242658c4709ea)) (q (w 0x33c4501406f8a1a 0x364498893f0bb2 0x1be0378939127a 0xf6c49e81331271) (w 0x4ce26484cb09ea 0x74e4988cf1143d 0x15842a08c671111 0x10fc6078315032a))) (q (q (w 0x34145cd81db0bb2 0xf6c06c800703a6 0x74c27a84c70742 0x24f449c80d905ae) (w 0x1bc28785130266 0x1e8409882b10a1a 0x13c41387331062 0x20cc3ab882913e2)) (q (w 0x5741d7406f8cc2 0x4f419a89430a32 0x114c39f87df09e6 0x13242658c4715c6) (w 0x1ae414c80550dbe 0x113422a861e8263 0x96c09eca890267 0x57628880db00aa)))) (q (q (q (w 0x74e2798459156d 0x154288815d098e 0x1ac438415d81b2 0x6dc33d81e5195a) (w 0x1a443448195048e 0x24bc30f85cf16b6 0x14d429b84d50936 0xac65c1829900b2)) (q (w 0xac215dc03d1255 0x36416b850d09b6 0x1cfa158c3db1262 0xac428c87df0266) (w 0xac614c8055000e 0x74e02a84dd03a5 0x74c26382b11279 0x36414c800702ba))) (q (q (w 0x236419983ae8563 0x21430f869b08aa 0xc5219fc29900aa 0x1d0c38b8c0f0732) (w 0x143c19f844d087e 0x5740e982b1098e 0x1b7c02a813101b2 0x13c00382990d72)) (q (w 0x20cc3ab87330f02 0x20bc1ac882913e2 0x1b32098c06f0cc2 0xb840cd82c701e2) (w 0x145454e843f05ca 0x57622984f5000e 0x28e4158c6571265 0x14344948b87127e))))))) (q (q (q (q (q (q (w 0x132c623815d127a 0x27720aec9350992 0x141c29a433f8a0e 0x57406c8cc68743) (w 0x27c44198757009e 0x57609886611052 0x8342e087710705 0x13cc3e885c50422)) (q (w 0x19c20b420d89f6 0xb1c36681630423 0x32a434b87491042 0x314430b438387c2) (w 0x24ba1d1c5bf0b82 0x14dc26a849b0706 0xe8c21f87a90a6a 0x144c287850d000e))) (q (q (w 0x132426584f508a6 0x1e8441489f1104e 0x198441783591062 0x1bc0ae86b3009e) (w 0xa1c33a8caa8707 0x65c16d81e31042 0x303c18a806700a2 0x143c5448c29087e)) (q (w 0xe8a143c0db0a26 0x135429a42db83b6 0x24bc23bc5070747 0x143414383dd10fa) (w 0x2345f3428781b2 0x554257811b022e 0x21f442d853702a2 0x112c14d889f19e2)))) (q (q (q (w 0x131c27a820d03a6 0x34406c82db050e 0x1ccc28680070706 0x274c41489f11066) (w 0x19844178359104e 0x144c28785170262 0x1bc0ae86b3009e 0x1b32037c93d00b2)) (q (w 0xb8c1f388c5058e 0x67426484cb104a 0xb1c28a8a0a8263 0x132c171813107ce) (w 0x282a098c19d000e 0x36c5d183e302b6 0x27c4212813101aa 0xc5400387571052))) (q (q (w 0x19844198733033a 0x2ebc26e84fa82b7 0x1f6c0ad84c702bb 0xc5409880d9181e) (w 0x13c003806f033a 0x27c441987570e66 0x1be3308829084a 0x13ec3e880ef0d79)) (q (w 0x1e9c372413188a6 0x3bc00686c9057e 0x2ef40c087630662 0xb8462380f5104e) (w 0x286c41489f10586 0x4c433088330eae 0x27c426484cb188e 0x20cc3ab81811052))))) (q (q (q (q (w 0x105a098c66101ea 0x11e4043836902b2 0x1f9428c87ab08f6 0x1ad41cc415989c6) (w 0x43c3a5882102b2 0x1ccc3b1878101e6 0x20c43d0882913e2 0x303c06c8827177a)) (q (w 0x1af438686c30d92 0xb0c07a813101aa 0x20cc3ab8181000e 0x138c37241598cc2) (w 0xc643d5415b8586 0xb0c548874b1042 0xb7c1898820841b 0x105c10681d50e96))) (q (q (w 0x146423d8479010e 0x56c043c7e50586 0x3543648c0f01b2 0x19d418e415b81e6) (w 0x65c16e89c906f6 0x27c11c41978586 0x208418b833b040a 0x65c16f82878e96)) (q (w 0x44421f83dd089a 0x5f40ad850f0a26 0x3641618bbd01e6 0x1af43b3870d181e) (w 0x1b04373800d0e06 0x21a0adc00701aa 0x35460780d901e6 0x133c2078286810f)))) (q (q (q (w 0x5f4088819705be 0xb6422780870a2e 0x56c26384dd09f6 0x1bc4399876302b2) (w 0x20c43d0882913e2 0x1f6c06c8827177a 0x1af43b3870d181e 0x1b04373800d0e06)) (q (w 0x604027813101aa 0xb0c07a88330eae 0x21e003806f0cc2 0x262066c0cd128d) (w 0x8e4045825d03b2 0x1d1437086bb0946 0x185a04cc0070d7a 0x5f43b3823909ce))) (q (q (w 0x44600386bd0e1a 0x4c61c8853d0751 0x1a340acc5071111 0x19ec355865702b7) (w 0x2d5c26a8a72832f 0xdd4098819716c2 0x129414d81e500c6 0x26430781110936)) (q (w 0x150c0df8c89013e 0x1b9c19582c3033a 0xf7c1c083e30d82 0x1c35e870d02fa) (w 0x67411d8a9a8133 0x20842a280988263 0x1434003843f09c6 0xf8c42788110f72)))))) (q (q (q (q (q (w 0xb0c5de83df0262 0x1514088829e8133 0xc5c0ec8821016a 0x8e4045833b04ba) (w 0x26423c84830902 0x3cc0be8131037e 0xb0c5de83df07c6 0x213c06c80d1033a)) (q (w 0x1d1438686e1181e 0x1c06a86bd0ece 0x22c28785648117 0x2ef40ae84c707c6) (w 0x1f6c06c819d0586 0x1b0c0878007181e 0x286c16f80d50d92 0x2ef407a8087033a))) (q (q (w 0x1c03782c30302 0x1ccc3b18827009e 0x27c441986f10eae 0x20bc1ac8829084a) (w 0x96c505406f8cc2 0x2ef406a80db000e 0x22e12c8944810f 0x195c2a085f719d9)) (q (w 0xfdc03384148133 0x5ec1c383b0821f 0x1cec10987150eea 0x4c606486cc8223) (w 0xc4014800719c9 0x1ccc003843f0262 0x132c2298c471066 0x198441489f10992)))) (q (q (q (w 0xa43938bd08263 0x3dc50586fd0062 0x1c09885150192 0x27c426588330e66) (w 0xb32064c6611052 0x11e410841318e3a 0x1e2c3a183e908f6 0x2400083150262)) (q (w 0x132c62384530192 0x1ccc4f887a10992 0x198441988291062 0x24d4037804f000e) (w 0xc40148bd08013 0x146407686cd0193 0x1cfc21f87290fbe 0x74a098c4530e86))) (q (q (w 0x1bec09789650532 0x60627a8007127e 0x1ae4108c631127d 0x8e404282108473) (w 0x11e4240893d1262 0x4c627a80070262 0x335433f818d0da1 0x275c348868916b6)) (q (w 0x2f9a11cc0591232 0x14dc0da84b5095a 0x176460b8b5b0cfa 0x1641ed84f51272) (w 0xf6c27a82391262 0x172211dc12b0736 0xa1e35a829702f2 0x10fc36680c30475))))) (q (q (q (q (w 0x8ee003845309e6 0x8ea064c7290191 0x1d0c064806f0a1a 0x144c33088330e66) (w 0x8ee2298007009e 0x79214fc6970dc9 0x186420688d9046e 0x1d0c14c829f010a)) (q (w 0x8ec49e42cd977a 0x1d0c0648a89059a 0x1c09885130d6a 0x209c5de88330e66) (w 0x311c41783590012 0x13242658453009e 0x326330882913e2 0x33fc1f4878b0e39))) (q (q (w 0x11e40258051082e 0x33fa098c00108f6 0x2a2438e806700a2 0x19e00081310e86) (w 0x24e44948351143d 0x337a11dc90f1262 0x8ec14f8c63081a 0x1c7441783591512)) (q (w 0x19c3c387430e52 0x209c5de87a108a6 0x311c26484f5000e 0x1ccc41489f10996) (w 0x8ee33088311066 0x1be411d800301ed 0x19c39f87870a2e 0x209c5de87a108a6)))) (q (q (q (w 0x311c26484f5000e 0x1ccc41489f10996 0x24f433088311066 0x132422980670192) (w 0x20a44f884cb188e 0x245de88310f42 0x19844198733104e 0xe003804f00de)) (q (w 0xc4878bf11279 0x13d422980670192 0x1e8426484cb188e 0x20c439989f1177a) (w 0x19844198829104e 0x24037804f000e 0x261b3865c8007 0x74a064c12f19f1))) (q (q (w 0x84449840f789f2 0x4fc09b88348423 0xa6435c81810477 0xd6448782110dbe) (w 0x60627a8661105e 0x13f428188cd1a31 0x1644938c2b1242 0x14540338cc2859b)) (q (w 0x27f44f242db8a22 0xf7409789b91312 0x1c06480d305b6 0x143449e8935005e) (w 0xbc06282da8193 0x24bc1048938825f 0x124431642099262 0x168425c84210fde)))))))) (q (q (q (q (q (q (q (w 0x26e44c484fd0bb2 0x112c1ee8209132e 0x1c49a80c9025e 0x3261ed893d0a1a) (w 0xa6435c8133025d 0x1c48780c90dbe 0x20c43d088330e66 0x604263882f06b2)) (q (w 0x198441489f1127a 0xbc0038a0a8193 0x190c0c98b80825f 0x4bc18a8195070a) (w 0x24e444f8bd51632 0x34c49883db0cf6 0x24f4487821103fa 0x187a099c93f00b2))) (q (q (w 0x7f634485cf18a2 0xac457942098cf6 0x21f444f865d06ce 0x20cc3c0867b14ee) (w 0xa6435c893f0cc2 0x131c064890f0266 0x20cc399850d0302 0x24f4330882913e2)) (q (w 0x243c5ed89288193 0x34449e80c90267 0x19c062812e8193 0x2162097c00707ba) (w 0x31a424d8181965a 0x4bc26384f50a6e 0x14344908259122e 0x4bc09e4211923a)))) (q (q (q (w 0x74a09ec567000e 0xa6409e84c70476 0x1c48e8211027b 0x20a44f888330e66) (w 0x20bc1ac88310f42 0x144c28785170cc2 0x2212108c0c90d6a 0x156a11dc88f04b2)) (q (w 0x4bc13f43138c92 0x1ccc28689351272 0x198441887a11066 0x2b52097c50f0a2e) (w 0x43c497427f81a6 0x52c43e825904fe 0x1c49a89311272 0x131c41887a10a1a))) (q (q (w 0x4bc330882913e2 0x4be10880c90a26 0x1ad409786df0279 0x27c44198733000e) (w 0xd6441887a11052 0x143c28b8661105e 0x34409980c90a26 0xc037804f127a)) (q (w 0xa6435c81fc8007 0x3264938c2b0cf6 0xaf4097c1391695 0x216463489210532) (w 0x1ad42798743050e 0x1434064851306e6 0x13d441783590f02 0x132c2298c47123a))))) (q (q (q (q (w 0x20cc41489f10992 0x3b416d41338cc2 0x3bc366413d8f42 0x144c0fec43f0297) (w 0x4f444e833d124e 0x14d426a891707c2 0x247403381331222 0x20cc399850d000e)) (q (w 0x13d462388310f42 0x27c426484cb08a6 0x1f2a099c6611052 0x1f1409ec6570c0a) (w 0x305c472899d0423 0x1a34344824f02ca 0x156a16dc0590cf6 0x15042ec83178b16))) (q (q (w 0xb6c4cb89a31372 0xa6435c80548633 0x2c8a18ec50d0632 0x321463e898d0dbe) (w 0x26bc5eb433b863a 0xa40f2828d0532 0x10fc40786cd0062 0xdd628980670e86)) (q (w 0xdcc35a80ef1732 0x274c41987330676 0xd6441887a1104e 0x252219dc3db105e) (w 0x279c4ee88c70422 0x179425f421180b2 0x14dc3488b0d09aa 0x25541a8853505fe)))) (q (q (q (w 0x8444788997116e 0x11d418c860f00b2 0x1434003822f18fa 0x251c2ec894e8707) (w 0x7821c3ca290d12 0x1b34018802905ee 0xe663d280ef1042 0x1b34018802903c1)) (q (w 0xa441c343a981de 0x32ac018802903ca 0x3bc33886750d9a 0x10fc1d481bf0732) (w 0x144c00380670e86 0x49c17f8782881b 0x252c16083511452 0xcec1c1840d177a))) (q (q (w 0x209c41987330266 0x13d462388310f42 0x1324265845307b6 0x3cc330882913e2) (w 0x212099c059000e 0x9bc5e2433b96a2 0xbfc1c88a330786 0x26dc19d8953166e)) (q (w 0x11ec23c84810196 0x1e8428689bf18fa 0x26b441783591062 0x5fc0a140cb916a) (w 0xac0f2822d051e 0x1b3465580310052 0x3bc33a89f906ea 0x1c0c1d481bf0732)))))) (q (q (q (q (q (w 0x1cfc3a0843f0e1e 0x32c28984f30e86 0x4cc4d6892500ce 0x311c27a845301e6) (w 0x1ccc00384c90996 0x20a44f888330e12 0x20c43d0882713a6 0x1974645402b8cc2)) (q (w 0x1c14c86b90ace 0xa3e01284188267 0xcee4788b8d12a9 0x16417f8aeb0785) (w 0x1b921ccc3510707 0x18c38c8cff05ee 0x3d407f86bd0d92 0x20cc399800709c6))) (q (q (w 0x34c01780d1104e 0xd64064850710f6 0xac2868661105e 0x103607a86c08753) (w 0x10343ef83a90a31 0x324283887b01a6 0x1434417835901e6 0x1c330802b005e)) (q (w 0xea423a8d188753 0x1434064850309fa 0x164330882f06b2 0x6de2f381b68193) (w 0x4242ad855f00fa 0xf7448b84d50b1e 0x3bc48d83750a82 0x1c1ed80c90a1e)))) (q (q (q (w 0x209c4e988330e66 0x34433088310f42 0xe6c187891d0056 0x13c00189190cb2) (w 0x105448b40c980de 0x40c07f84d500c6 0x196418780c9099e 0x34433088310f42)) (q (w 0x13c03780030056 0x2f544f740c98736 0x208417a81328213 0x3143a582db06eb) (w 0x25b45fd8b5c8753 0x190c0c985410b72 0x1a1c0b285610ac6 0x69c17882290692))) (q (q (w 0x2f5c09981df032a 0xb0416482f705ea 0x19643a583a91042 0x1b341ed839b01a2) (w 0x31435e87190d92 0x16433d802f000e 0x1e04027850d02cb 0x3d403788330e66)) (q (w 0xea62028661104e 0x3143a583750631 0x2ec0ca83848633 0xb2417b8bd703be) (w 0x1d2c18c85411042 0xea44cb88b71346 0x1b343648b6b0256 0x138c06280f5193a))))) (q (q (q (q (w 0x1c21e843109b6 0x1e04037804f0a1a 0x209c41987330ec6 0xbc1ed80d10cc2) (w 0x1f7c077840c8177 0x13c00380bb0a32 0x4245fb40bb805e 0xda440688a50266)) (q (w 0x6c00a801f0892 0x59428184fd0f56 0xbc00380c50d9a 0x140c27e87ef00b2) (w 0xc740628b6b080a 0x10b421b84390262 0xf6c01780bb08ea 0x1ccc3c0850d000e))) (q (q (w 0x20c43d088271066 0xac330882f06b2 0x13c037800301e6 0x3dc63e40bb8192) (w 0x137436f82990d72 0x321427c8cf881ef 0x143423d80f705b6 0x13d4330882f06b2)) (q (w 0xa5c428410989ba 0x1f7c20680d70ace 0x20cc399851901ee 0x3444178359084a) (w 0x131c06284dd09ea 0x1c079882913e2 0x26e20b2c02b0cc2 0x103c22282db17da)))) (q (q (q (w 0x4240b284790902 0x1c05d84c709ea 0x1e8441489f10a1a 0x198441783591062) (w 0x13c037800301e6 0x171434f40bb8192 0xa0c1468cd91366 0x4cc36186c90cba)) (q (w 0x103440480f5193a 0x1ccc3c08007005e 0x3bc289882713a6 0x198435a883306e6) (w 0x4fc09b83b08193 0x1c4c0bd83b08213 0x208433a82130eda 0xbdc5de89ab0e92))) (q (q (w 0x784141828d052e 0x3274012802d0ace 0x131c07a81330212 0xdcc35a80ef0192) (w 0x1ccc3c080070a26 0x274c41489f11066 0x3cc0158661104e 0x6542c5855e8193)) (q (w 0x2f5c09981df136e 0x208416482f705ea 0x26b44d0874b0a82 0x138c099c0c5132a) (w 0x1b3436487df0a32 0x1c06280f5081a 0x209c41987330f02 0x32405d80f30cc2))))))) (q (q (q (q (q (q (w 0xc015802f07b6 0x1a9a09bc04f00de 0x195c2fb81330ce2 0x26844db86cd0d92) (w 0x12040988445018a 0xbc09b842d08f2 0x1e04286800707b6 0x1e8441388330e66)) (q (w 0x198441783591062 0x32405d89bf0056 0x4c6027806f0006 0x241450b8b2d130d) (w 0x10b422780f7136e 0x131c27a84dd0196 0x2ec49289bf0262 0x20a44f880070192))) (q (q (w 0x20bc1ac88310f42 0x1bc00180f30cc2 0x180c5fb40bb809e 0x236c1cc89488193) (w 0x195c58d891a81ef 0x249a098ca39032e 0x43448841338676 0x1f2c2fb80c8821b)) (q (w 0x43407b80c98cae 0x17633d805d0a06 0x69c11a8233028d 0x5fc02e8cf703be) (w 0xb2417b8cff00d6 0x138c2728b6b1042 0x146421e843109b6 0x1c3c3ef874b0e32)))) (q (q (q (w 0x103436686c30d7a 0x1c06280f5193a 0x4cc01784c50a1a 0xcf4488405d81a2) (w 0xe645c740f7913a 0x84427e85030892 0x4cc02e847501ee 0xc5a02ec0d10a1a)) (q (w 0x275c490810d8a82 0xe2a09bc9191236 0x164113416580b2 0x69e02c8a78832f) (w 0xf02109c0590711 0x164555422780b2 0xa3602c8a928507 0x2bc216dc059068d))) (q (q (w 0x16458042f580b2 0xc6602c8b0c862f 0x2d1218ec0591681 0x1643e2433b80b2) (w 0xd1e02c8b5c867b 0x88a00ac0590029 0x164122422380b2 0xa9e02c82a6848b)) (q (w 0x7a00dc0590035 0x164441401f80b2 0xe1602c8bdc86eb 0x2baa1c4c05917c5) (w 0x164467438b80b2 0xea602c8b0a8733 0x28921e0c0591679 0x164632447f80b2))))) (q (q (q (q (w 0x124602c89688907 0x314a251c05911cd 0x1640a744e180b2 0x139602c8a6a829f) (w 0x332a273c05913c5 0x16455844f180b2 0x237c5c6894a80b3 0xe044f38b068a7b)) (q (w 0x3bc20680250832 0x13e422787df0262 0x14340038c7d0a32 0x8bc26e80d10266) (w 0x3cc02e84c709ea 0x1c2441887a10056 0x13c41388330e66 0xc330882913e2))) (q (q (w 0x4c60e8806f0176 0x103c68a89e7074d 0x19ec098847b08f2 0x131c27a80d10266) (w 0xac07980bb00ba 0x1ccc38488310f42 0x13c03788271066 0xc330882913e2)) (q (w 0x113c147405d83a2 0x13cc64e89170263 0x247429a8ad509aa 0x3d406284f5000e) (w 0x1dbc096873c8703 0x2084382874b018e 0x34441488697053e 0xbb417f894e818f)))) (q (q (q (w 0xe1c33c864d143e 0x6fc17c82f7018e 0xb42b3840f03c2 0x2c6c22c844f004a) (w 0x14f456a84f3193a 0x1c06280f50702 0x209c41987330a1a 0x20bc1ac88310f42)) (q (w 0xac06880bb01e6 0x174289850f00de 0x27c426384f5009e 0x74400186611052) (w 0x13cc0988c8a818f 0x4b6003810f04fe 0x74402784cf018d 0x4b6077812c818f))) (q (q (w 0x187c14f82c919ed 0xa120f0c6b30c2e 0x1b0c0fb81d9173e 0x8b410741d9800e) (w 0x19d44fc8d17050a 0x76467f82f71042 0x3438186c31926 0x76600386bd0e32)) (q (w 0x1cec12e81350479 0xbec0df81d5013e 0x1d8c41086750d32 0x1c36486f10e66) (w 0x6545d480cc826b 0x33616082f703be 0x27c0a380b702fd 0x78c4e481bf0466)))))) (q (q (q (q (q (w 0x4d433a89f903ca 0x7840ec80cd1042 0x11341ee845508ae 0x1ccc3b1853d087e) (w 0xf6c06886f10e12 0x1b2436186cd098a 0xbc062800d0e06 0x11540f0400d800e)) (q (w 0x247409b843f089a 0x1b9c387874b001a 0x103436686c30d92 0xbc06280f5193a) (w 0x20cc00380c707b6 0x19844178359104e 0x1bc00180f30056 0x174289850f0176))) (q (q (w 0x9a2006c1d1009e 0x2f4c48d405d8592 0x27e44e8911124e 0x1b7c4cc894d1349) (w 0xb241d240c79362 0x1c0628a0a819b 0x1440258cfe826b 0x239404c88da826f)) (q (w 0x51e0c788d711e2 0xa0bfcc6910b1 0x18145e241d983a2 0x77e1c886ad0786) (w 0x143c289806703f9 0x22d417f81df137e 0x26b449289531342 0x13c286800700de)))) (q (q (q (w 0x20cc399800d03a2 0x76433088310f42 0x13540814067805e 0x254c4c382ff03c3) (w 0x1bc03383dd124a 0x19e068800d03a2 0xe0c1e3827115dd 0x3cc03341f785fe)) (q (w 0x4dc13f406783b2 0x10fc279871f01ae 0x20cc399800700de 0x20a44f884c709ba) (w 0x4de0e8804f0cc2 0x92404982a709c9 0x5541798119007a 0xbfc5d58bf508ca))) (q (q (w 0x112c27c8893124a 0x1bc4a988b5026e 0x13d4068800d03a2 0x20a44f88067098e) (w 0x32c492403d8cc2 0x1bc01e842d0a26 0x137427a800d000e 0x20a44f88067098e)) (q (w 0x3cc0e8804f0cc2 0x3600689ad03b2 0xf61c581f70d59 0xa033c0151035) (w 0x744037804f0056 0xa6430f4003801a 0x74405d8002801b 0x940168bd08007))))) (q (q (q (q (w 0x24e2000c0dd0002 0x2ee497802b84b2 0x637a87250001 0x24a2045c08b129d) (w 0x27c426480d105ce 0x74403786611052 0x27e04f8924826f 0x22d44df81df1341)) (q (w 0x77e5f9822283b3 0x27c17f81d906a2 0x140c6048b8e813f 0x2a9445089fb09fa) (w 0x74404f89531a2a 0x1ea204fc5430a1a 0x1c04f85150a22 0xf9c077816907c6))) (q (q (w 0x27c455684c7000e 0x4dc0018c4d1052 0x27e0e8804f00de 0x27c287851319e9) (w 0x131c1f383e301de 0x4dc626882913e2 0xc0e88007009e 0xbfc5fc893c813f)) (q (w 0x7440378929121e 0x27c27a80030a86 0x76613f84ca826f 0x2fe40fec0f30195) (w 0x1c51b82ff09f2 0x313402784dd0a86 0x27c27a8003026e 0xd5c564420f83a2)))) (q (q (q (w 0x5fc068827f10f6 0x43c5968b030a2a 0x126c48b80f70d8a 0x249c29a853709aa) (w 0x1434003820f124a 0x20a44f88543009e 0xc62688310f42 0x744037809f09ea)) (q (w 0x254c108895481ef 0x143403780f71222 0x744027809f09ea 0x83e07a827e81ef) (w 0xd3c44980770996 0x27c27a8543000e 0x4dc626882913e2 0x13c07b85130006))) (q (q (w 0xbfc5fc407783a2 0x13d4001854300ee 0x2c0a03bc1d1013e 0x135448b86c5025a) (w 0x143403780770a6a 0x27c26e84f50a86 0x20c43d0882913e2 0x144c0018137189a)) (q (w 0x1de0e8804f01ee 0xa6c03281c103c5 0x12ec077885d0d9a 0x10fc50b8539129e) (w 0xf7c1f18aa513f6 0x150c286800707ce 0x1ccc04f84dd09ea 0xc09b8c4d1066))))))))) (q (q (q (q (q (q (q (q (w 0x74402780f70a26 0x83c279406580ee 0x144c04f84dd000e 0x132c0e8804f01ee) (w 0x313441489f100ca 0x2a6207bc003026e 0x34407b84f91636 0x24444a980650996)) (q (w 0x20a44f8842500ee 0x1bc04f84f5189a 0x17a2032c00303a2 0x14c434484b90962) (w 0x200203bc67b13da 0x138404fc015003e 0x135444f8a731812 0x24fc03b84fd0a06))) (q (q (w 0x2207bc92f09aa 0x1b0a004c2990d72 0x13245f580d301e2 0xf8c28a87a907ce) (w 0x198441489f1098e 0x1c02785110006 0x143407b893f03a2 0x27c45568543009e)) (q (w 0xc0e886611052 0x744037890f127a 0x1bc062800081ef 0x74433088330e66) (w 0x216c25d85388003 0x24bc26a8001050e 0x144c3a187a90a1a 0x1c28784c707c6)))) (q (q (q (w 0x27c455684c901ee 0xc03286611052 0x103a000c1d1009e 0x120422280bb07be) (w 0x1c63e847b08f2 0xac44b640bb8a1a 0xd2405d815701ef 0x24fc5f589dd09f2)) (q (w 0x137427a839b0a1a 0x20c43d08003127a 0x194330882f06b2 0x243c0e8804f0002) (w 0xeba05dc1d100de 0x4b614c836d025e 0x65426580d1134d 0x27c42798baf07c6))) (q (q (w 0x4b4027412f884a 0x1e044148003000e 0x198441783591066 0x24e2096c6b503a2) (w 0xa1c096885b18d2 0x1c09784f90e86 0x198441480030a1a 0x144c00084dd09ea)) (q (w 0x19405d81d1009e 0x60448b412f927a 0x34490826318d2 0x21ec1f1885f08b2) (w 0x5fa09bc4f509e6 0x4b43a18921050e 0x24f4097813709f2 0x137405d85130d6a))))) (q (q (q (q (w 0x1c037800109ea 0x20a4001804f0a1a 0x20bc1ac88310f42 0x60e880650cc2) (w 0x1fb205dc0f318f9 0x138400a812d803e 0x2d42097c4b10952 0x1b0c14b820704b2)) (q (w 0x3bc07a8c9d0756 0x131c068898707ce 0x1c03784c9155a 0x1e04001804f0a1a) (w 0x198441489f11066 0x4de0e8800100ca 0xf8c0cf8c9d0995 0x1c03784f3175e))) (q (q (w 0x20a421289f10006 0x13c26e80010cc2 0x1454065417f83a2 0x13e40fe40cb885a) (w 0x13d426e80cb02fe 0x1bc0278925026e 0x40e88661000e 0x4de36485c68197)) (q (w 0x60625884a90fdd 0x4003806f1939 0x27c426383e70992 0xc0e886611052) (w 0x12041cd8d288383 0x131c1f18c7d08f2 0x1c001882913e2 0x19844178359009e)))) (q (q (q (w 0x7f606581d100ca 0x5400f801b1019 0x13f428180c9040f 0x32c28681fd0423) (w 0x11e4240844508ea 0x27c426383e318fa 0x13c00380031052 0x194330882f06b2)) (q (w 0x9644dc41fd83a2 0x11140fe823d9312 0x1c63e84790902 0x20bc1ac804f0a1a) (w 0x27c426383e3155a 0x74403286611052 0x3244be41fd8006 0x14d429b84d508c6))) (q (q (w 0x2672124c67b0d12 0x140c064897d04b2 0x135420142498492 0x17ac4be85b5088a) (w 0xd9c57986ad0cae 0x183c14c86b90cba 0x19ec0e886590492 0x28e400480c88493)) (q (w 0x22ac03b86570a06 0x143412489ff114e 0x28140f140098a86 0xfec21180630772) (w 0x60429985030fde 0x19741b783691346 0x262411e82990d72 0x92444e418193fa)))))) (q (q (q (q (q (w 0x7f426d81810012 0x13c286800700de 0x20cc39987810a86 0x32c000882f06b2) (w 0x131c1f383db155a 0x13240e080d30006 0x194330882913e2 0x2600080f303a2)) (q (w 0xcf20c0c0f30001 0x1ab432b839511b6 0x118c46586210f96 0x19ec34489dd0a6e) (w 0x22ac32b896c8383 0x7f64ee83490382 0x39c2228d21115d 0x5fc44a84790902))) (q (q (w 0xd640fe8829084a 0x13d40c08661105e 0x1941cd80cb0012 0x13c28680030a86) (w 0x103c11e417f83a2 0x11e424084451a42 0x5fc27c8c7d08f6 0x1e841cd800703fa)) (q (w 0x150c41783591062 0x2427a84dd0302 0xc03286610196 0x5fe0e8804f0a1a) (w 0x126c2f585f70ed1 0x246c32b85370f96 0x2427a817f124e 0x13c286806f0196)))) (q (q (q (w 0x194330882f06b2 0xf8c67a400983a2 0x143c001800707ce 0x24077804f0a26) (w 0x2eba065c00103a2 0x4242798c9d005a 0xdcc06584c70996 0x2428785130d6a)) (q (w 0x1e044f884250002 0x19433088331052 0x744003806f009e 0xbfc11140018006) (w 0xd64063400991be 0x244a58661105e 0xc2a1804f0a1a 0x26b40e8806f123a))) (q (q (w 0x339c49a40098002 0x1324068853d0d6a 0x25fa016c5c10b8a 0x2f3c27a83df0746) (w 0x27c421289d3005a 0x243308829104e 0xc000891d135a 0x744027806f0a1a)) (q (w 0xe57783c28003 0x103a004c0011215 0x303a016c47b08f2 0x2d6418e404f81ea) (w 0x165c5f44065856e 0x1fb2037c6570bee 0x592063c0130032 0x32e1e383c9069a))))) (q (q (q (q (w 0xab457781650785 0x2ab2065c0cb0542 0x1332084c7e9086a 0xf6c0bfc0830b5e) (w 0x2ab4263894513f6 0x6bc2d18c268303 0x7c00d80668493 0xf24156816480cf)) (q (w 0x634177425d8786 0x34401e81918322 0x31a134c50d060e 0x11fc44940c7803a) (w 0xa16183850d116a 0x20a44f88231098d 0x14445668661130e 0xc1c00382850a2a))) (q (q (w 0x344134892501b2 0x158a004c0c70012 0x31e2d181ab0bba 0x266488009137d) (w 0x8c61f7807b0405 0x9a621684310a31 0xefa004c00912a5 0x1242142c2130922)) (q (w 0xbcc1768227059e 0x1f82113c35117e6 0x1384143c015003e 0x14e427e84a90523) (w 0x23f426a853515f6 0x198441489f1155a 0x12441e3429b8002 0xd541a282b182ca)))) (q (q (q (w 0x2b3408442e784ba 0xb9c00e80130032 0x972084c30701a2 0xd3e183835117e6) (w 0xdb618388bf05cd 0x2414d81091921 0xe4406041098a1a 0x6401088a506ae)) (q (w 0xc1c173801d0026 0xe061ab833e8537 0x7dc47980d910f2 0x27c435684c901a2) (w 0x1984625882902ca 0x7de00088bb11fe 0x4c00c83810041 0xc1c06c82e7003a))) (q (q (w 0x7dc1a78c9106da 0x86004850d0212 0xf0c0a883230921 0x22541ab850714fa) (w 0x23c4068813301b2 0x19fc5c44109860e 0x2af42488245190e 0xd443c98a150542)) (q (w 0x24340848c908267 0x8600480010042 0x317a0fbcbfb068d 0xbb4150c33d072a) (w 0x19ec5ea81f70c8e 0xe061ca819683ef 0xe0e32382cf12d9 0x25b41c3c6571291))))))) (q (q (q (q (q (q (w 0x17a464083468717 0x191c1c181a908da 0xbb41798a030d1a 0x28e21d2c67b18da) (w 0xcf41c58395070e 0x23dc28683a50692 0xe1e06888c70002 0x2ae45c784630d11)) (q (w 0x19ec1ca864b011e 0x27741a5828d0716 0x36443f8b9b0a6e 0x14341c389110717) (w 0x30640b84387918e 0xe1c64840a98152 0xe1e010800912aa 0x20a44f8838b0991))) (q (q (w 0x25541c386ff0cc2 0x40048021118e 0x1fc43140098a1a 0x18c64689868043) (w 0x448580ff159a 0x157c2c889a0870f 0xe2e5b081af0c9e 0x344000890b159a)) (q (w 0x20a44f884c707b6 0x13ba1d3ca650cb6 0xc0448543ab8b22 0x4b21d3c3a70002) (w 0x2d82096c0150036 0xf6c1808249159a 0x27c426484c701a2 0x2d4448586611052)))) (q (q (q (w 0xe9e0048001074e 0xeba0c3c4d5030d 0x100e16f8ccd0456 0x1eb4206c7a50c7d) (w 0x83417c8403065a 0x242c0c38b610a86 0x83616186c90002 0xbe619683330e75)) (q (w 0x61c5b085430f49 0x1b2410684e30c7e 0x35402780f50586 0x4485893d124a) (w 0x1d5c3b18781000e 0xbc06888271066 0x20a44f884c9098e 0x83600483a70cc2))) (q (q (w 0x5440b6839306c5 0x11d409684ff0236 0x22d41cd850d0176 0x23b40cb436381e6) (w 0x17f435683950726 0x31c1b184db025a 0x9a4650825916c2 0x224c3f280f3116a)) (q (w 0x24f449280d9009e 0x83457b8b511216 0x132426380d107b6 0xe9c330882913e2) (w 0x242868001000e 0x13540418960841b 0x168c2ec856286c7 0x10b60038c9c874f))))) (q (q (q (q (w 0x13545398c090521 0x145428880ba8523 0x140c148889b0863 0x23f426a807709fa) (w 0x1434000890d11ea 0x2aba03bc007041a 0x1fa2222c301159a 0x6c00a801f159a)) (q (w 0xc040fe84fd0a06 0x27f4440897483fb 0xe6c23a851503fa 0x14342a1830107be) (w 0x1196566888483fb 0x2b34579865712f9 0x11fe33d8301072a 0x2ca258cacd12e9))) (q (q (w 0x33c45340b38276 0xcf423f89ff0706 0x6442a1839b074a 0x1444258830101a2) (w 0x34422281fd0176 0x1c10680090a1a 0xf7c1f180770602 0x13540bf40778a86)) (q (w 0x1de03b8c90819f 0x131a07bc34901ed 0x28e203bc077086a 0xcf43238383072a) (w 0x6bc0c88c6d05de 0xcf40e381fe8277 0x1d449c8b190b46 0x299440086b90032)))) (q (q (q (w 0x15bc09d80d101d2 0x28ec498867b035e 0xe6c000893f11ea 0x9f40b8417f85ae) (w 0x65c32b83930d5a 0xe5463041fd868e 0x7f42f3868a84fb 0xe0e33d827d067a)) (q (w 0x22ec1c180f31135 0x1ab221ac00111fe 0x27042ff889b072a 0x10d458c832b067a) (w 0x23fc33d8a7710f2 0x143400088bb121a 0x1116180813a886b 0x2bcc23fc6571315))) (q (q (w 0xcf44e088a9072a 0x29dc1d288870656 0x6441cd867b088a 0x16444d144cd8602) (w 0x265c0d7864f0abe 0x143421a8301099a 0x240221ac3db01a2 0x245427e85030192)) (q (w 0x32648688ff120e 0x11144c8847f17c9 0x265c1248b4e888b 0x1ae40648301088a) (w 0x131c06883db086a 0x198441489f10992 0x1434000807702fe 0x1de10680090736)))))) (q (q (q (q (q (w 0x32632b83951931 0x273c0248ab9013d 0xb1425785eb010e 0x1794088885b0c2e) (w 0xa2c14a829d0b9e 0x1ae4104889f0d12 0x24bc5578b3304b6 0x277426a849b0656)) (q (w 0x21f428385350a6e 0x1c286890f01b2 0xd6441388330f02 0x27c426484c7105e) (w 0x2403b86611052 0x1b12043c20d0cf6 0x11dc47e411188ee 0x70c02e873682ff))) (q (q (w 0x185c14582950a8a 0x82623c848100aa 0xa2c54882610c31 0xcb4199873706de) (w 0x18fc2a2854905be 0xb0c1048c7d09c6 0x82c0e1805c8413 0x1ca441084e30f5a)) (q (w 0x82635c820880bb 0xcac0c38d1b13b9 0x5fc02e854905be 0x8342868001155a) (w 0x4ac06888270eae 0x131c01780f50d92 0x27c426480d5000e 0x1d8c04382c31052)))) (q (q (q (w 0x262a02ec6611066 0x22a44ee828d0192 0x3cc02e88d71a0a 0x131c286812b0222) (w 0x1dc330882913e2 0x176043820d0cf6 0x32647981870d89 0x1ca455682090475)) (q (w 0x1b0c079888704d2 0x36406a87e50d92 0x174064804f01ea 0x1d8c003850d0002) (w 0xd6441388330eae 0x131c01780d1105e 0x198441489f10992 0x176043800900ee))) (q (q (w 0x2272064c12b1939 0x168c2ad411181e6 0xb3449089d70c86 0xa74036420b8a86) (w 0x402a8c8d0477 0x17ac35640558d72 0x126c2e784830c2e 0x277429b868919aa)) (q (w 0x9f40fe425b8cf6 0x10d630785e7059b 0x91c2b185911235 0x10d45018cd503fa) (w 0x183c00088f307b6 0x7f6286839b117e 0xf740fe84311139 0x3240c389170416))))) (q (q (q (q (w 0x1c106800111e6 0x131c01783db01a2 0x198441489f10992 0x174043800900ee) (w 0x277413e828c8193 0x21e444d820b8a0e 0x10c628680011176 0x15463e84e30819)) (q (w 0x1e8441389c31052 0x9a441783591062 0xb0c079804f0fca 0x3d436486bd0db6) (w 0x2fda206c0d50cc2 0xe54325808f1572 0xd7c47285e5032e 0x245434481130696))) (q (q (w 0x19ec28389dd0a6e 0xe9c1958440811f 0x1034047888f1632 0x3cc1348b6b0862) (w 0xb0c06c80d50fca 0x150c064804f01ea 0x143433d808700ba 0x20cc3ab8007041a)) (q (w 0x1324263802f07b6 0x24330882913e2 0x2ab4104823c80bb 0x1b2439486c30a1a) (w 0x132406a84c7005e 0x97c4dc408793e2 0x21c4cb8b6b081a 0x1f94079889504d2)))) (q (q (q (w 0x13c07a80d901aa 0xbc02e893f124e 0x27c41ac84c9098e 0x209c41787630eae) (w 0x1c33088331052 0x834004850d0002 0xa344ee400980ee 0x7400988a480bb)) (q (w 0x21e0bf887880ef 0x20ba047c2a113b9 0x2fac49e40c9983a 0x173c064865a8227) (w 0x120434489811272 0x19ec494808f08f2 0x13e449e8b8518fa 0x143444f88c30226))) (q (q (w 0x1c00484dd09ea 0x261c1808acc8193 0xc0423241139216 0x1064089808719d6) (w 0x132c068842d004a 0x20a441889f10f42 0x31f422784530cc2 0x137427a850d0002)) (q (w 0x21e06480070012 0x14dc101862b0ac5 0x33ac485417f8b46 0xc0467583868413) (w 0x82600080e70412 0x14d450c83e1081d 0x3d407786bd0412 0x209c41889c30f42)))))))) (q (q (w 0x11e416c87d10cc2 0x13d4286808708f6 0x21e06480070012 0xf2104cc3f11ed) (w 0xf64a987ed003a 0x2284106c27d0679 0x19ec4f3868d0322 0x3fc03d8075007a)) (w 0xf600082090dfe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8121024553),(1,7121298997548305203362),(2,262463237744594295481530728452),(3,67),(4,4649124500410815209564),(5,1148538865957093530),(6,911162558709718157057434591273),(8,139102718107836),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,900812843401150480),(21,122059280482358),(22,12101532538946816909380),(25,130868728892618215167950853),(26,6789194545579405975685),(27,14497022085),(30,42373645605324530759329087813830737950),(39,1842008535169671189),(42,33618351532534048233825487974359607323988179599364),(43,8191327261156189618324),(44,1040433780048076967),(46,9408979009255553384605),(50,72844901903755708244181151),(51,981897982156111924),(55,9408924972110560411817),(57,118759605018759),(59,89620801962014),(60,22952861790),(66,911162558709727164256689332265),(67,42372813793779918218292926523996618780),(68,484618584794857915629669166567912533803014),(69,999904677909299264),(71,631425893485965129097560735903),(72,16712007873),(76,1148550411634647206),(78,96718788228420168441004071),(79,981897982155735094),(84,67103426701360601070977159),(89,5516966455386337729319392757530632),(93,311992929939422357805041467447),(96,106115624304809),(99,1085493417432424617),(100,5172462621311025173131460757340190),(101,9408708773487171674274),(102,1860040526267899959),(103,132504641634473),(113,6936791010669057171596),(117,98966516703367),(123,631425892784853729265346396214),(132,76776124467317894898253845),(133,101166412365969),(134,1085497268072390852),(135,12101532526851450544135),(136,98966650150964),(137,1135006621832380456),(145,1387141674270367764),(146,136905372786904),(147,139101174407344),(148,188031254069318),(150,138553096519884),(151,138553096544457),(152,812120101273960655710389968901),(153,9334921797192333467810),(154,243210873961758724),(155,17614319630945720442027993338986151940),(157,5172640915810248752624191000617108),(158,1148557008704356527),(162,4501446939737518915604),(163,89618654298212),(164,139100369084573),(165,1842008535169286148),(167,67103500285674912744685716),(172,139103657762844),(173,1139548160114786332),(174,881518488354874911593370779676),(175,841829452516177347846678298628),(177,32039854962522750940889106),(178,1148524020670759074),(179,8449478083853298245780),(180,1787965339640938500),(181,2596462900193605457090606491222064),(185,9961593115210722435078),(191,4888627758121545715148236134842504),(192,102767586862671051820335168),(193,140202498261151),(194,196269604307017),(195,13490266260),(196,14765719759),(197,16712007911),(200,101167217795220),(203,102266259734690),(210,10773348923201055662084),(211,118761216073925),(217,9335097462319832539309),(219,76473302878739515617616004),(220,1026915284316102788),(221,544755279439118144215819878532),(224,77078356079876682517225631),(225,1324083581899038726),(226,1324087980348203014),(230,95668787273862),(231,574473697957081921931403395206),(233,61147084234341886817455780249299451932),(236,841831266679724090473270452230),(237,139103052849180),(239,76472970675221001380733096),(240,13490389140),(243,7305793464276580106304),(245,11400664334043095466032),(246,112163609419913),(247,24483404498134713598263300),(250,576527279736995910),(251,5172640919437026175437630963179668),(254,23295503700957438337472825276416838693017975529524),(259,126458468614348),(260,9408830369026969960488),(261,9408979010354259681437),(262,77078356052836940193743007),(263,32039965665502441616154645),(264,9408979010358219489392),(265,869299742987010207),(268,9408924972659309617328),(269,122406174453919455710953476),(272,11363464594523140005933),(273,76472970675218802156044450),(274,792320313167227023218662678549),(275,77078355922229802220986516),(279,990861194435231796),(280,574465840824801733418398589092),(284,5131994382585607706154446569111604),(285,653666495295382326375742488580),(286,1144036359599423560),(290,9335043396581027332258),(292,72846230123373860933148820),(293,76472970796818191319736488),(294,1724911646188912676),(296,1067474069576982676),(299,1010261834662661672072936759362),(300,16175055049),(301,4103684246585232621656932322150252093398458472),(302,9408708775686396256418),(305,139104395796637),(318,140202632143007),(319,32039965665502439871258630),(321,7121271971551219277981),(322,477901681540696226003005227167),(323,8043708269822064246824),(324,11806492703663698731025),(326,1139514621251829917),(327,99135754491495030840270853),(328,77077064699693583429787688),(333,9408978994411809783836),(335,124836496416440201889177650),(339,869296994543485073),(344,77076142281415759079219362),(348,1085481870748164238),(349,98967322140813),(350,96718751587136349269319728),(351,3456788386828252150479121295447848218536230916),(358,9408920463559774978207),(362,75566940541927565508903058),(364,191321265004572),(365,851279847053607069),(371,9408978994412817555618),(378,869298643609600157),(380,14905446628856040955950),(388,1387199398966370324),(393,1130533264413204676),(394,1333122667058069511),(395,8892199941622528753823),(396,7121289990347775271057),(397,1837537925454864445),(398,7121271971551890391199),(402,626470506219363908129392132277),(403,16711614612),(404,136904701681880),(413,1139516821281816738),(414,1139514621721690274),(415,140204712624285),(419,77078097798411661318832287),(423,1148557006153883817),(428,3481969),(433,132504641650857),(434,5111763976437244051550882002862228),(437,14610298723676822274079),(438,9408978994412549120052),(440,9335137996365948010660),(442,140202699489415),(446,14093889002891697954875),(448,9408699767386824523935),(449,631425893449103167247044853919),(450,5132058769069541985837987443212450),(451,846850128086396264476358541391),(452,76473782548131927001776290),(453,623982233322764828750619246661),(454,14563606600),(455,69823140833611887920095368),(459,13490462889),(460,1085487370990846089),(462,42041723977119484424598674904806129692),(463,1878070870179274802),(464,139103120851101),(465,14899970249),(466,42374274364977330140280986519981015188),(467,9335137994714465509540),(468,1085473625552068770),(469,1040457421158686884),(476,89464348029149190027550728),(477,7969889745239352082566),(480,9408924972108614082722),(485,1062977070777794597),(488,26374602851),(489,887298196832829572),(490,896305396087570564),(491,14631461010),(492,124804368744580),(500,11953940561512800755716),(503,112163609419908),(504,125359158239381),(508,1468216364308684806),(511,126457663258823),(512,113263121064070),(513,29233467235619820632305282683280144284232951414790),(520,74357719601440902302261449),(521,118760745894023),(526,13134550210374361489413),(528,1085493417768173764),(530,3416421),(535,7969862720342314778756),(541,306277763567206420),(543,15053020595190753755202),(547,139104060186781),(548,119860593524899),(562,6789163013233980276764),(564,139101979844796),(577,9335178522162974015650),(578,1860056472676327497),(580,20737392660),(584,869296994543542434),(586,16712122552),(593,626470506366937855769185632413),(600,76775202089581814251241541),(601,9335137999664684048585),(609,1144046262788145326),(626,58337607600936672474448031),(627,981897982156251301),(628,15237560095721850101786),(630,77077581330140232613699719),(631,1044962122512498852),(632,71939646596761015184359593),(633,32039965719552235623956508),(640,139102919237789),(645,1387144422915194909),(661,1139543212245352635),(684,2150183034105780180760295616249860),(691,10920940892388331790341),(693,1071984270166769830),(695,125906229469331),(734,314468810018006635750791594012),(739,122105418945716624359235621),(746,1639371844329504812),(753,72846562326915467196104877),(761,1648379043718479918),(762,1648386740299874350),(772,1080995317645164718),(773,136904701575369),(774,1144045712428351662),(799,229256362475570),(807,1022418282630906004),(817,15975173135897138167840),(822,136905708339381),(854,140203706269886),(855,1884318),(856,2150158270166432550494117516427270),(862,1751936540138848260),(863,3481897),(864,1769950938648330244),(865,1787965337157812228),(866,1026930678283411508),(867,1769972931565568044),(868,1823994134176776196),(869,13490094225),(870,1842008532686258180),(871,27985150020),(873,20871626822),(874,128452426897000134244352014),(875,97021019899522999416127536),(876,224854557515780),(885,1080984864364757008),(886,106115557138486),(888,3547409),(891,8892393620597372231855),(895,101709120962600),(899,8560158541697680457863),(900,3547421),(906,3318049),(909,118760746188935),(911,3350821),(912,812155769271630212992848101384),(917,3350823),(920,1148555905367113890),(921,3547433),(923,1783483730447679532),(924,14352044320389790793794),(925,1819512527466643500),(926,1842030525603495980),(927,14499618272979467206722),(928,14794766178158820032578),(929,14942340130748496445506),(933,27381235811),(935,257522055762161382530610438152),(936,160950945671151468505186172948),(939,3547445),(940,2548009),(942,316951037953259041289128001574),(944,3449175),(945,3547447),(955,113945981437170503245029414),(960,3547457),(967,3187039),(970,3318087),(974,3023177),(975,3481929),(976,3514697),(978,27112800355),(980,14610298737421724516418),(981,1837537925454839866),(984,3219821),(990,2793793),(992,3984965149814021496868),(996,3449161),(997,1148557009711120606),(999,3318109),(1001,14496727049),(1006,80273342496875),(1008,756685010740740136),(1009,1026940575633997924),(1011,3481957),(1012,900800198816596040),(1013,864771401797632064),(1014,138548264091780),(1015,1144034165945630846),(1016,1080944183911415920),(1017,139104999669917),(1018,136904701575352),(1019,846777897163456669),(1020,112163609419941),(1024,80273342496822),(1030,126453636186244),(1033,124524082295756912652320816),(1035,16711688340),(1036,15200626079025269907526),(1037,810728206269186100),(1039,4686017966014822866973),(1040,227057339220018),(1042,881506399244266231986032812052),(1046,972878686729945221),(1050,38690090808144070703448096),(1051,107598382910851808959569961),(1052,126034354072493372836585513),(1053,132506654941319),(1054,1134992872366907445),(1055,1026930674324283433),(1056,51177427936563469212387987541813526534),(1057,3137845),(1058,1117012568181407864),(1065,1148557009174192318),(1066,132506520723589),(1072,5132046386041928847735396098187420),(1076,8195039304755601077921806696325164),(1082,1139543212446818480),(1088,118760746188969),(1094,626473226339342495603443867796),(1099,132506051084433),(1105,990910679237648543),(1106,711649014467035166),(1116,1139543210634780829),(1118,12101681162682389569604),(1120,8892371076208741654664),(1124,13490389161),(1125,9335178533160573698252),(1126,1148557009711145167),(1128,9076883578782177681577),(1132,32946918338680239438708780),(1134,76473745654667421699965096),(1136,999920078052466833),(1137,945862058632498914051732004926),(1141,70126110225834137407889544),(1143,1035953266741813289),(1162,1148557009375502556),(1179,1148557009174192350),(1184,71637415128356456089854150),(1185,316949223900316223354356105245),(1196,8449455565305607004329),(1198,544992734080311325),(1203,9408924974860010840240),(1206,77078356160941473930887326),(1208,1116972980930379896),(1210,1144039663100477509),(1212,139642339319839),(1223,12885426207),(1249,3383639),(1250,12654934849062871531528),(1251,3383607),(1252,28318010464902690997973752619012672195767316824068),(1253,1135012667871715449),(1254,11363649245956354228265),(1255,140203706269907),(1257,3383679),(1258,101712879157288),(1260,626472924403049034315885772984),(1261,101716972797992),(1262,140204712886460),(1263,1121515067961442473),(1264,51681744683028),(1267,1148557007965921461),(1268,101716973256744),(1269,4259615216468468461198438954293855456258932764),(1270,1148557007965823149),(1272,3416405),(1273,101709120978984),(1274,7221164273386175812283920135528516),(1275,14130782456952109105200),(1277,119309897105472),(1278,139652540383304),(1280,101712879058984),(1281,140204713017532),(1283,115457138711704185023766583),(1284,8228229753756299026496),(1285,2435213428603421245444),(1286,136905372541112),(1287,9408911461862038323398),(1288,833252796777431070),(1289,1396146124410445839),(1290,1085473625686319273),(1291,16175038665),(1293,1387138925356941332),(1294,1720445434923434075),(1295,1139543212245614780),(1296,262470492037476332793191841836),(1299,9408924974860010389679),(1302,1035937876733272169),(1303,16107044895),(1304,4722911448664683872276),(1305,140200685854862),(1306,36574175475913290428973073),(1308,1148557009710989502),(1309,101708449873960),(1311,7748506932752857873161899050262622),(1312,3416373),(1313,101716167950390),(1314,1139543211641512124),(1315,1139543210634739869),(1316,2793781),(1317,1535756613347213332),(1318,306273915075067924),(1319,306275014788022292),(1320,2924885),(1321,3837377684774584614932),(1322,2596428234244067602451461721817108),(1323,3514709),(1324,1121531562716209321),(1325,8449437547608159887508),(1326,1044936279962443912),(1327,139100838273117),(1328,8855464075059792781364),(1329,1080989263015518262),(1330,576527279736979476),(1331,9371972920119112179817),(1332,70376864907284),(1334,9150665995397530320961),(1335,17114800312),(1336,139102718132381),(1337,140202229760159),(1338,8523301086745796616327),(1339,139104999612573),(1341,9335137996364538290345),(1342,1139516820946288797),(1343,118760745894033),(1344,136901613240372),(1345,11437553318590417354790),(1346,279804976653788186214161260582),(1347,8412616104406569263134),(1349,3837337142482669436936),(1350,9335097462319832735940),(1351,9335097462319832735908),(1352,1396149973036736550),(1354,9371945894126522982542),(1355,12544848947193273139292),(1356,7221164283057729943153543209590852),(1359,11437553318590417379366),(1360,186923151171613),(1361,107598124629397786098835497),(1362,1026930679088717888),(1363,1085498367650955437),(1364,108310486261780),(1366,186923755470921),(1367,125357747904566),(1369,125357747904517),(1370,1044961022798503973),(1372,9408830389920510238877),(1373,89464680070542517336350758),(1374,1139511872942645421),(1375,3837251568591855321096),(1376,9335097462319832473764),(1377,14093889002891697963059),(1378,1148557009711120574),(1380,76473413554722349822222484),(1381,22818234460),(1382,110513268007060),(1383,16712122600),(1384,136905708339401),(1385,136904768807128),(1387,3137893),(1388,14093889002893577035807),(1389,1080989268317249641),(1390,11363649242107861958661),(1391,76473745600617077198487733),(1392,1026930674324283446),(1393,11363487112520941248532),(1394,1121523316177813670),(1395,14905541226988472623148),(1396,186923755315220),(1398,1144050652847792159),(1401,1148555360443285663),(1402,12544812900801583775764),(1404,122060287901789),(1405,139102718107849),(1407,3984965149814424109076),(1409,12544812889798481444884),(1410,132506051084495),(1412,139654889455711),(1415,12544925484194662359108),(1416,1148557009375518910),(1417,9408924972660920205478),(1418,8117414171977157157012),(1419,3837377681476855341064),(1420,1139548160853319868),(1421,1139514621720789020),(1422,9334921797192333410452),(1423,9408911461310067622054),(1424,1022420481855627428),(1426,99136086640974748669059080),(1427,130306893611213),(1428,1085498367650898096),(1429,9408911461862038323366),(1430,99135754491495030840434705),(1431,1080989263015518249),(1432,16107421808),(1433,76472675558806929726283830),(1434,1085498367650947248),(1436,76473450493247044613284016),(1437,9150233644881339097129),(1439,1135039062794510441),(1441,887308094182588581),(1444,14496292957),(1445,4722911454162846089248),(1446,77078097884006443725979810),(1447,1144046255405473857),(1448,1135039056150732865),(1449,1080973869852729385),(1450,2064415),(1451,2064542),(1455,1144052859924390009),(1456,138553767559237),(1458,918830541721149572),(1459,8412616116501197168692),(1460,1135032463845695593),(1461,247610980104290664207699984388),(1462,584377824689863841435209760933),(1463,68916889132195395157598356),(1465,76473671863186975331123381),(1466,27984953364),(1468,13577380161132121882672),(1469,1535760461839237140),(1470,9150454357554480742416),(1471,9335178530949804883988),(1474,990898033041326134),(1477,139102986404027),(1479,981897982156210240),(1480,115463853331053361089617967),(1481,14093889002893576904751),(1482,71335183677961894706446504),(1483,123315119627687931564097602),(1485,1139532214645030940),(1489,1603340298196131876),(1490,1139542110049312935),(1491,130305551278212),(1493,106115557138460),(1494,1121528811252785216),(1495,13134550210374026240036),(1496,9335043396581295685780),(1499,1720445434923409502),(1500,14093884495993535733819),(1502,27716837426),(1503,16913211464),(1504,76473671809121789301661864),(1505,9335178523264364986522),(1506,106115557138606),(1509,136905775120448),(1510,23958618180),(1511,1603340298196131908),(1516,9335183041156771053688),(1519,139104060145851),(1520,1139543211641315501),(1522,9408979023553701380196),(1525,1148557005347536924),(1527,1148550411634647238),(1529,103366442524835),(1531,1080983771162443888),(1534,140204444549336),(1536,999917878425141407),(1537,70376865103892),(1538,762599174271048242202402865158),(1539,846776247694729373),(1540,118761148981407),(1541,125733008178428533008769079),(1542,986375739904491654),(1543,1842008535035191302),(1544,65289410679069455187738664),(1545,972888032780132485),(1546,58337460013468885198209064),(1547,1139548160853319900),(1549,495230423574843420504071676036),(1551,14899937373),(1552,114912388505734),(1554,8855464068462723014696),(1558,562167740377468726448104565212956546547756),(1559,8892375604550803300525),(1560,8855193826645483528232),(1561,136904768807096),(1562,229254953140297),(1563,1062977070912282788),(1564,1121531563320582328),(1565,1121526065091354820),(1566,1148557009912316094),(1568,1085497268139270320),(1569,911162558709727164256689332241),(1571,186923352809492),(1572,9335133490564880900244),(1573,1148557008569901229),(1576,14899970129),(1578,14698610843),(1579,9408884439714182586569),(1580,16711925980),(1581,1080990362527146057),(1582,23576710133423741717233668),(1588,132506051117201),(1589,9335137974922450903197),(1590,1031427680908943508),(1591,1148555360108077278),(1592,136904835407972),(1594,1468218013576126470),(1595,99517144924305),(1596,1080994217999343788),(1597,9371702663459204046949),(1598,311992929939422357805041467422),(1599,990910677895061637),(1601,1148557009911931039),(1603,1031430430090764457),(1604,1648386740299874343),(1606,12619050184275017670664),(1607,1085464276951482504),(1610,16712007864),(1611,136904768561336),(1613,55617081744409742328004743),(1614,2435217944298347732996),(1615,9335137994715271078064),(1616,132506050994333),(1617,111225898279992691584786471),(1618,140202498187465),(1621,314468810017930061361778638892),(1623,1139548160047939757),(1624,9335178533160036696237),(1625,1116979029250982008),(1626,19948973304261589440970756),(1628,136904835407984),(1630,247607956756593339174915981316),(1632,16712130686),(1633,262470492037476332790507159556),(1636,139104060407987),(1638,51177306242105847302383458256748167174),(1640,188025011822665),(1642,864795044384989340),(1643,2435204420304856203268),(1645,1135012667871666289),(1646,2150158270770895451292580360273924),(1648,67798375982450341819159346552366448702),(1649,8707894634869796667444),(1652,113263121064073),(1655,89464348029142593159110664),(1656,1139514613868970012),(1661,136904567234744),(1666,1139536064882180124),(1670,16712122561),(1671,562167573797939605874769175981462533611526),(1672,911162256773433679878044844112),(1673,71335183677961894102401192),(1677,1139532215181967388),(1679,11363649248705133256724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254c3f680190195 0x2284463820c84bf 0x97c33d89e70d1a 0x82401e80e101d2) (w 0xb3201ec0010dfe 0x242c44d808f13da 0x9f445342099176 0x27740c88c8d067a)) (q (w 0x2b341c380ff00c6 0x428682090602 0x1540bf89b6841b 0xf840d786c10dba) (w 0x41c26a898716c2 0x20bc1ac87ed00ea 0x82418080ef01ea 0x3a407080010a1a))) (q (q (w 0x83406884cb07b6 0x209c4e188310f42 0x5fe330882913e2 0x189c140861b11c9) (w 0x173c0c78a5d03f2 0x6c322800a84bf 0x9f4452812112da 0xba407c825f067a)) (q (w 0x14dc29a84630692 0x5fc33d86890d1a 0xc0410680e101d2 0x270c3d083590412) (w 0x19844138831105e 0x11e4240803d0736 0x4ac27c8c7d08ea 0x143400080c9010e)))) (q (q (q (w 0x1c00484dd09ea 0x21e0d783aa807b 0x2772064c3db154a 0x55c00484f501ee) (w 0x13d449e8b850a1a 0x32a07bc03d0012 0x3da090c9e711da 0xac201ec03d01e6)) (q (w 0x3de12e834306a6 0x246a0bfc36d1221 0x137405d420d827a 0x7f411c40bb89f2) (w 0x22741ed83df0d8a 0x21ec05d8515005a 0x20c43d0839b1226 0x4479817f0cc2))) (q (q (w 0x249429a84d5122e 0xf400484f50a1a 0x1434492820d00ba 0xf445f800909ea) (w 0x103c1fb827e82ff 0x20c44f887a10996 0x5fc48741fd9052 0xabc0cb403d807a)) (q (w 0x3bc361417f854a 0x13c17184cb0062 0x20cc3ab80f50586 0x21fa106c82913e2) (w 0x132a11cc8930536 0x146422987e5181e 0x1f5212ec4dd18fa 0x97416c87db041a))))) (q (q (q (q (w 0x83641489f101ea 0x23d443e80f71251 0x251212fc9f31186 0x24ca134c9fb1102) (w 0x230c49e805d027a 0xa8600484f50a1a 0x21f2158c4d511c1 0xb9c49e42a18542)) (q (w 0x27cc47a88c31252 0x447a43438002 0x2ccc35c825a86a7 0x230c49e853509aa) (w 0x198441783590736 0xa84095834312ba 0xb5c00484f50a1a 0x3cc106425b807a))) (q (q (w 0x96c33080070012 0x15240d242a1807a 0x1af43d587191042 0xcc419c80ef0d9a) (w 0x286c17084cb0062 0x1d5c4f882a101b2 0x1c4198829104e 0x96c33080f50586)) (q (w 0x2426e8001007a 0x22da12dc93f007b 0x11c404942a181e6 0xd740a48c068663) (w 0x23c409989548293 0x22544bb80ba8673 0x24344df80090292 0x2ee12d803d0002)))) (q (q (q (w 0xe1e4fe88811311 0x1b6c1d380551371 0xa44ba86bd035e 0x1014646802d07b6) (w 0x2ec07780f5070e 0x20bc4e187a106b2 0xce433088271062 0x25dc000890d0602)) (q (w 0xa612d803d137e 0xc5c26a8463097d 0x14d429b83190d22 0xb844aa832b060e) (w 0x97406c850b08ea 0x27c407988b7041a 0xb0c41988290eae 0xa4493866101ea))) (q (q (w 0x25dc47889bf04b6 0x2427a803d121a 0x4d2004c0010a1a 0xc6c410402981b6) (w 0x2e3a016c6cd0a92 0x18ca01ec5250a4e 0xd2419e817f0bfe 0x177c344868b08c2)) (q (w 0x2b7401640558cf6 0xb626582e305c2 0x2ee0e380a700c1 0x243a106c1950aa1) (w 0xd4c46189290196 0x249212dc0010dfe 0xa12ec91106da 0x226c291839104fa)))))) (q (q (q (q (q (w 0x22ec47b88f301e6 0x251a001c0010dfe 0x131c1ed82490302 0x32c1a788ec8303) (w 0x32606489488197 0x101441489f1098e 0x254c0fb894e862f 0x15bc4a38b170942)) (q (w 0x1ec03a885d0fd6 0x231c07f810b00c6 0x336c4a7431b8a46 0x6a40fc82af157a) (w 0x252432b81cb068e 0x38407487eb00ea 0xc5c32d827d0636 0x231c450852304d2))) (q (q (w 0x482065c0f30196 0x45c0a7412189ea 0x1344044887f0637 0x27c421289c315ea) (w 0x2a94390879b0f32 0x1d43f5856f128e 0x1c07f806300f6 0xdb61348405118e)) (q (w 0x254c33d833d0d19 0x3cc450852304fa 0x32c27a8121118e 0x96c00180010dfe) (w 0xe12d800304ba 0xc6a090c52303ed 0x2cc43f8825b8a46 0x1fa412d88a684bb)))) (q (q (q (w 0x2c4c0f4864e84b7 0x22ac2cb85f7141e 0x106424d85370a46 0x2b341f9825d04b6) (w 0x3fc03a807b00c6 0x10642918c5083d3 0x7a212dc46510e6 0x3fc031825b0322)) (q (w 0x96e26a810683d3 0xf6c49c8249155d 0x193c2c8855e8493 0x2abc0d7893304bb) (w 0x131c216c3db081b 0x10c632d882913e2 0x10d628d8375013d 0x24cc32b8c6f119a))) (q (q (w 0x24f449c867b00aa 0x10c4222c6b90883 0x451d88c3159a 0x3442228a648863) (w 0x10c646183530862 0x2ab447f85d90705 0x140c501829111fa 0x9f4104833d09fa)) (q (w 0x22ec485889b0a46 0x229c55688a88413 0xe2e1ed838a8523 0x148c1d2835b0599) (w 0x1aba1d2c3010322 0x97614881af04ba 0x97429181f70749 0xc04566838b0322))))) (q (q (q (q (w 0x131c06883db0412 0x198441489f10992 0xe6c000843101e6 0x179c67141f78006) (w 0x131c1ed86c50356 0xd1c492800111e6 0x9f40c3891b0cae 0x2274264852301a2)) (q (w 0x198441480f313e2 0x7dc47988bf121e 0x16bc31a41f78002 0x11041a942098972) (w 0xfd421681d884bb 0x3c44f889c309a2 0x196c44f8829104e 0x97430786b9074a))) (q (q (w 0x2b3449e8beb125e 0x230c1a980070736 0x28ec004800303ee 0xfcc0fa425d8002) (w 0x9bc49c80610d72 0x1d40e381f9054a 0x2774174833d1002 0x97407080e9127a)) (q (w 0x451d83531186 0x2400181f709ea 0x148c04782cc83eb 0x22ec485889b13da) (w 0x2c9413f81e884bb 0x21bc265806307ea 0x31dc1c580ff0226 0x9741808007159a)))) (q (q (q (w 0x41a0f4c00109ea 0x13dc03a86b1177e 0x132c44987ed08a6 0x34407380e101d2) (w 0x974180800703d2 0x4820f4c00109ea 0x22426541218322 0x21cc45388a907be)) (q (w 0x19ec53b8c170242 0xfd435881d88113 0x229c0ecc4f909ee 0x2b3404483a510e6) (w 0x29dc18084f5000e 0x1d405d40898cf6 0x23943f88b31067a 0x305c29181c08523))) (q (q (w 0x58a0e0c4f50cf6 0x10b643988a709ee 0x29dc00380cf0382 0x31e20e0c3db0cf6) (w 0x135421384230b52 0xa040fc44238106 0x3e424d818f0c3e 0x148c29a8537059a)) (q (w 0xa4435c8423085a 0xba426583db0382 0x22406880e101d2 0x1a2453b89dd0b9e) (w 0xc040f4867b13da 0xd6426883f304ba 0x27c421289c30f42 0x20bc07980ef01ea))))))) (q (q (q (q (q (q (w 0x198441488271062 0x1c1cd800103ea 0x7dc27a80090006 0x21ea044c90f0007) (w 0x135448b81d900ba 0x270c29a827d09a2 0x20a4413852313e2 0x3bc07a8661113a)) (q (w 0x22fc492808901e6 0x1c0fb84f50006 0xc40af40038012 0x1324171802d0113) (w 0x68416f40f98996 0x1cea0f4c3330383 0x310a0facccd065a 0x141400d41f78942))) (q (q (w 0xa9c12180ad02aa 0x46408d83c5032e 0x5b4356849705ea 0x148c1c88a3304fa) (w 0x22ec47b889b10f2 0xa6c47680f6815b 0x5b609e805c81ef 0x254c4a485231736)) (q (w 0x3da121c8c71142 0x2b411c8243060e 0x34406c825f01e6 0x32f2056c0030002) (w 0x132c0188233005a 0x27c450d82e10992 0x20a441380ef0eae 0xb0c33080f51066)))) (q (q (q (w 0xc00080ad0686 0xa4c1b540ad800e 0x3de0bb88350762 0x3da05bc0b702f5) (w 0xa3207bc28905f2 0x15044ee856d0392 0x5de32b85070b22 0xa8c58f8279017d)) (q (w 0xa341af80590c0a 0x129c3078ac90696 0x1fc20c844f0936 0x8e6461806d10b6) (w 0x24e458888d10905 0x2ab411c80f70d72 0x195c0bb8931155e 0x19ec28383f51266))) (q (q (w 0x230c49e887d125e 0x27c441987810002 0x198441887a11052 0x1b2406c80d107e6) (w 0x1b7460787b90d86 0x35400380db0d82 0x409a88f5030e 0x4d602980db01a2)) (q (w 0x21e4105c5230415 0x8e645d890b1136 0x17d4644836f1521 0x17dc157862e8487) (w 0x12dc096425d8b2e 0x26dc0fb886f095e 0x53c128811b04ba 0xd1c0c389870a6e))))) (q (q (q (q (w 0x148c32b88ed04fa 0x2d840d583aa84bb 0x97427a84c707b6 0x23b40c3827d068e) (w 0x2d4212ec6570a46 0x2684121825d00de 0x2d5c4c3852307ea 0x20a44f888330ec6)) (q (w 0xfcc330882f06b2 0x234c02e406f830e 0x141c453852304fa 0x5b6283816c84bb) (w 0x54456483231621 0x2a4212fc28d032e 0x9e60e1873b06d2 0x97c34885e11591))) (q (q (w 0x7a413c8253051a 0x82c45581771152 0x5ea12fc5070586 0x1ae41d8828983ee) (w 0x1aac19587f106ce 0x148c32b89dd18de 0x4c00c807711b6 0xfd4121825f003a)) (q (w 0x1bc33d850704ba 0x20cc3ab87630f02 0x1b241f9882f06b2 0x1c8c3878c0f1022) (w 0x1c02980db0d82 0x411c818701aa 0x134409a80f301a2 0x2b433088271386)))) (q (q (q (w 0x6600180d90012 0x9e40bd82551695 0x8a435c81f71522 0x2bcc1a3888f06ce) (w 0x2224121865718de 0x19ec29183f504fa 0x224c43b8873110a 0x3cc11c81870032)) (q (w 0x20443878723026a 0x36c60786c10d92 0x406880d501b2 0xd644198763000e) (w 0x270c2688053105e 0x2b40048661104e 0x6c14340198006 0x27a03bcafb00df))) (q (q (w 0x2bec21a409f8036 0x24bc26a8ca50a6a 0x132427a8135927a 0x2abc0bb89328453) (w 0x101449e887d1186 0x8a626583f30452 0x13dc16381630269 0x1c1a982290a16)) (q (w 0x270c26888330eae 0x132427a8009104e 0x20a44f880190996 0x4d600180ad0cc2) (w 0xb401883331979 0xb0c0778a1b05c2 0x6426484cb026a 0x27c44e184d100a6)))))) (q (q (q (q (q (w 0x20cc41488270eae 0xc00380ad0cc2 0x26fa001c0090002 0x243418389270672) (w 0x6600189550002 0x32f2016c3e71985 0x132c018823307be 0x1d5c4f88a1b05c2)) (q (w 0x3d407788331052 0x42449f82c30cc2 0xc1c00c8387137e 0x25dc000890d12aa) (w 0xe1c48640198006 0x12c2056c0030002 0x27c426383db010e 0xc0406889a31052))) (q (q (w 0xc3308001121a 0x9fc0a488948213 0x134405683f50212 0x198441380f51386) (w 0x243418089770012 0x24fc00189bf0002 0xc041c340ad8006 0x4260018001121a)) (q (w 0x10144ba80871345 0x27c426583db0212 0xc48686611052 0x2432056c0ad0002) (w 0xc0688001030e 0x26e45a786168213 0x15042ad85cf0bb2 0xf6c20389750b22)))) (q (q (q (w 0xa2c5a541359312 0x1e940f4827906de 0x127c21f84df1042 0x7dc0bd806d0832) (w 0x2c540cb42298586 0x9e41298239851a 0x17842ec899703d2 0xb0c478890d0946)) (q (w 0x8a212ac5071346 0x131c12a89b9169e 0x268c12189bf026a 0x22dc084898907ea) (w 0x1d8c000890d01e6 0x20a44f888330eae 0x20bc1ac88310f42 0x1b2406c889501a2))) (q (q (w 0x1c3c36e8c0f1022 0x14c06d86c10e46 0x198441389c309a2 0x3544bb80090032) (w 0x24fc00180ad124e 0xa744a140198006 0x4d6001893e8213 0x4d416180ef01f1)) (q (w 0x27c4419875712ee 0x270c26880531052 0x2b44938661104e 0x2600c80090006) (w 0x150450d81950abd 0x25d44d1893f0b22 0x132c1ed8009080a 0x20a43ab89f10032))))) (q (q (q (q (w 0x2b449386611066 0xe0008003121a 0x23cc26a8c131821 0x34460a40098002) (w 0x23d200cc0011176 0x143c056c43f0db2 0x39c58e40f991f2 0x3bc0ec88791216)) (q (w 0x3e4268805311ea 0x132c264845307c2 0x2447e8cd10032 0x20a441389f11386) (w 0x23dc47986610dfe 0xc00088f91176 0x6608c82848013 0xad404940f982a2))) (q (q (w 0x3e40a683bf08de 0x24f200cc0190426 0x1bb4179818d163a 0x230c099893c81f3) (w 0x12840fe86ce826b 0x224c32d886f1052 0x644db8b5f056a 0x2c245b0806509ca)) (q (w 0x6b45668133130e 0xbcc0b3818d0352 0xc28980070d26 0x9fc36682568033) (w 0x20a44f880f5029b 0x34c0328b5f0cb6 0x23b40898b0901ae 0x3e400c83511756)))) (q (q (q (w 0x1c349800101a2 0x3e600185130a1e 0x20a44f8838b0995 0x2b340328b5f0cb6) (w 0x641a888ed1612 0x6607c80030d26 0x10fc26583e10295 0x20a427c898713e2)) (q (w 0x41c32d8a6509aa 0x194024807516be 0x4cc58488930fda 0x144c28780070d26) (w 0x38407380f90006 0x2fca00cc01901d2 0x4d400c821d178a 0x6600086ff0012))) (q (q (w 0x1faa032c07501fd 0xbcc17681ad05a2 0x35c069814c81f3 0x4d606484ca8227) (w 0x20a44f880f50226 0x52e5668945000e 0x1f9c31b85cf0aa9 0x60458b87bf0936)) (q (w 0x7cc0ca820f029b 0x251c55282ef00c6 0x1c2b782d101fe 0x253c1528acd128a) (w 0x2c6c0a5865b0d66 0xcf428785131252 0x254c001806501f2 0x23044a44167918e)))))))) (q (q (q (q (q (q (q (w 0x13d4390418180f6 0x6543df814d0f3e 0xbbc57a806303e6 0x59c07f8947154a) (w 0x6043f5856f05a2 0x196c359894f054a 0x3e419e8b1b0296 0x2b3403289451252)) (q (w 0x231c289850f0a1a 0x4d20b3c9530006 0x101432d882913e2 0x2a940d783a6826b) (w 0x19fc0cb418187b6 0x25242e788c10d16 0x6a40d789470aaa 0x326a0fec8c7032a))) (q (q (w 0x1934167838902fe 0x7f646381fd05d6 0xba40e382a503f1 0x1efc3f381fd067a) (w 0x1acc4a781810996 0x1d41348405026a 0x34407080e90fd6 0x64463895302ce)) (q (w 0xc00086ff0012 0xf2415682128033 0x124418e40c18182 0x4d60608355068a) (w 0x22fc488889d124a 0x2400185170032 0xefa00cc0010dfe 0x3fc10982f303e2)))) (q (q (q (w 0xbcc0d4818d16ae 0x7c650a8b5e82cf 0xbcc0c6813302cd 0x124418e8b5682cf) (w 0xd441a6834111da 0x2400086ff02ce 0x58c077893c82cf 0x1d421784d5130e)) (q (w 0x1c44987ed09ee 0x83e5f9813283fb 0x270c26581fd09a1 0x2994414882713e2) (w 0x1a4c10781f10cb6 0x1d40fc41f18006 0x23b43f68491038e 0xd441a08bc505d2))) (q (q (w 0x39c07080e903e2 0x1bfc004816701a2 0x6020b3c0190002 0x22820c0c3db019e) (w 0x19407c41f1931e 0x33440a5892881f3 0x209c18b89c309ee 0x28220a5c0030cb6)) (q (w 0x21d427a836d0a3a 0xbbc0ca81f3029a 0x1fac2b782d1128e 0x2284031807b00ea) (w 0x3cc07a80ef01fe 0x253c0c0817f1252 0xd2458d814b0d66 0x2b344a2895301f2))))) (q (q (q (q (w 0x59c46380010dfe 0x3e600180090032 0x9a426584050191 0x32632d882913e2) (w 0x8040bf862317bd 0x23042cb856b067a 0x27841f989490396 0x324359894f0302)) (q (w 0x3a43f5895300ea 0x231c07c80d101c2 0x1bfc004800302ce 0x243a00cc0190002) (w 0x249409a889d01e6 0x437f8911117e 0x70a004c0190012 0xf84056401984c2))) (q (q (w 0x3fc031841507ba 0x1e840f088fd099e 0x23e435a865b1062 0x400185130a1e) (w 0x23f426a871a815b 0x23d407786cd07c2 0x1f8427c8049087e 0x3a453284cb10f2)) (q (w 0x2b406880e701c2 0x1ad432d882913e2 0xc289850f11f2 0x135420940ad8002) (w 0x132c01284148193 0x141c18d402587c2 0x28d412c890681f3 0x1f8407c887902f2)))) (q (q (q (w 0x324080885700fa 0x52e45d84d50d96 0x13ca0a6c3e119b9 0x131c2078113089e) (w 0x52c47e814d0996 0x1e8441489f11216 0x23e435a865b1062 0x226c289850f0a1a)) (q (w 0x52e00080030a2e 0x34407d8c1f14c9 0x3bc26780f50296 0x14340568a3b06e6) (w 0x400180090d6a 0x132c24f828e815b 0x20441f283f90be6 0x1cac39f86c10f2a))) (q (q (w 0x9840e187230e52 0x1a8c3bb867308fa 0x41b98a0701de 0x1e844e9882913e2) (w 0x270c26880531062 0xc35a865b104e 0x23e405688f501f7 0x2c3a056c0090002)) (q (w 0x2b34497414b86ba 0x3fc03d87e882cf 0xc6a0c0c301159a 0x24f20f0c7e9003a) (w 0x20a44f8887d0296 0x10520a5c3010cb6 0x20c43d083f70096 0x52c13f816703fb)))))) (q (q (q (q (q (w 0x2435a865b098a 0x2b418080030a26 0x31406e420f800e 0x143c1ee87390de6) (w 0x131c01780070a26 0x196c41489f1041e 0x59c00180090d6a 0x216a06ec0ad0602)) (q (w 0x924085821d8942 0x44c0b1804b082e 0x143c41887a1080a 0x1c05683010a26) (w 0x20a44f8820f098e 0xc00486b50cb6 0xc040b380dd01a6 0x101420640dd815a))) (q (q (w 0x132c0b383db0602 0x196c41489f101ba 0xc0400180090d6a 0x9b40fc40dd815a) (w 0x16440ff4167867a 0x1d449981f98396 0x10145578801035e 0x132c07480e10602)) (q (w 0x196c41489f101a2 0x23243f4420f8d6a 0x90e464892e8453 0xc00480dd041e) (w 0x9206ec0ad0602 0x20c43d0882913e2 0x229c03a81e0804b 0x13d456680ff08ca)))) (q (q (q (w 0xc0401780d7098e 0x44c64e41e18046 0x27c40a680250996 0x1ad432d80ef1052) (w 0x92607a80090006 0x60212acacd12f5 0xf8c12a856f00ca 0x327421f827f098e)) (q (w 0x1c18081e10d9a 0x1943f4418181ea 0x15bc327855f0b52 0x8c1f38255035e) (w 0xf6c229843f0d9a 0x27c40c08a650996 0xc0428b850d1052 0x1ad432d80ef015a))) (q (q (w 0x24267824901ea 0x143c289800701ba 0x7e44be41818006 0x1d412d8ab3035e) (w 0x10fc36683010452 0x3a453284cb08a6 0x9240c080d101c2 0x37407784cf01ea)) (q (w 0x27c42878513000e 0x2435a865b1052 0x52a06ec0ad0006 0x2b450583e101ae) (w 0x3142688053079e 0x1ad432d88271386 0x52e00480dd0006 0x27aa0c0c44f0831))))) (q (q (q (q (w 0x44c2638cd70262 0x2b641bc8673029a 0x274c41489f10296 0x14c1e788310f42) (w 0x270c66880c509a2 0xc35a865b104e 0x2002062c00901ba 0xc0407f806500f6)) (q (w 0x27aa061ca0b0186 0x30c1bc80ed03b2 0x114c1f08053079e 0x27c40628a650996) (w 0x270c26889d31052 0x1ad406e865b104e 0x30e05680030012 0x24061820f0005))) (q (q (w 0xc0412140c3815a 0xe7a056c0ad0186 0x6bc27740c38e96 0xf3c07d80ac818b) (w 0x209c4e180dd09a2 0xc00486b50cb6 0x14742908066815b 0x4c6056890e81bb)) (q (w 0x1f5c51a817909f5 0x12ec3a0892110b2 0x132c29c84530972 0x13540c380d114ca) (w 0x144c2678249122e 0xdcc07d850d0a1e 0x2b448988f30262 0x1ad432d882913e2)))) (q (q (q (w 0x2600180010012 0x2b64f981351251 0x7f44f880290995 0x145c004865b1052) (w 0x4d449e41318006 0x4c435a89f31252 0x145c00088c3113e 0x34407f41318006)) (q (w 0x24bc26a8b488297 0x196c359802a83c3 0x78426389f11052 0xc098892f0a1a) (w 0x4c625685368057 0xae000802b11e9 0x1a6c20b8619094d 0x50c1d7804b02f2))) (q (q (w 0x45411b822b046a 0xb140d2814d02c6 0xd6428582e5058e 0x1e043ab87090f42) (w 0x196c4198831105e 0x2400086b5066a 0x1cfc3da84c50a2e 0x10fc38f87410e06)) (q (w 0xc289850f08a6 0x4561ef83e1079a 0xeba0a1c0c7032d 0x347c5738cab1726) (w 0x7f615b828283c3 0x24e442d81790211 0x45449780cf0562 0xf6c28680090d6a))))))) (q (q (q (q (q (q (w 0x114c28984f309ea 0xc01583cd0a1e 0x2b646180ac8213 0xe9c046821d1271) (w 0x1ec0d88417008e 0x2abc02488010096 0x143c202814d02c6 0xac1e683db0a26)) (q (w 0x196c41887a101aa 0x2406c887d01f2 0x42453280d10a1a 0x449e80ad0d6a) (w 0x230c0018517113e 0x11e2ce89328057 0xac024c187125d 0x1ad40848a6501a2))) (q (q (w 0x444f893d015a 0xfa2015c0030a2e 0x18ec162803103c2 0x1d5c4e9850b05ca) (w 0x196c41988270f02 0x2435a8115066a 0x1ce43c28743098a 0xc287851308a6)) (q (w 0x114c279404b879a 0x114c02584f2811b 0xf3400185130a1e 0x401588f48097) (w 0x3fc20c80208057 0x3dc670806d089e 0x20cc3c0800706f2 0x20c43d0882713a6)))) (q (q (q (w 0x1342010cacd0cb6 0x128c4a740f9938a 0x272c43f88c71292 0x24a084c6b30d6a) (w 0x111c0aa847104a2 0x1ec03f892919e2 0x21f427a80ff0042 0x338403681808043)) (q (w 0x844f9837901ee 0x1b3436e8187125e 0x282c36086c90d86 0x35406c80db00a6) (w 0x1e8426584d101a2 0x1e044f889c313a6 0x20cc41488271062 0x2400180010cb6))) (q (q (w 0x8649e80070056 0xfcc49985970ad5 0x9cc06c827b13c2 0xf241e3887d0676) (w 0x24a449c82b714fa 0x8435a86b313e6 0xac00480030002 0x18fa010c93d1186)) (q (w 0xccc163873d0e96 0xddc3398c051416 0xf344f5855906f2 0xf845dc805308a6) (w 0xcd460240f787be 0xc4a08ac3cd103e 0x60660b85a30bb2 0x7864a280cf129d))))) (q (q (q (q (w 0xc07b80530229 0x274c41987571052 0x196c41389c309a2 0x221207bc0090056) (w 0x25144c3898318d6 0x3c40ec8cf0822b 0x227c2688a3f01da 0x2b44f889c313a6)) (q (w 0x20a441389f31252 0xc000865b01ee 0x841e684f50056 0x60449c40ad927a) (w 0x101455780ad0d66 0x841ed84f50006 0x11c21340ad927a 0x209c4e184d107e6))) (q (q (w 0x33c49c86b30cb6 0xf6c015800309aa 0x2b449780830042 0x24f463589388043) (w 0x58427440479252 0x343c0a68ce10c76 0x35426383dd19a2 0x13440298c0f13a6)) (q (w 0xa402484c91386 0x27c44e184d100a6 0x2994414882701a2 0x1c01580030cb6) (w 0x13c2056c0090042 0x13441f989330b2e 0x132413d87bb1386 0x3641aa83450676)))) (q (q (q (w 0xadc43e83c9078e 0x27cc4948939008e 0x24f405686b50d66 0xc00080211186) (w 0x447a802b0012 0x10fc227840e8043 0x9407786cd029a 0x1e8400380f5099e)) (q (w 0x143c01086611062 0xfe2015c0030a26 0x2dc5a540478f2a 0x2b61b98b911426) (w 0x2de201833303e9 0x1c8c03880ad0385 0x113c22d87110db6 0x13cc36186bd0d82))) (q (q (w 0x1bc400384cb01b6 0x209c4e9882913e2 0x1d5c2858763153e 0x12c16186611066) (w 0x3bc289850f01e6 0x400180f50056 0x24a025c0210012 0x5540a5810b00f6)) (q (w 0x111c1ab830704a2 0x112c4c38885128a 0x34406c84f3030e 0xc466140f189ea) (w 0x3c426582e308a6 0x144c01580ef0096 0x1c07a82c30a1e 0x20cc41489f10eae)))))) (q (q (q (q (q (w 0x8400480030cc2 0x174c0d085548097 0x18fc2f987370e96 0x19cc50e837f06f6) (w 0x1c16184f319c2 0x1a8a078c811084a 0x88207bca910032 0x5cc39b80b9045a)) (q (w 0x1b407b837f06f6 0x3c4227845b0832 0x1c4436d872302fa 0x1b0c35e86c10dd2) (w 0x426580db009e 0x274c37887570586 0x1d8c07988310f42 0xc66880fb1066))) (q (q (w 0x134441489f103b2 0x198407a88271386 0x84003800901de 0x53436680c280db) (w 0x1b4061c3e107be 0x3d4161800319a2 0x209c4e18829000e 0x8400480ef0cc2)) (q (w 0x7409a898680db 0x52c032807b0fd2 0x61c4538945060e 0x3c6265801d81a2) (w 0x1b0c39b837f19c1 0xdf401882330d9a 0x114c60282e302c3 0x3bc03680f1098a)))) (q (q (q (w 0xb0c02584d101f6 0x27c43ab800701ea 0x209c4e989c31052 0xc330883301e6) (w 0x582025c0210012 0x132c17182e108a6 0x2da078c0070586 0x1c1618373015a)) (q (w 0x2de14f8d10815b 0x61c0f083070229 0x113422a80ad016e 0x10fc03883e308ae) (w 0x42878513029a 0x1bc43ab87810586 0x20bc1ac882713a6 0xc419876301e6))) (q (q (w 0x36406884c707b6 0x1b0c38886c9009e 0x3d406d86bd0db6 0x12c26480d5000e) (w 0x84330882913e2 0x4c19840ad8012 0x4d4085825102aa 0xc1c68d844706ae)) (q (w 0x22144538945130e 0x343c009c0d1030e 0x36405684d101f6 0xb0c02584c70992) (w 0x20a44f8800701ea 0x198407988271386 0x12e01080090006 0x13d401583a311f9))))) (q (q (q (q (w 0xae02580010a1a 0x11541ce80b7120d 0x242c22583e3089a 0x13c0a686c9087e) (w 0xf6c06a80d901b6 0x144c01584c70992 0xb5c000850d0a1e 0x209c00380f50586)) (q (w 0x20bc1ac882913e2 0x8400480030cc2 0x31fc3f0402b8096 0x54408b84d50192) (w 0x36443c890b06ae 0x1b407888fd01a2 0x27c43ab80f509ea 0x270c26889d31052))) (q (q (w 0x3ec47b80ef104e 0x3cc44d80070056 0x2400186611066 0x1b602580010042) (w 0x2bec63f82510375 0x135436584470a0e 0x2de48580ad86ae 0x364687887911fa)) (q (w 0x1b426384c901a2 0xac26880fb11ee 0x3d416180010096 0x270c41489f1000e) (w 0x240018661104e 0x113c21f402b8042 0x534012840f0d9a 0x2daa012c8310f42)))) (q (q (q (w 0xb8c22980310a92 0x285c483404b8996 0x364009806d91fa 0x427a80250096) (w 0x27c43ab800701ea 0x143c35986b501e6 0x20a434a863f0a26 0xac00184cf01de)) (q (w 0x8433088330586 0x2dc04540258012 0x36400988fd10f2 0x131c264814d01a2) (w 0x143c28980ef004a 0x1c07a80010a1a 0x1984079882913e2 0x1acc35a80210012))) (q (q (w 0x1a92009c0030056 0x1cda00cca910032 0x68400c837f06f6 0x251c2a785550c72) (w 0x4244a785cf0bb2 0x9635986b51396 0xf0c39b832b0381 0x1d2c1b3837f06f6)) (q (w 0x13cc339863f0032 0x52c0318419089e 0x1b043918025060e 0x36c02784c50d86) (w 0x10943ab82c30002 0x13d441887a113a6 0x20a44f881d919a2 0x3d441389c309a2))))))))) (q (q (q (q (q (q (q (q (w 0xac003801301de 0xc33088330ec6 0xf12012c0210012 0x54410981190752) (w 0x21e41ab84470bc2 0x226c47b890b120e 0x132c06880251176 0x466881d90186)) (q (w 0x27c400380f50586 0x1acc35a80f31052 0x270c26880030056 0x4c0778661104e) (w 0x9627a80210012 0x22e15b83070791 0x4e40a080b50dd6 0x31d427d807103ce))) (q (q (w 0x1e5c3ed86db1426 0x1b0c35e86730e6e 0x8cc31f80cd0d9a 0xf6c22980310656) (w 0x132c17182e10096 0x27c400382c3003a 0x9403684f507e6 0x20a407a800109ea)) (q (w 0x1d8c07986f10eae 0xac35986b51066 0x209c4e184d10006 0x2400980ef0cc2) (w 0x98c47e40258042 0x7443c890b120e 0x131c26480d91a1e 0x1acc00984d1004a)))) (q (q (q (w 0x270c079802b0d6a 0x1c414882713e2 0x84161866101ea 0xe00080030012) (w 0x252c17e81331359 0x274c34f83730013 0x171446f865b104e 0x1ad400440138b82)) (q (w 0xc48188df0026 0xc48e89350002 0x4e49a80028013 0x26641ef80871319) (w 0xf6c00080031206 0x26340688a5a8043 0x2daa012cbcf0996 0x34401782ef041a))) (q (q (w 0x14643c787b28057 0x2de430b829d094a 0x16fc456808f134a 0x10f4219843911be) (w 0x13d428689b10b82 0xbc01584c8805f 0x10cc2df80f3135a 0x20bc1ac800912c6)) (q (w 0x9401080130596 0x170c2e2863f0582 0x240c41489f1084a 0xc48e865b0002) (w 0x89a015c01301ea 0x8bc4d684f51596 0x20a44f8802b1296 0x247400089030cb6))))) (q (q (q (q (w 0xae00180091362 0x1ae44d28c6f1331 0x26b400489b10cf6 0xd3c4a5402f8006) (w 0x240c01589ad005e 0x244d8891d0002 0x240c180850d0006 0xae001891d0002)) (q (w 0x16741f380c51319 0x844cc897f18ba 0xb04268802507b6 0x27c4212863f1386) (w 0x20a441380ef01ea 0x170c21c85c50cb6 0x4c015830112c6 0x40018903123a))) (q (q (w 0x3cc09088ac8043 0x89c4a586b9134a 0x844d680091362 0x240c48e80130602) (w 0xdd2012c0030002 0xbc35c89a500aa 0x26b400489b111be 0x1f7400089030042)) (q (w 0x247401280e901c2 0x13d406540218006 0x4c1808021045e 0x240c48e80091362) (w 0x209a000c0010006 0x24d41618661177a 0x277a000c0030002 0xba40b3400389a6)))) (q (q (q (w 0x4e2cd8c328013 0x15a2010c1ab1581 0x12f429d40258bf6 0x211419e8a448057) (w 0xae4290851d0146 0xbe4748c69097a 0x2f401a84b70129 0x28c15181c9017e)) (q (w 0x16201ac33d06b6 0x19fc47182eb0352 0x23244c2404b8c9a 0x1b6290884480ab) (w 0x267a038c3e309e5 0x308431a408f9182 0x7cc4cf85fb09e2 0x25c416880e105de))) (q (q (w 0xa94047807b00ea 0x23e474833d0692 0x132a04ac5210261 0x12144f880f50226) (w 0xdcc1d987790ef6 0x1a2423185368147 0x2d633d85231196 0x2e4510826703ed)) (q (w 0x1efc378848506b2 0x50426587c30f76 0x28c09f8337065e 0x13dc27c84a1053a) (w 0xa8c2d982028147 0xd619e803505d2 0x2a5205bc2a30489 0x2f429684b716ca)))))) (q (q (q (q (q (w 0x28401a80b7017e 0x2d407080e912e2 0x1fc0178c77020e 0xd6464814911d2) (w 0x3a41748c9b12e1 0x303203fc0ff01c2 0x7cc43a40a1823a 0x38405082ef108a)) (q (w 0x1ec03a897105a2 0x23a419e82a500fe 0x177c422407f9376 0x1fc34686910cfa) (w 0x26f203fc9bb012a 0x1fc4da80b50146 0xf7c01a886d02f2 0x5244648891130a))) (q (q (w 0x150c49d800709ea 0x28e000839b1376 0xbe4dd802f00fd 0x1a1c15286010c65) (w 0x2a44b8407f867a 0x27d4054c0e101d2 0x211429084ad00fe 0x23a401784fd0a06)) (q (w 0x1a3a05bc9bb0292 0x173c1f9899f0096 0xecc30f840f0656 0xdcc0bc829d0942) (w 0x2d401a89bd10da 0x224402a839b1276 0x2c9201ac9b50292 0x42c07f886d00c6)))) (q (q (q (w 0x140c42285210152 0x2dc4da803509fa 0x1e7c3f383590292 0x1eec3df878113a6) (w 0x1541ef8aad0f86 0x28c00089bb0a86 0x12e2928844806b 0x16bc1048ba50401)) (q (w 0xcf404782a50106 0x3cc459405591d2 0x23a051c93b011f 0xd6000893b006a) (w 0xd44a888e90265 0x25c201ac0011376 0x2e603280ff00f6 0x25c403a81f9133d))) (q (q (w 0x168c2ae40bd81d2 0x179466440bf8bb2 0x147c28d88450a06 0x2f40d782ef0276) (w 0x3161ae87f6817b 0x5c2065c5e7032d 0x2ec00483ff091e 0x2619e81c7014e)) (q (w 0x2112053c26d02e1 0x140c29480f18152 0xbac326868d09fa 0x1d40fc81070012) (w 0x232405c80e912e2 0x6bc062856f11d2 0x2e656081968013 0x3cc45980010011))))) (q (q (q (q (w 0x24ec01a89931376 0xff447540098002 0x2c8405c40358b3a 0x80c135833d12b2) (w 0x20c2d480b983fe 0x1d408340c5835e 0x4262d6866e81f7 0x1572085c0131341)) (q (w 0x191c24a4115974e 0x2c9c344411d85de 0x3ec40641219196 0x3ee26b84950caa) (w 0x47608e80e101d2 0x4ee4fa8a51161d 0x41209fcbcd0aa5 0x47426b866f03e6))) (q (q (w 0x38407d41058012 0x2408e81ad020a 0x135c0848b728013 0x6bc52e80b881f7) (w 0x41600989328173 0x157c2ae8043174d 0x190c32382ef0087 0x169c0d78a59023b)) (q (w 0xb3c0d481968283 0x7a0a4c2ed05e6 0x246a0a5c4ff0a0a 0x59e49181618026) (w 0x822004c0010012 0x5fc0cb88450c02 0x1a4433f867d0bbe 0x12e453d88e90d1a)))) (q (q (q (w 0x328c65a41738b5e 0x68608d884482fb 0x2400081d11401 0x6a655c88448013) (w 0x4220d6c0011275 0x12b403f410989ae 0x6ee35b899c80ff 0x7060d683030209)) (q (w 0x61202ac35b00a9 0x22cc01780b709ea 0x2de00083df01e6 0x2fc03d807507b1) (w 0x6bc2b785a30172 0x61405b8992830b 0x44c280011376 0x5cc1f8813a816f))) (q (q (w 0x6141ed899300aa 0x26ec05b8001019e 0x180c49b40558002 0x13f42818845133e) (w 0x5ce29180b7816a 0x2d427e850301e1 0x3cc4598523074a 0x3c633d8a770736)) (q (w 0x3c40d7856f0179 0x1adc4de839b0002 0x44dd8055136a 0x154099895080ab) (w 0x23a40e080091376 0xfac2b140558002 0x147c42240bd8bb6 0x744500805481e3))))))) (q (q (q (q (q (q (w 0x149c02540558002 0x61615286348097 0x42a0e0c39302fd 0xc0c08441c78606) (w 0xc0c009899d00aa 0x2600486b700aa 0xc0c0098a6f1345 0x506181814083b3)) (q (w 0x2602a800903b1 0x25220e3c1c700a9 0x12540a080fb06a2 0x71c18180130006) (w 0x59a004c0550012 0x40e88a010002 0x140c03340098012 0x44dd406789fa))) (q (q (w 0x1344289814c81f7 0x59e06881868283 0x25f20e3c6430abd 0x33a0ecc59b0b62) (w 0x69e25c8363034e 0x14dc08d84ad1089 0x78665088e9029e 0x4220f3c51b1089)) (q (w 0xf7c21d4109861a 0x3ec186810a83e7 0xe186800281f7 0x7d60c6818f03f5) (w 0x1c340fbc2890769 0x32d435e828b0bde 0xd6454f80ef01ea 0x1efc19a87810ec6)))) (q (q (q (w 0x132c21d81a30f86 0xdcc16183df149e 0x9c20a41ff81e6 0xcb43b1879f1392) (w 0x10ec3e187bf0666 0x9e1618a4f0996 0x271c4e9872301ed 0xb8c1f0874d0d82)) (q (w 0x8361b982c3149e 0x83e1f983db13c1 0xb8c0af80310995 0x13b2018ca4113e2) (w 0x1b5c1d7421d8b52 0x303c24f843e8443 0xa2c2f781f6844f 0x212c65a878106b2))) (q (q (w 0xdcc503875d109a 0x3da0fbc6c30e22 0x185a114c75b108e 0x113c34b840f0f3a) (w 0x10fc263863f08b2 0x133c607814d0e96 0x143c28982c301ea 0x8ae00480d513e2)) (q (w 0x132c26483dd09e5 0x143c28989f10456 0x103c11380268457 0x3bc07a84cf029a) (w 0x144c287822b0f36 0xd6465140278012 0x2a7c07b8cb51096 0x3de360872306e6))))) (q (q (q (q (w 0xd6420c823b0c3d 0x113c07b875f0f3e 0x30c21f84c708b2 0x1b6c60789f10586) (w 0x3da113c0db0d7a 0x89c24e83f50da6 0x36c07780f503a2 0x1c8c33982290012)) (q (w 0x74406d86c103ee 0x3d407980090586 0x69207bc37301de 0x69617082e30666) (w 0x142c26580710991 0xeea038ca4113e2 0xf8c016422791d2 0x89c44883350876))) (q (q (w 0x267c2ce803511d6 0x2a7c0778051030e 0x25bc2a180710eb6 0x143c28980830586) (w 0x132c04684c8805b 0x17b43e78868806b 0x1322028c08d09f6 0x1c652b838d183e)) (q (w 0x23627e85031089 0x4d41738aed1165 0x23a40e8895113aa 0x2a7c35b817c844f) (w 0x1d8c40e89bd136a 0x1e8c3d0820b03c2 0x3d4079840f1166 0xf7c29b893b0936)))) (q (q (q (w 0x59c44889850a0e 0x34406a80d901b6 0x4474896f03a2 0x103a0bec4cf0a1a) (w 0xe8429b838d0936 0xcd43cf88910a0e 0x8a6265843b0f7e 0x14d460484fd1089)) (q (w 0x8ae4c2838d15f6 0x3cc459822907be 0x133c0be893b0586 0x407d8009044e) (w 0xe3457d417d8a1a 0xadc5644227930a 0x224453e850706ae 0x3da116c0d101b2))) (q (q (w 0x3de00480d90d6e 0x21142ef84a3133d 0x8be04a81e10a3a 0x3cc45980f7136a) (w 0x23a44b789bd1276 0x3ec28380d102fa 0x59c4c280d91122 0x28a11ac0010012)) (q (w 0x8b2105c8e90416 0x82c11a895113aa 0x240e880d91122 0x8b6000854301f6) (w 0x173c57f86390031 0x274c36086910e46 0x1eec0d1832b0ec6 0x132c527843b0f86)))))) (q (q (q (q (q (w 0x211200cc3730586 0xe840d1cc090a3a 0xf7c4c2838d044e 0x664b785070032) (w 0x134467080cf14d9 0x270c4e989850d9a 0xf6c1ef83e307ce 0xcd4285843b0e9a)) (q (w 0x3bc45980191122 0xb0c079837301ea 0x240e889bd1276 0x40be896f01f6) (w 0x141c02e4019845a 0x148c13e88e900bb 0x1d541ef807082fb 0x224419a850b0876))) (q (q (w 0x3cc459852302fa 0x2400c893b0586 0x66116800101f6 0x2754038c1350145) (w 0x74400c817d92a2 0x6600088e901f6 0x31bc2fb84b30095 0xe54562422d8cf6)) (q (w 0x2f6211ac6570c0a 0x8de04a8c17096a 0x26f44da86b7004d 0x2614283820b03c2) (w 0x34406c81671122 0x3cc459850d12de 0x2407d8019035a 0x19ec65740278002)))) (q (q (q (w 0x144c0c089bd059a 0x311c264814d09ea 0x1c740d2875514ae 0xf6c11583e10d92) (w 0x3bc45980270452 0x6b416180f301ea 0x240e8850d099e 0x644c988e912de)) (q (w 0x2fa013c00101f6 0x5fa0d2cc170c92 0x8dc60b86370cfe 0x82e47485a30bb2) (w 0x25bc0b380f71309 0x3de0008027035a 0xfc21d832b02a9 0x157c0b3c3ef07b6))) (q (q (w 0x16440ca8a8f0086 0x10144cf820d0a82 0x44c9896f03a2 0x1adc00482c301f6) (w 0x8ac11381a28453 0x10ea0d1c985071a 0x65419a855f07b6 0x83444885410b22)) (q (w 0x1adc07b8229133e 0x25bc0e8820b136a 0x68c07780f50586 0x9c0d680f31166) (w 0x3ec00480191326 0x122428540278002 0x13d4283889101b2 0x1a2412782cc81ef))))) (q (q (q (q (w 0x26f433d852313ba 0x22cc07b820b004e 0x240d682c301e6 0x3ec00c899311d2) (w 0x3ec0e8817d0002 0x6a200cc00111d2 0x1aac35686450c0e 0x1a342f2828d072a)) (q (w 0x9e33d88e90d12 0x9c34485e50095 0x12d427340278cf6 0x21840c0867d095a) (w 0xb92025cc17034a 0x29044f88b750112 0xfac18986888113 0xf6c1d540fb8bca))) (q (q (w 0xc3464a417d832a 0x34418683268303 0x135c29c41a98032 0x641868104835b) (w 0x6465c8180820b 0x8a6366874a844f 0x10ec0a283e107be 0xe001897c8457)) (q (w 0x7440ff8c710301 0x2400381a90032 0x2608282270d6e 0x764001cad30005) (w 0x2400c8001071a 0x330418684948013 0x6a606c8894820b 0x2600481050031)))) (q (q (q (w 0x4160c680bf11c9 0x1aba0ecc2130785 0x252446d8227826a 0x19640e889d50026) (w 0x8ee4ee89a2846f 0x306a121c19b057d 0xd141ab831d054e 0x195424a424986aa)) (q (w 0x306a12ac90104a3 0x1abc12487f30632 0x1954083803711b6 0x125426b88170c82) (w 0x6741ef8a4c806f 0x101416b8036820f 0x9261ab87f2806f 0x125432086551112))) (q (q (w 0x1d8c066824284af 0xda066c7c30f76 0x292c2644037846e 0x262c27a819d0487) (w 0x283467d88cb01b2 0x19544be8afb04ae 0xe3412a866b0c82 0x33212bc2c30cb2)) (q (w 0xb84171819b0452 0x33616187c30eae 0xde11b803704ad 0x131434885cf106d) (w 0xc2c01b422989ea 0x95e2cc8ad0806f 0x1e6c45e425b8caa 0x2b2419588390202)))))))) (q (q (q (w 0x164c24d8947154a 0x135c333853b0b1a 0x34406c887f1736 0x251432a823711ee) (w 0x2b3a12fc94904b6 0xb0c08389470b1a 0x252412d89450caa 0xdc11b88f704be)) (q (w 0x24cc12d892e806f 0x99e1ed8a8a84bf 0x262a134c06b1649 0x24ca13cc5930b3e) (w 0xdc185825184a2 0x59201bc0371252 0x18f4083427d9896 0x124c51c410794a6))) (q (q (w 0x246a141c67b0d52 0x2f0448d428586a2 0x4ea144c655050f 0x135c56f413b87be) (w 0x195418582871236 0x343432a82851a1a 0x125211bc037046e 0x24445e58285860a)) (w 0x1fe201bc037046e 0x237461d855d0a06 0x2378bb2 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(1,1121523865060974664),(2,262463237744594295481530728452),(3,67),(4,92915846938689),(5,1148538865957093530),(6,911162558709718157057434591273),(8,139102718107836),(9,136904701313193),(10,119860593524869),(12,136350784110696),(13,119860593524871),(14,761147923739426837),(15,119860593524883),(16,9335097462319832473769),(18,74357830281905344559308966),(19,631425893744251071325409615992),(20,243223518949580806),(21,132505916866705),(22,22655684132725542061465039050495635202541246390292),(23,614091105383576552038525558904),(24,8458012414493703604840307800293382),(25,130868728892618215167950853),(26,102762605782353958121209876),(27,139104931872832),(30,9408843892471847182400),(33,8560320698774136848533),(35,1824000734870953990),(36,92918665248822),(37,626470506108633883748926300316),(39,1842008535169671189),(40,34894779011850233023436937081189076322049174372380),(42,9150400305008338599988),(43,8191327261156189618324),(44,1040433780048076967),(46,1148557004878659741),(50,101166412365959),(51,1139532215585505332),(54,9150589483137300160632),(55,981897982156013608),(56,76473708544981749732753528),(57,118759605018759),(59,76472601843932215364616232),(60,22952861790),(63,626470505813427430125217325218),(66,911162558709727164256689332265),(67,1040457421158785193),(68,8458012414493703636367154459328518),(69,132504104698025),(70,1139547059999326328),(71,136350046027831),(72,16712007873),(74,132505916792991),(76,1148550411634647206),(78,96718788228420168441004071),(79,119860593524790),(80,986375739434729606),(81,16644292728),(83,999896435800662158),(84,5030587292977151910263733504614520),(86,1139521219596624020),(89,5516966455386337729319392757530632),(90,9408979020254294016159),(91,631425893744300615323585077368),(92,76473118411300978417803400),(93,7305698876043176247431),(94,8892375604549394178212),(95,9335137994716478775460),(96,7121289990348245057695),(97,69288585408775268712773307288669798406),(98,76473007604735746594119842),(99,1085493417432424617),(100,13490094215),(101,9335119980315284979874),(102,464166252124776175647764857670213266718726),(103,132504641634473),(110,1004414879170551860),(113,6936791010669057171596),(117,98966516703367),(120,9408956492909637107832),(123,76473708671047347946823730),(124,3837346145833432154120),(125,9335097462319430082761),(130,9335083949867857633392),(131,257522056241835275241744793620),(132,16712081577),(133,138555176714409),(134,1085497268072390852),(135,12101532526851450544135),(136,98966650150964),(137,6896281735733605406964057800613894),(138,70126147164357731277897860),(142,74659729681887830950191268),(144,9335178533160573698264),(145,1387141674270367764),(146,136905372786904),(147,139101174407344),(148,188031254069318),(150,138553096519884),(151,138553096544457),(152,132506051117263),(153,9334921797192333467810),(154,9334921797191528104095),(155,17614319630945720442027993338986151940),(157,626454486181141358698677706825),(158,1148557008704356527),(159,3837377684776195489828),(160,56827072948295309181763465236034240518),(161,72846230123374959975014562),(162,4501446939737518915604),(163,89618654298212),(164,56826302738953897734586516),(165,121509860581523),(166,262470492037462823644113813510),(167,67103500285674912744685716),(172,139103657762844),(173,1139548160114786332),(174,881518488354874911593370779676),(175,841829452516177347846678298628),(176,1121497474365988916),(177,32039854962522750940889106),(178,1148524020670759074),(179,4462635252792955633463563339055124),(180,1787965339640938500),(181,2596462900193605457090606491222064),(182,9408979015306088562845),(185,77078356169958571205976184),(187,631425893117061760725328085149),(190,1040457419345928229),(191,1085469776657326242),(192,16712007849),(193,140202498261151),(194,8892402627796626956457),(195,13490266260),(196,14765719759),(197,16712007911),(200,101167217795220),(203,102266259734690),(208,74961001793487122862399608),(209,1139547055837872200),(210,9335137994716076122276),(211,132505648308393),(212,1144000075715223573),(214,16711925968),(217,9335097462319832539309),(219,76473302878739515617616004),(220,1026915284316102788),(221,1080990363064197185),(224,77077913191360984840945823),(225,1324083581899038726),(226,1324087980348203014),(227,1112516666678870180),(230,95668787273862),(231,574473697957081921931403395206),(233,61147084234341886817455780249299451932),(236,7121289990348446384287),(237,139103052849180),(239,76472970675221001380733096),(240,614091105457525645824515801208),(243,9408956492908831801464),(244,11363649248705133297709),(245,11400664334043095466032),(246,112163609419913),(247,24483404498134713598263300),(248,12886196288),(249,3726571098651033485332),(250,1044936280432255139),(251,52662524117584136298707127650616634771232055969821134377875193860),(252,69823915520285844989608071),(254,72844901903749110704627869),(255,1427420574925810778944395109358200172856016916),(259,126458468614348),(260,1085498365570318505),(261,626472622171580614908082118776),(262,11693429323925630546733348470212579114970477903878),(263,109414628179988),(264,9408979010358219489392),(265,869299742987010207),(268,9408924972659309617328),(269,122406174453919455710953476),(270,9408879935013365555335),(272,2596428236361126722893403149271088),(273,76472970675218802156044450),(274,792320313167227023218662678549),(275,9335088435326549827746),(276,7221164273383223972913916424822805),(277,2474634730840729328890195841531910),(278,5172640921553347552238305503600760),(279,42041866001033266186209301780845723768),(280,574465840824801733418398589092),(282,1148557008703971487),(283,42041886283446498903036612767164825768),(284,626464157218722869561510830228),(285,1139537164327420030),(286,1144036359599423560),(289,414360306131959828),(290,9335043396581027332258),(292,139104999710877),(293,76472970796818191319736488),(294,1724911646188912676),(296,16711614518),(298,136901547065384),(299,136905708331209),(300,16175055049),(301,16711999689),(302,9408978998259295518750),(303,16710697014),(305,139104395796637),(307,7268485589985714053128),(308,99136086640974748669255697),(316,136905372803172),(318,9408979014204631015586),(319,32039965665502439871258630),(321,1148557009710866622),(322,16712122549),(324,626472924624391926259083706420),(326,1139514621251829917),(336,139648580960311),(349,98967322140813),(350,96718751587136349269319728),(362,75566940541927565508903058),(364,191321265004572),(365,851279847053607069),(371,9408978994412817555618),(380,14905446628856040955950),(388,1387199398966370324),(393,1130533264413204676),(394,1333122667058069511),(396,7121289990347775271057),(398,7121271971551890391199),(402,626470506219363908129392132277),(404,136904701681880),(413,1139516821281816738),(414,1139514621721690274),(415,140204712624285),(428,3481969),(433,132504641650857),(434,5111763976437244051550882002862228),(437,14610298723676822274079),(440,9335137996365948010660),(442,140202699489415),(446,14093889002891697954875),(448,9408699767386824523935),(449,631425893449103167247044853919),(450,5132058769069541985837987443212450),(452,76473782548131927001776290),(454,14563606600),(455,69823140833611887920095368),(459,13490462889),(460,1085487370990846089),(464,139103120851101),(467,9335137994714465509540),(468,1085473625552068770),(469,1040457421158686884),(476,89464348029149190027550728),(480,9408924972108614082722),(485,1062977070777794597),(488,26374602851),(489,887298196832829572),(490,896305396087570564),(491,14631461010),(492,124804368744580),(503,112163609419908),(504,125359158239381),(512,113263121064070),(513,29233467235619820632305282683280144284232951414790),(520,74357719601440902302261449),(526,13134550210374361489413),(528,1085493417768173764),(529,72544293838901078717202601),(530,3416421),(541,306277763567206420),(543,15053020595190753755202),(547,139104060186781),(548,119860593524899),(564,139101979844796),(577,9335178522162974015650),(578,1860056472676327497),(580,20737392660),(584,869296994543542434),(586,16712122552),(593,626470506366937855769185632413),(601,9335137999664684048585),(609,1144046262788145326),(627,981897982156251301),(632,71939646596761015184359593),(640,139102919237789),(645,1387144422915194909),(661,1139543212245352635),(691,10920940892388331790341),(693,1071984270166769830),(695,125906229469331),(734,314468810018006635750791594012),(739,122105418945716624359235621),(746,1639371844329504812),(753,72846562326915467196104877),(761,1648379043718479918),(772,1080995317645164718),(773,136904701575369),(774,1144045712428351662),(817,15975173135897138167840),(822,136905708339381),(854,140203706269886),(855,1884318),(863,3481897),(864,1769950938648330244),(865,1787965337157812228),(867,1769972931565568044),(868,1823994134176776196),(870,1842008532686258180),(874,128452426897000134244352014),(891,8892393620597372231855),(895,101709120962600),(899,8560158541697680457863),(906,3318049),(920,1148555905367113890),(921,3547433),(923,1783483730447679532),(933,27381235811),(935,257522055762161382530610438152),(936,160950945671151468505186172948),(939,3547445),(940,2548009),(944,3449175),(945,3547447),(960,3547457),(975,3481929),(980,14610298737421724516418),(984,3219821),(990,2793793),(992,3984965149814021496868),(996,3449161),(997,1148557009711120606),(1001,14496727049),(1009,1026940575633997924),(1011,3481957),(1012,900800198816596040),(1013,864771401797632064),(1014,138548264091780),(1015,1144034165945630846),(1017,139104999669917),(1018,136904701575352),(1030,126453636186244),(1033,124524082295756912652320816),(1036,15200626079025269907526),(1037,810728206269186100),(1040,227057339220018),(1042,881506399244266231986032812052),(1046,972878686729945221),(1051,107598382910851808959569961),(1052,126034354072493372836585513),(1053,132506654941319),(1054,1134992872366907445),(1055,1026930674324283433),(1056,51177427936563469212387987541813526534),(1057,3137845),(1058,1117012568181407864),(1065,1148557009174192318),(1066,132506520723589),(1072,5132046386041928847735396098187420),(1094,626473226339342495603443867796),(1099,132506051084433),(1105,990910679237648543),(1106,711649014467035166),(1116,1139543210634780829),(1120,8892371076208741654664),(1124,13490389161),(1125,9335178533160573698252),(1126,1148557009711145167),(1132,32946918338680239438708780),(1141,70126110225834137407889544),(1143,1035953266741813289),(1162,1148557009375502556),(1184,71637415128356456089854150),(1203,9408924974860010840240),(1206,77078356160941473930887326),(1210,1144039663100477509),(1212,139642339319839),(1249,3383639),(1251,3383607),(1253,1135012667871715449),(1254,11363649245956354228265),(1255,140203706269907),(1257,3383679),(1258,101712879157288),(1260,626472924403049034315885772984),(1261,101716972797992),(1262,140204712886460),(1268,101716973256744),(1272,3416405),(1273,101709120978984),(1275,14130782456952109105200),(1277,119309897105472),(1281,140204713017532),(1283,115457138711704185023766583),(1287,9408911461862038323398),(1288,833252796777431070),(1291,16175038665),(1293,1387138925356941332),(1295,1139543212245614780),(1296,262470492037476332793191841836),(1299,9408924974860010389679),(1302,1035937876733272169),(1303,16107044895),(1304,4722911448664683872276),(1308,1148557009710989502),(1312,3416373),(1313,101716167950390),(1315,1139543210634739869),(1316,2793781),(1318,306273915075067924),(1319,306275014788022292),(1321,3837377684774584614932),(1322,2596428234244067602451461721817108),(1323,3514709),(1326,1044936279962443912),(1327,139100838273117),(1328,8855464075059792781364),(1329,1080989263015518262),(1331,9371972920119112179817),(1332,70376864907284),(1335,17114800312),(1336,139102718132381),(1337,140202229760159),(1338,8523301086745796616327),(1342,1139516820946288797),(1343,118760745894033),(1344,136901613240372),(1345,11437553318590417354790),(1346,279804976653788186214161260582),(1347,8412616104406569263134),(1349,3837337142482669436936),(1350,9335097462319832735940),(1351,9335097462319832735908),(1352,1396149973036736550),(1354,9371945894126522982542),(1355,12544848947193273139292),(1356,7221164283057729943153543209590852),(1359,11437553318590417379366),(1360,186923151171613),(1361,107598124629397786098835497),(1363,1085498367650955437),(1364,108310486261780),(1366,186923755470921),(1370,1044961022798503973),(1373,89464680070542517336350758),(1374,1139511872942645421),(1375,3837251568591855321096),(1377,14093889002891697963059),(1378,1148557009711120574),(1380,76473413554722349822222484),(1382,110513268007060),(1383,16712122600),(1384,136905708339401),(1385,136904768807128),(1387,3137893),(1389,1080989268317249641),(1391,76473745600617077198487733),(1392,1026930674324283446),(1393,11363487112520941248532),(1394,1121523316177813670),(1395,14905541226988472623148),(1396,186923755315220),(1401,1148555360443285663),(1404,122060287901789),(1405,139102718107849),(1407,3984965149814424109076),(1409,12544812889798481444884),(1410,132506051084495),(1416,1148557009375518910),(1419,3837377681476855341064),(1420,1139548160853319868),(1428,1085498367650898096),(1429,9408911461862038323366),(1430,99135754491495030840434705),(1431,1080989263015518249),(1432,16107421808),(1434,1085498367650947248),(1436,76473450493247044613284016),(1437,9150233644881339097129),(1439,1135039062794510441),(1441,887308094182588581),(1445,4722911454162846089248),(1446,77078097884006443725979810),(1447,1144046255405473857),(1448,1135039056150732865),(1449,1080973869852729385),(1450,2064415),(1451,2064542),(1459,8412616116501197168692),(1460,1135032463845695593),(1462,584377824689863841435209760933),(1463,68916889132195395157598356),(1466,27984953364),(1469,1535760461839237140),(1470,9150454357554480742416),(1471,9335178530949804883988),(1477,139102986404027),(1479,981897982156210240),(1482,71335183677961894706446504),(1483,123315119627687931564097602),(1489,1603340298196131876),(1494,1121528811252785216),(1495,13134550210374026240036),(1496,9335043396581295685780),(1499,1720445434923409502),(1502,27716837426),(1504,76473671809121789301661864),(1505,9335178523264364986522),(1511,1603340298196131908),(1516,9335183041156771053688),(1520,1139543211641315501),(1522,9408979023553701380196),(1527,1148550411634647238),(1529,103366442524835),(1531,1080983771162443888),(1534,140204444549336),(1536,999917878425141407),(1537,70376865103892),(1540,118761148981407),(1541,125733008178428533008769079),(1542,986375739904491654),(1543,1842008535035191302),(1547,1139548160853319900),(1554,8855464068462723014696),(1558,562167740377468726448104565212956546547756),(1559,8892375604550803300525),(1560,8855193826645483528232),(1562,229254953140297),(1563,1062977070912282788),(1564,1121531563320582328),(1566,1148557009912316094),(1568,1085497268139270320),(1572,9335133490564880900244),(1573,1148557008569901229),(1578,14698610843),(1579,9408884439714182586569),(1580,16711925980),(1581,1080990362527146057),(1588,132506051117201),(1590,1031427680908943508),(1591,1148555360108077278),(1597,9371702663459204046949),(1601,1148557009911931039),(1603,1031430430090764457),(1607,1085464276951482504),(1611,136904768561336),(1615,9335137994715271078064),(1617,111225898279992691584786471),(1621,314468810017930061361778638892),(1624,9335178533160036696237),(1625,1116979029250982008),(1626,19948973304261589440970756),(1632,16712130686),(1633,262470492037476332790507159556),(1640,188025011822665),(1642,864795044384989340),(1643,2435204420304856203268),(1645,1135012667871666289),(1648,67798375982450341819159346552366448702),(1652,113263121064073),(1655,89464348029142593159110664),(1666,1139536064882180124),(1673,71335183677961894102401192),(1677,1139532215181967388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41e0ce83df020d 0x532143c4fd00dd 0x1f9c412428f879a 0xa463e187bf0eae) (w 0x2b42149c75705c9 0x31545e1429b8b4a 0xf7c57f429d8a3a 0x15aa151c98d053f)) (q (w 0x17840b242a78bf2 0xac62a584ca855b 0xdc2b9830b0cd1 0x19642bf89d4856b) (w 0xae64a285730cd2 0x16144a78bad046d 0x15044a2857303a2 0x251c334865913aa))) (q (q (w 0x15cc33384d30572 0xad44a482b5006e 0xdc2b98090846f 0x24633986a4806f) (w 0x8dc32a80371291 0x8de2fc8634806f 0x24ec15ac1a3011d 0x4c215fc0010573)) (q (w 0xe1433e8845091e 0xd5c45c85070d1a 0xafc08380d91122 0x248c00c890911d2) (w 0x18b2098c00105fe 0x2540d042c58bf2 0x84c04741a19166 0x111c31485e1078a)))) (q (q (q (w 0x364448835711d2 0x4c42ca8985020e 0xbfc49180191212 0x4c601b80011276) (w 0x34406c8c491121 0x6448482bf020e 0x150c00082ff1246 0xdc000899f0262)) (q (w 0x11b427588448263 0x181419d8a0313ba 0x59451c88530506 0x11a20b2c8e91896) (w 0x1145a183ef06aa 0x17642c5855b0aba 0x14840b840458a82 0x65c42283c504de))) (q (q (w 0x179c33e867f0426 0x141c223868d0bca 0x2f620b8c8e906ae 0x1a4434684750bca) (w 0x132c27a84f7029a 0x3d407780cd0992 0x22cc0b8889101b2 0x248c4c9893b01e6)) (q (w 0x58c0a0414d85fe 0x3d426484f701de 0x1d343aa89c314ae 0x534195843b05c2) (w 0x68c0b8889101b2 0x26f407988b30283 0x1c098899302ca 0xb0c00c8909133e))))) (q (q (q (q (w 0x449d82ff1246 0x9244484131806e 0x24240d1810701b2 0x3cc45986410032) (w 0x24ec17f89230262 0x264a0a6c0370002 0x2424003814d0282 0x26f407988b30032)) (q (w 0xb0c4cf81310cae 0x449d82ff1246 0xc8c1d44131806e 0x141c1e18ac902a2) (w 0x364448835714fa 0x248c15f810701a2 0x242447485430446 0x4c401b80010032))) (q (q (w 0x128427a82668283 0x21b4122856100d6 0xc6413685e7047e 0x23a41e183c903b2) (w 0x13dc0778162829b 0x1e7c52b84170992 0xb8421d87530eaa 0x224403584a101b2)) (q (w 0xd141ab831d16fa 0x22cc0a6832b06aa 0x264c47480f30586 0x24ec00080191212) (w 0x150416b8045136a 0x101400080191326 0x2af40ec80a2829b 0x5344918351024e)))) (q (q (q (w 0x23a400381410572 0x4c401b8001133e 0x4c6135856a824f 0x5062ad81b70abd) (w 0x18ba0a6c0370571 0xf042fb8b11055a 0x264c02289b482cb 0xc1c4ea857f0b0a)) (q (w 0x15fc4c94171880a 0x6de2028909008a 0x24ec0db8135011d 0xdc16b817111d2) (w 0x16140388908836f 0x23a40b881b7136a 0x49c0a682d7006e 0x157a038c037133e))) (q (q (w 0xfba0b8c3ed036a 0x88e0da81b788d2 0x16144c983251369 0x92620285730afe) (w 0x23a412481331211 0x248c0a682ff06a2 0x49c01b899f00e2 0x15f4283887880e3)) (q (w 0xdfc002414d9a0a 0x75c0cd80ef1522 0x1bc6048a10800b 0x8cc00284d509fa) (w 0x1d8c3ab8a1b05c2 0x53406c84c90f86 0x19fc27a868b0bbe 0xaa41d482450622)))))) (q (q (q (q (q (w 0x3102002c0f30586 0x22a40a6c2130bc2 0x15f40a68a1083af 0x142b983c503ae) (w 0x12ac31b400581e6 0x19f41d483eb09ce 0x14ac0a6c55d0ab6 0x142a085d91632)) (q (w 0x302422440058ae6 0x135450b850309fa 0x1c07980051132 0x27c2ec82c4800b) (w 0x12e428184fd1262 0x144f9857d142e 0x11441f40058ae6 0xb5c00281d791fa))) (q (q (w 0x2ca2002c12700e2 0x1a1c62042138ae6 0x15cc00283bd142e 0x49c03882d703ae) (w 0x24c407988a8800b 0x23d2124c1d90467 0x764133c89b01e6 0x14ac124857d04df)) (q (w 0x235a124c2b30752 0x64c45d857d06e2 0xf220c6c573031a 0x1c40c680050492) (w 0x17ec1094005824e 0x141a2833b0752 0xb5c09381d7031a 0x2cbc612400580e2)))) (q (q (q (w 0x19f427e868c8427 0x22c457d8c0917ee 0x92649c80f309aa 0x21e2154cb5311f9) (w 0xc406880d9015a 0x23d407782c301ea 0x1acc2c1865f1052 0x84c2a180070492)) (q (w 0x49c03880050552 0x21e42c1888e815b 0x504011815e8493 0xf6c52b80f501de) (w 0xb0c170843b0eaa 0x15042a182d71272 0x1d5c184855e8047 0x197c534883307b6))) (q (q (w 0x92406c80230d66 0x1504056832b06ae 0x15cc00380050426 0x24ba002c071024e) (w 0x4d4011c8a701e6 0x14183839711a6 0x29742488200800b 0x14ac324814c815b)) (q (w 0x31020a6c5d91632 0x17640a683450752 0x24044778583133a 0x89a0afc8db0ae6) (w 0x25f40af8201860e 0x1c4093800511b6 0x59463d8996800b 0x15cc0eb818d029a))))) (q (q (q (q (w 0x24342c189b882bf 0x22ec2c1814683af 0x541e98140828f 0xa0c275801b003e) (w 0x11b40a3827d1472 0x75c32b89dd1406 0x57c10985430a82 0x17644cb415f8ae6)) (q (w 0x24342fd857d0c5e 0x6341d481650676 0x214a0b2c3450ae6 0x51c13e833b0c0a) (w 0x59410981d70a86 0xc1c173414782be 0x57c1cb898882bf 0x234c0418a5c82cb))) (q (q (w 0x89e302856883af 0x51c18381d702c9 0x289a0a3c2d70ae6 0x2c641a2833b0752) (w 0x23bc2c1899d0bb2 0x59633d88db0ae6 0x236c0b2815f1201 0x49c00281471346)) (q (w 0x15f448c400580e2 0x23ca0a3c2ff0dfe 0x77c0afc9190afa 0x88c48b4147828e) (w 0x17640a6855d0ab6 0x15cc0c681470a82 0x51e0028071024e 0x596490858311e5)))) (q (q (q (w 0x6cc17f81d91661 0x160c13741d98a82 0x15cc0d982ff03b2 0xbfc5f982130a82) (w 0x1c4093814702ca 0x17ec3174147800a 0xcec0ecc5d90752 0xd4445f815f02ca)) (q (w 0x49c2b98147068a 0x7d20a3c00500e2 0xe5c48b415f860e 0x5944ed813282cb) (w 0xc1c0eb416583a2 0x77c002816483bf 0x51e0938573028e 0x23bc2c1814d1339))) (q (q (w 0x24020b2c8db0ae6 0xbfc1a881650266 0x51c46d897d1236 0x160028071024e) (w 0x15742ad83510445 0x23fc2a085d9008a 0x1162b98a2d120e 0x17640d881b70ab5)) (q (w 0x2cc2099c541017e 0x4d64728307026a 0x16042bd80450116 0x1002045c4050b0e) (w 0x18d427884870e0e 0xadc0af833b0bf6 0x4d41a2835500b2 0x4d446d8200826b))))))) (q (q (q (q (q (q (w 0x16042bd80450116 0x15cc00284050b0e 0x2672002c071024e 0xeaa022c9010b06) (w 0x2b2038c3ed0362 0x5344d2408b80b2 0x237c2be8583131a 0xe5c48140ad8ae6)) (q (w 0xdc4d48001015a 0x22a056c00512fe 0x2692045c3070106 0x15f42c1898d03b2) (w 0xd1419d808b1206 0x237c4bf80ad06aa 0x26a400085731332 0x4ca045c037000a))) (q (q (w 0x240c4d2898d026a 0x10142c385810af6 0x266400085730116 0x1601b80051352) (w 0x2c6427a8649152d 0x2092045c5d9143e 0x27c421284c914be 0x12e464f40ad9482)) (q (w 0x7440c688e4824f 0x6c3f441338b06 0x29a209ac01f002a 0x23920a3ca310a96) (w 0x5362ba88db18de 0x41a0afc1271311 0x148460041658afe 0x2ab427a8a98831b)))) (q (q (q (w 0x6de1ef89f1084a 0x18bc33e85f9171d 0x91c11f84691632 0x15042ae8d130ab6) (w 0x251c4a789490bb2 0x15cc0e8857d0b06 0x51e0a3800083b3 0x23dc4a289fb034d)) (q (w 0xdc4a8800103b2 0x3cc00e41df800a 0x29a40be8a30803b 0x251c4a4801d02fb) (w 0x77c4a785750d66 0x40ec88f71222 0x24a4002803712a2 0xfec153401d800a))) (q (q (w 0x2dd42a582e483bf 0x7d63e687c70eae 0x117c23384a310c1 0x2fc2ad81b107de) (w 0x251c4a485d90a82 0x10142c0857b129e 0x76447b8573118e 0x12cc01e81f08403)) (q (w 0x19ec2b98c6f0bee 0x8044a2801d12aa 0x1401b89510002 0x89a01ec0051292) (w 0x7c632b819700b2 0x2e3c111c3eb1519 0x7c416986510982 0x1c43f5802118ae))))) (q (q (q (q (w 0x252410e86570a82 0xf44a78575128e 0x251400e89550cf6 0x231c0ec88f70402) (w 0x144a880010ae6 0xfc41c7401d806e 0x29d42b58625048a 0x3843f583fd0396)) (q (w 0x20c460814901d2 0xf647b88c713b6 0xf2074c4ab046d 0x15cc2be89490a86) (w 0x42bd8945003a 0xf6002803712a2 0xcf42fd82a50411 0x23dc00e88c7007a))) (q (q (w 0x25242bd89450afa 0x1401b89510002 0x17ec255862c807b 0x14ac33e8197171e) (w 0x7662ec88c71632 0x18b4317841b0261 0xfac0ec833d0bf6 0x25242a081b30ab6)) (q (w 0x15cc4638587128a 0x15044a441318bb2 0x4c447b81af0aba 0x15cc01e89470bb2) (w 0xdc00289510002 0x276c062403d803a 0x251c4a288f7118e 0x253c2c185750b02)))) (q (q (q (w 0x2544000801d007a 0x2502002c037000a 0x1f1c31b84d107e6 0xcd43a880ad0502) (w 0x145c0ba837901b2 0x98c25c88b31122 0x2b4c49181a3033a 0x3c200ec005071a)) (q (w 0x17dc34684eb0966 0x96c4de867b18de 0x18da00ec01d006f 0x134414083f31282) (w 0x36419a81f50ea2 0x224428b817506f2 0x68c25c82631166 0x96c491819d071a))) (q (q (w 0x7601b801d000a 0xde2fb85f90fdd 0x346c264833516f5 0xe34569403d89ea) (w 0x7600e80ad930a 0x3c62c985951309 0x74098c25b1325 0x8b4051401d81e2)) (q (w 0x2bc0408c8e8367 0xa0414b80e910da 0xde406c81750ea2 0x20ec459889119aa) (w 0x3c41cd81a304c6 0x6cc4de89230656 0x1412d8923033a 0x2b400e813101e2)))))) (q (q (q (q (q (w 0x17e4208401d81e2 0x2b6135862e8103 0x24ca057c4d312f9 0x67412180f18586) (w 0x4c406c815a8263 0x19044c5868d09ea 0x744be85ab159e 0x2b2098c01d1236)) (q (w 0x13d455040ad84ee 0x98c52b8a171112 0x24cc16182df0eaa 0x744be898b033a) (w 0x19a098c1310656 0x246a0d9ca171812 0x744cf801d0262 0x190c5ca8b18803b))) (q (q (w 0x2b3c2cf85d90c82 0x7600e81318b3e 0x766689823f0ab9 0xa1a00ec01d0571) (w 0x226c50b8c0915f6 0x23f426988f501e6 0x1f0200ec01d1212 0xe020fac57f033a)) (q (w 0x13d40fa42018726 0x19ec501868d0b9e 0x199c320815a83eb 0x41c06c84d715a6) (w 0x189c29d421d8afe 0x164c26b81590d22 0x15fc08380d9043a 0x2ff456989a2843b)))) (q (q (q (w 0x1d5c07882de844f 0x1a242e788370ff6 0x2b4c33381590c82 0xf7c06c819d09ae) (w 0xe62078c57f020e 0x14ec29a81010a3a 0x135c49980f31156 0xcac078859302b2)) (q (w 0x41c06880d9043a 0x262a078c01d0afe 0x3c426b827915a6 0x41e2c9818a81e3) (w 0x3c609880f11236 0x3c607881071201 0xb642f983730d49 0x204431c89bd02ba))) (q (q (w 0x2a8c55682350fb6 0x1f9c52b88b3181e 0x1d4c3aa80f3021e 0xb7c129879b108e) (w 0x25bc195828d1072 0xf7c0ce857f11d2 0x140b280d91122 0x3cc0d041078586)) (q (w 0x24ec0838a4702a2 0x224428380d10c1e 0x41e4cf816501b2 0x1574087c58b133d) (w 0x1f0c3ab82e5032a 0x224406c83350992 0x287c32484f50a0e 0x264c2ec80051632))))) (q (q (q (q (w 0x2b8c4204131820e 0x19240878d1282b3 0x1764283835f182e 0x242409881071326) (w 0x43e00e80f11246 0x267c0aec58b186d 0x1a145bf81950317 0x4c408389930bb2)) (q (w 0xd84123818a8343 0xe6c0d08c170cfe 0x41c4c985d9000a 0x248c44880d90262) (w 0x740788909021e 0x3c612d8988803b 0x7c00d825b0fd1 0x96c4bd4107802a))) (q (q (w 0x4c612d8982821f 0x173c2a885791339 0x90c31e89a31406 0x13243df87e7033a) (w 0x1f0c19582928317 0x62e0ce84c90316 0x15e450185cf0521 0xcac19a888f112a)) (q (w 0x1f0c3ab819d05ca 0x17464180228343 0x195412b88d31312 0x2bea10ec9a30047) (w 0x19ec465897d015e 0x8e0118507043a 0xb0c503884305c5 0x14d449786710a1a)))) (q (q (q (w 0x1adc0ce838d0242 0x195412b898312f6 0x8e0118507000a 0x2bec0c4867d040d) (w 0x25f4057821d8242 0x8e00e80230a0e 0x134430d80ed03dd 0x14342f588a7009a)) (q (w 0x2b145798abb03ca 0x270c35f8359187a 0x173c3a687530906 0x1a2417283e719aa) (w 0xcd401e84cb0d1a 0x15e40ce81a10cf6 0x25ec4c488850532 0x95c46989571306))) (q (q (w 0x136002839b0caa 0x22aa076c6091589 0x19ec079848315e6 0x330446d89a31266) (w 0x62c27a823b19aa 0x262c002804d0736 0x1474083404d809a 0x62429a853b096e)) (q (w 0x5e41c688a710c6 0xcd452a803d02ea 0x25ec44286b7033a 0xf632a82571306) (w 0x1d5c17283351111 0x41e0ce84c90f86 0x5e429d84bb10cd 0x25f4057833514aa)))))))) (q (q (q (q (q (q (q (w 0x1adc08384f51112 0xf44c58005133a 0x1400e8023009a 0x3c433d81208047) (w 0x2bec465403d8a0e 0x141c4be89a30cf6 0xf61c6801d007a 0x1434161824d140d)) (q (w 0x14d449786710656 0x67435b81211592 0x195412b810f0262 0x25f2026c50701a2) (w 0xf40268507043a 0x8c1c68005003a 0x221412d8888807b 0x8e01180d9007a))) (q (q (w 0xf647e825b1201 0x2b5c5d140238046 0x1d64548404d976e 0x2be1b781bf1576) (w 0x2a14520877b0139 0x3d436482f905be 0x2bc161819d0532 0x3c63978314813b)) (q (w 0x20e4083c77b075d 0x1b2421f82f907c6 0x1c06a80db181e 0xa641b980af01ea) (w 0xf2c5bf410f8af2 0x3ee07d85e508ce 0x89a065c67f0195 0x16344be41318b4a)))) (q (q (q (w 0xe34098898917fa 0x142434441318046 0xcd40ad41758bca 0x62e32080050656) (w 0x227c0c6829d013d 0xebc1b3897906e6 0x1a4c00280890ef6 0x68607a89328113)) (q (w 0x50401c80410201 0xb1c21d83db038e 0xa6435b81a10112 0x3ec3228643133a) (w 0x2b4c0c580050c82 0x150c00385a50cce 0x19c43f988848073 0xebc503832b066a))) (q (q (w 0x3bc018877b108e 0x141b982c301ea 0xc419a81068083 0xe8407780f5110a) (w 0xb0c1b980410a1a 0x260c14c86b7125e 0x14003838d0072 0x7401181310a86)) (q (w 0x302414e806e8073 0x3ec47a80f31136 0x134c14d86410c8a 0x8c01c88fd0b4a) (w 0x107c53888888073 0x2b4c080807d0282 0x3442d286670c86 0xe34194897d01b2))))) (q (q (q (q (w 0x2362011c0230072 0xe6042861908a2 0x77404d80b10769 0x271c35f86d50ef2) (w 0x17bc0df8a9f0ebe 0x1b2436182f90dd2 0x246a020c3730532 0x8e011891704b6)) (q (w 0x2644037c4d70651 0xca4090407d82ca 0x36444784d70a0e 0x26e433d807d010b) (w 0x594037899680fb 0x1e6c13488708113 0xcac3f78839096e 0x2b244cb89750cfa))) (q (q (w 0x62419481210a76 0x36444a84d70a0e 0x1614202808901a2 0x320c119408980fa) (w 0x120a04dc8d700ba 0x295c26484f51906 0x142c454875515e6 0x221c49882c301e6)) (q (w 0x195400288d70136 0x26e03781650cf6 0x118c058c4d70a75 0x19ec28386891196) (w 0x1cbc3e981e4820f 0xf7c0fa832b1072 0x41c44384d7033a 0x26c03780d901a2)))) (q (q (q (w 0x1403e82990b0a 0x32c348407d8112 0x268a044c28d0d1a 0x135c5fe409b80fa) (w 0xf5c16a40cb8b6e 0x25b42ab851b003e 0x135c5fe81830312 0xd2c28386890ca6)) (q (w 0x41e33d81750fe6 0x14202839b0196 0x3b614180ec8197 0x120c28584f50911) (w 0x24cc44488db0586 0x194c33d800501da 0x3b464186ae81db 0x32c44440ed8196))) (q (q (w 0x1f404d80ed01b2 0x174641826680fb 0xb0c0f9409b9176 0x135c19488f511fe) (w 0x1404d8879066a 0x26e03e890d1202 0x135c28381070241 0x19ec04d80d910f2)) (q (w 0x141cd807d121a 0xd64571803880fb 0xa643e187bf0eae 0x44195822a8073) (w 0x19f407a87e301de 0x24c409082c30ce2 0x135c00383290312 0x142a04dc1650a0e)))))) (q (q (q (q (q (w 0x24c4161837303d6 0x264419a82990d6e 0x1f404d806f110e 0xd204dc00502ca) (w 0xe6289850f0072 0x132a065c1651315 0x295c268800d080e 0x1d4c3aa89c306b2)) (q (w 0xcac2e781590e9a 0x1614002815b0d12 0x211a006c99912be 0x19c42658a070186) (w 0x3bc00685ed019a 0xb0c1b9825302d6 0x266446d89330112 0x161414c86b70342))) (q (q (w 0x14d424d850d133a 0x32c26b80b1000e 0x594002812b0a0e 0x24cc161850a801b) (w 0xdcc0f540cb9112 0x222449980cb066a 0x344ce82990d6e 0x3603e80050136)) (q (w 0x174c2e8836b19c1 0x20dc60786c30052 0x274c3f380f109a2 0x1eec3df89f11386) (w 0x2741ef819d0b0a 0xa606a800701b6 0xfd424e84851031 0x20e419582288137)))) (q (q (q (w 0x328c0e240cb884a 0x1344364840b0e52 0x20540788abb03ca 0x2ab4065872f0f8e) (w 0x35406d809d0052 0x1adc14c8585000e 0xa61ef819d000a 0x20e4435879b1659)) (q (w 0x126c5fb832b096e 0xf7c05881891592 0x223c4c8867d0a0e 0xca406c80d1010a) (w 0x21626b8ad30ae6 0x1adc0ce804d0051 0x27dc503404d800a 0xcac026893106e6))) (q (q (w 0x14d456486710a1a 0xa6406885070242 0x43a04ec0050d6e 0x21f404d80290a1e) (w 0x1adc04e888b110e 0x2b4c1948573010a 0x36403e800509ae 0x19c43444029801a)) (q (w 0x8843bc85cf1042 0x1d2c12982f9075e 0x1b2404482c306e6 0x236c4c58933181e) (w 0x126c28681a1009a 0x36c28380b10a6a 0x266426b800701aa 0x161400286b70532))))) (q (q (q (q (w 0x364014899d1112 0x23fa006c07d001a 0xca447a857303fe 0x1adc47c84d715a6) (w 0x1403e800d120e 0x7da014c00d1202 0x3cc338850d01ea 0x48429a85730586)) (q (w 0x141c569832911ea 0x241c35b88f909ae 0x21e406a80db000a 0x34014890101b2) (w 0x17b4409400d80fa 0x103a014c49d090a 0xa2c17c404d893e 0x2162a18b0280fb))) (q (q (w 0x29cc3e5848b00cd 0x135c3298523016a 0x2c61ba8400813b 0x44205ac06f1231) (w 0x150c5378a81013a 0x2464037891a813b 0x740068927013a 0x12bc033406f8046)) (q (w 0x4406e85350a72 0xdcc44e83af0656 0x216426b890f01e6 0x1efc3c0879f04d2) (w 0x16141ef80850f86 0x4600286b70532 0x2d2033c5070111 0x3447989210022)))) (q (q (q (w 0x335c39985668023 0x2c5c20c827f0f46 0x140c06e408587be 0x27626b853b035a) (w 0x3d408080630109 0x227404e849b01a2 0x247426b890f01e6 0xa642c280291226)) (q (w 0x2d400289210d6e 0x246c00688f30022 0x74011800d00de 0xe2008c2b9001b) (w 0x2242011c0050d6e 0x248c1958335067e 0xe600689bd000a 0x147c28d80f3013d))) (q (q (w 0x5d4013813d1166 0x19ec474850700ba 0x1aac14181e680df 0x1a2466a85e50906) (w 0x21633d88e913ba 0x194428f8603139d 0x13f428182c1108a 0x1504037808501ee)) (q (w 0x5944c9839b0cae 0x4400289231212 0x267c00689bd0cf6 0x2cb40bd406f801a) (w 0x1c541ee849f076a 0xbe465587810f3e 0x17bc34d87c30f7e 0x145c2878023006a))))))) (q (q (q (q (q (q (w 0xccc19a86b70052 0xa642c28165065a 0x19cc6054023800a 0x33426580350186) (w 0x24ec16180f501de 0x59419a86b70052 0x1bc01182990b0a 0x744da80050022)) (q (w 0x26a44b789231212 0x7ac1704023801a 0x24ec01ac2c306e6 0x248c03786b70046) (w 0x26d448480050532 0x102011c01d001a 0x161401480f301ea 0xe449d86b70532))) (q (q (w 0x144b789a905ba 0x744da89090022 0x248c01180d501b6 0x148c0474039801a) (w 0x2244474893b02da 0x26f4491802301b2 0x106006899f001a 0x10640e9849f19c1)) (q (w 0xd6403184c7082a 0x30c4e989f10f92 0x1df43bf80ff181e 0xebc07a87790ef6) (w 0x24ec18782c306e6 0x3444b789a90736 0x1614014803901aa 0x744da86b70532)))) (q (q (q (w 0x1402089090022 0x34491802301b2 0xe62d080bc8023 0x412020c59503bd) (w 0x165404040638326 0x5e00b80a080df 0x69a040c3010189 0x2fcc0a4409d89aa)) (q (w 0x2d61e781628143 0x276205ec3630845 0x13540d940c58b3e 0x3761e78ce08197) (w 0xe0a054c4430151 0xf3406140ed8a46 0x30618380c08187 0x2a206ecbb701b9))) (q (q (w 0xc1453740a981ce 0x3fe32a828481e3 0x32080c30504a9 0x190c062410581fe) (w 0xe4c1c440c59872 0x41407889a2820f 0x141c12540f1801a 0xc1464b410586ba)) (q (w 0x147427e8530821f 0x342d5810e8223 0x1364144866a8263 0xeba09ec2d7060a) (w 0xa6435b84c90f7a 0x190409084f5133a 0x134c09e84950656 0x4f6002830506e6))))) (q (q (q (q (w 0x4c409e85a5021d 0x34078825f04b6 0x3407f897c821f 0x94201ec03d021e) (w 0x330a07fc2d71502 0x4da087c49f00d2 0x2a0c20e8a53037e 0x4c631d86390cea)) (q (w 0x155431e81d51505 0x1b3421f8451053e 0xf7c55f840f00d2 0x1e7c3e187630afe) (w 0x133c57487bf0fce 0x4f62878513026f 0x50632a85930cd9 0x20340bc807310cd))) (q (q (w 0x6e417780e11112 0x41400283ad105a 0x12f459c802a80e7 0x41635288670bd6) (w 0x414286889710cd 0x4c40398281052e 0x1f9c07780f5179e 0x1efc3c0876313a6)) (q (w 0xf7c57487c30f76 0xd6c195800506e6 0x2f04337857304f2 0xc1424a84d70c8e) (w 0x1ce07f8141000e 0x101403983050189 0x19542db866e80e7 0x1014182849509ae)))) (q (q (q (w 0x163433640c580e6 0x132a082c0c50caa 0x274c4f88ac30186 0x1de43bd80f501de) (w 0x1adc0148999075e 0x132a0a0c373133a 0x3bc07a8999051e 0x6ec1d7877b13e2)) (q (w 0xdcc0a0850f0a26 0x50414c899c8283 0x19bc56f85730656 0x314082830509ae) (w 0x40400280ff00e6 0xf600680f1007a 0x15cc2d8897f0011 0xc415882e280e7))) (q (q (w 0x1f343e3875713e2 0x1cc1c68002818b 0xa8a001c03d000a 0x169c00485bf0b86) (w 0xf400181810ae6 0x302403b4003800a 0x1b628e806c807b 0x17f410c81c10d59)) (q (w 0x31403c88ea80e7 0xb407a80ef030e 0x25bc202808309aa 0x26a401180190ae6) (w 0x142a189230586 0x54a016c0031276 0x31a408d80e50126 0x1b442285e103c2)))))) (q (q (q (q (q (w 0x2544488a470d22 0x10ec4da832b066a 0xb44c283df0aee 0x3dc4d480230032) (w 0x248c49d82c3000a 0x31bc4da402d8006 0x68c2918577133e 0x6401689bd0cf6)) (q (w 0xb600189a90046 0x10a42b5848d0985 0xff40e580610176 0xa5414586c680c3) (w 0xcd40a280350cea 0xf440308cb31122 0x26a42c487fd030e 0x1adc161857303a2))) (q (q (w 0x20c20289bd136a 0x82c00c899f09aa 0xb0c07b802d1326 0x26a449180050046) (w 0x59a030c0031276 0x15041d58a8f0086 0xf7428785bc80ef 0x6545278243041a)) (q (w 0xb0c0e8812b00ee 0x1de00280f501de 0x19cc33a84851441 0x1d341ee82950516) (w 0x142c21d80350456 0x267c03b8891066a 0x3bc03080f5130a 0x15cc4b789bd0d6e)))) (q (q (q (w 0x82c4da89a90032 0x1407b802d1326 0x8c491893b0586 0x195c04240238006) (w 0x264c0118027133e 0x24ec16180f7005a 0xc002839b1246 0xd8c10780ce8047)) (q (w 0xc01180a2804f 0xf6c189868e8047 0xc49d402d89ea 0xc20282b5006b) (w 0x1f9c0988a0680c3 0x1eec3df876313a6 0xf7c574857f0f86 0x2e454781ec80ef))) (q (q (w 0x1e62a081af010e 0x11a431685fb0679 0x156c0da83ef096a 0x17642c5854102ba) (w 0x12f4596886c810b 0x2a442240bb8936 0x112c17884fd00da 0x94c2ea833d048a)) (q (w 0x1b0c39b8633100a 0x6540cc85cf0d92 0xb242a9829f083a 0x25bc4d482c10c7a) (w 0x15fc05d87e711d2 0xf7c57487bf0f3e 0x11742ea40c5936a 0x67c01983b90aaa))))) (q (q (q (q (w 0x1ccc3d886c100d2 0x31417d40338afe 0x17ac2f988b304c2 0x134435280f307ea) (w 0x15fc09889d30046 0x3d401988091352 0x1d8c07787bb1386 0x1f9c01a89bd06e6)) (q (w 0xf7c57487c30f7e 0x25bc0028061130a 0x143c09b40338006 0x26a409e8032818b) (w 0x26f400280ef12de 0x1844c2803501ea 0x61405040338006 0x12b403f85f90152))) (q (q (w 0x140c27e806d108a 0x3cc4cf88b3005e 0x27a400c8573005f 0x23a44d480331212) (w 0xc4da80350046 0x2a6042899e8067 0x8c47480331326 0xce00189b500c2)) (q (w 0x3bc07a80c500ed 0x15dc04d80551212 0x261416b896f1352 0x10240f140558d6e) (w 0x30c3b082f709a2 0x213442388490e66 0x3bc1478673140e 0x39c446407781ea)))) (q (q (q (w 0x1b0c0348a8a818b 0xcdc6168737093e 0x191c06288910272 0x17bc0de85710ad6) (w 0x19c433982fb0bd6 0x2b0c351837d07e6 0xed41d784d1140e 0x1e043b189c313a6)) (q (w 0x1dc26587c30f76 0x25bc4d480ef01ea 0x1adc14c802906e6 0x267c2a089850b0a) (w 0x18401980551326 0x1401189bd006a 0x13421f40778006 0x1a43df86cd0f3e))) (q (q (w 0x133c1478abf0996 0x143c2c280ef01ea 0xd44b789a900ee 0x1435b82990052) (w 0x1844c280330b0a 0x1052026c003137a 0x1a62c2840f021e 0xfbc01d89e90171)) (q (w 0x267c2a08087151e 0x242400c81af0ae6 0xcc02a8993009a 0x1401a80231352) (w 0xce0018061137a 0x642b988e9005d 0x41c588402f9352 0x23a44cf867b046a))))))))) (q (q (q (q (q (q (q (q (w 0xc0118033006b 0x26d4001893b011e 0x3b405b404d8006 0x3cc45980558a46) (w 0x8c00188e91276 0xe026860f0066 0x267a011c8e900a9 0x15cc2bb899300f2)) (q (w 0x9ac0e64033880a 0x20ec2ca804101d2 0x2aec10d82f88083 0x8941da404d815e) (w 0x186139809880ab 0x141c1ae8b6f1761 0xb242e3813e80ef 0x30d43bd40798c7a))) (q (q (w 0x1a2057c05504fe 0x3440814069851e 0x34001830509ae 0x221406c8916801b) (w 0x3160d48926816f 0x246c073c0d91111 0xc068807681d3 0x3401a40778022)) (q (w 0x3449d808f0022 0x23c0068172806b 0xd600680351276 0x5e414b80b30759) (w 0x25c052886d00d6 0x23429485f90932 0x2ab43df87e71532 0x26a41f983f504fe)))) (q (q (q (w 0x141b9889112de 0x24ec07a8035137a 0x1e6c05d86ef0ef6 0x15fc0688011036e) (w 0xe344c983df1212 0x25e006800300ee 0x29464780a71529 0x1ac29b886d011a)) (q (w 0x25c26884150a1a 0x1e6c3e380fd0176 0x141cd81b70276 0xf7c484857f006a) (w 0x3440088993071a 0x18ca04bc00d0006 0x14bc34380ab014e 0xcf42fd808d0a52))) (q (q (w 0x344748011012e 0x1e8c0bc8662814b 0x14dc63480bb10da 0xfcc03580f8814f) (w 0xaac135857110da 0x1a2431986410c92 0x2424036852d0bbe 0x29a055c5fb001a)) (q (w 0x2940558c691676 0xf7c484857f1122 0x24ec1b98993071a 0xd44de800500ee) (w 0x4404b833d0656 0x1552052c00d11d2 0x105420781d508a2 0x1e7c3f38a83099e))))) (q (q (q (q (w 0x1e43e187bf0ec6 0x143c13f81130f52 0xcf412980a50a26 0x1447489a9012e) (w 0x1b243618035137a 0xf7c008893b01ea 0x264c484838d0afe 0x1dc44880d301ae)) (q (w 0x267c006896f0006 0x1e600680a3001a 0x140c046806d1609 0x14d425a806c811b) (w 0x1e4051808d0a76 0x3d40574079801a 0x26a404d893b06e6 0x1dc448899312de))) (q (q (w 0xa644de86b70006 0xae4002800d1212 0x3401a8079136a 0x1b60368536806b) (w 0xd447480a90039 0x7600681a3080a 0x2112011c00d0045 0x1794049806d095e)) (q (w 0x2ec43488155036a 0x19c1ae8501042a 0x44a033c8e90a0e 0x133c034406d8ce6) (w 0x3d403686a10a1e 0x1df44e989f10f92 0xdcc02a87790ef6 0x19c44880d31276)))) (q (q (q (w 0x8c4de86b70052 0x26d414c85850022 0x3440d18005003a 0x24244b789a90006) (w 0x340518035001a 0x240ed8120801b 0x15cc2d3864101b2 0x135c0c0866b02c2)) (q (w 0xc3400180050212 0x6040064011801a 0x15cc4cc8008803b 0xc0c0028013003a) (w 0x282004c00d0022 0x2415c4011867a 0x141c474822e8027 0x29043bc8402803b))) (q (q (w 0xbe454f875b138e 0x1b241b982c3196a 0x8e412980f50047 0x267c2a080210053) (w 0x26d42bb86b71326 0x34407988b3003a 0x14474896f03a2 0x3544d480190ae6)) (q (w 0x364448850701b6 0x24001800d1486 0x7404740358026 0x290c06c889101a2) (w 0x760048003001a 0x1504658821f03e1 0x264c4cf81750112 0x19ec00e89b50aee)))))) (q (q (q (q (q (w 0x23a40098035137a 0x26a400680190ae6 0xc06c88910a0e 0x17ec27840138012) (w 0x128c2f08239043e 0x2540328401133e 0x2b34283857311d2 0x26a400c893b011e)) (q (w 0x3406c88910026 0x76004800301a2 0x3cc35b80291165 0x354474896f03a2) (w 0x1504010850701b6 0x26d42bb8993133e 0x7449d8573130a 0x3644488013159a))) (q (q (w 0x34400689a90032 0x2449180050006 0x5d428f80b08053 0x26f433d816d02ee) (w 0x15dc4c9899f0052 0x2b344c2801d136a 0x248c06c88910026 0x64474800301a2)) (q (w 0x4e00489a9001a 0x4c00681d113d1 0x74017893a803b 0xa60048013001a) (w 0x26d40198acd1309 0x64009801d0052 0x26a4006800301a2 0x20fc47e40038012)))) (q (q (q (w 0x226c2be88a88013 0x4e4778900801b 0x15cc534802d0991 0x197c41489f10002) (w 0x15ec47f40198006 0x226a00ec83f0012 0xaa2014c8b10b06 0x22ea016cb531862)) (q (w 0x161c47f402f8266 0x4443f140338af6 0x12e426a804115f6 0x4c49880f31152) (w 0xc00080330012 0x24342c3815e8027 0xc000857303b2 0x1fba01ac5d90a82))) (q (q (w 0x106320867d00de 0x12e419e85ff0c59 0x1562ec867b1632 0xcd45348ab505c9) (w 0x1d5c000857301b2 0x24e2032c65f1066 0x14d2033c8f50b06 0x2fda034c4fd0a3a)) (q (w 0x3024034803d0b06 0x15cc02285410446 0xb601684d50426 0x24c2022c4a91145) (w 0xf2036c8f50afa 0x135400981110afa 0x12e403680f3001a 0xc00080330012))))) (q (q (q (q (w 0x7644b380348013 0x176400180010ae6 0x92006c0090a82 0x13d40568c170c82) (w 0xf6c04584c7067a 0x4e2ec85410ab6 0x13f428185fd040d 0x268c25c89150c5a)) (q (w 0x962ec8573145a 0x18b434484fd006d 0xfac25c80550082 0x1504006855b010a) (w 0x40178573004a 0x3600485d90006 0x962a08b6d02b9 0xde4190816f113d))) (q (q (w 0xaf40cb849306ce 0x9c43068497075e 0x49c31682810482 0x15cc0128a2d0972) (w 0x1e0434985d9005e 0xcac35a865f1066 0x12e437b8126804b 0x94009833d145a)) (q (w 0x197c41489f10116 0x242ec800d0d6a 0x401780050ae6 0xb401440098006) (w 0x24000806701e6 0x178c0f840098006 0x98c062400d82fe 0x9c286823c8027)))) (q (q (q (w 0x42bd860f0012 0x265c53380130006 0x2292009c0030002 0xdd400a801f01e6) (w 0x9628d8523013e 0x9425a85df0c59 0x17dc6378657119a 0x42b980130cf6)) (q (w 0x98c07440138006 0x15ec499897d028e 0x14da012c0030002 0x25f425c80730422) (w 0x42b9857b029a 0x19ec30780090006 0x4c4d1898b0a46 0x22009c0130d5e))) (q (q (w 0x178411c4029813a 0x32d468d84a304a6 0x34406c80db016e 0x2a7c0a380f501de) (w 0x74401488d315c2 0x1c000857b0012 0x1ad432f88330ec6 0xa600180050026)) (q (w 0x401480cb16cd 0x3440a740298006 0x30c28e811b0996 0x2544bd87e319a2) (w 0x3414443809d148e 0x3bc201850b0656 0x24c41b982c301ea 0x1e043ab89f11386))))))) (q (q (q (q (q (q (w 0x197c4198829104e 0x256c4c688d71232 0x1ad400481d10052 0xa600180050026) (w 0x1344263850d15f1 0xd8c06783f307b6 0x2a1a016c4b909aa 0x40168ae101e6)) (q (w 0x20a441389f11386 0x4c35a80090cbe 0xa60148003000a 0x1400986b50049) (w 0x262c00180291236 0x94c01140138052 0x176428384a2804b 0xb12014c60f00c6))) (q (q (w 0x140c1f784e70972 0x6c4014804b09fa 0x15cc2a0815d0ab6 0xc002839b0002) (w 0xa600985d90012 0xf6c16f8a49098d 0x176405f855b032a 0xb940ca83a6805b)) (q (w 0x64265832b07b6 0x20cc3ab85d90012 0xc32f882913e2 0x81c32188cc8033) (w 0x13f4281832b005a 0x245450182c309ea 0x15cc2ec89a31266 0xa400980090002)))) (q (q (q (w 0x3d4201402d8006 0x1d5c3c083730586 0xbe35a865f1066 0x27c4045832b1266) (w 0x1c00c882901aa 0x1401686b50cbe 0x74400180010ae6 0xa400985430012)) (q (w 0x65a009c0291236 0x25f200cc33d1716 0x2caa014c98b0af6 0x63c0c988f10bee) (w 0x1fbc1fd8362805b 0x15ec09a403394ce 0x143428f8be5004e 0xcc33d8c6f0cae))) (q (q (w 0xc00084fd0a06 0x12b420040278012 0x13c4104863500ea 0x87c15285fb1182) (w 0x9c00ccbe10032 0xc0008573005a 0x9e00980090602 0x13c2016c4f51805)) (q (w 0x87c2fd88c119d2 0x235c2bd81d68067 0xb400c40358ae6 0x15cc00280270d6a) (w 0x240098301006a 0xca00cc0030002 0x85415285fb166a 0xa400c80d10022))))) (q (q (q (q (w 0x15cc1808035013a 0x4c00480030002 0x7c00a83d88023 0x192458c807f0036) (w 0x69405f84fd0a06 0x4c00881af00c6 0xc2008c0090c1e 0x4e41480f501de)) (q (w 0xb0c202865f028e 0x302410885348033 0x1ae459884d50a46 0x2b6c5308019169e) (w 0x40088a63000e 0x2b6a00cc003000a 0x400c83011192 0x6600480030022))) (q (q (w 0x4456d81870011 0x6406880030002 0x14c0238ae68033 0x10dc28784d11586) (w 0xccc4ee893f00a2 0x65417282e30656 0x13d422983ab0b02 0x13241ed8939126a)) (q (w 0x240008a6902fa 0x20cc3ab80070022 0x274c4e1882913e2 0x1504032865f104e) (w 0x9e00180050032 0x94c0f880231371 0x3d42838239043e 0x28bc49c888f1162)))) (q (q (q (w 0x440e889a511ca 0x2401080070a86 0x150403280010ae6 0x34400180050032) (w 0x8e01380db01aa 0x234c4c480250471 0x3cc05b8d1b114e 0xb0c07a8bbd030e)) (q (w 0x1c2a181d10092 0x24010865f104e 0x642a080650ae6 0x36c06a80d1000a) (w 0x40118581004e 0x87c02e40258006 0xb6461887d03e2 0x3cc0c3825d016d))) (q (q (w 0x8c2c08025005a 0x14032802701a2 0x6400485410042 0x8e00180010ae6) (w 0x206c44e8017003d 0xff41fd80f30976 0x135404180bd0856 0x15cc53483db0ab6)) (q (w 0x5e03885410002 0x5c0688187122d 0x243c2c089170446 0x150401080231242) (w 0x4400480010ae6 0x4a00bc0030032 0x25f2009c65f0586 0x24cc00980d1030e)))))) (q (q (q (q (q (w 0x400b8c5b1236 0x642a180110012 0x2bca009c003000e 0x7c407988b10726) (w 0x15cc2a086570042 0x19ec00c80090002 0x1ae449c88e5169e 0xc0028013002f)) (q (w 0x1a45fb40218022 0x3ec59884d51812 0x2d3c33d80190ae6 0x8462d89831242) (w 0x1400986b90002 0x2fda011c0110006 0x5d429a81890a36 0x36444784d50a0e))) (q (q (w 0x8462d89830046 0x2d3c35c867b1242 0xc00280010026 0x21a009c0190022) (w 0x6400980031552 0x1d41e940218012 0xc0405c819100f6 0x21c01080d10ade)) (q (w 0x2400180010ae6 0x25f2010c0130032 0x316c18081d70102 0xc00085730042) (w 0x4c00c80110012 0xc00280170013 0x2435c899d0022 0xe00180050022)))) (q (q (q (w 0x2b9c1d8807d0769 0x261368196800b 0xec41db829515cd 0x4410282f88023) (w 0x6fc5484005800a 0x7ac4e6401186fe 0x5e28d8c6e8027 0x6634e82650be5)) (q (w 0x2932010c0ef02d1 0x262011c19b07c2 0x23b2012cbef00be 0xc3f640278006) (w 0x1a0c0068a0e805b 0x17dc2cb86490d02 0xadc0fd400d98de 0xc492403185fa))) (q (q (w 0x93c13d81968067 0xd618f86370c6a 0x100201bc5db0219 0x1a82012cbef004a) (w 0x11ac1f740198032 0xc34485403d807e 0xc7c1208008807f 0x10628e812c8013)) (q (w 0x2d444a74045808a 0x11ca023c9bb19b6 0x72416d40498576 0x47463683650ad2) (w 0xc042a081af0086 0x9d40e640438b2e 0x12e2b5849900b6 0xd2028c4d51811))))) (q (q (q (q (w 0x1adc00240098012 0x8e06d8022800b 0xd60d58231018d 0x14e4858583136d) (w 0x1560008003072e 0x14e000800300a5 0x14a02dc0031341 0xff44d0405d830e)) (q (w 0x29a401683db084e 0x17406880df01ca 0x15402380010ae6 0x20c26a80030cb2) (w 0x7e4016405d80a6 0xc040d7856f02e2 0x42b98003124a 0x16c2a080530106))) (q (q (w 0x364091893c805b 0xb44a98893107a 0x11c32f88330eae 0x17432c800300aa) (w 0xb60018001167e 0x6bc64380590061 0xb2018c541185e 0x12401c4047813a)) (q (w 0x11429940398bb6 0x3d407780cc808b 0x14402082588093 0x3cc45a802d07d6) (w 0x52c3f640418006 0x20ec4498c090a76 0x12406c84d510aa 0x1c2a1802d0972)))) (q (q (q (w 0x22d44d680471216 0xc492893d01e6 0x52c01c80448093 0x108444987ed07f6) (w 0x36426a88551076 0x14645a89250972 0x13d401c84d50089 0x10402480510992)) (q (w 0xc49e80f3116a 0xe6023802d0972 0x38c0a8846f0125 0xebc449832b022e) (w 0x20cc5a5878102f2 0x254c32f8373052e 0x29fc17f886f1396 0x10607084d50206))) (q (q (w 0x104022c0f31169 0xb4001883b0fda 0x14841fd804a8083 0xda024c4b90bf2) (w 0x5c4020403787d6 0x15cc0168541185e 0x242c49e80390002 0x2fba01cc003008e)) (q (w 0x7c00d801507aa 0xa8449f40158fde 0x15cc00a8c570092 0x11c2a0802d0002) (w 0xb401b8039004e 0x5e34080168037 0xe4016801b137e 0x242a00dc05b0006)))))))) (q (q (q (q (w 0xc04e89950afa 0x6e00d802d0002 0x4d400a857b0fc5 0x5c55384ad096a) (w 0x85c34985730bee 0x3c01d81ce802b 0x6ac31b84b507de 0xa415785dd018e)) (q (w 0x15cc10a8015145a 0x16c0128b68802b 0x400d80030a3e 0x740308730802f) (w 0x17dc0068c6f0d5a 0x3440aa400d804e 0x8040018b56803b 0x5401380170d5a))) (q (q (w 0x286a00fc0010036 0xc02240258912 0x5c00686ae805b 0x6c01380150402) (w 0x47c01640378002 0x13fc0738024805b 0x246c016800b09ea 0xa45168195035e)) (q (w 0x81c2ff81971266 0x1914006801f0bfa 0x5c00a8037169a 0x2e000801b004e) (w 0xec311800f039d 0x2c0e3855d07de 0x15cc01b8b4d0c86 0x340148a2d004e)))) (q (q (q (w 0x6c0008015002e 0x14da005c01f0bfe 0x3e00b800b096a 0x6bc48d80d90049) (w 0x119c4448563032a 0x176c00784f50a0a 0x28b401489330016 0x15cc00a8017001a)) (q (w 0x26da005c01b0002 0x2c006c9870b02 0x2e00d80010006 0x150404381af0229) (w 0x4001800c801f 0x3bc0618a68801b 0x20a400382c3009e 0x197c41389c319a2))) (w 0xf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,991336),(1,253),(2,1000352270494138392211066626080),(3,8295822478931449622996810327302150),(4,8892375593003582464162),(5,2089081),(6,16107765881),(7,70126220964844823924514948),(8,11437553313092724973609),(9,2596398512802681696328759917281321),(12,945896811449463775692464046158),(13,1646713),(14,990895282651758613),(16,218257487749124),(17,328791913211961349),(21,132505916866705),(23,21103948852255538865915906860574375954),(24,72846340961489029965455529),(25,1474612),(26,4888635187876811333959526858989737),(30,13423386765),(31,138555176722472),(33,41875570517268612664475460622926291106),(34,16912728119),(38,3300664114626700120080608365352217005864927236),(43,8191327261156189618324),(67,1040457421158785193),(72,14093884489946221994046),(90,3911115107729827995666),(96,869298093518241951),(100,13490094215),(110,1010274529195581993108338434110),(117,98966516703367),(133,138555176714409),(146,136905372786904),(148,188031254069318),(150,138553096519884),(151,138553096544457),(161,72846230123374959975014562),(198,118761148891295),(225,1324083581899038726),(244,11363649248705133297709),(254,72844901903749110704627869),(380,14905446628856040955950),(398,7121271971551890391199),(404,136904701681880),(530,3416421),(543,15053020595190753755202),(580,20737392660),(645,1387144422915194909),(746,1639371844329504812),(761,1648379043718479918),(773,136904701575369),(863,3481897),(864,1769950938648330244),(868,1823994134176776196),(870,1842008532686258180),(935,257522055762161382530610438152),(945,3547447),(980,14610298737421724516418),(1018,136904701575352),(1051,107598382910851808959569961),(1052,126034354072493372836585513),(1054,1134992872366907445),(1249,3383639),(1251,3383607),(1253,1135012667871715449),(1257,3383679),(1272,3416405),(1312,3416373),(1318,306273915075067924),(1323,3514709),(1332,70376864907284),(1335,17114800312),(1337,140202229760159),(1352,1396149973036736550),(1359,11437553318590417379366),(1366,186923755470921),(1394,1121523316177813670),(1401,1148555360443285663),(1450,2064415),(1460,1135032463845695593),(1483,123315119627687931564097602),(1495,13134550210374026240036),(1542,986375739904491654),(1543,1842008535035191302),(1562,229254953140297),(1578,14698610843),(1580,16711925980),(1640,188025011822665),(1655,89464348029142593159110664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1652298 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x564c385871215 0x204421f850f0031 0xc5b48000802f 0x188c10140198036) (w 0x3c021855d0076 0xc42a08087035e 0x2e5c00b400f8602 0xf408c8142802f)) (q (w 0xcac129801d02a2 0x254c54f802f0386 0x22d441987630a86 0x131c27a80d101e6) (w 0x364449882913e2 0x35406d86c10e46 0x1c00b83dd14d2 0x274c49e80f50b0e))) (q (q (w 0x209c4e18cd1135a 0x261c30789bf0cbe 0x23b400a800f124a 0x6c005800d0032) (w 0xc4b980010ae6 0x7418381fc803b 0xf7453480d91126 0x3c4928007002e)) (q (w 0x26b4476800d0c1e 0x274c07988b512e6 0x3d400589bf19a2 0x24f432f88271386) (w 0x42b98019002a 0x1e00d8003130e 0xc7400484b50069 0x22d40608307078e)))) (q (q (q (w 0x1c4e582b701e6 0x23b44df8015127a 0x42b980030032 0x268400d800b001a) (w 0x13fc29a40018006 0x1a04230812c800f 0x148c5398af30a6a 0xdcc0c689bf0ca6)) (q (w 0x2682004c4d706ce 0x4b424584870ae2 0x2e32986490d02 0x20f4068848905c1) (w 0x4b462a800700ae 0x118400586a70916 0x148c539853509ea 0x6f426b82c30ca6))) (q (q (w 0x19aa004c0091522 0x3032005c033060a 0x3609784bb18aa 0x13d427b80b50251) (w 0x26b44c384c90996 0x3407580c8801f 0x270c52b80ef001e 0x364285874d0eaa)) (q (w 0x3644982c305ae 0x3e01f810b1215 0x2a00ac5230089 0x5e26b89a10caa) (w 0x2b944ca857f0e9d 0x134417c81bd07e6 0x271c4e18011153e 0x6614b806b135a))))) (q (q (q (q (w 0x265200dc57f19dd 0x64396801b0652 0x1434007806b052e 0x5c26b8015137e) (w 0x1401589b68033 0x142c449817b0a0a 0x21bc4d687790e9a 0x1ea42f98090800b)) (q (w 0x134406e83f50d6e 0x271c4e189d30022 0x26b44d08019000a 0x135c00a89bf06e6) (w 0x1484096844b02ae 0x1b3436480450a3a 0x1c4428680f501de 0x8c4b980211016))) (q (q (w 0x1600780170586 0x26dc14c86b70025 0xdcc00789a1024a 0xb5c00b40138586) (w 0x5e19489a0802b 0x2ebc2ea4019932a 0x1afc0f48837009a 0x29042128839186a)) (q (w 0x25cc4d6875b0ebe 0xf7c0ce857f0586 0x4417c80128037 0x303c36488070036) (w 0x6741ef8a4d01aa 0xb0c07a80230032 0x25cc4d68015124a 0x3162007c4d7001e)))) (q (q (q (w 0x1d6c4f88aad09ea 0x2445a4005800a 0x194c26b800b01e6 0x16002800f137e) (w 0x144ca84d7002d 0x1c0978986800b 0x194c005800d000a 0x254c26b8a730a46)) (q (w 0x22d4537830b127a 0x182c4d0400596aa 0x3c4a9400789ae 0x2682004c30b127a) (w 0x244c3400b8fea 0x2c00289bf000e 0x44dd400589ae 0x3000a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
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
  intro h11 h28 h42 h43 h44 h51 h58 h59 h62 h76 h80 h91 h112 h122 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1040,(R Z1813 u107 107),Z2842⟩,⟨⟨(R u76 Z185 76),Z3947,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1182,(R u37 Z1972 37),(R u121 Z3143 121)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R Z4027 u51 51),(R (R u76 (R Z613 u75 75) 76) u80 80),(R (R u76 (R Z613 u75 75) 76) u80 80)⟩,(R u76 Z1434 76),Z2365,Z3445⟩,⟨⟨(R (R Z803 u12 12) u48 48),Z4109,(R (R Z803 u12 12) u48 48),(R (R Z803 u12 12) u48 48)⟩,Z1573,Z2664,Z3619⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),Z1865,Z2888⟩,⟨⟨Z331,Z3966,Z331,Z331⟩,Z1213,Z2030,(R Z3234 u59 59)⟩,⟨⟨(R Z665 u69 69),Z4046,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1481 85),(R u112 Z2417 112),Z3498⟩,⟨⟨Z901,(R (R Z4152 u51 51) u62 62),Z901,Z901⟩,Z1614,Z2685,Z3658⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1104 85),(R u101 Z1892 101),(R u121 Z2935 121)⟩,⟨⟨(R Z405 u80 80),(R Z3985 u91 91),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1235,(R u121 Z2109 121),Z3319⟩,⟨⟨Z691,Z4065,Z691,Z691⟩,Z1527,(R u121 Z2516 121),Z3540⟩,⟨Z944,(R Z1654 u128 128),(R u37 (R u21 Z2716 21) 37),Z3713⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3905,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1142 21),(R u101 Z1933 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u76 Z488 76),Z4008,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2285 37),Z3372⟩,⟨⟨(R u11 Z736 11),(R Z4090 u51 51),(R u11 Z736 11),(R u11 Z736 11)⟩,Z1547,(R Z2592 u122 122),Z3578⟩,⟨(R Z1013 u28 28),(R u42 Z1727 42),Z2794,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1048 21),Z1822,Z2855⟩,⟨⟨(R Z270 u5 5),(R Z3954 u51 51),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1190,(R u101 Z1986 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4031,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,Z1438,Z2375,Z3458⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4113,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1582,(R Z2671 u51 51),Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,Z1869,Z2898⟩,⟨⟨Z344,Z3973,Z344,Z344⟩,Z1217,(R u112 Z2042 112),(R Z3259 u128 128)⟩,⟨⟨(R Z670 u69 69),(R Z4050 u91 91),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1493 85),(R u112 Z2462 112),Z3505⟩,⟨⟨Z920,Z4156,Z920,Z920⟩,Z1622,Z2689,Z3665⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,(R u85 Z1108 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3989,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R u57 Z1248 57),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3325⟩,⟨⟨Z703,(R Z4072 u51 51),Z703,Z703⟩,Z1533,Z2551,Z3559⟩,⟨Z969,(R (R Z1658 u80 80) u128 128),(R u101 (R u85 Z2742 85) 101),Z3719⟩⟩,⟨⟨⟨Z157,Z3913,Z157,Z157⟩,Z1154,(R u101 Z1937 101),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u76 Z499 76),Z4012,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1331,(R Z2299 u41 41),Z3385⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4094,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,Z1554,Z2642,Z3599⟩,⟨Z1018,Z1735,Z2802,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1057 21),(R Z1840 u44 44),Z2869⟩,⟨⟨Z291,Z3958,Z291,Z291⟩,Z1195,(R u101 Z1996 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z640 u5 5),Z4035,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1447,(R u43 Z2395 43),Z3471⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4144,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1589,Z2677,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R u37 Z1875 37),Z2908⟩,⟨⟨Z358,Z3977,Z358,Z358⟩,Z1222,(R u112 Z2048 112),Z3263⟩,⟨⟨Z678,(R Z4057 u91 91),Z678,Z678⟩,Z1506,(R (R u112 Z2482 112) u128 128),Z3512⟩,⟨⟨Z925,Z4160,Z925,Z925⟩,(R Z1629 u28 28),Z2693,Z3680⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3896,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u85 Z1112 85),(R u37 Z1908 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z459,Z3993,Z459,Z459⟩,(R u121 Z1271 121),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3331⟩,⟨⟨(R Z720 u80 80),Z4076,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1539,(R Z2563 u58 58),Z3566⟩,⟨Z989,(R u37 (R u1 Z1678 1) 37),Z2765,Z3742⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3917,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u85 Z1159 85),(R u101 Z1941 101),Z3105⟩,⟨⟨(R u43 (R u11 Z530 11) 43),Z4016,(R u43 (R u11 Z530 11) 43),(R u43 (R u11 Z530 11) 43)⟩,(R Z1339 u122 122),(R u101 Z2322 101),Z3399⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z4098,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,Z1559,Z2646,Z3606⟩,⟨Z1027,(R Z1763 u106 106),(R Z2827 u51 51),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R Z1844 u44 44),Z2881⟩,⟨⟨Z308,Z3962,Z308,Z308⟩,Z1200,Z2009,Z3227⟩,⟨⟨Z647,Z4042,Z647,Z647⟩,(R u21 Z1462 21),(R Z2406 u48 48),Z3488⟩,⟨⟨Z896,(R Z4148 u51 51),Z896,Z896⟩,(R Z1601 u91 91),Z2681,Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1084 21),(R u37 Z1880 37),(R u57 Z2923 57)⟩,⟨⟨Z377,Z3981,Z377,Z377⟩,Z1227,(R u112 Z2054 112),Z3282⟩,⟨⟨Z687,(R Z4061 u91 91),Z687,Z687⟩,Z1517,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3522⟩,⟨⟨Z932,Z4164,Z932,Z932⟩,Z1633,Z2698,Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1132 21),(R u37 Z1913 37),Z3052⟩,⟨⟨(R u42 Z478 42),(R Z4003 u51 51),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1294,(R u76 Z2269 76),Z3341⟩,⟨⟨(R u11 Z729 11),Z4080,(R u11 Z729 11),(R u11 Z729 11)⟩,Z1543,Z2580,Z3572⟩,⟨Z995,(R u101 (R u65 Z1704 65) 101),Z2790,Z3747⟩⟩,⟨⟨⟨Z177,Z3943,Z177,Z177⟩,(R u85 Z1169 85),(R u37 Z1960 37),(R Z3129 u62 62)⟩,⟨⟨(R u76 Z606 76),Z4020,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u11 Z1358 11),(R u42 Z2347 42),Z3424⟩,⟨⟨Z791,Z4102,Z791,Z791⟩,Z1563,Z2660,Z3614⟩,⟨Z1036,(R Z1788 u51 51),Z2838,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1041,(R Z1817 u107 107),Z2849⟩,⟨⟨(R u76 Z187 76),Z3948,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1187,(R u37 Z1973 37),(R u121 Z3144 121)⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u80 80),Z4028,(R (R u76 (R Z614 u75 75) 76) u80 80),(R (R u76 (R Z614 u75 75) 76) u80 80)⟩,Z1435,(R u112 Z2369 112),Z3446⟩,⟨⟨Z830,Z4110,Z830,Z830⟩,Z1574,Z2665,Z3620⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,(R u85 Z1069 85),Z1866,Z2889⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,Z1214,(R Z2032 u48 48),(R Z3236 u59 59)⟩,⟨⟨(R Z666 u69 69),Z4047,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1487 85),(R u112 Z2418 112),Z3500⟩,⟨⟨Z903,(R Z4153 u51 51),Z903,Z903⟩,Z1615,Z2686,Z3660⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1105 85),(R u101 Z1895 101),(R u121 Z2936 121)⟩,⟨⟨Z406,(R Z3986 u91 91),Z406,Z406⟩,(R u57 Z1239 57),(R (R Z2112 u106 106) u107 107),Z3321⟩,⟨⟨Z692,Z4066,Z692,Z692⟩,Z1529,Z2541,Z3543⟩,⟨(R Z959 u51 51),(R (R Z1655 u80 80) u128 128),(R u37 (R u21 Z2719 21) 37),Z3715⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,(R u21 Z1143 21),(R u101 Z1934 101),(R (R (R Z3077 u28 28) u44 44) u59 59)⟩,⟨⟨Z491,Z4009,Z491,Z491⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2290 37),Z3375⟩,⟨⟨(R u11 Z743 11),Z4091,(R u11 Z743 11),(R u11 Z743 11)⟩,Z1548,(R Z2593 u122 122),Z3579⟩,⟨(R Z1014 u28 28),(R u42 Z1729 42),Z2795,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1050 21),Z1825,Z2856⟩,⟨⟨(R Z272 u5 5),Z3955,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1191,(R u101 Z1987 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z618,(R Z4032 u62 62),Z618,Z618⟩,(R u76 Z1439 76),(R Z2380 u106 106),Z3467⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4141 u51 51),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1583,Z2674,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1077 21),Z1870,Z2901⟩,⟨⟨Z346,(R Z3974 u51 51),Z346,Z346⟩,Z1218,Z2043,(R Z3260 u128 128)⟩,⟨⟨Z671,(R Z4051 u91 91),Z671,Z671⟩,Z1500,(R u112 Z2463 112),Z3506⟩,⟨⟨Z922,Z4157,Z922,Z922⟩,Z1626,Z2690,Z3666⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3884,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1109 85),Z1905,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z437 65),Z3990,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3326⟩,⟨⟨Z704,Z4073,Z704,Z704⟩,Z1536,Z2557,Z3560⟩,⟨Z972,Z1659,(R u101 (R u85 Z2745 85) 101),Z3722⟩⟩,⟨⟨⟨Z160,Z3914,Z160,Z160⟩,(R u85 Z1156 85),(R u101 Z1938 101),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R Z510 u106 106),(R Z4013 u62 62),(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1336 u122 122),(R u101 Z2304 101),Z3388⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z4095,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,Z1556,Z2643,Z3601⟩,⟨Z1020,Z1750,Z2806,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1841,Z2874⟩,⟨⟨(R Z296 u69 69),(R Z3959 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1196,(R u101 Z1998 101),Z3211⟩,⟨⟨(R Z643 u5 5),Z4036,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1449 21),(R u43 Z2399 43),Z3472⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4145,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1595,Z2678,Z3645⟩⟩,⟨⟨⟨Z61,Z3864,Z61,Z61⟩,(R u21 Z1081 21),(R u37 Z1876 37),(R Z2909 u128 128)⟩,⟨⟨Z374,Z3978,Z374,Z374⟩,Z1223,Z2049,Z3269⟩,⟨⟨Z681,(R (R Z4058 u51 51) u91 91),Z681,Z681⟩,Z1511,(R u112 (R Z2483 u80 80) 112),Z3515⟩,⟨⟨Z927,Z4161,Z927,Z927⟩,Z1630,Z2694,Z3689⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3898,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1129,(R u37 Z1910 37),(R u121 Z3026 121)⟩,⟨⟨(R u42 Z466 42),Z3994,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u121 Z1280 121),(R u112 Z2266 112),Z3337⟩,⟨⟨(R Z721 u80 80),(R Z4077 u62 62),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1540,(R Z2565 u58 58),Z3568⟩,⟨Z990,(R u101 (R u65 Z1692 65) 101),Z2766,Z3743⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3940,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1166 85),Z1957,(R u57 Z3117 57)⟩,⟨⟨(R u43 (R u11 Z531 11) 43),Z4017,(R u43 (R u11 Z531 11) 43),(R u43 (R u11 Z531 11) 43)⟩,(R Z1340 u122 122),Z2325,Z3412⟩,⟨⟨Z779,(R Z4099 u62 62),Z779,Z779⟩,Z1560,Z2647,Z3609⟩,⟨Z1031,Z1765,(R Z2829 u51 51),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),Z1845,Z2882⟩,⟨⟨(R Z322 u5 5),Z3963,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1201,Z2011,Z3231⟩,⟨⟨Z648,(R Z4043 u51 51),Z648,Z648⟩,(R u21 Z1467 21),(R u112 Z2411 112),Z3493⟩,⟨⟨Z897,(R Z4149 u51 51),Z897,Z897⟩,Z1606,Z2682,Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3870,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u37 Z1882 37),(R u57 Z2925 57)⟩,⟨⟨Z386,Z3982,Z386,Z386⟩,Z1228,(R u112 Z2055 112),(R (R Z3288 u48 48) u62 62)⟩,⟨⟨Z688,(R Z4062 u91 91),Z688,Z688⟩,(R Z1524 u62 62),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3524⟩,⟨⟨Z934,(R Z4165 u62 62),Z934,Z934⟩,Z1634,Z2699,Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3902 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u37 Z1914 37),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨(R u42 Z479 42),(R Z4004 u51 51),(R u42 Z479 42),(R u42 Z479 42)⟩,Z1296,Z2276,Z3351⟩,⟨⟨(R u11 Z731 11),Z4087,(R u11 Z731 11),(R u11 Z731 11)⟩,Z1544,(R Z2588 u122 122),Z3574⟩,⟨Z1001,Z1712,Z2791,Z3749⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3944,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1170 85),(R u37 Z1969 37),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z607 76),Z4021,(R u76 Z607 76),(R u76 Z607 76)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2353 u48 48) u62 62),Z3425⟩,⟨⟨(R (R Z799 u12 12) u48 48),Z4106,(R (R Z799 u12 12) u48 48),(R (R Z799 u12 12) u48 48)⟩,Z1566,Z2661,Z3615⟩,⟨Z1037,Z1797,Z2839,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1044 21),Z1818,Z2850⟩,⟨⟨Z190,Z3949,Z190,Z190⟩,Z1188,Z1983,Z3194⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z4029,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,(R u76 Z1436 76),(R u112 Z2370 112),Z3447⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4111,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1575,Z2666,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),Z1867,Z2895⟩,⟨⟨Z335,Z3968,Z335,Z335⟩,Z1215,(R Z2033 u48 48),(R Z3237 u59 59)⟩,⟨⟨(R Z668 u69 69),(R Z4048 u62 62),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1488 85),Z2424,Z3501⟩,⟨⟨Z906,Z4154,Z906,Z906⟩,Z1620,Z2687,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),(R u101 Z1896 101),(R u121 Z2937 121)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3987,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u57 Z1242 57),(R u42 Z2135 42),Z3322⟩,⟨⟨Z694,Z4067,Z694,Z694⟩,Z1530,Z2547,Z3545⟩,⟨(R Z962 u51 51),(R (R Z1656 u80 80) u128 128),(R u37 (R u21 Z2720 21) 37),Z3716⟩⟩,⟨⟨⟨Z147,Z3910,Z147,Z147⟩,(R u21 Z1144 21),(R u101 Z1935 101),Z3087⟩,⟨⟨(R u76 Z496 76),Z4010,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2291 37),Z3378⟩,⟨⟨Z748,Z4092,Z748,Z748⟩,Z1550,Z2640,Z3589⟩,⟨(R Z1015 u28 28),(R u42 Z1730 42),Z2796,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1052 21),Z1831,Z2858⟩,⟨⟨Z284,Z3956,Z284,Z284⟩,Z1193,(R u101 Z1988 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z621,Z4033,Z621,Z621⟩,(R u76 Z1440 76),Z2382,Z3469⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4142,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1587,Z2675,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u37 Z1873 37),(R Z2906 u128 128)⟩,⟨⟨(R Z349 u69 69),Z3975,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1219,(R u112 Z2045 112),(R Z3261 u128 128)⟩,⟨⟨Z672,(R Z4052 u91 91),Z672,Z672⟩,Z1501,(R u112 Z2466 112),Z3508⟩,⟨⟨Z923,(R Z4158 u62 62),Z923,Z923⟩,(R Z1627 u28 28),Z2691,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),(R u37 Z1906 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z449 65),Z3991,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1256,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3327⟩,⟨⟨(R Z718 u80 80),Z4074,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1537,Z2560,Z3563⟩,⟨(R Z983 u91 91),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z3724⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3915,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1157 85),(R u101 Z1939 101),(R Z3102 u122 122)⟩,⟨⟨(R u43 (R u11 Z525 11) 43),(R Z4014 u62 62),(R u43 (R u11 Z525 11) 43),(R u43 (R u11 Z525 11) 43)⟩,(R Z1337 u122 122),(R u101 Z2311 101),Z3390⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z4096,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,Z1557,Z2644,Z3602⟩,⟨Z1021,Z1754,Z2814,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R Z1842 u44 44),Z2875⟩,⟨⟨(R Z298 u69 69),Z3960,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1197,(R u101 Z1999 101),Z3214⟩,⟨⟨(R Z644 u5 5),Z4037,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1452 21),(R u43 Z2400 43),Z3473⟩,⟨⟨Z883,(R Z4146 u62 62),Z883,Z883⟩,Z1599,Z2679,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3865,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1082 21),(R u37 Z1878 37),(R Z2910 u128 128)⟩,⟨⟨Z375,(R Z3979 u62 62),Z375,Z375⟩,Z1225,(R u112 Z2051 112),Z3271⟩,⟨⟨Z683,(R Z4059 u91 91),Z683,Z683⟩,Z1512,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3519⟩,⟨⟨Z929,Z4162,Z929,Z929⟩,(R Z1631 u28 28),Z2695,Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3899,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R u37 Z1911 37),(R u121 Z3027 121)⟩,⟨⟨(R u42 Z469 42),Z4001,(R u42 Z469 42),(R u42 Z469 42)⟩,(R Z1282 u91 91),(R u112 (R u76 Z2267 76) 112),Z3338⟩,⟨⟨(R Z723 u80 80),Z4078,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1541,(R Z2567 u58 58),Z3569⟩,⟨Z992,(R u101 (R u65 Z1698 65) 101),(R Z2777 u62 62),Z3745⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3941,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1167 85),Z1958,(R u57 Z3118 57)⟩,⟨⟨(R u43 (R u11 Z532 11) 43),(R Z4018 u91 91),(R u43 (R u11 Z532 11) 43),(R u43 (R u11 Z532 11) 43)⟩,(R u11 Z1353 11),Z2329,Z3415⟩,⟨⟨Z780,(R Z4100 u62 62),Z780,Z780⟩,Z1561,Z2658,Z3610⟩,⟨Z1033,(R u43 Z1770 43),(R Z2832 u51 51),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),Z1846,Z2884⟩,⟨⟨(R Z323 u5 5),Z3964,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1202,Z2017,(R Z3232 u59 59)⟩,⟨⟨Z657,Z4044,Z657,Z657⟩,Z1470,(R u112 Z2412 112),Z3495⟩,⟨⟨Z898,(R Z4150 u51 51),Z898,Z898⟩,Z1608,Z2683,Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3871,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1102,(R u37 Z1885 37),(R u57 Z2927 57)⟩,⟨⟨(R Z400 u80 80),Z3983,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1229,(R u112 Z2057 112),Z3317⟩,⟨⟨Z689,(R (R Z4063 u62 62) u91 91),Z689,Z689⟩,(R Z1525 u62 62),Z2488,Z3525⟩,⟨⟨Z936,Z4166,Z936,Z936⟩,Z1643,Z2700,Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),(R u37 Z1915 37),(R (R (R Z3074 u28 28) u58 58) u59 59)⟩,⟨⟨(R Z480 u12 12),Z4006,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1305,(R u37 Z2278 37),Z3352⟩,⟨⟨Z734,Z4088,Z734,Z734⟩,Z1545,(R Z2589 u122 122),Z3575⟩,⟨(R Z1010 u28 28),(R u42 Z1723 42),Z2792,Z3750⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z3945 u91 91),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1171 85),(R u37 Z1970 37),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z611 76),Z4022,(R u76 Z611 76),(R u76 Z611 76)⟩,Z1431,(R u112 Z2358 112),Z3427⟩,⟨⟨(R (R Z800 u12 12) u48 48),(R Z4107 u51 51),(R (R Z800 u12 12) u48 48),(R (R Z800 u12 12) u48 48)⟩,Z1569,Z2662,Z3616⟩,⟨Z1038,Z1801,Z2840,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3817,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1046 21),Z1819,Z2852⟩,⟨⟨Z261,Z3953,Z261,Z261⟩,Z1189,(R u101 Z1985 101),Z3204⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u80 80),Z4030,(R (R u76 (R Z616 u75 75) 76) u80 80),(R (R u76 (R Z616 u75 75) 76) u80 80)⟩,(R u76 Z1437 76),(R u112 Z2371 112),Z3454⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4112 u62 62),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1579,Z2667,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1868,Z2897⟩,⟨⟨Z343,Z3969,Z343,Z343⟩,Z1216,(R Z2035 u48 48),(R Z3258 u128 128)⟩,⟨⟨(R Z669 u69 69),Z4049,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1490 85),Z2428,Z3503⟩,⟨⟨Z908,Z4155,Z908,Z908⟩,Z1621,Z2688,Z3663⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,(R u85 Z1107 85),(R u101 Z1901 101),(R u121 Z2938 121)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z3988,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R u57 Z1245 57),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3323⟩,⟨⟨Z695,Z4071,Z695,Z695⟩,Z1532,Z2548,Z3547⟩,⟨Z968,(R (R Z1657 u80 80) u128 128),(R u101 (R u85 Z2736 85) 101),Z3718⟩⟩,⟨⟨⟨Z151,(R Z3911 u51 51),Z151,Z151⟩,(R u21 Z1145 21),(R u101 Z1936 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u76 Z497 76),Z4011,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1325,(R u37 Z2296 37),Z3384⟩,⟨⟨Z766,Z4093,Z766,Z766⟩,Z1553,Z2641,Z3598⟩,⟨Z1016,(R u42 Z1732 42),Z2797,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1053 21),(R Z1839 u44 44),Z2859⟩,⟨⟨Z288,Z3957,Z288,Z288⟩,Z1194,(R u101 Z1995 101),(R Z3209 u122 122)⟩,⟨⟨Z622,(R Z4034 u91 91),Z622,Z622⟩,(R Z1442 u91 91),(R u43 Z2394 43),Z3470⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4143,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1588,Z2676,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1079 21),(R u37 Z1874 37),(R Z2907 u128 128)⟩,⟨⟨(R Z352 u69 69),Z3976,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1221,(R u112 Z2046 112),(R Z3262 u128 128)⟩,⟨⟨Z677,(R Z4053 u91 91),Z677,Z677⟩,Z1503,(R u112 Z2472 112),Z3509⟩,⟨⟨Z924,(R Z4159 u62 62),Z924,Z924⟩,(R Z1628 u28 28),Z2692,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3892,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨⟨(R Z455 u75 75),Z3992,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u121 Z1268 121),(R u43 (R u11 Z2188 11) 43),Z3328⟩,⟨⟨(R Z719 u80 80),Z4075,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1538,(R Z2562 u58 58),Z3564⟩,⟨(R Z988 u91 91),(R u37 (R u1 Z1672 1) 37),Z2753,Z3733⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3916 u62 62),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1158 85),(R u101 Z1940 101),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u43 (R u11 Z528 11) 43),Z4015,(R u43 (R u11 Z528 11) 43),(R u43 (R u11 Z528 11) 43)⟩,(R Z1338 u122 122),(R u101 Z2317 101),Z3393⟩,⟨⟨(R Z774 u80 80),Z4097,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1558,Z2645,Z3604⟩,⟨Z1022,(R Z1760 u106 106),Z2815,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R Z1843 u44 44),Z2880⟩,⟨⟨Z300,Z3961,Z300,Z300⟩,Z1199,(R u101 Z2000 101),Z3225⟩,⟨⟨Z645,Z4038,Z645,Z645⟩,(R u21 Z1456 21),(R u43 Z2401 43),Z3475⟩,⟨⟨Z894,Z4147,Z894,Z894⟩,(R Z1600 u91 91),Z2680,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u37 Z1879 37),(R Z2911 u128 128)⟩,⟨⟨Z376,Z3980,Z376,Z376⟩,Z1226,(R u112 Z2052 112),Z3273⟩,⟨⟨Z684,(R Z4060 u91 91),Z684,Z684⟩,Z1514,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3521⟩,⟨⟨Z930,(R Z4163 u62 62),Z930,Z930⟩,(R Z1632 u28 28),Z2696,Z3694⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3900,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),(R u37 Z1912 37),(R u121 Z3036 121)⟩,⟨⟨(R u42 Z477 42),Z4002,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1288,(R u112 (R u76 Z2268 76) 112),Z3339⟩,⟨⟨Z724,Z4079,Z724,Z724⟩,Z1542,Z2568,Z3570⟩,⟨Z993,(R u101 (R u65 Z1703 65) 101),(R Z2778 u62 62),Z3746⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3942,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1168 85),(R u37 Z1959 37),(R u57 Z3124 57)⟩,⟨⟨(R (R u11 Z533 11) u12 12),Z4019,(R (R u11 Z533 11) u12 12),(R (R u11 Z533 11) u12 12)⟩,(R u11 Z1355 11),(R u42 Z2336 42),Z3420⟩,⟨⟨Z785,Z4101,Z785,Z785⟩,Z1562,Z2659,Z3613⟩,⟨Z1034,(R u43 Z1774 43),Z2837,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),Z1857,Z2885⟩,⟨⟨(R Z326 u5 5),(R Z3965 u91 91),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1206,Z2023,(R Z3233 u59 59)⟩,⟨⟨Z660,Z4045,Z660,Z660⟩,(R u85 Z1475 85),(R u112 Z2416 112),Z3496⟩,⟨⟨Z899,(R Z4151 u51 51),Z899,Z899⟩,Z1610,Z2684,Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3872,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u37 (R Z1888 u5 5) 37),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z404 u80 80),Z3984,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1230,Z2060,Z3318⟩,⟨⟨Z690,(R Z4064 u91 91),Z690,Z690⟩,(R Z1526 u62 62),(R Z2511 u51 51),Z3534⟩,⟨⟨Z941,(R Z4167 u62 62),Z941,Z941⟩,(R Z1653 u80 80),(R u37 (R u21 Z2710 21) 37),Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3904,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),(R u101 Z1932 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u76 Z486 76),Z4007,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2284 37),Z3359⟩,⟨⟨(R u11 Z735 11),(R Z4089 u51 51),(R u11 Z735 11),(R u11 Z735 11)⟩,Z1546,(R Z2591 u122 122),Z3577⟩,⟨(R Z1011 u28 28),(R u42 Z1726 42),Z2793,Z3752⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3946,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1180,(R u37 Z1971 37),(R u121 Z3138 121)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u80 80),Z4026,(R (R u76 (R Z612 u75 75) 76) u80 80),(R (R u76 (R Z612 u75 75) 76) u80 80)⟩,(R u76 Z1432 76),(R u112 Z2359 112),Z3428⟩,⟨⟨(R (R Z802 u12 12) u48 48),Z4108,(R (R Z802 u12 12) u48 48),(R (R Z802 u12 12) u48 48)⟩,Z1571,Z2663,Z3617⟩,⟨Z1039,(R Z1812 u107 107),Z2841,Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
