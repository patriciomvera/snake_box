import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375457) (lf 286725) (lf 286725)) (lf 88858040197222780681601030) (lf 8412670170696942895236) (lf 66527500755045)) (node (node (lf 110512261177481) (lf 125353990062096) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 13758931085) (lf 2007267)) (node (node (lf 99516339626131) (lf 136350717116456) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 9076798001593970114710) (lf 1139548161054703836)) (node (node (lf 33537319477269) (lf 14227955796) (lf 33537319477269) (lf 33537319477269)) (lf 139100905906333) (lf 140202833862875) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3408231) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 127008023044231) (lf 1958123)) (node (node (lf 918828892453707908) (lf 125354795368476) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702697) (lf 13893165199) (lf 16712114389)) (node (node (lf 47830836371475) (lf 12214362166) (lf 47830836371475) (lf 47830836371475)) (lf 855784546461073558) (lf 16846135515) (lf 1148555359906676926)) (node (node (lf 86441664369572614550798350) (lf 15772418144) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 17114325175) (lf 1585320401457348640) (lf 3522869))) (node (node (node (lf 2617434119) (lf 3359091) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 13490512069) (lf 139104127590573)) (node (node (lf 82209907429036952849072136) (lf 125354929586206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3557187603) (lf 15101206729) (lf 16577781943)) (node (node (lf 14429905047) (lf 14228676692) (lf 14429905047) (lf 14429905047)) (lf 12685107379) (lf 68725987057693) (lf 3514795)) (node (node (lf 417827) (lf 16644923512) (lf 417827) (lf 417827)) (lf 12752224432) (lf 13134568226422340206660) (lf 3227973))) (node (node (node (lf 40133315338245) (lf 3383707) (lf 40133315338245) (lf 40133315338245)) (lf 11879686285) (lf 1053962173398220994) (lf 16040960177)) (node (node (lf 14161207443) (lf 1925155) (lf 14161207443) (lf 14161207443)) (lf 11363464596172608782372) (lf 51132995510293) (lf 8255135803)) (node (node (lf 50029859676187) (lf 17046683715) (lf 50029859676187) (lf 50029859676187)) (lf 11658900734477227884572) (lf 9298167940976811344028) (lf 3522845)) (node (lf 125906229469349) (lf 46734143692805) (lf 61029942616103) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 56630687899719) (lf 66527500754985)) (node (node (lf 24740152582149) (lf 139647641436176) (lf 24740152582149) (lf 24740152582149)) (lf 12819226791) (lf 5436465223) (lf 2023651)) (node (node (lf 12147990677) (lf 12080144436) (lf 12147990677) (lf 12147990677)) (lf 31339772698647) (lf 1761481) (lf 9335178535360133824700)) (node (node (lf 103914386186381) (lf 139652204838996) (lf 103914386186381) (lf 103914386186381)) (lf 69823216705591) (lf 140202699612319) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (lf 89464347826474012186542088) (lf 57729259987013) (lf 68726792429645)) (node (node (lf 43432789811215) (lf 138548935098396) (lf 43432789811215) (lf 43432789811215)) (lf 11879686313) (lf 8781650092566125265038) (lf 16980549813)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 1107989974220062870) (lf 16846119067) (lf 3187075)) (node (node (lf 855771350710796430) (lf 126459138850916) (lf 855771350710796430) (lf 855771350710796430)) (lf 105015911309471) (lf 15101305041) (lf 3473719))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 13490495625) (lf 69826438291503)) (node (node (lf 936845489248256136) (lf 138549069316126) (lf 936845489248256136) (lf 936845489248256136)) (lf 12282405043) (lf 5839167571) (lf 991336)) (node (node (lf 100615985488007) (lf 15033983072) (lf 100615985488007) (lf 100615985488007)) (lf 16845889723) (lf 139103053766869) (lf 3522823)) (node (node (lf 55528357437477) (lf 17047576702) (lf 55528357437477) (lf 55528357437477)) (lf 565315) (lf 13134568226422339960868) (lf 3342663))) (node (node (node (lf 92918464454791) (lf 3539327) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 7315529805) (lf 130857723101360)) (node (node (lf 46731190509587) (lf 98967321215016) (lf 46731190509587) (lf 46731190509587)) (lf 11363464596172608667668) (lf 12544200348022960848916) (lf 17114816731)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665309) (lf 53332690034775) (lf 3522847)) (node (lf 125905692565637) (lf 97926090784102505085681668) (lf 13208364209916567371846) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 56630687883271) (lf 57731139051561)) (node (node (lf 9887797121270329483268) (lf 98966515908636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 7449731143) (lf 2056403)) (node (node (lf 14295670933) (lf 117659824472116) (lf 14295670933) (lf 14295670933)) (lf 11437260579666835947558) (lf 2040021) (lf 1720444884832075870)) (node (node (lf 990895282651873428) (lf 14362173526) (lf 990895282651873428) (lf 990895282651873428)) (lf 69823216672799) (lf 140202699514015) (lf 3326251))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 57729796874309) (lf 13429788191944845393964)) (node (node (lf 96217938927759) (lf 98966650126366) (lf 96217938927759) (lf 96217938927759)) (lf 11879686289) (lf 53331750395921) (lf 17114800375)) (node (node (lf 10671546515) (lf 12214689846) (lf 10671546515) (lf 10671546515)) (lf 66524279136297) (lf 68725987057755) (lf 3260675)) (node (node (lf 8191210140077751713934) (lf 138553766936676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 140200551833775) (lf 106993846205060452603936802) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 1679555) (lf 16040911055)) (node (node (lf 1812111379) (lf 12214255651) (lf 1812111379) (lf 1812111379)) (lf 12282388627) (lf 5839151123) (lf 8121024568)) (node (node (lf 7896026205551422750854) (lf 15436636262) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064504349) (lf 123709890863261) (lf 3522835)) (node (lf 55528894341157) (lf 1614019) (lf 1062975421309026468) (lf 3457353))) (node (node (node (lf 110512261111943) (lf 98965710602256) (lf 110512261111943) (lf 110512261111943)) (lf 8707709976289488437388) (lf 7315628109) (lf 1007699)) (node (node (lf 46732801187861) (lf 109962437656616) (lf 46732801187861) (lf 46732801187861)) (lf 134702859460773) (lf 1761367) (lf 2072701)) (node (node (lf 120407194820755) (lf 15772221512) (lf 120407194820755) (lf 120407194820755)) (lf 12685058205) (lf 69825498701911) (lf 3178789)) (node (lf 1026919682631049348) (lf 125908377215173) (lf 13208364209366475784230) (lf 3424599)))) (node (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (lf 819750800968704134) (lf 127008023060679) (lf 909419)) (node (node (lf 112710479126669) (lf 109961632350236) (lf 112710479126669) (lf 112710479126669)) (lf 26941189333009) (lf 16040730831) (lf 1728691)) (node (node (lf 117110136283269) (lf 12080472116) (lf 117110136283269) (lf 117110136283269)) (lf 105015642742935) (lf 1117015867253227720) (lf 14093884496544365527102)) (node (node (lf 34636831121431) (lf 139652339056726) (lf 34636831121431) (lf 34636831121431)) (lf 12819325087) (lf 1843297) (lf 3391797))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (lf 92919873962120) (lf 12101424440460528091144) (lf 16980484301)) (node (node (lf 927837190414786694) (lf 109961766567966) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450129) (lf 14027448465) (lf 17114783975)) (node (node (lf 12282224791) (lf 139650191573046) (lf 12282224791) (lf 12282224791)) (lf 8254890043) (lf 53332555767885) (lf 3375365)) (node (node (lf 53328528777233) (lf 136354877866086) (lf 53328528777233) (lf 53328528777233)) (lf 12819341489) (lf 57731139264549) (lf 3277119))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 1794255) (lf 16040714415)) (node (node (lf 10403094675) (lf 14362001443) (lf 10403094675) (lf 10403094675)) (lf 29140480991253) (lf 14698602707) (lf 8389615707)) (node (node (lf 10067542152) (lf 16643981379) (lf 10067542152) (lf 10067542152)) (lf 68723570810925) (lf 139103053717661) (lf 3326229)) (node (lf 99517413531813) (lf 1613893) (lf 1892455) (lf 3195211))) (node (node (node (lf 13490004101) (lf 109960827043856) (lf 13490004101) (lf 13490004101)) (lf 7449485359) (lf 15906513101) (lf 679987)) (node (node (lf 10182981059645553156114) (lf 125355600674856) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1098981675319574676) (lf 1540278906820018198) (lf 1711436586065690684)) (node (node (lf 981886983952621714) (lf 117661971955796) (lf 981886983952621714) (lf 981886983952621714)) (lf 16980091037) (lf 69825364451415) (lf 3309863)) (node (lf 56628540153895) (lf 125907840311429) (lf 1071983720075411622) (lf 3359067))))) (node (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (lf 88859811084653856798556166) (lf 1630279) (lf 57731273498697)) (node (node (lf 13490266249) (lf 126453501706256) (lf 13490266249) (lf 13490266249)) (lf 12819243183) (lf 15906611405) (lf 2007251)) (node (node (lf 117108525670547) (lf 138549740404776) (lf 117108525670547) (lf 117108525670547)) (lf 34638441930803) (lf 1761493) (lf 1139548161054703804)) (node (node (lf 85837127663781805736280084) (lf 15772319828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298010295745849426076) (lf 140202833862815) (lf 3506473))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (lf 89462576903014139050622984) (lf 7896134315035445444742) (lf 1925347)) (node (node (lf 1171471) (lf 126454307012636) (lf 1171471) (lf 1171471)) (lf 11879702673) (lf 16040845519) (lf 16712114357)) (node (node (lf 47832446984211) (lf 13087719478) (lf 47832446984211) (lf 47832446984211)) (lf 1107989974220161190) (lf 14832853147) (lf 1148553160883421374)) (node (node (lf 86441664369572614550765582) (lf 136354475212896) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12819226783) (lf 12986944728738600452128) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3391859) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 14027399367) (lf 9298226494919463764140)) (node (node (lf 792713258540826760) (lf 126454441230366) (lf 792713258540826760) (lf 792713258540826760)) (lf 3959873587) (lf 14027399313) (lf 16577650871)) (node (node (lf 100615985488019) (lf 14362001475) (lf 100615985488019) (lf 100615985488019)) (lf 12685107355) (lf 68725718556749) (lf 3547567)) (node (node (lf 811043) (lf 16912449643) (lf 811043) (lf 811043)) (lf 1556656) (lf 13134568226422340206628) (lf 3293509))) (node (node (node (lf 40134925950981) (lf 3408255) (lf 40134925950981) (lf 40134925950981)) (lf 15906250925) (lf 1679437) (lf 15973843152)) (node (node (lf 7748434236364146507923) (lf 16643981347) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464596172608782356) (lf 1531274456545771588) (lf 17114833147)) (node (node (lf 10404368998033204142098) (lf 17047249022) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685107381) (lf 9298167940976811278492) (lf 3359007)) (node (lf 125905424130181) (lf 55530236715013) (lf 57731273252903) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (lf 100616656707719) (lf 47833655336967) (lf 57731273269289)) (node (node (lf 24740957921293) (lf 86871887822876) (lf 24740957921293) (lf 24740957921293)) (lf 11745419407) (lf 6376005711) (lf 2023635)) (node (node (lf 14295474325) (lf 13087703092) (lf 14295474325) (lf 14295474325)) (lf 34638307680279) (lf 2040023) (lf 1139544861982818492)) (node (node (lf 121508719730829) (lf 123159664394326) (lf 121508719730829) (lf 121508719730829)) (lf 69823216705567) (lf 140202699579599) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (lf 89464347826477860678582280) (lf 40136939708425) (lf 68726792429613)) (node (node (lf 9961593105863934074886) (lf 139648446742556) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686313) (lf 1712209) (lf 16443547861)) (node (node (lf 47832446984199) (lf 123157516910646) (lf 47832446984199) (lf 47832446984199)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 999886538786652302) (lf 15301697636) (lf 999886538786652302) (lf 999886538786652302)) (lf 140200551866551) (lf 123709958095056) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 936859236700815496) (lf 13503516619794991923246)) (node (node (lf 936845489248239752) (lf 139648580960286) (lf 936845489248239752) (lf 936845489248239752)) (lf 12550840499) (lf 6107603027) (lf 8121024568)) (node (node (lf 118208171532423) (lf 15301640259) (lf 118208171532423) (lf 118208171532423)) (lf 16845856923) (lf 121510733455517) (lf 3178765)) (node (node (lf 29139809902597) (lf 138555109113976) (lf 29139809902597) (lf 29139809902597)) (lf 581699) (lf 130307497435301) (lf 3375433))) (node (node (node (lf 110510650499207) (lf 85771570872336) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 6241755205) (lf 15973613744)) (node (node (lf 46732801122323) (lf 100066832859176) (lf 46732801122323) (lf 46732801122323)) (lf 103915996995749) (lf 1531274456545656852) (lf 17114816699)) (node (node (lf 102814874558611) (lf 125357748158536) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021045) (lf 69825498701915) (lf 3211553)) (node (lf 125906229436549) (lf 97926681079912863791333380) (lf 13208364209916567371814) (lf 3539285)))) (node (node (node (node (lf 106662426886276) (lf 3375461) (lf 106662426886276) (lf 106662426886276)) (lf 127005875364007) (lf 98531217785703672605851654) (lf 66527500509225)) (node (node (lf 86321394720901) (lf 100066027552796) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 5302181903) (lf 2056371)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 11437260579666835947542) (lf 1843401) (lf 1720444884832075838)) (node (node (lf 990895282651873420) (lf 15772336214) (lf 990895282651873420) (lf 990895282651873420)) (lf 69823216607263) (lf 9371954918371161194702) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 44535120437257) (lf 16980484325)) (node (node (lf 113810124972175) (lf 100066161770526) (lf 113810124972175) (lf 113810124972175)) (lf 11879653521) (lf 53331750363153) (lf 16712130791)) (node (node (lf 12282159251) (lf 15772074038) (lf 12282159251) (lf 12282159251)) (lf 66524279119913) (lf 53332555816989) (lf 3293443)) (node (node (lf 18144022470673) (lf 139653278580836) (lf 18144022470673) (lf 18144022470673)) (lf 140200551833759) (lf 15504023779) (lf 3178813))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 1794253) (lf 16040911023)) (node (node (lf 1812127763) (lf 1597475) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 6107586579) (lf 16712122612)) (node (node (lf 1237141) (lf 1925187) (lf 1237141) (lf 1237141)) (lf 68723570860085) (lf 139103322218653) (lf 3178773)) (node (lf 55528894275589) (lf 1630403) (lf 1099004218327990436) (lf 3490121))) (node (node (node (lf 9731907717) (lf 100065222246416) (lf 9731907717) (lf 9731907717)) (lf 1433647) (lf 7315496973) (lf 1007667)) (node (node (lf 46732801122309) (lf 116559507521576) (lf 46732801122309) (lf 46732801122309)) (lf 134702859460757) (lf 47834326425623) (lf 68727732019293)) (node (node (lf 120409073868947) (lf 136352864600136) (lf 120409073868947) (lf 120409073868947)) (lf 16980091061) (lf 53332690001951) (lf 3227941)) (node (lf 1368103) (lf 117111478853765) (lf 131407143297191) (lf 3473751)))) (node (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (lf 1035923583082487942) (lf 118210990497927) (lf 876643)) (node (node (lf 112710479093893) (lf 116558702215196) (lf 112710479093893) (lf 112710479093893)) (lf 26941055115281) (lf 14027448463) (lf 9224480056518695862450)) (node (node (lf 7822230220957683957892) (lf 136351522422836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 135802505322663) (lf 1794139) (lf 1148555360443678942)) (node (node (lf 34636696838159) (lf 125359358771296) (lf 34636696838159) (lf 34636696838159)) (lf 17114325179) (lf 53332690051153) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3309935) (lf 1543577607) (lf 1543577607)) (lf 96768366002312) (lf 12101532526851584983048) (lf 16980484269)) (node (node (lf 927837191354310790) (lf 116558836432926) (lf 927837191354310790) (lf 927837191354310790)) (lf 1466419) (lf 14027432137) (lf 17114783959)) (node (node (lf 14429708439) (lf 13422362691) (lf 14429708439) (lf 14429708439)) (lf 4228341787) (lf 68725987057749) (lf 3416479)) (node (node (lf 1297054836638056464) (lf 138553901154406) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12752224432) (lf 59930162520133) (lf 3350935))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 7315234829) (lf 1925327) (lf 140203773452495)) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (lf 33538930286629) (lf 14430134419) (lf 8389615675)) (node (node (lf 1269787) (lf 16644595832) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 139103053652125) (lf 3211543)) (node (lf 95119098552453) (lf 46734412161093) (lf 61029942616163) (lf 3244363))) (node (node (node (lf 110512261111941) (lf 116557896908816) (lf 110512261111941) (lf 110512261111941)) (lf 7449468967) (lf 14027432077) (lf 1666398938913718322)) (node (node (lf 10537312403) (lf 126455112319016) (lf 10537312403) (lf 10537312403)) (lf 1098977826827436180) (lf 1540282755446259734) (lf 1711436586065559612)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (lf 103915996946589) (lf 69825364418639) (lf 3375401)) (node (lf 56627600613383) (lf 125908377182341) (lf 1108012517094375590) (lf 3391835))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440993) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 47834058006599) (lf 57731273498665)) (node (node (lf 7379454313395251101828) (lf 136349106503696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702671) (lf 14832738445) (lf 2007219)) (node (node (lf 117110136283283) (lf 139649252048936) (lf 117110136283283) (lf 117110136283283)) (lf 31339772796951) (lf 15101255881) (lf 1139548161054572732)) (node (node (lf 85837127663781805736280076) (lf 136353669906516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1564735) (lf 140202699612375) (lf 3522857))) (node (node (node (lf 78582687194285503361908741) (lf 3457383) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 89464347826477860678582308) (lf 8486430125394151096454) (lf 2056427)) (node (node (lf 17043571204103) (lf 15771861020) (lf 17043571204103) (lf 17043571204103)) (lf 1450159) (lf 14966972559) (lf 16980549861)) (node (node (lf 30238650327047) (lf 109963377180726) (lf 30238650327047) (lf 30238650327047)) (lf 1107989974220161174) (lf 14967070875) (lf 9408965512754617893054)) (node (node (lf 105014032031895) (lf 138553498501216) (lf 105014032031895) (lf 105014032031895)) (lf 17114325167) (lf 1585320401457250336) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3424627) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 13490512009) (lf 1957999)) (node (node (lf 936828446616682632) (lf 15771877406) (lf 936828446616682632) (lf 936828446616682632)) (lf 3691405331) (lf 8265082710607389065360) (lf 9372063017957162926262)) (node (node (lf 118208171532435) (lf 14362894422) (lf 118208171532435) (lf 118208171532435)) (lf 16845873339) (lf 51132995575837) (lf 3383707)) (node (node (lf 1351717) (lf 16913358972) (lf 1351717) (lf 1351717)) (lf 1540272) (lf 13134550210374361710628) (lf 3211591))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (lf 12684992677) (lf 5436448837) (lf 15973843120)) (node (node (lf 1220629) (lf 16912449571) (lf 1220629) (lf 1220629)) (lf 11363446580124630417428) (lf 1531274456545771540) (lf 16980599003)) (node (node (lf 87421711769747) (lf 116561655005256) (lf 87421711769747) (lf 87421711769747)) (lf 12685107357) (lf 9298167940976408625308) (lf 3440927)) (node (lf 99517413499013) (lf 55531042086981) (lf 61029808365607) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 56629748359175) (lf 66527500738633)) (node (node (lf 42333143965709) (lf 10469269532) (lf 42333143965709) (lf 42333143965709)) (lf 16040452263) (lf 7449747535) (lf 2023603)) (node (node (lf 12147925125) (lf 109963242962996) (lf 12147925125) (lf 12147925125)) (lf 30239992635415) (lf 1843413) (lf 2089087)) (node (node (lf 846763051944411276) (lf 125358687682646) (lf 846763051944411276) (lf 846763051944411276)) (lf 34638307647519) (lf 122609976598687) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (lf 89464347826477860678565896) (lf 57729796874311) (lf 68726792233005)) (node (node (lf 87420906365063) (lf 10603487262) (lf 87420906365063) (lf 87420906365063)) (lf 11879686289) (lf 53331750412361) (lf 16443547829)) (node (node (lf 10256632915856606773254) (lf 125356540198966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 31339772813353) (lf 1810525) (lf 3227907)) (node (node (lf 999903581552459926) (lf 15772450916) (lf 999903581552459926) (lf 999903581552459926)) (lf 140200551866527) (lf 1859683) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (lf 128655344124076) (lf 12175328519692063703106) (lf 13503584176538449985582)) (node (node (lf 1204243) (lf 11274616867) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 5704933395) (lf 991288)) (node (node (lf 118209782210711) (lf 15302418532) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150620029082) (lf 139103053766813) (lf 3326223)) (node (node (lf 55528894308389) (lf 139654620758136) (lf 55528894308389) (lf 55528894308389)) (lf 680003) (lf 1099008066820260036) (lf 3408201))) (node (node (node (lf 11342520455) (lf 86871082516496) (lf 11342520455) (lf 11342520455)) (lf 15906349229) (lf 7315497029) (lf 15839396016)) (node (node (lf 29139004465157) (lf 11274838056) (lf 29139004465157) (lf 29139004465157)) (lf 103915996995733) (lf 14832804037) (lf 16846119099)) (node (node (lf 120407060603027) (lf 126457259802696) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021021) (lf 53332690034719) (lf 3293473)) (node (lf 810742502202318980) (lf 97926681115943859833552900) (lf 13208337187768711561254) (lf 3359063)))) (node (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (lf 127005338427527) (lf 98531217821735768159698950) (lf 13282196222757367775272)) (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715618958) (lf 14027448519) (lf 1859795)) (node (node (lf 117108525670533) (lf 125356405981236) (lf 117108525670533) (lf 117108525670533)) (lf 11437233557518980268054) (lf 2040033) (lf 1720444884831944766)) (node (node (lf 990895282651824268) (lf 136353804124246) (lf 990895282651824268) (lf 990895282651824268)) (lf 11732696719070832476190) (lf 8265145767599913156766) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 57729796874249) (lf 15906676941)) (node (node (lf 96217938911367) (lf 10603749406) (lf 96217938911367) (lf 96217938911367)) (lf 1450153) (lf 14027448521) (lf 16712130775)) (node (node (lf 14429642899) (lf 136351656640566) (lf 14429642899) (lf 14429642899)) (lf 4228358203) (lf 68725718605909) (lf 3326211)) (node (node (lf 53328528793629) (lf 15435915366) (lf 53328528793629) (lf 53328528793629)) (lf 140200551768223) (lf 1053968771944571074) (lf 3277117))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 4094009381) (lf 1925325) (lf 17114718415)) (node (node (lf 82814444134824463330082835) (lf 13422362659) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482805) (lf 14698586323) (lf 2056315)) (node (node (lf 1237129) (lf 1597547) (lf 1237129) (lf 1237129)) (lf 68723570860061) (lf 139103053717709) (lf 3227925)) (node (lf 88253503491431971867082756) (lf 1728707) (lf 9003074083391570215076) (lf 3539273))) (node (node (node (lf 92918464454789) (lf 9664225296) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 14027432133) (lf 811091)) (node (node (lf 10182836931262867980292) (lf 117659019165736) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 846776247694688404) (lf 1540282755446358086) (lf 68727732019261)) (node (node (lf 981886983952629915) (lf 138551887888456) (lf 981886983952629915) (lf 981886983952629915)) (lf 12684992669) (lf 69825498701903) (lf 3326245)) (node (lf 30239724216359) (lf 125907571875973) (lf 1108016365720846534) (lf 3490135)))) (node (node (node (node (lf 2483134469) (lf 3539301) (lf 2483134469) (lf 2483134469)) (lf 1035927981531652230) (lf 127007083520135) (lf 1007723)) (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (lf 1369121227842879504) (lf 14966972615) (lf 16980582645)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 135802505322647) (lf 104576584825608357357961242) (lf 1148555360443678910)) (node (node (lf 52231030431767) (lf 126458870415456) (lf 52231030431767) (lf 52231030431767)) (lf 12819292335) (lf 1585320401457348688) (lf 3473717))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (lf 96768365985928) (lf 12101532530700077023240) (lf 15906480301)) (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 15101206733) (lf 17114783927)) (node (node (lf 12282159239) (lf 13423370312) (lf 12282159239) (lf 12282159239)) (lf 94905178124558541550665754) (lf 53332555767837) (lf 3449251)) (node (node (lf 303139) (lf 139653412798566) (lf 303139) (lf 303139)) (lf 12752224432) (lf 59930162520101) (lf 3547567))) (node (node (node (lf 40133315338247) (lf 3539325) (lf 40133315338247) (lf 40133315338247)) (lf 11879686309) (lf 1794243) (lf 140203773452463)) (node (node (lf 14161191059) (lf 15301640227) (lf 14161191059) (lf 14161191059)) (lf 33538930286613) (lf 8043744303020015894674) (lf 8523833435)) (node (node (lf 17044376608787) (lf 16912449603) (lf 17044376608787) (lf 17044376608787)) (lf 68723570745373) (lf 9298167940976811344076) (lf 3277079)) (node (lf 125905692598437) (lf 55530505183301) (lf 57731273482279) (lf 3293515))) (node (node (node (lf 11342585993) (lf 117657408552976) (lf 11342585993) (lf 11342585993)) (lf 7449600047) (lf 14832738501) (lf 2023669)) (node (node (lf 12147925139) (lf 11275165736) (lf 12147925139) (lf 12147925139)) (lf 9002857884217955877012) (lf 14430134423) (lf 14020088513050138345532)) (node (node (lf 33537051025429) (lf 125358553464916) (lf 33537051025429) (lf 33537051025429)) (lf 139100905971885) (lf 69825364418591) (lf 3408169)) (node (lf 56628540203047) (lf 7822338331541218279556) (lf 1108016365720617126) (lf 3490139))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 56630151028807) (lf 66527500755017)) (node (node (lf 1155085) (lf 138548129792016) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 1695823) (lf 2056439)) (node (node (lf 10537312389) (lf 100067638165556) (lf 10537312389) (lf 10537312389)) (lf 34638441930775) (lf 1843415) (lf 1139548160517701820)) (node (node (lf 85837127663781805736230924) (lf 138552693194836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 34638576148511) (lf 122610245099679) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3506535) (lf 9463472261) (lf 9463472261)) (lf 89464347790445215167578120) (lf 1646665) (lf 1941613)) (node (node (lf 25840603766799) (lf 136349911810076) (lf 25840603766799) (lf 25840603766799)) (lf 11879702673) (lf 16040714383) (lf 16980549845)) (node (node (lf 47830836371463) (lf 116560447045686) (lf 47830836371463) (lf 47830836371463)) (lf 1107986125593821334) (lf 14698569883) (lf 3162371)) (node (node (lf 105014031999119) (lf 139653010145376) (lf 105014031999119) (lf 105014031999119)) (lf 17114325151) (lf 1585320401323032608) (lf 3424567))) (node (node (node (lf 79187223900077411688054791) (lf 3506547) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1532077) (lf 14027399365) (lf 69826438291535)) (node (node (lf 936845489248256140) (lf 136350046027806) (lf 936845489248256140) (lf 936845489248256140)) (lf 92484965266054652776169490) (lf 1728595) (lf 2039929)) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (lf 12819325083) (lf 68725718556701) (lf 3457287)) (node (node (lf 29140078370853) (lf 17046683755) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 13134568224772871192612) (lf 3227975))) (node (node (node (lf 9731907719) (lf 3506559) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 6241787981) (lf 130857723101360)) (node (node (lf 29139004465171) (lf 17046683683) (lf 29139004465171) (lf 29139004465171)) (lf 11363464594523139899412) (lf 1531270608053633044) (lf 16980598971)) (node (node (lf 102815008792731) (lf 117661166649416) (lf 102815008792731) (lf 102815008792731)) (lf 16980091067) (lf 1826911) (lf 3490079)) (node (lf 125906229502117) (lf 55531042021381) (lf 61029808136231) (lf 3473749)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 56630687948871) (lf 66527500738601)) (node (node (lf 24740957888517) (lf 92369446043676) (lf 24740957888517) (lf 24740957888517)) (lf 12819226767) (lf 6375989319) (lf 2056419)) (node (node (lf 14295408773) (lf 116560312827956) (lf 14295408773) (lf 14295408773)) (lf 34638307581975) (lf 1745097) (lf 69826438225983)) (node (node (lf 990878240020267148) (lf 126458199326806) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823216672815) (lf 140202699579551) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3260781) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 57729259986953) (lf 13429720636300764741676)) (node (node (lf 96216999387271) (lf 92369580261406) (lf 96216999387271) (lf 96216999387271)) (lf 1450157) (lf 53331750395977) (lf 16443416757)) (node (node (lf 10256777031044682629126) (lf 126456051843126) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 66524279136309) (lf 53332555817045) (lf 3252619)) (node (node (lf 999903581552427150) (lf 136354743648356) (lf 999903581552427150) (lf 999903581552427150)) (lf 105015642808479) (lf 6913040483) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 1695949) (lf 17114718439)) (node (node (lf 1543675923) (lf 12080021539) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 6107619411) (lf 8121024568)) (node (node (lf 118209782145159) (lf 15435874371) (lf 118209782145159) (lf 118209782145159)) (lf 1548349) (lf 139103322218709) (lf 3522833)) (node (node (lf 55528088969221) (lf 139654889193596) (lf 55528088969221) (lf 55528088969221)) (lf 811075) (lf 1099008066820260004) (lf 3424585))) (node (node (node (lf 13490004103) (lf 92368640737296) (lf 13490004103) (lf 13490004103)) (lf 15906218125) (lf 5167947789) (lf 1007715)) (node (node (lf 46731190509573) (lf 13087604776) (lf 46731190509573) (lf 46731190509573)) (lf 103915996881045) (lf 9003002017000365523092) (lf 9372081034554964132026)) (node (node (lf 102815008776339) (lf 13422649416) (lf 102815008776339) (lf 102815008776339)) (lf 12685058221) (lf 53332690001999) (lf 3326241)) (node (lf 1026915284316102788) (lf 125907840344261) (lf 13208364209916567142438) (lf 3408215)))) (node (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (lf 127005875298439) (lf 127007486189767) (lf 893035)) (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 14966989007) (lf 1859763)) (node (node (lf 117110136348821) (lf 126455917625396) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 2040009) (lf 1720444884026638398)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 12819325111) (lf 9371954918371161129118) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (lf 96768366002340) (lf 12101532530700077023300) (lf 15906676909)) (node (node (lf 113810124955783) (lf 13087522846) (lf 113810124955783) (lf 113810124955783)) (lf 11879653521) (lf 15101206735) (lf 16712130743)) (node (node (lf 10671546503) (lf 138550679928886) (lf 10671546503) (lf 10671546503)) (lf 4094124083) (lf 51133398294557) (lf 3350935)) (node (node (lf 53328528793617) (lf 15772467302) (lf 53328528793617) (lf 53328528793617)) (lf 9371806279240076607646) (lf 1876069) (lf 3326269))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 1695939) (lf 17114718383)) (node (node (lf 10134659219) (lf 14227767331) (lf 10134659219) (lf 10134659219)) (lf 33538661834773) (lf 14295916691) (lf 8523849851)) (node (node (lf 1220745) (lf 1925315) (lf 1220745) (lf 1220745)) (lf 33538661785629) (lf 121510330736797) (lf 3277077)) (node (lf 88255274378863047984037892) (lf 1859779) (lf 1099008066820014244) (lf 3162443))) (node (node (node (lf 11342520453) (lf 13087408144) (lf 11342520453) (lf 11342520453)) (lf 4228259887) (lf 14832771277) (lf 811059)) (node (node (lf 10182981046450943836164) (lf 123156577386536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1098981675319574692) (lf 1540282755446358038) (lf 1711436586065690716)) (node (node (lf 981886983818403986) (lf 139651399532616) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980091053) (lf 69825498701855) (lf 3227943)) (node (lf 30239321546759) (lf 125908377247941) (lf 1108016365720846502) (lf 3539287)))) (node (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 127008023109831) (lf 1941739)) (node (node (lf 918828891648401540) (lf 123155772080156) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702697) (lf 16040714439) (lf 16712114405)) (node (node (lf 30238650327059) (lf 139650057355316) (lf 30238650327059) (lf 30238650327059)) (lf 135801968320663) (lf 14967087323) (lf 1148555360443547838)) (node (node (lf 86441664369572614550798358) (lf 15033262176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819292319) (lf 12986944728738600452128) (lf 3506485))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (lf 368675) (lf 12101532530700077006856) (lf 139104127590605)) (node (node (lf 82209907356971112272592904) (lf 123155906297886) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3959857203) (lf 14027432081) (lf 16577781975)) (node (node (lf 14429642887) (lf 14227767363) (lf 14429642887) (lf 14429642887)) (lf 12819341499) (lf 68725987057741) (lf 3482023)) (node (node (lf 319523) (lf 16643981419) (lf 319523) (lf 319523)) (lf 1556668) (lf 59930430971973) (lf 3178821))) (node (node (node (lf 40134925950983) (lf 3359103) (lf 40134925950983) (lf 40134925950983)) (lf 12685025453) (lf 1925339) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 1744981) (lf 8523833403)) (node (node (lf 32437673631771) (lf 16913031292) (lf 32437673631771) (lf 32437673631771)) (lf 11658617006051033448476) (lf 8265136760400524181660) (lf 3326235)) (node (lf 99517145063557) (lf 55531042054213) (lf 61029942616135) (lf 3342667))) (node (node (node (lf 13490069641) (lf 123154966773776) (lf 13490069641) (lf 13490069641)) (lf 7449468943) (lf 15906480325) (lf 2056437)) (node (node (lf 14295408787) (lf 15771959336) (lf 14295408787) (lf 14295408787)) (lf 1098981675319459988) (lf 14967038151) (lf 1711436585126035516)) (node (node (lf 51129237069845) (lf 126458065109076) (lf 51129237069845) (lf 51129237069845)) (lf 139100905971869) (lf 69825364353055) (lf 3424553)) (node (lf 56628540137479) (lf 8412634141899923931268) (lf 9076870067985174806694) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d24e8c40909e9 0x124e9c40f0ade 0xca24eac1230256 0x2012190c3210d1a) (w 0x1a1417f4329909a 0xb2419242f585ea 0x44c0ef82f493af 0x276636b87148227)) (q (w 0x132427b49db8722 0x994133818c93bb 0x1bdc33884e293bf 0xe6c1d2824c93c3) (w 0x2796338871493c7 0x27a40ac8571029 0x19fc38349e78902 0xdc417c47078e16))) (q (q (w 0x27a643087ec8e17 0x10ec27d89eb8f96 0xc524f6c4090c16 0x20943d585ed0cee) (w 0x1fcc3fa873f0e82 0x102430581f909f6 0x27be43087a28e7f 0x21524f8c57713b5)) (q (w 0x27d640189f390ae 0x27e62d089f78dee 0x175a4fdc6290a7e 0xc422e8c5d10d02) (w 0x75c121838f03ea 0x1ca439787710f16 0x175e00287270e5a 0x17da3b8c2930171)))) (q (q (q (w 0x1c6a4fec68d0d2e 0xc4a4ffc68b0d22 0x21943d587150ce6 0x1fc43fa873d0e82) (w 0x280e33c84f69403 0x4a4502c2bd0625 0x282626484e4940f 0x214c505c86110bd)) (q (w 0x283e37d8715141b 0x4a508c6d70afa 0x13e2509c131026e 0x285e2648a158252) (w 0x4a42be8a0109ed 0x19f417c4a198992 0x247431989149437 0x1a8c35489ca943b))) (q (q (w 0x28863438700943f 0x288e1cc83a30499 0x2592512c6d50e31 0x2612513c5110a2e) (w 0x289c4b98a298a1e 0x145c28a89689457 0x268c2898972945b 0x143c4874a2f945a)) (q (w 0x1c12519c90d1463 0x21843f04a358dc6 0x21443ec4a378fda 0x20be41c882e9473) (w 0x23da51dc3a70351 0x28d251ec8f30a1a 0x200251fc3730d52 0x290e42f8a4190c2))))) (q (q (q (q (w 0x28dc2734a458b4a 0x292626484f5148f 0x21063a288410cf5 0x25ea1dac3b50499) (w 0x2592525c9690a1e 0x292c526c5130a1a 0x2946426879a949f 0x294e4b485091315)) (q (w 0x294c283851312cd 0x29561d3871e94a7 0x295e412883f0fe5 0xc8252cc9ef0f2d) (w 0x19d42e24a5b8766 0x1af41d9832494bb 0x298642b87e294bf 0x18cc2e64a639006))) (q (q (w 0x290652087ec94cb 0xcbc1724a678b3e 0x29ae52084f494d3 0x201a536c4190bf5) (w 0x1b0c19248079012 0x29c642687e494df 0x1c0a539c6710e21 0x26b41264a758dc6)) (q (w 0x249a53bc1d903c2 0x266a53cc9250a1e 0x1d6c0964a7b8c02 0x2244088889a825b) (w 0x29f6154824c8eb7 0x29fe48685171235 0x2a064c189e31311 0xc42541c2b50789)))) (q (q (q (w 0xaf45344a858f46 0x1ac435a899894d3 0x23cc08888e8950f 0x2594088890c9513) (w 0x1a8c34e891c9517 0x246c0888984951b 0x2a463198706951f 0x2a4e34e86a71309)) (q (w 0x1f7254ac3730e0d 0x90c226878f0ffe 0x1aa434e891a952f 0x2a6e10583269533) (w 0x41454ec2cd05f1 0x2a8615a83bc953f 0x1992551c1d905e9 0x2a9e3198aa58cae))) (q (q (w 0x1aa4554c3730e09 0x2ab606c811a9557 0x1e42557c3a70785 0xc923c8c2430e6e) (w 0x82c1904ab18d7a 0xcbc3664ab3873e 0x2ade07d8158956b 0x243a55cc6e70499)) (q (w 0x1d6e3ad81090216 0x93255dc2c905f1 0x215c3cc4abd84ba 0x2b064ad8012957f) (w 0x1c1a561c6830e09 0x1e7a31cc55b0c72 0xb94562c7e91012 0x2652564c4e7158f)))))) (q (q (q (q (q (w 0x259a565c5090a2e 0x2b2e56589730a16 0x2064566c83f0fcd 0x2b462e284e7159f) (w 0xc82569ca630b4d 0xeac1264ad5840a 0xb9c33c84e895af 0x2b4e56984ea95b3)) (q (w 0x8f256dc8090fd1 0x2b7e0f08add856a 0xe64570c2630499 0x218440f4ae38746) (w 0x1c52573c81315cb 0x1a641934ae98dba 0x2b9c2f64aeb8d16 0x2bb6319866495cf))) (q (q (w 0x8ea3c7c78f0485 0xaac11e4aef841e 0xaa40ec823c95e3 0x2bd615a83c295e7) (w 0x217c57bc9e509ed 0x4a57cc7450fda 0x4fc09a88b7916e 0x9a43324afb8276)) (q (w 0x4a57fc23d15fb 0x8ea580c13d0266 0x2c0449c4b03856a 0xde41e24b0592c6) (w 0x29465288858960f 0x1bea584c84d10b1 0x6e42d14b0b8a82 0x2c3629686fa8b47)))) (q (q (q (w 0x2762506ca0d0df1 0x283a42fc74510be 0xa041dd4a0f8dae 0x215c3be4b0f8512) (w 0x14942c947998f32 0x6bc0d4849d1623 0x1bb6376869a9627 0x20d258ac67905c5)) (q (w 0x28e6325844d1472 0x219458bc84d0fe1 0x1f3e42687ce9633 0x169421e8b1b900a) (w 0x2c7e371871a963b 0x1e9e432884d0f4d 0x1cb2590c7150622 0x143c58b239096))) (q (q (w 0xdac1be824c964b 0x1459187da86d7 0x27dc2ce4b23889a 0x1cec42a86fa93ef) (w 0x2ca64fa86fa964f 0xaf41704b2b8b4e 0x2cbe16482fa965b 0x1f32598c57109e9)) (q (w 0x14aa599c7e310ae 0x173a295c1690a9a 0xaf4188463f8c7e 0xdb41c0824c966b) (w 0x2cde0e685c48703 0x1cd259cca430e29 0xb3407147358e6e 0x1d2c42787d68e6f))))) (q (q (q (q (w 0x201c2ce474b889a 0x27c42bb8b3b90ce 0x2cfe40487f4967b 0x40454e4b418f56) (w 0x2d0e0e68224953b 0x1bda5a2c2cf0499 0x3c42724b478dae 0x1b5c37d4b498a7a)) (q (w 0x15dc1c88b209697 0x27d42d34b4d8dae 0x73430885c493eb 0x2d461cb83be969f) (w 0x1682535ca6b0b41 0xd3c1e04b5394c6 0x2d5e26484f496ab 0x199424a863d08c1))) (q (q (w 0x168231ec3d30cd6 0x98c3314b599652 0x29042d04b5b8cd6 0x19fc27f871a96bb) (w 0x2d6c3214b5f8da6 0x1bac1264b5b8cc6 0x2d8e5a0831496c3 0x19923e9c8090fa5)) (q (w 0xdd45114b658c4e 0xefa5b3c3c50786 0xaa41268a2306ca 0x2dae1ef84e296d3) (w 0x1b4a5b6c4ab0b4d 0x29c442c4b6f8d46 0x1bdc5b9c4eb16e3 0x173c2e9862707b2)))) (q (q (q (w 0x1bec33884e496eb 0x1cf43a088590fd2 0x123a0c79b0f3e 0x2a12397c72f0e5a) (w 0x1f9427247458e8a 0xb8c42c86790e7a 0x173239ec7410df6 0x28dc598479b8d3e)) (q (w 0x198a3f2c4c909ca 0x12ac33144c5898a 0x19ac23c8642950b 0x13643764b778cca) (w 0x24341ef89148ddb 0x2dee3c8883c96f3 0x2df649683df1249 0x199a5bfc46d0ded))) (q (q (w 0x2d141924b818956 0xdc2004b838426 0x2e1e16482f6970b 0x1dfa5c4c4b310e1) (w 0xd2434d43298652 0x84c1268b83059e 0x1e163a187848eff 0x9323d6c7430f59)) (q (w 0xe143894b8b8412 0x2e3e0b38192971b 0x90a3a1c7430f41 0x189c37b47a1964a) (w 0x2e460f38b86964b 0x90a5c9c74105c5 0x2dc4272478b8f16 0x11325cbc6f7172b))))))) (q (q (q (q (q (q (w 0xd8c1264b998fb6 0xdec1b4824c9737 0xdee33886fa86d3 0x1cec3f1885509c6) (w 0x215640a87cc8e77 0x1f425cec26505f1 0x19042e74b9f907e 0x2e8e29c84e29743)) (q (w 0x1c9e39487270009 0x1a7c54681cd1361 0x22a429e84e48e53 0x2e9e4f48796974b) (w 0x13e23c0c83f0f01 0x18945b04ba996c6 0x2eae5a688bc96c3 0x2d762b88b5d1661))) (q (q (w 0x2cc25d6c6e30e39 0x14f44494baf8992 0x2ece15e83149763 0x28425dac3fb0ba5) (w 0x18441144bb78722 0x5940c84bb9839a 0x2ef604b80c69777 0x2efe27d8a410b49)) (q (w 0x2f0647a85711209 0x40c5e1c16501c5 0x2f1e35986d2978b 0x14f43f24bc9951a) (w 0x172431386629797 0x2ebc3f688611026 0x273c39483df0c22 0x265c4ba89031362)))) (q (q (q (w 0x1a7434f871b130e 0x127424a86d30cfe 0x15c1e984030846 0x83435985f30a16) (w 0x2f2e0788bca979b 0x2f325e7c11d02b1 0x1dea5e6c5110a2e 0x1e8e3d18bd190c2)) (q (w 0x28625e9c07d0191 0x5a40c84a198722 0x4a458988c897ab 0xcb438e8ba9023a) (w 0x864481828b0512 0xaf402b840303e6 0x23225ebc997126e 0xe141c883c316d2))) (q (q (w 0x212c39689d5062e 0x14e4079844d0fb6 0x138c27388a90a5e 0x20243f087ab1692) (w 0x2ebc3f687f510c2 0x121c24e871b139e 0x145c4ba842307be 0x1acc0f98bd70412)) (q (w 0x17cc02b83d30806 0x2574472867f0b32 0x1a7c4d889c51386 0x2f3449b8bc9057a) (w 0x1a844c389970992 0x1cb62858bc70d3a 0x1f6e1ad80f11725 0x13924eac05b0879))))) (q (q (q (q (w 0x1d041734b6981ca 0x2f360da8b589793 0x70c5bd4bd786b6 0x123413e867b0c96) (w 0x185c12c835305ae 0x1bec2ce871113b2 0x200443288470dee 0x2184426880910a6)) (q (w 0x1f943f687f10fea 0x14ec36b84c9175e 0xaf45a64b7b8ae2 0x2f6e257859c97b3) (w 0x5625eeca410b39 0x2f8608e8bdf80b6 0xa2c05c4be381ca 0xc5c5a084f897cb))) (q (q (w 0x2e6e1b78b9a9683 0x4a445d4be785f2 0x2f4e15b8bd297d3 0x2d625f5c0e109b9) (w 0x1b5c2a08bed8372 0x113c24a8b5a97df 0x142c28b842308b6 0xf4c35986d30d3e)) (q (w 0x1cb437885f300ae 0x2d6e24a866a8e5b 0x108a5f8c515134d 0x19fc28b871b093a) (w 0x2fc41e986d316be 0x1cb42f986b300ae 0x1bfc5b884e2893b 0x1f6e2a387da96bf)))) (q (q (q (w 0xc925f9c8611025 0x2dc437d4bf58272 0xd6c07885471412 0xe440948b4097ef) (w 0x19ac23c866497f3 0x2ff614580ba97f7 0xf125ffc25d03dd 0xcc0f78c0184ba)) (q (w 0x19bc38c4c0385f2 0x2fac34d4c058bd2 0x189422f862312ae 0xefc1518b9a97d7) (w 0x151c5044c078786 0xf1415689e29813 0x97417b4c0b877e 0x303613187030d26))) (q (q (w 0xefc60181e71445 0x151c2724c0f85ee 0x57c0b08a969823 0x1acc2d985fa9827) (w 0x2cce599843e982b 0x2732584cb09102d 0x28dc2724c178afa 0x27145cd4c1993ba)) (q (w 0xdd41264c1b86e6 0xf642ea4c1d86ca 0x2e565ca86fa983f 0xbda610c6d70a8e) (w 0x308e12382cb03de 0x2082601cc0305ed 0x15c1934c2590ae 0x215421d4c2780aa)))))) (q (q (q (q (q (w 0x191c3248a9690ab 0x30ae33a85ec9853 0x17da616c9eb0875 0x28dc27c4c2f8b66) (w 0x30c626484091412 0xf0a619c57d13b5 0x2e6c5118c35854a 0x17b261cc36f186f)) (q (w 0x1fd433b8809104e 0xd6c2a38ad88feb 0xe7460e4ad981e2 0x2d4261dc3c3078a) (w 0xabc152824d183a 0x1fd45a04b519876 0xdbc60747f589f2 0x2dc437e4b419446))) (q (q (w 0x205a61ec4e9181f 0x2c242e14817909a 0x30fe31581c90dfa 0x300a620cacf0b81) (w 0xabc5114c4386e6 0x2092622c3bf078a 0x30943f14825907e 0x13245bc84e6984b)) (q (w 0xd7461f4c47884e 0x207e5e8881e86bb 0x86a5d3cba705cd 0xc8c1928281027a) (w 0x24e4196891e97a3 0x21343f884f6987f 0x312e2a38a109893 0x57405280a70f41)))) (q (q (q (w 0x6cc0cf81a302be 0x31266248864814b 0x17fa626ca3709c5 0x2b62627c6450806) (w 0xc9a56cc7e70f3a 0x2062628c1f3023a 0xa041e14c53907e 0xdbc5cd8a2318ab)) (q (w 0xf141568a2298af 0x2c414a4c59877e 0x2e6c62b8a230546 0xbe214acc5906de) (w 0x93262dc7050d26 0xe5c1ce8c5d855e 0xb9a62fc3bf078a 0x2d3c40486770f3e))) (q (q (w 0x20fc27188190fd2 0xf7c56c854701e2 0xa9460e47e9839a 0xe5c12648199876) (w 0xd32631c1e718c3 0x2c644ee4c6582ce 0x1af41d083229633 0xa401582f498cf)) (q (w 0x31a60b381908053 0x25b2635c6090d91 0x2faa636c6130c12 0x50462a8b9b0a1a) (w 0x1b2218fc2c9063e 0x144c3608c6f98da 0x2e6a18fc31f13ae 0xc7c4998c7198aa))))) (q (q (q (q (w 0x2704638431f8662 0x86218fc3bf063e 0xbe40ac82c90096 0x31ce15783c498e3) (w 0x27045cd82cb049a 0x151c38289ca98eb 0x21843f08a090a5a 0x4a42be89dd0fda)) (q (w 0x93446389cd0692 0xf1412e8a2313c6 0x24d463a82f71382 0x2a3c07289c11736) (w 0x265408488a705aa 0x30041264c778a0e 0x31c463b8b87072e 0xa244e08b9b043e))) (q (q (w 0x31e6029821898ef 0x1c0a18cc2890632 0x184c3644c7b8c66 0x144c63fc92518fb) (w 0x187c38189c49903 0xf1412e824d0c4a 0x1372641cc1b170e 0x188c4ab869b0a0e)) (q (w 0x974126862508be 0x2e1c1e280fd0222 0x264a4abc2c918e2 0x143428389831896) (w 0x2e6c45289c9118a 0x320c4ab834f06e2 0x25fc264898e914b 0xe5c18d88a4918b)))) (q (q (q (w 0xcc4640839f0742 0xe14144831918ee 0x2e1a18dc21f063e 0xc7e1268b9b1802) (w 0x22964ca8c7d14a5 0x293a4abc5070b32 0x255c264898518fa 0xc7a4abc50d0b32)) (q (w 0x31bc1ce83971382 0x2fcc3f6431f8a26 0x10241ef84f90b8a 0x7ac4d78bf38b5e) (w 0x26144dc8ac10c16 0xbec0e28c6f145e 0x47409e81530266 0x14342cc831f0642))) (q (q (w 0xc6c16489570a26 0x54c5f58be6863f 0x1b041918327073a 0x143418d82c9063e) (w 0x312c4e5431b8a0e 0x26144e688c7114e 0x2f9e1988c7e863f 0xe144f18a23063e)) (q (w 0x27041988932863f 0xd2463d8c029267 0xa0c606824d0596 0xa0c55e4beb878a) (w 0x2f9e2898be6957b 0x4a42be8b191865 0x42460888a69633 0x1342fd4c0181ca)))))))) (q (q (q (q (q (q (q (w 0x312e1a48c7a9807 0x310c1e282f7157a 0x1f8460089cb06e6 0x15f44ee87ed10c2) (w 0x26145a088c70252 0x2d064e689350a1a 0xbb41e2828318b9 0xbb610f8b410596)) (q (w 0xf1412e8c7505ed 0xbb44f183a506de 0xf1412e82fe85db 0xb2c55e4b4186de) (w 0xf1417c82ff1887 0xdcc1b8831e85ff 0xbb45a082ff069e 0x24cc289850d17ce))) (q (q (w 0xc7e1528b9a85db 0x6ba5a0c3bf0786 0x24cc5a04c5d8ace 0xbb64ab831b05da) (w 0xc6e511836f1889 0x166428382ed1149 0xdcc5f583be85db 0x272a4abc937114b)) (q (w 0x87c4ab8331114a 0x1c4a452c5151266 0x28dc4ee495790c6 0x17fc347871c9683) (w 0x1a5c17b4beb8d72 0x315c2fd4c6f8d02 0xbd40f28a2298af 0x197438d4c71877e)))) (q (q (q (w 0x159c2be89b9139a 0x1fbc50b89dd0812 0x151c27187e310ae 0x13241b88b9b114e) (w 0x31de5ff82f498eb 0x284c4638c75078a 0x4744d783df12b6 0x54461c8c709427)) (q (w 0x54c5098009000e 0x141c4ca8935043e 0x1664517850d130a 0x31c6327871a9427) (w 0x26e42b3857d139a 0x31fe0948c3113ba 0x1fbc63f8c45118d 0x229c3f1854710ae))) (q (q (w 0x39408482f31802 0x1ab42648a1302b2 0x26144ca867d0cfe 0x143428382ed145e) (w 0x145449a89330b32 0x1a0434b82fa85e7 0xf0c143871c8fc7 0x31da600c9e31427)) (q (w 0x174a63bc3c50052 0x13043354c7f8fc6 0x1cd639a80049903 0x60c0c3808b1825) (w 0x4a45a04c838366 0x17ea5a0ca090afa 0x2732642c5b30d7e 0x4a463a4c219842))))) (q (q (q (q (w 0x26bc1ef8c57118e 0x315e20489b90806 0x151c3e88acd09c5 0xdc462b88a70876) (w 0x31dc4d783df0992 0x1a0435689af0c22 0x26144ca867d0cfe 0x141c1768a2f02ae)) (q (w 0x24d4179805b0a1a 0x1454499821f0b32 0x1f46032843e85e7 0x30d2499c60f0d91) (w 0xe141df4acd93c6 0xbce5f382f298af 0x1aa450f8331126d 0xc8a179c2f3114a))) (q (q (w 0x317a452c39d18aa 0xb244528be79736 0x1454176867d1382 0xe5c55e4c7585e6) (w 0x2f9c49989ac98ef 0x1ab433e82c9114a 0xbcc28a8c7505da 0xbce10b832685db)) (q (w 0xf141e1839d1735 0x31d620487f497cf 0x322643cb19118d 0x193c10d4c89815a) (w 0x1c7419186571917 0xeac1a28c8d8d7a 0x2b5e1d88ad6991f 0xbea648c5470df5)))) (q (q (q (w 0x67a649c6ad03d6 0x1d9427384e302fe 0x1fc4430884d0fc2 0x13241ef84f70fda) (w 0x1d96146832282ff 0xb244eb8289064d 0x32562d785ea8fe3 0xbea64bc6c113ad)) (q (w 0x1c0a84b9d973a 0xd1434d4c998012 0x327614083209937 0x17b264fc02f0329) (w 0x275a650c4090b5e 0x1c72651c3a10d7a 0x13c0614ca596c2 0x288c1e14ca78096))) (q (q (w 0x208e42688229953 0xd9c126839d1869 0xfbc2e64cab86ee 0x144c4864cad8c6a) (w 0x32be17683330c26 0xb3c647813d0649 0x97c1d082a5049a 0x32c61438b60991f)) (q (w 0xf0a657ccaf0d91 0x14344874c8f991e 0xddc1b3824c9967 0x32de4998914996b) (w 0x32bc4e08cab1395 0x32ee0788c109973 0x32f6122824b0705 0x13244ee8a371975)))))) (q (q (q (q (q (w 0x4744e08819114e 0x246c09c88c70afa 0x32e665782ed1972 0x1d8c43087e109c9) (w 0x154c45380f1014a 0x25644df87070a5a 0x2762052c4c911c6 0x221405289cb1892)) (q (w 0x93412782ad04c6 0xefc1c28397073a 0x27042be8cb9078a 0x231c08e82ed1236) (w 0x256c58080150272 0x2eb2052c4c9195e 0xefa143ccb5050e 0x2944e683a1191e))) (q (q (w 0x29665789c1043e 0x26123b1c5b30be9 0x29665780a50a1a 0x256e1ce8c9d0785) (w 0x2c0612f82cf0705 0x1b5c2868bf71309 0x307465a88a71396 0x246c052895b1382)) (q (w 0x3062624ccaf05da 0x312462f4c198992 0x2c02624ccaf1382 0xf0c1928c1d196a) (w 0x31244e683a1077e 0x32bc17689c112b6 0x27ac21e40a5814a 0x229c65d89ca93d7)))) (q (q (q (w 0x1f841528c1d196a 0xefc1e187ed10c2 0x270408e831d09f2 0x132436089b90812) (w 0x1fb61cf8320863b 0x272c580c6d717ed 0x270460e8cb5114e 0x270418e895b18be)) (q (w 0x28bc4c286bd139a 0x246c2cc80a50a1a 0x2652052ccaf05da 0x145465780a50a0e) (w 0xc763de8768814b 0x241a3b4ca0d13b1 0x24d2506c91b0662 0x2834624c333065a))) (q (q (w 0xbb40528515141b 0xbb636b8712814b 0x1c8c38f865716c1 0x24da1dac3b5191f) (w 0x317a64ec8c90252 0x31ca18fcbe7063e 0xeb438f4be786de 0x1c0a639cb61049a)) (q (w 0xbe417f86930c3e 0x1c8a17fc373077e 0x24ba390c7210d0e 0x26c2391c8c30252) (w 0x542657c97507be 0x276265cc2c9059a 0x99c0f74cbf8afa 0x129c3b84cc1805e))))) (q (q (q (q (w 0x279e01889e68ee3 0x2f925fec04f17f9 0x18943774be5809e 0x197e310865e8ddf) (w 0x16d2212c3d30849 0xf4c21145b587ae 0x13761ea84dc8847 0xffa1fec3d107f9)) (q (w 0xf4420043ff87a2 0x190e30f86428803 0x2e12661c6a3170d 0x1a743944b8587a2) (w 0x2cbe3518b2e8e53 0x1c2a662c6b716dd 0x185c3184cc78212 0x18be30b862e8c63))) (q (q (w 0x80250dc68d1435 0x6fc1014201837e 0xb1e0e082c68407 0xfaa1f6c3c907d9) (w 0xf2c20a43eb8792 0x104e1e58412882b 0x19320eac1bd03a9 0xf241f4464d8c32)) (q (w 0x192e30c864a87d3 0x75a2d8c61b0b61 0x52455941d7837a 0x2ace0388aee8293) (w 0x2e8231fc6a50c7d 0x1adc5fa4ba18d4a 0x2ed63558bb497eb 0x3032650c6031941)))) (q (q (q (w 0xaac57f4c0d86fa 0x2e0e3608b8295ff 0x2f5a124c2490c79 0x1864614463d8a82) (w 0x1dfe360877e97af 0x122ebc1bd0bad 0x1cac00247338e66 0x1639880048e57)) (q (w 0x11a012c7390049 0x1d2402347318e8e 0x3563a880d4808f 0x90a39cc7870485) (w 0x1e3412147478f12 0xb1e3ca82c68487 0xcf23a4c7af0679 0x1f5c226433d8f62))) (q (q (w 0x1e1e3ec844c8ea3 0x11323c4c7dd0899 0x1fe428e444d8fbe 0x1e563fd851c8f1b) (w 0x16c228ec7fd0a39 0x20442d847af901a 0x16c640785b08f63 0x19ea3ebc8430cf5)) (q (w 0x212433d47d9908a 0x19ee423867a8fbb 0x1e323a4c8610e91 0x215c19e478d90c2) (w 0x1e5642b8794867b 0x1cc23ebc8570fad 0x21343ec4731907e 0x1d9e40487668fb3))))))) (q (q (q (q (q (q (w 0x1d8228ec8090a39 0x1ef43a747618f7a 0x11e3de80468e9f 0x1ce206ac7bd01a9) (w 0x213c3a84739909e 0x1cae428872a8ea3 0x1e1a3a3c8510e8d 0x212c3aa478790a2)) (q (w 0x1dce42587728eab 0x1f023bbc84b0eed 0x212c3e347bd9096 0x1f1e425882a8f83) (w 0x123d7c84b0f5d 0x20e412140059072 0x1db63ff876c8487 0x1cca3e1c7ff0f85))) (q (q (w 0x1ffc3c447338ffe 0x1d363dd874c8f13 0x1d7a3bac7bb0ee9 0x1eec3ac475f8f76) (w 0x1ede3dd87b68eb3 0x4a3b7c7bb0edd 0xf54009445788ae 0xf461e8801287ab)) (q (w 0x4a3ddc8d30025 0xf1c00947df92aa 0xf4e1e98012878f 0x4a1ebc3d70025) (w 0x1174009445188a2 0x1fe6477801288bb 0x4a3fdc94d0025 0x250400947fd927a)))) (q (q (q (w 0x20264af80128fff 0x4a406c9630025 0x248c009480f928a 0x20ae4a880129023) (w 0x4a41cc9490025 0x21dc009483f9216 0x4e44b80129087 0x1182008c01108c1)) (q (w 0x3c230400b8016 0x11860e187b0801f 0x1eba2d8c1c30b61 0x1aa460647af8386) (w 0x21165c183208f63 0xa1a423c6070d91 0xd6c3f442878772 0x21263018bf28fd3))) (q (q (w 0x25aa425c1cd0b91 0x7ba426c6130c1e 0x213e17d8b9d0056 0x2c00780111581) (w 0x4cc1e848519382 0x4cc5604857827a 0x1b042fd4861827a 0xc4a44bc20d10ef)) (q (w 0x23be43488d38f5a 0xaf41c88c33065e 0x9740f8490b8252 0xcbc36549238472) (w 0x78416682fa927b 0x251656b8ab09283 0x1a14646813d1561 0x11b454b49498cfe))))) (q (q (q (q (w 0x170c2e2861704a6 0x24342048916929b 0x2556327866492a3 0x13ec268840b0e5d) (w 0xf7c4bb495f89ee 0x77c17d49639366 0x25dc30689b29707 0x230430688b897e7)) (q (w 0x24b43068924981b 0x25f430689649853 0x24343068914991b 0x26c430689749993) (w 0xc8c1d58abc9997 0x193c4fe823b0472 0x1fe2666c20d0d7a 0x20fa667c13d0266))) (q (q (w 0x2d82668c13d0266 0x1c742fb86370412 0x16cc35c864f12aa 0x32c612f8cb099a7) (w 0x32d414383a50785 0xa8c1568c60850f 0xf0a66ac3c5077e 0xa1c1df4cd7873a)) (q (w 0xa0c14780c299b3 0x337601982f699b7 0x934611cc230596 0xf141df87b10506) (w 0x1efc1f44cdf85fe 0xbd4660819499c3 0x13342658b229983 0xbd40e285c49647)))) (q (q (q (w 0x13ac27180e50cea 0x3396530881519c7 0x1c1c38282631571 0x1cf43398b929573) (w 0x2e4e371871e8e7b 0x337e1b986a919bd 0xbe4019826903dd 0x1c1c382869305ee)) (q (w 0xb2c61182f899cf 0xab4151824c9847 0x33ae1c283ba99d3 0x2ba2676c3911175) (w 0x34c0b14ae98ad6 0x58e0fc8c9481a7 0x33be32285670e35 0x1b942c384d90a55))) (q (q (w 0x136c0a280e28a57 0x33c6297844c828b 0x33ce4e08ce91109 0xc9267aca430b41) (w 0x1b0c164814d073e 0x24e41d388b299ef 0xe7c1d088ca99f3 0x27942724cf999f2)) (q (w 0x200c4008a611416 0x16144284cfb8b42 0x120415680a099fb 0x34060fc85ec99ff) (w 0x1c14241854910a1 0x2142681c6e314ea 0x32a682c58d0b0e 0x7dc18a4d078126)))))) (q (q (q (q (q (w 0x2c007880c9a13 0x1ac6444d0b9392 0x34361d383c080d7 0xeea687c0970185) (w 0xe2c38a4d11873e 0x21a418e819e9a27 0xd7e3d9835e9a2b 0xcd41ca82430f71)) (q (w 0x1ee630e86f6872b 0xd5468bc6db0df5 0xf341e484e29a33 0x347631d8a749a37) (w 0x185c3a8882d0c61 0xa7439c87929a3f 0x348e12986309a43 0xc42692c6770bd9))) (q (q (w 0x185c3dc4d2784ee 0x34a602185ec8f73 0x9d613c82751929 0x34ae35483731575) (w 0x19aa694c0411a51 0x16bc2e04d2d8c9e 0x1aa41b98b869a5f 0x187430c87109a63)) (q (w 0x34d623885c09a67 0x261a69bc64f0e41 0x16bc6944d398d5e 0x34f6261844a9a77) (w 0x1c0269fc5ad0b85 0x12b421e4d418c4e 0x351601b83d09a87 0x8a26a3c63b03dd)))) (q (q (q (w 0x1aa469c4d49803e 0x352e36189d69a73 0x192a6a6c2b910e5 0xae44444d4f906e) (w 0x354e36f87129aa3 0xdf6354837d1a39 0x347605984b9018d 0x12a25c6c6451719)) (q (w 0x2cc25c8651083e 0xabc1e044a98b1a 0x35561d38c8f0b1b 0x20c63c488310c5d) (w 0x17da6abc83d0c95 0x203a6acc6530426 0x264c008800b001e 0x2c6e58d843e9327))) (q (q (w 0x21426adc4cb09c5 0x323a6aec55b0a9a 0x278c6524d5f93c6 0x1702652c2af054a) (w 0x18a423286f71612 0x58c24885ec9ac3 0x358e0fc85af0c0a 0x193c652864f17f5)) (q (w 0x359e1c7878e9acb 0x21426b4c4ab0b3d 0x308a6b5c4b50976 0x1b9c3814d6d868a) (w 0x138c2df86f69adf 0x35ce53089f31ae3 0x2d6267accf513b1 0x35de2bb8d758dae))))) (q (q (q (q (w 0x17da6bcc00f1a89 0x35ee327871b0d1e 0x1cb438d868f0be9 0x20a26bdcd7b0c9e) (w 0x15ac3c44d7d8f5a 0x1d143bd4d7f8aea 0x27240088d0a8e8b 0x342e0a68a5e9393)) (q (w 0xa5460382911735 0xa94126429598b2 0xdf44f14d81855e 0x360e201850086fb) (w 0x16726c2c53b126d 0xd3c39d4b1b9636 0xdc417a4d8799ca 0x22ec14a887a9b13))) (q (q (w 0xae41e24d8b9306 0x363e0b4818c9b1b 0x17ec2fa828d0431 0x16d631185b49b23) (w 0x364e2d08a6309c9 0xf5266eccdd05f1 0x290c3884d9589b6 0x1b5c3884d978b42)) (q (w 0x9341d6871c9b33 0xac615882a716c2 0xeb615380b1018d 0xbda158c2b10cd5) (w 0x1a343818cdd1a8e 0x18a42e04b618d0e 0x11fc1ff4d4787ba 0x206c56d84e29b37)))) (q (q (q (w 0x367e0ff83149b3b 0x368624684890bd1 0x24ea326c8350c99 0x368e1e583c9086e) (w 0x1bfa6d2c2050645 0x193c2fa4da78c4e 0x127624e85f69b53 0x36ae358870d0bea)) (q (w 0x15862b284530ac1 0xbe22b2c573115d 0x20b43174dad8222 0x9c0504daf8e72) (w 0x9326d8c0c70192 0xf1414187b11896 0x312e35288ff06e6 0x1c0217fc6a905fd))) (q (q (w 0x33626d9c6a50c66 0x317a66cc3a10d7a 0x36d647f8cab9956 0x312e66f8c4b077d) (w 0x24026dbc8ff06e6 0x36ee1978db98a2a 0x36d44758db711d2 0xbce36082f29b6f)) (q (w 0x30f26dec52d1421 0x13a261ec66f0cea 0x1704338881b15b6 0x23a26dfcc3d0dfa) (w 0x4e4475832f1872 0x20644474c3991fe 0x23ac18f88e917ee 0x23fc61c88af1632))))))))) (q (q (q (q (q (q (q (q (w 0x240c36b85151202 0x2c6447548199b6e 0x20646228c5f115e 0x20666db890311fe) (w 0x32942fb83190785 0xc6647f86b90c9e 0x30744748bf7111d 0x23fc62f831f12b6)) (q (w 0x2f9c61b8c449873 0xcbc58c88e9115e 0x23fc36b8c3911d6 0x30e631b89e2986f) (w 0x32926e0c6650786 0x370e3278dc10d72 0x371635c864f1949 0xd045e88dbb11d5))) (q (q (w 0xe6c1df8b9b11d2 0x23fc6e282a51b02 0x240419788ea8683 0x23a41a086b10d7a) (w 0x36041cd83bf1736 0x24021a0c8ff054a 0xcbc474439b8d92 0x12c6014dbb91d6)) (q (w 0x371e31a866c9807 0x141c47a8819186d 0x36dc48185151202 0x30de3278dc09033) (w 0xe841d28b9b1b75 0x36ee47f83c3078a 0x36e440c89050682 0xb9a1a0c599147a)))) (q (q (q (w 0x2c7240cc1c50e86 0x290427b4a3d8812 0x198453a4a418b42 0x2eb432b8cb5077a) (w 0x15dc36b863c8cc3 0x36e659388628c7b 0x37062a0835b141d 0xd6c6e4c67116b1)) (q (w 0x16844018a611976 0x159447a4dcb8a76 0x373665589028acb 0x2e626e7c0b10351) (w 0xc1c38a4dd1880a 0x374e4f48a0b09ee 0x1f8437d82dd09c9 0x14ec36b8dd310a6))) (q (q (w 0x2b8c3814dd58992 0x2b8e5b38379077e 0x30061ba8c011839 0x2f9c6ebc9e3077d) (w 0x27726edc8ff1bb3 0x22bc47a8ddd8ae6 0x47409881351bbf 0x378e09489dc9bc3)) (q (w 0xbd42e7834f1b4d 0x1ab464981eb0d2e 0x4dc09f8dde9b4f 0x181c47d4ddf823a) (w 0x4346d34de591e2 0x4c409a85649b4f 0xdcc5a589028acb 0x19c45204b4b869e))))) (q (q (q (q (w 0x33bc2f44de796b2 0x2aba677c40913a2 0x22bc47f8b9b054a 0x23dc5e088f50ae6) (w 0xe9c1df85090682 0x23dc5e08573115e 0x37a628488f50682 0x35ca6f5c8ff1bad)) (q (w 0x337c4814ded8dae 0x37ac48286c91bda 0x132427b87ef11fe 0x37ae17a81e511f2) (w 0xd3c1b986ff1205 0x27cc47c85bf1bd6 0x13dc3f78a6109c6 0x31fa6f5c6c90992))) (q (q (w 0xf646f586ad03d6 0x13dc3f78a6109c6 0x56408e8de90992 0x145c480850f11e6) (w 0x31fe03c850911ea 0xdfc17a81eb1981 0x14ec29e8903111e 0xd0447b8c7f0a5a)) (q (w 0x316a63fc50f11e6 0x240c44786a906fe 0x23cc296853b0a7a 0xdfe1a088f70a1e) (w 0x16741ec84ab0895 0x15cc530880109c6 0x377c45787ef13d2 0x1bc0ac813700aa)))) (q (q (q (w 0xa544374c5b8992 0x29040da81b9115e 0xfaa6efc4c911fe 0x11b41f5c7270f7e) (w 0x1cec27286ff01de 0x16844018a6113e6 0x56403f886f0372 0x23346ef811d0256)) (q (w 0xd3c264842711da 0x1bfa3dfc3731206 0x1dc439046ff93ea 0x22bc0ac81af00fe) (w 0x2f042b9856513c6 0x2e7444787bf0ace 0x16dc35682f9198e 0x1fe416680cd11fe))) (q (q (w 0x23cc28488f518b6 0x1b222b2c8f70a1e 0x11146c847718c02 0x37b418c89048f7f) (w 0x5646f086c90fde 0x240c3b888fb0f7e 0x132433e86810d52 0x1fe4475856511f2)) (q (w 0x23d41bf8c5b18fe 0x143c47985171202 0xc661a088f70a12 0xc6417d8b9d03dd) (w 0x1fe416688eb0aca 0x142447a837f18b6 0xd0447b850f11e6 0x2fb444741ef98fe)))))) (q (q (q (q (q (w 0x240c55d8cc7069e 0x35cc43143199a56 0x23e41c289d90d92 0xc6433e86ad13ae) (w 0x2f0403f86d710de 0x328c0ac8903120a 0xb340f781331a56 0x23cc2648c5b0ff2)) (q (w 0x240428488f50a1e 0x31fc1a088f70a2e 0x33fc06241ef86fe 0x22bc22580ad0192) (w 0x6e40da84ab10de 0x13d42d0859d0806 0x2e6c1df4319911e 0x22bc1d381af016a))) (q (q (w 0xc642b38bc10ae6 0x1f8453089e91006 0x223c3fc853d09ca 0x55c086810901fa) (w 0x23fc0f780e502a6 0x23cc264834111ee 0x7be28488f50a1e 0x13c1458c8b0e49)) (q (w 0x297c52d81af0d26 0x33e435e88af0272 0x159c2b88bc10ae6 0x23ac28488f511ee) (w 0xa2c360821a86ff 0xe7c19081a9064a 0x36c44781b5115e 0x36e3fc80fb01b2)))) (q (q (q (w 0x30740b38d810775 0xc8402782110352 0x3222b2c8ff073e 0x25c06547bf8572) (w 0xc841cb824d19d2 0x21bc3df804f015e 0xc642b288af036e 0x12ac225803501b6)) (q (w 0x13d42d0859d0806 0x1f8453089e91006 0x3940a9815709ca 0x143c47984c911fe) (w 0x104a057c50911ea 0x1cac38b87c50922 0x10c40080f31416 0x2d7452085a119f6))) (q (q (w 0xe844578905036e 0x1b041928385073e 0x132447688cd0bb2 0x174c3b888f881b7) (w 0x7b4192867d0d12 0xb4410d8245073a 0x1b2218cc8fb0ff2 0x200450587170bbe)) (q (w 0x22bc0db85a114d6 0x319c1c2839f120a 0x36c47d83190642 0xb44224807f10de) (w 0x333c3fc8159019a 0x316c47484c9084e 0x240428488f5015e 0x36e28788f30a2e))))) (q (q (q (q (w 0x112c15184a10175 0xf6425580c50196 0x21bc271859d0126 0x6dc5308801111e) (w 0x22bc3f789e901e2 0x4e427b8c191482 0x36c03c8159023a 0x23cc26480af18b6)) (q (w 0x23a428488f50a1e 0x2be47588f706fe 0x23ac057853b1b99 0x24040f788e9065e) (w 0x23fc287851711e6 0x1c52057c34111ee 0x1a7c36940db8dbe 0x138c1ef88f903df))) (q (q (w 0x14ec2ce880314c2 0xabc55743198992 0x15cc6af88af06ff 0x23d447f85671782) (w 0xf7c62689d08acb 0xe844a486d28f7f 0xe146e049498d6e 0xf0c474888f13eb)) (q (w 0x21bc15c831f1876 0x1adc47f83190966 0x15946e68949120a 0x1adc28888f511e6) (w 0x23ea4a4c8ff0a16 0x181c48288f91b86 0x1bec36486d70c1a 0x15042ce880313e6)))) (q (q (q (w 0x317c1a78b51111e 0x24046da890311fe 0x37044824c4d9292 0x36ec474888f070a) (w 0xae418f8b510786 0x240c62684b310de 0x252448088ff1b6a 0xd0447b80af11e2)) (q (w 0x316e35782f8989b 0x173a615cc2b13a1 0x85c31b87f903d2 0x181c47c88fb108a) (w 0x1b2419088ff0c1a 0xc94342869705a2 0x31fe6c083c283d3 0x1b0c0a0839f03d1))) (q (q (w 0x1c342bb8bc1115e 0x2ac20f4c9491202 0x1c7c2b286930282 0x7a448286bd0742) (w 0xd0447b8c4d0ace 0x36ea0f4c0af11e2 0x1aec4808d5f055e 0x23a24a4c8ff0a16)) (q (w 0xcbc62282a51736 0x1ac44578901155e 0x252447a85650ae6 0x23ac1a088f711fe) (w 0x173a2b2c56703d2 0x31124a4c63703ce 0x31362bb88af11fe 0x23e447d86bf185d))))))) (q (q (q (q (q (q (w 0x1834303828b0526 0x2e6c51186c9035e 0xcbc4748c4d06de 0x142c45789010276) (w 0x15944828bc10aee 0xd0447b88ff0ace 0x7a447580af11e2 0x2c427f81ae8acb)) (q (w 0x22bc43785f51446 0x6e435f85b30ca6 0x2d6447c88fb036a 0x142c480860d0c0e) (w 0x13fe36b854111fe 0x125c00480a1018d 0x14942c98177089e 0x288c05881af0352))) (q (q (w 0x2f344574c4d8546 0x13fc5f7886f189a 0x23c447f89050dae 0x223c2a08565015e) (w 0x31fa27fc34111ee 0x2d2a5e6c8ff13c6 0x23cc2648dd310a6 0x23ac285851111ea)) (q (w 0x223c2a0856503d2 0x1b5c1a088f706e2 0x3225f7c3731206 0x21bc2ce80b10956) (w 0x6e41528807115e 0x2d2c5ac885b036a 0x241427f86d702aa 0xdbc1a78565179a)))) (q (q (q (w 0x15041b188ff1736 0xdc444783731206 0xe6a27fc34111ee 0x12cc18c4b4b97de) (w 0x23d44798c0710de 0x23fc28586b10a22 0x2d2c48289e30736 0xdcc1b7890309fe)) (q (w 0x23c41a088f711fe 0x19b21cdc565015e 0xae41e189e304da 0x23fc25584b310de) (w 0x2d2e0948c1889ff 0x13fe35884ff0631 0x1ac427f82871205 0x12cc2d1428791fe))) (q (q (w 0x200c4578c4d10de 0x3064530811d0252 0x223c29e80f11692 0xddc65a836706f2) (w 0xa1c4828dd51206 0x144447a88f30992 0x23a419789010a16 0xd0447b88ff0736)) (q (w 0x7a447580af11e2 0x3c460c42878aca 0x23d418c88f28737 0xc6628585110d62) (w 0x21ba27fc2871bb5 0x240a2d1c4b31b1a 0xefc1c289d91896 0x168c2ce88011416))))) (q (q (q (q (w 0x23c41a088f711fe 0x24141438565015e 0x172c6cd44ff89fe 0x1a6438484ef006e) (w 0x2a2417a82f90d26 0x172e35482d511e6 0x1a4c29e8cc7111d 0x14b435487050b96)) (q (w 0xefc62183c48b97 0x2a2435782f505f2 0x172c481853b11e6 0x23dc47f82d509fe) (w 0x13fe14380af0682 0x375448285a30631 0x2bc478834111ee 0x142c47a82870aca))) (q (q (w 0xcbc480851111e6 0x7a447584ff11d2 0x1b5459d87148633 0x98c53a8703120a) (w 0x1a7455c852d049a 0x2f7427b45cb91fe 0x172c1cc88af0252 0xe141418ab90a5a)) (q (w 0x1a742d183bf078a 0x23cc26483191206 0x2404285851111ea 0xa1c27f88e9065e) (w 0x23fc0f488eb0aca 0x2bc478834111ee 0x7a60728bde815f 0xa1e2fa872d0bed)))) (q (q (q (w 0x56218cc5b30b9d 0x1e6a1a0c10700e6 0xa443b244ff8b66 0xdf61be86608acb) (w 0x13ea2d1c6271701 0x14c10d45cb8812 0xde42ac8a348e5b 0x2a2659c85a08ecb)) (q (w 0x2ce635985b3050d 0xef25e6c2571a3d 0x295c2f44bdd84c6 0x28843694bef89f6) (w 0x2b42510c69f0c66 0x33a41dd4c4387be 0x31360ad81829897 0x10f263bcc77170d))) (q (q (w 0x31042734c7f8f96 0x333e1ef84ea9917 0xbb267fc4cf1481 0x14ec68d4d73870a) (w 0xbe41668d449b6b 0x45c1b884ef05ea 0x351606c83c6822f 0x22d26ddc69d0da5)) (q (w 0x2cc4094896114aa 0x36d43f089e909f2 0x257436986a1127e 0x14a41e683cb1b76) (w 0x248428589430a4a 0x346a52ac515128e 0x2f2c44a4dc38a8e 0x1c1455483791212)))))) (q (q (q (q (q (w 0x1fbc5308db512ba 0x24fc28a89471662 0x19f435889610a22 0xf2c285894314aa) (w 0x29562918529079a 0x35126e6cac505c5 0x4341e34d45821e 0x2ad455489089bb7)) (q (w 0x14a64ae85230a52 0x1aa4554cab51211 0xef2294c95d0a52 0xbc44b086451ae6) (w 0x2bcc11e8d5f16ee 0x1b24306893b0106 0xcc40578a0b056a 0x252c6da86cd0fc2))) (q (q (w 0x254c35786ad127e 0xbc6554867d0de2 0x24ec6b9c60d0d91 0x9340b983c69bbf) (w 0x8f4579820903be 0x24ec4a780831606 0xad4364860d0c02 0x252c3668331015e)) (q (w 0x5ce55a890912a6 0x369c1e380d91281 0x2b6c19880af10b6 0x369e6da853b0d9a) (w 0x37862b981b51481 0x5c445a8de98252 0xfec4a18541078e 0x45c2778503112a)))) (q (q (q (w 0x5cc6d3893f1a8a 0x148c29482f1079a 0x2ad448485270a4a 0x295455a8958822f) (w 0x2b7c4a541739242 0x184c306805b11da 0xf241e584370872 0x25746e1889485e3)) (q (w 0x39445a82ff02d2 0x29844f484e7142e 0x24ec17887cd0f96 0x14342898943127e) (w 0xf2c2d584ab0a0e 0x148c29283c9079a 0x45c4a381731212 0x45e4908a5512b2))) (q (q (w 0x28520b9c60d1275 0x17d2178c3cd0796 0x1ae432d8417882e 0x14a60f082f48a4f) (w 0x346a50ac6b918e1 0xb8a52ac2f1146e 0x1ab44a04c7181e2 0xd0c1b881769a8b)) (q (w 0xcc430786ce9b4f 0x10642d98d909b87 0x9a40f64deb8d7e 0x37be1bc87069bdb) (w 0x2aba6f8c2b5160d 0xf2c6804df3856a 0x3646ed4df5879e 0x1ab44a08da69bb7))))) (q (q (q (q (w 0x20c0b94df78a52 0x5ce06f81590d92 0x369e6fb894b1b4e 0xbd40ef8173078d) (w 0x376c6fb894b1b4e 0xb340ef83c682e7 0x24226d3c2f905ea 0xcc4057832f02e6)) (q (w 0x5ce08b89210d9a 0x376e32a85910e41 0x1b8c6fbc3770e05 0x1fda6fcc6410d4a) (w 0x27a45d748d391a6 0x142c27189430fc2 0x37ee1e483cd0796 0x37f61e783c9166d))) (q (q (w 0x5e457186870da5 0x1a744a983bf068e 0x5cc4ac811706f2 0x38063a1881c9bff) (w 0xd0c701c347077d 0x37fe08b8dff02ee 0xefc1e2828315c1 0xf2c27c4ae192a6)) (q (w 0x380c5704e05879a 0xb8a570c69d0e06 0x36ea701c8410f2e 0x212570cae10d0e) (w 0x56428b8ce9053e 0x32d40ba8a230786 0xd0c4a9837906ee 0x382603e81589c0f)))) (q (q (q (w 0x37c06c80091c0d 0x256408b8dff15c2 0x14444ac411782e6 0x37d26ffc17315c3) (w 0xd1c38f4df58c16 0x254c1da434b8696 0x381e2858942876b 0x2562705c6a305f1)) (q (w 0x252a706c1731c0e 0x1ac4707c60303de 0x38446bd894e9c23 0x25843588b570ace) (w 0x145c49d83cb175e 0x1f844f4817312b2 0x45c4ae89471b6a 0x384e7068dff127e))) (q (q (w 0xac44a786450bd1 0x12ac25988751af6 0x145c49d8e131b46 0x159c4b088b50d62) (w 0x2e7c5ab8baf05e2 0x1f843f389e915ca 0x37fc49f8e0d1b6a 0xf3c4a983cb128e)) (q (w 0x25740b989591242 0xe141e14117822e 0x368e28a89588563 0x1eaa08bc11702e6) (w 0x52c28041738ece 0x37fe31985ce8297 0x18fe31f83fd0ba5 0x36d26bdc6b31af5)))))))) (q (q (q (q (q (q (q (w 0x24fc4ae8b57146e 0x38361e586a10d3a 0x2dec709c515128d 0x1a74484893f12ba) (w 0x2f1c1e586a30d42 0x36aa70ac9430bb2 0x385e3408dab8c9e 0x2d5c21b859b09c5)) (q (w 0x206c4f487d315b6 0xf2c5a786111026 0x166e1e783c9079a 0x1acc70cce170da5) (w 0x142c70a89611c37 0xd2c13083b49c2b 0x1ac405680c50192 0x159c45a896110ea))) (q (q (w 0x2cc425584b300b6 0x10dc21d89d105e2 0x37d441387d3167e 0xf241e683cb0c16) (w 0x21d415b8c88818b 0x98603684ab0966 0x2b94677867f0da5 0x98470784370f96)) (q (w 0x2cc445a89610d62 0xf241e683cb05e2 0xadc3354261879e 0x12ac259864510ea) (w 0xf241e584370bd2 0x7cc11d42f1879e 0x1a433586450be2 0x12ac2598875056e)))) (q (q (q (w 0x1fcc41283cf0796 0xd1c1de42b784c2 0x81c0ee824d0686 0x252c4a9823b047a) (w 0x10e402d82b50c06 0x2e7c41282f1056e 0x31447682610fe6 0xf241e585171276)) (q (w 0x24842858943022e 0x3167098e15129e 0x24fa130c06d0475 0x288c1dd42b79492) (w 0x253c300894a8697 0x8ec11e820f03c2 0x23b4484806d056a 0x1b343648331065e))) (q (q (w 0x17c63488ac2876b 0x3144ac83b5022d 0x4440ac40c59242 0x21d630986ce822f) (w 0xbfa561c06d02b1 0x12ac2ce4c898222 0x67c0b983129c2b 0x387615e87d682e7)) (q (w 0xade0728111056d 0x19b243ac33110e9 0xdcc5414e1f856a 0xcbc6db89091c43) (w 0xa4465a4db78662 0xad433283c50786 0x184c4a588ed0c66 0x254c6db86cf0c1a))))) (q (q (q (q (w 0x30da6dbc5131276 0xc6c4844c3792a6 0x258458c8ab5116a 0x253c15a83c3186e) (w 0x184c303894b11da 0x257436489530c1a 0x24ec28389431b6e 0x2484286893f0a26)) (q (w 0xb3426d80e28637 0x1b3a61bc13501fa 0xcc43664db78662 0xf0a712c8ed1c47) (w 0xa8411b8e278512 0x35be3198d6e8543 0x252c714c6a518f5 0x37342734e2b8c1a))) (q (q (w 0x1d9635387649c5b 0x252a18dc31b1b45 0x1a8c34f89090b36 0x145c49d831b128e) (w 0x144449f850b1286 0x3844178459b8da6 0x385c5728b9f129e 0x36d44b087e10fce)) (q (w 0x1a74706895d0ae2 0x24ec2cd88ed0da6 0x250c288893f0a2e 0x166e18d89470a16) (w 0x252c510852d1bf5 0x257447682f10c06 0x2e7c4128db51bea 0x2cc43f787f314c2)))) (q (q (q (w 0x1ac43598961129e 0x14444a1893f0b36 0x24841e683cb0a16 0x145c49d831b128e) (w 0x12fc04c80ca85e3 0x19b424c86648b37 0x37d632c86649b47 0xbc4706c6cd12b1)) (q (w 0xa7c103823a9c23 0x764036824d1c2f 0xbe417a8da70596 0x23b4484811106e6) (w 0x254c7088331065e 0x1a9c49082f112b2 0x38c626b87369c5f 0x38ce0368077078d))) (q (q (w 0x248419781171211 0x38d608e82f112b2 0x47471a8e311c65 0x44419888ed018a) (w 0x2564490832f1212 0x15cc2d04e3185e2 0x27a445a8801036a 0x331c7028131112a)) (q (w 0x135c16689430e6e 0xc6c4a380c5186e 0xf1a71ac6af0222 0xbe40ef8b9b1c2e) (w 0x385e719895305f6 0xa7c1dd82eb0479 0x2584579824d13c6 0x38143f787d70dae)))))) (q (q (q (q (q (w 0xaec1e783cd12a6 0x140c4a14e058596 0x38bc4ae8e171c0a 0x38d471986af0222) (w 0x14b419789091c62 0x2564708833111da 0x375a702c92105e2 0x38ac49d808315e6)) (q (w 0xcc447686c912a6 0x1b34197890906e6 0x375e17889591242 0x38ac70bc5091275) (w 0x2cc44a183730d92 0x24243f089e90796 0x14b427186cd065e 0x381449f83c9079a))) (q (q (w 0xbc44ac831b128e 0x375e6eb89611242 0x3f4715c3b5078d 0xdcc35482f919ba) (w 0x2484366832f1212 0x375a717c2f112b2 0x2f4a6ebce2f0d26 0x130c1048a230176)) (q (w 0x253c1da8b030776 0x116415c807d1276 0x157404f860d0c02 0x14a424282671296) (w 0x44c084818d05ea 0x24246eb856106e2 0x1b24198832f11da 0x3144a98e050d9a)))) (q (q (q (w 0x248417889590636 0x375e084819084cf 0x22d449f8a551285 0xeec511850f0a12) (w 0x252c306893b056a 0x254c17a852903b2 0x295617889591242 0x248407e810d1c55)) (q (w 0x2954702c2f112b2 0x3146eb88950a82 0x2574133831b128e 0x8f44a08e32818b) (w 0x2c0a44ac1e10d5a 0x253c0418a558412 0x252c30686011276 0x2e6c14f8e05112a))) (q (q (w 0xbc44ac8953018a 0x248417889591c4a 0x22563648958818b 0x32a062c0c505e2) (w 0x3145544dd78572 0x31617889591242 0x15c41e483cb056d 0x24240628a3f12c2)) (q (w 0xbc44ac8921065e 0xade18d894704ce 0x1aa415b83b51b4d 0xcbc476890906e6) (w 0x3144908e110662 0x256215bc2f112b2 0x252c70b82f11ae6 0x242215bc2b71286))))) (q (q (q (q (w 0x2564490832f152a 0xadc319826705e2 0x2af2062ce11018a 0x8ec1938321059e) (w 0x253c476820d0472 0x3144a986070c26 0x184c0ee88ec84cf 0x93431b86c90ba2)) (q (w 0x3144a9839d072e 0x174c01583c6856f 0x1a1434b82d10096 0x50415b83250642) (w 0xc9a15bc0c50d86 0x83471982f185a2 0x181c309894f11da 0x1b044a7431b818a))) (q (q (w 0x24861068238876b 0x181c476894f03c6 0x1b2a51fc0c50c26 0x32ac4ae4a958666) (w 0x143c4a3893f1b6a 0x254c51f893b0a26 0x13e43f78a6102aa 0xf2c0a08943079a)) (q (w 0x4f409983c7023a 0x7ba51fc6c9018a 0x28fc4ac8aa98d6e 0x2b5c4224da7818a) (w 0x2422702c0c512a6 0x174a708c3331946 0x385e0ee83270d0a 0x3812532c6a514c9)))) (q (q (q (w 0x1b046d3820d1c2e 0x1b3270bc5b3018a 0x31470b88ed1c22 0x9a42e94e119b4e) (w 0x256434f84ff1c0a 0x13fe2d98da71c22 0x381606286c103dd 0x219c4ec863312b9)) (q (w 0xf2c5988571167e 0x99c3644e11879a 0xade284893b056e 0x1b046d38e111286) (w 0x256427f8961018a 0x3940ac4e119c0a 0x389653084e71c2f 0x1b24133c31b04cd))) (q (q (w 0xc6e4a385131276 0x254c42283851c22 0x256406286c11b4e 0x17342e982691c0a) (w 0x369c15b4e118b66 0x38144ac80c50d82 0x250c5bd831a856f 0x257449f8909056e)) (q (w 0x384435286ab0d5a 0x1b042ec8da70796 0x256427f8961018a 0x1b0c19542b79c0a) (w 0x297c349871e8637 0x1af445a84ff8766 0x13d44b085670ae6 0x3141e683cb1662))))))) (q (q (q (q (q (q (w 0x297c71287ee94bf 0x1b2430488ed0106 0x143c4a38943127e 0x211c49d85130a12) (w 0x253c6d383c9079a 0x1adc70742b7856e 0x1adc3694a5f818a 0x256434f80c51c0b)) (q (w 0x20c58142b7856e 0x24ec476820d1c1f 0x253c364860d0c1e 0x296c45a4e11818a) (w 0x25842b9811d03e6 0x38463b88e10916b 0x35062e0852d1a81 0x257434e86e31a36))) (q (q (w 0xf24288893f1b6a 0x389640987e1079e 0x1b54715c2d90fad 0x2cbc34e87011212) (w 0x3944ae8627038a 0x36d42e085c50a5a 0x144449f8d1b09ce 0x3141e783c9079a)) (q (w 0x38944b08b310fde 0xf341e587e11026 0x13e445a85ec8e03 0x27a45728b3109ea) (w 0xf3c1e683cb0e02 0x145c49d4701818a 0x2582380c7010c06 0x257429d8dfb1c32)))) (q (q (q (w 0x253c288893f1b76 0x38444ac86b70e02 0x22d615b894b018a 0x377a68dc3a10641) (w 0x252c45a89430a12 0x142c4ac4dfb856e 0x22d645a89431bf6 0x144c6ef4dfb9c26)) (q (w 0x37ec4ac88b5128e 0xc9a15bc2b71296 0x114c2cb48b5841a 0x377e70889588b2f) (w 0x144444a4dfb8a22 0x181c1da8266912b 0x256444a8267818a 0x252c1f8893b0a22))) (q (q (w 0x29d21dac2b71bf6 0x35cc4a543f197ba 0x215c1f9893b07f6 0x2b8415b80c5076a) (w 0x36d46dd895c876b 0x2b6c28a894707e7 0x31435b83b5127e 0x253c66688ec912b)) (q (w 0x2cbc48487011bfa 0x10045c2802d006a 0xadc06289531296 0x2cc44b081ef076a) (w 0x31435b83cd0796 0x1c0670988951036 0x1adc1da83f3127d 0x1fbc5308e13018a))))) (q (q (q (q (w 0xfce28b8e070e02 0x1844016892111d9 0x3144a58401170a 0x24ec52f894f056e) (w 0xfce1da83f30a2e 0xc8416782910499 0x254c10681dd064e 0x7bc1f94401818a)) (q (w 0x1b221f9c0c50d6e 0xfcc4ac893b04ce 0x194c63189d68e03 0x254c36683331212) (w 0xfcc4ac80c50d82 0xadc2208700912b 0x24861f98e0c8883 0x1b0444a84410be9))) (q (q (w 0xadc06288570b66 0x2e1c3f88b9a8883 0x248419989090d5a 0xfcc4ac89530882) (w 0xadc06288570d82 0xb4471982388883 0x8342fb83270802 0xadc42b844111da)) (q (w 0x10062d980c50d82 0xadc20083f50e01 0x10061f98959147e 0x110616486ad05f5) (w 0x56442384491275 0x3941f98959056e 0xfcc63589588893 0x78407e82fa912b)))) (q (q (q (w 0x112452449218d5a 0x7744a289610ae2 0xf1c16882b5047a 0x254c1e58b030416) (w 0xed449f80c50792 0x1c0404182b707ea 0x253c44a88ed1b4e 0x14244a143b58802)) (q (w 0xed66d38701076a 0x1b2413385131275 0xed44a383f312b2 0x99e15b80c510ae) (w 0xadc1fa88471275 0x10044a783f312b2 0xfcc6ef426784ce 0x38a133c2671296))) (q (q (w 0x784220416d82da 0xed65018314856f 0x3c00580110ffd 0x4343ff43f39306) (w 0xb2c17b440181fa 0xa7c53e444983c2 0x215e36083228e03 0x14f45a481b516a5)) (q (w 0x24ee35c85f4912b 0x328420482210875 0x193c35c85fc8443 0xe241c78a96927f) (w 0x14ec36b89f89287 0x252e01b81ec928f 0x253e11e82810471 0x8024a9c36b05de)))))) (q (q (q (q (w 0x8062f485ed04f6 0x365a4b0c5b3112d 0x1cd24c1c53b0dae 0x1cea51fc0eb01e6) (w 0x41439b4a498a76 0xd1c0bb410589ae 0x29f619f824c94bf 0x2c2a52fca5f0355)) (q (w 0x355a570c6d706b6 0xd6437d4b0b8f22 0x12cc0db85a4965f 0x107c252850096a7) (w 0x1fc28c4b858172 0xde43814c6382b2 0x75a666c6810d1e 0x1ccc3b9812b1a12))) (q (q (w 0x22920ebc78f0f16 0xefc60e8c010d26 0x104a3b9c6bd0742 0x2cfc4ee44898912) (w 0x229650381290f56 0x1b403b89410f75 0x233415b88dc9283 0x2122600c6090c02)) (q (w 0x295c27d48498992 0x13ea6d3c4091942 0x4346494db58806 0x4f409987bb1bbf) (w 0xe746d24dfb8592 0x381e2bb85a09bfb 0x6fc706c4090bd9 0x1b244714e118386)))) (q (q (q (w 0x38661ef85c49c27 0x389609e81330f75 0x8ec11c82ef18ed 0x1eec105806d0642) (w 0x19f447080fd021a 0x300660086c89c5f 0x237c66288e31c5e 0x4345c14e2f8d82)) (q (w 0xb2433e8e2f1c4a 0x8e41028b9a9707 0x4340ef807705ea 0xbd2717c8e11c4a) (w 0x38bc3f888e11736 0x1a0c0714e319706 0x38c40ec8c609c67 0x38bc4eb87f111c2))) (q (w 0x4343dd4c619706 0x82c6308e3181fa 0xb245c18e2f064e 0x1b0460088de9707) (w 0x600ccc511c6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(18,124521868339641412000743429),(20,103366240837765),(35,130868802688602808906743815),(53,7674750854955969683591),(82,15099961385),(87,11274756136),(98,1491011),(105,10404368998033204142103),(106,130869245464505973024653331),(109,1720444882952634427),(130,959366236768223379),(137,846776247090651269),(139,117110136291464),(150,14462490564662384541702),(162,7932901679850289528979),(164,100616656642183),(165,74357129229057803179778183),(177,108202919607636520111366185),(182,66196437058138960729112723),(185,1906700024235119248655621244010518),(191,16783410208714565355257269412828520470),(234,10773132750418941878276),(235,1900373798425918812705989290977632890515336705685357477892),(244,10066501641),(247,16712122597),(256,7261830578286269596025549368918022),(257,10847144907794660253702),(272,59489605699247644798192750719882567717),(289,14794766160564486242338),(292,1071976571437711533),(304,96768366002311),(307,67),(314,13208337187768912715823),(323,9187586565073077551201),(330,128655008456849),(336,11745435812),(344,1441855),(347,1031424932129874068),(355,14905230450026009223186),(374,1720444885033402430),(376,1107986124788383891),(377,1040432131183132807),(378,103366241058964),(383,16980025492),(396,1099008066954502308),(397,7932955736241568268438),(398,3547423),(399,15704973493),(400,104465886920854),(404,2892073),(414,126035017979635242799349786),(416,86321730297989),(421,1053945678710276255),(430,2535603289261842429467073706270749),(431,14314948152665208881180),(436,1053946228801650845),(437,1139539361270243502),(445,1711436584052219964),(446,9408979023553902756021),(447,17114177695),(448,1139539361270186141),(458,311992928758700115104102629406),(461,28413151353713248545513494),(470,936844940431990924),(474,846844682090599971607034511382),(483,80273342496835),(488,108311694327940),(489,109411205955716),(490,116008275722372),(491,124804368744580),(500,11953868503918762827780),(501,2028429149014349121198275170451460),(502,11953940565911115702276),(504,9408979022450766872749),(505,981901280825409620),(510,954875284611965060),(511,1026932878649892996),(512,954862636805177428),(521,12027736546106405347334),(522,12027736550504854511622),(523,9076870067985174880457),(529,963883583378350214),(530,1035941177416278150),(544,1031424932129833108),(548,9003042535651572883625),(550,15053020595190753755202),(552,112709740839044),(555,113809252466820),(558,120406322233476),(560,1837524729771876418),(580,12027736547755672788998),(590,75264709141078651300274302),(596,1040449725315408017),(610,71939794139192806723879056),(622,981902380739747986),(639,9408947485158277374102),(654,129661795582611912733114394),(659,1148544913740783817),(660,1031427680908943508),(661,1139531116677685405),(688,1135030266232471708),(690,1108016912255041711),(710,12752224429),(715,9371954918370355814558),(717,923334691171475592),(721,130853695758417),(728,1819510331262394434),(730,15436906723),(741,12618036868861838041110),(744,129757741613220),(747,231981141728482844655400983932343267865469223761395716),(760,139102986592444),(791,1639370194458083372),(792,1639378441399271468),(796,139101979771037),(798,4686035998005518393373),(799,626471412803025627315029966980),(801,1135037413527748780),(805,1648378493358686254),(806,1765480330611507246),(815,1144045712428351662),(816,9408979023553902756030),(829,1927607717301207090),(886,74357940935341591244529842),(887,1144052860663316666),(895,37782916796576829731733536),(896,128655344148649),(899,139104060407996),(901,1098977826827378836),(912,140203706269886),(913,8486322015906839584791),(915,14351864145614343290884),(916,1121531005711491109),(917,14499438098204019703812),(918,1035923583082487959),(919,14647012050793696116740),(920,128450951049373550557331463),(921,14942159955973048942596),(922,15089733908562725355524),(923,7748447747163028619411),(924,14352044302795457003554),(925,15385147558010427047996),(926,37782326446705681700921364),(927,255044061059611542803102113814),(928,11400650838089163833364),(929,3547445),(930,10957645233750387605542),(931,14499618255385133416482),(932,124826092160020613624643610),(933,9924825742699498405954),(934,3350799),(935,3547409),(936,14352044320389790793794),(938,3252501),(940,3350805),(941,81919253839900),(943,3350811),(944,3547421),(945,1108016365720871110),(946,140204712829085),(947,3514655),(948,38388007008281438160666684),(950,3318049),(951,3350817),(952,8121016421),(953,140203437514909),(954,3350821),(955,3252519),(959,4949487369053198098334472266375318),(960,3481897),(962,3547433),(963,14499618272979467206722),(964,14942340130748496445506),(965,14610298719827390726178),(966,124826092304153396034289690),(967,14905446625006743552034),(968,15089914065743839068194),(970,126035018123768025208995866),(972,2531625),(973,1121526064957112516),(976,2150098843603384418178676142686212),(977,2548009),(979,3137847),(982,3547447),(983,1787985133870800962),(984,139100369068205),(987,3350845),(988,208915598762076),(989,80273342496803),(990,3252549),(991,255046176938135870873455444041),(992,3252551),(993,3318085),(995,3252585),(999,3449161),(1000,99135754491495030840434705),(1001,3514697),(1003,1878068121400131634),(1004,1896082519909613618),(1005,4612068855185597153309),(1006,1945622115810689074),(1007,80273342496875),(1009,124806717800596),(1010,38386973855493776128655380),(1012,309515538334606165947242061853),(1014,100616455315606),(1016,1107986125795221654),(1018,2109625640725028670359478737354774),(1020,756685010740740136),(1021,1026900988382969956),(1022,900800198816596040),(1023,954843394345042004),(1027,3514721),(1028,1134987379439861884),(1030,1143994578694602878),(1031,963850593599782998),(1032,819735405523927094),(1034,3416421),(1035,3449189),(1036,15975623494759893843988),(1039,2941225),(1041,3449191),(1042,3481959),(1045,1035908187637710950),(1047,3285357),(1048,269902968788186869195566759980),(1052,1008886589873487968),(1055,810728206269186100),(1056,1860053722890649650),(1057,657604719426961424),(1058,8634116662475879710870),(1059,8121016393),(1060,31133566489239492302766102),(1061,107598382910851808959569961),(1062,1026930674324283433),(1063,73752887527039391577047177),(1064,1117012568181407864),(1066,13171443683126738976776),(1067,1040435979809603750),(1071,1860056473481756734),(1072,1116993323036344440),(1082,66525352878121),(1083,1040455772025577638),(1098,29319919496391666742583325),(1099,1040455772025577641),(1106,232759024658453856363122958367),(1114,9076838516396282683542),(1115,711649014467035166),(1122,1035945576267300947),(1129,12654745688531666354198),(1143,14130485214428430483478),(1157,38388007003766291043885087),(1168,1031423832416919699),(1169,68915413343130452315144324),(1177,8120999977),(1181,1148548762367180998),(1182,66527433252917),(1183,140203236311206),(1184,73752924420522589851557923),(1185,21103644591356310488466181658901839906),(1186,9408893420521936748694),(1187,38388006945224996063715360),(1188,1099004218327867565),(1189,887308094182588581),(1190,3969674219586581375372662935562599130225475618),(1191,96218610172040),(1192,8486403092793753395252),(1193,76473192018131638088278152),(1194,140203572125872),(1195,1873567272162672702),(1197,12282355862),(1199,8052963392049551181626759792738308),(1200,1040457421293019305),(1201,9371972920119111884869),(1217,38388006954232195318456352),(1225,981902380337037398),(1252,1144034165945630846),(1256,12618036868861838114889),(1257,12618036870511105556559),(1258,12101681162682389569606),(1259,1107989974220185750),(1260,1720444885033271358),(1261,14093884498192558907423),(1262,1540282755446382614),(1263,779213455781740692),(1264,114860497212369227316109380),(1265,140203437580460),(1266,1720444882952806462),(1267,108313439240333),(1268,3383639),(1269,12654934852911363571720),(1270,255044061059611549399232200712),(1271,3383607),(1272,14093884498192760234015),(1273,3416445),(1274,57730893922596551362256925),(1275,37783433354953239219109968),(1276,37783433354953239219109920),(1277,37783433323428041827393568),(1278,130857387319462),(1279,140203706269907),(1280,103670074928321627548999702),(1281,1540282755446104086),(1282,11437260579666835972118),(1283,93694961032856553415680031),(1284,1531274456680013844),(1285,3383679),(1286,1116992775226073129),(1287,4686035996358868451388),(1288,38388006873161902319960095),(1289,1148555360443285679),(1290,140204511650014),(1291,12617964806318856790047),(1292,4685864854622810071071),(1293,135802303979668),(1294,1067452076055625780),(1295,134702322122872),(1296,139104932896988),(1297,128655679651999),(1298,14094442945646938538046),(1299,16710795336),(1300,136352931709012),(1301,8053751880),(1302,16710893640),(1303,8053850184),(1304,110512998875188),(1305,98961684234292),(1306,1148557009576755388),(1307,2810197),(1308,274854729019115366590001463342),(1309,1148505326489878670),(1310,2109625643747786017824911181217800),(1311,123615801299355078483943430),(1312,29319919527919614859411478),(1313,3137889),(1314,1724931989905735712),(1315,1544781406935744532),(1316,15385147560759206117436),(1317,123151745450056),(1318,15100182600),(1319,6443139144),(1320,3121461),(1321,6443155528),(1322,127005338443912),(1323,2941271),(1324,2548021),(1325,1148518521434792086),(1326,13134550210373355077668),(1327,549711270947250233615007760526),(1328,3416405),(1329,2892117),(1330,139103590695108),(1331,12654903335411828523040),(1332,11363739315200122454036),(1333,29319919527919614859722784),(1334,9076838540038265970854),(1335,968378385771675798),(1336,3449173),(1337,1720444884026638419),(1338,1148557009576886460),(1339,6863004042621361627236),(1340,100061195862070),(1341,8412724170455587283040),(1342,1053947328850149548),(1343,98964100153396),(1344,954868135906754644),(1345,1540265),(1346,15973843025),(1347,136905774579798),(1348,38387896215219308503482400),(1349,900801844728102964),(1350,136905640345652),(1351,1116974629257904180),(1352,139103590645948),(1353,139104663568468),(1354,66527433236521),(1355,2150158270771006118241827568320546),(1356,139104663568436),(1357,9076622340864785694855),(1358,1098981675319402643),(1359,1098995419684708499),(1360,12752224425),(1361,846776247359185044),(1362,140203571675311),(1363,1148557008569761967),(1364,16711983287),(1365,139104999932085),(1366,7822230220958086635652),(1367,17114202271),(1368,1148522370866495638),(1369,1040442026653720711),(1370,8120623157),(1371,86321730314376),(1372,76473561155696537263022254),(1373,1098981675453816980),(1374,1053947328648847525),(1375,3416373),(1376,1116972980930379896),(1377,92918800089223),(1378,2793781),(1379,12580931688989460824084),(1380,210474592166826171374978236436),(1381,8053768264),(1382,140203437449388),(1383,2924885),(1384,257522057164249056065618214932),(1385,29319845709414273399390228),(1386,855784546259771542),(1387,1148546560659218604),(1388,128150748948012475185659933),(1389,3514709),(1390,11342741640),(1391,125906229469320),(1392,14020097521897922011165),(1393,9335178535359999107229),(1394,3383655),(1395,13171443699621292458022),(1396,1720444883154198590),(1397,116010759012502),(1398,139104194699440),(1399,1040428282288341127),(1400,95119098544264),(1401,99517413531784),(1402,1556649),(1403,115465033918152339079282710),(1404,15237582613719651172374),(1405,118207634505758),(1406,130853696282789),(1407,130853494923400),(1408,4686035992510107918365),(1409,11342758024),(1410,1143997327339405366),(1411,16979984541),(1412,3121509),(1413,274854729019061312397343293474),(1414,1711489362825265212),(1415,12617900199),(1416,9371954918370892693659),(1417,628941247698974383220349649038),(1418,11363568181163262910484),(1419,3449175),(1420,4686035992510107934751),(1421,257520848090887012944982867976),(1422,257520848090832965900962103304),(1423,1148557009711120606),(1424,314473645684251975838515740710),(1425,2150145892881844370974053398265860),(1426,1711498158918287452),(1427,1878069772278267964),(1428,1589839396126556220),(1429,37783433305410893599178784),(1430,11363464596172743024676),(1431,14020088513049064284205),(1432,12618144956902162448454),(1433,12581147876616525348872),(1434,11437260579666835972134),(1435,107598235323386771133603881),(1436,1121527164602982497),(1437,1724931989905834064),(1438,38388006895682650443800607),(1439,3514711),(1440,38386789365533939371073556),(1441,732891939054749636707565772838),(1442,1053942930132549804),(1443,1711437685778645084),(1444,12544222866021097578525),(1445,28413151353713248679747604),(1446,314474552489270129104798400543),(1447,107598124629397786098835497),(1448,15704973469),(1449,12986944728737324982289),(1450,12752126013),(1451,1540282755446382662),(1452,37783433305411993916112928),(1453,130855776870576),(1454,38386973855493775927328800),(1455,37782916774054983438467132),(1456,76473671881201373840580776),(1457,12654718666383810674710),(1458,15973351533),(1459,128654672912541),(1460,1531305793096949842),(1461,12544240884268099321929),(1462,1585381974309830688),(1463,16712122549),(1464,3121493),(1465,1715922041267847188),(1466,4949474988139360190908788021829652),(1467,9298230998519090905260),(1468,8412616116498780954676),(1469,314474552673922235021151223861),(1470,8412616117598292582454),(1471,14020088513049064480837),(1472,130857722839121),(1473,100617462030371),(1474,4990044755783971990484111563284614),(1475,1098981675453816996),(1476,6641476438213530296372),(1477,8634116660276118233255),(1478,1720506462113882234),(1479,8117414171977157157004),(1480,9003042535651304448173),(1481,1148557009710989502),(1482,37783433282889047305846804),(1483,37783433354950489835978772),(1484,14610298737421724516418),(1485,128655545508014),(1486,1098977826827509908),(1487,3481929),(1488,1139536614974136484),(1489,12544222866021097775172),(1490,841875394796636959252603879444),(1491,12654736679682808512532),(1492,215426352397754669868924583958),(1493,35560053822438429053509060171913379878),(1494,1148557009711120574),(1495,12618144956902162473030),(1496,6715317457704702353462),(1497,11437233557519181594646),(1498,1031448573777313925),(1499,38388006873161902185701407),(1500,732891031327367257607480066056),(1501,8117414156583860076691),(1502,7674638263315883761806),(1503,29319919505397767626555414),(1504,9371909852130196578344),(1505,63475173286816934754680979),(1506,64383048328718116948459667),(1507,16712106215),(1508,309512818251412942844479176724),(1509,38386973832974677473402909),(1510,37480722203628425615786021),(1511,9933226007),(1512,74357424264358147099336872),(1513,114360551874702),(1514,8117553784115361456276),(1515,2576140873485644109582156943425570),(1516,314474552489270129104999727135),(1517,12986944728738600427593),(1518,130304880115885),(1519,10067542025),(1520,9932300297),(1521,1543675913),(1522,113260906021007),(1523,1482925),(1524,7822131103828367826967),(1525,9408911461310067622054),(1526,309521885637935054160797081617),(1527,272378244514564324466885181462),(1528,139654687866976),(1529,9371972920119112179817),(1530,1121500773102272671),(1531,4612235505416387600413),(1532,314463067140644518311135330335),(1533,15973589168),(1534,113260906135695),(1535,1026918033095172228),(1536,1112489725422370851),(1537,1108012517093875847),(1538,7748766872050519959116362566647870),(1539,128655612616849),(1540,12544348967910376710164),(1541,140203437555857),(1542,8412616104406569263134),(1543,12581242475300793319484),(1544,12544348966810663755796),(1545,17613853160286055090968586459025743899),(1546,1121523316177813670),(1547,9372062948129113825311),(1548,3468402264857574031380),(1549,103915996954748),(1550,128655545450653),(1551,9003074083391569952837),(1552,5152346095370369300684856124219412),(1553,9003038032051945513128),(1554,2941269),(1555,1107994922022486151),(1556,8412616117600708796470),(1557,7261949420530040974526888299511846),(1558,12654934849062871531528),(1559,1108016365720871078),(1560,31133234447846165530722324),(1561,14093884498192089145375),(1562,1556655),(1563,118209647952019),(1564,1148548212812718271),(1565,128655142813853),(1566,309517654471344368206515503124),(1567,9371765743541136334889),(1568,12581165904211053658180),(1569,257522057164249056065953759252),(1570,15705014431),(1571,841868142126996347231526092820),(1572,1116992766971650089),(1573,1053946779027325073),(1574,85839452097665674579779604),(1575,9076838540034976899143),(1576,1107986125592780823),(1577,3481957),(1578,12752117927),(1579,1540159),(1580,128655478218897),(1581,959370086871089300),(1582,855771350442295391),(1583,15705014455),(1585,74961665921338909268279441),(1586,75564874335441879278280861),(1587,140200014921894),(1588,8117414171977157157012),(1589,8121016361),(1590,1035937873579024425),(1591,124807187701924),(1592,93090424327065744601137181),(1593,77078097852481245260644511),(1594,2109625640725028683870277619466262),(1595,73753108933009770930413745),(1596,819750800968704151),(1597,1139548161054646460),(1598,8120770601),(1599,15200585535083281694728),(1600,130856984846512),(1601,25942836127355921462632720756362311845709443399697),(1602,1040457422433992870),(1603,614066016741459404854550765623),(1604,16980287669),(1605,267426484283635822124312592404),(1606,8412670170691841892436),(1607,1148553159809417388),(1608,14020088513048594579485),(1609,1031423832416747653),(1610,13208364209916567396390),(1611,1040435979809628310),(1612,963870386419851397),(1613,74357940935336641697374386),(1614,9297978755151536250903),(1615,8117414159882394960005),(1616,13208332683068834390054),(1617,140200014946454),(1618,1148553160883519665),(1619,792725353370058887),(1620,128654673019039),(1621,16980459703),(1622,1099004218328064201),(1623,9298185943824139460677),(1624,1148555909729329329),(1625,123707138408500),(1626,139103925936302),(1627,1026919679207571497),(1628,7896021713497137275014),(1629,12544348966810663952413),(1630,1135011022027219100),(1631,14093884498192089202719),(1632,68916889132202542184505492),(1633,1121499673590669476),(1634,16711606453),(1635,134152566751389),(1636,8412616116501197168692),(1637,9298185943824139755625),(1638,139104060465309),(1639,12544240884268099248148),(1640,824257697989820468),(1641,9408879935012627415209),(1642,128655478415505),(1643,12282364079),(1644,140204713001143),(1645,860283745827127432),(1646,1098981675319574661),(1647,1139539363887489192),(1648,14315051745353585434628),(1649,7221379674952900441184299689615428),(1650,1032498818955718821412696924228),(1651,76473561128674939498832040),(1652,128655344148625),(1653,12617908287),(1654,7822131125818600448055),(1655,487341179100237178136713016829787062812745),(1656,1010191112170177323790292844610),(1657,1116994974048518160),(1658,38388006895683750760792096),(1659,118209782390943),(1660,105011816611870),(1661,314466089898014508338383159316),(1662,77078171589914098054824056),(1663,29319919527921814218211350),(1664,108202698242201285109932073),(1665,631425893744318621474683846776),(1666,9150589481488032718968),(1667,7674638254518985359493),(1668,93693817303195486557224967),(1669,1148536114761842847),(1670,140200350449823),(1671,6494033123002691993736),(1672,103366375375007),(1673,14093884496543291498527),(1674,115758115495227372037423126),(1675,1711436584052031547),(1676,1711436584052023325),(1677,140200014823574),(1678,932341890560434316),(1679,37480722203628425615786028),(1680,32038674262801896899362832),(1681,1639378441399271473),(1682,13208337187766832357414),(1683,93693817303195487094300710),(1684,13208337187768711176199),(1685,139100503318676),(1686,140203236393136),(1687,13134568226422474448964),(1688,139100503318692),(1689,210015244607582),(1690,107598235323386772811522116),(1691,140203236507838),(1692,134702322122836),(1693,13208337187768912502791),(1694,905332389907144840),(1695,13135104156977221902372),(1696,7221164292126739278796507256168516),(1697,99135754568059523376398344),(1698,1031423831812767891),(1699,107599010100150317097787465),(1700,732891937394475107831146151941),(1701,968378385771700374),(1702,100067436838928),(1703,1783486482179801134),(1704,139649856028688),(1705,1720444884026376251),(1706,1148553159809400991),(1707,1837529677708247086),(1708,1108012517094252719),(1709,1531274456948449348),(1710,9335169515514481582200),(1711,1148553160614985900),(1712,309521885896220999690805190733),(1713,13208332683068297371689),(1714,1148553160615059661),(1715,1000293939048353528887267131426),(1716,12987449133546267705376),(1717,1117012568382709880),(1718,9261364528668149719208),(1719,1139544861512794299),(1720,7708157486397782161131526119137362),(1721,8121000009),(1722,38388006895683750760775712),(1723,38388006895682649101434911),(1724,70730204155725630730969234),(1725,1148554809681100897),(1726,2941239),(1727,122408425186410819356295234),(1728,15704998065),(1729,9076798001593969721415),(1730,9297978721614351212598),(1731,1032496701269499159556171407428),(1732,99516809453716),(1733,954862632442249232),(1734,1540241),(1735,8080520668436440973452),(1736,74357461319984127709347974),(1737,29319919527918515347783700),(1738,118211661054084),(1739,38387896273767753061204000),(1740,1720444885033402462),(1741,1067478469435760772),(1742,1607835650211070020),(1743,93695551301644764265496583),(1744,13208337187768711651407),(1745,15839387824),(1746,9076653868811560542377),(1747,31133566520765789206003734),(1748,1148553160413692102),(1749,140204444541154),(1750,1098995419684708530),(1751,269902968788123807803653849122),(1752,62871669684270893469147278),(1753,139105000005852),(1754,1540340480276619286),(1755,66527433252905),(1756,1724947384947671100),(1757,16980582646),(1758,66797837569700770466988063),(1759,63140865368410444705342629295335899156),(1760,38388006895683748747452445),(1761,66527231926313),(1762,140203437908145),(1763,125908041703600),(1764,37782510954696409440813088),(1765,37782510954692559136620573),(1766,12580949705037439189012),(1767,7010550965365929853073),(1768,980480550969046753614878007362),(1769,1022576860345925811727336153143),(1770,2576175533993502994310541227778101),(1771,114358941221000),(1772,140203437555893),(1773,140201625632927),(1774,12618009843415648559126),(1775,125906229543045),(1776,29319845718422569682706454),(1777,12617996332616766644255),(1778,8486403086198965608488),(1779,309514329740872988338164072470),(1780,29319845718422571293335581),(1781,69823915659915026832359558),(1782,1067452079008948356),(1783,139104060407965),(1784,16979927197),(1785,17114144927),(1786,129756265054383),(1787,1139548161054703789),(1788,140204712960173),(1789,1031424932129726499),(1790,1107986125593895081),(1791,1139544861513105572),(1792,2924853),(1793,302086991293749620346058063892),(1794,16712106167),(1795,12987079838376688615455),(1796,92918800089233),(1797,1121499673456427156),(1798,108202698242201286250930214),(1799,13490266278),(1800,13208337187767973388323),(1801,16643850275),(1802,1585381974309847132),(1803,10067443733),(1804,107598235323386772274618404),(1805,17114800359),(1806,15385134050509878386741),(1807,15839396009),(1808,16980025513),(1809,8120623145),(1810,100615448461347),(1811,11812593831),(1812,139105000005820),(1813,126035018141776923609833493),(1814,210474592166844187422956601364),(1816,99515802632227),(1817,9039706321523815121043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc46fd893311b9 0x33144718b83119a 0x84c6174c019802 0xe747128320985f) (w 0x38c2630cc01021a 0x30066008c610422 0x38c2630c7c1106d 0x2e6c55d8327042e)) (q (w 0x237436086ad1bf6 0x2384304860f11be 0x233466288e30592 0x238c3648c011706) (w 0x6d467d4b83998a 0x29cc27b4c018a7a 0x237c6f588dc94e7 0x184c304860f11aa))) (q (q (w 0x18cc18c4deb919a 0x181c46e88df03c2 0x254a6fdc6a90c1a 0x23543f18c6f0106) (w 0x23843198dfb0b9e 0x254e46e81e10d52 0x37ee5c1887511a1 0x38be6fd8e211199)) (q (w 0x144c46a851511c6 0x23740f08dfe9c6b 0x2d5c3f988251942 0x235c46a85710812) (w 0x144428b88e711be 0x2dbc34486b10d66 0x1aa40df850b11b2 0x235a71bce3511b6)))) (q (q (q (w 0x2cfc5d78e398a22 0x182c2048e11104e 0x209c28b88d4904f 0x1acc47388d911be) (w 0x209e36986b10d6a 0x209a708c1e71741 0x233471a88db0d52 0x1ae45d648279c6e)) (q (w 0x254a71ac64f175b 0xb2c17c49538c02 0x29545798e31049a 0xad447080831566) (w 0x2acc71788d49567 0x1b3419888cd06e6 0x238c5c188d10d52 0x254c46f4e2f904e))) (q (q (w 0x234419888cd1c5e 0x1b2441388e31706 0x238c366882711c6 0x1b344714827904e) (w 0x38be0ec823692a7 0x1c4a71bcdd31001 0x11fc1fe4e3b8f4e 0x38fe57285ea9c7b)) (q (w 0x1f5a720c6b10da5 0x390e0e181c10992 0x1b5c722c5710e21 0x39263588b6e9c8f) (w 0x235c72187ef16ad 0x1b5c2b884090a22 0x1ac435988e711be 0x1a8c41388e50da6))))) (q (q (q (q (w 0x145446d851711aa 0x2822721c50b11b2 0x8245cd4a098a76 0x14a40f089410472) (w 0x23846b988dd0d5a 0x106446a8e4311c6 0x36da20cc4211c62 0x108420c88cd1bd6)) (q (w 0x390c4718b8311a2 0x2e0c6db88d08833 0x390c6fd88e29bd7 0x384e7218e129bf7) (w 0x83c4a0ce311281 0x321435681e1047a 0x384c30688dd056a 0x390c4718dfb119a))) (q (q (w 0x142446a44198832 0x112412644198832 0x82431b8c859736 0x16cc0f082370b9e) (w 0x237446682b50d5a 0x238c470860d0c26 0x8246424dfb9c86 0x238415a8637046e)) (q (w 0x16cc35681e10b9e 0x2acc52a8b9a990b 0x254a559c8e10106 0x37ec3644e139c86) (w 0x2dda6fdce4311c6 0xd2c4564e318c9e 0x235c71888e71632 0x321452a86af1736)))) (q (q (q (w 0x23944708ab3056a 0x2bcc20c88d9104e 0x23346fd88d50106 0x2e0c4688e130662) (w 0x112220cce4311c6 0x2502413c6ad06c6 0x1c0411e86ad00da 0x250647081e1104e)) (q (w 0x250446686091bd5 0x390c471841911be 0x2f9c5668b9a9283 0x1dc446e4ab39bb2) (w 0x238c20c88df1282 0xd6c44644199c86 0x704072810b05ce 0x250620c88cf037a))) (q (q (w 0x235c566c50f11a9 0x32161d08af49707 0x20bc364860d0c5d 0x236c2a080f70eae) (w 0x1be437d84710a1a 0x4173851111c6 0x235c11f81bd0006 0x233c5c189f3157e)) (q (w 0x108a000c1c10832 0x8fe2fb8003893e 0x1eea238c13d1585 0x564193807705a2) (w 0x1d5e360820d08e2 0x237c417c20d1605 0x1d5c7128077108e 0x2344466884711be)))))) (q (q (q (q (q (w 0x233c0de8a690666 0x1d5e55f89410832 0x1d5c4a0c51111c5 0x2e0c46b800105ba) (w 0x254a000c419119e 0x646b80010a22 0x37146698c3912a9 0x183446f88cd11ba)) (q (w 0x250447086070c26 0x1b5c473850f11aa 0x428888e30d96 0x76c11e475791ae) (w 0x1c043dd824d00ee 0xb44167820b040a 0xe844708ab10642 0x237c4238acc8f77))) (q (q (w 0x389403b823b041a 0x233446882b50f76 0x233c3ab8333065e 0x238c36b88e70832) (w 0x646b80010a22 0xe7c4738cbf1159 0xf0c3abc3850742 0xcbc46688d1056a)) (q (w 0x106446786cd0666 0x235c4a0800110c6 0x237c6d588e68003 0x2b944208ca10dae) (w 0x237446a8b6b0fc2 0x1b4c340869f0a2e 0x13240e181c1037e 0x311246ec0010a76)))) (q (q (q (w 0x22b442986fb069e 0x239c36b8b191082 0x70429d88dd0d62 0x426481c311c2) (w 0x250428a88da9283 0x250455a88e29283 0x1c024a0c419119e 0x159c1e1871f0dd6)) (q (w 0x1fbc3dd811d13ba 0xccc466800111c2 0x233c36683a10d7a 0x1eee4a088d10832) (w 0x298465d87731119 0x426488e10f76 0x25044688419119e 0x81460e8aa08ee7))) (q (q (w 0x15f445647bb91c2 0xc8408e813913ba 0x1d5c65d888d0f76 0x21043f788630fc2) (w 0x1dcc47386d70fae 0x426481c30382 0x10644678333119a 0x6366894111a2)) (q (w 0xd6c07885471791 0x106446781bd0382 0x70e159823a837b 0x250446886b711b9) (w 0x4471851511b6 0x1d5e1a782e68003 0x14623b9c379077d 0x1b323ddc1590106))))) (q (q (q (q (w 0x32ac46848dd8666 0x23944708ab51283 0x238c20c88cf0002 0x2b3e5678b6a959b) (w 0x2b345c1c69d1c09 0x22325e4c00111ca 0x2fe45e588ad15c6 0x145c46d88d50812)) (q (w 0x1acc47388df0a2a 0x6fc36986870d62 0x106446788e10382 0x2394566869d0992) (w 0x38e45e488d10002 0x1f5a0e0c953037f 0x1b0461748ad8dba 0x236e197894091ab))) (q (q (w 0x23940df88e30382 0x106446788e10002 0x6fe56284e48003 0x706000850b11b1) (w 0x199433684990cbd 0x233c47088da91bf 0x236e0e088e30832 0x1b32473c6090d95)) (q (w 0x236e0e088e311b6 0x2c1a4a0c03707f9 0xd3c1704953852e 0x2b8e1bc8e28959b) (w 0x18e246dc8db11c9 0x140c46b463986f2 0xad461d888d037a 0xccc19788cd11a2)))) (q (q (q (w 0x446c88e10d9a 0x238c46d8419119e 0x19145c040018382 0x7061d08ab0837b) (w 0x1eba20cc3cf0b61 0xf3c23045b1879e 0x1ebe34e8a7488c3 0x3432200c1110801)) (q (w 0x1acc143488d8572 0x2336358871e850f 0x1122467c6a51add 0x1a9c68144498d5a) (w 0x235e35c8d6491a3 0x2d82233c4671ac1 0x1aa467348d98cfa 0x23862b88dd491b7))) (q (q (w 0x17f2471c6bf1709 0x7ba2fcc5f90d12 0xb3449045fd8d62 0x58e302816291cb) (w 0xdf246bc45511ad 0x183c4d4437d8d52 0x33c427149218c12 0x12b402f8b23147e)) (q (w 0x3cc21b843b095e 0x14e42264b618002 0x16bc59b4b818a5e 0x2e160088d78966f) (w 0x139a5e4cc6d1bc9 0x19f46774c2f9c56 0x30e641087ef0cfe 0xcd40678d290f41))))))) (q (q (q (q (q (q (w 0x89417282e104ee 0x1e143a18b35062a 0x40fc82bd0f5a 0x89412882e08f43) (w 0xaf43c287430f42 0x1d14112425183f2 0x7e4302827504fa 0x33c399427582c6)) (q (w 0x171418a80211a52 0x2afc40a89ef05ca 0x31415e877d0ef6 0x18140e685af0602) (w 0xb923a2c00103f2 0xaf43a18251002e 0x1f72128c301018a 0x1ccc1f486d9099a))) (q (q (w 0x6c215846d1a46 0x20742e285c3129a 0x8a4112803d04a2 0x1ce43e1882d0e8a) (w 0x358c18080c50f1e 0x16bc0fc86050bda 0x18640e682bd04ea 0x1f7213ac00102c6)) (q (w 0x1f72269c6e109a6 0x1ef436d83e91646 0x42368b991a3e 0x1c9c2658ce087d3) (w 0xfa437084d30fba 0x10ac236825304ea 0x94440e85c50b86 0x18646b18301018a)))) (q (q (q (w 0x8a401e822502c6 0x16bc0fc86050bda 0x2f5c2d841638002 0x96413e83350f16) (w 0x1ee437b89d90e22 0x27cc3eb879510ce 0x3444ee87ef167e 0xc0406282c50246)) (q (w 0x1e2a068c0010992 0x1c4412c827d066a 0x219c3dc86f713b2 0x13e43f78b3f13e6) (w 0x1d54393840b0256 0x418080c50ea6 0x96419a8d6684a3 0x219c3dc86f713b2))) (q (q (w 0x43f78b3f13e6 0x1bdc12c878a87d3 0x210443188531a66 0xc2c19a838f0fae) (w 0x5f428e44d38002 0x1ee416b844d01ea 0x218c43389f30fae 0x102423084d30e2a)) (q (w 0x1cd41f484f5080a 0x314095872f0e66 0x94600082510602 0x96419a838f1b5d) (w 0x219c3dc86f713b2 0x27743f78b3f13e6 0xf7c26480d104a2 0x34600083db07c2))))) (q (q (q (q (w 0xc2c39a84611081 0x276420584090246 0x27a450584f509ee 0x9460008301018a) (w 0x1f8437d80d109c9 0xf7c1f0825110a6 0x96458540d18992 0x10142048335071e)) (q (w 0x1c4469986f70df6 0x282c42d84f513b2 0x138c3f08adb13d2 0x34600084c901a2) (w 0x138a128c1d305c9 0x13241ef830b9666 0xfae00083ea87d3 0x3282269c5b50d35))) (q (q (w 0x8842e245b1984a 0x2b945cf8c530443 0x13245b587e10fce 0x11fc38345b58b5e) (w 0x27bc4f483b48dc3 0x1d1623e8940876b 0x18cc51085cd0b9e 0x139c51f8b808eab)) (q (w 0x17123d0c00116d6 0x30423dcc2e51c02 0x19cc33c86fb16e2 0x213c03683d48f87) (w 0x17a24a0c6990056 0x2c2e2d7894d8812 0x2cce036820b0471 0x13e2612c60f1209)))) (q (q (q (w 0x35f418a4c6d8812 0xb1418a4ce19942 0x2dfc27142c58246 0x2dfe4f98a610a86) (w 0x4393875301e9 0x2d5c245843c81eb 0x1b244d14ce7880a 0x22e42a08d7699df)) (q (w 0x33c64ba889912ee 0x8d2681c3b90479 0x18845cd8701051a 0xbd46818af49a3f) (w 0x340e088807703be 0x11741e8856309dd 0xad411a4d2388a2 0x1a641668d2300a6))) (q (q (w 0xdc41b986af05f6 0x35861ff84ee9a67 0x2acc37784530a42 0xd8c1b986af0c4a) (w 0x270442389b68a43 0x15cc4cc462592e2 0x15c446546ef8aee 0x2eda377c6ef117a)) (q (w 0xad41304d638a82 0x26a26b3c0531acb 0x18343038a770412 0x2acc0da8cf094ef) (w 0x8ec53b89711132 0xd8c1b9834f181a 0x1b142694a7786e2 0x271460d8ab314aa)))))) (q (q (q (q (q (w 0x29dc36444d386e6 0x15046bb89cc8d8b 0x27164538ab3036a 0x134c36288c71382) (w 0x4cc09882b50a42 0x140c3578d671a46 0xbac1b88373069e 0x143c28881551a66)) (q (w 0x272a175c1111a06 0xd3c46389c1138a 0xad4362837106e6 0xbac26b83d5026e) (w 0x143c68181111a66 0x1c02175c1550a22 0x15411a85ff0c4a 0x1a6468f8d2300a6))) (q (q (w 0x78417d87e30d1a 0x1abc0aa82eb11ca 0x14442878d030222 0xbae1b8836306e6) (w 0x1a64269cac31a45 0x1abc47281e105f6 0xdc41b98d030222 0xb34269452185d6)) (q (w 0x44435782fb0d32 0x134e1b883731a06 0x13bc26b894102b1 0x115422f83ff0ac6) (w 0xdcc28781110d5e 0x12cc59e43ff86e2 0x114c2918d6088bf 0x41626b810502ea)))) (q (q (q (w 0x41208bc2eb022d 0x250469141058d5e 0x4120bac1110d5e 0x45c03681751952) (w 0x148426983ff0e02 0xdcc1b1837105d6 0x143c681811106de 0x35cc4b441179506)) (q (w 0x44429489a31336 0x5d628881170a1e 0x1b441c88e50209 0x416287811102aa) (w 0x824175c8471339 0x25a468181050476 0x1c045cd83710a1e 0x268c0ba89a106c6))) (q (q (w 0x266a082c511022e 0x20e447281759ae6 0x268c287896900da 0xffe68181170a22) (w 0x56409b81311071 0x44408b810507fe 0x6e444541059a06 0x6dc435411790da)) (q (w 0x22d208bc117036a 0x3d21ffc6850cfa 0x16aa269c1230256 0x29f2290c4bd0aa2) (w 0x63c0c8828f04d6 0x4ba2a8c1ad0356 0x158e18983110082 0x42bc857b152d))))) (q (q (q (q (w 0x18960008c128b57 0x2f5a362c0011905 0x4393486b8002 0x1600080048e4f) (w 0x2c8a395c0010e55 0x439a49418002 0x1cbe000872e8e6b 0x1e3a399c0010e65)) (q (w 0x43c8478f8002 0x1e2e000878a8f23 0x1d1a39cc0010e71 0x412147478002) (w 0x257e000895e8487 0x34824e2c001152d 0x41ca4a778002 0x250e0008942872b))) (q (q (w 0x75a51fc001147d 0x12ac33640018002 0x1444281899483af 0x1b4105823a94fb) (w 0x2b0e2858978952f 0x2c8e07d81071581 0x2f5e4968601125d 0x2b0a609c7330f1d)) (q (w 0xc9a561c6c714fa 0x73447a4c8393fa 0x12cc4434cf1931a 0x28fc2264d0392ea) (w 0x24e2690c4e71a3f 0x348e70286d30d62 0x310a699c5710e2d 0x1acc4de4c438b5e)))) (q (q (q (w 0x3c41c4d618d62 0x359e4d080110016 0x10c3eb82d701e9 0x840c085bb019e) (w 0x1bec37b84f513ba 0x27cc58b84e509c6 0x391c431886514c2 0x132413386d71306)) (q (w 0x1cd422645bb8ae2 0x12b420284369adf 0x36be60e83c49af3 0x30f617385bd1879) (w 0x1fac3f087431082 0x19dc61e44e989d2 0xe3c71d8b34987b 0x19b26eac1fd0c92))) (q (q (w 0x1b82260c4c10c66 0x1b942af46e188fa 0xb926ecc7030e0e 0xac11b4de5839a) (w 0x19cc3ed4deb8476 0x2e2c2fc4dfb97ee 0x215642a85c09c03 0x1a6434581410649)) (q (w 0x33a404a80c29c27 0x9b45ee4e2580e6 0x102c51f846097bb 0x1cac0964e2b8812) (w 0x15bc2b48b98825b 0x25141028b449c73 0x2b5c3924b458642 0x390e1ed8d6e9c77)))))))) (q (q (q (q (q (q (q (w 0xd3245ac6c11169 0xa1a725c68f0d2e 0x2682726c6230c42 0x23fa4d0ce4d0a2a) (w 0x8642ff48ff856a 0x393e30788fe9c9b 0x108a728c61311fd 0x19f42fa4e53809a)) (q (w 0x198c22384430b9a 0x393c4d68e5112e2 0x110e311861f0c42 0x104e5cc87c10825) (w 0x26844e084430d91 0x52e210814a8887 0x342223c141064d 0x239a311c6d70ae2))) (q (q (w 0x7e459a47c18666 0x188415c84c491cf 0x145430f845b08aa 0x182447f44558a2e) (w 0x26dc22a89c10d92 0x252c2e744438886 0xe2412c827488ab 0x2afc15e88e705c2)) (q (w 0x170c3bd8ae513de 0x16bc0e6877d102a 0xd3c1df42758c0a 0xc8c396832488b7) (w 0x1cb60a08320898b 0xb8247fc2750449 0x73415e822d0f32 0x268635c871c92e3)))) (q (q (q (w 0x17324d6c7911aad 0x1f5a4dbc5cf1296 0x41c0ac49c189a2 0x393e09184f69aaf) (w 0x2e62728c0a5015d 0x1cbc07a85370a8a 0x395e09c83209cab 0x56272cc2c90645)) (q (w 0x73447f4e5b8276 0x2cda47fc60503f2 0x10246154e5d87be 0x397e094873e9857) (w 0xbda692cd250621 0x86a730c67d0d1a 0x30aa118c04b0462 0x1682731c9e915ca))) (q (q (w 0x182c2da4e658a76 0x2d0c40f8c949ccf 0x18842218664992b 0x71411e44438c3e) (w 0x1886298886a8c3f 0x208c4e886751299 0x15c47238865162e 0x39a62b8859c929b)) (q (w 0x2804477ca0311dd 0x2dc65b88b6a9cd7 0x29641704e6d8dee 0x39be0e682e094b3) (w 0x187a738c0510849 0x187e21f85c500b6 0x1c4215fc2bf05c1 0x356a739c5750c8e))))) (q (q (q (q (w 0x20b229ac3df0a6a 0x50c5e24d5b8e72 0x17125e2c4d705a2 0x1cba73ac1cf07ce) (w 0x1cba73bc78b03ee 0xd4c37c4e7989a2 0x39ee4e286db8db6 0xf0a1eec3dd086d)) (q (w 0x7cc7064e7d873e 0x39fe255830a9c1b 0x398a740c0650879 0x1dc6ab4e8383f2) (w 0x3a1e03f80c89d0b 0x1d72744c12b0e5d 0xff22b1c563000a 0x10cc2ce402d805a))) (q (q (w 0x2972219cb6109c2 0x3cc3974a5d87be 0xf9469a84e296c3 0x13d42488d989a6b) (w 0x10ac1f54e8b8af6 0x90c3da442b8036 0x1ccc163424386c2 0x35541ba8c8e858f)) (q (w 0x4241b88cc08f6b 0xfac01182289983 0x10ae215840903f2 0x35561f084051add) (w 0x2102746c3730789 0x330445443398672 0x3a461d083249d1f 0x24da749c2c9198d)))) (q (q (q (w 0x17ea74ac9cf1946 0x3a4c49b4e97842e 0xe5c1ce824c9d27 0x35ba74cc443064a) (w 0x151607785370a8a 0x11326a4c0171a91 0xa643c54e9b87b6 0x344e36f8d129d3b)) (q (w 0x355471586dd1081 0x3ac26483df07b6 0x3a7e1cf83be9c57 0x175a06dc38901b5) (w 0x3a860e682bd038e 0x24ea751c6dd1731 0x1062752c64f0b66 0x106620284090f12))) (q (q (w 0x3a72753c3791125 0xd4c15f4e9d8536 0x139c23583ea857f 0x3a6c2714ea989ca) (w 0x22ac5a889389d37 0x102c6aa4eab8886 0xe845c94d5587b6 0x16c1154ead8d7a)) (q (w 0x71c1ab82e89d5f 0x239c38785ee85d3 0x193c4d045ef83f2 0x16cc32785f69d63) (w 0xe8438f4eb38d72 0x4f44044eb58d7a 0x3ae634785cc9d6f 0x17322a2c0e90a89)))))) (q (q (q (q (q (w 0x28743528ebb8b66 0x278a75ec915122e 0x110c12649e38886 0x288e2218a22849b) (w 0x1dfa422c4431089 0x110c5b3477f8886 0x2dde2218b7696cf 0xda21c0c4430701)) (q (w 0x110c5cd43698886 0x30762218c1c9737 0x311261dc4431875 0x110c18f4c458886) (w 0x2af62218abc863f 0x317a56bc44315ad 0x110c62c4c5f8886 0x32a62218ca898b3))) (q (q (w 0xdaa65ac4431969 0x110c639436b8886 0x301e2218c0698e7 0x2a4a2c4431289) (w 0x110c66f400b8886 0x33562218cd499bf 0x2ae2605c4431815 0x110c6744ab98886)) (q (w 0x3e221800e99d3 0x3292008c4430021 0x110c6af4ca58886 0xdf6221837c9abf) (w 0xa52330c4430cc1 0x110c6c042958886 0x2ace2218ab29b03 0x32aa6e2c4431b89)))) (q (q (q (w 0x110c66c4cab8886 0x2d462218b5099b3 0x31da625c4431895 0x110c3804c778886) (w 0x154622185508e03 0x2e121a5c4430695 0x110c7184b858886 0x36be2218dae9c63)) (q (w 0x380271dc4431c75 0x110c7124e018886 0x2e2e2218b8a9c4b 0x169a221c4431689) (w 0xb0c19c4b458372 0x99c067812c8673 0x3afe5cd82f4825b 0x20fa760c1311011))) (q (q (w 0x1ab46634ec38016 0xd7e39c835e9d8b 0x3afa763c0111011 0x57406a4ebf83be) (w 0x3b265308b6a81ab 0x10da6f9cdf31161 0x32a2765c48f0916 0x278a766c2b517ce)) (q (w 0xf0c1e28ecf86de 0x3b4e4f183be9da3 0x3b4414f82a91736 0xf141ba89e29da3) (w 0x3b5e15a8ed58786 0x255276cca3718d9 0x3c7614edb8c4e 0xaa44f14ec38022))))) (q (q (q (q (w 0x173a76ec3bf078a 0x174276fc1dd0c6e 0x2e6a770c1dd0c6e 0x10f2771c1e10542) (w 0x16c73f403b8076 0x3b8411e866d07b2 0x1af409c84fe9cff 0xff403b823c89ff)) (q (w 0x288c38083ba9dcb 0x2c00887f89dcf 0x3bae38083c29dd3 0x3b741bb836713c6) (w 0xefc1cb87009ddb 0x1c0466b4eef878a 0x335e7778367196a 0x170a778c93d1272))) (q (q (w 0x297c0d74ef38b5e 0x80205bc137016e 0x130c06542019a52 0x2c0078ec694bf) (w 0x3bd620584f89d8f 0x275277bc5af0b89 0x4ac77a4ef98956 0x3bee06f81909deb)) (q (w 0x20e277ec0b10185 0x3a6277fc0fb020e 0x3c0617a8a1b03b2 0xea61d783a90499) (w 0x30621d7c34f1889 0x3cc0964f03823a 0x3c163428c64825b 0x110a74ace951239)))) (q (q (q (w 0x2d402c444395ae 0x5942a84059840e 0x1e5636c87948aa3 0x1dc44088e51085) (w 0x24da783c06d00fa 0xb0406a4eb79d6e 0x3c2649e892a81ab 0x1992785c2d11169)) (q (w 0x3ba2786c64f0556 0xe5c1264ee9801e 0x22d434b88969e1f 0x3bbc4ad8cb49e23) (w 0x3b9e0b38ee69e27 0xacc04f4f158322 0x3c540c683bb090a 0x932773cee71446))) (q (q (w 0x288c3f6834d040a 0x3c5e380823a9e2b 0x15162a287351d35 0x3a6e036813702b1) (w 0x15122a8c1310aa1 0x8c22a2c0ef01d2 0xeec0ac8205041a 0x8c61cf81391cae)) (q (w 0xefc1e282a91445 0x3c663808ca89caf 0x3c6e72b837706ce 0xeea787c39d1e1d) (w 0x390a119c2f50466 0x1dc3fe4e4387c2 0x3c7e10782389e3b 0x34d2456c4611159))))))) (q (q (q (q (q (q (w 0x34d640a8a610b5e 0x2d9a790c25705c1 0x5ac0714f23856a 0x102461684f49e4b) (w 0x18cc3528eb89e4f 0x37c444c4eb99b66 0x1ddc5cc4f2992ea 0x224c6f889368eef)) (q (w 0x390c39a88ac9e57 0xf02456c3e107be 0xa7c60e4f2d9b02 0x3cc67778c3b1e5f) (w 0x32ec2a3835b181d 0x31b452b8ca0981f 0x8fe11f85fa94af 0x1c2a799ce1b122d))) (q (q (w 0x3a62385c2c90d46 0x2e7474c4f3590c2 0x3cbc7774f378592 0x15f4458839f0786) (w 0x21c41598c3a9ddf 0x22c44f4880116a6 0x3cbe08e813913ba 0xb4474c82a91875)) (q (w 0x3cbc0ac8077107e 0x145c48685151226 0x3bbe77786b708e2 0x9f41afc25906bd) (w 0x366437d86f7066a 0x3cbe36b853b13b2 0x244a777c0e51ddd 0x3cee2b88f398a2a)))) (q (q (q (w 0x4e452081b51161 0xd3c5f64f3d823a 0x3824118887117db 0x29843ca85448463) (w 0x200c0be8043080a 0x16845ac8a6b1482 0x1b5c11888b1036a 0x14f479e890901ca)) (q (w 0x3c4c48e42318992 0x3cf428b890d0462 0x3cec28a89130a7a 0xc7c48d8eef1122) (w 0x81475f42318992 0x27346518c6710c2 0x2e6a2a2c2c901ca 0x1a8c17c87959bfa))) (q (q (w 0x39416485450d6e 0x15cc27f88b08a8b 0x3cf47484dfd8ace 0x3a441678eea9d23) (w 0x1454489853d1bfa 0x1adc1d08f311122 0x8c42a2891b123e 0x139a118c6c90992)) (q (w 0x44c43045459c86 0x3c026fec6c906e2 0x7647874e918592 0x82c19383211cc2) (w 0x37f474881011582 0xb2436483710226 0x37f4084870a9bfb 0x1b5c63389cc8e17))))) (q (q (q (q (w 0xd3c5cd86fb040a 0x37c7484c678592 0x82c1268ac1069a 0x77c7878323040a) (w 0xbd450d867f03b2 0x2b6c42d8c671576 0x34ac4e585471822 0x4345604c678592)) (q (w 0x229c63380d7027a 0x2b52695c4c90d92 0x37f61b78b9b1e1e 0x1f844638a0b197d) (w 0x275c6088385073e 0x2734264867d143e 0x36456049d79946 0xc84126820b069a))) (q (q (w 0x3a64787868715aa 0x275c66e8b8703b2 0x229c6338d2b1bfa 0x36616486c90992) (w 0x2e745cd8f0f1b49 0x1a8c35b82c91c16 0x1e561648794869b 0xd3606c81530699)) (q (w 0x1e5474c81d91985 0x1c2c06c86b7069a 0x3ce206cc2310592 0xd365468c190a76) (w 0x1512385ce530475 0x16c4623454594c2 0x16b45ba45b1922a 0x2e762f689d78cde)))) (q (q (q (w 0xad41de8b8d0cc9 0x216c31386fb069e 0x1f8456d8b971416 0x2a342a38c110dae) (w 0x1b24702891a971b 0x1b2448d84c9171a 0x159c08e834c971b 0x19fc34288cd1562)) (q (w 0x2e3448f8e050742 0x36448d8f311122 0x2e8206cc6c90462 0x4dc560423183ba) (w 0x604797434d8262 0x2cfc4f988670df6 0x30644ee8a410fde 0x1b5c26485710a76))) (q (q (w 0x44c5518ee69563 0x3b344634aa386e2 0x1b2406c89351632 0x311e32985f6971b) (w 0x33aa633c1091545 0x16c21d4ca3856a 0x33760948ddc9987 0x4040b28e3305f1)) (q (w 0x2acc4e64101859a 0x231a5c6c6c9171a 0x1b45604d2b9bd2 0x37f62c488509b4b) (w 0x38ce2648ed916d5 0x1b245c68e211395 0x2e865d0824c971b 0x2e82748c47d07f9)))))) (q (q (q (q (q (w 0xa041b5844918de 0x390a224c239047a 0x2dc437d4ba18246 0x36260848d8896e3) (w 0xefa75fc2cd1e39 0x14545c64ecd9446 0x27641a78ca29db3 0x132436b857116e2)) (q (w 0x361c4318d230a76 0x24945be892b0a76 0x2e3435180d9126e 0x3c9a5beced90b6e) (w 0x14b44ce85510ace 0x1a2c34a8b71188e 0xd3c1b4805b045e 0x59408081590e6e))) (q (q (w 0x22fc74d88390262 0xf7c0ef81090992 0x154629d8622845f 0x8be58c86d7045e) (w 0x36241178c671171 0x8be5be8ed91632 0x1a8c311ce41134d 0x319e6b086d28d2b)) (q (w 0x314c651c5c50b5e 0x1a5429d8b6b0fce 0x3b9e35184c907be 0x3b9c775ce4112ed) (w 0x1a8c1178d89038a 0x395a117ced9171a 0x22fc2a38b71069e 0x1b5c2648551113e)))) (q (q (q (w 0x3afc0ac4ee79632 0x2b7274dc2fb1d36 0x3f408687fd00da 0x8ca75fc6a31d36) (w 0x38240ac887917da 0x8cc1778e568467 0x47475f81d91446 0x22e429e85711562)) (q (w 0x2c64773889912d2 0x1b4a119cb8d0dae 0x1a8c5b8834f1cc2 0x10ec2048c6697db) (w 0x18ac3ba81d50032 0x17046a385c5089a 0x87c5f6866f0db2 0x2e3435180d9018a))) (q (q (w 0x13245b587e718a6 0x14ec6c387cd1af2 0x71465141d587be 0x2dac3f38c5303aa) (w 0x13241ef86230a76 0x8cc7758b8d0d46 0x3b645c686a3045e 0x1b440441d596fa)) (q (w 0x5c269422f80ee 0x13244248c431e4e 0x1c04117823a8467 0x331c16582cd1716) (w 0x7140ec82331376 0x1a8c06285711b12 0x26942db8caf12ea 0x39044e7423382f6))))) (q (q (q (q (w 0x8ce351823309a7 0x15c44e88bc71375 0x1f844f484d30992 0x8cc454853d16d6) (w 0x2df40ea8975134a 0x1a8c06c84c91db2 0x189c5af41d5971a 0x174c2e7853b07b2)) (q (w 0x14543f1834f1256 0x132449681e10a52 0x1b4a119c1090d46 0x784311c2fb0d1a) (w 0x1dd608486a31336 0x22e408e81e11d35 0x1dd42a88ab112d6 0x1dd608486a31632))) (q (q (w 0x36240f08ed11365 0x36411985150eea 0x188a119c1d5171a 0x1dd60f086238d46) (w 0x24bc0f984091739 0x1b45728f1f0472 0x43460888110fc2 0x23942a3877501ca)) (q (w 0x2494496889303c2 0x26ca3f1c6a30992 0x2d7e4cd85511c82 0x31ba5bec6a312d6) (w 0x227c2a38b751dc6 0x1645cd4b9d8dae 0x4742018c6f00da 0x1f945ba87fd1172)))) (q (q (q (w 0x2e7429d85511562 0x26f202cc6d71632 0x1b478f82391c1a 0x275c7248977101a) (w 0x14ec27287e115ca 0x14545be80590d2a 0x188c07280fd021a 0x8cc3f186a30992)) (q (w 0x16606c8b8d03aa 0x7844b5851516bd 0x36411987e300b2 0x1660ea8b8d0d46) (w 0x8ce084836905e9 0x269429e87e509a5 0x3c7c4dd84090a2a 0x1dd4072810d1012))) (q (q (w 0x8e414082331152 0x784472822f047a 0x75402c89751362 0x38e202ccb8d0d46) (w 0x145c02c41d58e5e 0x1c041e24059971a 0x1a8c1b982f70596 0x10dc2b48ba08467)) (q (w 0x10244e889d318da 0x395217bc4c91dea 0x10ec5b58ecb002e 0x27a43e98adb16ae) (w 0x48c09588131036 0x102462188490b8a 0x5e1ef84c90b5e 0x162269cd9d0b89))))))))) (q (q (q (q (q (q (q (q (w 0x19142fb462385fe 0x1dd65318b6a8d2b 0x22e23f1c3731435 0x25a429e8de91d9a) (w 0x315c38a49d79132 0x19bc3f085711416 0x2b442738d61133a 0x1acc26483df1886)) (q (w 0x2ac44eb89249563 0x42417785151b76 0x714264862301ca 0x2e3402c823303b2) (w 0xa54440423381b2 0x29ac6f481b91182 0x14544cd85710a7a 0x10243f181091142))) (q (q (w 0x1ac435989b31352 0x8cc4b5892d1b76 0x1645c680d90992 0x11260f084488467) (w 0x1dc03683d70c7d 0x8cc0f088e50892 0x1645c686a309be 0x8e202ccb8d0a2e)) (q (w 0x1914542423383e6 0x188e2048b0b086e 0x174c2e780351c79 0x1a2434682fb0c7f) (w 0x10440ff87f485f7 0xb2c0ec824c8fc7 0xda61b482f905ea 0x246a3fac131107d)))) (q (q (q (w 0x872440c6c91e72 0x8e411e82811b56 0x5c6d589168503 0x245a4ebc6c91236) (w 0xa040f9820f1942 0x2e241f442818472 0xa02542c05b00fa 0x1b2448d89d7038a)) (q (w 0x1f845728551123e 0x31448384c916d6 0x16429d8a8501b2 0xa0434086d28503) (w 0x22042a8891f0d62 0x36448386c91236 0xa0602c8915121a 0x220665482650789))) (q (q (w 0x97411f800703e1 0x25446168c6c93af 0x8ca4a8c90d122e 0x13244248a57038a) (w 0x8e44eb823a8467 0x24724ebc6810cfa 0x247a140c0590502 0x244c2a88a859c82)) (q (w 0x247406c89070a2a 0x246c140869f121a 0x138a140c6c900b2 0x248c11d4ab19882) (w 0x1643648a7e9247 0x2332140c281084e 0x2dd64588b5f874e 0x7140f9805b0471))))) (q (q (q (q (w 0x2de44248a5712a2 0x245c48684c9122a 0x16428a891a92a3 0x2f1c4a84a578d92) (w 0x1b2448d82810d3a 0x35e45c0495180b2 0x1cd45308b9f16d6 0x3c9c00c87ef0fe6)) (q (w 0x5e264801713a2 0x4ac00b8bc7122d 0x3142b889510246 0xa0434e80d9120e) (w 0x295c48986c91236 0x1645bc890d122a 0x246c140869d150a 0x246c28b80590d92))) (q (q (w 0x3a4200bc0590d92 0x1a246ff879b03c6 0x1bc450e8a2103de 0x1b2448d85b70d3a) (w 0x246c00b851709be 0x5e02c82810d92 0x1c4a02ccd4109c5 0x5a442840d984f6)) (q (w 0x2dac51b8ef48503 0x17e44dc49518992 0x295e0f183fc946f 0x3012542cb9f0879) (w 0x1fcc59f882510ce 0x103c2bd864709ea 0x78417d8b6e8af7 0x188c3138ab096fb)))) (q (q (q (w 0x1f8457283df0b5e 0x13245b587e7173e 0x1dc03683d68c47 0x78447284491bfe) (w 0x16462c88dfc8893 0x2e262948c6f0c7d 0x26c46578cc30465 0x31b43f98b9f0812)) (q (w 0x2df2119c4c912ea 0xf7c5584b7d8d46 0x2e3677c866a9563 0x30741ba865716ed) (w 0x159c2b98b748caf 0x9345c58c4696eb 0xefc3208a22973b 0x29846174ba18e06))) (q (q (w 0x132463688490fde 0x1712424c5af07be 0x20543eb84e705b2 0x4dc76042d994c2) (w 0x30b632285f897db 0x13d2617c20d047d 0x309c1e94c4198ba 0x1efe26487be98bb)) (q (w 0x13241ef8a4713a1 0x2e7c4ea8158948f 0x31b461887f301ca 0x138a4eac4090992) (w 0x2e7c17b4c679702 0xbde3f087e713d2 0x642637cbf7113d 0x356c31741a5834a)))))) (q (q (q (q (q (w 0x282c3228e469947 0x38cc37985c09a83 0x20542d783df1092 0x17062648c6d0fde) (w 0x26ba643cc871269 0x1d0c17385bd1cfe 0xaf43f587e11082 0x3c465d8547181e)) (q (w 0x2204453893504da 0xd3c7918e7d1952 0x26e26adc2b5078a 0x13d420184091e22) (w 0x1f8460c89e9023a 0x229c0788cbb0a8e 0x394a6c3c4c916a2 0x2954700866b096e))) (q (q (w 0xc5c38c85e51372 0x2cfc3d687d710ce 0xa444ee87f70fde 0xedc15e8129048a) (w 0x231c2be8d87126a 0x13c44e686d71ab6 0xcfc21386c90992 0xad41e18385078a)) (q (w 0x3c3461889b89ab7 0x9b409480f10a8e 0x278c4638935114e 0x356c5578c851dae) (w 0xad436483c50786 0x361e79888a69ab7 0x1b5c2a88bf7126a 0x36761cd88a69b13)))) (q (q (q (w 0xe9449a8c1d0252 0x15cc1e283c3190a 0x36244e68aaf118e 0x1b246ad89a30a76) (w 0x18f46c34d5b856a 0x229a6c4ce7d118e 0x2c643ed88c716ce 0x362449a82bd11c2)) (q (w 0x1eb415883169b13 0xaf409489dd0fee 0x231c2b98c85126a 0x28bc6c489cd155e) (w 0x25cc0418b0303e6 0xac636482b51ab6 0x356e2728a630b39 0x5a6c4c28f0785))) (q (q (w 0xac636489cb0562 0x1bdc2ce86450b45 0x168e36b85711c8e 0x1ff2617c6b7185d) (w 0x21526fec133027a 0x275a0f4cc8b03d2 0x1adc1068c2f1806 0x63a42acbc70d02)) (q (w 0x2aa442a49d782d2 0x8046a3877690ab 0x1cba100c56f0ad2 0x134c0918e3903a6) (w 0x16bc2e087bf1a8e 0x1f9c629895107be 0x134e264853b16d6 0x227a3bbc5151339))))) (q (q (q (q (w 0x151c31149519e62 0x1dda4a8c51512a2 0x28bc213895110aa 0x254616a86c909e2) (w 0x13a62a3835b09d1 0x3074601c29116ed 0x30be1e183c506ea 0x227a645c0f1113e)) (q (w 0xad46458c2f09d2 0x3c8c45f44e98b6e 0x269a617cb191dce 0x14544958c2f1c36) (w 0x1b24517877712a2 0x7a61ef81e8985f 0x7a431186f309d1 0x47428a892b057a))) (q (q (w 0x13241ef84090b82 0x7a661785af12a2 0x28ba274c11d13b9 0xac400b86c903d2) (w 0x168c64289bc83d3 0x1bce2788855056a 0x25464978e1b1271 0x2abc46187231bb9)) (q (w 0x189c0eb4c2f937a 0xd6c61e8dbf0c3e 0x194c6d788ab01e2 0x1a0461782871c36) (w 0xad42d18d610da6 0x27a43f5874307be 0x1bcc3f38c53173e 0x29844018adb10b6)))) (q (q (q (w 0x109c5b587e11416 0x5c26482d50a76 0x1efa379c1e90562 0x134c20485c10402) (w 0x2b9400b821f0b5e 0x2dac3f38c530fc2 0x99c379853b0992 0x14ec2dd420183d2)) (q (w 0x134c70d897689a7 0x2f1c34082870c8a 0x2262269c51712da 0x25da2ddc63d16a2) (w 0x39f445c85bb190a 0x168a2ddc2b50a2e 0x1f5c429880110c6 0xf122e0c6d71082))) (q (q (w 0x306407888990cae 0x2abc45c85730252 0x249415e85c112ee 0x16dc26482b50b76) (w 0x145c26985af0a76 0xac400b81e90402 0x75e0eb861e83d3 0x8fa100c2451805)) (q (w 0x14544cd423f8d66 0x16c2558a8489a7 0x285c11d866b0fe6 0x173c0e282e68b77) (w 0x303c3f586270e86 0x22fa2e0ccbb06b6 0x2d9c14882890b76 0x3c444f83c31b5e))))))) (q (q (q (q (q (q (w 0x2e9c50b45bb856a 0xa8445f834f038a 0xaf46d78b67078a 0x187c2e0889e8c3f) (w 0x267415e84090b76 0xad426485151256 0x2f1c55486c9145e 0x16ee34f86d30d12)) (q (w 0x17f42dd86d717e1 0x3cc445045bb89a6 0x1fbc5308cbb0b83 0x23044d4857313a2) (w 0x145c73e896b10aa 0xb5426484f11552 0x1bce28b896a8c3f 0x168a542c92d0aa2))) (q (q (w 0x2cfc4f9880110ce 0x24ba2d1c7ef13d2 0x15c4264855113a2 0x22e45b38898974f) (w 0xaf44708b190fb6 0x168c5d38517124a 0x14ec542869f178e 0x3b722d1c2b50c3e)) (q (w 0x30c407888a10cae 0x26a455788c10252 0x195e15a892d1366 0x19ac0aa84ab13a9) (w 0x232c148823b0252 0x36bc5b383c30512 0x1f411e49d5856a 0x12cc1738889038a)))) (q (q (q (w 0xd6c3f582f70e86 0x275445580f11692 0x17f469189bd057a 0x5c26486570d3e) (w 0xac429d82b503d2 0x386c34f89b285ef 0x145c4bb4657978e 0xbdc37985fd13ab)) (q (w 0x16ec30f85a30cae 0x7a41588017056a 0x170449641e984ce 0x2f2c79888a885ef) (w 0x13c442a89bb0812 0x168e28b897505aa 0x291c7938be30465 0x25d41ef85b70992))) (q (q (w 0x9b433781d68467 0xf0c1c28a230e32 0x2e7c6298c9d1cae 0x1f843f38c191416) (w 0x22a40788b490a7a 0xa1c32286531b5e 0x8cc4dd8bc70d02 0x168c2b884c9056a)) (q (w 0x25d41ef8515134a 0x2e3411d41d78a2e 0x36bc1e182890522 0x2f2c3f988a9173e) (w 0x2f1c4dd840913a2 0xad40eb89b10d3e 0x25d428a89a50ae2 0xac400b84c90a2e))))) (q (q (q (q (w 0x188c4dd41d783d2 0x14f428b89751c36 0x14544d28ed71152 0x273c35881ef1362) (w 0x75e15881e903ae 0x7a6208840f1add 0x10ea119c4031859 0x8c27340198032)) (q (w 0x2afc53082e51d52 0x103e2978d548563 0x6b22d1c8d313b9 0x19dc17342818502) (w 0x305c46345bb95a2 0x16ea2e0cf1b1dda 0x75a2ddc4e7158a 0x2ea230fc6c90b82))) (q (q (w 0x229a311c1ff0822 0x1bce07886579be2 0x1bcc27383df145d 0x13244ee87ef14c2) (w 0x1b2430f81d7002e 0x231c09489348de7 0x47478d8f1311a7 0x1bce36481d70de6)) (q (w 0x1fbc5308b490cad 0x5c32bc4c913ba 0x1bcc30f86c903ae 0x1b2478989348c3f) (w 0x4a478d88c68de7 0x75c30f811d0de6 0xa7c55c461f8d92 0x3ae2379cb0706f2)))) (q (q (q (w 0x229c07884e707b2 0x26bc35284c90de6 0x1fbc53080170c3e 0x335c49a812913ba) (w 0x75c2e08f1b118e 0x154c6ce461f8d92 0x24d4094861f0a5a 0x170478d88c719ae)) (q (w 0x1b240eb80171346 0xe043808df48c3f 0x1c046d1436d86da 0xdb6319836d119e) (w 0x1bce46381290cad 0xde44e68e570ae2 0x15cc5a54a859dae 0x14f478d88c7158b))) (q (q (w 0x24d454288a701e2 0x75c00b861f19ae 0x95412141d78d92 0x187e36e8e428487) (w 0x1182542c5151255 0xf841ef8b4b8e6a 0x24925c6ce2d1c06 0x2e0c5424ba78a2e)) (q (w 0x298440a80589707 0x31b442487ef0daa 0x21262d783df0992 0x205416c86d500b1) (w 0x2f1c4ce405994c2 0x3c445542d98a2a 0x159c3228b1e8dab 0x1fbc4108b571616)))))) (q (q (q (q (q (w 0x13242d783df00b2 0x2f8e20486b10d3a 0x1454601c1ef1335 0x330c0ac4c178d62) (w 0x212402c811d0f9a 0x102426485af07be 0x15342ad89c8985b 0x1621b6cdb306da)) (q (w 0x3caa02cc5af07be 0x1fbc02c82f71552 0x132420489d11796 0xbde2b8869d0de2) (w 0xbdc2a6ccd7125d 0x1a74691869d178e 0x2e9a17bc0171706 0x228217bc2f719ae))) (q (q (w 0x187c271455b9be2 0x28fc2f28b810fae 0xe440ff8c050af6 0x29842b882bd17f2) (w 0x219c3f988250fde 0x10242648b31167e 0x1a1c571461f81d6 0x1642ad8ae383de)) (q (w 0x5c5e58b310fde 0x2e0e34e84c90812 0xd3c0e2861f05cd 0x3c6c7148dff1116) (w 0x7bc34386891706 0x1fbc3a180590ab6 0x13245e58b310fee 0xbdc15e82670d3a)))) (q (q (q (w 0x167a30fc409002e 0xdb44554b83836e 0x285c3f78a611692 0x1a1c3588f1b1196) (w 0x26ca1b6c4c903de 0x3c6c4654c2f9dae 0x1a744248be30252 0x14f40788ac49093)) (q (w 0x30bc78d88a11182 0x102430f836d1092 0x228a1b6c2f7002e 0x1fbc5308b491be2) (w 0x1c8c461857309ee 0x5c264836d1e36 0xbdc180869d178e 0x29845a48f2886db))) (q (q (w 0x4a42b984f70fde 0x132428b8f1b1172 0xa4465a461f8de2 0x12ac1e283c30cd6) (w 0xdb430f4be38b3a 0x15121b6c2f7002e 0x1fdc3f7853701aa 0x285c61887e30af6)) (q (w 0x3c445f81290722 0x132428a889f1e36 0x28b42048267002e 0x1ddc6f882f706da) (w 0x3561b6869d178e 0x28b44248c1717e1 0xbdc1b680d505b2 0x23c206ac0170d3a))))) (q (q (q (q (w 0x2b940b142f78a2e 0x1ee43cb83e706db 0x7342d7827505ca 0x139229bc32d057a) (w 0x1e7c2158adb0a72 0xaf426482e31c5a 0x72c750442b865a 0xef414b82250a8b)) (q (w 0xe141c4842b069e 0x1df43f788e71662 0x48c09582b10f4a 0xcb40fc82bd0992) (w 0x2d8c27b442b8a6e 0x285e28b88989093 0xe1411587a311cd 0xa5c1df805b0f47))) (q (q (w 0x285c1bc8b0702b2 0x47421580e501e2 0xbdc0fc832d1092 0xaf413384c90ae2) (w 0x188e095862296c7 0x3543638b63145d 0x223c57188f896c7 0xb94219822895c7)) (q (w 0xb1431183890a8a 0x2b8c0fc832d11ce 0x298402c8b9f1002 0x27a43d687850e86) (w 0x2cc43fb87ef0fe6 0x1a7426485711796 0x23da219c409057a 0x17bc27a4ae38a2a)))) (q (q (q (w 0xcb44f789e915ca 0xefc1418ab88bdf 0x13941a7852d078a 0x8aa60bc69d05c6) (w 0x145402d889f12a6 0x1f8460b80f11c2e 0x4742f7877b0f2e 0x2b8c0fc832d1752)) (q (w 0x13245b184090866 0x10ce15e826701aa 0x17be0e683df1591 0x23ea16cc69d05b1) (w 0x35545984953978e 0x2e343cb86dd13d2 0x2b8e26482e31c5a 0x2cc4272840f09cd))) (q (q (w 0x1e5c3cf89e915b6 0xce42a2440f8992 0xcb43f587e10f5a 0x19ec59f84f48673) (w 0xd8429786df1aaa 0xce45a484e509ce 0x1cd439384610f66 0x103c17282550396)) (q (w 0x15c4091812b15c6 0x132415e832d0bde 0xb8c12182e484ab 0xe241c787f70e86) (w 0x30642d189dd0a7a 0xcb42b882bd04aa 0x339c7158c668487 0x27a45cf8adb1662)))))))) (q (q (q (q (q (q (q (w 0x13243cb879d0f3e 0x10fa12aca3f057a 0x1b74715844d095e 0x21045cf8b3119ce) (w 0x13243f087e713d2 0x228a207ca3f057a 0x218c574467b978e 0x2e0427188ad1c86)) (q (w 0x12b44f584f48f67 0xefc1c287b3080a 0x13240ac805b081e 0x3ac0728571057a) (w 0xde40958a3f023a 0x3c434e84610cf6 0x103e133812b147e 0x27a43e98ce70f41))) (q (q (w 0x1df43bd878314c2 0xd3c1e28297045a 0x56402d825505c2 0x39419682bd0992) (w 0x4ac20783df039a 0x2b3212ac267023a 0x1eb43a183bf0a8a 0xe141c487f703ee)) (q (w 0x9542d189dd1092 0x254c196824301d6 0x1bc426482d90ae2 0xaf413380d50d3a) (w 0x2b6c5a442438866 0xb8c33d879f04ab 0xb6634e834f06f2 0xb940e58b4b0671)))) (q (q (q (w 0xaf43f5874305c6 0xa5c1164339865a 0x139c00d8023078a 0x1df416c83391d52) (w 0x8e19682bd0562 0xefc38283851449 0x104c2488a1706f2 0x1394296852f0a72)) (q (w 0x282c56d8b311692 0xb943cb879f13d2 0x1a742648023039a 0x48c1968571057a) (w 0x1dcc50b40238256 0x30642d1853d070a 0xcb42b882bd0046 0x145c62288b88047))) (q (q (w 0xefc1c285a30252 0x8c0788a1706f2 0x28b42b882f7065a 0x99c06a84330486) (w 0x102c5d44023857a 0x144211424383ee 0xb660e68c428563 0x1b4c5e386b7125d)) (q (w 0x103e3ba859c8673 0xce6011869d0671 0x2492209c4b30fa1 0x1a7436985170d6e) (w 0x274402c87ee8867 0x16634e84c90866 0x1adc7538c7b1259 0x19ee369869d0d0e))))) (q (q (q (q (w 0x8c34e857100b2 0x3c9a02cc0f10672 0x1942be8ccd183e 0x21fc55e88bf0c82) (w 0x33541cb839f1e1e 0xde4583899b077e 0x24ac47b889f185a 0x3c402c8515145e)) (q (w 0x1a7436384c901ca 0x16619c80d50046 0x7a436e81610f19 0x2f2c33d46dd8242) (w 0x15c42198409148e 0x16419c80230d3a 0x1647028a8480b3 0xdb2011c0230d3a))) (q (q (w 0x170c40e88130f0a 0x16615e85af039a 0x275219ccdf913c5 0x212a1b6cdbb0d62) (w 0x28d4313852d159e 0x3b4a219c3df14ea 0x278c50945c39bf2 0x4a4465467b996a)) (q (w 0x98c1df8ba91446 0x2c1c15e81f90e06 0x24e461f840906f2 0x1adc6b089051156) (w 0xdb46dd86870d62 0x35434e84c901e2 0x7342dd426385aa 0x1b8c33d45bb87be)))) (q (q (q (w 0xa14620467b86ee 0x288c3cb83c313d2 0xd3c1bb8cb505c6 0x47409488cb1742) (w 0xaf40fc89b31752 0x24e461f840905b2 0x1ac435b8d61120a 0x98c1b68dbb0d0e)) (q (w 0xb5406a869d0992 0x128c5c940238046 0x29fa131c6e30e3a 0x7bc66f428586e6) (w 0x29fa16cc6c714fe 0x1a1c71486c711b2 0x354363828505b2 0x209411042858046))) (q (q (w 0x1fbc3f98815173e 0x24545bc8b310b5e 0x109c26488e91226 0x2de42da42218812) (w 0x287216cc427122a 0x245c29682d90b6e 0x286c381870511d2 0x1acc343869d0de2)) (q (w 0x145411042d99b76 0x287422a879a8443 0x245c110836d8b6e 0xb641bb8373123e) (w 0x1bc46dd86890d66 0x1ec451142218d3a 0x245a16cce8d077e 0x24545bc88e90b6a)))))) (q (q (q (q (q (w 0x14b4714842711b2 0x1acc343869d0e0a 0xdb42d844559b76 0x23a448b890703f2) (w 0x1adc22a837706e6 0x3946dd86890d66 0x1a7437882850442 0x36ea011c02301aa)) (q (w 0x2d22011c0230d62 0x364206ac0f1158e 0x19dc56840038006 0x7341ef85ef0443) (w 0xdb61e48e42850b 0x11562be83910b45 0xc8e1918b0f0989 0x1c62251c28d0641))) (q (q (w 0x218c27b85eb061e 0x382a2d1c7ef1042 0xdcc530868d16d2 0x387448c8aab0a5a) (w 0x187430d86b71262 0x15c42d186870992 0x186c30c861d0992 0x1acc4da86b1138e)) (q (w 0x267a2d1c6b71262 0x8c6dd85a30a2a 0x168e31d89e28047 0xe4445181b502fd) (w 0xad44618723160e 0x25b430888fb1e36 0x358449785710a2e 0x2e9a2d8c6b70d66)))) (q (q (q (w 0x180c30282f70c3e 0x36ec35b80230b62 0x17ac7108a7e8bd7 0x16c4301860505ee) (w 0x16c66dd80230d8e 0x16c43bb8603145d 0x36ec35980230d8e 0x17ae34e87548b63)) (q (w 0x137c4d485ef8a2e 0x25aa30ec6b30d12 0x1a2430585170bd6 0x17be2f788f88c3f) (w 0x10247108bcb1229 0x1ac44b589b30ab6 0x17bc28b85eb0a2e 0x8c26f861d0c3e))) (q (q (w 0x8e2d88dbb0d12 0x134c51784270bd5 0x1b1c26f85b10046 0x29d2011cdbb0d12) (w 0x19aa2adce350b46 0x21446b58d810ca2 0x36022d8c6e50dce 0x9322f7c3c118ca)) (q (w 0x16c46fb461d816a 0x17342e783ef1296 0x16c62d986a50c66 0x28d4241851f10a1) (w 0x98c32e8cb514ea 0x37e44f18b93175a 0x4a422a44838d4a 0xff41bb86e088ab))))) (q (q (q (q (w 0x17342e780371296 0xde2d986a50c66 0x187e09581f71091 0xde422a8c45118d) (w 0x73415e80d5114e 0x1d5601184c9065a 0x2c1c3aa8dc51399 0xaf419680d5114e)) (q (w 0x8c36489b90992 0x225445340d5839a 0x1dd665589348ee7 0x1b240eb890101aa) (w 0x337c48d40d58046 0x1b240eb80d50f07 0x229a06ac5b70046 0x1b24517478d8a7a))) (q (q (w 0x6441a38d808f43 0xde45838553077e 0xa1407280f1114e 0x29466f891b0f42) (w 0x13242db80d51346 0x8c36481d71202 0xa1635c848281ab 0x3544d782d50b61)) (q (w 0x1b240eb89b912e6 0x42417f44838046 0x1ec45118d2a8aa7 0x1e861b983bf078a) (w 0x1a942e683ef1bb1 0x154c3d088a68f67 0x1b046ef8f348fa3 0x19043e889350592)))) (q (q (q (w 0x154c453853d0f66 0x25cc241891b06e6 0x26bc2d984c909be 0x1b2401189b901aa) (w 0xb5401b44838b32 0x1f4626f84270f67 0x4a42598a6713b9 0x14f426487a09097)) (q (w 0x3cd24a5c553114e 0x34c43608ddf03ce 0x246c4a589350592 0x26bc0eb84830fa2) (w 0x8c36489b901aa 0x1f4615e84548907 0x75c4d784df0f65 0x2d023d9c4270d92))) (q (q (w 0x24d455c88c70a5a 0x39463b82831d9a 0x3a3417f83bf0f62 0x28bc3d9891b06e6) (w 0x1a9414289cd0906 0x1b244dc80d5135e 0x1e46ab40d58046 0xa16037815880f3)) (q (w 0x120e09481b71481 0x1bca3d9c129118d 0x8c3aa89011e36 0x1bce01187750ae2) (w 0x3c6c32b8cd711a5 0x26e437989af0b62 0x15c4011897305aa 0x168c33245b1945e))))))) (q (q (w 0x168e6e2864f1c6a 0x8c4dc85b1139a 0xdc30889ae8b63 0x1fda32bc4271202) (w 0x277407882a11032 0x4a4453834f196a 0xad44638b07078a 0xaf432b8f1b0b82)) (q (w 0x137c16a8cab126a 0x26e406a85b10046 0x1e8449a45b18046 0x229c29e84c9063e) (w 0x2a9ca2f0aa6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231979223440663917566649083371293077455485437705601028),(1,4990064567660894311008860789604486),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,6235476935654773530676),(12,99135754459968184181366789),(17,139104931733589),(18,124521868339641412000743429),(20,103366240837765),(22,954875284611965065),(27,76473081517828225436647592),(29,99135754491495030974504967),(35,130868802688602808906743815),(44,2190757759856118114494891994456068),(53,7674750854955969683591),(60,110511455912069),(82,15099961385),(87,11274756136),(91,67103426701360601070977159),(98,1491011),(104,2576175541549289389421073097367607),(105,10404368998033204142103),(106,9334529940038984851541),(108,14093884496541143916583),(109,1720444882952609847),(122,19949194611137382822494212),(128,6936791010669057196179),(130,123159597981865),(137,846776247090651269),(139,711654512695975969),(150,25691666153878105062809606),(162,7932901679850289528979),(164,100616656642183),(165,74357461301979076927676551),(177,487333532955966191557898434356806246760452),(182,66196437058138960729112723),(185,1906700024235119248655621244010518),(186,1026943868463743049),(191,16783410208714565355257269412828520470),(210,66497967581804913314947220),(222,129754184147025),(223,1391662868097286164),(224,140200014921878),(225,92919873806472),(234,2150175607069896720337864199553028),(235,9150346227178059522133),(244,2150190460839210870385628521054212),(247,16712122597),(256,1135032463242166447),(257,10847144907794660253702),(272,257522056684620191652565516308),(279,1135000024628928636),(280,1139536614974136489),(281,127004733988935),(287,75264155684703896891342982),(289,1764772679749100620277202274140167),(292,1071976571437711533),(294,12483674284),(296,93091014604860055328292869),(298,15827743311141397766173),(304,96768366002311),(305,1148557009710866622),(307,67),(314,735374770530772821302925762601),(320,5030587289350263811487800436637816),(322,110510986133639),(323,1121527164602957921),(330,12148007057),(336,11745435812),(344,963883583378350223),(347,1031424932129874068),(351,11363757331797856657444),(354,11437373169657520111635),(355,163425616602537183589726994436),(364,139100838863007),(372,93089354384378223936118804),(373,1035951067718484041),(374,1720444885033402430),(376,1107986124788383891),(377,1040432131183132807),(378,103366241058964),(379,136900472537128),(381,74660172403752198122938532),(383,16980025492),(389,257519336601526065335468851208),(396,1099008066954502308),(397,7932955736241568268438),(398,3547423),(399,1499317),(400,104465886920854),(401,74357424264360896213958824),(404,2892073),(412,140204712960191),(414,126035017979635242799349786),(416,86321730297989),(421,103365905580191),(422,1116980128896811128),(430,2535603289261842429467073706270749),(431,32947139568993738032529436),(436,9002826355171669549204),(437,139100905971886),(438,262470492295739760873408970758),(445,1711436584052219964),(446,140204713099445),(447,17114177695),(448,139100905914525),(458,38085074311364760144543774),(461,28413151353713248545513494),(468,105015642783903),(470,936844940431990924),(471,1302589),(474,124825059254940277282226198),(483,80273342496835),(488,108311694327940),(489,109411205955716),(490,116008275722372),(491,124804368744580),(494,99135754586074471910154310),(500,257522056942897136030431387656),(501,247610980104290664207699984388),(502,11953940565911115702276),(504,9408979022450766872749),(505,981901280825409620),(510,954875284611965060),(511,1103508914581086358),(512,99515802632276),(519,250093207855174734044971270217),(521,99135754568056224505733137),(522,12027736550504854511622),(523,9076870067985174880457),(524,2150183035919168982243682177048642),(529,963883583378350214),(530,1035941177416278150),(533,95042366073930911362527560980557025732288188774539284),(537,347130056044097370878699504039477400477737),(544,1031424932129833108),(545,1148518521837527190),(547,1108003718115508390),(548,1139544861512736937),(550,15053020595190753755202),(552,112709740839044),(554,38386604889070060102369311),(555,113809252466820),(557,1556541),(558,120406322233476),(559,314474552489432268587323875345),(560,224307217989731),(563,37783433336941040001228877),(568,100616656552071),(577,240188780772717484929842405393),(580,12027736547755672788998),(590,75264709141078651300274302),(593,1076464776828543126),(596,1040449725315408017),(608,1139536614907257008),(610,74357424264358147099312296),(617,136904499298400),(622,981902380739747986),(628,1540314091997552725),(639,140202632208543),(654,129661795582611912733114394),(656,123709957972125),(659,1148544913740783817),(660,1031427680908943508),(661,1139531116677685405),(666,12544348975607361216585),(667,2576123542325499983154278962634772),(674,3456788386828252150479423600743773566494982150),(678,1139537160904163382),(680,38388006895679902000422967),(681,76473708490903364328661064),(685,1148557009576845500),(688,1135030266232471708),(689,421964425521710937873090705925288419704836),(690,1108016912255041711),(701,38387232159450403762200638),(710,12752224429),(712,9408956492908697215096),(715,9371954918370355814558),(717,923334691171475592),(721,17114833127),(725,2576128491667288936085707345477676),(728,76468985786640627026010165),(730,2109625644956638050465994297081897),(733,2109620688360408632540763789795348),(737,140204712960188),(741,12618036868861838041110),(744,129757741613220),(747,231981141728482844655400983932343267865469223761395716),(757,9335174023513498091720),(759,9224227824150015893661),(760,139102986592444),(764,130857387475110),(766,17114800357),(782,837764099362381959),(783,232759024547746369773009969159),(784,21104030009139818081447655068085469228),(785,31133049957871486172020743),(786,2150128559605231334346751075393563),(791,1639370194458083372),(792,1639378441399271468),(796,16980222109),(798,4686035998005518393373),(799,73752924623208216073109653),(801,1135037413527748780),(805,1648378493358686254),(806,1765480330611507246),(815,1144045712428351662),(816,1148557009711169726),(829,140204713099453),(842,1108012517094113391),(866,3166850113202627131669033295454382120826470417),(874,9371648620261259255829),(877,1711436585125765173),(878,2531777675876511162295756574443143872277326548116344856580),(880,139101979844796),(886,74357940935341591244529842),(887,1144031963700273247),(895,37782916796576829731733536),(896,12483698857),(899,139104060407996),(901,64685132308770367875653798),(912,140203706269886),(913,8486322015906839584791),(915,1751936540138848260),(916,1121531005711491109),(917,1769950938648330244),(918,118210252169382),(919,1787965337157812228),(920,128450951049373550557331463),(921,1823994134176776196),(922,1842008532686258180),(923,7748447747163028619411),(924,1751958533056086060),(925,15385147558010427047996),(926,37782326446705681700921364),(927,255044061059611542803102113814),(928,11400650838089163833364),(929,3547445),(930,995412079304810661),(931,1769972931565568044),(932,124826092160020613624643610),(933,9924825742699498405954),(934,3350799),(935,3547409),(936,14352044320389790793794),(939,11364045558875070693396),(940,3350805),(941,81919253839900),(943,3350811),(944,3547421),(945,1108016365720871110),(946,140204712829085),(947,3514655),(948,38388007008281438160666684),(950,3318049),(951,3350817),(952,8121016421),(953,5030423855269224983958961460256799),(954,139104864895030),(955,136904633532512),(959,604184562976222496840935071894),(960,3481897),(961,9335169519360221839412),(962,3547433),(963,14499618272979467206722),(964,14942340130748496445506),(965,1783483730447679532),(966,9150287688079015387221),(967,1819512527466643500),(968,1842030525603495980),(970,1107989424464371881),(972,2531625),(973,1121526064957112516),(977,31737428024996221322945990795324604424),(979,3137847),(982,3547447),(983,1148557009912430780),(984,139100369068205),(985,9150296695277598728215),(986,9408947485158747136157),(987,3350845),(988,2109620692288900960889202582781972),(989,74961665921338910543364244),(990,3252549),(991,31133566520768538924982345),(992,66527366127657),(993,37782326446705681365180436),(995,3252585),(999,3449161),(1000,38386604889070060102393887),(1001,3514697),(1003,1878068121400131634),(1004,1896082519909613618),(1005,4612068855185597153309),(1006,1945622115810689074),(1007,80273342496875),(1009,257522661221316971963724513287),(1010,38386973855493776128655380),(1012,309515538334606165947242061853),(1014,100616455315606),(1016,1107986125795221654),(1018,6641544021898312056884),(1020,756685010740740136),(1021,1026900988382969956),(1022,900800198816596040),(1023,954843394345042004),(1027,3514721),(1028,1134987379439861884),(1030,1143994578694602878),(1031,963850593599782998),(1032,819735405523927094),(1034,3416421),(1035,3449189),(1036,15975623494759893843988),(1039,2941225),(1041,3449191),(1042,3481959),(1043,125906632220841),(1045,1035908187637710950),(1047,127005875314824),(1048,269902968788186869195566759980),(1052,1008886589873487968),(1055,810728206269186100),(1056,1860053722890649650),(1057,657604719426961424),(1058,1040435979809554582),(1059,8121016393),(1060,232759024547746369773009944598),(1061,16118796223202112717340385955648102417),(1062,1026930674324283433),(1063,73752887527039391577047177),(1064,1117012568181407864),(1066,75264155630653003640766633),(1067,1040435979809603750),(1071,1860056473481756734),(1072,1116993323036344440),(1077,314470321470415540720478142508),(1082,66525352878121),(1083,1040455772025577638),(1088,11812511903),(1094,140200350310545),(1098,29319919496391666742583325),(1099,1040455772025577641),(1106,232759024658453856363122958367),(1110,38091802664553436955885051710210602767118512570374),(1114,1040432131183288470),(1115,711649014467035166),(1122,1035945576267300947),(1126,1148555360644874430),(1127,139103590383803),(1128,77078356169943726322843768),(1130,1071983720276615343),(1131,17114652877),(1132,9335165015761937146024),(1133,9335079442970970595496),(1134,8120606761),(1135,1144044063160664238),(1136,314474552489409757186391203893),(1137,571993285661066193087746924678),(1138,125906229469331),(1139,93695551328666912121331753),(1143,948365436718558074480762478614),(1151,314467903544836201234215338025),(1157,38388007003766291043885087),(1168,1035953266741813289),(1169,8412526038464355958916),(1177,8120999977),(1181,1148548762367180998),(1182,66527433252917),(1183,140203236311206),(1184,262468981064678267941168398340),(1185,2576128490155799620174094440783916),(1186,1148518522240204950),(1187,38388006945224996063715360),(1188,1099004218327867565),(1190,314474552969101674194794111049),(1191,96218610172040),(1192,1121496371229933622),(1194,140203572125872),(1195,1873567272162672702),(1197,12282355862),(1199,983027757818548728225922727940),(1200,1040457421293019305),(1201,9371972920119111884869),(1208,2109620680803662948188856632287240),(1217,38388006954232195318456352),(1225,981902380337037398),(1232,1148555359906750654),(1238,33551602663459632861003820),(1243,73753182891143742128226472),(1248,15385134050510213890067),(1250,262470492037476332793191841836),(1252,1144034165945630846),(1256,12618036868861838114889),(1257,12618036870511105556559),(1258,139654687866952),(1259,8117553768172308562060),(1260,1720444885033271358),(1261,14093884498192558907423),(1262,1540282755446382614),(1263,779213455781740692),(1264,114860497212369227316109380),(1265,17114325164),(1266,1720444882952806462),(1267,108313439240333),(1268,3383639),(1270,255044061059611549399232200712),(1271,3383607),(1272,14093884498192760234015),(1273,3416445),(1274,57730893922596551362256925),(1275,37783433354953239219109968),(1276,37783433354953239219109920),(1277,37783433323428041827393568),(1278,130857387319462),(1279,140203706269907),(1280,103670074928321627548999702),(1281,1540282755446104086),(1282,11437260579666835972118),(1283,93694961032856553415680031),(1284,12544348973408069525524),(1285,3383679),(1286,1116992775226073129),(1287,4686035996358868451388),(1288,38388006873161902319960095),(1289,1148555360443285679),(1290,140204511650014),(1292,4685864854622810071071),(1293,135802303979668),(1294,1067452076055625780),(1295,134702322122872),(1296,139104932896988),(1297,12819202207),(1299,16710795336),(1300,136352931709012),(1301,8053751880),(1303,8053850184),(1304,110512998875188),(1305,98961684234292),(1307,9150657026134043983974),(1308,274854729019115366590001463342),(1309,1148505326489878670),(1310,2109625643747786017824911181217800),(1311,15089819494550180372486),(1312,29319919527919614859411478),(1313,3137889),(1314,1724931989905735712),(1316,15385147560759206117436),(1317,123151745450056),(1318,15100182600),(1319,6443139144),(1320,3121461),(1321,6443155528),(1322,127005338443912),(1323,69218825511269061470003365),(1324,11474145060614866092068),(1325,1148518521434792086),(1326,107598235323379625314820132),(1327,905320291856646280),(1328,3416405),(1329,2892117),(1330,139103590695108),(1331,12654903335411828523040),(1332,11363739315200122454036),(1333,29319919527919614859722784),(1334,9076838540038265970854),(1335,968378385771675798),(1336,3449173),(1337,115465033918161135642271766),(1339,3910970979345934680080),(1340,100061195862070),(1341,8412724170455587283040),(1342,14295171158),(1343,98964100153396),(1344,954868135906754644),(1345,1540265),(1346,136901412257846),(1347,136905774579798),(1348,38387896215219308503482400),(1349,900801844728102964),(1350,136905640345652),(1351,1116974629257904180),(1352,139103590645948),(1353,139104663568468),(1354,66527433236521),(1355,100617126486151),(1356,139104663568436),(1357,9076622340864785694855),(1358,1098981675319402643),(1359,1098995419684708499),(1360,12752224425),(1361,815244451958202516),(1362,140203571675311),(1363,1148557008569761967),(1364,16711983287),(1366,7822230220958086635652),(1367,17114202271),(1368,267426484283635825972804730953),(1369,2089141),(1370,8120623157),(1371,86321730314376),(1373,1098981675453816980),(1374,105015844151461),(1375,3416373),(1376,1116972980930379896),(1377,16710811732),(1378,29319845718424220560777236),(1380,210474592166826171374978236436),(1381,8053768264),(1384,257522057164249056065618214932),(1385,29319845709414273399390228),(1386,855784546259771542),(1387,140200551833772),(1388,128150748948012475185659933),(1389,3514709),(1390,11342741640),(1391,125906229469320),(1392,14020097521897922011165),(1394,3383655),(1395,13171443699621292458022),(1396,1720444883154198590),(1397,116010759012502),(1398,139104194699440),(1399,1040428282288341127),(1400,95119098544264),(1401,99517413531784),(1402,1556649),(1403,115465033918152339079282710),(1404,15237582613719651172374),(1405,118207634505758),(1406,130853696282789),(1407,130853494923400),(1408,4686035992510107918365),(1409,11342758024),(1410,1143997327339405366),(1411,16979984541),(1412,3121509),(1413,108202919607636520111628361),(1414,1711489362825265212),(1415,12617900199),(1416,9371954918370892693659),(1417,628941247698974383220349649038),(1418,11363568181163262910484),(1419,3449175),(1420,4686035992510107934751),(1421,257520848090887012944982867976),(1422,257520848090832965900962103304),(1423,1148557009711120606),(1424,314473645684251975838515740710),(1425,1116979029250982008),(1426,1711498158918287452),(1427,1878069772278267964),(1428,1589839396126556220),(1429,37783433305410893599178784),(1430,11363464596172743024676),(1431,14020088513049064284205),(1432,12618144956902162448454),(1433,100616656683143),(1434,11437260579666835972134),(1435,107598235332395619655786537),(1436,1121527164602982497),(1437,1724931989905834064),(1438,38388006895682650443800607),(1439,3514711),(1441,732891939054749636707565772838),(1442,12986944727638283100177),(1443,1711437685778645084),(1444,12544222866021097578525),(1446,314474552489270129104798400543),(1447,107598124629397786098835497),(1448,1499293),(1449,12986944728737324982289),(1450,12752126013),(1451,1540282755446382662),(1452,37783433305411993916112928),(1453,130855776870576),(1454,38386973855493775927328800),(1455,1148555360644874399),(1456,119989023840511190087385094),(1458,15973351533),(1459,11812462749),(1461,12544240884268099321929),(1462,1585381974309830688),(1463,16712122549),(1464,309521885785499995704404811836),(1465,1715922041267847188),(1466,631424987086559104494945886260),(1467,1135037963283333292),(1468,8412616116498780954676),(1469,314474552673922235021151223861),(1470,9187509989583680348329),(1471,15385147574503101579341),(1472,123314344747336099095494722),(1473,106389051217826614903824401),(1474,981897982156251301),(1475,1098981675453816996),(1476,604183957996758822215589634212),(1477,1040433780048076967),(1479,8117414171977157157004),(1480,9003042535651304448173),(1481,1148557009710989502),(1482,37783433282889047305846804),(1483,37783433354950489835978772),(1484,14610298737421724516418),(1485,12685058222),(1486,9076838540036319576233),(1487,3481929),(1489,12544222866021097775172),(1490,841875394796636959252603879444),(1492,215426352397754669868924583958),(1493,35560053822438429053509060171913379878),(1494,1148557009174192318),(1495,12618144956902162473030),(1496,6715317457704702353462),(1497,11437233557519181594646),(1498,1031448573777313925),(1499,38388006873161902185701407),(1500,732891031327367257607480066056),(1501,8117414156583860076691),(1502,7674638263315883761806),(1503,29319919505397767626555414),(1504,9371909852130196578344),(1505,63475173286816934754680979),(1506,959367336615452819),(1507,16712106215),(1508,1035937876733272169),(1509,38386973832974677473402909),(1510,37480722203628425615786021),(1511,9933226007),(1512,74357424264358147099336872),(1513,114360551874702),(1514,8117553784115361456276),(1515,8486529194685113376822),(1516,314474552489270129104999727135),(1517,12986944728738600427593),(1518,15906357421),(1519,10067542025),(1520,9932300297),(1521,12987647335360782647388),(1522,113260906021007),(1523,1482925),(1524,7822131103828367826967),(1525,9408911461310067622054),(1526,1134994527406293116),(1527,272378244514564324466885181462),(1528,139654687866976),(1529,9371972920119112179817),(1530,1121500773102272671),(1531,4612235505416387600413),(1532,314463067140644518311135330335),(1533,15973589168),(1534,113260906135695),(1535,1026918033095172228),(1536,314466089897982970494527447060),(1537,1121531562178674784),(1538,7748766872050519959116362566647870),(1539,12752167057),(1540,12544348967910376710164),(1541,17114300561),(1542,8412616104406569263134),(1543,37783433354946641343717405),(1544,12544348966810663755796),(1545,262463237744553761983627837444),(1546,1121523316177813670),(1548,3468402264857574031380),(1549,103915996954748),(1550,12685000861),(1552,5152346095370369300684856124219412),(1553,9003038032051945513128),(1554,9371702663459204046949),(1555,1107994922022486151),(1556,8412616117600708796470),(1557,886468435123296017398301794342),(1560,31133234447846165530722324),(1561,14093884498192089145375),(1562,1556655),(1563,118209647952019),(1564,8438113818589674278390267153891401),(1565,12282364061),(1567,9371765743541136334889),(1570,1540255),(1571,1108012517094187174),(1572,1116992766971650089),(1573,104466222629009),(1574,85839452097665674579779604),(1575,9076838540034976899143),(1576,1107986125592780823),(1577,3481957),(1578,12752117927),(1579,1540159),(1580,12617769105),(1581,959370086871089300),(1582,9076694401208206639236),(1583,1540279),(1584,3006791),(1585,74961665921338909268279441),(1586,75564874335441879278280861),(1588,8117414171977157157012),(1589,8121016361),(1591,554644290319050844056945598517),(1592,93090424327065744601137181),(1593,9408947485157673500831),(1594,2109625640725028683870277619466262),(1595,9002871398865464369329),(1596,819750800968704151),(1598,8120770601),(1599,15200585535083281694728),(1600,130856984846512),(1601,9076870067982288863382),(1602,17114259625),(1603,614073271440084235149839622229),(1604,16980287669),(1606,8412670170691841892436),(1607,1148553159809417388),(1608,14020088513048594579485),(1609,1031423832416747653),(1610,2231322579063421455341686649856038),(1611,1040435979809628310),(1612,963870386419851397),(1613,74357940935336641697374386),(1614,9297978755151536250903),(1615,8117414159882394960005),(1616,13208332683068834390054),(1617,32947139744644019507281964),(1618,140204243271857),(1619,792725353370058887),(1620,11812569247),(1621,2072759),(1622,1099004218328064201),(1623,9298185943824139460677),(1624,1148555909729329329),(1625,123707138408500),(1626,16980091054),(1627,1026919679207571497),(1628,7896021713497137275014),(1629,12544348966810663952413),(1630,1135011022027219100),(1631,14093884498192089202719),(1632,1026941673467609245),(1634,16711606453),(1635,134152566751389),(1636,8412616116501197168692),(1637,9298185943824139755625),(1639,12544240884268099248148),(1640,824257697989820468),(1641,9408879935012627415209),(1642,12617965713),(1643,16980041897),(1644,17114833079),(1645,860283745827127432),(1646,12618009843415648755743),(1647,139103523217576),(1648,2089338279360887753966861708214294),(1649,7221379674952900441184299689615428),(1650,1032498818955718821412696924228),(1652,12483698833),(1653,12617908287),(1654,7822131125818600448055),(1655,136354475081824),(1656,8412679160296561352741),(1657,1116994974048518160),(1658,38388006895683750760792096),(1659,118209782390943),(1660,105011816611870),(1661,314466089898014508338383159316),(1662,77078171589914098054824056),(1663,29319919527921814218211350),(1664,108202698242201285109932073),(1665,9298059812248247607377),(1666,9150589481488032718968),(1667,7674638254518985359493),(1668,93693817303195486557224967),(1669,1148536114761842847),(1670,140200350449823),(1671,6494033123002691993736),(1672,103366375375007),(1673,1720444882952609823),(1674,115758115495227372037423126),(1675,1711436584052031547),(1676,1711436584052023325),(1677,140200014823574),(1678,932341890560434316),(1679,2150158272886700134584118252052486),(1680,462801633109047799366691630839095225655302),(1682,7261870192367526602089158662348838),(1683,93693817303195487094300710),(1684,13208337187768711176199),(1686,140203236393136),(1687,13134568226422474448964),(1689,14093884489946423287870),(1690,126034354081518715711144013),(1691,140203236507838),(1692,134702322122836),(1693,13208337187768912502791),(1694,905332389907144840),(1695,13135104156977221902372),(1696,15238087035022408949847),(1697,99135754568059523376398344),(1698,1031423831812767891),(1699,107599010100150317097787465),(1700,89464347826474012186419205),(1701,968378385771700374),(1702,100067436838928),(1703,1783486482179801134),(1704,139649856028688),(1705,1720444884026376251),(1706,2150158273491421285300415744196626),(1707,86321730224261),(1708,1108012517094252719),(1709,29319919527918515348176916),(1710,9335169515514481582200),(1711,140204243140780),(1712,136905774579814),(1713,314474552489409743442361442333),(1714,11342758023),(1715,1008926177124515936),(1716,12987449133546267705376),(1718,9261364528668149719208),(1720,7708157486397782161131526119137362),(1721,8121000009),(1722,38388006895683750760775712),(1723,38388006895682649101434911),(1724,99135754568063921825587268),(1725,1148554809681100897),(1726,2941239),(1727,122408425186410819356295234),(1728,1523889),(1729,9076798001593969721415),(1730,9297978721614351212598),(1731,1116993324244205596),(1732,11812593807),(1733,954862632442249232),(1734,1540241),(1735,8080520668436440973452),(1736,74357461319984127709347974),(1737,29319919527918515347783700),(1738,118211661054084),(1739,38387896273767753061204000),(1740,1720444885033402462),(1741,1067478469435760772),(1743,93695551301644764265496583),(1744,13208337187768711651407),(1745,15839387824),(1746,9150346249170507038840),(1747,31133566520765789206003734),(1748,1148553160413692102),(1749,140204444541154),(1750,1098995419684708530),(1751,11812585629),(1752,62871669684270893469147278),(1753,139105000005852),(1754,1540340480276619286),(1755,66527433252905),(1756,1724947384947671100),(1757,16980582646),(1758,66797837569700770466988063),(1759,63140865368410444705342629295335899156),(1760,38388006895683748747452445),(1761,66527231926313),(1762,17114652849),(1763,125908041703600),(1764,37782510954696409440813088),(1765,37782510954692559136620573),(1766,12580949705037439189012),(1767,7010550965365929853073),(1768,980480550969046753614878007362),(1769,1022576860345925811727336153143),(1770,38387896242220013063675951),(1771,114358941221000),(1772,626471413061271037147977580700),(1773,140201625632927),(1775,125906229543045),(1776,29319845718422569682706454),(1777,12617996332616766644255),(1778,93091014604860055328464916),(1779,309514329740872988338164072470),(1780,29319845718422571293335581),(1781,96768366002309),(1782,1067452079008948356),(1783,139104060407965),(1785,1148516872367800350),(1786,129756265054383),(1789,4612077878327971848221),(1790,900820540922560584),(1791,1139544861513105572),(1792,8781690619463803961513),(1794,16712106167),(1795,12987079838376688615455),(1796,92918800089233),(1797,1121499673456427156),(1799,13490266278),(1800,1139536614974202029),(1801,118211661512887),(1802,1585381974309847132),(1804,107598235323386772274618404),(1805,17114800359),(1806,15385134050509878386741),(1807,15839396009),(1808,16980025513),(1809,8120623145),(1810,837764648178663557),(1811,11812593831),(1812,139105000005820),(1815,815248301188522150),(1816,9408974511706863960236),(1817,31133566511758590756855830),(1819,874024055631680178739441246263),(1820,119687567288493311217205314),(1821,77078245480485829779841196),(1823,15237506058024618049574),(1824,17114800372),(1826,14093884496544365551703),(1827,14093884498193632993367),(1829,1022421581635739802),(1830,4990062091780815668180820811907206),(1831,12617996332616565317651),(1832,15100870713),(1833,963883583378350217),(1835,12617851039),(1836,1107989974220185766),(1837,118208171507848),(1838,881444743842984925567394422825),(1839,255044061059611542803102113823),(1841,124825428261900238379884582),(1842,12987070831177568526368),(1843,255046176864326375480163336233),(1844,12987079838376689066064),(1845,948300456955753788162622021654),(1846,309521886043794948981476966473),(1847,93091014622876103306788905),(1848,1035941177416278159),(1849,14093884496543895789647),(1850,107598235323386772274356229),(1851,17613609726801645310645872814238875652),(1852,14647106653327127003140),(1853,517249969098023311461261407400700556984364),(1854,12282364063),(1856,99135754491495030974652433),(1857,1022569908321486752808014635049),(1858,92919269867653),(1859,936859235224002702),(1860,119989097627488584571437060),(1861,115465033918169381509677135),(1862,16980025520),(1863,76170739341910684661153820),(1864,995412079304810628),(1865,9298257990975031836726),(1866,9297834622371274080308),(1867,9076838540037124972679),(1868,1107986125593870486),(1870,14610298719827592028177),(1871,12617965727),(1873,119688342168844044039979074),(1874,140203236565190),(1877,139646432886812),(1878,140204712902839),(1879,89465565527763906139070502),(1880,140204511649982),(1881,140203236565158),(1882,140204511576247),(1883,9297839136966555172918),(1884,139103590645956),(1885,1099008066954502340),(1886,76471790025018298937933876),(1889,981897982156111924),(1890,125906229543069),(1891,1135026966690889852),(1892,15385039471619370270793),(1894,12617875615),(1895,140200551882933),(1896,17114243241),(1898,17114202269),(1899,17114144925),(1901,140203236130925),(1903,1099004218327802025),(1904,125907236135081),(1905,125906766438569),(1906,64080595611985658938466468),(1908,981897982156013608),(1910,17114833065),(1912,76776124359207864006148149),(1913,13134568226422474448932),(1914,12617964804669790674951),(1915,13134550211474074664996),(1917,8117414155483945795731),(1918,6494042131301458346120),(1919,1008892638194090080),(1921,5571340099208631459860),(1922,75566903486297736943493277),(1923,815244450481340432),(1924,8264961066681494143029),(1925,1040432130579153043),(1927,12819292332),(1930,5071067921682612971941755547238550),(1931,102265924141192),(1932,102266125492383),(1933,16979927199),(1936,93091309770781282659614765),(1937,11342700701),(1938,63475505413778654446649491),(1940,900812842528735260),(1942,12752224442),(1944,12282306717),(1945,1148554806257565748),(1947,9076897063191639670932),(1948,136901278040116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22122e0c08315e5 0x7ac2e9465798c6 0x14c2fd43f587ea 0x16c42a9891a8de7) (w 0x1b841fe45538046 0x17343aac1eb0dc3 0x26bc2d986330b9e 0x24023d0c4270c22)) (q (w 0x137c3d088d39506 0x2a6448d855306e6 0x35401189b90b62 0x16c619787d08aa7) (w 0xfbc5c284b50cd9 0x173c2e686e51b02 0x23c401b884c87df 0x23dc307899a896b))) (q (q (w 0x252e19980ae8f43 0x267e2a989538d9a 0x37ac332863303e1 0x32d45c58653046e) (w 0xad4541837706ce 0xfba4cfc99f05aa 0x1a9471488cf0d1e 0x16c42a643ef8c66)) (q (w 0x267c4a98f1b1186 0x30944d9454d8aa6 0x12d41f785a3133f 0x199431989b2896b) (w 0x32d448286530c1e 0x27ae1b38d810b46 0x12d250bc65d1759 0x19742fb44b593d6)))) (q (q (q (w 0x16cc4bb86b90cbb 0x8dc11d81f10106 0x32d43808b8b1bd6 0x12d4541837706ce) (w 0x2a9225ac2d509be 0x38a41b38cb51b02 0x1b8e37189210c66 0x26f43718eed11f5)) (q (w 0x154c06a854d096a 0x245430788e8896b 0x2432371ccdf0a9b 0xfbc2e785cd0eaa) (w 0x1b8c35285b30c66 0x12d42a980d509be 0x360432986648dc7 0x153465a89eb8c66))) (q (q (w 0x354371836706e6 0x2a0c371c4b50aa6 0x1c045c58236944b 0x209c0f08231145b) (w 0x20c78b42318b66 0xd9c1b98b8b121a 0x12d43718a2506ee 0x28961f789208dc7)) (q (w 0xdcc5128e2111f5 0x354371896d122e 0x1d5225ac4b50aa6 0xdc2e785cd06e6) (w 0x23e435285b30c66 0x1b842e640379792 0x16cc6ff863303c6 0x2a0c01b46e18d4a))))) (q (q (q (q (w 0x137c21386130c1a 0x380424a870a8dc7 0xad465a86530cd6 0x1c2e1b383771716) (w 0xa441e1475589e2 0x32d4512c6330cca 0x1b8c3aa89a9056a 0x109c309860d006e)) (q (w 0x154c06a84df096a 0x35609c8c96806f 0x26aa25acb8b1e2d 0x23f22a9c60f07de) (w 0x26fc36485531506 0x154e01b896f0046 0x26aa25ac0830969 0x12d447e860f13d6))) (q (q (w 0x154c1bb8367196a 0x26fc36489b512de 0x1b8225ac023006e 0x183447e89ab0eaa) (w 0x1b2425a84270c26 0x137c01b89bf136a 0x283447f40378046 0x2c1c6558297126a)) (q (w 0x1b7446344b585aa 0x24d41f383e51d3e 0x14dc56887e11832 0x3c45a48bcb0a7a) (w 0x28bc2b884b5114e 0x240413384c9039a 0x1e0c2d789bf03ae 0xfbc4d789bf03ae)))) (q (q (q (w 0x39d40b143e592e6 0x1ea440a8781104a 0xaf40e685af0f4a 0x12d462b88e6896b) (w 0x1a143304553865a 0x1b761d086bd0646 0x154c48d88d906f9 0xf944e686dd126a)) (q (w 0x25cc2ec83ef135e 0xdf64df81d71202 0x234c30283ef135d 0x8c4b9803706fa) (w 0x23c41f788f886fb 0x1b2430486011506 0x1dd21bec03706fa 0x15c429e8c190856))) (q (q (w 0x24040788267145e 0x256a1f2c9bf03ae 0x954517442b8272 0xcb415e82e30f3e) (w 0x24d22a9c0f10992 0xf944e6855319b2 0xd3c01b81d71202 0x246c1bc88a7137e)) (q (w 0xf96011837d06e6 0x18144d78d811449 0x20c7138f168aa7 0x25cc2a989010e02) (w 0x32d41b3803707ca 0x19921f2c02306fa 0x18cc2a9cf17051a 0x22843808083196a)))))) (q (q (q (q (q (w 0xd9c378888f1e52 0x298c5f146dd86f2 0x13242b8853d1692 0x23e426088f68dc3) (w 0x18cc4cd44c191e2 0x3c5c1468c810cca 0x335c49246e38106 0x3c6c37188b90b62)) (q (w 0x32d46c086e10982 0x18241be86dd06ce 0xdc1f286c90c02 0x23e455389048983) (w 0x29a4319892c8b63 0xa3410281c50cca 0x1b12370cf17047a 0x25bc45c8187011a))) (q (q (w 0x1f4041811710f2 0x1d844f489d30dc2 0x2d243f587e10e86 0x1b2430084c90a7a) (w 0x25da362c27301e2 0x3c6c36286e31dda 0x18043048d810b62 0xd9c1a78cb50d92)) (q (w 0x99c26086dd06f2 0x1b24300860906fa 0x154a260c03707ca 0x28740418cb50e02) (w 0x1bc4260890d11d2 0x18241be837306ce 0xdc1f286c90c02 0x28343e888c686fb)))) (q (q (q (w 0xb5462f8c45126a 0x24d42be88a487cb 0xe145118f0f118e 0x10cc40a8c388983) (w 0x182c26485af1cba 0xefc19c89ae8867 0x234c1f289cd0866 0xf96011837d006e)) (q (w 0xf7c46d852d0b69 0x10ce305821f0b6e 0x26bc4678d811d19 0x11244d744338866) (w 0x10cc48080170c06 0xdc1f28a991236 0xf9601189bf06fa 0x268c72884c11869))) (q (q (w 0x10ce10f84091796 0x194115879905c5 0xa5c67981f9057a 0x33641e18935141a) (w 0x26bc21989cd0672 0x3c4264860b0b76 0xa4457643399236 0x10ce30183c3135e)) (q (w 0xce448081d70e02 0xde41b98cb5114e 0xf941a7837706ce 0x8c4df837d006e) (w 0x8e01b837d108e 0x32d41bb89e3142d 0x75e35289ae806f 0x1ff219cca231e59))))) (q (q (q (q (w 0xdf6008800b001e 0xf9633286531969 0x2e22224c8cf1b01 0x2e2c32e44c183c2) (w 0x2bc22a9c6b9049a 0x19444e445b183ba 0x18ec12645b58c9e 0x19763608c828b77)) (q (w 0x6540b4809d10a1 0x194420b46c58322 0x1b7625a88e6882f 0x8ca370c6051de5) (w 0x3564126423383e6 0x1d5634786e70dc7 0x211229bc6050a6d 0xb3c5fa47838752))) (q (q (w 0xb821d4c3a9049a 0x47432b4799838e 0x233e29281788caf 0x90a115c05f0455) (w 0xb246ef42438256 0x236e3028b3691b3 0x35621fac6ad07e9 0xf344a049ab8d82)) (q (w 0x27261dc8c769283 0xfaa07ac26701e9 0x1af471d43eb8792 0x285e3088e5c93d7) (w 0x3af247fc32d11fd 0x151c3e14a258de2 0x9d619682748f87 0x106251ac3cb1aa9)))) (q (q (q (w 0x3405b43cf879e 0xbee33e82fa816f 0x1f8a0f4c3cb03d1 0xcb425a44198256) (w 0x130635684c0896b 0x3252068c6d701a1 0xe9c3da47e38c0a 0x16630280588f6b)) (q (w 0x15120b1c1cd02c5 0xf244564545865a 0x22b63018b0a8793 0x399a473c32d11cd) (w 0x186c1e74a4787be 0x2de22c80b6879f 0x58a25ac6050969 0x1acc6dd4163865a))) (q (q (w 0x298e1ef84e68c37 0x17ae0f786890bd5 0x1c1438386e70b75 0x17421c0c3810b77) (w 0x1e040b14a7587fa 0x1e9c5034a9995ca 0x1224630864a954b 0x2aae6be85ec954f)) (q (w 0x2ae60fc860b18e9 0x2432563c0f11125 0x247a566c89901e2 0x20946924acf8daa) (w 0x2b8e3fb87f30f5a 0x2452585c1650319 0x21344784b378c06 0x23e430088fa9683))))))) (q (q (q (q (q (q (w 0x183447c49219242 0x26f2426c84d1682 0x24b25a0c9050c12 0xc925a5c8eb0c1e) (w 0x26f25b1c6890d2e 0x245a5b4c9b30c02 0x26725c2c9150c02 0x20c5784a7b94f6)) (q (w 0x33442d8844295e3 0x177e2ef84f48b63 0x2e26306860112d9 0x2e244b586071351) (w 0x29547298e00971b 0xf5a5d0c24b0ca6 0x2e9e00780110016 0x215c34b82cf0aa5))) (q (q (w 0x1fd22a9c20d15ae 0x155477447f5826e 0xe841314bad8a92 0x2f8e2ac8dee9797) (w 0xe0460bc2a50781 0x4540ca438186f2 0x9a40f841158126 0x214260fc2371bd6)) (q (w 0x9322a4c5490aaa 0x78c5da42838506 0xf4c44b45558b66 0xd5c3c7489787ae) (w 0xb3c1954c2586a2 0x17fc34b8856985b 0x27942018645070a 0x282c27b84fb14e6)))) (q (q (q (w 0x29ca617c6c113d2 0x40c5dd42338466 0x3c00883d09777 0x13d21fbc3fb07ee) (w 0x353a1e5c3cb079a 0x13ec539895f0922 0x13dc13e89e4879b 0x21e6c3cd14e6)) (q (w 0xf32000c1cd038e 0x21e6c9e91416 0x618080c5057a 0x30e622784530b29) (w 0x15e461ec4cf09ed 0x1c9c3a980f68af3 0x49c4af472784ce 0x13447274c418e5e))) (q (q (w 0xe3c0fa8b349887 0x313e62784f498af 0x1c5a633c1331e15 0x369238bc9e5189e) (w 0x4ac6844c4f80ee 0x31d6787884498db 0x1c1c373863b0671 0x3b439943398e0a)) (q (w 0x1b344d140e781ce 0xcbc655892a98ef 0x31ee28689a318ee 0x144463d850d1225) (w 0x39e0738c2498f7 0xc62612cab5124d 0xaf47374c818d4a 0x5f455f8de49907))))) (q (q (q (q (w 0x283450381730f4a 0x5f609482bd05aa 0xf0c1e282891969 0x325635e8bca9917) (w 0x6d4503817d14b1 0xe9c15e8567118e 0x24d45068b1f070a 0x23445e5865b04c6)) (q (w 0x229c16a86b9006e 0x58a0bec1cd0eca 0x1e044128de501da 0xaf43d287a9157e) (w 0xdc2ad4263865a 0x19bc4338718806f 0x102427d8bef167e 0x19141468e0f12e6))) (q (q (w 0x112447f89ae851b 0x3b4174455b852e 0x192c41a872b0e8e 0xfc338871904fe) (w 0x68c27d84f70926 0x2afc3b38b3f10d2 0x1eac3d6815d02be 0xcb450381730f4a)) (q (w 0xfe15e83910252 0xce20b9c9010eea 0x393213fc6a70ab2 0x1a3c24b8495016e) (w 0x18ec38186690d0e 0x32ac1e08a230746 0xca42cf40b78ca2 0x18cc60f422d845a)))) (q (q (q (w 0x397a174cb8b0cca 0xf0a194c935141a 0x12cc4b644939b02 0x2f24367472b9106) (w 0xdc776894b0a1e 0x181c77846cf8d4e 0xca23b2c50f12ee 0x24040118a2b1956)) (q (w 0x92194c57105aa 0x2ac07683e300c2 0x1d3439a808f03a2 0x5840ae844d0c4a) (w 0x18425783dc80c3 0x18457689ae80c3 0x25641468c050c8e 0x2e7c4f48273137e))) (q (q (w 0x2cfc43387f3104a 0x1fdc18e81a3033e 0x6d42b8840909f6 0x10cc15a8b07114e) (w 0x1fdc3d6831703fe 0xaf41c8812909f6 0x15c465a8cd7126a 0x8c5158409056a)) (q (w 0x231c19482b5078a 0x6d4174817280c3 0x32d44538d810ca6 0xb541bc837706ce) (w 0x26e42b889bf12b2 0x15c40da803e811f 0x6540188d9a807f 0x37bc0858a9109de)))))) (q (q (q (q (q (w 0x131c01f88a70ab2 0x281c3d58b3f09ee 0x1a9c1c8832d0252 0x1dd42b889bf12b2) (w 0x231c030808f0a1e 0x184463808f11a6 0x2c440d7403f939a 0x288c24940618352)) (q (w 0xfc1bb8367011f 0x1ea44128c2a8157 0xf041c288e715c6 0x1024305855b03f2) (w 0x184411640ed8ae2 0x6e42598065039a 0xae42248885135e 0x3b44dc80b7052e))) (q (q (w 0xce4453852d0a92 0x24d450680ab04fe 0x3c6c5158cab1202 0x15c416a86a70046) (w 0xeda01fc03f139a 0x1eba055c245048e 0x1ac433d89e30c76 0x3b619680ae816f)) (q (w 0x1e143a18d491bc9 0x73402c86e1103a 0x1660fc82bd0c0a 0x2ee20b9c6791661) (w 0xfda0cfcca1103e 0x68e6d98eb90dca 0x2ea418a86751555 0xa362c08a14845b)))) (q (q (q (w 0x1712174c1f91941 0x73e30881cf07c6 0x293c66b860d1e11 0xca6489899b0046) (w 0x268a19cccb50b75 0x3282194c1050652 0x27a457284fb18a2 0xe9c6ed43678812)) (q (w 0xad46fa8cb487bb 0x124e08289128867 0x3aba263c68b09dd 0xa9465a4559852e) (w 0x9fe1bc827e8ab7 0x36c22c0cc8911d1 0x1602153c245054e 0x241a2c0c9531b86))) (q (q (w 0x254c2c08cdf1956 0x160466f89148b03 0x2bc366458192a6 0x28044778af68b77) (w 0x2832370c3910252 0x1b1c1b9874d9956 0x1d340574767815e 0x1d9c71486931b5a)) (q (w 0x160436686c70d4e 0x1d3609c87ec8b03 0x13ba3b3c21710ad 0x48462047af8222) (w 0x91c62547ed92be 0x234e0338158903f 0x23be388827d0c95 0x211247fc10b1145))))) (q (q (q (q (w 0x274240fc39f103e 0x1b3c4de495f93ca 0x296678d88c29403 0x28042c086cf0ec9) (w 0x2aae6458e0e8ecb 0x257e4f48a0b12bd 0x3a22571c1051219 0x22b44da4aed8246)) (q (w 0x9ec3264af78c32 0x2bdc4568ca10f0e 0x10dc00d83ec84f7 0x1d9448f43ed887a) (w 0x181c53c464d8bb2 0x29e619786e08ecb 0x22e2588cab51271 0x173253ccae314f2))) (q (q (w 0x2aaa571c47908ea 0x15c453c4aab856a 0x2434367864d1e36 0x1b242c085990c0e) (w 0x15c43708a588c9b 0x160448b8a01065e 0x1b3c555864c8d9f 0x16042cc81050b02)) (q (w 0x19343b2892e8c9b 0xf12326c6c90046 0x13c428782b50e16 0x2282326c64d0b02) (w 0x32ac32646cf8c1a 0x26f430389768c9b 0x245c303890c8e17 0x193436383288ecb)))) (q (q (q (w 0x1e3c20887328653 0x143419485809403 0x2a4421981a28653 0x3c220d1c6330a9e) (w 0xca2219c64d1956 0x10ce21985810346 0x181c0d1850f12d1 0x153c21984928a9f)) (q (w 0x68c32685810652 0x26720d1c5810652 0x68e0d1864d0a1a 0x10ce10686c11cb1) (w 0xca40d1823118f5 0x246a0d1c5810c9a 0x8c64d789b900b2 0x2402194c51112e5))) (q (q (w 0x8c60d185110462 0x3794737827701cd 0x1d0c02f88e71686 0x67c45387ad0f0a) (w 0x7e415e8be31052 0x26e448d860505d2 0x14440d189af1202 0x189c13381a30652)) (q (w 0x39ba118c2310c2e 0x1dd2073cde501ce 0x68c11882778a22 0xc042888a0c8463) (w 0x68c1188277015e 0x2de05b8660815f 0xfa057cc89015d 0x68c480891b02fa)))))))) (q (q (q (q (q (q (q (w 0x32240d189af015e 0xfe28881a31346 0xfa057c57d0dc1 0x148c2ae403f8a1a) (w 0x63423b85a902fb 0x932118c0cb032a 0x1bac4d585f50492 0x37144d0868f0dd2)) (q (w 0x2b42124c3a10c9e 0x18441ef87b90cf2 0x13f45754277839a 0x46608c8c928653) (w 0x1392249c6510ec5 0xd6c5ac44fd962a 0x15760fa8e768a9f 0x18ba048c4730121))) (q (q (w 0x19fc782447388da 0x17d402b82188b03 0x1a3463245a98bee 0x15f46f1464d8d0e) (w 0x1b861b18d808cc3 0x1bae5f38c451952 0x272a37ecb650df9 0x32ea4d0c023190e)) (q (w 0x2b2252cc0f11b9a 0x315253cc1cb07c2 0x15c1954aab8512 0x18ec1bb870695a3) (w 0x243c01189108c77 0x26540118a928e0f 0x2c561ef8d2e95d7 0xfca598c49f0cd1)))) (q (q (q (w 0x8d25a1c9930046 0x107c49d4b65853e 0x1acc3b1465b8cb6 0x24ee3648a2a8ec7) (w 0x2ea6438807f1219 0x29ba5dcc3771445 0x15c7594a6f873e 0xd643cc4bcb9d4a)) (q (w 0x24a401189268f33 0x2f9e70d898897c7 0x1972615c08502b1 0x91410988450522) (w 0xc944fa889a908b 0x381415786851b5e 0x243c35b884518ea 0x15c430d8987063e))) (q (q (w 0x14544bd8be71586 0x18f45a8889a93eb 0x25ec4fa81391176 0x2f9c30d89870a2a) (w 0x36024fac31f121e 0x31061e18be7859e 0x317c65e8c85098a 0x261a262c9890742)) (q (w 0xabc1e14c519956 0xea6215839f0752 0x2d4444d863d0989 0x1bc418f890f0d6e) (w 0xea445d89f518a2 0xefa1d4c51512f6 0x331442a442b983a 0x2ccc03b8896898b))))) (q (q (q (q (w 0x2156633820d0472 0x27d601181a312f5 0x1c1a628cd7b139d 0x1e6a62ac9110346) (w 0x1e6e34f85d31bda 0x317e4738d7d05d1 0x10da63dc6331901 0x158a640cda1080e)) (q (w 0x158e15e80eb01e6 0x14025b0c0eb16c1 0x1c843488655084a 0x2c7a212c6bb0e3e) (w 0xae41e14b1f8d76 0x32261c48d52990f 0x1e72502c32f1409 0x2a6615e87971532))) (q (q (w 0x330e1df8abd0789 0xe8475a86930649 0x32c41df4ccd8d62 0x335e39083c31963) (w 0x2ac23d7c6af0f5d 0x2ac637b86710cde 0x337e07e810d101d 0x339e099813d101d)) (q (w 0x203a62dc11118b5 0x2e52684c07300ce 0x1d0417386730cf2 0x1d061ad8a588ce7) (w 0x296601184c9139e 0x8c5cac53b139d 0x205452e84e29a47 0x14444c44a5d94c2)))) (q (q (q (w 0x1a60348aee9a4b 0x237a249c41f0925 0x237e122825d04d2 0x2eca577cd251399) (w 0x126c0614bb383f2 0x18d42e64d2b8196 0x35261518c1c9a63 0x353e0fc84090459)) (q (w 0x354e2b784ad177d 0xacc1e182651445 0xb3c1264c5998b2 0x1b345774d559d32) (w 0x1bce3798d909ab3 0x1ee26b5cbf30d91 0x16cc43b47b98b5e 0x148e29181789adf))) (q (q (w 0x2d044cf81e718e9 0x35ee1a9855c9683 0x31d46cdc70b0d91 0x24e45828d6b03ba) (w 0x36740f18d6a9b3b 0x41448f832f0a1e 0x356457789890a1a 0x24e45a086c89ad7)) (q (w 0x24144a58331123e 0x2d065778d6b0d9a 0x1b22611cc231b01 0x24e458288d9133e) (w 0x35644a58331123e 0x2bbc6b589051682 0x1ee60e687b89297 0x1a9463d8a571d75)))))) (q (q (q (q (q (w 0x1a7c2d985d2933f 0x2bbe0418adc94af 0x2b9a582c0fb01c5 0x18142d788db03f2) (w 0x236c1f18a9891b7 0x1302573c2bd1cde 0x1a740eb4b419dc6 0x358424e876283af)) (q (w 0x277c0f6449d8b66 0x277e2b88d748ec7 0x356648a8a47122d 0x932149c2930175) (w 0x14443834d618522 0x2442383c91d09e2 0x1c1e3838d6b8a16 0x19b4335826d1ac1))) (q (q (w 0x1d94364466b867e 0xe1439d89569ac3 0x1b5c1e283c3069e 0x5c6b549578c8a) (w 0x1a041434d75921e 0x3062369c6b30da6 0x13246c94d9d8ae2 0xe945094da18a76)) (q (w 0x241a509c67f0d62 0xe9c1d088b10906 0xefc5ba853b10e2 0x307428a89131816) (w 0x1a8448784c91426 0x244448d87070cfe 0x284e720891a8907 0x14ec594cb290b39)))) (q (q (q (w 0x120e2418a1296eb 0xef2509c58f0f69 0x142c48d4da597ce 0x3cca241c4831b5b) (w 0x7bc00b89150c06 0x35626d8c6b11232 0x36c447485fd1c36 0x246c3838547121a)) (q (w 0x244448784831122 0x144448d85171b5a 0x144448744839236 0x36b6288891a9ab3) (w 0x35d648d89191aea 0x13145548b37122d 0x1c1c2788551120e 0x255c3694b37884e))) (q (q (w 0x24545bc8603122e 0x2cdc48886b503de 0x1c1c241891f0a76 0xad453f84271aea) (w 0x255e48d8d591236 0x30741ba865316ed 0x2de673589d8966f 0x2d9c62282a51839)) (q (w 0x1c1c2a88d6a9ab3 0x243c48d8483123e 0x35043694d6b9b5a 0x291c5b589170fc2) (w 0x245428589110992 0x35ac48386b703de 0x1c1c6d6890f0a76 0x23a4241891f1236))))) (q (q (q (q (w 0x2f1a241ca7f12ae 0x352466a49578d3e 0x120c79c4a7f9876 0x1ba438e44839236) (w 0x12ec6e34d41874a 0x1b0c1cb8c2c8977 0xa9465a8448985b 0x352616980e28893)) (q (w 0x3aea249c6bf0925 0x1b0c2804d6b8c6a 0x129c1494d75829a 0x36b62848c548527) (w 0x184c319899f11d1 0x267e48687651992 0x108a124c6bd0491 0x28ca6d8cea51796))) (q (q (w 0x367a519c42709be 0x36b448d4d299a52 0x165a6cfc6f10e0e 0x162c58f4597889e) (w 0x34d45e64b1f8caa 0x2f3640a8e19162a 0x1c525d1c3db1745 0x124421b48ef91de)) (q (w 0x1c462ba84ad0e22 0x367c4868d731229 0x34d637887071236 0x10dc21f803d0829) (w 0x15d4256859c807b 0x341e03a8d06887f 0x35826d6c2b51b5d 0x340bd811b0a1e)))) (q (q (q (w 0x564241820f000e 0x22426b0c05300da 0x35941038d611b5a 0x357e35d8d5e840f) (w 0x1b0c1688147064d 0x274473c8b98828f 0x5126b0c5710c8e 0x152c4eb4d6582de)) (q (w 0x36b660e83ba93af 0xa8c6748c1d171d 0x370e14780ba971f 0x153e36b85410a9d) (w 0xc6018848107f9 0x120609e81330ffd 0xa0e19f825f0505 0x9ea34ac1f30d29))) (q (q (w 0x34ec6b0427b8bb2 0x274427d83e3099e 0x2c5c4118d470b8a 0x15c44318865102a) (w 0x180c4a684090b5e 0x35841f180189a77 0x13ec6a38041099e 0x180c65089d1115a)) (q (w 0x20542b884091a76 0x208c3e78b1710c6 0x24ea00cc5af10ca 0x2c5c2f385e1175e) (w 0xcdc18682c68bc3 0x1bec16f801f019e 0x14ec20884e50fb2 0x24ec2f484c913ba))))))) (q (q (q (q (q (q (w 0x29842b886d704ce 0x208c58b886313e6 0x28aa00fc8650bc2 0x178e30085e3175e) (w 0xcdc18682d7058d 0x1f6437d83e7019e 0x14ec20885c509ca 0x17a400f84c913ba)) (q (w 0x99c2f085e31276 0x205453085710dae 0x208c58b886313e6 0x3d200fc5af10ca) (w 0x33c16b83e70302 0x13943ec84e30df6 0x39944ee853b0822 0x298449d85ed0992))) (q (q (w 0x208c58b886313e6 0x16bc433880710ca 0x132429d8d70858f 0x7c16386011456) (w 0x27cc53085710dae 0x2bdc00c401f90c6 0x208c13385d9003e 0x1f40e1401f90ca)) (q (w 0x1c03689228387 0x2f1c5b78681047e 0x8fe28b850b0d66 0x139c272846b07d5) (w 0x1b0420e8e96858f 0x173c1368b8685af 0x1ab42d9830d83ce 0x2354148832a866f)))) (q (q (q (w 0x2aea1f5c6c10426 0x38464b4411867e 0x37635680dd0822 0xd2455d80d7192d) (w 0x1b0406e869b068a 0x37635682c90b66 0x16cc109830d0499 0xc9a070c0dd0d5a)) (q (w 0x1b0407082c901ae 0x173c13682fc81af 0x932186c6ad03ce 0x17dc06b830d0aca) (w 0x16cc36080dd01c2 0x18fc64940d78592 0x37635681eb07ea 0xbf412684dd1935))) (q (q (w 0x108c31f863708b2 0x1c0f583f50b9e 0x3a442e640e18d5a 0xdac31987550e0a) (w 0x85c43b805507d6 0x1ab416486c105ae 0x173217ec5b31c22 0x37417e863307a2)) (q (w 0x35c35682c90b66 0x2024787876685fb 0xb2406e80d7066e 0x14ec78143378b66) (w 0x79c072877f0afa 0xf544068839116e 0x2e1c55d87ff101e 0x26ac2fd8b9b042e))))) (q (q (q (q (w 0x35c35686c118ba 0xcdc2d982c901ba 0xe7c06a40dd85fa 0x3841e940d581ba) (w 0x17dc2fa88d5042e 0x35c16485b30d82 0xb5c1e840dd8c9e 0xc342e980350c7e)) (q (w 0x1ab416485b303ce 0x309c43b403581ae 0xb242d986c1042e 0x184c28987fc81c3) (w 0x331406a8ac10d92 0x35c07088970ff2 0x252206ac8d901ba 0x34c400740dd8d5a))) (q (q (w 0xd2434d84d507ee 0x17cc21180550656 0x37412686ad0592 0x1b0406a85b31356) (w 0x2ed41e840e18ca2 0x31f456042fd8ba6 0x25843fc87fd198a 0x17ec10b82fd03d6)) (q (w 0x16cc35680d701c2 0xbf2070c6c101aa 0x17d410b83d303d6 0x35c35685b30bee) (w 0x38217ec6c101aa 0x35606a82fd0a1e 0x108474b40e18a06 0x194400542fd8d82)))) (q (q (q (w 0x1fe2186c3d107f2 0x14243fe432b98fa 0x3314560832b068b 0x1bb418685d303d6) (w 0x17d41098035049a 0xb2436085fb12c2 0xbf407080d70d5a 0x1b8a186c5b301aa)) (q (w 0x174c1fc800b0dda 0x1b0401a83d303d6 0x38406b86ad0592 0xc3420f85b305fa) (w 0x2e6c5c8403581aa 0xbca06ac6ad1e1e 0x8c47a40d7827a 0xe841dd40e191e6))) (q (q (w 0x1f6c07887c285e7 0xcae4f98b0c861b 0x25944ba87db1131 0xdae26487408693) (w 0x26521f5c6c91235 0x2af21fac9850046 0xc8411d83f9859e 0x104642a8083116a)) (q (w 0x11ae07f810f1581 0xd7a208c20d0821 0xdcc16c435f866a 0x3aec3a28c7a85b3) (w 0x4dc46944d58c66 0x18bc1f1843689bb 0xf8e30c8789091a 0xf8c246803b0e5d)))))) (q (q (q (q (q (w 0x13d426784d1138a 0x16ac4198d9909f6 0x27a43c787910f16 0x9f46cc403b9416) (w 0x1a7457543e393b2 0x24612d8090891b 0x1272268c14119cd 0x1abc54f449d8bb2)) (q (w 0xb4e1698d648acb 0x38922d5c39d15a9 0xcb402c45c5848e 0x17860a68a6e80b3) (w 0x3522f1c67f1ad9 0xcb462b40d5873a 0x17a6141866a8bcf 0xd7a186c35b0619))) (q (q (w 0x18644d6435f8c2e 0x58e15e81628beb 0x207a317c32d12e1 0x1a7405b466b8272) (w 0x1a6e1968ae6816f 0x2972371c4051aa5 0x18143dc46ed87be 0x1d161228ba08e0b)) (q (w 0x353a1e5c3cb0fd9 0x3cc53c47558c16 0x619680008ecf 0x26ea2b1c2670ac5) (w 0x23023bfc9750c0e 0x26c23dcc8c30c02 0x38ba3e1c9bb0c02 0x10cc1cb8f0f0e02)))) (q (q (q (w 0x21546144397841a 0x9346648265065e 0xcfc25b87451736 0xad41e183c50bd2) (w 0x10ce7288513171a 0x1f6e0ee8ee51dc1 0x1fb64928607125d 0x1d143b2832f1e1e)) (q (w 0x12dc25e87db049a 0xf0c1e285e9067e 0x2d042198e51056a 0x13c428984331ca2) (w 0x28b2219c6c909be 0x16cc06e81e1104e 0xa36374828c81bb 0x36623fcc6091375))) (q (q (w 0x10cc36645df8bbe 0x26c430789028867 0x6fe0df8a68903f 0x21de44c86071145) (w 0x225e4ba86131205 0x22b649280351219 0x184c475803511d1 0x1b244b948ad915a)) (q (w 0x25fc30488f291a7 0x18540e485c691ab 0x39a423384af08ca 0x20dc3c387c70a7e) (w 0x17d4325862b106a 0x216c4038859102e 0x282c1f18e470dae 0x133c33a857110a6))))) (q (q (q (q (w 0x89669382248393 0x29b2232c1b910f1 0xbd2233c6bf0b66 0x3b7c12645c7821a) (w 0x1f1e5b18ad50c2b 0x185634b82cf0c29 0x236619282cf0f8d 0x124412c83350be9)) (q (w 0x27e46bb8a8904fa 0x14ec36b85711306 0x261c21989969247 0x10ea49dc50d0a0e) (w 0x2b224a4cb9f06da 0x1c0411b42218442 0x1f0a380c1e1104e 0x7e43f14397872e))) (q (q (w 0x209e28b89748fc7 0x258628a84331395 0x247246cc68511b1 0x20c56f8971956a) (w 0x1dfc3e186091206 0x26b64e586c91376 0x3782516c6cd1395 0x22a44648c9d0a7a)) (q (w 0x295460d8daf1cae 0x37415a8ccb0106 0xcbc198891d1206 0x132449b89ad145a) (w 0x25844d289cb0d92 0xe5c07282b6935b 0x22540da891d1b26 0x39f446442b78a7a)))) (q (q (q (w 0xad479888a9056e 0xcdc4a9891c856f 0x240c40f86091376 0x132426f89ad056e) (w 0x272c4e785710d92 0x25c215bc961134a 0x2ad449b43378212 0x83c0f087c2872f)) (q (w 0x3f41178809047a 0xe5e1cb891d021a 0x71407e81bf1239 0x9846f582371012) (w 0xcdc454853d072e 0x1b244b089a50992 0xad449b80e51396 0x2a5c12e8442837f))) (q (q (w 0xc044048eb71666 0xaac0a9844284bb 0x8bc12e8033047a 0x4cc16881c082a7) (w 0xadc0df81530557 0x2154578877e82a7 0x97463387c2837f 0x6fe0df81db03ba)) (q (w 0xad419bc1e30479 0x4cc3e1822f04ba 0x6fe0df84430aa6 0x87476a8cbd161d) (w 0x383c56f82b500a6 0x6fc3bf87c30106 0x334c31b89e280a7 0x14c0dfc2b512aa))))))))) (q (q (q (q (q (q (q (q (w 0x9764e586c9056e 0x193c0418aff1c61 0x14c12e8ccb056a 0x1eec15b89cb0d92) (w 0x258426f84f102a6 0x8646a08ec680a7 0x193c35c824911ae 0x16cc5e58eb30a4e)) (q (w 0x207c44b86091376 0x1b2415b80531206 0x184441340539396 0x26c20a9c0531206) (w 0x54e029815312ae 0x54c4dd860b104d 0x36420a9c90300a6 0xff400382198846))) (q (q (w 0xade1f38a9884bb 0xb14114801b058d 0x1e7c4f7878115b6 0x2b2417287970f3a) (w 0x132415e862303f2 0x14c3aa8826858f 0xf9e4138052872f 0x17f44e783890bad)) (q (w 0x71c15e89c311ce 0x25740e581cd1362 0x2e8c71c89d0838f 0x1e943d58a61167e) (w 0x48c57683e7038e 0x188c4ae89c3072e 0x13244b089a5057a 0x3b448180530396)))) (q (q (q (w 0x2f3c1cb41c7923a 0xb9411480e500b6 0x1e943d48abf0f02 0x3b448181f902a6) (w 0xe5e0e3891d057a 0x1e743c08bdf0451 0xf9e07283af165a 0xf841ed81d51cc5)) (q (w 0xb1c00d816283ab 0x2b943c081d50452 0x2b2417287970f3a 0xc5408e8c9d07ce) (w 0x54c4ae89c3072e 0x188c48181f90602 0x269448e82bd01da 0x6e0e384c912c2))) (q (q (w 0x3ac3aa84b5058d 0x71c00d8123058a 0x3b40a9890303f2 0x273a00dc91d057a) (w 0x7cc2b88403127e 0x27a41628c4309f2 0x3ac172879713de 0x25844d284c90246)) (q (w 0x15c462841c7857a 0x14c4b089a50ace 0x2d5c51a882683ab 0x27a456d84e50a5e) (w 0x2b2417287970f3e 0x25844d284c91386 0x71c0ea8053057a 0x191469941c79376))))) (q (q (q (q (w 0x100c49f85f9139e 0x26944f48a0b16ae 0xb82162c1d512c2 0xc3c1628797075e) (w 0x7cc15e8301193a 0xb841c2845a858b 0x1fdc3d687430626 0x75415e82c513ba)) (q (w 0x71a162c91d1376 0x212408e8c9d07ce 0x13241808153058a 0x6c4dd81d5057a) (w 0x71e481891d01da 0x194423f851704b9 0x2ce42d9831914ae 0x71439481cd1362))) (q (q (w 0x6c4dd86b3038e 0x269426f84f1123a 0xc04481805312c2 0x6c50f8bc68037) (w 0x71e4dd80530d8e 0x756296853d1d1d 0x97607281091749 0x26c40ea8a47104d)) (q (w 0x240c0e38961134a 0x14a0eac01b00a6 0xa5468142c58a2e 0xb1e0ac805b087a) (w 0x398c3e587e104ba 0x327416289750812 0x25844d284c9023a 0x71c0fc830102a6)))) (q (q (q (w 0x25d2162c01b1206 0x17f44e742c7858e 0xb1c4648391061f 0x2fb40f582fa858f) (w 0xc3c5fc88c903de 0x102455c8303058e 0x132426f89750e7e 0x14c48181f902a6)) (q (w 0x1fcc5cf81d50036 0x26940e382c513ba 0x132428b825d12c2 0x1fbc530801b00a6) (w 0x25844d282c513ba 0x15c455989ce838f 0x25844d2801b038e 0x71e1cf8bf48037))) (q (q (w 0x221c33b875719a9 0x1ca42098b4f01e2 0x1d0c5cf8c53151a 0x26ec3f587e7178e) (w 0x22a429e8a4716d6 0x145c5a88975195e 0x240c4b089a50992 0x1adc0f789b102a6)) (q (w 0x6e029801b126e 0x54e37485890e3d 0x1f2c3f78d791799 0xd9c4e886030a5e) (w 0x1a144dd85af0f7e 0x381426289b1195e 0x13c44ae86b71552 0x6c4b089a50992)))))) (q (q (q (q (q (w 0x25220eac97500a6 0x334204857b0832 0x16c11789bb0fe6 0x232478b86d30cc2) (w 0x36bc5b38aab0522 0x1324297853d1152 0xcfc1c2851712ea 0x2bd402982b5078a)) (q (w 0x6c4b089a51386 0x310c20283c8845f 0x138c5d78ef513a2 0x200c4008a6113d2) (w 0x17a4255822f0b3e 0x270c15a8af5078a 0x6c28b89750992 0x25844d2857100a6))) (q (q (w 0x2ebc216859e845f 0x1f8453089e91006 0x299c5d7425d8ae2 0x97427184290862) (w 0x10e212ec5710992 0x3c5c173805b09c2 0xcfc1508aab038a 0x2bd41e28daf069e)) (q (w 0x1d0c29e88a9056a 0xb163f98b9f0fee 0x28fc0f9812b0e61 0x113427381c30146) (w 0x10d42188d0317a6 0x270c16284ab095a 0x14e429784c912ba 0x24dc15e822f04ba)))) (q (q (q (w 0x145c4ba857103aa 0x25844d280530036 0x28e3f78a610fe6 0x102c20284291a41) (w 0x270c3f78a610146 0x14e429784c912ba 0x24dc15e822f04ba 0x145c4ba857103aa)) (q (w 0x28e4b089a500a6 0x83c40481651609 0x255c3418685047e 0x32744dd8e85178e) (w 0x28c4ee89d1023a 0x8bc12e853d1152 0x15c40ea8937057a 0x25d44b089a50992))) (q (q (w 0x28e029801b0a2e 0x232464e857302fd 0x3b5c55783851152 0x26c415a8c8515ea) (w 0x25d405189cf0bfa 0x6c4b089a50a2e 0x316411e40a380a6 0x2324443807d0566)) (q (w 0x6c05181b50372 0x221a0bfc961134a 0x232455581b70386 0x269415a8f231b5e) (w 0x22a4051801b12c2 0x180c4d840a382fe 0x26ec28b897516fa 0x1c1c26f8b6f0d66))))) (q (q (q (q (w 0x6c051801700a6 0x4cc75b401b9386 0x261c28a810480a7 0x24ec4e540a38036) (w 0x28c00d8987020a 0xd4164884e8147 0x15c451e89ba82ff 0xcc449b8e9502fe)) (q (w 0x221c68181b90da2 0x240c00d8d3905aa 0x75602d889712ea 0x1ebc1538485018d) (w 0x10ec21e83d90956 0x7cc1458e630f96 0x15c44dd83210812 0x24dc74a817f01aa))) (q (q (w 0x16c44b897505aa 0x34e4166884f09ae 0x20242b28c1b0546 0x5640ea806700e6) (w 0x269400d89870a1e 0x36dc45480a31276 0x6c4c3850f112e 0x272a0bfc0a31206)) (q (w 0x261c0bf81d58a22 0x225c368417f8036 0xb2449b89030662 0x4646b989b0845f) (w 0x28c00d8987045e 0x14c49b411992ea 0x2acc05789ce80a7 0x2fb446480530662)))) (q (q (q (w 0x5fc05189030232 0x6c4c3850f03aa 0x6c287898680a7 0x14244cb40a3912e) (w 0x28e44b80a30233 0x240a0bfc50d1349 0x5fc2cc810510ea 0x14444e5850f12ea)) (q (w 0x265c02986af1d26 0x1dfa029c1110a06 0x4620bfcccb01ba 0x46602989870036) (w 0x46608c817f0d91 0x4640bfc50b1395 0x14c4c3801b132e 0x132c266836c8233))) (q (q (w 0x1b220eac4eb09ca 0x265c0bf81190146 0x14e02989870036 0x2daa051c37707e1) (w 0x351c2a181198cea 0x8be2b883e282ff 0x120a12ec5091219 0x19d40e742a78d8e)) (q (w 0xb162028d42839f 0xb1e2b484cf14d5 0x1b2217dc6ab0631 0xc042828303915a) (w 0x244c10f82a71236 0x24442198cb2861f 0xa9c48d8913061e 0xc3c2a686ca861f))))))) (q (q (q (q (q (q (w 0xa9c48d89131ca2 0x32dc48d430f843e 0x248c5ae4367854e 0xe5e264853b036e) (w 0x22c409c839f00c1 0x166443880b9072e 0x19aa030c911123e 0x2ec09c878304d6)) (q (w 0xae403f8dd70192 0x26ac28480610986 0xc3c36085d9082e 0xd9c2d982d7121e) (w 0xd9c1818d9f123a 0xa9c48d821f0602 0xb5e15383ea80c3 0x246c16b850f1159))) (q (q (w 0x87c1808367054e 0x1dc417406180c2 0xc0e03088e919a2 0x22d442286151991) (w 0xb5c181841107fe 0xa9c48d806111d2 0x17cc39240618492 0x12cc74043038a02)) (q (w 0x167423486f6861f 0x211c48643678a7e 0x245c29d890f0a1e 0x13c462a891d00c2) (w 0x245a1cbc2a71236 0xa9c48d8061108e 0x334455b883e875f 0x23a415a82071a0e)))) (q (q (q (w 0xebc5d486c90c12 0x6dc0da88711122 0xe5c2ce85a10956 0xa9c48d8061122e) (w 0x16c448f43978ae6 0x8f426481e30bbe 0x24742878083121e 0xad45c284f118aa)) (q (w 0x18448b860911d2 0x24341d7c2a71236 0x27a450588470d92 0x245c2b983971002) (w 0xe5e153891b00c2 0x18448b884704b9 0xa9c48d83971222 0xae4261806a84bb))) (q (q (w 0x53446c85e080d7 0xcda1cbc39f0d86 0x282c1d7433780f6 0x150437d885313d2) (w 0x3c541a78c1d1122 0x1a1c3e38edf02de 0x2d8c2d583250cfa 0xcdc41f82d10286)) (q (w 0xad41cb89110ae2 0x211c486839f0dae 0x18244748149170a 0x245c655891d0d92) (w 0x22c4153891b00c2 0x12ec761414384ba 0x247c35e83dd02a6 0x2e144748143056a))))) (q (q (q (q (w 0x211c364890d0c12 0x245c12e88b1073e 0x50e153891b00c2 0x246c03085130ec9) (w 0x244c15383eb054e 0x283436640618286 0xa9c48d806111d2 0x2c5c50183168287)) (q (w 0x52643488650f5a 0x245415a83370fe9 0x138c07285bf0f76 0x214c3f08b4709ca) (w 0x1b2426484f10a76 0x28cc4878b191162 0x244c6cf891d0286 0xa9c48d8061120e))) (q (q (w 0x54c6e986cc82a7 0x18448384c90ae2 0x243c36b82a71236 0x367c48e89131466) (w 0x976284891082a7 0x2bd40a1415382a6 0x11d46e34337870a 0xe5e15a8ee10fb6)) (q (w 0x12ac2598bd310e1 0x22c41258b3d0176 0x241c1cb8a23173a 0x54c486891300c2) (w 0x92e2d98143040e 0x218c2188b551491 0x2ab21d7c9f1167a 0x382460e823d0066)))) (q (q (q (w 0x17dc5f2820900fa 0x159c32281af035a 0x214c50589d90e26 0x4ec1dd834f0df6) (w 0x1b5c12583af1162 0x140c487890d1226 0x18448382b5066e 0x16cc24986bf0286)) (q (w 0x54c16b8cc90eca 0x387a125c2a71236 0x28744cf8a2508ea 0x1834303824b123a) (w 0x50c153891b05ae 0x92e2818153121a 0x14ec48e86331a69 0x14f4448891d1bde))) (q (q (w 0x92c296890f0a76 0x13ea125c5031226 0xcde58b86cd060e 0x28e433385311649) (w 0x21644328e470c8a 0x1b5c2b8838f066e 0x47407f8158875f 0x1a403e84fb107e)) (q (w 0xebc4ec8865162e 0x12bc256842d10e2 0x242448c84ab0966 0x155430382b50ae2) (w 0x24742a8890f1992 0x241c125891118aa 0x50c486891300c2 0xa9c48d82d70eca)))))) (q (q (q (q (q (w 0x2f8427d406982a6 0x13cc3eb43af8872 0x3c941264305860a 0x17ec13981550d1a) (w 0xc5c0f982031606 0x1e243bc83051406 0x100c202840b079e 0x13bc44883d9075e)) (q (w 0x14c42a080ff09ae 0xd9c734883f0a5a 0x2c5c3e78807040e 0x219443387ad13e6) (w 0x2764366886910c6 0x15c410f89091232 0x1554303860d0dae 0x50c3b285b31dbe))) (q (q (w 0x243c16b8cc90d56 0x243403089070aa2 0xa9c48d8c55123a 0x244c0a9824b1222) (w 0x3e4012420380d2 0x95c12d87530e6a 0x250c3a8844d0a82 0x201c1b386fb0df2)) (q (w 0x218c4338a0b13e6 0x18448389091232 0x18b44fb40258dae 0x391c51c85f50a7e) (w 0x15c44848919004a 0x241c1c783890dae 0x38dc2ce402580c2 0x3340128531099e)))) (q (q (q (w 0xd2c103834f107e 0x181c15a86d70ae2 0x1d942d98edf0aaa 0x243c66486ab0286) (w 0x246c62a891d0aa2 0x22c40348913054e 0x18448382030722 0x92c488840b080a)) (q (w 0x243416b842f0852 0xa9c48d86cd02a6 0xd2c3a28c1c804b 0x28e44488487056a) (w 0xd9c72385310a82 0x216440288651cd2 0xe3c4588025066e 0x3b7c03482030722))) (q (q (w 0x1d9430386ab0b66 0x154448782d71992 0x31542b8891d0dae 0x54c486824b1222) (w 0x18448389091232 0x50c153891b1226 0x150476b8890804b 0x9448f81431226)) (q (w 0x246c2788c55123a 0x3b6c4fc4069854e 0x6d44238671122e 0x224409485731bc2) (w 0x241c15a8ed71be6 0x9448f814300c2 0x246c2788c55123a 0x3e60348913054e))))) (q (q (q (q (w 0x9448f8df30285 0x37842648a3082a7 0x247c0a18ed71122 0x3e44868069004a) (w 0x54c03089070252 0x1d92030c25d1226 0xa9c48d8cc9037e 0x184012891f0286)) (q (w 0x96153891b0d92 0x2442030c2b51a59 0x1434283890f0866 0x9601282a71236) (w 0x8dc11e804b0439 0x3e62508e7080d3 0x336c064847b0141 0xdbc141828f0287))) (q (q (w 0xa8c0a141539736 0x54c6c64143848a 0x3f4684810d0212 0x1b841e14153980e) (w 0x11246114203877e 0x1aa41b98e8d1c42 0xad47718b76840f 0x2e6c1e1829106de)) (q (w 0x92e15a82071506 0x7d43d687850449 0x96e5598024844b 0x1ae432785b30b51) (w 0xf0c5f38bd084bb 0xa8e5cd80248507 0x92103c2070049 0xe2419e42a786e6)))) (q (q (q (w 0x261a161c6df0586 0x2e3c77e42d78a7a 0x152c5ea4305983a 0x6246e78c1c866f) (w 0xcf621f81d48313 0x33f21d1c3a31839 0x19c459543af8b16 0x200c530835b1692)) (q (w 0x22e21e4c53b0b4e 0xdfc45c43e78a2e 0xdfe2b38573191e 0x80c1528c1d1599) (w 0x2b321f5cc450786 0x145c5a88a27063e 0x7043428e4087e3 0xe841bf89dd023a))) (q (q (w 0xc7c0128ae113aa 0x1f8456d89e910b6 0x2d4444c83f109ca 0x14ec28b84c90d6e) (w 0x28bc56580230036 0x1f8a1bfca270d8e 0x25b414b8ca50c8a 0x7bc4b58e1b1daa)) (q (w 0x11546ac88b887e3 0x1d0444c83f113aa 0x8c00d82f701da 0x289c3638acb0992) (w 0x22e217bc2bd0a2e 0x23841a48a191e46 0xd2615e80230036 0x2abc5668ac507cd)))))))) (q (q (q (q (q (q (w 0xad41a489d51daa 0x145c288802505ee 0x28bc011801b0a76 0x2dbc3638acb144e) (w 0x17a41f584e485ef 0x2dd442c84ab14e2 0x22e4622834f0df6 0x27542b886d71632)) (q (w 0x145c26482f70d62 0x2b2c011801b0a76 0xbde51386c7145e 0x145c17b837f1249) (w 0x265c00d898685ef 0x379415b87048693 0x14ec27242b7857a 0xf9e36b876886ff))) (q (q (w 0xfae4cc8a87016d 0xfc6342867f0bdd 0xffe3cc8a51165d 0xe5437a82250fb9) (w 0xc5454c81291cde 0x12d436e862b01e6 0x16bc3028059056e 0xaf426481cd03f2)) (q (w 0x10462b88da0872b 0xd4c13e80431825 0x3ac0798a8906b2 0x1b5c4ef89831482) (w 0x13242b8841116ba 0x19c454444178a76 0x2b7a20cc5711482 0x12940d444298106)))) (q (q (q (w 0xb044e0442f835a 0xc8e6d283228583 0x10d64cc84331311 0xfce4c9843307e5) (w 0x12602580490641 0x110e4c7843312fd 0x259a22ac4df1499 0x11544b284330a0e)) (q (w 0x213436444558a26 0x4e42c6878288b7 0xe841e14469873e 0x29c4188e7a88f7) (w 0x5b6168816c8907 0xa946c08c1d18d1 0xe4e1c989c4890b 0x920f2c1e50b8d))) (q (q (w 0x150444d431f863e 0x6d46e444b58a76 0x27d44c544bb9bc2 0x138629f8620898b) (w 0x1d0c58b817305c1 0x5ce723886910ca 0x2692273c50b1251 0x8c4c545058a2a)) (q (w 0x24e45af88b28a5f 0x14e62b385710ae6 0x14a2a1cc5315b1 0xdce1a783731aee) (w 0x314c29d81191c31 0x4663cf8adb0f3a 0x882051c3a10145 0x153a110c2770cea))))) (q (q (q (q (w 0x148c0c642778372 0x227c5fb898a8a47 0x1b5c4bd8b510a16 0x2f1c4d385050d42) (w 0x153649582490c36 0x13ea2a7c4c90fd1 0x922a9c865162e 0x1536495854d198a)) (q (w 0x15322bdcb270fdd 0x1914722454d8a2a 0x1f843138a0b0cc6 0x14ec26484e31cda) (w 0x162636b892707be 0x15c42c484ab081d 0x255c49684e70992 0x25442a689270a76))) (q (q (w 0x2dda207c5110bb2 0x103c17b458995fa 0x13c42888be2881f 0x103e273840f126e) (w 0x103c4ab820d047d 0x2284764886289cf 0x14ec5fb8e470992 0x18f444e458d8dae)) (q (w 0x24122c6c58d117a 0x26cc75589990a9e 0xbdc0e38b510b1a 0x331401289570752) (w 0x36ac34284e7081e 0x153434082870c8a 0x142c34e86a10692 0x18440e68220881f)))) (q (q (q (w 0x103c5e3422187be 0x194420f85f8881f 0x153613e85f489cf 0x2dba096c0430259) (w 0x6e4626454f8d66 0x1f4406888901c6 0x2b740aa807702ae 0x2b3c1ad82e7038a)) (q (w 0x9415a8daf1156 0x2dac3f587430ec2 0x82410786830d0a 0x255c11f8bc71366) (w 0xaf4011801b0992 0x9428a89a71a46 0x153c207851712ee 0x16d424e458d9332))) (q (q (w 0x16861ec89631ad6 0x169e0118a090035 0x6540bec17d0319 0x173c31f803108fe) (w 0xb8c0e2834f14ae 0xdfc3f5874305ca 0x1a7c2d98515134e 0x296411088ab1366)) (q (w 0x132426f851712ee 0x30fc4cc80230036 0xaf4180858d120a 0x11fe207854f004a) (w 0x1e2a2d5c3fd0f35 0xafc3f58799044a 0x18440e68b6b0232 0x1b646e842bf857a)))))) (q (q (q (q (q (w 0x3144f4884116ae 0x8c00d84c90602 0x1f842d084e28b63 0x118c2298e390b62) (w 0x1a7c51f85d908c2 0x90c5b082bf1366 0x25dc062847f057a 0x941808c3f1a46)) (q (w 0x13242c689050a9e 0x271c4cc80230036 0x1c2d54461881e 0x16cc24e84610006) (w 0x90c5b082bf1366 0x271c06286b312ee 0x1324011801b09be 0xc042c68905187e))) (q (q (w 0x103c2a78025057a 0x145c4cc8d2308fe 0x311a001c50b17e2 0x9b432144618412) (w 0x12762b48c3c88ff 0x9143298b3916ed 0xe0018d248b1b 0x102e095840b09f5)) (q (w 0x168629886d91651 0x7cc11f8db51829 0x21943d68b17062e 0x276c094839110d2) (w 0xc2b88f231176 0x186c4c389791c36 0x9415e851512f6 0x9843ff45ab881e)))) (q (q (q (w 0x2a740898209053e 0x1a8c084837106d2 0x722089c50b0b56 0x16b451587d9087e) (w 0x191459c828712fa 0x216c50588071c8e 0x2b841c4885310b2 0x153c01282bd1b82)) (q (w 0x386c00186d70ae2 0x3142ec86c712f2 0x226c4c0840f0602 0x186c4c38113096a) (w 0x1444285851512f6 0x3c45b98ae08227 0x36bc4c6889d07be 0xad40f780250b1a))) (q (q (w 0x386c001855116de 0x103c359853b05ee 0x44c26f861b0692 0xa1e28a898a8393) (w 0x21041f485b905cd 0x1fac3f0805b0e86 0x151c0788cbb047a 0x12ac126889f04ca)) (q (w 0x17a419f834f166e 0xf1426982bd0412 0x7bc012823f15ea 0x1acc28a8b6f056a) (w 0x1b5c20784c90c36 0xd24001811305ee 0xa1c08984df0c36 0x158a089ce1b0392))))) (q (q (q (q (w 0xaf418983110082 0x72625983c88083 0x22fa089c50b0225 0x1fa43e8889f1ab2) (w 0x386c012800301da 0x23dc20786b316de 0x142c4c581130992 0x1acc60186c7145e)) (q (w 0x14444bd423f8a2a 0x8fe11f83698a2a 0x1454285852f12f5 0x8fe11f85050a22) (w 0x1d0c1128c6d01cd 0xaf418080c50f5a 0xd646bd40e7839a 0xb841f4c301018a))) (q (q (w 0x90c5b082be89a7 0xaf418080c50442 0x1f3215fc53b0992 0x92282c4130dda) (w 0x6d4544452f99c6 0x39a2b1c5770722 0x186c4c3458d81da 0x3c411045ab8a22)) (q (w 0x186c1a445ad81da 0x16ae28585ab09be 0x35641f48bab0005 0x227407580f31c36) (w 0x4642d682211906 0x255c4c68cf10c22 0x153c01282bd01da 0x103c47a899112f2)))) (q (w 0x1444285823f0226 0x35642c6889a8233 0x25f445d88690c22 0x2bc723898111e6) (w 0xc07686450aa2 0x2dbc70d80250da6 0x8fc089840f0d66 0x1c1190a22)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,1121523316110106697),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,6235476935654773530676),(12,63639366473739561333462656788430659650),(13,138546787311701),(15,115759333264102050753159255),(17,16979255381),(18,1474612),(20,103366240837765),(22,954875284611965065),(24,116561655931021),(26,127008962437301),(27,140204713083111),(29,2531928083851478387790137178115815679361680102771778764844),(30,6653437518339196800118881595760708),(31,9335079439123485098071),(32,6287759928510736232138759754465301),(35,130868802688602808906743815),(36,104465886683271),(41,16912916604),(44,3984960646211910934569),(48,140203236393129),(52,8486322025807276744868),(53,110511590088839),(60,110511455912069),(71,12483657887),(72,1207024624592855044),(81,1148557009576452269),(82,15099961385),(85,1144019320927789214),(87,572004985190408223),(91,140204713124086),(98,1491011),(104,314474552378751811843661570103),(105,10404368998033204142103),(106,125906900672693),(107,127005875388551),(108,14093884496541143916583),(109,1720444882952609847),(110,127008962420905),(112,1139528367697362984),(115,71946615464798615456273562756710735901),(118,92362802389045),(122,1918587496001439842308),(124,126457260597391),(128,6936791010669057196179),(130,123159597981865),(138,8117526762517462917253),(139,711654512695975969),(150,25692293347692855668432917),(161,57732664949665607428669572),(162,7932901679850289528979),(163,118209782268051),(164,115758115607833857006813206),(165,74357461301979076927676551),(169,963869836060008534),(177,886454532439467932373360123908),(182,66196437080656958865965203),(185,21104030006662124245108999512140455972),(186,1026943868463743049),(190,5111721884058794669231065498026124),(191,881516071278012447527702995017),(196,57430950017113410491261069),(207,2089338279360887753965761592606728),(209,139102516093015),(210,66497967581804913314947220),(222,129754184147025),(223,140203236565161),(224,140200014921878),(225,11342758033),(227,136901480038559),(228,309514329408746007924895358993),(231,13134536689678197006341),(234,841831266642862133021270769670),(235,139104663568484),(242,103366241132677),(244,262474421489161483201370275844),(247,16712122597),(256,1135032463242166447),(257,1556661),(259,2072628),(268,4990044759108665712519609887031430),(272,30528513220555479965835284),(274,1072087508158732360147104243748),(277,732891938021731965830582026247),(278,2109625640724585885447466298687510),(279,14093884498192760496175),(280,5111692163522885431019296615661704),(281,7748727289401961281181636551303190),(289,215426352508435134311181918215),(292,17114652855),(293,1482921),(294,12483674284),(296,93091014604860055328292869),(298,15827743311141397766173),(301,2089012),(302,9408879935012090527912),(304,96768366002311),(305,93997782959210404992327709),(307,67),(314,89767428043307229095829545),(315,38388006895683748143276049),(317,59485508650031222213458178638443257922),(319,139102516404381),(320,5030587289350263811487800436637816),(321,1108011964922519720),(322,110510986133639),(323,136903559741526),(326,140203236532443),(329,131402243891334),(330,12148007057),(336,11745435812),(337,12685000756),(339,16980090932),(341,17114259603),(344,963883583378350223),(347,255046176605932330365764313108),(351,170158797780176938500716207655713618960425),(352,15385134050510213914643),(353,15385156547615750807578),(354,99135754568063921825587208),(355,3579082731498989207584),(361,968376734893375635),(363,9298113844446847803421),(364,16980025503),(372,108202661339699891323461673),(373,1035951067718484041),(374,1720444885033402430),(376,1107986124788383891),(377,140200350507184),(378,103366241058964),(379,2039880),(381,1062976521022120100),(382,1040455773166428295),(383,16980025492),(385,42374213577181429352227435052864430230),(386,66497893664223128965972104),(389,257519336601526065335468851208),(390,562996686424023069),(391,99135754568056224639950865),(396,1099008066954502308),(397,7932955736241568268438),(398,3547423),(399,1499188),(400,104465886920854),(401,9076834016645617213608),(404,118211661455526),(405,1878122549037973564),(411,8080633274370178130068),(412,139104597278894),(414,58492928148270350067500758414794063878),(416,86321730297989),(418,968354193227153480),(420,138552828133500),(421,103365905580191),(422,1116980128896811128),(430,2535603289261842429467073706270749),(431,4021673968383801278492),(435,114860939934234693262360653),(436,16710893652),(437,37782141979262745380798493),(438,262470492295739760873408970758),(441,57128423270156396526829599),(445,1711436584052219964),(446,981897982156275784),(447,12544348973407935283220),(448,1139544860908830877),(457,21103644591356310488466181659103166495),(458,171523084265777589059811838980936381669417),(459,1031440876323578025),(461,28413151353713248545513494),(465,105016045330589),(468,136903426236500),(470,936844940431990924),(471,9408956492909435781240),(474,124825059254940277282226198),(483,80273342496835),(484,37782510914157413711216669),(485,119998505593084561550729220),(486,8376949633909195151592244694401028),(487,30226798351064124178899015),(488,108311694327940),(489,109411205955716),(490,116008275722372),(491,124804368744580),(494,17114456223),(497,1720444885033271343),(498,1139540463600509104),(499,4686036004055584063548),(500,2535563662182935433296210846433284),(501,1139547609284722774),(502,6653432566578965862614287772098630),(503,139103590490300),(504,1103486374928179357),(505,68010121097625910757654649),(506,1139547059529613432),(507,1031444175731146949),(508,860288146155643045),(510,954875284611965060),(511,309521885453296455196713787433),(512,99515802632276),(517,12617996332615961337863),(520,38388006895679902000087060),(521,99135754568056224505733137),(522,12027736550504854511622),(523,2576175536713696768907899732140064),(524,38386973855493774584840214),(529,963883583378350214),(530,631418941461494533986939224198),(532,125907571744937),(533,12752109725),(535,932349587141902486),(537,123703179010133),(538,9371959417022582866041),(543,12987079838376689000521),(544,1031424932129833108),(545,8486515701484524347494),(547,1108003718115508390),(548,16980418737),(550,15053020595190753755202),(552,112709740839044),(554,15100485704),(555,113809252466820),(557,125357748715641),(558,120406322233476),(559,314474552489432268587323875345),(560,1108012517094187177),(562,7379346201161308053533),(563,1040457422434017446),(564,127006210973855),(565,1117009815576559736),(568,100616656552071),(569,1639370194458026028),(573,17114259632),(575,1135037413527748797),(576,954863736451006548),(577,34712057827480193221319086663090532467538193948687),(578,990889235472162964),(580,12027736547755672788998),(582,139104664338552),(585,127008962699471),(590,1540284404982276118),(593,1076464776828543126),(596,1040449725315408017),(602,954848891298914397),(605,2535541389237231520466240014622742),(608,8449563658843757912233),(610,1139533865389334624),(611,9113790571682171748500),(616,100615448461398),(617,3434484919370583328305596544171548624851976196),(618,76473561142190688398115016),(622,87421107708039),(624,2576175538225075449395465035399212),(627,127008023109798),(628,1540314091997552725),(638,841892317396752661897848201236),(639,140202632208543),(642,17282012708762051217952512947041632273),(654,129661795582611912733114394),(656,123709957972125),(657,547226323740560419559297925260),(659,1148544913740783817),(660,1031427680908943508),(661,1139531116677685405),(663,7221379674950059629081201264328756),(666,12544348975607361216585),(667,314467903544966805623409025044),(668,75567051024171495647273014),(673,107901241469467436509331485),(674,421971238626495623837783361260723659489286),(676,9335169515514951745656),(678,4095636594410694066220),(680,38388006895679902000422967),(681,1724930340168450070),(682,1040457422299537541),(684,89467041415934979422363686),(685,16980091057),(686,2150098843603716459575852614696964),(688,1135030266232471708),(689,38387896215218206508572701),(690,117110606307475),(700,1540300897656692758),(701,1544803399852851260),(704,9039760383413524357277),(708,1135037963283333285),(712,9408956492908697215096),(715,1144037465621373086),(717,923334691171475592),(720,4612122919274396909628),(721,17114833127),(723,1531277205459083284),(724,74357719596934550942761128),(725,16711999612),(733,11275280424),(736,110513066713257),(737,140204712960188),(738,95117487751301),(739,103366241058949),(741,12618036868861838041110),(744,129757741613220),(747,231981141728482844655400983932343267865469223761395716),(751,7748727257969816233773376708730962),(752,118209782366367),(753,1130528863346401448),(755,11437553313092724973609),(756,13960208573),(757,1139547610292060360),(760,139102986592444),(762,4095636594410358423596),(764,130857387475110),(766,17114800357),(782,837764099362381959),(783,232759024547746369773009969159),(786,2150128559605231334346751075393563),(791,257522055762161382530610438152),(792,1639378441399271468),(796,16980222109),(797,16980345005),(798,4686035998005518393373),(805,1648378493358686254),(806,9113547359708362563741),(811,614085967227608343624353505296),(813,1148544913740849359),(814,1071983717189468310),(815,1144045712428351662),(816,12618144951404469870623),(825,37782326446705681499455508),(829,140204713099453),(842,1108012517093662759),(845,255046176163273525740431646761),(866,5030582337589516297595148469174392),(871,8412417925680925843484),(874,9371648620261259255829),(877,1711436585125765173),(881,3579060206902842753046),(885,1482911),(886,126034354072506568654004260),(887,1144031963700273247),(889,74357461319984127709347991),(894,114856734306271119425634364),(895,37782916796576829731733536),(896,125906229469350),(901,9371981927318366920809),(904,7748692595648605558154338106941508),(907,63477573991950504935607605853692813374),(912,140203706269886),(913,8486322015906839584791),(915,3099179116718851145732),(917,8486403073003550941265),(918,118210252169382),(919,1787965337157812228),(921,1823994134176776196),(922,1842008532686258180),(923,7748447747163028619411),(924,1751958533056086060),(925,15385147558010427047996),(926,37782326446705681700921364),(927,255044061059611542803102113814),(928,37782068178775651660480541),(929,3547445),(931,1769972931565568044),(932,124826092160020613624643610),(933,9924825742699498405954),(934,12282282143),(935,3547409),(936,14352044320389790793794),(938,255041944922841821394422276118),(940,3350805),(941,81919253839900),(943,3350811),(944,3547421),(945,54407860731847339786010756),(947,210474592351293612112073793541),(950,3318049),(951,3350817),(952,8121016421),(953,5030423855269224983958961460256799),(954,139104864895030),(955,136904633532512),(959,9298194951023394496617),(960,3481897),(962,3547433),(963,14499618272979467206722),(964,14942340130748496445506),(965,1783483730447679532),(966,9150287688079015387221),(967,1819512527466643500),(968,1842030525603495980),(970,1107989424464371881),(972,93091900048575593386975273),(976,8412724196295184293984),(977,31737428024996221322945990795324604424),(979,3137847),(982,3547447),(984,139100369068205),(985,9150296695277598728215),(986,1148553159809163421),(987,3350845),(988,8486529181490973843486),(989,74961665921338910543364244),(990,3252549),(991,31133566520768538924982345),(992,66527366127657),(993,9298194966416557285481),(999,3449161),(1001,3514697),(1003,1878068121400131634),(1007,80273342496875),(1010,38386973855493776128655380),(1012,309515538334606165947242061853),(1014,8486403093895547002934),(1016,1107986125795221654),(1020,9298194909241751183401),(1021,1026900988382969956),(1022,900800198816596040),(1023,954843394345042004),(1027,3514721),(1028,1134987379439861884),(1030,1143994578694602878),(1031,963850593599782998),(1032,819735405523927094),(1034,3416421),(1035,3449189),(1036,15975623494759893843988),(1041,3449191),(1042,3481959),(1045,1035908187637710950),(1047,127005875314824),(1048,269902968788186869195566759980),(1052,1008886589873487968),(1056,1860053722890649650),(1057,657604719426961424),(1059,8121016393),(1060,232759024547746369773009944598),(1061,16118796223202112717340385955648102417),(1064,1117012568181407864),(1067,1040435979809603750),(1071,1860056473481756734),(1072,1116993323036344440),(1077,314470321470415540720478142508),(1082,66525352878121),(1083,8486403079601895841820),(1088,11812511903),(1094,140200350310545),(1106,232759024658453856363122958367),(1115,711649014467035166),(1122,1035945576267300947),(1126,1148555360644874430),(1127,1004404982089474194),(1128,77078356169943726322843768),(1129,136352864469064),(1130,8486457129394494054484),(1131,17114652877),(1133,31133566412668951580811305),(1134,8120606761),(1135,139653413183653),(1136,314474552489409757186391203893),(1137,571993285661066193087746924678),(1138,125906229469331),(1139,11437445230550093045801),(1143,115465919361883271307444302),(1151,1035945022283628572),(1157,38388007003766291043885087),(1168,1035953269896061033),(1177,8120999977),(1182,66527433252917),(1184,32039670540121858879045636),(1185,2576128490155799620174094440783916),(1186,1148518522240204950),(1187,38388006945224996063715360),(1189,139649050722388),(1190,314474552969101674194794111049),(1191,96218610172040),(1194,140203572125872),(1197,12282355862),(1199,124826276812127629019258942),(1217,38388006954232195318456352),(1232,74960116142588407275249749),(1237,127008761110703),(1243,73753182891143742128226472),(1250,262470492037476332793191841836),(1252,1098983324721258673),(1256,12618036868861838114889),(1257,12618036870511105556559),(1259,8080633258427125235852),(1260,1720444885033271358),(1262,1540282755446382614),(1263,38388006895682650913603616),(1264,114860497212369227316109380),(1265,17114325164),(1266,1720444882952806462),(1267,108313439240333),(1268,3383639),(1269,9408965508355497320620),(1270,255044061059611549399232200712),(1271,3383607),(1272,14093884498192760234015),(1273,3416445),(1275,37783433354953239219109968),(1276,37783433354953239219109920),(1277,37783433323428041827393568),(1278,130857387319462),(1279,140203706269907),(1280,17614360247762339142214889415664353284),(1282,11437526295343385714710),(1283,93694961032856553415680031),(1285,3383679),(1287,4686035996358868451388),(1288,38388006873161902319960095),(1289,1148553159339401373),(1290,140204511650014),(1291,107598198429891477224464425),(1293,135802303979668),(1296,139104932896988),(1297,12819202207),(1300,136352931709012),(1301,8053751880),(1307,9150657026134043983974),(1308,274854729019115366590001463342),(1309,1148505326489878670),(1311,15089819494550180372486),(1312,29319919527919614859411478),(1313,3137889),(1314,1724931989905735712),(1315,31133566511758590756855849),(1316,15385147560759206117436),(1317,123151745450056),(1319,6443139144),(1321,6443155528),(1325,1148518521434792086),(1327,905320291856646280),(1328,3416405),(1329,12544240880419607224340),(1330,139103590695108),(1333,29319919527919614859722784),(1336,3449173),(1337,115465033918161135642271766),(1338,71335072920924164893999236),(1339,3910970979345934680080),(1341,8486529217774857560160),(1342,14295171158),(1343,12282208401),(1344,954868135906754644),(1346,136901412257846),(1347,136905774579798),(1348,38387896215219308503482400),(1349,900801844728102964),(1351,1116974629257904180),(1352,139103590645948),(1353,139104663568468),(1354,66527433236521),(1357,9076622340864785694855),(1360,12752224425),(1361,815244451958202516),(1362,115757857240823535854067743),(1363,274853519318478454370626551814),(1364,16711983287),(1365,1433767),(1367,17114202271),(1368,940872212773717115899065573449),(1370,8120623157),(1372,255041945254959779763485745174),(1373,1098981675453816980),(1375,3416373),(1376,1116972980930379896),(1377,16710811732),(1379,6715317451105015078933),(1381,8053768264),(1384,74356280566225577106915463),(1385,29319845709414273399390228),(1387,140200551833772),(1388,128150748948012475185659933),(1389,3514709),(1390,11342741640),(1391,125906229469320),(1392,14020097521897922011165),(1393,1099004218328096973),(1394,3383655),(1396,1720444883154198590),(1398,14647106643980540108804),(1399,13490266276),(1401,99517413531784),(1402,1556649),(1404,15237582613719651172374),(1405,118207634505758),(1408,4686035992510107918365),(1411,16979984541),(1412,3121509),(1413,6936691930377139413132),(1415,12617900199),(1416,1144014369366941749),(1417,628941247698974383220349649038),(1418,107598382910852910686052425),(1419,3449175),(1420,4686035992510107934751),(1421,257520848090887012944982867976),(1422,257520848090832965900962103304),(1423,140204712845519),(1424,314473645684251975838515740710),(1425,1116979029250982008),(1428,37783433305411993916276796),(1429,37783433305410893599178784),(1430,11363464596172743024676),(1431,14020088513049064284205),(1432,1062963875161890992),(1434,11437260579666835972134),(1437,1724931989905834064),(1438,38388006895682650443800607),(1439,3514711),(1441,9335034403677772824780),(1442,12986944727638283100177),(1443,1711437685778645084),(1444,12544222866021097578525),(1445,8412535045110834733110),(1446,314474552489270129104798400543),(1448,1499293),(1449,12986944728737324982289),(1452,37783433305411993916112928),(1453,130855776870576),(1454,38386973855493775927328800),(1456,14647097636781151133702),(1457,124807321936022),(1458,788222854663798920),(1459,11812462749),(1460,9371981942711529709673),(1461,12544240884268099321929),(1462,1585381974309830688),(1463,16712122549),(1464,309521885785499995704404811836),(1466,37783433305411993446514748),(1467,1135037963283333292),(1468,314474552378729280099683065878),(1469,314474552673922235021151223861),(1470,9187509989583680348329),(1471,15385147574503101579341),(1472,123314344747336099095494722),(1473,106389051217826614903824401),(1476,1035937873579024485),(1477,1040433780048076967),(1478,1035953272043544681),(1481,1148557009710989502),(1482,9372080965826292457557),(1483,37783433354950489835978772),(1484,14610298737421724516418),(1486,9076838540036319576233),(1487,3481929),(1491,124809201172684),(1494,9335047913926496157736),(1495,12618144956902162473030),(1496,6715317457704702353462),(1497,93695551301644764466978838),(1498,1031448573777313925),(1499,38388006873161902185701407),(1500,139101040255135),(1501,8117526762517597233299),(1502,7674638263315883761806),(1503,29319919505397767626555414),(1504,9371909852130196578344),(1505,63475173286816934754680979),(1506,959367336615452819),(1508,1035937876733272169),(1515,8486529194685113376822),(1516,314474552489270129104999727135),(1517,12986944728738600427593),(1518,15906357421),(1521,1139528367697477686),(1522,113260906021007),(1524,7822131103828367826967),(1525,9408911461310067622054),(1527,272378244514564324466885181462),(1528,139654687866976),(1529,9371972920119112179817),(1532,314463067140644518311135330335),(1533,15973589168),(1534,113260906135695),(1535,1026918033095172228),(1536,314466089897982970494527447060),(1538,7748766872050519959116362566647870),(1539,12752167057),(1540,12544348967910376710164),(1541,17114300561),(1542,8412616104406569263134),(1543,37783433354946641343717405),(1544,12544348966810663755796),(1547,12752224431),(1548,3468402264857574031380),(1550,12685000861),(1551,8744783610621226983590),(1552,5152346095370369300684856124219412),(1554,954863184681533493),(1556,8412616117600708796470),(1557,60452489762361542775455876),(1558,968376736504135830),(1559,1022608294668062850242652594198),(1560,31133234447846165530722324),(1561,14093884498192089145375),(1562,1556655),(1563,118209647952019),(1564,1008928926440464542),(1565,12282364061),(1568,12752183475),(1569,1540282755446136851),(1570,1540255),(1571,1108012517094187174),(1572,1116992766971650089),(1573,104466222629009),(1575,1116985626119446648),(1577,3481957),(1581,117110606307506),(1583,255046176679795871702692831273),(1584,3006791),(1585,74961665921338909268279441),(1586,75564874335441879278280861),(1589,8121016361),(1591,554644290319050844056945598517),(1592,93090424327065744601137181),(1593,9408947485157673500831),(1594,127005875339414),(1595,136354475016248),(1596,819750800968704151),(1598,8120770601),(1599,15200585535083281694728),(1600,886464203882927368394676707396),(1601,93091014622876103441031209),(1602,17114259625),(1603,1556625),(1604,1720444884026351671),(1605,16979984551),(1606,8412670170691841892436),(1608,14020088513048594579485),(1610,140204712779959),(1612,963870386419851397),(1615,8117414159882394960005),(1616,13208332683068834390054),(1617,32947139744644019507281964),(1619,792725353370058887),(1620,11812569247),(1621,2072759),(1622,1099004218328064201),(1624,1148555909729337521),(1626,16980091054),(1628,7896021713497137275014),(1629,12544348966810663952413),(1630,1135011022027219100),(1631,14093884498192089202719),(1632,1026941673467609245),(1633,12617990309),(1635,134152566751389),(1637,9298185943824139755625),(1638,1148554809076801686),(1639,12544240884268099248148),(1643,140204578685118),(1644,17114833079),(1645,860283745827127432),(1646,12618009843415648755743),(1647,963869836059918422),(1648,2089338279360887753966861708214294),(1650,1032498818955718821412696924228),(1652,12483698833),(1653,12617908287),(1654,7822131125818600448055),(1655,136354475081824),(1656,8412679160296561352741),(1657,1116994974048518160),(1658,38388006895683750760792096),(1659,118209782390943),(1660,105011816611870),(1661,314466089898014508338383159316),(1663,29319919527921814218211350),(1664,108202698242201285109932073),(1666,9150589481488032718968),(1669,1148536114761842847),(1670,140200350449823),(1671,6494033123002691993736),(1672,103366375375007),(1673,1720444882952609823),(1674,115758115495227372037423126),(1675,1711436584052031547),(1676,1711436584052023325),(1677,140200014823574),(1678,932341890560434316),(1679,2150158272886700134584118252052486),(1681,9371513496330056687701),(1684,7261870192367526728186649626689543),(1685,932341889620869256),(1686,140203236393136),(1687,13134568226422474448964),(1691,140203236507838),(1694,905332389907144840),(1695,13135104156977221902372),(1698,1031423831812767891),(1699,107599010100150317097787465),(1700,7748474768760792842387),(1701,968378385771700374),(1702,100067436838928),(1704,139649856028688),(1706,1107986125325435030),(1707,86321730224261),(1708,1302685),(1709,29319919527918515348176916),(1710,9335169515514481582200),(1711,140202632470700),(1713,314474552489409743442361442333),(1715,1008926177124515936),(1716,12987449133546267705376),(1719,1040457421293019302),(1721,8121000009),(1722,8191322758108935544991),(1726,2941239),(1727,122408425186410819356295234),(1728,1523889),(1729,9076798001593969721415),(1730,9297978721614351212598),(1731,1116993324244205596),(1732,11812593807),(1733,954862632442249232),(1734,1540241),(1735,8080520668436440973452),(1736,74357461319984127709347974),(1738,118211661054084),(1739,38387896273767753061204000),(1740,1720444885033402462),(1741,1144040762612105337),(1742,38386973855493776128262164),(1744,37782510954693660795731988),(1745,15839387824),(1747,31133566520765789206003734),(1748,1148553160413692102),(1750,104465417224349),(1751,11812585629),(1752,9408879935014238273736),(1753,139105000005852),(1756,1724947384947671100),(1757,16980582646),(1758,66797837569700770466988063),(1759,63140865368410444705342629295335899156),(1760,38388006895683748747452445),(1761,927846537203146886),(1762,17114652849),(1763,125908041703600),(1765,37782510954692559136620573),(1770,38387896242220013063675951),(1771,114358941221000),(1772,626471413061271037147977580700),(1778,93091014604860055328464916),(1779,309514329740872988338164072470),(1780,29319845718422571293335581),(1781,96768366002309),(1783,139104060407965),(1789,4612077878327971848221),(1790,900820540922560584),(1794,16712106167),(1795,12987079838376688615455),(1796,92918800089233),(1797,1121499673456427156),(1799,13490266278),(1801,118211661512887),(1802,1585381974309847132),(1804,107598235323386772274618404),(1806,15385134050509878386741),(1808,16980025513),(1809,8120623145),(1812,139105000005820),(1817,31133566511758590756855830),(1823,15237506058024618049574),(1824,17114800372),(1827,14093884498193632993367),(1829,1022421581635739802),(1832,15100870713),(1833,963883583378350217),(1837,118208171507848),(1841,124825428261900238379884582),(1844,12987079838376689066064),(1847,93091014622876103306788905),(1849,14093884496543895789647),(1857,1022569908321486752808014635049),(1859,936859235224002702),(1861,115465033918169381509677135),(1862,16980025520),(1868,1107986125593870486),(1870,14610298719827592028177),(1873,119688342168844044039979074),(1874,140203236565190),(1877,139646432886812),(1878,140204712902839),(1880,140204511649982),(1882,140204511576247),(1885,1099008066954502340),(1890,125906229543069),(1894,12617875615),(1895,140200551882933),(1896,17114243241),(1898,17114202269),(1899,17114144925),(1903,1099004218327802025),(1905,125906766438569),(1915,13134550211474074664996),(1917,8117414155483945795731),(1919,1008892638194090080),(1923,815244450481340432),(1927,12819292332),(1932,102266125492383),(1933,16979927199),(1936,93091309770781282659614765),(1944,12282306717),(1947,9076897063191639670932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x301a089c0ed057d 0x16aa08ccc0b1d9e 0xbdc35981ef0006 0x3ac07983e88007) (w 0xafe7058024847f 0x14ec672834f1491 0x23c41ef88f2881f 0x16362018bea8a9f)) (q (w 0x14ce2b4853319fd 0x16cc00385550431 0x1d0c26983148433 0x1be2269c2bd0f5a) (w 0x177a2aac3591e42 0x138a2d5c9e91416 0x6a271c4c90a76 0x922d6c0231812))) (q (q (w 0x351c13d45b186e2 0x2b94629856f0ad2 0x14ec3f087e70f7e 0x180c2a788f709c6) (w 0x23cc47c85150b5e 0x2dc28881ef1206 0xc47d88ed11ea 0x1ac438682f7084e)) (q (w 0x237c2e740b78a16 0x1a7c0f78689136e 0x142c47a456f8006 0x6e4643886e8b6b) (w 0x18ac1aa886a8b73 0x27e45ac89fb058e 0x644ec83850b72 0x23d45e08409129a)))) (q (q (q (w 0x241436b88fd11da 0x23ec3018541016e 0x23d200cc2f70006 0x7bc47586b50aa2) (w 0x2dc48282f71552 0x23e42858018858f 0x23dc28888f3058e 0xfc2da4019911e)) (q (w 0xbdc2db8903084e 0xfc28580e0807f 0x2eb42f5403f9206 0x112433686650932) (w 0xfc47c8a210c66 0xfe17b84271206 0x38601f82c711ed 0x23e4070851111e5))) (q (q (w 0x21bc1a78d8c81c3 0x2cf443184b30e76 0x22bc5a888eb13e2 0x6405b89051ab2) (w 0xbdc21380e10a9e 0xfc28888f30a76 0x21ac38c401991ee 0x6628a8018807f)) (q (w 0x2de1d38cb1155d 0xdc4165839918c9 0x642dd890081c3 0xb1e68f81d48033) (w 0x921aacd811a19 0x156c1df41198232 0xdd404f43718786 0xe66229833713ae))))) (q (q (q (q (w 0x92229c15f0e91 0xb3401241098212 0x7660ec8024859b 0x9224cccc70049) (w 0xd8c01242f985f2 0xdbe1b7802486c7 0x92088c1110049 0xb5408d42f585ea)) (q (w 0x3f607e80248237 0x92086c10d0049 0x1abc012454f8d46 0x16d635680248ab7) (w 0x920efc1df0049 0xb541c142c98592 0xb2e16580248707 0x920f0c1e10049))) (q (q (w 0x7ac01241e783ce 0x7b616a81ec83d7 0x920f8c2d503e1 0x2bcc01242ef85de) (w 0xa601480248b73 0x922ddc7b10049 0xb5465e45bf980e 0x177e67280248b9f)) (q (w 0x922f7ccb90049 0x352c01245f39a8a 0x185655d80248c0b 0x9230dccf70049) (w 0xa5401246219b16 0x14a62948024852b 0x92311c9c90049 0x1004012462d986e)))) (q (q (q (w 0x18fe39b80248803 0x92220c4410049 0x414012464391ca 0x198e3f88024820b) (w 0x92335ce8d0049 0x3cdc01246779982 0x1a763ca80248d07 0x92351cec50049)) (q (w 0x40401246a995be 0x1ab676880248203 0x92357ce210049 0x3c1c01242ff85fe) (w 0x1ad677180248d67 0x92365ca1b0049 0x2df401246d19546 0x130626080248da7))) (q (q (w 0x307a36ccc5b0049 0x1bac01246dd85aa 0x15962b280248dbf 0x92370c2d50ec5) (w 0x35401245e38bc6 0xb6616c802481ab 0x9206ec0dd0049 0xd401246eb96de)) (q (w 0x14e0298024806b 0x922e3c5c70049 0x337c01242038406 0x54e0a980248deb) (w 0x92125c24b0049 0x170401241e583ca 0x10a621480248b83 0x921b9c3730049)))))) (q (q (q (q (q (w 0x103c01247018e02 0xb5616a856e881f 0x25fa012c0e10049 0x2a02070c9850006) (w 0x15be4bc88bb015e 0x27320d3c1a71b85 0x31c2382c9951342 0x183422a4707857a)) (q (w 0xe5c78747258d92 0x2634728851315ea 0xcbc12543978e4a 0x1b3472883971252) (w 0xf0c2ac8158872f 0xe1c1c6878e8ab3 0x14399875d025e 0x4be4ad842a800b))) (q (q (w 0x18d433684750ba1 0x22ec01188bc870f 0x384011898e871b 0xa9468e8c2a8857) (w 0x5c412680a110a2 0xd3431f834302ca 0x8ac39944759582 0x11dc428422b8aba)) (q (w 0x36fa28fc51f0abb 0x13ea31fcd2f1612 0x282c4f483b50466 0x1ba42c2871a8467) (w 0x1b7433245858d76 0x1b765f781f30c8a 0x4a420485731b4e 0x25f430185af1586)))) (q (q (q (w 0x1ac437581ef06d2 0x3844c282f7056a 0x26142788ac286d3 0x2fbc5578be88dd7) (w 0x233438e85670c8a 0xda445d471b8d62 0x25e4204871b074e 0x180c1d489270dd6)) (q (w 0x39044be867f0b5e 0x1ac407082b503de 0xda64c282f71312 0x1bae09485731b4d) (w 0x324200dc0230035 0x13c428c471b86b6 0x1c9621384df0866 0xd6c26480f11841))) (q (q (w 0x27444dc82490036 0x132465d87e113d2 0x1ca600d8b51114e 0x27341d08cd71d69) (w 0xc7c39485670afa 0x19de33b88a68e53 0x1c9639287291269 0x24d2394c1b51c0d)) (q (w 0x3c46004731863e 0x15745de47338aee 0x2ef22aec2450176 0x107c2808497094a) (w 0x5b404b81950aba 0x5043618157010a 0x5620b6cac109b6 0xdd40b684a59646))))) (q (q (q (q (w 0x7044e68733114e 0x141c4d18325070a 0x9140a3821b032e 0x1b0c56082d11d32) (w 0x27943b9416d8282 0x20040ac8a0b1646 0x33cc1568b53010a 0xe1474c824702da)) (q (w 0x268c2bb86c3064a 0x7044e684270a0e 0x5b60a08ac105a2 0xe140b687331b0d) (w 0x141c4d186c3064a 0x2b0416881c1139a 0xd44229416d8282 0x1cbc0608e9d0716))) (q (q (w 0x19c426683e10152 0x2d2427581d50cf2 0x200c400874f14c2 0x12cc2bb859f1016) (w 0x2734032853d01e2 0x12c0338d1b110a 0x46c23881591202 0x256426f817b036a)) (q (w 0x1bb2060c039001a 0x26bc40181cd0c22 0x14b413785d50b3e 0x1b840c8818d07fa) (w 0x12cc0db88cf0b2e 0x19c02688850a02 0x65c21384df02ae 0x15dc3868901001a)))) (q (q (q (w 0x26ba137c5071346 0x27943848a630c82 0x14ec5308a0b1396 0x33ec40188010a5a) (w 0xe2e2bb81b716a6 0x1404467851f0325 0x30c0658d2b00a2 0xe2c4428cf3012e)) (q (w 0xdd4137815901ca 0x3c3c34986850d2e 0xca41908327070a 0x5040cb86c3185a) (w 0x5b428389a3001a 0x22146798d0e80a3 0x32ac4e540c3848e 0x101c0ea853b0327))) (q (q (w 0x2d4c58e880314c2 0x30c25981b700ca 0x5646aa860b01ca 0x85c02582111372) (w 0x1b0c2bb8051009e 0x268c06088a70072 0x24040a0816d0a0e 0x27341d0812e80a3)) (q (w 0x268c06088a700a2 0x3cc40a0816d0a0e 0x141c4d180c1114e 0x652028c14102da) (w 0x30612383750a46 0x9c0608f0f025d 0x240cb8b2302b2 0x32ac2e74009800e))))))) (q (q (q (q (q (q (w 0x3c3c6aa8321161e 0x30623d89cc804f 0xddc12f89cb0c7a 0x272c0e48cf28187) (w 0x64a097ccd905e6 0x30c09789cd0c7a 0x229c0da8027048e 0x1b0c28389a30012)) (q (w 0x13f2004c0510282 0x2652013cabf14c2 0x26fc39289350012 0x7dc09283148013) (w 0xd843db883280a3 0xe5c4c540c38c62 0x3112097c4df0a76 0xa1a0b6c3711772))) (q (q (w 0x19ca0e4c9950b32 0x134454d4211838a 0x1854164810d0dea 0x265212fc54f0d3a) (w 0x314c77b426f9c0a 0x180c0e28ad9050f 0x263c17b8add07be 0x2272179c9950006)) (q (w 0x1bbc1c28dc116a2 0x262c0e083251332 0x1a140e3825f0392 0xc564ca848d132e) (w 0x1dc1798f311139 0x265c4c6831509a2 0x1a84246869f12f2 0x97e4ca825f04de)))) (q (q (q (w 0x2bd2137c1ef1329 0x80615a8daf0402 0x3862150c2a100d1 0x1f9c62982a1038a) (w 0x80444e80f109d6 0xf7c301824b056a 0x262c5618acb0a76 0x26342d786f10392)) (q (w 0x8064ca8003131e 0x265a12fc25f04de 0x97e4ca825f1b76 0x322c1508deb03e1) (w 0xdc415a85eb0156 0x145c78d824b0a22 0x97c35886b70006 0x2cf445e40ab932a))) (q (q (w 0x77429d84ab1446 0xa8456182010bd2 0xc15a8af5078a 0x24a454381c91316) (w 0x265c4ca825f0d6e 0x6e41e440ab8156 0x263431982d48403 0x263c10388e704c6)) (q (w 0x265405588f50006 0x98e5308cce84bf 0x7244c5853b1585 0x117c45e426f932a) (w 0x96c62282f71332 0xefc1e286231252 0x9bc2a781c91316 0x54c43e8207132e))))) (q (q (q (q (w 0xb2c6614153932a 0x54c15f82f50543 0x36e44f84153932a 0x266445e89290dae) (w 0x265c1d28a23073a 0x7244c58203069e 0xa8c103899704de 0x25e20a9c15306de)) (q (w 0xdc2137c9950a22 0xf7c2a142f3870a 0x265c4c68cf1142e 0x263c4cc83eb0bfa) (w 0x24a218ac8f50006 0x19cc0768cf11552 0x3c429e835b0e7a 0x24a41c2825e8653))) (q (q (w 0xca44cb8cab06e2 0x9bc17b83150e1a 0x2ac0e4898b02a6 0x36041e24153932a) (w 0x153c24c85b10596 0x1943d183be84bf 0xae46c0887d06ca 0x9be0fc860b052e)) (q (w 0x3b544cb8bd91331 0x97c076826f160e 0x356449488bd03f2 0xc4c782f716a2) (w 0x2ac47a81c91316 0x2ae0a9889d132a 0xbe20a9c25b156a 0x92c47a425f859a)))) (q (q (q (w 0x24a405586cd0662 0x2a84191424b863e 0x924642828284df 0x24a2141c3a10d7a) (w 0x24da0a9c28302a6 0x359a141c89306b6 0xa5e34786e9195a 0x28da18ac05515a1)) (q (w 0x29ca191c1f303f2 0xca650589e90ae2 0x36521b0c5771a25 0x100c20a85010072) (w 0xd9635f85d909e2 0xdde033813f02b1 0x6a1c5c1eb0b8d 0xe40ea439d9bf6))) (q (q (w 0xc423e817c8793 0x2d840ea417d8ac2 0x137c011839687d7 0x26520e4c0230392) (w 0xfd21fec9730b96 0x2ad428385150a1a 0x16ec088856e8807 0x394416c82ff077e)) (q (w 0x141c0e486af0cd6 0x32320e4c403054e 0x259430980190982 0x314115878e85b3) (w 0xa1c3f340c58602 0x8ae66783df0c06 0x27bc50580d91669 0x154400d40d9871e)))))) (q (q (q (q (q (w 0xbfe6c28926850f 0xb5e25a82d71151 0x2662201cbb1124d 0x24e220ac9890046) (w 0x1bfa229c937168e 0x5f40ca445f8372 0x29844f989e082fb 0x249c219892888e3)) (q (w 0x2f940d4447d9256 0x11642af442f885e 0x11421d4459889e 0x15fc05481a0808b) (w 0x123668a87148153 0x6224cc5030495 0x7ac0ba44d1847a 0x253a0bac10d05ea))) (q (q (w 0x266c00c81eb00ee 0x5d41518d7318fa 0x92c529850b1346 0x1fea0bac24b0a0e) (w 0x1834415801901ba 0x1b2406ec6070c26 0x642f9899a83d7 0x13f636486130c1a)) (q (w 0x13f228fc5b105e9 0x141c41c8a5301fa 0x269a0bac24b02ea 0x142c4d144fd84b6) (w 0x5d6125850702ea 0x183400c84c11335 0x1a5c17c44c18c26 0x31f44d145238d02)))) (q (q (q (w 0x622a1c01912d2 0x25a40ac806d10ea 0x1304364454f9346 0x142c28489a312d2) (w 0x150c0368b648983 0x130415182ef042a 0x24ac284850b0a9e 0x6210ac13f0c0a)) (q (w 0x8541754543856a 0x142c4d1850912d2 0xbae0f08018842b 0x130612584990981) (w 0xa2463e82610031 0x85426082a30772 0x142c4d1850912d2 0x141c0ba84990496))) (q (q (w 0x27c443641758496 0x42428f42159112 0x184c18f892484c3 0x24946b9892c8513) (w 0x7961b781e48773 0x6224cc5090495 0xcc414444c19c46 0x126400c86c90d9a)) (q (w 0x12660a081588513 0x14a28fcf0f0c09 0x354302454f840e 0x7ae0f587fc81ab) (w 0x22620efc1df15b9 0xd2c60685630d9e 0x2e2c36b8c2906c6 0x7845c68bf3105e))))) (q (q (q (q (w 0x1b242dc823d0476 0x142415a825b096a 0x166414481050496 0x35cc3fd455d82ea) (w 0x4d409f87fd0abf 0x4242d8852902b2 0xa2428481df0aba 0x2e320efc54f0496)) (q (w 0xd1c2aec6c9173a 0xbd429183bb03b2 0x18b428482b50d96 0x2fca2b0c0fd0be6) (w 0x15843648c0d06e6 0xdce07e85f30a12 0x7aa2aec1d90ab9 0x1dc036850906e6))) (q (q (w 0x96c125828903be 0x424368437382ea 0x183425986b28adf 0x322404587908aff) (w 0x21e451c844d030a 0x282c2bf896f1132 0x214c245856b0ec2 0x2cac5ac846310ba)) (q (w 0x139c36b8ba70df6 0x176435f8b8b08c2 0x9cc6148b8d17e6 0xd3c1b782a30d92) (w 0xb4c2b0815b02e2 0x1424133862d0be6 0x15bc30d805300fa 0x96c1b981eb01fa)))) (q (q (q (w 0x1b412581750a12 0x5c614481df00ee 0x61645081b90d65 0x6146b984651131) (w 0x15bc0f580fd0be6 0x1f403b806d0a12 0x1b2c291855c830b 0x17cc2d8826102d6)) (q (w 0x7ac08b80fd0c5a 0x1b42848171030a 0xa240ef807d00ee 0x5c6103824b02ea) (w 0x16c40c2c2d90d91 0x81c02982d70a76 0x414125850902e2 0x5c60ba85990512))) (q (q (w 0x1f41bb82930191 0x12ac25988850cce 0x218c2388b3d0c4e 0x1cc44f883df0a76) (w 0x81c46389af00a6 0x4242d8856f0a52 0x142c4b98985056a 0x77e2cc81050a12)) (q (w 0x7ae29e85630e61 0x76417a81570b71 0x1b5c0f588c70696 0xa262cc8105130a) (w 0x382444284b31689 0x21645388ccf01ca 0xd3c39d86fb1006 0x1b5c29e83df0512)))))))) (q (q (q (q (q (q (q (w 0xa262cc8105130a 0x190c0f08c4f0479 0x231c09d828885a7 0x4144c286d703d6) (w 0xb4c4d7854f0b32 0x27344b981df114e 0x92c15a85090a16 0x34020efc17502e2)) (q (w 0xa8435142899afa 0x50406a42d384c2 0x31140f588c681ab 0x140c4c282d3114e) (w 0x3f412f42d38dae 0x81c169805284bf 0x26bc4e681750496 0x191433342d382e2))) (q (q (w 0x159c25f86351b32 0x2c467481af08ea 0x3f426d8159010a 0xa8c1b189cd1582) (w 0x288c28482a700a6 0x161c0bb42d986de 0x3405a81af0352 0x214c5118a0b05b2)) (q (w 0x7ac37d88c715f6 0xd8c1b78503130a 0x229c2a086d70546 0xd3c15380530b62) (w 0x12cc59540b5939a 0x396c03988850372 0x158c46341778a82 0x43436b854102ee)))) (q (q (q (w 0x14c45380b51596 0xb4c1a782a70b62 0x92c4d780d5126a 0x5c44e681df02ea) (w 0x1b0c0a08662816b 0x5dc46389f1126a 0x214c505850912e6 0xa8c45385410df6)) (q (w 0x1b5c086834f0b62 0x103c43189f081ab 0x5de30883df0e62 0x261472d88c71596) (w 0x92c06a85030052 0x153c086817102ea 0x12cc56940298032 0x14f40dc8acb07be))) (q (q (w 0x98417a88a701ca 0x92c281898502ea 0x4fc56040d582e2 0x14f433b4135826a) (w 0xf7c282413f8a5a 0x14244b941eb8c22 0x6406a81c503d6 0x92c2818985027e)) (q (w 0x5d40ef80b50b6e 0x104a06ac171110a 0x14244b9861107be 0x1b5c37d88590f9e) (w 0x3541a782a700a6 0x261409f8019110a 0x16dc12589cd0a06 0x5d40b881df016a))))) (q (q (q (q (w 0x27142b380da81ab 0x1c441ae8d47035e 0x132c40b8a230162 0x231c3e688630cea) (w 0x29245b8893510b2 0x9cc36b86fb02ee 0xa8c02988a70a3e 0xd3c15385b106de)) (q (w 0xf7c30889bf04ce 0x98615c834a8163 0x9ce53888170a5d 0x32407e80ad1581) (w 0x12ac21d805b1cb6 0x4d44dc803d06ca 0x5c4125850912e6 0x199c0dd8b6c85a7))) (q (q (w 0x1f14169886b1a32 0x18a422687870ede 0x159c3228ab10c4e 0x14c36b89d90e26) (w 0x1f3405e89bf04ce 0x9cc42c8803087e 0xe1457482ad049e 0x65c13082471896)) (q (w 0x4d405885df10c6 0x16dc09f80190c22 0x354284897307be 0xa4281898502ea) (w 0x92c0ef89cd016a 0x153a014c20702e2 0x25cc01488c702ee 0x2d428189850a12)))) (q (q (q (w 0x5c40ba824b139a 0x92c28581df0032 0x6e432b402984b6 0x137c2cc84111b3a) (w 0x17d2058c4f10a76 0xcd4248827d1402 0x365c53589df04b2 0x132429d89471512)) (q (w 0x221205ac5710dae 0x6d40dc88c7052a 0x3bc4ac89bf016a 0x3564e680b101d2) (w 0x3a617a82a10db1 0x3a40ac806f0a31 0xa4278834d1582 0x4fe09b828480df))) (q (q (w 0x14620b8c9330ff5 0x5c62788171027e 0x1bc0b8850f08b5 0x79c0f28029059a) (w 0xbd41a581d90032 0x645ff81710db2 0xd2a0b8c2f50052 0x5d617a81d9056a)) (q (w 0xbe41a582cb1b01 0xbd40b885b503ce 0x159428c417182ea 0x364449086c882ef) (w 0x5645ff84451a22 0x97c09881770b6a 0xa42788171001a 0x5d429186cb05ea)))))) (q (q (q (q (q (w 0x5c40f28ecc82e3 0x36042f1802482e3 0xe2c1a580d5114e 0x14c014817503ca) (w 0x268c074898502da 0x3bc05a402582e2 0x40445381b90162 0x94037834d019a)) (q (w 0x3a44428053130a 0x27344d1829502da 0xa41338171137e 0x1be7118926804b) (w 0x2c64bd85731175 0x261205ac4330309 0xa427880b50e0a 0x2d612d82bf0db2))) (q (q (w 0x26cc4b582871259 0xcc45bc40cd9336 0x25cc45c812901ab 0x3544dc40e9924a) (w 0x35627d8409125e 0x19d43648d011269 0x1c8c20489d10c16 0x2c5c41180e901aa)) (q (w 0x13c437789d910ca 0x40619880ae81ab 0x5c645f892b1346 0x2c3c0b88c4701a9) (w 0x36041dd8385076e 0x1a0c4a580190596 0x137c2ad81050db2 0x1b2c278851902aa)))) (q (q (q (w 0x81c029825b0a46 0x5d601482f5188a 0xafa0bbcc8d0d91 0x1bcc06a41858542) (w 0x360402a83bb070a 0x6416585ef02e2 0x41436c894b0c2a 0x56428c84df0ab6)) (q (w 0x14c622818502ea 0x1b2c01484f1040e 0x35612d82f50a46 0x231c45385410ac5) (w 0x2a220bac6d7126a 0x61636b86ef05ae 0x2c6400c810512f5 0x269c45f892b02e2))) (q (q (w 0x4a40a441718052 0x22ec49389f10722 0x2c5c27487ba8293 0x1b5c278871510ca) (w 0x4140f9814919d6 0x13c43778e0f056a 0x145c01281710052 0x1cba082c25b01aa)) (q (w 0xd7c021878b01de 0x185c12c827d066a 0x277c5ae8a41019e 0x33d420889471306) (w 0x1e2077c53b0992 0x45c3518bff1932 0x13c46c082b90596 0x10c07a40798052))))) (q (q (q (q (w 0x2ebc06780210302 0x169c27186fb13ba 0x219453089f3162e 0xeec1c2871510c6) (w 0x99c29d80ef00f2 0x249a03cc6d70052 0x33e4c288bb0202 0x41400c80790a1e)) (q (w 0x940b886ef05ea 0x13c412d80d50a2e 0x12840d340798052 0xeec2258e8700aa) (w 0xf642558c6300fe 0x138c2ce82151aa2 0x29844008867036e 0x1fbc4f48b3f1482))) (q (q (w 0x4a466e84df0992 0x24e44a588cb1a46 0x13c40b886ef00f2 0x145c012802905ea) (w 0x153c18f825b01aa 0xb2c28980b4804b 0x9418f86df1986 0x10cc382402585ea)) (q (w 0x1e612d898880ab 0xa428a8019019e 0x10cc12d8704816b 0xa42788515016a) (w 0x15205ac6df0a1a 0xdbc78c805589e2 0x5da067c02906c6 0x26141518aab0e02)))) (q (q (q (w 0x144c01280cf0a1a 0x2d435680b50a2a 0x33e06e87fc816b 0xdbc15189e31869) (w 0x6cc43f40d5804a 0x3d608b88bf113e 0x24e44558de91195 0x14ec3778a0f0203)) (q (w 0x2eda082c4c909e2 0x24ac44f88bf0a8e 0x5c2082c105134e 0x5d208bc97b0a22) (w 0x6d40c241498d92 0x13c444d89890c42 0x524309817482ef 0x388c4e640e981d2))) (q (q (w 0x144428780e91272 0x1bbc0e1801902ee 0x16fc5558117070a 0xa427882a3052a) (w 0x9415380530b62 0x3a605e80d5016a 0xae41e183850209 0xa9c02985b1069e)) (q (w 0x3a406a80b5004a 0x23a074c2950052 0x23e012836306de 0xf9c037850f12ed) (w 0x643098a4b0dde 0x19945bb86270d6a 0xf0c1c282910d92 0xdbc1a782a31b02))))))) (q (q (q (q (q (q (w 0x35405a808f06c6 0xa9c029802909e2 0x277c080406f804a 0xa426481710a76) (w 0xa9c02985b1069e 0x23c07a80d500de 0x942d880b501d2 0x229c6b189cc80df)) (q (w 0x1bc46389a3126a 0x14c2d8834f0052 0x35405a8025054e 0x33b4493406f811e) (w 0x13c437780ef030a 0x222442588ca81df 0x12d407789391312 0x62077c4f10dde))) (q (q (w 0x38cc55c80cd0da6 0x151c26483910252 0x227c4bd88bf133a 0x144407789a71256) (w 0x1bc00182f70a2e 0x354074808f01ea 0x14c2d8802904ce 0x1be05a8025054e)) (q (w 0x5a047c5410975 0x80a00bc6c9137e 0x94037836f1e1e 0x1be46a86c8804b) (w 0x10cc2cc8847149d 0x14544e640b58052 0x152066c25b016a 0x145454786df063e)))) (q (q (q (w 0x1c3405a80250052 0x6e420840b5819a 0x96c44289cd019b 0x337406ac8c700d6) (w 0x2b042d387e113d2 0x3944d188a7126a 0x9407e8109021a 0x2d4213831f05ee)) (q (w 0x31ac074c0290036 0x1bc54740ef8032 0x9408882f701de 0x25f2037c4270bb2) (w 0x10a40888a8f0ee2 0x1bc213802505ee 0x1ee458c8b6881df 0x3a400b825b17ae))) (q (q (w 0xbbc1a580ef0036 0xc7c2e082b515ba 0x1764012802905ee 0x1bc2148083084e) (w 0x2a2c4238a8e802f 0x33d2037c025002e 0x18840dc8203070a 0x14c16b86d70ac6)) (q (w 0x1d6c0848571040e 0x249c01480b512f6 0x94088806f0752 0x1be012811100f2) (w 0x1e600d84b50fc9 0x27442be86df117d 0x227c2d687e113d2 0x44408480e500f2))))) (q (q (q (q (w 0x2d403784c9004a 0x3a601482f70812 0x232a077c0b509f9 0x27442b9825b0dbe) (w 0x3bc2d387e113d2 0x132401280e501d2 0x3a617b802900de 0x234a077cd9b1399)) (q (w 0x1e42b884090b56 0x169c3f084c90036 0x2f2403686a88203 0x25cc3fe86c9171a) (w 0x176401280fd021a 0x3ba082c0e9002e 0x424072810104b6 0x1bc2ec80250222))) (q (q (w 0x5e0748029002e 0x41400b88471345 0x26a200bc0b501d2 0x2b7411d81e1041e) (w 0x640368017056a 0x434306861301ba 0x26f2037c02501fa 0x1ac12d8883019a)) (q (w 0x24bc25a8de91186 0x3944ce88a312da 0x5c01281110212 0x10cc18f84c90036) (w 0x83c707406b8052 0x189c6a681bc816b 0x10440dc8e471cd2 0x224c752893908a6)))) (q (q (q (w 0x216c36683311696 0x298456d8a0b1006 0x8c2d384b50fc2 0x24aa066c0190036) (w 0x2d400c80cd1c46 0x44408480e5083a 0xa4219831f004a 0x62035c06f00d6)) (q (w 0x1ac28c406d80da 0x10cc012811109e2 0xbbc1a5406b8052 0xad42e08083047a) (w 0x22dc36683310032 0x33c40884b51bd2 0xc7c03588390026 0x444084810d0866))) (q (q (w 0x6c264802501fa 0x37a406a406b8052 0x1324072831f126a 0x151c07e810d1582) (w 0x94084806b114e 0x268a066c0290036 0x33603580cd0a26 0x1b7c18f825b00a9)) (q (w 0x10b42ce40cf8052 0x231a03cc0790ae2 0x371449a8aaf19ba 0x268c03c89cd0492) (w 0x29844f48803019e 0x3344b985ad0fc2 0x1ac45389b90a8e 0x94088810901ca)))))) (q (q (q (q (q (w 0x1ae014801b002e 0x1c1203cc2c901ad 0x26e403c84f10dbe 0x3f40868ac1002e) (w 0xa403586c9004a 0x1bc364406b84b6 0x4440358a8b01c2 0x1302037c017004a)) (q (w 0x1e4493806f016a 0x1ac20080e112fe 0x1ae00b80250222 0x1454035406f8a2e) (w 0x230c16481c680f3 0x151c2a88729125e 0x25b42d68a611006 0x14c4bf80e500de))) (q (q (w 0x1b1c27881110856 0xa401281091146 0xc00b8079133a 0x2d1444140b580d6) (w 0x2d44de81190e56 0x29844018079133a 0x14c2a3806f0b5a 0x1b1c215897f1146)) (q (w 0x44400b806b0006 0x13c401280e50212 0x321449740178052 0xad455788c319ba) (w 0x17f44d487e90032 0x30443f089e90006 0x1ddc00b80f10992 0x44c49740258006)))) (q (q (q (w 0x26742fe8b511352 0x228c76b80190a2a 0xc4da8017004a 0x2dc390402585ee) (w 0xa629c88b319f2 0x1a2035ccd71199 0x1fac1ad80f11032 0x291c5b5888b0032)) (q (w 0x17f415788c11daa 0xc1d289e3074e 0x14ec17b80250992 0x1be00b82bd0602) (w 0x27a44e8856700d5 0x13240788c110fc2 0x1e600b82f7004a 0x7e42ac811d0ea9))) (q (q (w 0x2bd400c80ed0c16 0x1e1453085a701ca 0x159c4e887f70fde 0x94264806f00d6) (w 0x1ae00b82bd05ee 0xaf400c80ed0ea9 0x7bc76b88a080df 0x1efc61880f100de)) (q (w 0x5c03585730252 0x14ec17b80250d62 0x24b45a888a080d7 0x3b5c6668892816b) (w 0x38cc00c8567023a 0x17f405a8a470f7e 0x15cc6668028816b 0x4744f489d10ace))))) (q (q (q (q (w 0x3c46088c310fc2 0x5c29d806b016a 0xbdc012870d0992 0x7bc65088c08053) (w 0x1c1c03c8309074e 0x159c6668a850252 0x1d0c4f48ae513a2 0x30c43f587e1023a)) (q (w 0xd6c07885471822 0x9435884c9002e 0x1ba035c02905ee 0x22fc44f81291dae) (w 0x145444f8d59002e 0xa403582f7004a 0x24ac5a8889e804b 0x1ac01280798a2a))) (q (q (w 0x8bc65140258052 0x219c1b086f7165e 0x2cfc45989f316fe 0x1efc4e88d590fde) (w 0x14ec264892f1262 0x3aac5a885710dae 0x1e40128003002e 0x2aa4450402985ee)) (q (w 0x224c45585710f7e 0xa400188a31132 0x145c03c853b004a 0x945808bf08053) (w 0x2c52035c029002e 0x26cc301827b0c52 0xbdc4e88aa90ad2 0x1f9c6298ae504ce)))) (q (q (q (w 0x2b844de89d31272 0x940018adb10b6 0xa45a487e113d2 0xa603584c9002e) (w 0x17a444484ab1705 0x2aac57a83c50386 0x200415a86d51b5e 0x4a44f4806f1862)) (q (w 0x5c37788cb13a2 0xa1c4de84c909e2 0x714034406b8006 0x3b43a182b505ce) (w 0x173c5a487410fd6 0x311445586d5069e 0xbdc143806b1ab2 0x132437880030a76))) (q (q (w 0xa415e8301004a 0x945f88069802e 0x17942ee8c04804b 0x2cfc70e882510ce) (w 0xe445fc87ef0fe6 0xaf426486610afa 0x3564637406b8812 0x14544ce806b117e)) (q (w 0x1a400b80290006 0x9617b80250dae 0x2aa014c1cd03d5 0x1b1c01280698a16) (w 0x32c24d80ba804b 0x1cc12282ad0b8a 0x3cc572816280d7 0x285c29b82751026))))))))) (q (q (q (q (q (q (q (q (w 0x9400d806880df 0x14441a440258d8e 0x39c06140798a16 0x20a419a825908da) (w 0x1a6c62f805911b6 0x102400c80ed05d2 0x1b7437540b58c06 0xad445d80b10252)) (q (w 0x16bc30180b51e36 0x109c20485eb12fa 0x249c0e4897b05ee 0x14444c080e10752) (w 0x5c28580ab00f2 0x2f7203cc0250d8e 0x27643328b77070a 0x253400f85710c8a))) (q (q (w 0x145415a8ac312f6 0x180c03c86f106d2 0x1b1c01280e112fa 0x29dc06240ab85ee) (w 0x1941a98785044a 0x1a6c414812300c6 0x10241748ce1033e 0x7340fc8603057a)) (q (w 0x1a2058c0590c56 0x3b405840698d8e 0x5c2db80ab0032 0x1b1c070898100f2) (w 0x1a417b83a9124e 0x138437b40ab804a 0x1e5c31383890aaa 0xb544a68b2110a6)))) (q (q (q (w 0x182c19681f91d06 0x1b5c2fe82bd043e 0x154c61940b18ae2 0xad465488bb0252) (w 0x15c405880191dbe 0x1a244c4851512f6 0x25f40f785fd0d3e 0xbdc03484090156)) (q (w 0x38403c801704ce 0x941d489270d8e 0x8e400c40258a22 0x1e657a801880d3) (w 0x193c6d88dc516b5 0x1a3c50a40ab9d4a 0x359c058c58b0cb6 0x37144aa806108f2))) (q (q (w 0x17fa030c64f0b0a 0xe84347850118f2 0x34dc50a89ff074a 0x1ae4327858b083e) (w 0x2d446b8d66816b 0x186327858500c2 0x183405ac93d002d 0xe8449580031346)) (q (w 0x16a40e68d3e816f 0x205457780190f42 0x9a400b8a050f4a 0x2dc4b486650c4e) (w 0x371435c864f0b6e 0xc4d189e3070a 0xe9c45f8129074a 0xe8449580611316))))) (q (q (q (q (w 0x266c0df825c816f 0x2de1d283a1016e 0x1840558527052d 0x2dc38e868f0cfe) (w 0xef205dc64f0d72 0x113c24b866908fe 0x2dc69b84c51b8a 0x268c05d80610c9e)) (q (w 0x2abc2ca40038006 0x1ba469b8dc50006 0x193c35c80b70e3a 0x1b9c6c0400380c2) (w 0x9c2030c66d0e06 0xcf44b940b7855e 0x169c01c89950a12 0x229c53088071646))) (q (q (w 0x27c46e0886310ce 0x15dc01289bf0722 0x2ee29d801701ca 0x36740cc885f0fc1) (w 0x14ec2bb8da10b4e 0x9405d80091596 0x2f8a05dc01701ca 0x203a061c9290346)) (q (w 0x9456081a30a06 0x14245a140c59012 0x115c228845d018a 0x114422e837d1012) (w 0x29943fd40cd88ae 0x1b241e883d70c1a 0x2142066c809019a 0x3145a180cd0a16)))) (q (q (q (w 0x115c228880908ba 0x3361968c82818b 0x6a067c3a5182d 0x238400d40d596f6) (w 0x38635284d481bb 0x328a074c32d056d 0x1c03540ed8c2e 0x346068801a80d7)) (q (w 0x28e2079c60b1d05 0x185c41840fd8c32 0x41614781428203 0xc0a084c3a30311) (w 0x105c00d410d8d72 0x60e580008223 0xe52002c2670009 0xcb42694113865a))) (q (q (w 0x216c2648254822f 0x46600d86d70e36 0x620a1c2a90031 0xa7c00c414983b6) (w 0x5c6159801882c7 0x6203ec07d0031 0x20c00c40818102 0x1de03b80188107)) (q (w 0x6203ac0750031 0x81400c407180e2 0x5de104801882eb 0x620c0c20f0031) (w 0x77400c4185841a 0x67e0f180188313 0x6203dc07b0031 0x8dc00c41a78416)))))) (q (q (q (q (q (w 0x6f611a80188367 0x86a00cc23b0031 0x87c0f641bf843e 0x21610f80848387) (w 0x71e2da82eb0ba5 0x2b020ecca2307e1 0x77636681db8a16 0x174c2e682690385)) (q (w 0x77e2a180188387 0x20aa0f0c1850bf5 0x1ff40f081e3908e 0xcbc40886c30a12) (w 0xf4c1e883d7038e 0xccc00b41e583b6 0x76e0ee81db03ca 0x174a040c0811a79))) (q (q (w 0x3c3c6d641dd8d56 0x2ad4408817503cb 0x210c0c482010026 0x134400c84ab1072) (w 0x20c22585130102 0x181c3fd87fd038e 0xf5c1e880c50c02 0x1ff20e3c7ff07a6)) (q (w 0x2ad400b41e79ae6 0x20440c281e283db 0x78e28787fd03da 0x78e0f185111581) (w 0x71a0f7c6b91b51 0x143c36486090a86 0xf5c1e981ef1056 0x80e1d0826e83df)))) (q (q (q (w 0x117a102c5431da9 0x2042103c35b0a82 0x22dc55a8a230642 0x82606286ff036e) (w 0xeec0c6834702f1 0x14b4104834f0696 0x4c08584ef02aa 0x143441c84b3040e)) (q (w 0x6403e8843013e 0x18d41ea845d0a86 0x17340f181890c4e 0x143c35581dd0ffa) (w 0x27e06283d707a2 0x79a0bcc52d1cd1 0x27e04f87fb0a1e 0x143c3fe41dd952a))) (q (q (w 0x5c04f81dd0c26 0x77646e8016813f 0x76e1a281db0abd 0x356c0f1c2dd0d99) (w 0x12ac36b857116ea 0x20c0f7844b101a 0xf4c1e8860d0ffa 0x1b2426480c50a76)) (q (w 0x5c0ee81db101e 0xd2a0f3c09f0ffe 0x6240bb88b7183a 0x210c2688019036e) (w 0xf4c1e880810106 0x1b040f040818a86 0x2043fe80d11022 0x4642b881110026))))) (q (q (q (q (w 0x71c4158ea5101a 0x1b240f387fb0a86 0xf1c29d81db101e 0x1ffc1eb80c50fbe) (w 0x7741e98017013e 0x20e428383f28027 0x114422e84570026 0x945604013813e)) (q (w 0x61419040138026 0x332c6b7877e8103 0x182403881de813f 0x35a062cd6f1376) (w 0x61420e85fb0d2e 0x26c43e1860f0d82 0x69c10b87f881a3 0x31420d834881af))) (q (q (w 0x31606b80d10a1e 0x3460a181890379 0x9341678f0f0629 0x16cc0268c4701a2) (w 0x1dfc04f86130d82 0x35c06289751996 0x31d40c481b2809b 0x51c00940c58a86)) (q (w 0x50406240d180ee 0x16cc2fb849f0846 0x1dfc04f86130d82 0x77a04fc9751996) (w 0x26ec30480c58106 0x27c287834908ce 0x14e0f8805281af 0x62015c02b03bd)))) (q (q (q (w 0xac02981430106 0x35c4d8860f013e 0x27c04181bc8057 0xac06b89b10c1e) (w 0x35c4d8860f0a86 0x14e36184468057 0xaa04fc1a70025 0x58c126402b809a)) (q (w 0x114114404d8286 0x1163e6877d00be 0x12f431a85430cd9 0x71e197801681af) (w 0xc9c1c286970e2d 0x614617811d0642 0x78650589e90d82 0x53e0d3814f0641))) (q (q (w 0x4de09b81310025 0x346a0b5c16b1a91 0x2ed20f3c13d034e 0x239a0f7c5b3033e) (w 0x6140ef41f18512 0x266c3078a7b0413 0x64167804c8417 0x614068405380a6)) (q (w 0xc9c1fc8018841b 0x5d4126420f8642 0x251456b82cf0642 0x59c30e8012842b) (w 0x85e0d681af02ca 0x31da10dc02519dd 0x944d181c7004a 0x216c38d8016838f))))))) (q (q (q (q (q (q (w 0x269436b85ad15b6 0x13c401289a3098a 0x3c41758440843f 0x143c4bd821f01ca) (w 0x176453d860712d2 0x86c30481c71256 0x77a10fc0251346 0x8d677f8225834e)) (q (w 0x69c099819f0025 0x8de0ef815909a2 0x87c44f82350a86 0x25a404181c71256) (w 0x86c3038a7b0c12 0x71e01289a30bb2 0x1b24105819f00d1 0x268c09e81331072))) (q (q (w 0x71c4ce8185004a 0x31d40a180188417 0x71c4ce81850416 0x4c09982f08417) (w 0x614105806d00ee 0x82e0e3899d0d82 0x1b344cd83330069 0x71c4ce820b1266)) (q (w 0x24aa01ac0251346 0x944d1803503da 0x71e03e8158806b 0x269a0f6c1850031) (w 0x19ca001c0350006 0x82e1ad80f10a8e 0x1e2035c09500d5 0x123c27b40958742)))) (q (q (q (w 0x1f044d1421b89f2 0xc4ce8017004a 0x227c0e2820a843f 0x150c4bd8ed509a2) (w 0x268c26289a50a1e 0xd44d384f1004a 0x25a410f8083002e 0x268c001899d108e)) (q (w 0x6146b74003804a 0x82e1078068806b 0x2cc210fc0031315 0x150c5834235892a) (w 0x8ee35d867a8473 0x5041d08c410381 0x284a05ac0b51256 0x8ec101423d8d76))) (q (q (w 0x92e1d0814e848f 0x34da038c0710449 0x143c3bf4225874e 0x33e2e780ce84ab) (w 0xf9454883ef01c1 0x1b410640e18c66 0x1124070425983da 0x96e0bb8c4681c3)) (q (w 0x2c00780110025 0x72465589268017 0x743a58090801f 0x460c1818702c2) (w 0x34b45fd84b70015 0x76327828d0a86 0x2460c4863705f5 0x97603680770025))))) (q (q (q (q (w 0x27e1078149013d 0x71a0a4c2d104b9 0x3940be420f81ca 0xc452484eb069e) (w 0x5f629d8a6107b2 0x355a059c0b30015 0x97e0a0801304ba 0x249444c824b0556)) (q (w 0x25d4123892484c3 0x91c49742698d76 0x1aec13488471376 0x1092123c017156a) (w 0x5040da8dcb0ace 0x228c125c3a10496 0x2abc00b892f1186 0x22e2134c5431daa))) (q (q (w 0x211c49282610496 0x150c557801704d2 0x91e1238017156a 0x26744b486070169) (w 0x18dc53a40b5848e 0x2d628380b4848f 0x92e4b2884712fd 0x97426840b5816a)) (q (w 0x1fb433982ab038a 0x21dc0788ab506b6 0x150c0018ed50a76 0x25a2130c6c90036) (w 0x9840a942698c0e 0x2592125c24b016a 0xe5c2218433108e 0x2d600b80b50496)))) (q (q (q (w 0xdfa125c2dd0b4d 0x14ec53089f306f6 0x9be28480b484c3 0x134456382830421) (w 0x24ac17f80831daa 0x6c0118ab50423 0x150c05a826f02a6 0x2d42138455012a)) (q (w 0x25600b8095184a 0x17dc2fd84210525 0x83410540b597fa 0x16cc17e81850282) (w 0x97402681ec82a7 0x197442b81330756 0x136327818513fa 0x193c2c280b10015))) (q (q (w 0x8440558c288163 0x2c41a486c90492 0x150c32785a317f6 0x25400e8ab5012a) (w 0x58c0bb80188423 0x193c5fd80b084df 0x5a138c5430163 0x13404a42118422)) (q (w 0x84600b8211184a 0x9141d884a313d5 0x9d62b682c684e7 0x43213ec28b037d) (w 0x5343498a5b0d32 0x9140df410d9a16 0x33a46538012848b 0x261a141c0990682)))))) (q (q (q (q (q (w 0x13c13e400f801e 0x7760ee8210809f 0x345a108c2bd0f31 0x67c268427d86a6) (w 0x77203dc07b050b 0x40436d42898a06 0x4340df42418482 0x296c349805704e6)) (q (w 0xecc0a68d751a16 0x436087801280af 0x972087c7ed0d91 0x14e0c28053028e) (w 0x322083c10703b5 0x1f40b8859b0166 0x126407d81da8167 0x97a0a3c07d0682))) (q (q (w 0x1b0c0a7832505a2 0x69c0a38882829b 0x3ec0834147830a 0x41e0c484d081f7) (w 0x53e1dd81751969 0x2fcc0b8c6bf02a5 0x76e144870b1272 0x22cc60681711185)) (q (w 0x12640d380fa84bf 0x97a07dc6c30416 0xbfa12fc8b90c0e 0x50c61d42738472) (w 0x9cc0a0814d1e1e 0x2dc01885d084e7 0xd2c018c6370312 0x33d42bb825f016f)))) (q (q (q (w 0x96c60e83bb070a 0x8e435f85b3126e 0xa2e61487ed0a86 0x15dc67a82390efd) (w 0xe7c036825f041a 0x5040a680fb070a 0x76c36482730516 0x201c70a420d8d92)) (q (w 0x21cc433807d0192 0x2d42bb81b713b2 0x16cc24986bf04be 0xe1405b8c290fda) (w 0x24dc12d8c1d0776 0x150c11c86bf0b66 0x21e205acc290fda 0x97c0db81470c0e))) (q (q (w 0x1b403e80d1073e 0x2d40a080fb029a 0x83436481db04e6 0x2de0708936816b) (w 0x10c403e820110e5 0x71453884eb09a2 0x2b841ad867310b2 0x2b1c2018543016e)) (q (w 0x249461487ed1126 0x17840a484d0816f 0xd6c339825f038a 0x3c4655877f0c7a) (w 0x9642a188770a7a 0x2d40ed80b70a86 0x59c21740b58d92 0x2d655a80b4816f))))) (q (q (q (q (w 0x181c4bf81711849 0x1b2405a8965191a 0x3460e686ec816b 0x17e02f81fb0451) (w 0x3ee3cc8e6f01d9 0x12ac25980b31109 0x1964571800a8167 0x51e33686650d1e)) (q (w 0x15a0a6c2790be9 0x18cc0a340578b1e 0x288c1c041479b66 0x14ec4bf41718c76) (w 0x2e544c441db9376 0x83611a850083f7 0x150c6d986e5028d 0x7640b841478672))) (q (q (w 0x357a0b8c63b06f2 0x76631d8639075e 0x8d62568a451ce5 0x45404980750609) (w 0x2eec084818e80eb 0x52a081c10302ca 0x7243ba41098d7e 0x52e53e8984822b)) (q (w 0x8e43c681c989e2 0x229c29e814a84b3 0x14b42788a9106f2 0x9ce2928d8284bf) (w 0x12b4428843709b2 0x28fc08e8b81090e 0x1eb43e980450626 0x207440d88150322)))) (q (q (q (w 0xf7c11085c901ca 0x14b42788acb0c22 0x229c0e689bf04ce 0x26e435f82bd0a7a) (w 0x24d4624839100b2 0x2d4431389cd118e 0x18e46f781d902e2 0x72429e88a706f2)) (q (w 0x272c12c825f135e 0x52a02cc9a30a5a 0x13c44d180590a76 0x4a02cc0250a0e) (w 0x368c2a4414b8206 0x1a9c2a181470c66 0x53e0a78320828f 0x2e2ab854b0015))) (q (q (w 0x5c61a983590f15 0x1bdc26583db0201 0x29844f984e509d6 0x97e33a8e3e84b3) (w 0x35d434c804f0635 0xb4268404f81f2 0x13c0d7402d8ba2 0xaf41968de4809f)) (q (w 0x9e62788a7c835f 0x11bc0458671007d 0x13ac5a4816102be 0x29845058183030e) (w 0x202c40188010ec2 0x6d407884b30b3e 0xcc082403f8aee 0xf140ac81bd196a)))))))) (q (q (q (q (q (q (w 0x150c03e8c8b06e2 0x376423b80608067 0x26bc0eb86331522 0x137c1a782db0456) (w 0x336a030c8a701e2 0x4d40de8cb5005e 0xcc6458371078a 0x175a045c54300fa)) (q (w 0x333c0ff811f07c2 0xc4418982e509d6 0x200c3d6874314c2 0xd5c1a880611016) (w 0x2214259803f0b3e 0x6d42bb83910116 0x26fc02c816d118e 0x229c07882bd12b2))) (q (q (w 0x804442403f9346 0x17b4268843100fa 0x75433a81ff081a 0x29c421f84eb1692) (w 0x21644018821038a 0xd6c57082610ce6 0x1642a1803f1396 0x268c45380f1137e)) (q (w 0x17b42038940807f 0xf841ed86751a52 0x1e7c56d84eb1692 0x9c38387a51042) (w 0xef2013c0f1057a 0x11dc334865f0522 0x18cc5488dd908b2 0x272a030c1d70892)))) (q (q (q (w 0x9c1a7806106b6 0x1bc0fc860b135e 0x72426f803f1892 0x229c4df80590e1a) (w 0x26e449a89a312e6 0x150c11d83c4807f 0x1344036821c80c3 0x35a46e341058366)) (q (w 0x1e7c2b383af100e 0x7140c482e71abe 0x24d415e8059020a 0x174023415f8a86) (w 0x29c0fe8125081a 0x113431280110e6a 0x60c640816102ba 0x1d845728b9f0c52))) (q (q (w 0x1fac3f087e70c7e 0xf7c30181d303a2 0x26bc11585af199e 0x272c067835b02be) (w 0x2abc46381b500c2 0x25644df80590a86 0x229c07889351372 0xd6c2e189ca8023)) (q (w 0x182c4d78027069e 0x4462480e903f2 0x273413c898501e2 0x26fc02c89b9007e) (w 0x24d44d18973114e 0x26bc13188028023 0x137c07880e10b3e 0x3d42bb84b30392))))) (q (q (q (q (w 0x5b404588c7110a 0x27344d188a700b2 0x34140d8402784e2 0x2e4126816f1446) (w 0x1f412e86370c6a 0x124c2e8803902ee 0xf641b681b309a2 0x71426684cb135e)) (q (w 0xdfc66784eb087e 0x9e44c280f10ce6 0x201c4f888c70276 0x216442d8a0b14e2) (w 0x272c1ad8ae110a6 0x150c13889cd004e 0x268c45389bf00b2 0x38411089ae804f))) (q (q (w 0x229c0e484df01e2 0xc344c2403992e6 0x312401c89cb04f2 0x229c49a8011004e) (w 0xe7c03c401192e6 0xc04013c009118e 0x6fc1358ca68073 0x9dc2e78383110a)) (q (w 0x272c2b389cd0776 0x32ac02780571b02 0x384c39682cf0072 0x24463839f0bc2) (w 0x25cc4538279130a 0x19ca01cc1410602 0x1a1418c89af039a 0x272c1a7826d04ca)))) (q (q (q (w 0x231c65584690bc2 0x9e44c280f10012 0x50401c805318ea 0x1644d180110602) (w 0x14242838973114e 0x140407c81aa8023 0xe609d84db02ca 0x4ec72d8bc304b9)) (q (w 0x3b3201fc68d0d16 0x2d9c0b18143183a 0x3941e48b22808f 0xc44d74057937e) (w 0x21ac1a786290696 0x1bec13e86f7165e 0x282c42d82ed15d2 0x150c4ac87e115b6))) (q (q (w 0x290c21f40318dae 0x2cec4ec405d9ce6 0xe444285670966 0x396c01f825d00fa) (w 0x140c4c2803100ae 0x8e44e586d700ba 0x1644dc89730022 0x1862598b748063)) (q (w 0x1f401c88850ace 0x15c72d803f04ba 0xd3c37d885914e2 0x150c01883850776) (w 0x1b5c02e8503130a 0x25cc00882391396 0x4d2018c0591372 0x1f406581590126)))))) (q (q (q (w 0x2cf425584b3110a 0xc446380090176 0x25cc02c8503130a 0x4411c89cb0a86) (w 0xc476a89cc8063 0x832018c0110a86 0x341442886870d22 0x14ac22486331c52)) (q (w 0xfaa01cc3790c72 0x1bec16f817100be 0x29844f982590f02 0xfe30587a50f52) (w 0x104c185825f0f95 0x182c3878d7f07b6 0x27da02bc4b300ca 0x12cc02b8b1b08e6))) (q (q (w 0x15e36b860b00ca 0x85a02fcd050501 0xd3c1ba8b590ace 0x6ec15c83410776) (w 0x1dac4168057110a 0xe243a3878f0e72 0x375401f88e7070a 0xaf4196806f07fe)) (w 0x5ec4df895903f2 0x272c36b805d032e 0x3f82da 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,51509734987502575441508606129801043986),(1,15033172055),(2,2150148362716445149295238034014212),(4,74957828417530803249389599),(5,121510330744989),(7,123709286219860),(8,1117010915557834805),(9,9798992004),(11,52),(12,96768164429864),(13,8322211925),(14,140203236532264),(15,115759333264102050753159255),(17,16979255381),(18,249),(19,614073572269397409429126029352),(20,250093207781356225953725227025),(21,9297983263149210411113),(22,584376917368210758812447309864),(24,614087780653177195125300174888),(25,1139496477699219496),(26,1040457421293019176),(27,140204713083111),(28,626472621728795673208359665784),(29,2531928083851478387790137178115815679361680102771778764844),(30,6653437518339196800118881595760708),(31,185590157325062393398315791408585401230252766113734697),(32,6287759928510736232138759754465301),(34,1029997547450277279399946780679),(35,10671595560),(36,104465886683271),(38,140203236188200),(39,4665503919204469264050270153916457),(40,93693817303195486557298695),(41,127008022913064),(42,76775940143999494851846229),(44,118205553811509),(47,5030569958189713816163951848898680),(48,309521885637935050313379053585),(52,91270472073256),(53,95118360191109),(54,9195020328),(55,314467903544966815519147991081),(56,110513200619560),(58,66498779107938667024392232),(59,9195003944),(61,1031434827398684712),(62,9731907624),(64,1040435979809374248),(65,13490004008),(66,7379346223155702169641),(71,309514329740850455494674063382),(72,1040457422299570216),(74,1148544363044741160),(79,609121814067971090450304008232),(81,1148557009576452269),(82,15099961385),(84,708140088780875086135868735505),(85,1148544913942167752),(87,572004985190408223),(88,140203236450480),(89,5030577371623336838744715865694248),(90,64987585124560023427915816),(91,57430876266167012653449360),(96,1116993324714016888),(97,1139528365683712054),(98,13490241576),(102,11363649245956488470569),(104,1032473428561973810413603037225),(105,10404368998033204142103),(106,38387158345452511361024053),(107,125909182554152),(108,124826276897675129070723119),(109,1720444882952609847),(110,38386973832974676601004085),(112,139103724937428),(115,71946615464798615456273562756710735901),(118,4021840609816753848364),(119,1144050660230627454),(121,124825391327875845084078121),(125,419248647445001158117422461115997849239593),(126,33551455035463848864268334),(128,32946918338680239438708780),(129,66498779107938667360051345),(130,8486322025807276703784),(131,1031421083302035496),(132,8523395679382683246727),(134,117107988775046),(135,1035937877672796214),(136,314468810091766587698415312928),(137,20937876497287303352027812375535460393),(138,139104865755256),(139,71947000835518941093781409164471451652),(140,4685909891720541544477),(141,7822122130718134927413),(150,25692293347692855668432917),(151,7895769480027804713045),(154,1117010915222388856),(155,10671546500),(159,110511590113415),(162,7932901679850289528979),(163,9335169519912997552168),(164,100617327550504),(165,544757998452233563013406310532),(166,4095636594410358448172),(167,9334908285843359842344),(169,9076838541687533264936),(177,11879702568),(181,7748474770410060284051),(182,2072735),(185,21104030006662124245108999512140455972),(186,100617059360808),(187,127005338427432),(188,12987503193234671853648),(190,69291121002170078143932641155968933973),(191,881516071278012447527702995017),(192,127004801294376),(194,127005875298344),(201,136351723782264),(207,125905155432488),(209,139102516093015),(210,66497967581804913314947220),(211,100616522227752),(215,11363649243207575085076),(224,140200014921878),(225,73752924623199415415775273),(227,82473305382952),(231,13134536689678197006341),(234,841831266642862133021270769670),(236,77078356169947575217266808),(237,9298194957618987671645),(238,17114497145),(239,11141185576),(240,124830114095201073207369768),(241,66524547555349),(242,824255500510396573),(243,140200014569512),(244,262474421489161483201370275844),(245,250093207781356225952919879697),(246,1040432131048800296),(247,1040457422299242536),(248,257522661627091298389806456873),(253,9372081013107238641757),(257,1148553160346271927),(258,17114046504),(259,37782916796570230849773585),(260,127005875044392),(261,9076622334266440745000),(263,82473103196181),(264,93091900048576693099929641),(266,1148518521837371432),(267,67102393526066486445260932),(268,4990044760015360108759078902612101),(269,1540278906820091926),(271,15034138720),(272,30528513220555479965835284),(274,140203236507807),(278,2109625640724585885447466298687510),(279,14093884498192760496175),(280,5111692163522885431019296615661704),(281,1022608292601703232821229182998),(282,314473646016451016044577366048),(283,8449433041257739911208),(284,16979828776),(286,140202162249885),(287,2535563669436711720926666868187157),(288,7707625164623922361790234163109941),(289,215426352508435134311181918215),(290,1035923033259294761),(291,69218825511269059859349636),(292,17114652855),(293,102762273727453680422559797),(294,12483674284),(296,93091014604860055328292869),(298,9298194958170220077161),(301,1108012517094187048),(302,9799016488),(307,67),(308,8265042131474853978208),(311,127005338173480),(312,140203236450344),(313,74357018548593358036713543),(314,31058091864822553948821030707559454956628245471238),(315,38388006895683748143276049),(317,59485508650031222213458178638443257922),(318,1711436584052023349),(319,139102516404381),(320,5030587289350263811487800436637816),(321,61964311196232624658071697),(322,1031421080818982952),(323,4685909891720541708343),(324,17114521721),(341,17114259603),(344,963883583378350223),(352,15385134050510213914643),(353,15385156547615750807578),(354,99135754568063921825587208),(374,1720444885033402430),(376,1107986124788383891),(377,2072639),(383,9298113876332685008950),(390,562996686424023069),(391,99135754568056224639950865),(398,3547423),(400,104465886920854),(401,74962182358064795186700327),(404,15237582622516415488022),(405,1878122549037973564),(411,8080633274370178130068),(412,139104597278894),(416,86321730297989),(420,138552828133500),(421,103365905580191),(422,1116980128896811128),(426,140200350531743),(435,114860939934234693262360653),(437,37782141979262745380798493),(449,9298010295745312423989),(451,125907840139428),(454,1139528367697281054),(457,21103644591356310488466181659103166495),(459,1013427578130604118),(460,66196547653035009932132484),(461,28413151353713248545513494),(462,391859900583944221),(465,105016045330589),(470,936844940431990924),(474,124825059254940277282226198),(476,1026930678418055222),(485,119998505593084561550729220),(486,8376949633909195151592244694401028),(487,30226798351064124178899015),(494,17114456223),(497,1720444885033271343),(499,4686036004055584063548),(500,2535563662182935433296210846433284),(502,6653432566578965862614287772098630),(506,1139547059529613432),(507,1031444175731146949),(510,846825948168123464490605592598),(511,309521885453296455196713787433),(517,12617996332615961337863),(521,99135754568056224505733137),(522,1144053407936053374),(524,38386973855493774584840214),(529,963883583378350214),(535,7010514936568910889104),(537,123703179010133),(538,9371959417022582866041),(543,12987079838376689000521),(545,8486515701484524347494),(548,16980418737),(550,15053020595190753755202),(554,15100485704),(564,127006210973855),(565,1117009815576559736),(573,17114259632),(574,7896161326732369723446),(576,954863736451006548),(577,34712057827480193221319086663090532467538193948687),(578,990889235472162964),(580,12027736547755672788998),(582,314473645684251962642765398038),(585,127008962699471),(590,1540284404982276118),(594,9150292208173934755960),(596,1040449725315408017),(611,9113790571682171748500),(616,96768030212136),(622,87421107708039),(639,140202632208543),(654,129661795582611912733114394),(656,123709957972125),(661,1139531116677685405),(665,3579078225696647258134),(666,12544348975607361216585),(673,1450024),(674,421971238626495623837783361260723659489286),(678,4095636594410694066220),(700,1540300897656692758),(701,1544803399852851260),(704,9039760383413524357277),(708,1135037963283333285),(710,9408911461309530554439),(712,9408956492908697215096),(717,923334691171475592),(720,4612122919274396909628),(723,1531277205459083284),(725,1022576860456655824562393112658),(743,1135011021691519029),(744,129757741613220),(752,118209782366367),(755,11437553313092724973609),(760,139102986592444),(762,4095636594410358423596),(764,130857387475110),(783,232759024547746369773009969159),(791,257522055762161382530610438152),(796,16980222109),(798,4686035998005518393373),(805,1648378493358686254),(806,9113547359708362563741),(825,37782326446705681499455508),(829,140204713099453),(842,1108012517093662759),(866,5030582337589516297595148469174392),(874,9371648620261259255829),(881,3579060206902842753046),(894,114856734306271119425634364),(901,9371981927318366920809),(915,3099179116718851145732),(918,118210252169382),(919,1787965337157812228),(927,255044061059611542803102113814),(929,3547445),(931,1769972931565568044),(934,12282282143),(935,3547409),(936,14352044320389790793794),(938,255041944922841821394422276118),(940,3350805),(943,3350811),(944,3547421),(947,210474592351293612112073793541),(950,3318049),(954,139104864895030),(960,3481897),(962,3547433),(964,14942340130748496445506),(965,1783483730447679532),(967,1819512527466643500),(968,1842030525603495980),(979,3137847),(982,3547447),(985,9150296695277598728215),(986,1148553159809163421),(990,3252549),(999,3449161),(1003,1878068121400131634),(1027,3514721),(1034,3416421),(1042,3481959),(1056,1860053722890649650),(1059,8121016393),(1060,232759024547746369773009944598),(1064,1117012568181407864),(1072,1116993323036344440),(1083,8486403079601895841820),(1088,11812511903),(1094,140200350310545),(1106,232759024658453856363122958367),(1122,1035945576267300947),(1128,77078356169943726322843768),(1131,17114652877),(1134,8120606761),(1137,571993285661066193087746924678),(1139,11437445230550093045801),(1143,115465919361883271307444302),(1151,1035945022283628572),(1157,38388007003766291043885087),(1182,66527433252917),(1185,2576128490155799620174094440783916),(1189,139649050722388),(1190,314474552969101674194794111049),(1199,124826276812127629019258942),(1237,127008761110703),(1250,262470492037476332793191841836),(1260,1720444885033271358),(1262,1540282755446382614),(1263,38388006895682650913603616),(1265,17114325164),(1267,108313439240333),(1268,3383639),(1270,255044061059611549399232200712),(1271,3383607),(1272,14093884498192760234015),(1273,3416445),(1275,37783433354953239219109968),(1283,93694961032856553415680031),(1285,3383679),(1288,38388006873161902319960095),(1297,12819202207),(1300,136352931709012),(1301,8053751880),(1309,1148505326489878670),(1311,15089819494550180372486),(1313,3137889),(1321,6443155528),(1327,905320291856646280),(1328,3416405),(1336,3449173),(1343,12282208401),(1353,139104663568468),(1362,115757857240823535854067743),(1363,274853519318478454370626551814),(1367,17114202271),(1370,8120623157),(1375,3416373),(1376,1116972980930379896),(1392,14020097521897922011165),(1398,14647106643980540108804),(1404,15237582613719651172374),(1413,6936691930377139413132),(1416,1144014369366941749),(1417,628941247698974383220349649038),(1419,3449175),(1422,257520848090832965900962103304),(1423,140204712845519),(1424,314473645684251975838515740710),(1425,1116979029250982008),(1428,37783433305411993916276796),(1429,37783433305410893599178784),(1430,11363464596172743024676),(1434,11437260579666835972134),(1438,38388006895682650443800607),(1439,3514711),(1444,12544222866021097578525),(1446,314474552489270129104798400543),(1448,1499293),(1449,12986944728737324982289),(1453,130855776870576),(1456,14647097636781151133702),(1457,124807321936022),(1460,9371981942711529709673),(1468,314474552378729280099683065878),(1476,1035937873579024485),(1478,1035953272043544681),(1481,1148557009710989502),(1483,37783433354950489835978772),(1484,14610298737421724516418),(1487,3481929),(1495,12618144956902162473030),(1497,93695551301644764466978838),(1501,8117526762517597233299),(1503,29319919505397767626555414),(1506,959367336615452819),(1517,12986944728738600427593),(1521,1139528367697477686),(1529,9371972920119112179817),(1541,17114300561),(1543,37783433354946641343717405),(1548,3468402264857574031380),(1550,12685000861),(1556,8412616117600708796470),(1564,1008928926440464542),(1569,1540282755446136851),(1570,1540255),(1572,1116992766971650089),(1584,3006791),(1593,9408947485157673500831),(1594,127005875339414),(1599,15200585535083281694728),(1606,8412670170691841892436),(1610,140204712779959),(1612,963870386419851397),(1615,8117414159882394960005),(1620,11812569247),(1621,2072759),(1622,1099004218328064201),(1626,16980091054),(1629,12544348966810663952413),(1631,14093884498192089202719),(1658,38388006895683750760792096),(1666,9150589481488032718968),(1670,140200350449823),(1677,140200014823574),(1678,932341890560434316),(1685,932341889620869256),(1686,140203236393136),(1691,140203236507838),(1706,1107986125325435030),(1708,1302685),(1709,29319919527918515348176916),(1710,9335169515514481582200),(1727,122408425186410819356295234),(1728,1523889),(1732,11812593807),(1735,8080520668436440973452),(1739,38387896273767753061204000),(1740,1720444885033402462),(1742,38386973855493776128262164),(1750,104465417224349),(1758,66797837569700770466988063),(1762,17114652849),(1770,38387896242220013063675951),(1771,114358941221000),(1779,309514329740872988338164072470),(1790,900820540922560584),(1827,14093884498193632993367),(1829,1022421581635739802),(1833,963883583378350217),(1841,124825428261900238379884582),(1844,12987079838376689066064),(1847,93091014622876103306788905),(1849,14093884496543895789647),(1861,115465033918169381509677135),(1868,1107986125593870486),(1873,119688342168844044039979074),(1878,140204712902839),(1880,140204511649982),(1885,1099008066954502340),(1898,17114202269),(1917,8117414155483945795731),(1927,12819292332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xeec442834f00c1 0x159c6828d810506 0x1cb402782cf05a2 0xfc49a839f0bc2) (w 0x4ec0b689cb0dae 0x444b989b900b2 0xfe28189850062 0x272c1bc84490789)) (q (w 0xcb40378b4d135e 0x231c00481f9057a 0x26e42818985007e 0xfe018801112e6) (w 0x13e58f8d5d03b1 0xf6c206840704e9 0x201c209843d0b3e 0x1ea43d58a61173e))) (q (q (w 0x12cc032860b0f4a 0x72c0024057836e 0x1e143a182290422 0x67408f859f1016) (w 0x15c4738bb300a2 0x182c03284b3036e 0x3b52002c2bd03f2 0x261400288850572)) (q (w 0x256402c84f10a06 0x24d411e88c7137e 0x13c4e58b511892 0xc401f89cd0022) (w 0x2b02002c9731372 0x268a018c4dd0682 0x162838509000a 0x55c59181810031)))) (q (q (q (w 0x6ac04e8d04807f 0x307412688e3031a 0x5940a2869704b6 0x22142598b3d118e) (w 0x1b403e84db02d6 0x1afc02c815904ba 0x8e44e58053126a 0x150c01f8271139a)) (q (w 0x2212028c011000a 0x307401784b30462 0x231c13784d1167a 0x14409d813502aa) (w 0x140c4e589cd007e 0x1642a1823904e2 0x1402989350022 0x2212017c9a312e6))) (q (q (w 0x26bc25481cd03d6 0x18e4295803910a2 0x4ec002801100b2 0x88c0a682ec8073) (w 0x1eb42ba878110d2 0x8fc0208b210f52 0x189c2e881c505ca 0x5f437d827d0dee)) (q (w 0xaf41ff8abf13e6 0x1a54176403f8dae 0xfc3d28863166a 0x17a01fc5d90b66) (w 0x35fc4fb40418276 0x1e3c020846301da 0xfc1c2838f0712 0x12cc01489af0926))))) (q (q (q (q (w 0x26fc4ac84f100ca 0x268c4b980050d7e 0xffc4c28011032e 0x272c36b802f057a) (w 0x2c8c6c7403f80b2 0xe8c5118109012e 0x3414428804109b2 0xc460e8b0a8083)) (q (w 0x12fc04c8157075a 0x12a415c80410b36 0x26ac60e40418276 0xfa028c5b308d2) (w 0x26bc02889351892 0xe402088850052 0x1402c8503130a 0x273401789a312e6))) (q (q (w 0x1c62014c011047a 0xf432584af1d46 0x17c41394039906e 0x357442884370322) (w 0x47401c8487095a 0x28fc2f383130f92 0x1f3443180e516c2 0x34411080450f4a)) (q (w 0x15dc0e6861107be 0x27344d782bd0722 0x261407089351892 0x32ac1bc8639009e) (w 0x256402c84f10a06 0x1435f85d9137e 0x8fc37d40118022 0x218c53089f303aa)))) (q (q (q (w 0x27c436b81f7095a 0xcb415e8b4d167a 0x27346e280b08073 0x144df80590072) (w 0x261400480111396 0xbc01488c70a06 0x142428389731346 0x9141934005804a)) (q (w 0x19bc59040119d32 0x2340f4402983e2 0x16cc0c285f6805f 0xf62a1814e8073) (w 0xefa01fc5210501 0x2abc1d38163196a 0x1d5435c89b88083 0x24d41d382bd1726))) (q (q (w 0x159c2b98ead118e 0x116002899512e6 0x15cc4e68041118d 0x21840ac404f8ae2) (w 0x2c4c25082b080a3 0x16619680ae80af 0x12ac03e8d890191 0x2d4c2d28339110a)) (q (w 0x2be420c88010a5a 0x229c0da804f0a86 0x25cc0b688c70472 0xfd44ca850f05e6) (w 0x12bc13d405d800a 0x14cc3f98bbf104a 0x25cc1fe86e30812 0x26e4287899512b2)))))) (q (q (q (q (q (w 0x6d402e89cd006e 0x13c46389af114e 0x26540b681470472 0xce202ec00507ea) (w 0x3aec332865309da 0x13da02fc4490c66 0x1fdc40e83cd039e 0x184406680e70f2e)) (q (w 0x9fc453805f135e 0x1cfc02c89b9118e 0xfd44df8959065a 0x1dd44b98005132a) (w 0x17e00289950ae2 0x17c002850f07e9 0xcb40fc822c80bf 0x19ec1014061857a))) (q (q (w 0x1141fe406d8d7a 0x2ecc3d58b3f0a1e 0x26e403689351892 0x17402f89cd006e) (w 0x272c00d83f51526 0x2d4a022c005132a 0x1d41a6405f9486 0x12445ed80fc80db)) (q (w 0xff427d857907c6 0x27a45058329100e 0x1504570885310b6 0x27342b8897312b2) (w 0xb02037c005132a 0xb9c07b83ed0bb6 0x18ac12b87590f7a 0x39cc4a1844d1732)))) (q (q (q (w 0x219c37c89d91b32 0x2cfc3a189f3173e 0xff43fb87ef0fe6 0x25cc4df89590812) (w 0x1b5c00289950ae2 0x307464f4075857a 0x1d44dc826f09a2 0x14fc03688850966)) (q (w 0x27344b9852d0a62 0x24d41a6801509be 0x229c08581590272 0x1b62a18aaf00de) (w 0x214c4f483fd0799 0xd3400a806d0df6 0x15c44b9895902b2 0x273436b8005132a))) (q (q (w 0x2abc03788a70216 0xdd44f3406d8a86 0x135c5dd84ef031e 0x14b4594407582ca) (w 0x38c259868500ea 0x135c0988165110a 0x42c036825d00fa 0x144ca857112e6)) (q (w 0x1bc45389cd0dae 0x1428c8543155e 0x1624268406d8b32 0x1e62a1864f0156) (w 0x375c1e1826b13c5 0x12ac25988851816 0xff44f488010b3e 0x25cc2a180791372))))) (q (q (q (q (w 0x19c432786fc80f3 0x27a41fe84f71372 0x167c401880113e6 0x1e403e88850966) (w 0x1bc42a081b500de 0x231c2b989730a86 0x1e6002899500da 0x27c44428a7f1269)) (q (w 0x2cfc400886716a6 0x3bec560408b93d2 0x6464c8c1d0302 0xff44dc81ed04de) (w 0x15cc4b985430116 0x26540858159118e 0xeec0c58d2a8117 0x28440db8385110a))) (q (q (w 0x22c296800b13be 0x22e46389950a86 0x282c19483e301f9 0x2efc400853f0812) (w 0x2d4c2d08b2b0dc6 0x1b5c2b984b3036e 0x26141438008811b 0x234442807d0116)) (q (w 0x1e44538205139a 0x25644b9806d118e 0x2772036c005132a 0x22e29d80798af6) (w 0x27342b886d71456 0x229a04ccaaf0127 0x261204ec9cd0c7a 0x273436b850f0116)))) (q (q (q (w 0x109c04c88c70ae6 0x144ca854300da 0x143c1cd89848117 0x22c10288a70a82) (w 0x109c04c88c70ae6 0x144ca854300da 0x18449a406d808a 0x15c436b80788117)) (q (w 0x265203cc53b139a 0x2732049c0050126 0x2662b38571044a 0x200437c836701f5) (w 0xffa053c8530f2e 0x124407e85f50a7e 0x27a4194849d09f6 0x2de41c78389014e))) (q (q (w 0x1632058c2bd0dae 0x281c27d81f3070a 0x1e5c4f789e9076a 0x2ac32789af1cde) (w 0x265415e87551372 0x22a05dc973000a 0x26e4204860b09fe 0x159c2b88099139a)) (q (w 0x2c2045c005132a 0x4e449a8c490e7e 0x229c4c2810b02b2 0x25644e6806f00f2) (w 0x266002899512e6 0x22142a081b91bcd 0x2abc6ac82b9114e 0x265404580990193))))))) (q (q (q (q (q (q (w 0x24d204cc973000a 0x1bc02c88a716a2 0x265404c88c7139a 0xae423d40cf800a) (w 0x20045a9888501a3 0xff403089e9126a 0x15cc4b984090c16 0x229a070c005132a)) (q (w 0x26e46e28ed5011e 0x231c2b980cf01c2 0x23e00289950132 0x2e7c068830f1109) (w 0xff403087f3126a 0x26544b984090c16 0xcb405d4061800a 0xcb43aa80b08133))) (q (q (w 0x398c63f40b1857a 0x26e405dc4090c16 0x12cc6c08dad0426 0x7cc217888502ce) (w 0xe7c5e283210062 0x42c05889350272 0x1bc03c88a7130a 0x23c02d8959139a)) (q (w 0x25cc00289950116 0x1846e289b88163 0x25cc04580b1155e 0xf6419584ee8117) (w 0xff44f6867d0fde 0x25cc4ca89b90022 0xe146de81948023 0x31d41928375012e)))) (q (q (q (w 0x135c16880110d82 0x19c03988611582 0x261449a88850216 0x1b5c02c808d114e) (w 0x25644e6806f00f2 0x26542b9805b12e6 0x92449a4011800a 0x4407080991372)) (q (w 0x265404588c70ae6 0x28a2008c08f000a 0x13fc4538c49061a 0x15cc46380111ab2) (w 0x26542b889cd0ace 0x164469b4067800a 0x24a037c3a711ae 0x26540648073884e))) (q (q (w 0x1e60338011000a 0x7e442484c91451 0xcb415e8005132a 0x229c10388848117) (w 0x3b5425584c30c4e 0x193c6e28d2d0cca 0x15045a888a6811b 0x34444281b71bce)) (q (w 0x2344dc808b126a 0x265403c88c700e6 0x460338011000a 0x1b2033c4271455) (w 0x852008c0450022 0x231c09489350146 0x272c549811d0082 0x11ac0ac40418036))))) (q (q (q (q (w 0x1b612e8158808b 0xe140f0895f1371 0x24d45a9803d1002 0x231c0198129110a) (w 0x1044e6816d0472 0x4408e89cb009e 0xce002899512e6 0x594071868500e9)) (q (w 0x56412e807d09ae 0x15044c288a70216 0x221201ec52d0a76 0xc1c25982e3041e) (w 0x282c40389d90b3a 0x2174429885b0e86 0x27342b886d70df6 0x25cc15e8543155e))) (q (q (w 0xcc01e8005132a 0x112020c011023a 0x9dc4c2888500fa 0x273445385710232) (w 0x5d42a18aaf1b5a 0x24d41cf8321034e 0x2654008811d0082 0x2fa020c033000a)) (q (w 0xf8c0cd89c50112 0x282c4af82410796 0x180c3a789f313d2 0x200c400853f1732) (w 0x277c11a8b1d1016 0x12cc0db8b530b42 0x56402d807d110a 0x1b5c31e88a70216)))) (q (q (q (w 0x15cc08e89bf12b2 0x10240948009130a 0x30400289951372 0x144ca8129126a) (w 0xbc412e40458a86 0x1140f681850d82 0x231c09489350a86 0x26544b980330082)) (q (w 0xce008811d000a 0x2654020c01b1455 0x19ca022c427000a 0x28ac01e815901ca) (w 0x85435e809e809f 0x1c4252809d0556 0x13c4638129126a 0x1142a184d1038a))) (q (q (w 0x265401984270106 0xce008811d000a 0x102430581f90051 0xb0c4314029857a) (w 0x27143af89d901a6 0x13e094844d1286 0x102430580f318fd 0x23ba038c4b300ca)) (q (w 0x1e243eb883b10c6 0x1ce20284f3079e 0x84437c80db01d9 0x1d0c4f98a0b01b2) (w 0x10f43ea87cd0f96 0x1d636b82bd00e6 0xa645cf82c5009d 0x334317879d0536)))))) (q (q (q (q (q (w 0x168413b806500ea 0x1d62b880710966 0x72c1c780fd02e5 0x2e641918aed1642) (w 0x26fc4ac84870ca2 0x144ca8571057a 0x86203cc9b90dae 0x22635583fb098e)) (q (w 0x2240e1839907ed 0x23ba045c5b30d56 0x33441d87971416 0xaf420280730f12) (w 0x2b40b481a880e7 0x2240e1801307ee 0x231c08e805700f2 0x1cc08585990252))) (q (q (w 0x25644df85710dae 0x273414389850d56 0x24d4002899512e6 0xea046c9b90b66) (w 0x217406d86f90c56 0x1d0c50580d9173e 0x26bc06687970f3a 0x26fc4ac8073011a)) (q (w 0x26542b88973126a 0xee4e686d7000a 0xa46ea8389014d 0x1b5c2b882bd01e6) (w 0x2cb406d85448053 0x214c3d687431416 0x22a046c6fb10ba 0x26bc02580890296)))) (q (q (q (w 0x47430880790bf2 0x26e409488c70602 0xcb401486d700e6 0x42c4ac89bf0ae2) (w 0x26544b98287130a 0x40c01d404b800a 0x194c0258075110a 0x26fc4ac80571b5a)) (q (w 0x166401489b90602 0x121429f8531065a 0x229c08581590a5a 0x26140b689cb0a82) (w 0x4744b989cd050e 0x144ca8129118e 0x7d4243804e8053 0xe8c590824f0d8a))) (q (q (w 0x42c01483851446 0x14c429f8541114e 0xaf44df89590a5a 0x272c36b8571065a) (w 0x261409488c702da 0x26544b989cd050e 0x15c436b808d000a 0xcb44df8959139a)) (q (w 0x5b44e5812b0246 0x144ca8129118e 0x6b42b380708053 0x371444283431372) (w 0xe9c62282b91b02 0x4a44638029155e 0x144ca8973023a 0x10243058b1c8053))))) (q (q (q (q (w 0x12e25980ba8077 0x7cc10988851372 0x12141908dad0062 0x56402d839f178a) (w 0x94c14e404f8216 0x214c3bd86f9044e 0x7cc0428e63017a 0x182c02d83210092)) (q (w 0x93c00f81008093 0xe1478789d907ce 0x1e4c00a81cb0092 0x19245cc87510e5e) (w 0x15c4305894d0c8e 0x17c44240158dae 0x6541c2809713b2 0x31d415783750776))) (q (q (w 0x48409380151372 0x42c0ac804f118e 0x14ec2a08985114e 0x256429685310a7e) (w 0x64c4e68571137e 0xcc4b98029126a 0x144ca8011023a 0x7e3058e62802b)) (q (w 0x20d4127833b0e8d 0x192c63a84cf0a3a 0x7cc00f89b901fa 0x10fc1c284af0642) (w 0x27646cc83e31cd2 0x214c42d8a0b100e 0x64c36b80150df6 0x26fc4ac89cd0ae2)))) (q (q (q (w 0x144ca8973023a 0x440198029126a 0x26e4032804a802b 0x1c7c75888850ace) (w 0xe84068869303e6 0x540e08d1b0d7a 0x26544b98029126a 0xcc008811d000a)) (q (w 0x7e29d8a2a802b 0xa64ca84270081 0x48c06d800105c1 0x4b2000c2bd065a) (w 0x4442d38baf0332 0xf8c000850f130a 0x27a45058a7113b2 0x214c42c87ad0e86))) (q (q (w 0x1b5c00f86fb10ba 0x25644e68571008a 0x440028995137e 0x600a84270066) (w 0x1c09f850f0235 0xd0c51d80b9001a 0x311415c8d81054a 0x1e55783dd1ab2)) (q (w 0x61c27a81cb005d 0x1d0c3b089e905ce 0x2d2407887eb0fc2 0x229c033851b0992) (w 0x26e40db8ed510a2 0x22146c08c390caa 0xb3c38f871d1d62 0xe8406882bb0d26)))))))) (q (q (q (q (q (q (q (w 0x4a449a81c10d7a 0x1c46385730242 0x109c0008029003e 0x4408e8033002a) (w 0x16640028995137e 0x26c1a682168003 0x121c2c986c510a2 0x26fc4ac83851286)) (q (w 0x10e2003c195139a 0xb9420284ad0042 0x1f3c4e280630396 0x21940fa83e90e86) (w 0x2764590812310d2 0x14c429f800716f2 0x15c44df89590a5a 0xd641a986d7057a))) (q (q (w 0xd6c453810b066e 0x25cc1438985069e 0x27342cc8059118e 0x2002003c005132a) (w 0x15c42598e690466 0x1b8c2fa8d96801b 0x1e3c3b6800d0376 0x1cfc5bc89b9071e)) (q (w 0x1b5c2b88973137e 0x290c477400d939a 0x15c425980711cd2 0x8bc3d385e68023) (w 0x5b43d9805c802b 0x7e00289951526 0x39a429681a50079 0x229c08583370166)))) (q (q (q (w 0x219c403898506b6 0x150c1dd838513b2 0x272c2b88001069e 0x27344b98287003e) (w 0x62010c005132a 0xc5c44281f300fa 0x84463812916a6 0x21a443387ad100e)) (q (w 0x272c1dd838513b2 0xaf41438543003e 0x15c44b98001069e 0x860028995139a) (w 0x221403e806b00a1 0x201c4c28b530216 0x276446388670012 0xeec1c2839f1e1e))) (q (q (w 0x150c0c9835b114e 0x41a78021126a 0x26544e6857112e6 0x121c0084021800a) (w 0xc41a588850d8a 0x272c36b8bbb090a 0xa1c4c2810b02da 0x25c1a5402992e6)) (q (w 0x4444282b91a3a 0x20f4014800b090e 0x229c0068791023a 0xd4c1ac8007002a) (w 0x5b44e586d706b6 0x16414388c7130a 0x41a789bf065a 0x144ca89cd12e6))))) (q (q (q (q (w 0x4e402740078042 0x3c3c1dd400d92e6 0x1232008c2b9012e 0xa62b886e30726) (w 0x282c05f819b13b1 0x202c40080290e9e 0x19425981b716a6 0x344638011110a)) (q (w 0x6440ca815b010e 0x14c429f89850216 0x26fc4ac852d0a76 0xa636b857112e6) (w 0x16644ca800d0a31 0x1b8c2a6848c801b 0x66c05f402f8ae2 0x202c0178cf50e9e))) (q (q (w 0x6dc5a9803b1b2e 0x4444280650966 0x6440ca815b010e 0x231c00489850216) (w 0x1b5c2b88973001a 0xd641ad88a70052 0x1c49a819306a6 0x41a789cd0042)) (q (w 0x3602006c005132a 0xc841dd82b9016e 0x33d2017c39f0272 0x6dc01d8d970a9a) (w 0x1b5c2b880650966 0x1bdc31386668063 0x129c4ec886313e6 0x12e41dd80c7070a)))) (q (q (q (w 0xc444282b90022 0x244c2800b090e 0xa4006802f118e 0xd6c1a98359114e) (w 0x1c49a81930dae 0xd3c4e685710042 0x144ca89730002 0x26e409480e0800f)) (q (w 0xf7401b801f118e 0x2a4c4688c95126a 0x26544e5801b07ea 0x1c000834f000a) (w 0xd5432687b48013 0x159c2b988c7074e 0x221403889b88017 0x36686888d1b8a))) (q (q (w 0x102c27b81cf0e4d 0x205459f81af1886 0x22943d287ab157e 0xf044d783850626) (w 0x1844dc8dc50156 0x2c00688c70252 0x2d4449a8c49057a 0x241ad88a7040a)) (q (w 0x144ca8973000e 0x2122003c001069e 0x1a004cc19047e 0x374590400d808a) (w 0x641c2898503e6 0x150c04183bb0a1e 0x15c40008007069e 0x3436b8005132a)))))) (q (q (q (q (q (w 0x1d0c128401f857a 0x2bb43f584b101da 0x36742d38d5b172e 0x44430f81bb16c2) (w 0x143c4c284c90a76 0xd6c0038959032e 0xcb415e86d70ae2 0x543c7876d0f16)) (q (w 0x144ca89cd003e 0x341a989bf06b2 0x2a944f840158002 0xcb400a88c70722) (w 0x340028995003e 0x440654015939a 0x221403f84c30572 0x143c4c28111036e))) (q (q (w 0x5449a802f118e 0x26544df8959139a 0x229c003834f000a 0x46000800d06b6) (w 0x44c2c88cad135d 0x160472589b918e6 0xabc152864d02ce 0x34341aa83a700de)) (q (w 0x1c340028995137e 0x565a88935040a 0x5446381290011 0x143c4c284c90a76) (w 0x2d446248935057a 0x229c00882050016 0xd3c003800d06b6 0x144ca89bf0002)))) (q (q (q (w 0xc9c0a4820a8003 0x432003c6c1030a 0x2f14036400981fe 0x268a005c10b0272) (w 0x81402a400d8a1a 0x26bc06b802c8023 0x1d0c42082e70b7a 0x303c65d87eb0fc2)) (q (w 0x344c284c901e2 0x144ca89cd0dae 0x144c4e58935057a 0x99413688a7069e) (w 0x4541e1833f0706 0x44d18543078a 0x5400e8104802b 0x4542e7838304ca))) (q (q (w 0x150c1e283c3067e 0x261200ac0011346 0x5400680470022 0x44d18005132a) (w 0x56099825c8023 0x268c28680271309 0x4600883010002 0x25ca00ec387048d)) (q (w 0x44d185130022 0x36000800c8023 0xdac4538d5900a9 0x44d18011014a) (w 0x261400d8935057a 0x7e0028995001a 0x160c1d383dd007d 0x86c0bf8b988043))))) (q (q (q (q (w 0x1fac3fb881d0a6a 0x8840758b61022e 0x2ac4d781cd0c22 0x26fc4ac87551372) (w 0x25cc12187670036 0x268c0528935057a 0x344c284c90002 0x7c0088005132a)) (q (w 0x4a401088c6804f 0xdac4538027023a 0x24d415e8011014a 0x265400689850036) (w 0x7c00089a3000a 0x14341ce8984801b 0x440528005132a 0x2d4445380011346))) (q (q (w 0x44d18513001a 0x1b0401c4001804a 0x267405a898e800b 0xa2449c400d8002) (w 0x14c4cc40119252 0x30c49b401f8492 0x3e007897a8043 0x964be8035124d)) (q (w 0x2013c1dd0829 0x18344c640298d9a 0xb6000805312ce 0xb6016842714a5) (w 0xb44ce85131719 0x144c211402d8002 0x87c017c007027a 0x1401a8153093e)))) (q (q (q (w 0x141c4c740318d82 0xb60168031133a 0xe5a018c513043d 0xce000821f0a1a) (w 0x24aa01bcab50001 0x40198507156a 0x1b24000402d805a 0xa016c02d0067)) (q (w 0x540ef40398a1a 0x11f401dc185000e 0x401684f10072 0xe601c802c807b) (w 0xe42898c8d1279 0xb40018433007a 0x974034403d8002 0x134003894b0266))) (q (q (w 0x127c017403f830a 0x16dc23e8025000a 0x1dc26840258002 0x150c4408ca9003a) (w 0x3c48588bb0a26 0xe40ee8989004a 0xc21984f1007a 0x110a007c001005a)) (q (w 0x13c4001800f0a1a 0xee2001c001005a 0x13c401f89390156 0x143c01b84df0002) (w 0x3c00f8010801f 0x642007c001006e 0x13ec06f842d02f2 0x5640c0811d02a2))))))) (q (q (q (q (q (q (w 0x2d4c439807d0032 0x201c0488a231166 0x21944338c29162e 0xeec1c289d90d92) (w 0x3c2b8800109e2 0x24942a185d90006 0x394a008c10b006e 0x194c0bb85f916b6)) (q (w 0x224c0088c1d04de 0x462a1803709e2 0x44003801503d9 0x60400440118a86) (w 0x4dc03e801902b2 0x22cc43981ef0a86 0x214c36481e11852 0x4431e8ae104ee))) (q (q (w 0xc00785710002 0x3e28780370bb2 0x24dc0c2802b0d91 0x40d18037001e) (w 0xdc01d8928801f 0x1bea007c503001e 0x194472940118496 0x2fcc01a800503be)) (q (w 0x1b240c280c5030a 0x400781dd1272 0x1dc2404005806e 0x249c0c2800703be) (w 0x42003c037001e 0x4629d8a6113e6 0x10b41c280811249 0x277473489d9023a)))) (q (q (q (w 0x443f7880310c6 0xd2436b80290a76 0x3542b8800f006e 0x1b242ec8003000a) (w 0x1c0118001000e 0x560418208800f 0xf8c7458043154d 0x218c4ee8e691c8e)) (q (w 0xa400887ef1006 0x15c41a486d705fe 0x2f8c49380d50992 0xc0038427002a) (w 0x1401b800f0bb2 0x24a400a8518800b 0xc2cc86c7000a 0xdc000800f0bb2))) (q (q (w 0x1428480b4800b 0x42ec8003001e 0x401b810f000b 0x9741428012800f) (w 0x1c2c2a181e70556 0x40038033171a 0x1a007c50f000a 0x71c44140138a1e)) (q (w 0x228c0d382770012 0x1409c800b0e9a 0xc840ba8c1c802b 0x32fc1c280198776) (w 0x220c5a988011416 0x15c4002807d02aa 0x18f443b88ff046e 0x2e342a180151186))))) (q (q (q (q (w 0x4002896d0066 0x71c43c40158ae2 0x22640d382770012 0x2609c800b0e9a) (w 0x27cc0d080a90905 0x218c29f8531063a 0x32fc67a824f10d2 0x6dc00c83851e1e)) (q (w 0xb44071887902b6 0x97403e815509ae 0x2e242a1896f04ce 0x226408580050066) (w 0x15c400488b90c7a 0x2e0008015108e 0x564268819f1bf9 0x18f444c810b0016))) (q (q (w 0xcc5c680091172 0x1400a88470a86 0x87c28785710002 0x26009800f0a1a) (w 0x68c00482550d91 0x259a004c001000a 0x263c000800b908e 0x262878009000a)) (q (w 0x1400480951621 0xdc497400f8002 0x78c2d34013800a 0x16ac42987e10df6) (w 0x1b2417f84c9002b 0x15c40098037124e 0x1b5c37880090002 0x1e0038031001e)))) (q (q (q (w 0xcbc057816d0719 0x3c00383490042 0x19ca003c0090002 0x1b54455800f86b6) (w 0x41c26881e5038a 0x7ec0ef854302ea 0x6c10f808316d2 0x9c21a80ef0d92)) (q (w 0x2404a86c71312 0x4e0038001000a 0x10b42448c6111dd 0x27747348e8b0086) (w 0x443f7880310c6 0x3542b886c90052 0xc4bf88c503b6 0x1bc40048001000a))) (q (q (w 0x21ea001c0130dae 0x32b413b80a114be 0x35545b1889b0cfa 0x41c2408f0f03ca) (w 0xcc300897d00f6 0x259404181df02ea 0x211c2b885430012 0xc0098001000e)) (q (w 0x1b2429d80148023 0x42b880110992 0x4600180130dae 0x115400088470005) (w 0xe0008011043e 0xc008ccab0691 0x263a001c009000e 0x400180050016)))))) (q (q (q (w 0x2274078800e800f 0x41c0ba81c503ca 0x26342a181df09a2 0x1c04180330c02) (w 0x401b8929025e 0xc4c7800912f2 0x440104003800a 0x40048003006e)) (q (w 0x9a2003c5090007 0x1c281800d016a 0xc27880050002 0x237400185070066) (w 0x170002 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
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
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h76 h80 h81 h92 h96 h108 h116 h120 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R u1 Z6 1),(R u1 Z6 1)⟩,Z957,Z1762,Z2649⟩,⟨⟨Z186,Z3910,Z186,Z186⟩,(R u85 Z1156 85),(R u101 Z1938 101),(R u121 Z2932 121)⟩,⟨⟨Z491,Z4031,Z491,Z491⟩,Z1341,Z2222,(R Z3205 u128 128)⟩,⟨⟨Z683,Z4118,Z683,Z683⟩,Z1546,Z2411,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,Z1811,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1215 120),(R u101 Z1997 101),(R u121 Z2975 121)⟩,⟨⟨Z525,Z4051,Z525,Z525⟩,(R Z1388 u92 92),(R u101 Z2310 101),(R Z3261 u128 128)⟩,⟨⟨Z748,Z4136,Z748,Z748⟩,(R u96 Z1586 96),(R (R Z2458 u44 44) u64 64),Z3570⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3833,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R u108 Z1846 108),Z2797⟩,⟨⟨Z378,Z3973,Z378,Z378⟩,(R u57 Z1245 57),(R u120 Z2054 120),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z548 76),Z4082,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1478 85),Z2345,Z3337⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4157,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z2562 u58 58),Z3635⟩⟩,⟨⟨⟨Z154,Z3881,Z154,Z154⟩,(R u85 Z1105 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z447 65),Z4006,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1310 u58 58),Z2135,(R u57 Z3124 57)⟩,⟨⟨Z622,Z4101,Z622,Z622⟩,(R Z1524 u32 32),Z2378,Z3458⟩,⟨Z924,Z1727,Z2601,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,Z1773,Z2656⟩,⟨⟨Z259,Z3917,Z259,Z259⟩,(R u85 Z1166 85),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z497 76),Z4036,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1349,(R u108 (R u76 Z2258 76) 108),Z3209⟩,⟨⟨Z705,Z4123,Z705,Z705⟩,Z1566,Z2424,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1013,Z1821,Z2770⟩,⟨⟨Z309,Z3959,Z309,Z309⟩,(R u96 Z1219 96),Z2009,(R u121 Z2979 121)⟩,⟨⟨Z531,Z4055,Z531,Z531⟩,(R Z1392 u92 92),(R u101 Z2322 101),Z3318⟩,⟨⟨(R Z771 u80 80),Z4141,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1591,(R u108 Z2472 108),Z3577⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u108 Z1859 108),Z2824⟩,⟨⟨(R Z404 u80 80),Z3979,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1265 121),(R u57 Z2067 57),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z555,Z4086,Z555,Z555⟩,(R u85 Z1488 85),Z2361,Z3349⟩,⟨⟨Z896,Z4161,Z896,Z896⟩,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58),Z3651⟩⟩,⟨⟨⟨Z173,Z3886,Z173,Z173⟩,(R u85 Z1109 85),(R u37 Z1908 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z466,Z4017,Z466,Z466⟩,(R Z1314 u58 58),(R Z2142 u58 58),(R u121 Z3143 121)⟩,⟨⟨Z648,Z4105,Z648,Z648⟩,Z1532,Z2383,Z3467⟩,⟨Z928,Z1734,(R Z2615 u59 59),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,Z1785,Z2663⟩,⟨⟨(R Z270 u5 5),Z3944,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z501 76),Z4040,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1363 u59 59),(R u108 (R u76 Z2265 76) 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z720 u80 80),Z4127,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1572,Z2428,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,Z1830,(R Z2777 u56 56)⟩,⟨⟨Z334,Z3964,Z334,Z334⟩,(R u120 Z1224 120),Z2026,(R u121 Z3026 121)⟩,⟨⟨(R u76 Z539 76),Z4059,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1403,Z2332,Z3323⟩,⟨⟨Z776,Z4146,Z776,Z776⟩,Z1597,Z2511,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1277 121),(R u57 Z2080 57),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z564,Z4090,Z564,Z564⟩,Z1506,Z2370,Z3410⟩,⟨Z901,(R u101 (R u65 Z1692 65) 101),(R Z2590 u116 116),Z3656⟩⟩,⟨⟨⟨Z177,Z3901,Z177,Z177⟩,Z1128,(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨⟨Z478,Z4022,Z478,Z478⟩,Z1332,Z2170,Z3158⟩,⟨⟨Z657,Z4109,Z657,Z657⟩,(R u96 Z1538 96),Z2388,Z3488⟩,⟨(R Z934 u81 81),Z1752,(R Z2620 u59 59),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z983 u81 81),Z1799,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z288,Z3949,Z288,Z288⟩,Z1188,(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨Z505,Z4044,Z505,Z505⟩,Z1384,(R u108 Z2270 108),(R Z3237 u59 59)⟩,⟨⟨Z730,Z4132,Z730,Z730⟩,(R u96 Z1582 96),Z2435,Z3564⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,(R (R Z1039 u92 92) u116 116),(R Z1840 u44 44),(R u120 Z2793 120)⟩,⟨⟨(R Z349 u69 69),Z3969,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 (R u96 Z1228 96) 120),(R u120 Z2047 120),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z544 76),Z4064,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u21 Z1456 21),Z2340,Z3329⟩,⟨⟨Z792,Z4151,Z792,Z792⟩,(R u96 Z1634 96),Z2545,Z3610⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,(R u21 Z1085 21),(R u101 Z1895 101),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z437 65),Z3997,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1296,(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4097,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1518,Z2374,Z3420⟩,⟨Z920,Z1712,Z2594,Z3663⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3906,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨(R Z482 u12 12),Z4026,(R Z482 u12 12),(R Z482 u12 12)⟩,(R Z1337 u92 92),(R (R Z2194 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4114,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1542 96),Z2394,Z3505⟩,⟨Z945,Z1757,(R Z2643 u116 116),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,Z959,Z1765,Z2650⟩,⟨⟨(R u76 Z187 76),Z3911,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1157 85),(R u101 Z1939 101),(R u121 Z2933 121)⟩,⟨⟨Z492,Z4032,Z492,Z492⟩,Z1342,(R u108 (R u76 Z2253 76) 108),(R Z3206 u128 128)⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,Z1551,Z2418,Z3514⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1010,Z1813,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z300,Z3954,Z300,Z300⟩,(R u96 Z1216 96),(R u101 Z1998 101),(R u121 Z2976 121)⟩,⟨⟨Z528,Z4052,Z528,Z528⟩,(R Z1389 u92 92),(R u101 Z2311 101),(R Z3262 u128 128)⟩,⟨⟨Z749,Z4138,Z749,Z749⟩,(R u96 Z1587 96),(R Z2459 u64 64),Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3835,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u108 Z1849 108),Z2804⟩,⟨⟨(R Z400 u80 80),Z3974,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1248 57),(R u120 Z2056 120),(R u121 Z3041 121)⟩,⟨⟨Z550,Z4083,Z550,Z550⟩,(R u85 Z1481 85),Z2346,Z3339⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4158,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R Z2563 u58 58),Z3639⟩⟩,⟨⟨⟨Z157,Z3882,Z157,Z157⟩,(R u85 Z1106 85),Z1905,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,(R Z1311 u58 58),(R (R Z2138 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨⟨(R Z640 u5 5),Z4102,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u96 Z1527 96),Z2379,Z3460⟩,⟨Z925,Z1728,Z2604,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,Z1774,Z2657⟩,⟨⟨Z261,Z3940,Z261,Z261⟩,(R u85 Z1167 85),(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨⟨(R u76 Z498 76),Z4037,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1353,(R u108 (R u76 Z2259 76) 108),(R Z3210 u128 128)⟩,⟨⟨Z717,Z4124,Z717,Z717⟩,Z1569,Z2425,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1014,Z1822,Z2771⟩,⟨⟨(R Z323 u5 5),Z3960,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1221 120),Z2011,(R u121 Z2980 121)⟩,⟨⟨Z532,Z4056,Z532,Z532⟩,Z1393,Z2325,Z3319⟩,⟨⟨(R Z772 u80 80),Z4142,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1592,(R (R Z2485 u80 80) u128 128),Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R Z1867 u116 116),(R Z2829 u56 56)⟩,⟨⟨(R Z405 u80 80),Z3980,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1268 121),(R u57 Z2070 57),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z556,Z4087,Z556,Z556⟩,(R u85 Z1493 85),Z2362,Z3372⟩,⟨⟨Z897,Z4165,Z897,Z897⟩,(R u37 (R u1 Z1672 1) 37),Z2586,Z3652⟩⟩,⟨⟨⟨Z174,Z3896,Z174,Z174⟩,(R u85 Z1110 85),(R u37 Z1910 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z469,Z4018,Z469,Z469⟩,Z1319,(R (R Z2143 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z650,Z4106,Z650,Z650⟩,Z1533,Z2385,Z3470⟩,⟨Z929,Z1735,(R Z2616 u59 59),Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3775,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z980,Z1788,Z2667⟩,⟨⟨Z284,Z3945,Z284,Z284⟩,(R u85 Z1171 85),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨Z502,Z4041,Z502,Z502⟩,(R Z1364 u59 59),(R u108 (R u76 Z2267 76) 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z721 u80 80),Z4128,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1573,Z2429,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,Z1831,(R u120 Z2790 120)⟩,⟨⟨Z335,Z3965,Z335,Z335⟩,(R u96 Z1225 96),Z2029,(R u121 Z3027 121)⟩,⟨⟨(R u76 Z541 76),Z4060,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1409,Z2333,Z3325⟩,⟨⟨Z779,Z4147,Z779,Z779⟩,Z1598,(R u121 Z2516 121),Z3598⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z417 1),Z3990,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1280 121),(R u57 Z2083 57),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4092,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1507,Z2371,Z3412⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),(R Z2591 u116 116),Z3658⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3902,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1129,(R u37 Z1915 37),(R u57 Z2925 57)⟩,⟨⟨Z479,Z4023,Z479,Z479⟩,Z1333,Z2185,Z3166⟩,⟨⟨Z663,Z4111,Z663,Z663⟩,(R u96 Z1539 96),Z2389,Z3491⟩,⟨Z936,Z1753,Z2639,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z985 u81 81),Z1800,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z291,Z3950,Z291,Z291⟩,Z1194,(R u101 Z1988 101),(R u121 Z2945 121)⟩,⟨⟨Z510,Z4047,Z510,Z510⟩,Z1385,Z2276,(R Z3258 u128 128)⟩,⟨⟨Z741,Z4133,Z741,Z741⟩,(R u96 Z1583 96),Z2437,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1040 u92 92) u116 116),(R Z1842 u44 44),(R u120 Z2794 120)⟩,⟨⟨(R Z352 u69 69),Z3970,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1235,(R u120 Z2049 120),(R u121 Z3037 121)⟩,⟨⟨(R u76 Z545 76),Z4079,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u21 Z1461 21),Z2341,Z3331⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4152,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2547,Z3613⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,(R u21 Z1086 21),(R u101 Z1896 101),Z2849⟩,⟨⟨(R u65 Z440 65),Z3999,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1299,(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨⟨Z618,Z4098,Z618,Z618⟩,Z1519,Z2375,Z3424⟩,⟨Z921,Z1723,Z2595,Z3665⟩⟩,⟨⟨⟨Z183,Z3907,Z183,Z183⟩,(R u21 Z1142 21),(R u101 Z1935 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z486 76),Z4027,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1338 u92 92),(R (R Z2195 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z671,Z4115,Z671,Z671⟩,Z1543,Z2399,Z3508⟩,⟨Z946,Z1758,(R Z2644 u116 116),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3760,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z967,Z1770,Z2651⟩,⟨⟨Z190,Z3915,Z190,Z190⟩,(R u85 Z1158 85),(R u101 Z1940 101),(R u121 Z2934 121)⟩,⟨⟨Z495,Z4033,Z495,Z495⟩,Z1344,(R u108 Z2254 108),(R Z3207 u128 128)⟩,⟨⟨Z695,Z4121,Z695,Z695⟩,Z1553,Z2420,Z3515⟩⟩,⟨⟨⟨Z61,Z3789,Z61,Z61⟩,Z1011,Z1814,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z305,Z3956,Z305,Z305⟩,(R u120 (R u96 Z1217 96) 120),(R u101 Z1999 101),(R u121 Z2977 121)⟩,⟨⟨Z529,Z4053,Z529,Z529⟩,(R Z1390 u92 92),(R u101 Z2317 101),Z3263⟩,⟨⟨Z762,Z4139,Z762,Z762⟩,(R u96 Z1588 96),(R (R Z2460 u44 44) u64 64),Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3837,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u108 Z1853 108),Z2806⟩,⟨⟨(R Z401 u80 80),Z3976,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1251 57),Z2059,Z3050⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,(R u85 Z1482 85),Z2347,Z3341⟩,⟨⟨Z883,Z4159,Z883,Z883⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R Z2565 u58 58),Z3644⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,(R u85 Z1107 85),(R u37 Z1906 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z459,Z4013,Z459,Z459⟩,(R Z1312 u58 58),(R (R Z2140 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨Z645,Z4103,Z645,Z645⟩,(R u96 Z1529 96),Z2381,Z3463⟩,⟨Z926,Z1729,Z2607,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,Z1775,Z2661⟩,⟨⟨Z262,Z3941,Z262,Z262⟩,(R u85 Z1168 85),(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨⟨(R u76 Z499 76),Z4038,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1355,(R u108 (R u76 Z2262 76) 108),Z3211⟩,⟨⟨(R Z718 u80 80),Z4125,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1570,Z2426,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1015,Z1824,Z2773⟩,⟨⟨Z331,Z3961,Z331,Z331⟩,(R u96 Z1222 96),Z2016,(R u121 Z2981 121)⟩,⟨⟨(R Z533 u12 12),Z4057,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1396,Z2329,Z3321⟩,⟨⟨(R Z773 u80 80),Z4143,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1595,Z2488,Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 (R Z1888 u5 5) 37),(R Z2830 u56 56)⟩,⟨⟨Z406,Z3981,Z406,Z406⟩,(R u121 Z1271 121),(R u57 Z2074 57),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z557,Z4088,Z557,Z557⟩,Z1496,Z2365,Z3390⟩,⟨⟨Z898,Z4166,Z898,Z898⟩,(R u37 (R u1 Z1677 1) 37),(R Z2588 u116 116),Z3653⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3897,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z476,Z4020,Z476,Z476⟩,Z1320,(R u108 Z2154 108),(R u121 Z3150 121)⟩,⟨⟨Z651,Z4107,Z651,Z651⟩,Z1536,Z2386,Z3473⟩,⟨(R Z930 u81 81),Z1737,(R Z2618 u59 59),Z3716⟩⟩⟩,⟨⟨⟨⟨Z35,Z3776,Z35,Z35⟩,Z981,Z1791,(R Z2672 u56 56)⟩,⟨⟨Z285,Z3947,Z285,Z285⟩,Z1180,(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,(R Z1365 u59 59),(R u108 (R u76 Z2268 76) 108),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z723 u80 80),Z4130,(R Z723 u80 80),(R Z723 u80 80)⟩,(R Z1577 u32 32),Z2430,Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1036 u92 92),Z1837,(R u120 Z2791 120)⟩,⟨⟨Z343,Z3967,Z343,Z343⟩,(R u120 (R u96 Z1226 96) 120),(R u120 Z2043 120),(R u121 Z3028 121)⟩,⟨⟨(R u76 Z542 76),Z4062,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u21 Z1449 21),Z2335,Z3327⟩,⟨⟨Z781,Z4148,Z781,Z781⟩,Z1599,(R Z2537 u81 81),Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1081 21),(R u101 Z1892 101),(R u120 Z2840 120)⟩,⟨⟨Z429,Z3993,Z429,Z429⟩,Z1288,(R u121 Z2096 121),Z3105⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4093,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1510,Z2372,Z3415⟩,⟨Z904,(R u101 (R u65 Z1703 65) 101),Z2592,Z3660⟩⟩,⟨⟨⟨Z179,Z3904,Z179,Z179⟩,(R u21 Z1130 21),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨(R Z480 u12 12),Z4024,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1335 u92 92),(R (R Z2191 u44 44) u59 59),Z3167⟩,⟨⟨(R Z668 u69 69),Z4112,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1540 96),Z2390,Z3496⟩,⟨Z941,Z1754,(R Z2641 u116 116),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3783,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z988 u81 81),Z1801,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z293,Z3951,Z293,Z293⟩,(R (R Z1206 u32 32) u56 56),(R u101 Z1995 101),(R u121 Z2973 121)⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,Z1386,Z2299,(R Z3259 u128 128)⟩,⟨⟨Z743,Z4134,Z743,Z743⟩,(R u96 Z1584 96),(R (R Z2456 u44 44) u64 64),Z3568⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1041 u92 92) u116 116),(R Z1843 u44 44),(R u120 Z2795 120)⟩,⟨⟨Z353,Z3971,Z353,Z353⟩,(R u57 Z1239 57),(R u120 Z2051 120),(R u121 Z3038 121)⟩,⟨⟨(R u76 Z546 76),Z4080,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1470,Z2342,Z3333⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4153,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2548,Z3620⟩⟩,⟨⟨⟨Z148,Z3879,Z148,Z148⟩,(R u85 Z1103 85),(R u101 Z1898 101),Z2850⟩,⟨⟨(R u65 Z441 65),Z4001,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1300,Z2112,(R u57 Z3117 57)⟩,⟨⟨Z619,Z4099,Z619,Z619⟩,Z1520,Z2376,Z3427⟩,⟨Z922,Z1724,Z2598,Z3668⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3908,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1144 21),(R u101 Z1936 101),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z488 76),Z4028,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1339,(R u108 Z2200 108),(R Z3183 u58 58)⟩,⟨⟨Z677,Z4116,Z677,Z677⟩,Z1544,Z2401,Z3509⟩,⟨Z954,Z1760,(R Z2645 u116 116),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,Z1771,Z2655⟩,⟨⟨Z247,Z3916,Z247,Z247⟩,(R u85 Z1159 85),Z1958,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z496 76),Z4034,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1347,(R u108 (R u76 Z2256 76) 108),(R Z3208 u128 128)⟩,⟨⟨Z697,Z4122,Z697,Z697⟩,Z1565,Z2421,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3791,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1012,Z1818,Z2753⟩,⟨⟨Z308,Z3958,Z308,Z308⟩,(R u120 Z1218 120),(R u101 Z2000 101),(R u121 Z2978 121)⟩,⟨⟨Z530,Z4054,Z530,Z530⟩,(R Z1391 u92 92),(R u101 Z2320 101),Z3317⟩,⟨⟨Z767,Z4140,Z767,Z767⟩,(R u96 Z1589 96),(R (R Z2461 u44 44) u64 64),Z3575⟩⟩,⟨⟨⟨Z113,Z3840,Z113,Z113⟩,(R u85 Z1062 85),(R u108 Z1855 108),Z2823⟩,⟨⟨(R Z403 u80 80),Z3978,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1256,Z2064,Z3052⟩,⟨⟨Z554,Z4085,Z554,Z554⟩,(R u85 Z1487 85),Z2348,Z3345⟩,⟨⟨Z894,Z4160,Z894,Z894⟩,Z1659,(R Z2566 u58 58),Z3645⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3885,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1108 85),(R u37 Z1907 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z465,Z4015,Z465,Z465⟩,(R Z1313 u58 58),(R (R Z2141 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z647,Z4104,Z647,Z647⟩,(R u96 Z1530 96),Z2382,Z3465⟩,⟨Z927,Z1732,Z2613,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,Z1782,Z2662⟩,⟨⟨Z264,Z3943,Z264,Z264⟩,(R u85 Z1169 85),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z500 76),Z4039,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1358,(R u108 (R u76 Z2264 76) 108),Z3231⟩,⟨⟨(R Z719 u80 80),Z4126,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1571,Z2427,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3814,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1018,Z1828,(R Z2776 u56 56)⟩,⟨⟨Z332,Z3963,Z332,Z332⟩,(R u120 (R u96 Z1223 96) 120),Z2022,(R u121 Z2982 121)⟩,⟨⟨(R Z534 u12 12),Z4058,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1398,Z2330,Z3322⟩,⟨⟨(R Z775 u80 80),Z4145,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1596,(R u57 Z2490 57),Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u101 Z1889 101),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z408 1),Z3983,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1274 121),(R u57 Z2076 57),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z558,Z4089,Z558,Z558⟩,Z1500,Z2367,Z3399⟩,⟨⟨Z899,Z4167,Z899,Z899⟩,(R u37 (R u1 Z1678 1) 37),(R Z2589 u116 116),Z3654⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3900,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1112 85),(R u37 Z1912 37),(R u57 Z2923 57)⟩,⟨⟨Z477,Z4021,Z477,Z477⟩,Z1331,Z2168,Z3155⟩,⟨⟨Z656,Z4108,Z656,Z656⟩,(R u96 Z1537 96),Z2387,Z3475⟩,⟨(R Z932 u81 81),Z1750,(R Z2619 u59 59),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,Z1797,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z287,Z3948,Z287,Z287⟩,Z1182,(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨⟨Z504,Z4043,Z504,Z504⟩,(R Z1367 u59 59),(R u108 (R u76 Z2269 76) 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z724,Z4131,Z724,Z724⟩,(R u96 Z1580 96),Z2432,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1037 u92 92) u116 116),(R Z1839 u44 44),(R u120 Z2792 120)⟩,⟨⟨Z344,Z3968,Z344,Z344⟩,(R u120 Z1227 120),(R u120 Z2045 120),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z543 76),Z4063,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u21 Z1452 21),Z2336,Z3328⟩,⟨⟨Z786,Z4149,Z786,Z786⟩,Z1605,Z2541,Z3604⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R u101 Z1894 101),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z434 65),Z3995,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1294,(R u121 Z2100 121),(R u57 Z3106 57)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4094,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1517,Z2373,Z3417⟩,⟨Z906,(R u101 (R u65 Z1704 65) 101),(R Z2593 u116 116),Z3661⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3905,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1131 21),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨(R Z481 u12 12),Z4025,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1336 u92 92),(R (R Z2193 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4113,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1541 96),Z2392,Z3501⟩,⟨Z944,Z1755,(R Z2642 u116 116),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,Z1808,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3952,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1213 96),(R u101 Z1996 101),(R u121 Z2974 121)⟩,⟨⟨Z524,Z4049,Z524,Z524⟩,Z1387,(R u101 Z2304 101),(R Z3260 u128 128)⟩,⟨⟨Z747,Z4135,Z747,Z747⟩,(R u96 Z1585 96),(R Z2457 u44 44),Z3569⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1045 21),(R Z1844 u44 44),Z2796⟩,⟨⟨Z375,Z3972,Z375,Z375⟩,(R u57 Z1242 57),(R u120 Z2053 120),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z547 76),Z4081,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1475 85),Z2343,Z3335⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4156,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2553,Z3632⟩⟩,⟨⟨⟨Z151,Z3880,Z151,Z151⟩,(R u85 Z1104 85),(R u101 Z1901 101),Z2858⟩,⟨⟨(R u65 Z443 65),Z4003,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,Z2117,(R u57 Z3118 57)⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,(R Z1521 u32 32),Z2377,Z3449⟩,⟨Z923,Z1726,Z2600,Z3670⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3909,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1145 21),(R u101 Z1937 101),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z489 76),Z4029,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1340 u92 92),(R u108 Z2201 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z678,Z4117,Z678,Z678⟩,Z1545,Z2402,Z3510⟩,⟨Z956,Z1761,Z2646,Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
