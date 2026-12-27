import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227987) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 4228309023) (lf 66527500755045)) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (lf 15906250925) (lf 12027664488512300269574) (lf 13577312605488510992432)) (node (node (lf 47832446984211) (lf 12080021539) (lf 47832446984211) (lf 47832446984211)) (lf 1466419) (lf 62128917192721) (lf 1135045110511911098)) (node (node (lf 8191210140077751713934) (lf 12885450816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1531963) (lf 6510338139) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 11806208975238779502624) (lf 1958123)) (node (node (lf 96217938911367) (lf 9663963152) (lf 96217938911367) (lf 96217938911367)) (lf 7449600047) (lf 745549) (lf 958563)) (node (node (lf 172041) (lf 15436374118) (lf 172041) (lf 172041)) (lf 33538661720085) (lf 16174948497) (lf 210014909087838)) (node (node (lf 88521357631633) (lf 15302418532) (lf 88521357631633) (lf 88521357631633)) (lf 68723570860085) (lf 1843297) (lf 3244331))) (node (node (node (lf 2617368583) (lf 3457383) (lf 2617368583) (lf 2617368583)) (lf 101716168319113) (lf 106115288670369) (lf 132507057823917)) (node (node (lf 1543675923) (lf 10940022812) (lf 1543675923) (lf 1543675923)) (lf 35737416622097) (lf 7315628109) (lf 2056371)) (node (node (lf 981886983818403986) (lf 125355600674856) (lf 981886983818403986) (lf 981886983818403986)) (lf 846776247694688404) (lf 6376054867) (lf 1157563658807279808)) (node (node (lf 1351843) (lf 16107044950) (lf 1351843) (lf 1351843)) (lf 106115557187741) (lf 6913040483) (lf 3408183))) (node (node (node (lf 1140924423) (lf 3539313) (lf 1140924423) (lf 1140924423)) (lf 1532079) (lf 1728707) (lf 7584210991)) (node (node (lf 99516339626131) (lf 10940039198) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783057) (lf 7449862223) (lf 141303956299961)) (node (node (lf 846764701413228684) (lf 15772057652) (lf 846764701413228684) (lf 846764701413228684)) (lf 9076653869361651826838) (lf 14967070931) (lf 3457297)) (node (node (lf 125905692598437) (lf 15772467302) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697948) (lf 129757741613220) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 106115691405471) (lf 66527500754985)) (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 15503777927) (lf 141303419363565)) (node (node (lf 100615985488007) (lf 12885426211) (lf 100615985488007) (lf 100615985488007)) (lf 3959873587) (lf 15101206735) (lf 14020088513050675347516)) (node (node (lf 2214846481) (lf 125357211287616) (lf 2214846481) (lf 2214846481)) (lf 12819341499) (lf 6376087639) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 1441187619047604256) (lf 68727060930661)) (node (node (lf 927828394321764486) (lf 100065222246416) (lf 927828394321764486) (lf 927828394321764486)) (lf 12819243183) (lf 1794253) (lf 1007699)) (node (node (lf 17044376608787) (lf 16107462768) (lf 17044376608787) (lf 17044376608787)) (lf 11363716796102272647188) (lf 6107619411) (lf 1720442135247568958)) (node (node (lf 123705863954577) (lf 1925187) (lf 123705863954577) (lf 123705863954577)) (lf 68723839311925) (lf 6510321697) (lf 3391789))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (lf 792726454291169416) (lf 9445602264933595545776) (lf 139104127590573)) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 15906480325) (lf 1126035161941164210)) (node (node (lf 51131384602653) (lf 131952670539816) (lf 51131384602653) (lf 51131384602653)) (lf 1396149973036711974) (lf 5839052823) (lf 3227907)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 1876069) (lf 3522871))) (node (node (node (lf 2751602697) (lf 3473779) (lf 2751602697) (lf 2751602697)) (lf 1053944579064430754) (lf 1679557) (lf 132507192058063)) (node (node (lf 10537312389) (lf 105563719991326) (lf 10537312389) (lf 10537312389)) (lf 97318390276241) (lf 16040730831) (lf 16712122552)) (node (node (lf 52229017165847) (lf 105565330604086) (lf 52229017165847) (lf 52229017165847)) (lf 136901614297269) (lf 1126021967331868826) (lf 3408153)) (node (node (lf 99517413499013) (lf 16107044971) (lf 99517413499013) (lf 99517413499013)) (lf 35738356244535) (lf 13208364209916567371814) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3227993) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 105015911309471) (lf 66528037642281)) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 13356277897) (lf 141303419347153)) (node (node (lf 100066162565254) (lf 1597603) (lf 100066162565254) (lf 100066162565254)) (lf 12550840499) (lf 123709085573265) (lf 141304224768189)) (node (node (lf 2214830097) (lf 131954281152576) (lf 2214830097) (lf 2214830097)) (lf 12550824091) (lf 6376054815) (lf 3375401))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929636) (lf 141300197744829) (lf 68727060930605)) (node (node (lf 82209907429036952849055752) (lf 9664380944) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452263) (lf 1925339) (lf 679987)) (node (node (lf 10404369013426366930962) (lf 16912769148) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103915996995733) (lf 1794259) (lf 141304224686305)) (node (node (lf 123708011454609) (lf 16644595832) (lf 123708011454609) (lf 123708011454609)) (lf 33538661785629) (lf 141302345375905) (lf 3227955))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (lf 385069) (lf 9445602263833815416992) (lf 8855504637150434525356)) (node (node (lf 14161240211) (lf 123155772080156) (lf 14161240211) (lf 14161240211)) (lf 62126769446953) (lf 1695823) (lf 8389566565)) (node (node (lf 85837127663781805736280084) (lf 105565196386356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11437260579116744491030) (lf 991319) (lf 3326211)) (node (node (lf 55528894308389) (lf 136354475212896) (lf 55528894308389) (lf 55528894308389)) (lf 106115557073053) (lf 107598678076773038304280612) (lf 3309887))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 1613957) (lf 1080995317913796814)) (node (node (lf 1237015) (lf 125354929586206) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 13893165199) (lf 8389615707)) (node (node (lf 122606352326811) (lf 123157516910646) (lf 122606352326811) (lf 122606352326811)) (lf 106115288703145) (lf 68725987057693) (lf 3522841)) (node (node (lf 8412490009117514285188) (lf 16912449643) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356211743) (lf 127008828350631) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3195229) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360903) (lf 860289795624386718) (lf 909419)) (node (node (lf 96216999387271) (lf 3506559) (lf 96216999387271) (lf 96216999387271)) (lf 4228243495) (lf 13289160840) (lf 1085498367919390896)) (node (node (lf 270359) (lf 15033720928) (lf 270359) (lf 270359)) (lf 12550824083) (lf 132506252353741) (lf 140754468946108)) (node (node (lf 53330676293661) (lf 1597526) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 123710025097375) (lf 3506473))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (lf 101716168335525) (lf 106115557171377) (lf 110016824881924623630434348)) (node (node (lf 7674638256168252850316) (lf 131951059927056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 6241787981) (lf 2023635)) (node (node (lf 120407194837147) (lf 11274838056) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 1720468) (lf 141303956250817)) (node (node (lf 303139) (lf 15301640278) (lf 303139) (lf 303139)) (lf 95507501207548606221221916) (lf 1153045214564843680) (lf 3473717))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 680003) (lf 7584211047)) (node (node (lf 3556941843) (lf 131951865233436) (lf 3556941843) (lf 3556941843)) (lf 91882494649641645491191824) (lf 5436465167) (lf 16712130743)) (node (node (lf 103914654638229) (lf 123157382692916) (lf 103914654638229) (lf 103914654638229)) (lf 7010591510958326464662) (lf 6376104027) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 15772450916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971885) (lf 129757741859012) (lf 3473729))) (node (node (node (lf 756683911430455428) (lf 3473785) (lf 756683911430455428) (lf 756683911430455428)) (lf 90673421238059478307602444) (lf 1630279) (lf 62129856946281)) (node (node (lf 5838725143) (lf 136350046027806) (lf 5838725143) (lf 5838725143)) (lf 8855301943827497320616) (lf 1712209) (lf 8255135803)) (node (node (lf 8191075032088930599054) (lf 15772074038) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 864792845495992488) (lf 12839492374438441861148) (lf 3490077)) (node (node (lf 30239724216359) (lf 138555109113976) (lf 30239724216359) (lf 30239724216359)) (lf 4362592287) (lf 1108012517094375590) (lf 3293515))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 4228243487) (lf 57731273498665)) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 12027736546106338197510) (lf 13577312605488510795824)) (node (node (lf 47832447049751) (lf 12080930868) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 12396716473473078771788) (lf 2072701)) (node (node (lf 1318945) (lf 13087801408) (lf 1318945) (lf 1318945)) (lf 4228358203) (lf 6510338135) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3244383) (lf 4630683653) (lf 4630683653)) (lf 8486285992611741450374) (lf 1441187619047702576) (lf 1925347)) (node (node (lf 113810124955783) (lf 10939924496) (lf 113810124955783) (lf 113810124955783)) (lf 7449468943) (lf 745551) (lf 958547)) (node (node (lf 270345) (lf 1335403) (lf 270345) (lf 270345)) (lf 11363464594523139899412) (lf 132506252353681) (lf 210014909087806)) (node (node (lf 106113677910173) (lf 15435874371) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860061) (lf 6510338141) (lf 3260715))) (node (node (node (lf 2617434119) (lf 3506535) (lf 2617434119) (lf 2617434119)) (lf 101716705222793) (lf 141300197695665) (lf 139104396091597)) (node (node (lf 5570207763) (lf 92369446043676) (lf 5570207763) (lf 5570207763)) (lf 62126769446959) (lf 14027432133) (lf 1859795)) (node (node (lf 981886983952621714) (lf 126455112319016) (lf 981886983952621714) (lf 981886983952621714)) (lf 846777897163456660) (lf 5839151175) (lf 3162371)) (node (node (lf 1368227) (lf 16643981398) (lf 1368227) (lf 1368227)) (lf 139101174472891) (lf 106993846205060452603936802) (lf 3424567))) (node (node (node (lf 2751537159) (lf 3359091) (lf 2751537159) (lf 2751537159)) (lf 1925295) (lf 1859779) (lf 7449927759)) (node (node (lf 10537312403) (lf 92369580261406) (lf 10537312403) (lf 10537312403)) (lf 132504104607919) (lf 7449731087) (lf 17181909238)) (node (node (lf 846763051944411276) (lf 131953475846196) (lf 846763051944411276) (lf 846763051944411276)) (lf 9076653868811560468630) (lf 16846151899) (lf 3522833)) (node (node (lf 99517145063557) (lf 131956831289446) (lf 99517145063557) (lf 99517145063557)) (lf 9298023808194401632412) (lf 1892455) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (lf 88859811120685952352403462) (lf 106115691372719) (lf 66528037642341)) (node (node (lf 774704907479523460) (lf 3506557) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906349229) (lf 127007486173319) (lf 132507192107217)) (node (node (lf 86871553228934) (lf 12886237248) (lf 86871553228934) (lf 86871553228934)) (lf 3691405331) (lf 16174948559) (lf 14020088513050675216444)) (node (node (lf 4362346527) (lf 126456722931776) (lf 4362346527) (lf 4362346527)) (lf 12685107355) (lf 52232909938719) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 1441187618913386528) (lf 62129722662989)) (node (node (lf 1187857) (lf 105562780467216) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 1925325) (lf 1007667)) (node (node (lf 32437673631771) (lf 16643981347) (lf 32437673631771) (lf 32437673631771)) (lf 11363716799950764670996) (lf 5839151123) (lf 141304224751857)) (node (node (lf 123708011454623) (lf 16107044931) (lf 123708011454623) (lf 123708011454623)) (lf 35738221912093) (lf 12986944728738600452128) (lf 3457327))) (node (node (node (lf 10134560903) (lf 3260777) (lf 10134560903) (lf 10134560903)) (lf 828755251310133384) (lf 9445602264933595545760) (lf 139104127393965)) (node (node (lf 12013707411) (lf 10469531676) (lf 12013707411) (lf 12013707411)) (lf 35737416605713) (lf 13758931085) (lf 8389599349)) (node (node (lf 51129237020685) (lf 136350717116456) (lf 51129237020685) (lf 51129237020685)) (lf 1396149973036711958) (lf 52232641470535) (lf 3252619)) (node (node (lf 29140078370853) (lf 15033262176) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 59930430972003) (lf 3178813))) (node (node (node (lf 92918464454791) (lf 3506547) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 15369609413) (lf 132507192058031)) (node (node (lf 12147990677) (lf 10603749406) (lf 12147990677) (lf 12147990677)) (lf 132503030833321) (lf 14027448463) (lf 17181909176)) (node (node (lf 86441664234464075638292494) (lf 12214362166) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115288719529) (lf 68725987057755) (lf 3424537)) (node (node (lf 125906229502117) (lf 16108052592) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244511) (lf 13208337187768711561254) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 105015642808479) (lf 13282160193960349040680)) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (lf 3288719399) (lf 13960265924) (lf 141303419347121)) (node (node (lf 1543675913) (lf 704547) (lf 1543675913) (lf 1543675913)) (lf 12148170899) (lf 15101206733) (lf 141304224653501)) (node (node (lf 4362346525) (lf 136352327729216) (lf 4362346525) (lf 4362346525)) (lf 16845856923) (lf 6375989279) (lf 3408169))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (lf 10920940888539839889416) (lf 106115691389105) (lf 68726792429645)) (node (node (lf 6493974569610265067656) (lf 123154966773776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 1053962173398220994) (lf 13651140117477859147826)) (node (node (lf 10404369013426501148690) (lf 98967321215016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916265447589) (lf 1728659) (lf 141304224686273)) (node (node (lf 864779649745649808) (lf 16912449603) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723570810925) (lf 140752589668560) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (lf 483373) (lf 1597507) (lf 9298240007368015970476)) (node (node (lf 7748434236364146507923) (lf 125354795368476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695639569) (lf 5436465223) (lf 8389566517)) (node (node (lf 85837127663781805736230924) (lf 12080144436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 101717107859607) (lf 991329) (lf 3350935)) (node (node (lf 55528088969221) (lf 138553498501216) (lf 55528088969221) (lf 55528088969221)) (lf 139101174472877) (lf 107598678058756990325784612) (lf 3375425))) (node (node (node (lf 9731907717) (lf 3408249) (lf 9731907717) (lf 9731907717)) (lf 4094009381) (lf 15369543813) (lf 1080995317913600174)) (node (node (lf 3691175955) (lf 126454441230366) (lf 3691175955) (lf 3691175955)) (lf 132504104607913) (lf 16040845519) (lf 8389615675)) (node (node (lf 122606352326807) (lf 125356540198966) (lf 122606352326807) (lf 122606352326807)) (lf 136902151184565) (lf 68725718491165) (lf 3244315)) (node (node (lf 8412526037914533249156) (lf 16913358972) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362592311) (lf 1108016365720846534) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 1581121) (lf 876643)) (node (node (lf 113809185431687) (lf 3539327) (lf 113809185431687) (lf 113809185431687)) (lf 3154436111) (lf 13960265864) (lf 1153054011731607728)) (node (node (lf 188425) (lf 15301640227) (lf 188425) (lf 188425)) (lf 6863008549520194945170) (lf 123709085556881) (lf 139105000063164)) (node (node (lf 4362346513) (lf 15033172035) (lf 4362346513) (lf 4362346513)) (lf 35738222026781) (lf 123160269373598) (lf 3522857))) (node (node (node (lf 1006706695) (lf 3359079) (lf 1006706695) (lf 1006706695)) (lf 101716705222823) (lf 106115557171361) (lf 110016824868412175078228012)) (node (node (lf 7674638256168252850312) (lf 136349106503696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 7315529805) (lf 2023603)) (node (node (lf 102815008776339) (lf 13087604776) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 14094467220) (lf 141303956119745)) (node (node (lf 319523) (lf 15435874390) (lf 319523) (lf 319523)) (lf 95509714830349899919622172) (lf 1153045214564843680) (lf 3506485))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 811075) (lf 62129856897103)) (node (node (lf 1946329093) (lf 136349911810076) (lf 1946329093) (lf 1946329093)) (lf 106114751783081) (lf 6375989319) (lf 16577781943)) (node (node (lf 6936696433977169445004) (lf 125356405981236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9076653869361651925158) (lf 6241869907) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 131956697071716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971869) (lf 129757741858980) (lf 3506497))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (lf 11879686309) (lf 56630687948871) (lf 62129856946225)) (node (node (lf 3691175943) (lf 138549069316126) (lf 3691175943) (lf 3691175943)) (lf 8855234388183685070992) (lf 62128917192783) (lf 16980599003)) (node (node (lf 8191210140627843104918) (lf 131953610063926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116998273120780468) (lf 12839492372788972978204) (lf 3359007)) (node (lf 56628003282983) (lf 4228341815) (lf 1108016365720617126) (lf 3342667))))) (node (node (node (node (node (lf 548883) (lf 3342675) (lf 548883) (lf 548883)) (lf 56628540137479) (lf 96111964126363120197550110) (lf 66528037642343)) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 15503843527) (lf 13577312605488242360368)) (node (node (lf 84023517546408279781031942) (lf 12214255651) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959857203) (lf 12396644407632502292496) (lf 68726792364093)) (node (node (lf 2214846493) (lf 12885606464) (lf 2214846493) (lf 2214846493)) (lf 4094124083) (lf 6510338127) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (lf 8486322024707295297670) (lf 1441187619047702560) (lf 2056427)) (node (node (lf 113811198697607) (lf 92368640737296) (lf 113811198697607) (lf 113811198697607)) (lf 91277957943850287122137102) (lf 12175328519692063703106) (lf 958515)) (node (node (lf 1261025489326342152) (lf 1925283) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 11363716799950764785700) (lf 8855446076609906966672) (lf 210014908956734)) (node (node (lf 123705863954589) (lf 15436636262) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977645) (lf 53332690051153) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3539303) (lf 4764917767) (lf 4764917767)) (lf 6789194545579406164104) (lf 141300197695649) (lf 139104396091565)) (node (node (lf 3422773267) (lf 98966515908636) (lf 3422773267) (lf 3422773267)) (lf 35737416605737) (lf 15906513101) (lf 1859763)) (node (node (lf 1286173) (lf 11275165736) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 6376054855) (lf 3187075)) (node (node (lf 1466531) (lf 16912449622) (lf 1466531) (lf 1466531)) (lf 103916399665309) (lf 15504023779) (lf 3473719))) (node (node (node (lf 1140924421) (lf 3391859) (lf 1140924421) (lf 1140924421)) (lf 1532067) (lf 1613893) (lf 7449927727)) (node (node (lf 12147925139) (lf 98966650126366) (lf 12147925139) (lf 12147925139)) (lf 132503030849681) (lf 14027448519) (lf 140754200477880)) (node (node (lf 846764701413179532) (lf 136351522422836) (lf 846764701413179532) (lf 846764701413179532)) (lf 106115288719541) (lf 14967070875) (lf 3293463)) (node (node (lf 125906229469349) (lf 136354877866086) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 57731273252903) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 106115691372703) (lf 62129454227497)) (node (node (lf 918820095555379332) (lf 3539325) (lf 918820095555379332) (lf 918820095555379332)) (lf 15906218125) (lf 1035941177349128326) (lf 141303419363537)) (node (node (lf 100066162565266) (lf 548899) (lf 100066162565266) (lf 100066162565266)) (lf 92484965266054652776169490) (lf 14027448465) (lf 114852565098911132447113276)) (node (node (lf 35736342749201) (lf 12885778496) (lf 35736342749201) (lf 35736342749201)) (lf 16845873339) (lf 6376087583) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 106115691421873) (lf 62129722662957)) (node (node (lf 26939175854089) (lf 9664225296) (lf 26939175854089) (lf 26939175854089)) (lf 12819226791) (lf 1794255) (lf 811091)) (node (node (lf 50029859676187) (lf 16644333688) (lf 50029859676187) (lf 50029859676187)) (lf 101716973740181) (lf 6107586579) (lf 141304224751841)) (node (node (lf 123705863938193) (lf 16107724912) (lf 123705863938193) (lf 123705863938193)) (lf 68723839311917) (lf 141302345490641) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (lf 828759099802173576) (lf 9445602264933595480224) (lf 9298240007368016167116)) (node (node (lf 10403111059) (lf 13087506460) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 15906480269) (lf 8121131109)) (node (node (lf 51131384569869) (lf 138549740404776) (lf 51131384569869) (lf 51131384569869)) (lf 1396146124410372118) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 55528357437477) (lf 15772418144) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 59930430971941) (lf 3277117))) (node (node (node (lf 9731907719) (lf 3539315) (lf 9731907719) (lf 9731907719)) (lf 3288703013) (lf 13758931077) (lf 132507191861423)) (node (node (lf 12147925125) (lf 10603905054) (lf 12147925125) (lf 12147925125)) (lf 106114751766673) (lf 14966972615) (lf 2056315)) (node (node (lf 86441664369572614550798358) (lf 13087719478) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184567) (lf 68725718605853) (lf 3473689)) (node (node (lf 125906229436549) (lf 16643981419) (lf 125906229436549) (lf 125906229436549)) (lf 4362592315) (lf 13208364209916567142438) (lf 3293511)))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 864796144299327662) (lf 1925227)) (node (node (lf 9961593105863934074886) (lf 3441023) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228259887) (lf 114362498449544) (lf 1153054011731837136)) (node (node (lf 188437) (lf 1335382) (lf 188437) (lf 188437)) (lf 12550856883) (lf 16174948557) (lf 140754468946156)) (node (node (lf 6509830173) (lf 138551351017536) (lf 6509830173) (lf 6509830173)) (lf 9224227824150620029082) (lf 105784551419033653416149022) (lf 3424553))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929608) (lf 141300197744825) (lf 68726792429613)) (node (node (lf 7674566190327676371080) (lf 125353990062096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 1679437) (lf 2056439)) (node (node (lf 87421711769747) (lf 100066832859176) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447573) (lf 14698569875) (lf 141304224555201)) (node (node (lf 1008911880453079196) (lf 16913031292) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570810909) (lf 123709957996704) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3342703) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 565315) (lf 9298226494919463764140)) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 6376005711) (lf 7852564533)) (node (node (lf 86322065875085) (lf 13087703092) (lf 86322065875085) (lf 86322065875085)) (lf 135802102669463) (lf 189124053827670) (lf 3416479)) (node (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472861) (lf 107598678076773038304034852) (lf 3408193))) (node (node (node (lf 11342520453) (lf 3424633) (lf 11342520453) (lf 11342520453)) (lf 7315234853) (lf 15369609413) (lf 1076488969238724782)) (node (node (lf 5838659603) (lf 10604077086) (lf 5838659603) (lf 5838659603)) (lf 132503030800529) (lf 14966972559) (lf 1007707)) (node (node (lf 105014032031887) (lf 126456051843126) (lf 105014032031887) (lf 105014032031887)) (lf 136901614280873) (lf 12839492374438441861196) (lf 3277083)) (node (node (lf 8412526040113556504708) (lf 136355548954736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356146207) (lf 1108016365720846502) (lf 3244363)))) (node (node (node (node (lf 1409359877) (lf 3293533) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 35738356260913) (lf 1007723)) (node (node (lf 96217938927759) (lf 85771570872336) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 13960249480) (lf 1153054011597390000)) (node (node (lf 2214764553) (lf 15302156388) (lf 2214764553) (lf 2214764553)) (lf 1482805) (lf 16175079633) (lf 140754468831420)) (node (node (lf 6510092321) (lf 15033983072) (lf 6510092321) (lf 6510092321)) (lf 68723839311931) (lf 123160269275294) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3408231) (lf 2617319431) (lf 2617319431)) (lf 101716168335497) (lf 106115557105825) (lf 139104396091621)) (node (node (lf 7674638256168252833928) (lf 138548129792016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 6241755205) (lf 2056419)) (node (node (lf 120409073901723) (lf 11274993704) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571348) (lf 14094467220) (lf 141303419248833)) (node (node (lf 417827) (lf 876630) (lf 417827) (lf 417827)) (lf 95509714816837451367415836) (lf 140752589553824) (lf 3522869))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 1614019) (lf 62129856897071)) (node (node (lf 3557007381) (lf 138548935098396) (lf 3557007381) (lf 3557007381)) (lf 97318524493969) (lf 7449731143) (lf 2039929)) (node (node (lf 720662262378037388) (lf 126455917625396) (lf 720662262378037388) (lf 720662262378037388)) (lf 9076653869361651925142) (lf 6376087635) (lf 3383707)) (node (node (lf 99517413531813) (lf 136354743648356) (lf 99517413531813) (lf 99517413531813)) (lf 139100905906333) (lf 125909249589412) (lf 3522881))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (lf 12685025453) (lf 47834057990151) (lf 62129722695729)) (node (node (lf 5838659591) (lf 11274616867) (lf 5838659591) (lf 5838659591)) (lf 8855301943827497287824) (lf 62128917192781) (lf 16980598971)) (node (node (lf 8191210140627843104910) (lf 136351656640566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1116998273120780456) (lf 12839492374438441746460) (lf 3408159)) (node (lf 30239321546759) (lf 4228341791) (lf 9076870067985174806694) (lf 3211601))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 106115691405495) (lf 62129454243881)) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 13893165191) (lf 13577312604388730732592)) (node (node (lf 100615985488019) (lf 12215148598) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 12396716465226540220432) (lf 14020088513050675347548)) (node (node (lf 35736342749213) (lf 123158187999296) (lf 35736342749213) (lf 35736342749213)) (lf 8254906427) (lf 6510338079) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 11806208975238779502624) (lf 1941613)) (node (node (lf 113811198828687) (lf 98965710602256) (lf 113811198828687) (lf 113811198828687)) (lf 11879702695) (lf 1695949) (lf 1007715)) (node (node (lf 1269787) (lf 16107044899) (lf 1269787) (lf 1269787)) (lf 11363716799950764785684) (lf 1728595) (lf 210014103650366)) (node (node (lf 106113677910161) (lf 876611) (lf 106113677910161) (lf 106113677910161)) (lf 35738221977629) (lf 6510321745) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (lf 828759099802173604) (lf 7121298999747529801888) (lf 139104127590605)) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 14027432077) (lf 1728691)) (node (node (lf 51131384569883) (lf 15771959336) (lf 51131384569883) (lf 51131384569883)) (lf 34638307680295) (lf 6376054807) (lf 3195139)) (node (node (lf 1859747) (lf 125359358771296) (lf 1859747) (lf 1859747)) (lf 139100906021045) (lf 8634112179769926238370) (lf 3506487))) (node (node (node (lf 2751537157) (lf 3424627) (lf 2751537157) (lf 2751537157)) (lf 1925307) (lf 1459208065340948484) (lf 110620845065368920025317422)) (node (node (lf 99516339626117) (lf 100066161770526) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766697) (lf 14966989007) (lf 140754200477880)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 14698569883) (lf 3375385)) (node (node (lf 125905424130181) (lf 138553901154406) (lf 125905424130181) (lf 125905424130181)) (lf 1564735) (lf 13208364209916567371846) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 106115691307167) (lf 66527500738601)) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 14027382981) (lf 141303419363505)) (node (node (lf 100065692762246) (lf 1335363) (lf 100065692762246) (lf 100065692762246)) (lf 12282405043) (lf 132506252353743) (lf 14020088509751603462204)) (node (node (lf 53330676293663) (lf 15772155968) (lf 53330676293663) (lf 53330676293663)) (lf 12819325083) (lf 6376054863) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (lf 10920688686960707141640) (lf 106115691421857) (lf 68727060930637)) (node (node (lf 82209907429036952849072136) (lf 13087408144) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11745419407) (lf 1925327) (lf 811059)) (node (node (lf 10404224882845128286226) (lf 16912449571) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995749) (lf 12470404365078690807826) (lf 141304224751809)) (node (node (lf 123708011454621) (lf 16643981379) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 141302345490593) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (lf 828759099802157192) (lf 9445602264933327044768) (lf 9298240007368016167084)) (node (node (lf 14161207443) (lf 10469687324) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 1062963875027648652) (lf 8121131061)) (node (node (lf 85835946946058649289785356) (lf 100067638165556) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1396149973036613654) (lf 794711) (lf 3318163)) (node (node (lf 29139809902597) (lf 131956428636256) (lf 29139809902597) (lf 29139809902597)) (lf 139101174472885) (lf 107598678076773038304280644) (lf 3211583))) (node (node (node (lf 11342520455) (lf 3252619) (lf 11342520455) (lf 11342520455)) (lf 4094042157) (lf 1876165) (lf 131407143362735)) (node (node (lf 810733704834072708) (lf 123155906297886) (lf 810733704834072708) (lf 810733704834072708)) (lf 132504104607917) (lf 16040714439) (lf 1024123)) (node (node (lf 86441664369572614550765582) (lf 12214517814) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614297257) (lf 68725987057741) (lf 3490073)) (node (node (lf 6641602578041397330052) (lf 16644923512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356211759) (lf 13208364209366475784230) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3178845) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 864796144299262110) (lf 893035)) (node (node (lf 87420906365063) (lf 3473791) (lf 87420906365063) (lf 87420906365063)) (lf 7449485359) (lf 114362498449544) (lf 1153054011731837104)) (node (node (lf 2214780937) (lf 15033172003) (lf 2214780937) (lf 2214780937)) (lf 12282388627) (lf 14027432081) (lf 1153060609606910140)) (node (node (lf 35736342732817) (lf 704579) (lf 35736342732817) (lf 35736342732817)) (lf 1548349) (lf 123710025195679) (lf 3457321))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 141300197744817) (lf 110016382146554406048989228)) (node (node (lf 7674638247921714299016) (lf 126453501706256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 5436448837) (lf 2023651)) (node (node (lf 102815008792731) (lf 105564391079976) (lf 102815008792731) (lf 102815008792731)) (lf 101716973625493) (lf 1720516) (lf 141303956250849)) (node (node (lf 1008911880453062800) (lf 15033172054) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 68723570745373) (lf 140752589668512) (lf 3424565))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 581699) (lf 1957999)) (node (node (lf 1946329107) (lf 10469859356) (lf 1946329107) (lf 1946329107)) (lf 91882494582086001678942224) (lf 7449747535) (lf 16712130791)) (node (node (lf 103914386186381) (lf 12080300084) (lf 103914386186381) (lf 103914386186381)) (lf 135802505322663) (lf 1794139) (lf 3449251)) (node (node (lf 55528894275589) (lf 15301697636) (lf 55528894275589) (lf 55528894275589)) (lf 103915996946589) (lf 130307497435301) (lf 3440961))) (node (node (node (lf 11342585993) (lf 3449251) (lf 11342585993) (lf 11342585993)) (lf 7315365933) (lf 15369543813) (lf 1974385)) (node (node (lf 3691241495) (lf 131951999451166) (lf 3691241495) (lf 3691241495)) (lf 7084346957107568115856) (lf 16040714383) (lf 1007675)) (node (node (lf 7010483411371519295630) (lf 12214689846) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 136902151184553) (lf 12839366271999406604316) (lf 3293467)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 4362592303) (lf 1071983720075411622) (lf 3260747)))) (node (node (node (node (lf 4630585349) (lf 3342685) (lf 4630585349) (lf 4630585349)) (lf 127005875298439) (lf 35738356260897) (lf 1941739)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (lf 4228243471) (lf 647245) (lf 1007733)) (node (node (lf 270357) (lf 15435874339) (lf 270357) (lf 270357)) (lf 33538661834789) (lf 15101206673) (lf 7449862207)) (node (node (lf 53330676293649) (lf 15301640259) (lf 53330676293649) (lf 53330676293649)) (lf 33539064504349) (lf 122610177917086) (lf 3195179))) (node (node (node (lf 4764803079) (lf 3424615) (lf 4764803079) (lf 4764803079)) (lf 101716705222821) (lf 141300197728433) (lf 132507057823949)) (node (node (lf 1204243) (lf 86871887822876) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 7315497029) (lf 2056403)) (node (node (lf 837756402579759250) (lf 123156577386536) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 1605780) (lf 1157563659344281792)) (node (node (lf 811043) (lf 1925206) (lf 811043) (lf 811043)) (lf 106115557187765) (lf 1859683) (lf 3359031))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 1433763) (lf 1630403) (lf 7584211023)) (node (node (lf 3556941829) (lf 10603487262) (lf 3556941829) (lf 3556941829)) (lf 132503030849705) (lf 5302181903) (lf 206716307144808)) (node (node (lf 846764701413228692) (lf 12080472116) (lf 846764701413228692) (lf 846764701413228692)) (lf 9076626847213796245654) (lf 104576584825608357357961242) (lf 3293455)) (node (node (lf 95119098552453) (lf 138553766936676) (lf 95119098552453) (lf 95119098552453)) (lf 7084401006900703232156) (lf 1062975421309026468) (lf 3547567))) (node (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 56630687883271) (lf 13577312605488510992464)) (node (node (lf 5838921751) (lf 11275624488) (lf 5838921751) (lf 5838921751)) (lf 8855301943827363070096) (lf 62127843418129) (lf 16846119099)) (node (node (lf 8191210140627843072142) (lf 138550679928886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1116998273120764072) (lf 1826911) (lf 3490079)) (node (lf 56628540153895) (lf 4228309039) (lf 62129454243941) (lf 3293521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27ee0c383f10849 0xd824fec3970e35 0xd0a1acc3590d76 0xd8607381e907ae) (w 0xd0a4ffc30f06b9 0x1c92500c0e703c6 0x28162008a038dde 0x56e141828502b5)) (q (w 0x20ca503c6a90e49 0x282642c8833910a 0x201a265c4cb011d 0x22443df4a0b9122) (w 0x2812507c767141b 0x22144414a118b0e 0xffc0fc83489427 0x1e0c3d081db04aa))) (q (q (w 0x1d0c3a487450e96 0x19643914a15800e 0x24404d80b6942f 0xe2c0a14a198966) (w 0xd2a0a1c15d02ca 0x28763928a1b8d56 0x1d5c3ac88950f8e 0x12ca50fc80b101a)) (q (w 0x62510c5990b2e 0x14dc29c803501c6 0x289635f85389447 0xc0c1a54a278e2a) (w 0x223a515c1031453 0x28be4408a2d9122 0x1bbc2c8870b0e4a 0x28ce238853a9463)))) (q (q (q (w 0x28de35f8a3581da 0x1c1c51cca1310b1 0x3741934a3b8cfe 0x1ac435183a7147b) (w 0x1d744478726947f 0x1cbc39689869483 0x274c39d89949487 0x1ad438a4a439486)) (q (w 0x10242078268948b 0x103e2e085e68813 0x291e447889110e1 0x29062108a410fa5) (w 0x274447c81ab1325 0x292e44287d49493 0x1fca526c3770dd5 0x14742d94a4f90fe))) (q (q (w 0x1d7443186b294a3 0x294e36b86e890c7 0x29563ae888f0e49 0x21dc3db4a578fa6) (w 0x296e302868494b3 0x20a252eca0d0f65 0x292c3da48299056 0x2986377872094bf)) (q (w 0x14da531c01d0651 0x1bbc3914a6588d2 0x29a63ea842a94cf 0x7740f289d904d1) (w 0xfcc3924a6b8382 0x1baa537c6ef14db 0x22443e94a7186ea 0x29d628e849a94e7))))) (q (q (q (q (w 0x223c3ae87d30851 0x220253cc72314ef 0x28343e94a7b9122 0x29fe35d833c94fb) (w 0xd22540c2e704d1 0x14fa14fc29f0536 0xfcc2144a8388d2 0x2a1e3df8348950b)) (q (w 0xca2544c51d0b79 0x1a941914a8b8606 0x224442b43238656 0x1ba2546c83b0657) (w 0x1aac3914a8f8db2 0x2a4e31e871c9523 0x1de23a7c74f0ec9 0x221442c47598eb2))) (q (q (w 0x1e9441287f88ecb 0x1b9a3bcc255094a 0xc4c19e4a958db2 0x6254cc0e5152f) (w 0xf3c38c4a9b81ca 0x9543a987a6953b 0x1ed444288728f4f 0x2a8635785d2953f)) (q (w 0x9a2551c3db0e31 0x19643934aa58dfa 0x1264261849a954f 0x2aae13d82689553) (w 0x62556c8850f69 0x1c724d8c92d1362 0x20ac3dd4aaf8c86 0x2ace071853e9563)))) (q (q (q (w 0xd6255ac3db0679 0x29cc4474ab7841a 0x2aee53b87269573 0x10aa55eca771405) (w 0x17fc51d4abf94be 0x2b0637786290cb2 0x1c62561c3750dc9 0x70c1254ac58b5e)) (q (w 0x189c38e4ac78382 0x1f5c43b88749593 0x10a4566c6df1597 0x2b46448883a959f) (w 0x1bd43924ad39062 0x1ae4363835e95ab 0x2b66355872495af 0x95256dc6fb0ad1))) (q (q (w 0xcac44747a58f4a 0x932447c7230657 0x1cf434d4add842e 0x2b86264869495bf) (w 0x2b8e39286ab0651 0x1c62572ca77142d 0x1d543e04ae78d6a 0x2a2c18187b50696)) (q (w 0xc3c55a4ae98d9e 0x2bae179824c956b 0x1092576c3f3069d 0x29644434aef94fa) (w 0xed4385832714b3 0x2bc636980dd0ae2 0x2bd61818af38dde 0x1c2a57bc877110d)))))) (q (q (q (q (q (w 0x2bee1918af994b2 0xc8a54dc0ed1535 0x2afe0e882d1157e 0x1f5457ec3f30849) (w 0xc0c19387b50eaa 0xddc4b7898515ff 0x1c2a580c6d5042a 0x27143778b038ae2)) (q (w 0x2c12583c72b160b 0x270455f89850e5e 0x1edc3ab8887160e 0x2c0449e81d10646) (w 0x1cbc4c247578daa 0x1ede1da83a7138a 0x7bc580c0330a7d 0x17642ee8239050e))) (q (q (w 0x1edc3ab89b908de 0x1ba40e1895701ba 0x6560ca86d70dc6 0x14e42988a830965) (w 0x26fc0e181951536 0x11a4074853e832b 0x14c429984b30032 0x26fc0ca88cf1446)) (q (w 0x16c0e1845f090a 0xb3c45841958be2 0x1d5e377870a8be3 0x2202511c6ef0e11) (w 0x16a43854a9b941a 0x22443e98881084a 0x1bbc1f983490f7e 0xd222d4c6d30752)))) (q (q (q (w 0x1d743df8b0587e6 0x2c263e98424960f 0x2c2e1f98aef0691 0x1094525ca4b1105) (w 0x1ed44428792961b 0x1e5443b87d6961f 0x2c4e26486529623 0x1f242a6875b101d)) (q (w 0x2a1458387d2962b 0x2c5e23785dc960f 0x223258cc6ff0d91 0x153c0ca4b1b8eb6) (w 0x12945278850832b 0x8c258ec66710a3 0x21dc4054b1f8392 0x1f2458d87089017))) (q (q (w 0x225443b87c29637 0x2c8639283490f87 0x1c3d0886f0e91 0x177414386529647) (w 0xf641344b258bb2 0x1e5643b8794964f 0xf1c5934b2990b6 0x2cae1818324964f)) (q (w 0x1742596c8830e11 0xc3c19f4b2f8d4e 0x2a1e3ae8a869663 0x1762599c1390ad1) (w 0x1abc1a44b358c8e 0x2ce61818348966f 0xf261e483dd04d1 0x5fc0bc838f0829))))) (q (q (q (q (w 0x10563a9875087bb 0x2c4a3a8c31301a5 0x93c2ee82810d26 0x1d4e1ba81e50bb6) (w 0xcf4208828304d1 0x2c4e18789ff067e 0x203259dc3150d91 0x1cc24e480d9056)) (q (w 0x2a5e0708a96967b 0x8c259fc6ed0e49 0x2d0e3068b4183a2 0x2ad25a2c31504d1) (w 0x1bbc3834ab581ce 0x2d261f98b38968f 0x112a5a5c3f31641 0x18a44bd4b4d880e))) (q (q (w 0x2c343854b4f92e6 0x2d4e52f842496a3 0xa0434a4b55864e 0x1a5432a8b578d36) (w 0xa9c11d822096b3 0x2d76525870896b7 0x2d7e1d486d30856 0x2cb25b0c6310e11)) (q (w 0x19ec3844b2d8eaa 0x1dc63ad877096c7 0x114422783d10811 0x1d240034b658346) (w 0xa9c22447498e96 0x4dc0bd474b855a 0x160c2c388ec96cf 0x2dae313869896d3)))) (q (q (q (w 0x10a25b6c4bf0e0d 0x2d141ae4b6f8576 0xcea5a2c1c30436 0x1d6c3cd4b71861e) (w 0x2dce3ad87c88f37 0x8441344b758692 0x1d6e3ad87bc96ef 0x2dc23decb2304a9)) (q (w 0xda45984b2383d6 0x1e863d082549663 0x12925bcc6a70b9d 0xefc13447f58fea) (w 0xf5c1e2826896f7 0x2dfe525870e96fb 0x2d0a42ec85f10b9 0xcc19e4b8185a2))) (q (q (w 0x2e16141833c9707 0x2dc25c3c6ab14d9 0xda44ff4b8986d2 0x2e3632485da9717) (w 0x1a5c7c0f7069d 0x2e3a3a1c7450e86 0x217c3cb47458802 0x2e4603488b08f2f)) (q (w 0x1d5a5c9c3af0849 0x1f545cac7551106 0x4e42594b9795fa 0x1dae43b876a9733) (w 0x2d6a5cdc3f1069d 0xdb44b74b5b8386 0x3e44734b9d930a 0x2e8614583de973f))))))) (q (q (q (q (q (q (w 0xd32403ca73100d 0x35429c4a738606 0x2e9623b85dc9747 0x2c2c1f986a516a1) (w 0x1efc1a64ba78dde 0x4d40af475d8eba 0x2eae04180b89753 0x2eb619386ab0e15)) (q (w 0x1d563aa87b51106 0xc9a3dac2bb16d5 0x2e2558c76f1562 0x11dc29f42f185e2) (w 0x14cc18b86c896d7 0x34e09a80d2975f 0x14cc18b8bb181c6 0x222c3dd8bac9767))) (q (q (w 0x22443c8488b8da6 0x57a3dfc7bf175b 0x2d4c1924bb58272 0x2ede314870696a7) (w 0xe461c983910d91 0xe4e31883b30e11 0x20862528a4f1041 0x2dea527c2cf0855)) (q (w 0xa0c1f14b7b8796 0xf8412d83e49773 0x1c84195868087c3 0x2eee33082bf07cb) (w 0xd3a5deca5d064d 0x2e625dfc42914fa 0x28840bf817b09e2 0x13242ed4b9988be)))) (q (q (q (w 0x14fa5e1c5dd1783 0xac24e4bc588ca 0xebc0c9842a978f 0x41c09d81809793) (w 0xfe439241818822 0x1abc2e84bcb8b22 0x1a025e7c329179b 0x27405d488f911e)) (q (w 0x2f4e32c872097a3 0x2f56095812d0ef1 0x22525ebc32b0d09 0x1cec3734bd990ee) (w 0x95c12d841697b7 0x1b5c2e285f897bb 0x2f8657b883497bf 0x2e0c5c44be38e12))) (q (q (w 0x1a9c3834b83861e 0xf041e8826897cb 0x1c2453d883a8783 0x1b442e086290bd2) (w 0x2f9e0d7845094f7 0x1de25f4c4ef0ce5 0x179a5f5c6630cca 0x17d25f6c681151a)) (q (w 0x21dc42d4bef8b8a 0x17a242dc83f0d02 0x216c2f44bf183ee 0x29ea5f9c62910b7) (w 0x2fca53dc6ef0cb2 0x28125f9c5c10cb2 0x1ac42a64bf58b22 0x1ca4355835097ef))))) (q (q (q (q (w 0x21dc42f88950f8a 0x1a025fcc83f1082 0x19642f34bfb9412 0x114420583c097fb) (w 0xf045a64bff889e 0x2ffc17782e304d2 0x300632c8680969b 0xd42601c6a70bcd)) (q (w 0x17a43ef86af0f92 0x16445fa8bf91136 0x16f21a8c4010206 0x21dc41a47c98a26) (w 0x2f665ec883e906b 0x25544b08a2111c9 0x114417784089443 0x217c4204bf98896))) (q (q (w 0x20ee5d6883a9083 0x23ea5d6c6290e11 0x20da602c9c50b22 0x1cdc375483790be) (w 0xcf41c48bb8980f 0xbb42044bb9867e 0xd72604c44b08a2 0x9a2605c3e701e2)) (q (w 0x1144203840b05de 0x86c1ad4c0d8896 0x21d657b8874981f 0x2bde39085450bd9) (w 0x9a2608c7350e31 0x4dc1ca4c13880e 0x305e09b815e982b 0x17a260cc63d0e2d)))) (q (q (q (w 0xaa45554c1b8cb2 0x307602785f89557 0x307e3838a390d0d 0x242610c6c5067d) (w 0x10540034c23899a 0x307e3778c1e882b 0x30961cb83e70895 0x2dea613c2e316f5)) (q (w 0x30a6228844f0816 0x2ea1a8c65906a1 0x2740bf4c2b8a3e 0x30be04b80ba985b) (w 0x28c220bc389082d 0x9841f14a3187f2 0x30ce0f6833e9863 0xd6a61ac4f90b75))) (q (q (w 0xab41af4c378562 0x290261cc30f13fe 0x17042f44a418cb2 0x30f636d8c0e9877) (w 0x105a61fc6db13fd 0x126a20bc9ff1872 0x2e1419f4c418912 0x2264406854c970b)) (q (w 0x7dc1f383589887 0x220c3b28680988b 0xb4416788b88ecb 0x1f763ef87dc9107) (w 0x592213c89b084e 0x9ec17c4c47805e 0x30e458984169893 0x22ea20bc30f067a)))))) (q (q (q (q (q (w 0x11bc0f84c4b859e 0x2a52626c33f0a76 0x14c0594c4f8e76 0x3c0864c51809a) (w 0x1024227410d8222 0x15c1ad41118356 0x31565ec872698a7 0x176241fc877107d)) (q (w 0x16da62bc63f08d6 0xf0c1344c598afe 0x17142f94c5b87a6 0x1e063ef878098bb) (w 0x2f2a62fc48914e9 0xebc4634c618dde 0xebc46a4c6392fe 0x1f742144c6593ce))) (q (q (w 0x31841fc8a7698cf 0x30a46138c0c94ef 0xf2c1778450981b 0x30a635e85de984f) (w 0x16445014c698e2a 0xbc14281f098d7 0x132e01884ca98db 0xc6a636c1c118d9)) (q (w 0x1894380431b838a 0x19d631086748e03 0x1232338c6210ce1 0x118c2e3448d88be) (w 0x8860e182208b8f 0x88a112c1c30449 0x188433942238386 0x193630f864c8ce7)))) (q (q (q (w 0x194a328c61f0ca1 0x187c32746538c3e 0x195630f86548c9f 0x7ba0f8c1c103e1) (w 0x7040f941ef8382 0x7d60e081f483e7 0x2aaa5c5c6d91715 0x18845f44aab8382)) (q (w 0x18ee30b863a97d3 0x18da31cc6170c71 0x6ec10346378c2e 0x82e0dd820a840f) (w 0xc32104c1bb0411 0x1164297430d837a 0x120622b84808a5f 0x762241c4570905))) (q (q (w 0x115423341d98372 0x199e30c866688cf 0x76a2e1c61b0b85 0x1b3c54541db8372) (w 0x2b760378adc9517 0x313a5c1c3691705 0xdbc5474c4f86e6 0x2d1636d8b4498df)) (q (w 0x30225ccc1a51731 0x17fc5f941a7834e 0x29ee2ff8a7a97e7 0x2c4a5f5c61917d5) (w 0x4c50c4b139872 0x28560dc8a149433 0x1a3a6c74d000d 0x1e7412a40078e8e))))) (q (q (q (q (w 0x1e763cf82548e8f 0x9e212ac7a304a9 0x1eac15242798f52 0xc363d8830c854b) (w 0x12923cfc7f10949 0x1fdc25247a38fe6 0x1eae3fc84a48f53 0x14ba252c7fb0949)) (q (w 0x200c29747b19002 0x14be402852e8fe3 0x157a3f9c8130abd 0x20bc2e1455f902a) (w 0x170e41685c28fef 0x1aca3fcc8650d65 0x21b435947fb90ce 0x200e43586b29003))) (q (q (w 0x1dea359c8690d65 0x22443f9477b9122 0x9e644282788fe7 0x1fe22afc8850abd) (w 0x217c3b047f9910a 0xa9642f82a48ec3 0x1dba3fdc8770ff5 0x20ac3bf476f9056)) (q (w 0x1d8e3ef87628eff 0x1d1a3c4c87d0f11 0x21f43cf474790fa 0x1f7e43f88188f3f) (w 0x1e72003c87f000d 0x21fc3d1479d90fe 0x170e43f85c28f47 0x1e323c2c86f0f09)))) (q (q (q (w 0x21bc3f1478d90de 0x1fae43787ea8fc7 0xc32402c86f1021 0x21bc3d8430d90de) (w 0x2046429884a8f63 0x1ea212ac85304a9 0x20943af47a990a6 0x1dde41287768ebf)) (q (w 0x1fb23f2c8250fc9 0x20943ff47ed904a 0x204e412881c8fff 0x1eaa3a6c8250e99) (w 0x118400c47ab904a 0x117622e801888c3 0x62229c4530031 0x118c00c445f88be))) (q (q (w 0x205649d801888c7 0x6240cc9a10031 0x26d400c481d9306 0x20ae4d68018904b) (w 0x62416c9990031 0x269400c482f92da 0x214e4ce80189097 0x6242fc9550031)) (q (w 0x233400c4865915e 0x5e00b84b28033 0x12ca433c9110965 0x4c259400d801a) (w 0x12ce49288668027 0x114a2e3c1c70b8d 0x71c2314453921e 0x1fde0df87f688c7)))))))) (q (q (q (q (q (q (q (w 0x20522e1c1bf0b85 0x247440c481591fe 0x2076485881c9033 0x20aa412c9311049) (w 0x2454416482b9252 0x20be483882e905b 0x214a425c9211095 0x240c42f48539232)) (q (w 0x2196451886490bf 0xd6200cc8c10031 0x2450c4867968a 0x21ae0e88bce90d3) (w 0x1752436cacd0855 0x2a84192486f83a2 0xfe4567487783a2 0x14cc238846090fb))) (q (q (w 0x237243fc5390a7e 0x1ef2442c3a70752 0x1272448c307060a 0x7c2451c51d08de) (w 0x22be19f8b850056 0x1b54556883310ed 0x4c00b89b090ef 0x1742466c9ef001a)) (q (w 0x2f3419249119066 0x2234443875b106a 0x74430686290e12 0x1b445d649218da6) (w 0x24ee36d85f8924b 0x2dcc1a54955842a 0x10045fa889b12db 0x1c624c1c1030606)))) (q (q (q (w 0x1afc4ccc6510516 0x289c29c853f0992 0x24940a38706933b 0x224c3c08a1302da) (w 0x16442008bf51136 0x7d24d0c6290dde 0x85c56e824b04f6 0x26b62008a2a934b)) (q (w 0xc0c36f8a9f064d 0x2866189833e936b 0x21b2513cacb0849 0x289c36f4a9f874e) (w 0x2572550c3f9144f 0x2b3a565c9630cb2 0x78c19f4acd85aa 0xea41d788c4959f))) (q (q (w 0x26664cc8714968b 0x26825d6c5370992 0x2ef451549a18da2 0x8542fa4bcd8606) (w 0x2ca65948686979f 0xb4c0348501046e 0x1ee441b85d08a03 0x183449083250d4e)) (q (w 0x302631481d10daa 0x112c17082ed1825 0x102c2274c1388a2 0x304c62d82e118e3) (w 0x24843558c089827 0x302632b87229243 0x31ce35e86ed0bfa 0x119a63ac0330675))))) (q (q (q (q (w 0x173c3cf81d30fc2 0x1bc42b784fb0ba2 0x249438786870d4e 0x1f644198a1310ba) (w 0x1b44306842b0faa 0x174263bc2d10c52 0x1b444198a1317ca 0x31e6143865097cb)) (q (w 0x2a9263dc19d18ed 0x2a9638e87190502 0x31f60fd82010f79 0xcf4019828703e1) (w 0x1c7438c86c10676 0xbb4170826898ff 0x320e07987489903 0x17a2642cb2f0e45))) (q (q (w 0x321e2e0865903fe 0x1292644c58115a9 0x1c6a27dc4fb09fa 0x18ac33f4c8b8d82) (w 0x323e0ff8c3a991b 0x8c2648c2d10855 0x22ea649c1bb0372 0x320649689ef1902)) (q (w 0x325603380630829 0x1a14315865f0949 0x3cc1a54c978d0e 0x7e43d384150612) (w 0x8d40e981cd03fa 0xc2c1a54c99846e 0x326264ec0f31937 0x277264acc9d192a)))) (q (q (q (w 0x2dc264cc6110c1a 0x1ac41a54c9f86ca 0x328e37e87189943 0x1f3259fcb3f0e31) (w 0x325a1dec3bd04aa 0x325664a8c8909f6 0x17aa64bc27b03e1 0x161c3934ca583fe)) (q (w 0x3b42294ca78802 0x3ac29c4ca981ca 0x35e06b874c9957 0x270a656c5c117f9) (w 0x5c40e4caf8aa6 0xd22658c00d0026 0x1cc05e4cb38d56 0x1b46174cb580fe))) (q (q (w 0x32de1b28446985f 0x32e604b80830165 0x1c9265bc40d196d 0x3ec6414cbb87fa) (w 0x32f607b834a9907 0x226c65fc78102d9 0x330e31485ce9983 0x115422d899f1366)) (q (w 0x187438489f0998b 0x1bbc4924cc78c2e 0xee63e583b89993 0x1c2a3e5c61d0e0d) (w 0x33361d18ccb8de6 0x30be65a8c2f1361 0x333e3688629168d 0x334614a82970e45)))))) (q (q (q (q (q (w 0x334e14a82970e4d 0xd0c1a0830f06f9 0xb643a387ac99ab 0x18e6138863885b3) (w 0x335e23384150fcd 0xcf266cc4550046 0x174266dc30f06ca 0x185c3e5461b8c36)) (q (w 0x6ec0dc82328f97 0x337e1ce8cca99bb 0x30ea022c0450bd5 0x21e2670c2970526) (w 0x10c0224ce3906e 0x339625b8466808b 0x2dc2673c5c10b9d 0x1752674c365079e))) (q (q (w 0x213a675c4bd0982 0x18e630b86390f4e 0x33b630e86190e41 0x33be1f686f70e49) (w 0x186a678c13102d9 0x9bc384461b8c2e 0xfb42124cf38c6a 0x33de5bc870899eb)) (q (w 0x109267cc03708b9 0x8ca67dc39d07d6 0x4c40c4cfd8042 0x8da67fc00d002e) (w 0x1c92680c1d300ce 0x70467c4d0387ce 0x32c64c78cb099f3 0x1c8a682c5850e49)))) (q (q (q (w 0x3dc1a64d078dee 0x342e42088789a13 0x18da686c1f706c5 0x199a687c7ab109a) (w 0xe7467a4d1190aa 0xaf416287a499eb 0x19ac10d85f49a27 0x34009882c9a2b)) (q (w 0x30ba68bc9bf002e 0x292c67a4c2f8342 0x2c4411a4cdf99be 0x7e41f78b118852) (w 0x3945c28c4c9a33 0x14e2626ca350626 0x1f742124d1b81ca 0x295e52b84249a3b))) (q (q (w 0x226c3924d1f8736 0x348e37e871a9a43 0x1484692c06d0935 0x28b45c3834a9a4f) (w 0x10a43e98b87941a 0xf340758cda9a53 0x1c1c5f085ce99b7 0x2f863688633096e)) (q (w 0x180c64784dd0bd5 0x1c8226ec1ff0b82 0x195c3944d2b8cae 0x1d143e18a109a5b) (w 0x2c3658687569423 0x2112697c6fd0e2d 0x34ce1a48d3196e6 0x2d462b883af16a1))))) (q (q (q (q (w 0x1eaa5aecb5d0849 0x346269ac5850b02 0x16043fa4d19857a 0x12142fd4d378b0a) (w 0x2a1c3c84d398cd2 0x34ee3b78124950f 0x34f617782e304d1 0x34fe0e281c10675)) (q (w 0x350607580ed0031 0x31ea6a1c3730dcd 0xb9405c4c7b875e 0x141c3ff87a49a8b) (w 0xc24319863509b2 0x5bc3e587070b56 0x1e0450988290696 0x226c449889916e6))) (q (q (w 0x284450281bb03f2 0x3dc2c386d10dde 0x4c41544d98802 0xd2a283c9eb002e) (w 0x117a2d5c7d3141a 0x95c32847cb81ca 0x145c236849c9053 0x18c45bf842a88db)) (q (w 0x292c2154b7f875a 0x35060728d409a8f 0x8825c3c3f3170d 0x35262fc85f30562) (w 0x171a236c07308d9 0xb424945c78c46 0xfcc6944d4b8936 0xfe42c38aba9a53)))) (q (q (q (w 0x353e0ff8bbe9a9b 0x2c7a6a8c0e50a75 0x31d419e4b1f8f2a 0x354e0ff8bf298eb) (w 0xd3a572c6ef15c9 0x8a43404d559a62 0x355e42e85d11876 0x2e26acc3730dd1)) (q (w 0x303a6adc2e5013a 0x2df419e4c0f8826 0xda43744d5d81d6 0x25bc6b0c6d91abf) (w 0x1b1c1a04d63995e 0x3ac0b2853918da 0x11a42688d1698db 0x14e429f84a50a62))) (q (q (w 0x26f44cb856f0ad6 0x11842438d169acb 0x359e48a85330a62 0x17343bc81f9045d) (w 0xb446a94d698c66 0x349c2f884289aa7 0x226c4168d670fba 0x29b4299846908e2)) (q (w 0xfcc2d185390a7e 0x11c46b385388be3 0x148424d849d08d2 0x3ac02f80691162) (w 0x26e43688b51119e 0x358c4e286ef07e6 0x31b26b3c985033a 0x22c426c88ed0342))))))) (q (q (q (q (q (q (w 0x233c33b8227059e 0x2c341cb86ef16a2 0x26e43688d6307e6 0x13664c2819d138a) (w 0x2c440fe8d010e91 0x1f5c3ca8d190f42 0x34143838d690852 0x284c3ca8c9d1912)) (q (w 0x1f543eb8a0d145a 0xeb426c84290fa6 0x17c466f8d67161a 0xfcc5a888cf01d6) (w 0x26f44cb89130dde 0x1b444c28d63033a 0x319a26cc9b9138a 0x1a1c3d3886107de))) (q (q (w 0x26f448985a71aca 0x1c1c52584288b4f 0x3ac2d386ef07e6 0x31dc467839d075a) (w 0x1834168862918f6 0x358c0ce89bd132e 0x26e44e286d1130a 0x169c26c89c08b4f)) (q (w 0x1c6419a853889b3 0x1bac35a86b90b4f 0x136439585f18dc6 0x217464a44d9995e) (w 0x1f645068a2d0f2a 0xfcc21487d30fae 0x13644e0860d05a2 0x26e44de89971226)))) (q (q (q (w 0x13666b18985033a 0x1364636c3730dd5 0x32bc26c8739195e 0x31ee07b88ec98ef) (w 0x32bc26c8373151d 0x337e39786e6992b 0x3ac682c6b90a71 0x15c44678d198dd2)) (q (w 0x321c52989ba9ac7 0x358c383888115a2 0x1bbc31486d10c1a 0x25bc65784d906e6) (w 0x26e463b89c1192a 0x3256274867298ef 0x1cbc1e78ae70dcd 0x13641b98c77138a))) (q (q (w 0x338421444d9995e 0x3dc1f8834a98ef 0x358e0238480995f 0x359607b83f102dd) (w 0xfbe1f782030691 0x1d3464182050699 0x179a6b3c7a50f42 0x2e26b4c4d709a6)) (q (w 0x10aa013c0bb004e 0x8341ad42cb8596 0x35b613a81d89ad7 0x1c225cdc0f71735) (w 0x11bc0f84d6f8752 0x35ce39c86ea9ae3 0x35d62cc85090b75 0xf926bbc7f91125))))) (q (q (q (q (w 0x1b9a1f2c6590dde 0x40c4d04d798e5a 0x35ee276848c9343 0x223e31486ef111d) (w 0x1c526bec7310e29 0x18cc3864d7f8c7a 0x30760268c1c8e1b 0xd626c0c6270b9d)) (q (w 0x1cac3734d838432 0x361e02788149b0b 0x36261fc8587154d 0x7c26b8c4711ae1) (w 0x1b926c5c33f170a 0x6542fa4d8d8dae 0x17142ed41958be6 0x36462e285d89b1f))) (q (q (w 0x364e04e82a70165 0x14fa61bc2b5186d 0x314c5c54d719ae2 0x17a2629c30f0db2) (w 0x15c1114d9597b2 0x366615d86809b2f 0x366e36b85c50329 0x367631e8a451b09)) (q (w 0x330e2e086d11985 0x2f4c6cfc32b0cfd 0x119429b4da18cb2 0x369623785369b47) (w 0x1a726d3c2a70445 0x51c0b64da98a3a 0x36ae5ec8722828f 0x2c8a609c1b11825)))) (q (q (q (w 0x17fc2e84b2387ae 0x14742dd4dad8b82 0x36c623885369b5f 0x24826d9c3f30695) (w 0x1bbc3fc4db58752 0x36e639d85b69b6f 0x15326ddcca90a71 0x36fe2c88dbd943e)) (q (w 0x36c429c80c908a5 0x153c4cd4dc18ace 0x108c5b187229b87 0x218c3ea88931102) (w 0x116418183a90ff2 0x2d8e1f986ef08b6 0x40c63085911885 0x21ca621c45908ae))) (q (q (w 0x11c429f4db79b6e 0x66457e4dc581d2 0x338e67185ce95fb 0x1b7a6e3c73114a1) (w 0x147c2da4ce399c6 0x267a6e5c1ad1b93 0x218c5844dcd9b4a 0x16d40c186ef07e6)) (q (w 0xea4181845b08b2 0x17ca6e7c51d1613 0x29c0bf4dd1890a 0x32fe65f880e9ba7) (w 0x36fa6dbcdb70dbd 0x36fe081845908ae 0x116422b8cbf0a99 0x342294cbf8b22)))))) (q (q (q (q (q (w 0x375e2878dd5802e 0x2e5636f8b9510e5 0x16ea6ecc46f0a75 0x21cc36f4ddb8a22) (w 0x377e14381ee9bbb 0x32926f0c3d50e39 0x1c626f1c45b08ae 0x14646eb4de587aa)) (q (w 0x374e2cc8dd29baf 0x114a068c0d10a71 0x203a6f3c0c901d2 0x15444cb496d92da) (w 0x37ae2e28b169bd3 0x3426f6c46f0bc1 0x153c4cb40d18192 0x5046f3887e9bdf))) (q (q (w 0x36c435f87190716 0xe2e229890f0e5a 0xe2c6f3cdef1335 0xe2e6f489af1b82) (w 0x376a6f8c75b1071 0x1ecc1934ddb8b32 0xdcc19e4df390c6 0x37de1818cbc9beb)) (q (w 0xe2a6fcc6d70dc5 0xaec12440d181a2 0x10921c5c1f70392 0xb3c2144dfb8b56) (w 0x375e4d48dd69bfb 0x1b4c5b189ab1612 0x37fe39d86ea9613 0x15fc3778d7714dd)))) (q (q (q (w 0x1b4c181845b08b2 0x380e5ec85e69c03 0x116c22b8659142e 0x381452989a29c0b) (w 0x2f4a703c9b30dde 0x116c22b86591c06 0x1b4c3fc4e038dde 0x26041b989530606)) (q (w 0x20f4420889714de 0x3826377845b08b2 0xddc4a98e011301 0x38246f1893906ea) (w 0x382639b86eb0afe 0x3824705cdf91345 0x1cdc2d94e098e6e 0x38266eb8e091c1b))) (q (q (w 0x260265fc401197d 0x225c39183f31bfe 0x268c32c85e71082 0x1bbc22d845714a6) (w 0x378c7054e0f9366 0xc0c36987f9107a 0x1cec1b9893912a6 0x1bbc22d845906ee)) (q (w 0x60c61a4de39366 0x60c27c85b4986b 0x1f7442c84290d0e 0x18a466288391066) (w 0x33164d9899f0da2 0x114c708c1ed1749 0x62c46588eb026a 0x1f742118429075e))))) (q (q (q (q (w 0x43c0bf445387e6 0x62c46588eb026a 0x108c21483af0306 0x265a087c0d11366) (w 0x2834709c34f01fe 0xabc156810f0fa6 0x195c2fa81f70442 0x1714229889b0e46)) (q (w 0x1b5c49c82d1198a 0x38144a989a306ea 0x378c4c083f31612 0x379c70489ab1c1e) (w 0x3444d986ef1b82 0x43e4b58de9135e 0x265c156c0ff0a99 0x260453788951016))) (q (q (w 0x26cc22c84571bc6 0xfcc7034de38afe 0x381c5ed89809c0f 0x380c4d186d71bc6) (w 0x38244d5810f0afe 0x379c6f489af1b82 0x43e06889b312d6 0x254c37486b91b75)) (q (w 0x1bac39d89811c02 0x267c2e284529b77 0xb44303860d1346 0x254c44d83751272) (w 0x36ec2bf8e0114de 0x380e3038e0a88a7 0x26041bb873b1272 0xab2229cdbb08a6)))) (q (q (q (w 0x37da156c45908ae 0xab44cb4dbb8802 0x1b4c401880d1c0f 0x1bbc22d84590606) (w 0x31b44c04e098afe 0x381c406889914de 0x26ac39b8e0912a6 0x200a229c57f08a6)) (q (w 0x116c22c83030da6 0x375c70648038dde 0x382e237853e9baf 0x26ac306899f1952) (w 0x114c1ba8dd71272 0x370406889b3021e 0x37a44d7896b1bce 0x267c6548dd89c1f))) (q (q (w 0x1b5c4d589a30bfe 0x1bac37487370d72 0x26bc6f3810f1c1e 0x380c4d54ca99bd2) (w 0x1bac1bb8dd71272 0x254c58489810e76 0x25ac08784531952 0x26cc6f489af1b82)) (q (w 0x1942068cde701a2 0xdd4374410f8992 0x200e401895288a7 0x1f1a584c6071c09) (w 0x114c4a94ca98efe 0x375e39b86e29b83 0x19fa6f3c63d0bb5 0x26ca504c5cf1412))))))))) (q (q (q (q (q (q (q (q (w 0x200e39783731006 0x26041f980ff143d 0x1b5c374880d1006 0x200e2c182ad0b06) (w 0x33125b1c6d316c5 0xfcc4cf860d1bc6 0x325424d4cc585a2 0x2f7c60e85f3043a)) (q (w 0xdd449c8cc50b8a 0x26ac36b848914a6 0x26045b189531bc7 0x1cdc39d89b31356) (w 0x37e4401899b0e5a 0x200e4cb80d112d6 0x1b8a199c3330bb5 0x139c2cf4e038d72))) (q (q (w 0x383e2db85bd0aca 0x32fa70acc431301 0x266c0938e0f0306 0x32fe4cb88eb0206) (w 0x1cb439d8e151365 0x266c4cb88eb197e 0x1ba435b8752997f 0x17fc0378375133e)) (q (w 0x254c5848e051272 0x26043778b6307e6 0x1cdc39d89b31356 0x36f23a9c9a90e5a) (w 0x147407f8e0d0afe 0x29c449c8b091356 0xfcc377845908ae 0x2d8c6e789aa9b7b)))) (q (q (q (w 0x36f44a986d31c02 0x147470485ba9b7b 0x7fc52689388b77 0x16ec4d586590bde) (w 0xc0c36986b31082 0x1bbc22d845908ae 0x16ec63689528b77 0x16ee6de89810356)) (q (w 0x36f64228b731609 0x196458485ef0d56 0xfcc0ff845b08ae 0x16f40b885b28bdf) (w 0x17fc6e641718a3a 0xd2c3e288410bce 0x5c44d5865901fe 0xc0c22d845707e6))) (q (q (w 0x1b8c35c85f112a6 0x1d4c65f85bb1366 0x265c40189a31336 0x36e20b8c96b01a2) (w 0x35d43e480130aca 0x5c44c045bb8356 0x1d4c65f89a90b76 0x34440189a31336)) (q (w 0x11bc2ec40d192d6 0x3466f780d082e3 0x16ee18186d3064d 0x12723a9c3a7064d) (w 0x1afc38c48038a16 0x159e2b38538997f 0x26ba6e6c6b7162d 0x179a068c0d10aa2))))) (q (q (q (q (w 0x265a685c6df1a16 0x32a41a540d181a2 0x64c2124ca982da 0xc9a6f7c3af1b9f) (w 0x144c2da4e018606 0x38360c584249c13 0x14cc29c4e0f87e2 0x37560098dd49c2b)) (q (w 0x3752697c63d1a5d 0xa343294dd59352 0x38662e285dc9c2f 0x2a7270dc5990b69) (w 0xfcc2114e1d8e6a 0x116c22c8db69c3f 0x38863fc87c09b6f 0x26b2711c5091ba9))) (q (q (w 0x1c524d6c103162a 0x131458ac5370d7e 0x14c456d4e258986 0x260256dce251baa) (w 0x1cec4d989ab16c6 0x25b2712c72d0e6e 0x265c18182ad01fe 0x25b62bf896b07e6)) (q (w 0x11a4701ce030a6d 0x22544058e069c4f 0x1cec4d9898114de 0x381e2bf8e270e5a) (w 0x6b4713c08502c1 0xebc16a88cb115a 0x3447078429072e 0x1cdc4d5872d1366)))) (q (q (q (w 0x26040c5896b07e6 0x22b66f489af0e76 0x24343d088050aa9 0xeb45b04555934e) (w 0xc2414e8555100b 0x32bc5cd87230d4a 0x1f545068a2d1426 0x168462188ad0fa6)) (q (w 0x1bbc1f987371356 0x1cec4c0872d1366 0x15564b58de9135e 0x384a456c1a50b69) (w 0x1b5c2e285f503ee 0x24944d18657133e 0x28345098a170e46 0x10943e987d5145a))) (q (q (w 0x22b446583af0326 0xfcc377855511d6 0x1cec4d989ab1302 0x26bc703872d0e6e) (w 0x381c2d9896b1bd2 0x15566f489af12d6 0x3fc465c3031b65 0x269e2ff8cac921b)) (q (w 0x2d866f48df9135d 0xddc4c0896d0b65 0x115c2f386071272 0x2d844d186eb08b6) (w 0x36ca4b6cde9135e 0x310e1bb898101fe 0x7fc656c0ff0699 0x21145b98c431272)))))) (q (q (q (q (q (w 0x25ac375830312da 0x19646f489af132e 0x26024b6cb611346 0xdd41b989390bde) (w 0x26bc375896d12a6 0x25ac5b089a31bd2 0x26b64d688ea92db 0x15fc22c84570b2e)) (q (w 0x37542cc89ac96c3 0x15fc22c845716c2 0x2dcc5764459932e 0x7fc07f82ad101e) (w 0xdd41b989391302 0x15fc4cb845912a6 0x15546fc89a30b66 0x301c4b58de9135e))) (q (q (w 0x37a44d7896d1356 0x11661458652855b 0x1adc35d85db0676 0x267c1ba81e50dd2) (w 0x381458485ff1272 0x203e4d986ef1356 0x26a42e2846f1649 0x1ba41ba8939198a)) (q (w 0x203c4d186d71356 0x2604712895307e6 0x25ac2aa87370e76 0x37a44d782ad0e5a) (w 0x378c2478d48855b 0x17bc66289a3164a 0x1ba439d898106f2 0x26a428e89ab0dc6)))) (q (q (q (w 0xab46f489af12d6 0x15a22aac703044e 0x3442aa86bd0d86 0x15a22aac2ad1c46) (w 0x155406886b50d72 0x2b6a2aac2ad1c46 0xab40688e23095a 0x26bc2aa89b30e5a)) (q (w 0x10046df45559bd2 0x265c6ea859711d6 0xab44b5855509ce 0xdd45b089528aab) (w 0x37a437189ae8bdf 0x203c7128dc0901f 0x24e46f489af12d6 0x15a46ea480f8aaa))) (q (q (w 0x1ad415680d10a12 0x1baa068c80f0d72 0x139c2d68dd50bde 0x155449c899701a2) (w 0xab46f489af12d6 0x1362068c2ad0a26 0x3446e142ad8a9e 0x1556168868481a3)) (q (w 0x265a2f7c3a90649 0x21405e40d181a2 0x23ae0fb8246901f 0x1a5a4b5c46f0925) (w 0x121424d496d8cda 0x26b61f383629347 0x176256dc6c30bb1 0x1b0c576c5dd1bbe))))) (q (q (q (q (w 0x2d8628e849c9613 0x2fa2621c7311525 0x2a8261bc955186e 0x115c5fe4cc5874e) (w 0x1e341054dbf88b6 0x370e1b3833c9b83 0x10926eacdbf1355 0x3fc4b44ddf8752)) (q (w 0x381615586729bc7 0x1a5a540c2db1501 0x1c741e4866b05be 0x384e36d835a9c0f) (w 0x1274277804f0919 0x1b6c59d4e238926 0xfec1ff87789677 0x38a601b81ee9c4b))) (q (q (w 0x176c715c5d90506 0x18f454987150d7a 0xa741034e2d8e56 0x2552717c5e70bd6) (w 0x3ac19f4e318b8a 0xd2a719c30f06d2 0xf246914e358d4a 0x3943a84d2384d2)) (q (w 0xe3c0a04e378a66 0x14242898012871f 0x27ac00685069c73 0x32c196831a8a0f) (w 0xc6e44883268197 0xcb637783b51605 0x324a448c6c314c9 0xb443068b050f7e)))) (q (q (q (w 0x6f40dd8737124e 0x1efc15689168f7f 0x24141b989090b92 0x1efe1ba88fd06d2) (w 0x1b4c0dc81bd0bdd 0x1f4c5168bca8bdf 0x20ec2f44b038d3e 0x38f631485d09c77)) (q (w 0x1b7a71fc0ed159d 0x244a720c79710f2 0x15444954e438aa2 0x391e290849c9c8b) (w 0x246a5f7c21b17dd 0x1274232846f0ba6 0x1a8e0df81b90d46 0x3584724ce431255))) (q (q (w 0x39361688c929c97 0x393e0de81bb1609 0x2c5a728c6c7067d 0x1cb47244e5383ca) (w 0x390e721892b0be2 0x390c724c54f122d 0x1b0c58b4e439226 0x395e41f85e89cab)) (q (w 0x6ec50b86591b29 0x394c48d4d95837e 0x315662a85e89ca7 0x1bbc1f986071b29) (w 0x392c4828737124e 0xdd447e8e43125e 0x1c8a6cac3731212 0x396e1f98e598f86))))))) (q (q (q (q (q (q (w 0x6f40dd86ef160a 0x390c4978e4b120a 0x392c7278904960b 0x247a727cdff1212) (w 0x249c32c8e5d94a6 0xfcc39186eb0e6e 0x393c5b9889b0dde 0x392c4828dff1212)) (q (w 0x30aa727ce43125e 0x22841108b5b013a 0x17c034818300b6 0x8bc58385f50be6) (w 0x2c1416888df0cae 0x247c49385c517ea 0x365439b86e11236 0x390c49781b90f7e))) (q (q (w 0xdcc484837511fa 0x2dcc44d87c50f2e 0x393c48980ff069a 0x6f40dd8e4b120a) (w 0x2c5c19b8dd88f7f 0x29d246fc6031236 0x17ac66e847900be 0x247c50b892711be)) (q (w 0x1b8c35b86b90dae 0x24bc0df86ef07e6 0x24241ba88fd1c86 0x1f14420879706e6) (w 0x3fc1a68b731136 0x392c4828e4f1226 0x1efe3df81bd0376 0x393431489110f25)))) (q (q (q (w 0x24bc36881bf0372 0x160c5e948df9c86 0x244636b891f0dde 0x17444188a2d0dd2) (w 0x6fc0dc86d10c52 0x245c721892f1226 0x32b2582c3750f7e 0x114a66ec1bd0376)) (q (w 0x2c1448d81e51b9a 0x6fc0dd8c1a88a7 0x393448483731cba 0x226c44a879b107e) (w 0x1c82582c45311fa 0x2c146cac6ef0b06 0x24bc48987bf122e 0x393632c8dcd9c86))) (q (q (w 0x246c46f8d591211 0x195c726891f1b36 0x23f458289111b9a 0x390c497891308a6) (w 0x2422229c7bf122e 0x6f40dd8d591696 0x24bc3778e4b120a 0x245c48985831c86)) (q (w 0x394c47e48df8f7e 0x1b5c48f86070bfe 0x114e22988df0d6e 0x6ec37785831695) (w 0x244c7258905037a 0x390c49787bf122e 0x237e1b98d728f7f 0x114c49387bf1212))))) (q (q (q (q (w 0x3132229c9131c8a 0xdb472247bf8a66 0x246e39c8df89223 0x1fe42938ba30651) (w 0x1b4c0df81b9037a 0x149e55684531202 0x247e10b84890bf1 0x1a8a293c6ef0a4d)) (q (w 0x17c45089270a42 0x324c11982cf05a2 0x20dc3c981b90376 0x6fc0de88630f72) (w 0x1b4c2f786ef0f66 0x249a351c4531202 0x245c39087370cf2 0x1a8c2a785410dc6))) (q (q (w 0x6f437788630e12 0xea444986d3037e 0x17bc3ad888d0f66 0x240429385511256) (w 0xdbc36c88fd08a6 0x244448485511256 0x6fc6568904837f 0x149c3e081bd0376)) (q (w 0x6f630886de8377 0x17620dfc4c50939 0x2a3c48245ef898a 0x6ec29387c119ba) (w 0x1ba20ddc5511256 0xe5c564452786de 0x133414686508d47 0x1ecc5068cdc90c7)))) (q (q (q (w 0x24141cb80d50646 0x1ae436c87190a72 0x6e439686e30d6a 0x6ec49784531202) (w 0x1afc29e41b99c92 0x114e06a8bc48377 0x2f42450c36d19bd 0x139c2de48fd85ba)) (q (w 0x241625c857a9203 0x3912484c6db17dd 0xc5460a41b98372 0x245e39c8a4c9223) (w 0xd620dcc1b91225 0x13a433a49138816 0x1b7a493c6970d3a 0x2f645e9492b8c0a))) (q (q (w 0x1d763ae87b2925f 0x2b260d6851f1969 0x170a3fbc45b0fed 0x133470b445b88b6) (w 0x2c161b48c528b87 0x303a0cac6d70329 0x1cac6ce4b4b8db6 0x303e3038c8697df)) (q (w 0x1efa437c6d510dd 0x1b4467947bf802a 0x314e0c58d64989b 0xcb22f8c72d0be1) (w 0xd94606432d8da6 0x269600489a4981b 0x2f825a8c19916a1 0x63c6a64be18972)))))) (q (q (q (q (q (w 0x304e39a8c12990f 0x21aa54fc6cf153d 0x1ad4639486b8daa 0x324e3688cf698e7) (w 0xbfa5bfc2cd16fd 0x167217ec2fd04ae 0x17ea17fc59b095a 0x323a2cdc5f70d6e)) (q (w 0x1bc4d2459d8c06 0x17ee36789b48bef 0x27524d2c6cb1b6d 0x22ea4dac6090c1e) (w 0x26c2647c94b00ee 0x33a2656c94b00de 0x1b542e94cdd83ba 0x35a679c5c103a2))) (q (q (w 0x2a8a06bc1b901b6 0x59206dc0eb144a 0x33de38e8aa390c6 0xe0c06080450f79) (w 0x8c41948325052a 0x1e6c3ad8b39069a 0x6e40ff830316e6 0x8c413783248f7b)) (q (w 0xc0c3cd875b0f7a 0x2a1c11847bd83fe 0x7fc3018ce10542 0x3043a64a878b3a) (w 0x174c1a68023008a 0x2ab44198a0d0652 0xc0c36a87930f22 0x7442e0834501a2)))) (q (q (q (w 0x8e0dc81ff0c06 0xc0c3ad8a630f79 0x119a3dec34501a2 0x174c2e8801f097e) (w 0x8c11987bd1072 0x180c36a87a50fca 0xc0c54385c103fe 0x6e42ce861903a2)) (q (w 0x1be4296880094c7 0x1fd43f184668a5b 0x335a670c4bf0df3 0x9c45318ce10a5a) (w 0x20e42e985d1097e 0xd1406886d50f7a 0x8c42ce861909ba 0x180c2f58233007e))) (q (q (w 0x13760dc85c103fe 0x8ca296c1d70651 0x1b923dec20100c6 0x1b8a66bc6d906de) (w 0x132438e4ce18e56 0x35661b48a949a9b 0x261c6b2c54f1309 0x147c2de45f18be2)) (q (w 0xca46f885d29b3b 0xe141a44db78daa 0x2cdc2f443498706 0xa5614b8295166f) (w 0x33fa6e6c2ab1929 0xf6438e4cff93b2 0x6bc2de4e178c8a 0x1f2a721c73d0a3a))))) (q (q (q (q (w 0x391629c87cb81da 0x3926080830b0699 0x16a2597cb2f1249 0x24042db45a98606) (w 0xa4c14e86849203 0x3936419886a9c97 0x370a2aec55d0fe1 0x66c1654dc3861e)) (q (w 0xc0c2d584228597 0x291c36f45ab87e6 0x2f5e5eb8726948f 0x174425f862d0ef1) (w 0xd3a727c1b90ba6 0x1c82729c4010206 0x5e272ec6f50b12 0x1fbc2414e5f8352))) (q (q (w 0x16242c787788fdf 0x1f742114e618372 0x6e45ea4e63911a 0x2fae0dc8bea97ab) (w 0x1d0a63ec1b918f9 0x6e400347438372 0x10560dc8414800f 0x1d323a4c1b90e91)) (q (w 0x6e43d2474d8372 0x1e9e0dc87a68f4b 0x1d1a3d0c1b90f41 0x6e43ce47478372) (w 0x9560dc82548f3b 0x344a3bcc1b90ef1 0x6e416c4d138372 0xef60dc83bc85b3)))) (q (q (q (w 0x18e266cc1b919b1 0x6e464146398372 0x359e0dc8d669907 0xc6a712c1b91c49) (w 0xfe470641b98372 0x38362a7893c8637 0x1ba4732c6d712e9 0x1cac66b4e6798de)) (q (w 0x39ae23884989cd3 0x1a7c56c818f16a9 0x39b61fc85870e4a 0x24143d4c7a91035) (w 0x26e46f589ba9037 0x39be72a8dd8920b 0x14fc738c46f1371 0xa8c3ba825503aa))) (q (q (w 0x4540b6816f0262 0xfe406c80dd0a9e 0x35430c818f0b0e 0x63c21287d30ef6) (w 0x1c9437b8c890e4e 0x2d4c73683f90b0e 0x1c9434f8ad9031e 0x2f3a151c3f90b0e)) (q (w 0x74449e45878b8a 0x347444d4b539372 0x63c1fc82a31a3b 0x19642ff8c54831f) (w 0x1d343c342a38b82 0x1e34103478783b6 0x163c3934e6d8f42 0x3400988529ce7)))))))) (q (q (q (q (q (q (q (w 0x129273ac9cd002e 0xf045f34e77882a 0x39e635785e897cf 0x2dcc73dcad1069a) (w 0xffc72c8b389cfb 0xca273fc2030cca 0xac1234e8183a2 0x1b0438a4e83849a)) (q (w 0xa3414581649d0b 0x2dde0e18b769d0f 0x1e7e3cf88170aed 0xc9419380210f0d) (w 0x205e26a867e8f0f 0x21c4516865f0e42 0xf7a744c87910ba 0x2dc2745c25704c2))) (q (q (w 0xa5c3334e8d86ce 0x27ee53e89fa9d1f 0x1c8c11887951129 0x1bbc32c860703fe) (w 0xc0c07f834a9d23 0x10dc2198d8c9d27 0x27ac17989469d2b 0x188428e86949d2f)) (q (w 0x189438b4e998c3e 0x187c0b84e9b8c3e 0x3a7e4ec8e9d8c46 0x17ca5e7c6db179d) (w 0x188c31085f500b6 0x3a8e2a889be9d43 0x3a5674a8ea593de 0x3a5a753c1ff1671)))) (q (q (q (w 0x2e3a74bc6050c12 0x1bbc50b4b8f83fe 0x39d2755ca2d1d53 0x10dc74d4ead8aa6) (w 0x1964447442d885a 0x27ac74e8cff1d5f 0x3a5c2a989cd1d32 0xf9c15d842d13e6)) (q (w 0x12c474a89e1086e 0x2faa216c4ab095e 0x3a563918a030b1a 0x10dc21686eb13dd) (w 0x390411b442d8866 0x39062008ea88867 0x188c30f846f0bbd 0x3a7631887789d33))) (q (q (w 0x269a758c22306b5 0x345a759c49b08f2 0x3ad625584af0962 0x2a1c13b83a10f49) (w 0x2b4419285d10046 0x1e4c3c88aad1066 0x27cc36a81d10462 0x3a6c4b081ff0606)) (q (w 0xdb421c837312f2 0x170430a82bb0886 0x8e4a38e9f0c06 0xc941fd827714c5) (w 0x283455683031d4e 0x20cc2e8879115a2 0x180c2e081d10f26 0xd6c6cb835c8873))))) (q (q (q (q (w 0x27ac5f989f2950f 0x3ac26cbc7390e5e 0x3a6e36c8b05061e 0x25e40ff8d970dd5) (w 0x98c21685e31d36 0x3a9474f82bb128e 0x18a42c183e4885b 0x1ce439d89eb1cea)) (q (w 0x27cc25884af0956 0x27bc36c8cdf0dce 0x3ad430182bb1d46 0x8c266fce9f128e) (w 0x25e40ff8d978872 0x258436a81d119be 0x3a7c30182bb085a 0x8c752442d928e))) (q (q (w 0x2c5c4ec4023885a 0x217452d84f91d66 0x1b7c438887915a2 0x3a5c36786230cb2) (w 0x90c1bb896113de 0x27ac15d823f06e2 0x3ab211fc02305e6 0x12ac25884af0e6a)) (q (w 0x187c3128714885b 0x27cc2168cdf93e6 0x1cbc11f86ea885b 0x10b64f9842d13de) (w 0x217460086291d3d 0x3a5c74dc6df10f2 0x8fc37589ef0d96 0xaec01182f313d6)))) (q (q (q (w 0x17fc74f423f885a 0xaec3658e9a9d2f 0x153c68b4e9b93d6 0x3a6c4f7873b1cea) (w 0x27ac216823f1d2e 0x12bc255802305e6 0x65473a40238962 0x12bc25586210e76)) (q (w 0x345a11fc6230962 0x12ac11f89ef0aa2 0x278211fc4b1095e 0x3a8c4f780231bf2) (w 0x8e01189e1047e 0x1fba11fc1b10b79 0x1c6c4f9442d882a 0x176c71485d88957))) (q (q (w 0x188c30f825d095f 0x1fbe29587f88963 0x38a650186cb148d 0x18842fa823b0dd1) (w 0x8ee75286d70c46 0x273439b85230d29 0x8ec17b82f9032a 0x98c310825d1d4a)) (q (w 0x8ee01186230c3e 0x160c0ce80ff1a51 0x1f4c34f8a549a53 0x3a5e0c5887c94ab) (w 0x98c4ec8a6b0bb5 0x99e311861f04ce 0x29ae3118621179d 0x2f3e1fc818b0851)))))) (q (q (q (q (q (w 0x18941cb83a90955 0x9dc2e844ab8c3e 0x297c211462584e6 0x3a6e2ff8eae94bf) (w 0x1cdc39689eb13e6 0xfcc4df854f139a 0x99c3758c6f12f2 0x8c4c782bb06ea)) (q (w 0x8ec4f08ea313de 0x3fc25585aa84cf 0x26fc011898f0576 0x3a8c4f78c6f12f2) (w 0x26fa133c26712c2 0x12ae39b89cd1a52 0x97417c82bb0dd6 0x27be011898f04c6))) (q (q (w 0x1a542a785231399 0x187c31086e1137e 0x1a5425586e28d2b 0xbe417b82bb13de) (w 0x8c4c7826304ba 0x74436a8d9685ef 0x26fa255c60303fe 0xc1c63e46958a9e)) (q (w 0x340411889ef860a 0x18d45568795064a 0x10ac5af87d50fae 0xea4369860303a2) (w 0x27cc4ec819d0dde 0x1cdc39584b1139a 0x263c15d89a90c2a 0xbe44a3823b13c2)))) (q (q (q (w 0x2584131802304ba 0x1b6454783690dc6 0x3a9413382f712f2 0x8ee0ce84288047) (w 0x1e8212ec6cd0dbd 0xcea133c1d90f0a 0x31f411842f78d76 0x31f636c86e28c2b)) (q (w 0x20ee5a0883b1875 0x1b5c2fa8ea10441 0x36b45698a629b2f 0x18846cb4a6383a2) (w 0x298a131c62304c6 0x18a449083b30742 0x12c44ec8a638da6 0x25844a3826313c2))) (q (q (w 0x2b4e4bc837306ee 0x1b8a577caef1d25 0xc9c06a8d059a0a 0xea436989790606) (w 0x2b4c4c7837512c2 0x1a5c4f58c7d19be 0x365e30f86210046 0x1ecc5068e93137d)) (q (w 0xfcc1ba89611b2e 0x27ac66f8ad3131e 0x187c31080230d2e 0x3a626cbcc7d12f2) (w 0x2fcc74889d90392 0x98c16889e103fe 0x263c1f98d97128e 0x1a5c4f58cdf15a6))))) (q (q (q (q (w 0x25e430f86210046 0x273230fc6eb18fa 0x187c39d86978a9e 0x1cb434b4ad3937e) (w 0x91a34bc9bf0c3e 0x7fc2d44cdf8392 0xd2c06087868b53 0x8141818ea7064e)) (q (w 0xea45a48805124a 0x1d6c5b986ef0da6 0x3aa44498a131136 0x7dc5a440c187e6) (w 0x188453585f512f2 0x337c2e84a6b8c46 0x17fc74d82d1128e 0x8c36885c10c52))) (q (q (w 0x1bbc50b88931066 0x251c0f28e988047 0x3040ff89d912c2 0x2dcc1a781f70046) (w 0x1cdc4f58a171136 0xfcc07f854f139a 0x1b644f08979137e 0x26a437786e90dae)) (q (w 0x27cc569898f0c3e 0xb4474d40238d2e 0x98c4a383f313c2 0x263c1b4837512f2) (w 0x8c34b89f315a6 0x1a544e6873713d6 0x3044f049bf8c3e 0x2dcc4bc8a6b19bf)))) (q (q (q (w 0x24944a3888d06de 0x26fc4b083a91242 0x1b84569898f1352 0x1a5c4f986ef0046) (w 0x1a544e6873713d6 0xb4474849bf8c3e 0x98c4a383f313c2 0x263c1b4837512f2)) (q (w 0x8c34b89f315a6 0x1a544e6873713d6 0x276474c81c90c3e 0x17d466f4263937e) (w 0x12c41b7823912f2 0x276474c826312c2 0x273439b89eb137e 0x27cc01186e10d2a))) (q (q (w 0x187c569898f0d2e 0x8e4d486230c42 0x355a131c1c90645 0x221c4448ad1106a) (w 0x20c2258c5c11102 0x107450b461f9d56 0x215c44b89250d02 0x20f456888411426)) (q (w 0x188637786590c52 0x188e316862b0ef1 0xc9234ac45310dd 0x3aa234bc1d10daa) (w 0x398c49249478f86 0x3aa455c842292c3 0x17040e88e3c92f3 0x3646b3498f8da6))))))) (q (q (q (q (q (q (w 0x26fe64187a09353 0x14ec4e6c03303dd 0x35b42e7453b8bbe 0xc1419249d98ba6) (w 0x1614331872093c3 0x27ce06f846693d7 0x14cc18b81071761 0x2b4e1f68d0694d7)) (q (w 0x135626a865f0d09 0x2ec63d081fd0e91 0x1c1a66fc2d10845 0x1c226abc6f10ab2) (w 0x11326b6c6f30742 0x9bc3bc4d978356 0x398e3778bd29c7b 0x1e2a6efc19d1bbd))) (q (q (w 0x12e433f4e918f3a 0x21cc509862f0e0e 0x3a9274cc87910ba 0x3a4410440238046) (w 0xfdc1f687a49d23 0x3a866018a169d3f 0x2daa751c7351bc1 0x1a9c2f44b6b81d2)) (q (w 0x3ab632c8bd31d4b 0x3abe14c82a10bd1 0xc92686c3011a19 0x1d6c2118b390452) (w 0x3a9a758c7dd16e6 0xc5c0694eb387e6 0x3ad60fa824881a7 0x16f2566c19b1599)))) (q (q (q (w 0x18d43844eb78352 0x8dc149820a9d73 0x1a411b4ebb8466 0x3afe02382329d7b) (w 0x31fe1e7873518fd 0x3b0638d86ed0e41 0x8d2379c6f30e11 0xfcc3914ec385a2)) (q (w 0x7441d383229d8b 0xeec12a87cc9d8f 0xe940ea83228777 0x3ae61d68eb88f9b) (w 0x214a114c2291875 0x18f434e4ec9843e 0x1bce1ce86f29d97 0x3b3623d81fb0ef1))) (q (q (w 0x2a9a767cdc10f41 0x17e2768cead188a 0x340c1ae4ed3843e 0x9a2681c6b50dda) (w 0xd7c203840b0386 0x33f21aec02306ba 0x8411b4cfd803a 0xe941914ed5803a)) (q (w 0x1bdc65d4ed78396 0x3b6633087269977 0x74418181cb1429 0x3b6e04b805c942b) (w 0x3b7637b83830e49 0x3b7e16482bf0f41 0x18561d283990c29 0x1e824f0c3a113c1))))) (q (q (q (q (w 0x1c1a1f5c3eb07ea 0x98c6344ee18d56 0x98e31e8a93072e 0x31a60e281c306b5) (w 0xec60e583b10645 0x17b2771c281088d 0x1af42ec45ed83fe 0x4060808c9a9dcb)) (q (w 0x9a264dc64903dd 0x8c43442698046 0x1026011840890d3 0x2c4a433c02310cd) (w 0x8c5b24b138046 0xf2601183c896cb 0x2c925bec02316f9 0x8c5bd4b258046))) (q (q (w 0xf0601183c096f7 0x2d625ccc0231731 0x8c5ff4b598046 0x2fe60118bf897ff) (w 0x2aaa606c0231819 0x8c0d34aab8046 0x4460118110834f 0x2c9a62dc02318b5)) (q (w 0x8c20b4b278046 0x36011800c882f 0x4a552c0231549 0x8c00b40138046) (w 0x35760118d5c802f 0x2d3269ec0231a79 0x8c6094b4d8046 0x2a060118a809827)))) (q (q (q (w 0x38e2703c0231c0d 0x8c6914e398046 0x2f9e0118be69a47 0x2c92011c02316ed) (w 0x1cf46064b778b8a 0x3ba6006885e9dcf 0x1a1a775c10906b1 0x1d1c1dc4eed85a2)) (q (w 0x3400b882e8773 0x3bc600b88249ddf 0x144c2848e39001a 0x5c0098ee89de7) (w 0x78432085da9dd3 0x3400b88149deb 0x112c2038a809def 0x2a046384ef988a2))) (q (q (w 0x31c677c83c318b6 0x1c3a77cc5c10ba1 0x1aac192470f8752 0x340098ef09df7) (w 0xe641d287a49de3 0x3bfe1d788c29dfb 0xcfa780c19b1139 0x174a781c1c50382)) (q (w 0x18a42ea4f058b82 0xb7c17582688bab 0x23a2784c2491e0f 0x239a785c1a5035e) (w 0x37244524f0d8356 0x3a360f28e8c9e1f 0x3c46209841104d1 0x172789c5c11c5d)))))) (q (q (q (q (q (w 0x62050c20f0142 0x3c5600680170026 0x1a6a2afc6f10abd 0x75419246f18a3a) (w 0xb0c2114f17874a 0x3bde0098ef69e33 0x9a2777c0131ddd 0x305c1344407880e)) (q (w 0xa641044c178792 0x3c6e028817a8413 0x24c2786cf0d12e1 0x3baa78ec1c119d2) (w 0xb9c2044f1f8426 0x101e20584069e43 0x3c8e083810910a5 0x2ada792c6610e45))) (q (q (w 0xa140fa4f278826 0x3ca61248cb5017a 0x1b6c7188be90b0d 0x165c2cc8ee88b0f) (w 0x3cb634782489e57 0x3a3e3918e8f0845 0x3ca603b851f1e51 0x9a25a6c73d1699)) (q (w 0x108a5b3cf1116ce 0x19843404f2f99a2 0x3b9631e8ee49e63 0x7d41234f339afe) (w 0x10445554f359d06 0x3ce616d83c09e6f 0x3cee08481071361 0x6279ecbe90be9)))) (q (q (q (w 0xd7420b4019820e 0x2ee21aec30f170a 0x2e3279fc33d164e 0x28e44924b8d83c2) (w 0x3d0633585f49473 0x3d0e288851b1199 0x23327a2c5230b79 0x1ac65c4f478b32)) (q (w 0x3d263988d7e9973 0x9a2601c6591805 0x12a42cf4f4b8c92 0x2de65bc8bb69e9b) (w 0x3d3e2ed84c90ca5 0x8927a8ceab1101 0x1f744304f5380b6 0x1c8c32b85f49eab))) (q (q (w 0x261c42983f3042e 0x3d666688f309eaf 0x23aa7adc72b0dd5 0x341a475c2bb0392) (w 0x35de37b83091aee 0x9a27aecd311875 0xcf41a1831103ba 0x32e61748cb89ebf)) (q (w 0x17742ed846b08b1 0x1ba460386b705ee 0x80c2f44f6183ca 0x18bc74e4f638cba) (w 0x3d9639686ea9d3b 0x393a7b3c6351cc1 0xa743914f698d4e 0x3db609c88cc9ed7))))) (q (q (q (q (w 0x3dbe34384d70d01 0x66c15d8c8f0491 0x3dc611384250846 0x3d027b9c5131331) (w 0x3cba011c2690046 0xb0c7984f2f87ee 0x1274272848c9e63 0x4d44d84f758932)) (q (w 0x142428988cc9eef 0x3dee3618b249ef3 0x17727bec3f71cd9 0x36ac61d4f7f8d6e) (w 0x3e0e0e48dac9f03 0x3e1608381091049 0x23327c3c3171361 0x104c1b14f898a1e))) (q (q (w 0x161e10a85871f17 0x108228cc5190b79 0x4e40ae442187ce 0x11fc23d8e7682bb) (w 0x2b445168ed09cef 0x67c16a84289da3 0x3e3e04f80ba9f1b 0x2aea2c3c6db0b0d)) (q (w 0xfe455342c18582 0x290616a8a409f23 0x9a20a3c149028d 0xd8c36283151e82) (w 0xeea7a0c6db1e22 0xb3473643bb84e6 0x1c627c9c3ed07ee 0x379c4944f958792)))) (q (q (q (w 0x3c842254de78382 0x652790c1a316ca 0x2b4426e4d2b9a56 0x28560e78a149f2f) (w 0x179a7ccc2a91549 0x1e6c7cb4f9b8d5e 0x7442e888391062 0x19427cbc3030b82)) (q (w 0x1e3476f4f9d8f92 0x3bba7cfcebb046e 0x3cac6dc4fa18b2e 0x3e8e0d5872f0f92) (w 0x3e961b9836d129d 0x1a8e19186a310d5 0x9a27d3c6690b35 0xa1405c4fa9982a))) (q (q (w 0x3eb60d588e29f57 0x3ebe4ac8c0712c5 0x1a6a2f8c5f112a1 0x197c7b44fb18cd2) (w 0x32ec39387250cc2 0x176464d85dc9977 0x3da616d84489937 0x2b1e5638a810499)) (q (w 0x11ce23981e71c31 0x17e2756c89b1d59 0x86c7d44fb39e7a 0x101a7d4c6db06c6) (w 0x14747654fb599ba 0xdac1068f349d97 0x34be6978d3c9e6b 0x2cd27d3c4851f4d)))))))))) (q (q (q (q (q (q (w 0x142c7d84b3588d6 0x3ea67888fa89f63 0x1c747dbc64504d1 0x1c6435e86fd1a2a) (w 0x2f461728bd09f73 0x9a26e8c6691ba1 0x180c77c49119222 0x2b627ddc8371df3)) (q (w 0x2c2c2128fbd9572 0x64c4684fbf87e6 0x3f0e00481ee9f83 0x29b27e2c6fb0e35) (w 0x34541344fc7945a 0x34aa7e4c6bd0dfa 0x1a027e5c6bd0dda 0x2fec6d64fcd90b2))) (q (q (w 0x3f3e2cc85b297f7 0x1d3477e4fd18a12 0x3d2a7eac1f91fa7 0x3c444884f4b8dfa) (w 0x1c52488c71b0c92 0x1f0c5534fd78c8e 0x3f6e26289989fb3 0xf2438c8f4b0e39)) (q (w 0x3f761c483de9e97 0x3e2a7edcfdb0e29 0xa0c2ef4f8b8436 0x3f7e1618efc8bbf) (w 0xf41fa8dc107d5 0x10a45c08237074a 0xb443ee879b0856 0xc921f5c60d03a2)))) (q (q (q (w 0xc8430a43f58396 0x37060c98abe8c2b 0x3e2a7decfbd16a9 0x297c1934f8b8db6) (w 0x33ca7f0c30307e6 0x1b2c5a34cf38c06 0x379e0e38de6968f 0x3b2a6d7c7371b5d)) (q (w 0x1b3c7004ecb8e62 0x345636d8d149c03 0x6f231cc2710c71 0x1b542964fe38d96) (w 0x3f963028c008a5b 0x10b2310c5ff0c41 0x1b4c1c9442d88ae 0x263e2ff898e8727))) (q (q (w 0x175278bc6d51e2d 0x6bc5a645d58da2 0x35be3698d6e969b 0x2eda387c6d30e1d) (w 0x3d947b04bb78da2 0x31c61b58c709ec3 0x2c4a7afcd3f1ebd 0x185c74e4b139e06)) (q (w 0x188e30b86229d3b 0x105a73bc4571ced 0x80c14a44179e06 0x20ee301883a852b) (w 0x3cfa681c6c11a05 0x180c7cb4f3f9e06 0x35de1fd8d769f2f 0x13725fdc5ff17f5))))) (q (q (q (q (w 0x181c25844dd83a2 0x115e22b8ecc8963 0x393a766c1ad1e51 0x3b5430a4e4f8c36) (w 0x3b561ed8a968c2b 0xcf4794c6c70a71 0x3d827f3c3db01d6 0x68465c4f6186ea)) (q (w 0x10e636a84389973 0x24427cbc6d51f2d 0x1b5c6c249118792 0x3fa63968df89b0b) (w 0x16ca2f6c8410bd9 0x31627d0cfd11f42 0x165c2d94c598306 0x226c3578b749fd7))) (q (q (w 0x2dd632c8aa718aa 0x3eda62ac5111ded 0x3ede38c871d0dfa 0x2e341344fed8792) (w 0x244648886bd0dfa 0x36164ae8d8512c5 0x3e427ddcfbb0f71 0x15142f64fef8b22)) (q (w 0x2b443cb84dc8bdb 0x1b641b68d789fe3 0x1ad436083629fe7 0x3d1e2cb8f469feb) (w 0x5fc0bd80a71ed9 0x3fd438d86471e8e 0x694488820d0826 0x24b41cb83a711b6)))) (q (q (q (w 0x166c2758672814f 0x85c02e80a10936 0x9dc34040a18912 0x3c446168b669223) (w 0x226c5568ae296cf 0xb4421483eb0faa 0xca21f5c1d107f2 0x11fc2a64ae3839e)) (q (w 0x3db67de8424985b 0x20fc4658549134d 0x3ef644d889516e6 0x151c2f38d311195) (w 0x17fc7de8aa70a8a 0x34c61f985c10cb2 0x35560ff8d55181d 0x27927dec6611575))) (q (q (w 0x3d1c2dc4ff78b82 0x3a9450b45b9834a 0x3fee3958df89ff3 0x3d7a7fec6511a45) (w 0x18044a14f5f964e 0x16da4dac9b51282 0x142470d4fff8b2e 0x17147158d8e9c37)) (q (w 0x38ae244845e9b1f 0x19dc6f3863d1c0d 0x328c13450018e62 0x342314ca3964e) (w 0x1c62801c013002e 0x3dcc24e50058d7a 0x401e3f684829ee7 0x22ea804c6d513b9)))))) (q (q (q (q (q (w 0xe6431c500b80d2 0x2ab441986a28c73 0x3ef43d246a383a2 0x3ef61cc83a51d3e) (w 0x1f3419181d70371 0x3f7c7de500d8daa 0x403e74f8f6c9f7b 0x18ac726caad1c99)) (q (w 0x163c21484a50faa 0x10547de8e9f0b12 0xb444e5899b0e9a 0x404655f83a50c1a) (w 0x404e4ee8fe9138d 0x3f363068e4d1f99 0x273c80ac72d0dc5 0x3c94730501793ea))) (q (q (w 0x1aac182841f0e4a 0x3b5c19483230c56 0x1e445568e4d145a 0x271a20fc2370f26) (w 0xbe280cc9dd202a 0x133c5a58c2f0c96 0x299404286c70a66 0x23e446d8f4708d2)) (q (w 0x60c0c581930b6a 0x82a17cc51f0836 0x1e743c5820b807a 0x10a41cc83a50532) (w 0x266214cc2d1157e 0x6a46254b4b8df6 0xfe43ea88f90856 0xe5c1918f6d155a)))) (q (q (q (w 0x406436a81d11f72 0x2744398892d0db6 0x16cc2bf897d0306 0x2744398851d0b7a) (w 0xa645c04c2f9ff6 0x1ee455687970faa 0x19c80883070652 0x272c0e886d500c6)) (q (w 0x174c35f8da28533 0xca431386af0e36 0x1e4c55688331c9a 0x2afc1cb8299046e) (w 0x18340e886d505a2 0xa64091841e8533 0x183439689cb1336 0x37e416886d503a2))) (q (q (w 0x30bc2f190172032 0xbe445d42998a9e 0x3a471542f98336 0x2fc234853f092a) (w 0x3ef447c874d1e8e 0x6b42da857f07d6 0x1a403388bb0a3e 0x27b42f1805f00c6)) (q (w 0x236c36a892d135e 0x302a1f5cabf074e 0xca409284290602 0x1e5c556876f0fb2) (w 0xfac11b87930f32 0x1b540e882d105f2 0x27744fa8c9913a2 0x106c36d829906fe))))) (w 0x17cc54f185e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,55314223014629288371585052),(17,609139345632452554493869236386),(19,7674638256168252850309),(34,13208337187768711176199),(80,72544072333835562562683015),(83,2821381865775824773001199877885575331150536757),(96,37783101291024869933637685),(101,837771247731761301),(104,1491011),(105,63475357754257671850197139),(107,1823994134915096582),(109,140754468380829),(128,1396163717401862163),(134,12215107735),(135,1080994217999245484),(136,633893309312739995191319216287),(161,65892360838755939798630540),(163,708130115659372115451963482134),(173,6383316631413488566420),(174,8080394567646874599564),(184,15839568098),(192,8191196642473344655502),(199,436884902009806879),(202,1121527164602957921),(211,77378373745326614956466321),(220,419247152002633912475140212974032112369668),(221,16845930644),(222,1693419988130340905),(223,130305886814344),(236,10773132750418941878276),(237,10773348923201055662084),(247,810742502202318980),(248,1026915284316102788),(249,1026919682362613892),(250,1026919682631049348),(259,10846928735012546469894),(260,10847144917140509089798),(261,10847144912193109417993),(272,819750800968704134),(273,1035923583082487942),(274,1035927981531652230),(276,886398317425758372751909134373),(285,1441205211435089968),(287,1153045213625196689),(298,1806001728584532012),(302,206716307046501),(305,762648444787387580319506276372),(307,262460819671553603842240454660),(308,102266259734690),(316,126034501461787381667758092),(330,108210298305266000844955695),(332,2821383229730023753655413409007095411166748692),(335,1396146124410445839),(337,4169428086951623770150),(338,128452426897000134244352014),(342,125356473065513),(352,33248928320056223494045713),(357,1441187618913361937),(364,277330607695589446404865884176),(376,72845455256526777146785932),(379,1112492474403037348),(380,23112570686733261054617785203462211452578086330388),(382,1080969475564830864),(383,15034212510),(390,14646976032994075500562),(397,175926223011871),(401,1387141674136010772),(405,3137905),(406,1711436584387518493),(409,8707894651363075236021),(420,1396149423549374502),(424,309519165813135867924619509791),(428,855785096552431766),(430,74355727132377067843403924),(432,828761848849604741),(453,761183107104956453),(455,981889732597473426),(456,1108009767241474203),(457,14020088513050473570349),(472,11363433064927097757716),(476,262462633392378466706752110620),(477,307041168638452088749129244700),(478,307041168527758110209454997532),(480,869298643609600157),(484,1139514621251829917),(494,549703412597448901392638066830),(496,1135012671898681500),(498,37783101313563761341874224),(503,11437445232199360462895),(506,93091568025196665124528169),(515,869299743725289634),(516,869299742987010207),(519,13208364209916567396422),(522,1842008532686258180),(523,74356022284786947610296468),(528,11806776430441095626784),(531,14130498728526183006240),(534,3763487110841554223108),(537,36574286156368385428193288),(540,10957829906074121445417),(553,565269),(555,17614360255194815450199064448174727207),(556,1135039063399170237),(557,216060880781411),(558,887298196832829572),(559,896305396087570564),(560,950348591616016516),(561,124804368744580),(563,178125984538628),(566,13758505093),(569,127008962322565),(576,1468220762757849094),(577,1468229558850871302),(582,126457663250566),(594,15053020595190753755202),(597,3800484172986658979881),(599,8707894651362471149736),(600,943345372953688209717109497897),(601,119860593524899),(613,108313439240333),(618,13577312602189103489072),(620,1026920227353051177),(622,7261835529744121302002566739337220),(637,123314603042287727034376258),(640,34156139369260885760835601),(643,1080983771162443888),(652,1153054010859167904),(659,136905707937961),(662,11363649242107861958661),(663,1837518131762454546),(669,584376917884746612275324223656),(682,111225344864159681416273961),(686,1801492083522560018),(687,126035128804232467466305562),(691,14698111124),(707,594281042772498319145079922838),(717,130857387475110),(718,13208364209366676987945),(723,9445872513898063012021),(724,37782732329121247551463465),(725,2398346975800010866710),(732,633900261816902501809832304760),(733,11363757332347545362452),(737,138554573168781),(739,15436906723),(746,107599010140684363212816420),(751,8707894651363545030829),(758,1052282282689999326292407148585),(759,1031448573509214404),(760,1139547607807819828),(763,8523422683936004055175),(765,4464580473187998277652),(778,3300654586388159899676609725969095097753706514),(781,13134604256868827963428),(783,1607853794032148542),(784,13245325257006199382081),(785,279807395833728110513388732462),(786,107598678058756990325727277),(795,13429734148748914294828),(796,2515296122367639840116399866781742),(797,13429788191944442740780),(806,1135039063399366860),(807,1135039063399366828),(808,1080994217999302828),(809,1135039063399170220),(810,1135037413527748780),(819,13503521126143398363182),(824,131957436235982),(825,131957436039342),(826,131407076245678),(842,107598382910851807952838677),(843,11363649245956354228265),(849,1032519373350983416720224755732),(857,15643388477438490722354),(888,1153054011731746992),(889,14020088509751603241019),(892,32039854985043497856811012),(896,138555311210682),(902,940872213290279993158461399100),(903,14020088505352482988085),(929,1751936540138848260),(930,170427993604127),(931,1751958533056086060),(932,1787965337157812228),(933,9445602263833815408807),(934,1823994134176776196),(935,3318039),(936,7748447747163028619411),(937,93091568047714663261249556),(938,126035128903311657187844116),(939,1711436585662906428),(940,3514653),(941,3547445),(942,1391642524783001622),(943,3318031),(944,3481873),(945,3547409),(946,14056927951404959334448),(949,3449113),(951,3514649),(952,3547417),(955,3318043),(956,262470492037476332793191841836),(957,3383583),(959,3514655),(960,3547423),(962,3252517),(963,419247151880939454853230208444748456411142),(964,3186983),(966,3252519),(970,3449129),(971,3481897),(973,3547433),(974,1769972931565568044),(975,262472305979671133941301526556),(976,1783483730447679532),(977,14499618272979467206722),(978,1819512527466643500),(979,1842030525603495980),(980,12876304794493026664514),(981,14942340130748496445506),(984,1787978535861379090),(986,1085498366039531569),(987,9482747897477018853405),(990,10920940922624901677063),(991,101167217836179),(993,3137847),(996,140752589529248),(997,896315842521899142),(998,11363649248705133256724),(1006,3547457),(1007,3219805),(1009,3252549),(1010,3318085),(1013,3252551),(1014,3318087),(1015,126035018222850515277332499),(1016,1801489334743490578),(1017,124826092304153396034289690),(1018,14610298737421724516418),(1019,224307217989731),(1020,15385134060406556999730),(1021,15532708012996233412658),(1023,3318097),(1024,15938536382617843548210),(1025,132505044287624),(1026,114852565098911132782436397),(1027,2810177),(1029,3449175),(1030,3514711),(1031,62871706577752443885592712),(1032,3285353),(1033,3318109),(1034,756685010740740136),(1035,111225344864161882050388047),(1036,1026900988382969956),(1037,2515281262251981717995589676318748),(1038,864771401797632064),(1040,12950091770787864870978),(1042,1134987379439861884),(1044,1080994217999302831),(1045,1080944183911415920),(1046,80273342496854),(1047,819735405523927094),(1049,3416421),(1050,3449189),(1051,3481957),(1053,33249260523574189116170278),(1055,3449191),(1056,3481959),(1061,1035908187637710950),(1064,13540387581146570522690),(1065,1008886589873487968),(1069,279807698323500495343442067494),(1070,3481969),(1071,810728206269186100),(1073,131957302001805),(1074,657604719426961424),(1075,8523251547150365327510),(1076,4422080338314117699579800034803847),(1077,881506399244266231986032812052),(1078,36574286156377732552196128),(1079,107598382910851808959569961),(1082,3121529),(1083,126034354072493372836585513),(1086,36574286156377731746758687),(1087,10872848518),(1089,1080943079768596521),(1090,1134992872366907445),(1093,15790975927630359339028),(1095,37783101322570960462135344),(1096,1859789),(1104,1139547611432755383),(1105,132506520920200),(1110,1013431975908991133),(1111,68915560935102388437680265),(1125,1396151622304178198),(1126,1117012568181407864),(1135,136905372475573),(1141,828755243457372197),(1150,62870599741582824055120008),(1152,140752589545632),(1154,90166799401046),(1156,1071983720276615343),(1158,1396163717603188789),(1160,111225344864159680141066285),(1161,7121271975400382447766),(1163,136905372475561),(1165,136905372786881),(1167,1108012517094137991),(1168,4612194980714644938793),(1170,14020088513050473963580),(1171,9445818463007295275182),(1173,1693419988130340967),(1175,1616859344019447902),(1181,1040455772025577638),(1187,1400688211173105726),(1194,1040455772025577641),(1200,309521886228262374873621823536),(1205,15369633990),(1206,9445818463005751771311),(1212,37783101291024319976538160),(1217,562997785868541983),(1223,107599010140683813456879657),(1228,9445872513900076630220),(1230,1153060608935755924),(1232,309519165702383328294594666525),(1233,127007553347720),(1234,563016480854663218),(1235,1612350795918647366),(1236,3456759802610970293228846919682433648594952196),(1238,9076622340864584368191),(1240,1116972980930379896),(1242,1035953269896061033),(1247,262463237744594295481530769412),(1254,810742502202318997),(1260,59156568563266547544185103954687098884),(1264,11363757363134139375652),(1269,1720442134777831503),(1271,2150190453584401461496005454520324),(1273,1459208065340842005),(1277,11474167580812160262173),(1278,139105000063037),(1279,9076653869361651949718),(1280,6936804533563372576901),(1281,210015110283326),(1282,1720443783440949279),(1283,210013029818430),(1284,2353039321721917269672125079879748),(1285,3383639),(1286,3383607),(1287,2547993),(1288,563003283426557983),(1289,3416445),(1290,51509734935509093791522631834990166022),(1291,1720442135448969278),(1292,828761848245551251),(1293,1396183508611162134),(1294,14094708639879789994006),(1295,1544786353395785750),(1296,8302039248048467902494),(1297,1711436585663037500),(1298,2056340),(1299,36574286156377732686512160),(1300,1396149973036736534),(1301,11437373172956055117855),(1302,3383679),(1303,3137917),(1304,37783211921961261162004511),(1305,14094073989),(1306,14094344325),(1307,16845807749),(1308,13614260143428863828028),(1309,2535603292889062664220725840937040),(1310,11363716799950764785693),(1311,1387154319325175837),(1312,279805582186631672750512799761),(1313,1157562001754161216),(1314,140754468921580),(1315,210564597842024),(1316,9150310206077084893214),(1317,3121473),(1318,140754200043689),(1319,11806208974137992675345),(1320,140753663434974),(1321,16711999672),(1322,176479468765246),(1323,4501428928088392564768),(1324,3121461),(1325,111225640025578959729721392),(1326,2548021),(1327,1391648023146627120),(1328,210015110414430),(1329,37783101291044110716018729),(1330,1720525),(1331,210015110414398),(1332,1873533183140954144),(1333,100615985537171),(1334,1720442134173589559),(1335,1720443783441031223),(1336,140754199945385),(1337,1396146124611698710),(1338,132506252263560),(1339,4612077867332318527519),(1340,4501500985682430394400),(1341,4612194981816908087334),(1342,2629943),(1343,1112492474403037332),(1344,869296994543542434),(1345,1679508),(1346,1441187618577842208),(1347,609136019573626447386241253544),(1348,140753663434912),(1349,11363739315200122454036),(1350,3023207),(1351,16711614647),(1352,210014103388211),(1353,1153060609002873020),(1354,140754199969975),(1355,846777897163399315),(1356,103366442524819),(1357,3121463),(1358,1153060609606557877),(1359,36573843258872980180303901),(1360,36574286156377732552065055),(1361,72544293960492768682025108),(1362,9445872479810987868322),(1363,1720437186975481918),(1364,13758939272),(1365,105015844151461),(1366,3416373),(1367,1153060609002676412),(1368,10367592619970448998420),(1369,13154623635),(1370,9334881264245931221125),(1371,7010591510958125162646),(1372,3137857),(1373,4058707070319363227680),(1374,4612109392530649776160),(1375,279804976653788186213557207060),(1376,37783212016545651845988432),(1377,1153058410314768553),(1378,9335178524913900683425),(1379,7121280983148990349448),(1380,1013406683718885509),(1381,1080990366486618164),(1382,36574286196931570010931217),(1383,6789217068525546537093),(1384,3383655),(1385,210014103412795),(1386,210013029883966),(1387,950360688727212182),(1388,210013029646387),(1389,129757741736132),(1390,1040432680804884615),(1391,8892402623948336406704),(1392,9445818464105330745541),(1393,93091567993669817861308421),(1394,37783101291024319976439840),(1395,140754468921532),(1396,36572293687334791498874900),(1397,8892199939422498898056),(1398,8449626707038980866180),(1399,26296534932603932728795168),(1400,4612235510911798231069),(1401,563003283292438557),(1402,563003283426680861),(1403,945894393376387046459726028838),(1404,11400650854583918886972),(1405,309521886338902304169849552916),(1406,11806353092076122857501),(1407,35061247115800046077214740),(1408,13154689157),(1409,1445719807655157791),(1410,1121500773102297223),(1411,2398324455052759318560),(1412,8449559153044570308740),(1413,2398346975799809458208),(1414,37783211921949166332772384),(1415,2531625),(1416,257511175503540295367743766536),(1417,74355727132377067642077332),(1418,140754468831428),(1419,15369781412),(1420,9076816018191502762162),(1421,11474437830878757224508),(1422,2271904730338006202848682145497134),(1423,15532901661179784798246),(1424,4501428926438655279142),(1425,8449437548707872874653),(1426,9298240002969432588484),(1427,1139514621721690274),(1428,10957874945921974403120),(1429,11363716799950899028004),(1430,15385147574505182167100),(1431,63145550647122476797166260155119534116),(1432,1121496924677243028),(1433,9224371956382669463709),(1434,139103590695117),(1435,886458763938104537795170590758),(1436,1396149973036736550),(1437,9224412492627606724791),(1438,114362363814021),(1439,14094465532919542431806),(1440,89464348029142593159110694),(1441,89464680070535919931039782),(1442,810733703222796349),(1443,1711436585998581852),(1444,1396151622304178214),(1445,9445872508401713111244),(1446,72846082535910472508784797),(1447,8855464076159572877366),(1448,37783433390982034291671069),(1449,1026913079789002789),(1450,287221736446443471758726266900),(1451,1153054011731607725),(1452,77380550699847784177729740),(1453,833265998501306502),(1454,309521886338974364513270726688),(1455,37783433354935644281241632),(1456,132506252247176),(1457,4612194962023282827317),(1458,77378373727307818400473245),(1459,4503148070054836992469201363058833),(1460,10603995231),(1461,15369216133),(1462,114852565098911131373248581),(1463,1441249191900200992),(1464,846777897297813668),(1465,3547447),(1466,34155991790803048599052326),(1467,9298240004069145542852),(1468,63145550647122476797166260155119796292),(1469,869298644079460514),(1470,851279847053607069),(1471,37783212016539602115731488),(1472,89464680070542517336350758),(1473,1121499673590669445),(1474,828761849185280148),(1475,1860038327513047062),(1476,1121499673590669476),(1477,1121500773102297238),(1478,1139536614974136489),(1479,11437445230550092947487),(1480,79170608898057),(1481,11806479192865823260701),(1482,4612231017760954220604),(1483,37783211921949166198513696),(1484,68009604521225754697244822),(1485,1396151622304055327),(1486,1121498017812709430),(1487,819741999438938135),(1488,8744621485983115149468),(1489,1720341),(1490,125909249327237),(1491,37782326356633689086279712),(1492,6936696435076882399379),(1493,62870636653085369849487502),(1494,77380587633869428358938834),(1495,1126035161940942995),(1496,17613609726801645310645872814238875652),(1497,824246153520529555),(1498,8080520668986331078804),(1499,14020088513050473963612),(1500,623979815286658158755778363540),(1501,36876406948852788856479785),(1502,11474397264393022095380),(1503,19647332212727234408218646),(1504,1031448573240713380),(1505,125909249663140),(1506,1212485),(1507,114362363977861),(1508,1441220604597764125),(1509,1720442133703827487),(1510,287228385538451353318900097044),(1511,175926222913567),(1512,72845455265533977341075592),(1513,1720442135448969310),(1514,2150128559605231334346751075393563),(1515,34156213156235533949059120),(1516,3137895),(1517,1121531562246545592),(1518,105565935476894),(1519,1121523316177813670),(1520,37783433336941040001228877),(1521,13171538285660035973180),(1522,126035128867289459990429732),(1523,633893309312739995191453434013),(1524,131957435981998),(1525,33551491928950896100589612),(1526,279807698323500495343442247728),(1527,1139547611097505976),(1528,13208620918393929523298),(1529,4612194981816907989030),(1530,1720443782971187231),(1531,12617996332615759978518),(1532,633898145016036472503902929055),(1533,287236245327382478658266857508),(1534,13208377720715449483334),(1535,633883637574137181230851162269),(1536,13577312604388730921008),(1537,13208422761659592663110),(1538,138549069316191),(1539,136905372737720),(1540,210022760923198),(1542,77380144655275140729553056),(1543,13208377720165559099433),(1544,1139548159779283132),(1545,76472859994754360032903313),(1546,75564874335441879278280861),(1547,626450254497965287935378170004),(1548,9445872513900143747260),(1549,13208377720715449483302),(1550,1108012517093875847),(1551,309520072839564499569741529136),(1552,1022418282630906004),(1553,1067447680156934276),(1554,9445602261633180622909),(1555,77380144655275690485457056),(1556,1130533264211607716),(1557,8301827554674377605256),(1558,103366958029716177836752903),(1560,9298023808193663434908),(1561,8449437547608159715461),(1562,1153045214563803169),(1563,4990067045959009042473805535396009),(1564,9076626847213997645974),(1565,13208364209916567396390),(1566,8523251547150365376687),(1567,8523251547150365401238),(1568,127007552766087),(1569,1139543212245655740),(1570,828762946816958503),(1571,6936718953624775065733),(1572,8855301943827497287845),(1574,14020088513049668231213),(1575,1121520015226888373),(1576,6494006103054195196039),(1577,10551960984264655495182),(1578,68010121075103512023670824),(1579,132506520928461),(1580,140752588628001),(1581,1139516821281816738),(1582,1108016365720871110),(1583,1085494518889906311),(1584,1720443782971269151),(1585,9297978754048064987190),(1586,9298194926832661831741),(1587,1950094376940470304),(1588,1107989974287311011),(1589,1720443782971244575),(1590,140754200043701),(1591,16711606441),(1592,77380587377132908953485472),(1593,14094443002827449352254),(1594,846777897163571333),(1595,7261894951168312449307894763348000),(1596,1080994217999302821),(1597,86867190407191),(1598,17181909175),(1599,76472970819338938235658408),(1600,9150454357554480742416),(1601,1787965339640979460),(1602,7748761916965816831669981474701348),(1603,495449289687171103),(1604,210013231210558),(1605,139104060145843),(1606,111225344864159682825683021),(1607,1116968032187777040),(1608,11806425149670160670752),(1609,940942028867007175288410374204),(1610,131957436063918),(1611,1026918033095172228),(1612,1117018059497611305),(1613,76473007717332334281031812),(1614,170428463505427),(1615,869298094457921700),(1616,1396161518378606614),(1617,9445872475962495828130),(1618,108202698242201285109932073),(1619,1720435537305067551),(1620,232751467765222564116929134614),(1621,14094344349),(1622,9150242661430939549736),(1623,1396151622304153631),(1624,981897982156210240),(1625,1396183508611162150),(1626,7674638256169058181253),(1627,58337607596435821894566047),(1628,6383334645262242160775),(1629,34897321281830441369981017766758135176786583257119),(1630,1396149973036711967),(1631,140754468626620),(1632,115758115495227372037423126),(1633,107599010140684363347304516),(1634,299616552193046381218226233373),(1635,1711506404651393084),(1636,1711436585461653564),(1637,14020088509750529458235),(1638,14020088509750529450013),(1639,1711436585461653596),(1640,210014908588079),(1641,210013029539887),(1642,74960485212607560323203220),(1643,140754199961769),(1644,342311506240749574),(1645,106115154485405),(1646,9334921796642577686697),(1647,11806425149670295044137),(1648,139104933036273),(1649,36574286174413574290292804),(1650,178126320082948),(1651,107598678076773038438522948),(1652,1139516820879220900),(1653,107598678058756989990314020),(1654,25636462686),(1655,210013029670971),(1656,389329884951174371177438968872876080545810),(1657,13134545706772720951337),(1658,1441220604597854240),(1659,633901773527669405504108732564),(1660,108312969494662),(1661,11806479192865621934111),(1662,10920940888539839766533),(1663,1026940575633997924),(1664,10920940921525859852293),(1665,14094442976987919335518),(1666,17181909140),(1667,210014103388219),(1668,1396146124410372127),(1669,36574286183420773679251526),(1670,9076653868809680478247),(1671,2271899778577775274351287710793772),(1672,15053047628335000698926),(1673,14905446628855839596585),(1674,1085494518957400239),(1675,119860593524822),(1676,136901547171997),(1677,14094344339),(1678,1724914395572043808),(1679,36875705778900111823470621),(1680,237502699651134),(1681,9335115446478148223133),(1682,114362498031751),(1683,132504439890055),(1684,436896996973273136),(1685,115461603292201560465743966),(1686,1720506457483100222),(1687,633901773564567400001813487778),(1688,34155954888303853835837493),(1689,1616826354777866278),(1690,14942340134597927993410),(1691,14610298741271156064322),(1692,1108018014988132518),(1693,1932061833804546056),(1694,1085473625552068770),(1695,103366442524835),(1696,99515802632220),(1697,1153058410314866869),(1698,72845455265533976401526924),(1699,1715907196182986784),(1700,74357461319984127709347974),(1701,13960265861),(1702,1153060606586691772),(1703,255035295425001063863829135382),(1704,115461875736723),(1705,37783101291044111387123753),(1706,34155954888290109269286934),(1707,14020088509751603486811),(1708,140754199961781),(1709,72845455265533977341075596),(1710,6789217068525882196125),(1711,136905707937973),(1712,16711606453),(1713,1468220762757849127),(1714,12885696576),(1715,421967749342159459622661963987299036446724),(1716,13208337187768711651407),(1717,74355948497810652570968233),(1718,14020088509751603191861),(1719,14020088513050138124341),(1720,94569275629716),(1721,136905372475576),(1722,1153045213557817503),(1723,4280140074941199900727),(1724,1139547611433017528),(1725,126458804101254),(1726,1139548160853377249),(1727,1153060609606951141),(1728,107603142224867673034735684),(1729,7010591510958125006983),(1730,76473745397935297656569908),(1731,7342560826347343609896),(1732,14093821435703349223455),(1733,68915560935102388437680260),(1734,140754200355000),(1735,8707903660211597377704),(1736,129757876101316),(1737,52896666541324006669254792),(1738,1720443784515035223),(1739,77379554359468630784475295),(1740,13577600837514064396392),(1741,1121527164602982497),(1742,140752589160593),(1743,14130714927699797540944),(1744,36876406948852789460844624),(1746,1876178),(1747,1035925232349929606),(1748,1153054011597529264),(1749,197370525368382),(1750,107598678099293235598630948),(1751,1121528813467713696),(1752,1720453),(1753,1396151622304153622),(1754,4612194980714980483113),(1755,257522057164172478927826354196),(1756,1121520017173127328),(1757,170427993727007),(1758,1616828004045307942),(1759,1612350795985772611),(1760,279804976653788186213557182484),(1761,846777347407683732),(1762,1286277),(1763,139104395993310),(1764,123709957603473),(1765,123709957578897),(1766,131957436063921),(1767,1441187619047702557),(1768,1108018014988288207),(1769,68009715161149554038136982),(1770,1612420614974136387),(1771,136905708413153),(1772,15369650324),(1773,9445746389465640984721),(1774,228706539700328),(1775,11806479210458210877493),(1776,1153060608667033757),(1777,864791189852258327),(1778,1153060609606557853),(1779,139103590178928),(1780,991299),(1781,15504023716),(1782,15839568036),(1783,1441220604597878813),(1784,2924853),(1785,302092432050332777926875299860),(1786,9187347846801680384148),(1787,1396149973036736543),(1788,17181909223),(1789,19647332235249081641074710),(1790,11806208975237504303121),(1791,136904298733752),(1792,11363739317949035880468),(1793,17181909188),(1794,131957436039345),(1795,633901773564598946088650817693),(1796,123709957972128),(1797,1876116),(1798,11275083816),(1799,1441187618913443871),(1800,125909249466501),(1801,8523251547150365376678),(1802,1212563),(1803,1153060609002479789),(1804,127008962543780),(1805,123708950970527),(1806,1139548159779283125),(1807,1441187618913443888),(1808,11474424316780132057138),(1809,131407076262084),(1810,262470492037476332793527459884),(1811,7564011834922329391249),(1812,563016480854884414),(1813,1040440926202380420),(1814,9335174030110768922792),(1815,7261830578286269596025549368918022),(1816,1040457421293019305),(1817,1121496924677243037),(1818,1396180210076278806),(1819,99516138307731),(1820,123709689569415),(1821,10957861432924002074662),(1822,2150158270771006118243477641109550),(1823,828761849185247365),(1824,14093875484396838379551),(1825,132506252222621),(1826,945865335302799494),(1827,132504305672328),(1828,1396163716931960851),(1829,13577312602188096593959),(1830,126034501659974902867107860),(1831,3969690555134157295794631275832246199942234148),(1832,950360688592978068),(1833,1396163716931960863),(1834,15369658532),(1835,15532653963203970875430),(1836,170982246301758),(1837,1400686561704026167),(1838,210014103625815),(1839,68010268423848631332905102),(1840,262472003526792244406432153644),(1841,1720443784716410974),(1842,1121532109115932726),(1843,1121497473627242550),(1844,1139547611097129129),(1845,13288669317),(1846,262460819745340580137078677510),(1847,15369273492),(1848,13221265494),(1849,1720435536634175550),(1850,1008926177124515936),(1851,262474421489161483201370275844),(1852,13208364209916566986790),(1853,1022632168259496368033604354070),(1854,1072180899670766655730818007062),(1855,549495783079452719),(1856,93091568209844249846685716),(1857,828759099802173573),(1858,140754468831411),(1859,1067448230181314708),(1860,13909394532861196697679),(1861,864795044384989340),(1862,1031427681043259561),(1863,63478060952963170955203656505872597052),(1864,262474118076930293647676858374),(1865,1396163717401862197),(1866,63473172402018691619650015179443634207),(1867,4464634540573453582367),(1868,933444573054567718107344601165),(1869,4612194981816908103728),(1870,309519165997544756919495245870),(1871,1819512527936544812),(1872,945894393044345653132953960510),(1873,1139540463197888669),(1874,13208422760010325221414),(1875,11437445230550093045801),(1876,1720443784716410942),(1877,1860055373164896318),(1878,130577196896100666317717542),(1879,13208337187768711503919),(1880,8782570580117619737042018246213673),(1881,11437445232199360487465),(1882,564555066070044689668406050948),(1883,1153045213624918161),(1884,114852565098911131977130029),(1885,6004321182859828938078344638955526),(1886,10920940892388331913233),(1887,89464347894028006462652423),(1888,14094452012774811615326),(1889,89464680084053315413131272),(1890,1720442135247331383),(1891,93091014645392451370721300),(1892,69823731048340407547101280),(1893,1139543212245655728),(1894,564568666633107321234807562385),(1895,262474118076966323544475885574),(1896,1022594089789610313059901694046),(1897,9076838540037124972679),(1898,1139511872942481555),(1899,11363487112520941248532),(1900,1720437186371239983),(1901,59847953106111429574983815),(1902,210013029638203),(1903,14610330271413866733609),(1904,14020088509751603462195),(1905,71635976111166526131118240),(1906,1139548710609133764),(1907,72846082535909922618753184),(1908,981897982156111924),(1909,7010591510957521100935),(1910,111225344855152482161532969),(1911,981897982156128310),(1912,1135026966690889852),(1913,1135030815786934396),(1914,1085493419445690537),(1915,981897982156013608),(1916,107598678076772488547999780),(1917,11363748355934951743524),(1918,14905446628856040955950),(1919,6198808639032118452264),(1920,702640711069343772),(1921,101167217795220),(1922,107598678058758090038738980),(1923,1085469776657326242),(1924,72844643581776435227148424),(1925,1013398437381013534),(1926,7121262956101197283358),(1927,8302034724656288956432),(1928,860288145685758111),(1929,7261830578286269609536348251029510),(1930,981897982155915292),(1931,11363649248705133297709),(1932,11806425149670295044143),(1933,67102393472023290715431047),(1934,869295345544487036),(1935,7010591510957722427527),(1936,633883637721715633571864240285),(1937,8264965591174996852832),(1938,1720442135448633391),(1939,6789226074075533926550),(1940,1466516),(1941,8302039248048468779060),(1942,77682376317336683294261384),(1943,14094753691269427855407),(1944,13577312604388730609711),(1945,1153060609002873028),(1946,564558995337248886891071504553),(1947,860288146021327007),(1948,7121294490099581730973),(1949,9150409306713055330424),(1950,74357793383910846921818278),(1951,475426708082689692630238068884),(1952,596756921153919078720158818454),(1953,9150598490336890331256),(1954,1153054010858799249),(1955,9150598493085333971064),(1956,1139548160853319905),(1957,9445872502350774812829),(1958,122609372602526),(1959,76171182104325591294902436),(1960,1715940185089040446),(1961,1035937327917416615),(1962,3023169),(1963,4259777209154441980996413533151751242521509943),(1964,115465993126336620609208367),(1965,139104932995256),(1966,11474370266987869544486),(1967,76471347307691621823561876),(1968,1121522216397611177),(1969,108203030288100962167349295),(1970,139104932864184),(1971,20771398479259925756917312190813782062),(1972,77378373754336014710988969),(1973,1720442132025958439),(1974,287230501269325153310246961172),(1975,13577312604388730724400),(1976,6490985142511261020686338528624700),(1977,633901773896658352168423161992),(1978,126456991645830),(1979,74959267587872811111186552),(1980,1117016417277452408),(1981,9298240002968425955524),(1982,2150096369234905888835677150568454),(1983,135805055565988),(1984,36876296250373398803759142),(1985,107600485893726007131431013),(1986,9297983259302731743356),(1987,9150409317707030757496),(1988,74962293160180313788874872),(1989,8523220018653901873302),(1990,11806425167262682431505),(1991,62871780364728738858016904),(1992,14093821435703147896863),(1993,2292174748148336360236650099695622),(1994,9445872513895646904477),(1995,32644797613767974375989252),(1996,9445872481460993532066),(1997,13208364209916567142451),(1998,77380107959970118879248544),(1999,402913099930024543022337191212044221743110),(2000,77379554427030321373634614),(2001,76473745582590033768210484),(2002,1121502422502916148),(2003,132506654990502),(2004,41543060570417834259477853543242899606),(2005,62870636653088118829883534),(2006,8301904120267162320926),(2007,9187307310002356355124),(2008,1153054011261837488),(2009,9076879075184429351078),(2010,76471679394125893476884642),(2011,9445872508948784201890),(2012,633901773749088904825158426786),(2013,93393799696300595745202212),(2014,1000289707808124493122297569312),(2015,3468280652822214918176),(2016,1008892084880941089),(2017,810742502202318983),(2018,139104060399804),(2019,1860053722622074935),(2020,626473529050466815860840693922),(2021,14094443012725268029534),(2022,279807698323486957053413761044),(2023,1153045213625311391),(2024,140752589545631),(2025,2150098845719558045365482201071620),(2026,144290691023950803611259243151416832868356),(2027,1153060609606852813),(2028,1400681613432176702),(2029,9445872513900076630225),(2030,7084410015749225414812),(2031,122105677222655503727239217),(2032,35061247115800046077345812),(2033,1693422187489140777),(2034,13577348635934797389872),(2035,139100570427549),(2036,139104932913377),(2037,1153045214363517087),(2038,9445872508947844579485),(2039,14093821435702678134815),(2040,8621046651157975999391358970568708),(2041,1139547610023469239),(2042,1130507972356915350),(2043,1117019159478968419),(2044,945894393044345653132953894950),(2045,139104932995303),(2046,626470203840213424454034014365),(2047,1153045214363123871),(2048,76473450461726246408888477),(2049,124809201172684),(2050,140754468757692),(2051,1824013929413140486),(2052,1117018059967471669),(2053,1116971880478482441),(2054,51177428023221085793878941840464576518),(2055,67128366809123975659019971189421637652),(2057,9335092958163335151712),(2058,139104933036257),(2059,9335160518754815574112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe44be86d70531 0x252c7f4893e8533 0x25947f4895885f3 0xa662a782f90532) (w 0x326c14380331ae1 0xbe62378b170bb2 0xa6614c83eb8b8a 0x310a20fc5311199)) (q (w 0x16d23ccc63d1b1e 0x38c70a4c0b8a22 0x4240368eda985f 0x1b9a621c21f0912) (w 0x3fcc4ac4c4b86da 0x37e264dc94f12a2 0x1c0c2a78d719486 0x19ac34d4d8f8532))) (q (q (w 0x11dc5808ba49b47 0x316c21e8da29c2b 0x1b6c28e8a891f72 0x3ee64968da38e6a) (w 0x23e43e48f470b6d 0x264c4e887351492 0x22ec0d88d9ca023 0x404407c812500d2)) (q (w 0x264c4e887351296 0x277464c86a2a033 0x11341708aa4a037 0x1da41f5901a85c3) (w 0x25947dc89f52032 0x264c4e887351296 0x62428f88ba889b 0x274439a90110b7a)))) (q (q (q (w 0x1134552c1831326 0xa646c7897d0a9e 0x7140e1835e8533 0x363e28f8eb6889b) (w 0x3a7c2128fdf0851 0x3ee6074887e9d6f 0x3f7e03f80e902c9 0x406e2cc809f02fd)) (q (w 0x2ebc6d880ef0a71 0x114280ec6fb0a62 0xa627ccc44b1f32 0xa1c0fa42998aa2) (w 0x40861238e83203f 0x408e1b183e71ed9 0x2742154c2a904d1 0x409614c854f18de))) (q (q (w 0x4094813c54f12e1 0x40a63968cd6a04b 0x1afc37d8a651199 0x29945cc83dea057) (w 0x1b14363831512aa 0x1c541458f1106c6 0x1b6c7e8902b0e32 0xf7e814892d042a)) (q (w 0x5ce544817314a1 0x11c423980751ee5 0xf7c7e88f3b2056 0x1bb45e54b99a052) (w 0x5cc5cc4f738e32 0x12144aa417387be 0xf7e38c90052056 0xfe418d8b031ed9))))) (q (q (q (q (w 0xe5c581c18b0b22 0x25940b988f907be 0x2820b9d0291326 0x2a8c07489b1195a) (w 0x386c81589fd0143 0x29c46d81a51766 0x29e8148227074e 0x386c81580a10e35)) (q (w 0x40a411381a51766 0x25546d88e2a8143 0xf7e36286c7062e 0x28b45568f252019) (w 0x2d543e987d50d56 0x1b5446d8193084a 0xd8c4ee80a107ce 0x3c407e80a70b0e))) (q (q (w 0x26bc4f682150db6 0x40a449683df13ea 0x4247dc8f3a9547 0x24b41d380a711b6) (w 0x95c75a40a7a052 0x22ea5d9ce051733 0x17c030824905d2 0xc8c092900d0392)) (q (w 0x28b4556876b1e4a 0x1f4c3ea87d70d56 0x1b540c9842516aa 0x27741f38f1111b6) (w 0x1b6c2c383630142 0x24b44d789ed042a 0x286053902913ea 0x36c424e85311ef1)))) (q (q (q (w 0x282053c47100ea 0x151c09240a19546 0x1f5c811876b1547 0x9247b8819300be) (w 0xf2413e828311b6 0x3c4436a80a1072e 0xd8c7c589dd07ce 0xf7c0538f3b0b0e)) (q (w 0x264c49682150db6 0x286398902912ca 0x1af464a882913f9 0x25542cd8aa90936) (w 0x26c465684891c62 0x30bc10a8227014e 0x2c0c81483a711b6 0x5cc39880a111f2))) (q (q (w 0x28681489651326 0x40940508fe912f9 0x1cbc66b40a18532 0xa0e2a789d082e7) (w 0x30dc2fa43df82e6 0x1b6c38c90050d82 0x12c7c34587842a 0x2b1c55b835b1d06)) (q (w 0xf0c62d842f087a 0x1b6c1b58da30b0e 0x24b439a8c71042a 0x36320b9c3df02e6) (w 0x25f41efc3770e5e 0x28614c80a102e6 0x3a120b9c2cd1d3d 0xa6636086c7175a)))))) (q (q (q (q (q (w 0xe6e1cd83ab0f49 0x5ce21281730855 0x190c53286bf1af9 0x5cc1288efc8757) (w 0x20a63a685879d6e 0x3b6a050c5510141 0xfe47b64ac780d6 0x30de1828326975b)) (q (w 0x35f6237851f0939 0x1afc2998de501dd 0x11bc39a8da50a7e 0x38ae071885e9b47) (w 0x348c09b8e270ca1 0x4de17482dd04d2 0x26c4174c0e31751 0x348e07189b09753))) (q (q (w 0x1714713cf3d17bd 0x1b5c12482dd026e 0x214c10b824905ea 0xe5c0e48fdf05d2) (w 0x4de48c83270652 0xe94191826d0855 0x38c62348f4685bb 0x22ec28f85b5093a)) (q (w 0x3482741cfe911f2 0x283c7494d2196e6 0x66c6478e82941f 0x27444c982270306) (w 0x2b740d28ba89d07 0xe5c1d382bb11b6 0x23e47418aef0852 0x2744053834506f6)))) (q (q (q (w 0x28343e983f30a9e 0x3fc2a889931196 0x401c77e4add8142 0x334c01d84e30a9a) (w 0x4942148727140e 0x62c581859102de 0x20343e9889b15ba 0x28345b9876f0efe)) (q (w 0x178c46583f30f8e 0x264c4f680a101fe 0x11cc7ab4add8aa2 0x1a7c36a90130b8a) (w 0x234403b8137185e 0x60c0cd81931166 0x1b8c521872d0606 0x404a581c7030dae))) (q (q (w 0x1a7c36a8f570b8a 0x30bc0d081371fbe 0x17c16a88d11166 0x4942148397074e) (w 0x405c1818b0315de 0x1f0455683f31ff6 0x28343e987c70ede 0x1cb44658b731136)) (q (w 0x1c0c36b86e31486 0x1d7c04a413781fe 0x334c01d84e3015a 0x49421485870e4e) (w 0x23bc0c5859102de 0x1dfc3e9889b026e 0x1f1c5068b730ede 0x290c4e588cb07e6))))) (q (q (q (q (w 0x3fec37190170e5a 0x3fc3818add0dae 0xee2a780a10aa2 0x2f3444d8397167d) (w 0x277474986d516e6 0x40446d185910802 0xf7c4e88735014e 0x2842a7803b0836)) (q (w 0x153c4ac403b8aa2 0x2b636b9015012b 0xee2a8803b12ca 0x277409bc6d51d01) (w 0x232c3e08aad07d6 0x264c4a5830301fe 0x2841a2837914a6 0x283a1efc03b0aa2))) (q (q (w 0x2a9480890190802 0x1544141841b0b42 0x1d7e1ef80a10076 0x1d7c3bfc72f1bf1) (w 0x34a44ac43df87be 0xde46c28f6505a2 0x25941a285e312a2 0xec1ef89330aa2)) (q (w 0xf7c4b2877f0142 0x3fb4463403b8aa2 0x2860e182150422 0x27421efcf0b1191) (w 0x3544ce475f8aa2 0x2b762538f4c941f 0x283a581c6bf1b49 0x283e01d80d51c16)))) (q (q (q (w 0x167a59fc55111b5 0x3e9c29c81a50a62 0x28459f8a511512 0xec06e80d5141e) (w 0xfac4ce40a18ebe 0x5c22e4a0f81aa 0x11dc23a84b30026 0x1b0c68a8fec88ef)) (q (w 0x154429c897d125a 0x37406a8a0f167e 0x18c4144a0f8076 0x20a606c80df023a) (w 0x4082050c0a1141d 0x153c0504a0f85be 0x122436189548143 0x21fa4aac87f0a72))) (q (q (w 0x25522fbce0b0bee 0x3542a8897d125a 0x2f747fe49558076 0x233470981090cde) (w 0x1b0c2988ad70bfa 0x87c24484690d8e 0xfac43f853f0a72 0x25f449688db0db6)) (q (w 0x3544aa837f0aa2 0x1d7a1f5c03b01ba 0x153c05083eb0e62 0x1c645818cf687d7) (w 0x6bc7cc475f835e 0x132c20382e092ab 0x2c0e1ea81651d0e 0x2cfe1ea8a250e31))))))) (q (q (q (q (q (q (w 0xa0a5d4c55111b6 0xfac05087350aa2 0xfae0788c448143 0x3a8c38c8b030375) (w 0x2c0e1ea8735035e 0x2845e6c55112c9 0x31162988b328143 0x24b42fb4cd38df6)) (q (w 0x7f47ea45f78aa2 0x1f4c1908829045e 0x1f1450685ab0f2e 0x27d44a588cb05a2) (w 0x17dc2a889ed1326 0xd1406880ff01aa 0x283a0fec0d901be 0x40047f68e070422))) (q (q (w 0x3e242dc422f8e62 0x1c6455788f90df6 0x74419283971ee6 0x252c3cc89dd0daa) (w 0x153c4e88731045e 0x1f045b98aad1136 0x24b446d89931196 0xc0c06e81fd0aa2)) (q (w 0xec1bd8bcd01fe 0x1d7a050c0a1068a 0x7f614183d50e6a 0x8be1ea873512a9) (w 0x3542a881fd11b5 0x7f601d80dd0142 0x3740fe87331751 0x2f34050803b01aa)))) (q (q (q (w 0x14c4259845e8143 0x122423884690a66 0x126c24e8539090a 0x30740e1846083fb) (w 0x124436185330bf2 0x7f429c853f005a 0x3b242fc402d8dae 0x14fc361848f08e2)) (q (w 0x23446178539005a 0x153c36b8fe912e2 0xec06e80a101aa 0x17e410b885283fb) (w 0x1b0c1bc8471091e 0x14e4397853f005a 0x294c4688df9185e 0xd142a786d71fd2))) (q (q (w 0xec06a80dd03fa 0xfb4689403b8142 0x2b20fec42b084a 0x2e7a01dc0a10076) (w 0x1af42f940a181fe 0x122476940ad8d6a 0xffc0fc8b388643 0xb4416a88a486f7)) (q (w 0x17dc44189488bef 0x1c5418a8ba08ebf 0x1e667fa83630e32 0x2d2414c479158d) (w 0x13a40094955812e 0x117429b44c38986 0x21dc2298322941f 0x2abe3d38d1088a7))))) (q (q (q (q (w 0xc8a433c40710cd 0x2d0a587c237161e 0x1a5a5a1c6971a1a 0x189c7cb4a5f94be) (w 0xc8c1838cd8973f 0x2ea629885369743 0x336635c86c706b5 0x1da267bc0770499)) (q (w 0xdc42244d0d8d46 0x77419d4d1185e6 0x96c20c4d1386e2 0x3bc29e4d2984ae) (w 0x5c006801308c2 0x361632384770966 0x1e6c3ad8cfd026d 0x7447cb8ef91072))) (q (q (w 0x7fc18186d50c06 0x381e36c8e6499fb 0x35fc79986fb08ed 0x1c6421d8a889ccb) (w 0x21ba741c6b51d03 0x1afc29b4e8588ca 0x3a8e2a8894a9d0f 0x406275acdf10645)) (q (w 0x4443b788f9030a 0xf0c1918d3d0f76 0x24b420d839707a6 0x28ac4be43c381ba) (w 0x1d9c1f38407141a 0x292469e90190892 0x3e6432286fd0306 0x3741e1871d0e32)))) (q (q (q (w 0x277411781d111b6 0x106c7518551125a 0x28ae026849a8787 0x1b404cc099016d) (w 0x316c7db4ea385ca 0x3c1c4b682689d6f 0x18f435e86fd171a 0x3b2606e8e0092db)) (q (w 0x3b4e12b82f31e69 0x7141e783710675 0x122c2fe4edb8382 0x167a245c66f043a) (w 0x16ca799c5b30356 0x121428485f309e6 0x3d3628485b29e7b 0x107a7abc0c701dd))) (q (q (w 0x32b220fcda51e9a 0x299424e80a70a66 0x3f6c64c84c91296 0x1c72053c9f51332) (w 0x1b041e78d130ca2 0x144c2d946c19332 0x2ef65de8e929a27 0x40aa7b8c36518fd)) (q (w 0x3cf635a86bd1e7a 0x279479e80a70e29 0x29e4fa89dd0bfe 0x2a4c71686bd0665) (w 0xcce31e8d7f17de 0x3f3a5f7c6d91895 0x1ad480a450f8a1e 0x11dc6c28b149897)))))) (q (q (q (q (q (w 0x12ce2598460962b 0x2dac35f8fd70026 0x11dc58a8537185e 0x3cf66258718962b) (w 0x169c4cc8e8306f1 0x1ad435c86d914ca 0x20cc7c145a79eca 0x3dce70b8ca29d07)) (q (w 0x3de61fb82bd0851 0xfcc4b88f2306c5 0x82c1184f8387ce 0x17f635c85fc9f0f) (w 0x1c627c4c21f1c25 0x34fc4814f979d0e 0x15ee3d4857a9a7f 0x74434b8ba110ed))) (q (q (w 0x196c23d840e9743 0x1c8415086668cb7 0x166a333c6a9140e 0x196472e4f99843e) (w 0x268e28689a29f6f 0x36b27c7c50d1f1d 0x152c2f34fb9863e 0xb0c736454b8d5a)) (q (w 0x3ed43998d109f9f 0x342304d11879e 0x7040e38b169fab 0x14ee2ef853a9faf) (w 0xe6a2efcfad126d 0x1a8c6ee40d781ae 0x124a7d6c6cd0737 0x23da7fec49d009e)))) (q (q (q (w 0xd8a800c5071fa2 0x10bc6b550078212 0x35ae36386b918b6 0x31c401a8db11f2e) (w 0xf3c2348f96806b 0x2a9a360c7350d82 0x28b4809c9a70a8a 0xb34340501795a2)) (q (w 0x409672a8da4a047 0x3af2814c2410939 0x14c40a14ebd85a6 0x1b0c35c891e8287) (w 0x1c6c63c8340923f 0x401e10f900698f3 0x40b613282611ee5 0x1eb276dcedb1215))) (q (q (w 0x32ea817c2d70e8e 0xfcc49a4ad595aa 0x1c6c2648c789977 0x32ac29f86bf0d8e) (w 0x29a263cc0eb07b6 0x3534328487790ee 0x40c61d48b5c94d3 0x263243ac8750dbd)) (q (w 0x342a819c95f1ade 0x2ae43914d0b8c12 0x36e60d78db8a06b 0x40c60c583f92061) (w 0x2fb6168860717d9 0x2ec281bc36d1ae5 0x189c6b74bb183f2 0x274c39b89f6a073))))) (q (q (q (q (w 0x1c8c33d8d6ea077 0x1ecc3ad8a2d111a 0x1b4c18183271fc2 0x11bc6c8503d8dde) (w 0x41062cb85b4a07f 0x176a605c5991815 0x8c42f481c90b7e 0x277a821c7971082)) (q (w 0x1a02822c9d31146 0x3e02823c6290c1a 0x8827c0c3ff0406 0x41262fa85f300b6) (w 0x305635a86bb1829 0x2fe408883bf1a79 0x36947ed4111984e 0xefe29886fb0a3a))) (q (q (w 0x3d543414bf98b66 0x3d562a889848d07 0x3f6e0cd818b113d 0x3f6c47481891155) (w 0x413602d8362a097 0xae43388f491da5 0x834126806f0152 0x1c64217843d18b6)) (q (w 0x1bec54e84ad0db6 0x2a60d881ab0e6a 0xc5c126806f0215 0x316c1068ab706b6) (w 0x19c638c842f087a 0xd6c09283011561 0x219e433821b01e2 0x2ac66d285c72039)))) (q (q (q (w 0x1a44338bf90ac2 0x270c49e80dd0d9e 0x2a744ab88cf1162 0x19c47f981b10306) (w 0x10bc1e983970356 0x1bec39a871918b6 0xec2988ab08ce3 0x1cd437d8a9d0ce2)) (q (w 0x36941e189988ce3 0x2a742d0855112ca 0x3ad467343c38e6a 0x369423289b916a6) (w 0x1b3c06e86090a6e 0x233c4e1893d1376 0xe5c31383c312ae 0x1b6c05487190e2a))) (q (q (w 0x12a47f986710d72 0x2a639a86fb153a 0xf0e49685511229 0x1c62054cff30152) (w 0x1cd437d80a90876 0x1cd41df85bc8153 0x1cd437d8de50152 0xefe64d8bcc8153)) (q (w 0x1c5454483d31f39 0x112a338c7350e32 0xd941e781eb080e 0x24046c2486799d2) (w 0x19c44338de50e2a 0x40aa338c7350152 0x19c42a88ff31202 0x3fcc49646718e6a)))))))) (q (q (q (q (q (q (q (w 0x3b4c75b48678aa2 0x3e5a558c7351a22 0x33a41e7871d0bae 0x13b46a545d78e6a) (w 0x326e6d18509156f 0x2c542538735083e 0x3fcc05487350bae 0x7dc72b441f8aa2)) (q (w 0x340c32c835f112a 0x31c53289990d6a 0x267401a80ef0a66 0x2ac4053829913ea) (w 0x27742e0873506d6 0x180c68640359fe6 0x37401a894b2032 0x1cd401d83bf13ca))) (q (q (w 0x27740d788db068a 0x106c5248591083e 0x219c33881830b42 0x112201acff30aa2) (w 0x3ed437e80a79502 0x38741b28f71079e 0x219c39a841f006a 0xd6c35a8c10806b)) (q (w 0x112469782fb0e96 0xf3c39a81eb080e 0xd946098ce9061e 0xd9463f87031e3a) (w 0x7dc4898eb68533 0x3af411980f11382 0x1a8c3b48793024a 0x233c30780dd0322)))) (q (q (q (w 0x3fcc034822f1386 0x24f445889b916a6 0xa6401a873512ae 0x2c0c467422f9826) (w 0x183c1cd80d501ba 0x24f44dc89c30daa 0x8bc1b6873512ae 0x8be01a8299122a)) (q (w 0xbee39a8c9b1e99 0x1c7435e86bf0a75 0x11dc68b86470e2a 0x1cd414c822f05f6) (w 0x3692117c0350152 0x1cd4638836b1ad6 0x1bf420380a68533 0xa6438e87190c92))) (q (q (w 0xdac01a8735122a 0x3d3468b40a7845e 0x28b4392864b0afe 0x112443883e7080e) (w 0x1bb437e8a810dbe 0xdac054871d0e32 0x270430587350d9a 0x26e411789151562)) (q (w 0x3fcc01a89c3014e 0x10f479a8c5a8153 0x1cd463880a907a6 0x29c01a822f122a) (w 0x3ed47b48ca2814f 0x245405383cf19ba 0x8bc1b580350e6a 0x29e4198ce6806b))))) (q (q (q (q (w 0x1182054cea50e45 0x100c792422f9a96 0x270c30789b88533 0x1a9477042fb927a) (w 0x161432f87268737 0xf4e1da8ec8877f 0x2c342128a7d1c69 0xe74730441f87e6)) (q (w 0x6c405d453b875a 0x192636b8c5c8baf 0x20cc41f82290ba1 0x19641f28893112a) (w 0x18a436885c11cc6 0xf961d983f48453 0x1de209dc13b07c5 0x1a1c11884b904e6))) (q (q (w 0x15cc16883b884e7 0x9ce13982c90ef2 0xfd61f986ef12c1 0x18ea325c59717f1) (w 0x323231dc7a7109e 0x2954212467189fa 0x1c561da89208d47 0x22820c7c3a9031d)) (q (w 0xb444bc474b8db2 0x6bc1e0844a909f 0x219e063810a8783 0x1782450c19b149d) (w 0xc9c0e486ab2072 0x2ef2489c3a90646 0x136449e49618606 0x70c0e385f892f3)))) (q (q (q (w 0x2ac62a8895694ab 0x1c8a581c7371bf1 0x291e36586ef148e 0x16525dec4c10f3d) (w 0xb4431c48219042 0x304633188208c73 0xcb2609c4db0ef1 0x1cf45444c5d94b2)) (q (w 0x31fe5168e4098e3 0x34fa114c6030451 0x2f0a646c903079e 0x176c32981c70382) (w 0x7146a0833e9787 0x1f4a64dc1c10022 0x9645e14ca39d56 0x341a5e1c1c70382))) (q (q (w 0x153c4164cdd87f6 0x44005801519d3 0x17a46b185e69a07 0x34463f384669a1b) (w 0x2d1a6a0c56f0f4e 0x32326b1c8731426 0x1ee2646c31d06e6 0x35ae18187b31fe2)) (q (w 0xca406e8de11181 0xec48a4d858606 0x7446b58d849b47 0x1cbc5264d858daa) (w 0x2e7e5cf8d849bc3 0x20545cf8fd71239 0x217c6d1884b1bc2 0x2c00a8c8d0e5e)))))) (q (q (q (q (q (w 0x1dc4324b9f8022 0x5415d82d50492 0x70c0e080110016 0x36163a08df8991b) (w 0x1834375837711fd 0x368e68189190e76 0x8ca6f0c73b1499 0x24c45cf80670872)) (q (w 0x37e44258a6303fe 0xdb44178da30e76 0x20541b9885f03a2 0x2c68189191bc2) (w 0x1cec37580150022 0x398a5cfcd031232 0x2e7c40c4da38afe 0x3f5c008800b002a))) (q (q (w 0x387636b8e26973f 0x71c0e186771f65 0x23020e1c6d704be 0xfc41d788e1034a) (w 0x97e0c184290856 0x34fc19f80eb07c5 0x9940e081c504b2 0x354c41741c59206)) (q (w 0x7141ba8369102a 0x2e7c40e81c31096 0x24c4008800b002a 0x28e434041c5863a) (w 0x18a42ff86590dde 0x28b41f38d0684cb 0x1b641b78c691cda 0xa4c16680471102)))) (q (q (q (w 0x9942078925105e 0x196437780c114f6 0x17fc491890f0c42 0x23fc1d481c31096) (w 0x545cf881d1b6a 0x71442f80110016 0x4400580151262 0x70c5e1891c8387)) (q (w 0x169c80a41c38cee 0x24640e1872d1fae 0x29a47cb41c59a06 0x32347f043e38e3a) (w 0x71436a836f105e 0xf8c1cb833510be 0x3f5c40c899d01aa 0x2e7c40e82590cee))) (q (q (w 0x3d94008800b002a 0x340c48c81c30e5a 0x7162a889b08387 0x4400a800b0386) (w 0xf8e5098cc88387 0x169e16a819b0855 0x20b240ac4011979 0x5400580110386)) (q (w 0x181432c8a468387 0xc0c1d48dfa9033 0x70c2308a0e903b 0x17cc158867291c3) (w 0x1fac68649038bf2 0x2dcc4208eac921f 0x358c36f491d8f8a 0xecc0ea8efa9247))))) (q (q (q (q (w 0x240a507c6d50726 0x1b5c6a44a398dae 0x2e7e230853694d3 0xe8c1db8f590ef1) (w 0x29da5e1c5730ada 0x62c53b4c69831a 0x17be2f78b24991b 0x13140f7802b092d)) (q (w 0x125e59285d9050e 0x1354681c65f14c1 0x3a7c76c87a49a7f 0x3a741db87089aa7) (w 0x148c11f4d638f4e 0x2f0c492423f8e7a 0x18a43778b471d12 0x21c451688731426))) (q (q (w 0x1a5a3c87910ba 0x3abc63b4bc381b2 0x1b44aa4c778b82 0x67e0cf8a4e9c4f) (w 0x15b4527c5730ef1 0x249a720c3a3076e 0x249e12b827b050e 0x14fc705803703e5)) (q (w 0x11bc5848da49caf 0x395c01981f31d57 0x3fc0ff8a7283e7 0x2c0601b8b009caf) (w 0x13ae05e84eb0165 0x2d965b28f391e41 0x222419286ab1249 0x36b441c88370eb6)))) (q (q (q (w 0xc8a756c6d30c52 0x17046db4eb59746 0x3741da83229d6f 0x35462998d509d93) (w 0x3b4e1d781970855 0x244a75bc1d11d6d 0x21ec439875b1426 0x3b8602d849a9227)) (q (w 0x346a348c6910939 0x9b41914d1b8a66 0x3745aa4efb84de 0xfcc78ec3030326) (w 0x37f2790c3af0da6 0x34d43d24f35831a 0x3d262a789569e73 0x181c4ad8deb12b9))) (q (q (w 0x11d429f4f598c1a 0x9946128e9a9ed3 0xf9c7a88708984b 0xaec228844f072e) (w 0x1bbc3688629184a 0x3d463e18e52984b 0x1adc532846f1649 0x15641394f718d72)) (q (w 0x217444d8bb714de 0x1f145b98a130f2e 0x18a4377834f0f82 0x197c33083f5073a) (w 0x18341f982d1111e 0x36ae6d5859c84e7 0x2c327cec1c917f5 0x28bc5db4fb587f2))))))) (q (q (q (q (q (q (w 0x3ed27f8c6ef140a 0xb3c6344ff3875e 0x406631089a698d3 0x388280ec3f30545) (w 0x38861858e490a56 0x2f4a724c2b504d1 0x1fac3d18d370dea 0x243c3d050398fd2)) (q (w 0x7fc6598daa921f 0x32ce2ce884516e6 0x341c34081fb0c45 0x2b44516885d1876) (w 0x1f4c3ec858d0b26 0x62c1fc84291576 0x3d244ac504f85a2 0x1b644b3901520a3))) (q (q (w 0x3e8c04a505386f2 0x3e8e829895712ce 0x25644b186ed1d01 0x226c2a78aa70e4a) (w 0x10043a2859116e6 0x7fc4ab8fa311ca 0x1cbc7d28df912ba 0x3a06499896720a6)) (q (w 0x3a044b3872f0dd5 0xfcc0ff8b749f47 0x2a3c4a74b758c0e 0x294c4ae893316ea) (w 0x25642c18fa312a2 0x255c4b38e811eca 0x259c7408f5b12c6 0x3e8e57386e29d03)))) (q (q (q (w 0xe5c79ec72d1e79 0x25442a7831b12b2 0x255c4b38e8106ee 0x414c7b28094a0a7) (w 0x2574553889b0fba 0x253c20089670076 0x23942c88e8118de 0x2e1c3e9409592ae)) (q (w 0x3d6c1bb905312a2 0x40c2c8809512c6 0x3a04637894f11ca 0x266204ac96712ae) (w 0x29946d28a2114a2 0x1cb437186b50d72 0x414404a816712ce 0x40e00480ee812b))) (q (q (w 0x2cda740c3f3129d 0x49259bcb73107e 0xfe463350538ee2 0x3e9454a4c678316) (w 0x2d5c4e64a95929e 0x1ca432b8b171bb2 0x16443a28b731136 0x315c51049cd8802)) (q (w 0x273447281ab1b5e 0x2a5404a86ef0a3a 0x1cec37186b90d6e 0x25438186e31ee2) (w 0x24cc39d8a9503fe 0x27366f0895712ba 0xf9c1cb82bb1b2d 0x355453d8bf311ca))))) (q (q (q (q (w 0x2d5e30181ff06a2 0x239451081ab1b5d 0x16744228b731ca6 0x14745328b590cae) (w 0x256c35c8b5712c6 0x3fc0ff89cd0dc6 0x255c6f08933152a 0x257404a873b0e06)) (q (w 0x1a6c1458e48939b 0x36b254ac3890d3a 0x1b343168fe504da 0x365e2ff8ce696af) (w 0x39264468e7d1101 0xee25d8c3091761 0x1b8a1dcc3fb07fe 0x2cdc44a4e538e72))) (q (q (w 0x343259bc7231136 0x2b445168e7da072 0x40e609c817c9fcb 0x2d6a774c1391dd1) (w 0x2d6e2f985f500b6 0x273482ac73b1bf1 0x27364b28f4912b2 0x34be1718c5b1a5d)) (q (w 0x3642213c4271405 0x11bc5bb4f498c7e 0xee61f983b896ef 0x3dee6ec846f1ef5) (w 0x19645688a2d1d41 0x2e563658b949d43 0x34ba82bc5c512b9 0x286c7624d2f8e66)))) (q (q (q (w 0x25455889649437 0x16447f84ab18e06 0x2ace2378ab29fe3 0x216282cc4011c51) (w 0x2a3433f40a7814e 0x2a360748e2a8cff 0x3b743bc83ad0809 0x1bbc3928a610542)) (q (w 0x40a3e8c7ab0fa2 0x1b2c5114103801e 0x38ae0d685b49447 0x196459b86a710b5) (w 0x284c6494edd87e6 0xad43394c939066 0x17fc0538680a0b7 0x17145c640a78cb2))) (q (q (w 0x3e445ec89a6a0bb 0x17e42488e1897b3 0x1b5c2e2823d0482 0x3a7c26087aa8923) (w 0x1c8c384870b0b1e 0x28b44468e5d14c2 0x3e4637787b30eb6 0xaa25e1c0df1785)) (q (w 0x914154c38904fa 0xe2628b8e26848b 0x255c82fc0dd119d 0x418e00f8466a0c3) (w 0x3bc2822d04513ed 0x3672778ce1b0b2e 0x12842bc4d9d835a 0x1b6c19045798afa)))))) (q (q (q (q (q (w 0x15f629a8b188643 0xc3c19e83530ea1 0x242415a83628ea3 0x5a15ac6db0436) (w 0x17d42778be918ae 0x14cc36486ff1276 0x98436d85c5061e 0x242407287509213)) (q (w 0x14cc3648391071a 0xe4618785c50db6 0x176c14580e50681 0x171410d826903d6) (w 0x86e1c88015061e 0xcdc2ed864120b5 0xad41b1835f04d2 0xe4400a830f018e))) (q (q (w 0x86c2fa893b09de 0xd023a8c6db0b8a 0x24260f585db0516 0x9a415a80cf1c89) (w 0x86c49d87511212 0x171400780150722 0x2e9422e421b861e 0x117c0f683918bba)) (q (w 0x17142fa85f3043e 0x1d4636d8fd70436 0x7b4415c8e11055 0xad45f441ed8722) (w 0x7b410f893b00b2 0x3f5c10d830f0b8a 0x1a2c24942b58ea2 0x3844237845f0bb2)))) (q (q (q (w 0x3f5c3a882b50642 0x24a210dc21b0b8a 0x165c72f42b58386 0xf641a043918272) (w 0x228445c41eb83d6 0x2712345c9491322 0x153c4c347518aa2 0x24a636d90069213)) (q (w 0x24ee49e8ec31381 0x22fa58cc5911575 0x39c41548bf8316 0x11dc2ec4e4581c2) (w 0x397e1678ed288ef 0x3b0e22f845d0931 0x3b4e23485150939 0x37b42ec81e520ad))) (q (q (w 0x1304428500788de 0x1b2c5ca87091d1e 0x1bbc38585590dde 0x21cc509887b0fba) (w 0x1b2c36f8871145a 0x21465238e2909c2 0xd320e1c1c31bcd 0x2982104c34b0412)) (q (w 0x2a32150ca030542 0x6a480d4a8d81d6 0x34163968d049bcf 0x17ca6b6c6d31ad9) (w 0x2d8c0604e8f8dae 0x70e0e1896c8183 0xf9231dc6170c75 0xaa454a43e58da6))))) (q (q (q (q (w 0x2a5630c8aae92db 0xd7226ec30309b9 0x1ad47e4435d9e06 0x2d8e0d08b66955f) (w 0x4425b3c5c51c39 0x180c75b41118e7a 0x206e25c881a9c3b 0x2d1a75bc6d32061)) (q (w 0x2ab45d04b478c16 0x1f4667687d09743 0x127230dc61b15a9 0xdac1234ad588d6) (w 0x185c8194f0385e6 0x3bc677885b49f93 0x19d27a4c46b1e91 0x2d6280dc65504ae))) (q (q (w 0x344154ae195c2 0x288c13a8b2aa063 0x21ec3ad86cb0766 0x30c2819c8731426) (w 0x2ae418d4c3184ae 0x3d12832cc6120af 0x2fbc4b94f458e6e 0xf6c0b2506781fe)) (q (w 0xd94203835aa0d3 0x1b4c1da8a3ca0d7 0xe141c1834a947b 0x18f46148c18870b) (w 0xfcc6aa463d8e66 0xe2604283888e67 0x35ac00f801d1b6d 0x7fc21c8b2b0466)))) (q (q (q (w 0x760e885c10606 0x1a62614c7310e39 0x1f4c3138a2d1812 0x1b2c377842516ba) (w 0xfcc68e8ec49813 0x65c6fe4d1d8326 0xf3439d844a832f 0xdd4529444b86e6)) (q (w 0x25a480c89729aab 0x148c6a24d6b92fe 0xf261e4871a9a8b 0x27da58cc3f91631) (w 0x294c60389e716ea 0x37f648689c496eb 0x126c68d806f11c1 0x153423c86eb0b5a))) (q (q (w 0xd2c18086b11c7e 0x37f404a89c501fe 0x226c44a8b731016 0x294c4fb89e7154e) (w 0x41b62bf83f3180e 0x16b4837c23d0935 0x1b5c23c86e30b36 0x281c4f386570a9a)) (q (w 0x2dcc44d8aa70e4e 0x41c63e3880d0afe 0x2d646d484f32035 0x37e453a896b0486) (w 0x1b8c35c8a650a3a 0x1aa46968ae0a037 0x13c2a68b611146 0x147480d84791af6))))))))) (q (q (q (q (q (q (q (q (w 0x226c3e3880d0afe 0x40ec696cdf916e6 0xfcc836907113ee 0x2dd2836c0ff0b42) (w 0x27e4836894d06f2 0x15fc1a2841b0aa2 0x1eea5bac9671bfa 0x40ec3754d3b9a76)) (q (w 0x25fa6fec5a10bfe 0x27144a680ff18de 0x2dcc44b8a1aa0db 0x286e1f988451082) (w 0x1a040e482bb048d 0xcfa838c6231c9e 0x174c47081c901ca 0x124c24d846500de))) (q (q (w 0x35dc83885571de6 0x7dc44d8b731c6a 0x404c71f84790a86 0x269c2f4865b1ec6) (w 0x286c04a883110ae 0x34c42e08dfd202e 0x3dc44bf89df07e6 0x26cc3748c6f0d76)) (q (w 0x27dc52989e70cb2 0x1684521894d180e 0x37f637589c520da 0x404e0cd82d51509) (w 0x26546fd8dcb1109 0xdd44b3830306ee 0xdbc4bf89c501fe 0x3722836c94d1bfa)))) (q (q (q (w 0x404c45e906d0306 0x259c4868a0d0fa6 0xfcc4e2837516ea 0xddc4ca836f12fe) (w 0x2942836c94d1bfa 0xdd41bb899516ea 0x37f41b7897f138a 0x41b44fb85a12076)) (q (w 0x189c8214b75929a 0x19640ff82d11dba 0x14c47794dfd8c0e 0x393a76ec02d0a72) (w 0x4942df83090456 0xd2c71a84d50b12 0x20cc3b5885d0bf2 0x7dc0fc8a0d170e))) (q (q (w 0x1f4c3ea87d70fb2 0x277c2148bbf0c1a 0x23746f584890326 0x3b40758337104a) (w 0x1b5c68d8edd01aa 0xd1420d83791366 0x2dd416883f3044e 0x37f43e2422b81fe)) (q (w 0x7fc399834f13be 0x2dd407f822b13ce 0x1ba2115c9c507e6 0x196465989df1ee2) (w 0x301c52989f713ce 0x8ae11583f316ea 0x1674399c65716b1 0x36944ef4dfd8b92))))) (q (q (q (q (w 0xd3c3e288411bfa 0x1ae41f981ff14ca 0x37e4371851d13ce 0x3fc11589f72076) (w 0x8ae4e28b750b42 0x5f24fbc6591965 0x196459b4dfd819a 0x210426e504383fe)) (q (w 0xd3411987c500ce 0x41b630181d10872 0x2ab409b80df09b9 0x1f1442087970f82) (w 0x350e6a1809489bb 0x16841158a430dc5 0xc0c6368094a0e7 0x8ac5218995069a))) (q (q (w 0x41d65ba81ff0b42 0x8ac83bca430dd5 0x19dc7b850798b42 0xc0c26e89df20e6) (w 0x41e41b9896720ea 0x41ee5ba822b132a 0x3764237802915d9 0x137483d89df208a)) (q (w 0x41e41b989670606 0x41cc35b86b920ea 0x26545ba82270b42 0x3fc4e250458456) (w 0x8ac6b85045a08a 0x8ae82289e70b42 0x35c64ca8a4317dd 0x1b8a20bc369082d)))) (q (q (q (w 0x25fc36c85a12076 0xe2441250458456 0xe5c5358fdf1de2 0x744763832311ba) (w 0x8ac4bf8d7116ea 0x41ce0d4851f0b42 0xf9c1b18dc51f09 0x1b646488429110a)) (q (w 0x8ac4bf8d7105a2 0x41d65ba90450b42 0x48c83a8bcf11f5 0x1e4c5c0823703ee) (w 0xb440e8860d0faa 0x1684115897f1ae2 0x35c2091cb75208a 0x1684115897f07f2))) (q (q (w 0x2f3c55c861a9703 0x26cc47d8b81180a 0x35c45ba82d10c1a 0x41142d0822b12fe) (w 0x28b45e989e68c37 0x3af404487911f52 0x16d445e84cf0afe 0x6948398ef11f0a)) (q (w 0x14dc77986bf0c36 0x174c2328dc51752 0x1aac35788dd072e 0x4dc76383230c4e) (w 0x48c55688331c9a 0x744822860d1262 0x25fc6b886d516ea 0x3bc2044c5a10456)))))) (q (q (q (q (q (w 0xb445e788fb0352 0x1684115897f1ae2 0x22f428f8b75208a 0x2ab43cb87d51d7a) (w 0x1b1c1948a650f72 0x74436a80890602 0x2268228b750c1a 0x189c091c6071801)) (q (w 0x7246f585e113ce 0x1f64556885d0646 0x22140c98c910faa 0x178623782d111ba) (w 0x178429b8dc51611 0x41145ba822708de 0x25fc2d08d71063a 0x22604489df0456))) (q (q (w 0x25fc0448d610129 0x371446e40898456 0x1786044896701ba 0x25fc2f08b011661) (w 0x178604480d50456 0x11946798c671071 0x382c29f82d113be 0x23ec6b089671ae2)) (q (w 0x25fc2d085e11f0a 0x2dd404480d50456 0x47421045e1a08a 0x1d6c11b86151686) (w 0x33cc41c87dd0f36 0xb444ef846503a2 0x3646b88e0b0a7e 0x16844d989f112ce)))) (q (q (q (w 0x354115897f0db2 0x41145ba86070112 0x4746278416823b 0x8ac4bf86d90bc2) (w 0x294a08ec08901aa 0x35476e422b86d2 0x4744f340898112 0xd9c56740898112)) (q (w 0xe1c3fc411d861e 0x1d0c18480c3193a 0x9d44ec87830e8e 0x17047828ce70042) (w 0x14c46d240c39066 0x105e15b80b6870f 0x2872210c1c91bd5 0x121c24d45e18802))) (q (q (w 0x186e10c82b88c2b 0x1b3430085c119c5 0xa3426686548e87 0x18d43128a22899b) (w 0x2d72442ca131066 0x15b435283091d3a 0x107c6fd86610cbe 0x1bbc1f980ff1a3a)) (q (w 0x3c924d9c193075e 0x284c4028d631d3e 0x5cc3e987d5145a 0xebc37787ab094a) (w 0x256a0b9c56d0ae6 0x1f545098925204a 0x31bc49981f31922 0xebc0c989b3129e))))) (q (q (q (q (w 0x2ac44b386ef12a6 0x27c66e28eaa93b3 0x1f7462185a7114d 0x3324132888d12ba) (w 0x3e6250ecab112ce 0x2b3e32b8acb0912 0x15fc25a8ee902f5 0x333c72e8a610aee)) (q (w 0x3a7c5098a2d1026 0x223c42c885707ce 0x28741d68acf208e 0x3d6408489f112b6) (w 0x7cc6e2885f1c36 0x257c4628a6b034a 0xb4464688e50b42 0x24cc371873712c6))) (q (q (w 0x1b64558896718de 0x27344a8896512ae 0x1cdc4b1895713b2 0x27344a886d90dc6) (w 0x294c1bc896792ca 0x1224692496592ca 0x1e943f28ce493b3 0x19740fd85e88fcb)) (q (w 0x181c0ff8b368cbb 0x301c529895d1596 0xfcc2a789591f5e 0xde44a8894f0dde) (w 0x25436e89cd044e 0xe741848dfa93e3 0x3aa4803895a943b 0x2d7451686270c52)))) (q (q (q (w 0x37ec21286a50fa6 0x1bbc36e89cd12a2 0x3aa4748495b812a 0x2834516834f1e4a) (w 0x16c7664ab18dde 0x229c28f8d7d0936 0x1f4c21490130576 0x1bc4ad83ad1562)) (q (w 0x30bc6e2882b0072 0x257c50e89b3118a 0x27344a8867712a6 0x24cc4a780ff0dba) (w 0x153c4ac809513e2 0xe2451085b492a7 0x217a4adc8e50a3e 0x2884236c95b08da))) (q (q (w 0x229c4628c2f1b92 0x60c0cd818b0326 0x25442a7895912a6 0x3caa4a9c6dd139a) (w 0x11b6617816708da 0x1b405d82bb1919 0x1b744e68951012a 0x1e040b780930a3e)) (q (w 0x15fc04a8a031136 0x2544472818b01f2 0x239623686dd139a 0x217c29c807f0285) (w 0x30bc23688e5151a 0xb540cd8abc8287 0x27344a88143114e 0x50e2bf80950dba))))))) (q (q (q (q (q (q (w 0xb44572896512b9 0x27344a88c6f1266 0x11b64a980950dba 0x27344a888c50326) (w 0x3724453485f8dba 0x217c0a1846d0336 0x50e36e89cd12a2 0x50e0a1818308d9)) (q (w 0x27344a889671d01 0xd2a0a1c1430dba 0x34b450f847917ee 0x294439b857f2036) (w 0x253c1bc80ff07e6 0x1c0c37186d91f5e 0x1b744e68951012a 0x50c4b187370b42))) (q (q (w 0x1d424e409592ae 0x25604a90508287 0x7ce29b81f31ca9 0xeb41628d471d71) (w 0x6ac54442c58da2 0x20c178446d8e7a 0x25604a8bcc85e3 0x255a42fc1a90175)) (q (w 0xa346114095812a 0x8960268224851b 0x171437f8ef50045 0x131e2638090914f) (w 0x231626284e51a2d 0x252472cd2f1d95 0x6ec6f2493396f6 0x1a6c33489ba929f)))) (q (q (q (w 0x136c2f349518c02 0x255e30589b892a7 0x734163807b04f1 0x9e641986350c4a) (w 0x2db2163c3cf0129 0x55c6ad43cf897a 0x189604e81a102fa 0x25662cb859919fd)) (q (w 0x25644e3854f1371 0x153c6e489c692b3 0x2140d089591372 0x1de47928d0e92b7) (w 0x2576501872309c2 0x2ec24afcc0317a5 0x153c4e0430b8616 0x258c6ff89ce92c7))) (q (q (w 0x259604a837311be 0x1b8c4b3c6b91b49 0xd3426e89db1367 0x273607f830303fe) (w 0x27364e68df913c5 0x25944e68bef12f5 0x27366f089490e76 0x27024f8c73b17dd)) (q (w 0x1a416c49cd939a 0x258e4b189ce85b3 0x3a451949cd939a 0x28ce0ff906c9443) (w 0x376458b803315d9 0xd2416c4a8d88de 0x8cc30b827106f6 0x12ac21c84dd003a))))) (q (q (q (q (w 0xc0c0e8860319fa 0x1374753401d83fe 0x320c69b42718606 0xd2636a801c85b3) (w 0xd2221ccdf91375 0x153c49e84390836 0x2a344dc44ab8e72 0x1ce437186b70d72)) (q (w 0x2ac42558b9c9563 0x106c2a789171ae6 0x12ae4e68965063a 0x394c35b86b91519) (w 0x1ce45448970951b 0x2ac64e684ab206e 0x49255ec7391511 0x2a344e341898312))) (q (q (w 0xc740ff834d09ba 0x2b2e07f893f0606 0x26dc5658df91391 0x2ac455e8acb8e72) (w 0x25944e684ab122e 0x28f452e8dba8957 0x153c5ce49178606 0x1b8c21d8ae692cb)) (q (w 0x2582558c7390dd6 0xc745464abd8802 0x189c7dd8ec8951b 0x7440d78da9118e) (w 0x2b2e5658970959f 0x2bb647981a311a9 0x230c463801d11a9 0x7421c4b4391a6)))) (q (q (q (w 0x153c4b7893d1372 0xed45a181af1596 0xdb46fc841b0da6 0x25fa21cc7390dd6) (w 0x25344ef89e70692 0xcb40d58aca8693 0x22346dd8aed11e6 0x1a5c3d9875b141a)) (q (w 0xc0c369841b003a 0x234c5568a3c865b 0x2b2c1a681af0f82 0x419c4ea854f03fe) (w 0x37e4181832d1372 0x10e439c86eb06da 0x2bb62a78aca865b 0x25cc4ba8b9d159e))) (q (q (w 0x37e4220841b065a 0x1b4c39c86eb06da 0x153c0d78aca865b 0x1b4c6fc841b1686) (w 0x1bac1b6832d127a 0x177c5764acb8e72 0x2b2c06e89610802 0x10e41968935127a)) (q (w 0x37e41b683490da6 0x106c5588a8d0dd6 0x1ce452687390956 0xcb446f8094865b) (w 0xd2662e8ec8865b 0x28ca21cc36d151d 0xcb44e644ab8606 0x237e2a889c08bbf)))))) (q (q (q (q (q (w 0x2cca4e6ce1b0a0d 0xa541524a338b2e 0xffc14f86650406 0xa7e46f89f4852b) (w 0x6bc2db42a58bbe 0x36ec3e18a0491bf 0x1c14742853e940b 0x2a365b98ca08e0b)) (q (w 0x20aa558c4870925 0xc5c4154acb9a36 0x5ec27a8176959f 0x2cce1b2809495db) (w 0x12523f7c3070fdd 0x288a5a1c05b009a 0x1b3c1da887590ea 0x344c236859e96db))) (q (q (w 0x14fc0148b6096eb 0x2525c0c2a508e2 0x12c1ac4bb1981a 0x19a44da4bcd809a) (w 0x3c0a4dac96b16b2 0x95c1438675042a 0xbcc3788da90caa 0x29825f7c73d006a)) (q (w 0x1b7c4388a2d0e66 0x29445f7857f05f6 0x147439e84ad070e 0x1cce01a89c50d96) (w 0x10f433680a50c35 0x2dc4416842f16f6 0x7241b28ee70f7e 0x24546798f05012a)))) (q (q (q (w 0x39c471140a5927a 0xbcc3788fb112a2 0x26ea1b2c51d0e7a 0x24f44da8609090a) (w 0xd9628e873d06ca 0x13bc03c88a316b1 0x26ea30dc51d090e 0x1344dc8fa7014a)) (q (w 0x126c232846f00f2 0x1cf401a861b0926 0x13cc52840a58a3a 0x20cc05282f30de2) (w 0x1cf41b286df10e6 0x6c401a89c50d96 0x15443998d1718e2 0x2965c082a50bbe))) (q (q (w 0x29425384a916e9 0x1de2052c2a50e7a 0x336c04a43659ada 0x19b613a83228c37) (w 0x1de2399c3b31446 0x1182201c3fd0806 0x1efe29c8d1b1602 0x154c4a8c551136d)) (q (w 0x26ea511c0a5136b 0x15444dc4b758aa2 0x1e743e7840496f7 0x2fbe39c86729703) (w 0x22a40d4851f0179 0x8f444687dd0b4e 0x3adc5b38d6f11ce 0x95c6fc87410dde))))) (q (q (q (q (w 0x189c77a85c312f6 0xea40f085db0502 0x2542e28b8d12fe 0x294c1bb896906ea) (w 0x17147a78e1883c3 0x20147c8896e8503 0x354191875b111a 0x25dc06885310a72)) (q (w 0x17d432b81c912f6 0x1b4c11c85c50dae 0x25a41ba80950752 0x25fc3778a5306ee) (w 0x35bc52c83228b87 0x11dc7b4862701aa 0xea437785c31dde 0x25a41ba809512fe))) (q (q (w 0x2f7c27781c906ee 0x1b5c52982390bea 0xec4b745c38b8a 0x294c1ba85c3100b) (w 0x170c40282808b87 0x7860f08a5306ea 0x1ecc5168d9512dd 0x14c43648301064a)) (q (w 0x176c23b81c9114e 0x65432b86890cd2 0x25fc4b886d30752 0x25a40f0872b0e6e) (w 0x1b5c1ba8377012a 0x294c6fc89070b8a 0xa06813896e83c3 0x37e4140873b06f1)))) (q (q (q (w 0x14fa0f0c1e114a6 0x294c6f5846f066e 0x10aa0f0c1e10503 0x3bf40fe44778d06) (w 0x15f400b41fd9ef2 0x37e434481708afb 0x1e1a2e1c5c5032a 0x3612334c32701b2)) (q (w 0x170e2e1841b0b42 0x2d7a341c653095d 0x31bc17c47878dde 0x7842e185c50436) (w 0xdb452942f99aca 0xbe60f082f90b87 0x2c92453c6ab1add 0x7bc01585c5037e))) (q (q (w 0x386410d8d91050e 0xec39689b6837f 0x2c9423781be964b 0x274a0dfc21b1bf2) (w 0xbe40df4b678112 0x1bbc75b41bf83c2 0x15845b183e0971b 0x4f437f8b3b072a)) (q (w 0x214a09ec3151e22 0x13b427881811c2a 0x2284459813d1cea 0x24a444683530fba) (w 0xc546b785f50be6 0x3c44313863f0d12 0x171468a84af04d2 0x261c1d4893f1232)))))))) (q (q (q (q (q (q (w 0x5c209ec21b012a 0x294c36b813d0c82 0x419447786ef1bf2 0x261c1d485c5136e) (w 0x2542e18ffb16ce 0x7840df8b030436 0x4f60f08c6f05f2 0x5c62f183771ccd)) (q (w 0x31bc52983751009 0x6060b88df90e82 0x2f4018853308bd 0x1dc28f849b093a) (w 0x2fa45ad4031923e 0x147c01888fd0936 0x169c45481a900ee 0x3adc44688e70fba))) (q (q (w 0x1bbc31483a91ade 0xdd4396809512fe 0x1b5c3618a531bf2 0x25ec09e8973056a) (w 0x604637817112d2 0x29948208eee8063 0x1dc28f849b090a 0x1f742d388a90352)) (q (w 0x332475b888d11ce 0x25cc31480310dde 0x2541d4897b027a 0x25fc0b8896906ea) (w 0x294c63781811fd2 0x24945258bc88063 0x3af20b8cc63118e 0x1c120c0c2d31652)))) (q (q (q (w 0x20cc5f28e4d01aa 0x2eec3bc41bf83a2 0x371461788e083c3 0xc1c06c813685f3) (w 0x3b7c41c87490eb6 0x19c232868710de 0x27647cf849909f2 0xbe401c848900da)) (q (w 0x22a4463879310b2 0x14041da83a1037e 0x3442f181d11242 0x18a449a860d12ee) (w 0x1d021a9c13d12e6 0x1c0c01883531f4a 0xd4e2d08df912f6 0x14e401685311c71))) (q (q (w 0x1bbc0b880eb05f2 0x1cec4b4837905a2 0x1c0c6fc835312e2 0x24d44bd813d12e6) (w 0xab41bc41718062 0x3fa46fc89710e5e 0x25fc09e8031126a 0x146c2de417182e2)) (q (w 0xd4e39d8d8c855b 0xc9a0b8c17114a5 0x147c4ec4395914e 0x2294278c2f907c3) (w 0x332444687dd0b4e 0x4a2b0c3a91b6a 0x23c40d28a331c36 0x1b0c44889b920ca))))) (q (q (q (q (w 0xea417c83210d7a 0xdb45ed45618ac2 0x158436b89890b87 0xd4e1b683528c7f) (w 0x22ac7ef83e111c1 0xe5c0df87931d7a 0x74430686291242 0x5c42b08c2f0c7e)) (q (w 0x39321f0c13d0062 0x3af43c988330d2a 0x15841f081ad1156 0x18fc0e8860d0c52) (w 0x170c09e803102e2 0x24da1f0c1710dae 0x1b5c2b083e10b86 0xf860b88031027a))) (q (q (w 0x38cc0758b011b15 0xf8404a830f06d2 0xf860188171027a 0x33222b0c22b02e1) (w 0x11a477b45c3911a 0x17c24d849d090a 0x24f482080fd024a 0x1dc43ad851f201a)) (q (w 0x22342fb82c30352 0x3adc6648b5f11c6 0xdb449b81930dde 0x18a406e83b514a6) (w 0x251449c89411186 0x29842c789b88c7f 0x1d5c18281730cbe 0x28b45568a13064e)))) (q (q (q (w 0x64c5e487d30faa 0x275c1a9898905a2 0x3741da8921133e 0x2322320c0950da6) (w 0x19044698db506a6 0x36d44644353812a 0xd4c31f464191a6 0xf840188171027a)) (q (w 0x2221a9c561012a 0x27321a9c3531fd2 0x1a2c28f81a92082 0x3541918aad0faa) (w 0x1a2a1f0ca650a72 0x2ab424e87d50a3e 0x236429f8ec90052 0xc844158dc508e2))) (q (q (w 0x23dc1f086c30a66 0x26441d489c120ca 0x2ab422943e193e2 0xf84044445383a2) (w 0x276c04a81d11fd2 0x4f41a9822b1292 0x30f21a9c1710062 0x1b0c19043e18816)) (q (w 0x18fe1a989628ac3 0x3612344c54f1389 0xc449e86958076 0x5c41b4836d06a6) (w 0xbe42b085388dff 0x3541b6869520c2 0x189c7e6469586d2 0x166c35e86570e36)))))) (q (q (q (q (q (w 0xbe410f84890642 0x27141cb83a7119e 0x153c4dc8db5157e 0x4f4168819d0d2a) (w 0xda404a863f06a6 0x294c4b286ff02e2 0x136626c80948d2b 0xc141cc83ed14bd)) (q (w 0x26146da89c48dff 0x20162068eea8e0b 0x1b444198a13165d 0x3746e048a78c52) (w 0xec4db48fd874e 0x2544c38db513a6 0x24fc529836906da 0xd4c31f8695138e))) (q (q (w 0xc609e803102e2 0x10ac3ea8aad1d69 0x14c481d819b0752 0xb3c33b86e319c2) (w 0x148428a88b31cea 0x1ed20b8c6d70a16 0xd4e5e48d6f0cae 0xb143ea888d1f22)) (q (w 0x3b1c0c98aad0eb6 0x1bbc1d486d501ba 0x214c2388b3c8c7f 0x354016469593b2) (w 0x22843ea8aad0646 0x234453586951166 0xea483288ef0c7e 0x5c43718ce12076)))) (q (q (q (w 0x25c401886770dae 0x271c0e889cb1336 0x261a0b8c9b7027a 0x25c40188171206e) (w 0x24fc637897082e3 0x357c04a417182e2 0x1b5c4b881710c7f 0x1ed61d4906482e3)) (q (w 0x5c24b2c18b1759 0x5c601886d71bae 0x25fe0b8854f12dd 0x85c24d868d0b35) (w 0x35940b849cd80de 0x2ca60188df90e72 0x280a115c22b12fd 0x2282597cddf1572))) (q (q (w 0x166c4588657206a 0x24a41f384891a4e 0x20b410f83210d8a 0xd244678a6b1b8a) (w 0x1bbc0c783a911da 0x4f44e2893d16a6 0x2ca46fc872b02e2 0x1ba41b7822b012a)) (q (w 0xc64bf86d70062 0xc6018854f02e1 0x13424d868d1929 0xd145ef8a690562) (w 0x195209ec5c50062 0x3b41bc41718516 0xddc529422b8a7e 0x4dc6f885d48517))))) (q (q (q (q (w 0x284c5bc45d583a2 0x25fe31486d11066 0x126a594c3e91439 0x2cee24c859b0986) (w 0xbe4244806f042e 0x37e41458740967b 0xd961c9836496b7 0x37ea2e1c75b0b85)) (q (w 0xfcc81e43f187e2 0x324464987d496f3 0x41245f4813c975b 0x171401883450dae) (w 0xc2c1a7413d9bf2 0xc2e1a280d10696 0x18da5edc3031d61 0x213412882bd14be))) (q (q (w 0x130427087ab163a 0x94653787230ab2 0x35ba31bc5f70845 0x226c3ab8cc704a2) (w 0x3443778bdb111a 0x1b4c1d48303068a 0x16fc5168d2a84a3 0x4dc6db87b30d4e)) (q (w 0x14dc29c846501aa 0x1b0c0e880310606 0x224c6ca8657032a 0x18343148921037e) (w 0x14c429c484d8b06 0x9461f9825094bf 0x310258ecbc11c31 0x1c0c1284bc1983a)))) (q (q (q (w 0x2fde28b849c84a3 0x300628985091961 0x494601c0ff18f5 0x195c530889b0ee2) (w 0x17c026904b0b36 0x2764009849b2082 0x14e441580d50912 0x15fc2d685af1a36)) (q (w 0x26e22d7ca3514ca 0x24f44de89c104e6 0x9ce1a280d1130a 0x1d7e1f9875f177d) (w 0x262447489a11191 0x300c139875f1322 0x13424d851f2096 0x984339859b03ee))) (q (q (w 0x4fe244800f027e 0x14c24d85b107b9 0x122402b804d043a 0x18343688a08843b) (w 0x24dc4c889890c52 0x404c5e4889c84e7 0xebc345489d8bee 0x226c3ee889d11b2)) (w 0x13e428f82731d8a 0x2738dde 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,55314223014629288371585052),(14,287235942837641611328084156457),(17,609139345632452554493869236386),(19,7674638256168252850309),(22,136904701509780),(24,16711999542),(26,139103321989303),(29,139103724535895),(34,13208337187768711176199),(68,138555177050236),(74,1474612),(76,62870636662084321626095751),(80,100066162040855),(82,1013416031312355440),(83,35063018219430295808540720),(84,115465624137407002751516710),(86,138004683088070),(96,4612194981814492127285),(97,2556434542301248728372048908394462233072836346617652224006),(101,837771247731761301),(104,1491011),(105,63475357754257671850197139),(107,262463238002875734110222065670),(109,140754468380829),(128,1396163717401862163),(129,98966516703367),(134,12215107735),(135,1080994217999245484),(136,596755108134178589692453453983),(142,824258248953725061),(145,13577312604388663361577),(155,11363649242107862130708),(157,623979815212817127169307402387),(158,9187559539626887987368),(159,179610424167701556493985770797234492859282134497943604),(161,114362364010629),(163,708130115659372115451963482134),(173,6383316631413488566420),(174,8080394567646874599564),(184,1135037413527748797),(185,170160459558582869623214962831516609282077),(192,34156139369251539911999505),(196,10330316304961767612424),(199,563003284097769503),(202,1121527164602957921),(203,11806208975237504278545),(207,11806353092076122742801),(211,77378373745326614956466321),(220,419247152002633912475140212974032112369668),(221,16845930644),(222,1693419988130340905),(223,1032479775680835256239520129065),(225,77380587638373577205080233),(226,1116972980930379863),(236,10773132750418941878276),(237,10773348923201055662084),(240,11145210123771448621903518679906219808083902038057),(245,9335083925129450070164),(246,72543998803576541917888646),(247,810742502202318980),(248,1026915284316102788),(249,125907236192424),(250,1026919682631049348),(254,122113314174702018944639008),(259,10846928735012546469894),(260,767611684168060962188527058950),(261,10847144912193109417993),(269,127008962437301),(270,5213151264446897717124260315783303),(272,819750800968704134),(273,1035923583082487942),(274,1035927981531652233),(276,4612194981816908365865),(277,7231988469739640127621),(279,7785462856690447827078),(285,1441205211435089968),(287,132506252222609),(290,472950223541155074972583215240),(296,37783064393032572460245033),(298,1806001728584532012),(302,206716307046501),(303,792349633234360415119676465200),(305,762648444787387580319506276372),(306,4612194981816908087344),(307,262460819671553603842240454660),(308,102266259734690),(312,3800484176835083935785),(313,2676399798731083553340642640854961116349497399),(316,69288544868722721246115820953237954577),(320,136904701681845),(321,136354475212887),(325,136904701386921),(326,130302598029444),(330,1052357243690878499665100554287),(332,1720442135448510495),(335,16644964464),(336,210015110283311),(337,4169428086951623770150),(338,16107708528),(340,105016045478050),(342,1153045213423599761),(346,1966243),(352,33248928320056223494045713),(354,37783433323410446352719904),(355,139101174472756),(357,1441187618913361937),(364,262472608284849956900170817540),(366,96725429056282854917668884),(368,633901771793504325789705044113),(372,846764701547470995),(376,72845455256526777952116878),(379,1112492474403037348),(380,10537189489),(381,1117018063188598870),(382,1080969475564830864),(383,15034212510),(389,767554863178799545422083964932),(390,14646976032994075500562),(397,175926223011871),(400,127008761110663),(401,1387141674136010772),(405,3137905),(406,136905372475504),(409,9445872513350387933352),(420,563003283292323869),(424,309519165813135867924619509791),(425,63144820767606640187875270311375446045),(428,855785096552431766),(430,9076626847213997441172),(432,828761848849604741),(434,4237311749177297981555786200275051154778791982),(445,1396146124611772457),(450,1396149423549374486),(451,1876187),(452,7563885733583007129735),(453,761183107104956453),(455,981889732597473426),(456,68010157743385838343037070),(457,14020088513050473570349),(458,7708078258235046549356053585633300),(461,1711436585126035507),(469,139104395993293),(472,11363433064927097757716),(476,32038858784290777862602780),(477,307041168638452088749129244700),(478,307041168527758110209454997532),(479,1720437186572705854),(480,633893309312767021187264168093),(481,2031779),(484,9335178530957926088861),(487,14020088513050675093573),(489,11363757365882650009629),(494,549703412597448901392638066830),(495,8301899612812734611484),(496,8523265057949247488175),(497,1878069771674361916),(498,11363757328498919055401),(501,828762940978290711),(503,11437445232199360462895),(504,19647258425752038678978582),(506,37783101282017120587538480),(513,262470492037476332793527369759),(515,869299743725289634),(516,869299742987010207),(519,13208364209916567396422),(522,1842008532686258180),(523,72240992360238507778736264),(527,37782326356633689086230550),(528,15504023589),(531,37782400143611083771740192),(534,3763487110841554223108),(537,36574286156368385428193288),(540,16711688375),(549,75263934175143029258846365),(550,1107986675685154966),(553,15385052987364376748073),(555,17614360255194815450199064448174727207),(556,1135039063399170237),(557,216060880781411),(558,887298196832829572),(559,896305396087570564),(560,950348591616016516),(561,124804368744580),(563,178125984538628),(566,132506252222623),(569,127008962322565),(571,279807698323392388059114111008),(576,1468220762757849094),(577,1468229558850871302),(581,9076838540037728886919),(582,126457663250566),(584,9187519006127777194121),(587,5111761500558419922445986312814757),(594,15053020595190753755202),(597,3800484172986658922518),(599,8707894651362471149736),(600,943345372953688209717109497897),(601,65894242622850078675615876),(609,1076480171736342663),(611,941346890590560388),(613,108313439240333),(614,138554371768461),(618,13577312602189103489072),(620,1026874047126208553),(622,93997782959210404992401449),(629,7637744768020833730696),(632,1040455219517988977),(637,123314603042287727034376258),(640,34156139369260885760835601),(643,1080983771162443888),(647,1153054010859184287),(652,1153054010859167904),(659,136905707937961),(662,11363649242107861958661),(663,1837518131762454546),(669,2535563672459985595237813312790574),(677,108202919607636519708975187),(682,111225344864159681416273961),(686,1801492083522560018),(687,126035128804232467466305562),(688,127007754477703),(691,14698111124),(700,1567320846489067548),(701,307041169708493860410606764060),(702,74357276762474696936931475),(707,122113314206249757130006560),(717,130857387475110),(718,13208364209366676987945),(723,1441214007528095761),(724,37782732329121247551463465),(725,2398346975800010866710),(727,349850154720392046783113503580808788549687),(732,633900261816902501809832304760),(733,11363757332347545362452),(737,1391681011918348348),(739,15436906723),(746,2535581006341135157492696559722516),(747,68009752068149049088393352),(751,16711688304),(752,14094708639879320035350),(758,1052282282689999326292407148585),(759,9298240002969432629444),(760,1139547607807819828),(763,756683909819277361),(765,4464580473187998277652),(766,8781690634858644684966),(778,114363101937799),(781,106115154288692),(783,1607853794032148542),(784,13245325257006199382081),(785,279807395833728110513388732462),(786,4888610422728648514998616997470353),(795,96720264323759573496741948),(796,2515288684753360269625641346121769),(797,37480722248663321169739820),(798,76473450452700903064961188),(799,136905707937844),(800,564558692109422070631152033820),(804,1121527164602982598),(805,1153060607929049247),(806,1135039063399366860),(807,1135039063399366828),(808,1080994217999302828),(809,1135039063399170220),(810,1135037413527748780),(813,108203030288100962368938063),(814,108203030288100962167283753),(819,115465919294318281243648078),(820,51177630844841242047513453179290583046),(822,11363685274753373151252),(824,111225344864159682825822285),(825,131957436039342),(826,131407076245678),(831,13245271212161739063376),(833,623994323798635247736668389544),(836,16912449633),(837,96722920871109211657732156),(840,1157557611291771016),(842,8523404682729352208480),(843,11363649245956354228265),(849,4316961487351297048608),(857,15643388477438490722354),(864,76473413554725098937032873),(888,1153054011731746992),(889,14020088509751603241019),(892,32039854985043497856811012),(895,3726535069304258691113),(896,138555311210682),(898,76169410694408231476174889),(902,940872213290279993158461399100),(903,14020088505352482988085),(906,4612194980714175078429),(921,114859316620755654112813076),(929,544994935452770372),(930,170427993604127),(931,1751958533056086060),(932,1787965337157812228),(933,139104932602039),(934,1823994134176776196),(935,3318039),(936,16912449657),(937,93091568047714663261249556),(938,126035128903311657187844116),(939,1711436585662906428),(940,3514653),(941,3547445),(942,1391642524783001622),(943,594261999054361403820167397398),(944,3481873),(945,3547409),(946,14056927951404959334448),(949,3449113),(951,3514649),(952,3547417),(955,3318043),(956,262470492037476332793191841836),(957,3383583),(959,139104932913345),(960,3547423),(962,3252517),(963,4612172442924828983328),(964,3186983),(966,3252519),(970,3449129),(971,3481897),(972,42540427923871566583874687742927667350),(973,3547433),(974,1769972931565568044),(975,262472305979671133941301526556),(976,1783483730447679532),(977,14499618272979467206722),(978,1819512527466643500),(979,1842030525603495980),(980,12876304794493026664514),(981,14942340130748496445506),(984,1787978535861379090),(986,562997786539630623),(987,9482747897477018853405),(990,10920940922624901677063),(991,815242253136199814),(993,3137847),(996,140752589529248),(997,896315842521899142),(998,11363649248705133256724),(1000,63473172332690120484586986730611458078),(1006,3547457),(1007,3219805),(1009,3252549),(1010,32039522903107877290213380),(1013,3252551),(1014,3318087),(1015,126035018222850515277357075),(1016,1801489334743490578),(1017,124826092304153396034289690),(1018,14610298737421724516418),(1019,224307217989731),(1020,15385134060406556999730),(1021,15532708012996233412658),(1023,3318097),(1024,15938536382617843548210),(1025,132505044287624),(1026,7121271975399778410631),(1027,2810177),(1029,3449175),(1030,3514711),(1031,62871706577752443885592712),(1032,3285353),(1033,3318109),(1034,170427993702431),(1035,111225344864161882050388047),(1036,563016481458937918),(1037,307041169708493862060008423452),(1038,37781330218940160975044630),(1040,2150173131189928875084353894891550),(1042,1134987379439861884),(1044,51083240913905368058355783),(1045,131951194325124),(1046,80273342496854),(1047,819735405523927094),(1049,3416421),(1050,3449189),(1051,3481957),(1053,33249260523574189116170278),(1055,3449191),(1056,3481959),(1061,1035908187637710950),(1062,5050891957390517063284583551115305),(1063,37783101291024319976538153),(1064,20771641883031961537770422966644359228),(1065,1008886589873487968),(1069,279807698323500495343442067494),(1070,3481969),(1071,68009751991578509574258824),(1073,131957302001805),(1074,657604719426961424),(1075,86871553253510),(1076,4422080338314117699579800034803847),(1077,881506399244266231986032812052),(1078,36574286156377732552196128),(1079,107598382910851808959569961),(1082,4612231017761222754364),(1083,2109620683221846651329439890481184),(1086,36574286156377731746758687),(1087,10872848518),(1089,1080943079768596521),(1090,1032479776160504647003449081901),(1093,15790975927630359339028),(1095,37783101322570960462135344),(1096,1859789),(1104,1441187618913329169),(1105,132506520920200),(1107,126035128889807458127020068),(1110,1013431975908991133),(1111,68915560935102388437680265),(1119,711654507393851420),(1122,1067472972481618006),(1125,1396151622304178198),(1126,1117012568181407864),(1135,1153045214564720797),(1136,80273342496881),(1138,9335137994716411863202),(1141,828755243457372197),(1150,4169419059958408093725),(1152,140752589545632),(1153,9076879075184429613254),(1154,90166799401046),(1156,123158187925568),(1158,1396163717603188789),(1159,487302628465918862921509093492559708536876),(1160,111225344864159680141066285),(1161,933476007856036355417794060308),(1163,562980193548099613),(1165,136905372786881),(1166,11474383777786751598630),(1167,127007754363015),(1168,4612194980714644938793),(1169,4612231017761222754396),(1170,14020088513050473963580),(1171,1153054011194450085),(1172,8523251546600273862791),(1173,1693419988130340967),(1175,1616859344019447902),(1177,869298643609600052),(1181,732933045004696430901782167560),(1187,1400688211173105726),(1191,9445872484210107981972),(1192,15033376864),(1193,108202919607636519910367311),(1194,62870046294216368882516103),(1195,1026887243078115414),(1196,1026943324278480996),(1197,8412431456273702166628),(1198,4259612494375747470105333765986047986839797804),(1199,115465624150917801633890374),(1200,35062058781549237465686036),(1201,16107962480),(1202,35062317049477068147122196),(1203,2023653),(1205,15369633990),(1206,9445818447611515347106),(1212,1026920232117870678),(1215,126035128889807458127282244),(1217,562997785868541983),(1223,107599010140683813456879657),(1228,9445872513900076630220),(1230,1153060608935755924),(1232,309519165702383328294594666525),(1233,127007485730952),(1234,563016480854663218),(1235,1612350795918647366),(1236,3456759802610970293228846919682433648594952196),(1238,9076622340864584368191),(1240,1116972980930379896),(1241,17181909221),(1242,1835129),(1247,262463237744594295481530769412),(1254,9482711948403787767943),(1260,127007552839815),(1264,11363757363134139375652),(1269,1720442134777831503),(1271,2150190453584401461496005454520324),(1272,136904298733751),(1273,1459208065340842005),(1275,4169428086949476229161),(1277,11474167580812160262173),(1278,139105000063037),(1279,9076653869361651949718),(1280,6936804533563372576901),(1281,210015110283326),(1282,563001634159239199),(1283,210013029818430),(1284,2353039321721917269672125079879748),(1285,3383639),(1286,3383607),(1287,114859316620751259287593005),(1288,563003283426557983),(1289,3416445),(1290,51509734935509093791522631834990166022),(1291,1720442135448969278),(1292,828761848245551251),(1293,1616852743728062486),(1294,37781330218942360132517910),(1295,1544786353395785750),(1296,14094147717),(1297,106115153993840),(1298,2056340),(1299,36574286156377732686512160),(1300,1396149973036736534),(1301,114362498211975),(1302,3383679),(1303,3137917),(1304,37783211921961261162004511),(1305,9224385467181551575197),(1306,14094344325),(1307,16845807749),(1308,9187559539626686922950),(1309,2535603292889062664220725840937040),(1310,1387177408264028189),(1311,1387154319325175837),(1312,279805582186631672750512799761),(1313,1157562001754161216),(1314,140754468921580),(1315,563016481257619518),(1316,9150310206077084893214),(1317,3121473),(1318,140754200043689),(1319,20771337599841348607198328976205774877),(1320,140753663434974),(1321,16711999672),(1322,135255433986211),(1323,4501428928088392564768),(1324,3121461),(1325,111225640025578959729721392),(1326,2548021),(1327,1794196),(1328,210015110414430),(1329,37783101291044110716018729),(1330,1720525),(1331,210015110414398),(1332,75264155684695099590377606),(1333,100615985537171),(1334,1720442134173589559),(1335,1720443783441031223),(1336,140754199945385),(1337,1396146124611698710),(1338,132506252263560),(1339,4612077867332318527519),(1340,4501500985682430394400),(1341,4612194981816908087334),(1342,2629943),(1343,1112492474403037332),(1344,869296994543542434),(1345,1679508),(1346,1441187618577842208),(1347,609136019573626447386241253544),(1348,140753663434912),(1349,11363739315200122454036),(1350,1950104272545177622),(1351,16711614647),(1352,210014103388211),(1353,1153060609002873020),(1354,33854018585804027250196524),(1355,846777897163399315),(1356,103366442524819),(1357,3121463),(1358,1153060609606557877),(1359,36573843258872980180303901),(1360,36574286156377732552065055),(1361,10330604571072852557832),(1362,9335169459981761642529),(1363,1720437186975481918),(1364,13758939272),(1365,105015844151461),(1366,3416373),(1367,76473819441644813566705826),(1368,114363102429319),(1369,15369216147),(1370,9334881264245931221125),(1371,122609506836613),(1372,3137857),(1373,4058707070319363227680),(1374,35062058772539289297477652),(1375,279804976653788186213557207060),(1376,37783212016545651845988432),(1377,1153058410314768553),(1378,9335178524913900683425),(1379,59848063818106017361830023),(1380,1013406683718885509),(1381,131953543135364),(1382,36574286196931570010931217),(1383,1080964527896445060),(1384,3383655),(1385,210014103412795),(1386,125908041703560),(1387,950360688727212182),(1388,210013029646387),(1389,129757741736132),(1390,14966956190),(1391,8892402623948336406704),(1392,77380550699847784177729733),(1393,93091567993669817861308421),(1394,37783101291024319976439840),(1395,140754468921532),(1396,36572293687334791498874900),(1397,8892199939422498898056),(1398,7637807818416556556438),(1399,26296534932603932728795168),(1400,4612235510911798231069),(1401,563003283292438557),(1402,563003283426680861),(1403,945894393376387046459726028838),(1404,11400650854583918886972),(1405,309521886338902304169849552916),(1406,11806353092076122857501),(1407,35061247115800046077214740),(1408,1351813),(1409,136905372786913),(1410,1121500773102297223),(1411,2398324455052759318560),(1412,8449559153044570308740),(1413,2398346975799809458208),(1414,37783211921949166332772384),(1415,257509664014224383754369138696),(1416,257511175503540295367743766536),(1417,74355727132377067642077332),(1418,9445872502353727963316),(1419,15369781412),(1420,4058675545121031979039),(1421,11474437830878757224508),(1422,1040457423172247716),(1423,15532901661179784798246),(1424,4501428926438655279142),(1425,8449437548707872874653),(1426,9482766001497135546464),(1427,1139514621721690274),(1428,4611978784842451255318),(1429,11363716799950899028004),(1430,15385147574505182167100),(1431,4612122919272651931701),(1432,1121496924677243028),(1433,106115288719412),(1434,139103590695117),(1435,36876296250373396186456102),(1436,1396149973036736550),(1437,8523377655635371950215),(1438,1040451372032696433),(1439,1153060605781057684),(1440,89464348029142593159110694),(1441,114362363994247),(1442,810733703222796349),(1443,933444573017660715312148398109),(1444,1396151622304178214),(1445,9445872508401713111244),(1446,72846082535910472508784797),(1447,8855464076159572877366),(1448,37783433390982034291671069),(1449,1026913079789002789),(1450,287221736446443471758726266900),(1451,111234310031324049505558573),(1452,77380550699847784177729740),(1453,9298280541413728583849),(1454,309521886338974364513270726688),(1455,37783433354935644281241632),(1456,132506252247176),(1457,549700692145365843257385468049),(1458,77378373727303970109776029),(1459,138555176222816),(1460,10603995231),(1461,15369216133),(1462,4612231013362907389981),(1463,1441249191900200992),(1464,846777897297813668),(1465,3547447),(1466,15436030054),(1467,1135039062996721868),(1468,37783101119884784887570452),(1469,15301812324),(1470,851279847053607069),(1471,37783212016539602115731488),(1472,262462633466165444101101944862),(1473,1121499673590669445),(1474,828761849185280148),(1475,1860038327513047062),(1476,1121499673590669476),(1477,1121500773102297238),(1478,563009331411722271),(1479,11437445230550092947487),(1480,79170608898057),(1481,11806479192865823260701),(1482,563016480854868028),(1483,37783211921949166198513696),(1484,564555066070058200467288162436),(1485,1396151622304055327),(1486,1121498017812709430),(1487,882794597205459076),(1488,1032473428561901739074327486470),(1489,1720341),(1490,125909249327237),(1491,37782326356633689086279712),(1492,1794244),(1493,62870636653085369849487502),(1494,20771479613851007436380594495174287392),(1495,1126035161940942995),(1496,77380144655275139454468148),(1497,39881687934005673171805183348067860612),(1498,8080520668986331078804),(1499,14020088513050473963612),(1500,623979815286658158755778363540),(1501,36876406948852788856479785),(1502,269902968640626434001976442908),(1503,19647332212727234408218646),(1504,1108012517094457479),(1505,1769950940997263366),(1506,1212485),(1507,114362363977861),(1508,1441220604597764125),(1509,1720442133703827487),(1510,855785096552194183),(1511,175926222913567),(1512,72845455265533977341075592),(1513,1720442135448969310),(1514,2150128559605231334346751075393563),(1515,34156213156235533949059120),(1516,34155954888307702462160927),(1517,1072091135268264128056886992937),(1518,105565935476894),(1519,1121523316177813670),(1520,37783433336941040001228877),(1521,13171538285660035973180),(1522,126035128867289459990429732),(1523,633893309312739995191453434013),(1524,131957435981998),(1525,33551491928950896100589612),(1526,279807698323495988993156718633),(1527,9482747981599390310574),(1528,13208620918393929523298),(1529,4612194981816907989030),(1530,1720443782971187231),(1531,112713096372360),(1532,1153060607929073883),(1533,287236245327382478658266857508),(1534,13208377720715449483334),(1535,633883637574137181230851162269),(1536,1013429776953114688),(1537,10603651095),(1539,136905372737720),(1540,4888575750733743584399049871556640),(1541,1013423726350557329),(1543,13208377720165559099433),(1544,18445188631978360631351094354817597470),(1545,2150170653798176453410861072367660),(1546,9113547359708362563741),(1547,626450254497965287935378170004),(1548,9445872513900143747260),(1549,13208377720715449483302),(1550,1108012517093875847),(1551,309520072839564499569741529136),(1552,1022418282630906004),(1554,633883637574033570398586331237),(1555,77380144655275690485457056),(1556,1139543212715417788),(1557,8301827554674377605256),(1558,103366958029716177836752903),(1559,1286291),(1560,1135012671898640540),(1561,8449437547608159715461),(1562,1153045214563803169),(1563,11363716799951167463444),(1564,9076626847213997645974),(1565,13208364209916567396390),(1566,8523251547150365376687),(1567,8523251547150365401238),(1569,1040432129908023431),(1570,1126021967331451037),(1571,6936718953624775065733),(1572,8855301943827497287845),(1573,139105067278561),(1574,14020088513049668231213),(1576,6494006103054195196039),(1577,10551960984264655495182),(1578,68010121075103512023670824),(1579,132506520928461),(1580,140752588628001),(1581,1139516821281816738),(1583,1085494518889906311),(1584,1720443782971269151),(1585,9297978754048064987190),(1586,9298194926832661831741),(1588,4612077867331848757265),(1589,1720443782971244575),(1590,140754200043701),(1591,16711606441),(1592,132506252222624),(1593,14094443002827449352254),(1594,846777897163571333),(1595,886461786031288140784654999584),(1596,1139542662422372509),(1598,17181909175),(1599,15237573616966830579743),(1600,9150454357554480742416),(1601,1787965339640979460),(1602,7748761916965816831669981474701348),(1603,495449289687171103),(1604,210013231210558),(1605,139104060145843),(1606,562997786539589663),(1607,1116968032187777040),(1608,11806425149670160670752),(1610,131957436063918),(1611,1026918033095172228),(1612,1117018059497611305),(1613,101167217795100),(1615,869298094457921700),(1617,1445724207446810686),(1618,108202698242201285109932073),(1619,1720435537305067551),(1620,232751467765222564116929134614),(1621,14094344349),(1622,9150242661430939549736),(1623,1396151622304153631),(1625,4058747622507218919465),(1626,7674638256169058181253),(1627,58337607596435821894566047),(1628,6383334645262242160775),(1629,819747495520755752),(1630,1396149973036711967),(1631,140754468626620),(1632,115758115495227372037423126),(1633,107599010140684363347304516),(1634,299616552193046381218226233373),(1636,1711436585461653564),(1637,14020088509750529458235),(1638,14020088509750529450013),(1639,1711436585461653596),(1640,210014908588079),(1641,1139532766213562525),(1642,74960485212607560323203220),(1643,140754199961769),(1644,950363987329343654),(1646,210014103363639),(1647,11806425149670295044137),(1648,139104933036273),(1651,107598678076773038438522948),(1652,80273342496865),(1653,107598678058756989990314020),(1654,25636462686),(1655,210013029670971),(1656,389329884951174371177438968872876080545810),(1657,13134545706772720951337),(1658,1441220604597854240),(1659,828759099802173585),(1660,108312969494662),(1661,11806479192865621934111),(1662,3984960646211910934569),(1664,10920940921525859852293),(1665,1720443784716337231),(1666,139104932864148),(1667,210014103388219),(1668,1396146124410372127),(1669,36574286183420223587663913),(1670,886463599641382996314285588558),(1672,224305472905220),(1673,140752589668557),(1675,119860593524822),(1676,136901547171997),(1677,1482899),(1678,4501500985682296234013),(1679,36875705778900111823470621),(1680,170982246170686),(1681,9150292207624044707960),(1683,132504439890055),(1684,105015575683230),(1688,34155954888303853835837493),(1689,1616826354777866278),(1690,14942340134597927993410),(1692,1108018014988132518),(1693,1391629878520086536),(1694,1085473625552068770),(1695,115465993139847419222679600),(1696,2535563673064669834444415701450756),(1697,9445854497299388923956),(1698,72846082454832482526281868),(1700,74357461319984127709347974),(1701,13960265861),(1702,1153060606586691772),(1703,255035295425001063863829135382),(1704,13154820243),(1705,1000371008327802053104945807404),(1706,136904701288617),(1707,14020088509751603486811),(1708,140754199961781),(1709,72845455265533977341075596),(1710,6789217068525882196125),(1711,136905707937973),(1715,421967749342159459622661963987299036446724),(1716,13208337187768711651407),(1717,623990695655919133978085867574),(1718,1711436585125765173),(1719,14020088513050138124341),(1721,136905372475576),(1722,1153045213557817503),(1723,4280140074941199900727),(1724,1139547611433017528),(1725,126458804101254),(1727,1153060609606951141),(1728,107603142224867673034735684),(1729,7010591510958125006983),(1730,9298280541413728583872),(1731,7342560826347343609896),(1732,14093821435703349223455),(1735,140752589152401),(1736,129757876101316),(1737,52896666541324006669254792),(1739,107598678099293235598630980),(1740,13577600837514064396392),(1741,1121527164602982497),(1742,140752589136017),(1743,14130714927699797540944),(1744,36876406948852789460844624),(1745,1720497661591560295),(1746,1876178),(1747,1035925232349929606),(1748,1153054011597529264),(1749,36876296245868697047457833),(1750,107598678099293235598630948),(1751,1121528813467713696),(1752,1720453),(1753,1396151622304153622),(1754,4612194980714980483113),(1756,1121520017173127325),(1757,170427993727007),(1758,1616828004045307942),(1759,1612350795985772611),(1761,846777347407683732),(1762,1286277),(1763,139104395993310),(1764,123709957603473),(1765,123709957578897),(1766,131957436063921),(1767,1441187619047702557),(1768,1108018014988288207),(1769,68009715161149554038136982),(1770,1612420614974136387),(1771,136905708413153),(1772,15369650324),(1773,9445746389465640984721),(1774,228706539700328),(1775,11806479210458210877493),(1776,136904298733737),(1777,864791189852258327),(1778,1153060609606557853),(1779,8301967182756440096913),(1780,991299),(1781,15504023716),(1782,15839568036),(1783,1441220604597878813),(1784,2924853),(1785,302092432050332777926875299860),(1786,9187347846801680384148),(1787,1396149973036736543),(1788,17181909223),(1789,19647332235249081641074710),(1790,67102393472023290514137230),(1791,136904298733752),(1792,11363739317949035880468),(1793,17181909188),(1794,131957436039345),(1795,136905774383158),(1796,123709957972128),(1797,1876116),(1798,11275083816),(1799,1441187618913443871),(1800,125909249466501),(1801,8523251547150365376678),(1802,15369781381),(1803,1153060609002479789),(1805,123708950970527),(1806,31133566403653505653219348),(1807,1441187618913443888),(1808,36876517584271886373928979),(1809,131407076262084),(1810,262470492037476332793527459884),(1811,7674566198024459092103),(1812,563016480854884414),(1813,1013431975908974737),(1814,9335174030110768922792),(1815,7261830578286269596025549368918022),(1816,9150598493084864209016),(1818,1396180210076278806),(1819,99516138307731),(1820,123709689569415),(1821,10957861432924002074662),(1822,2150158270771006118243477641109550),(1823,828761849185247365),(1824,309517049787010571166800003101),(1825,132506252222621),(1826,1080963426908545158),(1827,132504305672328),(1828,115154243070420634778779670),(1829,13577312602188096593959),(1830,126034501659974902867107860),(1831,3969690555134157295794631275832246199942234148),(1832,950360688592978068),(1835,11437445244293988393001),(1836,170982246301758),(1837,1400686561704026167),(1839,11806479192864413949969),(1840,262472003526792244406432153644),(1841,1720443784716410974),(1842,1153060609002873038),(1843,1121497473627242550),(1844,1139547611097129129),(1845,13288669317),(1846,262460819745340580137078677510),(1847,15369273492),(1849,1720435536634175550),(1850,1008926177124515936),(1851,262474421489161483201370275844),(1852,13208364209916566986790),(1853,1022632168259496368033604354070),(1854,34897343578491753037054479002074088904417111277634),(1855,549495783079452719),(1857,126036604642849102045700197),(1859,2056388),(1860,13909394532861196697679),(1861,864795044384989340),(1862,1031427681043259561),(1863,1121527164602958022),(1864,262474118076930293647676858374),(1865,1396163717401862197),(1866,63473172402018691619650015179443634207),(1867,4464634540573453582367),(1868,933444573054567718107344601165),(1869,4612194981816908103728),(1870,309519165997544756919495245870),(1871,1819512527936544812),(1872,15237519568823499931710),(1873,8892267488467496304775),(1874,13208422760010325221414),(1876,1720443784716410942),(1878,37783101291044111051563044),(1879,13208337187768711503919),(1881,11437445232199360487465),(1884,114852565098911131977130029),(1885,6004321182859828938078344638955526),(1886,10920981455571303825425),(1887,89464347894028006462652423),(1888,14094452012774811615326),(1889,729663413110751364),(1890,1720442135247331383),(1891,93091014645392451370721300),(1892,1387177408263913501),(1895,262474118076966323544475885574),(1896,1022594089789610313059901694046),(1897,16174915720),(1898,1139511872942481555),(1899,11363487112520941248532),(1900,1720437186371239983),(1901,1139510222869782592),(1903,14610330271413866733609),(1904,114360417583239),(1905,71635976111166526131118240),(1906,1139548710609133764),(1909,7010591510957521100935),(1910,111225344855152482161532969),(1911,981897982156128310),(1914,1085493419445690537),(1915,981897982156013608),(1916,107598678076772488547999780),(1917,1387137825576951828),(1918,14905446628856040955950),(1919,6198808639032118452264),(1920,702640711069343772),(1922,107598678058758090038738980),(1923,1085469776657326242),(1924,72844643581776435227148424),(1925,1013398437381013534),(1926,7121262956101197283358),(1927,8302034724656288956432),(1928,860288145685758111),(1929,7261830578286269609536348251029510),(1930,981897982155915292),(1931,11363649248705133297709),(1932,11806425149670295044143),(1933,67102393472023290715431047),(1934,35061247124809994245414941),(1935,7010591510957722427527),(1936,562985691240636445),(1937,8264965591174996852832),(1938,1720442135448633391),(1939,6789226074075533926550),(1940,1466516),(1942,77682376317336683294261384),(1943,14094753691269427855407),(1944,13577312604388730609711),(1945,77379554472068518281486497),(1946,11806208975237504294929),(1947,860288146021327007),(1948,262472608284849956900372332588),(1949,9150409306713055330424),(1950,139104932864188),(1951,475426708082689692630238068884),(1952,596756921153919078720158818454),(1953,9150598490336890331256),(1954,1121528813467205777),(1955,9150598493085333971064),(1956,132506655170765),(1957,9445872502350774812829),(1958,140752589668559),(1960,1724926489730007071),(1961,1035937327917416615),(1962,12885893184),(1963,810733704968315012),(1965,139104932995256),(1966,11474370266987869544486),(1967,76471347307691621823561876),(1968,1121522216397611177),(1969,108203030288100962167349295),(1970,139104932864184),(1971,20771398479259925756917312190813782062),(1973,1720442132025958439),(1974,287230501269325153310246961172),(1975,13577312604388730724400),(1976,138555042955493),(1977,9445872508948314439842),(1978,126456991645830),(1979,74959267587872811111186552),(1981,1135039062862299284),(1982,2150096369234905888835677150568454),(1983,135805055565988),(1984,36876296250373398803701807),(1985,4990027413439234782682563431899199),(1987,49187399129987718660769329979488239625),(1988,8523251547150365376647),(1989,8523220018653901873302),(1990,11806425167262682431505),(1991,7637744768021773295752),(1992,51343966925628170535061760270892761132),(1993,2292174748148336360236650099695622),(1994,9445872513895646904477),(1995,140754468503740),(1997,13208364209916567142451),(1998,408555275982403930960687833136),(2000,77379554427030321373634614),(2001,140754468937916),(2003,132506654990502),(2005,62870636653088118829883534),(2006,633901769136785821771504099348),(2008,1153054011261837488),(2009,9076879075184429351078),(2010,37783211921949166198325279),(2011,1720437186975457367),(2012,7220825055145248243908484553678899),(2014,1000289707808124493122297569312),(2015,3468280652822214918176),(2016,1008892084880941089),(2017,810742502202318983),(2018,139104060399804),(2019,1860053722622074935),(2020,14020390286112150470763),(2021,14094443012725268029534),(2022,279807698323486957053413761044),(2023,18777495536829660305784121529328787462),(2024,140752589545631),(2025,2150098845719558045365482201071620),(2026,65894242622850079749456006),(2027,1876131),(2028,1400681613432176702),(2029,86871082803233),(2030,7084410015749225414812),(2031,846764701413154949),(2032,35061247115800046077345812),(2033,1693422187489140777),(2034,4605257709405457077895853225329640073136275522),(2035,139100570427549),(2036,139104932913377),(2037,1153045214363517087),(2038,9445872508947844579485),(2039,14093821435702678134815),(2040,37783101282031965806452767),(2041,37783211921949164319268893),(2042,1130507972356915350),(2043,1117019159478968419),(2044,945894393044345653132953894950),(2045,139104932995303),(2046,13960249479),(2047,1153045214363123871),(2048,77380107905921424382885918),(2049,124809201172684),(2050,140754468757692),(2052,1117018059967471669),(2053,1116971880478482441),(2054,51177428023221085793878941840464576518),(2055,67128366809123975659019971189421637652),(2056,9335169459981761642526),(2057,1441214007528054801),(2058,139104933036257),(2059,15237519568273610039358),(2060,4612194981816908169281),(2061,5192920855579152075275764611096745),(2062,34155954888307702126534694),(2063,1067478468093321348),(2064,71637267356225689452093606),(2065,111225344864161882050142253),(2066,1876132),(2068,936856487049109669),(2069,1139548711078707320),(2070,1153060609002528949),(2071,277330607474187983474303238160),(2072,8855419053362740609158),(2073,13909408048054568132653),(2076,67103463518288104782012558),(2078,309519164374105167747145441300),(2079,15839584485),(2080,1013430326641557663),(2081,36876406930837838443765801),(2083,111225787599531549271654441),(2086,74356280566225577106915463),(2087,2292184663457153335725910523191327),(2089,1950076232314028040),(2090,136904701649089),(2091,210560839286815),(2092,4612231011163213062175),(2093,131957436039359),(2094,1139537714687090857),(2095,85767678763029),(2097,178125984538633),(2098,562997786539687967),(2100,9334867740801054703756),(2101,609124836751527081486377599138),(2103,936857586560737447),(2104,18481969920329166406300637402166098345771139200296449997226030),(2107,1121497470607294528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262445582d3208d 0x217476289371322 0x1bbc3b3876d145a 0x220c306888e8edb) (w 0x24f44e089b907e6 0x1db409280ff130a 0x276424d818300be 0x166c32b82730b6a)) (q (w 0x354075813f043a 0x16fc29c84650ad2 0x4c4818ba90d7a 0x299414083450912) (w 0x3fa40448d550b5e 0x1b5c37483731606 0x2b2c01880951bf2 0x4fe04a8a351606))) (q (q (w 0x250446983af19bd 0x224c3ee8a13199e 0xebc68e421d9136 0x3b1410e88d904e7) (w 0x2b2a10ec6ef07e6 0x1b440b945af9606 0x26e44678381043a 0x9a44c289bd1382)) (q (w 0x234092828f01fe 0xcdc19a80eb0306 0x1db429c85b501aa 0x166c32b866f09e6) (w 0x16bc4ec804d05fa 0x1424242849b00be 0x28d4326813f09a2 0xdcc1a280d114ca)))) (q (q (q (w 0xa0404486d70dd2 0xc458182b51fd2 0x118209fc0951aaa 0x1b5c5e0802d01da) (w 0x3f52016c5330d86 0x87628985091c72 0x4fc2988533005a 0xb604a8b03056a)) (q (w 0x126209fc68916cd 0x12ca140c489183a 0x33a44294381801a 0x16be2a789788967) (w 0x3fc4db464d9aaa 0x1db677f894c8d13 0x26dc3b580ff0249 0x22cc02f8e5f0fae))) (q (q (w 0x24fc01889d90936 0x151c4db489d8912 0xfcc0fb8427177e 0x22cc34682cf0b36) (w 0x2eb2213c0310a4a 0x349c4e7860d0c52 0x24fc1d7889d084e 0x1a9458344278912)) (q (w 0x20cc2cd85cf03ee 0x2a1412b87d50ce6 0x18342df86270ca2 0x273c481871b05a2) (w 0x109c5b38ce10df6 0x3ac4e3848911a2 0x11bc22e80d5066a 0x2ea451a853908ca))))) (q (q (q (q (w 0xc425684a90a62 0x261c48c8d1b1bf2 0x24fc36b86e906e6 0x1a2401844279aaa) (w 0x12c02b8b3a8a4b 0xf7458c88ee8b9f 0x19bc27b81b71106 0x4c4ec84f31f4e)) (q (w 0x14e423484c301d6 0x166c36186570a6e 0x261c01883450bf2 0x24fc36b86e906e6) (w 0x109c2e78d55136e 0x142c4d1875e836f 0x13424d8aa90026 0x261c01881b703ee))) (q (q (w 0x149436b86e906e6 0x28d20dbc4271aaa 0x6dc53488530d86 0x346c6aa8031068a) (w 0x8ae238822a836f 0x1a542868a5f0025 0x234445980eb1506 0x12240db81930336)) (q (w 0x8ac68d898710a6 0x355436b86e906e6 0x17ca0dbc031068a 0x14fc36185310986) (w 0x37ac2d744278a72 0x1ba46aa8427066e 0x25ac32644278dae 0x29a20dbc1b7084e)))) (q (q (q (w 0x8ac68d81b708c6 0x355436b86e906e6 0x12ca0dbc031068a 0x346c11581b70912) (w 0x1b5c3748373005a 0x2546aa8031068a 0x233c1398984805b 0x18dc34541b78dde)) (q (w 0x3b141f9889b0fba 0x9ce1688bc88457 0x28d40768b011ca1 0x18a40c98b5c884f) (w 0x32ec4a488c30da2 0x24da231c9371282 0xebc46744c38eda 0x130c23144f7930a))) (q (q (w 0x2d413f809088c7 0x4c818427f8176 0x14964bc89b68a1b 0xab2286c0170a19) (w 0x146c71542ad835a 0x17ce37a88208b5f 0xd2a31bc5c51639 0xfcc35886a91cb6)) (q (w 0x1a260c289a08c9b 0x1de2345c5731cc1 0x390466746958ada 0xe023afc6ef124a) (w 0xfcc5a843818026 0x233c4c286ef0da2 0x3a723b6c9b9138a 0xe9c78e48838cbe)))))) (q (q (q (q (q (w 0x8e47e18220913b 0xd14277866f17be 0x886016831d0062 0x85c124901f1f89) (w 0x371417c8077167a 0xb4416a893d1162 0x2c1c1cb82bb1382 0xec01883031616)) (q (w 0x17247fd802d063a 0xb418e803b130a 0x13be1cc8b548473 0x166c64a82ab1731) (w 0x20ac03784890936 0x7dc5298dc506f2 0xc7401883450472 0x1dfc6178ffb005a))) (q (q (w 0x6744c242398b92 0xc7401d877f0472 0xfcc44e4239805a 0x1dfc337c985119e) (w 0x1b5418e803b0062 0x36ea11cc239005a 0x37e24bcc89b16e6 0xc7411c89a3964a)) (q (w 0xc744d14239805a 0xec4dc49a3805a 0x345a534c02d063a 0x11bc59a82211752) (w 0xb418e803b1bd6 0xde482e8a530b8a 0x1dfc5348a531b36 0xc7401883451346)))) (q (q (q (w 0x7ba110c239005a 0x11ac31b84c5178e 0x4f412b8683095e 0xb418e87410516) (w 0x4f66fc85c50442 0x12446fc86911b21 0xc41a2891b06f2 0x8e6529802d063a)) (q (w 0x123e247868d0c91 0x8c18cc3190af9 0x123c5e084b3002a 0xde42398ef50472) (w 0x4f448d8f491ba2 0x1b5c2e28a531bf2 0xc4016831d068a 0x4f62a7876c8047))) (q (q (w 0x8e64c38f2111a1 0x14e4071813d16ce 0x8c1108031005a 0x28e4239c91b0a6a) (w 0x12461108740891f 0x18342ea80d514bd 0xc0c5b3893f138e 0x12be1108031005a)) (q (w 0x23b2262c0e314bd 0x2dcc6dd857d8a9e 0x1b245b48fcb1136 0x31c06580c902ee) (w 0xc401683450dae 0x6545f482b70a72 0x10d422282a5095e 0x11cc24784910516))))) (q (q (q (q (w 0x37e4374802308ca 0x5c29a86d70632 0x32c29a85368197 0x14c46d840cb802e) (w 0x240c244845f032b 0x1b5c48d82b50a1a 0x65400643198196 0x65606584890966)) (q (w 0x85c11e8e6b1d85 0xde40ca8a550bf2 0xc41a280cb0632 0x1b5c374802d063a) (w 0x13a45e08d488197 0x12143a08e8f0516 0x1b5c6fc80cb1ba2 0x32e1108031068a))) (q (q (w 0x4dc6b689451d21 0x284c314834d141e 0x224c4ac8b730eb6 0x298414885df1136) (w 0x195c64a874116b6 0x15c24d859b0d1a 0x178c078810d0096 0x8840188303068a)) (q (w 0x122401c80231bf2 0x1b0c29c80d50afe 0x5da0cac02d0196 0x10d42228bef056e) (w 0x1d040378f2c847b 0xca40e4823d06f2 0x195c530889b0eb6 0xc0c18e83450b36)))) (q (q (q (w 0x122401686d30442 0x11140bb423d8062 0x14c590837907ce 0xbfc11e81f7042e) (w 0xc0c18e83450dde 0x6542bf8031005a 0x1b0c2b2853901aa 0x400c36b86e91bf2)) (q (w 0x27343a041958196 0x15f211ec48906f2 0xadc0bf8b69140a 0xade244859b0ce6) (w 0x23b4478884d11c5 0x14c508817f05ff 0x111425782b703ee 0x246c14585df086a))) (q (q (w 0x8840188345047a 0x8c6fc86d70dd2 0xc748018ba908ca 0xade0ca80cb005a) (w 0x8f482d844502f9 0x166c077868d0ace 0x15c0288c450936 0x65415b810d0096)) (q (w 0xd1400780090912 0x884018802d063a 0x37e436b86e90d7a 0x11720bec0cb2006) (w 0x14dc6d885690192 0x131409e8238832b 0xb429b8db108ba 0x234a11cc2210062))))))) (q (q (q (q (q (q (w 0x2bc446188cf109a 0x1bbc018802d0606 0xade38a88d0847b 0xb411e89c7127e) (w 0x5f411c85df0516 0x32c0e386c32006 0x8e42ef82f90046 0x1b0c0e3900302fa)) (q (w 0x23ba0bec0230196 0xbfa0e3c9b71306 0xc40e38b69140a 0x166a0e3c023005a) (w 0x5fc27984e71456 0x10d422281c70146 0xbe42e787410516 0x1ba46fc82210cee))) (q (q (w 0x5f424284ad0dae 0x3e9c285906e8473 0x177c1bc8963090a 0xb418e8031068a) (w 0xbfe0be86d70dd2 0x88417f86771b09 0x111457681c68633 0x32418c828b086a)) (q (w 0x14e46d880ef018e 0xc740be82ff0472 0x1ba46fc86c3005a 0x88409f86d70196) (w 0x326110813e818f 0x14cc29c80e30279 0x88401880750966 0xa2c23482810046)))) (q (q (q (w 0x1d02065c6d7018e 0x11a4065849d0a2a 0x37e414580c70442 0x1b0c53280c68197) (w 0x396c46540cb8196 0x1dc5fb413d8dde 0x66c1f98dfa82fb 0x11a41d4817d1166)) (q (w 0x31c0168303130e 0x32c4db80ff0192 0x1ba2065c28b0062 0xd1436b817d86f2) (w 0x32c016831d0062 0xbe43618280838f 0xadc11cc4690a6e 0x324063802d0dae))) (q (q (w 0x32c49f8023138e 0x8f20e3c1c70bbe 0x31c01186d70472 0x3240e385df0196) (w 0xd1436b80cb02fa 0x8e018802d063a 0xe1c2cd8bb30ce5 0x122410b806f095a)) (q (w 0x31e6e282f9167a 0x1c244c48627207d 0xed43ad888d124a 0x264406388c9147a) (w 0xde458186d30606 0xc74018834514a6 0x8c04486ef005a 0xf8c46940c98442))))) (q (q (q (q (w 0x24345418f7b0f82 0x31c81e88cf01aa 0x22741d48b03063a 0x8c04486d307e6) (w 0x31e018802d0442 0x35429c891f1055 0x23644b08dc5185e 0xfcc44e80c71382)) (q (w 0x2c0c1bc80c90752 0xc74018834514a6 0x88401180890da6 0x144c286402d805a) (w 0x8c82a802c8063 0xb62b7870c8047 0x31e43784b70d0d 0x2de2064c4f90301))) (q (q (w 0x29642dd40cb8752 0x2c6a0bec6d30e12 0x16ac486813d0cf6 0x1bbc36980ff0752) (w 0x3741da817c827b 0x6061ba809482fb 0x189c2378adb1b49 0x2f4c4498a131ade)) (q (w 0x25d44bd89690dde 0x8c7b08c6f012a 0xebc66441c79bc2 0x886637896912e6) (w 0x8e64ba8e070a4d 0x8844408a2d1cc6 0x15fc04481c71bc2 0x31bc4bd42218046)))) (q (q (q (w 0x3322110c221047b 0xa2e7318281945e 0x234c36c8d5f168a 0x231c46c88c911aa) (w 0x15fc01181c70442 0x23520e3c0891bc2 0x3041f98b451e3a 0x88604a86d30046)) (q (w 0x40943748c012051 0x26247b8838708de 0xed44498a131992 0x8844c588c91cc6) (w 0x2246f08023012a 0x20fc6b4875e8443 0x22547c08da11426 0x17fc2e086291126))) (q (q (w 0x23244c486591cc6 0xd14068898b131a 0x346c43242b78dde 0x126c6a5807700de) (w 0x3fc326854d08f2 0x1f7432c9013036e 0x29b444a880b1136 0x33244ea41b78dde)) (q (w 0x284c0db8c6505ff 0x16b415b8a6d1126 0x1bbc1108a711ec2 0x2246f0857f0046) (w 0x1f746e741b7838e 0x29bc1d7889b0443 0x6dc4c888d907e6 0x2242bf8de1038e)))))) (q (q (q (q (q (w 0x147c03b880e836f 0x16642cb88b90a0e 0x23dc15d81830336 0x71e7078423084a) (w 0xdd437480eb14fd 0x71c1cb83a9012a 0xfcc537889b0fba 0x177c4c8823d0afe)) (q (w 0x25ca0e3c1b70112 0x33243748c6f1ee2 0x2240e388931426 0x8f45e98238847b) (w 0x1bbc0e3857f0046 0x2b5477742398112 0x16642cb851f00ee 0x332447388a912e6))) (q (q (w 0x1f74509831b0b4e 0x25d4731889b1126 0x15fc011823906de 0x35aa11cc089038e) (w 0x399c2d6849b08f2 0x29c47b0806f18de 0x2a5c470841b06ea 0xdd40db83971402)) (q (w 0x22411c83a9012a 0x31bc4b44239838e 0x1f9211cc2391bc2 0x36846cb8d6d03ae) (w 0x19643148dad1f02 0x1bbc1c986d31066 0x8f673188931426 0x124c24e806f0919)))) (q (q (q (w 0x165c600850d08d6 0x26246dd88e90b32 0x398c44d8b730472 0x2246f080231316) (w 0x8f218cc1c70afe 0x15fc18c84458bfe 0x262c11c81c70112 0xc666f0898d0046)) (q (w 0x36b41cb81c905ed 0x262436886290516 0x2541ba8f610dd2 0x398c44988330632) (w 0x2242bf80231316 0x3a6a18ccde1038e 0x18a480e8dad11d6 0x224c41983f30da2))) (q (q (w 0xdd468c446b9cc6 0x29ba242c09508e7 0x382a247c3a90502 0x40f44ea849181aa) (w 0xea424780c107e6 0x15fc0118319090a 0x8e40e381b70112 0x71e5328998836f)) (q (w 0x3f6448642399b4a 0x1ae411c431987e6 0x8e639686e30d6a 0x166433a41b7836e) (w 0x1dc12181b30de2 0x40c7458d7b14ea 0x14e438c8a8902b2 0x8c37186b50d72))))) (q (q (q (q (w 0x56639b8a71180e 0xaac12b86551b51 0x2b841218b608557 0x19d2121c51d0d36) (w 0x1bc45182430556 0x1ae46bd84ed14ca 0x301c0ac86e32036 0x19dc2ef87370046)) (q (w 0x11945044159836e 0x16246bb9070836f 0x1b442e0846b0a96 0x196c7c08c3b03ee) (w 0x224c41986210bfe 0x1964762889710ba 0x2fe2121c3750dde 0x39450c42ab8e5a))) (q (q (w 0x328c18d446b86ea 0x3044b9448587f2 0x12be4ea89db091f 0x12de0be86291311) (w 0x13166dd8401128d 0x2322273c3f31039 0x12de4b48991096e 0x992283c1931e01)) (q (w 0x25ec4ba88a905aa 0xea4257850715fe 0x369436984b701aa 0x346c29980950a72) (w 0x1d403b806f1056 0x11fc7c945278dde 0x29ec1328b5d0a6b 0x25cc5a78d6b0da2)))) (q (q (q (w 0x25dc4bd86ef0e06 0x1274299821c8acb 0x159e23783871b4a 0x231c63181930ac9) (w 0x1596381897512de 0x3ae450e868b083d 0x23644ed80ff0da2 0x284c50b86651382)) (q (w 0x3b1430c8a030faa 0xfcc21287d3145a 0x24944ea45698dde 0x1f54509856913c6) (w 0x15a61f986ef084a 0x15f60c18dc90a0d 0x13dc46c824311a5 0x15a463283af168a))) (q (q (w 0x89c01185650afa 0x90e6f0870301a2 0x21740fb8cdd20e1 0x22247248a2d106a) (w 0xdd43af8881110e 0x163c2c480951f02 0x196436885c10bfe 0x262415b84b701fe)) (q (w 0x26144b489911192 0x159c121898b131a 0x31bc06880230a4e 0x90e6f082b50dde) (w 0x300450484651751 0x13141ef85b509f2 0x1b4431485c10bfe 0x25a44c889890cb2)))))))) (q (q (q (q (q (q (q (w 0xade0a280231316 0x2bbc1bac11f12c1 0xfcc1d486d31382 0x30409e89ba896f) (w 0xe2c756413d896e 0x25ec4ba8a7b04ca 0xadc1d484af027a 0x1bc2b38473012a)) (q (w 0x90c6e28c2f1056 0x31bc6f08023056a 0x1cdc528413d82b2 0x4f60ac813d0487) (w 0x344c7a68a510a19 0x4f45b3872d0556 0x185209ec1590b42 0x3f920acc50d1c72))) (q (q (w 0x2edc51d888109fa 0x170432c86290bfe 0x19fc73e42b78dde 0x27ac15b856f0b4a) (w 0x1bbc2ff85c11cc6 0x2fea15bc6590c52 0xe2e166862d03aa 0xefc239c6711cf9)) (q (w 0x12be5688a2d10ba 0x170432c87b30f72 0x3d745a444b78bfe 0x226c1df8d0c89fb) (w 0x3d12293c659108a 0xf3404a4565835a 0xdce1b98094879b 0xcb21c6c38d0e01)))) (q (q (q (w 0x1f2477b45698cee 0x1cec0d58d751ffe 0x3bdc2cf8d128afb 0x2a9a2d5c57d0e76) (w 0x1004636809512f2 0x252401189430afe 0x15f4471873b0ad2 0x1cec2d989f1126a)) (q (w 0x12a45a545cf8a12 0x365c63f88308bab 0x17544a686290da2 0x2ea41c384651282) (w 0x8c4a185cf0b56 0x238c39d85691292 0x15a64f889350afa 0x287c44d8a8d0a99))) (q (q (w 0x17fc661457d9d52 0xadc5178cce8b57 0x25e465342b78da2 0x15a42a7893e8b9f) (w 0x31d404a4569927a 0x18562a8893c8bf3 0x18b65018e250fa1 0x2ed40ae83d1011d)) (q (w 0xf4a047c4a90346 0x361a0aecdf714ba 0x1b0c249849d1c2a 0xf4623785370a66) (w 0x120231bca5f18a9 0x3ac04a464989a2 0x1c0c26183a901d7 0x8c4a1464d926e))))) (q (q (q (q (w 0x19ee4a4873f0cb2 0x25233fc6d30ea9 0xc4c04a46839716 0x14e435c86e88627) (w 0xea43698b968d17 0x1a465c180948d1b 0x24f42a886e31295 0x19a236bc6d90e6e)) (q (w 0xb72334ce6d1cf2 0x93216ec19301ba 0x252386c249066e 0x7a404a43d787ae) (w 0x7760ee809483d3 0x25219dc33b0129 0xd8404a433f867e 0x1d564ff809486c3))) (q (q (w 0x25219ec33d0129 0xf2c04a436986d2 0xd061a080948797 0x3ba1a1c3430129) (w 0x39c04a40ef863a 0x386070809481cf 0x252072c0e50129 0x3b404a4335866a)) (q (w 0xcde19b809481db 0x2521b8c3710129 0xd9c04a41e383c6 0xc3e187809486cf) (w 0x252197c32f0129 0xc4404a43318662 0xf161e280948623 0x2521e3c3c70129)))) (q (q (q (w 0x28dc04a41e583ca 0xdfe18e837e8eff 0x7ba1bcc31d06f1 0xc740fa41ef863a) (w 0xce619c809483eb 0x2521edc3db0129 0x2b0c04a43d987b2 0x1f965b880948fa3)) (q (w 0x252405cb890129 0x2ad404a480f9626 0x21365be8094903b 0x25244ecb310129) (w 0x2e1404a48a3984e 0x23ae5dc80949153 0x25248dcb270129 0x30cc04a491f9872))) (q (q (w 0x251e6108094924b 0x2524acccab0129 0x327c04a48af915e 0x260e66a809492f3) (w 0x2524d1ca350129 0x357404a49cd996e 0x2806582809493ff 0x252508cb230129)) (q (w 0x29c404a4a199bea 0x28ae54e8094943b 0x38b251ace3f0129 0x38dc04a4a37863a) (w 0x294e18e8b089473 0x25252ace170129 0x36c04a4a599b86 0x1f2e3e5809481b7)))))) (q (q (q (q (q (w 0x25217bc2f70129 0x30fc04a435d86ba 0x29a679f809494bb 0x252536ca970129) (w 0x29fc04a4a719d1a 0x2a367f3809494ff 0x25254bced50129 0x31b404a4a9d9c22)) (q (w 0xee18e803a956b 0x3f723ccc31d0f31 0x3d7c04a4ac3863a 0x2b5618e90209597) (w 0x25256dc31d1629 0x40b404a4ae19db6 0x2bbe7b9809495db 0x252360c6c10129))) (q (q (w 0x356404a41118222 0x2c0664d809495e3 0x252581c31d1ead 0x346c04a4b0598f2) (w 0x125e18e84969613 0x252589cd510129 0xc747e44a999532 0x7b60f68094962b)) (q (w 0x2520f5c1eb0129 0xc740814b1b9c8a 0x86e10d80948207 0x252225c44b0129) (w 0x41a404a4b1da0d6 0x7ce18e81f29643 0x25208ec11d0129 0x109c04a431d8f7e)))) (q (q (q (w 0x14962928094884f 0x252235c46b0129 0x196468640958e1a 0x1634201470d8b82) (w 0x138441044038b26 0x1efe37787231406 0x21744388a2d1a7d 0x41c4164b2390f2)) (q (w 0xdec4df4b258212 0x17724dfc303069a 0x181c32c85e90b7e 0x7fc0e4863d1382) (w 0xddc49e841b173a 0x1f1442080231376 0x1a843038c1a964f 0x7fc59383290bbe))) (q (q (w 0x4dc4dc80231376 0xdcc20d8b9d0606 0x1f144208377127a 0x196471d8232964f) (w 0x249c0f74b318c0e 0x1a8459889c10c7a 0x6c0e780670652 0x1cbc01189bb03fe)) (q (w 0x2e7418181371372 0xddc49e83730836 0x2cee7728c188c7b 0x26f41cf8b27137d) (w 0x8c4dd81ff132e 0xdcc20d8b9d0762 0xec631e8377127a 0xc9c1948cdd0775))))) (q (q (q (q (w 0x210444d85e90d42 0xc0c4de87c516e6 0xa440a2870303fe 0x196430389151e96) (w 0x33f44dc8b3b1382 0x24f41b9871d0c4e 0x1cbc20d8b9d06ee 0xeee1ea80231376)) (q (w 0x374c4588501136d 0x3ec0d18a1505c2 0xfec47680f101e6 0x2ce4684834d07ce) (w 0xc0c4cb8915137a 0xb861ea871d0c4e 0xb841dd80d5129d 0x191c4e08d170c0e))) (q (q (w 0x33f44dc8b3b1e96 0x1c7438c86270df6 0x2e740ff8373122a 0x26ec1bb893d0836) (w 0xb861ea872f0046 0xdcc06a8b3f20bd 0x1cbc7d143bb8e5e 0xc9c3508c1a8a03)) (q (w 0x27043038501072e 0x1f145568841146e 0x38744dc81ff0f82 0x2e741b983030776) (w 0x11941bb893d0836 0x26fa280c0231376 0x8c411982c900ce 0xc8c3dc87970c7b)))) (q (q (q (w 0x26f41cb83fb142a 0x3ec0798b39132e 0x181c0ff8501069a 0x38744dc8a371382) (w 0x2e741b983030776 0x8c4dd84650836 0x1cbc7d18377127a 0x14061fd8a148777)) (q (w 0xc9c1d8c3970761 0x181c32c85e90d42 0x233c82f82631382 0x2ab442089b905c2) (w 0xc0c3e087c509ba 0x106c5ce81ff06e6 0x8c4dd8377127a 0xc8a131c3bb0e5e))) (q (q (w 0xb84467905f0762 0x2ce41fd8a150776 0x3ec4cb89bd01e6 0xdcc1818263069a) (w 0x26ec1bb893d03fe 0xb8620d8b9d0046 0x1e5c2ef86070c79 0x3ec50a82e10f72)) (q (w 0x2ce41a683fb01e6 0xc0c4cb89bd04c6 0x106c5ce81ff06e6 0x8c4dd8377127a) (w 0x19c1fd8d6684c7 0x8c411982c9057e 0x265c4de85df0c0e 0x3cc59c87b90f2e))))))) (q (q (q (q (q (q (w 0xc0c3d98a0d069a 0xddc49e81ff06e6 0x106c5ce80231376 0xd3407980fb0a02) (w 0x26f43d98a0d1672 0x7fc1b98303132e 0xddc49e841b173a 0x359a170c0231376)) (q (w 0x14041fd832901be 0x7fc1818b3906f6 0x36e207dc0fb01e6 0x11bc0f943b19b46) (w 0x2b8a1ddc37706e6 0x283407d44dd81be 0x26f408982330f22 0x181c1f281ff132e))) (q (q (w 0x24f401189bb0bbe 0x2714369832906ee 0xdcc18182e104c6 0x26e207dc41b173a) (w 0x26ec07d84ab0776 0x106c5ce83730046 0x2d4a07dc377127a 0xdcc1bb80fb0776)) (q (w 0x1164771865281f7 0x1adc7bf85db0992 0x2cdc47683e70346 0x28f437784c5119e) (w 0x7fc18180fb0e06 0x19dc1138b530392 0x8c4dd86590c0e 0x2ce41fd89be8227)))) (q (q (q (w 0xc9a0d1c1cf0396 0x98e1cb83d520be 0x181c0ff83e7166d 0xb8601189bb0cb2) (w 0x189c1708d990891 0x1a8435382630e2e 0x1f14420885d0bd2 0x44c4e2872f0346)) (q (w 0x265c4de86b50cb2 0x181c0ff830301f6 0x28ea089c0231376 0x1de427d8e9d0ade) (w 0xfec2c085850f4e 0x68c59b8e7f123a 0x26dc36986ef0cb2 0x26f4397873b138a))) (q (q (w 0x181c0e581ff132e 0x3ec37280231376 0x35cc4e041138226 0x2cc2089c0fb0226) (w 0xe5c35081a71722 0x173c191832911da 0x1ad46f2865920be 0x26ec0ff8303122a)) (q (w 0x26dc39785df0046 0x1b9c08980fb1eca 0x1d220d3c0fb0e5e 0x1f143d087970f7a) (w 0x26f437789bf1cfe 0x8c4dd81ff132e 0x278426e832901b2 0x69c4e286d307ca))))) (q (q (q (q (w 0x26ec08985df0c0e 0x8f2089c3030046 0x170415b8a090b4a 0x11bc4dc86290bfe) (w 0x265c4de853708ca 0x8c4dd86590d72 0x27144db81a78da6 0x24545b2872f0e76)) (q (w 0x26da0e5c5df01f6 0x1cbc39d89c515e6 0x98e07d86ea847b 0x3cc16480671acd) (w 0xd3466e82310466 0x28b43cb82950346 0x1ecc3dc8a0d15a2 0x26f40ff81130c0e))) (q (q (w 0x177c32c8303132e 0x98a089c0231376 0x24f40e588cf047a 0xc0c2e788ed0226) (w 0x8c4dd85df0cb2 0x68e39d82628227 0x1b9c089c113136e 0x1ad435c81c68397)) (q (w 0x71e33b85c90dc6 0x8c610182c3160d 0x27140e389b31371 0x33746b341c78182) (w 0x26ec5bb89b8847b 0x98e33b86050c16 0x355c1c18cd11c79 0x284c43a8e890d02)))) (q (q (q (w 0x291c43c885d10e6 0x3a644388a2d14c2 0xa5637786cb0dbe 0x1f52170c6cf1989) (w 0x3b221c1cc910cfe 0x130c33f43bb9be2 0x142401843d58e06 0xa9c15780ba8063)) (q (w 0x3762157c84d035a 0x13c3e581ed0d86 0x7b65898493093a 0xf961d981d51d59) (w 0x359c29786631aed 0xb431a856b094a 0x170437787090e16 0x13266e28d22805b))) (q (q (w 0xe5227dc1ff174d 0xe563698aad1426 0x124c081802908bd 0x159c7058533043a) (w 0x117e1c38da508de 0x23e20a1c4710285 0x36c4581450192ca 0x1b7c33f88728a5f)) (q (w 0x3a522c0c0dd076a 0x36a22c2c3090dde 0x26422e4c73d05e6 0x15b460842a5854a) (w 0x18f609a882a8b9f 0x25fc666802504cd 0x99e3148a1317ca 0x3d522bcc1490af1)))))) (q (q (q (q (q (w 0x27144db896f006a 0x194e1fb83ff0aa2 0xcfa350c0f30411 0xe141de47178d76) (w 0x1f745b984251196 0xe9c6fd43bd87e6 0x1aac68e47978606 0x24f23dcc3f31bf6)) (q (w 0x7dc02f822d012a 0x8ec1a781250576 0x3543ee8b730ee2 0x43c38d4095833a) (w 0x16c3b684991eb6 0x1ad40f281dd0672 0x1bc374824f049a 0x3b4072882d0302))) (q (q (w 0x27040368e46845b 0xb3c168846f1162 0x20b4116893d0a4a 0x154c4e180e501da) (w 0x8b615d85a10836 0xfcc467819d0f2e 0x1db63958a1c8673 0x27140ff89c1127a)) (q (w 0x1aac5a889bb142e 0x270c1a58e350046 0x2efc3e98553141a 0x25444d83390852) (w 0x6741f988cf0f2e 0x1b0c59a850c812b 0x126429b872b09ca 0x11bc5d48f97093a)))) (q (q (q (w 0x1c7439589c08673 0x7d42968287096e 0x37c4e283391372 0xddc4c2841d0752) (w 0x265c4de824d0492 0x8c4dd801b0576 0x25bc181813d136e 0x29344c2433998de)) (q (w 0x233a20ec3a70f6e 0x1bc416841d185e 0x271200dc01b0672 0x1ba437581a70e5e) (w 0x4f44db83770bbe 0x26e20d3cc6f12de 0x7246b38e6f1e2e 0x2bfc19280d501be))) (q (q (w 0x196450b8ad30d3e 0x2c2c1018997137a 0x26ec1818dfb01e6 0x1f4c5168a0d0046) (w 0xfcc21287d5155a 0x35fc0fa8f088673 0x3fb435a825704c2 0xce44e0872b19c2)) (q (w 0x1bc0ce8b0b03ee 0x24546178dc5105a 0x2614181813d136e 0x69e637896f034e) (w 0x284c20a802d1389 0x3cc06f81a7141a 0x1f4c3ea82050406 0x37ec5aa88cf127a))))) (q (q (q (q (w 0x3c7413884251616 0x26ec4cb89bd033a 0x1b541f983030046 0x1ae429b402d9372) (w 0x11bc20ec6e904c3 0x13963618536896f 0x382c25b8337162e 0x23142ec44b788de)) (q (w 0x904361849d0932 0x40940f98ba90a6e 0x7ce25b846f0dd2 0x2704120c3f313ed) (w 0x24f44b785250e6e 0x8c4dd81810c7e 0x1ba407d89850dc6 0x1c144e044b79372))) (q (q (w 0x2afa292c72d0e6e 0x14dc06a86bf13fa 0x3fd438d47b78a7e 0x11c443b8b25072e) (w 0x2aec1f387b708ca 0x189c31587a51a6a 0x2fec0fb81fb11da 0x196441d838b190e)) (q (w 0x26f416887050dfe 0x180c5a986d5132e 0x6741bc80231376 0x12dc49e8525136e) (w 0x261437181f31372 0x389a3dbc6e901f6 0x195c4168699099a 0x14840d08d0d196a)))) (q (q (q (w 0x27ac15d88b10fda 0x29ac21588a103fa 0x233c3ea883d1126 0xea41a488ed08a6) (w 0x1cac4e286ef031e 0xde40ce87b71382 0x2d4c2e08985137a 0x26dc01189bb0c06)) (q (w 0x26e425b893d0a4a 0x1b8c37480fb03e6 0x12de32c89c083fb 0x3a92140c2811d51) (w 0xfcc59b86ab1b7a 0x2cdc4208ea4899b 0xfcc5a486590f8a 0x7fc1f98b368a4b))) (q (q (w 0x261419689c08d33 0x154c28e89b68f6f 0x35d428c8d168f97 0x271243bc1ab1ffe) (w 0x2ba40ae8b5311ca 0x21dc4768c030802 0x26dc72188cf20be 0x24542ef89c30aa6)) (q (w 0x97243bc96f1382 0x231636e89b905f6 0x1c22088c1ab0221 0x153c4e148e58d56) (w 0x14cc70a80ee929f 0x11bc29b853f0d86 0x1bc401801292ff 0x14c4529846118ae))))))))) (q (q (q (q (q (q (q (q (w 0x14dc5b58c2f0d86 0x200e4bf846f1fae 0x25fe009850b1561 0x200c5898fd7173d) (w 0x14547fe499188de 0x1b0c4d1451592fe 0x14544c8497f953a 0x200e401897f08de)) (q (w 0x25ba3e5c5510f95 0x200a050c0a11806 0xe02401c46f1752 0x41321c0c5330a62) (w 0x3ff44d8405980b2 0x14fc559846f01d2 0x253c4e8497f88de 0x200c4bf80311323))) (q (q (w 0x125c58b497f895a 0x13c401846f166a 0x2acc07489b100de 0x143224bce0b01d6) (w 0x25fc23784971752 0x125e23784e51006 0x3f5c01480ef03d9 0xe1c018849708de)) (q (w 0x14fc4a789d11006 0x14cc29b449788de 0x7b224bc46f092e 0x3f5c1c384e58062) (w 0x26ce401897f88de 0x3f5c4a7856713a1 0x6a42da4497892e 0x1d4e3678752937f)))) (q (q (q (w 0x1ddc19380c50265 0x3e441f68fb702a2 0x2c3444987591d3e 0x25141ea888b16fe) (w 0x24f42b489371272 0x252c01189430cb2 0x31636988c30c2a 0x10ac193867d1f35)) (q (w 0x1f743ad8395107e 0x2f4c44d8893112a 0x1964377858f08f6 0x3e4451e41518da6) (w 0x5440b98253060a 0x18fc36980dd018a 0x230c0c98d1d126a 0x15a449b8939128a))) (q (q (w 0x250c32c86ef127a 0x31630a894b0046 0x179c1fb847f0cd1 0x10942158cc90cfa) (w 0x1f745098395107e 0x196444d8893112a 0x1b4c19383050d5e 0x2d7c6e585f682e7)) (q (w 0x18544a58569126e 0x3edc3cf42538dde 0x94c318862f02e6 0x5142d08939128a) (w 0x15a449b893d02a2 0x18544a580231286 0x3e44446839282e7 0xf5636986ef0eb6))))) (q (q (q (q (w 0xfdc1298fb71d39 0x19fc58683051126 0x1b4c0a88173064e 0x8c4a1865907aa) (w 0x252c2b48937127a 0x5464a289390c2a 0x23fc29c8a5f0439 0x372c4524173985e)) (q (w 0x5cc06a81510336 0x15a449b83450c7e 0x59c06281a50b6a 0xe020a8c6151296) (w 0x8ac4ac85af1816 0x6940a8893506f2 0x15a449b86e9018a 0x196433b86ef02ce))) (q (q (w 0x18544a580231286 0x230c075868a818b 0x1b8449a8d1d0182 0x15a449b80c50db2) (w 0x8c4a186590dde 0x230a0a8c6151296 0x24d41bc8d1d12b2 0x54435c86d90dd6)) (q (w 0x1bbc2b48937018a 0x252c01189430cb2 0x90c4a540c58c2a 0x3144a481518c2a) (w 0x256410e85b4818b 0xea452f8c2f034a 0x23fc062864d0986 0x18544a58569126e)))) (q (q (q (w 0xc42d940c58e06 0x1cb4155815102cf 0x18544a580c50112 0x1cb41558166818b) (w 0x12120a8c6151296 0x8c4a18dcb0986 0x59e4a68569126e 0x25340b385f714ed)) (q (w 0x15a449b894902a2 0x238c30a894b127a 0x252c1218183018a 0x146c31b41518c2a) (w 0x2c6421285f70c9a 0x318444d87dd07f2 0x15a449b894d127a 0x3c3a0b3c6151296))) (q (q (w 0x19ec4a48167031a 0x16d42db872d0e6e 0x252c2b4893702a2 0x31606288e30c2a) (w 0x3140a8ce0d127d 0xa8c1cc8e6c818b 0x40540a841678586 0x5ce30a894b0db2)) (q (w 0x153c18c84e5127d 0x11bc5d48173126a 0x24dc011894311fe 0x3142bf893d0ad2) (w 0x5ce30a894b0cee 0xde419a8c4b1589 0x34142ea80310b7a 0x3142b48f650e5a)))))) (q (q (q (q (q (w 0x5cc30a894b0cee 0x14cc117415182a2 0x3bdc0818a651af6 0x8c47f8fd1034a) (w 0x252c39685bd018a 0x11fc0b3418d8c2a 0x2f641fc8b1912ca 0x238c36a86590716)) (q (w 0xc42de8183031a 0x34141b485d501aa 0x383449f8f650e5a 0x5cc4a08151068a) (w 0x24dc0118943128a 0x24f430a894b0ad2 0x54633b80c50afe 0x59e38c83350a71))) (q (q (w 0xde40b9c6b50d72 0x383449f8f6519c2 0x5444a4872b0ad2 0x338436c86151296) (w 0x18544a581511292 0x6361ba84e682a3 0x15a449b83a91976 0x18544a58151129a)) (q (w 0x8ae49e893501fe 0x118c74d8d9d0bed 0x24fc01189431292 0x1bbc65d89411c1a) (w 0x15a449b8151129a 0x2a22117c6151296 0x17c06181250306 0x1474249849b08ca)))) (q (q (q (w 0x153423c85e5045e 0xd2c10282030d62 0x224c3b38b73069e 0x280c5c38a1f1136) (w 0x24dc49c89451976 0x15fc01189430ad2 0x252c706893f018a 0x24f449a80ff0c2a)) (q (w 0x25344a086d10456 0x1b5c4a440c382a2 0x30c57883a90516 0x24dc01189431282) (w 0x2534062857f0ad2 0x252c0a88e0d127e 0x80e40180c38c2a 0x229423c851f12d5))) (q (q (w 0x32ec07f90130afa 0x24f42b48937126a 0x226c3ee8e0d127e 0x252c01189431cc6) (w 0x2534062857f0c2a 0x80c4a48c7d02a2 0x30e06186151296 0x24fc06185ad07a1)) (q (w 0x2f12101c0c51c1a 0x252414585ab0c9a 0x19ec53088931066 0x24fc06187370ad2) (w 0x2534062857f1c1a 0x252c011894302a2 0x80c4a040c38c2a 0x1b6431f40c38186))))) (q (q (q (q (w 0xc9413a8680818b 0x39b20a8c3a5059a 0xe6461b4203808e 0x1a0413b84228457) (w 0x1cac199422f859a 0x94e1fb8ed88487 0x9d603f80e702c9 0x3432136c26d1655)) (q (w 0x1c8c3ce86a70fd2 0xa4c75242779a0e 0x10c51442ab99a2 0x28c02e43259672) (w 0x1a9c6c0871a8147 0xf6c38e43338dda 0x1a482943758e62 0x6c439288bb1136))) (q (q (w 0x3fc48085910802 0x270c4669011154a 0x1bec376841b0b42 0x350c1638f9708d2) (w 0x14e406a87030d6a 0x30c39a8a2b0d7e 0x2842f088ec87a3 0x3f445b98a2d0afe)) (q (w 0x345c43d88711e9a 0xd141e88551118a 0x11bc2348a2b0df6 0xf4639a82c71f2e) (w 0x294437884f30025 0x2b8436082f308ba 0x1dfc234846f07a2 0x2c245158f970df6)))) (q (q (q (w 0xb1e39a841b058e 0x2dd21e8c2f30de1 0x2f52231cb7b0e86 0x17fc73f8da109fe) (w 0x22ec4f284011952 0x27b480888db13ba 0x194413580ad08c6 0x1684068871d0c4e)) (q (w 0x134409e82c70606 0x6bc0c184ed0afe 0x3f4405089010362 0x1bb420d82a5068a) (w 0x266435f853708ca 0x129c7a684f307a2 0x402419340ad8e6a 0xd343e08aad1c02))) (q (q (w 0x10bc62d82b903ee 0x1bf454080ad072e 0xc0c4ce899901aa 0x2404253813d058e) (w 0xd147e880a109ea 0x3d3427983d1056a 0xf4415a845f0e6a 0x3d3448084f3035e)) (q (w 0x2b6a056c2c70e6a 0x3ccc2de442f870e 0x118e39a85d50062 0x10ec62d82b115a9) (w 0x14e40778719002a 0x167c1c081430df6 0xeac2e482f307a2 0x11b428e8e431512))))))) (q (q (q (q (q (q (w 0x2b4217846314a2 0x2792056c2c70e6a 0x154401d89dd0956 0x11b42ef88770142) (w 0xb1c39a83450cee 0x126a0a1c0ad0186 0x6c46a5810300f2 0x142448084ed035e)) (q (w 0x50c231899d1e9a 0x1e605682c70e6a 0x3d346f28ab701dd 0x10bc35f8533043a) (w 0x3f5c6d283871c16 0x1e639a82c700f2 0x151c3e9869f1f8d 0xfcc6fd842515fe))) (q (q (w 0x105468840ad8606 0x174400f862b0287 0x24bc4d3401f8ba6 0x28b47b58b38843b) (w 0x26c2158c3ff141a 0x3c9c4268a6d0bf2 0xd9c78f830f125a 0x3cec073811c858f)) (q (w 0x9141ad411d858e 0x33245178c60848b 0x2b445168ff8858f 0x207c2bb43d18cb2) (w 0xb0c101442f8f4e 0x165221dc5e90bce 0x3743a944638ab2 0xf443c844a78606)))) (q (q (q (w 0x24ec08b8a1a8987 0x1f4c3c88ea5150a 0xb4432c83d10d32 0x8c4dd89c10c0e) (w 0x1b8a08bc22707e6 0x26e41388c0702e6 0x90c39580231376 0x89c03c898507e6)) (q (w 0x5cc09e80c282e7 0x25bc36c8ce082e7 0x1b641bc417382e6 0x1cac121c6e30dd6) (w 0x13621e8c2270836 0xf440b989b71006 0xf443b680c287a3 0xcc01b81ba89cb))) (q (q (w 0x2a4c38c892703ea 0x13943958023072e 0x5cc01689b68067 0xf440618e6912de) (w 0x3992019c4e50066 0x1cac0198d7f0386 0x20b2019c3d10186 0x3c1c51a8247041e)) (q (w 0x11ac5768aef0d76 0x1cac48a81810fa2 0x35fc1cb802c806f 0x26dc39586b50e32) (w 0xdc734896f02e6 0x1b8c1e880c30066 0x3ac04a402d8e56 0xde089896e8067))))) (q (q (q (q (w 0x19dc016832d1309 0x2563a5896e805b 0x44e03c803512dd 0x1cbc55a80fb0395) (w 0x1b640fe4095812a 0x6ee156850c82e7 0x5cc4b781ff022d 0x26ec0618095130a)) (q (w 0x28740b9c02d0046 0x72e6cf87228387 0x23b434186911649 0xf9c1f983f912de) (w 0x20ac083886683fb 0x1c32156ca010d06 0x137c103878f0fda 0xd7c078816f0536))) (q (q (w 0x7dc0238781107e 0x2f64151889b112a 0x3c444768b691b12 0x26e40ee85ff055a) (w 0xc3c405869114b2 0x24544b786d914e2 0x8c4dd89c1044e 0x11e0fe819d0302)) (q (w 0x8bc3938d071e71 0x21743e9889b0ce2 0x17fc3e28a0d16e6 0x79418089b90696) (w 0x2b2c1a1833d0522 0x24544cb89bd0066 0x8c4dd89c10cb2 0x26dc02381fd0302)))) (q (q (q (w 0x261401681730e5a 0x1de2019c1c30e5e 0x20cc16688590ce2 0x1a7c3118e4f17f6) (w 0x1c8c6448d07077e 0x8be2ff85c10cb2 0x404c4d388291161 0x8b2196c7dd107e)) (q (w 0x7dc23c8ac71636 0x404c61d89a71162 0x22543ee883f150a 0x17fc0ce86591136) (w 0xbdc374422d9382 0x11ae0c081e507a3 0x8c411781c907a1 0x26f411687230d56))) (q (q (w 0x6740c08659132e 0x270401189bb03fa 0x2254107832c845b 0xc4c11788e11136) (w 0xcf414881c903c6 0x26e41168acb0686 0xcc07880a108d6 0x26f40fe8047068a)) (q (w 0x8c4dd8915132e 0x5cc0c0802d1382 0x1cb44db872f130a 0x2ae411740338386) (w 0x2ca023c3f31b9e 0x22c402580bb098e 0xaa41598a410216 0x2da40da80cf07ce)))))) (q (q (q (q (q (w 0x247c59286c906b6 0x11c4b786d9041a 0x79419789b90b8e 0x24544cb89bd0392) (w 0x6740c080231376 0xa441cb89b7130a 0x17fc2394047919e 0x21741df85db1372)) (q (w 0x1f4c3ec8ad1145a 0xfcc68e8dcf0d4e 0x26f444e894712de 0x8c4dd8659132e) (w 0x78c02340b38302 0x1f4c25787d8808f 0x170432c83f31b9e 0x12c43340cf8bfe))) (q (q (w 0xab448f82451e22 0xcc40c086d9041a 0x176c35b86e88217 0x265c4de80cf1372) (w 0x11c0c080231376 0xf6c467871107b2 0xe5c38989151236 0x261439689b70066)) (q (w 0x27040b981c30e5e 0xa412240cf805a 0x25bc36c820d0216 0x11c0598331019e) (w 0xf6448d83db119e 0xcc1cb87130e22 0x1cbc3968985136e 0x270448a81810386)))) (q (q (q (w 0x19ba019c173005a 0x31bc4b78d1d0d3e 0x26ec4e08659028a 0x11e20d83970046) (w 0x233c01981a702e5 0xcc0b9802d008e 0x335c01b4047872e 0x261439780fb0dca)) (q (w 0xde0198173008e 0x26ec0e38cd712dd 0x33dc45840478046 0x6745428f8d0576) (w 0x54413b40b387e6 0xefc34f8ad110c2 0x1f745168aad1d8a 0x7dc05987d30faa))) (q (q (w 0xfcc32c89bd0a4a 0x2ce0ce83030462 0x2cc2ff89671371 0x2544c2813d136e) (w 0x8c4dd81730066 0x2ce374802d1382 0xef4542801b1905 0x1fb429381f70fba)) (q (w 0x17042ff84fd0f42 0xe9c1cc83a51dfa 0x1b840f983391372 0xc0c1f982310166) (w 0x19644cb89bd0e06 0x67401b80231376 0x2614023813d136e 0x27040b98033012a))))) (q (q (q (q (w 0x31bc4b7401b805a 0x1c9200dc1730036 0x3c5c1e3402d9982 0xa743788e911e0e) (w 0x2b6439380430cae 0x28b45c38aad19de 0x1f54307860105f6 0x10945138fbf0fa6)) (q (w 0x1b7448a89bd072e 0x44c4c283f30e62 0x2dd2019c9b90d9a 0x119468b87431ba2) (w 0x3e5c31386b50df6 0xcc61490050e32 0xeac52881830afe 0x25bc39889b91512))) (q (q (w 0x93c06140339006 0x10e0f280c2806f 0x11e39e82e308a1 0x2cb204ac1f9177d) (w 0x37ec3ea86a50d56 0x7fc1a840b3884a 0x125c4ee40cf8c0e 0x2ab45d185ba8217)) (q (w 0x5ce12580c282a3 0x271a0d3caeb0185 0x25c7bb41b59006 0x2a520bdc17f02f6) (w 0x2b6476281c789c2 0x194c79241e58d56 0x7f625d85f283e7 0x7445a0820b0865)))) (q (q (q (w 0x3e1c219420b8d9e 0x8be6908a28845b 0x2a1a122c0231375 0x92e18785f91862) (w 0x23ba127c193117d 0x3f02148c19d0316 0x1b641ae42b3833a 0x62c2a888ec85c7)) (q (w 0x33e40848d8285f7 0x29ac29e87170826 0xc3c0758b0113fe 0x2552196c6b9028a) (w 0x5dc00981550a36 0x28cc1ab804d1bce 0x55604b86b90d6a 0x2552196c32d05f5))) (q (q (w 0x42418e432f809a 0x3ac580833f101e 0xcb417d8145061e 0xcc60ce88b2865b) (w 0x214c4058aab18a1 0x39c070884d0106 0xd7c48f8f110822 0x274436c868305c6)) (q (w 0x60c0ce830f1232 0x66c1988291065a 0xac6c9835a8673 0xcfc03f8f11109a) (w 0x1b6407388a9067a 0x67448c89d11e46 0xa440cd83310672 0xce61968183061e)))))))) (q (q (q (q (q (w 0x9e04e851f004d 0x9c79d8c071055 0xa9e0838109054e 0x249403f88af0169) (w 0x3cec7a1811d01ce 0x336435a86d91466 0x104c04e82a706b6 0xc3c4ff40b5861e)) (q (w 0xad4603892c854f 0x23e205ac0b5054e 0x2d454782a78316 0x2d619681830672) (w 0x22e415ac7370dcd 0xe5c1ad81f714f6 0x17e445a80891e22 0x39c492881d06c2))) (q (q (w 0x1b6443288b70016 0x22ec08481070046 0xc3c05a819b1fb6 0xb8a05ac339065a) (w 0xcb40cd88bb01d6 0x31246154351816a 0x20ac02680530426 0x38407381830836)) (q (w 0x247c15a884d1016 0x1b64171844d06be 0xd4405a8339061e 0x3d1c0428954856b) (w 0xbc47888b63179a 0xb8e291892d012e 0x28cc6ad80851199 0x47435a86b90446)))) (q (q (q (w 0x1d5452e83591bce 0x26c21dec2e30a46 0x3c44426836114da 0xb8c1de83618826) (w 0x24b41b042e3925a 0x34c01389b086c3 0x47435c82231b4e 0xd843aa8a5d06b2)) (q (w 0x29fa069c2e31636 0xd645e68155055e 0x325c19d411d8eaa 0x21345088cb91756) (w 0x3d0c08e84131e22 0x34c00480970722 0x62c15a88f9125a 0xcb419c80b506a2))) (q (q (w 0x236a05ac183061e 0x2aac3f240d38326 0x166478a80870172 0x424007838f02f2) (w 0x25c20880111e22 0xbdc13d8faa810f 0x12a413f804d06be 0x424004830f010e)) (q (w 0x21e04b80111e22 0x21c13e82890171 0x64c28380970a3e 0x4478882b30306) (w 0x233a043c0b5049e 0x5560c9811d8aa2 0x21c341827d81a6 0x21e05a824f0212))))) (q (q (q (w 0x23620aac0b502a9 0x20401480bd0a46 0x3c4453482a9109e 0x92c1cb8c3107ce) (w 0x230420d830f0bf2 0x88a040c0c311aa 0x92e187835f123e 0x1b6401180810111)) (q (w 0x1b64011824b0032 0x64c2838f65027a 0xacc043815501a6 0x660c180b5049e) (w 0x20600c836904f9 0x2c12043c64506e9 0xc3c04380eb03d6 0x191c38d40878102))) (q (q (w 0x374c10c850d1fea 0xf6c0758bb5182e 0x2d65828f110212 0x260c0af802f0c79) (w 0x2d41ed8b1b1642 0xbc39880da805f 0xd9c0c1841b010e 0xf0c040801906d2)) (q (w 0x9d2017c01906d2 0x21e0bd8b6307ae 0x213413a832f1361 0x21c7a380851ab6) (w 0x21e291830f06c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,828762941112614945),(13,16980582486),(14,287235942837641611328084156457),(15,484581366593525060521805467553631968501766),(17,2040039),(19,68008571395454743230947461),(22,36875705765372818387845142),(23,76472859949704611944103969),(24,131956496613585),(25,9335137992514502336598),(26,139103321989303),(27,828759099466383400),(29,139103723774005),(33,125905154768936),(34,13208337187768711176199),(35,72846082535912671599255712),(44,9076694405056833142919),(60,139103321989175),(64,824244498078269473),(67,1520419677609564354152401978454939400016956380401554620468),(68,138555177050236),(71,66195809783272061550067844),(74,160950945486661509220533534742),(76,62870636662084321626095751),(80,12215107607),(81,62569216823395208158838919),(82,1013416031312355440),(83,35063018219430295808540720),(84,115465624137407002751516710),(86,26296534923593984560594964),(89,309517653216830649460676886550),(96,4612194981814492127285),(97,1376296),(98,16711606324),(99,61151708623732123861249260337978802217),(100,63170543525470969849479185),(101,4612194960923100094484),(103,37783101291036414134525983),(104,1491011),(105,1116978477548445729),(107,262463238002875734110222065670),(109,140754468184116),(112,86321663205428),(114,10000425012),(115,86321663090740),(117,10537312308),(118,10000310324),(119,702643465285042229),(125,136902151184470),(128,1396163717401862163),(129,85771907293237),(133,16643981412),(134,12215107735),(135,1080994217999245484),(136,72846082535910471099473972),(137,139103321989206),(139,75264487095511352483323942),(142,10469974044),(145,13577312604388663361577),(155,11363649242107862130708),(157,623979815212817127169307402387),(158,16711950505),(159,16913473660),(161,2804215883863232135172),(163,708130115659372115451963482134),(168,15385530382119017570357),(172,8855450585157201887367),(173,6383316631413488566420),(174,37783396254276416444817437),(179,9445872513898063011892),(184,1135037413527748797),(185,828753601908244520),(189,41210571034729980558852987841370161272),(190,4612235516959246426141),(192,136901614182452),(196,10330316304961767612424),(198,2535588428842107943821115736367126),(199,563003284097769503),(202,75566055066686828447965318),(203,11806208975237504278545),(207,11806353092076122742801),(209,136904298733654),(211,8892199939422297325608),(218,132506184351840),(219,3995921928164706455996816526426192),(220,419247152002633912475140212974032112369668),(221,77380107905921424517472401),(222,1693419988130340905),(223,1032479775680835256239520129065),(225,1153060609538572340),(226,1116972980930379863),(227,33854018585813373099032620),(229,36876406957862187805835326),(236,10773132750418941878276),(237,10773348923201055662084),(238,95119098552372),(240,11145210123771448621903518679906219808083902038057),(241,92919806599220),(242,63472908681164757264688087182405386284),(244,95118829854772),(246,8855468594057616572468),(247,774711505958502453),(248,1026915284316102788),(249,115456991115233048730009647),(250,1026915284114505781),(254,20439091480312185631412341289232384030),(257,262464748901864310168371920935),(259,10846928735012546469894),(260,767611684168060962188527058950),(261,402943174017665320800323116202928730652713),(269,127008962437172),(270,4501514517374651056198),(272,1950094376940568605),(273,1035923583082487942),(274,1035927981531652233),(276,4612194981816908365865),(277,11363716802699946532884),(278,402943174017695031965765768622239402762276),(279,4501428926438655303702),(280,34155954726156674057756704),(284,139104932987105),(285,1441205211435089968),(286,4259864301333366116224194502260369319457341444),(287,132506252222609),(288,4169428086949677555753),(289,1153058406690783285),(290,16710942806),(296,37783064393032572460245033),(297,1720437186371264559),(298,1806001728584532012),(302,206716307046501),(303,792349633234360415119676465200),(304,2023620),(305,9298077814001635237974),(306,4612194981816908087344),(307,38091780377421361216578730962790555272452992466973),(308,102266259734690),(310,93091568025197764837515309),(312,3800484176835083935785),(313,11806479219254303727645),(314,6936696433976565342260),(315,520010941839332878283232819386161406787628),(316,69288544868722721246115820953237954577),(320,4612194981816908103740),(321,136354475212887),(325,4612194981816908365884),(326,130302598029444),(328,123155906043937),(330,309521583996848027255427629122),(332,1720442135448510495),(335,16644964464),(336,210015110283311),(337,4169428086951623770150),(338,16107044928),(339,1116979577060073505),(341,115465624137407002751410223),(342,75264487563950591224873012),(344,1860053720004730927),(345,123155771826209),(347,2535581006945672002919285763260482),(352,33248928320056223494045713),(354,37783433323410446352719904),(355,37783101282029215551029279),(357,1441187618913361937),(364,262472608284849956900170817540),(366,11807303351597028188189),(368,36573843258872979106553885),(372,846764701547470995),(376,72845455256526777952116878),(379,1112492474402897972),(380,10537189489),(381,86869539299361),(382,1080969475564830864),(383,114856439392553120092176444),(389,767554863178799545422083964932),(390,14646976032994075500562),(391,12282388532),(392,12550823988),(393,12013690932),(396,34155954856778656444244021),(397,175926223011871),(398,743183008891191348),(400,127008761110663),(401,1387141674136010772),(402,1396149973036736519),(405,3137905),(408,1008885485730537488),(409,881489779465811159271089152068),(410,103916265185332),(411,101715899752500),(413,846777896962129972),(414,846777896961998900),(415,828760198978109492),(416,846774597487591476),(417,846777896022474804),(420,563003283292323869),(425,63144820767606640187875270311375446045),(428,855785096552431766),(430,9076626847211917049908),(434,4237311749177297981555786200275051154778791982),(435,101717107875892),(436,136901614297140),(440,106115288604724),(441,136902151184436),(444,864792845495894069),(445,1396146124611772457),(447,1116998273120665653),(448,14161658060),(449,2535581002713029497046704324870164),(450,1396149423549374486),(451,1876187),(452,7563885733583007129735),(453,287236245327359959558202499117),(454,138555311210685),(455,981889732597473426),(457,14020088513050473570349),(458,126035128867268016761905172),(461,1711436585126035507),(469,139104395993293),(472,945861453948205654906489413735),(476,32038858784290777862602780),(477,1607853790005067805),(480,633893309312767021187264168093),(481,2031779),(482,103916399468596),(484,9335178530957926088861),(485,106115557072948),(486,106115556941876),(487,14020088513050675093573),(489,11363757365882650009629),(490,51343966918200530299349478621498015797),(491,103915459944500),(492,139100905906228),(493,139100905775156),(494,549703412597448901392638066830),(495,8301899612812734611484),(496,8523265057949247488175),(497,1878069771674361916),(498,4612194981816908029997),(501,828762940978290711),(503,11437445232199360462895),(504,19647258425752038678978582),(506,37783101282017120587538480),(513,32040039443471537736613919),(515,869299743725289634),(516,869299742987010207),(519,13208364209916567396422),(522,1842008532686258180),(523,72240992360238507778736264),(526,16711712952),(527,37782326356633689086230550),(528,15504023589),(531,12349120564),(534,3763487110841554223108),(535,2150173130585465920230045904109596),(540,16711688375),(541,32702359277124525600797663008257470864362171629608),(546,309519165886922851918656495669),(549,75263934175143027849535540),(553,15385052987364376748073),(555,17614360255194815450199064448174727207),(556,1135039063399170237),(557,216060880781411),(558,887298196832829572),(559,1031448020598882357),(560,950348591616016516),(561,105784551419035302683590686),(563,178125984538628),(566,132506252222623),(571,279807698323392388059114111008),(576,1468220762757849094),(577,1468229558850871302),(578,4612194981814492168223),(581,9076838540037728886919),(582,126457663250566),(583,564555668651120852798290796597),(584,1875989),(587,16644874360),(594,15053020595190753755202),(595,11363739320697814949917),(597,3800484172986658922518),(600,943345372953688209717109497897),(601,123155101302916),(603,131948845260886),(609,10957874943722883891238),(610,4612194981813821022239),(612,1116979029250982008),(613,108313439240333),(614,4058752127206559244326),(618,13577312602189103489072),(620,1026874047126208553),(622,11363716796102272688133),(627,4611978782643293782038),(629,7637744768020833730696),(631,287221736446438968159098896404),(632,1040455219517988977),(635,864776898751414333),(637,309516143055693821953406476320),(640,5030428807030083101743865427042324),(646,131956026753228),(647,1153054010859184287),(650,132505782485127),(652,1153054010859167904),(662,11363649242107861958661),(663,945841693789429813),(666,153825244208511947824550666482823995916327),(669,2535563672459985595237813312790574),(677,108202919607636519708975187),(682,111225344864159681416273961),(686,1801492083522560018),(687,126035128804232467466305562),(688,127007754477703),(690,1121528813467181201),(691,125909182201992),(700,12839492374438441623585),(701,307041169708493860410606764060),(704,37783396497497736975130653),(706,63473172354968809508570266264886673439),(707,122113314206249757130006560),(717,130857387475110),(718,13208364209366676987945),(723,1441214007528095761),(724,37782732329121247551463465),(725,13134644792563942072388),(732,633900261816902501809832304760),(733,11363757332347545362452),(737,1391681011918348348),(739,15436906723),(740,1085497267669442729),(743,1393947677893437113076274530885941702139559965),(746,1153060608935755995),(747,68009752068149049088393352),(751,16711688304),(758,1052282282689999326292407148585),(759,9298240002969432629444),(760,1139547607807819828),(764,846777896961876020),(765,4464580473187998277652),(766,8781690634858644684966),(781,106115154288692),(783,1607853794032148542),(784,13245325257006199382081),(785,279807395833728110513388732462),(786,4888610422728648514998616997470353),(790,519972227992796289400722214285663157977118),(796,2515288684753360269625641346121769),(797,37480722248663321169739820),(800,564558692109422070631152033820),(804,1468287283748200454),(805,1153060607929049247),(807,1135039063399366828),(809,558512880690389039),(810,1135037413527748780),(813,108203030288100962368938063),(814,108203030288100962167283753),(819,115465919294318281243648078),(822,11363685274753373151252),(825,131957436039342),(826,131407076245678),(831,15385147558008749203476),(833,1121500773102043188),(836,37783101282029214879703069),(838,4612100385330925314080),(840,1121499673590276148),(842,20771337599837721755952508793843449885),(843,11363649245956354228265),(844,36876296250373396387782697),(848,767611684168060962188527034374),(849,4316961487351297048608),(857,15643388477438490722354),(889,14020088509751603241019),(892,32039854985043497856811012),(895,3726535069304258691113),(896,138555311210682),(898,76169410694408231476174889),(903,14020088505352482988085),(906,4612194980714175078429),(907,1112490274037334068),(921,114859316620755654112813076),(930,170427993604127),(931,1751958533056086060),(932,1787965337157812228),(934,1823994134176776196),(935,3318039),(936,16912449657),(937,93091752515155400356765716),(939,1711436585662906428),(940,3514653),(941,3547445),(942,1391642524783001622),(943,7707625168553521674932028627599389),(944,3481873),(945,3547409),(946,14056927951404959334448),(949,3449113),(951,3514649),(952,3547417),(955,3318043),(956,262470492037476332793191841836),(957,3383583),(960,3547423),(962,3252517),(963,4612172442924828983328),(964,3186983),(966,3252519),(970,3449129),(971,19647332212729982784610326),(972,42540427923871566583874680045675135029),(973,3547433),(974,1769972931565568044),(975,262472305979671133941301526556),(976,1783483730447679532),(977,14499618272979467206722),(978,1819512527466643500),(979,1842030525603495980),(980,12876304794493026664514),(981,14942340130748496445506),(984,1787978535861379090),(986,562997786539630623),(987,136896714555456),(988,33247858386378100905844758),(990,10920940922624901677063),(991,63473172362402495258932434535149191198),(993,3137847),(996,140752589529248),(997,16174948473),(998,11363649248705133256724),(1006,3547457),(1007,3219805),(1009,3252549),(1010,846777897297674292),(1013,3252551),(1014,3318087),(1015,126035018222850515277357075),(1016,1801489334743490578),(1017,124826092304153396034289690),(1018,14610298737421724516418),(1019,224307217989731),(1020,15385134060406556999730),(1021,15532708012996233412658),(1023,3318097),(1024,15938536382617843548210),(1025,1974501),(1026,7121271975399778410631),(1027,2810177),(1029,1121499673590530100),(1030,3514711),(1032,3285353),(1033,3318109),(1034,170427993702431),(1035,111225344864161882050388047),(1036,563016481458937918),(1037,307041169708493862060008423452),(1040,2150173131189928875084353894891550),(1042,1134987379439861884),(1045,131951194325124),(1046,80273342496854),(1047,819735405523927094),(1049,3416421),(1050,3449189),(1051,3481957),(1053,33249260523574189116170278),(1055,3449191),(1056,3481959),(1061,1035908187637710950),(1062,851275997957562420),(1063,37783101291024319976538153),(1064,20771641883031961537770422966644359228),(1065,1008886589873487968),(1069,279807698323500495343442067494),(1070,3481969),(1071,68009751991578509574258824),(1073,131957302001805),(1075,86871553253510),(1076,4422080338314117699579800034803847),(1077,881506399244266231986032812052),(1078,36574286156377732552196128),(1079,107598382910851808959569961),(1082,4612231017761222754364),(1086,36574286156377731746758687),(1087,10872848518),(1089,309519166071417308204323258414),(1090,1032479776160504647003449081901),(1093,15790975927630359339028),(1095,37783101322570960462135344),(1096,1859789),(1102,1121496923536261172),(1104,1441187618913329169),(1105,77380144655275689948479540),(1107,126035128889807458127020068),(1108,828760199582089268),(1110,1013431975908991133),(1125,1396151622304178198),(1126,1117012568181407864),(1135,1153045214564720797),(1136,80273342496881),(1138,14020088509751603200051),(1141,623979815286658157105034461236),(1150,4169419059958408093725),(1153,9076879075184429613254),(1154,90166799401046),(1156,123158187925568),(1158,1396163717603188789),(1159,487302628465918862921509093492559708536876),(1160,111225344864159680141066285),(1161,933476007856036355417794060308),(1163,562980193548099613),(1165,1139514621251829812),(1166,11474383777786751598630),(1168,4612194980714644938793),(1169,4612231017761222754396),(1172,8523251546600273862791),(1173,1693419988130340967),(1177,869298643609600052),(1191,16643981409),(1192,15033376864),(1193,108202919607636519910367311),(1194,62870046294216368882516103),(1195,1026887243078115414),(1196,14094147636),(1197,8412431456273702166628),(1198,4259612494375747470105333765986047986839797804),(1199,115465624150917801633890374),(1200,35062058781549237465686036),(1201,16107962480),(1202,35062317049477068147122196),(1205,15369633990),(1206,9445818447611515347106),(1212,869298094457782324),(1215,131956765106228),(1223,107599010140683813456879657),(1224,16644833400),(1232,309519165702383328294594666525),(1233,14093951028),(1234,563016480854663218),(1235,1612350795918647366),(1236,3456759802610970293228846919682433648594952196),(1238,9076622340864584368191),(1240,1116972980930379896),(1241,15369773108),(1242,1835129),(1247,1013431975908991121),(1254,58337607596433072041746484),(1260,127007552839815),(1271,2150190453584401461496005454520324),(1272,136904298733751),(1273,1459208065340842005),(1277,11474167580812160262173),(1278,139105000063037),(1279,6789203555527171481652),(1280,1121500773101920308),(1281,210015110283326),(1282,563001634159239199),(1283,210013029818430),(1284,2353039321721917269672125079879748),(1285,3383639),(1286,3383607),(1287,114859316620751259287593005),(1289,3416445),(1291,1720442135448969278),(1292,9187347846801478811700),(1293,1616852743728062486),(1296,14094147717),(1297,106115153993840),(1298,2056340),(1299,36574286156377732686512160),(1302,3383679),(1304,37783211921961261162004511),(1305,9224385467181551575197),(1308,84672462872628),(1310,1387177408264028189),(1311,1387154319325175837),(1312,279805582186631672750512799761),(1313,1157562001754161216),(1314,140754468921580),(1315,563016481257619518),(1316,9150310206077084893214),(1317,3121473),(1319,20771337599841348607198328976205774877),(1320,140753663434974),(1322,1153060609002414132),(1323,4501428928088392564768),(1325,111225640025578959729721392),(1327,1794196),(1328,210015110414430),(1329,37783101291044110716018729),(1330,1720525),(1331,210015110414398),(1333,100615985537171),(1335,1720443783441031223),(1337,1396146124611698710),(1338,132506252263560),(1339,4612077867332318527519),(1340,4501500985682430394400),(1341,4612194981816908087334),(1342,2629943),(1343,1112492474402766900),(1345,1679508),(1346,1441187618577842208),(1348,140753663434912),(1349,11363739315200122454036),(1350,139100570230836),(1352,210014103388211),(1354,33854018585804027250196524),(1355,1139511871331786804),(1356,103366442246196),(1357,3121463),(1359,36573843258872980180303901),(1360,36574286156377732552065055),(1361,10330604571072852557832),(1363,1720437186975481918),(1364,13758939272),(1366,3416373),(1367,76473819441644813566705826),(1369,15369216147),(1373,4058707070319363227680),(1374,35062058772539289297477652),(1376,37783212016545651845988432),(1377,7084410015748688412725),(1378,9335178524913900683425),(1380,1013406683718885509),(1382,36574286196931570010931217),(1383,1080964527896445060),(1384,3383655),(1385,210014103412795),(1387,950360688727212182),(1390,14966956190),(1391,8892402623948336406704),(1394,37783101291024319976439840),(1395,140754468921532),(1399,9445872508947844579380),(1402,563003283426680861),(1403,945894393376387046459726028838),(1404,11400650854583918886972),(1405,309521886338902304169849552916),(1406,11806353092076122857501),(1407,35061247115800046077214740),(1410,1139542662422175796),(1412,1204276),(1414,37783211921949166332772384),(1415,257509664014224383754369138696),(1416,257511175503540295367743766536),(1418,14020390255875379257397),(1420,4058675545121031979039),(1422,609124836751513567388557918260),(1423,15532901661179784798246),(1425,13909408043659810168880),(1426,824246153117728854),(1428,4611978784842451255318),(1429,11363716799950899028004),(1431,4612122919272651931701),(1433,106115288719412),(1435,36876296250373396186456102),(1440,89464348029142593159110694),(1441,114362363994247),(1443,933444573017660715312148398109),(1444,1396151622304178214),(1446,72846082535910472508784797),(1451,111234310031324049505558573),(1452,77380550699847784177729740),(1454,309521886338974364513270726688),(1455,37783433354935644281241632),(1456,132506252247176),(1459,138555176222816),(1462,4612231013362907389981),(1463,1441249191900200992),(1465,3547447),(1466,15436030054),(1469,15301812324),(1472,262462633466165444101101944862),(1475,1860038327513047062),(1478,563009331411722271),(1479,11437445230550092947487),(1481,11806479192865823260701),(1482,563016480854868028),(1483,37783211921949166198513696),(1485,1396151622304055327),(1488,1032473428561901739074327486470),(1490,125909249327237),(1492,1794244),(1495,1126035161940942995),(1496,77380144655275139454468148),(1499,14020088513050473963612),(1501,36876406948852788856479785),(1502,269902968640626434001976442908),(1503,19647332212727234408218646),(1505,1769950940997263366),(1508,1441220604597764125),(1509,1720442133703827487),(1510,855785096552194183),(1511,175926222913567),(1512,72845455265533977341075592),(1513,1720442135448969310),(1515,34156213156235533949059120),(1516,34155954888307702462160927),(1517,1072091135268264128056886992937),(1518,105565935476894),(1520,37783433336941040001228877),(1521,13171538285660035973180),(1522,126035128867289459990429732),(1523,633893309312739995191453434013),(1525,33551491928950896100589612),(1526,279807698323495988993156718633),(1528,13208620918393929523298),(1529,4612194981816907989030),(1530,1720443782971187231),(1533,287236245327382478658266857508),(1534,13208377720715449483334),(1535,633883637574137181230851162269),(1539,136905372737720),(1540,4888575750733743584399049871556640),(1541,1013423726350557329),(1543,13208377720165559099433),(1545,2150170653798176453410861072367660),(1546,9113547359708362563741),(1551,309520072839564499569741529136),(1554,633883637574033570398586331237),(1558,103366958029716177836752903),(1559,1286291),(1560,1135012671898640540),(1562,1153045214563803169),(1563,11363716799951167463444),(1565,13208364209916567396390),(1566,8523251547150365376687),(1569,1040432129908023431),(1571,6936718953624775065733),(1574,14020088513049668231213),(1577,10551960984264655495182),(1580,140752588628001),(1583,1085494518889906311),(1585,9297978754048064987190),(1586,9298194926832661831741),(1588,4612077867331848757265),(1589,1720443782971244575),(1591,16711606441),(1592,132506252222624),(1593,14094443002827449352254),(1595,886461786031288140784654999584),(1598,17181909175),(1600,9150454357554480742416),(1601,1787965339640979460),(1602,7748761916965816831669981474701348),(1605,139104060145843),(1606,562997786539589663),(1607,1116968032187777040),(1608,11806425149670160670752),(1612,1117018059497611305),(1618,108202698242201285109932073),(1622,9150242661430939549736),(1623,1396151622304153631),(1625,4058747622507218919465),(1626,7674638256169058181253),(1630,1396149973036711967),(1631,140754468626620),(1636,1711436585461653564),(1637,14020088509750529458235),(1639,1711436585461653596),(1640,210014908588079),(1641,1139532766213562525),(1644,950363987329343654),(1646,210014103363639),(1647,11806425149670295044137),(1648,139104933036273),(1651,107598678076773038438522948),(1653,107598678058756989990314020),(1654,25636462686),(1656,389329884951174371177438968872876080545810),(1657,13134545706772720951337),(1658,1441220604597854240),(1660,108312969494662),(1661,11806479192865621934111),(1664,10920940921525859852293),(1665,1720443784716337231),(1666,139104932864148),(1669,36574286183420223587663913),(1670,886463599641382996314285588558),(1678,4501500985682296234013),(1679,36875705778900111823470621),(1683,132504439890055),(1684,105015575683230),(1688,34155954888303853835837493),(1689,1616826354777866278),(1692,1108018014988132518),(1693,1391629878520086536),(1694,1085473625552068770),(1696,2535563673064669834444415701450756),(1698,72846082454832482526281868),(1702,1153060606586691772),(1703,255035295425001063863829135382),(1705,1000371008327802053104945807404),(1707,14020088509751603486811),(1709,72845455265533977341075596),(1715,421967749342159459622661963987299036446724),(1717,623990695655919133978085867574),(1718,1711436585125765173),(1721,136905372475576),(1724,1139547611433017528),(1727,1153060609606951141),(1735,140752589152401),(1742,140752589136017),(1746,1876178),(1748,1153054011597529264),(1749,36876296245868697047457833),(1750,107598678099293235598630948),(1751,1121528813467713696),(1753,1396151622304153622),(1754,4612194980714980483113),(1757,170427993727007),(1759,1612350795985772611),(1762,1286277),(1763,139104395993310),(1765,123709957578897),(1766,131957436063921),(1767,1441187619047702557),(1768,1108018014988288207),(1770,1612420614974136387),(1771,136905708413153),(1773,9445746389465640984721),(1774,228706539700328),(1775,11806479210458210877493),(1777,864791189852258327),(1779,8301967182756440096913),(1780,991299),(1782,15839568036),(1783,1441220604597878813),(1785,302092432050332777926875299860),(1789,19647332235249081641074710),(1790,67102393472023290514137230),(1791,136904298733752),(1792,11363739317949035880468),(1793,17181909188),(1794,131957436039345),(1796,123709957972128),(1797,1876116),(1801,8523251547150365376678),(1805,123708950970527),(1806,31133566403653505653219348),(1807,1441187618913443888),(1808,36876517584271886373928979),(1809,131407076262084),(1810,262470492037476332793527459884),(1812,563016480854884414),(1815,7261830578286269596025549368918022),(1816,9150598493084864209016),(1818,1396180210076278806),(1825,132506252222621),(1829,13577312602188096593959),(1830,126034501659974902867107860),(1831,3969690555134157295794631275832246199942234148),(1835,11437445244293988393001),(1836,170982246301758),(1839,11806479192864413949969),(1840,262472003526792244406432153644),(1841,1720443784716410974),(1846,262460819745340580137078677510),(1847,15369273492),(1849,1720435536634175550),(1850,1008926177124515936),(1851,262474421489161483201370275844),(1853,1022632168259496368033604354070),(1855,549495783079452719),(1857,126036604642849102045700197),(1859,2056388),(1860,13909394532861196697679),(1864,262474118076930293647676858374),(1865,1396163717401862197),(1867,4464634540573453582367),(1868,933444573054567718107344601165),(1869,4612194981816908103728),(1870,309519165997544756919495245870),(1871,1819512527936544812),(1872,15237519568823499931710),(1873,8892267488467496304775),(1874,13208422760010325221414),(1876,1720443784716410942),(1878,37783101291044111051563044),(1879,13208337187768711503919),(1881,11437445232199360487465),(1884,114852565098911131977130029),(1885,6004321182859828938078344638955526),(1886,10920981455571303825425),(1887,89464347894028006462652423),(1888,14094452012774811615326),(1890,1720442135247331383),(1891,93091014645392451370721300),(1892,1387177408263913501),(1895,262474118076966323544475885574),(1896,1022594089789610313059901694046),(1897,16174915720),(1899,11363487112520941248532),(1903,14610330271413866733609),(1904,114360417583239),(1909,7010591510957521100935),(1910,111225344855152482161532969),(1916,107598678076772488547999780),(1917,1387137825576951828),(1922,107598678058758090038738980),(1925,1013398437381013534),(1926,7121262956101197283358),(1928,860288145685758111),(1929,7261830578286269609536348251029510),(1932,11806425149670295044143),(1933,67102393472023290715431047),(1936,562985691240636445),(1938,1720442135448633391),(1940,1466516),(1943,14094753691269427855407),(1944,13577312604388730609711),(1946,11806208975237504294929),(1947,860288146021327007),(1949,9150409306713055330424),(1950,139104932864188),(1952,596756921153919078720158818454),(1953,9150598490336890331256),(1955,9150598493085333971064),(1960,1724926489730007071),(1961,1035937327917416615),(1965,139104932995256),(1969,108203030288100962167349295),(1970,139104932864184),(1971,20771398479259925756917312190813782062),(1974,287230501269325153310246961172),(1975,13577312604388730724400),(1976,138555042955493),(1978,126456991645830),(1982,2150096369234905888835677150568454),(1983,135805055565988),(1984,36876296250373398803701807),(1985,4990027413439234782682563431899199),(1988,8523251547150365376647),(1989,8523220018653901873302),(1991,7637744768021773295752),(1992,51343966925628170535061760270892761132),(1994,9445872513895646904477),(1998,408555275982403930960687833136),(2000,77379554427030321373634614),(2003,132506654990502),(2006,633901769136785821771504099348),(2008,1153054011261837488),(2009,9076879075184429351078),(2010,37783211921949166198325279),(2011,1720437186975457367),(2012,7220825055145248243908484553678899),(2014,1000289707808124493122297569312),(2015,3468280652822214918176),(2022,279807698323486957053413761044),(2023,18777495536829660305784121529328787462),(2024,140752589545631),(2025,2150098845719558045365482201071620),(2027,1876131),(2029,86871082803233),(2031,846764701413154949),(2032,35061247115800046077345812),(2033,1693422187489140777),(2037,1153045214363517087),(2039,14093821435702678134815),(2040,37783101282031965806452767),(2041,37783211921949164319268893),(2042,1130507972356915350),(2043,1117019159478968419),(2046,13960249479),(2047,1153045214363123871),(2048,77380107905921424382885918),(2049,124809201172684),(2053,1116971880478482441),(2054,51177428023221085793878941840464576518),(2055,67128366809123975659019971189421637652),(2057,1441214007528054801),(2058,139104933036257),(2059,15237519568273610039358),(2060,4612194981816908169281),(2065,111225344864161882050142253),(2069,1139548711078707320),(2071,277330607474187983474303238160),(2073,13909408048054568132653),(2076,67103463518288104782012558),(2080,1013430326641557663),(2081,36876406930837838443765801),(2083,111225787599531549271654441),(2087,2292184663457153335725910523191327),(2091,210560839286815),(2092,4612231011163213062175),(2095,85767678763029),(2097,178125984538633),(2098,562997786539687967),(2107,1121497470607294528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c178817502c1 0x148c2098f11109a 0x2146ad8268816b 0x21c7a382f1182a) (w 0x26c479d817b012e 0x21e05a852304ea 0x2746a280851e8d 0x556291884d0c4a)) (q (w 0x38609a80e102bd 0x22ec05a8155010e 0x2d6075815e810f 0x4d60848de70025) (w 0x4d422e84610a79 0x4e40758165010a 0x2d60708275016a 0x3c4404180eb02c9))) (q (q (w 0xd5436440b5816a 0xe340bb801708c2 0x55c04280132006 0x351401385990b2e) (w 0x3c441728625013a 0x148c18783d7109a 0x64040802f016a 0x154445840278306)) (q (w 0xda40c18087004e 0xf0c0cd80810032 0x2772013c01906d2 0x27d44fc89e50452) (w 0x376c7ff81ba810f 0x9c39f80810306 0x641b4841b005e 0x14340758a82813b)))) (q (q (q (w 0x22d205ac5b70b2e 0x2d2070c8b70436 0xbc39f80810306 0x641b480270836) (w 0x196431480e08103 0x166461a85551dda 0x1b7c43c885d0102 0x22e445e86110d96)) (q (w 0x9c39f809d1176 0x30c1b4841b005e 0x9e0cd801906ce 0xda4017c95113a1) (w 0x9e0ce80270032 0xda401382fb054d 0x31bc06140198032 0x3d942a788ee804f))) (q (q (w 0x23b42a888f906d2 0x15444b7408191f6 0x2d625c879e813b 0x97a070c5511059) (w 0x195c6d7869b0576 0x226c53787230afe 0xd3c5068b730fa6 0x242c0ff86ef07e6)) (q (w 0x8c39b85df1096 0x3fc28e80e1125a 0x30c470882b105a 0x1e441740e188ba) (w 0x3f5c22e4135806a 0x294070882e82ab 0x19542e485df1362 0x20ac09a882502aa))))) (q (q (q (q (w 0x11a422e825911c2 0x55639b8c7c826b 0x3844838551125a 0x386415845d105a) (w 0x20b4070813d0389 0x1ae4121816681c3 0x3384603813d0d6a 0x24c43988551125a)) (q (w 0x4d4416882b01c2 0x214a070c4b308ba 0x147401841358a9e 0x4f60cd83308063) (w 0x2c520abc5ff0cb5 0x6bc22541618c3a 0x5d60d0838882cf 0x3dc20bdc1a91815))) (q (q (w 0x1b4475c41bb9006 0x86e1878b1c83d7 0xc72121c6070cb9 0x19947c041c18382) (w 0x93e36688848497 0x159a12cc4550df1 0x1b541c5425f9fae 0x61e0c382e084eb)) (q (w 0x220a13ec2970555 0xea41ca427f8cc2 0xa5e3778f2e8513 0xcca13cc6d104f1) (w 0x3a9457b42a98d3e 0xabe36989128557 0x652063c62b018d 0x196482741958a62)))) (q (q (q (w 0x6fe0df8452856b 0x30a170c2e70185 0x77c06142e385d6 0x7760ee80c283bf) (w 0x30a16dc2db0185 0xdbc06142e785e6 0xbce1bb80c285d7 0x30a17dc36b0185)) (q (w 0xbd4061431d86e2 0xb7e16f80c285eb 0x30a03bc0770185 0x1ac061407180e2) (w 0x1be03780c280d7 0x30a0f1c1e30185 0x834061432d86ce 0x83e10780c2841b))) (q (q (w 0x30a108c2110185 0x8540614217842e 0x79e0f380c2842b 0x30a03ac0750185) (w 0x60406142138426 0x91e12380c28303 0x30a126c24d0185 0x89c11140c38492)) (q (w 0x7c611381f08447 0xbf20f7c22703dd 0x89c1be4249844e 0xcbe113837e85fb) (w 0x18b2113c22706f1 0x1b44133433199da 0xcce30b895c84cf 0x17642ee828703dd)))))) (q (q (q (q (q (w 0x20ac39b8e0283df 0x38641681c501c2 0x4d20e2c7331701 0x1ba2070c82d01c2) (w 0x334481741358302 0xc2414e81e48673 0x3b140f5834b069e 0x69a0f2c6ef07e6)) (q (w 0x77c203435185f6 0x77e17d81731c26 0xd564f685df1319 0x257a1b0c31d0891) (w 0x16ea1b3c8991086 0xea4280436b8752 0xbec1ad436f93f2 0x2f402480b886e3))) (q (q (w 0x3a407180e08173 0x6fe31481be81d3 0x7600e83f304e1 0x50e3078d010285) (w 0xdd606c83070651 0x3ac5418a5f1ce9 0xea42298ddc86ef 0x3f8a1bcc60f0d9a)) (q (w 0xdf630781bf10e6 0x1b1c1898a2101c1 0x122410b859a8627 0x17140f38ba486ff) (w 0x2fec15f875e8713 0x3ac0e4858f11a2 0xe5c50c833b136e 0x266c11484b11992)))) (q (q (q (w 0xc0432c83731396 0x2fc21c5c6290d4a 0xaec418824d15a2 0x7240378bfb1b5a) (w 0xc0454c833b01c2 0xe362ff86af0d4a 0xe5c53d83470501 0x25c435c89a3071a)) (q (w 0x18a432c80c50dd2 0x17ba1c5c3730716 0x11bc37481ed0d6e 0x24641c589c703db) (w 0xe2e381867706e6 0x1fe21c6c57f0451 0x398c10e88930a86 0xe462e086d10dde))) (q (q (w 0x15143598841134d 0x26dc1c883958a82 0x1bbc4e386d10b82 0x2464381838b03da) (w 0xdcc83b867706e6 0xe2e4c385df130e 0x2dcc5168a911979 0xe46200887b10e2)) (q (w 0x1b7c34f8e591c69 0xe4620080f70722 0xba1c5c38b005d 0xe2e1c589c90046) (w 0x11121dec2f30dd1 0x1bac52186ef072a 0x1b542e084ab05e6 0xe5607f83030bbe))))) (q (q (q (q (w 0x25c41ca8da5138d 0xe2c4e586b90db2 0x15444e880231392 0x24721cac987136e) (w 0x7fc1a687c50bda 0xdb44b8830301fe 0x177c30386590dd2 0x15444e880231392)) (q (w 0x15444e88395077a 0xdb61c58987136e 0x7d4134831503bd 0x9340b982e105b6) (w 0x28b40f241df842a 0x21cc4388b731426 0x5443e041e590f6 0x7dc15d824c862b))) (q (q (w 0x10a480b87d28717 0xef61688d4e872b 0x17fc1ca838b1875 0xe5c17b8043138e) (w 0x1d0454688d10f72 0xef40c086eb0dd2 0x196450d83f30836 0xdb401189c9139e)) (q (w 0xe2e062897101fe 0x60454687410dd5 0x7fc7528698877b 0xe2c15983bd0c0e) (w 0x106c4e786591436 0x3fc1b680231392 0xbd21c5c0c512e2 0x2ec189834103e2)))) (q (q (q (w 0x11c4243884d05e2 0x127424d8bd1013e 0xacc290837701d6 0x24640c18291027a) (w 0xa461c5880306da 0xddc459819711a1 0x11e424d850b0a42 0x283442087d3194a)) (q (w 0x7fc301834f0f8a 0x25c407f836d07e6 0x200c4e385c1018a 0x8c4e489b70716) (w 0x15b431a8bea832f 0x2c345ae82f18ae6 0x1bbc1f983af1a3a 0x256446843138da2))) (q (q (w 0x1ae44e98b290626 0x60437586e90e56 0x200c4e38291032e 0x266c4db80ff0716) (w 0x3144b880231392 0x200c3a0419786da 0xba148c9c70dc6 0xbac374402f832e)) (q (w 0x7ac06f89ee832f 0x1d6c44483230d2e 0x33cc2f58839106e 0x127424d846508f2) (w 0x20f445088b30a42 0x74430184530faa 0x271c37783a90b82 0x266c670880313a6))))))) (q (q (q (q (q (q (w 0x27241b6802f1396 0x274436c81970046 0x3b02189c9b70aa2 0x1e442298a2d072e) (w 0x48470e43778f26 0x340411b89ef08ce 0x1d1c73087e106ee 0x2fec0fd86270c56)) (q (w 0x9d441d86ff13a6 0x266c36a8db503a2 0xb4432c802f1396 0xc4c4e7860706da) (w 0x8c4e486d9032e 0xc4e4db855113a2 0xdde29b86c303dd 0x271c2378f750012))) (q (q (w 0xbc36c81970626 0x26dc2a889d10046 0x22cc28b8e74832f 0x12745d49013090e) (w 0x11bc4e78f750932 0x15444e880231006 0x25c44868a0d0fa6 0xbc4db836d032e)) (q (w 0x2dc14281f48627 0xbd402a805b0186 0x15600485211a4e 0x1cac212839715cd) (w 0xfcc27389d319c2 0x243450687d301fe 0xc4c4e38d31139e 0x27241b6819712e2)))) (q (q (q (w 0x26dc2a889d10046 0x30bc429405b805e 0x148417a8055196a 0x16c0c1813d0566) (w 0x271c6988271139e 0x65c4b883f30626 0x15444e880231392 0xbe1b6802f136e)) (q (w 0xfcc57f81151bf5 0x130c11a40558606 0x49202dc2d10c0e 0x1dac2df85e70a92) (w 0x1f5c23781ef15a2 0x23f421589c70fa6 0x234415983a701ba 0xdb4168802f00be))) (q (q (w 0x8c4e486070cb2 0x2de4db855113a2 0x271c2aa84f912d5 0x1f543ec845310ba) (w 0x181c32c836d1142 0x15444e880231392 0x13fc31d4197936e 0x1a042aa81fb03a2)) (q (w 0x1e5442e82ab046e 0x1f5c3ec8ad1145a 0x181c32c82d10fa6 0x11bc7e689c68557) (w 0x14e429b862701aa 0x3e0c7fa86c70e36 0xe64155842907ce 0x23bc0cb8397074a))))) (q (q (q (q (w 0x1b4459813d1632 0x384025804f009a 0xbc02f80b7185e 0x273c32c836d05a2) (w 0x27244e986d919c2 0x26dc2a889d10046 0x234447e89c6809b 0xac0148dc51cde)) (q (w 0x1b6467089cf009a 0x15444e8802f06da 0x273a014c9d3136e 0x9c402d89c71006) (w 0xa44b883f303fe 0x27241b6802f00be 0x26dc2a889d10046 0x49423f80d68053))) (q (q (w 0xacc65286651b9e 0x17043018cb311a2 0x200c39589c701b6 0x273c420876f0fa6) (w 0x16c3e287c7141a 0xfcc07f81ff069e 0x274c01480c512e2 0xbc02f89cb1336)) (q (w 0x274401189c906da 0x17aa014c9b70aa2 0x271c2a285c10c06 0x210444d880314de) (w 0x16c3e28b73139e 0xfcc07f81ff069e 0x27241b6802f00be 0x26dc2a889d10046)))) (q (q (q (w 0xacc212402b8052 0x214c18b8a6b1f06 0x22cc0fb806d00e6 0x1f543c988a10466) (w 0x17c30181d108a6 0x1b6401189c9005e 0x3141d4906511de 0x15444e8802b12e2)) (q (w 0xa441b68029136e 0x1c0c01589710db2 0x106c2a889d10052 0xba014c9b706da) (w 0x2c22015c02900ee 0x214c61788d10f2e 0x4f407f806f00ea 0x26dc017836d07e6))) (q (q (w 0x2742015c02b0052 0xa44db8551004e 0xf52014c02b12e2 0xa745a0402b8cb2) (w 0x30da017c2bf208e 0x73c587404d8742 0x3714070404f80ce 0x11bc1bb405b812e)) (q (w 0x29847578c1280cf 0x17045f58723081e 0x7542e840b78dde 0x18d45f186d30c6a) (w 0x86a06bc6d30766 0x4f61e58933041a 0x65e037821306a1 0x382045c08b099d)))))) (q (q (q (q (q (w 0x3600b8013001a 0x4e18b80ef1e51 0x3200bc5190019 0xc2a077cfff0b32) (w 0x7743f241cf839a 0x14320eec32d07b2 0x2e405d80850136 0x146c288850c8137)) (q (w 0x69444f409b8136 0xb6c1e040b9835a 0x270210dc1af089e 0xc4419d427192ae) (w 0xaae10b80c28523 0xd02159cf6f0a09 0x332a073c0e7188e 0x1b407042f58742))) (q (q (w 0x1ac038882a8617 0x2c00880e080d7 0x79c01b400b802a 0x320c539401180ea) (w 0x1c60ed8374802b 0xfcc5ed83251fa5 0x76e5b9837b0d9e 0x4120f3c30509dd)) (q (w 0x17fc0854045808a 0x3dc1f8410593ca 0x2cbc06f82d88627 0xea41f98aff09ce) (w 0x38216cc19d0da6 0x844d4435194d6 0x2cac1b583e9059a 0x1d6c6ef842b07de)))) (q (q (q (w 0x1b4c1d487dd16e6 0xbac37540218606 0x48c1958bd286d7 0x4ce099814e8657) (w 0x13ac04d807f01c1 0x3203fc06b035a 0x3d0c03f80bd010a 0xdba035c06b035a)) (q (w 0x2b0a03fc9f90da6 0x1a8c4b2408597ba 0x14bc29c409b87f2 0x1ce417986ea817b) (w 0x72e32c81ca829f 0x2de5688a2d016d 0x18c41c98efb0ec9 0x1e401a897c86df))) (q (q (w 0xdee2c9877886ef 0x2c5ff82e1080d 0xe2e7b1890e85c3 0xef63698af90b75) (w 0xefe1d083b30f41 0xed406e8d3b0b75 0x9a600582688783 0x24ca1e1c00b0811)) (q (w 0x2c5d843c78016 0xf56005891a87a3 0x27fa1ebc00b10fd 0x2c69e43d98016) (w 0xfbe0058be687d3 0x3c421f8c00b080d 0x2c5a644078016 0x10460058f408813))))) (q (q (q (q (w 0x3e52219c00b155d 0x2c577444b8016 0x113e005896c889b 0x6521e4c00b0791) (w 0x2c08841958016 0x1146005845e8223 0x7b210dc00b0435 0x2c0ef41ed8016)) (q (w 0x2e005813c83bf 0xf0209ec0690311 0x33e45b0418981ee 0x11560708075006e) (w 0x86e0d782e10435 0xda170c2f31bfd 0x279a01bc247044a 0x28f2112c97504a2))) (q (q (w 0x782128c3b50b86 0x1bbc2c1856b0ade 0x130425e8a0883c3 0xa0a22ec57b1036) (w 0x264c4e189f906ee 0x1341b787788507 0x1b4c1b2888d0eb6 0x29ec149826486df)) (q (w 0x1e7c06e83b506de 0x17fc31486590dde 0x12f425c8a0886df 0x27b44d7836e88bf) (w 0x18a42ff85c108be 0x8721b7c6d30cb2 0x1186377847b0b1e 0x224c4198fb90ff1)))) (q (q (q (w 0x16242ad8fb70516 0x18a42e0846106de 0x1b4c4e1849713ba 0x644092436f8dde) (w 0xd7c02f8c8f01e2 0x85436d877103be 0xc044be888d05f6 0xed4128817d1992)) (q (w 0x277431486ef01ba 0x1af4244890281e3 0x23c51984c90d6a 0x23e401885090a62) (w 0x15fc2c885b51b96 0x1322180cdc5035e 0x23c09c90391e36 0x386c7a388cd1b96))) (q (q (w 0x281411788f907ce 0x6bc37789c301fe 0x1bc17c408f9b8a 0x23c4be82fb03be) (w 0x26bc3cf84b50602 0x27444fa89c313da 0x1f0c533413991b6 0x56c123446b9d26)) (q (w 0xfc421b8867019a 0x1bc709835f081a 0x77c03a8cad062e 0xbec10a821b0db6) (w 0x283c21740cd835e 0xffc1fd875b1426 0x2984117889b1126 0x4e424f865f0b1e)))))))) (q (q (q (q (q (q (q (w 0x236c066897d01fe 0x27b424b89dd01e2 0x27944e886ef1386 0xa0c4c9894f06de) (w 0x3ff4264413993ea 0x25f404784691506 0xc446d8497019a 0x4e42ab856d0b12)) (q (w 0x253c4e8836f13ca 0x27d414189931386 0x30f40088ace8273 0xc847d9840b05b6) (w 0x4636d82150b8a 0x117c5fd82bf06c9 0x11840e885590962 0x277404386290b82))) (q (q (w 0x27943038659092e 0x1c0c4e189ed135e 0x21e37789f50da6 0x18e24180631d7d) (w 0x1d34119804102d5 0x4dc26e8121023e 0xdd4098854d0d62 0x20e4202875b01f2)) (q (w 0x1eac25a8ceb011e 0x264c4e189ed135e 0x10646d81d10da6 0x46c07f80fd1d75) (w 0x18c020855b0a9a 0x1fa43ba857f1406 0x1e946e5878b0f9e 0xbc45d879d04aa)))) (q (q (q (w 0x202442c88931d7a 0x7440df877d0f26 0x7844e8871511b6 0x18a449083a10766) (w 0x1064d789ed1386 0x20cc72689f310dd 0x29843a388930fc2 0x127c32f858f1776)) (q (w 0x24841d083b30082 0x125c4ee8c990c52 0x1bbc09c80870bc6 0x270c4fa89ed0506) (w 0x21e3d485748083 0x21a08dc4c108bd 0x403a090c5590b06 0x21c0cc83a701ba))) (q (q (w 0x1b5408d845d0f56 0x15e43ef87fc810f 0x8ec211819b0a0a 0xfdc1618c771c96) (w 0x21741828c3b1cda 0x11fc3ee87f9107e 0x226c4498895112e 0x1bd42ad8fb7043a)) (q (w 0x9d40908319010e 0x196436a85c10236 0x153c40985748263 0x210437b88971aa6) (w 0x11ec0ab858f043a 0x7c11b41378946 0x8043cd88330fde 0x3edc41d889b1126))))) (q (q (q (q (w 0x21c16881d10dea 0x46c09b81210262 0x277436a85c104ea 0x27940828659092e) (w 0x27b44d789f90076 0x363c4e8401f9386 0x169c45d80878a9e 0x2774664888d0fba)) (q (w 0xea483288f9092e 0x106c381873f1386 0x7e4fa8041003e 0x274447c851f137d) (w 0x1062bf85830b22 0x6942da8cd30061 0x160c2c889d111f2 0x13fc23b41218afe))) (q (q (w 0x26fa098c19b05aa 0x7447be41379e8e 0xb545fd885b1576 0x9d42e086d50336) (w 0x3f3c15141398cb2 0xa9c1fc82b51632 0x22ec28f813711f2 0xb541ca415b8272)) (q (w 0x1eac45d80d31d3e 0x26bc2c780410242 0x10624b89dd13da 0xfb456881570ef1) (w 0x169c52087d307ee 0x11fc4d3416b8336 0xb44161883f040e 0x2a9c1518bd7112a)))) (q (q (q (w 0x1e343fe8e9f0a0a 0x19643fa87a30f56 0x153408a83268333 0x203435586a90eb6) (w 0x55c1b3821d108a 0x1040b5819908f6 0x1b5408289ed135e 0x34c42a7865904ea)) (q (w 0xec4f2849713ba 0x415c7f740419386 0x22ec28f813711f2 0x10425a862b0262) (w 0x277401d89e50cb2 0x270c2a78029092e 0x27f4268902a8083 0x4e47de86270f56))) (q (q (w 0x27744f689af0336 0x236c0908399092e 0x4da08ac9c3074e 0x11ec5ec88f902ea) (w 0x45445d81990a3e 0x277413a89ed135e 0x236c0908659092e 0x45601c89c3074e)) (q (w 0x45425a862b02b5 0x236c09082f90072 0xa40208399074e 0x277413a854f1a62) (w 0x4144f689af092e 0x27e401d89e50cb2 0x10614189f51386 0x2e8473683f71e31)))))) (q (q (q (q (q (w 0x119474389fc822b 0xc7c6d68f050c4e 0x1fe423f8305022a 0x170413a821d1876) (w 0x20fc24b89dd0daa 0x224c44a87dd1066 0x14a47db83191136 0x10425086f50b12)) (q (w 0x279408286590506 0x27d44f689f90076 0x198423540419386 0xe842c78e611c4a) (w 0x398404741158766 0x27441fd81d51506 0x153c7498b2b01aa 0x27b44d783bd0562))) (q (q (w 0x277437786d31386 0x3344c84121892e 0x236c090897d019b 0x1d6c5b9888101e2) (w 0x125c4ee8bb7111a 0x125c4ee89210dde 0x45468183308243 0xefa08ac3b31b76)) (q (w 0xbc06f84670fc6 0x33464c886b10de 0xed446d811512fa 0x28b441a885d0242) (w 0x22245b9879b0eb6 0x2edc4468881110e 0x26bc24b89dd0c52 0x7c37789c313da)))) (q (q (q (w 0x4564f2804113ea 0x153c4e88301011d 0x3c446d80cd12fa 0x10424b89f51386) (w 0x27d449084b5011f 0x336020849713ba 0x153c1b6857f1b95 0x1d2403180fd0a9a)) (q (w 0x37c35688bb0fd6 0x17441ba8ebd1dbe 0x32640e880c710d6 0xed41d088db011e) (w 0x26bc24b89dd019a 0x127c4f289c313da 0x22343ad879b096a 0x221c41a88811416))) (q (q (w 0x18bc383888910ba 0x1b4c4fa8993022a 0x18e00f80410dde 0x23e25081211325) (w 0x153407c80f5025d 0x1ddc26480390906 0xefc3d2815f0fd6 0xdb41508127035e)) (q (w 0x282c51687f30a9e 0x125c4ee8bb71102 0x128c4c986ef13da 0xe5c4e185290b12) (w 0xed446d83b30742 0x7c4f28063011e 0x962031c9f50082 0x16ac6d68be1004a))))) (q (q (q (q (w 0x277431485c11582 0x1bbc4f68497020a 0x20d4731858f0bc6 0x270c4408887145a) (w 0x333c085408f8da6 0x104031808f018f 0x31a047c9f5003e 0x23c7db88931426)) (q (w 0x10400f89c300c6 0x21c4e1406393ea 0x23e43ee85a71176 0x1d5c39f8a31111a) (w 0x1b4c031841b0752 0x270c00f80410e06 0x2164017401f93ea 0x1ac45d402f8f26))) (q (q (w 0x1064fa82bb05aa 0x7c4a7846d13a1 0x3d4c24d40639326 0x25f40c4805f0186) (w 0x1c045d7406b830a 0x11541ab8675095a 0xbec0cb8449048e 0x95c12d828700d6)) (q (w 0x171c234865502e2 0x27e403188f91c46 0x390c46d880306ee 0x1474173869b1b52) (w 0x264c4a789d10e7a 0x854123406b803e 0xa1c55e897d05f6 0x29442cf84a90caa)))) (q (q (q (w 0xb9c6d4806b1f62 0x1b4c39e806311f2 0x236c1da80dd1006 0x27e44e1801f1c86) (w 0x264c4a789d106ee 0x4f411f88ba80d7 0x74476487bb0ede 0x277446d80dd00d6)) (q (w 0xddc4fc88031c86 0x23e407c894f13a2 0x7c4e1899300c6 0xa5c16e8a4e80c7) (w 0xea42c4858f0eae 0x1f6c3b38a2d1426 0x1b4c06e804d0ede 0x54a035c769155a))) (q (q (w 0x1fd42b9888b0eb2 0x21e1d485890b1e 0x1bbc3ab8bbd0e11 0x129403e8086811f) (w 0x4dc45d407d8e92 0x31e10a8410810f 0x163c2c4841500f9 0x37cc62f8ff680fb)) (q (w 0x7c05f83071362 0x2fe06e8063074e 0x2a8c030806500f9 0x2fc04380dd00d6) (w 0x11bc234847113ba 0x164447c854116c2 0x17c37786d30a3a 0x371c4fc806b1546))))))) (q (q (q (q (q (q (w 0x7c2bf858313a2 0x236c06e89af13da 0x17e4e1806301a6 0x274447c851d1159) (w 0x15fc4e185830b22 0x259202fc01f00be 0x3d1c4ee88f90daa 0x7c6e383ab1006)) (q (w 0x37403183a700be 0x1ae4a789d111b6 0x3f43bc847d0a99 0xb7480686330ada) (w 0x19fc50587db147e 0x1d9c3b78aad0512 0x1f606e83a70ed2 0x1f54446835314c1))) (q (q (w 0x1ecc556875b145a 0x7c4a789d10a3a 0x18c03589f90dde 0x2f22043c05f11b6) (w 0xfc16b854d100e 0x3f43d6812500c2 0x1f34763900d0e8e 0xfb403e8087147e)) (q (w 0x27b44d78f6d07ee 0xe9c069805f0cee 0x1b4c46d80dd00c6 0x200c4ee806b13f2) (w 0xb0201fc01f1386 0x1d343d08e9f0cca 0x494035c0650e92 0x226c44987710fde)))) (q (q (q (w 0xe6438c86ed1796 0x3e44b28397074a 0x22ec7ed88f90072 0x30bc6ce85b901c2) (w 0x147439883ab1b8a 0x1b542e0894f13a2 0xec4f2880313ba 0x270c4f689af13f2)) (q (w 0xfc02f8063003e 0x3d1c234851480fb 0x29ac2da90411362 0x1b4c57f897d1b8a) (w 0x69400f851d0752 0x1c0c031805f00fe 0x253c4e8803f00fa 0x2fe6e28350810f))) (q (q (w 0x4dc0ba84c91505 0x1fc043819b1176 0x1c0c01f805f00c6 0x253c4e8851d00fa) (w 0x121c051407d803e 0x10941658e9e80ff 0x186030806a810f 0x1dec37a86f719e1)) (q (w 0x3e41fc87d314ae 0x22ec1cb8773010e 0x1c643a4874d11f2 0x1cc401c8f471b3a) (w 0x27b44d783d71b8e 0x289454181451386 0x21e7a385b480d7 0x1ed44fc40a3834a))))) (q (q (q (q (w 0x28c47c82a700d6 0x253c4e8851d1506 0x17c031801f1386 0x36406f80d5007e) (w 0x3734126401f80fa 0x4b42af403f8936 0x297c020405f8b16 0x2a6c6d94041985e)) (q (w 0xddc4c940639992 0x2bd44b7406b93f2 0x1f600f801b138a 0x1ba437180fb0e81) (w 0x1f436c801f0036 0x233a03ec54f003e 0x1f6014807d0a9e 0x3092051c9f112dd))) (q (q (w 0x3a72066c5911e1a 0x3edc66e87090b1e 0x1d6c516888d1cc6 0x1b4c73f83270f66) (w 0x3c637786590606 0x2b445168e6112bd 0x2d7c3e986310c5e 0xfb437782d11922)) (q (w 0x2d9a07ac84f07ee 0x1f400f85a10472 0x2d9c11c801e81fb 0x374078410b8b42) (w 0x8c4c580d1076a 0x7c170898512d2 0x68c4c240f1854a 0x6ec3714115803e)))) (q (q (q (w 0x1d6c44682ff0243 0x25d44c585bb0e76 0x3741da87030046 0x16ec07f875c825f) (w 0x25ca098c30303fe 0xeec4c741398242 0x1cec09c815383a2 0x374097813112d2)) (q (w 0x3c408a83b50e06 0x7a078c2a5003e 0x54c4c4412f804e 0x27c4011898b08a2) (w 0xa94078812f003e 0x25ba078c0fd00fa 0x25d2065d05f0196 0x11fc0dc412f9e42))) (q (q (w 0x3044bb8d6b0056 0x75c3ea883d18ee 0x18a475683e50512 0x4bc228848f0bfe) (w 0x1b4c38180dd0326 0x32c068841b076a 0x3f400f807d0046 0x3c844bd402b81e2)) (q (w 0x9c07880fd0056 0x11444dc402b803e 0x2752097cdb50197 0x4c66da802308a2) (w 0x1abc1838e7717f9 0x2ab45098a3d02c2 0x1f542b6857315a2 0x2f2402783830fa6)))))) (q (q (q (q (q (w 0x106c1da80dd0326 0x4bc098860705a2 0x3f4078807d003e 0x33d45f5404f8056) (w 0x3e442b685730faa 0x3b1c1628afb08a6 0x11444ed81d10c06 0x278c1da86d30dde)) (q (w 0x3744f489ab0046 0xac02789c10326 0x1f400f80fd01e2 0x1e401a88c68057) (w 0x298c09088d2809f 0x23544f888c705c2 0x13c46e873b0046 0x304463404f803e))) (q (q (w 0x7c01188d5004e 0x1f407e804f1192 0x1902078c02b11b2 0x3f403e804f08a2) (w 0xae01588d901e2 0xa200dc01b1389 0x1f600d804f8a9e 0x1b0c2f740f1803e)) (q (w 0x3f6237849d0a6e 0x3c2033cdc500cd 0x2822078c01f0216 0xadc2e086290b4a) (w 0x265c232846f1372 0x1114085c659137a 0x98423789b90bfe 0x3ec01386e912de)))) (q (q (q (w 0x26dc4de89bb130a 0x7c07886d30046 0x38410988048243 0x13c090412f94d6) (w 0x1d403780e08243 0x3f655980fd0263 0x35020a9c10901c1 0x1c3c0eb85ab1ec6)) (q (w 0x20e4422888d0de6 0x17fc3148ead07ca 0x25bc4dc80210b82 0x7c01189bd1376) (w 0x3440ce83a90da6 0x7c01380fd0a9e 0x3c409087030056 0x1072010c9630052))) (q (q (w 0x1b4c085812181f6 0x8c4dd860701e2 0x11bc090410b803e 0x3c408582291372) (w 0x42e00f80231376 0x42c38280671371 0x42e07887030056 0xdd41cd84dd0e99)) (q (w 0x1d6c44487bd0f4a 0x20dc1d08793005e 0x24840df83e51072 0x1b4c31481d1131e) (w 0x153c085402f8c0e 0x117c3cf410b8042 0x271c2e08629005e 0x19642c4858f00ce))))) (q (q (q (q (w 0x272c4cd86d3028a 0xbe01189c90c0e 0x27241148067138d 0x42c4db802f0046) (w 0x8400f80f10056 0x3044dd402192c6 0xbe078801f0046 0x42e1fb83ed0405)) (q (w 0x8c4c589f112e9 0x13e40db85368243 0x38242da8e1b0702 0x13142bf8f0b11d2) (w 0x17fc3148659088a 0x26244c5898d0b82 0x55e369802312d2 0x3fc060806313a9))) (q (q (w 0xea40118303005e 0x1c0c07e82e102ae 0x7c0158021004e 0xf94085402f81e2) (w 0x25cc6b5828114f6 0xea4017897512ee 0x9c07e82e102ae 0x3c4381802b0046)) (q (w 0x22da017c01f0042 0x18346ce85bd0192 0x6bc39d862903a2 0x19c011898b13aa) (w 0x262444d83b080c7 0x18c72b8a6316e6 0xbc03380f1022a 0x18e00f802b0042)))) (q (q (q (w 0x237c4f8838d0271 0x372a060c7030e76 0x1e6c75e88ab071a 0x26240e8898f1072) (w 0x18c09086070182 0x84017806701e2 0x3eda031c01f0056 0x1f4c23d8e9d145a)) (q (w 0x66c2d380f50f0e 0xfb41fb860705a2 0x2552060c3a9109e 0x22d428f806d12b6) (w 0x121447881a50182 0x36d44cf89d70752 0x18c6da89b913aa 0x3c4011802f00ce))) (q (q (w 0xac010801f05f2 0x3fc1f9818c805f 0xea4369802712f6 0x41040064063854a) (w 0x386c28f81750183 0x228447b88b90172 0x371407082a520ca 0x180c22987d5185e)) (q (w 0xea4031806713b6 0xbc4f189c1054a 0xac00f80230042 0x53c4c2402181e2) (w 0x1a32015c01f0042 0xbe0ce82d90ade 0x265c017802712dd 0xac00f801b137a))))))))) (q (q (q (q (q (q (q (q (w 0x109462c8a6e805f 0xfcc0a887d51126 0x1b8c35c86d912de 0x8401789b70e6e) (w 0xac00f801b0752 0x261407d8d728057 0x26e2017c01f0042 0x2ea031c0211006)) (q (w 0x16c0d08cb50616 0x10ac45882bb0a42 0x29ac22987d5033e 0x7443018349119e) (w 0x63c4b788ed00c6 0x8c4dd80210b52 0x6c0ce83a90056 0x301a02dc02f003e))) (q (q (w 0x7c0108345044e 0x19e28c80ee80c7 0x1cdc0318c7d12dd 0xbc20d805b136e) (w 0xae00f80210056 0xbe39587391329 0xac33b85df1211 0x3202dc01f0042)) (q (w 0x23a428780639fd6 0x147406a86d5157a 0x25a453283971312 0x1ae438c8d7f0a72) (w 0x1b8c17582f30d6a 0xbc02d80891eca 0xbe00f80210056 0x2e6010814f003d)))) (q (q (q (w 0xf7c033c0670b6d 0x1ec09940c991d2 0x1943a48d670ee6 0xed406e81910782) (w 0x1eec3ac87b3141a 0x2a22032c303147a 0x81403288ab0352 0x14a42958a0d069a)) (q (w 0x1ecc47483fb07fe 0x28f455e89611be6 0x260436980dd076a 0x19618186ef131a) (w 0x10046dd87c30e51 0x195c03280c90b22 0x29944c48b590b82 0x25a4377851d1006))) (q (q (w 0x1b8c35c86d91bc6 0x16c39b80b91316 0xac011802f0e06 0x30a017c01f0042) (w 0x95c16f820f03ea 0x30bc225813101c2 0xaa02dc8031b8a 0x29143714065809e)) (q (w 0xea418a890c80f7 0x3205cc6e30d72 0x60c05640c98a1e 0x1c6406a83971512) (w 0x1ad4017802b0a72 0x8404490150d72 0xba056c065003e 0x2b4015801f0172))))) (q (q (q (q (w 0x15fc04d88e6815b 0x2a245288fa10306 0x190c06a83970a3a 0xbc03d85390e32) (w 0x7c37186b90d6a 0x143c00b407b8042 0x3e8200bc1a51466 0x4194473851d14ca)) (q (w 0x168403d8b670752 0x1b8c35c802f0056 0x1940568021003e 0x13a017c01f06d6) (w 0x8401780658e6e 0xaa017c01f0056 0x301c4c3407b8a9e 0x7c03d85df044e))) (q (q (w 0x2b601780210cee 0x2e64b88f6516cd 0x7c0118f5b0449 0x2d9a078c0210cee) (w 0x740da40f59eb6 0x3c4603867712e2 0x89c03d80f50da6 0x8401780ad0836)) (q (w 0x694033401d803e 0x8403286e2805f 0xac00f801d0db2 0x271c03388f0803b) (w 0x200c6eb89c6803f 0xae39b802e8043 0xbe2498ffd0919 0x3443d08e910029)))) (q (q (q (w 0xc947484015868a 0x19e137891080cb 0x76a03dc1131309 0x2dcc00e88cb01e6) (w 0x334426a8820815b 0x1efc13f8b8114c2 0x1604026862f0ada 0x7436780dd16da)) (q (w 0x80c2f440f18dde 0x1ec4e240f38bce 0x1b3c472832680f7 0x7cc07940f5803a) (w 0x3ee32c86ab0d5e 0x199a07ec2e901c1 0x42e3d8855d0946 0x1b3c6b68bbd05e9))) (q (q (w 0x19b407a4115803a 0x1b3c11540f58766 0x9b470f4121803a 0x4ce1d2801d0d9e) (w 0x7436790330dbd 0x35e2e080d68273 0x53e31d82b30d0d 0x1b3c182839f064d)) (q (w 0x1ec4db4151803a 0xfcc0328b4882af 0xe2455980e080cb 0x3c942a981fc82b7) (w 0xfdc74b868509aa 0x1b3c798866104a6 0x55a0afc2c3003a 0x30a0b0c01d0aa6)))))) (q (q (q (q (q (w 0x25bc458821500ee 0x169c19182bb0392 0x1d6c3ee83a7153e 0x7436786df10f6) (w 0x1b147c586728187 0x1bc084837f00fe 0x25bc05f82150642 0x30a03fc8cf11da)) (q (w 0x2fe33b807f0326 0xa446784f11161 0x2fc74b818705aa 0x2fe00e85530d9e) (w 0x1d6c5b9812100ca 0x7436786df10f6 0x1d3401c83d680cb 0x37c06c811f0b0e))) (q (q (w 0x21740af806501aa 0x21c443c87dd145a 0x7436786df10f6 0x19600e816116ea) (w 0x30e4c28a2312dd 0x16c04280bd0f31 0x3437d8feb158a 0x85436d8d390702)) (q (w 0xeac0198a890b66 0xa44e087cb0e62 0x271420d801d0aa6 0x74032816116ea) (w 0x154c00e405b937a 0x97c53a827080cb 0x30bc07081310912 0x192c47640859b8a)))) (q (q (q (w 0x34e42bf800d0136 0x1b6c3988a510756 0x182c4b789c1042a 0xe9c0c989b900aa) (w 0x21408e905f08a2 0x1b3c0328157136e 0x26ec4cb805b003a 0x154400e405b938a)) (q (w 0xdc202dc05b0137 0x47c7f0416b87e2 0xb3400e86cf00aa 0x58401983a51382) (w 0x16c1a285530052 0x15600e8b750076 0x4418b813103bd 0x30c17d816b0cee))) (q (q (w 0x1b6c10a801d130a 0x1cc403140c392de 0xa41d58d390f96 0x182c06540638aa6) (w 0x270403f80bf028a 0x1b6c10a88ed00c6 0x154c014803b12de 0x1f344dc4063803a)) (q (w 0x1f540428aad08a2 0x18c0c5831b1542 0xec06183a50d9e 0x742a9802904d6) (w 0x14e42b083d680c7 0xec4b7806301aa 0x745ba805b00aa 0x16e04d89c480ab))))) (q (q (q (q (w 0x1374056405580aa 0xc0c00e86cf0eb6 0x26e2031c34501a2 0x6f44e0407f8842) (w 0xd14031803310f6 0x18e00e89bd0d9e 0x1e34116820b00fd 0x48476b815f0f42)) (q (w 0x1e6c3ad8a2d10ba 0x1b7c43d887110f2 0x265c367861105a2 0x3eb203fc01d137a) (w 0x200c39889b90c1e 0x18c00e807f1382 0x122c08783c880ff 0xe045928bdd1ba2))) (q (q (w 0x87c3618ad719b2 0x2a0c29f8a251b8a 0x417c70583d70a72 0x25bc36d807f01aa) (w 0x584089832f00c6 0x15436e85530052 0x1d4400e8b750076 0x15444de403b803a)) (q (w 0x742a8815680ab 0x7ec32980a880c7 0x49203fc6090cca 0x1d3c38f8061008a) (w 0x9f474f833901e6 0x1aac357830701f6 0x61c0a88a9f084a 0x64c25382dd0ea6)))) (q (q (q (w 0x1dc43ee80dd074e 0x26f4568887b0eb6 0x1b3c36f8871145a 0x1a9c4a94045803a) (w 0x26f476282770e4e 0x198c240406187e6 0x1e943f680f31c5e 0x208a042c79d0f16)) (q (w 0x136c68685950fd6 0x3a5c35386f50bce 0x9f41fb87230e4e 0x21c45168ad10cca) (w 0x2a600e86cf0dbe 0x12da042c7cd0109 0x243409980610066 0x1d6c5b987dd068a))) (q (q (w 0x21c45168ad110f6 0x18600e86cf0dbe 0x21ec3ad81210109 0x1b3c36f887115a2) (w 0x3c4a042c5c1003a 0x1e2c3f483810c92 0x3545e185391506 0xe412f89b9010a)) (q (w 0x30bc6e2813101c2 0x21c45688045119e 0x18402a86cf0dbe 0x1544031801d12a2) (w 0x15440544045803a 0x19400e8063008a 0x200c4e040458076 0x18145bd80618aa2))))))) (q (q (q (q (q (q (w 0xec00e80450c02 0x2166f4801c808b 0x48c52d84bb029d 0x18430482d10cb2) (w 0xfac214406196f6 0x66c1678125046a 0x1e943ff806100d2 0x1dc43ee8ed70242)) (q (w 0x21e442e875b0f36 0x2b44516807f00aa 0x2dcc759809d10e2 0x1b3c30486df10f6) (w 0x2dec248801d00c6 0x18e40a14061803a 0xdd477c84bf1742 0x1840e88cf30f7a))) (q (q (w 0x1d6c3cd808500c6 0x1fc439883310f6 0x1b7c4388ad1145a 0xcbc00e86cf0c12) (w 0x18c20d86dd008a 0x7401d8065010a 0x11617d812e8077 0x1862db87c901dd)) (q (w 0x71201dc03b00b5 0x16e00e86cf009a 0x284c43d875b01e9 0xf4c078406390e6) (w 0x6ac030407f803a 0x2767218984810b 0x2a600080030029 0x1e843fb88010f62)))) (q (q (q (w 0x28b41588cdd0f4e 0x18c433c856d141a 0x17ec1de87b30eb6 0xed41e9817d04a2) (w 0xc0c377801d0d9e 0x29cc01e8124815b 0x1dc43d080151906 0xa5443d866116e6)) (q (w 0x18a4305852d04ba 0x2a2c1d981c9120a 0x265c367804d1c02 0x3ff200ac01d0606) (w 0x98c237815b0a26 0x7430588cf1372 0xa44dd803b0e06 0x371407e403d80ca))) (q (q (w 0x82401c88cf11da 0x543c681830232 0x2dcc3ad82b10f42 0x21ec43883970742) (w 0xf436f85fb0272 0x1bbc3678303015a 0x4200ac01d0076 0x464b789b905f6)) (q (w 0x209c231403d930a 0x28b45c087a71406 0x21c403186610742 0x248c14a8e8910ea) (w 0xf4314860b04ba 0x1b3c33b80151376 0x7401d86ef132e 0xc350401580ca))))) (q (q (q (q (w 0x116c3c488010fe2 0x184c42488471022 0x2154054810a8007 0x1e9c3d082551002) (w 0xfec00186350b96 0x283451682b10f7e 0x1ecc3ad84c10ada 0xf4c0be85fb077a)) (q (w 0x744cb86cf076a 0x233a001c3030dde 0xf60328029013a 0x1364c280a512dd) (w 0x54152803d0006 0x74032803b0052 0xe04519800c8007 0x565418e1b144a))) (q (q (w 0x26dc46788ed1e16 0x19400180d501ba 0x7246f689b88007 0x21ec3ad8a8b007b) (w 0x196414a86290c4e 0x1b7c4388ad11b7e 0x27600e86050d9e 0x3abc357803d0651)) (q (w 0x189c314809d00b6 0x196440c8dbf052a 0x21cc509887b0eb6 0x181436f887115a2) (w 0x23b201ec01d0d9e 0xa94014898508da 0x8f201ec03d00b7 0x21ec5b983031cfe)))) (q (q (q (w 0x11204ec871145a 0x23b44b7905f1b8a 0x36fc1c9809d130a 0x36406f86ef0cb2) (w 0x284c01d8065007a 0x1b7c4388ad110e6 0x7400186cf0c0a 0xe04d806500b6)) (q (w 0xf61e7863319cd 0xe00e80550005 0x1fe43d8800100e1 0x1e9c3d087f70f0a) (w 0x1b7c14c81150c16 0x284c438889b0726 0x2dcc2c68593155a 0x28140ae87c1141a))) (q (q (w 0x1b3c18184011b76 0x2db2000c6ef003a 0x11600e86290c16 0x464c280111375) (w 0x26ec467837f05f1 0x182c02282950cae 0x19dc00e80110c52 0xc032803b0002)) (q (w 0xb9c56f4001932e 0x195c28e89850023 0x2dcc44d8a670052 0x26da02ac4011b76) (w 0x1561528055009a 0x19401d801d0002 0x100c5e940018006 0x2b4451683931baa)))))) (q (q (q (q (q (w 0x21cc4388e991426 0x196430288190dbe 0x1bbc00e86cf0cee 0x74000805500b7) (w 0x26f400180650076 0x69400a40018136 0x19e433e8a788007 0x62c5c683f91542)) (q (w 0x1bbc00e83a90d9e 0x23b4001905e802b 0x164c047405581aa 0x185c52b8a130b1a) (w 0xc6c5c683f90faa 0x3741d486cf0316 0x265c02a86ef003a 0xec03280010136))) (q (q (w 0x23a038c0650052 0x16342c98a13132e 0x2e344b287d50c2e 0xea400e86cf0636) (w 0x147476980c0811f 0x18470d81310e7e 0x23b400181a501c6 0x106c38186dd119e)) (q (w 0x23e00e808f013b 0xc8c39985cd0665 0x16345168aad1426 0x1f4c3ea84c103ce) (w 0xfe44b281871f6a 0xea4367831b171a 0x2a60c986ef003a 0x14e2056c09b0195)))) (q (q (q (w 0x65205fca830702 0xf9c60440c19fea 0x2f406380c105c6 0x40c10a800d0702) (w 0x23c1d48193028a 0x194000809b00e2 0x302205ec01d0076 0x1a3c5928013135a)) (q (w 0x224476985f500ea 0x3e9c05f85b3017a 0x2b402289c10a3a 0x26ec10a86db028a) (w 0x2bfc4b780a911da 0x265c1d486cf0326 0x1940008071011e 0x2f604d801d0076))) (q (q (w 0x1d4592801306c5 0x295c00683e71da6 0x3e9c05e857f0b2e 0x1b6c05680451382) (w 0x51437789bb042a 0x1b3c0c98aff12de 0x2a447683a9003a 0x26c4cb8065011e)) (q (w 0x4e01d800100e2 0x15cc43883ed016d 0x1b7c51380d70ada 0xea43678601172a) (w 0x24aa022c6ef003a 0x200c23789c1055e 0x265c00980451372 0x1940478193137a))))) (q (q (q (q (w 0x4038801d0d9e 0x194014809b0076 0x23b40c180608003 0x1844168801510da) (w 0x26e440189c10e7e 0x1b7420d83a906f2 0x4e00e87030d9e 0x1fc4678ffd05f1)) (q (w 0x1d6c516885d0062 0x21e4031846f070e 0x3f8c4dc887b10e2 0x1cf4152861106fa) (w 0x15447681ab00c2 0x26f44cb85a1003a 0xec0008013130a 0x1341be80ca802b))) (q (q (w 0x4c00e8145122e 0x11600a803b0002 0x26ec23785c503dd 0xa941be805b1372) (w 0x1144678e431b8a 0x26f40098985002a 0x26d400e80010076 0x600e8551003a)) (q (w 0x2d8462f847101c1 0x3cdc12640138262 0x2c200ac35902e6 0xf6c38d401d8ec6) (w 0x1b1c1a0403b8002 0x407583db12b2 0xee512803a808b 0x15442a989b3136d)))) (q (q (q (w 0x409a404d8002 0x136026849680ab 0xee00080eb0075 0x3cf202dc13f0099) (w 0x46828f65066a 0x16e02d804d00fa 0x17a031c00112fd 0x2e6a02fc5290ada)) (q (w 0x1a4c01b406593f6 0x3ac23a8c3108b2 0x1adc38b8f7f0bb6 0x60402a82f70dd6) (w 0x8c02d87030086 0x45a01bc001009a 0x106c01b81ff1006 0x13401189bb12de))) (q (q (w 0x16c38181ec8087 0x134038c37300ab 0x10c40189850002 0xde20d80368087) (w 0x273a03ac00112b1 0x2dcc44d8ea900c6 0x153c07f81ff069e 0x18c4e4405b80b6)) (q (w 0x153c026802300b6 0xdc021880307e6 0x16e5068e7a806f 0x25c2021c54f0085) (w 0xdc401804300c6 0x402a804c806f 0x1c4031898680ab 0xdc0218803009a)))))))) (q (q (q (q (q (w 0x2c9447640378002 0xda440180548087 0xde0008037009a 0xf9c1fc80430d05) (w 0x6401189bb15ca 0xb4464640438002 0x41e28290809b 0x1b403980e080ab)) (q (w 0x1c600081e880c7 0xcfa039c0010675 0x419e407d8002 0x23e000837280ff) (w 0xf2a04dc0011665 0x41a040a98002 0x2de0008342815b 0x39205ec00101d5))) (q (q (w 0x419a40bf8002 0x30e00080ec8183 0x762063c001066d 0x418740cb8002) (w 0x366000831081af 0x202a06ec0010fc9 0x434140df8002 0x396000889c81c7)) (q (w 0xf1a075c0010d21 0x445140ed8002 0x3c600083d081df 0x23aa07ac0011151) (w 0x41ea40fb8002 0x40e000830c81fb 0x2732085c00112f1 0x426c410f8002)))) (q (q (q (w 0x45600083d88227 0x17e208bc0011401 0x451c41198002 0x4860008a54823f) (w 0x17c206dc00101b5 0x417b41238002 0x4ce000835c825f 0x2a5a09ac00114fd)) (q (w 0x422641398002 0x50e0008b04827f 0xee20a2c0011611 0x454c414f8002) (w 0x56e000816682a3 0x702062c0010189 0x430d415d8002 0x5860008a8c82bf))) (q (q (w 0x109a0b3c00106d1 0x41e6416b8002 0x446000811082e3 0x6020b9c00104cd) (w 0x418e41758002 0x60600082ac82fb 0x70a040c0010101 0x40f141878002)) (q (w 0x6600080188313 0xd820c6c0010659 0x40ee418f8002 0x2e000800a832b) (w 0x31aa000c00101cd 0x23c08840e79ea2 0xe741d681c68333 0x66e4288e29148e))))) (q (q (q (q (w 0xfcc18d8a7d171d 0x6860ba8c06833f 0x1fa0d1c17d0221 0x217403341ab82e2) (w 0xc4c11882770f8a 0x2a9c3558593195e 0x286c0c583f3142e 0x27e2033c65901ee)) (q (w 0x34cc75241b596ce 0x270a0dbcb370d56 0xb445e741b9848a 0x1408189a48377) (w 0x40e6188222800b 0x38409880c70555 0x270a0dec1450a72 0x46407041bf936a))) (q (q (w 0x4640f841c182a2 0x2fc06180e08387 0x30c0c4807c838b 0x84c07e81c0838f) (w 0x6542038359041a 0x1520e8c18d01ae 0x15601b80d90386 0x2da0d3c17d034d)) (q (w 0x30e07080c30312 0x30a0c4c0bd0355 0x85c0d340c382a2 0x4d437441a780de) (w 0x6740ba8a57072e 0x6ae1f9801b0dde 0x1ba45cb83970269 0x1ae403a41358b46)))) (q (q (q (w 0x4d40d541c38dd2 0x1b440ce8175017a 0x6fc01b89b90036 0x676062896e826b) (w 0x4d60df8985026a 0x6ae1af82130389 0x22343ee8afd0339 0x13dc36885710eae)) (q (w 0x261400d89b9119e 0xa401b81bf026a 0x233a09ac1bf0bbe 0x1ba42b886b900ea) (w 0x265c00d8175056e 0x26f44dc86dd0372 0x6fc4db8135006e 0x4d401b8112826b))) (q (w 0x4d613d81f08227 0x6dc7df86330b9d 0xebc5ae84fb033e 0xfcc30186ef0da2) (w 0x19d83fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,846774597219229829),(1,123705729720468),(2,119990499827763106990735414),(3,1769950938648330244),(5,1107991623890296872),(6,14631420108),(8,8892402623948336406568),(9,1085494518889988136),(10,55617339958288879117729832),(11,77380476912864341305581725),(12,12281454625),(13,16711123030),(14,130869171668525777130979336),(15,77380144812888477867442206),(16,1121531563319525472),(17,2040039),(19,16711606312),(20,1835104),(21,1121528813467197597),(22,36875705765372818387845142),(23,126457797525700),(24,15101280465),(25,9335137992514502336598),(26,139103321989303),(27,229),(29,16980476061),(30,7708197100479039342841568797958221),(31,72544367612358876078342184),(32,5030631860932341545231625685966888),(33,616549452790870193725428473904),(34,16979886237),(35,72846082535912671599255712),(38,4612194973018398990367),(39,1835095),(42,6936818046011723456553),(44,9076694405056833142919),(45,124825649627337668176429078),(47,15385147557460805148701),(48,140752589160607),(49,9799082121),(50,2398346975799004094493),(51,7748160275084188204363026891464735),(53,1117016410968490048),(55,9195020328),(56,11611185285),(57,103366442500260),(58,1720477),(59,9731907624),(60,139103321989175),(61,123703380328512),(62,101167016476820),(63,103366442500244),(64,100615918157854),(66,140752589430943),(67,74961702787801061547827320),(68,138555177050236),(69,584370570249367320785822285956),(71,16711688377),(74,160950945486661509220533534742),(76,62870636662084321626095751),(77,12953526455),(78,557110801074783492008793325596),(80,12215107607),(81,1121520015226093622),(82,1013416031312355440),(83,35063018219430295808540720),(84,12953559213),(86,103366039732372),(89,309517653216830649460676886550),(90,262472305979671135590703185948),(91,103366442385556),(92,9187307311102673289270),(94,1286293),(95,1220755),(96,12685090965),(97,103366442139688),(98,2039991),(99,12416491669),(100,9445818456959176245407),(101,1315075283132653572),(102,2854758113975118337730461121134025912439463990),(103,37783101291036414134525983),(104,1491011),(105,1116978477548445729),(107,1499315),(108,1532083),(109,17181941917),(110,103366442541220),(111,136901815623844),(112,9798992004),(113,136901949841558),(114,136901479923860),(115,4612077865683520897055),(116,10537312390),(117,136901815623813),(118,12953559214),(119,9445818439364708245664),(120,1153054008711504032),(121,487302628465918862921508967378575197306920),(122,101167016550548),(125,76169411045734638318485652),(126,16980091054),(128,1396163717401862163),(129,623991300118860496180436058153),(130,1117019159479066729),(133,106115490046116),(134,12215107735),(135,7121289989798958989471),(136,1085491218207932575),(137,15033180246),(138,101167016558749),(139,136901949841543),(140,103366442500229),(141,287236245327364463160044789837),(142,10469974044),(143,10335994003),(144,140754468872365),(145,139104932593728),(151,135802304004260),(152,9799016488),(153,1107986675685048468),(154,1026918032893575209),(155,74961702787801061480603768),(156,139100570230931),(157,623979815212817127169307402387),(158,10330361345905977884689),(159,140754468872366),(161,139104328908957),(162,147),(163,708130115659372115451963482134),(167,3910993503941745279004),(168,12617973907),(169,824246153117843588),(170,136905372737719),(171,68176164077632),(172,8855450585157201887367),(173,1121520015226945693),(174,11074175110),(175,12953510045),(176,16980050077),(179,16711622839),(181,1507461),(184,12953559197),(185,567611759503734256304188192345529577177117),(186,16711622696),(189,123708950962321),(190,12953526312),(192,9187559517083812405380),(195,140754468937814),(196,106115221569693),(198,12416639016),(199,9445602264933595480104),(202,139100503253032),(203,1085473625350397992),(204,1121528813467476127),(205,20771641883031961537770422966644359214),(206,1393940871747597631065733428401117489984176157),(208,136905372737576),(209,1085491218207727656),(211,1085494516742414376),(213,74355727132375417770647592),(218,138546787582048),(219,4058752127206357917734),(220,8053899350),(221,1441214007527940127),(222,8523341619692198461480),(224,103366442500230),(225,16711614621),(226,1220742),(227,101167016222760),(229,36876406948852789460729918),(231,6287809450948010921296975135686660),(232,1139511321710215208),(242,933444572685569779638280314902),(245,14020088513049668362285),(248,1026915284114505769),(257,262464748901864310168371920935),(262,100617059360808),(263,96218475716648),(264,127005338427432),(265,100616522227752),(266,127005875298344),(267,127004801294376),(272,1950094376940568605),(273,1035923583015108649),(276,4612194981816908365865),(284,139104932987105),(288,4169428086949677555753),(289,13208377720165357707305),(291,828759099600830504),(292,1080969475564634153),(293,4501473984978004402223),(294,828759099600601128),(295,126035128925836255146295341),(302,206716307046501),(306,4612194981816908087344),(308,12483674284),(313,11806479219254303727645),(316,8458074321168365905515481684746257),(320,4612194981816908103740),(325,4612194981816908365884),(326,130302598029444),(330,309521583996848027255427629122),(335,16644964464),(337,4169428086951623770150),(338,16107044928),(339,1116979577060073505),(340,107603732844947650472878148),(346,279805884750290101520522616863),(354,37783433323410446352719904),(355,37783101282029215551029279),(367,132503030849576),(368,136904298733608),(371,132504104607784),(376,2535576056092209226106957279477789),(382,1116998273120780329),(397,175926223011871),(405,36876406948852239100674089),(426,65978214735936),(428,855785096552431766),(443,1139547060267655288),(445,2150170653798176430888464083681311),(447,130857386958888),(448,14161658060),(450,1396149423549374486),(453,3991987216445864941503620972782266136431878188),(455,981889732597473426),(456,544996035031130143),(458,279805582444985170623650463776),(469,139104395993293),(481,106115691282591),(487,14020088513050675093573),(491,1212550),(494,549703412597448901392638066830),(496,8523265057949247488175),(497,1878069771674361916),(500,132504104681649),(503,77379554359465331444269213),(506,37783101282017120587538480),(515,105015642783903),(516,8892344059559383851165),(519,13208364209916567396422),(523,72240992360238507778736264),(527,37782326356633689086230550),(534,3763487110841554223108),(537,9335183037310157906092),(540,16711688375),(541,32702359277124525600797663008257470864362171629608),(551,1153054009718202557),(555,17614360255194815450199064448174727207),(560,4612194981816908308559),(566,132506252222623),(594,15053020595190753755202),(600,943345372953688209717109497897),(613,108313439240333),(614,4058752127206559244326),(635,864776898751414333),(646,131956026753228),(666,153825244208511947824550666482823995916327),(669,2535563672459985595237813312790574),(677,108202919607636519708975187),(682,111225344864159681416273961),(690,1121528813467181201),(706,63473172354968809508570266264886673439),(718,13208364209366676987945),(725,13134644792563942072388),(746,1153060608935755995),(747,68009752068149049088393352),(751,16711688304),(766,8781690634858644684966),(783,1607853794032148542),(784,13245325257006199382081),(785,279807395833728110513388732462),(805,1153060607929049247),(807,1135039063399366828),(810,1135037413527748780),(836,37783101282029214879703069),(842,20771337599837721755952508793843449885),(930,170427993604127),(931,1751958533056086060),(934,1823994134176776196),(944,3481873),(949,3449113),(952,3547417),(956,262470492037476332793191841836),(957,3383583),(960,3547423),(970,3449129),(974,1769972931565568044),(975,262472305979671133941301526556),(976,1783483730447679532),(977,14499618272979467206722),(978,1819512527466643500),(979,1842030525603495980),(987,136896714555456),(1006,3547457),(1014,3318087),(1021,15532708012996233412658),(1030,3514711),(1034,170427993702431),(1035,111225344864161882050388047),(1049,3416421),(1070,3481969),(1071,68009751991578509574258824),(1073,131957302001805),(1075,86871553253510),(1076,4422080338314117699579800034803847),(1078,36574286156377732552196128),(1082,4612231017761222754364),(1086,36574286156377731746758687),(1095,37783101322570960462135344),(1096,1859789),(1107,126035128889807458127020068),(1172,8523251546600273862791),(1194,62870046294216368882516103),(1232,309519165702383328294594666525),(1260,127007552839815),(1283,210013029818430),(1285,3383639),(1286,3383607),(1289,3416445),(1293,1616852743728062486),(1298,2056340),(1299,36574286156377732686512160),(1302,3383679),(1315,563016481257619518),(1316,9150310206077084893214),(1317,3121473),(1320,140753663434974),(1323,4501428928088392564768),(1325,111225640025578959729721392),(1330,1720525),(1333,100615985537171),(1335,1720443783441031223),(1339,4612077867332318527519),(1341,4612194981816908087334),(1345,1679508),(1346,1441187618577842208),(1348,140753663434912),(1354,33854018585804027250196524),(1360,36574286156377732552065055),(1361,10330604571072852557832),(1364,13758939272),(1373,4058707070319363227680),(1380,1013406683718885509),(1382,36574286196931570010931217),(1384,3383655),(1385,210014103412795),(1390,14966956190),(1394,37783101291024319976439840),(1414,37783211921949166332772384),(1416,257511175503540295367743766536),(1420,4058675545121031979039),(1423,15532901661179784798246),(1425,13909408043659810168880),(1428,4611978784842451255318),(1441,114362363994247),(1443,933444573017660715312148398109),(1451,111234310031324049505558573),(1452,77380550699847784177729740),(1454,309521886338974364513270726688),(1463,1441249191900200992),(1465,3547447),(1466,15436030054),(1469,15301812324),(1475,1860038327513047062),(1481,11806479192865823260701),(1483,37783211921949166198513696),(1492,1794244),(1503,19647332212727234408218646),(1508,1441220604597764125),(1509,1720442133703827487),(1510,855785096552194183),(1513,1720442135448969310),(1516,34155954888307702462160927),(1520,37783433336941040001228877),(1522,126035128867289459990429732),(1526,279807698323495988993156718633),(1529,4612194981816907989030),(1530,1720443782971187231),(1533,287236245327382478658266857508),(1539,136905372737720),(1543,13208377720165559099433),(1551,309520072839564499569741529136),(1558,103366958029716177836752903),(1559,1286291),(1560,1135012671898640540),(1565,13208364209916567396390),(1569,1040432129908023431),(1574,14020088513049668231213),(1577,10551960984264655495182),(1585,9297978754048064987190),(1586,9298194926832661831741),(1588,4612077867331848757265),(1589,1720443782971244575),(1592,132506252222624),(1593,14094443002827449352254),(1595,886461786031288140784654999584),(1598,17181909175),(1600,9150454357554480742416),(1602,7748761916965816831669981474701348),(1605,139104060145843),(1606,562997786539589663),(1608,11806425149670160670752),(1612,1117018059497611305),(1631,140754468626620),(1636,1711436585461653564),(1639,1711436585461653596),(1640,210014908588079),(1644,950363987329343654),(1647,11806425149670295044137),(1651,107598678076773038438522948),(1658,1441220604597854240),(1661,11806479192865621934111),(1664,10920940921525859852293),(1666,139104932864148),(1669,36574286183420223587663913),(1670,886463599641382996314285588558),(1678,4501500985682296234013),(1679,36875705778900111823470621),(1684,105015575683230),(1702,1153060606586691772),(1703,255035295425001063863829135382),(1707,14020088509751603486811),(1724,1139547611433017528),(1748,1153054011597529264),(1749,36876296245868697047457833),(1753,1396151622304153622),(1762,1286277),(1763,139104395993310),(1767,1441187619047702557),(1779,8301967182756440096913),(1783,1441220604597878813),(1790,67102393472023290514137230),(1794,131957436039345),(1801,8523251547150365376678),(1805,123708950970527),(1808,36876517584271886373928979),(1809,131407076262084),(1810,262470492037476332793527459884),(1812,563016480854884414),(1816,9150598493084864209016),(1818,1396180210076278806),(1831,3969690555134157295794631275832246199942234148),(1839,11806479192864413949969),(1840,262472003526792244406432153644),(1849,1720435536634175550),(1857,126036604642849102045700197),(1864,262474118076930293647676858374),(1867,4464634540573453582367),(1869,4612194981816908103728),(1871,1819512527936544812),(1872,15237519568823499931710),(1873,8892267488467496304775),(1876,1720443784716410942),(1886,10920981455571303825425),(1890,1720442135247331383),(1895,262474118076966323544475885574),(1896,1022594089789610313059901694046),(1897,16174915720),(1904,114360417583239),(1909,7010591510957521100935),(1910,111225344855152482161532969),(1916,107598678076772488547999780),(1922,107598678058758090038738980),(1944,13577312604388730609711),(1946,11806208975237504294929),(1949,9150409306713055330424),(1955,9150598493085333971064),(1970,139104932864184),(1971,20771398479259925756917312190813782062),(1988,8523251547150365376647),(1989,8523220018653901873302),(1991,7637744768021773295752),(1998,408555275982403930960687833136),(2000,77379554427030321373634614),(2024,140752589545631),(2031,846764701413154949),(2039,14093821435702678134815),(2040,37783101282031965806452767),(2041,37783211921949164319268893),(2042,1130507972356915350),(2046,13960249479),(2048,77380107905921424382885918),(2053,1116971880478482441),(2057,1441214007528054801),(2059,15237519568273610039358),(2060,4612194981816908169281),(2065,111225344864161882050142253),(2080,1013430326641557663),(2081,36876406930837838443765801),(2092,4612231011163213062175),(2097,178125984538633),(2098,562997786539687967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1332014c1130051 0xb240a7411383fe 0x180c0ff904317e6 0x18a42588cc90dde) (w 0x3be20a7c6d10cb2 0xd620cfc3e70c3e 0x6fe0c6820d0826 0x7560c682131dd5)) (q (w 0x1c6c03786930499 0x1bf407e813f0186 0x51409841d784d2 0x4c60eb82df049a) (w 0xec022864503e1 0x347a01dc0371b8a 0x13c01440458dee 0x13e07a81f08053))) (q (q (w 0x1b1c26582850159 0x75e05e80750a7e 0x76601b8b7b13b9 0x4ca0edc1750dd5) (w 0x3d9a099c0d70356 0xdc4dc41ab8ae6 0x1c64060853883bb 0x8435a86b903bf)) (q (w 0x277c39881d91eca 0xdc4ed80290b42 0xe05e800283b3 0x4545358153037d) (w 0x77208ac0d7038e 0x2e4c46941538aa2 0x283400b81830fa6 0x1ad435c88f1003e)))) (q (q (q (w 0x7fc01080e7069e 0xa439b85a103b6 0x3fc1f9802313aa 0x7740a989dd006e) (w 0x5e01b81d913b6 0x1cdc00b8c7d12e5 0x276c0a989dd0052 0x177c4c44017806e)) (q (w 0xdc0a989dd002e 0x1804366803c802f 0xa4398869c803f 0xf600f87788043) (w 0x3344270858d0336 0xfe443e8a471c52 0x33d44388a2d1066 0x284c0f5887b0fba))) (q (q (w 0x1bbc36686df10e6 0x7c2c24153802e 0x54c0b481e50696 0x7ac419887b16e6) (w 0xfcc37788731426 0x1b7c4388a2d14de 0x63a00fc0170d9a 0x1e820b4c0a91a52)) (q (w 0x33ec0a98cd1000a 0x21ec3ee818b1d2e 0x284c0f58871145a 0x1bbc36686df10e6) (w 0xf454a4005802e 0xa743578309049e 0x205430c85930b1a 0x3441c890590e8a))))) (q (q (q (q (w 0x20cc43d8b73068a 0x1b3436f88731426 0xfba01ec6ef002e 0x1cf40d78171008e) (w 0x27120a9c2e702fa 0xce1a280290066 0xc46784f71b9d 0x7c43d88ed0fba)) (q (w 0x5c36680290dbe 0x26141f989bd132e 0x60e0a28012803f 0x7c300860f1376) (w 0x7e01980170052 0x69c019c0ed0185 0x444dd817d0cd6 0x23b401e86010c1e))) (q (q (w 0x1cf400b851d010a 0x168400f841b02ae 0x72464240118052 0x1a6c06e86270cae) (w 0xc6c15d83971b52 0x147439883f91d2e 0x20cc43d87dd0052 0x1b7c4388a2d10e6)) (q (w 0xf5a00fc18d0d9a 0x101c0ea803d838a 0x7e0ca801f11da 0x55e014873101b5) (w 0x1c64036856310d1 0xeac01e864514a2 0xaec1cb88b10042 0xfe474b831b1e6a)))) (q (q (q (w 0x1f74014851d0e62 0x1b3436f815710f6 0xeac0644021938a 0x8447687310c96) (w 0xa44e2896f003e 0x384c2278718803f 0x6540c682150866 0x7c300860f16ea)) (q (w 0x1cc44b780d70a3a 0x4400b8029138a 0x8604e8028803f 0xf9c0a281d501c1) (w 0x841d78a27038e 0x6406b86cd031a 0xa2010c8ed12de 0x26f400288ed0006))) (q (q (w 0x3b4a04ec011003e 0x514820800d00c6 0x397c45881a902f6 0x1f74010809d119e) (w 0x1b7c002887b11da 0x444de80170d9a 0xa428e8985003e 0x366178012800b)) (q (w 0x4c00680bf01f5 0x63436d821506b6 0x14300860f1376 0x25bc06b80170052) (w 0x261400f87030022 0xa4008896f014a 0x7c403940059382 0x264a008c119001b)))))) (q (q (q (q (q (w 0x61c4e140138246 0xa42d081b50e62 0xa741bd401f800a 0x295c2b9856d0c6a) (w 0x865ae80651a3a 0x82032c09b0811 0x1bbc1d78ff31652 0x100407b81850da2)) (q (w 0x140d089c28043 0x1594458409d8052 0x62c04e8d4f059e 0x140dc89c30052) (w 0x15420c409d8802 0x54c0ad804701de 0x261404781af02e2 0x1cdc4b780a1013a))) (q (q (w 0x23b401480051386 0x1560d08028808f 0x270c0aa802b008d 0x1eda015c029000a) (w 0x5c00f88ed0042 0x5544b789bd132e 0x233c01480051386 0x64c0ce40478056)) (q (w 0x261204ec0290b42 0x11c02a809d0332 0x5c00f802b119e 0x25bc0dc89bd132e) (w 0xa400289c302aa 0x7e2a880059382 0x3d1c0d9828d082d 0x36a434d800900de)))) (q (q (q (w 0xeac01e8dc71512 0x4fc06d82df0a3a 0x75a015c17d0e62 0x2f416b81630156) (w 0x236c3ce81270f5e 0xb41498397075a 0x419401080e71652 0x23e41538591191a)) (q (w 0x3fc4d789ed002e 0x11e37783f3000a 0x2e5c5ae81ab14ad 0x236c06983af1652) (w 0xfcc4d789ed000a 0x15600b86d10dde 0x2764f281830051 0x1541d786651a39))) (q (q (w 0x3fc014800311b6 0x11c04e86ef000a 0xa401589f9008f 0x6344be817d1326) (w 0x83c098402b803e 0x1cc4090813f007a 0x28679d81d0813b 0xa42d0809d0369)) (q (w 0x7c0158047013b 0x1fc05e88da808f 0x14e2052c397075e 0x1bc00a40bf838a) (w 0x2fe05f80158426 0x38407a813b023d 0x3260e380c3038a 0x3cec09986b9017d))))) (q (q (q (q (w 0x71c052906511f2 0x274023897d01ae 0x11e002801f0056 0x1a7432a8add14a1) (w 0x2fe01b80290a3a 0x274381834502d2 0xa40d182e70e7a 0x2fc05480c281df)) (q (w 0xa40d1873d032e 0x264c077897d05ce 0xac04e8703008e 0x418c782402b803e) (w 0x1f9c3a681d30466 0x7c2023c7a70f4a 0x59400080ad050a 0x442000c037017a))) (q (q (w 0x244751409d8136 0x2a240b58f470366 0x14741d5803d1b8e 0x1cc409f812101b6) (w 0x47c4ec80e08153 0x49c564852313ca 0xaec45d88db03fe 0x31a401080e7005a)) (q (w 0xa9c0868591191a 0x26bc4f6801711f2 0x27e437783f301fe 0x106c01582fd0152) (w 0x7c014800512fa 0x15415e8094805b 0xb400183f301a6 0x106c17e80a913f2)))) (q (q (q (w 0x25f407f802b0052 0x2016c005003e 0x31c44c940558d8e 0x256014801f005a) (w 0x1104008c0d90021 0xdc1f482ef087a 0x14e406a813c8153 0x167c44d85310ee2)) (q (w 0x1a6c32b84f30e52 0x1cf407f8a510152 0x16441bb89f90dde 0xac4be8401000a) (w 0x2540d888bb0a3a 0xb44c9802911f2 0xb44c9846d003e 0x2016c029003e))) (q (q (w 0x31a41cb88bb035a 0xa401d89f920ca 0x24403180988077 0x51400481b305ca) (w 0xf42de813f0242 0x24628e87310756 0x2444fc83af20c9 0x23e4014803b11b6)) (q (w 0x13c03e403b9326 0x195c34d404f806e 0x4f43b38a2d0e52 0x5ac054804f01aa) (w 0x1bbc04d80f90b22 0x6c445d837713f2 0x35c01d873d01e2 0x7c47c802d0056))))))) (q (q (q (q (q (q (w 0x1f601480050a3a 0x18cc2f48457081d 0x119415c8ce70cae 0x17c568853700a2) (w 0x33641ac82791066 0x170430187690ece 0x3b44f2813d0432 0x13c2248f8901aa)) (q (w 0x5140b580a901c2 0x26c07c80d713da 0xf9c1fe86d101e2 0xddc4fc801700fa) (w 0x1cf407881b11176 0x35c01d806511b6 0x23e4014802d0056 0x371a01dc01f000a))) (q (q (w 0x492028c3ab1e8e 0x1a416780b10296 0x6a43fe88bb0a06 0x16d43d1876b0ec2) (w 0x151c31987d70fb2 0x10942bf858f0b12 0x168452b8b5d161a 0x144d789ed0052)) (q (w 0xebc00b86d10dde 0x135c27180ae80bf 0x15cc2528e610e42 0x284c3b0870b0ada) (w 0x1f4c3ea87d9145a 0x1bbc03482cf1cbe 0x162032c7a7075e 0x299424a81c50d72)))) (q (q (q (w 0x4dc0318a8308d2 0x19445d80d7028a 0x17c1f383f707da 0x27e437786d1058a) (w 0x147400188db00a2 0x27b40158005002e 0x2744c98019135e 0xb400f80290076)) (q (w 0xae01481a1003f 0x226c46a8c650441 0xb61f98ec51b56 0x318c8328fa111cd) (w 0x2d643778657005a 0x1d453281df0112 0x147437186b50d72 0x8c0028017180e))) (q (q (w 0xa400f802b0e6e 0x30b4023402d806e 0xffc1fd86b11cc2 0xd3c1a681cd0c66) (w 0x2dcc4068f0519ce 0x211442187911062 0x388c2ce805b08ca 0x1bbc3688e210cae)) (q (w 0x180c0ff80ff16b2 0x25a453280890b82 0xd5435c80131316 0x5c28e86e30bbe) (w 0x1cdc36e8023000a 0x7c01680d10056 0xa2009c0370052 0x4e009801f02aa))))) (q (q (q (q (w 0x45479d80150191 0xa7a00ac0d7038e 0x226c5e5401f8026 0xfcc1a7900116e6) (w 0x7fc6a686ed01fe 0x32fc38c853712f6 0x175463e81750182 0x143968f651a0a)) (q (w 0xa400f802313c6 0x2362015c0370026 0x283400187d31bde 0x7fc073834f11ee) (w 0xac044802313c6 0x4c07f801f0052 0x2362016c3f3000a 0x27a44d580210386))) (q (q (w 0xa40158089002e 0x7c01681750026 0x107c1788d1c8043 0x64c1d78b2916ba) (w 0x7c01189e31356 0x4c00b86d10dde 0x161f9800501fe 0x23dc002800311b1)) (q (w 0xa401580890042 0x1fa002c013003e 0x3144bd4017817a 0x1600f8013000a) (w 0x45c1ad81030381 0x1b640b380d70046 0x4c00282a4803f 0x1432c8112800b)))) (q (q (q (w 0xdc4b989d50027 0x4c63283f48043 0x3ca009c00505a2 0x170463b8b5715a6) (w 0x2b4443988330cb2 0x21e442e8871145a 0xf2015c00504ba 0xb341c28e910072)) (q (w 0x3dc3a280670586 0x26f40c58aa110fa 0x21c4516887b16e6 0x270c366860b0dbe) (w 0xdc00289b90036 0x64c5b780ba805b 0xf4001811d012e 0xb447681a90a3e))) (q (q (w 0x22c443d80770fba 0x1b343058acd0dbe 0x14014801b1386 0xb601b83f31372) (w 0x22c427b81ad0b6d 0x38a456688750afe 0xa44e1873f0c16 0x1c0c1f9841b0cee)) (q (w 0x1401686290da2 0xe2a01dc0371372 0x72c166839d09a6 0x40643108e9b0502) (w 0x26ec32c85ff0b82 0x1bbc314803b0046 0x26f44dc8005005a 0x32016c03707e6)))))) (q (q (q (q (q (w 0x255443180831916 0x147c0318fdf01c2 0x6a400286770272 0x2d2006c0370052) (w 0x2c8c6678eed0ab2 0x344e286291c52 0x2a141cb8193119e 0x1f74509885d19be)) (q (w 0x23b443d887310f2 0x3a5c36f82fd1162 0x6e401186cd159a 0xb4430682411376) (w 0x16844b783f3005a 0x265c002841b0052 0x3601b89bd1372 0x1fc433804b0499))) (q (q (w 0x289c21483970576 0x384c1af83e7080e 0xac4dd86db042a 0x182c36f887b0fba) (w 0x27144e181950d9a 0x26f44dc80050036 0x63400c80d7068a 0x13da015c037001a)) (q (w 0x182c43a8397002e 0x340c680d70836 0x1401586290da2 0x10ea00bc0371372) (w 0x2d7474d839d075a 0x30ec0fb835b07ce 0x19642ff85c10c42 0x5c4e181b90db2)))) (q (q (q (w 0xac37786d10c52 0x26f44dc8005031a 0x3400c80d7068a 0x1fb46864017806e) (w 0x296c5ab84d31d3e 0x26f432c85c11a16 0x21c456888731066 0x1f74214887910ba)) (q (w 0x1b3430686df10f6 0xb444dc801b1386 0x3400c8005002e 0x24a401e402b806e) (w 0x3a5c476802b1376 0x21ec3ee842907ce 0x64366860d0dbe 0x14168801b1386))) (q (q (w 0x5c4dc800d01ae 0x694000401b806e 0x21b4476839709ee 0x35c20d80291d2e) (w 0x1b4400680190c1a 0x1400b82d11372 0x3aa015c0370036 0x6e40218265072e)) (q (w 0xb4400d802b1386 0x144dc800d002e 0xa403d800d806e 0x1d1c3c180ca802f) (w 0x15cc40b8e248037 0x2b446678c4d10ae 0x53c2588bf31aae 0x410c0ff8229181e))))) (q (q (q (q (w 0x18a436886ef0cb2 0x30a015c0050c1a 0x1d2016c17d06fe 0x6000803b8d8e) (w 0x26ec46781af005a 0xe5c32b8659168e 0x182c43a82950dbe 0x26144de89970052)) (q (w 0x26e431486d1001a 0xb601b8017000a 0x6e4170802b0145 0x26f44c2802d1386) (w 0xa400b89971372 0x6a006c037001a 0x197c7394017804a 0x3200dc00d000a))) (q (q (w 0x4d4087402d8aa2 0x26c06b811900e6 0xec0c44043806e 0x26840a48ff08077) (w 0x82023c00d000a 0x8c4ea80050c0e 0x8601b802d13ba 0x1d415d8bc911a5)) (q (w 0x1ba403b86b9049a 0x404c1a788b503ee 0x226c3ee8b7301fe 0x5d47b280891d52) (w 0x8c1f989d50042 0x1401489dd12e6 0x8601b802d001a 0x226c049878118a5)))) (q (q (q (w 0x4342c88fef00ba 0x25f4006800511f2 0x147c42f4051805a 0x404c15d88bb012e) (w 0x405c2a287d31576 0xfcc016800d0052 0x11e402880050cb2 0x6dc50d85e703ee)) (q (w 0xfcc01086590b82 0x19dc0a180d301fe 0x344be803d000a 0x6f2028c037005a) (w 0x2aa427483811c0a 0x19dc244837f0936 0x1660378009000a 0x1464f2810500a1))) (q (q (w 0x5d401e806f00b2 0xdfa02cc005005a 0x19dc10b8489007e 0x14401fc06f000a) (w 0x1647b2803d00de 0x14601680050052 0x17443fe8025000d 0x20cc28281010b56)) (q (w 0x224c16a8be116e6 0x3b1474d81cb1136 0x1bbc01485a107e6 0x196423086290da2) (w 0x1480c847f0b82 0x1046464007801a 0xb400686770052 0x23e2012c0bd000a)))))))) (q (q (q (q (q (q (q (w 0xb401480250006 0x34c1d78b5c804b 0x25f41f9802511b6 0x1b443778175004b) (w 0xb402881b50c52 0x8400280290b42 0x1b4437780248083 0xb402881b50c52)) (q (w 0x8400280290b42 0x31940c980b2804b 0x17fc003405991aa 0x341f980ff00b2) (w 0x168401681b50c52 0xa02003c0050052 0x29ec13290190a6a 0x1c631897712ea))) (q (q (w 0x10401280230386 0xa42d08051036a 0x344016800d000a 0x8e417e40078042) (w 0x9601480050cee 0x1abc18481cf1c9d 0x36cc00d85891a02 0x2e1c41987951c6a)) (q (w 0x1f5c0fc8a0d145a 0x2a145df87d30faa 0x25f406983f301fe 0x947b2816113da) (w 0x106c068802d001a 0xb44010860d0052 0x15200dc005000e 0x23cc03a8397034a)))) (q (q (q (w 0x1834120801307ea 0xb40da800505a2 0x4e01480230b42 0x12c412183cf0a75) (w 0x1884053822904ca 0x25dc4ba86590b82 0x1bbc06880230026 0x323401086290da2)) (q (w 0x1684016801b036a 0x1c006800505a2 0xc46d40138052 0x23e41fa83af0007) (w 0x6d4646801312fa 0x8400382d10036 0x3400280290b42 0x5d47b24007805a))) (q (q (w 0xa42d081b500d6 0x5c5fd4013805a 0x5e0028659014e 0x224c5f0869502e5) (w 0x111c1f38ea90396 0xedc52480170576 0x16841cb80470746 0x5f44f680d10052)) (q (w 0x118431486d11326 0x17fc12585c1001a 0x4c377800513ba 0xdc016897d000e) (w 0x2b442a587fa8037 0x29ec4408887068e 0x8666482810516 0x19642ff85c10036))))) (q (q (q (q (w 0x25f4377800d000a 0x4c01689dd0da2 0x30a00dc037000e 0x6c4f28397007e) (w 0x264c0be803b11b6 0x91a020c02d000e 0x10fc10881c502ba 0x18401f80c301da)) (q (w 0x28b45fa8a4911f2 0x27940208cc91102 0x168401d88db0036 0x277400980050052) (w 0x264c0be800d12fa 0x6e01b8007005a 0x142c880470515 0x165c1ee403b801a))) (q (q (w 0x15c029820f02b2 0x1bc35c824d14ca 0x5d400286770dd2 0x3e72020c0290036) (w 0x30c020812f0576 0x262431486d10cb2 0x1ba40038013000a 0x10601b801b02ea)) (q (w 0x196437780210019 0x170400285ff0da2 0x9342d88ee08043 0x1040ba806f0dd6) (w 0xedc06180170576 0x23a401083970746 0x17fc464824b0076 0x263436886290386)))) (q (q (q (w 0x1400986ef1312 0x1c00d802902ea 0x6c01482e1006e 0x3434480048027) (w 0x4c170898a802f 0xa400d8023000e 0x4c17089688027 0x4e00d80070052)) (q (w 0x1ac03c80251ec9 0xb401485a1036a 0x200dc013000e 0x175a000c171035e) (w 0x8628f809700da 0x379c04f8dfd00c5 0x2a0c7a3850d1f1e 0x147c8208021038a))) (q (q (w 0xa401680050cee 0x21840a6801c804b 0x760028687183e 0xa40168469010d) (w 0x96c327808a8077 0x5dc0bf81411e8e 0xec24a80490096 0xa438186772082)) (q (w 0x240078005005a 0xf8c42c4041806e 0x18a43688687003a 0x1224020401d800a) (w 0x71454180868083 0x7427c8041008f 0x22ec0c8806905a6 0x18421a8443004a)))))) (q (q (q (q (q (w 0x5c47c80051932 0x2774014800111b6 0x382028c037005a 0xf0c05b815100e2) (w 0x8401281c50862 0xaec16988bb0043 0xa4030802d000a 0x22442fe8a64804b)) (q (w 0x12c32b81791e8e 0x12545a1888f0092 0x1041c7803b07ce 0xb44ee800f0912) (w 0xa482080051932 0x7427c8047006e 0x326445d819100d2 0x236c00b88f9000a))) (q (q (w 0xdc014802d13ba 0xa40108060801f 0x320421f8010803b 0x3c055801d05da) (w 0x23e40308051004a 0x446d80171492 0xac4f289930b42 0x2774014801313da)) (q (w 0xb4003801b01a2 0xac4c5400f806e 0x1c0688989131a 0x3c011801b0026) (w 0x33c4784011806e 0xdc006800513aa 0x235c01588d4803b 0x21400e800101a2)))) (q (q (q (w 0x8c01480110e76 0x6009801b001e 0x5c47a802b11e5 0x344042801d0002) (w 0x1cec011801b0026 0x6014800f0022 0x25d405c80cd0451 0x25cc011808f0e76)) (q (w 0x4c000897d12d2 0x1401485a1000e 0x601b802d001a 0xa6c31190230405) (w 0x5b40b7812d0256 0x225c23d878110ba 0x3fbc5ec82a31136 0x144f281050cb2))) (q (q (w 0x27744d789ed068a 0x16440b088db0032 0x23e407c806b07f2 0x63406b81c70142) (w 0xa42d081b50002 0x1e01b800d005a 0x40c6803f0079 0x11a40174007800e)) (q (w 0x17547e880310a1a 0xdc01480050cee 0xaa45518bd2801f 0x20cc51680d50182) (w 0x215c29c84650ee2 0xe045d4886110b2 0x13e428980310aaa 0xa40008019001a))))) (q (q (q (q (w 0x3ff2008c0050cb2 0x20401e85b51c62 0x26bc4ee89e5056a 0x400280071932) (w 0xdc016802900d6 0x147c80580108027 0xad40408e1b0026 0x32644d789dd13ca)) (q (w 0x1ac0008005000e 0xb401485a1036a 0x15141954011806e 0x340538bed0d3e) (w 0x1704002865905a2 0x3fd410c82688027 0x30438d828f0dfa 0x8641b14017818e))) (q (q (w 0x14e438d86b901fa 0x406b8017144a 0xf9c1ca4017807a 0x340098627002e) (w 0x1416880010032 0x3ff4234808d08ca 0x440d485b10492 0x42400480350286)) (q (w 0xad4040800f007a 0x32644d789dd13ca 0x19dc003806b0002 0x168401681b5000a) (w 0x3b42007c0370052 0x215c03487711546 0x147c2aa88bb10c2 0x42432c801909f2)))) (q (q (q (w 0x27744f282b50102 0x1ac0028c99135e 0x35c007804f01aa 0x3401e80090002) (w 0xdc0038029005a 0xd645e68ee08013 0x1f4c2a28ea08023 0x441f38abb0852)) (q (w 0x204084800f0012 0x26bc4f28659056a 0xb44000801913ba 0x140038c9900d6) (w 0xa4016800d007a 0x10b42a64009806e 0x5b45038d010252 0x1dec5058a2d0f2a))) (q (q (w 0x6ec32f87d30fae 0x16441fc80f91632 0xb440008019001a 0x2a8c022400f800a) (w 0x2b479880d51d9e 0x3af438d81c90c4e 0x1e543b5885d18e6 0x1f5c3ec8b11145a)) (q (w 0x10a413580690fa6 0xf9c20388bb01fa 0x4244948c431f16 0x87c244800f0102) (w 0x236c01c80090bc6 0xd1433b8143007a 0x644ee89ed01ae 0x342d081b50002))))))) (q (q (q (q (q (w 0xa4016806b05a2 0xdc00280071932 0xb1c00a88f8800f 0x34002841b014a) (w 0x1c381802d13ba 0xdc000818d01ae 0x224c74180dc8013 0x41458bd3072e)) (q (w 0x1c31486d10dde 0xdc01689dd000a 0xfc00580c2801f 0x2e000818d0db6) (w 0x3cec0ea81bf0065 0x3c2c888f9081a 0x244c9800b13ca 0x35c0e3802d001a))) (q (q (w 0x10a004c001031a 0x1e7c1d789931492 0x333c47c83970236 0x12c42c485911992) (w 0x196411484610b82 0x400680290b42 0x18a436889af13da 0x326401689dd000e)) (q (w 0x2e01b80050012 0x1c006804d0009 0x51c453400f8012 0x226c449878117ca) (w 0x7247c483e718d6 0x236c076810b0382 0x264c04d815f07c2 0x35c2c880f9001e)))) (q (q (q (w 0x1464c89dd0c52 0x3400380010012 0xdc016800b13ca 0x9cc5258cc8801f) (w 0x1c01689dd075e 0x1e01b8009000a 0x26c1f080ed0085 0xa42d089931492)) (q (w 0x2794004800101ae 0xb400788f90016 0x2400380028013 0xa4016800f11f2) (w 0x16846bc81b48007 0x1b640b3802d0052 0xa003c0010006 0x392004c001004e))) (q (q (w 0x324407487d7163e 0x38407583971862 0x88c5f988f1020e 0x38c08b835b03ee) (w 0x35c3038ae507ce 0xc36c81670046 0xb4453b841b0e06 0x1c0068009000a)) (q (w 0x2e01b80010032 0x7c63283e716b9 0x1bbc38181670386 0x400c841b0012) (w 0x2c4ea86290da2 0x1c00280030046 0x10e4001400b806e 0x67c0c0400d8002))))) (q (q (w 0x37c075807f0392 0x19642588cc9072e 0xc0b380d70cee 0x18a436880090002) (w 0x14005800d1312 0x344c58037000e 0x180230016 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  intro h12 h28 h44 h59 h63 h64 h76 h100 h106 h107 h110 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,(R u63 Z1572 63),Z2649⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,(R u85 Z1106 85),(R Z1787 u36 36),(R Z2881 u64 64)⟩,⟨⟨Z528,Z3983,Z528,Z528⟩,Z1235,Z2031,(R Z3155 u127 127)⟩,⟨⟨Z776,Z4065,Z776,Z776⟩,Z1447,(R u63 Z2385 63),Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,Z983,(R Z1627 u28 28),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z343,Z3898,Z343,Z343⟩,(R u21 Z1144 21),(R u37 Z1875 37),(R u57 Z2916 57)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4004,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,Z1305,(R u100 Z2056 100),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z805,Z4088,Z805,Z805⟩,Z1507,Z2435,Z3521⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3789,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1029,Z1649,Z2792⟩,⟨⟨(R u1 Z408 1),Z3942,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1190,(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨⟨(R Z669 u69 69),Z4026,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1339 u122 122),(R u44 Z2171 44),(R Z3314 u127 127)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4129 u107 107),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1529,(R u57 Z2490 57),Z3574⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3832,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1066 85),(R u101 (R u65 Z1703 65) 101),(R u63 Z2815 63)⟩,⟨⟨Z491,Z3962,Z491,Z491⟩,Z1216,(R u37 Z1972 37),Z3085⟩,⟨⟨(R Z721 u110 110),Z4045,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1392,(R u101 Z2313 101),Z3395⟩,⟨⟨Z922,Z4149,Z922,Z922⟩,Z1549,(R (R Z2593 u116 116) u122 122),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,Z959,Z1582,Z2656⟩,⟨⟨Z293,Z3877,Z293,Z293⟩,(R u85 Z1110 85),(R u100 Z1801 100),Z2887⟩,⟨⟨Z555,Z3987,Z555,Z555⟩,(R u57 Z1248 57),(R u100 Z2042 100),(R Z3180 u64 64)⟩,⟨⟨(R u12 Z782 12),Z4071,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u85 Z1475 85),(R u63 Z2394 63),Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,Z990,(R (R Z1631 u28 28) u64 64),Z2764⟩,⟨⟨(R Z348 u69 69),Z3902,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨Z619,Z4010,Z619,Z619⟩,(R Z1312 u28 28),(R u57 Z2076 57),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z812,Z4092,Z812,Z812⟩,Z1513,(R u44 Z2448 44),Z3528⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1038 u116 116),Z1654,Z2797⟩,⟨⟨(R u65 Z437 65),Z3946,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1195,(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z687,Z4030,Z687,Z687⟩,(R (R Z1363 u28 28) u59 59),(R u44 Z2179 44),Z3321⟩,⟨⟨Z883,Z4134,Z883,Z883⟩,Z1536,Z2541,Z3579⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3839,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 (R Z1075 u69 69) 85),(R u106 (R u100 Z1749 100) 106),Z2838⟩,⟨⟨(R u106 Z503 106),Z3966,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1220,(R u101 Z1987 101),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨Z731,Z4050,Z731,Z731⟩,Z1424,(R Z2325 u110 110),Z3433⟩,⟨⟨Z926,Z4154,Z926,Z926⟩,Z1554,(R Z2616 u59 59),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3727,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z1591,Z2665⟩,⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u100 Z1848 100),Z2899⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z3992,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,(R u121 Z1268 121),Z2046,Z3188⟩,⟨⟨(R u12 Z788 12),Z4075,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u85 Z1490 85),(R u63 Z2401 63),Z3508⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1011 u28 28),Z1636,Z2768⟩,⟨⟨Z379,(R Z3908 u107 107),Z379,Z379⟩,(R u85 Z1168 85),(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨⟨(R Z643 u5 5),Z4014,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1320,(R u121 (R u106 Z2096 106) 121),Z3304⟩,⟨⟨Z823,Z4098,Z823,Z823⟩,Z1517,Z2481,Z3557⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1044 21),Z1658,Z2802⟩,⟨⟨(R u65 Z450 65),Z3952,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1200,Z1958,(R u57 Z2951 57)⟩,⟨⟨Z694,Z4035,Z694,Z694⟩,(R Z1367 u59 59),(R u44 (R u12 Z2233 12) 44),Z3327⟩,⟨⟨Z898,Z4138,Z898,Z898⟩,Z1540,Z2563,Z3611⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,(R u21 Z1080 21),(R u106 (R u100 Z1753 100) 106),(R Z2853 u127 127)⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,Z1224,(R u101 Z1997 101),(R u57 Z3111 57)⟩,⟨⟨Z754,Z4056,Z754,Z754⟩,Z1431,Z2345,Z3439⟩,⟨⟨Z932,Z4158,Z932,Z932⟩,Z1559,Z2636,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3743,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z979,(R Z1605 u127 127),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z332,Z3885,Z332,Z332⟩,(R u21 Z1140 21),(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z2908 u116 116)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4000,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R u121 Z1280 121),Z2051,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z793,(R Z4084 u107 107),Z793,Z793⟩,Z1501,Z2417,Z3514⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,Z1017,Z1643,Z2777⟩,⟨⟨Z403,Z3914,Z403,Z403⟩,Z1180,(R u37 Z1907 37),(R u121 Z2937 121)⟩,⟨⟨Z648,Z4020,Z648,Z648⟩,Z1331,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3308⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4125 u107 107),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1521,(R Z2485 u110 110),Z3568⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1061 85),(R u37 (R u1 Z1677 1) 37),(R u63 Z2811 63)⟩,⟨⟨(R u12 Z462 12),Z3957,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1206,(R u37 Z1962 37),(R u121 Z3029 121)⟩,⟨⟨Z709,Z4041,Z709,Z709⟩,Z1388,(R u37 Z2278 37),Z3337⟩,⟨⟨Z904,Z4143,Z904,Z904⟩,Z1544,(R (R Z2588 u116 116) u122 122),Z3617⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3862,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1102,Z1765,Z2860⟩,⟨⟨(R u12 Z519 12),Z3978,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1230,Z2011,(R u57 Z3124 57)⟩,⟨⟨Z772,Z4060,Z772,Z772⟩,(R Z1441 u76 76),(R Z2352 u42 42),Z3456⟩,⟨⟨Z941,Z4165,Z941,Z941⟩,(R u63 Z1563 63),(R Z2644 u116 116),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R u1 Z9 1),(R u1 Z9 1)⟩,Z954,(R u63 Z1573 63),Z2651⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,(R u85 Z1107 85),(R Z1788 u36 36),(R Z2883 u64 64)⟩,⟨⟨Z531,Z3984,Z531,Z531⟩,(R u57 Z1239 57),(R Z2032 u36 36),Z3158⟩,⟨⟨Z777,Z4066,Z777,Z777⟩,(R u21 Z1449 21),(R u63 Z2388 63),Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3753,(R u1 Z44 1),(R u1 Z44 1)⟩,Z985,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z344,Z3899,Z344,Z344⟩,(R u21 Z1145 21),(R u37 Z1879 37),(R u57 Z2917 57)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4007,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R Z1309 u28 28),Z2057,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z806,Z4089,Z806,Z806⟩,Z1510,(R u44 Z2436 44),Z3522⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3791,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,Z1650,Z2793⟩,⟨⟨(R u1 Z415 1),Z3943,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1191,(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨(R Z670 u69 69),Z4027,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1340 u122 122),(R u44 Z2172 44),Z3317⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4130 u107 107),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1530,Z2511,Z3575⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3833,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1068 85),(R u101 (R u65 Z1704 65) 101),(R u63 Z2823 63)⟩,⟨⟨(R u106 Z492 106),Z3963,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1217,(R u37 Z1974 37),(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z722 u110 110),Z4046,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1393,(R u101 Z2316 101),Z3399⟩,⟨⟨Z923,Z4150,Z923,Z923⟩,Z1550,Z2594,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,Z962,Z1584,Z2658⟩,⟨⟨(R Z294 u69 69),Z3878,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1111 85),Z1810,Z2888⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z3988,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,(R u57 Z1251 57),(R u100 Z2043 100),(R Z3181 u64 64)⟩,⟨⟨(R u12 Z783 12),Z4072,(R u12 Z783 12),(R u12 Z783 12)⟩,(R u85 Z1481 85),Z2395,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,Z992,(R (R Z1632 u28 28) u64 64),Z2765⟩,⟨⟨Z353,Z3903,Z353,Z353⟩,(R u85 Z1159 85),(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨Z621,Z4011,Z621,Z621⟩,(R Z1314 u28 28),(R u57 Z2080 57),Z3301⟩,⟨⟨Z813,Z4095,Z813,Z813⟩,Z1514,(R Z2459 u64 64),Z3540⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1039 u116 116),Z1655,Z2799⟩,⟨⟨(R u65 Z440 65),Z3947,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1196,(R u101 Z1938 101),(R u57 Z2947 57)⟩,⟨⟨Z689,Z4031,Z689,Z689⟩,(R (R Z1364 u28 28) u59 59),Z2181,Z3322⟩,⟨⟨Z894,Z4135,Z894,Z894⟩,Z1537,Z2542,Z3598⟩⟩,⟨⟨⟨Z173,Z3840,Z173,Z173⟩,Z1076,(R u100 Z1750 100),Z2839⟩,⟨⟨(R u106 Z504 106),Z3967,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1221,(R u101 Z1988 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z746,Z4051,Z746,Z746⟩,Z1425,Z2332,Z3434⟩,⟨⟨Z927,Z4155,Z927,Z927⟩,Z1556,(R Z2618 u59 59),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,Z1596,(R Z2670 u36 36)⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,(R u21 Z1130 21),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2900⟩,⟨⟨(R u12 Z567 12),(R Z3997 u107 107),(R u12 Z567 12),(R u12 Z567 12)⟩,(R u121 Z1271 121),(R u100 Z2048 100),Z3199⟩,⟨⟨(R u12 Z789 12),Z4076,(R u12 Z789 12),(R u12 Z789 12)⟩,(R u85 Z1493 85),(R u63 Z2402 63),Z3509⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1013 u28 28),Z1637,Z2770⟩,⟨⟨Z400,Z3909,Z400,Z400⟩,(R u85 Z1169 85),(R u101 (R Z1904 u69 69) 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z644 u5 5),Z4017,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1325,(R u121 (R u106 Z2100 106) 121),Z3305⟩,⟨⟨(R Z824 u76 76),Z4099,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1518,(R (R Z2482 u108 108) u110 110),Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1046 21),Z1659,Z2803⟩,⟨⟨Z455,Z3953,Z455,Z455⟩,Z1201,(R u37 Z1959 37),(R u57 Z2953 57)⟩,⟨⟨Z697,Z4036,Z697,Z697⟩,Z1375,(R u44 (R u12 Z2242 12) 44),Z3328⟩,⟨⟨Z899,Z4139,Z899,Z899⟩,Z1541,Z2565,Z3614⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3859,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1081 21),(R u100 Z1754 100),(R Z2856 u127 127)⟩,⟨⟨(R u12 Z515 12),Z3974,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1226,(R u101 Z1998 101),(R u57 Z3112 57)⟩,⟨⟨Z757,Z4057,Z757,Z757⟩,Z1433,Z2349,Z3445⟩,⟨⟨Z933,Z4159,Z933,Z933⟩,(R u63 Z1560 63),(R Z2641 u116 116),Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3746,Z35,Z35⟩,Z980,Z1606,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z333,Z3886,Z333,Z333⟩,(R u21 Z1141 21),(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2910 u116 116)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4001,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,Z1282,Z2052,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u12 Z794 12),Z4085,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1503,(R (R Z2431 u107 107) u127 127),Z3515⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3784,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1020,Z1644,Z2778⟩,⟨⟨Z404,Z3915,Z404,Z404⟩,Z1182,(R u37 Z1908 37),(R u121 Z2938 121)⟩,⟨⟨Z656,Z4021,Z656,Z656⟩,(R Z1336 u122 122),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3309⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4126 u107 107),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1524,(R Z2486 u108 108),Z3569⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u37 (R u1 Z1678 1) 37),Z2812⟩,⟨⟨(R u12 Z470 12),Z3958,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1213,(R u37 Z1969 37),(R u121 Z3040 121)⟩,⟨⟨Z718,Z4042,Z718,Z718⟩,Z1389,(R u37 Z2281 37),Z3339⟩,⟨⟨Z906,Z4144,Z906,Z906⟩,Z1545,(R (R Z2589 u116 116) u122 122),Z3618⟩⟩,⟨⟨⟨Z261,Z3864,Z261,Z261⟩,(R u85 Z1103 85),Z1782,Z2863⟩,⟨⟨(R u12 Z520 12),Z3979,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1231,Z2019,(R u121 Z3137 121)⟩,⟨⟨Z773,Z4061,Z773,Z773⟩,(R Z1443 u76 76),(R Z2354 u42 42),Z3460⟩,⟨Z943,(R u63 Z1566 63),(R Z2645 u116 116),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3706,(R u1 Z16 1),(R u1 Z16 1)⟩,Z956,Z1574,Z2652⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,(R u85 Z1108 85),(R u100 Z1797 100),(R Z2884 u64 64)⟩,⟨⟨Z538,Z3985,Z538,Z538⟩,(R u57 Z1242 57),(R Z2033 u36 36),Z3178⟩,⟨⟨(R u12 Z778 12),(R Z4069 u107 107),(R u12 Z778 12),(R u12 Z778 12)⟩,(R u21 Z1452 21),(R u63 Z2390 63),Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,Z988,(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z345,Z3900,Z345,Z345⟩,Z1154,(R u37 (R Z1888 u5 5) 37),(R u57 Z2918 57)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4008,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R Z1310 u28 28),Z2061,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z807,Z4090,Z807,Z807⟩,Z1511,Z2437,Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3792,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1036,Z1651,Z2794⟩,⟨⟨(R u1 Z423 1),Z3944,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1193,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z671,Z4028,Z671,Z671⟩,Z1341,(R u44 Z2175 44),Z3318⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4131 u107 107),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1532,(R u121 Z2516 121),Z3577⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3835,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1069 85),Z1712,(R u63 Z2824 63)⟩,⟨⟨(R u106 Z495 106),Z3964,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1218,(R u101 Z1985 101),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R Z723 u110 110),Z4047,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1421,(R u101 Z2317 101),Z3428⟩,⟨⟨Z924,Z4151,Z924,Z924⟩,Z1552,Z2604,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,Z1585,Z2660⟩,⟨⟨(R Z295 u69 69),Z3879,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1112 85),(R Z1817 u107 107),Z2893⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z3989,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,Z1256,(R u100 Z2044 100),Z3183⟩,⟨⟨Z785,Z4073,Z785,Z785⟩,(R u85 Z1482 85),(R u63 Z2398 63),Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,Z995,Z1634,Z2766⟩,⟨⟨Z359,Z3904,Z359,Z359⟩,(R u85 Z1166 85),(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨⟨Z622,Z4012,Z622,Z622⟩,Z1317,(R u57 Z2083 57),Z3302⟩,⟨⟨Z818,Z4096,Z818,Z818⟩,Z1515,Z2469,Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1040 u116 116),Z1656,Z2800⟩,⟨⟨(R u65 Z443 65),Z3948,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1197,(R u101 Z1941 101),(R u57 Z2948 57)⟩,⟨⟨Z691,Z4032,Z691,Z691⟩,(R (R Z1365 u28 28) u59 59),(R Z2196 u59 59),Z3325⟩,⟨⟨Z896,Z4136,Z896,Z896⟩,Z1538,Z2554,Z3602⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3841,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1077 21),(R u100 Z1751 100),Z2842⟩,⟨⟨(R u106 Z505 106),(R Z3971 u107 107),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1222,(R u101 Z1995 101),Z3105⟩,⟨⟨Z747,Z4052,Z747,Z747⟩,Z1427,Z2339,Z3436⟩,⟨⟨Z929,Z4156,Z929,Z929⟩,(R u63 Z1557 63),(R Z2619 u59 59),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,(R Z1601 u127 127),Z2700⟩,⟨⟨(R Z323 u5 5),Z3883,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1131 21),(R (R u100 Z1866 100) u108 108),(R Z2906 u116 116)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z3998 u107 107),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R u121 Z1274 121),(R u100 Z2049 100),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u12 Z790 12),Z4077,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1496,Z2404,Z3510⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1014 u28 28),Z1639,Z2771⟩,⟨⟨Z401,Z3910,Z401,Z401⟩,(R u85 Z1170 85),Z1905,(R u121 Z2935 121)⟩,⟨⟨Z645,Z4018,Z645,Z645⟩,Z1326,(R u121 Z2109 121),Z3306⟩,⟨⟨(R Z826 u76 76),Z4100,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1519,(R (R Z2483 u108 108) u110 110),Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R u1 Z1666 1) 37),Z2804⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,Z1202,(R u37 Z1960 37),(R u57 Z2955 57)⟩,⟨⟨Z702,Z4037,Z702,Z702⟩,Z1377,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3331⟩,⟨⟨Z901,Z4141,Z901,Z901⟩,Z1542,Z2567,Z3615⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3860,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1083 21),(R u106 Z1755 106),(R Z2858 u127 127)⟩,⟨⟨(R u12 Z516 12),Z3975,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1227,(R u101 Z1999 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z764,Z4058,Z764,Z764⟩,Z1435,(R Z2350 u42 42),Z3446⟩,⟨⟨Z934,Z4162,Z934,Z934⟩,Z1561,(R Z2642 u116 116),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3747,(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,Z1608,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z334,Z3896,Z334,Z334⟩,(R u21 Z1142 21),(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2911 u116 116)⟩,⟨⟨(R u12 Z576 12),Z4002,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1288,(R u100 Z2054 100),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u12 Z796 12),Z4086,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1504,(R (R Z2433 u107 107) u127 127),Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3786,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1023,Z1646,Z2790⟩,⟨⟨Z405,Z3916,Z405,Z405⟩,Z1187,(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨Z660,(R Z4024 u107 107),Z660,Z660⟩,(R Z1337 u122 122),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3310⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4127 u107 107),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1525,(R (R Z2487 u108 108) u110 110),Z3570⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,(R u85 Z1064 85),(R u101 (R u65 Z1692 65) 101),Z2813⟩,⟨⟨(R u12 Z471 12),Z3959,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1214,(R u37 Z1970 37),Z3052⟩,⟨⟨(R Z719 u110 110),Z4043,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1390,(R u37 Z2287 37),Z3341⟩,⟨⟨Z920,Z4145,Z920,Z920⟩,Z1546,(R (R Z2591 u116 116) u122 122),Z3619⟩⟩,⟨⟨⟨Z262,Z3866,Z262,Z262⟩,(R u85 Z1104 85),Z1783,Z2872⟩,⟨⟨(R u12 Z521 12),Z3981,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1233,Z2025,(R u121 Z3138 121)⟩,⟨⟨Z774,Z4062,Z774,Z774⟩,(R Z1445 u76 76),(R Z2355 u42 42),Z3462⟩,⟨Z944,(R u63 Z1569 63),Z2646,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z957,Z1580,Z2654⟩,⟨⟨Z289,Z3876,Z289,Z289⟩,(R u85 Z1109 85),(R u100 Z1798 100),(R Z2885 u64 64)⟩,⟨⟨Z550,Z3986,Z550,Z550⟩,(R u57 Z1245 57),(R Z2034 u36 36),(R Z3179 u64 64)⟩,⟨⟨Z780,Z4070,Z780,Z780⟩,(R u21 Z1462 21),(R u63 Z2392 63),Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R Z1630 u64 64),Z2753⟩,⟨⟨Z346,Z3901,Z346,Z346⟩,(R u85 Z1156 85),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨Z618,Z4009,Z618,Z618⟩,(R Z1311 u28 28),Z2064,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z811,Z4091,Z811,Z811⟩,Z1512,(R u44 Z2446 44),Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1037 u116 116),Z1653,Z2796⟩,⟨⟨(R u65 Z434 65),Z3945,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1194,(R u101 Z1935 101),(R u121 Z2944 121)⟩,⟨⟨Z681,Z4029,Z681,Z681⟩,Z1352,(R u44 Z2177 44),Z3319⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4133,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1533,Z2537,Z3578⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3837,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1073 85),(R (R Z1734 u36 36) u42 42),Z2829⟩,⟨⟨Z502,Z3965,Z502,Z502⟩,Z1219,(R u101 Z1986 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z724,Z4048,Z724,Z724⟩,Z1422,(R u101 Z2320 101),Z3432⟩,⟨⟨Z925,Z4152,Z925,Z925⟩,Z1553,(R Z2615 u59 59),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,Z1587,Z2662⟩,⟨⟨(R Z296 u69 69),Z3880,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u100 Z1845 100),Z2894⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z3991,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,(R u121 Z1265 121),Z2045,(R Z3184 u64 64)⟩,⟨⟨Z787,Z4074,Z787,Z787⟩,(R u85 Z1487 85),(R u63 Z2399 63),Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1010 u28 28),Z1635,Z2767⟩,⟨⟨Z378,Z3905,Z378,Z378⟩,(R u85 Z1167 85),(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨⟨(R Z639 u5 5),Z4013,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1319,(R Z2086 u42 42),Z3303⟩,⟨⟨Z819,Z4097,Z819,Z819⟩,Z1516,Z2471,Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1041 u116 116),Z1657,Z2801⟩,⟨⟨(R u65 Z447 65),(R Z3951 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1199,(R Z1957 u110 110),(R u57 Z2950 57)⟩,⟨⟨Z692,Z4034,Z692,Z692⟩,(R (R Z1366 u28 28) u59 59),(R u44 (R u12 Z2230 12) 44),Z3326⟩,⟨⟨Z897,Z4137,Z897,Z897⟩,Z1539,Z2562,Z3608⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3854,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1078 21),(R u106 (R u100 Z1752 100) 106),Z2851⟩,⟨⟨(R Z506 u76 76),Z3972,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1223,(R u101 Z1996 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z749,(R Z4055 u107 107),Z749,Z749⟩,Z1429,Z2343,Z3437⟩,⟨⟨Z930,Z4157,Z930,Z930⟩,Z1558,(R Z2620 u59 59),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3742,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R Z1603 u127 127),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z331,Z3884,Z331,Z331⟩,(R u21 Z1133 21),(R (R u100 Z1867 100) u116 116),(R Z2907 u116 116)⟩,⟨⟨(R u12 Z570 12),Z3999,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u121 Z1277 121),(R u100 Z2050 100),(R Z3206 u122 122)⟩,⟨⟨Z791,(R Z4083 u107 107),Z791,Z791⟩,Z1500,Z2412,Z3512⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1015 u28 28),Z1641,Z2776⟩,⟨⟨Z402,Z3911,Z402,Z402⟩,(R u85 Z1171 85),(R u37 Z1906 37),(R u121 Z2936 121)⟩,⟨⟨Z647,Z4019,Z647,Z647⟩,Z1328,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3307⟩,⟨⟨(R Z829 u76 76),(R Z4124 u107 107),(R Z829 u76 76),(R Z829 u76 76)⟩,Z1520,(R (R Z2484 u108 108) u110 110),Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u37 (R u1 Z1672 1) 37),Z2806⟩,⟨⟨(R u12 Z460 12),Z3955,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1205,(R u37 Z1961 37),(R u121 Z3027 121)⟩,⟨⟨Z705,(R Z4040 u107 107),Z705,Z705⟩,Z1385,Z2276,Z3333⟩,⟨⟨Z903,Z4142,Z903,Z903⟩,Z1543,Z2586,Z3616⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3861,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1085 21),(R u106 Z1758 106),Z2859⟩,⟨⟨(R u12 Z518 12),Z3977,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1229,(R u101 Z2000 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z771,Z4059,Z771,Z771⟩,Z1438,(R Z2351 u42 42),Z3447⟩,⟨⟨Z936,Z4163,Z936,Z936⟩,(R u63 Z1562 63),(R Z2643 u116 116),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3749,(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,Z1609,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z335,Z3897,Z335,Z335⟩,(R u21 Z1143 21),(R u37 Z1873 37),(R u57 Z2915 57)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4003,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1293,(R u100 Z2055 100),(R u63 Z3231 63)⟩,⟨⟨Z797,Z4087,Z797,Z797⟩,Z1506,(R (R Z2434 u107 107) u127 127),Z3519⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3787,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1026,Z1647,Z2791⟩,⟨⟨Z406,Z3940,Z406,Z406⟩,Z1189,(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨(R Z665 u69 69),Z4025,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1338 u122 122),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R Z3312 u127 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4128 u107 107),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1527,Z2488,Z3572⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,(R u85 Z1065 85),(R u101 (R u65 Z1698 65) 101),(R u63 Z2814 63)⟩,⟨⟨(R u12 Z473 12),Z3961,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1215,(R u37 Z1971 37),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨(R Z720 u110 110),Z4044,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1391,Z2299,Z3388⟩,⟨⟨Z921,Z4146,Z921,Z921⟩,Z1547,(R Z2592 u122 122),Z3620⟩⟩,⟨⟨⟨Z284,Z3868,Z284,Z284⟩,(R u85 Z1105 85),Z1785,(R Z2880 u64 64)⟩,⟨⟨(R u12 Z522 12),Z3982,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1234,Z2027,(R u121 Z3150 121)⟩,⟨⟨Z775,Z4063,Z775,Z775⟩,(R Z1446 u76 76),Z2382,Z3465⟩,⟨Z945,(R u63 Z1571 63),Z2648,Z3694⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
