import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416622121) (lf 712789) (lf 3326235)) (node (lf 7674638247921714299016) (lf 35738221977645) (lf 139103053652125) (lf 123155772080156)) (node (lf 423372451980984334) (lf 141300197744817) (lf 1892455) (lf 2080894)) (node (lf 1035927981531652230) (lf 1044945627757707400) (lf 16980549861) (lf 1035927981531652230))) (node (node (lf 13221798021) (lf 797232803100295312) (lf 6376054855) (lf 3178801)) (node (lf 10182981046450943836164) (lf 106115557138605) (lf 69825364451415) (lf 123157516910646)) (node (lf 123708011454621) (lf 46734143692805) (lf 7047274597) (lf 123708011454621)) (node (lf 792726454291169416) (lf 14027432133) (lf 17114816699) (lf 792726454291169416))) (node (node (lf 22541129293831) (lf 1098981675319574692) (lf 1126021967399051418) (lf 3227987)) (node (lf 10805764233) (lf 35738356211759) (lf 1144036915530088654) (lf 117661166649416)) (node (lf 95119098552453) (lf 1026932878649892996) (lf 128108407095464) (lf 95119098552453)) (node (lf 7315234853) (lf 7449731143) (lf 9335178535360133824700) (lf 7315234853))) (node (node (lf 86321394720901) (lf 9076653868811560468630) (lf 105181121517887267174711324) (lf 109960827043856)) (node (lf 51129505521685) (lf 140200686117047) (lf 1153045214430625952) (lf 126458199326806)) (node (lf 56628540153895) (lf 118211393151111) (lf 140203773452495) (lf 56628540153895)) (node (lf 4228243495) (lf 53331750412361) (lf 141304359002305) (lf 4228243495)))) (node (node (node (lf 9798992004) (lf 26941055115281) (lf 712723) (lf 3309861)) (node (lf 1204243) (lf 68723839311917) (lf 9298167940976811278492) (lf 138548935098396)) (node (lf 6509830173) (lf 141300197630113) (lf 57181517430822) (lf 6509830173)) (node (lf 26940786663433) (lf 1695949) (lf 16443547829) (lf 26940786663433))) (node (node (lf 4764917767) (lf 12550856883) (lf 135254830145734) (lf 3293509)) (node (lf 3691175943) (lf 139101174472877) (lf 6376054863) (lf 138550679928886)) (node (lf 123708011454609) (lf 11953940565911115702276) (lf 7047274537) (lf 123708011454609)) (node (lf 1044931881915941000) (lf 14832738501) (lf 8389361724) (lf 1044931881915941000))) (node (node (lf 9731907719) (lf 134153036538020) (lf 53332555816989) (lf 3178861)) (node (lf 1228936) (lf 69823350956079) (lf 53332622934096) (lf 1638472)) (node (lf 125905424130181) (lf 47833655336967) (lf 1639370194458083372) (lf 125905424130181)) (node (lf 15906250925) (lf 14027448519) (lf 8523726910) (lf 15906250925))) (node (node (lf 112710479093893) (lf 12819341499) (lf 139103053766869) (lf 125353990062096)) (node (lf 103914654638235) (lf 864796144299327662) (lf 59930162274341) (lf 126458870415456)) (node (lf 10846928735012546469894) (lf 1035945575865442438) (lf 139654017433774) (lf 10846928735012546469894)) (node (lf 7449600047) (lf 12396576851988690042896) (lf 141304291655872) (lf 7449600047)))) (node (node (node (lf 4630585349) (lf 11215908654132681342992) (lf 51132995510293) (lf 3309863)) (node (lf 10403111059) (lf 68723570810909) (lf 69825498701915) (lf 105565196386356)) (node (lf 53328528777233) (lf 9445602264933595480224) (lf 131407143297191) (lf 53328528777233)) (node (lf 468400752277372936) (lf 1679437) (lf 17114783927) (lf 468400752277372936))) (node (node (lf 11208302727) (lf 1482805) (lf 1108007568553853078) (lf 3293511)) (node (lf 12282159251) (lf 139100905971869) (lf 140202833862875) (lf 117660629778496)) (node (lf 29139809902597) (lf 125908377215173) (lf 57731139051561) (lf 29139809902597)) (node (lf 1532077) (lf 14832738445) (lf 141304224719037) (lf 1532077))) (node (node (lf 9731907717) (lf 3691298838) (lf 53332555767837) (lf 3285391)) (node (lf 102814874558611) (lf 8523341883) (lf 53332488618016) (lf 123159530176596)) (node (lf 125906229436549) (lf 12027664488512367419398) (lf 139104127393965) (lf 125906229436549)) (node (lf 12684992653) (lf 14966972615) (lf 141304358756543) (lf 12684992653))) (node (node (lf 1171471) (lf 9224227824150620029082) (lf 139103322218709) (lf 139647641436176)) (node (lf 990895282651873420) (lf 35738289143856) (lf 486445941139210276) (lf 126459138850916)) (node (lf 96218610196615) (lf 468418346611163144) (lf 2007219) (lf 96218610196615)) (node (lf 16040468655) (lf 123709085573265) (lf 3227907) (lf 16040468655)))) (node (node (node (lf 11074084997) (lf 106114751766697) (lf 16376365269) (lf 3244331)) (node (lf 46732801122323) (lf 139101174472891) (lf 6510338135) (lf 105565330604086)) (node (lf 12953329821) (lf 46734412161093) (lf 9076843046387410583718) (lf 12953329821)) (node (lf 97318121824393) (lf 6241755205) (lf 17114833147) (lf 97318121824393))) (node (node (lf 11208417415) (lf 3557064724) (lf 16846135515) (lf 3260747)) (node (lf 14429905047) (lf 1564735) (lf 140202699612375) (lf 1572928)) (node (lf 55528894275589) (lf 117111747289221) (lf 128108608430249) (lf 55528894275589)) (node (lf 3288703013) (lf 5436465223) (lf 9445872513900345131228) (lf 3288703013))) (node (node (lf 11342585993) (lf 1107989974220161190) (lf 68725718556749) (lf 3187075)) (node (lf 119859250954395) (lf 8523341871) (lf 1153045214564942032) (lf 138552693194836)) (node (lf 1368103) (lf 127007486189767) (lf 69826438291535) (lf 1368103)) (node (lf 1433647) (lf 14966972559) (lf 9445881521099197104318) (lf 1433647))) (node (node (lf 113261375774854) (lf 68723839311931) (lf 139103322218653) (lf 105563585773596)) (node (lf 6375612439) (lf 106115691421873) (lf 8707908163813707907236) (lf 1884262)) (node (lf 127004935774343) (lf 114912455614601) (lf 2056419) (lf 127004935774343)) (node (lf 12819226767) (lf 123709085524113) (lf 3350935) (lf 12819226767))))) (node (node (node (node (lf 141838207991812) (lf 26941189333009) (lf 745557) (lf 3178789)) (node (lf 7674638256168252850316) (lf 35738221977629) (lf 9298167940976811344076) (lf 125354795368476)) (node (lf 423372451980951566) (lf 106115557105825) (lf 61029808136231) (lf 139654889193596)) (node (lf 1384489) (lf 1044949476249747592) (lf 16980549845) (lf 1384489))) (node (node (lf 882795696314450053) (lf 12282405043) (lf 6376054807) (lf 3277117)) (node (lf 1237015) (lf 106115557138589) (lf 6376087639) (lf 125356540198966)) (node (lf 12953329809) (lf 55531042086981) (lf 57731273498697) (lf 12953329809)) (node (lf 1044931881915957412) (lf 14832771277) (lf 2072701) (lf 1044931881915957412))) (node (node (lf 40134925950983) (lf 134153036538034) (lf 1810525) (lf 3178845)) (node (lf 10738647176) (lf 4362592311) (lf 1843297) (lf 123158724870216)) (node (lf 125905692598437) (lf 1026937276964839556) (lf 1941613) (lf 125905692598437)) (node (lf 7315365933) (lf 7449862223) (lf 9445872510601273245884) (lf 7315365933))) (node (node (lf 95117487743109) (lf 1531963) (lf 123709890978005) (lf 116557896908816)) (node (lf 51131384602653) (lf 140200686117039) (lf 15504023779) (lf 1753174)) (node (lf 56627600613383) (lf 127008023044231) (lf 140203773452463) (lf 56627600613383)) (node (lf 3154436111) (lf 53331750412305) (lf 141304358772929) (lf 3154436111)))) (node (node (node (lf 1089541) (lf 35737416605713) (lf 1522266157846528018) (lf 3326245)) (node (lf 1543675923) (lf 68723839311901) (lf 9298167940976408625308) (lf 139648446742556)) (node (lf 4362346513) (lf 869299194305052832) (lf 495453140528185382) (lf 4362346513)) (node (lf 468400752277372964) (lf 1794253) (lf 16443416757) (lf 468400752277372964))) (node (node (lf 4765048839) (lf 12282388627) (lf 122060220711062) (lf 3342661)) (node (lf 5838659591) (lf 139101174472861) (lf 8523604055) (lf 139650191573046)) (node (lf 1008911880453062800) (lf 117111747322053) (lf 57731273269289) (lf 1008911880453062800)) (node (lf 483373) (lf 15906480325) (lf 68726725247036) (lf 483373))) (node (node (lf 11342520455) (lf 1499191) (lf 68725718605909) (lf 3309933)) (node (lf 10738647176) (lf 8523358271) (lf 53332622934048) (lf 138551887888456)) (node (lf 99517413499013) (lf 56629748359175) (lf 1639378441399271468) (lf 99517413499013)) (node (lf 12684992677) (lf 14966989007) (lf 8523595838) (lf 12684992677))) (node (node (lf 112711552966797) (lf 12685107355) (lf 121510733455517) (lf 126453501706256)) (node (lf 846764701413228684) (lf 1144019871287689390) (lf 59380608049220) (lf 1835104)) (node (lf 10847144907794660253702) (lf 1646665) (lf 2023669) (lf 10847144907794660253702)) (node (lf 4058562945784431820814) (lf 12396644407632502292496) (lf 141304157438144) (lf 4058562945784431820814)))) (node (node (node (lf 2483200005) (lf 106114751783081) (lf 50583239688212) (lf 3326247)) (node (lf 12013723795) (lf 95509714830349899919622172) (lf 6510338139) (lf 125356405981236)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 9076870068535266394310) (lf 53330676293661)) (node (lf 468400752277356552) (lf 5436448837) (lf 16577781975) (lf 468400752277356552))) (node (node (lf 13355786375) (lf 33538661720085) (lf 1794139) (lf 3162443)) (node (lf 14429642899) (lf 139100905906333) (lf 123710025162959) (lf 123158187999296)) (node (lf 55528894308389) (lf 117111478853765) (lf 7047028777) (lf 55528894308389)) (node (lf 1532079) (lf 15906480269) (lf 141304224653533) (lf 1532079))) (node (node (lf 110510650499205) (lf 34088551759894) (lf 68725987057741) (lf 3309935)) (node (lf 120407060603027) (lf 4228309039) (lf 123710025212065) (lf 125358553464916)) (node (lf 810742502202318980) (lf 12027736546106405347334) (lf 130307430383788) (lf 810742502202318980)) (node (lf 15906349229) (lf 16040714439) (lf 9445881521099734106334) (lf 15906349229))) (node (node (lf 5301739535) (lf 1548349) (lf 123709890928797) (lf 92369446043676)) (node (lf 990895282853224588) (lf 35738289143840) (lf 130307497435301) (lf 1867876)) (node (lf 127005338443943) (lf 468418346611146760) (lf 2056439) (lf 127005338443943)) (node (lf 12819226791) (lf 123709085556937) (lf 3252619) (lf 12819226791)))) (node (node (node (lf 13221568645) (lf 97318390276241) (lf 16376307908) (lf 3260715)) (node (lf 29139004465157) (lf 103916399665309) (lf 69825498701903) (lf 109963377180726)) (node (lf 15100813469) (lf 55530505183301) (lf 9076870068535266164902) (lf 15100813469)) (node (lf 128104447402121) (lf 7315497029) (lf 16980599003) (lf 128104447402121))) (node (node (lf 13355901063) (lf 32988905898004) (lf 14832853147) (lf 3293515)) (node (lf 118209782145171) (lf 35738356244535) (lf 140202699579599) (lf 138551351017536)) (node (lf 10773132750418941878276) (lf 125907840311429) (lf 128108474212521) (lf 10773132750418941878276)) (node (lf 4094042157) (lf 6376005711) (lf 9445872513900345131196) (lf 4094042157))) (node (node (lf 13490069641) (lf 1107989974220161174) (lf 68725718556701) (lf 3219847)) (node (lf 119859250946194) (lf 106115691405495) (lf 1013431976714698912) (lf 139652204838996)) (node (lf 30239724216359) (lf 127008023060679) (lf 69826438291503) (lf 30239724216359)) (node (lf 3288719399) (lf 16040714383) (lf 9445881518900173848766) (lf 3288719399))) (node (node (lf 1187857) (lf 33539064504349) (lf 139103053717709) (lf 109961632350236)) (node (lf 6375858209) (lf 106115691421857) (lf 9003056068993060733092) (lf 138553901154406)) (node (lf 127005875364007) (lf 128106595147913) (lf 2056371) (lf 127005875364007)) (node (lf 16040583343) (lf 1008921229322191048) (lf 3178773) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 35737416622097) (lf 696339) (lf 3195173)) (node (lf 7674638256168252850312) (lf 68723839311925) (lf 8265136760400524181660) (lf 126454307012636)) (node (lf 1318945) (lf 141300197728433) (lf 60480119693382) (lf 1318945)) (node (lf 26940786663461) (lf 1044949476249731208) (lf 16980549813) (lf 26940786663461))) (node (node (lf 1543577607) (lf 12550840499) (lf 51682885550102) (lf 3350935)) (node (lf 3691175955) (lf 139101174472885) (lf 8523604059) (lf 126456051843126)) (node (lf 15100813457) (lf 55531042021381) (lf 57731273498665) (lf 15100813457)) (node (lf 1044928033423917192) (lf 15906513101) (lf 8389492828) (lf 1044928033423917192))) (node (node (lf 40134925950981) (lf 134152566751396) (lf 53332555817045) (lf 3277149)) (node (lf 10738647176) (lf 69823350956087) (lf 53332690051153) (lf 125357748158536)) (node (lf 99517145063557) (lf 1630279) (lf 68726792429645) (lf 99517145063557)) (node (lf 11879686309) (lf 7449731087) (lf 2089087) (lf 11879686309))) (node (node (lf 95118293082253) (lf 4228358203) (lf 139103322218715) (lf 117657408552976)) (node (lf 51131384569877) (lf 140200551866551) (lf 15436906723) (lf 139652339056726)) (node (lf 56628540203047) (lf 963883583378350214) (lf 140203773255855) (lf 56628540203047)) (node (lf 7449468967) (lf 53331750395977) (lf 141304224555201) (lf 7449468967)))) (node (node (node (lf 1409359877) (lf 35737416572945) (lf 1744981) (lf 3211559)) (node (lf 172051) (lf 33538661785629) (lf 1826911) (lf 105564391079976)) (node (lf 6509830161) (lf 1153027620231151792) (lf 131407277777095) (lf 6509830161)) (node (lf 3837138962656239321096) (lf 1794255) (lf 17114783975) (lf 3837138962656239321096))) (node (node (lf 9597689991) (lf 12550824083) (lf 135254830145686) (lf 3211591)) (node (lf 5838921751) (lf 103915996946589) (lf 8523604047) (lf 109964048269376)) (node (lf 1351717) (lf 125907840344261) (lf 7047258185) (lf 1351717)) (node (lf 163831125229612) (lf 13758931085) (lf 68726725247036) (lf 163831125229612))) (node (node (lf 13490004103) (lf 4161200166) (lf 53332555767885) (lf 3342701)) (node (lf 1310856) (lf 4228341815) (lf 436900847076114464) (lf 139651399532616)) (node (lf 125906229502117) (lf 56630687948871) (lf 139104127590605) (lf 125906229502117)) (node (lf 11611185293) (lf 16040730831) (lf 69826371108926) (lf 11611185293))) (node (node (lf 918828891648401540) (lf 16845873339) (lf 139103053766813) (lf 1179664)) (node (lf 990879889489084556) (lf 1144019321196298414) (lf 59380608049188) (lf 138553498501216)) (node (lf 10847144912193109417990) (lf 468418346611163204) (lf 2056437) (lf 10847144912193109417990)) (node (lf 11879702695) (lf 123709085573321) (lf 3162371) (lf 11879702695)))) (node (node (node (lf 4630814725) (lf 97318524493969) (lf 134155184283844) (lf 3162411)) (node (lf 97866870866067) (lf 106115557187765) (lf 53332690001999) (lf 1474612)) (node (lf 53330676293649) (lf 1153027620096835744) (lf 9076870068535266394278) (lf 53330676293649)) (node (lf 92919941079177) (lf 6241787981) (lf 16577781943) (lf 92919941079177))) (node (node (lf 10134610055) (lf 4026966052) (lf 6376104027) (lf 3195211)) (node (lf 12282159239) (lf 9298023808194401697964) (lf 140202833862871) (lf 125357211287616)) (node (lf 55528088969221) (lf 125907571875973) (lf 128108608659657) (lf 55528088969221)) (node (lf 12483674284) (lf 8707854109071898083468) (lf 141304224653501) (lf 12483674284))) (node (node (lf 11342520453) (lf 100617327796375) (lf 53332555702301) (lf 3342703)) (node (lf 102265051635858) (lf 69823216672815) (lf 141302345490593) (lf 126458065109076)) (node (lf 1026915284316102788) (lf 12027736550504854511622) (lf 138554371571884) (lf 1026915284316102788)) (node (lf 15906218125) (lf 13893165199) (lf 9445881521099734106302) (lf 15906218125))) (node (node (lf 113809185431687) (lf 35738222026805) (lf 139103322218701) (lf 98966515908636)) (node (lf 6375612443) (lf 35738289045536) (lf 9003074085041039229124) (lf 138553766936676)) (node (lf 100616656707719) (lf 114912455614661) (lf 2023651) (lf 100616656707719)) (node (lf 11745419407) (lf 114912724066449) (lf 3293443) (lf 11745419407)))) (node (node (node (lf 11074117765) (lf 106114751766673) (lf 134155184283844) (lf 3309867)) (node (lf 46732801187861) (lf 139100906021045) (lf 6510338127) (lf 116560447045686)) (node (lf 106113677893777) (lf 42336097181701) (lf 9076870067985174806694) (lf 106113677893777)) (node (lf 97318121808009) (lf 7315628109) (lf 16980598971) (lf 97318121808009))) (node (node (lf 13356032135) (lf 134702859460773) (lf 14967070875) (lf 3342667)) (node (lf 118209782145159) (lf 4362592315) (lf 1008928926708973774) (lf 139650862661696)) (node (lf 10773348923201055662084) (lf 125908377182341) (lf 128108541542600) (lf 10773348923201055662084)) (node (lf 7315267629) (lf 7449747535) (lf 9445872513900345000124) (lf 7315267629))) (node (node (lf 13490266249) (lf 1107986125593821334) (lf 68725718491165) (lf 85771570872336)) (node (lf 1286173) (lf 140200686117051) (lf 1153045214564941984) (lf 123159664394326)) (node (lf 56628003282983) (lf 118210990497927) (lf 1648378493358686254) (lf 56628003282983)) (node (lf 4228259887) (lf 8781650092566125265038) (lf 9408965512754617893054) (lf 4228259887))) (node (node (lf 6493974569610265067656) (lf 68723570860085) (lf 121510330736797) (lf 116558702215196)) (node (lf 6375858203) (lf 141300197744829) (lf 9003074083391570215076) (lf 139653412798566)) (node (lf 127005875298439) (lf 1044949476249747652) (lf 1859763) (lf 127005875298439)) (node (lf 16040452239) (lf 941365585509941392) (lf 3326229) (lf 16040452239))))) (node (node (node (node (lf 1204357) (lf 35737416605737) (lf 745559) (lf 3227941)) (node (lf 7674638256168252833928) (lf 35738221912093) (lf 9298167940976811344028) (lf 1277980)) (node (lf 4362346525) (lf 141300197728417) (lf 60480119693350) (lf 4362346525)) (node (lf 57727112241189) (lf 181425459019852) (lf 16443547861) (lf 57727112241189))) (node (node (lf 2617434119) (lf 12148170899) (lf 122609976533143) (lf 3227973)) (node (lf 5838659603) (lf 106115557073053) (lf 69825364418639) (lf 1490998)) (node (lf 15101075617) (lf 11953940561512800755716) (lf 7047274569) (lf 15101075617)) (node (lf 1044931881915957384) (lf 14027432077) (lf 8389492796) (lf 1044931881915957384))) (node (node (lf 40134926016521) (lf 1098981675319574692) (lf 68725987057755) (lf 3318163)) (node (lf 1310870) (lf 4362592303) (lf 53332690051105) (lf 126457259802696)) (node (lf 125906229469349) (lf 56630687899719) (lf 68726792429613) (lf 125906229469349)) (node (lf 12685025453) (lf 4058707078566841466894) (lf 8523726942) (lf 12685025453))) (node (node (lf 112710479126669) (lf 34088887476250) (lf 123709890977949) (lf 123154966773776)) (node (lf 3394471143134332141580) (lf 140200551833775) (lf 1876069) (lf 125359358771296)) (node (lf 56628540137479) (lf 1035941177416278150) (lf 131407076245678) (lf 56628540137479)) (node (lf 4228243471) (lf 53331750363153) (lf 141304291885280) (lf 4228243471)))) (node (node (node (lf 2483101701) (lf 11215841098488869093392) (lf 6241820693) (lf 3227943)) (node (lf 1812127763) (lf 68723570810925) (lf 53332690034775) (lf 1376296)) (node (lf 6510092321) (lf 1153027620231151776) (lf 128108608413863) (lf 6510092321)) (node (lf 468396903785332744) (lf 14631420108) (lf 17114783959) (lf 468396903785332744))) (node (node (lf 10134560903) (lf 837769598330101906) (lf 135254360244374) (lf 3227975)) (node (lf 47832446984199) (lf 139100905971885) (lf 123710025195735) (lf 116561118134336)) (node (lf 29140078370853) (lf 112713432342661) (lf 7047258153) (lf 29140078370853)) (node (lf 1433773) (lf 15906611405) (lf 141304224768189) (lf 1433773))) (node (node (lf 110512261111943) (lf 4161200150) (lf 68725987057749) (lf 3211631)) (node (lf 10404369013426366930962) (lf 69823216705591) (lf 53332622835744) (lf 117661971955796)) (node (lf 125905692565637) (lf 56630687883271) (lf 139104127590573) (lf 125905692565637)) (node (lf 15906218149) (lf 14027448463) (lf 141304358887615) (lf 15906218149))) (node (node (lf 918828892453707908) (lf 12819325083) (lf 123709890928845) (lf 138548129792016)) (node (lf 990895282853224602) (lf 1581121) (lf 57181383196708) (lf 139653010145376)) (node (lf 100617059377319) (lf 468414498119122952) (lf 2007267) (lf 100617059377319)) (node (lf 12819243183) (lf 114912858284177) (lf 3187075) (lf 12819243183)))) (node (node (node (lf 9463472261) (lf 106114751783057) (lf 14765695172) (lf 3195179)) (node (lf 29139004465171) (lf 106115557187741) (lf 69825498701911) (lf 139650057355316)) (node (lf 10805813393) (lf 1613893) (lf 8781695141208057757862) (lf 10805813393)) (node (lf 128104447402149) (lf 7315529805) (lf 16577650871) (lf 128104447402149))) (node (node (lf 11208351879) (lf 4026966036) (lf 14967087323) (lf 3244363)) (node (lf 14429642887) (lf 9298010295745849426076) (lf 140202833862863) (lf 126456722931776)) (node (lf 55528894341157) (lf 125908377247941) (lf 128108608659625) (lf 55528894341157)) (node (lf 1417261) (lf 1695823) (lf 141304224522429) (lf 1417261))) (node (node (lf 13490004101) (lf 855784546461073558) (lf 68725987057693) (lf 3252619)) (node (lf 119857237680274) (lf 8523341879) (lf 141302345474257) (lf 1736788)) (node (lf 1026919682631049348) (lf 118211393167559) (lf 1957999) (lf 1026919682631049348)) (node (lf 8707709976289488437388) (lf 16040845519) (lf 9445881521099733975230) (lf 8707709976289488437388))) (node (node (lf 113811198713999) (lf 35738222026781) (lf 123709890863261) (lf 100066027552796)) (node (lf 4228128791) (lf 35738154827808) (lf 9003074085041039229092) (lf 139653278580836)) (node (lf 127005875314855) (lf 110514274869385) (lf 2023603) (lf 127005875314855)) (node (lf 16040452263) (lf 123709085556881) (lf 3326211) (lf 16040452263)))) (node (node (node (lf 13221601413) (lf 106114751733905) (lf 1761367) (lf 3326251)) (node (lf 46732801122309) (lf 139100906021021) (lf 8523620447) (lf 117659958689846)) (node (lf 123705863938193) (lf 55531042054213) (lf 1908841) (lf 123705863938193)) (node (lf 128104447385737) (lf 7315496973) (lf 17114816731) (lf 128104447385737))) (node (node (lf 1122313) (lf 103366241173668) (lf 16846119067) (lf 3178833)) (node (lf 963870385950048390) (lf 69823350956091) (lf 1144037465621479630) (lf 116561655005256)) (node (lf 99517413531813) (lf 954875284611965060) (lf 128108541313192) (lf 99517413531813)) (node (lf 4094009381) (lf 6375989319) (lf 9445872513899808129212) (lf 4094009381))) (node (node (lf 7379454313395251101828) (lf 1107989974220062870) (lf 105180088500219139439820828) (lf 100065222246416)) (node (lf 33537319477269) (lf 106115691372719) (lf 1153045214564843680) (lf 125358687682646)) (node (lf 30239321546759) (lf 127008023109831) (lf 1648386740299874350) (lf 30239321546759)) (node (lf 7449485359) (lf 1712209) (lf 141304359002337) (lf 7449485359))) (node (node (lf 7674566190327676371080) (lf 68723570860061) (lf 139103053717661) (lf 117658213859356)) (node (lf 6375858199) (lf 106115691323553) (lf 9003074085041038983332) (lf 2064508)) (node (lf 1035923583082487942) (lf 936859236700815496) (lf 1126035163149254834) (lf 1035923583082487942)) (node (lf 1450033) (lf 1008921229322190992) (lf 3293467) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c1608382c305e5 0x95e12b857704bd 0x8fe11f85710491 0x8fa12fc22304b5) (w 0xb5c2e54707828a 0x72c0e680ea8e13 0xb7417181b48e17 0x170c2b685be8e1b)) (q (w 0x170e15182428b7f 0x1c3e2c784bb0851 0x1c22388c3470849 0x15bc27f4713893e) (w 0x56c12644f989f2 0x4f40d684ff85aa 0x17bc2f986030c32 0x1c5600185ed0be2))) (q (q (w 0x1c5e2bb857d0a29 0x174c2ec859105d1 0x3cc13580da8e33 0x160c20c471b81da) (w 0x1c7e056824e8e3b 0x1c862c185990b71 0x10aa391c58f0859 0x106a392c4b306ae)) (q (w 0x17842de47278666 0x196c31a47298b32 0xa942c287288e57 0x1cbe2f184dc8e5b) (w 0x10ba398c35b0a31 0x1144209473386b6 0x1cde19584148e6b 0x106239cc5990b75)))) (q (q (q (w 0xd74215473b8b16 0x1cfe16285ca8e7b 0x90a3a0c13f0369 0x8640da47438aee) (w 0x79c0f1824c8e8b 0x79e195841683c7 0x18ea3a3c2b905e9 0x6b41c3861d0c8e)) (q (w 0x1d2e11382428e93 0x221e2c3c50b8d 0x17e430f474d86ba 0x164412d461f835a) (w 0x1d460ba82568e9f 0xa9409f870d0619 0x16762ce81b48ea7 0xe0a3aac47f0e39))) (q (q (w 0x6d23abc3810742 0x11f420b4759838a 0x8ac004475b8656 0xb9617281b48ebb) (w 0x1d7e08d81190d65 0x16fa3b0c4d50b79 0x12bc39e47638a86 0x1d962cd84408e7b)) (q (w 0x69a30ec61d0359 0x9723b3c53902f2 0x34c22047698eba 0x1dae08c80cc81a7) (w 0x223b6c59704b9 0x1dc605a876f8162 0x1dce08c82ab0629 0x1dd622b82910b51))))) (q (q (q (q (w 0x3123bbc4390afd 0xb14126477980b6 0xe1c395864e8ef7 0xbd23bec55d0e57) (w 0x16642e9477f8596 0x1e0e32b85f08f03 0x15523c2c0030c32 0x1e1e27a84fb039e)) (q (w 0x1e2614e82af0369 0xe1c00187830c6d 0x1e2e2a684f68f07 0xa7e14f82b30369) (w 0x15fa2fbc5f90bed 0x4cc0c545f98452 0x1e3e11481b48f1b 0x14c6099853109dd))) (q (q (w 0xbda3c8c5a10369 0x17c40014793850a 0x187c32a45f18be6 0x1e561cd85a48be7) (w 0x1e5e0bd878f04b5 0x6d23ccc2230481 0x1e140d6479b82e6 0x1e761f384d08f0b)) (q (w 0xe1a30cc6190359 0xa540da46378c6e 0xab414d81b48f3f 0x72e0e582428537) (w 0x3ca156c48d0b95 0x153c27b47a180c2 0x17bc2f680028f47 0x17be22884ca8bdb)))) (q (q (q (w 0x132a3d2c0a30849 0xb0c12947a7891a 0x1eae2cc85d48f53 0x10623d6c4510ced) (w 0x19404147af8886 0x1ece24687228f63 0x1a3634c81770d19 0xfea3dac05100fd)) (q (w 0xfee042807d074e 0x132a3dbc2c30499 0x1843da47b98212 0x1eee13582b48f6b) (w 0xbda3dec05d0199 0xa4433c47bf841a 0x1e7e150879e8f83 0x1f0e25582cb0b95))) (q (q (w 0x10920fac1f500f1 0x1e7a3e2c3470956 0x1f1e189830f042e 0xc3c18a821d0e19) (w 0x15ec0e282408f93 0x6d23e5c1c90b76 0xa5c0da47cd8ac6 0x1f3e189830f038e)) (q (w 0x10ba3e8c4af0851 0x8fa3e9c5970176 0x6d23eac315038a 0x16a23ebc297054e) (w 0xf412e47d988b6 0xf4c2b447db8076 0x15642ad87488fbb 0x1f8627185148fbf)))))) (q (q (q (q (q (w 0x96c3ed81f302fd 0x1f8e05c842f04ba 0x1f5a3f2c4ab0e11 0x1f9e189831505be) (w 0x11d43f4c3f309c1 0x1fb602b80cc8fd7 0x9623f7c443082d 0xd1c28447f182f6)) (q (w 0x1fd622185a88fe7 0x6d23fbc3450a11 0xb8412c47f985b6 0x6411f47fb8b22) (w 0x1b8c1a386c88ffb 0x1d660f787588fff 0x1d62400c0330a31 0xc541218249044a))) (q (q (w 0x200e06a84408493 0x1752402c58b0835 0xe94270480783e2 0x17de2fb80029013) (w 0xc3a405c4af0855 0x1bca406c2730572 0x2b4353480f8a5e 0xbae13482ea9023)) (q (w 0x912172c2e705c9 0x962409c58902a2 0xb9c2ea881583ee 0x97240bc5910b32) (w 0x7ce111825f03e6 0x97a3f8c5950fe1 0x7cc17548198b2a 0x72c12242eb84be)))) (q (q (q (w 0x206e25a87228397 0x20760038005017d 0x1f6240fc20d0cd9 0x7b412b47d98516) (w 0x208e172825e9043 0xbae11182eb0485 0x1e22411c5911045 0x55240bc223102e)) (q (w 0x2096122841b0662 0x209e018803700f9 0x6d2414c4710831 0x1eaa415c2a90532) (w 0x1752416c82b03e2 0x2084189482f8af6 0x6c20d482185be 0x1aa414586769063))) (q (q (w 0x1bec14586849067 0x20de29986c8906b 0x20e62dc857909f9 0x9261528249061d) (w 0x17662ec85730bb5 0x176e1118227017d 0x20ee00e81cd02a9 0x1d9a01bc03703e9)) (q (w 0x16043c541f5809e 0x1e2e2c087a28ecf 0x1fca3d1c1170f69 0x160441c47b58a46) (w 0xabe15787ca9073 0xf123cbc5950f2d 0x115c3dc43c5894e 0x20b6182882c8f97))))) (q (q (q (q (w 0x6b2001c5f50005 0x185c0d645f58c2a 0x6b630d81ac8c2b 0xe1a30bc633070d) (w 0x18e41c3461b8c6a 0x18d631d83868c67 0x102a1c3c63d070d 0x19642fa440b8c82)) (q (w 0x185e32c86168beb 0x1852302c65b0c09 0x196c30d46158cb6 0x181e32b86068c37) (w 0x189a307c6570c1d 0x195c31746278cae 0x102e32b840a8c5f 0x18ca0d6c6510359))) (q (q (w 0x191c2ff46338ca2 0x18a632386288bff 0xa318c6470c61 0x191c31a40038c8e) (w 0x182e312860a8c6b 0x184a300c6250c01 0x18942fe46138c4a 0xabe2c282ae8bfb)) (q (w 0x20b2312c79704ad 0x165c3f142f985f2 0x18ee09982388c73 0x1c7a31ec5870835) (w 0x4cc27846418586 0x194609982348c8f 0x1a2232bc3330011 0xbda32cc283050a)))) (q (q (q (w 0x165428c465b8506 0xe3a3f1c1770f2f 0x16f2416c4b1096e 0x1c7241ec55303a6) (w 0x7140ab483f88e2 0x5e429c81f5034a 0x2106172874e83eb 0xa0c421c2cb05e5)) (q (w 0x175c0fd82e8908b 0x17c2423c5990f02 0x212621284090692 0x128e25484a30c69) (w 0x1be2425c1450489 0x20f42dc484d8a42 0x213e161869a907b 0x214620a83ab1079))) (q (q (w 0xc4a429c28b0e09 0xbe641582f905c6 0xc3c10b821d0ff1 0xb7c18947f9862a) (w 0x21563fc882b042e 0xc3a42bc3170839 0x7e403e42f985f2 0x20ec079485983de)) (q (w 0x4b4277485b847e 0x73c2a9485d847e 0x1234218485f875e 0x16f40e4859c90c3) (w 0x16642eb459d8b7e 0x9262c2824890c7 0x6d2432c2250485 0x132a433c21d042e))))))) (q (q (q (q (q (q (w 0xb5c1274869893e 0x21b624885ca90d7 0x1114437c4930995 0x21ce24884ca90e3) (w 0x154a43ac58f10c5 0x6b43114877875e 0x188e2248872835b 0xbd2439c1c502a9)) (q (w 0xa1c17b48798586 0x21f60b0850890f7 0x21fe16b849f0b99 0x1c3a440c3af0b79) (w 0x11ec39b488386ae 0x22160af82508e6f 0x172a443c5e110c5 0x222e24f888985a2))) (q (q (w 0x179a446c49d070d 0x223e18a830b05c2 0xd02448c49d099d 0xbd2449c3ad003e) (w 0x9fc2d44895858e 0x225e2c785dc84ff 0x172244cc58b0e4d 0x173244dc1dd03be)) (q (w 0x1ce244ec1dd03be 0x19242a5489f8bc2 0x6f41cb86498c2e 0x228e2fa86209143) (w 0x185c31f42118422 0x10a21f4c3e90c7f 0x152a452c59306b6 0x88c121454b837a)))) (q (q (q (w 0x22a60ee824c914f 0x16a2455c1bb0b59 0xa428448ad84f2 0x77c0ed85068053) (w 0xefc1e18504915f 0x161415288a69163 0xa601380289167 0x16f245ac3e10c6d)) (q (w 0x193245bc2470af6 0x152e2a588b98c3e 0x1ae245dc2bf0b95 0x22fe38088bd8bc2) (w 0x161445b48c18dfe 0x230e1ad8512916f 0x126c26783bd0b8d 0x231e15f82f2918b))) (q (q (w 0xbca464c0210011 0x22aa465c279057a 0x17ac2eb48ab837a 0x233e24f85ca919b) (w 0x172a468c59704bd 0x4b427848d38572 0xe4c1cb84ea91ab 0x106c1d4848891af)) (q (w 0x236e1cb85a491b3 0x237631a864b0a91 0x21a246fc6550ab9 0x9e446348e18886) (w 0x804103861c918f 0x239616482f491c7 0x162c11381cb1049 0x2f421748259132))))) (q (q (q (q (w 0x1d22473c59706ba 0xd6c1c148e99176 0x106c1d4834091d7 0x23be00388ed8832) (w 0xe3a478c4570995 0x23ce20c841b0752 0x18d23fbc7f70861 0x1732248c49b0922)) (q (w 0x110c26548f58aae 0x23e61e985dc91ef 0xc5247dc57b0489 0xd1421848fd823a) (w 0x113c35448ff8146 0x240e13985a89203 0xd5c1c7490590ba 0x242614482f6920f))) (q (q (w 0x242e3ab83430701 0xffa486c2c5049d 0xdf2487c3830eae 0xdf21c1c3830036) (w 0x7ec2b343438686 0x244643a878106fb 0x14c19783f506fd 0x244e03380f280a7)) (q (w 0x133a48ac3cd0ad1 0x245e1f0836d077e 0xbd2102c2051129 0x15142754895915e) (w 0xf8444848af8636 0x22c645884ce9123 0x1a121a8c02b06a1 0x214c341491990a6)))) (q (q (q (w 0xb040b2824c9237 0x247e0b38250923b 0x24861de83b90a09 0xb1c44a48b19162) (w 0x248e25c8428912b 0x169a09dc1c10275 0xf4c1b34925850a 0x132a494c50d124f)) (q (w 0xe2c243492b8932 0x5c03744878916 0x17ba037c083010a 0x28c12b448b8226) (w 0xfb426f492d82b2 0x24c60268008925f 0x178c38682a10fa9 0x24ce2f282488fab))) (q (q (w 0xbe2269c4d30ec1 0x241217cc2e10b22 0x2e40634761863e 0x24d618f836e920b) (w 0x200249bc03306cd 0xc406448018062 0x127c3e5493984ba 0xbe62f082f88f97)) (q (w 0x33249dc5e10f55 0x2e4217493d80a2 0x25061e88366927f 0x12342f74943885a) (w 0x251e0b28506928b 0x3324a4c49f0bdd 0x5524a5c0c7005e 0x194043494d8396)))))) (q (q (q (q (q (w 0x25462a785c0929f 0x13224a9c21d0615 0x162c12149558932 0x25660ac850892af) (w 0x1c4415c80a304ae 0x256e1a385270b96 0x133a4aec44f0b51 0x1d824afc10f0932)) (q (w 0x14406147618a5a 0x20560fd881492c3 0x258e155847f0e51 0x10521e2c3c5078d) (w 0x4a442a43c78662 0x215618f84128253 0x2596223848f0995 0x259e14488ab05ed))) (q (q (w 0xc54187826f0eb1 0x25ae02a80cc92d3 0x8fc12182271191 0x25be24c87b892db) (w 0xccc20b497188ae 0x25d6161824e92e7 0x51c11f49778146 0x25ee142870492f3)) (q (w 0x1c6a4bec3df09b5 0x164c461471b80d2 0x834085877e9187 0x260625b85d892ff) (w 0x260e04e8283046d 0x35a4c2c03f06dd 0x164c21749878232 0x18f6198863c9313)))) (q (q (q (w 0x3240668091130d 0x262e02e80c8930f 0x1cca4c3c05d130d 0x25a411f47338b26) (w 0x2636279841c92d3 0x16ea1a1c3830685 0x153c2c085990552 0x3cc00b80c4931f)) (q (w 0x26461f884de802f 0x264e21683d1085d 0x30a4cac127018d 0xea420d499780b2) (w 0x236420c49998832 0x266e1af870e91b3 0xbd24cec10f0995 0x11bc20b499f841a))) (q (q (w 0x10a401d842c9343 0x26961d585529347 0xbd21b0c3610855 0x10ba4d3c2c3021e) (w 0xdf42eb49a98072 0x125c39f437d8ba6 0x26b602581a69357 0x268a39bc5830e6d)) (q (w 0x20242df49af8ae6 0x26c61f984da9013 0xcb61f9832d06fd 0x2524d9c331082d) (w 0xe3a4dac0b3044e 0xd8239ec7250e7a 0x1cf21b0c4b3016e 0x13405b835d065a))))) (q (q (q (q (w 0x1cf60ea8554865b 0xbc23b2c4af0ec9 0x160c4b149b7858a 0xf2c1e685d892c7) (w 0x160c1d084149373 0x26f602b837e9377 0x15524dfc12709bd 0xa1411a455583a6)) (q (w 0x270e08982f29383 0x10a24e2c04d0189 0xe3421b89c786ce 0x3ba4e4c9990912) (w 0x43c17949cb8232 0x273e0bb81a4939b 0x24e24e8c0b51389 0x7942af4939816a))) (q (q (w 0x2756170825693a7 0x9124ebc17704b9 0x9a42df49d98b16 0x165c019893e93b7) (w 0x27761c584be927f 0x21124efc5970859 0x110c2e04845820e 0x88c2c4824493c3)) (q (w 0x16240a3824493c7 0x279e02e80ca93cb 0xbca4f4c1cd02a5 0x164c21649eb850a) (w 0x27be0f8856893db 0x9060a382250481 0x9623a2c2130e89 0x163428949f18b2a)))) (q (q (q (w 0xe7421a838693e7 0x17e62ca85f893eb 0x27de16782d50e91 0x5a24fcc2b10cf1) (w 0x27ee282850903ca 0x17da4fec4e30fc5 0x1d924ffc099013e 0xfcc1c7476588ca)) (q (w 0x149c37c43ed87da 0x74c13481b49403 0x27d2501c5bd0b72 0x8dc2d380130bee) (w 0xe3a2fbc2350b52 0x248a4fac47d08d6 0xa3c2d449238b1e 0xf9c08684ce940b))) (q (q (w 0x282605c842a940f 0x4f24fec53713f9 0xc30380af110a 0x159a303c61d0c32) (w 0xad20fec1fd07b6 0x157215ac1af0366 0x162c42543db8c9e 0x282e0e588229097)) (q (w 0xa2c506c10705e5 0x1d1e3a3874e941f 0x1ee23f0c17b0fc1 0x127c3dc4a1188a2) (w 0x32a50ac4511427 0x1614414493f927e 0xe6e1cd836c9053 0x285e2ab848d0bb1)))))))) (q (q (q (q (q (q (q (w 0x171a50cc1270625 0x11cc39d4a1b892e 0x287e09387bc943b 0x9062c482950481) (w 0x288628a83d306c9 0x2d4511c04b0185 0x1f8e51087e2944b 0x154a510c22904b1)) (q (w 0xc4a513c3b303aa 0xf2c2704a298246 0x28b61ca84609457 0x24ea3f0c5950fc1) (w 0x154a517c59105c2 0x14842844a318392 0x28d605987329467 0x224a404c4751011))) (q (q (w 0x106407984170b0e 0x265e08b8996946f 0x28e623985870831 0x263a39ec3b30e79) (w 0x1484014498f8bc2 0x26ee1d189ba9477 0x23ba4e5c2a31395 0x42c10248ef8b16)) (q (w 0x1d4e2f08752840b 0x24420fac00503e9 0x179409449118b1e 0x23362c688cc8253) (w 0x145e28b85750a35 0x7d228dc22713c9 0x116446d404f809e 0x1114226838683eb)))) (q (q (q (w 0x28f609984ee93cb 0x11fc2df898d116d 0x269420e498d8562 0xac445b85bf039e) (w 0x28f251fc58308fe 0x289c0794a3d8a42 0xa43c24a278b7e 0x8d40ee82650116)) (q (w 0x934128818b0472 0x6ec11a4a4182c2 0x29060b08a410316 0x63c520800d0471) (w 0x290e09c82389483 0x942522c5df0f01 0x9941264a4782c2 0x292e0ef85069493))) (q (q (w 0xdb2526c3470a09 0x16442bf4a4f90ae 0x2cc0044a518b32 0x134252ac0b714a7) (w 0x163c2184a578886 0x296e05980c694b3 0x25362c5894d13b1 0x272252ec1270199)) (q (w 0x20740d0879f02e6 0x33420c80c90606 0x15dc02a80050b16 0x8fc15182a50446) (w 0x212e4258899028a 0x115c1f3811109a1 0x297e0fb81a09393 0x1b92530c4990e21))))) (q (q (q (q (w 0x1b8a531c49f0932 0x1b22532c4cb0932 0x22533c6f30a5a 0x298c26549ad935a) (w 0x29ae0b881a094d3 0x26b228dc51b11dd 0x67406649ad9096 0x1744774a6d8606)) (q (w 0x29b40a381a7135a 0x29b61b4890e935b 0x12c3a28a6b0369 0xa8414a82270012) (w 0x212c2c5823f048a 0x6d40b98a6c94d7 0x23bc05988d9071a 0x162c15282950012))) (q (q (w 0x65c09f81471096 0xe406681230ed6 0x29b653581950192 0x29b4537c96d1009) (w 0x162c0ca80c90072 0x2994375419594d6 0x252c082873b0886 0x12c536c0c9016e)) (q (w 0x212c12182270012 0x67c5364a718b16 0x29ac0ca8a71135a 0x110c0598a6494db) (w 0x414536873b0012 0x26b40cf80cd0192 0x1bac535819514e2 0x43432e41959096)))) (q (q (q (w 0x1f3428e484b8212 0xf9c36447cd8b1a 0x28ae51584dc935b 0xe601c803d0855) (w 0x299601780330855 0x1f462c9835b0fa1 0x29ae1fb83f1071d 0x29b626783950995)) (q (w 0x1d22538c4370979 0x156437c4a7387c2 0xc308816a94eb 0x18ce319864494ef) (w 0x10dc25f4645945a 0x5dc29b8514897f 0x27fc1c34a2d89c6 0x7406d80f093ff))) (q (q (w 0xc30440f1800e 0x183c0b44609827a 0xaec47141698c32 0x10b253cc2f305ee) (w 0x138253dc5970176 0x29940624a7d824e 0x2e44ef4a7f816e 0x185c321845e93bf)) (q (w 0x8dc009860888bf 0x18c03e4609846a 0x18da30bc05110ce 0x1572321c495091e) (w 0x5bc3c74a8183be 0x8da3c7c2571082 0xb942ee4a83813a 0x2a1e18c8782950b)))))) (q (q (q (q (q (w 0x26724ebc59513ad 0x15f41384a89889e 0x2742094a8b8af2 0x2a3e2ca8a2c951b) (w 0x144a548c03306c9 0xd4a549c515007a 0x9721a9c6370c5e 0x5841264a958172)) (q (w 0x2a660b08190952f 0x134254dc4a50fbd 0xb5c1294a9d88a2 0x253644c894c84a7) (w 0x65254fc05714b9 0xd143d24a1f943e 0x1234384426184c2 0x2a862c6893a8f4b))) (q (q (w 0x322551c1070efd 0x2e40654aa58166 0x2aa60568424954f 0x95a555c1170189) (w 0xa0430f4aad8172 0x15c412c4aaf84ea 0x2ace0b0877a9563 0x169255ac34f0a11)) (q (w 0x24dc0624ab78896 0x42c17b4937885e 0x26a601e89a89573 0xd9a2f9c5f30abd) (w 0x124065403d807a 0x1fbe18b87ee9577 0x256a55ec44f0ec1 0x4ec275495b892e)))) (q (q (q (w 0x15642e3413b89de 0x28ec0014abf8936 0xfae31f83ea9477 0xc9609a832509dd) (w 0x17c231fc2bf0b91 0x169a560c61902be 0x11342684ac384fa 0x2b1e30a860c958b)) (q (w 0x2b261dd83bf06d9 0x18720b5cac702d5 0x105a15fc2c9057e 0xef43a44ac78036) (w 0x2b3605682509597 0x141a55ac1671569 0x8d2567c1e103d2 0x2b46178824d030a))) (q (q (w 0x1d22298c31f0a61 0xdfa569c20507c6 0x4cc5204ad587be 0x2b5e08c80c69483) (w 0x267a56cc31f09dd 0x27c2f84adb822a 0xbdc14382be95bb 0xbd406f82f095bf)) (q (w 0x2b8e2ef886295c3 0x16a2572c3c10b8d 0x151c2d34ae78896 0x27e615289f895d3) (w 0x63c0c981db02d9 0x119c23b838e82db 0x238c56f82f495d7 0x6b60d6829295bf))))) (q (q (q (q (w 0xa2457442938376 0x282e1118a0a95d3 0x145a42dc2a310b5 0x162450548f591ea) (w 0xa942f283149417 0x216e08c885a95db 0x1462577c2e104b5 0x234c12d417d82fa)) (q (w 0xb7c0da4af18ae6 0x2bd612d8af385b6 0x16fc45b854311a9 0x340098192916f) (w 0x23561018618801b 0x31a576c12715d9 0xb3c2e54af78146 0x4cc097871495f3))) (q (q (w 0x2bee13285ca8e2b 0x1a62577c59115dd 0x235257ec6770556 0x9f411a48d58412) (w 0xaf4163861895ff 0x88c40b82429603 0x21ee103887a902f 0x2c0e04f81310471)) (q (w 0x63a582c79f047d 0x744f44b07804a 0xb8444349e989fa 0xa3411d4b098b22) (w 0xb842eb4b0b825e 0x10c1b74b0d8b22 0x161440b40438692 0x26dc07182f48693)))) (q (q (q (w 0x49c3ea830e902f 0x39407082f2961f 0x46409386809623 0x170e2c485c29627) (w 0x187258ac94b0011 0x178c3754b178582 0x2c6e150870c9633 0xc3a58ec313062a)) (q (w 0x8643cf8b1f8e1a 0x1c3258ecb1d0426 0x2c861898315054e 0xc3c18a82190e19) (w 0x2c4e04e8b129647 0x90c3a982250e89 0x1d4e2c282a5047e 0xa6438687450625))) (q (q (w 0xa662f08b230552 0x27ea3a1c56b0e85 0xa142d649fb8052 0x9d4140861c9647) (w 0x1940338552964b 0x1b22593c0f30b82 0x2c72594c68f0f7a 0xaf43a44b2b8bc6)) (q (w 0x1d4605a8750965b 0x19e2301c6030279 0x1b2597c1270236 0x4fc59385c10766) (w 0x25e4079823f0af6 0xf4c2e949798486 0x1eac1eb84bc964f 0xb943c74b3190c6))))))) (q (q (q (q (q (q (w 0x2cce23a838e8f1f 0x275a59ac5df0dfd 0x114434549d78456 0x1c1c2c28978966f) (w 0x25e622886868e0f 0x2896512876f15e9 0x28b2543c321150d 0x28b62ca89fd0fba)) (q (w 0xbc259cc1c10469 0x1ae2540c5c91502 0x183c31b4b3b824e 0xe561ca836c967b) (w 0x280a3eec7dd0a29 0x2bd41754b3f85ce 0x1e2a5a0c2230396 0x4543ce478b8286))) (q (q (w 0x267624c899c8f3b 0x8fa5a1c39706d9 0x4741854b458562 0x2d2614d823e968f) (w 0x8fc14e82a5108d 0x1d025a5c2450aee 0x1d06121823f044a 0x19d633a82ab0d21)) (q (w 0x2d362b0858d1489 0x2cca5a7c4370909 0x15841b24b3388ca 0x1f6e3ed800896a3) (w 0xdfa0c0c1ed0301 0x112c3a441ed87aa 0x22e42a44b5388b2 0x2d5613f87489173)))) (q (q (q (w 0xc525abc0b104b9 0x1e0a5acc1190fae 0x1e121a7c34f069a 0xaec58b478382ce) (w 0xaac109859c8f0b 0x6fc0d64b178ee6 0x1c560988714835b 0x1c325adc1ef0b39)) (q (w 0x2d762eb898f931e 0x16642ea83d710c5 0x2d7e0fb825690c7 0x1ce418781c90e19) (w 0x1dce15581190ee6 0x1a3a5b0c0570185 0x8a44f84b63901e 0x2d9e3a281a696cb))) (q (q (w 0x1452550c5631541 0xa9434a4b698ac6 0x2db605880c696d7 0x1f825b7c1f10acd) (w 0x1f7428c47e183e2 0xd661ac85168fbb 0x20ac154870d1541 0x6d43cd8b689543)) (q (w 0x159c3d5479b8b1a 0x2da61f184ce8f57 0x16e25b8c0031649 0x8d25b9c54d0902) (w 0xe9441e47158e2a 0x1eae43187aa96eb 0xa5bacb750b71 0x15442df43218642))))) (q (q (q (q (w 0x8d214fc29f036a 0x10f406d4b77825e 0x296625c8a58887b 0x2632409c2231025) (w 0x16045b9498d8b12 0x152e0de854a96e7 0x2a1254cc5291531 0x164c2184a858b22)) (q (w 0x2c3e2f18b0e96f3 0x292a3b9c5e10ee5 0x15ec5784a4b82ca 0x1c1e158870695e3) (w 0x1d2e2c282b10e95 0x107427981cf1349 0x11fc121857b0b82 0x1076158823f0b0a))) (q (q (w 0x185a279c98d147d 0xa4454146178246 0x26961588742931b 0xc5251fc3c90a25) (w 0x1702518c5bb1462 0xec3c745798af2 0x1ce644087388f1f 0x24ba440c7710195)) (q (w 0x58437c4b7b896e 0x161414e886496fb 0x219604e8676853b 0x1a4e349809d0d05) (w 0x1a3a3a0c7890e81 0x20dc3474b7f8a52 0x2e0e16585cc9703 0x2e162ba857d04b5)))) (q (q (q (w 0x26725c3c6410d4d 0x16143a04b898886 0x213642686f28e83 0x27c42be82290f35) (w 0x28b23cdc17705ca 0x28c4864a2d83f6 0x2e3602e86c89717 0x2e3e234847b071d)) (q (w 0x1ca25c8c2e110c5 0x85c2ce4b939542 0x9d4471459d8622 0x1a5431d86f2972b) (w 0x2e660bd81b4972f 0x5b2472c20111c9 0x4c40014b9b8262 0xc3c5ad8314973b))) (q (q (w 0x5dc2ca87e296b7 0x152e2a584ec8fc7 0x155c28b871704c1 0x125c2e585c70572) (w 0x28b454742618b2a 0x9dc143861c8a2f 0x9ec146861c8e2f 0x14742be89f0945b)) (q (w 0x172c1a285570572 0x2e7e2ca84250b8e 0x2bc128802b0849 0x2a3c2ab85c69743) (w 0x2e9619b838e9747 0x14e4130c17704c1 0x4cc0978606974f 0x181e59282f6825f)))))) (q (q (q (q (q (w 0x12f61c4838b0979 0x1fe00f801b00fd 0x17b62f685fb0141 0x2ae2f880ab1091) (w 0x22d22fdc0130469 0x22d653684cf0c46 0x1a024ebc0b113ad 0x165449c4ba9908a)) (q (w 0x2be05788849273 0x1892442c61f11bd 0x26c00148df95e6 0xe125d5ca2d012e) (w 0x263c198853b1372 0x2e462c88b90975b 0x290a4a6c5771299 0xd3e1a78baf8136))) (q (q (w 0x12f459884691079 0x160c2c88b0905c2 0x26ec1ff4bb18b32 0xffe1988bad070a) (w 0x2eb63538811148d 0x2ece2c184690829 0x2ed624c88110849 0xb8459884690831)) (q (w 0x1be41a38bb50b22 0x2ed62618583083e 0x2ede5d082d302d5 0x291a58bc47f162d) (w 0xb844964bb9815a 0x12645d687f3084a 0x1be436487ff0d1e 0x215c32347ff883e)))) (q (q (q (w 0x6bc0d882ec8c8f 0x1a64141867685db 0x6bc0d882e8925b 0x160c42887209777) (w 0x215c45b4bbd8b32 0x22de50b850490af 0x1a3c50bc6510de5 0x11c40938a2a977f)) (q (w 0x280650086c89783 0x29025a6c4b71699 0xa4c0064a4182c2 0xa0c32842938bda) (w 0xf9422a84d09787 0x188c31a8ade88ab 0xdcc450819295bf 0xc09a804509e2))) (q (q (w 0x10e31a831b0086 0x1c5209ac1090d15 0x172c0578409059e 0x20c0e8806e8637) (w 0xdce084867883a3 0x1c5634a8273177d 0x1ae2450c273142d 0x1ee238ac715054a)) (q (w 0x285c34a47b9891a 0x1676091859c942f 0x1a5a323c5830c8d 0x150c2bd86470486) (w 0x1ca42df85bd0dee 0x166451846978b06 0x132c09a81050b06 0x11ec23f84430932))))) (q (q (q (q (w 0x1a5e5b1868f0d2e 0x110c23f896f0cf1 0x1a5c35e85990b7a 0x191c34a46978b06) (w 0x2d8c2df85430de6 0x25be3f286a68e53 0x16f42bd82430e51 0x1ca638a868f0b06)) (q (w 0x172a518c105061d 0xae45184bc5892e 0x110c24b84cb178a 0x1ca638a86970e52) (w 0x150c32388570d21 0x1a4635a85830b7e 0x110c23f83730995 0x1a5c24b87290d22))) (q (q (w 0x1a465b187150d1e 0x10a34bca170d1d 0x1b2453c840907c2 0x168c1a487370d4e) (w 0x1664224883d0de6 0x133c34787010d0e 0x13cc5b185830996 0x126434882730d2e)) (q (w 0x1a445c48691021e 0xd2627986868087 0x23143478a1715be 0x43c24b88bb14da) (w 0x10e34882730086 0x1c042cc8b890b79 0xd2434a46978b06 0x2d8c379864715be)))) (q (q (q (w 0x110c46285bf0a86 0x22ec34784cb14da 0x10c0878697092e 0xcc45d940438d22) (w 0x15345c8838f0ffe 0x2eb437c43498e42 0x2e4453883488c8f 0x1be45bf86471612)) (q (w 0x107c35c87011542 0x27e433a43498086 0xd261a4868e8c8f 0x1a1a323c1090c8d) (w 0x1a4649586758212 0x16642de847f0886 0xd2638083490b06 0x188c0ec8b770e91))) (q (q (w 0xaac13986871056 0x2314444849714da 0xa943478695092e 0x2bcc10b8a288e2b) (w 0xaac084884b15fa 0x125c18d882b0552 0x1c54347864704e6 0x18f4356431b8692)) (q (w 0xc6e18d86b88c8f 0x167433683c71359 0x133c22185cb0572 0xc6c24b85830996) (w 0x1a9a2cec0430692 0x212a38ac6951166 0x160c5ad87f908fe 0x1c243534729820a))))))))) (q (q (q (q (q (q (q (q (w 0x1ca624b87290fff 0xd2241ec1090ced 0x1ae42ce831b0e52 0x2e845ce82348637) (w 0x1b221a4c7850812 0x1d241f0859d878e 0x16445988433057a 0x29b415c83490d4e)) (q (w 0x80410382f3099e 0xd262c1841f05ee 0x29b422483e11659 0xbcc10384cb099e) (w 0x1a1c0ec86c905ee 0x1a5427987891366 0x9cc18d80430692 0x4ba021c8f70d1e))) (q (q (w 0x10a04dc0970136 0xc6c08787010932 0x231420386348087 0x81c1798a6d057e) (w 0x1a3c139849705ee 0x10e18d8043021e 0xc6c02187c30d2d 0x41c32d40438dd6)) (q (w 0x212405380aa8637 0x2ae3198460814f 0xd2634a88b312dd 0xd2431d80e50ca1) (w 0x10c2d186f31182 0x1ae4265868f0986 0x1a1a072c4990212 0x39607284618eaa)))) (q (q (q (w 0x2f0c279c73b0d29 0x44c26584430d1e 0x101c32240e581ca 0x126407284608c67) (w 0x17ec11b40e58de6 0x9c2048a2d0be2 0x11863f9871102ba 0x172c2e381e90ab9)) (q (w 0xd242d188c108c2 0x16742d188c10d72 0x186c31b86350c9e 0x160c2d188c1118a) (w 0xd2626584490886 0xd22230c63d0d99 0x178423043498932 0x231431944618c8e))) (q (q (w 0x168c26584cf117e 0x39434783490802 0xd2624c84c30086 0xd261a4849914d9) (w 0x138c27a85b31365 0x160c5c086f90662 0xd24294855d8a3e 0x39426180430d1e)) (q (w 0x1a1c23f84188693 0xd261a485830212 0x105a2cec3ef071d 0x1b34345833108fe) (w 0x10c5bf855c8b67 0x5742af455d8986 0x17ee1a387f30a0a 0x4b409889e30d29))))) (q (q (q (q (w 0x402285fb02da 0x18dc3088653014e 0x1714353868f0c6a 0x11241f085e90932) (w 0x130c320899d12be 0x10920b6c45505de 0x17ee1a385e993f6 0x394261816d0085)) (q (w 0x112426540438692 0x10c364416d891e 0x123e498837e8087 0x12642658443078d) (w 0x3942c180430c23 0x29b41f086328087 0x168c319c4cb099e 0x10c24c86c90802))) (q (q (w 0x43c07285830c22 0x157407240438692 0x2ed438040438086 0x1c042218b9281cb) (w 0xa6409a43498996 0xd24072455d820a 0xd3c55440e58b06 0x1bdc34586fd0892)) (q (w 0x110c5368409177a 0x10c3aa855d0996 0xee422483528693 0x2ef42808aa90d16) (w 0x110c5368ba10692 0x157426780e50996 0x65434a80430eaa 0x8da1a4c0430986)))) (q (q (q (w 0xd22071c0e301c2 0x1c2417785a31182 0x28b409b82348693 0x184631186350e92) (w 0xbbc2d188c101c9 0x1a9c5d8870081cb 0x107c2d188c10986 0xb642e6464585de)) (q (w 0x222437c86110ab6 0x1bcc35386c9174e 0x7e441542d994da 0x48c04283150626) (w 0x1a1a308c21f00b2 0x29c45a42d985b2 0xb643798687175e 0x1d540218675118a))) (q (q (w 0xd2438a83490c8a 0x2ebc053863685b3 0x183c55f86368693 0x1c5a322c5fb080e) (w 0x191e421877f113a 0x1a52329c7bd0d59 0x190435c465b8e82 0xd2234bc2d90ceb)) (q (w 0x101c055434982da 0x1c0417389f08157 0x196c323822302de 0x5b431a83490d2a) (w 0x1be426783e114da 0x5b431b860f0bf6 0x1bcc35c86a70156 0x60c20085a307c2)))))) (q (q (q (q (q (w 0x133c53682d90086 0x322055c6970996 0x191e4b983498ee2 0x196e3538b8d0d92) (w 0x1c5633089970cf5 0x2ac26584430cb5 0x1ae2055c0430d2e 0x2ac16c865b821e)) (q (w 0xb663aa86788157 0x39435c4697821e 0x424072c6410e12 0x215e14c87008e53) (w 0x1a1c35c88c1162d 0x1c2445ac5830b46 0x10c39480e5021e 0x1e2c3c7870081cb))) (q (q (w 0x14dc5d189fd0fc6 0x184c2fd86f909c6 0xf8422486a7070e 0x107c26784cb14da) (w 0x10c084836b0306 0x293a224c0e50156 0x1be41a3864507ca 0x1a1c45a847f1746)) (q (w 0x10c0c185830d4e 0x43c22480e50156 0x10042d184490c66 0x1184308866081cb) (w 0x1c241e386ad135a 0xe121e3c3df0b06 0x1b2419883858a76 0x110c1e34449971a)))) (q (q (q (w 0x39405584cf0996 0x1741c243c78086 0x19041e343858662 0xf7c22443c78212) (w 0x11860218449899e 0x1a5c2d989630ab9 0xf7c1c2455d8e12 0x110c23f84c90cf6)) (q (w 0xfd45d9859c88ff 0x19ec32e8331070a 0xf1c2ae846087eb 0xf1e07280ab0086) (w 0x10c05580e50891 0x1984030877088c3 0x26cc38a80f30d36 0x11fc08683f50556))) (q (q (w 0x43c08286530212 0x2ac07283c708c2 0x4419440ab8086 0x190a008c37106da) (w 0x2aa072c0110c4e 0x108428240ab8932 0x215c09183fe878f 0x22f44268a01171a)) (q (w 0x147c28084c30b8a 0xfd602180ab0a4e 0x149c28084491099 0x1c021ffc0ab0086) (w 0xffc24b86b907ea 0x1be447b8b9287eb 0xfd624c83f50b06 0xfd435387090e01))))) (q (q (q (q (w 0x1ae420f83f514c6 0x4aa1fac6a70c82 0x1d040b981a7042a 0x85602e87bd083a) (w 0xe041e48737071d 0xcc402e83851766 0x147c021884d1402 0x125c3ff43318156)) (q (w 0x41402186b910ae 0xe161fa810f07ea 0xfd635b85270d59 0x1745b382db16c9) (w 0x299c0bb851f0d72 0x2ac19883850086 0x1e6c130870085b7 0x13c4e780090282))) (q (q (w 0x130c4eb821500ba 0xcc41c2851f0086 0xb6c17780ab14ce 0x1d441728516809f) (w 0xf4c3c5863d06ca 0x13c54789fd09c6 0x2ac28f83850662 0x20fc375841f0086)) (q (w 0x13e3e2869a8087 0xbc2055c2831419 0x22c2f642158592 0xb6e083887884c3) (w 0x159a198c8a3041d 0x10ec241438587a6 0x108605c873287ff 0x322224c03d04ad)))) (q (q (q (w 0x4543df446180ae 0x11fe0ad8ac0822b 0x352241c5df1221 0x356048826b01d2) (w 0x240ea81cf0045 0x268c2a9837506f2 0x16fc2b585810852 0x35604880d50b7a)) (q (w 0x3a61c5838d07f9 0x166c07489b316e9 0x322074c58308ca 0x1d9406a842b06f2) (w 0x137426c859b0716 0x35620086e308ca 0xff2135c9a306cd 0x13641c5838d024a))) (q (q (w 0x3541bac46509ba 0x1abc02186b081ab 0xfe407486d68a2f 0x119426c837501aa) (w 0x3a62f280d5895e 0x2ac2154c2a90b7d 0x12c458643758ad6 0x3a607486e287f3)) (q (w 0x154e20080430dad 0xd5c21440e981d2 0x166e18f84ea8abb 0x14722aec4b30ab9) (w 0x24ba2cec4e31732 0x49c1c785b38966 0x184620086e28b7f 0x1fac2df86338dae))))))) (q (q (q (q (q (q (w 0x49c2f2847101d2 0x16fc515838e8b7f 0x49c07485e50fd6 0x208405c84c08b7f) (w 0x13841fe88091056 0x3a42f284dd1456 0x4a42df812705f2 0x3a4238863281d3)) (q (w 0x10a2074c127120a 0x163c52241298b26 0x13061e4838e85f3 0x1a3c523886b0df9) (w 0x10ac05180e90d4e 0x49c2f284df0982 0x159a074c47508ca 0x21d417c82e3079a))) (q (q (w 0x179426f80e90bca 0x12cc59940e9824e 0x4a2074c0e908eb 0x2ccc094c4b306be) (w 0x20e434940e981d2 0xe3c32883a50742 0x8d404e812d0ce6 0xe8613982ab046e)) (q (w 0x28ac1d0880907f9 0x13742578a7d0bca 0x1a5436b85e5024e 0xe3c1fb80e981d2) (w 0x13742578a2b14fa 0xe3a1d0c5e5024e 0x10341d043f787ee 0x3a41f88b328743)))) (q (q (q (w 0x137a260c3a1081a 0x17941d084c108ea 0x264407443a1824e 0x17942388b330966) (w 0x26ec1fe40e9824e 0x28ac25783f70dae 0xe840748a7d09ba 0x2642074c1270bca)) (q (w 0x1194110838f0966 0xc3c4048b5b03de 0x161457682a5055e 0x3a62f2812701d2) (w 0x49c0f7ca55018d 0x3a6074812712d6 0x10a2110c24f0d4d 0x3541c742af8ad6))) (q (q (w 0x179407487eb0b66 0xd7c4f940e9824e 0x12d457143a18ac2 0xa3c5bb43f78b1e) (w 0x15cc156842c88cb 0x44608888f0855b 0x2732238c5770851 0x100434e44758586)) (q (w 0x100435844c18d3e 0x90a2d9c5170ae7 0x4843e745bf84e6 0x100402186d08c87) (w 0x194e25c838e8c8b 0xe641ca465d8976 0x19ce1ce845e872b 0x172217cc4b505f1))))) (q (q (q (q (w 0x110c2d54693858a 0x250421745ab882e 0x1a5e2cb80b913be 0x13a618b84e90b55) (w 0x2572241c4b50905 0x11dc4d845ab850a 0x1ca61df87488e2b 0x1d062c783d50861)) (q (w 0x13423a8c09915b9 0xd9a07dc4c901f6 0x11bc3f447658792 0x1e3e24e84c88f17) (w 0x1e6e2f184b509bd 0x10c23dfc2cf0b91 0x14123e2c5dd1252 0x105a1a8c50706a2))) (q (q (w 0xb5c54b47cf88e6 0x110c3b184ea8fc7 0x1d6418a47638826 0x4643de47e9861e) (w 0x144c0bb85408fd7 0x12cc4d145418a3a 0x202625789a28fff 0x4f2397c1270e5d)) (q (w 0x9d411a8237013e 0x20ae1068ab89043 0x16142bd85af0485 0xf9422984d08b5f) (w 0x215e01084169073 0x21e604383cf00f9 0x2e92451c2170fad 0x27b4217843707a2)))) (q (q (q (w 0xf5c21548b58b26 0x118c1c748bf87a6 0x23de42b846f118b 0x142428281e50be5) (w 0x70c0de82f68be7 0x1e5e27187969223 0x3cc06dc43b01b5 0x3b43dd80f29253)) (q (w 0x24ae1c983288f77 0x1c0a497c4af0859 0xa14141868b0eaa 0x258e23984189283) (w 0x13424b7c10b133d 0x10ba0fac44f03ea 0xe3424449918166 0xcdc4d049978712))) (q (q (w 0xe2c23b871a933b 0x267e1ea87a28e37 0x15c1f781ed0f45 0x2f405d800883db) (w 0x47e08f84e087df 0xc32270c0f90b95 0x137a3d1c5d516de 0x46459049a19372)) (q (w 0x1f9c45187f89363 0x228e42584ca8ff3 0x15fa04ac22d0129 0x106c21c88b50126) (w 0x138c2c985870832 0x10e61358922845b 0x1c3a1a0c5870681 0x189c00848b58792)))))) (q (q (q (q (q (w 0x105c1a084189367 0xa6014891e8683 0x218a48fc49f1705 0x2d724dcc58f131e) (w 0x26e24ddc5e10b1e 0x95421849b98bc2 0x273e02b893084ab 0x18924ebc38913b9)) (q (w 0xf041b6495392a6 0x126c1f085c70783 0x278e1f084c893bb 0xd8c4c4449b8936) (w 0x8ac05d825c9313 0x124c3a440bb8b2e 0x27e656785c893e7 0xdf24fec1bb05e9))) (q (q (w 0x7ec3c0437d8b3e 0x280e2cc85d71406 0x1c6a0fdc1fb0ad1 0xcfa2b4c11b000e) (w 0x96200fc01f075a 0x1c6e2c885dd0af6 0x1bfa1dac9e90769 0xf4447c49e98086)) (q (w 0xaf42fa436586ca 0x9b445348f9858e 0x88c27185950afe 0x74c123426d8b12) (w 0x6d40e9c14d09ee 0x162411184e302f6 0x16240e9424784da 0x74c40a81b483a7)))) (q (q (q (w 0x165413682470a2a 0x5f20e9c22309c6 0x1f6a0bec59506c6 0x143c111881316ae) (w 0x16720e9c59503a6 0x72c14a879f102a 0x16241118595114e 0x88c49c41d383a6)) (q (w 0x91c4098008848f 0x2c450582ea848f 0x91c0e985890b2a 0x72c42082ea83a7) (w 0x207c35c41cb8446 0x19643e086ba848f 0xbae170830a84db 0x1df2287c10b0ccd))) (q (q (w 0x17240ef83c3086a 0x24941ce82f10b96 0x1d622cec2850b52 0xe5c3a447c18452) (w 0xbdc17985ad03ba 0xaa22d6c967115a 0xe7439542a98aa2 0x10d42d485a71502)) (q (w 0x17242e583c30b52 0x28cc4e985048aa3 0x133c2238a728e57 0x280a3edca6d0996) (w 0x205623c85810bbe 0xc2d2831d1685 0x156c3ef861d072a 0xbc40de85a6863b))))) (q (q (q (q (w 0x108c12741bd8512 0x101c18e44238b96 0x2ad421182cf0812 0xe5c1cd42cf868e) (w 0x171a18ec3950b4a 0x1be21cbc5cb03d2 0x17845c8439b96fe 0x185e0d886168847)) (q (w 0x1e6a3d0c1170f41 0x167c1fc479b824e 0xf661ec874087f3 0x24d214fc481053d) (w 0x2dc004452d8a5a 0x229e05a893e8e83 0x150249ac5851695 0x264c49b45418b2a))) (q (q (w 0x14962928a40926f 0x24e636585270df5 0x24fe34d85270d49 0x1c024e9c98d0d0d) (w 0x1f0c34c4a0b8fca 0x285e1728a20941b 0x169a510c7e50d51 0x16a2514c28f1672)) (q (w 0x10043694435886a 0x28c61f28ac49457 0x6c40d985671509 0x15ce2b986ae9483) (w 0x2212527c8a90315 0x13243ef81e9077a 0x93a538c5cb0b8e 0x14d4398426584ca)))) (q (q (q (w 0x268a29ac59309c6 0x1b52398c58f096a 0x136a539c4010086 0x1b8253cc3f10966) (w 0xefc57246e194e6 0x37c07085a8877f 0xef41dd85c681bf 0x7840f4850a81c3)) (q (w 0xdc4495836e94e7 0x93c406823686e3 0x24ae45a84de901b 0x29f626e83a309bd) (w 0xdba135c26b055d 0x14a443e4a81950e 0x8d45d5823890fb 0x1cee231873a951f))) (q (q (w 0x1862558c58b1061 0x15b447d4ab59092 0x100c2028a8691f7 0x2dc4e24a878826) (w 0x1db6111876c938b 0x2255cc0190011 0x1fb44e28ac194b6 0x2b76059881a958b)) (q (w 0x10a256fc2c312dd 0x14842754ae38b1e 0x2236438888c89d7 0xe5a484c2071211) (w 0x12345444ae5892e 0x2bf619c841695db 0x133a555c05b1555 0x152455b4b0d87c2)))))))) (q (q (q (q (q (q (q (w 0x2822326c64d070e 0x2542504c35f0966 0x178c1fc49518b02 0x6d43c885f887f3) (w 0x10c428885dc8bf3 0x259c44a87488a23 0x24841c349679196 0x16b62d684d09243)) (q (w 0xbd40ed81df0a15 0x236c26441df94e6 0x127c503450b88a6 0x94447f850891b7) (w 0xb0616085f491ff 0x13222fac45312a9 0xe341be43b98772 0xa341de89f686fb))) (q (q (w 0xe4c11b85cb0b8e 0x132404e84130806 0x284433f439388a2 0x133c0dd8aca877b) (w 0x2274436888914da 0x43c17a8843123e 0x56c52741bb8596 0x247e5bd838e913b)) (q (w 0x1cba4aac291046d 0x1e7c34a4a4f8962 0x9061208694956f 0xe3a1ccc3990f29) (w 0x1f323cac8090ffe 0x167c2eb47ff86c6 0x1b62565c58d1013 0x26240044b1788a2)))) (q (q (q (w 0x2cb62378afc9643 0xdf24c4c0b71311 0x292c0f54b318972 0xb540f1855b02ca) (w 0x59444d81ea9673 0x2d0e16a81e30ab6 0x167c25c80d30e99 0x2d2e13e85a881a7)) (q (w 0x6b25abc7e50dc5 0x944127826503c2 0x279c31e8bbe96bb 0x18f44b58bbe96cb) (w 0x2d9405980b70012 0x2d9e4c5868e96cb 0x1a1c5b7c4570b51 0x1bfc5b2811916eb))) (q (q (w 0x1ef408c869096ef 0x1a1a348c6510d1e 0x194422b868f0fd6 0x1b8c31e86f30d22) (w 0x1b244ae86d716ee 0x220c37146918dfe 0x1b241db8749080e 0x105c18b84ee8fd7)) (q (w 0x1c4c38087eb13ea 0x4cc44e84ed0a8a 0xa3c13e84e716c6 0x1a1c08c87bd0d1e) (w 0x1b2437f86910522 0x1ef6364863d0de6 0x11fc0018b0704a1 0x227404c809f0c3a))))) (q (q (q (q (w 0x1fae29781330c76 0x189c2098399064d 0x63c46a82330262 0x28d437c81611532) (w 0xfc026866d0012 0x1b245b080c50ef2 0x9f414787eb089e 0x1be2193c4010dc6)) (q (w 0x9440ac81610a6a 0x100437183270146 0xa3c3f586f30d92 0x1d4411c432784fa) (w 0x7840af81870c32 0x1b8a0c3c24f04a2 0x1340048a351022 0x61c0518b61018a))) (q (q (w 0x92c36483270736 0x60c14886870232 0x9f414787bd0dae 0x46459486ff0d22) (w 0x1bfc34882910d0e 0x28d41ad848e830f 0x16042bc83b4864f 0xc9c37c85250de6)) (q (w 0xe9c03489870d1e 0x3cc07783ad0766 0x1a1c08c82ab0902 0xe2e1c58231013a) (w 0x2d0c0d6849f15f5 0x2dcc5cb868e8737 0x1c0446082990b32 0x3742d182ef0736)))) (q (q (q (w 0x1ccc37c42998232 0x2d7405182990737 0x1b8c2d182ef01ba 0x1ee421442998aa6) (w 0xe9e228859306b6 0x93c12881e10f05 0x12341c9870083c3 0xeb6217842b0b1e)) (q (w 0xed65a18abf0e91 0xed438087b90e45 0xe9c37c81e10146 0x104c2028403002a) (w 0xa64343845104f6 0xe2c11c8237037e 0x154c37182310722 0x163c45e8b308533))) (q (q (w 0x15d428f84fa8717 0x10b437980290ad6 0x28b424683230006 0x1c045a18393076a) (w 0x28c1d689070716 0xc5c00a86f903c2 0x4b40df827b074e 0x8dc20984050806)) (q (w 0x1b8c04e84510472 0x24c406240158aa6 0x28c43541bf96c2 0x28d43f186f88647) (w 0xc8c4f381bf0d1e 0x241a1d3c5530dc6 0x163c51a89910716 0xe2c08c81be8717)))))) (q (q (q (q (q (w 0x6fe17785530dc6 0xae444388630ca5 0x163c0df80a3049e 0x4641d387011182) (w 0xbbc14c80150d0e 0x562a986e30b46 0x2dc05987270011 0xc5c51e8b66837f)) (q (w 0x1be431e841b0de6 0x1b5c2c181bf0e66 0x562a986e3002a 0xa662c784b90859) (w 0x563648015030d 0x2c641f98b31071d 0x61e375879b0b1e 0x118c23389d30dad))) (q (q (w 0x136c1bc80cc8717 0x1bfc09384af0716 0x2d9436b437981d2 0x1c521c5c291131a) (w 0x241c1c586870f4a 0x1bfc0c3870106f2 0x49c074835b06ae 0x118c39741878dd6)) (q (w 0x2c643c5882d123e 0x1b8c20086d71416 0x61e3758127030e 0x202c1bcc2af037d) (w 0x293c38087e50dc6 0x12bc5ab438b88c6 0x118c52787010716 0x28c43587008717)))) (q (q (q (w 0x1004371880b1246 0x10aa1c5c38b0dae 0xe9e38083230f4a 0x2c643cd83f3123d) (w 0x49c20086e3074e 0xe9e37581870716 0x1bac58c878b123d 0x12cc1bc8724875b)) (q (w 0x79a1bcc7e50dc6 0xde41c781e788de 0xe9c36b83ad0e02 0x1bac09381870716) (w 0x2c5200ac6c9002a 0x100436b8a1f104a 0x49c3f68ac50dc6 0x61e36480150d2a))) (q (q (w 0x142c3d783b906a5 0x10945dc8ba1080e 0x162c12588110932 0x1a3c2a986ff0d2a) (w 0x1b8c30886d7143e 0x1bac00a86950d92 0x162c5374353830e 0xe2e22b868686f3)) (q (w 0xe9e1a98ac50d91 0x10aa1d6c0b31315 0xed61ae80b7128a 0x21a4380858f0ba9) (w 0xc1c3cf82fb03ee 0x51411f88fb0342 0x11441d683b50012 0x46450f86870dae))))) (q (q (q (q (w 0x2e3434a81050dd6 0xd4c0c380150d92 0xed400443b9874e 0x287c1d686870dae) (w 0x51408286eb0232 0x1b241dc8303047e 0xd4c0c380150d2a 0x17bc36b43b5874e)) (q (w 0x1c0424f863d0773 0xd6c43e86f887e7 0x17bc2468ae3068a 0x1a3c082863d0dae) (w 0x464343810507e6 0x217c11f43f38dd6 0xa96152889f0e5a 0x2362233c88d0bdd))) (q (q (w 0x119c36b81bf0532 0x13b42a385450c3e 0x9fc11f812d113a 0x1a1c37586ff08ae) (w 0xa9437f84571206 0x46434381050dd6 0x1be20dfc6f3101e 0x193c1a2835b0e56)) (q (w 0x123424e861b055e 0x1b5c2f7887103ea 0x6fc2c2858b0dfe 0x41437586950b8a) (w 0x1bcc40781190d0e 0x584051839a837f 0x1c0416b824d049e 0xed434783f3037e)))) (q (q (q (w 0x540c38353074e 0x255c1dc40158d92 0x97c38082fb093e 0x41405c859715de) (w 0x46434386950446 0x126447886fe830f 0x4140c386e30aa6 0x1c020c3c1190d0e)) (q (w 0x61c35341bf893e 0x1bfa0c3c6eb002a 0x239c3ae43538eea 0x2e439984610c72) (w 0x1a1c1a985530dc6 0x5435386c90232 0x1bfa0c3c1870dd6 0x1b8c2a984990222))) (q (q (w 0x239c00443538dd6 0xd4c05c8aa508c2 0x46402e866d0d0e 0x1a9c36481870246) (w 0x1fb43b84187802a 0x1f2c3438ad706a7 0x1b8c2a986ff0dd6 0x2744004439b920a)) (q (w 0xd4c577822b08c2 0x1a9c364839b0e02 0x1bfa0c3c187002a 0x2a7c3b743538aa6) (w 0x61c09389d1018e 0x5636480150d4e 0xe6e1ab84b307b9 0x1b941d3c4010db5))))))) (q (q (q (q (q (q (w 0x19fc200867c876b 0xc401782568773 0xf764a486cc805f 0x2bec285840314e1) (w 0x113c2d281c3093e 0xa9c49480ea8387 0x169c0e0823a87e7 0x28d40bf423b851e)) (q (w 0x52e0a5823e88cf 0x123e22784570cf9 0xfa2233c4670011 0x191436e43e991ae) (w 0xcee19d838e89b7 0x187a258c4b11595 0xb9c3f845258512 0x81c10087da8aeb))) (q (q (w 0x126408788cb05ee 0x189e1f78b208af3 0xe3a31cc0db01d5 0x1062236c46d0902) (w 0xffc075464593ea 0x47e23c811e87ff 0x1a461c789f515f9 0x1c5648680a316f1)) (q (w 0x27b2395c5611301 0xde434a47518e82 0x1d4405989ec86f3 0x1d7642e86948ea3) (w 0xa8c52d87fd1629 0x1f1a3b7c1190ed6 0xe0a3bcc7c91636 0x12ec3c0438387da)))) (q (q (q (w 0x26b433647838ac2 0x1ee613a816a8f3f 0x5640b581d90fb9 0x87c47e416b8a02) (w 0x1f2614282368f7b 0x15b41578b2704d5 0xb0615d82c084d7 0x1c721bec58f06f9)) (q (w 0xa8c34a446988d2 0x10565d284148547 0x12ec38783d30f01 0x1234508470f8b1e) (w 0x3ec07c824e8f97 0x8ac57740fb89a2 0x1de63bc86948fd7 0x70e22781c30b51))) (q (q (w 0x6ea1c1c7d10705 0x287434a41bb893e 0x1fc624a8b0c8fdb 0x10e61c684b90871) (w 0x132a113c2270d29 0x42433e480b888e 0x217e3f2869c90bb 0x1e6a431c9111249)) (q (w 0x4fc34a4869916a 0x8be118822e827f 0x1a52122c2450d29 0x90c34a425f84be) (w 0xa5614a86948487 0x1a52150c2a10d29 0x161434a423f847e 0x162e2c586948b0b))))) (q (q (q (q (w 0x1a522c4c5890d29 0x88c34a4145828a 0xade11882b68447 0x1a52112c2250d29) (w 0x53434a4147828e 0x5460a88694829b 0x55a0a9c23102a5 0x8f434a41578462)) (q (w 0xac61588694847b 0x1a523ccc7990d29 0x1ff434a429b8536 0x201640286948ffb) (w 0x1a523c4c7890d29 0x1f1c34a48239046 0x92612486948f8f 0x1a522edc5db0d29))) (q (q (w 0x22cc34a488d91a2 0x22d647786949167 0x1a52412c8250d29 0x1cb434a48999132) (w 0x1f563ea86948e5b 0x1a5245ec96d0d29 0x26d434a48d192d2 0x20a6414869491ab)) (q (w 0xad246bc9d90d29 0x272c34a42b58462 0x6560ca869491cf 0x1a523b0c7610d29) (w 0x287c34a451b8a36 0x7ce0f9869491df 0x1a52409c8130d29 0x2c3c34a48fd957a)))) (q (q (q (w 0x216e42d8694923f 0x1a52494cb410d29 0x170c34a48199032 0x24c658286948b87) (w 0x1a524a2cb2b0d29 0x24cc34a4949963a 0x1c1e38386949267 0x1a523a1c7430d29)) (q (w 0x2d2434a47538ea6 0x24d649a869492d3 0x1a524b6cb450d29 0x269434a441d883a) (w 0x1d2e3a586949303 0x1a5214ec29d0d29 0x253434a495792ae 0x16fe2df8694929b))) (q (q (w 0x1a52118c2310f75 0x72c34a45af8b5e 0x74e0e986948397 0x1a5239dc73b0d29) (w 0x23ec34a476d8eda 0x23ee55886948f77 0x1a520a5c14b0d29 0x1dbc34a42a5854a)) (q (w 0xb34169861c8d2b 0x27c11b476f8006 0x138607b84e0930f 0x12dc17085e31341) (w 0x10ee21d80d89343 0x137c1f687d106f9 0x161c20a437d896a 0x149613c8524882b)))))) (q (q (q (q (q (w 0xc9e1ad89bd064d 0x18d44e1887b057d 0xdac00a487b8226 0x1e5432b8416934b) (w 0x195e0f384190ad6 0x12bc21680910881 0x15b42ae8657071e 0x79e0f384190ad6)) (q (w 0x118c1c780b30e49 0x1ae2220c1e708de 0x1c043498657802a 0x155c441836b0d4e) (w 0xccc00480350736 0x157415785970836 0xfb448387250966 0x79c2378463071e))) (q (q (w 0x217c36d40358882 0xe6e4fb85c883cf 0x11062e58a9b0b91 0xabe15784710489) (w 0x912237c1251279 0x24aa238c56b0aee 0xa43b744b3896a 0xfca014c405049a)) (q (w 0x2a412843f38362 0xe8c397415f82be 0x3122aec4b50f36 0x74036472f816e) (w 0x15261ce85488edf 0x85e10b81230615 0x132c1f284930c69 0xb04301479589a2)))) (q (q (q (w 0x180e15882428583 0x7a60f281e90499 0x152242fc2270485 0x6ac57f8ac30266) (w 0x13f40ea80228a93 0xe8c244414f829e 0xe8e02186e283ab 0x24ae2cc85d1167d)) (q (w 0x18843a483e3041d 0x202c46588f903ba 0x218c3c982f314da 0x1264142810f12be) (w 0x26b60f485c89017 0x93a015c02b02d1 0x6e411a41698572 0xb5c3be85c88373))) (q (q (w 0x124397477d895a 0x26d64fe82f28e5f 0x237445c83c30c7d 0x129425683868c7f) (w 0x259e08789669173 0x9e1268027049d 0x121c00f83a907fd 0x124c24e896687ff)) (q (w 0xd462af8350890f 0x278a249c09f1485 0xd54296449d9592 0x18b409d8001001e) (w 0x100c1c3861b0c16 0x17945e0400f95b2 0x14b607486328277 0x1c74296413b8276))))) (q (q (q (q (w 0x28fa09dc13b1666 0x51411f452d879a 0x1bc03b81b48bcb 0x15341c7406f8712) (w 0x259e166871e8c5b 0x6bc1e583cd0e31 0x21dc2de43cb8362 0xb544d643cd8b76)) (q (w 0x18dc1f589b28b77 0x156425383c487d7 0x1ebc2d440e181c2 0x16f64488794878b) (w 0x1c663ed889113e5 0x1a72291c5230b35 0x2c5c344459b9202 0x1eb434e4795891e))) (q (q (w 0x14545a885188f5b 0x2406546868690ef 0xba21ffc3ff01e5 0x49c4b549ad8ac6) (w 0xe241c684849367 0x12b403981008713 0x29541ae842e937b 0x253441288990012)) (q (w 0x1baa412c8ef0c7a 0x162c476883114ba 0x2352412c6e3104a 0x2415182950876) (w 0x2014279858b117a 0x1d0c5b584888877 0xcc532842f086e 0x252c0648ad7024e)))) (q (q (q (w 0x13cc40283a9016e 0x10ec19e88248913 0x209637188050912 0x1a3a45ec5850549) (w 0x1f542eb41a98352 0x1df23eac4b50bc6 0x1a2c129870902c2 0x1164225845b0cee)) (q (w 0xa8c139868f0b52 0x1f543fe8ab703b2 0x94e00c87bb08e2 0x94c36d886b0d39) (w 0x643dd84710faa 0x31c06686ff0146 0x26cc0938933120a 0x94e41286e30dd6))) (q (q (w 0x90a22dc1271581 0x1baa3bec58516d6 0x94e371825308b6 0x227a22dc58f1011) (w 0x16145b5872d075e 0x15bc2be82428fab 0x51e0a3868e8adf 0x94c37581271295)) (q (w 0x202647d843a84a7 0xa8c412c48f0b51 0x764108489f84e6 0x90c3458ab704fe) (w 0x22ac37b85890b86 0x1b34113844f11fa 0x76617780090db6 0x842454c1db1151)))))))))) (q (q (q (q (q (q (w 0xbbc343827f1392 0x9fe36488a91156 0x9fc22184f30f29 0x10b213fc6950b46) (w 0x2b1408280c10f4e 0x20242c78695091e 0x19c2060c27f009a 0x2d5434546958e26)) (q (w 0x21c4268811907c6 0x1b6c52d844f03ea 0x80c389810d0012 0x202406086950412) (w 0x9fc02b804d00b6 0x306129868f0dc6 0x1c21d889f047d 0x20144124007825a))) (q (q (w 0x1ff400d82730546 0x7d4003800883eb 0x1e347803f0326 0x7d6265848d14c9) (w 0x7d2101c2a3047d 0x1224024848f1096 0x64c0968203000e 0x1b8c060803f0d1e)) (q (w 0x89c122400784a6 0x1c29986568183 0x52003c68f05de 0x233c0ec41f58a66) (w 0x7d4498812d031a 0x1ff44ab805f00f6 0xb840ac82b90542 0x1db44468af305be)))) (q (q (q (w 0x1a3c35382230172 0x1d0c430407b807e 0x19da0c6c3e70992 0x197c0c689c90546) (w 0xcc3b6869b0b36 0x2dc24480490062 0x1aaa018c5a300f6 0x19dc0e185ef0f66)) (q (w 0x2cc52d81050232 0x15c21d80090d3a 0xb7c233407b809a 0x1ec05c876d111a) (w 0x1c0188057009a 0x52a003c2530dc6 0x130c0c340318542 0x240a03dc25306d6))) (q (q (w 0x162c24483790f5e 0x2dc04880088297 0x52e0a586d6831b 0x1bcc0a88903047d) (w 0x61c00488fd089e 0x130c06180b3016e 0x1e7c26841d98296 0x826082812303eb)) (q (w 0x52e0a5844f03b2 0x76606180b90d4d 0x1b3213fc79f0246 0x1ec0a543e78386) (w 0x1e12986e3000e 0x1a0a03dc31f0eb9 0x19ea0a5c6f7142a 0x212c0a5807b07ba))))) (q (q (q (q (w 0x94c00386ff16d6 0x216c41d863880f7 0x1ec08c874b12da 0x1c37f8b6b053a) (w 0x3cc2a6806c80f7 0x123426484430b82 0x2dc06180330862 0x5440a6879f0012)) (q (w 0x25b44c082490b5e 0x2dac2c281190e96 0x12344bc84c88297 0x2dc06180330862) (w 0x1d0c11381510012 0x52c5b5877d047e 0x2a7434341518f3e 0x52c3cf8151020a))) (q (q (w 0x94c00386ff00f6 0x284c380407b8dc6 0x2d6c221814b8d0e 0x5460918b6b0b0a) (w 0xbbc4608a130d0d 0x1c37f807b02a2 0x89c3be415184a6 0x94c4bc81508493)) (q (w 0xc2c42c81b482a3 0x219c3fe8031003a 0x25b439782250012 0x1ec09181510c06) (w 0x9245b585850dc6 0xde203dc0070dfe 0x2dac36b81518912 0xa7600386ff0dc6)))) (q (q (q (w 0x1ea1bcc36b0cad 0x1a3c14e89a5106e 0x1c34018875080f7 0xe3c5a78b3110ea) (w 0x1cb43ea87730712 0x54403d858f0bc2 0x1c37f858516d6 0x1e12984c30dc6)) (q (w 0x1684138818d0185 0xc2c3a2819d044a 0x80c2f2813f0e1a 0x22018c2a30232) (w 0x1ee05980b712d6 0x10c42b1856506cd 0x228a0a8c58f0bba 0x10fc06c418d891a))) (q (q (w 0x2adc17e818d02a2 0x2b1400488d5052a 0x674386830a82a3 0x1640a8823f027e) (w 0x1ec061804b00aa 0x1d4c37f8031091e 0x1ee26181951292 0x8fa0a8c10503e9)) (q (w 0x1ec38682fb027e 0xc0c52f85d4831b 0x17943dd8ab7060e 0x262c05b8009028a) (w 0x5441d6805d031a 0xc4247807b0246 0x130c0ca87530dfe 0x94c00386e30b1e)))))) (q (q (q (q (q (w 0x1ee1f386be8063 0xa8c08c88d111cd 0x110c26185e70f2a 0x2405b8a2282a3) (w 0x6361248b6b0bca 0x19ea0cec9790dad 0x6720fac6bf08a2 0x6540a884430e0e)) (q (w 0x6540ce41518986 0x262a0cec1190986 0x542138c5e50e82 0x2dac1384151833a) (w 0x544104419d8492 0x1bda0c6c18d033a 0x1ec36b87610386 0x1bfc0a887450482))) (q (q (w 0x1ee2618195031a 0x1ec48182090629 0x1bfc26185e702a2 0x1c0188379031a) (w 0x1e12986e305de 0xc5418782250eb1 0xc608c82030b86 0x177203dc0b903e5)) (q (w 0x48c55d4151924e 0x656019842e831b 0x15ec121419d8192 0x23f40c342038ada) (w 0x247c51586eb0dae 0x16243be86ff12ae 0xc32104c0070486 0x90638681b5100e)))) (q (q (q (w 0x92637589710d0d 0x1dba129c91f000e 0xc2c075870b10ce 0x1fa42e884bd087a) (w 0x1c340e683f284e3 0x107c08c82710bba 0x247c1018743000e 0x8241138225047e)) (q (w 0xa944c7893a84e3 0x1bfc1388252853b 0x1d0c1048571053a 0x1bfc08c824884a7) (w 0x7c42f082718616 0x80c3a181b50482 0x8241128007123e 0x22f413841f184a6))) (q (q (w 0x1c0f8814d038a 0x1bfa0f8c23f123e 0x5345ac88bd0492 0x1c3417187590b9e) (w 0x824112825303e2 0x53611f8007123e 0x7c637f8553000d 0x1bac34384570295)) (q (w 0x1b20a5c14d03e2 0x7441d83b10f7a 0x23440d888e701d6 0x46411f80310fd2) (w 0x740a685e6803b 0x10740f3401d8296 0x52c00e84011166 0x130200ec14d000e))))) (q (q (w 0x107c1da80318fca 0x28920a5c00700db 0xbb418541f18446 0x2c42c4887302aa) (w 0x642ed80090486 0x107c4a580cd018e 0x49c0a6823f000e 0x255c0a54019803a)) (w 0x12c52e414b829a 0x7c40a582270012 0x49c00c813f0bca 0x6611f8743003a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222652312633348),(3,12952715316),(6,468400752277233669),(7,141574414344792979826270859657666250571816),(8,802216581217963559589350285382),(10,1581128),(11,8117414157133615906949),(12,12953550900),(15,116561655931021),(19,4161200135),(20,31435871722095750559350788),(21,21460573363691889757585447),(23,104465886683271),(24,963886880704684119),(26,123709488275657),(27,13825794191),(28,122060220457095),(30,1035941177416278183),(33,16980287575),(39,60453006167588072375894038),(41,923348437818286213),(54,139652205297751),(55,515045625116864774940935815313),(61,1108003718115483700),(63,7674732831760427630725),(74,102814673191059),(77,1764713253186938012756388855652373),(83,1787980734951661572),(85,35738289086493),(87,47832447131655),(93,118209782268051),(96,134151425646644),(105,631415919036265033522105000068),(106,1153060607929049303),(109,121508518387858),(111,68721691566101),(112,572013783364001862),(113,51130847731741),(114,17281992426353354334483322461829537862),(116,139103322169537),(120,66498963705999737574629509),(125,436901396831928375),(136,563003286043729937),(138,436884902009708561),(143,9445872500154033217681),(148,127008694264015),(151,1764713253186938012756388855562244),(154,1144000075715584033),(157,16980385985),(159,95119098552372),(162,92919806599220),(163,125905154768936),(167,73752924623199418167918725),(168,5172633493308243056726681073467526),(169,774711505958502453),(171,1026915284114505781),(175,3691323399),(180,12818243606),(181,42207978913407579308308911862795526150),(182,436899197472735261),(190,8560329705974398378119),(192,1035927981732978822),(195,15033966664),(198,106112939597959),(202,1108003715900579975),(206,135254359851143),(212,1044931881580167208),(214,37479061866046405432614940),(220,32988906004525),(221,8523620417),(222,68723839320109),(223,17046446175),(225,69827377766485),(229,9076897068139576213556),(232,515044718533180521813973803150),(233,127008962437172),(234,9298167940976811319452),(236,118208238518326),(239,3837386676580475330592),(240,31131979925111421794402308),(241,3691372559),(243,1144030865799176276),(244,7449534511),(246,7637857377803532640389),(247,14429716612),(249,1107986125392363572),(250,7822320292946741272648),(253,139654017433791),(254,16040902799),(258,4362461201),(264,2361444477154332344336),(266,571992890830880815),(267,869299194305044625),(272,12214321174),(273,12282388532),(274,12550823988),(275,12013690932),(278,8523427206779434082451),(279,837769598262722613),(280,623988277804234894565610455093),(285,68723033874452),(286,134702859329588),(287,12617809972),(290,134152365310004),(291,105562780344361),(292,123155772317783),(298,74357129229051205103542439),(299,104465886920854),(303,1107989974219931700),(304,3099179117818564100100),(306,33539064520726),(309,633902378212016725990781411528),(310,1135012669683114037),(319,64987142371185303344521270),(329,1382787773731729926178481583623920207272230918),(330,106115557187636),(332,140202431144086),(333,103915527053364),(335,9445872489157440684189),(336,106115557072948),(337,106115556941876),(340,9445872497405053116589),(342,1130521714037350462),(343,999917328065134644),(344,139100905775156),(346,1135012671898640437),(347,9298010295745312423989),(351,1819524072808636460),(352,247607655226182268162763169796),(359,2576175538225112369901912153579564),(364,1139527816598519836),(365,35737819283485),(370,140200551833772),(373,9408708775686329204896),(380,1148557009174143191),(397,35737685065757),(398,563007133193936966),(400,14942245545809868374022),(401,10134478903),(402,468429892288323589),(403,1040449725382860996),(406,1031448024156020871),(408,2140043014223769698320),(413,1031444175261311109),(416,990909029701714052),(417,70126110207823587592184006),(420,12282036356),(423,2089338280268098717592686298374162),(424,7424169089927126147650124643893294),(425,1015895),(428,8781695141206782714022),(432,123709488226439),(434,631424986976031819071848169606),(440,802216581217963555740656402436),(441,864776896872185889),(442,134702926586022),(446,9445881507353758081184),(449,70126220946838673094656133),(450,131407076188334),(451,224306412503116),(453,85770296369245),(457,38386973864499873858363421),(458,468425493705203782),(459,8523595823),(460,8389238853),(461,38387453461827544915828780),(464,9408884439714182652111),(465,16980295893),(467,139652204838999),(474,139652339761278),(476,117661972529180),(478,7895909078422180773973),(479,8523472967),(480,4095645602710534299716),(482,134154713800764),(483,495453140528390231),(485,77380661420828678753353901),(486,77380587633871626777886892),(492,1148536116372226191),(493,1765472083670319150),(500,31435797957651749791137808),(501,17281992423875962987930555386316767248),(502,123709689569481),(503,118209782145156),(506,1035937878343753792),(507,1148557008301646014),(508,1148541614736023735),(509,554659404659050867546205044872),(511,5111721881338268821715183635505292),(517,1787978535861387282),(522,1031445275578376398),(528,127008023060663),(529,1148557007093506231),(538,68725852823612),(540,9408947489558740263112),(542,122608030015634),(544,4685936907269448351788),(548,69520835587228885514117270),(554,436891499951816733),(557,9445881505704759189694),(559,29017651170518961356374044),(560,13490110597),(562,68723033874473),(564,16980336853),(566,139103053660317),(567,15100682373),(568,16577232948),(570,53330676514871),(575,17531453724441157293981700),(577,9408979014756534509774),(579,309516445693121229664322945089),(581,436900846606229533),(584,1824027674583752780),(585,55531041890309),(589,572010485164662857),(590,3837359667078278750276),(593,222657480679500),(600,9445881510652964200638),(601,9445881507353758130336),(607,1144037465621504206),(608,117661972742198),(617,76473782561664169179316385),(621,139103255052384),(624,8523096087),(628,7858875980883658506277),(629,59380540940356),(633,14765695028),(636,1062977070777794724),(639,69822679736361),(645,68725987065933),(647,1008885487811174433),(648,5172633493308279950223074225610902),(651,1139528366354497600),(653,959376683135295540),(657,486445391383535689),(658,1842040971433844782),(662,9076843046387410673871),(664,454910296507981865),(666,1040457422434017446),(672,71939609689777462985670839),(676,13429792686745225437225),(677,307040565540668896883660668964),(680,4686036000755103023164),(681,2072663),(682,138554371571901),(686,1148541614467686593),(692,123708816728197),(695,15235252276),(697,117661972824128),(698,1148544910854865071),(700,37782510923160765480796201),(706,16980549684),(708,16443547700),(709,16443416628),(718,4686036000755103023157),(725,563003285440045109),(726,309514329667076999896604573728),(729,139102583783488),(733,8523276335),(734,1824011181573611552),(735,134152364466228),(748,1153061708313116862),(749,963868736682508340),(756,727940178971566247381821734952),(758,3099179116718851145732),(759,436900846605959197),(760,218254266122244),(761,38085000704541797860720684),(762,563003285574385741),(763,37782437095644926365024262),(764,77078024051996351167578284),(765,727940178971566247382023061544),(766,3350805),(767,3318043),(768,3350811),(769,1139544858089988148),(770,3219749),(771,14905261974673376526368),(772,30225359338369546704797702),(773,3350821),(775,3252519),(776,1753173),(777,3350823),(778,216057927548972),(779,869289845570257029),(780,217707194990636),(781,216060075294796),(782,222105241501740),(783,224854020571180),(785,572010485097168925),(786,1040435979809554582),(787,1040449723704688772),(788,3318085),(790,1139541013222342862),(791,3252551),(792,3318087),(793,1753300),(794,222657145061452),(795,217709342736460),(797,55528894308372),(798,15369674953),(799,2576135920818977133846715372519468),(800,5839003703),(801,9445746381771072979101),(802,134154714464413),(803,990909029500248200),(804,4575283472122610548780),(806,123315045737117300424278060),(808,55529364168745),(809,1148540514956067020),(811,589888),(812,1134992872366907445),(813,12885696545),(814,140202699579596),(825,32946770778245046251143196),(826,12885614647),(838,8523260544995784310824),(840,981901830580838533),(841,69826370871351),(843,1035946125218472070),(880,139103657705574),(898,35738154885149),(900,8523595831),(902,140200686117036),(903,1153061709319692495),(904,463922444504735766),(905,8523620407),(906,69823657405496341939363895),(907,1819489987679600669),(908,309514329076704617347842146336),(909,9408911456361728368806),(910,16980345045),(911,5838979127),(912,9445881522748330311893),(913,140202632470678),(914,1013428127551529110),(915,134154714423429),(916,28715308972093318854197292),(917,9445881510652964102334),(920,140202833797255),(921,127008023060630),(922,436895897662758932),(923,139102516781257),(924,77380661434362020106969276),(925,123709756710964),(926,16913375373),(927,69825297129527),(931,77075773310486788989911072),(932,3320765255823988736044),(933,139098758209588),(934,968384434159108228),(935,1148522370866495638),(936,127008492937348),(938,16980287645),(939,1044947826982305928),(941,117111747322013),(942,846733911328849972),(943,88521222914112),(944,4612140932572992053300),(945,633901771608649527650731720724),(946,1035942826683719814),(947,9335097462319832735908),(948,9076622334266440728708),(949,12953297032),(950,968374536339898420),(952,12282159236),(954,68725986730013),(955,9076897086833824587954),(956,9445881489757880590388),(957,69823350890534),(959,69823350833184),(960,9445881522749001547998),(961,77380661434359820211380431),(962,1819489987813892140),(963,76171329691790631067287748),(964,139100905914420),(965,9445746392767196111008),(966,3837377660034230853670),(967,53332488618063),(968,140204578291884),(969,562985691106377760),(971,8560329707622524969126),(972,1098981675453677620),(973,1148541614467711169),(974,436899746289295377),(975,109960827248721),(976,990895282651799685),(977,5192928283521803732410460347547836),(978,14966317111),(980,35737819201558),(981,77380661434359820144066734),(982,7822239228153448603702),(983,16376307805),(984,62870636653085369849487502),(986,463926292795432998),(987,4362526758),(988,2068966730215651793863039443591174),(989,16845668404),(991,69826370822199),(992,860288146155643045),(993,8523538497),(994,42374213577182033815137236869893505158),(995,9445602264931716177972),(996,68723839246356),(997,122602056753181),(998,77077544414117043620905126),(999,123709353918621),(1000,1040455223679312073),(1001,118210789040275),(1003,106115557081245),(1004,68725181521949),(1005,309514329740787404001386004512),(1006,76775866388575340004229286),(1007,38387490413869084560539692),(1008,8560329707621518287023),(1009,69825901027369),(1010,8523538487),(1011,9445602261084499345565),(1013,1148524020133707923),(1014,123709353599028),(1015,14294949957),(1016,436896997912944672),(1017,468430991934431270),(1018,14832083004),(1019,74357129229024811522252838),(1020,9445602261083425579153),(1021,1148524020133937318),(1023,631419243840523382536120090759),(1024,9076843046387410083975),(1025,75566055071195377488330898),(1026,14295793716),(1029,4612122915424361160744),(1030,77378373619154899574112276),(1031,15301681193),(1032,12214525975),(1033,125906363392052),(1034,77078356160945324436471965),(1035,38386826159930250604445725),(1036,1040435979809374260),(1037,140202833797270),(1038,117659959222405),(1039,79169199677481),(1040,722987209224391705216009207848),(1041,1148518521837371444),(1043,6494006103054195196039),(1044,139103322153012),(1045,35738154770449),(1046,140202833862860),(1047,9445881518900173586611),(1048,134154713899141),(1049,9297978754048064987190),(1050,9298194926832661831741),(1051,13422633001),(1052,563003284903239712),(1054,819740900598399009),(1055,16980386005),(1056,1148518522240204950),(1057,69823350931488),(1058,69823350874141),(1059,633902378470275642222282490038),(1060,14647138180724011745284),(1061,85771571437601),(1062,15436906601),(1063,900819985864597567),(1064,633901773896676371514936492245),(1065,68723839262749),(1066,454914145604149268),(1067,120960574595205),(1068,7047444454062500708488),(1070,954848889419759649),(1071,134153036259380),(1073,562985691106353184),(1074,6715317451105015078933),(1075,106115355779217),(1076,1148541614467702977),(1077,8523276310),(1078,69825498669118),(1079,53332488708128),(1080,53332421550112),(1082,9445881522747390746814),(1083,5172623585556725316543522345894022),(1084,7637744768020833730696),(1085,2576106207235092483328596299292701),(1086,56629546901545),(1087,69826371133495),(1088,100616052473988),(1089,140202162643145),(1090,4095636594410358423596),(1091,9408979023552426025150),(1092,8523595835),(1093,8523620411),(1095,76170591646364754343493792),(1096,53331616145440),(1097,125357748953229),(1098,468430990457823264),(1099,9408965508355497582782),(1100,117111478329396),(1101,8523227183),(1102,468404600970747940),(1104,125357009575977),(1106,127008492937417),(1107,118209782218887),(1110,68725651284027),(1111,563007134804582473),(1112,468430992605569056),(1114,1026937826451808308),(1115,77380661150554969770549318),(1116,224308895670348),(1117,69825297129531),(1119,131406069620886),(1120,141295700901952),(1121,8781695141208057897161),(1122,1013431426489106636),(1123,572025876515348512),(1124,108312969494662),(1125,68723839295520),(1126,631425591586592153365460287678),(1129,12818833502),(1130,118207835955252),(1131,117109935079476),(1132,9298258014618626203804),(1133,69825498521617),(1134,4021840617514677665836),(1135,1040437629076996246),(1136,121504558489632),(1137,1819489987478298665),(1138,571992889958408224),(1140,314465183056012789434441646124),(1141,8560329699926614810760),(1142,1099003667699794052),(1144,563003286043754525),(1145,134155050066126),(1146,70126220825214540153864254),(1147,1013427027972497541),(1148,213859374194732),(1149,117107183362100),(1150,4612140935321771122740),(1151,74357129228999522687311910),(1152,702612125109485621),(1154,14429905056),(1155,981902929958609095),(1156,562985690569449504),(1157,70126110207819738898301060),(1158,69823350890518),(1159,70125962606845551457730696),(1160,59927746158624),(1161,8117490733720645378193),(1162,139654017458350),(1163,3837359659931050475552),(1164,8486204904174585913399),(1165,8412417927879613489207),(1166,56629211357231),(1168,15053011595139129942092),(1169,140202431144134),(1170,68726725025845),(1171,1076486768202145926),(1172,9372054009105486102580),(1173,77078356151934826311049399),(1174,7084369465202650300469),(1175,1108009218089869462),(1178,77380661434346622783094836),(1179,9076834030390317678742),(1180,1135033563357347945),(1182,10738606213),(1183,1035937877672665142),(1184,9371905325438677262389),(1185,74357424376957485041500294),(1186,9408852893622244474932),(1187,495453140528062511),(1189,1310855),(1191,62870636653085369849487496),(1192,9335178527112722612397),(1193,571986635831251618216702820497),(1194,68723033743380),(1195,117110606282804),(1196,91816201084998),(1197,6752080344761731047497),(1198,68725986992188),(1199,53332153073729),(1200,87970997739653),(1201,134155519828125),(1202,563003285842878496),(1203,5838954551),(1204,95668518756404),(1206,139099228053556),(1207,35738288988177),(1208,68725987008541),(1209,120960574890117),(1210,4362526742),(1211,10133970999),(1213,562985691240636445),(1214,1013431976714305617),(1215,69823350775825),(1217,46733606690845),(1218,617050328453922884),(1219,46733271146501),(1220,15503908999),(1222,68725181423645),(1223,1148557008569901247),(1224,135254360244371),(1225,135254360318102),(1226,15101075606),(1227,1135030266232430748),(1228,16376307917),(1229,140203236450511),(1230,125909182619853),(1231,7674777889197983408261),(1232,9408852901320436670624),(1233,135254830145671),(1234,1646785),(1235,53330676473904),(1236,135254359990407),(1237,572010484829003831),(1238,77077839584536922911359158),(1239,138003609215111),(1240,1153061705292841117),(1242,35738289020960),(1243,571992890830938160),(1244,9408979014206107541697),(1245,77078356178959722744570049),(1246,4685828813179796537361),(1247,1153045214564843713),(1248,68723839246372),(1250,118210990178439),(1251,74357424408490929240473734),(1254,53330676531260),(1255,13490077833),(1257,85770296270901),(1258,1148524020133838998),(1259,139653010940109),(1261,9445872506202152755387),(1262,4685941422415088787524),(1263,14899929271),(1264,9335178535360133562461),(1266,1837521980522930254),(1268,14295203927),(1269,562985691710398496),(1270,127008492937366),(1271,139654017433777),(1272,1040435979809603750),(1274,121510330744989),(1276,572017632795746351),(1277,88859885128351824077979671),(1279,27203967239144242988359686),(1280,15436677225),(1281,77380661434359821083853020),(1282,68725651185709),(1283,53332622778385),(1284,1040455223410811063),(1285,17046364215),(1286,864791192536801334),(1287,68723839320093),(1288,53332622876701),(1289,69825498677277),(1290,69825498619933),(1291,9408947465916823994534),(1292,1153045212618539184),(1293,69826371133527),(1296,1135007170179334231),(1299,77380587534779238151618717),(1300,8389042221),(1303,1148557009173881015),(1304,436895898267099168),(1305,56631627399206),(1306,127008023060627),(1307,8117526769116613181597),(1308,125909182619805),(1309,14942326625993236824068),(1312,77078245408419438575182007),(1314,9408979023553500029150),(1315,56628540153878),(1316,33539064520742),(1317,468430989786751023),(1318,495453140528324681),(1320,9408979022453182750898),(1321,118207634522244),(1323,121502545084448),(1324,1148538315932745878),(1325,14429716627),(1326,15101075592),(1328,463924093772177430),(1329,139652338819167),(1331,15302459497),(1332,1144031959606591520),(1333,123709689569425),(1334,53332622811168),(1337,468430990793498671),(1338,126452360929359),(1339,30829305680793252013326340),(1340,8302025743298712567953),(1341,122060220588179),(1342,1153045214564819104),(1343,122060220399751),(1344,2109593453679396780227621541707782),(1345,46733271146525),(1346,9408965508355497320620),(1347,3394583758416736583686),(1348,563003286044188737),(1349,1022421581635739802),(1351,238716071434231814),(1352,963883583378350217),(1353,9076870068535266394247),(1354,1108003718115508390),(1355,56629010030633),(1356,463901001410486280),(1360,1148557008704118973),(1361,69823350833181),(1362,14429610120),(1363,118209782218888),(1364,51682885550135),(1365,110511455912081),(1366,118210252169382),(1367,1842007985816510510),(1369,572013781887410217),(1370,232759024215713978697287647236),(1371,106115557081140),(1372,90719508308102),(1375,69825901371471),(1377,68726724976693),(1379,120960574365829),(1381,9445881510652762874046),(1382,5838921766),(1383,57181517373487),(1384,2398355985748178935849),(1385,240187571441019951737509085201),(1386,905332389907071057),(1387,12953297046),(1388,468429892288585764),(1389,436884902143926289),(1390,140202833797267),(1391,35737819226129),(1392,292768063861006357),(1394,69825498636335),(1395,68725584339004),(1396,68726255263789),(1397,123709890871453),(1398,1004371442890612801),(1399,1148524020133937302),(1400,1130504121851306078),(1401,106115691372716),(1402,9076667379610442629270),(1403,1310743),(1404,69825297080375),(1407,68723436593188),(1408,217707664891948),(1409,46732801286149),(1412,1148557008100139191),(1413,238715522013962260),(1414,436900846203641888),(1416,418870503634346005),(1417,7121168344774156394517),(1423,9445881489759759859872),(1425,563009333223759925),(1426,1819489987679658030),(1430,123709353992325),(1431,123705863176220),(1432,9445881518899636953303),(1433,139103322218702),(1434,141304358772860),(1435,9371648620262064889941),(1436,572014334193360943),(1437,15100813376),(1438,162184005533772),(1443,7121298999746992775313),(1445,68725651234869),(1446,1148557008704381135),(1449,37782363340203724858834988),(1451,14362337335),(1452,1153027619291512989),(1455,1076464776828543126),(1456,110511657238661),(1459,13490110504),(1460,436900846203306001),(1461,139101174472756),(1462,12282232979),(1463,68725986787357),(1464,19647295310230786880356356),(1465,9445872513899338244253),(1466,85770296369212),(1470,126447528517671),(1474,124807321936022),(1475,12214526017),(1477,83021651255351),(1479,139103053717710),(1481,9408979022453518598337),(1482,14905261979071758606377),(1485,5963285945831363350983996258435077),(1487,69822218338743175975985174),(1488,51682885427207),(1490,1031444175731146949),(1492,8264843976389180268597),(1495,55528894210053),(1499,2069038538596317162344790530261031),(1501,105565935550637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x764a58ab90199 0x26645d283f103a1 0x235c11e81550836 0x1a0a5c46f0e76) (w 0x7e40a5840103ce 0x2adc3bc88670f8e 0xa8c003841f0bb6 0x252c00c82950542)) (q (w 0x17a0a5c127018e 0x49c52e88fb1296 0x55620086d6829b 0x52c0a6c14d000e) (w 0x26940a6414b934a 0x135c037838e829b 0x14447684f3133a 0x79c2c58a5d0e76))) (q (q (w 0x178c182814d0802 0xa8415180070296 0x26940938019052a 0x2fc28d806c80df) (w 0x252c0638007083e 0x25144d2806f024e 0x922036c12700de 0x645b586ff0546)) (q (w 0x2dd2036c00700da 0x2dac37f82a304e6 0x297200cc6eb0032 0x2c405a800911f6) (w 0x49c063801900da 0x1c20086d70032 0x66025868e800f 0x185c04383cf00f1)))) (q (q (q (w 0x14409181af043a 0x1b642885b88097 0x1be351863d0d35 0x163c4d489d50d4d) (w 0x95a0a5c009016e 0x1234353814d91a6 0x52c38089a31352 0x7465528009016e)) (q (w 0x61a0f3ca070d35 0x197c24f81e706d6 0x32c09386a1031a 0x165c5528009016e) (w 0x2a940a5870103a2 0x61e0d2868e8297 0x3220c6c79f0999 0x2a9400481a5816e))) (q (q (w 0x79e51a800883a3 0x241a0f8c0b91045 0x22120fcc73708d2 0x82634982038786) (w 0x9c11ec01304c1 0x23ec3314241849e 0x90e0668771127a 0x1004332893d0011)) (q (w 0x2c405a80b90486 0x143a121c1050216 0x90c0634249821e 0xe642754243820a) (w 0x166439c42538a8a 0x1a7c02184c084c3 0x1d24305882084e3 0xa56222844d13ca))))) (q (q (q (q (w 0x1a14ec1bb0d31 0x15dc12a42a19626 0xa8e08b896084ab 0x1e0a152c58f1661) (w 0x163c21c42ed8b1a 0xbf625d88a485f7 0x1fe2182c5850c05 0x16644dd411d823a)) (q (w 0x16002804a860f 0x1eba025c2850b7d 0x15ac135430d8b16 0xc562c6887684d7) (w 0x14421bcc70d08b5 0xd3407043898b1a 0x1b62c1806c81c3 0xb3a097c131025d))) (q (q (w 0x86434742cf8a4e 0x86e10d868e8433 0x1a3a0a0c1410d1d 0x84c347413f827e) (w 0x87e10f868e8427 0x1a3a1d6c5370d1d 0x14e434743cf8a76 0x6660cc868e87bb)) (q (w 0x1a3a02cc0590d1d 0x154347405d80ba 0x5160a2868e80ab 0x1a3a0cdc19b0d1d) (w 0x5c4347416f82de 0x5ce0b9868e82e3 0x1a3a0bcc1790d1d 0x50c347417782ee)))) (q (q (q (w 0x5260a4868e8287 0x1a3a0cfc19f0d1d 0x5d43474197832e 0x68e0d1868e82eb) (w 0x1a3a0d0c1a10d1d 0x60c0bf41a7834e 0x54e0c1815282ff 0x17a1f3c1830a7d)) (q (w 0xb4c3ed405f8306 0x119407b82cd01fe 0x3de0b08a9704a2 0x54a07fc44710dd) (w 0x60e27d84f5039e 0xe021f8c1770a31 0x156c4fc43f380ba 0x10e60ba8008883b))) (q (q (w 0x10ee2c8882f04b1 0x2342d484570bd9 0x10fe0f48946811b 0x2152222c22312ad) (w 0x113c56c895d0466 0xfc62ca83f088b7 0x16b2198c89b0661 0x132c26883bb086a)) (q (w 0x15405d8008886b 0x11a602e81a688cf 0x61c4f8814115e5 0x12262cb8a9488df) (w 0x2754577857b0711 0x640cd87688713 0x5dc3fd419b80aa 0x21c0168082891f)))))) (q (q (q (q (q (w 0x178c50586e2805b 0x15452e40838d4e 0x22040178008897b 0x33400d8770805f) (w 0x6e09387cf15ae 0x5dc5cf80a30299 0x220400c8008829b 0x40228b9a899b)) (q (w 0x4f2022c60f014e 0x9f457f82370026 0x68a053c6050c2a 0x5040d0413d8292) (w 0x135e57b824e8293 0x692287c2cb0b39 0x2f412b41a58032 0x264c224451182ea))) (q (q (w 0x1a82224c597085e 0x146e05180b910d6 0x34a29bc9f512e5 0x220c29b892308d6) (w 0xa143af80ee81a7 0xa1432840ef84e6 0x1d3c173817e88d7 0x2451a822b0176)) (q (w 0x32402b805d009a 0x28c12845398172 0x25606880948a77 0x5fa068c1770911) (w 0xcdc20b40398072 0x2e4224447d88fa 0x14fe15c88cc8893 0x27522a2c0550191)))) (q (q (q (w 0x10ba2a6c0b502ea 0x7541bf45779286 0x167619e841a8b37 0x55c0da822908dd) (w 0x69c0c382190426 0x2012237c3dd02ee 0x2945b845af867a 0xf461e8803c8b73)) (q (w 0x119a2dfc145047d 0x162c49445c382ee 0x89c0a382448b9f 0x61a2eac58b116a) (w 0x69a0c0c1a90302 0x176e12b825d0f82 0x8a412b816f0369 0x17ea0b7c84105ca))) (q (q (w 0x17961c386130956 0x522002c0630009 0x17e4004821900aa 0x5dc2b8857d0456) (w 0x4ba031c48f0a9a 0x52611c823704fa 0xd92301c27d046d 0x15f43e6851507ba)) (q (w 0x6bc0d985630af6 0x18c247854d02ee 0x1faa031c2e10b1a 0x30400441b38162) (w 0x67e00c8055033e 0x1e5a247c591142d 0x61a302c177075a 0x156c2e4460b8bb6))))) (q (q (q (q (w 0x2b3c39442c98592 0x1f7c2e485050b8e 0x151c09b84ec8c27 0x1a042368a2689db) (w 0xc7c3b1809d0542 0x10410842a18dce 0x25c23f878d031e 0x2274146827b151e)) (q (w 0x2ebc32881330c76 0xd9c0598a588083 0x185604e8734851b 0x144230bc12d0341) (w 0xa34401451185c2 0xa361c684b90b3e 0x243e983d114f5 0xf4600c805508ce))) (q (q (w 0x240ac853b0a89 0x102233caa50342 0x28c21640418a5e 0xae4353853b849e) (w 0x163c25c88751612 0x2d6422189008c73 0x1c0d782a90432 0x46430a86868553)) (q (w 0x14c4154870d061e 0x2152154c31f000e 0xaac3438451013a 0x1bcc31c838f0552) (w 0x18b439042a9800e 0x26e41838b8f0972 0x2eec13483cc8c2b 0x83454c426985d2)))) (q (q (q (w 0xba609d86ae841b 0xe3c42383a513b5 0x3a44ef80d509b2 0x163c1768b3307ee) (w 0x1cc44e340d5896a 0xde21d2c58f096a 0x1d441c783fd000a 0x12d4434879b0aba)) (q (w 0x17641e983a486f3 0xba1e6c4b50852 0xb8409384bd0366 0xbc596838e87fb) (w 0xb8409381b31342 0x2664462402f87f2 0x12c41c743f98832 0xbec1c744b18e56))) (q (q (w 0x133226cc55d10d2 0x13360938b6d097a 0x137c26e846307d9 0x30a26ec78b105a) (w 0x163c35380b90336 0x17440ac87f68337 0x163c2be8b850912 0x50c27b44df8172)) (q (w 0x29422aec5810a9e 0x154004462d8456 0x6a2331c0190c73 0x30a0e4c1c9039e) (w 0x2e431681cf8cc6 0xedc14a86d28ccb 0xf40ac8a3303be 0x15c42188489068a))))))) (q (q (q (q (q (q (w 0x1344267848d0cca 0x15740db858f0492 0x1e7c50080b902de 0xdc03e42498d72) (w 0x6a40d381cd10f2 0x1baa01bc0590436 0x2e40b780370492 0x17ac50084df0336)) (q (w 0x278201bc6f90d4e 0x1e7c09584d10566 0x1f62a78581020a 0xf6412a87650101) (w 0xae419d874f0976 0x16dc00482f3051a 0x6840eb817504e6 0x166403e821b022e))) (q (q (w 0x153c1e881050362 0x2e40b781430bd6 0x13f437586b9003e 0x16042a781430c5a) (w 0x2e40b785eb0a7a 0x10e2040ca0109be 0x295a095c5db0282 0x71c10d85c10f3e)) (q (w 0x1664316812b0352 0x4ae0b781c90b1e 0x10c41a28a330de5 0x122412d81590ba2) (w 0x15742c7812b0ae2 0x280426f80b902de 0x41404086eb0bd6 0x1a9c01b86f907a2)))) (q (q (q (w 0x2c433180cc806f 0x257c3714081818e 0x2984367412b8f3e 0x45c1dc89830d7e) (w 0x4aa0cdc0a30256 0x136c2d980c900b2 0x20426d85b30336 0xdc095c6e104e2)) (q (w 0x4fc3cc40378bd6 0x2e40f988230f12 0x72a0cdc5850b1e 0x16440e541c98162) (w 0x7ce0a28244839b 0x7240e680b50012 0x161435382230b22 0x1db201bc5eb006e))) (q (q (w 0x253a05ec175017a 0xe3c33683cb00b2 0x1a1c3a4829f040a 0x6bc2cc88711122) (w 0x5d651881b70362 0x148c102807d0cd1 0x1be43248749022e 0x21c444881750d0e)) (q (w 0xa942cc85a31462 0xbcc13a8983036e 0x1eac15c82f503fe 0x1b5c364858f035e) (w 0x2e40b786b9021e 0x4ac37580370d4e 0x113c44885ac80fb 0x1b2437f828515ce))))) (q (q (q (q (w 0x1f435c86d7021e 0x71c0d4407d8dd6 0x235400480550b7e 0x16244b4853d01b2) (w 0x2f40e681b1027e 0x163c05c81f100f6 0xdc15286a7017b 0xe1a01bc63300fa)) (q (w 0x11d44388891155e 0x1b2437c8a31123a 0xdc35c86d7021e 0x366142847480fb) (w 0x14f203ec07d0dd5 0x4ae0d081a7028e 0x4ac0bac1590499 0x16fc42f80090032))) (q (q (w 0x11d416181ff04e6 0x6c637f8585134e 0x2a2451884870df1 0x174a0e4c44f021e) (w 0x7240d841cd8f76 0x1f436b86c91402 0xde37586b9006e 0x17644d789270851)) (q (w 0x10d203ec58f0bae 0xffa0d8c285089e 0x7e00f895d04e6 0x13220f8c3e10f1d) (w 0x28ec0f040fb81f6 0xbcc15d87850582 0x86e4e0828510c6 0x41417980b91259)))) (q (q (q (w 0x205425982b9117e 0x177c24183f705f2 0x1aa2122c58f096a 0x9a2124c4b513be) (w 0x9ac2b288bf0172 0x120c1fb82f9048a 0x12d412485df0b32 0x20545b9882c848b)) (q (w 0x1b8a124c5990bbe 0x91601b8401048a 0x1bfc2c782490d0d 0x159413442499306) (w 0x120c1fb82f904d6 0x9a625a85df0b32 0x1b8c12582490dfe 0x91601b8401048a))) (q (q (w 0x1aec2ef870f0905 0x91601b82450ae6 0x2634343811b03b1 0x3120eccadd0cc6) (w 0x26410d810512ee 0x198c0ec86f90f92 0x1b8c142898715ba 0x1ae412280370802)) (q (w 0xf4c0a382ae83b3 0x2f424182f904d2 0x1b8c25a82fb0dfe 0x86e0ec80370802) (w 0x46c53f86390199 0x9264298686848b 0xbec05e82450d4e 0x12d410d81d915ba)))))) (q (q (q (q (q (w 0x1d41c74037806e 0x1d6016808500ce 0x1ae420080370dc5 0x2ccc50140378dae) (w 0x46410c8b1e817b 0x7662f089b10556 0xb842b381f71559 0x1a9c0fbc423145e)) (q (w 0x281c24687c48437 0x15ec0d480050cde 0x5bc3a781410432 0x6cc05c80090cc6) (w 0x1bb435482e10a22 0x1601b858f0436 0x1436581f70d35 0x5640d14005806e))) (q (q (w 0x14f412682190347 0x221c18382b90e1a 0x263c15041f78b1e 0x123425d8a110f46) (w 0x8e4139812d03ee 0x163c343809d1506 0x16642f080071402 0x14177865703b2)) (q (w 0x73a002c6ff006e 0x4640d981cf8172 0x1c4c686a70d0e 0xd2c0b3850883ef) (w 0x18740b280288437 0x27c304800304fa 0x7c45028a870132 0x86c375844f08b6)))) (q (q (q (w 0x1be40fb8a01000e 0x136401b8005002a 0x1b5c30886d7006e 0x84c38686428007) (w 0x162f189b10432 0xa635385390005 0x32201bc9910011 0xc02e86b912ee)) (q (w 0x19541a840298052 0x22c45928aaf0c62 0xa43084099912a 0x188410740298dae) (w 0x1bfc0cd86a683e3 0x7de25a89de8337 0x46c066420f8d4e 0xa135c05d04d3))) (q (q (w 0xe3a001c029134a 0x16644dc82a516e6 0x194c44b40298bc2 0x21404381fd00ce) (w 0x9d425d889684eb 0x2d1a0fec08503fa 0x84c3214275843e 0x1ee2090c1210626)) (q (w 0x11d40ed8027136a 0x1edc08782c3134e 0x1a9c28086b9051b 0xa7e3758003052b) (w 0x5dc05c85c30c15 0xa861d684e302fa 0x185c27842af8b1a 0x28c417a864903fe))))) (q (q (q (q (w 0xc7c08784031122 0x6dc36486f30b56 0x95c0b786630572 0xabc53380b90176) (w 0x1ae4375800302ee 0xec305429f853e 0xeb43cb83151002 0xabe0bb858d09c6)) (q (w 0x35214fc29f0c21 0x103c2d440d58bbe 0x35437f87c9050a 0x1b8c35c829f0006) (w 0xcd40f3429f8802 0x5e41ad83dd07e6 0x1d5c1c742b38a6a 0xf7402e892305fa))) (q (q (w 0xc14f82bb86b6 0x5dc556429f8c22 0xa7c00186a705c2 0x177421380ca8583) (w 0xc2c10c81990f22 0x145428981730fae 0xaa20ccc1190b1a 0x171446086ff05da)) (q (w 0x1f2c34342a985de 0xaa40ec82f9860e 0x76614f80030dfe 0x98425c846d0909) (w 0x2a842c083071726 0x1b22130c5e105da 0x1e7c07d41d983b2 0x6642b187d704ea)))) (q (q (q (w 0x8640a181a28333 0x66415c870d049a 0x1bcc1d6814389c6 0x2634343844f08b6) (w 0x147c0a18a668333 0xa7c00186870332 0x76422782c1131a 0xc15d86eb0d92)) (q (w 0x66603186a68287 0xde20a1c1430c21 0x50c30885e30576 0x220a1c003053e) (w 0x89409f81970ffe 0x1d2c4b685bf0ade 0x8fa0cbc2b1060a 0x138c0a384f70b6a))) (q (q (w 0x158c54941a38b0a 0x89409f8009036a 0x1d2c4b685bf0ade 0x4fe2c682b1060a) (w 0x1a8a0cdc1430335 0x766350869b11fa 0x8fa068c22301a1 0x13dc27d83ab0aaa)) (q (w 0x138c1d681470b12 0xc2d180d103b2 0x16920cdc19b0286 0x51c2c484f70a86) (w 0xaec0cd41d989c6 0x194c49a419b8006 0x51c0d183a10ece 0x3a0d1c4e3075a)))))))) (q (q (q (q (q (q (q (w 0xc7c0898455122e 0x140437986c90d0e 0xaec0d18a67083e 0x65c0cd81a38496) (w 0x1ae400181430dfe 0x4fc0d141978dd6 0x1bac35c80030286 0x4fe0cd86ff032e)) (q (w 0x3a0cbc3ad03b1 0x1bcc457831f093a 0x113c20f8a670d92 0xc28081970576) (w 0x1bac09f844f0286 0x3e0a180070c22 0x177c2c28b4d0179 0x1bfc05ec4b50b1a))) (q (q (w 0x4fe0018143001e 0x65e25a8add0489 0xc0a180d10d4d 0x65c12486b881a3) (w 0x1b8c007813f01a2 0x1b5c0a180070802 0x5dc5568062801f 0xb0c12040d185c2)) (q (w 0x2a1209fc7c91382 0x50e0d782e716be 0x65e17a8b9505e5 0xaf416388e30c0d) (w 0x28c44488635032e 0x65e08786c910e2 0x1d3c44b838504a9 0x65c375419b84ae)))) (q (q (q (w 0x3c401141a3801e 0x2904197806904e6 0x1d344e782f70902 0x10ac40f890706ae) (w 0x16640078aab14f6 0x7f2034c0b90532 0x7fc15c805b022e 0x45417b82f30cda)) (q (w 0x123426783df0132 0xdac2cc85c500d2 0x1a1c00786f90a52 0x100408786a71306) (w 0x2660a1819a80d3 0x1b8c37580690345 0x6c437f40698802 0x1a63758069021e))) (q (q (w 0x1a40078b7d0f6d 0x1bcc01482f880d3 0x1b8c35c86570a62 0xa6034800f0802) (w 0x10f439e83af01d9 0x7c27a80990f0e 0x2e142bd85710452 0x2e40d98aef0232)) (q (w 0xf9c35c86a705c2 0x1b8c4c6868706d6 0x1bfc22d86f30802 0x3c37c85290052) (w 0x1bfc07b80690cae 0x3c01486f90cae 0x1c8a00fc6eb00d2 0x83c014ca470146))))) (q (q (q (q (w 0x1be400f800f096a 0x244a00fc4010dc6 0xb841c44069822e 0x9f44ae40998172) (w 0x17c45a5861881db 0x98415440f1880a 0x1b240cb86b901ef 0x1bac00f800f0842)) (q (w 0x16e456841438dfe 0x1edc161815b049e 0x3dc32b419b82be 0x66c37f86eb0d72) (w 0x3c0a186a71606 0x16ac37540f7803e 0x1ac075414381ee 0x8a4153838f087a))) (q (q (w 0x46446f84bb0972 0x1ae404c81b315de 0x1a1c00f80b90286 0x93204cc0f7131a) (w 0x1014078847f05a6 0x2c0c0768a0502be 0x113c00780990d4e 0xde204cc6eb01ee)) (q (w 0x3b62f1812706fa 0x274a078c93d0cbd 0x2e414c838f0ad2 0x12d43a886ff1412) (w 0x1a9c005819a81ef 0x3b407b87510d72 0x26400780d5096a 0x1d1a00fc611003e)))) (q (q (q (w 0x26611182430172 0x14e4e2805303cd 0x89446689ad0ba5 0x9bc44b40d58af6) (w 0x2bac06d85610b42 0x18425a80f301d6 0x167c094838e81b7 0x158c42c889681d7)) (q (w 0x14403080db0536 0x15a40758add096a 0xc1438b868680a3 0x224451886ff0c6a) (w 0x90c43882230392 0x36c29c86c881b7 0x97c10082b905e6 0x1bac2c780b90132))) (q (q (w 0x14a400f86a70486 0x26635c800f0df2 0xfa206dc1171209 0x1c5c26883bb0b7a) (w 0x36c34384510916 0xbcc438881f0402 0x206415c82f515b6 0x74c40786f30172)) (q (w 0x7c35382430132 0x26600786b90dd6 0x1a407bcadf0cd9 0xa425d865d08da) (w 0x2bb401441438562 0x1ae437581430dfe 0x123447f41438df2 0x5840a186870916)))))) (q (q (q (q (q (w 0x1bac2c786f90a52 0xd5454041438d72 0x9940af8189014a 0x18dc3a4862f1492) (w 0x224410082071462 0x269c087887108ea 0x1bac20f81898d92 0x2640a185010d72)) (q (w 0x14a0d1c01f001e 0xe3c4d3881f022e 0x14e1ad82fd1246 0x1bac02988370345) (w 0x7c04c81430d72 0xcbc1c74053801e 0xbf419387511246 0x20dc0c441a386b6))) (q (q (w 0x134424683df0346 0x1a1c22881130916 0x7c0a1850100a6 0x1ae404c86eb083e) (w 0x14e00f8007001e 0x28c3d4409983ee 0x1be40b084b50e46 0x46c02880f68287)) (q (w 0x1a9c0a184b50ea2 0x3c00f80530132 0x50c05e86ff0492 0x14c04c86a7003e) (w 0x7c00386b9001e 0x20e438c400f8c22 0x14644e8a8e803f 0x522007c00f0dad)))) (q (q (q (w 0x9cc11a4053801a 0xae41288311030a 0x2660ff871f015a 0x97a05ec0070d31) (w 0x2c0c0cd40f78172 0x218c0ee801e8287 0x43c4e682bd05ee 0x7a0c2c28502c3)) (q (w 0xaf438c41898402 0x232c48481888347 0x2b420c4c10f134e 0x268c0a841af850a) (w 0x26620a8c58f0852 0x28c0b441b18b06 0x1974216815102d3 0x1664007858f0362))) (q (q (w 0x17ac0e9c6a70393 0x1f40b4842c83b3 0x27ac37f407d8b1e 0x5a60e482c3021e) (w 0x1f244e0823d049d 0x1bb416180ab0436 0x3c20681690dd2 0x27020b4c1c91402)) (q (w 0x213c3e4897b0482 0x3c20681690d96 0x5a635386b90392 0x268c1e988c90399) (w 0x175432e838f0852 0x5a440284f30752 0x3c2c782fb03b2 0x19740fc842882d3))))) (q (q (q (q (w 0x1d320e6c58f0e6e 0x8c1bf81d9954a 0x4b420b83b103aa 0xcac402805d046a) (w 0x20143ad826d0eb6 0x17ac152838f0656 0x3c0b48883039a 0x1a5c05c819c8047)) (q (w 0x10ba0b4c0230b1e 0x2e402e846103b2 0x8e2c7802302d2 0x2dba0b4c9750d51) (w 0x25ec340419d8516 0x225c2b683c483ab 0xa14353824f0572 0x10a41e9881b0146))) (q (q (w 0x28c0b4800f0b1e 0x10a41e98a451036 0xe9435c89df0b1e 0xcf456e800883b3) (w 0x13bc0e085f283ef 0x7dc48d41c189d6 0xc5c3f685c50382 0x106422188ad0836)) (q (w 0x246400787310b16 0x1fb41d283b71402 0x70637f86a7001e 0x7ce1f7822303e5) (w 0x162c0f981c10d71 0xf4c1a28a4503b2 0x8c40d83a50852 0xd9a0e0c00f0b1e)))) (q (q (q (w 0x7de2c78429034a 0x7e635485e10e1d 0x7dc0fc81c90dfd 0x15b446c41c98382) (w 0x198c15c876b02a2 0x10b405180b3049e 0x1a9c1c6800f0b1e 0x7040e485a303ee)) (q (w 0x7064ef81c109b2 0xd9c01e80330255 0x10c4049822e8067 0x139416e83d30afe) (w 0x160c2f088870f02 0xf62c785991372 0x3c01a80150045 0x1062049c1c106d6))) (q (q (w 0x4ae2c1899b171e 0x70604982950dd5 0xae41848acb071d 0x105c12784670672) (w 0x1a9c268844310ae 0x266c4c488a50f3e 0x4142c7842d0146 0x1d4402a80cd0246)) (q (w 0x704375800f0126 0x177428681868383 0x93c12882b902b2 0x2cb447b80eb0d4e) (w 0x10a456e87510cc6 0x28c04981290b1e 0x277c00781c11036 0x3540a288d681d7))))))) (q (q (q (q (q (q (w 0x4ac2f5858f0ea2 0x1c00780eb0126 0x7cc3b640d581d6 0xfe20a2c58b02ee) (w 0x3542c581c18252 0x3c04980eb028a 0x3560b486ba8127 0x34e069875b120d)) (q (w 0x1aec34486590e09 0x36433b40eb8d52 0x1aca06cc7750cf2 0x3ac06c86a103aa) (w 0x1a6c0c2869881b3 0x89c3bb88d881d7 0x13943a680d309e6 0x51631e88990852))) (q (q (w 0x5a60d588dd1585 0x10b405181d301a9 0x291c37d40d58b1e 0x28c06a803d03f2) (w 0x10a41b38093085a 0xf6007858f1346 0x168c07585eb00f9 0x1dac46c407d807a)) (q (w 0x240a8856d1062 0x268c17d842d0166 0xae411040d58b1e 0x10b4051807d01aa) (w 0xf42d1858f001e 0x5406c403d8dd6 0xf41b581cd01a6 0xf6007858f0852)))) (q (q (q (w 0x2334565856d11e5 0x17ac075824f0572 0x161c2ce407d801e 0x4144fa8a3681a7) (w 0x10400f82730d0e 0x1b2437982cd0ca2 0x93c128846502b6 0x1bfc03e82ef0d4e)) (q (w 0x10b4051899b0256 0x24c3a880d30b1e 0x1bac007803d114a 0x11ac33c401f93be) (w 0xb0c0d7403d8d06 0x1a9c01486f88083 0x4ac37f40298126 0x277c014c029001e))) (q (q (w 0x19141ef899e80fb 0x2cc004836d0cbe 0xd1418b879d0cee 0xc340ce842d1346) (w 0x162c05e8429100a 0x93c2cf853e81a7 0x62435b835f071e 0x21f42c589990b46)) (q (w 0x7c216807d0146 0x163c0078429068a 0x3c2c780d30126 0x24c299807d003e) (w 0x18aa069c01f000e 0x25dc21640d58bfa 0x1a6c2c780070d5a 0x512069c01f01a6))))) (q (q (q (q (w 0x3662c5858f114a 0xbdc17a82c70a49 0x22441c3863511c6 0x4ae41c80ff1196) (w 0x168c06c89df01a5 0x1bac00f800f00fa 0x2cbc1238792803f 0x2b1c0668105024a)) (q (w 0x764094838f08c6 0x24c56e8009165a 0x3c00f8731006a 0xb34005847e80fb) (w 0x1f40048955012e 0x944232873115ba 0x28c01486a7049e 0xa6049801f1036))) (q (q (w 0xa42f180ed0799 0x163c353824f0572 0x7c40d80a3006a 0x1fc0044029801e) (w 0x21f43358add024a 0xf541b780470d4e 0xd1420d83170792 0x118c4cc838f0252)) (q (w 0x1cc4014858b0832 0x14cc007858f0852 0xd43648093003e 0x7e4ef801f001e) (w 0x3a014c61500d9 0x110c03440358362 0x132c13986590cde 0xb0c08782f3140e)))) (q (q (q (w 0x1a9c01a86ed0d76 0x12e41c784b5091a 0xa201ac01f0976 0xa62cc847b0bc2) (w 0x19bc02c81230199 0xd401486ed140e 0xe3c25a848d001e 0xd600f84bb0972)) (q (w 0x2e4224817704ad 0x160c23d892b00db 0x12ec25c838f001e 0xd437f836b003e) (w 0xe3c23d84f2806b 0x3c00f84bb0972 0x1a8201ac0350dfe 0x67409f407d81d6))) (q (q (w 0xd403e86eb081a 0x3c00f84b506d6 0x1a44529407d8d72 0x164066407f95ae) (w 0x25e082884b0127 0x123404b838b0995 0x1fc3758035003e 0x12e425a800f034a)) (q (w 0xd603e801f0976 0x5dc2a280bb0c4d 0x7c25a80230172 0x1f4170806c80fb) (w 0x266201ac03506d6 0xe3c01a806d8b16 0x3c00f84bb0972 0x1bfc221871c806b)))))) (q (q (q (q (q (w 0x3c00f848d0996 0x42416c86ba80fb 0x1f6007807d021e 0x1f432d812b0d71) (w 0xa437f407d806a 0x12ec25c838f001e 0x228203ec07d003e 0x1a1c03480d3882a)) (q (w 0x132c478879f0886 0xe3c246800f099e 0xdac00f84bb0972 0x28da03ec07d006a) (w 0x12e425d89f501a6 0x41401a836b003e 0x424343800f00fa 0x12e41c7806d00fa))) (q (q (w 0xd6007801f0976 0xa0c37687550d01 0xd4375407d850a 0x1b2a01ac01f096a) (w 0x36615d80d38362 0xb1c075c8f903e1 0x218c56982f705e6 0x3b607f82851196)) (q (w 0x3b433c875b0d59 0x8c26780d911e2 0xe4425a848d001e 0x7c25d84b9071e) (w 0x1d6c3654023806a 0x109c2cd40d98eaa 0x744076c46112e6 0xa4365832b00ba)))) (q (q (q (w 0xe3c25a800f01b2 0xd400f84bb0972 0x19ec24688f08053 0x12ec25c81a500fe) (w 0x3fe01a800f003e 0x17455280ed0011 0x69403f80ff0656 0x12e41c784b5001e)) (q (w 0xa42d1801f0976 0xaf42a540238046 0x4cc17982f7058e 0x1aec37a86590a5e) (w 0x36406987370c7a 0x12ec25c838f0722 0xa60078035003e 0x1fe23e846b0d89))) (q (q (w 0x123403f88f10cf5 0x7c25d84b9071e 0xd4356800f006a 0x23c401e407f8052) (w 0x1d6c31e8029091a 0x12ec25c838f00fe 0x8e011800f003e 0x8c014c0350029)) (q (w 0xf608783728047 0xf43ad810f0d59 0xe3c00780230052 0xd400f84bb0972) (w 0x12e41c7800f00da 0x12d4375801f0976 0x6ec380401f803e 0xa600f86b90047))))) (q (q (q (q (w 0x40401ac08f019d 0xfec15c80710206 0x180402c821f04ea 0x28c426783870f3e) (w 0xaac24f888b1122 0x7c36b86ff0e02 0x374219838d0986 0x1c02014c0290232)) (q (w 0x7c01486d70386 0xf659b86da8053 0x1c63808a150d0d 0xa403fc01f0dae) (w 0x10c41eb851c8053 0x2e40bb84890afa 0x6fa047c35f0b26 0x2cc04a40cf803e))) (q (q (w 0x1940da80610012 0x1d4042808700ee 0x45c0dd86b9043e 0x133c1ef879f00b2) (w 0x18600f8701019e 0x1fa03ac01f0e01 0xa6014838f00c2 0x18633d81f51425)) (q (w 0x1ae2014c0290d91 0x21c10f80778376 0x1e7c02c8067022e 0x1c0406784cf07be) (w 0xa603f8029003e 0x1fe11c81ad046d 0x73a042c059154d 0x21e2cb825b0456)))) (q (q (q (w 0x21a04ac10f0051 0x131c08280b911a6 0x21e03a80290d4e 0x1732067c4c70e11) (w 0x21a069c2d503d2 0x21e0148075019e 0x1e7c35c805904fd 0x36603a849f0992)) (q (w 0x1fc436802713fd 0xf94076c1c305ae 0x132457c80d301ff 0x1d424d80dd093e) (w 0x21e04a808701b2 0x43c06cc0150d59 0x21e36b80870052 0x127c080c01f0269))) (q (q (w 0x212a094c029010e 0x21c41e8105010a 0x33c08040858052 0x33e0148087010a) (w 0x132433d83e101fd 0x4a41c98af901a6 0x21404a8101019e 0x21c42e8029010e)) (q (w 0x209c0bf40298052 0x97416f830100ca 0x2162be8b8515ea 0x1a2043c1bb00e9) (w 0x16040c1833f0902 0x45c08e82a3010a 0x2162cb82ab0172 0x1a9c04288db0cd9))))))))) (q (q (q (q (q (q (q (q (w 0x1d401483e70d72 0x70c37f86c9010e 0x14c4379408580ea 0xa404286c9010f) (w 0xc6420e8748810b 0x8dc209840304f6 0x114404e8b0b0936 0x1b2438086870df2)) (q (w 0x21600f8029010a 0x22140c981db031d 0x173424d812d007e 0x110c23681d710f2) (w 0x254410e80650572 0x254c57881b70a9e 0x19b4155811911be 0x65c4458a070d72))) (q (q (w 0xa405c8501093e 0x2540e186fe812b 0x1b2403a80850d4e 0x2140438028810b) (w 0x7c03840858d92 0x1843664071810a 0xa40a1807080c3 0x10441f083c0810b)) (q (w 0x21fc445807f01da 0x1fe27f844d089e 0x374038802900ea 0x3fc07d4085810a) (w 0x13fc043c49b1116 0x2140a180dd00ea 0x2dc2042c0710052 0x13fc1628ad1004e)))) (q (q (q (w 0x21604286c8812b 0xf4228814300fd 0x2140148071003e 0x13fc5098086807b) (w 0x1c045818405012a 0xa4038801f007a 0xf600f808500c2 0x2374314832913b9)) (q (w 0x2bfc328864b0262 0x6ac561827d0a92 0x40a030c44708a6 0x27bc09e4035806a) (w 0x2ec28a835f0012 0x138c0bb83f102fa 0x2bca038c3ad0b2e 0x186203fc7e70432))) (q (q (w 0xe3a042c27d051e 0xe0a043c725125e 0x2942f8409d86b6 0x226c0c840a98152) (w 0x2dc4c940cf82ba 0xeb428a40dd8012 0x169a076c4e302ee 0x2ad207dc5a90ce6)) (q (w 0x55a07fc1370272 0x5cc0d081a7075a 0x87c13a87d7054e 0x40e29587f28203) (w 0x1fe2f3807f061d 0xd6208ec5e309b9 0xb403c41298ac2 0xad40e380650f62))))) (q (q (q (q (w 0x1bd2016c0f30462 0x4ec35c40658c7a 0x24e092809280f3 0x3b2072c4c501c9) (w 0xf436b40ed8b2a 0x4ae37086fa824b 0x4e61a388b70e21 0x222416880f504cd)) (q (w 0xba436c40f584fa 0x14140158506827b 0x1d2453985c88057 0x101c18e823b0fbe) (w 0x180c1a3852701c2 0x1bbc01e86e4827f 0x1aaa0a1c00f0db6 0xe3a0a2c69f003e))) (q (q (w 0x7c3584151895e 0x7c37741578d7a 0x19c016415b8dba 0x9c4354402d871e) (w 0x57628b86ba80cf 0x188c2488b0d0c69 0x26da0bec11308aa 0x231a0bfc2810372)) (q (w 0x111c4748749098e 0xb3c1cd4183957e 0x101c1a3831d01c2 0x2c4407d41858a4e) (w 0x4fc31a8183057e 0xc7420385a90592 0x149c200834701c2 0xe540724183850a)))) (q (q (q (w 0x10041a387110b52 0x37c07d40e58a4e 0x10040708407027e 0x1845a540df850a) (w 0x138421240618a66 0x1843ed8885077e 0x100457284971436 0x2b94030861c827f)) (q (w 0x33c3a440618802 0xc741f58169008e 0x2bfc30940478a66 0x18d403080470266) (w 0x100420380e1063a 0x2482023c3470a66 0xd1c2008011080e 0x17d2008c61f0c56))) (q (q (w 0x186299801107ca 0x115c11e81630fe5 0x10043018b4b15fe 0x28a402340cf8a66) (w 0x4f609e86d0808f 0x1b1c378863d0da9 0x5a61f688ea82c7 0x62637b801f0dbd)) (q (w 0x1a720c7c0750dc5 0x23d20c8c6d30c0a 0x1dec38a8159091a 0x7c3664197858a) (w 0x3c36d419d8d82 0x2b345db871e8357 0xa8437141ad8932 0x12b41ed41af8b2a)))))) (q (q (q (q (q (w 0x6c638485c9014e 0x5ac28a85570f7d 0x5fc3bd802702b2 0x1bfc07486b9058a) (w 0x7c271818f0d4e 0x198c3b5416b8b26 0x1a1a0bfc0c70166 0x189c1c780ab0ad2)) (q (w 0x95c05d892f0572 0x164c50481770172 0x1741ee8168836f 0x34c07c877e82d3) (w 0x2942498a771136 0x9c34387550dae 0xb143bd8845121a 0x143c37f81b70d4e))) (q (q (w 0x170c55340d3831e 0xb5c26b41b7914e 0x1ae409381b70d4e 0x1b8c0c786f301a6) (w 0x5a2069c6eb0df2 0x12f40f741698fa2 0x50400441b7824e 0x8642a081a106c6)) (q (w 0x237c2be81fb0cc6 0x23c2448aad0176 0x7c0bb80b90842 0x28a42dd81b0811f) (w 0x6bc0b586a705ae 0x1b8c06984e7075a 0x2ee37586f9031e 0x133435c40d38f86)))) (q (q (q (w 0x34e06986eb0d4e 0x34c0b5c7e50175 0x6be1ba841a81a7 0x8ac11a86630c2d) (w 0xbcc0ff82b904b2 0x24c336810b05ee 0x1a9c2c6828502ee 0x10c32087010dfe)) (q (w 0x1bac20080d30356 0xff438041b18176 0x1bac06986b90d4e 0x49c08e41b98362) (w 0x3fc1c884a2837f 0xb4c09b84b10c3a 0x259c38f82350572 0x178c34388110522))) (q (q (w 0x1ae437986ff000a 0x3ca002c24b0cae 0x1438040ff9126 0x6ac02181b10372) (w 0x2ec375840101a6 0x2a443f081a6800b 0x3b430287dd07a6 0x138c1d6859502ee)) (q (w 0x34c0b586a681a7 0x1431e841f0b8a 0xabc06941378176 0x1431e86a701a7) (w 0x19040b5c0bb083e 0xec28c41ab8176 0x56418a403b82f2 0x31c051803b04a2))))) (q (q (q (q (w 0x138c1d686bd0b1a 0x14b44df403b8c7a 0xe3c380858d096e 0x20c4ce841908c6) (w 0x34c0b58b3b0076 0x18f42c381370356 0xeb405d86eb083e 0x11a201dc00509c6)) (q (w 0x3b41e980d313de 0x139c260819102ee 0x1b6c3f2800f075a 0x107c002803b001e) (w 0x1637c80bb0802 0xee05c85c30191 0x140400281bb031d 0x7740d186c881a7))) (q (q (w 0xa143c9886305e6 0x126453686ff021e 0x10c2808005021e 0x202c03340ed81a6) (w 0x34c2808005083e 0xbdc4fa8658826f 0x1c040ff89730252 0x182c0d381050ee2)) (q (w 0x4dc0bb8595019a 0xf7402e80d30086 0x140400281bb01da 0x3b6146800481a7) (w 0x8da069c0d30a02 0x63a094c235047a 0x10242f6413793d2 0x8dc11a80131742)))) (q (q (q (w 0x5ae00287750932 0x9f414781ad0009 0x10340c7816b82d6 0x5aa09bc1370a02) (w 0x1ae20b5c6ff081a 0x107c0cc417781a6 0x5e403f86aa82f3 0x1409b84c30232)) (q (w 0x1fe0bb80430a02 0x5e633b80630d15 0x164080881d0185 0x1a6c24c8a070cbe) (w 0x1420f806305c6 0x1f9a061c1190a02 0x84c06186ab0bce 0x130c08c807f0fae))) (q (q (w 0x10c09b8501000a 0x4d4534407f82ee 0x5e422b86a700c6 0x107c09b817700fe) (w 0x6ba03fc501000a 0x2c405a82e51192 0x69c0c3860b038a 0x1af434686990b1a)) (q (w 0x1a9a061c3dd00ba 0x18f402e80c308de 0x1fe069813700fe 0x1c0c35480630d75) (w 0x34c20f804300fe 0x1c40474063826e 0x5140ab80d10dca 0x18e069813700c6))))))) (q (q (q (q (q (q (w 0x53435340718fca 0x14040028063092e 0x1c4c002407180e2 0x18e031807f8a02) (w 0x1b8a047c11902fd 0xec353407180e2 0xee0318071034a 0x3c35c81bb0769)) (q (w 0x18e01d8501000a 0xec00780ed0d79 0x65c35c40718a02 0xa41ee807106b6) (w 0xec280800500c6 0xec00783b480e3 0x35c545407f80fe 0x243c0da88c3071a))) (q (q (w 0xbfc10c8303122a 0x48c0c381a902e6 0x242c06680210ed6 0xd6c3ab834307e6) (w 0xacc02e83dd146a 0x130c038807f0052 0xec0078501000a 0xec00787008043)) (q (w 0x840a684c080e3 0x14040028071092e 0x46404040718076 0x1b3c34f8a63077a) (w 0x1404002806300e2 0x18e010803b001e 0x1dac3d688650825 0x5141f98317053a)))) (q (q (q (w 0xf74210835b0d3a 0x18c20f802900ba 0x1404002803b0042 0x8432086b68043) (w 0x2b438886ac8077 0xee01d86410932 0x292c0f48a7303d5 0x157a031c16503c6)) (q (w 0x12a430f85050caa 0xd1c0318a2912ce 0xfd435683471552 0x18e00280210c82) (w 0x10c03186410d75 0x8437c403b8076 0x1c624c8aa880c7 0x1fe3648063068e))) (q (q (w 0x2240098a2903c1 0xadc331823504c6 0xc3c52e821904e6 0x203415c81211432) (w 0x31c0518043049e 0x845004013824e 0x93c15c81388113 0x22400987030d96)) (q (w 0x49c06380a30106 0xec03f80050dd6 0x4e0c7824b0086 0x101c1a6850b070d) (w 0x259c24c80710c3e 0x5aa01dc43f09da 0x148401d407f8086 0x1c0201dc7750d06))))) (q (q (q (q (w 0x4c3758127023a 0x29b41a740898cea 0x1c4084840902da 0xec03286890932) (w 0x19d43b5807f0112 0x4c02e863d0086 0x26140d04013831e 0xee11a812d09d2)) (q (w 0x8400281610d8d 0x3540504065850a 0x22c000802506e2 0xd1c07282370252) (w 0x9640586b88003 0x4143c981ff0075 0x1ed40ac86a70102 0x25f201dc347050a))) (q (q (w 0xc5c19b836d105a 0x1c63e7811b08e6 0x16a4431845d0021 0x2ac08388cb03ba) (w 0x19dc008c2850636 0xd1c35586a300e2 0x157c1e340718076 0x183432785fb0952)) (q (w 0x41443181df014e 0xd1c01d80710102 0x943758a010d92 0x4c01086b900ca) (w 0x101c3f88b3c804b 0x126408785fb14da 0x183c4fd81388077 0x82c15c8b01166a)))) (q (q (q (w 0x46c344831b0156 0x1bac04980810cde 0x1c0c36583470076 0x24e409580670d76) (w 0x10c0098021004a 0xee00986a6804b 0xa142d684430c8d 0x133c1f180ea80e3)) (q (w 0x218c0ee8071092a 0x1744b2879305e6 0x1c60408105050a 0x56421d84d50e35) (w 0x19542af834d0a12 0x82c015861f0aae 0x41433687011196 0xbcc17b82b903ba))) (q (q (w 0x20408282850026 0x1c43758093000a 0x213401d80250d72 0x1bfc012863d0042) (w 0x256438d40258086 0x1c44282848d0aae 0xb8405186c9068e 0xcf40a7402b80c6)) (q (w 0x8640a081a90a7a 0x2bbc0b78b850ae2 0xb8433180090056 0x1c04010854d0366) (w 0x8450080250076 0x6fc4b886ea8057 0x2b5201dc6ab0cee 0x110c4cb84d106d2)))))) (q (q (q (q (q (w 0x6cc004833312e6 0x1743b580210a9a 0x20408284cd0dd6 0x1a2c088867080e3) (w 0x48c021807114c6 0xec26686eb0102 0x4c015805d0ed6 0x63c02186ff004a)) (q (w 0x1ab451482ce8027 0x9650d86b70d32 0x3842a384070e91 0x22ec49f869b0002) (w 0x26ac1428065124a 0x1dd4572850b004a 0x4c2068021092e 0x1ab451481848003))) (q (q (w 0x38c22f40258d32 0xbcc1ce84a70942 0xa142d385a90b96 0x14012840d058a) (w 0x60c06f89108057 0xa14015869b0b4e 0x4c0008005004a 0x602180131442)) (q (w 0x17a430684070c35 0x171c1a38559063a 0x1f94352893f0d36 0x13a012c021092e) (w 0x49c06380a30fca 0x4c01280050dd6 0x10c0098a210002 0x28343f280128003)))) (q (q (q (w 0x41b580150026 0x4c3e186b88003 0xae4ad8014804b 0x9426686eb00c6) (w 0x637180010026 0x840008003074d 0x4c00080308027 0x400187008027)) (q (w 0x70c36a40038042 0x43e18572804b 0x9400240318006 0x1600180010042) (w 0xc7407084070bc9 0x4c1258527068e 0xc400a80050006 0x1004015813c800b))) (q (q (w 0xc417780050256 0x8400080130006 0x6f430f40018dc6 0xb2c42188b901ea) (w 0x149c00a4003850a 0xb2c00185ca800b 0xa1449285a9073a 0x46c5c580c68007)) (q (w 0x21140dd86eb0d0e 0x107c0c786b90d4e 0x110c0c640138002 0x164082856b0832) (w 0x28c06480c70aee 0x8416b849f049e 0x26940008029034a 0x23c00040258026))))) (q (q (q (q (w 0x401280748057 0x1bfc07486ea804b 0x27c20940318002 0x2a420584590732) (w 0x17dc13e80850882 0x9c25684a5014a 0x107c16b8709049e 0xc40008a291672)) (q (w 0x14000841f0176 0x16000841f0176 0x9400281b702b5 0x160098001083e) (w 0x1a742c187270295 0x19dc084849f0bde 0x1aac009805d0056 0x96000801f000a))) (q (q (w 0x1d5404b88e10831 0x1aac01280290b06 0x96000801f000a 0x4c01587750ced) (w 0x9600280250d52 0x9435081b70025 0x2d9a002c001000a 0x4e00080050172)) (q (w 0x842a283d10691 0x4c00080050172 0x165d486b28003 0x1a62009c8450d0d) (w 0x55a010c1bb10d6 0x2c01081450336 0x28c05980b70012 0x86000841f0192)))) (q (q (q (w 0x6ec35b87e30d31 0x2451a80258002 0x9e0108057009a 0x5140ab820d0ce1) (w 0x2451a80270dfa 0xfc02d8057009a 0x400f841f0042 0x146c39986e88043)) (q (w 0x1a840ad86b31566 0x86000841f0042 0x41426587ef06dd 0x31c2468345007e) (w 0x164c4f6842f0192 0x6ec34c86ad0646 0x1aba012c021004a 0x84012803d0376))) (q (q (w 0x50c4a08474804b 0x107c012814502ae 0x252010c021003e 0x1f43688b03080a) (w 0x56c35982c515a2 0x84000841f0d42 0x25bc06d86668043 0x401082cb000a)) (q (w 0x852002c0770d66 0x1d2010c0010402 0x25fc0784005800a 0x512012c001121a) (w 0x2400580250336 0x31c4a580a30166 0x1408d841f0002 0x18ec4bf86688017)))))))) (q (q (q (q (q (q (w 0x1ac1d9815309f2 0x408d827301e6 0xddc1bd823708ee 0x1345b080090fa6) (w 0x3142cb80871556 0x1408d800b0172 0x29e4034838e804b 0x65402f40278236)) (q (w 0x5e23c8017004e 0x4119881f0325 0xbdc085866c8053 0xfc5558029103e) (w 0x2e4000811b018a 0x9601280050016 0x24dc0138a0915d5 0x4165896f0cde))) (q (q (w 0x46c05c8597125e 0x9cc00b828504e6 0x3142cb892f0002 0xb200bc11b0172) (w 0x29ac49b8a0915d6 0x24bc41580030cde 0x8408d80b90b2e 0x140058025002e)) (q (w 0x207c00040038002 0x194427186f28043 0x242d8822b0afe 0x24dc0248027023e) (w 0xbc40108a6b0546 0x31449782cb055a 0x5c2cb80b90236 0x11e4000800b004a)))) (q (q (q (w 0x4c03a80050006 0xe35c841f031e 0x16000804d106d 0x2e37481bb0df9) (w 0x1605b80050191 0xcd40c481bb0dcd 0x107c005835b0702 0x14a4297851f003e)) (q (w 0x672009c0030002 0x4c00bc6c30376 0x40018533083e 0x2451a800a8027) (w 0x4294801f00ae 0x4299841f002e 0x4c0f380168043 0x7c20f80210016))) (q (q (w 0x400285290a66 0x2740f3400b8006 0x429486f88027 0x5c0098836802f) (w 0x4002851f0016 0x54001c6b90006 0x1f8c000400586d6 0x1a9c00f87010df2)) (q (w 0x2c3d289ec8017 0x2e35380750646 0x12fc1a08ac70191 0x165c4ef899313ae) (w 0x7c26181250172 0x2654375800b000a 0x20dc00580b90006 0x574001c001000a))))) (q (q (q (q (w 0x2e00186e2800b 0x19c20680050c82 0x2a3c14940058006 0x102409782350472) (w 0x438f896705a6 0x4001815f0dc6 0x19c00282ef081a 0x10435840058006)) (q (w 0x232009c0010006 0xa143e489c10262 0x4c35c8001015e 0x1ba00bc40d000a) (w 0x2010c00108d6 0x15e401040258ca2 0x5c34f8699050a 0x5e00280010006))) (q (q (w 0x1ad404880ef0ca1 0x31c4a58587017e 0x19e4597847312c6 0x8600186eb0002) (w 0x844aa809b00a1 0x2bc38f896705a6 0x400b80130c82 0x2da2009c6a7000a)) (q (w 0x142c1088749021a 0x102423f8149001a 0x12641698251080e 0x119438f80ad12ce) (w 0x3600582ef0002 0x212200bc7e50015 0x1864056840900a6 0x119438f82d312ce)))) (q (q (q (w 0x12c437c40218002 0x842468a7d0e02 0x1bac09380830132 0x1c7c15c8017001a) (w 0x4c00580ad148e 0x540018001000a 0x28a409f40058026 0x1862006c001008e)) (q (w 0xe5c023804508ca 0x4e00085cb05a2 0x794067846500c1 0x1435340178206) (w 0xed45ab84c0800b 0x16002800f0006 0x8619981ed0a6d 0x19a2013c9e90015))) (q (q (w 0xa1408a863d08d6 0x15e433040298002 0x9c14281150052 0xa6000800b0dd6) (w 0x15e4015c63d0d91 0x2c3758027050a 0x84004402d8002 0x16c06280b1016a)) (q (w 0x14000846b0d8a 0xa140168579022e 0x400586eb004e 0x11ac00040218052) (w 0x8401686828053 0x161c4b180270052 0x423586f30d0e 0x18f406c4021804e)))))) (q (q (q (q (w 0x1264503866c8053 0x34005402d8016 0x840168028801b 0x5c52640318dd6) (w 0x5e00580010e22 0xbac10b821d0bf1 0x1f3201dc00505c2 0x5ec05a857b06ca)) (q (w 0x1f5c14b86250aea 0xb84271803b054e 0x1c0435c86f90b22 0x14001800d002e) (w 0xa424c811709ce 0x8400580270062 0x5e2c3863d0dd6 0xa6010802d0cad))) (q (q (w 0x123a016c0210d71 0x219c10e818b02b2 0x94139888f03fe 0x3437987010266) (w 0x45c32b802d004e 0x8402180050052 0x400580170dd6 0x8432b400d8d0e)) (q (w 0x9413980fe802f 0x5c51c836b0d6a 0x143e784730036 0x1a1c010800d165e) (w 0x9c3ba86ea801b 0xac3794017801a 0x401382910ca2 0x12ac009401b801a)))) (q (w 0x4e00580050496 0x1174073839f1645 0x186402284a301fa 0xaf4163820711c6) (w 0x44507831b020e 0x194400d80050496 0x2c000800d0522 0xd804e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,434216),(1,1761333),(2,12214665269),(3,1581108),(5,704565),(6,117104968212533),(7,2089172),(9,572025879132708917),(10,1581128),(11,123159597350965),(12,9195020328),(13,117104968269877),(14,11074273426),(15,2089175),(17,17046446145),(19,14295203893),(23,1148541614333370551),(25,69520835587228884573519912),(26,5719872268160275309865474766102542),(27,1108003719121780868),(28,8486502191232848289833),(37,1098976174002413629),(42,9195003944),(52,990904630581108881),(54,14295867444),(55,959366782899519542),(59,12885942369),(60,16980385856),(61,1108003718115483700),(84,218256749289476),(94,100059853537332),(96,134151425646644),(110,1108003719725858948),(123,1108003718585311284),(125,37782474043189465130172444),(157,16980385985),(163,125905154768936),(168,1013432526134952140),(170,1736791),(177,1035883996099805256),(180,1040455223410761768),(184,96218475716648),(186,11207688247),(190,14942434710188626288669),(192,70126183859667699789512744),(195,1044926384022028328),(199,1032278),(207,1099006411377377320),(208,792724804889280552),(222,68723839320109),(224,1099005317772665045),(229,9076897068139576213556),(257,4095636603756207259692),(258,4362461201),(260,314467601092060902738455019564),(273,12282388532),(278,8523427206779434082451),(287,12617809972),(289,100609676443681),(297,68726389776461),(308,15100780680),(309,123708548292648),(342,1130521714037350462),(344,139100905775156),(365,35737819283485),(398,563007133193936966),(400,14942245545809868374022),(402,468429892288323589),(406,1031448024156020871),(408,4685734230441601597456),(425,1015895),(432,123709488226439),(465,16980295893),(474,139652339761278),(487,128108474212392),(546,117110606323764),(568,16577232948),(608,117661972742198),(617,76473782561664169179316385),(633,14765695028),(647,572025878998425653),(658,1842040971433844782),(669,1108007568552738871),(680,4686036000755103023164),(681,2072663),(697,117661972824128),(706,16980549684),(708,16443547700),(709,16443416628),(727,125908376657972),(735,103363018915880),(743,9372053992063055872052),(746,959376681658122280),(767,3318043),(780,217707194990636),(782,222105241501740),(785,572010485097168925),(796,80273543839784),(798,15369674953),(799,2576135920818977133846715372519468),(800,5839003703),(806,123315045737117300424278060),(898,35738154885149),(900,8523595831),(905,8523620407),(907,1819489987679600669),(927,69825297129527),(932,3320765255823988736044),(933,139098758209588),(936,127008492937348),(938,16980287645),(942,846733911328849972),(944,4612140932572992053300),(952,12282159236),(959,69823350833184),(964,139100905914420),(976,990895282651799685),(993,8523538497),(1004,68725181521949),(1009,69825901027369),(1010,8523538487),(1014,123709353599028),(1018,14832083004),(1026,14295793716),(1031,15301681193),(1033,125906363392052),(1035,38386826159930250604445725),(1044,139103322153012),(1049,9297978754048064987190),(1050,9298194926832661831741),(1051,13422633001),(1055,16980386005),(1065,68723839262749),(1071,134153036259380),(1085,2576106207235092483328596299292701),(1101,8523227183),(1116,224308895670348),(1123,572025876515348512),(1125,68723839295520),(1138,571992889958408224),(1151,74357129228999522687311910),(1158,69823350890518),(1206,139099228053556),(1207,35738288988177),(1220,15503908999),(1233,135254830145671),(1243,571992890830938160),(1246,4685828813179796537361),(1263,14899929271),(1280,15436677225),(1287,68723839320093),(1325,14429716627),(1331,15302459497),(1338,126452360929359),(1340,8302025743298712567953),(1343,122060220399751),(1361,69823350833181),(1369,572013781887410217),(1392,292768063861006357),(1395,68725584339004),(1396,68726255263789),(1436,572014334193360943),(1449,37782363340203724858834988),(1475,12214526017),(1479,139103053717710),(1490,1031444175731146949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1ae401780130e01 0x5c0028027001a 0x2c20086d70036 0x1431e8836800b) (w 0x4002880f0002 0x1bfc2a9800a801b 0x3c28783b48017 0x2c29980150ae6)) (q (w 0x42948003001a 0x2acc3424001800a 0x2acc0b140038cee 0x21ea002c40d00de) (w 0x2394311817d0e2e 0x44c00284d107ca 0xedc22187550006 0x437f84f3171e))) (q (q (w 0x175423880dc8007 0x42d7863d028e 0x26241af8036800b 0xc380400b8b26) (w 0x400386b9003e 0x1441484e70dd6 0x1bfc2798b8f0016 0x173a001c0010b5e)) (q (w 0x7c00185970172 0xe8c37f40038002 0x10dc4d140038006 0x11c4060838f0012) (w 0x162400284f30b5e 0x40368001028e 0x20d2002c7e50dc6 0x16a455986e90fda)))) (q (q (q (w 0x2e92006c0010b46 0x2624004822d0016 0x2e00085af100a 0xc2798443001a) (w 0x1c4c00286e30002 0x2c3f186b6801b 0x1f94002800d0d62 0x2e0008006800b)) (q (w 0x19040c74005800a 0x400386b9000a 0x231c104873e800b 0x20cc3fa400d91ca) (w 0x42d180bd09e6 0x1600286a68023 0x111413987f509e5 0xc00280138002))) (q (q (w 0x2402a81808007 0xc0078022800b 0x1e00386b8802b 0x61a00ac001002a) (w 0xc0aa401782e2 0x1e00080068037 0x25b200fc001047d 0x1b5a00ec001003a)) (q (w 0x42c240218006 0x96000858a8047 0x88a013c0010b11 0x415840298002) (w 0xb600087888057 0x1d82017c0010eb9 0x440940318002 0xee000896c806f))))) (q (q (q (q (w 0x1fb201ec0010e95 0x40e5403f8002 0x10e00084f28083 0x51a022c00108e1) (w 0x442f40478002 0x13600082428093 0x302027c00100f5 0x40cf40518002)) (q (w 0x15600085be80a7 0x3da019c0010065 0xcb400240018002 0x11c0138051079e) (w 0xb400c801680af 0x9c028801f000a 0xb1440b4005808e 0x7fc0ba81a0802f))) (q (q (w 0x104a00bc2c5002e 0x2b8438b84050642 0x59c0d081ff136e 0x934162815902ca) (w 0x1e402382c5002e 0x15c364800500a6 0x1b8c375803b0d0e 0x140400a8027008e)) (q (w 0x1601084010dfe 0x1bac09d8ab30d71 0x63c37f8015000a 0x26f2002c0210802) (w 0x22e42ff8073006a 0x42c292861d16a6 0x11641448279040a 0x2acc2b940178896)))) (q (q (q (w 0x18fa00fc00f076a 0x193429285a715ce 0x140c02288fe805b 0x29d40de802d063a) (w 0x172c2e4848d0ab6 0x1b24500818f058a 0x1404273841f00ae 0x2c35c80150dd6)) (q (w 0x8420086e3008e 0x2acc3804005800a 0x2c35c8003001e 0xa241014003800a) (w 0x15442e585c904f2 0x1a40a88750800b 0x25bc3368a790f42 0x1ae423c811b0056))) (q (q (w 0x2a412740158016 0x1cfc246853a8057 0x63c16286e30b26 0x1be400586b90802) (w 0xe35380210006 0x9c01b87710081 0xe001859705de 0x1c001801b0dc5)) (q (w 0x6e03b86ea8007 0xbcc46580170661 0x3e448640178efe 0x2ba401880170043) (w 0x5e16288530e12 0x102006c0210019 0x6a010c0230b2e 0xc379400b8016)))))) (q (q (q (q (q (w 0x9e01281c08037 0x129445c852501f5 0x172c00584c3141e 0x2ce42e4855904a6) (w 0xb6162840d0a42 0x214c34280270cfd 0x1bfc005803f005a 0x9e005801b107e)) (q (w 0x42016c83f0dfd 0x12c3fa4011807e 0xb400880290086 0x460058025004e) (w 0x7601e811b0039 0x134c215835d0065 0x2dc00c82ad0196 0x154024800906c2))) (q (q (w 0xb6c38281ff04e6 0x7416280230d0e 0xc7c01740098016 0x5a438286c904e6) (w 0x6c36b80090d0e 0x1bfc008800b003a 0x1be40b48a668013 0x2c00485210006)) (q (w 0x14bc19240038036 0x80401586188013 0x1c14551828704ee 0x1a1c36b8009058a) (w 0x2c55986f9002a 0x44001801b058a 0x82001c6e30dfe 0xc17786a70172)))) (q (q (q (w 0x18e2001c6ff0dc6 0x46c1348a7f14b6 0x19ea00ac67d0013 0x6c5078015002e) (w 0xb142e5848d0012 0x277c33b40158016 0x283c2e5848d0012 0x1d22004c00b0596)) (q (w 0xf0c252800504a6 0x1dfc2e485cb1136 0x6c57488c70596 0x1a1c1358014802f) (w 0x2400586d70fb2 0x2600180110dc6 0x2acc005c00d0e7d 0x3600d800315d2))) (q (q (w 0x1424685010071 0x13c12e82b90b96 0x165c05c88e50002 0x343538029009a) (w 0x2a000c0090006 0xc57482ef003e 0x44000801b0012 0x13040268016800b)) (q (w 0xc0088001000a 0x600387c3000e 0x43804003831e 0x4c5c38002800b) (w 0x436b818f06a6 0x12000c40d000e 0x1001e 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h41 h44 h56 h59 h60 h64 h74 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u41 Z2917 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1187,(R u57 (R u41 Z2067 41) 57),Z3449⟩,⟨Z402,Z1511,Z2375,Z3952⟩,⟨(R (R u15 Z748 15) u143 143),Z1641,Z2594,(R (R Z4164 u56 56) u120 120)⟩,⟨(R Z988 u81 81),(R Z1868 u108 108),(R u121 Z2977 121),(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1231 u120 120),(R u41 Z2181 41),Z3545⟩,⟨(R Z481 u12 12),Z1537,Z2394,Z4056⟩,⟨Z819,Z1727,(R u60 Z2649 60),Z819⟩,⟨(R Z1036 u92 92),(R u101 Z1932 101),(R u121 Z3144 121),(R Z1036 u92 92)⟩⟩,⟨⟨Z147,(R Z1336 u92 92),(R Z2325 u105 105),Z3701⟩,⟨(R u76 Z596 76),Z1558,(R Z2434 u79 79),Z4104⟩,⟨Z921,(R Z1761 u97 97),(R (R Z2699 u120 120) u124 124),Z921⟩,⟨(R u21 Z1083 21),(R u37 Z1970 37),Z3209,(R u21 Z1083 21)⟩⟩,⟨⟨Z284,Z1393,Z2354,Z3906⟩,⟨Z684,Z1586,(R Z2487 u108 108),Z4126⟩,⟨Z945,Z1809,Z2849,Z945⟩,⟨(R u21 Z1140 21),Z2016,Z3294,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1194,(R u57 (R u41 Z2080 41) 57),Z3495⟩,⟨Z406,Z1515,Z2379,Z3959⟩,⟨(R u15 Z781 15),Z1652,(R (R (R Z2618 u49 49) u59 59) u179 179),(R u15 Z781 15)⟩,⟨Z995,(R u101 Z1889 101),(R u121 Z2981 121),Z995⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1274 121),(R (R Z2217 u105 105) u108 108),Z3639⟩,⟨(R u15 Z529 15),Z1541,(R u15 Z2400 15),Z4063⟩,⟨Z823,(R Z1737 u33 33),(R u60 Z2656 60),Z823⟩,⟨(R Z1041 u92 92),(R u101 Z1936 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R Z1041 u92 92)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1340 u74 74) u92 92),Z2333,Z3810⟩,⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z1562,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4110 u56 56) u120 120)⟩,⟨Z925,Z1774,(R (R Z2776 u53 53) u56 56),Z925⟩,⟨(R u85 Z1106 85),(R u101 Z1985 101),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u85 Z1106 85)⟩⟩,⟨⟨Z291,(R u85 Z1475 85),Z2361,Z3910⟩,⟨Z700,(R Z1600 u79 79),Z2560,Z4134⟩,⟨(R Z957 u17 17),(R Z1817 u97 97),(R (R Z2856 u117 117) u120 120),(R Z957 u17 17)⟩,⟨(R u21 Z1144 21),(R Z2034 u56 56),(R (R Z3315 u120 120) u124 124),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1206 u56 56),Z2135,Z3505⟩,⟨(R u65 Z443 65),Z1519,Z2385,Z4035⟩,⟨Z792,Z1656,Z2639,Z792⟩,⟨(R (R Z1014 u28 28) u148 148),Z1905,(R u121 Z3038 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R Z2222 u105 105),Z3649⟩,⟨(R u76 Z541 76),Z1545,Z2411,Z4069⟩,⟨Z897,Z1752,Z2663,Z897⟩,⟨(R u85 Z1062 85),(R u101 Z1940 101),Z3197,(R u85 Z1062 85)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2342,Z3823⟩,⟨Z650,(R u15 Z1569 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4115⟩,⟨Z929,(R Z1787 u33 33),Z2799,Z929⟩,⟨(R u85 Z1110 85),(R u101 Z1995 101),Z3247,(R u85 Z1110 85)⟩⟩,⟨⟨Z300,Z1496,Z2367,Z3917⟩,⟨(R Z722 u74 74),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z4141⟩,⟨Z968,(R (R Z1843 u44 44) u164 164),(R u121 Z2934 121),Z968⟩,⟨(R u85 Z1159 85),Z2046,Z3321,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1219,(R (R (R Z2166 u74 74) u105 105) u108 108),Z3521⟩,⟨Z469,Z1530,(R u15 Z2389 15),Z4050⟩,⟨(R u76 Z815 76),Z1723,Z2644,(R u76 Z815 76)⟩,⟨Z1021,(R u37 Z1910 37),(R u121 Z3132 121),Z1021⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3666⟩,⟨(R u76 Z548 76),Z1553,Z2420,(R (R Z4075 u56 56) u120 120)⟩,⟨Z903,Z1756,Z2683,Z903⟩,⟨(R u21 Z1077 21),(R u37 Z1959 37),Z3205,(R u21 Z1077 21)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1389 u92 92),Z2346,Z3866⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1573 15),(R Z2482 u108 108),Z4122⟩,⟨Z936,Z1797,Z2823,Z936⟩,⟨Z1129,(R u101 Z1999 101),Z3261,Z1129⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1504,Z2371,Z3946⟩,⟨(R u15 Z731 15),Z1634,Z2590,(R (R Z4150 u56 56) u120 120)⟩,⟨Z972,Z1851,(R u121 Z2939 121),Z972⟩,⟨(R u85 Z1169 85),Z2055,Z3328,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1188,(R u57 (R u41 Z2070 41) 57),Z3488⟩,⟨Z403,Z1512,Z2376,Z3953⟩,⟨(R (R u15 Z749 15) u143 143),Z1646,Z2613,Z4167⟩,⟨Z989,(R Z1869 u108 108),(R u121 Z2978 121),Z989⟩⟩,⟨⟨(R Z87 u74 74),(R u121 Z1265 121),(R u41 Z2183 41),Z3602⟩,⟨Z512,Z1538,(R u15 Z2395 15),Z4057⟩,⟨(R u76 Z820 76),Z1729,Z2650,(R u76 Z820 76)⟩,⟨(R Z1037 u92 92),(R u101 Z1933 101),Z3158,(R Z1037 u92 92)⟩⟩,⟨⟨Z151,(R (R Z1337 u74 74) u92 92),Z2329,Z3742⟩,⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R u15 Z1559 15),Z2435,Z4105⟩,⟨Z922,(R Z1763 u97 97),Z2753,Z922⟩,⟨(R u21 Z1085 21),(R u37 Z1972 37),Z3210,(R u21 Z1085 21)⟩⟩,⟨⟨Z285,Z1447,Z2356,Z3907⟩,⟨Z687,Z1588,(R u121 Z2516 121),(R (R Z4129 u56 56) u120 120)⟩,⟨Z946,Z1811,Z2850,Z946⟩,⟨(R u21 Z1141 21),Z2020,Z3300,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨Z35,Z1196,(R u41 (R Z2086 u33 33) 41),Z3496⟩,⟨(R u1 Z408 1),Z1516,Z2381,Z3960⟩,⟨(R u15 Z785 15),(R Z1653 u92 92),(R (R Z2619 u59 59) u179 179),(R u15 Z785 15)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1891 101),(R u121 Z2982 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1277 121),(R (R Z2218 u105 105) u108 108),Z3641⟩,⟨(R u15 Z530 15),Z1542,(R u15 Z2401 15),Z4064⟩,⟨(R Z827 u79 79),Z1749,Z2657,(R Z827 u79 79)⟩,⟨(R u21 Z1046 21),(R u101 Z1937 101),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u21 Z1046 21)⟩⟩,⟨⟨(R u76 Z175 76),Z1341,Z2335,Z3816⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u15 Z1563 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4112⟩,⟨Z926,Z1775,(R (R Z2777 u53 53) u56 56),Z926⟩,⟨(R u85 Z1107 85),(R u101 Z1986 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u85 Z1107 85)⟩⟩,⟨⟨Z293,(R u85 Z1481 85),Z2362,Z3911⟩,⟨(R Z718 u74 74),(R Z1603 u79 79),(R (R (R Z2562 u49 49) u58 58) u178 178),(R (R Z4137 u56 56) u120 120)⟩,⟨(R Z959 u17 17),Z1818,(R u121 Z2930 121),(R Z959 u17 17)⟩,⟨(R Z1154 u151 151),(R Z2035 u56 56),(R (R Z3316 u120 120) u124 124),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1213,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3506⟩,⟨(R u65 Z446 65),Z1524,(R u15 Z2386 15),Z4042⟩,⟨Z793,(R Z1657 u92 92),Z2641,Z793⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1906 37),(R u121 Z3039 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),Z1305,Z2276,Z3661⟩,⟨(R u76 Z542 76),Z1546,Z2413,Z4070⟩,⟨Z898,Z1753,(R u60 Z2667 60),Z898⟩,⟨(R u85 Z1066 85),(R u101 Z1941 101),Z3198,(R u85 Z1066 85)⟩⟩,⟨⟨Z180,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2343,Z3824⟩,⟨Z651,(R u15 Z1570 15),Z2465,Z4116⟩,⟨(R Z930 u81 81),(R Z1788 u33 33),(R (R Z2802 u117 117) u120 120),(R Z930 u81 81)⟩,⟨(R u85 Z1111 85),(R u101 Z1996 101),Z3258,(R u85 Z1111 85)⟩⟩,⟨⟨(R u15 Z309 15),Z1500,Z2368,Z3943⟩,⟨(R Z723 u74 74),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2586,(R (R Z4144 u56 56) u120 120)⟩,⟨Z969,(R (R Z1844 u44 44) u164 164),(R u121 Z2935 121),Z969⟩,⟨(R u85 Z1166 85),Z2048,Z3322,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1220,(R (R (R Z2167 u74 74) u105 105) u108 108),Z3522⟩,⟨Z476,Z1532,Z2390,Z4053⟩,⟨(R u76 Z816 76),Z1724,Z2645,(R u76 Z816 76)⟩,⟨Z1025,(R u37 Z1911 37),(R u121 Z3137 121),Z1025⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3668⟩,⟨Z554,Z1554,Z2425,Z4077⟩,⟨(R Z904 u17 17),Z1757,Z2689,(R Z904 u17 17)⟩,⟨(R u21 Z1078 21),(R u37 Z1960 37),Z3206,(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z185 76),(R Z1390 u92 92),Z2348,Z3868⟩,⟨(R (R Z670 u69 69) u79 79),Z1580,(R Z2483 u108 108),Z4123⟩,⟨Z941,Z1799,Z2824,Z941⟩,⟨(R u21 Z1130 21),(R u101 Z2000 101),Z3262,(R u21 Z1130 21)⟩⟩,⟨⟨Z353,Z1506,Z2372,Z3949⟩,⟨(R u15 Z734 15),Z1635,Z2591,Z4152⟩,⟨Z980,Z1854,(R u121 Z2941 121),Z980⟩,⟨(R u85 Z1170 85),(R Z2058 u120 120),Z3412,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1190,(R u57 (R u41 Z2074 41) 57),Z3489⟩,⟨Z404,Z1513,Z2377,Z3954⟩,⟨Z777,Z1647,(R (R (R Z2615 u49 49) u59 59) u179 179),Z777⟩,⟨Z990,(R Z1870 u108 108),(R u121 Z2979 121),Z990⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3613⟩,⟨(R u15 Z524 15),Z1539,(R u15 Z2398 15),Z4058⟩,⟨(R u76 Z821 76),Z1732,Z2651,(R u76 Z821 76)⟩,⟨(R Z1039 u92 92),(R u101 Z1934 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z1039 u92 92)⟩⟩,⟨⟨Z157,(R (R Z1338 u74 74) u92 92),Z2330,Z3746⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z1560,Z2437,Z4106⟩,⟨Z923,Z1765,Z2770,Z923⟩,⟨(R u85 Z1103 85),(R u37 Z1974 37),Z3211,(R u85 Z1103 85)⟩⟩,⟨⟨Z287,(R u21 Z1449 21),Z2358,Z3908⟩,⟨Z690,Z1592,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4132⟩,⟨Z954,(R Z1813 u97 97),Z2852,Z954⟩,⟨(R u21 Z1142 21),Z2022,Z3306,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1199,Z2117,Z3500⟩,⟨(R u41 (R u1 Z415 1) 41),Z1517,Z2382,Z4019⟩,⟨(R u15 Z786 15),(R Z1654 u92 92),Z2626,(R u15 Z786 15)⟩,⟨(R Z1012 u148 148),(R u101 Z1895 101),(R u121 Z3036 121),(R Z1012 u148 148)⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1280 121),(R (R Z2219 u105 105) u108 108),Z3644⟩,⟨(R u15 Z531 15),Z1543,(R u15 Z2402 15),Z4067⟩,⟨Z883,Z1750,(R u60 Z2661 60),Z883⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1938 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u76 Z176 76),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2340,Z3817⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R u15 Z1565 15),(R (R Z2459 u64 64) u176 176),Z4113⟩,⟨Z927,Z1782,Z2796,Z927⟩,⟨(R u85 Z1108 85),(R u101 Z1987 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1108 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1482 85),Z2365,(R (R Z3914 u56 56) u120 120)⟩,⟨(R Z719 u74 74),(R Z1605 u79 79),(R (R (R Z2563 u49 49) u58 58) u178 178),Z4139⟩,⟨(R Z962 u17 17),(R (R Z1839 u44 44) u164 164),(R u121 Z2931 121),(R Z962 u17 17)⟩,⟨(R u85 Z1156 85),Z2042,Z3317,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1214,(R (R Z2164 u105 105) u108 108),Z3517⟩,⟨(R (R Z455 u74 74) u105 105),Z1527,Z2387,(R (R Z4046 u56 56) u120 120)⟩,⟨Z797,(R Z1658 u92 92),Z2642,Z797⟩,⟨Z1018,(R u37 Z1907 37),(R u121 Z3040 121),Z1018⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3663⟩,⟨(R u76 Z546 76),Z1548,Z2414,Z4071⟩,⟨Z899,Z1754,Z2676,Z899⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1957,Z3199,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u76 Z181 76),Z1381,Z2344,Z3825⟩,⟨(R (R Z665 u69 69) u79 79),Z1571,Z2471,Z4117⟩,⟨(R Z932 u81 81),(R Z1791 u33 33),(R (R Z2803 u117 117) u120 120),(R Z932 u81 81)⟩,⟨(R u85 Z1112 85),(R u101 Z1997 101),Z3259,(R u85 Z1112 85)⟩⟩,⟨⟨Z333,Z1501,Z2369,Z3944⟩,⟨(R u15 Z728 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2588,Z4146⟩,⟨Z970,Z1845,(R u121 Z2936 121),Z970⟩,⟨(R u85 Z1167 85),Z2050,Z3325,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1222,(R (R Z2168 u74 74) u105 105),Z3524⟩,⟨Z478,Z1533,(R u15 Z2391 15),Z4054⟩,⟨Z817,Z1725,Z2646,Z817⟩,⟨Z1027,(R u37 Z1913 37),(R u121 Z3138 121),Z1027⟩⟩,⟨⟨(R u65 Z130 65),Z1332,(R u101 Z2317 101),Z3670⟩,⟨Z558,(R u15 Z1556 15),(R Z2430 u79 79),Z4078⟩,⟨(R Z906 u17 17),Z1758,(R (R Z2694 u120 120) u124 124),(R Z906 u17 17)⟩,⟨(R u21 Z1080 21),(R u37 Z1961 37),Z3207,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z187 76),(R Z1391 u92 92),Z2349,Z3896⟩,⟨Z671,Z1583,(R Z2484 u108 108),Z4124⟩,⟨Z943,Z1800,(R (R Z2829 u53 53) u56 56),Z943⟩,⟨(R u21 Z1131 21),Z2009,Z3263,(R u21 Z1131 21)⟩⟩,⟨⟨Z400,Z1507,Z2373,Z3950⟩,⟨(R u15 Z740 15),Z1636,Z2592,Z4153⟩,⟨Z982,(R Z1865 u108 108),(R u121 Z2943 121),Z982⟩,⟨(R u85 Z1171 85),(R Z2060 u120 120),Z3420,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1193,(R u57 (R u41 Z2076 41) 57),Z3491⟩,⟨Z405,Z1514,Z2378,(R (R Z3957 u56 56) u120 120)⟩,⟨(R u15 Z780 15),Z1648,(R (R (R Z2616 u49 49) u59 59) u179 179),(R u15 Z780 15)⟩,⟨Z993,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2980 121),Z993⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),Z2214,Z3635⟩,⟨(R u15 Z525 15),Z1540,Z2399,(R (R Z4061 u56 56) u120 120)⟩,⟨(R u76 Z822 76),(R Z1735 u33 33),(R u60 Z2655 60),(R u76 Z822 76)⟩,⟨(R Z1040 u92 92),(R u101 Z1935 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z1040 u92 92)⟩⟩,⟨⟨Z160,(R Z1339 u74 74),Z2332,Z3756⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R u15 Z1561 15),Z2439,Z4107⟩,⟨Z924,Z1773,Z2771,Z924⟩,⟨(R u85 Z1104 85),(R Z1983 u167 167),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u85 Z1104 85)⟩⟩,⟨⟨Z288,(R (R (R Z1470 u25 25) u61 61) u157 157),Z2359,Z3909⟩,⟨(R Z695 u142 142),Z1597,Z2541,Z4133⟩,⟨Z956,(R Z1814 u97 97),(R (R Z2855 u117 117) u120 120),Z956⟩,⟨(R u21 Z1143 21),Z2029,(R (R Z3311 u120 120) u124 124),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1205 u56 56),(R u41 Z2124 41),Z3501⟩,⟨(R u1 Z417 1),Z1518,Z2383,(R (R Z4030 u56 56) u120 120)⟩,⟨(R u15 Z787 15),(R Z1655 u92 92),Z2630,(R u15 Z787 15)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3037 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1282 u81 81),(R (R Z2220 u105 105) u108 108),Z3645⟩,⟨Z532,Z1544,Z2409,Z4068⟩,⟨Z894,Z1751,(R u60 Z2662 60),Z894⟩,⟨(R u85 Z1060 85),(R u101 Z1939 101),Z3188,(R u85 Z1060 85)⟩⟩,⟨⟨Z177,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2341,Z3820⟩,⟨(R Z643 u5 5),Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4114⟩,⟨Z928,Z1785,Z2797,Z928⟩,⟨(R u85 Z1109 85),(R u101 Z1988 101),Z3246,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1487 85),Z2366,Z3916⟩,⟨(R Z720 u74 74),Z1606,(R (R (R Z2565 u49 49) u58 58) u178 178),Z4140⟩,⟨Z967,(R (R Z1842 u44 44) u164 164),(R u121 Z2932 121),Z967⟩,⟨(R u85 Z1157 85),Z2044,Z3318,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1216,(R (R (R Z2165 u74 74) u105 105) u108 108),Z3519⟩,⟨Z465,Z1529,Z2388,Z4049⟩,⟨(R u76 Z814 76),Z1712,Z2643,(R u76 Z814 76)⟩,⟨Z1019,(R u37 Z1908 37),(R u121 Z3041 121),Z1019⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3665⟩,⟨(R u76 Z547 76),Z1551,Z2416,Z4072⟩,⟨Z901,Z1755,Z2677,Z901⟩,⟨Z1076,Z1958,Z3200,Z1076⟩⟩,⟨⟨(R u76 Z182 76),(R Z1388 u92 92),Z2345,Z3854⟩,⟨(R (R Z666 u69 69) u79 79),(R u15 Z1572 15),Z2475,(R (R Z4120 u56 56) u120 120)⟩,⟨(R Z934 u81 81),Z1796,Z2806,(R Z934 u81 81)⟩,⟨Z1128,(R u101 Z1998 101),Z3260,Z1128⟩⟩,⟨⟨Z336,Z1503,Z2370,Z3945⟩,⟨(R u15 Z730 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2589,Z4147⟩,⟨Z971,Z1848,(R u121 Z2938 121),Z971⟩,⟨(R u85 Z1168 85),Z2052,Z3327,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1225,Z2170,Z3525⟩,⟨Z479,Z1536,(R u15 Z2392 15),Z4055⟩,⟨Z818,Z1726,Z2647,Z818⟩,⟨Z1031,(R u37 Z1915 37),(R u121 Z3143 121),Z1031⟩⟩,⟨⟨Z141,(R (R Z1335 u74 74) u92 92),(R u101 Z2322 101),Z3689⟩,⟨(R Z564 u79 79),Z1557,(R Z2432 u79 79),Z4103⟩,⟨Z920,(R Z1760 u97 97),(R (R Z2698 u120 120) u124 124),Z920⟩,⟨(R u21 Z1081 21),(R u37 Z1969 37),Z3208,(R u21 Z1081 21)⟩⟩,⟨⟨Z190,(R Z1392 u92 92),Z2351,Z3902⟩,⟨Z683,Z1584,(R Z2486 u108 108),Z4125⟩,⟨Z944,Z1808,(R (R Z2830 u53 53) u56 56),Z944⟩,⟨(R u21 Z1133 21),Z2011,Z3293,(R u21 Z1133 21)⟩⟩,⟨⟨Z401,Z1510,Z2374,Z3951⟩,⟨(R u15 Z743 15),Z1640,Z2593,(R (R Z4163 u56 56) u120 120)⟩,⟨(R Z985 u81 81),(R Z1866 u108 108),(R u121 (R Z2945 u105 105) 121),(R Z985 u81 81)⟩,⟨Z1182,(R Z2061 u120 120),Z3447,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
