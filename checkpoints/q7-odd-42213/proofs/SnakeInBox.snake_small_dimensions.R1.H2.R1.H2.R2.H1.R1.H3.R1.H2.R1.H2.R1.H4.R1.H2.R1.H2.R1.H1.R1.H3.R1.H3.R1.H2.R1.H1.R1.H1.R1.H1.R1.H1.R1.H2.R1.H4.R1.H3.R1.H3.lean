import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2595268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912769148) (lf 57349) (lf 57349)) (lf 11208507526) (lf 1679437) (lf 67076786634802)) (node (node (lf 9731940485) (lf 123159664394326) (lf 9731940485) (lf 9731940485)) (lf 1450033) (lf 14430150867) (lf 9445881521099197104318)) (node (lf 99516071190661) (lf 12819341499) (lf 12839366271999406669900) (lf 3309867)) (node (lf 14966841487) (lf 141300197695649) (lf 9445746396616225063072) (lf 3342703))) (node (node (node (lf 1409359877) (lf 105565196386356) (lf 1409359877) (lf 1409359877)) (lf 483363) (lf 15906480269) (lf 2072821)) (node (node (lf 927837190414786694) (lf 16912449638) (lf 927837190414786694) (lf 927837190414786694)) (lf 91880723694654925561987088) (lf 9003002018649834406036) (lf 3260675)) (node (lf 10256777027746147745798) (lf 12953559227) (lf 14832804045) (lf 3178821)) (node (lf 1319057) (lf 1859779) (lf 893035) (lf 117657408552976))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 3020201997) (lf 14966972615) (lf 16980598971)) (node (lf 1543675923) (lf 33538661720085) (lf 9076770979996205891734) (lf 3277077)) (node (lf 17593863946248) (lf 69823350956091) (lf 140202833862875) (lf 3293515)) (node (lf 123705863905425) (lf 56630687883271) (lf 16980484269) (lf 123155503644696))) (node (node (node (lf 22541666164743) (lf 1597547) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 12396644407632502292496) (lf 9445872513900345000124)) (node (lf 29138736029701) (lf 4228177943) (lf 6376087635) (lf 3326241)) (node (lf 1794203) (lf 35738356260897) (lf 1843297) (lf 3342687)) (node (lf 10773132750418740527108) (lf 1777801) (lf 131407344681134) (lf 1597603)))) (node (node (node (node (lf 286727) (lf 12885426216) (lf 286727) (lf 286727)) (lf 26940786647049) (lf 6241755205) (lf 2007251)) (node (node (lf 11610988677) (lf 14362214486) (lf 11610988677) (lf 11610988677)) (lf 35737416622097) (lf 14430134419) (lf 141304359002305)) (node (lf 14295408773) (lf 35738222026805) (lf 139103322218715) (lf 3244337)) (node (lf 999903581619568782) (lf 9445602264933595545760) (lf 1941669) (lf 3219847))) (node (node (node (lf 4630683653) (lf 117659824472116) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 6376005711) (lf 2007221)) (node (node (lf 44533509398537) (lf 16912449643) (lf 44533509398537) (lf 44533509398537)) (lf 106114751766673) (lf 1761367) (lf 3350935)) (node (lf 14429659287) (lf 12953559221) (lf 1826911) (lf 3293509)) (node (lf 12953329817) (lf 14295867589) (lf 1941739) (lf 15771762704))) (node (node (node (lf 2617434119) (lf 12885819456) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 14966972559) (lf 68727732019293)) (node (lf 1812127763) (lf 32988905898004) (lf 14564384981) (lf 3277079)) (node (lf 6789122479188201341064) (lf 8523341883) (lf 15101321431) (lf 3244369)) (node (lf 303139) (lf 13893165191) (lf 62129856897103) (lf 10201464856))) (node (node (node (lf 22541666230281) (lf 16912449603) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 123709085573265) (lf 2089087)) (node (lf 10182836929063844724740) (lf 4161060886) (lf 16846135515) (lf 3260709)) (node (lf 12684894357) (lf 35738289143840) (lf 53332555735073) (lf 3309923)) (node (lf 12148056197) (lf 745551) (lf 62129722499121) (lf 14362632278)))) (node (node (node (node (lf 1335429) (lf 14362001448) (lf 1335429) (lf 1335429)) (lf 26391030841352) (lf 6241755149) (lf 2023603)) (node (node (lf 1216014783430647814) (lf 15033262176) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 26941055115281) (lf 51132995510293) (lf 141304291885248)) (node (lf 1237015) (lf 68723839311925) (lf 16980353243) (lf 3277117)) (node (lf 53328528744465) (lf 1597507) (lf 61029808365607) (lf 83572547584016))) (node (node (node (lf 11074084997) (lf 15772057652) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 5302181903) (lf 8523849851)) (node (node (lf 2951695242168969052168) (lf 16912449648) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 434227) (lf 51682885648454) (lf 3293449)) (node (lf 963853893275631750) (lf 16980123837) (lf 69825498701911) (lf 3227975)) (node (lf 15101075617) (lf 1613957) (lf 1941613) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 62128917192783) (lf 68727664902236)) (node (lf 10134659219) (lf 9002857885867424759972) (lf 14564384921) (lf 3277083)) (node (lf 7969822190145161576584) (lf 140200686117051) (lf 140202699612375) (lf 3244381)) (node (lf 1351843) (lf 14027382981) (lf 69826438291535) (lf 1335336))) (node (node (node (lf 84122371432583) (lf 117661971955796) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 15101206673) (lf 69827176546398)) (node (lf 99516071190675) (lf 12886417560) (lf 1810525) (lf 3227943)) (node (lf 990895282853200020) (lf 106115691421873) (lf 53332488618016) (lf 3260781)) (node (lf 56628003282983) (lf 1679555) (lf 62129789599792) (lf 1335398)))) (node (node (node (node (lf 1335443) (lf 1925160) (lf 1335443) (lf 1335443)) (lf 483373) (lf 14027432077) (lf 1859795)) (node (node (lf 13892722831) (lf 139653010145376) (lf 13892722831) (lf 13892722831)) (lf 35737416572945) (lf 50583239688212) (lf 3187075)) (node (lf 47830433718279) (lf 11658900736126696767532) (lf 139103322218701) (lf 3211583)) (node (lf 1297089471455625232) (lf 811075) (lf 60480052543526) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 12885450816) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 14027448519) (lf 8523833403)) (node (lf 7674638256168252850316) (lf 417811) (lf 135804250415255) (lf 3211535)) (node (lf 18143619768329) (lf 16980091053) (lf 12913153249393756520526) (lf 3162443)) (node (lf 12953329809) (lf 14295801989) (lf 68726792233005) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 53331750395921) (lf 141304224653533)) (node (lf 1220629) (lf 9002857885867424645268) (lf 15101272217) (lf 3211553)) (node (lf 155037179535378) (lf 17114325179) (lf 14967038159) (lf 3244383)) (node (lf 1351717) (lf 1777863) (lf 110621361578709332567638062) (lf 12886237248))) (node (node (node (lf 9731907717) (lf 15772319828) (lf 9731907717) (lf 9731907717)) (lf 12819226767) (lf 5704933395) (lf 572024230268092478)) (node (lf 117110136283283) (lf 8254890043) (lf 53332555767885) (lf 3162411)) (node (lf 10403111055) (lf 141300197728441) (lf 8302034753247350751392) (lf 3244399)) (node (lf 3154436103) (lf 1925327) (lf 1007667) (lf 1925283))))) (node (node (node (node (node (lf 155653) (lf 17046683683) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 5436448837) (lf 2023669)) (node (node (lf 112709673787525) (lf 14362132566) (lf 112709673787525) (lf 112709673787525)) (lf 35737416622121) (lf 14698586323) (lf 9445881518900173848766)) (node (lf 117108257235077) (lf 12685107355) (lf 12839492374438441861196) (lf 3326251)) (node (lf 855771900466610318) (lf 141300197630113) (lf 1859683) (lf 3252619))) (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (lf 876603) (lf 8707854109071898083468) (lf 16980549845)) (node (node (lf 1187857) (lf 17046683750) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 9002984002601856041108) (lf 3293443)) (node (lf 10268893331) (lf 12685107381) (lf 16980353237) (lf 3195205)) (node (lf 1581217) (lf 1613893) (lf 909419) (lf 123154966773776))) (node (node (node (lf 1543577607) (lf 12885737536) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 16040714439) (lf 17114816731)) (node (lf 1812111379) (lf 32988906012708) (lf 9076798002144061472918) (lf 3293461)) (node (lf 17593863929864) (lf 4362592303) (lf 15101321435) (lf 3342667)) (node (lf 123708011454617) (lf 12027664488512300269574) (lf 1135037413930401964) (lf 10201382936))) (node (node (node (lf 13745036271621) (lf 1925315) (lf 13745036271621) (lf 13745036271621)) (lf 7449485359) (lf 12396716465226540220432) (lf 9445872513899808129212)) (node (lf 46730922074117) (lf 4161159206) (lf 8255168603) (lf 3178789)) (node (lf 10403094669) (lf 35738356162593) (lf 53332690051153) (lf 3162467)) (node (lf 99517413499013) (lf 972891882010476680) (lf 62129856946257) (lf 14227767331)))) (node (node (node (node (lf 286739) (lf 548904) (lf 286739) (lf 286739)) (lf 216195324652584968) (lf 7315497029) (lf 2007219)) (node (node (lf 13758472325) (lf 138552827412566) (lf 13758472325) (lf 13758472325)) (lf 62126769446959) (lf 1744981) (lf 141304358772929)) (node (lf 14295670933) (lf 68723839311931) (lf 15101305051) (lf 3326257)) (node (lf 999903581619536014) (lf 9445602264933595480224) (lf 15906414757) (lf 3277179))) (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 7449747535) (lf 16443416757)) (node (node (lf 2951623176328392572936) (lf 16913358972) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 105564995961004) (lf 52232641470535) (lf 3178761)) (node (lf 118207768879239) (lf 139101174472885) (lf 53332690034775) (lf 3342661)) (node (lf 15100813465) (lf 1679557) (lf 1958123) (lf 9664593936))) (node (node (node (lf 4764917767) (lf 138551351017536) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 16040714383) (lf 68727732019261)) (node (lf 3422740499) (lf 103916265447589) (lf 119311441764505) (lf 3293463)) (node (lf 7969714099905612644488) (lf 8523341871) (lf 140202833862863) (lf 3342673)) (node (lf 319523) (lf 14430036103) (lf 62129856897071) (lf 138548666662936))) (node (node (node (lf 9739988966106397196292) (lf 16913031292) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228243471) (lf 15101206733) (lf 69827243663455)) (node (lf 10182981044251920580612) (lf 106115288703129) (lf 14832853147) (lf 3309861)) (node (lf 14832279693) (lf 35738289045536) (lf 53332622934096) (lf 3342691)) (node (lf 810742502000967812) (lf 876635) (lf 62129789829200) (lf 15033172003)))) (node (node (node (node (lf 1597573) (lf 15033172008) (lf 1597573) (lf 1597573)) (lf 26391030824968) (lf 14027432133) (lf 2056419)) (node (node (lf 9731956871) (lf 15772418144) (lf 9731956871) (lf 9731956871)) (lf 62125695672361) (lf 50583239802948) (lf 141304291655872)) (node (lf 1677910035) (lf 68723839311917) (lf 123709890928845) (lf 3309885)) (node (lf 53330676293657) (lf 565315) (lf 56631493189671) (lf 9663963152))) (node (node (node (lf 13221568645) (lf 12080513076) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 7449862223) (lf 8389615707)) (node (node (lf 6493974569610265067656) (lf 17046683760) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 51682885648406) (lf 3326217)) (node (lf 1253401) (lf 12685058221) (lf 69825498701903) (lf 3260743)) (node (lf 10805780625) (lf 14295867589) (lf 68727060930637) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 53331750412305) (lf 68727664902204)) (node (lf 10403094675) (lf 9002857885867424759956) (lf 15101272277) (lf 3293467)) (node (lf 7969822190145161560200) (lf 12953575599) (lf 14967070935) (lf 3277149)) (node (lf 1368227) (lf 1630405) (lf 69826438291503) (lf 12080021539))) (node (node (node (lf 9731907719) (lf 123159530176596) (lf 9731907719) (lf 9731907719)) (lf 12819243183) (lf 1728595) (lf 69827176546366)) (node (lf 117108257235091) (lf 1531963) (lf 53332555817045) (lf 3260711)) (node (lf 990895282853200012) (lf 106115691389105) (lf 123710025212121) (lf 3309933)) (node (lf 2751782919) (lf 1925325) (lf 62129655382064) (lf 876579)))) (node (node (node (node (lf 1597587) (lf 917544) (lf 1597587) (lf 1597587)) (lf 385059) (lf 14832738501) (lf 1859763)) (node (node (lf 11745222791) (lf 876646) (lf 11745222791) (lf 11745222791)) (lf 62126769446953) (lf 121510330785941) (lf 3195139)) (node (lf 5838675991) (lf 11658900734477227950124) (lf 15101305037) (lf 3277119)) (node (lf 1297089473536073752) (lf 1614019) (lf 56631426072614) (lf 105562780467216))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 14966989007) (lf 114248139091603012690067514)) (node (lf 7674638256168252850312) (lf 12550840499) (lf 9076798002144061571270) (lf 3244303)) (node (lf 18143619751945) (lf 9298023808194401697964) (lf 12913288357932669026382) (lf 3195211)) (node (lf 15100813457) (lf 1630279) (lf 13429734148749316948012) (lf 13087473688))) (node (node (node (lf 7305658333200028598407) (lf 835651) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8707709976289488437388) (lf 62127843418129) (lf 139104127525053)) (node (lf 29138736029715) (lf 4228276263) (lf 1794139) (lf 3244321)) (node (lf 155037179789339) (lf 17114325167) (lf 17114587351) (lf 3277151)) (node (lf 29140078370853) (lf 1630345) (lf 110621361574202983892762670) (lf 548899))) (node (node (node (lf 10268778629) (lf 14227996756) (lf 10268778629) (lf 10268778629)) (lf 16040583343) (lf 6107619411) (lf 9445881521099734106334)) (node (lf 10268876933) (lf 4228341787) (lf 68725987057749) (lf 3195179)) (node (lf 12819062935) (lf 141300197728433) (lf 9445746397716005191840) (lf 3260783)) (node (lf 6912598055) (lf 1794243) (lf 811091) (lf 917539))))) (node (node (node (node (node (lf 286725) (lf 17046986878) (lf 286725) (lf 286725)) (lf 22542605918217) (lf 6241787981) (lf 2056437)) (node (node (lf 11611021453) (lf 14362173526) (lf 11611021453) (lf 11611021453)) (lf 26941189333009) (lf 14295916691) (lf 9408965512754617893054)) (node (lf 117110136316053) (lf 9224227824150620029082) (lf 12839492372788973043788) (lf 3178801)) (node (lf 999887088542466190) (lf 7121298999747529801888) (lf 13060772241828601151522) (lf 3187075))) (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 1695823) (lf 16980549813)) (node (node (lf 26940249612297) (lf 917611) (lf 26940249612297) (lf 26940249612297)) (lf 91882494649641645491191824) (lf 9003002017000365523092) (lf 3318163)) (node (lf 118207768879251) (lf 16980091067) (lf 16980353229) (lf 3227973)) (node (lf 1843361) (lf 46734412128261) (lf 876643) (lf 9664512016))) (node (node (node (lf 2617319431) (lf 12885778496) (lf 2617319431) (lf 2617319431)) (lf 4094009357) (lf 13893165199) (lf 17114816699)) (node (lf 3422724115) (lf 32988906012692) (lf 9076798001593970114710) (lf 3326229)) (node (lf 101715094462601) (lf 8523358271) (lf 123710025162959) (lf 3178833)) (node (lf 123708011454609) (lf 12027736546106338197510) (lf 1957999) (lf 10201423896))) (node (node (node (lf 22541129293829) (lf 917571) (lf 22541129293829) (lf 22541129293829)) (lf 4228243495) (lf 15101206735) (lf 9335178535360133824700)) (node (lf 46732801155093) (lf 4161159190) (lf 4501428942933745877018) (lf 3195173)) (node (lf 14832328853) (lf 35738221944865) (lf 53332690051105) (lf 3195235)) (node (lf 12148121765) (lf 647245) (lf 62129856946225) (lf 14228414548)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597480) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26391030841380) (lf 5167947789) (lf 2056439)) (node (node (lf 13758734477) (lf 139652339056726) (lf 13758734477) (lf 13758734477)) (lf 62125695688721) (lf 51132995624981) (lf 141304224555201)) (node (lf 117110136283269) (lf 68723570860085) (lf 139103053766869) (lf 3178813)) (node (lf 1318945) (lf 9445602264933327044768) (lf 1099008066618687652) (lf 3309947))) (node (node (node (lf 9463472261) (lf 12080431156) (lf 9463472261) (lf 9463472261)) (lf 1433763) (lf 6375989319) (lf 17114783959)) (node (node (lf 2951695233922430500872) (lf 17046683755) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 97318457409680) (lf 52232641470487) (lf 3211529)) (node (lf 14429642899) (lf 12953559213) (lf 69825498701915) (lf 3162439)) (node (lf 12953329809) (lf 1745093) (lf 1925347) (lf 138548129792016))) (node (node (node (lf 4765048839) (lf 139650862661696) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 8781650092566125265038) (lf 68727731888189)) (node (lf 5570224147) (lf 103915996881045) (lf 15101272279) (lf 3326231)) (node (lf 7969822190145161576596) (lf 11732696719620923932718) (lf 15101321423) (lf 3277139)) (node (lf 417827) (lf 118211393151111) (lf 69826572574799) (lf 139648178307096))) (node (node (node (lf 9740061023700435124228) (lf 17046683715) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449600047) (lf 14027432081) (lf 69827243532351)) (node (lf 10182981059645083369476) (lf 12886417588) (lf 14967070875) (lf 3326245)) (node (lf 846764701211852940) (lf 35738154827808) (lf 53332622934048) (lf 3178861)) (node (lf 1368103) (lf 12175328519692063703106) (lf 62129789829168) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 835624) (lf 1335431) (lf 1335431)) (lf 385069) (lf 14832771277) (lf 2056403)) (node (node (lf 113809185431687) (lf 15033303136) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 50583239802900) (lf 141304157438144)) (node (lf 47830433718291) (lf 68723570810925) (lf 139103322218709) (lf 3326269)) (node (lf 53330676293649) (lf 581699) (lf 61029808136231) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 138550545711156) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 6375989263) (lf 8389615675)) (node (node (lf 7674566190327676371080) (lf 139654889193596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187603) (lf 47834259308566) (lf 3178765)) (node (lf 18143619768341) (lf 139100905971885) (lf 69825364451415) (lf 3293511)) (node (lf 12953329817) (lf 117111747289221) (lf 68727060930605) (lf 10200875032))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 62127843434513) (lf 68727664771132)) (node (lf 10403111059) (lf 9002839869819446395028) (lf 123709622493337) (lf 3326235)) (node (lf 1269787) (lf 140200686117039) (lf 17114587355) (lf 3342685)) (node (lf 1466531) (lf 1712327) (lf 110621361578709332567834702) (lf 12080930868))) (node (node (node (lf 10268778631) (lf 14227914836) (lf 10268778631) (lf 10268778631)) (lf 11879702671) (lf 5839167571) (lf 69827176415294)) (node (lf 12147925139) (lf 4228358203) (lf 68725987057755) (lf 3309863)) (node (lf 990895282853150860) (lf 141300197744817) (lf 141302345474265) (lf 3342701)) (node (lf 6912548903) (lf 1695939) (lf 1007715) (lf 1925155)))) (node (node (node (node (lf 873787397950718084) (lf 16912449576) (lf 873787397950718084) (lf 873787397950718084)) (lf 483375) (lf 13758931085) (lf 1728691)) (node (node (lf 13892706439) (lf 1925222) (lf 13892706439) (lf 13892706439)) (lf 62125695639569) (lf 9003002018649834406084) (lf 3227907)) (node (lf 5838659603) (lf 11658900736126696718380) (lf 16980386013) (lf 3326271)) (node (lf 1297089473536073744) (lf 1630403) (lf 60480052314150) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 116561118134336) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 16040730831) (lf 17114833147)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 8191327264458147414166) (lf 3178773)) (node (lf 17593863946260) (lf 1564735) (lf 12913288357382577635406) (lf 3244363)) (node (lf 15101075617) (lf 56630687948871) (lf 13429788191944845393964) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 1597542) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 62128917192721) (lf 9445872513900345131228)) (node (lf 46730922074131) (lf 4228276247) (lf 6376104027) (lf 3277089)) (node (lf 1269907) (lf 1581121) (lf 17114587343) (lf 3293535)) (node (lf 29139809902597) (lf 1777861) (lf 140203773255855) (lf 1597475))) (node (node (node (lf 10268844169) (lf 138552693194836) (lf 10268844169) (lf 10268844169)) (lf 16040452239) (lf 5839151123) (lf 9445881521099734106302)) (node (lf 12147957909) (lf 8254906427) (lf 68725987057741) (lf 3244331)) (node (lf 14966841499) (lf 106115288670369) (lf 9445746397716005126304) (lf 3285391)) (node (lf 6912532487) (lf 1925339) (lf 811059) (lf 1335408))))) (node (node (node (node (node (lf 155655) (lf 12080021544) (lf 155655) (lf 155655)) (lf 26940786663433) (lf 7315529805) (lf 2007267)) (node (node (lf 13758505101) (lf 15772336214) (lf 13758505101) (lf 13758505101)) (lf 62125695688745) (lf 14698602707) (lf 141304359002337)) (node (lf 12147925125) (lf 1548349) (lf 123709890978005) (lf 3211569)) (node (lf 999903581619568790) (lf 9445602264933595545776) (lf 1941701) (lf 3195259))) (node (node (node (lf 2483200005) (lf 116560312827956) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 5436465223) (lf 2007253)) (node (node (lf 44532435656713) (lf 1925232) (lf 44532435656713) (lf 44532435656713)) (lf 106114751783057) (lf 9003002018649834291348) (lf 3326211)) (node (lf 10268893319) (lf 106115557138605) (lf 9298167940976811344076) (lf 3260741)) (node (lf 10805780625) (lf 1459208065340948484) (lf 1007723) (lf 9664552976))) (node (node (node (lf 4764803079) (lf 15772155968) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 16040845519) (lf 2072701)) (node (lf 5570207763) (lf 29140413874196) (lf 123709622509781) (lf 3211543)) (node (lf 101715094446217) (lf 69823350956079) (lf 140202833862871) (lf 3211601)) (node (lf 1335331) (lf 14430101703) (lf 69826572574823) (lf 15771828248))) (node (node (node (lf 22541666164741) (lf 1597552) (lf 22541666164741) (lf 22541666164741)) (lf 3154436111) (lf 14027448465) (lf 9445872510601273245884)) (node (lf 46732801122309) (lf 3355754518) (lf 14967087323) (lf 3227941)) (node (lf 14832328845) (lf 35738289143856) (lf 53332689952801) (lf 3228003)) (node (lf 11611185285) (lf 745549) (lf 62129856716849) (lf 14362001443)))) (node (node (node (node (lf 1106053) (lf 14227767336) (lf 1106053) (lf 1106053)) (lf 22542538801160) (lf 7315628109) (lf 2023635)) (node (node (lf 918828891648401540) (lf 15033221216) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605737) (lf 46734814781461) (lf 141304291885280)) (node (lf 7822230218758660702340) (lf 35738221977645) (lf 14832853205) (lf 3244349)) (node (lf 35736342700049) (lf 9445602263833815416992) (lf 61029808365639) (lf 3342715))) (node (node (node (lf 10000343173) (lf 12080472116) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 7449731143) (lf 2056315)) (node (node (lf 2951695242168969052172) (lf 17047576702) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1466419) (lf 52232641372183) (lf 3227913)) (node (lf 14429642887) (lf 139101174472877) (lf 53332690001999) (lf 3211591)) (node (lf 15100813457) (lf 14295801989) (lf 2056427) (lf 139647641436176))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 1712209) (lf 68726792364093)) (node (lf 3025491222364862709779) (lf 6936804533563976614036) (lf 123709622509721) (lf 3244315)) (node (lf 7969822186296669536392) (lf 12953575611) (lf 17114603743) (lf 3178845)) (node (lf 811043) (lf 963883583311200390) (lf 69826572574767) (lf 327715))) (node (node (node (lf 9740061028098481635332) (lf 17047249022) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 4058562945784431820814) (lf 123709085556881) (lf 69826438225983)) (node (lf 10268876947) (lf 12416614552) (lf 9224371956933029675162) (lf 3211559)) (node (lf 990879889287708812) (lf 106115691421881) (lf 53332622835744) (lf 3244397)) (node (lf 3154452519) (lf 1695949) (lf 508967238280806448) (lf 835619)))) (node (node (node (node (lf 1597575) (lf 876584) (lf 1597575) (lf 1597575)) (lf 368675) (lf 15906513101) (lf 2056371)) (node (node (lf 11745239183) (lf 138553498501216) (lf 11745239183) (lf 11745239183)) (lf 62126769446957) (lf 46734747664404) (lf 3162371)) (node (lf 1677910023) (lf 11658630518499585720364) (lf 15101305045) (lf 3162431)) (node (lf 1297071879269580816) (lf 680003) (lf 60480052543558) (lf 9664004112))) (node (node (node (lf 13221601413) (lf 139650057355316) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 7449731087) (lf 8523833435)) (node (lf 7674638247921714299016) (lf 483379) (lf 51682885550102) (lf 3244301)) (node (lf 13745439023113) (lf 16980091061) (lf 69825364418639) (lf 3342663)) (node (lf 15100813465) (lf 13758931077) (lf 62129722466349) (lf 98966247473176))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 62128917192781) (lf 68726725247036)) (node (lf 7748434236364146507923) (lf 9002857884217955877012) (lf 14564368537) (lf 3178785)) (node (lf 155035032051730) (lf 17114341567) (lf 140202699579599) (lf 3211615)) (node (lf 1859747) (lf 14027382921) (lf 110620845065368920025317422) (lf 12885426211))) (node (node (node (lf 84122371432581) (lf 14227955796) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 6107603027) (lf 69826371108926)) (node (lf 14295408787) (lf 4094124083) (lf 68725718605909) (lf 3326247)) (node (lf 12819112087) (lf 106115557171377) (lf 9445746397716005191888) (lf 3211631)) (node (lf 56627600613383) (lf 1794255) (lf 1007699) (lf 1335403)))) (node (node (node (node (lf 1089541) (lf 17046683688) (lf 1089541) (lf 1089541)) (lf 876591) (lf 15906611405) (lf 9224480056518695862450)) (node (node (lf 13892968591) (lf 917606) (lf 13892968591) (lf 13892968591)) (lf 62126769446929) (lf 8117540287063797563540) (lf 3252619)) (node (lf 5838659591) (lf 106115557187765) (lf 139103053717709) (lf 3350935)) (node (lf 1319065) (lf 1728707) (lf 1925227) (lf 116557896908816))) (node (node (node (lf 7231862348606289805445) (lf 117660629778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 14027448463) (lf 16980599003)) (node (lf 1204243) (lf 1482805) (lf 9076798002144061571222) (lf 3227925)) (node (lf 13745371906056) (lf 4362592315) (lf 123710025195735) (lf 3260747)) (node (lf 106113677861009) (lf 56630151012359) (lf 16980484301) (lf 117657945423896))) (node (node (node (lf 13745036271623) (lf 1925187) (lf 13745036271623) (lf 13745036271623)) (lf 3288719399) (lf 12396716473473078771788) (lf 9445872513900345131196)) (node (lf 46732801122323) (lf 3422871575) (lf 8255152219) (lf 3293473)) (node (lf 1532059) (lf 35738356260913) (lf 9371954918371161194702) (lf 3318163)) (node (lf 10773096719422698307588) (lf 1777873) (lf 139654017663150) (lf 1335363))) (node (node (node (lf 1207006484530044932) (lf 139652204838996) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 8781505959783715618958) (lf 102157552558725185994768402) (lf 9445881521099733975230)) (node (lf 14295441557) (lf 4501284810151336230938) (lf 68725718556749) (lf 3260715)) (node (lf 14966841495) (lf 141300197695665) (lf 9445746397715736690848) (lf 3309935)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 679987) (lf 16912449571))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12c231dc5a70c75 0x199245bc3bd0a5e 0x39409e48b98a46 0xb3c30582d89177) (w 0x41c0f18333059f 0x22fe3188674917b 0x7aa460c4750965 0x5b2461c0fb01fa)) (q (w 0x124a462c25104a6 0x8d2463c6510bee 0x19d21a8c35106aa 0x16422643558bee) (w 0x9cc13b854d0316 0x232e20e808e9193 0x198e33386050cc5 0xac4333c0e50589))) (q (q (w 0x233e17582d2919b 0x155c25d48d18652 0x17f417348d38c5a 0x7bc17148d58b36) (w 0x77c112834b11af 0x1a6434f86e30dfa 0x236600686970d3a 0x4f246dc27d0141)) (q (w 0x171c33948dd8236 0x183c30a867a91bf 0x238e2fc82e491c3 0x127a472c5ff0965) (w 0xb9224fc4a70c12 0x18f432e44a78562 0x11d424a48e78c46 0x23ae31684be91d3)))) (q (q (q (w 0x3d40b648ed8252 0x49c00e48ef82ba 0x183c26148f18246 0x15141e384bd897a) (w 0x23d61d784a291e7 0x1df437948f7821a 0x225c0d8884a8de7 0x23ee175880891f3)) (q (w 0x23f61a783530469 0x209a47fc1a902a1 0x1a24330490189ae 0x1e2439d49038c7a) (w 0x1dc63be8770920b 0x240a483c63d0cc1 0x12c2484c32b0c4a 0x1a2c2bd490b88ea))) (q (q (w 0x243e0d8854f121b 0x21ca488c1ab0295 0x2202489c4d909ae 0x16a48ac4d909a2) (w 0x135c41e49178796 0x246e2fb86709233 0x23ec3da491d8962 0x24861d4849c923f)) (q (w 0x2262491c4d91081 0x18f432f492589b2 0x156c1e584c2924f 0xf2c25e44c38c5a) (w 0x24ae1a286749253 0xb4a496c687120d 0x1b1c090492f8c22 0x9ac13382e29263))))) (q (q (q (q (w 0x24ce1d4849e84cf 0xb1a0c2c19f0309 0x16c433249358562 0x156c25e493789e2) (w 0x1a9635286ca9273 0x201a365c1ed05c5 0x41443f493b91f6 0x41443d493d906e)) (q (w 0x1d7c3a0493f9066 0x250611283ed0e02 0x24724a1c2bd05a5 0x7248ec431086e) (w 0xcac33049458796 0xe324a4c625128f 0x1c0a4a5c1a906ae 0x1282381c2250d52))) (q (q (w 0xd5c0c5494d8902 0xcdc3128660929f 0x254e320823492a3 0x52a476c55b11d9) (w 0x3fc4134955833e 0x188c250495781fa 0x1aa436649598a46 0x256e12482348d9b)) (q (w 0x125a4aec6090cc1 0xf2c260495f88ea 0x258e31e87cc92c3 0x2596291863d12a1) (w 0x1f2a4b3c61d0949 0x70c410496989f6 0xe744a2496b9056 0x6dc0da8840928b)))) (q (q (q (w 0x25be2a484bc92db 0x5224b8c6370ce9 0x17fc24b49738352 0x1c06380822492eb) (w 0x25de0d5854f0afd 0x25424bcc4eb0af5 0x153c4a7497b8a3a 0xd54259494f8362)) (q (w 0x1fa442a88f092fb 0x1f94478497f8252 0xcc41c748f190a2 0xd141744981836a) (w 0x261629089329307 0x52a4c3c3ad0945 0xa6c1b5498980fa 0x6341b6498b868a))) (q (q (w 0x263e3188654931b 0x54a4c8c34505c5 0xac4161499381f6 0x1104276855e932b) (w 0xb124cbc18b0306 0x147c49049998bfe 0xfb448287769337 0x17e4495499d8bae)) (q (w 0x268631e867a933f 0x1bf44d1c7830d39 0x268c39e49a5801a 0x83a4d1c3ed001a) (w 0x14c425849a78056 0x26ae1a2836a9353 0x13ba4d6c16109dd 0xb8a4d7c1610a22)))))) (q (q (q (q (q (w 0xce411a49b18562 0x1aa43534325864a 0x1aa615e80d68d4f 0x26ce34c8721074d) (w 0x250a4dac3ed0e72 0x18bc33a494381ea 0x30c0ab49b7867a 0x18c432840c3892a)) (q (w 0x26ee1a289b09373 0x15b24dec33d05c5 0x64c1b449bf8326 0xdb24e1c3111383) (w 0x64c14d89c58622 0x27263228234938f 0x272e298811b096d 0x23f24e6c5b50ca5))) (q (q (w 0x68c1c7838d065a 0x274622e856e939f 0x324e9c3111199 0x125234ec69f0d3a) (w 0x6e41c5469f8bfe 0x1a7e34f82c693ab 0x5024ebc15f030d 0x46c25a49d980d2)) (q (w 0x19524eec47513b7 0x44409e49df8622 0x278e205865093c3 0x1ce434c876d0b75) (w 0x57c0b949e587da 0x27a6072893493cf 0x1a7a4d2c9a50449 0x17e416249eb81ca)))) (q (q (q (w 0x277e4ef831101ca 0x8924f6c809100e 0x17f417146fd8dfa 0x12542fb865093df) (w 0x1cf639e83ec93e3 0x8d218fc31f0469 0x19524f9c3330646 0x27de24989f58bee)) (q (w 0x27e64a8861705ad 0x27ee32185551359 0x5d24fec0e5058d 0xabc16b49ff8102) (w 0x280e2fc86749403 0x1a6634c86970019 0x1a5a502c15d030d 0x15b234bc00d1366))) (q (q (w 0x16bc4e449b38a52 0x281e27d856c9393 0x27f60e481cd13f9 0x502504c0690f41) (w 0x11d425a4a0b822e 0x283e31e867c941b 0xb9a508c1ad0f41 0x17fc1734a138562)) (q (w 0x46c50bc4b5142b 0x286e14d836c9433 0x5c250ec0e10285 0x21405c4a1f82ba) (w 0xb142fc86549443 0x289620f849c9447 0x127a513c11105cd 0xeb424e4a298772))))) (q (q (q (q (w 0x2044298881e9457 0x28be03b80b4945b 0x5c2518c5230941 0x5740c14a3382c2) (w 0x28de0cf814c946b 0x62a51cc0d90929 0xc543294a3b833e 0x24143ab4a3d8b6a)) (q (w 0x28fe29e890587da 0xcea517c081145d 0xa641b64a418606 0x291627d85709487) (w 0x1174523c1950ae1 0x292e22e85709493 0xb5218fc327063d 0x173c3384a4d83d2))) (q (q (w 0x29462a48578949f 0x17b2529c11b05cd 0x17ec2cb4a558b62 0xc7a52cc4b514af) (w 0x296e1c68389054e 0x197c1c485c106a1 0xb4252ec63d0656 0x93c32f86170492)) (q (w 0x29860f288fc94bf 0x5d2531c5c70ce1 0x12242604a65810a 0xe3c12482ce94cf) (w 0xcac455831e94d3 0xc84196823494d7 0xcb62a7867e8643 0x166a391c7890e45)))) (q (q (q (w 0x7d42ce4a6d8bf6 0xb52538c5c714df 0x29ce08081530062 0x160253ac5f50b2d) (w 0x29e628c8a7788d6 0x163253dc6310ce1 0x15242bf42cd859a 0x264e03d899294fb)) (q (w 0xc7c47e82710719 0xaa447e4a7f864e 0x9fa540c389071e 0x29fc47e82a7012e) (w 0x29fe5408327063e 0x364330861705a5 0x2a0e249849709e2 0xc12536ca6d0969))) (q (q (w 0x16c42c64a8582be 0x21ec2e38874950f 0x9ce139895a9513 0xe3c16982d90576) (w 0x181c30d82d485b3 0x1a9e353800c92b7 0x1eba545c5470979 0x2932546c8b3053a)) (q (w 0x7a41674a4d8c52 0x2a4604980ba951f 0x17b2549c54711d5 0xb343324a958b8e) (w 0x2a5e2e28684859b 0xa643d54a99867a 0xd40ba4a9b8536 0x1e4414e87c8953b))))))) (q (q (q (q (q (q (w 0x2a8604c844c953f 0x2a8e3d6829d1161 0x2a963cf829d10f5 0x14602880550165) (w 0x197a02ac2771391 0x113c2f94aa78c42 0xcc2514aa98b62 0x2ab614e88489557)) (q (w 0x18c43394aaf8f36 0x2ace1dd83e29563 0x163255ac5b31369 0x2ae632e8ab78c26) (w 0xb6430b85a90cbd 0xb66195838905a6 0x1a06340860d0d05 0x232a341c44b11b5))) (q (q (w 0x74c10048cb806e 0x8061ce83ce83a7 0x177a1e7c5ab0bc1 0x133447945df8b56) (w 0x170e2d485c28bc3 0x9ca0f5c1d103d5 0x3f4468427383a2 0x16f62d085bc91a3)) (q (w 0x7fa2ddc5a10b75 0x74446141ff8396 0x11fe1cb847e9187 0xf0a1d3c393074d) (w 0xe541e243c3872a 0x17662d185d8878b 0x17522edc5a30bb5 0x168c2eb45d58b46)))) (q (q (q (w 0x16162d285848baf 0x7820efc1c903bd 0x4bc26141e18392 0x236e0d98a2e8987) (w 0x297a479c6211571 0x6b45404335866a 0x247629b891c945f 0x29fa52fc5a11569)) (q (w 0x9d44644a7f835a 0x29763108a5c9193 0x2362540c6251505 0x1a8c00648d98392) (w 0x1a6e34d800c8d47 0x892006c6a10019 0x1bec11246a18df2 0x89637f82248df3))) (q (q (w 0xfb237dc73907d9 0x1cfc1f646ff8e76 0x1cee3a083ec8e73 0x11fa1f6c74307d9) (w 0x1d9c2c2447f8e9a 0x1d063b585848e7f 0x16123a1c7650b09 0x1d8c2c2474d8ed2)) (q (w 0x1d8e3c5863a8b0b 0x18ea3b2c78f0c75 0x1e3431d47678f0e 0x1c5e3c287168c77) (w 0x1a82396c7850e59 0x1e1437d46a18f0a 0x16163c285848df7 0x1a6a372c7890dc9))))) (q (q (q (q (w 0x1e2437c469b8f12 0x1bfe3c486fe8df3 0x1d9a3a1c7890e85 0x1e0c35747678f12) (w 0x1afe3c186be8d5f 0x1bc2373c7830dcd 0x1e0c39246f18f06 0x1cc63c187308e4b)) (q (w 0x1ba239fc7830e7d 0x1df43bd46e98efa 0x1c9e3be87268ed3 0x32399c77d0e65) (w 0x1df4112400d8efa 0x1ce63be8738844b 0x1b0a358c75f0d61 0x1d7c36946c38ebe))) (q (q (w 0x1b7e3af86de8da7 0x1cd2394c75f0e51 0x1d7c3ae47358ebe 0x1a8e3af86a28ebb) (w 0x1c7239dc75f0e75 0x1c7c376471d8e3e 0x1b5638f86d48ddb 0x1aca37bc71f0ded)) (q (w 0x1c7c36246b38e3e 0x1c5638f87148d8b 0x1c2a370c71f0dc1 0x218c00e470b8e3e) (w 0xfd61fa801c8e3f 0x721cfc39f0039 0x1f7400e439b8736 0x1dae430801c8ebf)))) (q (q (q (w 0x721c8c3910039 0xe8400e439d873a 0xfc61f8801c8743 0x721fdc3fb0039) (w 0x214400e477b901a 0x1e0e41d801c8efb 0x723c2c86b0039 0x219c00e478790de)) (q (w 0x1e2e42a801c8f13 0x723c6c85d0039 0x216400e478f8f76 0x1f76412801c8f77) (w 0xffa00ec79d0039 0x1f841ff401b8036 0x4e00983fe8f3b 0x1e7200bc01707fd))) (q (q (w 0x1fe438f43ff8ff2 0x1d7e0e3875e8e3f 0xe423b5c7f70ed5 0x75c1d043918fbe) (w 0x1d060e787408743 0x16123a6c1cf0e99 0x73c3a14585839e 0x1cfe0e7873e8e87)) (q (w 0x1df23bdc7d10ef5 0x1f643c1477d8fca 0x1e1640087848f07 0x1e223c3c8050f0d) (w 0x1fa43c547898ffa 0x1e363f8878c8f17 0x1eea3c7c7b30f1d 0x1f543ee479d8fda)))))) (q (q (q (q (q (w 0x763ca801c8f77 0x297a19ac6250669 0x1a2452e47958726 0x1f8654386568fbb) (w 0x127c25184f10c32 0xebc1cf47f98c4e 0x1454250849f090a 0xacc4d2480d8c46)) (q (w 0xb140ee8825856a 0xac4162483b8592 0x3cc081877a90a3 0x20cc2e3882c90ab) (w 0x217614f836a90b3 0x152430c0690425 0xe2433f86810496 0x18b42ad8357071a))) (q (q (w 0x218614e886080ab 0x268a431c2af05c9 0xb12433c47908ee 0x93c4a9486b92ea) (w 0x2692127c6630cc2 0x19fa437c1f103ee 0xa9c11a49538c7a 0x44c34e49758552)) (q (w 0x29760fa85989347 0xfb24b8c52d12e1 0x56252fc45108ae 0x185426040c98192) (w 0x15c449b85f29507 0x2ad615d8a84926f 0x2ae61c589750c82 0x2aee0a082e10421)))) (q (q (q (w 0x17b255ec2b71349 0x83255fc5a10b46 0x26ba560c1cb0392 0x26be31f8553090e) (w 0x2b0e244812d01ad 0x2b1607a815d057a 0x36409a886305ad 0x1cec3b985bc90c7)) (q (w 0x2b2615c82e4958f 0x6344f04acb8226 0x2b36279849293c3 0x2b3e279852d0ad9) (w 0xb92568c62d12a5 0x8943884ad38bfe 0x24c0c54ad58636 0x156c1ab8ad095af))) (q (q (w 0x343604ad18d12 0x2b6e0d0879a95b3 0x128256ec1f50b35 0xf1c4694adf8216) (w 0x2b8e228857095c3 0x4c00b801b0f05 0x2b9e2fc82e295cb 0x173431c84f91281)) (q (w 0x25c433b86750ad6 0x2bae0f982e695d3 0x22bc00980170f0d 0x20403c80bc95db) (w 0x2bc6344895295df 0x1252548c0731521 0x16c42f54af389e2 0x2bde1ab838a95eb))))) (q (q (q (q (w 0x2f257cc5c70b2d 0x1e40098afb88ce 0x115c2b84afd8102 0x16842d185ea95ff) (w 0x268e08b89a29603 0x24a2581c5c70bd5 0x194c4544b05825e 0xc5a583c5a10b4e)) (q (w 0xbe43508b098e1a 0x2c363198a5e9617 0x1c6a587c6fb1611 0x2c4617a834d044a) (w 0x195c32885a71615 0x2c4e2d386509617 0x42c58ac4c90941 0x25860978960962f))) (q (q (w 0x12f258cc2b70c01 0x18d432a4b1b8ab2 0x2c7e3168684963b 0x166247bc62b11ed) (w 0x19ca590c5cb03e2 0x124a591c26104c6 0x19da592c3970726 0x249a593c26104c6)) (q (w 0x168c3394b298d12 0x3640a14b2b8b4e 0x2cbe17882ce965b 0xe2a598c1a315ed) (w 0x2b9c5914b3391fa 0x1c12573c26104be 0x1d1259ac2a50d42 0x2ce62318b378df6)))) (q (q (q (w 0x12fa59dc8a510ca 0x280259ec4810992 0x17f42cd4a0183b2 0x98412f82e8967f) (w 0x2d0e13082e29683 0x83a589c5a11625 0x195a5a2c1cb0392 0xc2c58e4b478476)) (q (w 0x3b656c80ec9693 0x166a56cc55b1099 0x38c0a14b4b8096 0x10cc2cb4b4d80ce) (w 0x1245a54b4f885a 0x2d462ad88b49697 0x22bc3d781ad1665 0xbf41a64b33900a))) (q (q (w 0x1d4c06e850496a7 0x2d5639e87390d3a 0x2d5e312832b13f1 0x2d662d385a30ce1) (w 0xd045adc6390ce9 0x211448488ac96bb 0x1a244244b5f9152 0x2d8e45888b316c3)) (q (w 0x21f24fcc62513f1 0x12042524b658c56 0xcf4183836896cf 0x15bc215867096d3) (w 0xd041b44b6b8a66 0x18ac2408b1696db 0x2dbe06080ec962f 0x282a5b8c03d0735)))))))) (q (q (q (q (q (q (q (w 0x9c1074b7380c2 0x2d1e11e8b4696eb 0x29aa5b2c62516c9 0x1292535c32b1002) (w 0x2de62408b778216 0x12f25b8c1d116e1 0x211c5724b7b8a52 0x4441dd8b7a95cb)) (q (w 0x2dfe299867496fb 0xe725c0c6390ce5 0x101c4634b838036 0x1cc439e48c78806) (w 0x2e1e18989a4970b 0x1c025b6c30b16d9 0x2cba5c4c283051e 0x2e360858b8b866e))) (q (q (w 0x6c00980170f15 0x1d8429e4b8f910e 0x18ac07c89868a7b 0x2e4e23b84929723) (w 0x1a024cfc99f05c9 0x1cdc1e14b9586ae 0x4441dd84bc972f 0x2e6e04080b89733)) (q (w 0x2e76299852d0e75 0x2e7e299852d0e79 0x2bb2566c4771599 0x21fa576c8af0036) (w 0x15645724ba18ab6 0x176c2f64ba38aa6 0x296c13d831e974b 0x296e0d68a2f14fe)))) (q (q (q (w 0x22ba53fc4590ae1 0xb425d3c5af0cf6 0x2e9a5d4c1d503a2 0xeec2624ba78b56) (w 0xca41674bab8222 0x21e452d879e975b 0xca45d44a5b8fca 0xf1c1e58b82975f)) (q (w 0x6c00b87889707 0x120447b4bb1914e 0x2ed631986509767 0x12ea5dbc31306d9) (w 0x267a5dcc3c70ab2 0xa64556499f868a 0x2eee0fa820c955b 0x9ec1e74bbd83b2))) (q (q (w 0x2f060438174977f 0x1a125e1c0930165 0x2d3c2b74bc58ab6 0x2f1e02683c2969f) (w 0x1dce1d387290ee5 0x7ec1714bc98b76 0x7f41734bcb8686 0x1bf435189a3179b)) (q (w 0x109c2cb4bcf8e02 0x1e0a5a7cb4f0856 0x2ec05e80930102 0x2f4e0ec82d497a3) (w 0x195a5eac29506d9 0x154425d4bd78b62 0x1a142e2859897b3 0x2f6e32a862f0bea))))) (q (q (q (q (w 0xb4a5eec3110ca5 0x11942bf4bdf8656 0x29ea5f1c54d17c3 0x5ac05a4be58b8e) (w 0x3c403a877a97cf 0x54a5f4c14d02a2 0x29a25f5c07b0202 0x29a63458351064e)) (q (w 0x1a3416cc62505b1 0x48c093877a97db 0x2fc628a849e97df 0x17ca5f9c689141d) (w 0x1d41cf4bf588ba 0x2fe631488d097ef 0x5425fdc2bd0ef5 0x1c40d38bfd824e))) (q (q (w 0x30062e3867697ff 0xab2601c1230ef5 0xc1c5eb4c0584ee 0x534027815297af) (w 0x3026094814c980f 0x2502605c42f0789 0x19d421785cf0c72 0x1292606c4b10cee)) (q (w 0x162c2524c0f8906 0x185c30e86650b17 0x7a43bd4c1185a6 0x305624084c09827) (w 0x127a60bc0f50ef5 0x13c05b4c19875a 0xcc42918902816f 0x307614085ec9837)))) (q (q (q (w 0x19c260fc0e50929 0x120424e4c218b9a 0x1a0413b83209847 0x273c0d183570712) (w 0x30960838a4c939f 0x309e0d689750709 0x3062515c4d31455 0x131c4a64c2989a6)) (q (w 0x305e0838c169857 0x30b61898b4706d9 0xb9456581fb1579 0x138424a4abd85d2) (w 0x7341714c2f89ba 0xec2504c318396 0x13ec5924c33893a 0x30de1988660986b))) (q (q (w 0x15ea61cc1930279 0xac43004c3b8356 0x30fe1cc8397187b 0x3106340827d0315) (w 0x1982621c6270941 0x311e1838c458c42 0x1d8a514c1091451 0x6bc2bc4763844a)) (q (w 0xe5c1ca89a89893 0x313626b814a9897 0x23b2627c2f91631 0x12d2628c4810996) (w 0x1972629c397072a 0xec41f14c558c42 0x316626b814c98af 0x12044c3c627130d)))))) (q (q (q (q (q (w 0x1fe61d687f898b7 0x53262ec3310cc5 0xe5456e4c5f8352 0x188461b4c618732) (w 0x318442d4c638d12 0x153c3404c659016 0x31a62ae868098cf 0x197a45cc6231171)) (q (w 0x1704310863d065e 0x31b637381de98d7 0x25ea637c1b90175 0x16fc3324c718c7a) (w 0x5d4016814a98e7 0xd141b3402d81f6 0x31de07288dc98eb 0x198a63cc1a71311))) (q (q (w 0x106c2514c7b8b7e 0xa641b5441b8942 0x31fe318892a98fb 0x15e2640c33d0719) (w 0x127a641c44f09e2 0x6bc2bf4c858a26 0x12ec02c84be990f 0xf361e684bc9913)) (q (w 0x15ea645c12f0989 0x49c0c54c8d834a 0x19fa648c1ab191f 0x237a5dfc67b177e) (w 0x46c1724c93868a 0x325e2988c7e992b 0x13244cdc6231335 0x6444e84c998902)))) (q (q (q (w 0x188c07f8a309937 0x327624084cb1463 0xe060a58381029d 0x53264fc8fd0709) (w 0x18544ae4ca185da 0x328e17582d892bb 0x15ea652c5591609 0x1d40a54ca789b2)) (q (w 0x1a340e1857a9953 0x4ac2a489289957 0x13345824929899e 0x145c6144cad8a92) (w 0x13b62768978995f 0x2ac24bcc46b0af1 0xca40b84cb18b8e 0x153c2be4cb3837a))) (q (q (w 0x31562788c54996b 0x128265bc1051831 0x4ac1e64cb9890a 0x32ee06c814a879b) (w 0x15e265ec485130d 0xbac5f64cbf8a9a 0x330628b84a097db 0x306a4a3c68d128d)) (q (w 0x190c2774c1b8c46 0x10f43404cc38a82 0x120c6614cc58876 0x315e03d8c569987) (w 0x84a4e6c3131399 0x6942bc4cc783c2 0xb92665c51b1993 0x46c666c2b1068a))))) (q (q (q (q (w 0x321e2a78c86999f 0x17c2668c50b09dd 0xe542584cd38536 0x312c42b4cd5872e) (w 0x336618882c299af 0x53266dc4f10ae1 0x4441724cdd81fa 0x6d407e817099bf)) (q (w 0x32de26b8cb699c3 0x2532671c4fb0925 0x308a4a6c1050996 0x154c25f4c23875a) (w 0x121c25f4ce5890e 0x33a60ca885c99cf 0x542675c0f31979 0x16c42f94ced80ea))) (q (q (w 0x113c2be4cef8cca 0x188c24e4cf18a52 0x1a1c4734cf38a2a 0x18ac16a4cf58a2a) (w 0xa041b34cf7820a 0x33ee31482d499f3 0x19ea67ec1b70291 0xe5457c4cff8a8e)) (q (w 0x94c0f54af98732 0x340e19b82d69a03 0xb9a682c07907c5 0x6c3be4d0791ca) (w 0x342643c80170026 0x1df2685c3591569 0x2692686c0ef01f6 0x2f2c173833f0182)))) (q (q (q (w 0x13741f649a585c6 0xd2c4a04d0f881e 0x119c5504d118692 0x1a2c0d880549543) (w 0x37c07386a69a27 0x345e27d89f69a2b 0x4c00b801b0f1d 0x3e43544d198f8e)) (q (w 0x1a1c19640f9890a 0x5a196c6150c1e 0xb3268dc46508d6 0xb3630c86090c2a) (w 0x347608d88e505c9 0x95c180c3010469 0x2ec268fc6610cba 0x343a5d8c8a70026))) (q (q (w 0xb1432980270d4e 0x2ec2690c2c30caa 0xb12691c5210a1e 0x189c6114825904a) (w 0x18b42438bd89847 0x3496093895497b3 0x522693c3150ca9 0x12444284d2980fa)) (q (w 0x34b628989209a57 0x1b9c08f8aeb03bd 0x34be38086fd0d46 0x230468a84e30ec9) (w 0x11d42c98601058a 0x34ce12186569a63 0x1a8c1f6870109fe 0xb0c07380df1a2a))))))) (q (q (q (q (q (q (w 0x138c2168d31058a 0x11d450685930c02 0xc443b14d319182 0x18042718d31061e) (w 0x230450684750b26 0x9f422583ce8ec7 0xc5469982c284fb 0x89c117833a9a63)) (q (w 0xb9c02684b4844f 0x109c1e2422f823e 0xd14298897c9a67 0x7240e68cd892fb) (w 0x34d629888c099b3 0x34de0e681cb05cd 0x11d43004d398222 0x336666c87d29a77))) (q (q (w 0x166269ec19f02a5 0x34fe0e781cb0b8e 0x2eca6a0c4f1131d 0xa6c5604bb38992) (w 0x351614e8ac09a87 0x12ca6a3c4d711ed 0x1f8a6a4c6850a52 0x246c2594c5b98b6)) (q (w 0x353603481429a97 0x1d7a6a7cd430ff5 0x1d7e00980170036 0x353e3e78d4f0fad) (w 0x294a6a8c11b1181 0xe3a6a9c1cd0396 0x13244c34d558352 0x35663f18d578902)))) (q (q (q (w 0x19926adc33d1861 0xdb427885b1060e 0x11740ca85710be6 0x350c3e74d5d853e) (w 0x13c42b54d438ff6 0x171429486809abf 0x358e30a84c49ac3 0x185425f4d658d0a)) (q (w 0x154c2ac875e9acf 0x294c3d8475f8fea 0x73c0e68d3a94a7 0x35a619383509a77) (w 0x35ae318853114c5 0x35b631885310ce1 0x52269ac11b1a69 0x13ec4744d6f833e))) (q (q (w 0x12140ae86a89ae3 0x35ce2dd86528d53 0x2e426bac56b0fd5 0x6a464f4b91890a) (w 0xe140d68792993f 0x2b045a2828100d2 0x1d7a6bbcd430fae 0x62c05980bb0832)) (q (w 0x1a43c981ad012e 0x2b045a2828100ba 0x34dc6bb8111063e 0x350c3eb87f5038e) (w 0x71e3e78d530fce 0x350c3eb80fd12e5 0x34dc5a2805d0222 0x356c0e3475f8f9e))))) (q (q (q (q (w 0xa920e3c75f0f62 0x1c74385834d1a7e 0x1a421783c30e6e 0x2b045a285990b36) (w 0x73c00481cb1862 0x354c110821b042e 0x1f5c0e382eb0f62 0x263f787cf1a86)) (q (w 0x3fc0e3c4d7130d 0x180423987e30e17 0x33623afc1cd039e 0x189c25247ef8012) (w 0x1d7c52947f5875a 0x30c23afc1cd0396 0x3ac35e8717069a 0x140e682c71aa6))) (q (q (w 0x88410d81c90016 0x1fbc31880090fa6 0x26ec401400b8ebe 0x1a2c2578d748ebf) (w 0xa042ed838b0b36 0x73c0e585f30bd6 0x231c3fd88030436 0x1c8c3b483a707ca)) (q (w 0x6a424987190e36 0xc1c326864b069a 0x1fbc16186310fae 0x72400281cd1a76) (w 0x243e982210436 0x30c419e800b08ea 0x160e681cb05ce 0x1c8e00489fd0fa5)))) (q (q (q (w 0x1600580050f62 0xb0a005c9fd0f61 0x1f4c0e481cd188e 0x1d7c3eb47698012) (w 0x14743b4868d0d0e 0x18bc00287ff0396 0x1f4c0e781cd0c02 0x1f5a3afc4750012)) (q (w 0x82c140835f070a 0xcf4088814900ba 0x7340e58c3105ce 0x1f3c16183070392) (w 0x243e981c9039a 0x1da639783c48417 0x35143f7c1970add 0x14c431b87fb14be))) (q (q (w 0x1c5438b86df069a 0xd7418c870d0e26 0x85c3e782ed1862 0x1fcc3ed82210436) (w 0xb0c0e78601000a 0x1f4c3f5820b0392 0x1ec43af84750012 0x2bfa002c1cd0e46)) (q (w 0x73416341cf89f2 0x82e00487d30392 0x1ec40cf800501b2 0x148c33040058e46) (w 0x86e30a84a4842f 0x6a41c583070585 0x243e981c9039a 0xd7c1614221867a)))))) (q (q (q (q (q (w 0x73414082210fae 0x88600487d30392 0x1f3a10bc63d042d 0x88661882211582) (w 0x6ac38bc54f0af5 0x17426b83808ebf 0x82c06c87cf168a 0x353c3d880050fc6)) (q (w 0x72c17381110442 0x1602002c7b1039a 0x101428247db8876 0x1fce29889be8fd7) (w 0x26a2002cd530009 0x1fee5b584270bee 0x19723ffc19306d9 0x120447a48038a4a))) (q (q (w 0x26fe0da838a92e7 0x2c523f1c9fd0fc5 0x27f629184810c46 0x243e982210015) (w 0x36400287e71ab2 0x107c2e1400b8416 0x13243f187b08417 0x1f4c00287e709a2)) (q (w 0x145c62142218012 0xa640d987928fc7 0x34e41c0814b0fae 0x1740e5820d0442) (w 0x2c16380d9168a 0x243e981cd0f9e 0x1c8c62d400b8392 0xb1c06c800b0f62)))) (q (q (q (w 0x143f381c9039a 0x1600487d30442 0x1cfa004c3990e99 0xe643a0400b8732) (w 0x72e1cc85848393 0x31aa0e6c3990e85 0x132461142218d12 0x161626b8cea8733)) (q (w 0x2de2391c62b1299 0x189c515473f8c56 0x1d0e31289468e83 0x343a3a6c32919c1) (w 0x134c40647938b42 0x1f3e2d08ac68f63 0x2f423e9c297176d 0x68c55c47d78342))) (q (q (w 0x203627f88c68fcf 0x299a3f3c3310fcd 0x13e41f648c781a2 0x18542c5494789e6) (w 0x148c330866313f2 0x18022c5c10b066e 0x184107494d8392 0x1434b4a2b83ee)) (q (w 0x294e34389a08d2f 0x12d2533c1f505cd 0xb8a55cc47d022a 0x1662560c2f505ee) (w 0x98c13089ef93de 0x2bfe08d813e958f 0x12ca58ac68918b9 0x1d5c29d4b45822a))))) (q (q (q (q (w 0x121c2624b798dfe 0x13dc2494bd18c5a 0x1a9c34b8c2387da 0xae41734c31800a) (w 0x124a62dc11d188f 0x2e1a635c4ff13c6 0x125424986550052 0x9a42ed4b87800a)) (q (w 0x1a6435e80e899b3 0x8e40f04ce1800a 0x494078814c99d7 0x1f6e3ed857a9a1f) (w 0x46c08e811f19c1 0x34e628e86649a6f 0x34ee12f82690be1 0x1f3a610c5f71841))) (q (q (w 0x34fe2f585f1047a 0x2f526a1c3130ca9 0x9541804bd5831e 0x6140b7817104f2) (w 0x1240904185830e 0x12f2090c2e505c6 0x19c2029c04f00a6 0x19ca12ac6370a6a)) (q (w 0x1cdc1e2427991c6 0x2bce57985788603 0x1429a85371281 0x199e15986669a8b) (w 0x181e30386190949 0x353e2b784050ad9 0x20ea574c00515d1 0x14437483b800a)))) (q (q (q (w 0x1a66002869890df 0x1a6a006c0050019 0x14433469b800a 0x1a9e00286a690cf) (w 0x1a8a34ec0050d39 0x1438046a3800a 0x1c0e00287028e03 0x1a8237ec0050df9)) (q (w 0x1437c46a1800a 0x89600282248df3 0x2502585c0051615 0x145c44941800a) (w 0x2cd60028b349713 0x2d5256ac00515a9 0x140764b55800a 0x2dbe0028b6e81db))) (q (q (w 0x268a588c0051621 0x145e749a3800a 0x30360028c0c979f 0x1d8a55ec0051579) (w 0x144d24763800a 0x34460028d10934b 0x3482412c0051049 0x1468a4d21800a)) (q (w 0x160028d2e9a2b 0x263a697c0f70ef5 0x1bd40ff4d538622 0x1ce43a94d598d46) (w 0x1c023f5c7eb1ab7 0xa544a04d758d46 0x1a6435542959672 0x77c35186ea9aef))))))))) (q (q (q (q (q (q (q (q (w 0x35ee29b86769af3 0x6c00980170f39 0x1a9c1f6479d9126 0xdb419f8b889afb) (w 0xb044fa4d7f86d2 0x34626c0c4fb0932 0x2fcc4a984e7088e 0x2ca4484841f0d12)) (q (w 0x2a7a6c1c32b0c4a 0x17b448f828113aa 0xd7447480d905a6 0x16626c2c7c909e2) (w 0x36261738d878bfa 0x18946c24d8b83ea 0x361630885b10656 0x36363e485b11839))) (q (q (w 0x15b42fe84af05cd 0x6340fa85990b3a 0x36341c3838b123e 0x36143de85150f82) (w 0x13c4344835d0b8a 0x1efc19586251652 0x1f0c6c189090c5a 0x139c2ae8d189b07)) (q (w 0x107c3448d830d02 0xcac3128b291212 0x360c11083509b07 0xf8a6c1c7b30f8e) (w 0x30cc0178d85882a 0x1972017c3a90836 0x30ce31e8a0f0c06 0x363612c825702e9)))) (q (q (q (w 0x363e09580530295 0x364637d874f0a01 0xb0c16280271af1 0x36561758bea9b27) (w 0x250455882691361 0xc3427f84f71a22 0x10a42f54d97862a 0x26226ccc5cd0ce2)) (q (w 0x304670498989a2 0x14bc295873c9b37 0x367e13185d69b3b 0x40c6d0c4d7093d) (w 0x186c1824da3875e 0xac464a43058c26 0x354047816c9b4b 0x54c0a6871f00fa))) (q (q (w 0x3943e38993180e 0x369e1f9822b01b2 0x2a9e2d485af154d 0x394088814d0f8d) (w 0x36a647488c101b2 0x22aa6d5c4fb0929 0x16a427884fb0cc6 0x36be29888be9b5b)) (q (w 0xdc61b88375154d 0x1f1a1bac0d91269 0x1cc41e24db181fa 0x2c39e4db38e7a) (w 0x197e312865e9b6b 0xb8a6dbc5a90b5e 0xcf46dcc2b103ea 0x54406881529b77))))) (q (q (q (q (w 0x36f62e385f081a3 0xd5c4578cb1114d 0xdc4455889d067a 0x13ec6c0849286e3) (w 0x125416086549b03 0x36044da84770c66 0x14a42b5845708a2 0x1e7434784fb0d0a)) (q (w 0x1d1c61786fe9b7f 0x17ec618846101be 0x19c42d98429008e 0x18c42f8859d0b32) (w 0x1a2c45785c7152a 0x16ac2d78dbf0ac2 0x167c1fe83f907e6 0x77445588a710be))) (q (q (w 0x20c443c820d0422 0x18a4313862103ea 0x20641b882810c06 0x8c411582ad0146) (w 0x544095871e9b7f 0x17245cb4dc181a2 0x11e42cc859b0d4e 0x346403084970bf6)) (q (w 0xfcc4af8b8f1b82 0x17442f83fd07f2 0x369c16788309b83 0xec443c8dc101b2) (w 0x229c40c83ad07ba 0x764011858d0746 0x16b42d4820d0422 0x7d440c4da79032)))) (q (q (q (w 0x2cde59b84609b83 0x36fc6d3cdc11b4d 0xe0c1bf837b0502 0xc1c0d6838886f7) (w 0x34a43e34383931e 0x23a4088811b01b2 0x14a444388c1035a 0x22bc33e86810c5a)) (q (w 0x16ac2d784fb0706 0xcc4553438390f2 0xe0e1c188ab1b7f 0x221a6e0c5ab18cd) (w 0x18b429485731b52 0x20c4457867d0d02 0x13c432a83290c62 0xc1c43c85ab0b5e))) (q (q (w 0x19c22b9c8ab0712 0x171c31885f119e2 0x22ac2b98dc1115e 0x224c0e283890662) (w 0xa44da43838706 0x11d447482550926 0x15ce2e3885f0b3e 0x13c42b984cd171d)) (q (w 0x14a4214857f0afa 0x17c433885b3089e 0x22bc2e38631152a 0xff41fc83f31b82) (w 0x34422b9c879114e 0x16cc2da84510a5a 0x32c454a85f10ce2 0x217c2cf85c70c62)))))) (q (q (q (q (q (w 0x124c0148c3099e3 0x7d462d811f08ae 0x15ac23a88b711d2 0x18b429488871182) (w 0x33c4457867d0d02 0x22ac2b9879d1b5a 0xe0c1be8377154e 0x16ac2d7828110f2)) (q (w 0x167c1fe83f907e6 0x8ac156837110be 0xdec40c88a70462 0xdc61d6858c855b) (w 0xdde31385ad0b52 0xdda1bdc4d30afd 0xa04156837d977a 0x16d44a042ad9032))) (q (q (w 0x33c60fa8a128707 0x7d41084da98236 0x371633782e89b87 0x22ac53586891b6d) (w 0xc344284db78462 0x37263168bc49b8f 0x1fd26e5c5ab0b5e 0x17c26e6c13d01b2)) (q (w 0x46c6834dcf88ba 0x374e03482109ba3 0xc02156c2ad1139 0x26e44554dd58d4e) (w 0x2cda6ebc4f10a2a 0x217c2cf84f709f6 0x376645c88aa966f 0x376e17385ff13b5)))) (q (q (q (w 0x18026eec47d0c01 0x19b43004ddf8016 0x378e08e84b29bc3 0x379607881010e3d) (w 0x16602c80571475 0x14cc2b188670925 0xe726f3c85f0b3e 0xe7201dc03b01a6)) (q (w 0x6cc0a580fb01de 0x16bc311865c81a7 0x280c1714de98b52 0x46c56989da9bd7) (w 0xc1c1888dd895a7 0x22ba6ecc5a90b5e 0x151c3424bc5978a 0xba26f6c5ab0b5e))) (q (q (w 0xd145e24def895e 0x2f162d585af067a 0x2f141a2862d115d 0x16bc3168cfe978b) (w 0xc3c3814cff8b56 0xad44374df18612 0x13ec4ef4df38566 0x7d459f899093bf)) (q (w 0x24c634d8930967f 0x29b26bbcd7700d5 0xdaa536c3c1023e 0x8ac1554df58326) (w 0x1bf2156c2ad0462 0x13dc3284df78dce 0x153c3424df98c66 0x44465d4dfb867a))))) (q (q (q (q (w 0x32ee23a88c1092a 0x37aa6fec1290979 0x37bc6f54dff8a52 0x37be0fa8345167e) (w 0x1e02700c3ad07c5 0x172c4a04e038e06 0x36c60c98db09c0b 0x19da703c6310ca5)) (q (w 0xc444ca4e09868a 0x38360ec82c89c17 0xe3a391c72310f1 0xbd44a04e0f8652) (w 0x384e298856a9c23 0x2f3a70ac2af05c5 0x163270bc0e101b6 0x268c37e4e1983b2))) (q (q (w 0x387601c81ea9c37 0x1c7a70fc4f50ad5 0x307a05fc0bf0126 0x219c24a4c1f89f6) (w 0x388e15982c29c43 0x19c2712c2b705c5 0x15e2713c5330ba2 0x38a628b8549098e)) (q (w 0x1a9a715c595041d 0x19c03080bb017e 0x2fe156885f00ba 0x21aa716c9a30279) (w 0xddc1d1887901ca 0xcdc41881eb0b1a 0x8ac3108d39060e 0x1f1c2d685a90b5e)))) (q (q (q (w 0x38be1a08b8090d7 0x6341568aef10d5 0x63c3d4889308e2 0x1334528486b8f8e) (w 0x109c61084b094a3 0x189419b8d389843 0x34e2718c5a90b5e 0xc1c31085a90b5e)) (q (w 0xa6c449886b06da 0x2ac2435c8a71032 0xdec2b94d398bc6 0x32c4294844f067a) (w 0x22742e38a630be2 0x229c40c829b031a 0x22ac34889ab0c62 0x19a41ae829b10d6))) (q (q (w 0x15ce45388191126 0x3442435c68d1b7d 0x36fe42f859f09ee 0x1734719c6310caa) (w 0x1a459b4e35914e 0x13dc4a0823f0426 0x2cde202885f0b3e 0x38de38086df0339)) (q (w 0x16d42f18dbf1561 0x10a4318898f0ca6 0x211c43588ab101a 0x331a6dfc8a71126) (w 0x1b8c014813b01ca 0x25043508b93185e 0x3882663c85f0b3e 0x84403380610276))))))) (q (q (q (q (q (q (w 0x16d43278cc704ca 0x167c33782f50bda 0x331e45387c710be 0x1d5c30084750a71) (w 0x331c6df4e218012 0x224c423886b1156 0xd405f4cc78852 0x1ea423080bd0e96)) (q (w 0x764109805d00d2 0x10a4663887906ee 0x17c465885b3089e 0x22742e38a9514c6) (w 0x21ac4558631055a 0x229c4498573108e 0x2fe0c687c71032 0x194c27b84ff1c21))) (q (q (w 0x19c42e685e50ca2 0x18c442f859f117e 0x1e4c370819c998f 0x18c442f898f0ca6) (w 0xbd471b4dbf998e 0x13fc3284e118b3e 0x38446df4e398b66 0x224c423886b1156)) (q (w 0x229c1498287053a 0x38ee2168a6e9b7f 0x298c65885c71b7e 0x211c43588ab0c62) (w 0x36426dfc8a71126 0x167c4c78e3d89ba 0xf0c2ce4e3f90be 0x1c0c6a2873703ea)))) (q (q (q (w 0x217c2cf8e3f05ea 0x38ec40c81d91456 0x16cc6df887906ee 0x171c5318cb10bd6) (w 0x21ac4558631113a 0x1f1c4498573108e 0x206405f8293050e 0x38443294a2b914e)) (q (w 0x28ac2f385e91562 0x2fc14e82870526 0x211c43588ab0c62 0x206445388930ae6) (w 0x19c471a88be817f 0x28ae43588ab0c62 0x11dc36980c309c9 0x193c17a89410e02))) (q (q (w 0x217c2cf85b51456 0x19c42e685cf117e 0x229c43588ab0c62 0x17cc17a8b368187) (w 0x229c3e386510ca6 0x28ac2d980c29457 0x22fc33885cf0b9a 0x229c43588ab0c62)) (q (w 0x14e423a8b188187 0x1bfc4a080090eae 0x167c4c784dd0e76 0x21ac455863110be) (w 0x39418b4a2b9126 0x25043508c2f0e1a 0x1a8a6dfc85f0b3e 0x180406e800916e6))))) (q (q (q (q (w 0x2d3442f84e1185e 0x1cec37f8e2089c3 0x167c6df82f709c2 0x28ac270c63110be) (w 0x17c42da85c70b9e 0x229c43588ab0be6 0x224c42380c30f8e 0x384603484609457)) (q (w 0x178c55885b51c65 0x229c449886b1156 0xbd41a58dbe9c43 0x16d42f18ab11c42) (w 0x224c423886b1156 0x14e2710c7c7114e 0x2cdc3ab82f7192a 0x13742e7866f0dfe))) (q (q (w 0x388432886530bda 0x18c442f859f1456 0x1f1c453886b1156 0x28ae44988470186) (w 0x2cde21485cd0be1 0x30c59b8e391455 0x211c43588ab0c62 0x2272061c8a71126)) (q (w 0x22ac3188a2b94c6 0x3256453884710d6 0x229c710c5c71139 0x217c2cf8e3c9c6b) (w 0x1d2c7088aba9c73 0xdda71dc59f0e06 0x38ec132820d03b2 0x17c471c898f05ea)))) (q (q (q (w 0x16d42d98e351562 0x21e4423886b1156 0x2fc0618c95166e 0x20643e388930ae6) (w 0x10146c84e39914e 0x38e432885f309ba 0x167c0618c95166e 0x21ac455863110be)) (q (w 0x229c4498573108e 0x36fa061c0bf1032 0x1a5a59bce3305ea 0x13c4579849301ba) (w 0x294426685fb03ee 0x22742cb859d08e2 0x2cdc29b842d110e 0x217c2f285b31562))) (q (q (w 0x14a414e87a9038a 0x22ac1498287198e 0x229c3e3884710d6 0x2cdc65884e083ef) (w 0x3664328865309fe 0x18c45a68cc703ee 0xa1c3e3886b1156 0x224c42388a70526)) (q (w 0x263c26e8d1083ef 0x16cc149885f0b3e 0x30c2f286711562 0x211c43588ab0c62) (w 0x229c40c88930ae6 0xbbc15f831689c3 0xe1459bc6a10e1a 0x167c270830705ea)))))) (q (q (q (q (q (w 0x7141498287055a 0x2ac419e829d0f52 0x21ac45580c30bca 0x229c4498573108e) (w 0x81c59644e19032 0x1204263859d130e 0x14dc2168887113a 0x18c42f2867109c2)) (q (w 0x224c423886b1156 0x7dc43c87c7114e 0x20642b980bf0186 0x194c17a8b3689c3) (w 0x211c43588ab0c62 0x22fc19e83850b3e 0x7141498287055a 0x194c183829d0f52))) (q (q (w 0x211c43588ab0c62 0x15e2596c819114e 0x14a42698b3788e2 0x21e42708dd7165a) (w 0xa743d481c503ee 0x15cc42380bf0186 0x2fe44988a71032 0xd1c2b8870314bd)) (q (w 0xc1c1238dad0682 0xdb4349836b159e 0x217c2cf835d0326 0x229c3e385610cd2) (w 0x125407189b48187 0x19c42fb86370926 0x15ac22b84510bc6 0x1f1c453885f0b3e)))) (q (q (q (w 0x159c71085f083ef 0x188433284f103ee 0x229c2d485af0662 0x19920fbc0c3108e) (w 0x15b427884e18662 0x24da2b9c5a90b5e 0x832596c5af0662 0x90c6f38213008a)) (q (w 0x2cb422b87cf136a 0x2d3431085730a66 0x217c2cf81f7159e 0x211c45588a70f8e) (w 0x189417740c38186 0xcf427883850cca 0x167c2d78ae90ad6 0x229c156885f0b52))) (q (q (w 0x211c05f8331031a 0x1a720fbc0bf0ade 0xb9c2b9c6fd03e6 0x17fc2fb86730692) (w 0x124c09a80dd01c6 0x217c2cf85650932 0x2cb42078570965b 0x14b42998d3f0816)) (q (w 0xa4c2f285e903ee 0x217c061829b050e 0x229c40c87c7017e 0xcc445c40c39156) (w 0x16a42d78193108e 0x1994198869283ef 0x16bc2b684f11bd2 0x188c2b086690b52))))) (q (q (q (q (w 0x7de3e388ab03ee 0xe62596c4f10731 0x221c4558c958a46 0x30c43c81f70a62) (w 0x2a5444e40c3817e 0x18e44a041f7914e 0x11442f386710c6e 0x331e42f859f08ae)) (q (w 0x13c419886210cc9 0x16a42d78cc70ad6 0x211c14982871156 0x331e45381f70536) (w 0x36b64538e210bd5 0x25046dfc3491701 0x14cc6d684570bce 0xa1c1498cc70a5a))) (q (q (w 0x229c42f859f03ee 0x30e40c80bf0186 0x7de3188a2b114d 0x167c71a8d111561) (w 0x229c2d985b510be 0x7de0fb85330a5a 0x21841c581b90f51 0x2504189823f108e)) (q (w 0x22fc527833d05ea 0x1a3c156885f0b3e 0x36642b086690c8e 0x194c18384fd09ea) (w 0x229c3e381f70ca2 0x158c6d64a2b8c62 0x18c40fb86511456 0x2fe40c80bf0186)))) (q (q (q (w 0xcf4061c29b06cd 0xc1c4358dc1108e 0x20644538687154e 0x221a0fbc0bf115e) (w 0x293e3168a2b9aa2 0x18a41788da71139 0x63418383111062 0xcf4423836b06ce)) (q (w 0x2a9e67f8ded0d16 0x22bc5278d51110e 0x7dc45587c7017e 0x1a2c67f8a2a949f) (w 0x22bc527829b108e 0x229c40c87c7017e 0x19c62d8c309457 0x276c6e181f50782))) (q (q (w 0x11d442f859f113a 0x16cc2f88433149f 0x331e45388190f8e 0x16cc6638429149d) (w 0x28ac45388190f8e 0x2a9a527c1f71156 0x22bc52788870c5a 0x293e0fb88ab017e)) (q (w 0x2a9e34583571b81 0x2064527829b108e 0x293e45380bf115e 0x227408d81f51a0d) (w 0x369e3168dec998f 0x36b619e8cc7110e 0x370628b810b1851 0x221a6ebc1f51139)))))))) (q (q (q (q (q (q (q (w 0x379e3458cff198e 0x21e440c837d1139 0x375c174437d949e 0x14a4340833d149f) (w 0x33fc443811b198e 0xdf414d88470d16 0x22bc3e388190b56 0x22ba1bec8a7017e)) (q (w 0x20643e380bf1b5a 0x28ac43c4dad9126 0xd9c18888311b82 0x22ac6f388471b5a) (w 0x2fc457889303ee 0x211c14d87c71032 0x22bc3e388191bce 0x28ae4538893017e))) (q (q (w 0x1a742fc89cd0df9 0x19c0308c5b05ce 0xcfc6e1811b03ea 0x18b44238887113a) (w 0x9b434086850d16 0x167c2d585af067a 0x14a405f88af10be 0x20643e385ed1456)) (q (w 0x224c0fb88ab06fa 0x13743284dad914e 0x203443c4de78c66 0x20c43ab8dc10dfe) (w 0x167c1b383110a76 0x17cc6f380bf10be 0x22ac1be85ed0866 0x224c51588a703ee)))) (q (q (q (w 0x46c52741f79b5a 0x1a2c67f888706fb 0x22bc6d681f7108e 0x224c40c87c7017e) (w 0x221c19e837c83ef 0x211c3458cff0d02 0x28ac29481f70536 0x206445385ab1126)) (q (w 0x7de05f88af0f8e 0x297a515cdc9110d 0x293e2b6856f09ea 0x331e40c8cc70f8d) (w 0x16ac2d7833d1456 0xe1a515c0bf115e 0x1a24177833106ae 0x22bc15688ab1b6e))) (q (q (w 0x4643534387817e 0xd5c6e54dad822a 0x211c663ccc7110e 0x2fc4578a2b1bea) (w 0x1c02515c1f70f8e 0x16642f9826d0486 0x1a9c2fe82b714be 0x83462d82e70d46)) (q (w 0x370c0fa806700c2 0x221c44e852b0236 0x16bc19e86850c5a 0x22bc42f859f0b56) (w 0x7dc40c87c7017e 0x36de5158529114e 0x221c31683570d09 0x37d4423837d1b93))))) (q (q (q (q (w 0x16bc51585291b6e 0x1f1c05f88af0b56 0x194a515c1f71032 0x22ba6dbc635061a) (w 0xa6c42380bf198e 0x331e45388191456 0x28ac14d8387108d 0x25021c3c8a71032)) (q (w 0xadc32a8dcb89fa 0x46c0fa82e70bf2 0x14ac1be8b11113a 0x372442f859f0a5e) (w 0x211c6638529070e 0x28ac14d82870526 0x206405f88af03ee 0x229c3e385ab0b5e))) (q (q (w 0x13c41838662817f 0xdf63438cfe83ef 0xd9a1c3c23b1281 0x17aa3e3c313052e) (w 0x331e2f88a2b847a 0x1bf26e4c3a312bd 0x1d4c2814de98d5e 0x388629b8ded8e72)) (q (w 0x37b2719c4d30af1 0xd141b44e358812 0x16a4310858c9c73 0x1146ed45ad8b5a) (w 0x1b26edc11b008e 0x1992357cd9d0d5e 0x115c2b884f1066e 0x2de271dc5a90b5e)))) (q (q (q (w 0x56a71ec85f0b3e 0x10142f9415b85f6 0x10b42198a5885f7 0x17aa71ece3d113a) (w 0x38fe2d98651080a 0x1c02720c4cd0af5 0x237a721c3470682 0x38c44554e4594ea)) (q (w 0x16cc17d86509c8f 0x167c1b3830b1a8a 0x19cc2e789cd10be 0x135443c4e498c62) (w 0x13c46a2857b09fe 0x179432986510616 0x27342e786911c92 0x19a405f885f0b3e))) (q (q (w 0x18c433988470c8e 0x8c34e4e498a52 0x316c1068211023e 0x31aa726c2e91c97) (w 0x39244534c6b88ea 0xd1463f80bf0356 0x2272724ce47108e 0x12f440c83bb167e)) (q (w 0x211c63f85290252 0x392444384cf1c8e 0xca41c24e47817e 0x70c156833d1c93) (w 0x2fa727c0bf05d6 0x13640a64e5181fa 0x394405f82eb0386 0x1c7c1578a4c9ca7)))))) (q (q (q (q (q (w 0x48c09382e51cab 0x393c7288e530222 0x391e72380bf05d6 0x2fa727c4d9017d) (w 0x393c4494e538356 0x39666dc889c9caf 0x20c442383451032 0x5d272dc8931c8e)) (q (w 0x147462e4e5d811e 0xd246dc4c5d8d1a 0x8bc35188d90012 0x167c23a80df0c02) (w 0x397e01382b110be 0x18c472f8c1910f1 0x393c40c80d909e2 0x214432982c30486))) (q (q (w 0x22ac15886310caa 0x397e723883110d6 0x1743808ae70425 0x37c073814b0d46) (w 0x217c2cf80d90582 0x4744604e61817e 0xac6cb88d90a6e 0x167c49a88e912be)) (q (w 0x8bc186831510be 0xb9a4afc2b108ea 0x44438082e504ca 0x37c0738e610d46) (w 0x167c23a822f12be 0xc3418a82b110be 0x1c7c0388d2492bf 0x5d40ae80371196)))) (q (q (q (w 0x145c07f849f02e2 0x2062730c0bf0456 0x393c730887912be 0x2fc0e18e5f060e) (w 0x391c418886b1156 0x257e09480be90d7 0x22746dc833d00b1 0x2fc07d80ef0e3e)) (q (w 0x12f272fc95f097a 0x133c72f814b07b6 0x391c418895f017e 0x21ac44385491032) (w 0x224c05f8e5b0386 0x391e6e1889c90d7 0x2fc03e87a90532 0x244440c884700ba))) (q (q (w 0x3302488ce51017e 0x13dc71e4cc18c1e 0xd0c2fc8b8718d6 0x316c17482e7067e) (w 0x283444e81f50782 0x217c2cf84751182 0x38f6088881910d6 0x22740fa8dfb05d1)) (q (w 0x330408885ab0b5e 0x244471e88790c56 0x38c44558e511032 0x21ac4578e4f108e) (w 0x1a2c4a549119126 0xab448882eb1297 0x21ac4578893017e 0x330614d88a69223))))) (q (q (q (q (w 0x1c5e0db851d0e2d 0x391a6fdc0bf0d0e 0xbb4660815300ba 0x36442380bf1032) (w 0x17ca718c83110a2 0x90c69882391906 0x320e161885f1b26 0x22ac1888e531c61)) (q (w 0x395c41888471bf6 0x224c43588af1222 0xb940248c829223 0xc441588e531362) (w 0x224c55389109907 0x1c7a488c86b115e 0x363c0a582d70062 0x33041b3830701fa))) (q (q (w 0x182430e84891032 0x133c09481ab11da 0x369c19e8547017e 0x2a9e67f868b108e) (w 0x33061888cc106cd 0x330442880df1905 0x151c55388310622 0x369c19e837d1156)) (q (w 0x314443c88a7108e 0x2fc2678cff0d16 0x21ac4578911110e 0xc1c32f437d9126) (w 0x16bc63f8c751156 0xd7414d86930b52 0x197e1be88af0ac2 0x7cc4d48b851a65)))) (q (q (q (w 0x30044b8845708a2 0xcf42b58deb06aa 0xcac332838509e2 0x16a42cf85af0c4a) (w 0xbac29882ad10be 0x21ae05f837d0352 0x1584156868f1c1d 0x21ac05f82eb06fa)) (q (w 0x2fc32f88470352 0x229c1be88af0a62 0x31542b5465f9032 0x24c38f8aef089e) (w 0x16bc0ca87a902ba 0x21ae1be82ad0b52 0x16a42b681f706d9 0x21ac0c341f786fa))) (q (q (w 0x115c574486b8316 0x37641878879181a 0x19dc4b883670b9e 0x14c442f859f06aa) (w 0x21ac0fb489386fa 0x28f42e68dca83ef 0xc446b6898f09ea 0xd1c0fb88ab0c62)) (q (w 0xa6c3498893067a 0x15842af885f0b3e 0x20c425483fd07f2 0x14c45ae835d0cbe) (w 0x7de40c837d115e 0x229a2afc19f017d 0x157c4cf811103ee 0x7de1be88af0a62))))))) (q (q (q (q (q (q (w 0x298c435c5f50b31 0x1c3418c48938b8e 0xb8446049118d42 0x22e443c8293041a) (w 0xc1c2d485af03b6 0xe2c34786471222 0x1584156859f060e 0x197c418837d0a62)) (q (w 0xd2419e81f7108e 0x316a4cfc8af0696 0x76c44e800503ea 0x167c42882c3004e) (w 0x267a553c2b110be 0x7dc42380bf0352 0xd2c1a48aa683ef 0x267c0fb88a6933f))) (q (q (w 0x3964457865f1062 0x7de40c865f1062 0x3fc2d68dc910f1 0x2fc11580d91186) (w 0xb5c5de889c8b5b 0x34dc6a4865f8c22 0x11d447484930052 0x22e4332887909e2)) (q (w 0x16ac2d78db1066e 0xdf40fb885f0b52 0x2eea461c8310c4a 0x14ac4a0889d047e) (w 0x24dc27884510ada 0xdb471d83070cca 0xcf419f83431186 0x217c2d4859f0b5e)))) (q (q (q (w 0xa6c418862506fa 0xae40f98ce09187 0xa469b82e505d2 0x21e423a88e90926) (w 0xc1c33284f11172 0x16bc14d88c306ce 0x2fc099885f0b52 0x16a645388310c4a)) (q (w 0x35dc18381951afd 0x76401182d70d46 0x29b46e18c5b041a 0x2274301861103ea) (w 0x167c2d585af0cfa 0x7dc05f813310be 0x1d405d45ab86fa 0x15ac07c844f0e3e))) (q (q (w 0x5c404084f10a4e 0x5f40c0817f02da 0x2fc15683fd07e6 0x197a07cc37d0ac2) (w 0x14a407c417d8c06 0x6543d4817d174e 0xd9c1b58307031a 0x1a5414d85ab067a)) (q (w 0x7dc3348561114e 0x3e61be88471ca2 0x20620bec5a91031 0x211c418817d01f2) (w 0x5f627e8a7e81f3 0x17c20bfc33f1281 0x6a4724418184da 0x2fc17582ad06ae))))) (q (q (q (q (w 0x3e641881f701f2 0xd9c19f8343154d 0x337c69443f381f2 0x1ea415880bf06c2) (w 0x16b41f9837d032a 0xa6c2af82bf05da 0x229c42380f91032 0x22ac18883f287fb)) (q (w 0x229c423829b01f2 0x15bc228894687e7 0xdf442f859f0ada 0x14bc29583ec8abf) (w 0x21e438181cf0abe 0x376418783090686 0xfcc1fe836d06d6 0x217c2cf88470536))) (q (q (w 0xdf4453881901f2 0x1a24198838a87e7 0x47c34e43fd855a 0x17c422e8d768abf) (w 0xdf405f813310be 0x4cc27d80ea8b53 0x19522d5c37d017e 0x1af42d5856b161a)) (q (w 0x341c08f86990d4e 0xdf442f859f18b6 0x214416181dd1bae 0x16a22d5c0f90562) (w 0x47c108820d03ba 0x316c683828704da 0x19a42cf8dd71622 0x84a2d4c1f701f2)))) (q (q (q (w 0x65c0ee829d00ca 0x1be438086d90d46 0xb8c08f811d03de 0xc3418a85a905ca) (w 0x4cc42f859f0b56 0x16b607c82b1017e 0x9b42d7cb111a41 0x12bc2cd859d0bea)) (q (w 0x7d45368c5b05ce 0x1594698889d1b72 0x217c2cf85ad0a5e 0x7dc07c82b10cd2) (w 0x235c38145ad86fa 0xfb418683150b52 0x353c2d584f508a2 0x217c2cf856d0ade))) (q (q (w 0x16a61be80f90562 0x17d41368a3d0b5d 0xb9c257859b0b3a 0x36e40fa8a6d18b6) (w 0x16b42d4852f113a 0xd5c0d483fd1156 0x167c45383f306ba 0xac433480bf10be)) (q (w 0x7dc1be80f91032 0x7de0fe8a6c81f3 0xfce132826d0b31 0x26221fec103029d) (w 0x6546d887a90252 0xdf405f8369031a 0x211c07c8887178a 0x26c410182c28b53)))))) (q (q (q (q (q (w 0x16b615883670b57 0x221c5e285a91062 0x1b222d4c84701f2 0x9c2d7c121001a) (w 0x26c416180490182 0x197e1588851094e 0x39222d4c5a91031 0x2fc17582ad031a)) (q (w 0x15bc22e88a68d93 0x3922364c37d0d92 0xab436487a9037e 0x1c7a364c0bf05d6) (w 0x1d403d80a1146a 0x8c426889890296 0x230e0c680bf07f2 0x36419e80f9110e))) (q (q (w 0x1ea40df898891af 0x235c2b788a708ba 0x3e4443837d017e 0x20c4428895f01b2) (w 0x221c2d4833d0d92 0xbac62f46c981f2 0x2fc07e80bf09a2 0x235e27d8654914f)) (q (w 0x16a407c88a7110d 0xb946f28e54933f 0x267c088812b024a 0xbac36480f9110e) (w 0x2fa2d4c5a9017e 0x217c32f499f836a 0x20c436480f90266 0x2b522d4c0bf0b52)))) (q (q (q (w 0x15b411d828309f6 0x20641be859f06d6 0x6544c487a88cbf 0x1b261be80bf031a) (w 0x15b432f84f10e45 0x2fc6eb8ac10d92 0x39445e2881906fa 0x16a407c88871062)) (q (w 0x3e444380bf0252 0x22745e28db88cbf 0x197c07c88871032 0x221c453865f908e) (w 0x2a3c38f46c981f2 0x1b2409581251bca 0x3e444380bf05d6 0x1b2632f85a9060e))) (q (q (w 0x1c34457834b0d41 0x167c45583190d12 0x113c1f1459f86ba 0x13ec6c0856b0746) (w 0x3bc38f83cb0b3e 0xe2c07c888709a2 0xab419e8385028e 0xdf44cf85a9060e)) (q (w 0x2fc32f86c91062 0x76c6eb89b11582 0xac406c82c701f6 0x2fc2d486c91062) (w 0x15b427d859e828f 0x844461838b0476 0x26c4560805d067a 0xab42688dd70296))))) (q (q (q (q (w 0xc1c07c8887017e 0xdf44cf81470b52 0x51e32f86c91062 0xdda156c2470be5) (w 0x2fc115810303d6 0x21e42658481130e 0x2fc07c8887028e 0x221c4af86c91032)) (q (w 0x166c44e414781f2 0x12f417183bb0bfa 0x221c05f84d11bae 0x8ae0a3852901f2) (w 0xdde07c8887178a 0x1c7c05080fb18f1 0xfe411884d1160a 0x14a407c8887017e))) (q (q (w 0x61c0c5815d028e 0xdf60ca8c7c8463 0xdde40c8377108d 0x6d40a385290461) (w 0x8aa0a3c0bf06ee 0x4a440c8147067a 0x2fe05f80f9110e 0x4fa07cc0e70d39)) (q (w 0x8420a3c0610232 0xf14023822b809a 0x10cc21485f08463 0xfe60c7885c86ef) (w 0x12c42cfc04b1b35 0x16a663284751182 0x254a32fc02b0425 0x1a5c24946c98d0e)))) (q (q (q (w 0x1a9c1e084b48e3f 0x16cc2f947239b5a 0x2e4a40cc80d0f53 0x1cac1f683a709ba) (w 0x1cac1d38c229063 0x17f42ec8598908f 0x1e0417482e7068a 0x217608d872303ea)) (q (w 0x140a42fc42f14f5 0x184115487987d2 0x8ae6d686a7096a 0x14dc443cd9f1701) (w 0x221c37e489d9c86 0x18cc32a48878ef2 0x1d6c29d48a789ee 0x109c279873c9157))) (q (q (w 0x15bc2588d4f0ada 0xd0c55e48af88ea 0x199457a88489187 0x257e312884d0c7a) (w 0x5842388d1b0d05 0x253c0c3857d0d02 0x2fc0d8854f0d16 0x4f46d68946933f)) (q (w 0x11d424a85650a5e 0x29fe030813e946b 0x12d4547c04d041d 0x140a553c11900c2) (w 0x1cc3eb4ae98e9e 0x45434b47d78f06 0x1db431a8d72961b 0x2e1627b86fb1282)))))))))) (q (q (w 0x1a5a5d3c6350ca5 0x45608a8bbb8726 0x2ba25dec5910c01 0xbfa574c6fb170a) (w 0x17ac4524b858192 0x1c943a48461178b 0x26d41d385a10b46 0x10b403380690aca)) (w 0x46c25a813f027a 0x125c61783930812 0x30366a88475092a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035677211269466238532514847277060),(4,27112816739),(5,26643054691),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(22,66498889919009148279898245),(23,73752444949314405293146245),(29,7342691439533838475398),(40,6494006103054195196039),(41,999917878961578119),(42,77380661263193894158614688),(44,999908531435151495),(91,62870636553997930703454343),(95,235),(97,508942496182009897),(100,155037179535383),(104,7969822190145161552008),(105,534850247008244319655849689222),(118,25389877416323669033009156),(124,119989023840511190087385094),(138,26296940792479508129169412),(144,10256777048638680662034),(163,391835709247488007),(173,155037179830299),(190,563003284902903825),(191,2150158270771006118245676999884844),(192,508950742586228783),(194,4746633559128831132590811559149716),(227,117112082473108),(228,27381252195),(229,26106183779),(230,26374619235),(231,508960089911697440),(233,1368198),(239,1315075283132653572),(240,1315079681447600132),(245,98967590576260),(251,6912925703),(255,10847144907794660253702),(256,117661570228358),(261,138554371711148),(267,9445881522748867125436),(269,9261364524271848161428),(272,140204712665261),(274,1806001728584532012),(275,1135012671898681519),(277,8295720954245783348075209745907716),(279,47834259144711),(280,12027736546106338050089),(295,5192923329947815094563755007525026),(298,69826371084375),(307,3355828239),(313,1053947328648847525),(316,69826370846742),(318,1958031),(330,152464114477142015958780054190553332850734),(342,508950742452011053),(358,76473265944736015861588117),(359,846777897163456660),(364,633901771793477300343650123924),(381,508966137762521136),(384,1837524728295251974),(386,1022421581635739802),(399,8633945525140149616802),(400,1053948428361777314),(402,1139539361270186146),(406,1148557008301613246),(410,9445872477612233072813),(424,9408893426020367302818),(426,69825297276990),(440,1099008066618826916),(442,9999654948),(443,62128782958640),(445,9445746397715535364256),(446,436884902143926289),(448,77681453772958617790742664),(449,20771479616327491572077834781940203566),(451,2150158270771006118243477641109550),(456,80273342496835),(460,14765711573),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(467,178125984538628),(481,1468220762757849094),(482,1468229558850871302),(486,8191327264457945718919),(487,16040706222),(502,15053020595190753755202),(504,923326993851793540),(505,56631426015279),(506,932334193106534532),(508,508942496181723153),(509,986377388634980484),(510,65289853400911829846261893),(511,119860593524899),(525,9002984002601856114836),(575,14757800630218742456338),(591,990910679573102740),(595,4161183766),(606,999917878962077846),(609,140202229817479),(624,9335178535360133824705),(630,9445746396066468855963),(670,15053110669932885622862),(687,14647106643978392584196),(697,2150098843603384418182525842767876),(706,14295441555),(709,1153060609204068533),(719,21460868502577773818322948),(724,28412966877247168307175428),(725,2287666510258040610857),(726,292768064666509353),(727,212945636320730506980732485636),(733,1639371844329504812),(734,1639378441399271468),(737,138554371571884),(746,13503584177088541540430),(747,13503521126143398363182),(748,13503584177088541343790),(749,13503584176538181550126),(751,17047609518),(752,123709488226454),(771,1022438075987951764),(797,14905536733288342437946),(815,310774765319159813),(817,1153060608667254972),(819,382838957635182617),(832,1153061708313116862),(833,131401304367238),(843,2804215883863232135172),(844,1751936540138848260),(845,1769950938648330244),(846,1787965337157812228),(847,414377898519330836),(848,1751958533056086060),(849,1823994134176776196),(850,3318039),(851,1842008532686258180),(852,959366236499771539),(855,144295842390971137499199861702962712723460),(856,3318025),(857,3350793),(863,3252501),(865,3318037),(866,3350805),(868,9408979023552627589310),(869,11207688242),(870,3350807),(873,3318043),(874,3350811),(879,3318049),(880,3350817),(882,3219749),(883,3252517),(884,3285285),(886,3350821),(888,3252519),(889,3285287),(891,3350823),(892,1769972931565568044),(893,14352044320389790793794),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(901,14295908505),(906,3350845),(907,9445881522747592081561),(910,3350847),(911,227806659927785119396539711492),(913,1012666085185398941849200246788),(914,3252549),(915,3285317),(916,3318085),(918,3187015),(920,3252551),(921,3285319),(922,3318087),(924,14794766178158820032578),(925,14942340130748496445506),(926,14610298737421724516418),(927,990910129817288885),(928,123709823819986),(929,9335178524913699397813),(934,990898033041555609),(942,3318111),(943,9445881507354093748377),(945,94294077224445336403391048912892987858681093609930758),(946,15053110685878018850874),(947,14499708363666732302394),(948,1765467134257324038),(949,80273342496875),(952,3285357),(953,200665972908036),(957,80273342496808),(958,954843394345042004),(961,864771401797632064),(962,1134987379439861884),(963,1143994578694602878),(964,80273342496880),(965,963850593599782998),(966,80273342496870),(967,684627416702812184),(969,15053034108739421585474),(970,37783101318059662709923844),(974,1008926177124515936),(980,563012081197621296),(984,9335065928322052685958),(989,810728206269186100),(995,563012080190865453),(999,37480722203628425615786028),(1001,563012080190726176),(1003,62871226962398830050443328),(1005,9445746396616225054880),(1006,631425893227580087885223968928),(1008,73752813807609391681863740),(1009,1013428677710069908),(1011,633901773306150851733557100689),(1013,2515281262251981731508037960171586),(1015,87046238103985949964959760),(1017,4685909894469454929945),(1018,120960574963860),(1020,7969952796733042827324),(1021,4685909891720273322016),(1023,436884902009765913),(1025,9445872513900345131213),(1030,68725181653069),(1036,563012081533165616),(1042,2150098844208105591415719610859524),(1048,1010191112096354314850010677252),(1053,2150098844208105591415721020260358),(1059,8275532635339373413657462557917188),(1064,4026966036),(1066,959350843269759016),(1068,98964570234932),(1070,1248981941909904127460002491237117560405245956),(1071,572025878461669447),(1072,508929300297359377),(1073,604171565363247440830805516309),(1075,262468981064678267941168398340),(1077,67627347927078),(1079,2150190453584585897409895756611588),(1084,12839492374438441771084),(1091,65799361934703608568514365931156521004),(1097,572019281996005414),(1102,4505248724592124453935993383109682540017229868),(1107,68725584339004),(1109,14757962765303624187982),(1111,980480551227332701892322541600),(1115,463924093772251215),(1116,1139548160517644476),(1117,382835107532316694),(1118,101167217877125),(1119,69827377741886),(1120,51682885672982),(1121,17614360195767043402460159184044343300),(1122,779213455983067284),(1123,9076770979995400183955),(1124,68009752131199995640807559),(1125,108313439240333),(1126,46733271146521),(1127,73751596286481079238598804),(1128,1098984424098644121),(1129,9408812373322977894598),(1130,56629546762262),(1131,563017030140862524),(1132,21103644531929143014340069997037010948),(1133,936832844864536709),(1134,47830903496724),(1135,572024230469492798),(1136,1153061708313116883),(1137,8254898198),(1138,51682885394454),(1139,9445881522748330311893),(1140,50583374045204),(1141,9408839395470833500310),(1142,1148536666665402521),(1143,846776246486589580),(1144,954847243776589908),(1145,9445872506202152796324),(1146,9002984002601855647877),(1147,972894631594729605),(1148,1134995625105686592),(1149,833265447134036008),(1150,1053948428495978658),(1151,7969862735735947444360),(1152,977380085454241844),(1153,9408979022452780179644),(1154,12950091770787864870978),(1155,9445881522748867182780),(1156,1148557007965921461),(1157,51682885673030),(1158,77077323035185857238147232),(1159,1148541614803321025),(1160,37480611406061045989883948),(1161,119307280056404),(1162,119307280056406),(1163,7932847631706153353351),(1164,977386682524008512),(1165,69826371108947),(1166,69824827482127),(1167,833265441161150488),(1168,9003002018649834406093),(1169,977386682524106816),(1170,1144033612632408160),(1171,9445881522748867313852),(1172,123709487784071),(1173,69827176415297),(1174,9408979022453115945148),(1175,9113790554088039424148),(1176,25994340200031293565616132),(1177,990910679573176468),(1178,3557064724),(1179,5132068673494926788620288161873952),(1180,1148536666665304214),(1181,833250047998459944),(1182,9371635122109512581172),(1183,689132664120836148),(1184,262470492037476332793191841836),(1185,1098981675520925843),(1186,968383332164452484),(1187,123314344747336099095494722),(1188,9445872513898734166197),(1189,9408852893623251239065),(1190,1837535725022232626),(1191,1148541612990840974),(1192,1153060609606779061),(1193,9445881522749001416894),(1194,972861642219094152),(1195,84122639433780),(1196,1139529467276443796),(1197,1022418282630906004),(1198,1153060607593439420),(1199,5131994381376534317074334536564800),(1200,1108004270019068039),(1201,1139548704635600920),(1202,1153061709319676085),(1203,9003002016999425859732),(1204,9297843613625530097688),(1205,6641553030194527731764),(1206,88520954478656),(1207,1013428677844189334),(1208,69825498669118),(1209,9002984003701568602245),(1210,8633945523490613641361),(1211,9445881507353825247385),(1212,8302034753247350726816),(1213,1153060609606820021),(1214,572010484829003798),(1215,84122774044758),(1216,9445872482560236716185),(1217,69823350751254),(1218,118761551667348),(1219,118761551708308),(1220,7932820611758193541265),(1221,572019279445434400),(1222,88515048603696),(1223,69827377725500),(1224,69823350849574),(1225,972878685320454277),(1226,4026966052),(1227,628941247698974383220416757902),(1228,45633759518740),(1229,1139529467276443853),(1230,2271904730338006202848682145497134),(1231,9408852908467262308502),(1232,9445881522749001547998),(1233,1787965337627713540),(1234,17614360195767043513140630773060124676),(1235,310770916827136005),(1236,572010484829143110),(1237,69823350833184),(1238,1126021967399051474),(1239,16980336855),(1240,4161183782),(1241,122602056810528),(1242,32039854985043497856811012),(1243,138001528119390),(1244,69827377856604),(1245,69823350874150),(1246,12818202662),(1247,9445602264933595480217),(1248,436884902144081945),(1249,4612122903329531928601),(1250,562985691106377760),(1251,37783101264002721608179737),(1252,1148555905367113890),(1253,572010484829044761),(1254,563017031214440493),(1255,77380661348778230601416866),(1256,508960090515308561),(1257,562996687028002841),(1258,9445602264933595480209),(1259,999903583431557270),(1260,184665178586136593),(1261,47834259308569),(1262,47834460635161),(1263,4612122914324849532953),(1264,88520819679252),(1265,563017029805252677),(1266,277331515939624790701357154348),(1267,990895284665188492),(1268,46732801245209),(1269,414377898519330841),(1270,58035080732369272485249049),(1271,60480052248614),(1272,563009333223923732),(1273,1053946228801650850),(1274,68725651431484),(1275,563000536661000252),(1276,77380587498732848476881044),(1277,140202498285778),(1278,139102651064468),(1279,8117414157133011886213),(1280,9002857884215941685285),(1281,69825297104947),(1282,999903581619536019),(1283,563003286044188704),(1284,7895855029175781105673),(1285,17593863831559),(1286,47834460635158),(1287,9445881522749001547966),(1288,963876433934598160),(1289,3557081110),(1290,5570347030),(1291,47833453740054),(1292,47833453740057),(1293,508942496047636512),(1294,238708374114467845),(1295,990895282853150867),(1296,7674638263316085088398),(1297,563000534983155732),(1298,73753219726077949579468996),(1299,10133848102),(1300,120960776315013),(1301,508967236401504301),(1302,1144031959606616104),(1303,77379886400860857776226449),(1304,1139529467276443801),(1305,990912327162527892),(1306,2150175607069896760870261315764228),(1307,972878684850667668),(1308,81919790981202),(1309,999903581149773966),(1310,563017031214342189),(1311,311992929939422362203222278210),(1312,9298023808193998979227),(1313,292766963879641105),(1314,563003285440167968),(1315,436899746759057425),(1316,508960090381361169),(1317,508960090381090833),(1318,828761849185075333),(1319,1010196855158174857030877593632),(1320,1013430876867526816),(1321,9408979023553500029150),(1322,130299712094256),(1323,60480052420678),(1324,495452589698629654),(1325,77379074744119415330734096),(1326,60480052543529),(1327,123314603042287727034376258),(1328,8633945526239661170850),(1329,572024230469492830),(1330,8117414164280642797713),(1331,56628204609558),(1332,42373889006622803336390581270682534036),(1333,869298644079460476),(1334,56630687612935),(1335,60480052314153),(1336,572019281995808809),(1337,604180027954741832651149353093),(1338,67627347927110),(1339,9445746396616225038496),(1340,9445872500154570481824),(1341,69827377872990),(1342,9445746394417134698656),(1343,184661330094096391),(1344,633901771609009859601386586180),(1345,9261373529272213880982),(1346,1126004373065261234),(1347,1099002567047020653),(1348,116556756279380),(1349,9408852906269715513494),(1350,1143993478645424169),(1351,319778115947659271),(1352,936845490254913671),(1353,9408852906269715611798),(1354,572019282331623472),(1355,9408965512753543889007),(1356,9408965512753543241791),(1357,79169199677481),(1358,8117414159882596286597),(1359,684626311486185496),(1360,1071978770998018193),(1361,1134986279256465449),(1362,954842291477291049),(1363,3210102786537310855175),(1364,130306154569776),(1365,73752444949314401467441285),(1366,105556404936721),(1367,864770297587703849),(1368,69827377872958),(1369,972891881875767367),(1370,1126004373065261237),(1371,1130537662727880868),(1372,47833453633555),(1373,2324505948611653345288),(1374,2150190453584733471353688199053316),(1375,7584178224),(1376,4094124070),(1377,968371786755506323),(1378,14429888659),(1379,56628137549862),(1380,4160929811),(1381,4160954387),(1382,53332421550148),(1383,572010485097603104),(1384,140204712845505),(1385,47833453936665),(1386,37480611392548597437677612),(1387,8191210140627239051399),(1388,1004420927289540672),(1389,105563921317904),(1390,56631426072617),(1391,9003002018649834406069),(1392,1148536666665402575),(1393,508960090381475872),(1394,981897982156210240),(1395,8523227183),(1396,1248986026793911810201538397366616841875996716),(1397,27490542338055),(1398,1144034165945630846),(1399,936845490254913669),(1400,9408979023552426025150),(1401,557140121031340012155456602132),(1402,130299712094288),(1403,9445881489759759892640),(1404,69826572509251),(1405,7637744768020833730696),(1406,70730204146703035830247557),(1407,47830433693704),(1408,7584178256),(1409,572019282331623504),(1410,122060287959175),(1411,16912310332),(1412,14314961665113761153068),(1413,37782916774043436552929324),(1414,215424538972176779279530508292),(1415,17614096554156082120664081284723015724),(1416,38085074315869460290191404),(1417,8389484636),(1418,1148557009039884481),(1419,120960709206197),(1420,67076786634811),(1421,972895730905170070),(1422,68725651243067),(1423,9408965508355497582782),(1424,508963389318750249),(1425,69827176046639),(1426,6174711875),(1427,69825296998447),(1428,9408979022453853921468),(1429,8523702334),(1430,14430150749),(1431,7084396500551222886548),(1432,1153061705292939440),(1433,633902074024950215651345022992),(1434,277330607695589446404865884176),(1435,8302034753247350358161),(1436,277330608654923736974124138512),(1437,4132476041012858945552),(1438,1108007568553975958),(1439,572013782223036457),(1440,3288719382),(1441,27491079413798),(1442,423386199231766547),(1443,68725651152941),(1444,68725651284027),(1445,56631425687559),(1446,382828510462550021),(1447,463924644199129120),(1448,1135029716073300092),(1449,11732696752056584101934),(1450,168797668150216573936684183442075429158916),(1451,77380587498735597255950484),(1452,8523702366),(1453,69825297104955),(1454,69825297129531),(1455,8117382613242311696448),(1456,1157565308946219072),(1457,1157494381789184064),(1458,134702322122836),(1459,9003002018100078477460),(1460,105016044560416),(1461,572024229395554336),(1462,572025876515348512),(1463,25389877416324768745963524),(1464,108312969494662),(1465,22542136057863),(1466,184668476852469765),(1467,9003002017000365523125),(1468,311992929976338370547801489474),(1469,972895730300797023),(1470,972895723387936791),(1471,572024229395554366),(1472,69826370846779),(1473,70730204196258027511496836),(1474,698235057715145910666859528215),(1475,1393962650317358500624415881583126218140696582),(1476,14905446628855839596585),(1477,9334917291942297665684),(1478,9335011873582927347864),(1479,981902380337037398),(1480,118761551470739),(1481,50583642480708),(1482,1153061708313116865),(1483,1837515932202229766),(1484,999917878961037335),(1485,7674638256168252850309),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1488,1004420928631717972),(1489,1004420928095387712),(1490,906210194089666827543604756526),(1491,68726724984891),(1492,1098981675520925859),(1493,9076798001593969074199),(1494,869295895300309140),(1495,1098984424299995299),(1496,119860593524848),(1497,118211795656837),(1498,68726725247067),(1499,562985690770808864),(1500,1108004270019068111),(1501,342311506039324676),(1502,4501505510174120886311),(1503,9445881521099733975246),(1504,8117490733720645304465),(1505,6493974569610130817159),(1506,60480388161616),(1507,1468220762757849127),(1508,4132561606656395673604),(1509,56629211316271),(1510,56628204453895),(1511,17614360195764927892965315670062546948),(1512,9408839397120100843670),(1513,9002839869819446263845),(1514,292766964148019217),(1515,130304812490844),(1516,1148538315999994054),(1517,5172623582532897679568312717508646),(1518,563017030878896181),(1519,76473560971029160861778068),(1520,9445746397715736682656),(1521,1153045214162182304),(1522,572025879736934494),(1523,66800826099900788803485832),(1524,534845714237428566444402049064),(1525,7969822201690503454853),(1526,626465669077014195045655584916),(1527,84122774044712),(1528,9335065929974743072916),(1529,9408979023553499766974),(1530,508966138030718993),(1531,7785255666367503343748),(1532,106115020243097),(1533,815249947838414888),(1534,7969822190145161461895),(1535,972878684850626695),(1536,572019281996005438),(1537,689133765109252136),(1538,131403519197328),(1539,7969822190145161560199),(1540,7969961814928219381908),(1541,1468234508263809030),(1542,391859899577081876),(1543,9003002020299101733012),(1544,5132053810961823121390707389276308),(1545,815242252062343208),(1546,9076770979996407218326),(1547,99515802632232),(1548,120960776315028),(1549,140204712829121),(1550,97314363261036),(1551,4612122914325990383641),(1552,4685981953163004616783),(1554,101167217918085),(1555,579414276066963901516975718545),(1556,123709823819924),(1557,9003024538847128756372),(1558,563000535318634528),(1559,52232909922324),(1560,20771337580031890127038055711911231492),(1561,77380661434355422500454590),(1562,68725986992195),(1563,9445872513900345000129),(1564,436884899660742676),(1565,9445746397716005191833),(1566,67076786634805),(1567,8187830325),(1568,77380661294717441678770326),(1569,990910679573217428),(1570,1153060609606779068),(1571,2550317075),(1572,8302034753247350751377),(1573,69825498636355),(1574,7859033635463355334792),(1575,53881573187643),(1576,140202162692249),(1577,5839020054),(1579,972891882010124421),(1580,7859141725702904266900),(1581,5838782483),(1582,139104060448961),(1584,6912761897),(1585,1148557009979408577),(1586,67),(1587,1153061708313141438),(1588,1153061708312993982),(1589,563017029469773901),(1590,1787953244006555652),(1591,7674714826158011170952),(1592,1153061709319774389),(1593,9335178535359059959996),(1594,69823350931504),(1595,391859900382445593),(1596,972861642219094161),(1597,1153060607593390268),(1599,69827377741889),(1600,9445602261634255159359),(1602,8302007727800557535380),(1603,9445881507353825247377),(1604,9076798002144061571207),(1605,9076798001593970114695),(1606,1153045214564942040),(1607,8191210140627440353415),(1608,8302034736750447935623),(1609,572024230469492801),(1610,16980304085),(1611,572025878663061569),(1612,139102651064525),(1613,508960090515251217),(1614,139102651064473),(1615,579414275993158905325264584857),(1616,65289078619650184027750548),(1617,633901771793463779099273273492),(1618,118761685901447),(1619,9445746397716004733081),(1620,7969714099905612644487),(1621,76472860125378542650794137),(1622,15101255815),(1623,15101239444),(1624,572025879736934462),(1625,8302025731202339782804),(1626,9445881507354093682848),(1627,120960574726297),(1628,9003002018649833898131),(1629,534838459649385091711076327509),(1630,118761551200403),(1631,8302025743848535875744),(1633,9408852908469007327386),(1634,1153061706366836926),(1635,62129789599789),(1636,1013431976714764496),(1637,1013431976446263501),(1638,69823350874134),(1639,572004985794371609),(1640,9224385468831423414426),(1641,508967236401635369),(1642,6308945987),(1643,123153825849411),(1644,13503584176538181550119),(1645,121502545084448),(1646,7969822201690503454870),(1648,19949194593122984313012228),(1649,563003285440184388),(1650,1108005919353659542),(1651,9076798003793396162710),(1652,508960088569397265),(1653,1315079681783144452),(1654,7969822190145161576583),(1655,626473226745130336672335659056),(1656,56628405936150),(1657,9335065929974743187652),(1658,1148557009039925461),(1659,7859141737249454194841),(1660,97311141642300),(1661,828761849185206420),(1662,8301863579623441465480),(1664,98967120617604),(1665,9335151479123860553876),(1666,7969930297429825036421),(1667,51682885287958),(1668,981901280825409620),(1669,1148555356550946997),(1670,954847243642388564),(1671,65289927187903518518485139),(1672,314468809833471633322033012780),(1673,9408852905718483189922),(1674,15089819494550180372486),(1675,563003285440069692),(1676,981897982155882520),(1677,1053966022494265479),(1678,51682885484569),(1679,5192923331761572821935160869372066),(1680,170161456337575601869779096912309474443270),(1681,121510330744944),(1682,972861642084778119),(1683,563017029805056045),(1684,6789122479188201341073),(1685,418881499220639797),(1686,9003024536647971258573),(1687,959348643239854120),(1688,563000534513369133),(1689,1468229559052197894),(1690,572010484829167641),(1691,3210030734989714432004),(1692,4686036006805369921598),(1693,62127776063527),(1694,972878684850651272),(1695,307043285955867485617433182274),(1696,121504558719036),(1697,563017029805154349),(1698,2576128491667288936085707345477676),(1699,959382181498790021),(1701,572017632124526614),(1702,184665178586120209),(1703,53332622811168),(1704,51682885672985),(1705,572025878327337013),(1706,9445602263833815416985),(1707,14430150804),(1708,252559716987521837668862312452),(1709,12876304794493026664514),(1710,76473782561602588071436305),(1711,121502545199184),(1712,1153061705090981983),(1713,9261373532570748764310),(1714,631423777755100336306609701014),(1715,9261373532570816012438),(1716,77077654945958850085691554),(1717,4686036006804967399511),(1718,572025879535558743),(1719,828746454143238280),(1720,563003285574426644),(1722,262463237744553761983627837444),(1723,19948161548430509430849540),(1724,19948899517284195091136516),(1725,572017631654699070),(1726,262470492037476332790507159556),(1727,14905446628855973748768),(1729,9408978994412616089624),(1730,8154433770812364849288),(1731,60480052158502),(1732,60480052051990),(1733,60480052076566),(1734,1067474069577007252),(1736,262472305979671137239970709570),(1737,163426221028544491710826299398),(1738,7969862734087149789317),(1739,2576175536713549185944262510354485),(1740,572024230469533775),(1741,19949194593124084025966596),(1742,119687567288493311217205314),(1743,13503521126143398363185),(1744,990909029164458132),(1745,120960574496901),(1746,47832916992025),(1748,463918593932075033),(1749,563003285440184340),(1750,15089828501747556081668),(1751,572025878663061566),(1753,262474119257666047147430658054),(1754,32040297801484556246286402),(1755,68726724976693),(1756,56629010014249),(1757,105010273099817),(1758,572019281995890736),(1759,8523726907),(1760,15101239477),(1761,56628070391816),(1762,572018181947047958),(1763,68723436593172),(1766,8117526774603701231638),(1767,508967237542346769),(1768,51682885287961),(1769,216195324652494865),(1770,30830486412040401280090116),(1773,47830433603591),(1774,549493036447842323),(1775,1787996129121157170),(1776,4685914399718014181426),(1777,51682885648403),(1779,68726725271643),(1780,1193512179262144556),(1781,69825297104934),(1782,307041169819187842248950251586),(1783,572013783363887145),(1784,15089914069593136472110),(1785,2150190453584401461496005454520324),(1786,436884902143983641),(1787,1319612968828518444),(1788,68726725238869),(1790,999917878962077849),(1791,122604069830694),(1792,972894631460651144),(1793,1652879341253935148),(1794,18777597050402363529304283675741339692),(1795,69827377856572),(1796,69826371108929),(1797,68723839246372),(1798,90713736257556),(1800,831924723608170158328480210953),(1801,572010485164728400),(1802,12012994598),(1803,17614360195764928003663795611616092181),(1804,1099008066618687525),(1805,262463237744553761984097738756),(1806,98967590576277),(1807,563003286044237904),(1808,21104009714348698342952134173939826754),(1809,32989308690468),(1810,4161232934),(1811,572024229798355023),(1812,1013428127954239648),(1813,4095641094160554164232),(1814,14647012049694654365700),(1815,69826370871355),(1817,8302034753247149424800),(1818,307041169819187842248950194242),(1819,262472304909615844883737878544),(1820,69823350931488),(1823,563017031214809165),(1824,9445746397716005183648),(1825,14905541226988472623148),(1826,4685981961960171290686),(1829,119989097627484737488863255),(1830,119989097627492434540044326),(1838,544755279439118145865087320196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595268,get4 s2595268 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595268 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251c24984030ae1 0x1a9c6758aa69847 0x1f5a115c6ed0456 0x8d457284711192) (w 0xaf40b0808f0f06 0x5d40f481e50576 0x6945c582d302e2 0x21044258629066e)) (q (w 0x375215dc0bf0fb2 0xd146f782e903e6 0x100427f82bb0faf 0x4cc17884f101b2) (w 0x12d421684dd0a76 0x314c11587611aa2 0x303407180dd0236 0x19ca464c475057e))) (q (q (w 0x168c4228b8b868a 0x14ec46483ed0b4e 0x8ac3b084b5085a 0x38c06e811b18a6) (w 0x137423a82bf181a 0x21746ea48c99aa2 0x87c2d188450bd6 0x15944a3856316e6)) (q (w 0x37411587931192 0x314c15f8c0d01c6 0x11d408d84b5085a 0xf9c418485d9aa2) (w 0xaea62ac53b1193 0x102c4dc884b0a3a 0x211429a83ed0802 0x21141788c551082)))) (q (q (q (w 0x12d421680d90266 0x314c11587611aa2 0x303407180dd0236 0x11d442e8493057e) (w 0x10b462987d68577 0x23223ebc475096a 0xaec3eb853b07d6 0x1d846a884b5085a)) (q (w 0x37408d8c530456 0x11d415f8c0d01c6 0x317e09d85708577 0x7d46e18ceb041d) (w 0x1a8c6ea86eb18fb 0x2a9c1578bd29907 0x317c1788c83045e 0x211431483ed0806))) (q (q (w 0x8ac25a842d01b2 0x38c06e811b18a6 0x217424982bf181a 0xaec6a8852b08ea) (w 0x100c1d34bd38266 0x2f4c0c9857118bf 0x314c115872b0576 0x303407180dd0236)) (q (w 0x11d442e8493057e 0x217611d85f28577 0x28061178a01154d 0xba4173866f1b0d) (w 0x18a45008dd503ea 0x1374553c53b0652 0x8ac3b084b5085a 0x36423a82bf18a6))))) (q (q (q (q (w 0x2a9a5e9c0e301ba 0x12d421683a707ce 0x314c11587610e56 0x2f4c23a8493057e) (w 0x2a9e07180dd01b2 0x2f4e1078ceb0421 0x17cc1438b471615 0x1664136834c9983)) (q (w 0xba417385fd056e 0x1a6c6ea871903ea 0x12d419486291402 0x14c462980d906ba) (w 0x12d421682bb154e 0x303407180dd0236 0x1a5a15dc4751aa2 0x9434b4a018812))) (q (q (w 0x10b401289b4954f 0x50a606c4b5027e 0x28d42b28c53804a 0x28d623a8497092a) (w 0x3544617811b1819 0x125c20488171016 0xaec66fc475092a 0x35260af818299ff)) (q (w 0x10244608c2f1819 0x35ce23a8495092e 0x20526c0cb031035 0x202c34b8d878782) (w 0x9e42ca82e89b1f 0x37543ab853b068a 0x361c6d3c42d0d36 0x23044058d8f07ce)))) (q (q (q (w 0x38c4048475096a 0xaec08d8cff01ba 0x1344c1853a9b63 0x1ce41f6875b0d4e) (w 0x12d421688171016 0x11324c1c4dd1012 0x171404d801708d2 0x23c2f5877b046a)) (q (w 0x206c0b0815d02be 0x7940d2817102ea 0x207419b8b2f03d2 0x100427f8405081e) (w 0x36c424984f11306 0x3643e881331026 0x14a467f80dd01c6 0x46c25a83bb1182))) (q (q (w 0x260e05f82bb08ea 0x11c3538c2307d9 0x260c0c9852b0282 0x38c40b880b1012) (w 0x12d42168cff01ba 0xaec08d88c108ea 0x3740718d8e9307 0x33fc08d8475096a)) (q (w 0x5746094b2f8576 0x10411782af05ae 0x137465983ed0d4e 0x202c597849309e2) (w 0x10b406e80e3102e 0x46c4608475096a 0x18a467f80d90652 0x2cbe15d88131306)))))) (q (q (q (q (q (w 0x37543ab8d810a75 0x361c216880b0d36 0x37407184030816 0x46c4608475096a) (w 0x2cbc1f382bb19fe 0x7a4238808e9827 0x1a345ab8d8d0afa 0x13fc0ba881d18ba)) (q (w 0x1004609849309e2 0x11d440981bd165e 0x46c460852901b2 0xaec67f89830652) (w 0xe9c2b28492965f 0x1c9434e80470282 0xe2a5abc4751b3a 0x8843f38681180a))) (q (q (w 0x68c1ab83290d12 0x8541a64c05817e 0x1a8c38c8713062e 0x238c11783178d36) (w 0x31ac32b85f90c6a 0x124c2058c05103a 0x28b42988b5709f2 0x14a44c1835d165e)) (q (w 0x37408d88c1096a 0x205c3e88cff01c6 0x12a415f82bb1016 0x2f7442242bb88ea) (w 0x1c42389c5a10b4e 0x8ec4884983844a 0x20bc08a8c0c965f 0x18025abc393028e)))) (q (q (q (w 0x2a9c2d385a5056a 0x2c32606c13f1ae6 0x2d5c6068393028e 0x10241c98c2f028e) (w 0xaec23a8495092e 0x7cc1e241479aa2 0x1cdc1a28def05d2 0x11d44ed842d0236)) (q (w 0x20bc4118c54961b 0x276c2168b0d0ec2 0x37407288230456 0x31ac1f64b0d88ea) (w 0x2d5e29a85370c62 0x3946a88b0d1041 0x23a586c1470576 0x18fc23284710026))) (q (q (w 0x15f40ba82590b7e 0x317419886210cc2 0x2fc0de868d0a3a 0x23261f488c8981b) (w 0x267a609c82f1046 0x46408a849309e2 0x14dc25a88370222 0x208c23a83ed085a)) (q (w 0xf9429d4115905e 0x1d844158c13022a 0x20d45ab883706ae 0x20ac1158b0d181a) (w 0x39406e8823105e 0xaec23a814701b2 0x2bfa08acd510a52 0x45608a80e300ce))))) (q (q (q (q (w 0x15c20a3c4030d2d 0xbbc1c44b0d8326 0xd5c0d183310d12 0x20d46608832981b) (w 0x102c5868821181a 0xfb44a384930806 0x28d407180dd0456 0x11d4411882f106e)) (q (w 0x354429585310a5e 0x8ae08a82bb0266 0x39424a856518ed 0x11d408a8d510456) (w 0x201c0728cde822b 0x31c2115c2bb022a 0x1a1c3af42bb8d0e 0x1e123afc923109a))) (q (q (w 0xd5c4cf4c0d80ea 0x1f04609c7cd133f 0xf142c786009847 0x140c1f484df04aa) (w 0x1c84392872d0ea2 0x319434b83a70196 0x3156258804b0812 0x3152638c11d0d2d)) (q (w 0x1f2262ac8c108ea 0x9401582130536 0x32ce6328c7098ef 0x12c44608c770096) (w 0x11d424a84970812 0x1f2453187c298ef 0x36ca660c7430c5e 0x26d4012802b1c56)))) (q (q (q (w 0x337e27b8a7b085e 0x13c46328cc10f96 0x11d4258804b0812 0x1ee460987b71182) (w 0x230408887c118ee 0x11d424a84f1092e 0x31de0fa88429827 0xd146f78c0b0ced)) (q (w 0x31dc5ae8b890e6a 0x940158213041e 0x11d4258804b18aa 0x10246328cdf1182) (w 0x230423a84b10096 0x12c2048cb29817 0x1d7e3af884a98ab 0x1cd40044cb39082))) (q (q (w 0xfa426f83c50c02 0x1364238897699bf 0x228c45886871536 0x32cc0fa888f0536) (w 0x940158213041e 0x12c427888c118aa 0x832605cc0b08ea 0x2ba262ac26503c2)) (q (w 0x2ba627b89410616 0x2a9c0fa89a70d2d 0x10bc55785f0934f 0x36cc4248c79084e) (w 0x32ce41080fd1246 0x3f467fc4d918f1 0x223c41981111536 0x10bc1098cb319a6))))))) (q (q (q (q (q (q (w 0x1a5c6d9802b084e 0x13dc08e8aa7134e 0x10240888c651816 0x12c40258495092e) (w 0x8ac60988c108ea 0x32ce14e84609817 0x337c6d9842f1af5 0xac10782e105be)) (q (w 0x4744d38aa70d2e 0x11d425884090096 0x1ca41d34cdf9182 0x1a341c74d518dd6) (w 0x252c45a4d738656 0x252e17581c31ae6 0x252c44b89091131 0x13642a78caa9297))) (q (q (w 0x252c4158835106e 0x1a5c01582130502 0x319466f811d154e 0x12c4025840909e2) (w 0xf1266fc8c108ea 0x26d4398802b1c56 0x12c53d842f0e7a 0x35ce46084750962)) (q (w 0xe326c0c92519b9 0x3604345838f1ad2 0x223c05f82eb0386 0xbac3148baf1ad3) (w 0x20ac4cf88369b03 0x84c1408d819b02 0x4744d386970056 0x13c40888c651ae6)))) (q (q (q (w 0x11d4258804b0812 0x337e66f84f71182 0x302c66f811d154d 0x10241158c651826) (w 0x12c40258495092e 0x2afa605c8c108ea 0x337e4528c138536 0xb441c4864104e5)) (q (w 0x337c468884484e7 0x20bc3008629055e 0x302c2d385a50f8a 0x257a605c4750456) (w 0x24aa4afc84b066e 0xb846bd492b8c5e 0x36cc015842f041e 0x4744d38aa70d2e))) (q (q (w 0x9432f4d738096 0x13cc2048d728cbf 0x319446084750962 0x109c2178af49af7) (w 0x18f46d986651092 0x2134314811d134e 0x12c410884b066e 0x10bc669889e9b0f)) (q (w 0x4744d38db3084e 0x13cc025840918ca 0x13c46328d7b1b0e 0x230423a84b10812) (w 0x1f326bdc4fb09e6 0x360e3db87cb1b06 0x35ce2588c651ae5 0x65c2de87710db9))))) (q (q (q (q (w 0xa741498d878bd6 0x15bc0c6838f16c6 0x109c21782130502 0x2a9c34b8db30056) (w 0xca4175811d134e 0x12c204822b18ca 0x13cc46084750962 0x318a1c7c35d09f6)) (q (w 0x20d441b8c638c7a 0x35ec6b98d83071e 0x13c423a88c10456 0xe3e27d84f30812) (w 0xb7c0ec8aa7041d 0xcdc15780cb05ae 0x22a4300862501fa 0x169c2d287c5105e))) (q (q (w 0x12c60584fb071e 0x125424b84b10812 0x8ac63284751182 0x19844db83888197) (w 0x9c63b820e871f 0x12c6328d9b0042 0x32c46084750962 0x845ba49b78456)) (q (w 0x84013821296eb 0xa3c7018d9e9817 0x9a42d48c0b0536 0xd1433b8deb085e) (w 0x2d6423a84b11bde 0x8ac4db8d7396ba 0x1c402d49b78196 0x1e0c556879b0126)))) (q (q (q (w 0x614107815d03da 0x7c01080271816 0x21340d5854f0b52 0x36442087b90fb2) (w 0x12c41dd811109e2 0x2ab605f88c108ea 0x22cc19b892d1129 0x16943004d7b8c4a)) (q (w 0x33fc3d54d8f8b4e 0x1f244478db18222 0x83c14c829b03ea 0x16a401080271816) (w 0x2ab46e4c8c101b2 0x26de065822b136e 0x260634682eb1301 0x223a660ccc10f81))) (q (q (w 0x33041758a810d1a 0x2a0623a832b03ea 0x83c3e582e1117d 0xe140e88a609983) (w 0x22fc19488f9059e 0x2a0466082eb05c2 0x9c605820f0502 0x36411585a90042)) (q (w 0x2304065849109e2 0x2fc15f89b706ba 0x109c21785ea936f 0xa1614286fc94c3) (w 0x124c25880290b3d 0x167e63284751182 0xafc540c0cb0456 0xc3c16449b7936e)))))) (q (q (q (q (q (w 0xd7c5014cc183b6 0xac16382c90426 0xc3c63a4a03804a 0x1a7435186fd1712) (w 0x39c50184969b97 0x4744dd81ef1b96 0x1f143db87b916ba 0x12c4db822b18ca)) (q (w 0x280e46084750962 0x8ac0658d731041 0x18dc1f64d73936e 0x375e33b8675085e) (w 0x2304258804b18e1 0x11d424a84970812 0x24d26f2cc651bb3 0x37966f28dfb83ba))) (q (q (w 0x3644b689230299 0x26ec0f78dca9c07 0x31941768e0316ba 0x12c40258111136e) (w 0x39c5ac88c108ea 0x37945aecd7301be 0x320a501ca031ae6 0x13641f28cbb00ba)) (q (w 0xa4353872b074e 0x12c40258c650922 0x25ac46080c108ea 0x32c415835d0f6e) (w 0x320e11589b71406 0x1eea6b9cc651b35 0x5c447e815d002a 0x3174198838b1b1a)))) (q (q (q (w 0x16a400f8c0b0502 0x1a34641849309e2 0x1edc415896b01b2 0x26dc11584750196) (w 0x320e05f8a0306ba 0x366e49a81dd1bb1 0x84c6e5c0af1aed 0x3766632823b048a)) (q (w 0xc641a486390cf1 0x375421784311bb2 0x319434e870f1a66 0x76c6ec82c28cf3) (w 0xd2c1a486fd0122 0xf942018dd51b72 0x1aec68a872b074e 0x319406f80e70d3a))) (q (q (w 0x380e23a82b11b1e 0x2362707c34916b5 0x3112715c2b103b6 0x7d40e486010c5e) (w 0xc1c18c823b041a 0x13c47078e2b0586 0x66c6c78e030926 0x1a7436d870f0562)) (q (w 0x379407380df1a2a 0x12c1158c650d1a 0x191c46084750962 0x38c66418a0306ba) (w 0x8ec10681f50cf1 0x38ac16186798632 0x1c3c1588e0f0336 0x345434e87370db6))))) (q (q (q (q (w 0x22446f280e701be 0x280c1ae8c831c62 0x12c1158c650c8e 0x280e46084750962) (w 0x163c5ba86a70391 0x29ec17082dd0c02 0x20d40608631117e 0x12c4db8c650196)) (q (w 0x280c46084750962 0x168c53d88a8936f 0x366c5ae87ca9907 0x8ac63289b71406) (w 0xc541a586fc96bb 0x24c02d4e31917e 0xd740cd86789c77 0x38ac1618e3116ba))) (q (q (w 0x1cdc36d870f1c1e 0x366c0738d150d3a 0x26dc64182b1023a 0x2304258804b1406) (w 0x19e61158c6508ea 0x1cec149877f1b3d 0x375c21786390e06 0x7d427c86770cea)) (q (w 0x124c5668b2705c2 0xa40138c0b041e 0x319406585a90042 0x11d425888c10456) (w 0x19d233cc67916b2 0x8324dbc63905ea 0xd1417083190476 0x19dc2178dd49407)))) (q (q (q (w 0xb0c7188a031b72 0x1a743878e0f1c56 0xac408e8d9b01ce 0x12c5ac8c650cf2) (w 0x19e646084750962 0xa1c10882690bdd 0x125450084968e1f 0x1d4c39383a69403)) (q (w 0x72a393c4090a06 0xe9c4da8721077a 0x1024393864d0c02 0x1ac22f80ae8397) (w 0x1802057c2110bda 0xa1c37e47538012 0x103c2de4a038526 0x13fc27b873c96bb))) (q (q (w 0xa1614882849907 0x83a148c621120d 0x1bf4142825f1aee 0x388a483cc650d3a) (w 0xf9443c4d9b861a 0x117c05582a490f3 0x117c65985ea88bf 0x32ce6e5821088bf)) (q (w 0x319443789070419 0x32ce6328cb29b97 0x388e05585eb0549 0x83471ec1ef0df9) (w 0x39260fa89a49c8f 0x1c7e1f288790e3d 0x137e26f82f90ec9 0x1474420875f0f71)))))))) (q (q (q (q (q (q (q (w 0x8323afc8411096 0x39c6fd4e4f83de 0x37ec23a8a009bf7 0xc245c48e469ca3) (w 0x391e15882c3061e 0x1c7e35387550e3d 0x32ca057c07f015d 0x2bc729c411080a)) (q (w 0x1a9c3a5826704da 0x1a6c356869d0d6e 0x163c0574e5598ca 0x24417e8e530c02) (w 0x1d2c6c78e55000a 0x1a7435d86b70d4e 0x37540fa869b0d5a 0x1fc22f40af98ca))) (q (q (w 0x10442028e2288bf 0xbf4300858f08be 0x2b1c10480050122 0x1d2c6c78b5d015e) (w 0x1aec35b86a70eea 0x66c6ea81f50e12 0x2be632869d0db6 0x17aa135c26b0121)) (q (w 0xbf415286010b1e 0x2b1c10480050156 0x100c205840d1966 0x66c05784930d2e) (w 0xac46c781db1c92 0x9ac0fa87090db6 0x11d438f8dd51b72 0x2ae632869d0d76)))) (q (q (q (w 0xb0c11d8ac1120d 0x37540fa80ab041a 0xac46c78c650e3e 0xd0c37e40ab88ea) (w 0xa64300836705fa 0x35fc72481990012 0x3194723831103b6 0x2be36d82b11b1e)) (q (w 0x1fc31a8e3d1965 0x241f284310c02 0x1a8c6c78dd51a66 0x1a7435b86a70e6e) (w 0x102c32b420998ca 0x1a746418c310926 0x26c413086fc84d7 0x82430082030c6a))) (q (q (w 0xb0413583bd0012 0x11d41588d8f03b6 0x9ae63286a30d3a 0xc544838dcb0411) (w 0x66c13582c3061a 0x11d41588d8f015e 0x319434e86db0d46 0x31946fd8e510156)) (q (w 0x2ae08f811d0456 0x32a104cb5f105d 0x11d425880ab0b52 0x1942135c8c10456) (w 0x360461142a58bf2 0x4441158dc9155a 0x83c0fa8c0b0502 0x124c27880270042))))) (q (q (q (q (w 0x2ac065826b0052 0x11d433c88c10962 0x211463188a88157 0x12446f2426b915a) (w 0xb041708366881b 0x6546bb8e470422 0x39c351869d115e 0x12c40258c650182)) (q (w 0x363a22fc8c108ea 0x117e23a845f0562 0xacc18483630b55 0x1a8c34e8b89115e) (w 0x12c63280c101ce 0xa6c45284750962 0x103424b88c108be 0x2b43f7445f88ea))) (q (q (w 0xb0c4d8807f040a 0x1d9426f82fd0432 0x10c400482b10c02 0x1adc35188b7084e) (w 0x12c060869d0db6 0x16aa2c7cc650962 0x18043b284df05fa 0x22dc2c780090562)) (q (w 0x1a8c22f826b128e 0x125c06080e71a2a 0x13c427984f9081a 0x11d4258804b18ca) (w 0x100c2b5440d9182 0x304073845f8d2e 0x319420684950926 0x230423a84b10096)))) (q (q (q (w 0x103611586790156 0x34542138403108d 0x124c589856b01ce 0x12c20684fb092a) (w 0x319423a88c10962 0x7d444f440d8156 0x9c109820f0536 0x32c11585a90042)) (q (w 0xbac6aa44df881a 0x20cc63b83291b06 0x84c140820f16c6 0x163e2d48021004e) (w 0x109c2178d870add 0x163c149829d1b66 0x84c10784b103ea 0x16a40008021004e))) (q (q (w 0x13cc1158c6508ea 0x9ac20680cb09f2 0x2ac27d84f109be 0x252442440ab8cf2) (w 0x2a02065cb631066 0xbfa055c0ab081a 0xbac167426b863a 0x10361838e0c863b)) (q (w 0x83a26fc047151d 0x137c25a80490086 0xda414c819889bf 0x76c1608e4306ce) (w 0x17cc2b18dec8b1f 0x30bc66084090f9e 0xddc6098495092e 0x102c2f945a98536)))))) (q (q (q (q (q (w 0x37b420782fa8b57 0x19e601a8d0085f7 0x137417d46b78b1a 0x16ac1f642fb86ee) (w 0x102c3e745ab94be 0xb041b685670be6 0x16ac68a84df03b6 0x16a414d83771826)) (q (w 0x137a35dc52b08ea 0x159468a836d0582 0x304c35d8493128e 0x11d42d4829b06ee) (w 0x1aee43785988b53 0x15ea384c68d1131 0x1a1c420474b8a3a 0x1c2442647ef8d12))) (q (q (w 0x136465547098fde 0x33e08e80ce8fdf 0x1c9c423c52f1369 0x125424b8c2f0812) (w 0x11d41588d8f1bf6 0x1d8438f853a8e4f 0x18042c784e30e3f 0x391c0ed8e490392)) (q (w 0x1a743518d151b1e 0x1c9c06f86990dae 0x319423a82b1045e 0x7d46ea458f9bf6) (w 0x363c464486f85ce 0x1d92464c4750562 0x16740e4860105fa 0x1c7a483c2b11362)))) (q (q (q (w 0x11d406f8d151192 0xd2431c82fe9503 0xac40ed82c111b2 0x36e4337859c951f) (w 0x2446ec4aad83ea 0x180417c8319042a 0xb0c048caad0392 0x5641f68403151e)) (q (w 0x2a0470185350a6e 0x11d41588d8f0336 0x1a6438686d71a2a 0x1a6c35c800d0da2) (w 0x1c7a540cc6501be 0x1c7e06f8d1508ea 0xb940fa866d1299 0x12bc048494d85ce))) (q (q (w 0x56454782c3129a 0x21e4202871f0336 0x2a0424984dd0a06 0x34543aa8d8f0b1e) (w 0x1b4434c870d0dae 0x37c34d86b9001a 0x8bc6fd80ab0e4e 0x8ac63284750562)) (q (w 0xb8410183668123 0xf142ea84b5120e 0x391c0ed82c11c92 0x1e0439b86a30b52) (w 0x3454297852b0a62 0x1c9c06f869d1b1e 0x11d4158822f1bf6 0x163e257886e8a07))))) (q (q (q (q (w 0x26c410185ef113d 0xbe417e85db0586 0x7243008765043a 0x65a10ec7810562) (w 0x73c2f982fd853a 0x36e42ce826d0bb2 0x140c2c7821d03ea 0x251c24984030816)) (q (w 0x14bc298852b1b3a 0x1a743c086d70122 0x1c9c06f8d150d32 0x37ec055822b18ca) (w 0x11d4158822f1b1e 0x198428e888e8123 0x87631e867f0c06 0x102c1f683770b75))) (q (q (w 0x2e244538d310cae 0x11d46c783111692 0x138c30045038eea 0x16ec005876e8b1f) (w 0x12d22d4c6010ca6 0x13ec27f81cb18e2 0x125424b8c2f058a 0xac41178d8f1bf6)) (q (w 0x98465941cb88ea 0x1fc00281ef1362 0x1a6435a82b103b6 0x1934161407f98ca) (w 0x724300863500fe 0x10cc057819b14de 0x320c2168429086a 0x34546c784fb09fe)))) (q (q (q (w 0x1a6436b869d0d46 0xac411781cb01be 0x1fe6fd8c6508ea 0x72c68a8dfb1191) (w 0x2be23a82b1045e 0xc341428e4f0e01 0x34c432b81970582 0x14ec201840b0ae2)) (q (w 0x1d841588c6507da 0x66c1f283a68337 0x1fc2498503015e 0x1a743958b570dae) (w 0x37c68a86990d46 0x2ac1158c650396 0x8bc6c78dfb0122 0xbea03fc4750562))) (q (q (w 0x171c3a940918536 0x1ca437540af8cd6 0x1246a88bd28337 0x421684b50086) (w 0x140e00089b50397 0xa42eacc651369 0x15f4554865c8bb3 0x20cc31e86870536)) (q (w 0x17be310882b106e 0x13c429481ab1c42 0x1024617882f1056 0x1ad623a8495092e) (w 0x1ad435cc7ef1041 0x14a4632882b0f6e 0x1ad623a849509e2 0x29bc44f829b06ed))))))) (q (q (q (q (q (q (w 0x2de238fc42d0866 0x2b2238fc71f19be 0x22745c44727823a 0x94109828f0536) (w 0xfb43bf86a70056 0x2cac29b85030e76 0x1c7c1a28def0e4e 0x1d4e48488428e3f)) (q (w 0x1d4c3e687ef1099 0x226448488408ea7 0x10b42198a6f0ea6 0x14a4632820916f2) (w 0xae46f087268ea7 0xf1416f84b48ecb 0x1a9c0158025041e 0x11d400487650c02))) (q (q (w 0x94107476f8a6e 0x1fbe62d86a70056 0x1f2444a89811091 0x84c140829310df) (w 0x1a9c6a2802b004a 0x243b787650c72 0x1cbc3f781ef03ea 0x140c39d86ff07da)) (q (w 0x227629b8c6508ea 0x1d0c4c082eb04e5 0xabc0d5868d0656 0x1f146c78891108a) (w 0x189438f8753113a 0x10242788c2f0d6a 0x319423a8495092e 0x9d45354273817e)))) (q (q (q (w 0xbac1ab894f0712 0x334c425868b1296 0x10cc25a81111162 0x22d45bc842d0852) (w 0x1ad644b81ab1152 0x22a441a87cb1c42 0x30bc278840904e6 0x319423a8495092e)) (q (w 0xa6c6058ce084e7 0xa46ea471f98ca 0x21340e18ca28ea7 0x1c243e688051132) (w 0x70c5348388913b 0x2f4a464c0bf05d6 0x252e0f98907808e 0x47c0f989070969))) (q (q (w 0x17ba483c6e50d36 0x14a43db81ab0a3a 0x37bc41645ef9056 0x1fc11580ab0bde) (w 0x260614d85f28bdf 0x1cb4535c1f50789 0x1bb4390894b0fde 0xf9c1f58831074e)) (q (w 0x20c62d88e1887d7 0x2a060148c6507d5 0x17142fe89bd0d01 0x2a3e0fa8a6f0b36) (w 0x2a04554cd370969 0x1fc0558c6508ea 0x29ac25a4a818052 0x1ccc003811d18b6))))) (q (q (q (q (w 0x14ec3ab875b120e 0x2ac63284751502 0x1a5a540c02900fe 0x10b40e584b50182) (w 0xa454081cb87ca 0x1fc1398c6508ea 0x242540c22b0156 0x13c46bd80919826)) (q (w 0x2a0423a8c650926 0x1f5a2f7c5ef0156 0xa469b83450e4e 0xa3c37c47d798ca) (w 0x175c67087771816 0x7cc0f785a30e3e 0xb941748279056e 0xda2540c34518ca))) (q (q (w 0x89456a86dd0332 0x221c00586010c72 0xa3c14c82df1b1e 0x9c605820f0506) (w 0x47c38f8d370042 0xd143938def1502 0x9cc63284750a6e 0x1d5c1f5853a8e3f)) (q (w 0x369a443c475120e 0x7d41e08c5b07d6 0xe9a540c4af1142 0x1d5c395853b07ce) (w 0x30408f89070d4e 0x319423a8a81096a 0x9cc014871f0bde 0x2a0611580ab00fe)))) (q (q (q (w 0x10b42198a6f1141 0x1fc38f85ef1502 0x22c2540c22b0156 0x17bc54084930122) (w 0x1fc63284750e3e 0x221a048c22b0156 0xcdc41645ef98ca 0x227441b421d843a)) (q (w 0x1c9c19e821c8e3f 0x1c2401485290bde 0x22aa2f7c0d90e3e 0xf0462d800d07d6) (w 0xa463285ef03ea 0xa463284751552 0xa463284750396 0xd4605f83508397))) (q (q (w 0x23f211ac0bf0469 0x2fc19245ef817e 0x221e05f89f2864b 0xc8218fc0bf063d) (w 0x2fc3ee4321817e 0x227605f8a2e8fbb 0x1f9a009c0bf0025 0x2fc12747e7817e)) (q (w 0x22ae05f8974849f 0x6a00bc0bf002d 0x2fc57e401b817e 0x25d605f8a6891fb) (w 0x309a4f9c0bf1705 0x2fc4e74a2f817e 0x29a605f8d1e939f 0x612540c0bf1a35)))))) (q (q (q (q (q (w 0x2fc64f4185817e 0x21140d58bec817f 0x2ab63fb87c51122 0x2d0414282391669) (w 0x252c11882b70dce 0x1cbc3a9822f09be 0x2b260148475120e 0x2457ec7350789)) (q (w 0x2b24595c0070eca 0x319423a882d155a 0x2cd6257853701b2 0x8c415b86e71405) (w 0x2d7e397822f1296 0xa423a89070ea6 0x31745018a549707 0x1d9433783490016))) (q (q (w 0x20bc4108b830e4e 0x295629b84751056 0x280c39d85b70bd9 0xd24004800b0dfa) (w 0x1c9c3b281ef0cde 0x29545568b8318b6 0x3646328475166a 0x9cc0e585370a6a)) (q (w 0x8741ab875e94ab 0x36438f87090a52 0x24408a80ab04e6 0xd3210ec07f0c8e) (w 0xadc010871d0e1e 0x338420784050ec2 0x2de429d82e905ce 0x316c536842d095e)))) (q (q (q (w 0x32c10e81f5151e 0x124c27884dd0412 0x1c2438f81cb0c7a 0x2442948c6508ea) (w 0x1fc323827301b2 0x1eda065c1150156 0x13c40e5c82b0d72 0x1c541358702843b)) (q (w 0x180436981c90192 0x17ac149866b015e 0x7bc17082df10de 0x9c605820f0502) (w 0x34dc20784050042 0x12d410e8aad1bda 0x364048852918ca 0x14d408a807f04e6))) (q (q (w 0x124c05580cb0a6e 0x2c62064c4750c8e 0x1cd438081cd0c72 0xf145a082930e5e) (w 0x375210ec0011816 0x87610e890716be 0x9ae605828110dd 0x1b9c5a082390df9)) (q (w 0x137c4a58231056e 0x241c6ea872f045e 0x14dc632821d04d6 0x32425784750196) (w 0x9cc06c8091155a 0x454055807f0c8e 0x11d406585371656 0x13c40e580ab0192))))) (q (q (q (q (w 0x1fc29484750926 0x2ac3238091022a 0xa452a8aa88193 0x9cc63284750192) (w 0x191c048811500fe 0x2dd467040c98156 0x7d462d8a6d0197 0x2ac13980c90397)) (q (w 0x191c08a8c6500fe 0x1fc0148ce08193 0x2b2210ec11518ca 0x87408f84b51706) (w 0x14bc632807f08ea 0x1f7210ec0ab0192 0x22b442282eb0352 0x45410e87f70f8a))) (q (q (w 0x87605580c90a62 0x1c74135cb530c01 0xf143978737039a 0x316c39384b503de) (w 0x874003811d018a 0x14bc03f8475105a 0x87605580c90a62 0x319462d8a6d19c1)) (q (w 0x19ae0fa807f022a 0x22ca10ec21d0052 0x191c4af8d3f1212 0x316c5ba80e88d73) (w 0x336435c882c8da7 0x1af436986b983ea 0x82439d86fb0efe 0x124c278856309f2)))) (q (q (q (w 0x319403f8475043a 0x14c42978647022a 0x87605580c90a56 0x251c3bf86b90fdd) (w 0x13e4104873b0a06 0x125424b84f10ac6 0x319403f8475043a 0x14ac298852f0c8e)) (q (w 0x3382104c0ab0192 0x1ae6014821d98ca 0x100c2b883630461 0x7cc28184b505d2) (w 0x241c39786b9023e 0x454632807f08ea 0x824055852b0a5e 0x1c3e01484910192))) (q (q (w 0x1da40e687670c01 0x31439384b5067e 0x11d43878007023a 0x14ac298852f0c8e) (w 0x1c3e10480ab0192 0xdac38fc2db0c01 0x1d7e6278b890c76 0x1b140048d7f0da6)) (q (w 0x159427c89470e76 0x1fc23a870f0926 0x14ac297811518ca 0x32429882091136) (w 0x1fba387c0ab0c8e 0x140c0048d7f0ebe 0x159427c89470e76 0x226c3878495092e))))))))) (q (q (q (q (q (q (q (q (w 0x191c632807f08ea 0x2ac29585310a5e 0x32a004c0c90412 0x13e44d340cb98ca) (w 0x29b40658495092e 0x32400481f518b6 0x454632807f08ea 0x31413587268013)) (q (w 0xa43f786a703de 0x2c28180c98e3a 0x14c429783ed1b3a 0xc0425a40cb8a56) (w 0x17d41178d370192 0x11d44508c6b0bf2 0x14bc0048c6500fe 0x82601480ab0a62))) (q (q (w 0x32a135cb131151 0x1fc05584750412 0x24248826b18ca 0x1b0437481e08197) (w 0xc0612181e08413 0x11d40658ce31141 0x10c5e940cb8012 0x33ac11884b50092)) (q (w 0xfac25a46c189be 0x2ac23a811f0a06 0x8321f5cc6500fe 0xbd432a46e98602) (w 0x18040e4871d069a 0x3442387cb7909c6 0x14d44c789b9048e 0x316c39381ef0e1e)))) (q (q (q (w 0x10b41f58ce1018a 0x2ac23a8d37096a 0x32c08a8c6500fe 0x124458980290922) (w 0x3221f5c0091142 0x1b940e687330d82 0x14ec3ab875b0ec2 0x48c3c240c98052)) (q (w 0x3654603814d039b 0x225c47c82eb09b2 0x26e441a87cb1096 0xf941f3840b0192) (w 0x1fc055847507d6 0x364004811518ca 0xc7a064c4910196 0x70c464838d04ee))) (q (q (w 0x228218fc68b05d6 0x13746328b7909fe 0x19cc1498d9e871b 0xadc16d8c0b1a8a) (w 0x1dfc3b2860119c2 0x1cec00581f303de 0x13fc64186c50da6 0x1fc23a8b570c62)) (q (w 0x2ac26e811518ca 0x13746328dec85b7 0xfae05584750926 0x94c04788ab017d) (w 0x5d4167815f006a 0x18a41948baf0e9a 0xfac200883505d6 0xb6c3e5884b11f2))))) (q (q (q (q (w 0x1fc0558115071a 0x13c406580d90012 0x2fe23a80c90926 0xe363e487fd1ad1) (w 0x72436a8b850e05 0x17ac324864f0c02 0xe3441643eb8526 0xb7c170884307d6)) (q (w 0x302c5ba828103de 0x454632807f1a6e 0x10cc24984dd0196 0x44421480c90a6e) (w 0x2ac05f842d096a 0x1ad43e5438d88ea 0xf9429b838d106a 0x454632807f017e))) (q (q (w 0x137427880cb0012 0x2ac23a80c90926 0x32631a8b18817f 0x363c42282af17f1) (w 0x11d405f87c5105e 0x72a05fc07f022a 0x2fc08a8c6500fe 0x6a40d887c0817f)) (q (w 0x72e18f86808197 0x2bca18fca030be1 0x584572892308d6 0x10b425a8111030a) (w 0x14a46328b79084a 0x2ac61788450fb2 0x3f442084ff09e2 0x13ec4b6807f1042)))) (q (q (q (w 0x212c05f8475092a 0xe3608a87b90012 0x1fbc39881f50edd 0x2d5c641873b07d7) (w 0x140c1c685370c62 0x125424b8c2f09fe 0x2ac23a88451096 0x2fc0048c6500fe)) (q (w 0x84c1408384871b 0x2494015832906ae 0x5240a6805d1402 0x3f40da82eb092e) (w 0x10b425a8111023a 0x319403f850316f2 0x13fc0558c2f092e 0xe3423a84951ae2))) (q (q (w 0x1a2c4e74649817e 0x14a43248891115a 0x18a45d78d710156 0x192605f838d05d6) (w 0x6f42be83df0af5 0x19243e087cd0d16 0xe340558529022a 0x11d424a84f11ae2)) (q (w 0x4c3dd4649817e 0x1b063458ca68d6b 0x20ac3db896b106e 0x35c424a84f10c92) (w 0x14a408a807f08ea 0x19261c680bf0156 0x7d466c8d3f16c5 0x1cec3f783890efe)))))) (q (q (q (q (q (w 0x13e44a383290a06 0xd5c24a84970ac6 0xbac297852b0352 0x20d43e588b504e6) (w 0x2ac23a86491152 0x2408a8c6500fe 0xfaa324c38d017e 0x2d5c641873b0a06)) (q (w 0x14d4632807f08ea 0x13fc31880ab0a6e 0xabc5fc882e87d7 0x125c1f587c51b1e) (w 0x1fc08a847511d2 0x9cc324838d017e 0x45405f86490a62 0x1ae205fc07f0156))) (q (q (w 0x9ce39382e903e6 0x195a1c6c52b108d 0x100c205857106c2 0xa469b8273071a) (w 0x11d427d8ce304d6 0x454632807f0156 0x832139c0bf0012 0x82407441f183e2)) (q (w 0x2de2104c00709be 0x14ea1c6c4b5085a 0x1bf43ad800b0b1e 0x31462d81ef044a) (w 0x12d4216820919c2 0x2de2104cc651a6e 0xc4c45386570816 0x19ac5a482730412)))) (q (q (q (w 0xa469b84b5085a 0x454632807f0926 0x8260558475017e 0x1fc23a8d370719) (w 0x2ac26e827318ca 0x1bf21c6c20909fe 0x137e185864d1bbe 0x18d40cc86df1711)) (q (w 0xb8426f85a906d2 0x10b425a82df85be 0xa6414d81f515d2 0x302c5ba8283051e) (w 0x11d410484ff071a 0x2fc08a8c650156 0x82605f8cdf04e6 0x19cc24985a305b5))) (q (q (w 0x18c41a287d71bde 0x2ac23a82090a6e 0xdb2104c0bf00fe 0xd0c38042738332) (w 0x1fc2818a0085b7 0x2de421684b5023a 0x35c4617849707d6 0x3194104849509fe)) (q (w 0xb7a1c6c4750156 0x83c141828f0532 0xe3401580250426 0x10cc25a8a6f19a6) (w 0xfac5bc842d0852 0x13fc6b88c2f092e 0x82405f8475092a 0xb7e08a8c650156))))) (q (q (q (q (w 0xcf41ad86731159 0x8d43b5809b1922 0x57416b81e503d2 0x3f40db817102be) (w 0x2c1c1578629060e 0x1f144178d8f1122 0xb7c3fb85a70b46 0x82424a8d7109e2)) (q (w 0x14a408a807f08ea 0x228204dc0090156 0x125424980290cd6 0x82604d800908ea) (w 0x1fba16fc1f51141 0xb7c36984970a06 0x82427c89470d8a 0x22a4048852f0a56))) (q (q (w 0x11d400480bf0136 0x454632807f0156 0x1fe02182108013 0x2de2048c6a11611) (w 0x6c3c2409b9a22 0x11ac2328aec8157 0x45626c874a817f 0x4c00d80170f19)) (q (w 0x2411587b48413 0xe360d1884885bf 0x22521f5c1a315b5 0x1a2c0e544df8d16) (w 0x72e3e8881312ea 0x3454117c2b1045d 0x70c51c81ca8a07 0x72e00484751026)))) (q (q (q (w 0x163e1c981cf1369 0x17ac5a382631615 0xe4c4da87951032 0x18d404845a98052) (w 0x65c14687008c93 0x364c2d586db061a 0x34c468a869d0d46 0x19362c782b1045e)) (q (w 0x16a62c785670b51 0x6c335c0170d69 0x14ac2d4881a8d6b 0xafc47d81cb0a5e) (w 0x125424980290a52 0x19320e5c4750012 0xa4632852f0a56 0x11d424a80df0926))) (q (q (w 0x206434b45a98012 0xd5c183838b0502 0xac41178d311b26 0x206c2d488130d16) (w 0x72c40380df036a 0x207424a84930052 0x31940048475103e 0x33ea0e5c2df0266)) (q (w 0x1f822d4c1d503a2 0x34c46c9464d8746 0x1b9600488088da7 0xf9c29d41cb8396) (w 0x1a5e34b870f87ca 0x1c76009801b0ef5 0x17aa399c8fb05b1 0x206c6ce8a5f0816))))))) (q (q (q (q (q (q (w 0x37c117869d0d4e 0x3640148733100e 0x1a042e284950926 0x11d43e881a906ae) (w 0x14a43448c650012 0x1cce0e582df0a56 0x1884198851d1205 0x1ccc00488130e97)) (q (w 0x1b94004881f0396 0x1b962c88c4e8397 0x24ba399c35b0469 0x11d4281474d8c06) (w 0x1a7408f8b408a07 0x1d6e1a1872706d6 0x1b4a3afcc2d0e01 0xc4411780df0562))) (q (q (w 0x1d6c5a4875e8da7 0x14ac29785d88eb7 0x1d96040803e8ebf 0x36741618d3118d9) (w 0x195c32a840b0bf2 0x1d9e40e88070622 0x238a3b4c3110cad 0x1dbe635865706c2)) (q (w 0x195c1b08d3711c5 0x100c2058c6b0ae2 0x2c94004881d0ebe 0x23a423a84930052) (w 0x102c3b747d78396 0x1f5a3b7c4750926 0x17e416147d7857e 0xd0c19f87628fbb)))) (q (q (q (w 0x12d425382e70ea6 0xa43eb87668ea7 0x11d42498b2511d2 0x1d4a3b1c0090396) (w 0x1d4e15880df08ea 0x37523b3c1950f5d 0x2d246ed8b871186 0x1f5e23a84b51a86)) (q (w 0xafc3f0c42d1551 0x23a423a84930052 0x1a841a182e88fdf 0x3a467086bd009a) (w 0x164c38181c89033 0x1c9c62d86010686 0x34dc25a8819018a 0x20665bc84e31a86))) (q (q (w 0x1d8c0e58b490fde 0x124c01482bf18ca 0x207409988e908ea 0x1d6a3f7c00905be) (w 0x14ec3b787590eba 0xf9c1f280291a6e 0x20743adc4750926 0x243f782bf18ca)) (q (w 0x1dbe47487630396 0x11d424980290fc1 0x2af46ea47e191d2 0x5041b082e9009a) (w 0x138c4538d430fae 0x1f8440c47d796f2 0x5c05547ef8266 0x1b4c24a40ab8026))))) (q (q (q (q (w 0x46c3eb46d388ea 0x1edc3f080dd13b6 0x11d424a84930052 0x2436987ef0396) (w 0x124c0148c650ec6 0x1dbc5a48475092a 0x1da43ad476f8396 0x31943b1876f0816)) (q (w 0x11d40e58493092a 0x364c11c83668eb7 0x164c0ff47638586 0xb9417383430edf) (w 0xc3c38047d7895e 0x1d6c40e47e18612 0x394415475b8012 0x1f7432a47ef8f82))) (q (q (w 0xcfc31d86009033 0x31439384b50fae 0x31940748d37000e 0xba402686b8800f) (w 0x102c2f983630e4e 0x206c2c785670ebe 0x319415f8d37096a 0x14ac29782df0266)) (q (w 0x23a423a84930052 0x62a062c0090396 0x8d41ac868104fa 0xd8e1ad8c4081d3) (w 0x2440f82bb1025 0x20ca062c75b018a 0x2ea15dc7c901ca 0x140c003458f88ce)))) (q (q (q (w 0x1cec1f686bf0de2 0x14ac29784751b3a 0x8bc08887528c77 0xbb440387971a52) (w 0x364632835d08ea 0x100c2b88195031a 0x319432380090c76 0x11d424a84930052)) (q (w 0x31416f852f0266 0x4520e5c1cb0eb6 0x204c08ac687036e 0x3a61b180e88c77) (w 0x1d6c29481151055 0x3160e582df018a 0x1a5a08ac9fb1761 0x140c11780df0ec2))) (q (q (w 0xa463281cb018a 0x31623a84950926 0x3140e5c009103d 0xa461928290818b) (w 0x323a34bc9091011 0x8d404b877b06b6 0x57c0ae8797003e 0x206c3e88d5d000e)) (q (w 0xcdc33281710b82 0x1a5c312863d0266 0x207429480d9033e 0x13c4004847505be) (w 0x13e426e873b09f6 0x31944a386c50dee 0x1f2a003c52f018a 0x1ee235ccc65146a)))))) (q (q (q (q (q (w 0xb8a362cc65146a 0xcfc2ed83690dca 0x16c438185eb056e 0x24dc332828b052e) (w 0x1b1451a87c9066e 0x1ae431e86251212 0x158c27d84f108ea 0x1cec3bf89470aca)) (q (w 0x13e426e852f18ca 0x1b2c13f46b9818a 0xd6c04b82b7067e 0xa2c3cb87030b8a) (w 0xa5c2f582350502 0x206c0af89371aba 0x5c42d88d8d0fa2 0xcdc07e819f0cca))) (q (q (w 0x207434b86250c7a 0x31944a380070d72 0x13ec29784f10012 0x1e06285650ac6) (w 0x2de427f863b1039 0x31426e85290012 0x18ee16f800718ca 0x52c540807b0ef5)) (q (w 0x5740b084d90af2 0x243e88697830a 0x283408884f10a52 0x2407e8813085a) (w 0x1c062863b033e 0x13fc5bc400785be 0x10b406284dd09f6 0x1c403463b93ba)))) (q (q (q (w 0x25c05940078012 0xa4634382908d73 0x13ec362c0091025 0x56c06746cb818a) (w 0x125c015869d0e4e 0x8bc1588503058e 0x251c0adc6d508ea 0x14bc27c8c651b3a)) (q (w 0x1b5600380c509ba 0x214372c15f0469 0x1bc6192817502e2 0x10243b08d15092d) (w 0x14ee26e8b790a76 0x21e43aa815b0ea1 0x11d411784dd0a76 0x1b2c36a8c6502b7))) (q (q (w 0x77a29dc007018a 0x136459b46cb8dc6 0x214406f8d928dab 0x17ac2f8864f047a) (w 0x15f4340844f0b8a 0x1a2c0de83570f92 0x8bc27880090f72 0x1d4663282b108ea)) (q (w 0x13c400486c11011 0x319431d8751036e 0x14ec29480c5000e 0xddc14b8d928d83) (w 0x18ec3e447518622 0x10b425a811d0ea2 0x13fc26e8b790d82 0x8bc1588c65018a))))) (q (q (q (q (w 0x1c29d856108ea 0x8e405647538012 0x36c46c987558482 0x1aac03787510ea6) (w 0x47406c80e70d32 0xc4425a88510586 0x1b042168429086a 0x2427f863b16f2)) (q (w 0x14ec2b080c509ba 0x31941588475045e 0x1dbc3004435800e 0x31421a815a8c77) (w 0x1c632853b0ac2 0x102424b40078396 0x56e6c187b8818b 0x4cc23a859f0929))) (q (q (w 0x1104221867a886b 0x9d4050453b8402 0x1d4662f856a8d83 0x1254249802908bd) (w 0x206a22fcc6508ea 0x2fcc2e287538bda 0x240c2d882810c06 0x1a241988b150716)) (q (w 0x117c27884fb103a 0x47408f83570352 0xb7c00488091182 0xac500445f800e) (w 0x1d7e49a84970eb7 0x124c0608029028d 0x12c63288e90ad6 0x51e46084750962)))) (q (q (q (w 0x1dec51d855d002d 0xd6c3cb8081012e 0x5740b082351aba 0x16fc6c6881b02be) (w 0x3f4332817102ea 0x201c0cf8625066e 0x13ec40e863d0fa2 0x2304088814709e2)) (q (w 0x2416f845f000e 0x1e5c0ca88ae828f 0x3640738d290d3a 0x4743af82ed033e) (w 0xafc088835d0012 0x11d425888c10096 0x3194003845f028e 0x16fc572414785be))) (q (q (w 0x6160ae818488bf 0x1a5a3afc63309c9 0x67c3e880fd0a9e 0x230408880091026) (w 0x24403843509e2 0x10d6003814705be 0x1d6a34bc3630521 0xb141648497056a)) (q (w 0x2b4139475b88ea 0x364c03782410472 0xb0c64184270862 0x1ab436c82b10da6) (w 0x304073869b0d3a 0x1c02120c3110eb6 0x1b12139cd930612 0x147434b4431828e)))))))) (q (q (q (q (w 0x5d428d80168d2f 0x8d4455824d0142 0xc840af81610716 0xd8c0c386810896) (w 0x1a2c2a78357129e 0x230408887d11012 0x6dc06c80070012 0xfa126c43105be)) (q (w 0x8fc6bc46ad8116 0x24d416284970056 0xac411788c1023a 0x1c0048475049a) (w 0x662126cc65086a 0x2412046c5815a 0x906025813318ca 0x2074343854f0d2d))) (q (q (w 0x44400482410fa2 0x10c423a84b1033e 0x10d4003824d1182 0x1c72003c2df028e) (w 0x1c0e54147802e 0x72e04b80b4800f 0xdaa120c5cb0be1 0x167a126c3430516)) (q (w 0x18945ef443189f6 0x1dec15e8431103a 0x6a40a4807b00ea 0x8ac29888c10222) (w 0x364004880705be 0x2fac6038c028863 0x204c0e184d9029a 0x201c16f80d90862)))) (q (q (q (w 0x1d45fd44318012 0x6d40a488d100f6 0x2074088862501fa 0xb7c2988d711182) (w 0x79404744358012 0x3f419482cf02ea 0x13c457986d508d6 0x13645f58475092a)) (q (w 0x2fa22cfc2df0386 0x167c29488c10222 0x204c0e184d917d6 0x201c16f8431086a) (w 0x9940ff44318012 0x202449d8430886b 0x10c6003800905be 0xb9c336834b0c75))) (q (q (w 0xcf40c5459f85ca 0x61609181848c77 0x175c249829705f5 0x1be43c08b57074a) (w 0x1bbc37b86ff0d36 0x9a415b804d03fe 0x9e417282e90b2a 0x14c44058475096a)) (w 0xd1439385370a6a 0x17dc009000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035677211269466238532514847277060),(3,69276346802261),(4,5839167529),(5,26643054691),(6,1805979735667294212),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(22,66498889919009148279898245),(23,73752444949314405293146245),(29,7342691439533838475398),(40,6494006103054195196039),(41,999917878961578119),(42,77380661263193894158614688),(44,999908531435151495),(63,216195324652478471),(72,32038895677780574549164076),(77,2150173131189928839054456693186604),(85,1135026966690889852),(87,122106193763040056035655730),(91,62870636553997930703454343),(95,1144038015041675390),(97,508942496182009897),(98,418881500093194260),(100,68726054076475),(101,106113677393944),(103,3210102791484442050579),(104,7969822190145161552008),(105,534850247008244319655849689222),(116,77380661294707545201705110),(118,25389877416323669033009156),(124,119989023840511190087385094),(138,9408830384972439847024),(144,10256777048638680662034),(163,119860593524776),(173,5608377720134768689176),(190,563003284902903825),(191,2150158270771006118245676999884844),(192,508950742586228783),(194,67103500285675462232014995),(205,2662693),(227,117112082473108),(228,27381252195),(229,7674633752568625463432),(230,9297848146914723266684),(231,508960089911697440),(233,1368198),(239,1315075283132653572),(240,1315079681447600132),(245,98967590576260),(248,463897153052680228),(251,6912925703),(255,10847144907794660253702),(256,117661570228358),(260,119860593524838),(261,138554371711148),(267,9445881522748867125436),(269,9261364524271848161428),(270,1918569481602930360324),(272,140204712665261),(274,1806001728584532012),(275,1135012671898681519),(277,5839167513),(279,47834259169287),(280,12027736546106338050089),(282,102266259734690),(288,508963388110798895),(294,62126769430560),(295,633901773675207329297907171490),(298,69826371084375),(307,3355828239),(309,16912310364),(313,549913918553980689158358679960523934679046),(316,69826370846742),(318,1958031),(322,14610298719827592028177),(328,9408979012007419560098),(330,152464114477142015958780054190553332850734),(338,68726725247027),(342,508950742452011053),(349,810731503327289365),(358,76473265944736015861588117),(359,846777897163456660),(364,633901771793477300343650123924),(365,14905446628856175214636),(367,10201260117),(381,3911137633425485733910),(382,87046828264671275875835928),(384,1315111018065862660),(386,1022421581635739802),(395,20936679731121633869434561674052943876),(398,7121289988698641997972),(399,119687825601463185150787625),(400,106115557081250),(402,139100905914530),(406,1148557008301613246),(410,9445872477612233072813),(424,1148524020670759074),(426,69825297276990),(433,9445881505701805949078),(440,1099008066618826916),(442,9999654948),(443,62128782958640),(445,9445746397715535364256),(446,436884902143926289),(448,77681453772958617790742664),(449,20771479616327491572077834781940203566),(451,2150158270771006118243477641109550),(454,10805444672),(455,42540427918928269018173453686568640606),(456,80273342496835),(460,14765711573),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(467,178125984538628),(481,1468220762757849094),(482,1468229558850871302),(486,8191327264457945718919),(487,16040706222),(501,10805051408),(502,15053020595190753755202),(504,923326993851793540),(505,56631426015279),(506,932334193106534532),(508,508942496181723153),(509,986377388634980484),(510,65289853400911829846261893),(511,119860593524899),(518,103914922221588),(525,9002984002601856114836),(536,477429394961858612),(538,10847144917140509089798),(559,9335119974269313351744),(575,14757800630218742456338),(591,990910679573102740),(595,4161183766),(606,999917878962077846),(609,140202229817479),(623,1157565304919687264),(624,9335178535360133824705),(630,9445746396066468855963),(641,15089828512195668254741),(669,77380661420849020188287110),(670,15053110669932885622862),(687,14647106643978392584196),(697,2150098843603384418182525842767876),(706,14295441555),(709,1153060609204068533),(711,7637744768020833747080),(719,5963342888958583392888911539912710),(724,101167217795220),(725,8275502924778873322417430557376560),(726,292768064666509353),(727,212945636320730506980732485636),(733,1639371844329504812),(734,1639378441399271468),(737,138554371571884),(746,3911115110478942609412),(747,13503521126143398363182),(748,3911115110478942609429),(749,13503584176538181550126),(751,17047609518),(752,123709488226454),(759,106115691282594),(771,1022438075987951764),(797,999887088273965119),(804,309522188201296226113074610220),(806,73752813663472760914485308),(815,37936372719621),(817,1153060608667254972),(819,382838957635182617),(821,8043708269822869651508),(828,12080947341),(832,1153061708313116862),(833,131401304367238),(844,1751936540138848260),(845,1769950938648330244),(846,1787965337157812228),(847,414377898519330836),(848,1751958533056086060),(849,1823994134176776196),(850,3318039),(851,1842008532686258180),(852,959366236499771539),(854,7564047865917767483525),(855,144295842390971137499199861702962712723460),(856,3318025),(857,3350793),(858,981897982156111924),(859,9003074081740289376397),(860,6494042131851214160008),(861,18279035132505849540092631231546671108),(863,3252501),(864,927838839682228358),(865,3318037),(866,5841571674519511303465231395684360),(868,9408979023552627589310),(869,1747420847360221188),(870,3350807),(874,8302034753243592204433),(879,3318049),(880,3350817),(882,95669055668379),(883,3252517),(884,88255606456289570089910276),(886,3350821),(888,76472675441733133845823633),(889,3285287),(892,1769972931565568044),(893,14352044320389790793794),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(900,1157564200911634496),(901,14295908505),(903,1576329145255452749),(905,105561505751093),(906,3350845),(907,9445881522747592081561),(911,549493036112404519),(913,1012666085185398941849200246788),(914,3252549),(915,5838979091),(916,3318085),(918,3187015),(920,3252551),(921,1148522920823586978),(922,3318087),(924,14794766178158820032578),(925,14942340130748496445506),(926,14610298737421724516418),(927,990910129817288885),(928,123709823819986),(929,9335178524913699397813),(933,140204712927425),(934,1112492474403037332),(936,11953927060610865471492),(937,60480387678248),(938,2951681734118866010120),(942,3318111),(943,4612109407376003186714),(945,1338799984786681399450123550998534),(946,7231862348606625349765),(947,9371594577066536214561),(948,563009333223759925),(949,80273342496875),(952,3285357),(953,200665972908036),(957,80273342496808),(958,954843394345042004),(961,864771401797632064),(962,1134987379439861884),(963,1143994578694602878),(964,80273342496880),(965,963850593599782998),(966,80273342496870),(967,684627416702812184),(969,15053034108739421585474),(970,37783101318059662709923844),(974,1008926177124515936),(980,563012081197621296),(984,9335065928322052685958),(989,810728206269186100),(995,563012080190865453),(999,37480722203628425615786028),(1001,563012080190726176),(1005,9445746396616225054880),(1006,67623992074276),(1008,14905446628856040955950),(1009,1013428677710069908),(1011,77380587377136758049489041),(1013,2515281262251981731508037960171586),(1015,8264952076524132671509),(1017,4685909894469454929945),(1018,120960574963860),(1020,7969952796733042827324),(1021,4685909891720273322016),(1023,436884902009765913),(1025,9445872513900345131213),(1030,68725181653069),(1036,563000534983155748),(1042,2150098844208105591415719610859524),(1048,1099002567046570021),(1053,2150098844208105591415721020260358),(1064,4026966036),(1066,959350843269759016),(1068,98964570234932),(1070,508966136889974829),(1071,572025878461669447),(1072,508929300297359377),(1073,604171565363247440830805516309),(1075,262468981064678267941168398340),(1077,67627347927078),(1091,103915996954786),(1097,572019281996005414),(1102,9445602263833815302289),(1107,68725584339004),(1109,869296994543485073),(1115,463924093772251215),(1116,1139548160517644476),(1117,382835107532316694),(1118,101167217877125),(1119,69827377741886),(1120,51682885672982),(1122,779213455983067284),(1123,9076770979995400183955),(1124,5192928275964061815782284467576980),(1125,108313439240333),(1126,46733271146521),(1127,73751596286481079238598804),(1128,1098984424098644121),(1129,9408812373322977894598),(1130,56629546762262),(1131,563017030140862524),(1132,21103644531929143014340069997037010948),(1133,936832844864536709),(1134,47830903496724),(1135,572024230469492798),(1136,1153061708313116883),(1137,8254898198),(1138,51682885394454),(1139,9445881522748330311893),(1140,50583374045204),(1141,9408839395470833500310),(1142,1148536666665402521),(1143,846776246486589580),(1144,954847243776589908),(1145,9445872506202152796324),(1146,9002984002601855647877),(1147,972894631594729605),(1150,8043699247229109936261),(1151,7969862735735947444360),(1152,977380085454241844),(1153,9408979022452780179644),(1154,12950091770787864870978),(1156,1148557007965921461),(1157,51682885673030),(1158,77077323035185857238147232),(1159,1148541614803321025),(1160,37480611406061045989883948),(1161,119307280056404),(1162,119307280056406),(1163,7932847631706153353351),(1164,977386682524008512),(1165,69826371108947),(1166,69824827482127),(1167,833265441161150488),(1168,9003002018649834406093),(1171,9445881522748867313852),(1172,123709487784071),(1173,137997232881729),(1174,9408979022453115945148),(1176,25994340200031293565616132),(1177,990910679573176468),(1178,3557064724),(1179,5132068673494926788620288161873952),(1180,1148536666665304214),(1181,833250047998459944),(1182,9371635122109512581172),(1183,689132664120836148),(1184,262470492037476332793191841836),(1185,1098981675520925843),(1186,968383332164452484),(1187,123314344747336099095494722),(1188,9445872513898734166197),(1190,123315119501573945978855446),(1191,1148541612990840974),(1192,1153060609606779061),(1193,9445881522749001416894),(1194,972861642219094152),(1195,84122639433780),(1196,1139529467276443796),(1197,1022418282630906004),(1198,1153060607593439420),(1200,1108004270019068039),(1201,1139548704635600920),(1202,1153061709319676085),(1203,9003002016999425859732),(1204,9297843613625530097688),(1207,1013428677844189334),(1208,69825498669118),(1209,9002984003701568602245),(1211,9445881507353825247385),(1212,8302034753247350726816),(1213,1153060609606820021),(1214,572010484829003798),(1215,84122774044758),(1216,508966136890007593),(1217,1427699359885410348),(1218,118761551667348),(1219,118761551708308),(1220,7932820611758193541265),(1221,572019279445434400),(1222,88515048603696),(1223,69827377725500),(1224,69823350849574),(1225,972878685320454277),(1226,4026966052),(1227,628941247698974383220416757902),(1228,45633759518740),(1229,1139529467276443853),(1230,2271904730338006202848682145497134),(1231,1148541614803132566),(1232,9445881522749001547998),(1233,1787965337627713540),(1234,17614360195767043513140630773060124676),(1236,572010484829143110),(1237,69823350833184),(1238,1126021967399051474),(1239,16980336855),(1240,4161183782),(1241,122602056810528),(1243,69825297096763),(1244,69827377856604),(1245,69823350874150),(1246,12818202662),(1247,9445602264933595480217),(1248,436884902144081945),(1249,4612122903329531928601),(1250,562985691106377760),(1251,37783101264002721608179737),(1252,1148555905367113890),(1253,572010484829044761),(1254,563017031214440493),(1255,9445881505703014105250),(1256,508960090515308561),(1257,562996687028002841),(1258,9445602264933595480209),(1259,999903583431557270),(1260,184665178586136593),(1261,47834259308569),(1263,4612122914324849532953),(1264,88520819679252),(1265,563017029805252677),(1266,277331515939624790701357154348),(1267,990895284665188492),(1268,46732801245209),(1269,414377898519330841),(1270,58035080732369272485249049),(1271,60480052248614),(1272,563009333223923732),(1273,8043748802220791185540),(1274,68725651431484),(1275,563000536661000252),(1276,77380587498732848476881044),(1277,140202498285778),(1278,139102651064468),(1279,8117414157133011886213),(1281,14610330271413866733609),(1282,999903581619536019),(1283,563003286044188704),(1284,7895855029175781105673),(1285,17593863831559),(1287,9445881522749001547966),(1288,963876433934598160),(1289,3557081110),(1290,5570347030),(1291,47833453740054),(1292,47833453740057),(1293,508942496047636512),(1294,238708374114467845),(1295,990895282853150867),(1296,7674638263316085088398),(1297,563000534983155732),(1298,73753219726077949579468996),(1299,10133848102),(1300,120960776315013),(1301,508967236401504301),(1302,1144031959606616104),(1303,58337681405932864185581713),(1304,1139529467276443801),(1305,990912327162527892),(1307,972878684850667668),(1309,999903581149773966),(1310,563017031214342189),(1311,311992929939422362203222278210),(1312,9298023808193998979227),(1313,292766963879641105),(1314,563003285440167968),(1315,436899746759057425),(1316,508960090381361169),(1317,508960090381090833),(1318,828761849185075333),(1319,1010196855158174857030877593632),(1320,1013430876867526816),(1321,9408979023553500029150),(1323,60480052420678),(1324,495452589698629654),(1325,77379074744119415330734096),(1326,60480052543529),(1327,123314603042287727034376258),(1328,62129655373895),(1329,572024230469492830),(1330,8117414164280642797713),(1331,56628204609558),(1332,633901773896676362166604251298),(1333,12027628455864977121286),(1335,60480052314153),(1336,572019281995808809),(1337,604180027954741832651149353093),(1338,67627347927110),(1339,9445746396616225038496),(1340,9445872500154570481824),(1341,69827377872990),(1342,9445746394417134698656),(1343,184661330094096391),(1344,123709689569415),(1345,9261373529272213880982),(1346,1126004373065261234),(1347,1099002567047020653),(1348,116556756279380),(1349,9408852906269715513494),(1350,1143993478645424169),(1351,9445881505696973373481),(1352,936845490254913671),(1353,9408852906269715611798),(1354,572019282331623472),(1355,9408965512753543889007),(1356,9408965512753543241791),(1357,79169199677481),(1358,8117414159882596286597),(1359,684626311486185496),(1360,1071978770998018193),(1361,1134986279256465449),(1362,954842291477291049),(1363,2804215883863232159750),(1365,73752444949314401467441285),(1367,864770297587703849),(1368,69827377872958),(1369,972891881875767367),(1370,1126004373065261237),(1371,1130537662727880868),(1372,47833453633555),(1373,2324505948611653345288),(1375,7584178224),(1376,4094124070),(1377,968371786755506323),(1378,14429888659),(1379,56628137549862),(1381,4160954387),(1382,53332421550148),(1383,572010485097603104),(1384,140204712845505),(1385,47833453936665),(1386,37480611392548597437677612),(1387,8191210140627239051399),(1388,1004420927289540672),(1390,56631426072617),(1391,9003002018649834406069),(1392,1148536666665402575),(1393,508960090381475872),(1394,981897982156210240),(1395,8523227183),(1397,27490542338055),(1398,1144034165945630846),(1399,936845490254913669),(1400,9408979023552426025150),(1402,130299712094288),(1403,9445881489759759892640),(1404,69826572509251),(1405,7637744768020833730696),(1406,1824013929413140486),(1407,47830433693704),(1408,7584178256),(1409,572019282331623504),(1410,122060287959175),(1412,14314961665113761153068),(1413,37782916774043436552929324),(1414,436899746759057433),(1415,17614096554156082120664081284723015724),(1416,38085074315869460290191404),(1417,8389484636),(1419,120960709206197),(1421,972895730905170070),(1422,68725651243067),(1423,9408965508355497582782),(1424,508963389318750249),(1425,69827176046639),(1427,69825296998447),(1428,9408979022453853921468),(1430,14430150749),(1431,37480611406061045989908526),(1432,1153061705292939440),(1433,633902074024950215651345022992),(1436,277330608654923736974124138512),(1437,4132476041012858945552),(1438,1108007568553975958),(1439,572013782223036457),(1440,3288719382),(1441,27491079413798),(1442,423386199231766547),(1443,68725651152941),(1444,68725651284027),(1445,56631425687559),(1446,382828510462550021),(1447,463924644199129120),(1448,1135029716073300092),(1450,168797668150216573936684183442075429158916),(1451,1010197460063806521014512951362),(1452,8523702366),(1453,69825297104955),(1454,1639378441399410732),(1456,1157565308946219072),(1457,1157494381789184064),(1458,134702322122836),(1459,9003002018100078477460),(1460,105016044560416),(1461,572024229395554336),(1462,572025876515348512),(1463,25389877416324768745963524),(1464,108312969494662),(1465,22542136057863),(1466,22542538678277),(1467,9003002017000365523125),(1468,311992929976338370547801489474),(1469,972895730300797023),(1470,972895723387936791),(1471,572024229395554366),(1472,69826370846779),(1476,14905446628855839596585),(1477,69827176546369),(1478,9335011873582927347864),(1479,981902380337037398),(1480,118761551470739),(1481,50583642480708),(1482,1153061708313116865),(1483,1837515932202229766),(1484,999917878961037335),(1485,7674638256168252850309),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1488,1004420928631717972),(1489,1004420928095387712),(1490,906210194089666827543604756526),(1491,68726724984891),(1492,1098981675520925859),(1493,9076798001593969074199),(1494,869295895300309140),(1496,119860593524848),(1497,118211795656837),(1498,68726725247067),(1499,562985690770808864),(1500,1108004270019068111),(1501,342311506039324676),(1502,4501505510174120886311),(1503,9445881521099733975246),(1504,8117490733720645304465),(1505,6493974569610130817159),(1506,60480388161616),(1507,1468220762757849127),(1508,4132561606656395673604),(1509,56629211316271),(1510,56628204453895),(1511,17614360195764927892965315670062546948),(1512,9408839397120100843670),(1513,10773132748769539981316),(1514,292766964148019217),(1515,130304812490844),(1516,1148538315999994054),(1517,5172623582532897679568312717508646),(1518,563017030878896181),(1520,9445746397715736682656),(1521,1153045214162182304),(1522,572025879736934494),(1523,66800826099900788803485832),(1525,7969822201690503454853),(1527,84122774044712),(1528,9335065929974743072916),(1530,508966138030718993),(1531,7785255666367503343748),(1532,106115020243097),(1534,7969822190145161461895),(1535,972878684850626695),(1536,572019281996005438),(1538,9408979010356340236450),(1539,7969822190145161560199),(1540,7969961814928219381908),(1541,26391030702085),(1542,9297848144166145523836),(1543,9003002020299101733012),(1544,5132053810961823121390707389276308),(1545,62129588150313),(1546,9076770979996407218326),(1547,99515802632232),(1548,120960776315028),(1549,140204712829121),(1550,97314363261036),(1551,4612122914325990383641),(1552,4685981953163004616783),(1554,101167217918085),(1556,123709823819924),(1557,9003024538847128756372),(1558,563000535318634528),(1559,52232909922324),(1560,20771337580031890127038055711911231492),(1561,77380661434355422500454590),(1562,68725986992195),(1563,9445872513900345000129),(1564,436884899660742676),(1565,9445746397716005191833),(1566,67076786634805),(1567,8187830325),(1569,990910679573217428),(1570,1153060609606779068),(1571,2550317075),(1572,8302034753247350751377),(1573,69825498636355),(1574,7859033635463355334792),(1576,140202162692249),(1577,310765968152494085),(1578,722976025442998593239973699588),(1579,972891882010124421),(1580,7859141725702904266900),(1581,5838782483),(1582,139104060448961),(1584,6912761897),(1586,67),(1587,1153061708313141438),(1588,1153061708312993982),(1591,7674714826158011170952),(1593,9335178535359059959996),(1594,69823350931504),(1596,972861642219094161),(1597,1153060607593390268),(1598,10773362438398051155972),(1599,69827377741889),(1600,9445602261634255159359),(1601,119688268305299409180672066),(1602,8302007727800557535380),(1603,9445881507353825247377),(1604,9076798002144061571207),(1605,9076798001593970114695),(1606,1153045214564942040),(1609,572024230469492801),(1610,16980304085),(1611,572025878663061569),(1612,139102651064525),(1613,508960090515251217),(1614,139102651064473),(1616,65289078619650184027750548),(1618,118761685901447),(1620,7969714099905612644487),(1621,76472860125378542650794137),(1622,15101255815),(1623,15101239444),(1624,572025879736934462),(1626,9445881507354093682848),(1627,120960574726297),(1628,9003002018649833898131),(1629,534838459649385091711076327509),(1630,118761551200403),(1631,8302025743848535875744),(1632,292763115857453076),(1633,9408852908469007327386),(1634,1153061706366836926),(1635,62129789599789),(1636,1013431976714764496),(1637,1013431976446263501),(1638,69823350874134),(1639,572004985794371609),(1640,9224385468831423414426),(1641,508967236401635369),(1642,6308945987),(1643,123153825849411),(1644,13503584176538181550119),(1645,121502545084448),(1646,7969822201690503454870),(1647,7181180969),(1650,1108005919353659542),(1651,9076798003793396162710),(1652,508960088569397265),(1654,7969822190145161576583),(1655,626473226745130336672335659056),(1656,56628405936150),(1657,9335065929974743187652),(1658,1148557009039925461),(1659,7859141737249454194841),(1660,97311141642300),(1662,8301863579623441465480),(1663,1013394038865428625),(1665,9335151479123860553876),(1666,7969930297429825036421),(1667,51682885287958),(1668,981901280825409620),(1669,1148555356550946997),(1670,954847243642388564),(1671,65289927187903518518485139),(1672,314468809833471633322033012780),(1673,9408852905718483189922),(1674,15089819494550180372486),(1675,563003285440069692),(1676,981897982155882520),(1678,51682885484569),(1680,170161456337575601869779096912309474443270),(1681,121510330744944),(1682,972861642084778119),(1683,563017029805056045),(1684,6789122479188201341073),(1685,418881499220639797),(1686,9003024536647971258573),(1687,959348643239854120),(1688,563000534513369133),(1690,572010484829167641),(1692,4686036006805369921598),(1693,62127776063527),(1694,972878684850651272),(1695,307043285955867485617433182274),(1696,121504558719036),(1698,2576128491667288936085707345477676),(1699,959382181498790021),(1700,855786744276238478),(1701,572017632124526614),(1702,184665178586120209),(1703,53332622811168),(1705,572025878327337013),(1707,14430150804),(1708,252559716987521837668862312452),(1709,12876304794493026664514),(1710,76473782561602588071436305),(1711,121502545199184),(1712,1153061705090981983),(1713,9261373532570748764310),(1714,631423777755100336306609701014),(1715,9261373532570816012438),(1717,4686036006804967399511),(1718,572025879535558743),(1719,828746454143238280),(1721,1918569482702643314692),(1722,262463237744553761983627837444),(1723,19948161548430509430849540),(1726,262470492037476332790507159556),(1727,14905446628855973748768),(1730,8154433770812364849288),(1732,60480052051990),(1733,60480052076566),(1734,1067474069577007252),(1735,7181320242),(1736,262472305979671137239970709570),(1737,163426221028544491710826299398),(1738,7969862734087149789317),(1739,2576175536713549185944262510354485),(1740,572024230469533775),(1741,68723436593188),(1742,119687567288493311217205314),(1743,13503521126143398363185),(1744,990909029164458132),(1745,120960574496901),(1746,47832916992025),(1748,463918593932075033),(1749,563003285440184340),(1750,15089828501747556081668),(1751,572025878663061566),(1753,262474119257666047147430658054),(1754,32040297801484556246286402),(1755,68726724976693),(1756,56629010014249),(1757,105010273099817),(1758,572019281995890736),(1759,8523726907),(1760,15101239477),(1761,56628070391816),(1762,572018181947047958),(1763,68723436593172),(1766,8117526774603701231638),(1767,508967237542346769),(1768,51682885287961),(1769,216195324652494865),(1770,30830486412040401280090116),(1771,1010197459362776192571587182654),(1773,47830433603591),(1774,549493036447842323),(1777,51682885648403),(1779,68726725271643),(1780,1193512179262144556),(1781,69825297104934),(1782,307041169819187842248950251586),(1783,572013783363887145),(1784,15089914069593136472110),(1785,2150190453584401461496005454520324),(1786,436884902143983641),(1787,1319612968828518444),(1788,68726725238869),(1789,46732801286149),(1790,999917878962077849),(1791,122604069830694),(1792,972894631460651144),(1794,18777597050402363529304283675741339692),(1795,69827377856572),(1796,69826371108929),(1797,68723839246372),(1799,8523595835),(1800,831924723608170158328480210953),(1801,572010485164728400),(1802,12012994598),(1803,17614360195764928003663795611616092181),(1804,1099008066618687525),(1805,262463237744553761984097738756),(1806,98967590576277),(1807,563003286044237904),(1810,4161232934),(1811,572024229798355023),(1812,1013428127954239648),(1813,21103644531929143125007023640412209156),(1814,14647012049694654365700),(1815,69826370871355),(1816,980486899120957393865433104437),(1817,8302034753247149424800),(1818,307041169819187842248950194242),(1819,262472304909615844883737878544),(1820,69823350931488),(1821,7305658333200229924999),(1823,563017031214809165),(1824,9445746397716005183648),(1826,4685981961960171290686),(1829,119989097627484737488863255),(1830,119989097627492434540044326),(1838,544755279439118145865087320196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595268 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a41d2c4f10309 0x1a5e16f80090fa2 0x1a5c01483a50925 0xb7c00487d108ea) (w 0x1a5e26c8ca8874b 0x1a9c00f83a50ef6 0x6ac294880b16ae 0x1c298881305be)) (q (w 0x14740c243a58012 0x52c03d877b0356 0x6ac3e884d90d2e 0x14a416f83a5103a) (w 0x2400385311026 0xbec088811f01fa 0x1c21883450e4e 0x2bf437a42fb85be))) (q (q (w 0x10bc2ca826903fe 0x241a286771bd6 0x230423a84b10096 0x10c417d83a5800e) (w 0x37407186a685f7 0x1b4e2e786728863 0x201a0c2c0190309 0x35ba17dc00905f6)) (q (w 0x2c8c1b346ef81b2 0x14dc29a8e348def 0x1c7600385310726 0x320a3adc5cf0bd9) (w 0x124c06f80e70d3a 0x164c1e2476f892e 0x1bd433687350c02 0x12bc2cf82e705ca)))) (q (q (q (w 0x1b141b544af8a6e 0x167e1a28ae704ce 0x167c3b1830f04e5 0x104436d86ab00de) (w 0x1a7434c86a3080a 0x125c3b780e71bda 0x9ce158834518ca 0x9cc38e8d971a55)) (q (w 0x47429b853518ca 0xac411784af096a 0x11d417d8009000e 0x18c46cb8d2084e7) (w 0x375a208cc650562 0x1a9c34e86fd0696 0x167e4db802b047e 0x1b1653d842f0edd))) (q (q (w 0xb1c16284090b3d 0x167e63282b1092e 0x2b6122823b0159 0x65c05687550585) (w 0xd2c1a4856f0dfa 0x251c6eb8427123a 0x242c63282b109f2 0x2bc2f540ad8db6)) (q (w 0x263c1a48e30832f 0x104440e4245917e 0x136425a8cab023a 0x13c413984af1012) (w 0xbec23a822f0562 0x14dc29482df0456 0x2400385311026 0x102c0cb881a84e7))))) (q (q (q (q (w 0x140c35183ed0806 0x124c24a80df01ce 0x2429a853704e6 0x319423a822f0562) (w 0x1dea0cbc2fb000e 0x57426c8697005a 0xcc405681711026 0x1b14355881d00de)) (q (w 0x140c248869d0d32 0x13c42cf80d901ce 0x242c1158475045e 0x6a4460811d0222) (w 0x31940cb83a51012 0xb7c00482fb000e 0xb46c68e5c80df 0x3174346851d14f2))) (q (q (w 0xcc40d484d919fe 0xb43a88812805b 0x1a743958245103a 0x125406c80e70a06) (w 0x44408e806f0926 0x65c1d288c11012 0x11d4117800905be 0x205c17d800718ca)) (q (w 0x91c04840078012 0x2a5a016c26d0013 0x9f40c4406f8a52 0x226044816c815b) (w 0x342a0cbc04f0261 0x27da115c2351392 0x171c53a422f8746 0x9ce2e08234848b)))) (q (q (q (w 0x1eea16fc5b30705 0x146c00d42fb8246 0xd1460043838a16 0x10461988820874b) (w 0x3464c980d10f75 0x17b2257c2690ce5 0x1a12281c5f30856 0x9ec148459f8bba)) (q (w 0x147464642918a3a 0x142c1c1866a8d57 0x1b161e480168cd7 0x1d6a37bc3470ded) (w 0xeec258471d8516 0x73609381cc8e57 0x62c3a8c27d0d09 0x1dbe18888508eab))) (q (q (w 0x1f5e09381230f0d 0x1bba423c4fb1aa5 0x13dc4a046ef80ba 0x994588486f89fe) (w 0x3694457c2e710f3 0x23a60c88a4a9187 0xdb247cc35913ad 0x35f247dc18f053e)) (q (w 0x77a483c3c1077a 0x242e16282c7061e 0x247618c834b1305 0x248e19f83431ae9) (w 0x244216dc33f05b5 0x13e424a4925847e 0x252e0ee8e2a925f 0x254a110c22106a1)))))) (q (q (q (q (q (w 0xd4631e867d088e 0xe2a4a9c19113b1 0x6446a6495f9156 0x25b60f78b1092d7) (w 0xb1a4baca631085 0x9440f549839296 0x26d603a8148934f 0x275e2888525028d)) (q (w 0x2ad24ecc2bf05dd 0x16fc49349dd869e 0xd661ac87329403 0x2d2399c51d1259) (w 0x15342bb4a0d88ce 0x9d41554a3588ca 0x15ba51cc0bd016a 0x63c0a14a4b88a6))) (q (q (w 0x1a8c3f04a5580d2 0x9ce320827294db 0xb0a401c5bf1005 0x15540a34a7583b6) (w 0x2aa61a28db8952f 0x502556c94b0585 0x91c2f64ab580c2 0xace1598940957b)) (q (w 0xc9433082730cc5 0x3812564c51d04e7 0x21c2114adb8b92 0x16fc1d5852508da) (w 0x27fe07d89fe95cf 0x3432399c6210e65 0x15445e84ae981fe 0x162e314858a95e7)))) (q (q (q (w 0x1b5257ec1a51c51 0x188440141c18382 0xe5e1cb88668dab 0x3752401cc651aed) (w 0xe545534867872a 0x33e15c80ce954f 0x9ca115c8870455 0x188456442738c42)) (q (w 0x2c1e1ca8db29593 0xb7a464c68b1191 0xe5448342df8b42 0x241e2d18ada872b) (w 0x3082563c1fb158d 0xe4c2d54adb8852 0xc5e17a83168727 0x250a2d5c3971861))) (q (q (w 0x30424a1c625066e 0x42c16786250a46 0x11c5534b15866e 0x33e23e80ce954f) (w 0xe4a0c2c0ef0309 0x6ac5f14393957e 0x2c9630986649633 0x2cae2e685c710cd)) (q (w 0x200a59ac1f3160d 0x8fc56a4b378046 0x2d5e0b0818696a7 0x5025afc1dd058d) (w 0x100c5dd4b83831e 0x15741ad859e970b 0x283604c8a0c8b3f 0x2e1e28485430af5))))) (q (q (q (q (w 0x2e125d7c465197d 0x276c0a08571008e 0xa406e81930236 0x2e1623a84950926) (w 0xbea5e8c3a71725 0x15045d842fb824e 0x10be2178b0697bf 0x51a5f1c4690af1)) (q (w 0x25625f4c50d0a3e 0x127a4acc0f7090a 0xa9c12740398072 0x1fec2b7424f8716) (w 0x20408481748ff7 0x2fce0ee86a297db 0x15345fdc0990315 0x142428c8d089807))) (q (q (w 0x62c21d80ba9823 0xecc2c64c218132 0x33ba611c6230b7e 0x3562613c30706ca) (w 0x185461b4c3188fa 0x3dc3dd4c418e82 0x287e07b8a1e989f 0x30c262ec4691a11)) (q (w 0x347468384b30696 0xdb2618c11b18ca 0x317e18782c90472 0xd24259847d1305) (w 0xb9c0f98c650a62 0x34742988b590562 0x318e53c8d189307 0xb9c635c04d096d)))) (q (q (q (w 0x6c1cd4c6d823e 0xee41d983ff002e 0x219e023886698e3 0x26b255ac1191569) (w 0x26b6291863f0906 0x30c263bc1db0009 0x30c608d8d0718d6 0x31da635c353049d)) (q (w 0x219a63bcc650562 0x219e25984b50a5e 0x323e286851f0d69 0xce01b80330169) (w 0x14d401bc47b0965 0x1a6435e80ea9923 0x11f46f146bd98ca 0x1bc60d086f0993f))) (q (q (w 0x26c2651c0c10d79 0x2602653c34b03de 0x19742c085b1089e 0xa6c14f87969953) (w 0x265e4cb8e3a9957 0x1c0a659c0930169 0x1c9c64f894d04ca 0x252c23e811d18b6)) (q (w 0x24d4428823f0562 0x47e08f8aea929b 0x2ba4a6c2b1129a 0x7cc2568aeb8d46) (w 0x2e044db82e50e4e 0x7744a683491582 0x66265fc2b1126a 0x120c24e46e18dc2))))))) (q (q (q (q (q (q (w 0xd42670c6230a1a 0x3cc3c44ce38442 0x33be08d895299d7 0xb66175810505b1) (w 0x120c30f4cfb8352 0x34060ea81d707fe 0x342e31e835b14d1 0x30de3118523186d)) (q (w 0x1292686c6150939 0x233a68dc58d1c3a 0x135c4cd48cf820a 0x31a62e28c689337) (w 0x28c268fc1f51431 0x1f6a518c4d50906 0x1f6a690c4d50386 0x3102695c4d5036e))) (q (q (w 0x15da620c5150c46 0x117a699c4d308ca 0xe7a22fccf50a96 0x1b5400b8d3787fe) (w 0x33cc4ac8a290c2a 0x11324acc51518e2 0x2cbc6054cf3813a 0x26dc64f8b2f8d7a)) (q (w 0xac408f8531194e 0x52c2428bf69a87 0x353626b8da30942 0x127c09381230735) (w 0x35466d184d71a9a 0x148c6a84d5381fe 0x346a6acc0ff1aab 0xd245564d69875a)))) (q (q (q (w 0x2ab6158811f193e 0xb0c08f8b5b1295 0x2d641588c9f155a 0x2d6e2ee8680955b) (w 0x26fa57bc18d15ed 0x1cac1f149bf86ae 0x266c26b807d08e6 0xa5c22b817e8e57)) (q (w 0x98440588171036 0x24ae495866082ff 0x17b24cdc56d09e2 0x35c63e7894104da) (w 0x20226bbc58b1065 0x306c5724d798662 0x7d462d86bc9af7 0x35f6158811f1b52))) (q (q (w 0x35f26c0c3311085 0x35f60fa885116ea 0x3602208c3370821 0x327c35e4d819afa) (w 0xc1c0038d809b07 0xe2a6c0cd790822 0x1a040d685c5183a 0x15b422e85290f2e)) (q (w 0x31a42f64c1d8ae2 0x2fa460e8af70502 0x249c48185b109e2 0x206c404881f0442) (w 0x85a57bc6230fa2 0x1eba60ecd810c46 0x31a64598a8d17ea 0x31a46c3c1ad049d))))) (q (q (q (q (w 0x198c2d885c10bde 0x21343118523100a 0x2bde6c08af7183a 0xf8c3c183c915c9) (w 0x16143958da319c2 0xeb4003891900fa 0x14c441c8aac983b 0x2bdc6bc8331060e)) (q (w 0x298c40a4d798822 0x15b427886610c5e 0x360640d85310c46 0x36361d684d70939) (w 0x15b427886610c2a 0x36a444f4da78c46 0x369c6bb87c91b63 0x2bdc6bc8d810a62))) (q (q (w 0x2ab46a18cbe9aef 0x312e2988b591896 0x188c3d287f11b0d 0x18bc5318675067a) (w 0x15b44e884f10cc2 0x2bdc29886231aee 0x350c4a64cbf9af2 0x191c2988aad136e)) (q (w 0x206c4528865000e 0x26dc67d8832936f 0x9ca4dbc7fd0266 0x6443d5852318d6) (w 0x188c3fe89b70f92 0x343433049b7831a 0x11cc4d44c6b8c46 0xf8c5f383bb130e)))) (q (q (q (w 0x1e5c5f3c07d0132 0x2fa42b5844f08ba 0xeb426b8c6b09e2 0x191c625818d0a62) (w 0x31aa625c133000e 0xe3c1758901075a 0x2f9a1c7c623000e 0x240435a8799075a)) (q (w 0x14340c6800705b2 0x15ac22e844f0a3e 0x1f5216cc53109e2 0xe3c16c81d5119e) (w 0x63429886231896 0x64412787a485b3 0x19d43e187f1067a 0x634330862f14c6))) (q (q (w 0x93e29886230a46 0x93a1c7c1f51125 0x35e457b89b705b2 0x2ea43ea424f997e) (w 0x1984317897485b3 0x212429886230a46 0x93e57b8d79049e 0xac46368bf30585)) (q (w 0x227a4bac2db193e 0x1c4b288331afa 0x259618388b31036 0x26de3e48db11065) (w 0x14c42c58aad1065 0xc1c432881b12ca 0xf8c1e4814692cb 0x1f43958ce10ef6)))))) (q (q (q (q (q (w 0xeb426b85851b46 0x15b42b784f1089e 0x13c457a88e6955b 0x1a040bf85c50ae2) (w 0x2ab4294852f0a56 0xdb46558369067a 0x2594183824f103e 0xcfc14b8bce82ff)) (q (w 0xdb407080db0686 0x4f41588da5102a 0x46c40b880b100e 0x5fc2c588e78f6a) (w 0x5fe4b28307049e 0x286c1b68aad1955 0x239a57bc3070a62 0x5fc57b858b1436))) (q (q (w 0x2594183824f1436 0x1f446ac87b482ff 0xac453a48e78c46 0x20146a9497592ea) (w 0x2afc632897495ef 0x35524bac29b06ce 0x1c4ba89570faa 0xee43c349758c46)) (q (w 0x184c30a81271a36 0x61432e80971476 0x1ebc291833904e6 0x17142d88681100a) (w 0x14a42b38cd30be6 0x6540c6862312ea 0xc1c14d8367067a 0x1edc6be87c2830b)))) (q (q (q (w 0xc1c0c98007030a 0x239c14d8c750b16 0x25940bf818d0326 0x22ca0bfc24f060e) (w 0x266a0c2c623042e 0x5fc0c285310c46 0x35643e44185849e 0x188c0c2818d0326)) (q (w 0x207a0c2c24f0ffa 0x15b219cc623042e 0x16c427885ed1ac2 0x239e31e89270cc2) (w 0x2014291819f1aa5 0x188c14d833d11ce 0x20dc6d488a2924f 0x249c3e6858b12cb))) (q (q (w 0x188c1b5833d11ce 0x18f457b48e78536 0x19844b186230cc2 0x239c0c681930a46) (w 0x5fc12786230672 0x14c44954185830a 0x5fc0c285230c46 0x35f4447417f849e)) (q (w 0xc1c003858b1056 0x35a20c2c17f1026 0x16c432e86130c2a 0x782127c623152a) (w 0x1bf410686e70046 0xce62e581f51b86 0x61431182171131 0x27543d1421782fe))))) (q (q (q (q (w 0x19cc140829d067a 0x18bc44785c7049e 0x188c33186610b82 0x6140bf88951026) (w 0x171c6c5424f842e 0x148c2c5824e91cf 0x223a127c17f1082 0xa6c10b85b1152a)) (q (w 0x5fc4098895049e 0x5fe0c285230cc6 0xb6a0c2c37f02a5 0x85e1b68369052e) (w 0x6845778a910ef5 0x249e08d84b2849f 0x1144495c7eb08f6 0x191c6a7856d0ade))) (q (q (w 0x206c40b880b000e 0x356c28249638326 0x24c1bf80ba8a0b 0x1c40a4497597fe) (w 0x27560338dac9337 0x12d2548c0671439 0x2ea66d686a708fa 0x1ed25f3c5310ff5)) (q (w 0x1fac556847b124e 0x27442b6856f0f2e 0x202c00386470ff6 0x1a24516881f102e) (w 0x15840bf881b0952 0x1a245168d4f1012 0x15840bf84a91012 0x19c413685d693a3)))) (q (q (q (w 0x1e1c36283e28baf 0x161403e872b19c2 0x1ebc1d684d71b46 0x1cae60e879a8d8b) (w 0x111408181851735 0x25d41f187870402 0xeb426b858500fa 0x61634487af0352)) (q (w 0x80642286891159 0x1b1639586890d89 0x1cae344811b0f99 0x1b14395811b0f71) (w 0x11743f5847b0966 0x191c5b1820108a2 0x113c2788cd5000e 0x3fc0da8d4c8d8b))) (q (q (w 0x25d408d87c892eb 0x25d608886230ffa 0x135c556c0ff093d 0x1f0a5f9c3ad1737) (w 0x25d45318bf30236 0x1fac23d86370966 0x19a45ac87fb0d26 0x15b42b784f10d8a)) (q (w 0x5fc003864719aa 0x1f646ac46c58ac2 0x113c22e8185033e 0x12a463285050ae2) (w 0x14ac2978623000e 0x14c4100864716c6 0x2ec15386f0830b 0x4f404c807301b2)))))))) (q (q (q (q (q (q (q (w 0x2fb43958aed0f0e 0x15c43d7844f15ce 0x68c50f850511d2 0x21b42918331135a) (w 0x191c34487cd100a 0x14bc2988529000e 0x12b46e6472b8a56 0x9dc55044ad88e6)) (q (w 0x1741dd86f10176 0x4f40a084b501b2 0x12b408d87fb8132 0xfac2278ae715ca) (w 0x26b447485710f36 0x1f643dc85050a46 0x8040c2872b1072 0x14c4297852b16c6))) (q (q (w 0x1c32386c50a52 0x2ab20c2c56102fe 0x2bdc3448919075a 0x14c43118007033e) (w 0x1b161e48aa08403 0x23f450f8aed0f0e 0x31a419889ad0346 0x1cae29885290d12)) (q (w 0x35ec3fdc4670ff5 0x12b44d683eb0236 0x1f6434987b90f36 0xa742e282010e56) (w 0x103c2f985eb0502 0x2d8c22b857109e2 0x10046a785290a62 0x15840bf8647030a)))) (q (q (q (w 0x119c0a3418593a2 0x119c576420188da 0x148c556472b88da 0xe3a47ec3ad09ae) (w 0x44461049198a62 0xd4c15384b3002e 0x129437884730906 0x26da4bac5230c46)) (q (w 0x1e2403989750216 0x1eac5f68a1f15ce 0x14c40c885230662 0x2d8c3e4881b0ffa) (w 0x15840bf818d0c8e 0x42c4b249b7875a 0x2b9c3c3807312ea 0xcc43d78bed143e))) (q (q (w 0x20143e681910a46 0x5fc344818d103e 0x265a4b2c3ad0ac2 0x352c0f6833d0222) (w 0x20542e388931802 0x2fb43bd80730126 0x6441988797143e 0x6342b084a90f6a)) (q (w 0x36408d8982932f 0x287c3c6807312ea 0x1e944168ae717da 0x1f0c0c883ad0fe2) (w 0x249a4bac18d0662 0x25d408584a508e6 0x188c4cb89190f86 0x1a244db8965075a))))) (q (q (q (q (w 0x61447e856102fe 0xa9c2ef44a58a46 0x1cc1e480bb1542 0x2fb457687870132) (w 0x1ebc50f872b15ce 0x6442918331135a 0x129429485310f9a 0x6342b0817f0d12)) (q (w 0x210a0c2c8fd030a 0xbc458a88211b52 0x23f40c288090f72 0x2cec6d68952830b) (w 0x452252c8a507da 0x12c43d5847315ce 0x24ac212842708a6 0x191c34988a50f92))) (q (q (w 0xd742b0817f000e 0x13c466a8d4f11fa 0x4562b781850ada 0x23f40c289630f69) (w 0x8fc6f4806a9233 0x1654108820d0046 0x17b4136811b0f86 0x12cc25885b10096)) (q (w 0xc1c17a847b0cca 0x304c50d836b0fd6 0x1a4c31e89190536 0x13c408a845d08a2) (w 0x15b42b78d4f19aa 0x5fc31180070c8e 0x23f40c2835d0ac2 0x51c08d87fa822b)))) (q (q (q (w 0x148c3e884ad15ce 0x1e5c0d08529135a 0x28b431e881b1aba 0x61431184a90f6a) (w 0x25aa3f5c11511fa 0x118c25282991816 0x1bec28287450ae2 0x1fea231c8a510ca)) (q (w 0x1ff44a987ab0342 0x118c2008bb10236 0x1f2429189ad095a 0x14bc29480070c8e) (w 0x7d466c44638a56 0x91c3bf820d0bda 0xbd46b8873b047e 0x18f449b8c6508ae))) (q (q (w 0x286c349836b060e 0x1fac231829b1826 0x454298852f0a56 0x5fc311864711fa) (w 0x4560c2835d0ac2 0x3462231c3ad1b41 0x1bc430784830b3e 0x18f429187b30fea)) (q (w 0xd846dc44a595ce 0x42c3db87c31afa 0x1ed43c88693094a 0x15840bf800711fa) (w 0x4540ca819306ba 0x171c12a4115830a 0x12960818cea830b 0x2f12256c11d0abd)))))) (q (q (q (q (q (w 0x2e522afc5a10b46 0x1f8410b47458d12 0x36c35347eb8e76 0x1cd437a47fb81c2) (w 0x15b46a785049233 0x249e009839e8a0b 0x2b92495c1b11011 0x33d42df8d2b1462)) (q (w 0x29c10949638a2a 0x91c121846106da 0x2b6c37f87cf0e8e 0x95454a8cd3080e) (w 0x32d24b2c5c70536 0x26041b6844f031a 0x1a1c49685b1060e 0xa6c28a862319ea))) (q (q (w 0x260e01a81ea92eb 0x25624cbc51517e5 0x1a341d68ce1146a 0x204c26985151012) (w 0x342c1964959822a 0x1034403432d8d0e 0x1854166858d0cca 0x2eba206c0d90c32)) (q (w 0x51c65589ad835e 0x10342d885bf152a 0x30a4670832d103e 0x134c4ac83ad0e82) (w 0x204c3e8881b0a2a 0x1f02196c1150c46 0x84a206c11511fa 0x1bfc12187471c22)))) (q (q (q (w 0x17c42038adb0f9e 0x1d1e2e38255152a 0x454384811b11cd 0x26de24189fa92b3) (w 0xcdc5c685890cc9 0x1a4c31e8da91056 0x5fc311895906ba 0x148c0998115112a)) (q (w 0x31020bfc32d081a 0x1ee2206c8490d1a 0x2bb22c4cc1b12c6 0x256642687cd1a42) (w 0x15dc4b1c529071d 0x27462e385eb089e 0x16c42df858912b2 0xeb467086230cba))) (q (q (w 0x14543a0861509a6 0x2e6c3dc440d881a 0x14541d6840d0d1a 0x16266208848881b) (w 0x306c22f8d3315c9 0x16fc26983ad19c2 0x1d0430a86230cba 0x30dc426445f8a2a)) (q (w 0x16c42c4845f13a2 0x185426986230cba 0x15e222fc5150e82 0x1e6c23881af12c6) (w 0x21144248747053a 0x117c34687091072 0x134c08a8647081a 0x28d45d8440d8a2a))))) (q (q (q (q (w 0xa6c4c68ca888bf 0x197418385bf08be 0xeb4670862318d6 0x14543a0861509a6) (w 0x117e196817f081a 0x16261d68b9b0f91 0x387247ec8fd0f99 0x16c42c6866504a2)) (q (w 0x188c15f88fd152a 0x1f3247ec29b075a 0x269c332493d927a 0xf2400b85bf1846) (w 0x1eec03a8a8107c6 0x33843118da3196e 0x186430a84d3075a 0x256628a8741090a))) (q (q (w 0x24f44ac87c512c9 0x191c632858911fa 0x18546148115000e 0x103428a87410c32) (w 0x23f66f788b28b13 0x33ca3a3caf90e8d 0x24f62e283c90a9a 0x16fc3c385ed002e)) (q (w 0x20dc166810d0b62 0xa6c3a380bf1b52 0x1a1c2c48cdf11fa 0x3384242840d08be) (w 0x134c1d687411852 0x191c196817f0a2a 0x28d410440bf822a 0x188c346865d0b7e)))) (q (q (q (w 0x185426983ad19c2 0x2fc44785150e82 0x333c451417f822a 0x227c4cb87c312ea) (w 0x223c0bf8843102a 0x24f2196c0bf022a 0xe7c2f682091502 0xb3408685b10b7e)) (q (w 0x210c14d832d105a 0x30a4670848502fe 0x145426983ad0e82 0x223c40a87f1113e) (w 0x1c7a05fc115017e 0x2a5208ac2790cda 0xa5c54a417f8472 0xcb623e8b44859b))) (q (q (w 0x2964206c66f096d 0x2f7a22fc11b15a6 0x1c45e145898a96 0x1c7e1dc858c8cbb) (w 0x1d1e1dc89671499 0x1fd238fc1e90e3d 0xd1440f48fd8216 0x151c26684ba927b)) (q (w 0x13ec1cc887692b3 0x2596454826b09e2 0x22121fec07b07f9 0x654521496592ca) (w 0x16942d1859892cf 0x25d630484ba8b4b 0x15ca4cbc9990929 0x141c2bc457383de))))))) (q (q (q (q (q (q (w 0x15345f149998a86 0x1aee48386ba93a3 0x3842b989a305cd 0x2a12518c2b101b6) (w 0x273a51ac60d0c22 0x142464649cf8a9e 0x290e31f8c448a13 0x29360ea81d70c3d)) (q (w 0x296641380071051 0x2fc556c0070ef9 0x23cc197898295b7 0xeac2df84230cc6) (w 0x19ca197c68d08d6 0x146419748f390d6 0x13342a28be0865f 0x2e3c0038d088a33))) (q (q (w 0x294e3168a529307 0x70c28e85490af5 0x142257bc68d099e 0x180c4ba4b3b8a7e) (w 0x2d16094815092eb 0x1aaa4acc62d12b1 0x1aae34684cd0a92 0x2a0a5c6c1b10a31)) (q (w 0x27842f04a838c1a 0x173433b49e18a32 0x143c4db4b958a66 0x2f0e2da8d92936f) (w 0x860a080210279 0xf060fe83c11431 0x2866189830b1a89 0x2f166168b490df9)))) (q (q (q (w 0x1b2631685470d91 0x198c332863d0d25 0x2f8e03e879897bf 0x61c0c185590d81) (w 0x29d618a8a748d83 0xb3c2c684f117ad 0x7a41dc874712b6 0x13d41f647478c56)) (q (w 0x10c012839697af 0x4f40a18499092a 0xa241458b3897ff 0x18ac0858c2a8513) (w 0x304e5a0836a9673 0x50415b80451ae9 0x304c17282e90042 0x187425d4c1d9596))) (q (q (w 0xe7c25d4c218c22 0x1cfc3be4c23873a 0x1942615c4f109f6 0x61a324c6570c92) (w 0x1c41f4c378ab2 0x1c0c3ba85bc988b 0x18d431982de9897 0x31ae188836698d3)) (q (w 0x323600380bf10e5 0x36430c8e190591 0x13c42d884631b1a 0xeb431386550ca6) (w 0x155c2a886b49953 0x20a405f8a58996b 0x12043118a4c997f 0x3366267857e99ab))))) (q (q (q (q (w 0x255c675c62b05ad 0x75418383110faa 0x64008877d03a2 0x103c6c84cf3802a) (w 0x335631e8cd499eb 0x294a482c9050a71 0xd1413c4a538a8e 0x24e2684c11119f7)) (q (w 0x1e2c1a2878712fe 0x24e600a80190022 0x1eec16285f91951 0x4400c80d9020a) (w 0x33cc26b87f9002a 0x20040e880070efa 0x4400c878315b6 0x3352654c7b3002a))) (q (q (w 0x2ba46ab4cd58c5a 0x4400c878b0efa 0x2d2c6b94cf3802a 0x17e42fa802905ce) (w 0x27d432a8d17092a 0xcfc1b34d0b89f6 0x273414d8cd30672 0x13c42bc844f0ffa)) (q (w 0x24e2686c7f70caa 0x17d4171859b0776 0x7d42a38d0d0bf2 0x64008878b099e) (w 0xadc4a04939802a 0x137427f8283051e 0x31d44c88ab10866 0x20141a28c7f131e)))) (q (q (q (w 0x342c3f681b71272 0x1dec0fa83371002 0x7440ea82d7060e 0x1e0c3f887f70fbe) (w 0x1f543d98ca919e6 0x24e600c80150022 0x24e2685c0fd0fa9 0x1ecc3ea8d0b0c52)) (q (w 0x342e2df858c9273 0x18840eb81d10756 0x346e2ac83fe9a1b 0x34862a8855707fd) (w 0x18f42ad87511475 0x26ec3c3897f0c5a 0x5400c80110f16 0xc444008dbb03ea))) (q (q (w 0x6400a80110f06 0x262405047518fe2 0x25fc2ad8a3b033e 0x214406c89bb0f0e) (w 0x64008878b045a 0x36ec0fa83ef002a 0x1e0c3f8877b0ea2 0x1d4600c80150022)) (q (w 0x31ca4bcc51b12f1 0x39c2d74c738a4a 0x24e22d7c2b101be 0x1d463d98ca90ea2) (w 0x18b4222844b1ac9 0xffc2688ce69a57 0x28ea699cd210c5a 0x1e1c6908d331a56)))))) (q (q (q (q (q (w 0x4400c833d068a 0x34ac0c54d43802a 0x32a4268878a9a57 0x1ecc00a80110032) (w 0x328406c88509aa7 0x350c1b4818d1aa6 0x1d4415f878b12fe 0x643c18ca91272)) (q (w 0x354e3d980150022 0x242a07cc0df01f1 0x7f409085af0006 0x1f843528db91362) (w 0x1fdc3ef86fd0dce 0xc3c3f882b11796 0x33cc49c8d530612 0x643c187b31952))) (q (q (w 0x350a001c0150022 0x1e2c3a8800312fe 0x4400c87831952 0x1252001c7b3002a) (w 0x1b9e06f86a588f2 0x11143a8c4d10979 0xcf43d985591476 0xffc2a98b569217)) (q (w 0xc3d981a91216 0xfcc4a0490b867a 0x1fdc3ef85fb08ee 0x251c38a83189273) (w 0x8fc49c849509f6 0x1f7c42882c705ea 0x1e2249cc2b10fee 0x1dec02e8dc3053a)))) (q (q (q (w 0x13444c4814b003a 0x242c200893901b2 0x1e2c00181a906ba 0x444bf80150032) (w 0x5940e0490b8f66 0x12f422280a119fe 0x133c2a4818b030e 0x1fb2050c22d002a)) (q (w 0x6a419e80a11216 0x5400c878b0006 0x2863d9801112fe 0x2840b2cdb90fa1) (w 0x7061ed84c08143 0x1e22485c5531a35 0x641dd8a6f0b8e 0x163249cc0150022))) (q (q (w 0x15644858c71144a 0x1dec49c84bd0aa6 0x12040eb81d10c4e 0x1ecc62888050996) (w 0x1df400a80190022 0x643c5897f0142 0x2863d980150022 0x31da49cc01515d1)) (q (w 0x316c56081dd158e 0x7d46be820f1b86 0x289402e8c4c944b 0x4400c89390ef6) (w 0x1ecc0d487f7002a 0x1f42512c48b0006 0xac41738a3b83ea 0x31c60508a250222))))) (q (q (q (q (w 0x31c4654c0070fc9 0x24e46ab40a18142 0x5400880190efa 0x13a433d49398f66) (w 0xffa638c3cf07fe 0x15fc283851308ca 0x144c53b4cf38af6 0x152c2a083ff14ef)) (q (w 0x25fa679c68b19e6 0x74467b87e5000e 0x1ecc00182eb03aa 0x70c66e4d1b8022) (w 0xc1c31482d899bb 0x350e3ea84fb131e 0x350c3f684cf19b9 0x1f94003878b1a36))) (q (q (w 0xbac0ea81d119ee 0x443d980030faa 0x27d266ec019002a 0x36416c8495060e) (w 0x16a627d85a90c52 0x20024fac9f50929 0x16a667b87e50b52 0x2843ea800305d6)) (q (w 0x346e3d981d503a2 0x15ec638c41518e1 0x1a2c2a3857f0a32 0x134468d87ed0386) (w 0x200466e87870c5a 0x1f94003878b045a 0x1ecc00182eb19ee 0x7540e880a10faa)))) (q (q (q (w 0x337600a80190022 0x1f54195862505b1 0x1f541758cdd19ef 0x28600187b30142) (w 0x19c42fa8a3b0b31 0x28ee05085330ba2 0x7543ea8cf70b51 0x16a600187b303a2)) (q (w 0x13ec2b584510f11 0x5400880191272 0x44451249398142 0x1c1de877d096e) (w 0x4400c89390fd2 0x1f4249cc0a1002a 0x24e4219842d14de 0x592512c5a90142))) (q (q (w 0x34346904165867a 0x1e2c316816515e2 0x16a4512880115b6 0x5400c8a3b0f0e) (w 0x19c20b2c0030022 0x29bc2cc842d0bea 0x2843e885d103ea 0x15ec638857e8b53)) (q (w 0x1c3c5862d0a8e 0x1e1c3458cf30fca 0x109411684d90b52 0x5943f681c30142) (w 0x6400887b30006 0x24e44004165802a 0x2a2c69987ed1a1a 0xef4216878b09a2))))))))) (q (q (q (q (q (q (q (q (w 0x16a43c384250776 0x1eec15882e70222 0x5943bd81f505d6 0x5400887b30006) (w 0x1e220b2c0a10032 0x2840b2859d0b92 0x5400c877b03ea 0x151c66c40a18022)) (q (w 0xd5c3ec41658d16 0x1f540858cea8b53 0x16a44e089c3060e 0x1c56d877d1002) (w 0x5400881d50032 0x1f422d4c33d03a2 0x242c25e811111ce 0x132464c83c70f1a))) (q (q (w 0x2b6c3c58cd5100a 0x242e00a80190022 0x242c1ff850d0731 0x4456d878b1932) (w 0x1e2a485c0150032 0x640088adb135e 0x10c44974939802a 0xf0c39887370e7a)) (q (w 0x13468683ff084a 0x17d42fb86370b2e 0x1fdc3ef86711126 0x4400c801515b6) (w 0x24be49c85c70142 0x11740c881cf1a7d 0xffc1e38aa1003a 0x5400880191a1a)))) (q (q (q (w 0x14b429986470fbe 0x171c49c892f0a52 0x1e2c11688050bbe 0x5400c801115b6) (w 0x340c3ea45df8142 0x7440ea80d901ca 0x158c27c8d3e925f 0x10944978495185e)) (q (w 0x2934239848707fe 0x191c3ef8d0d0c42 0x5400c80110f16 0x15a462949398142) (w 0x13e42128d3f0baa 0x121c24a849707fe 0x34343108a4d08e6 0x28432387f70fbe))) (q (q (w 0x4456d878b0c5a 0x177c31e80150032 0x289656887d89383 0x2f1c2cb4a3b8326) (w 0x24bc4e04c718b32 0x15b427980a10c42 0x28ec31e862d1272 0x2b6c3c580a10bbe)) (q (w 0x24e600a80190022 0x39449786250fa9 0x125c01285d4925f 0x18b43128a4d08e6) (w 0x2ffc0a184f30c7a 0x177c51d81cf125e 0x4456d878b0142 0x17243fb80150032))))) (q (q (q (q (w 0x199c48349c19272 0x172c0508c5f0fc2 0x1fdc3ef85c90e76 0x13cc4e087bb144a) (w 0x24e42e4892f17fe 0x2842ef8a3b039e 0x4456d878b0fee 0x1f943f880150032)) (q (w 0x2843f845df9216 0xfb427a8bb49217 0x1fd423988b70e46 0x16c42e18401083e) (w 0xeb43f4878d0b1a 0x36c3be8d570c4e 0x6411480e501c2 0x75c0e880150022))) (q (q (w 0x36440087f70fbe 0x16a434a867c8e47 0x1fd4402860f0652 0x107c3178631079e) (w 0x16c42e1865307de 0x355c1d687e90b1a 0x158411681d70452 0x18a416b83071002)) (q (w 0x27da2d4c1d103aa 0x16a43f284fb0c9a 0x1f5431482d7060e 0x75406c890b0e46) (w 0x177c40081d703a2 0xe8c54386508c9b 0x13ec24a84990bee 0x1c8e0eb81d10cfb)))) (q (q (q (w 0x1c8c3be810b0b51 0x442ef88010c52 0x16a632680150032 0x107c1cc8da90fd1) (w 0x1e343bd858d0b86 0x7441148627075a 0x16a43dd85df03ae 0x1c8e00a80190022)) (q (w 0x1dec2b58a0306ed 0x17541d384510e4a 0x125424c84770056 0x288c18687f70d3e) (w 0x1f9427d89f10b66 0x19342d487bb0e46 0x200400a80190022 0x125a2d4c90b0bbe))) (q (q (w 0x185468045df88e6 0x1a7e28b849e8c9b 0x15ea391c4150af5 0x141c2bd48b78a2e) (w 0x1e345388804925f 0x12f453e83bb0d16 0x133423881c50a92 0x4f40348111003a)) (q (w 0x442d487ed0286 0x390249cc0150032 0x263c2788549034a 0xd7432388050d22) (w 0x13c4117858c9383 0x11c44bc85790b86 0x23ec00e81bb099a 0x8a431489c10a8e)))))) (q (q (q (q (q (w 0x16a43f681d703a2 0x6400886470fca 0x13c4528422f802a 0x75416b80d913ea) (w 0xca4238862903a2 0x1f642d487ed037a 0x1fc2117c7e5045e 0x1dec034829d1b86)) (q (w 0x64008822f003a 0x2b1c048422f802a 0xce46c447d98526 0x370c1068139047e) (w 0x1fdc0fa8ac10fb2 0x1dec49c87f1057e 0x75416b80d906ba 0x8bc183862903a2))) (q (q (w 0xce600a80190022 0xce43ecc13305e1 0xc1c15f862905b2 0x1aac3ec422f845e) (w 0x2004312833705b2 0xafc2d487ed045e 0xbac07e8bac845f 0xb660e887b30006)) (q (w 0x8bc19cc5171671 0x8be16c85a90fda 0x12845d783a90c99 0x6ec28b84d3093e) (w 0xca43c188fb003a 0x18ac08582d7060e 0x7440ea80070efa 0x6416c822f0fd2)))) (q (q (q (w 0x16a43f680150022 0x183c26984a083ab 0x18ac085851703aa 0x8bc3f480070efa) (w 0x6400885a90fda 0x21c1ff41d5802a 0x69428b8c0302ea 0xcf406c877d136e)) (q (w 0x369442888cd100a 0xc442548131199e 0x6400a8adb1002 0x23ec00e81330022) (w 0x8cc114833b0622 0x2b6c40087830006 0x6400881d50f76 0x8be2d487ed002a))) (q (q (w 0x194c2d8862706e1 0x201431881d703a2 0x2b6c003877d1002 0x74600a80190022) (w 0x107446589d107fd 0x1ecc0b084d5093e 0x364518817502e2 0x8a4653894d0dfa)) (q (w 0x1f4428b87f70fbe 0xc1c003877d100a 0x7440de830d062a 0x2b6c40081d50f76) (w 0x8bc0088019002a 0x33ca0e8c5a90fda 0x8bc0ebc1bd09a6 0x32a40e885a90fda))))) (q (q (q (q (w 0x1a044f083ce83a3 0x1a2c2a3822d06ae 0x1e3405085a90fda 0x6400881d10f16) (w 0x1e3405080e5002a 0x4400a81d50f76 0x1ccc40040a18032 0x39442883070622)) (q (w 0x1f9405087830006 0x6400881d50f76 0x2862d487ed002a 0x131c42880d90fc5) (w 0xc4424085a90fda 0x28466a88010f06 0x7543dd81d10f16 0x8a600c8011002a))) (q (q (w 0x1fb411481d70141 0x36646cb40a18b52 0x1eec3fb87df0c9e 0x5400c801103aa) (w 0x75e05088050c62 0x45c1738045027d 0x126423c802b11b2 0x39418681d7092a)) (q (w 0x1fdc3ef88cd13d2 0x20143188a3d0562 0x4405081d50f76 0x1d020eac0150032) (w 0x1e2c0ebc5170902 0x5400c801103a2 0x7543be85a90fda 0x5400c80111216)))) (q (q (q (w 0x754355880083ab 0x7443c585a90fda 0x8a600a80190022 0x11c40d7851d14a1) (w 0x16a43f683f9003a 0xc0e8878b0f06 0x5400c80110452 0x1e0c1a281d51002)) (q (w 0x5405088050452 0x2942001c0190022 0x171c3c6401188e2 0x7428e8010802b) (w 0x25ba050c18d031e 0x34640e8c4cf0252 0xfd41ce83fb0142 0x1e1a050c00307e2))) (q (q (w 0x12ec316878d1962 0xc1cf839d099a 0x2862a480a10f0a 0xe7c1ce84d10981) (w 0x16bc6b941d58006 0x2d2c24a84930052 0x9e42b285f50bee 0x32743be8c0111be)) (q (w 0x1e1c2e38ab10f0a 0x25fc0ea862d0f1a 0x2843ce81931a32 0xfc41fa83fb0722) (w 0x1e1a050c4a90006 0x8a631681d5868a 0x282116c4d11a31 0x156c26241d583aa))))))) (q (q (q (q (q (q (w 0x3464119c97f045f 0x1e7216cc4a90326 0x75416c837192b2 0xe741fd80a10452) (w 0xc1cf83f107ea 0x85c18982da8143 0xe7c1ce895883ab 0xa6c3bd42d98006)) (q (w 0x297a1ffc0a106d6 0x15c40e783a71726 0x1324394877d0042 0x30ac3e981d50e06) (w 0x2841cd83910ed6 0xfc41fa82d90f3a 0x44419f834307f6 0x1314094878f1846))) (q (q (w 0xc1cf839d0ab6 0x2af20eac3ff0c5a 0x1a8c3808217052e 0x30e40a0804501ba) (w 0xe443b582e70042 0x16a6264877c898f 0x1a1415785c5098e 0x1e1431e86250c3e)) (q (w 0x444094878f03aa 0xcfc2ad84c51846 0xe7c1ce83a10686 0xb643ce862d0142) (w 0xc1fd83f107ea 0x19420eac3ff067a 0x132461142d98b66 0x1df21d0c0030c5a)))) (q (q (q (w 0x1eec05083a11176 0x8bc088855b03aa 0xc316839f073a 0xe7c1ce823283ab) (w 0x8be001862d0952 0x75611781d50f1d 0x165c39a842d0785 0x237c5c085f50e02)) (q (w 0x45c3c685c71802 0xdac14b828b183a 0x12a41c8876b068a 0x2860ea87870142) (w 0xfec1fa83f1045a 0x8a44bf84c10006 0xfec0508d1907fe 0xe7c1f883f5073a))) (q (q (w 0x1dea050c4a90006 0x14a40eac78d071e 0xc1ce81290ea2 0x31c42fd84928453) (w 0x344439a822d8816 0x17ac2f8823d0e02 0x8be2e3834b0692 0x1eec11a83291469)) (q (w 0x2ffc4a080e5046e 0x25c11784570ace 0x23a400e81ad0316 0x2b9425483910ed6) (w 0xc1f883fb07ea 0x1e3425c8529067a 0x13243be85330a5a 0x8a43c783490696))))) (q (q (q (q (w 0x8f44a042298142 0x158c27c85eb0be2 0x14cc264877d0452 0xd241c8876b0a5a) (w 0x8a63c685c70696 0x8ce06e80e30d45 0xfd411484cd0f39 0x8a600183f107f6)) (q (w 0x12f408888e70ef5 0x8a42948003073a 0x31ba0eac1d50f1a 0x1312114c3df07c2) (w 0xe74473811112c6 0x1dec00181d5073e 0x1cc463841d58f1a 0x170c2c6428b8e7a))) (q (q (w 0x75400a8672852f 0x1e340fa877a802b 0x542fc81d505c6 0x542ad8786802b) (w 0x75426484ba83ab 0x18b4001839f073a 0x16aa1d0c0150f0e 0x1e145b984fb15c6)) (q (w 0x3743dd8c050ef6 0xe843be81cf1176 0xe443b58021027a 0xfec1fa80a115ca) (w 0x754262811107e2 0x18b4001839f073a 0x8a21d0c0150f0e 0x5c40bc815f1156)))) (q (q (q (w 0x22ba0bcc0030652 0x8a646684a71a62 0x1845dd43ff8562 0x1dec2d9806708f2) (w 0x27c409f84950932 0xffc3dd817901b2 0x1dac24584fb0a4e 0x6342b081110976)) (q (w 0x2b443c28191003a 0xfec1fa80a115ca 0x75426283a107e2 0x18b4001839f073a) (w 0x12ec2d480150f0e 0xc1cf839d03aa 0x7600a87870c5a 0x12a400e897f1a31))) (q (q (w 0x13141f883fb07ea 0xc1cf839d03aa 0xdc400a87870c5a 0xe741fd83f507e2) (w 0x543c38003073e 0x76042816c802b 0x1c3be8ae9130d 0xfd400a8b8f073e)) (q (w 0x28600183fb07e2 0x17ca0bccadb0f09 0xdc622e81d5853a 0x1c3be84d70141) (w 0xfc41fa8015171e 0x1e32050c00307f6 0x2e3c050878f1b52 0xfec1f883f5002a)))))) (q (q (q (q (q (w 0x2dda050c77b0006 0x128a1d0c62b09e2 0x172c16f43ff8216 0x362429582b7054a) (w 0x46c6e883bd05ce 0x135c3ce878f1a3e 0x1e340fa83ff09a6 0x1c3be877b0722)) (q (w 0x545c780a10f76 0xe6c1fa83f1073e 0x1df21c8c00307f6 0xe6c1c880070742) (w 0xfec00a8b8f073e 0x1eec00183f107ea 0x545c781790142 0xc1f883f507f6))) (q (q (w 0x5e43158aac82f3 0xfc41fa8015171e 0x2843dd800307f6 0x28626a869e802b) (w 0x2d1c13183650c91 0x5e632585eb0be6 0x12d2131c1c31219 0x18ac60743658bee)) (q (w 0xe6e34385088723 0xe861bb85cd14f5 0xfee07881010f15 0x1a6a1ffc0fd19f9) (w 0x369407644a381b6 0x5225ccc650e4e 0x6c5d884c78026 0x32ca284c46b1502)))) (q (q (q (w 0x13ec45a45a980e6 0x64c194884c8c3f 0x193627e85708c93 0x1a7e0fa829b0419) (w 0x2bea01cc03d0071 0xa6c635403d8372 0x1dae45784a68ea3 0x20da3bec5210939)) (q (w 0x355c0ec83750216 0x111c25e437590fe 0x143c00944478886 0x8f41b647838a42) (w 0xc342b9478d848e 0x29d406d80e10f1f 0xac41738935132a 0x21b445688370f67))) (q (q (w 0x46c05f88b503b2 0x192459947d9903e 0x30a4324c8990d1e 0xca40c6817504a6) (w 0x145c0f2864884a7 0x84c06c828104a6 0x2fc08d814115fe 0x1f6440f88b310c2)) (q (w 0x7d4433464983b2 0x33c106889908e6 0x5541408c290fea 0x218408d817104a6) (w 0x207c03381d91166 0xca4085813b031a 0x8340fa88a2819f 0x2bb404c80bb0502))))) (q (q (q (q (w 0x33c28785210e56 0x21843d780bf031a 0x7643ec881f1166 0x1182067c64900ba) (w 0x17b42f885b31b3a 0x1cc43bf87490bb6 0x81c21682310e6a 0x316c13284b503ea)) (q (w 0x3b425c832d08fa 0x81e03380610236 0x218432480cf027a 0x207c3ec82bf1166) (w 0x76443688ad0236 0x223443f80bf116a 0x81c10940cf86ea 0x1ecc45988610536))) (q (q (w 0x22d408d80cf109a 0x22b443681d9017e 0x8c643f8375111a 0x8c461c8dc11131) (w 0x1f6408d80cf109a 0x207c43f8375111a 0x8c603a8786819f 0x118601882538b0a)) (q (w 0x3fc324c7d71899 0xa0435c87ae8e57 0x9441b68967046a 0x5bc0ba8303060e) (w 0x5f43d746b9900a 0x97404f8941016a 0x20da04fc86d115a 0x5b418383231032)))) (q (q (q (w 0x27c0f3823502be 0x2bb4295852f089e 0x15b46168b490ae2 0x1ae427885210a1e) (w 0x2fc45a81d9100a 0x145c01c409f806a 0x1cac04f889909aa 0x3fc230881f033e)) (q (w 0xdd444680cf0f9a 0xb2c3a3403990fe 0x5d418182510676 0x6341ae88b502de) (w 0xb7a04fc03501fe 0x15ac4c08d3b0a56 0x2d414d844f041a 0x10943d780991166))) (q (q (w 0x2d2444c8aed032a 0x13c428b85210a1e 0x21b40188035013e 0x22d440f818d03b2) (w 0x6343244035817e 0x94c446803501fe 0x223406787cd006a 0xd601c887f06ea)) (q (w 0xe60b78a4102e9 0x8c204fc8af05c9 0xafc0f588c502ba 0x20dc1758c58816b) (w 0x1f344268c4d016a 0x2d643f8035019e 0x1af462d896d0e4d 0xac41618a75023e)))))))) (q (q (q (q (q (q (w 0x5241758837126a 0x22b405a801f0062 0x213406787cd03b2 0x2fc45a881f006a) (w 0x2d61ba888d10fe 0x33c3e680ff10fd 0x265453a809e8463 0x76445681110562)) (q (w 0x2fc45a881f006a 0x94e43f8375111a 0x223405f87471169 0x20dc3eb87cd05d6) (w 0x213406787cd04a6 0x2d41ba887f006a 0x33c3e681a90462 0x52a01ac035109a))) (q (q (w 0x2d602e8205144e 0x1d92067c53f19cd 0x3fc05042318772 0x94e28b8e328143) (w 0xb2e06e8bbb0925 0xc0e27d880d0ae1 0x1302191cb9d0e01 0x2f8c3db4375824a)) (q (w 0x4a1dcc1950326 0x1ad2230c9f3078e 0x1356273843b082a 0x1ad2273c3b31909) (w 0x662234c46f08d2 0x52a324c6f90db2 0x144435a46b981f6 0x2e7c31b8a628db3)))) (q (q (q (w 0x1cae39787310dfe 0xa2e0e78b4f0515 0x362425585930229 0x12ae6a0857c822b) (w 0x15ca029c053073d 0xa746e94747856e 0xd241a580908e93 0x1ece3958c708f0f)) (q (w 0x1eea3ebccb511d5 0x13446fe47d9825a 0x1e6466d81910f6e 0x113c23284671056) (w 0x1b6421c8cbf09aa 0x119433546d9882a 0x1f7e58688208cd7 0x135426883d51bf9))) (q (q (w 0x32c4299822e8fc7 0x2b60568684845f 0x20da3f2c62d06ae 0x143c41387e5045e) (w 0x1ad426d84e909d6 0x23a40c6879908ce 0x208c2b8856b0fbe 0x1354278844f105e)) (q (w 0x1f8c3db84a9082a 0x20b436c88351066 0x8bc335882a845f 0x2384469422f882a) (w 0x19ae1a2878689d3 0x1e6402788ab0165 0x1f5409981910262 0xc5c32a4787831a))))) (q (q (q (q (w 0xba41738c5b0bf2 0x264a18bc93b03ea 0xbec00f831709ae 0x208c0fb87870f6e) (w 0x63441588211052 0x3540af81670222 0x6341ab818b0312 0x20ac35a8571087e)) (q (w 0x13c422785170a1e 0x1c413841509aa 0x20d4334822f1052 0x356410882d0db2) (w 0x1e644db84670d69 0x209c20a844f148e 0x13c41178829000e 0x145c41540d581aa))) (q (q (w 0x1c41380d5062f 0xc5a06ac22f1052 0x209c06a88371c26 0x113c1178829000e) (w 0x119435a40d589e2 0x10f421c84e8845f 0x10fe2e38e44862f 0x2f3226ac9b7104d)) (q (w 0x156435a44e99696 0x26bc35a46d98aa6 0x124462985d48f0f 0x1f8e3168ce28923) (w 0x1fc624985d90929 0xcbc59d8b8d0d69 0x208465f84cd0d1a 0x4445bd8892865f)))) (q (q (q (w 0x201c65f81f51b12 0x21641e38833105a 0x1a243f147f7997e 0x1f543fb8837100b) (w 0x32fa3fbc821197e 0xe62433c82115a2 0x1fc2457ccbf191e 0xa2c69f85fb0ac6)) (q (w 0x4a463c47f1839e 0x34fc2008786918b 0x14b429987f10ace 0x1fdc4578827071e) (w 0x201c254882f1046 0x20cc197882b105a 0x32fc433883710b2 0x160c52e47878c8e))) (q (q (w 0x6b405e86790b1a 0x16c43cc8807105a 0x17c42f58281053a 0x159c3f847f7900e) (w 0x31c42fa86710a5a 0x1fdc22b84510e56 0xf7c1ee83e1104e 0x20dc42c87870992)) (q (w 0x20b4197882b10ce 0x12a441788231042 0x20cc3108647197e 0x10c408b82e6865f) (w 0xa2c24b85fd0b26 0x73c27989470922 0x2a9c5058bba87bf 0x2ffc249802901ba)))))) (q (q (q (q (w 0x2d3c23b81cf07be 0x208c2c185970516 0x132441384a9105e 0x133441587b70326) (w 0x20cc1978cbf09a2 0x7640f8428b905a 0x16c43c6858d1896 0x286c2f6836b05ea)) (q (w 0xa2c1ee88070536 0x73c310882f105a 0xcbc26887b70326 0x20ac26488271066) (w 0x7c63238cbf099a 0x15bc145c4f3147d 0xcf46fa85e70fbe 0x1e645738cb50d0a))) (q (q (w 0x18b431e85c91aba 0x171442c8837105a 0x1edc0c981cf03e2 0x1324268882b104e) (w 0x12a44178823099a 0xcbc1ae8621197e 0x73c14541f19066 0x179c413856f0ae2)) (q (w 0xcf432c836b0732 0x16fc65a86851342 0x18b4254882f1046 0x18f4529882b0b92) (w 0x17144168859106e 0xa2e419832f197e 0x13c43428b690cc9 0x18f42b785710a52)))) (q (w 0x1a1427889b287bb 0xdac183833d17be 0xa2c1ee85e706da 0x18f4316835d0c42) (w 0x216441b8a531056 0x20cc1978cbf0b8a 0x517 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1335409),(2,17614035677211269466238532514847277060),(3,712789),(4,32947139582506186584784942),(5,26643054691),(6,1805979735667294212),(8,1013430876867133585),(9,119860593524869),(10,80273342496881),(11,119860593524871),(13,119860593524883),(14,6936754982421592703121),(16,17593863946245),(22,274855635860936928313903366196),(23,73752444949314405293146245),(25,7674732831760427630725),(26,139649050722388),(27,51683154124822),(28,623988277804270929959900577932),(29,7342691439533838475398),(30,7637821338010592051336),(40,6494006103054195196039),(41,549710667370018332317368524932),(42,77380661263193894158614688),(44,999908531435151495),(55,9408965512751395758175),(63,216195324652478471),(68,6936754982421592703109),(72,32038895677780574549164076),(77,2150173131189928839054456693186604),(79,38085074315868360040349718),(80,123709353918617),(85,1135026966690889852),(86,77078245480477031539146906),(87,122106193763040056035655730),(90,534838459649439110713926000649),(91,62870636553997930703454343),(95,16980287575),(97,508942496182009897),(98,418881500093194260),(100,68726054076475),(101,106113677393944),(103,9076811514592278274198),(104,534845714200535078296043438132),(105,534850247008244319655849689222),(106,121510062096436),(116,77380661294707545201705110),(118,25389877416323669033009156),(124,14647097636781151133702),(138,38387453520383686658809878),(143,47832111587335),(144,10256777048638680662034),(163,119860593524776),(173,5608377720134768689176),(178,77077323003654061233012889),(188,2535605767862188534773082482966561),(190,563003284902903825),(191,4685981960860659458085),(192,508950742586228783),(194,572019281995980887),(203,963853893275631753),(205,2662693),(224,9076770979996205498505),(227,117112082473108),(228,27381252195),(229,7674633752568625463432),(230,1134991228871409788),(231,508960089911697440),(232,123709488152729),(233,1368198),(234,508966136889810961),(235,15101255893),(239,1315075283132653572),(240,1315079681447600132),(245,98967590576260),(248,139102785011764),(251,6912925703),(255,10847144907794660253702),(256,119860794368040),(259,11510719344381012528786329054284007761063656423433),(260,119860593524838),(261,138554371711148),(267,14905478176593689411616),(269,9261364524271848161428),(270,1918569481602930360324),(272,1148557006153965730),(274,1806001728584532012),(275,1135012671898681519),(276,20937876497283978215624461402648027158),(277,1148517422460141730),(278,6612337910546116370023561327919181),(279,8302016732800721780788),(280,7859051647112750104709),(281,14942245541958624911366),(282,102266259734690),(288,508963388110798895),(290,572024780225306694),(294,62126769430560),(295,936845489315389480),(297,1013431976244936864),(298,69826371084375),(305,77077323035185857238147225),(307,3355828239),(309,16912310364),(313,1153060607593136290),(316,69826370846742),(318,1958031),(322,14610298719827592028177),(324,2150158271677774314969489882882095),(325,1139509669220745248),(328,9408979019704336638114),(330,152464114477142015958780054190553332850734),(331,76171329664755287394189476),(338,68726725247027),(342,508950742452011053),(345,2150158270771006118239079124811820),(349,810731503327289365),(357,227806659927785096856752668676),(358,4685981960860659621933),(359,846777897163456660),(364,563017031214661709),(365,1819512527936544812),(367,309519165997544756919495245870),(381,810732055700734004),(382,87046828264671275875835928),(384,1315111018065862660),(385,563003285440143392),(386,1022421581635739802),(395,77380661294731738014687439),(398,7121289988698641997972),(399,119687825601463185150787625),(400,106115557081250),(401,2576128492272046993798201285656620),(402,139100905914530),(406,51682885181459),(407,139100301033524),(410,9445872477612233072813),(412,123709488275637),(424,9445881522749001294014),(426,69825297276990),(428,140200551743650),(433,9445881505701805949078),(434,67625804152854),(440,508966138030661649),(442,74356907868128918665109651),(443,62128782958640),(445,9445746397715535364256),(446,436884902143926289),(448,77681453772958617790742664),(449,123709890871443),(451,2150158270771006118243477641109550),(454,10805444672),(455,572019281996005417),(456,8117553797861740028052),(457,123314603001751481291939888),(458,262474421489161483201370275844),(459,32039670540121858879045636),(460,14765711573),(461,9408979012007554146520),(462,896305396087570564),(463,950348591616016516),(464,572025879736737840),(466,572019281996005441),(467,178125984538628),(476,6641444913015064789025),(480,56630687506439),(481,1468220762757849094),(482,1468229558850871302),(486,8191327264457945718919),(487,16040706222),(501,10805051408),(502,15053020595190753755202),(504,923326993851793540),(505,56631426015279),(506,932334193106534532),(508,508942496181723153),(509,7896021699202881994838),(510,7969952807728494854277),(511,8301863595016805597320),(518,4685972942114318180374),(520,139100905013300),(525,9002984002601856114836),(535,33551602663466231138934790),(536,15089819494548301324294),(538,10847144917140509089798),(543,572019281995808830),(547,1076479072627450006),(559,572013783363928089),(560,981902929958592674),(561,120960574496916),(564,8302016732799110881332),(575,14757800630218742456338),(591,990910679573102740),(593,118779396986059571631013892),(594,959350843269759088),(595,4161183766),(597,633893310382759229058416877628),(598,1787976885251268612),(599,572024227046481959),(604,26297235908859489956184068),(606,999917878962077846),(609,140202229817479),(611,8043708269820587851889),(618,1148538313583001652),(623,1157565304919687264),(624,9335178535360133824705),(627,1013428677710028948),(628,56631425908743),(630,9445746396066468855963),(641,62129655373872),(642,2515281263461055152098503842873376),(644,123709689569486),(652,1153045214095073440),(669,77380661420849020188287110),(670,15053110669932885622862),(687,876624),(697,262463237744544753136515039236),(706,14295441555),(708,1148541615004549232),(709,140754468642997),(711,7637744768020833747080),(719,1148555360443424943),(722,7181492262),(724,936836693155217543),(725,2535563669437339004807910449528836),(726,292768064666509353),(727,212951378866001688197838577670),(733,1639371844329504812),(734,1639378441399271468),(737,138554371571884),(746,3911115110478942609412),(747,906210496653181138927253831743),(748,3911115110478942609429),(749,13503584176538181550126),(751,116004181540884),(752,123709488226454),(759,106115691282594),(771,1022438075987951764),(783,9372080965826292457557),(797,999887088273965119),(804,262472304688200871703444914192),(806,563003285104599072),(814,6493974574008512905351),(815,37936372719621),(817,1153060608667254972),(819,382838957635182617),(821,4685950410921437724716),(828,12080947341),(830,73752813663472761250160660),(832,1153061708313116862),(833,131401304367238),(843,8301755493232384573575),(844,1751936540138848260),(845,1769950938648330244),(846,1787965337157812228),(847,508963387104108580),(848,1751958533056086060),(849,1823994134176776196),(850,50583239294995),(851,1842008532686258180),(852,959366236499771539),(853,139103322169537),(854,7564047865917767483525),(855,144295842390971137499199861702962712723460),(856,3318025),(857,3350793),(858,981897982156111924),(859,9003074081740289376397),(860,7969714099905612546181),(861,1260136400556353030129405377748824362762518532),(862,3099161102320341663748),(863,3252501),(864,532371647400013275798445359238),(865,3318037),(866,1071978770997584007),(868,1148557008301646014),(869,1747420847360221188),(870,3350807),(873,572024230469156911),(874,140754468946125),(876,1004420928095289396),(879,3318049),(880,1842025026367455248),(882,95669055668379),(883,50583239565331),(884,88255606456289570089910276),(886,3350821),(887,828746454142197769),(888,9335043388883439091857),(889,3285287),(891,572024227247915055),(892,1769972931565568044),(893,14352044320389790793794),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(900,1157564200911634496),(901,14295908505),(903,1576329145255452749),(905,105561505751093),(906,3350845),(907,9445881522747592081561),(910,572019282331312175),(911,9003074081741430235269),(913,77379554490087315038904480),(914,3252549),(915,5838979091),(916,3318085),(917,6632662411320140293001569326694466),(918,3187015),(920,3252551),(921,140204712927420),(922,3318087),(924,14794766178158820032578),(925,14942340130748496445506),(926,14610298737421724516418),(927,990910129817288885),(928,123709823819986),(929,9335178524913699397813),(930,1148557009174118593),(931,262463237486290336104581316612),(932,508929300431577105),(933,140204712927425),(934,1112492474403037332),(936,4612194960923569856553),(937,60480387678248),(938,77078245480477031539146902),(941,572019282331172911),(942,3318111),(943,4612109407376003186714),(945,1338799984786681399450123550998534),(946,7231862348606625349765),(947,9371594577066536214561),(948,563009333223759925),(949,311992928795593607100215164950),(951,68723839246356),(952,3285357),(953,200665972908036),(957,80273342496808),(958,9002984002601856114884),(961,121510330744965),(962,1134987379439861884),(964,80273342496880),(965,963850593599782998),(966,59927746158624),(967,20771337532983820851159295846537904132),(969,15053034108739421585474),(970,37783101318059662709923844),(974,1008926177124515936),(980,563012081197621296),(984,9335065928322052685958),(985,172882219972604732199567167914137377931330),(989,810728206269186100),(995,563012080190865453),(999,37480722203628425615786028),(1001,563012080190726176),(1003,631414709962848949953109344308),(1004,7932910682650155450420),(1005,9445746396616225054880),(1006,67623992074276),(1008,14905446628856040955950),(1009,77380661434342776170356898),(1010,77078245372386792392884378),(1011,77380587377136758049489041),(1013,18777495598732707710884520402788663328),(1015,8264952076524132671509),(1017,4685909894469454929945),(1018,120960574963860),(1020,7969952796733042827324),(1021,15089733919008555704326),(1023,436884902009765913),(1025,885524789128048197636),(1026,9408979006508989161634),(1030,68725181653069),(1036,563000534983155748),(1042,2150098844208105591415719610859524),(1048,1099002567046570021),(1053,2150098844208105591415721020260358),(1059,4686035998007666155573),(1064,4026966036),(1066,959350843269759016),(1068,98964570234932),(1070,508966136889974829),(1071,572025878461669447),(1072,508929300297359377),(1073,604171565363247440830805516309),(1077,67627347927078),(1079,2535563671855448907461402672087084),(1084,38085074315869460290175015),(1091,103915996954786),(1097,572019281996005414),(1102,9445602263833815302289),(1107,68725584339004),(1109,869296994543485073),(1115,9445746397715736731808),(1116,1139548160517644476),(1117,382835107532316694),(1118,101167217877125),(1119,69827377741886),(1120,51682885672982),(1121,20937491084451323974811396770854281238),(1122,972895727280881809),(1123,9076770979995400183955),(1124,631417429234187251788138356884),(1126,46733271146521),(1127,73752334178765874249744537),(1128,1098984424098644121),(1130,56629546762262),(1131,563017030140862524),(1133,936832844864536709),(1134,47830903496724),(1136,1153061708313116883),(1137,8254898198),(1138,51682885394454),(1139,572019281995571222),(1140,508960090381033489),(1141,9408839395470833500310),(1142,1148536666665402521),(1143,846776246486589580),(1144,954847243776589908),(1145,572017632728301606),(1146,9002984002601855647877),(1147,972894631594729605),(1148,1148539963320828054),(1149,508942496047505425),(1150,120960574963893),(1151,7969862735735947444360),(1152,977380085454241844),(1153,9408979022452780179644),(1154,262472306053458114634320543810),(1155,279808000370424893023302664236),(1156,1148557007965921461),(1159,1148541614803321025),(1160,37480611406061045989883948),(1161,119307280056404),(1162,119307280056406),(1163,7932847631706153353351),(1164,2679079),(1165,69826371108947),(1166,314474250589892651970080489516),(1167,833265441161150488),(1168,9003002018649834406093),(1169,262463238002884740209226858500),(1170,37480611406061045989883941),(1171,65894242622850079749456006),(1172,123709487784071),(1173,123705863176232),(1174,9408979022453115945148),(1175,77379554490088964776173728),(1176,25994340200031293565616132),(1177,990910679573176468),(1178,3557064724),(1179,5132068673494926788620288161873952),(1181,833250047998459944),(1182,139642339319848),(1183,689132664120836148),(1184,262470492037476332793191841836),(1185,139100570427539),(1186,968383332164452484),(1188,9445872513898734166197),(1189,2576128482901506729126833940480006),(1191,1148541612990840974),(1192,1153060609606779061),(1193,436871705521209361),(1194,972861642219094152),(1195,84122639433780),(1196,1148541614467727558),(1197,1022418282630906004),(1198,1153060607593439420),(1199,633883637795520633611060773009),(1200,1108004270019068039),(1202,138545646542934),(1203,436884902009708561),(1204,9297843613625530097688),(1205,436871705521192977),(1208,69825498669118),(1209,9002984003701568602245),(1210,1103503968993730758),(1211,9445881507353825247385),(1212,1013431976446238880),(1213,1153060609606820021),(1214,572010484829003798),(1215,84122774044758),(1216,508966136890007593),(1217,981902380739707084),(1218,118761551667348),(1219,118761551708308),(1220,7932820611758193541265),(1221,572019279445434400),(1222,88515048603696),(1223,69827377725500),(1224,69823350849574),(1225,972878685320454277),(1226,4026966052),(1227,414377898989232148),(1228,8302021240249244057760),(1229,55616491349509745386070151),(1230,2271904730338006202848682145497134),(1231,1148541614803132566),(1232,9445881522749001547998),(1233,1787965337627713540),(1234,17614360195767043513140630773060124676),(1235,103915929772164),(1236,572010484829143110),(1237,69823350833184),(1238,1013430876934627473),(1239,16980336855),(1240,4161183782),(1242,6789122479188201341063),(1243,17114554581),(1244,69827377856604),(1245,69823350874150),(1246,12818202662),(1247,9445881489759759892633),(1249,4612122903329531928601),(1250,562985691106377760),(1251,37783101264002721608179737),(1252,1148555905367113890),(1253,572010484829044761),(1254,563017031214440493),(1255,9445881507352281546914),(1257,562996687028002841),(1258,123615875086324775648419849),(1259,139103053660200),(1260,12416385077),(1261,47834259308569),(1262,1126006022332702901),(1263,4612122914324849532953),(1265,563017029805252677),(1266,277331515939624790701357154348),(1267,990895284665188492),(1268,46732801245209),(1269,414377898519330841),(1270,58035080732369272485249049),(1271,60480052248614),(1272,563009333223923732),(1276,77380587498732848476881044),(1277,140202498285778),(1278,139102651064468),(1279,8117414157133347430533),(1280,9445881522748867059900),(1281,14610330271413866733609),(1282,999903581619536019),(1283,563003286044188704),(1284,7895855029175781105673),(1286,932333093527847048),(1287,9445881522749001547966),(1288,963876433934598160),(1289,3557081110),(1290,5570347030),(1291,47833453740054),(1292,21104029996757999467943174895263260718),(1293,508942496047636512),(1294,238708374114467845),(1295,990909028627644563),(1296,7674638263316085088398),(1297,563000534983155732),(1300,120960776315013),(1301,508967236401504301),(1302,1144031959606616104),(1303,58337681405932864185581713),(1304,8052379075887457743594241323638805),(1305,990912327162527892),(1306,135802438254779),(1307,972878684850667668),(1308,62871226944392128122421384),(1310,563017031214342189),(1311,311992929939422362203222278210),(1313,1153060607593504956),(1314,563003285440167968),(1316,508960090381361169),(1317,436900846203306001),(1319,1010196855158174857030877593632),(1320,1013430876867526816),(1321,1148557009174143191),(1322,292756517445337105),(1323,60480052420678),(1324,117661972725812),(1325,77379074744119415330734096),(1327,123314603042287727034376258),(1328,62129655373895),(1329,572024230469492830),(1330,8117414164280642797713),(1331,56628204609558),(1332,633901773896676362166604251298),(1333,12027628455864977121286),(1334,2150098845719558045365482201071620),(1335,60480052314153),(1337,604180027954741832651149353093),(1338,562979093835259945),(1339,9445746394417000456352),(1340,9445872500154570481824),(1341,69827377872990),(1342,9445746394417134698656),(1343,184661330094096391),(1344,123709689569415),(1345,1130522268155822230),(1346,1126004373065261234),(1348,116556756279380),(1349,9408852906269715513494),(1350,1143993478645424169),(1351,9445881505696973373481),(1352,238713322386694149),(1353,9408852906269715611798),(1354,572019282331623472),(1355,1148540514352070696),(1356,9408965512753543241791),(1357,79169199677481),(1358,8117414159882596286597),(1359,684626311486185496),(1360,1071978770998018193),(1361,1134986279256465449),(1362,954842291477291049),(1364,572013781887393833),(1365,73752444949314401467441285),(1367,864770297587703849),(1368,69827377872958),(1369,972891881875767367),(1370,391835709717291015),(1371,1130537662727880868),(1372,47833453633555),(1373,2324505948611653345288),(1374,508967235126427693),(1375,7584178224),(1376,4094124070),(1377,968371786755506323),(1378,14429888659),(1379,6912614447),(1380,1153060607928680610),(1381,4160954387),(1382,53332421550148),(1383,572010485097603104),(1384,140204712845505),(1385,47833453936665),(1386,37480611392548597437677612),(1387,8191210140627239051399),(1388,1004420927289540672),(1390,56631426072617),(1391,9003002018649834406069),(1392,1148536666665402575),(1395,16980222097),(1397,21103786620222155856239404744622260228),(1399,936845490254913669),(1400,9408979023552426025150),(1401,1148538315932745878),(1402,130299712094288),(1403,1139534415212847257),(1404,69826572509251),(1406,123709488275664),(1407,47830433693704),(1408,7584178256),(1409,572019282331623504),(1410,122060287959175),(1411,32040297760945562395926534),(1412,14314961665113761153068),(1413,37782916774043436552929324),(1415,17614096554156082120664081284723015724),(1416,38085074315869460290191404),(1417,8389484636),(1418,139102516609205),(1419,120960709206197),(1420,1153045214162182297),(1421,972895730905170070),(1422,68725651243067),(1423,9408965508355497582782),(1424,508963389318750249),(1425,69827176046639),(1426,9335151509363719110844),(1427,69825296998447),(1428,9408979022453853921468),(1429,38387564236863727164506116),(1430,14430150749),(1431,1382790495990665293686189290620777462394667014),(1432,1153061705292939440),(1433,633902074024950215651345022992),(1434,262474119257666047147430453287),(1435,1365167157742242177030),(1437,9445872500154771898583),(1438,1108007568553975958),(1439,572013782223036457),(1440,3288719382),(1441,27491079413798),(1442,7969961814928219381896),(1443,68725651152941),(1444,68725651284027),(1446,382828510462550021),(1448,1135029716073300092),(1449,37480611392548597437677605),(1450,168797668150216573936684183442075429158916),(1451,999919526551486614),(1452,8523702366),(1453,9445881505703953678511),(1454,1639378441399410732),(1455,238718270792957957),(1456,1157565308946219072),(1457,1157494381789184064),(1458,134702322122836),(1459,9003002018100078477460),(1461,572024229395554336),(1462,572025876515348512),(1463,25389877416324768745963524),(1464,108312969494662),(1465,22542136057863),(1466,22542538678277),(1468,311992929976338370547801489474),(1470,972895723387936791),(1471,572024229395554366),(1472,69826370846779),(1473,292747721150963720),(1474,3579082729299831693337),(1475,9445872500154771898528),(1476,14905446628855839596585),(1477,69827176546369),(1479,981902380337037398),(1480,118761551470739),(1481,50583642480708),(1482,572019281593229374),(1483,1837515932202229766),(1484,999917878961037335),(1485,120960574849177),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1488,1004420928631717972),(1489,1004420928095387712),(1490,906210194089666827543604756526),(1491,68726724984891),(1492,123615875104352918053109764),(1493,9076798001593969074199),(1495,1013430876934627488),(1496,119860593524848),(1497,118211795656837),(1499,562985690770808864),(1500,1108004270019068111),(1501,342311506039324676),(1502,4501505510174120886311),(1503,9445881521099733975246),(1504,8117490733720645304465),(1505,20771479616315401206964439781539463174),(1506,119688268305298858082418720),(1507,1468220762757849127),(1508,4132561606656395673604),(1509,56629211316271),(1511,17614360195764927892965315670062546948),(1512,11953904540962991472644),(1513,10773132748769539981316),(1514,292766964148019217),(1515,1010196854899879905402200621122),(1516,1148538315999994054),(1517,5172623582532897679568312717508646),(1518,563017030878896181),(1519,76473561164705937688625340),(1520,9445746397715736682656),(1521,810732054760554512),(1522,572025879736934494),(1523,572010484829118496),(1524,1139532216055480360),(1525,7969822201690503454853),(1526,8117526762517664243845),(1527,84122774044712),(1528,9335065929974743072916),(1529,14765695129),(1530,508966138030718993),(1531,7785255666367503343748),(1532,106115020243097),(1533,8191286718314249896081),(1534,7969822190145161461895),(1535,262471096758649569834780794900),(1538,9408979010356340236450),(1539,7969822190145161560199),(1540,7969961814928219381908),(1541,26391030702085),(1542,9297848144166145523836),(1544,9335065932723455115348),(1545,292768063793922070),(1546,9076770979996407218326),(1547,99515802632232),(1548,120960776315028),(1549,140204712829121),(1550,262463238002880236610539167766),(1551,4612122914325990383641),(1552,999917878962077875),(1553,609133602681357510002217107588),(1554,101167217918085),(1555,5132068673496107380231658717814817),(1556,123709823819924),(1558,563000535318634528),(1559,52232909922324),(1560,38387158331941709458644996),(1561,77380661434355422500454590),(1562,68725986992195),(1563,7933032301282316206230),(1564,436884899660742676),(1565,9445746397716005191833),(1566,67076786634805),(1567,8187830325),(1568,1153060607929000129),(1569,990910679573217428),(1570,117660629770304),(1571,2550317075),(1572,8302034753247350751377),(1573,37480722275684918933962796),(1575,7859123705255805616180),(1576,140202162692249),(1578,722976025442998593239973699588),(1579,972891882010124421),(1581,5838782483),(1582,68010121088617062100770900),(1583,292763115857379348),(1584,6912761897),(1585,5192923324204827137579403676155928),(1586,67),(1587,1153061708313141438),(1588,37783470270965980770877486),(1590,51682885386247),(1592,12027772588649064611918),(1593,1139548161054449852),(1594,69823350931504),(1595,2150150837085292667578302660231172),(1596,972861642219094161),(1597,1153060607593390268),(1598,10773362438398051155972),(1599,69827377741889),(1600,9445602261634255159359),(1601,119688268305299409180672066),(1603,9445881507353825247377),(1604,9076798002144061571207),(1605,9076798001593970114695),(1606,139103254085719),(1607,9335047913926496256052),(1608,69825095983126),(1609,572024230469492801),(1610,16980304085),(1611,572025878663061569),(1612,139102651064525),(1613,508960090515251217),(1615,6308945939),(1616,65289078619650184027750548),(1617,3099161103420054618116),(1618,118761685901447),(1619,69822545518633),(1621,79172421034033),(1622,15101255815),(1623,15101239444),(1624,572025879736934462),(1625,7674566190327542120583),(1626,9408843898519966613556),(1627,120960574726297),(1628,9003002018649833898131),(1629,534838459649385091711076327509),(1630,118761551200403),(1631,139102583685172),(1632,292763115857453076),(1633,9408852908469007327386),(1634,1153061706366836926),(1635,62129789599789),(1636,1013431976714764496),(1637,1013431976446263501),(1638,69823350874134),(1639,572004985794371609),(1640,9224385468831423414426),(1641,508967236401635369),(1643,123153825849411),(1647,7181180969),(1648,1139531116745236676),(1650,1108005919353659542),(1651,9076798003793396162710),(1652,508960088569397265),(1654,7969822190145161576583),(1655,436896995362414609),(1656,56628405936150),(1658,269902968640626434002379194434),(1660,97311141642300),(1661,69826370871318),(1663,1013394038865428625),(1666,7969930297429825036421),(1667,51682885287958),(1668,83021651624001),(1669,9335151503864684380324),(1671,65289927187903518518485139),(1672,314468809833471633322033012780),(1673,9408852905718483189922),(1674,15089819494550180372486),(1675,563003285440069692),(1678,51682885484569),(1679,463918595072925721),(1681,121510330744944),(1682,972861642084778119),(1683,563017029805056045),(1684,6789122479188201341073),(1685,77077212323189069018562710),(1686,9003024536647971258573),(1687,959348643239854120),(1688,563000534513369133),(1690,572010484829167641),(1691,65894242622850078675615876),(1692,4686036006805369921598),(1693,62127776063527),(1694,972878684850651272),(1695,307043285955867485617433182274),(1698,2576128491667288936085707345477676),(1699,959382181498790021),(1700,855786744276238478),(1701,572017632124526614),(1702,604181237950387025266483576980),(1703,53332622811168),(1704,73752592523240603670225044),(1707,14430150804),(1710,76473782561602588071436305),(1711,121502545199184),(1713,9261373532570748764310),(1715,9261373532570816012438),(1717,4686036006804967399511),(1718,572025879535558743),(1719,828746454143238280),(1721,1918569482702643314692),(1727,14905446628855973748768),(1729,28412966872728175315566596),(1730,8154433770812364849288),(1732,60480052051990),(1733,60480052076566),(1734,1098999269653364889),(1735,7181320242),(1736,262472305979671137239970709570),(1737,163426221028544491710826299398),(1738,7969862734087149789317),(1740,572024230469533775),(1741,68723436593188),(1742,119687567288493311217205314),(1743,13503521126143398363185),(1745,120960574496901),(1746,47832916992025),(1748,463918593932075033),(1749,563003285440184340),(1751,572025878663061566),(1754,32040297801484556246286402),(1755,68726724976693),(1756,56629010014249),(1758,572019281995890736),(1759,8523726907),(1761,56628070391816),(1762,572018181947047958),(1763,68723436593172),(1767,508967237542346769),(1768,51682885287961),(1773,47830433603591),(1774,549493036447842323),(1779,68726725271643),(1784,15089914069593136472110),(1785,2150190453584401461496005454520324),(1786,436884902143983641),(1787,1319612968828518444),(1788,68726725238869),(1789,46732801286149),(1791,122604069830694),(1792,972894631460651144),(1795,69827377856572),(1796,69826371108929),(1797,68723839246372),(1799,8523595835),(1801,572010485164728400),(1802,12012994598),(1803,17614360195764928003663795611616092181),(1805,262463237744553761984097738756),(1807,563003286044237904),(1810,4161232934),(1811,572024229798355023),(1814,14647012049694654365700),(1815,69826370871355),(1819,262472304909615844883737878544),(1820,69823350931488),(1821,7305658333200229924999),(1823,563017031214809165),(1829,119989097627484737488863255),(1830,119989097627492434540044326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2595268 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a457384610979 0x64c3db855b135e 0x1f546ae87990516 0x20ac31e81f10c42) (w 0x171442c883714a6 0xa2e419832f197e 0x12041cc8ae1191d 0x1ad21eec1f1197e)) (q (w 0x35743cc851115ce 0x20cc197863d0c42 0xf7e0f88cbf15c2 0xeec2cb85fd05c9) (w 0x1a1425d8111067a 0x7c45738cb50fae 0x1e6465f862d0516 0xcbc31e86211aba))) (q (q (w 0x2a821f0c82d1066 0x1f5465a86b508c2 0x18f43108d5d0f32 0xf842438833065e) (w 0x35743cc8ae7197e 0x20cc197863d0c42 0x1246573879887c3 0x11841f1807900a5)) (q (w 0x124c1d18491196a 0x14441ef84730912 0x32fc3ea84f101aa 0x35743cc882703e2) (w 0xcbc1ee863d0c42 0x2aec1b540539066 0x2f8c40387b70536 0x18846ae805d0772)))) (q (q (q (w 0xee6419832f0c7a 0x11440c6878d0f9d 0x334c05d85ed08ae 0x136c40382770536) (w 0xf8c1e38461079e 0xa2c0f887d51046 0x18f43108d5d0f32 0xf8413e8833065e)) (q (w 0x9f63238cbf0772 0x1f54230848713f5 0x2f7a1dcccbf00a6 0x177413e83250b0e) (w 0xee45ec86b508ce 0x32fc0f8835d0faa 0x18846ae87990ac2 0xf84419832f0c7a))) (q (q (w 0x35743cc8ae700a6 0x20cc197863d0c42 0x9f613d8ac880a7 0x20ac52982910d91) (w 0x14e65f87d500a6 0x10fa148cd090979 0xa441dd882d068a 0x14c41b8e090a52)) (q (w 0x20cc19781f10516 0x1ec5fb4053997e 0xa2e2eb867483e3 0x29ea148c0711965) (w 0x263c17a8651005a 0x15ea016c631117e 0x124a192c57f01aa 0x38e2197c0e3072e))))) (q (q (q (q (w 0x64c01643b98326 0x121407b87f4805b 0x1b641d4877c879f 0xf2c26084bd0c06) (w 0xf7609784810992 0x28a21efc1031555 0x1a2c19243e18a2e 0x24ec47f43258a8e)) (q (w 0x15c31d44919042 0x3cc2fe87bb05c6 0x7d40a5859b0206 0xeec41084910352) (w 0x12464ab895480af 0xf74260c109189d 0x4bc3ec43dd9aae 0xb6016856c8af7))) (q (q (w 0xee24e803b09dd 0x30741dc823b06d5 0x2d9a277c193068a 0x24c05c45838c4e) (w 0x22ac19089e68173 0x190c5df4587854e 0x29a413d89a08baf 0x20d213dc63d0cfe)) (q (w 0x171c47945e780a6 0x384251463b868a 0x27342fc8a748947 0x38401189348cb3) (w 0x11b42d44675943a 0x22ac1a78d488db3 0x1adc211434f8342 0xed404184228d6f)))) (q (q (q (w 0x12542048bba8107 0xc3fe477d892e 0x1e1e00a87888007 0x7a400983b71a15) (w 0x147c33247898c52 0x3d408387868faf 0x1ef400387be8fb3 0x1fc600388108fbf)) (q (w 0x2a6c55747f7901e 0x11dc27b875e8ffb 0x3cc08183f48ebf 0x141c289814687eb) (w 0xff626b83fc90cf 0x1954004c2f50011 0x12cc13285f70ca2 0x22be08d8d1d1ba2))) (q (q (w 0x1160238045142d 0x232e1e289190869 0x266a469c5f91321 0xaf400a48d9824e) (w 0xb3c31481e905a6 0x8402684b8802b 0x46c56988dd05d2 0xb9421a82e68973)) (q (w 0xcbe1978498886b 0xc4c1b3823d0ca5 0x22fc1368a7a91bf 0x133c29f857e91e7) (w 0x242e0af818891ff 0xe6a486c5151821 0x42c260439b8a82 0x6ce0d989fe8983)))))) (q (q (q (q (q (w 0x233a48cc4d91631 0x189c6c648cf8c56 0x1c7e314871e9273 0x59249dc4d31a59) (w 0x6bc00841658386 0xdd624483748023 0x1f5a18bc557062d 0x157469547d78c46)) (q (w 0x25362d08c4a928f 0x22118c1090461 0x13446540098b42 0x3a600180e89197) (w 0x161a4aac63d18e5 0xd0c60945878372 0x87e10f828892c7 0xa52144c4d11941))) (q (q (w 0x2c4c5e2421f843e 0x16be63285ae852b 0x24ca0bccb0102f1 0x39441a493381ee) (w 0x2c4c2ec496d8f96 0x2f522ecc493092a 0x36d4300496f8626 0x90c4ca499b9b1e)) (q (w 0x26e24d0c3151c0e 0x1bec3a782df0a02 0x1d3e6c889b88a03 0x26ce31984dd0ca9) (w 0xe40ba8251007d 0x20f2128c4150826 0x2d0c10649c1988a 0xbdc17a82e493a3)))) (q (q (q (w 0x1b6604386d893c3 0x17bc190808502e5 0x142c61d435386a6 0x1f6e34887da93cf) (w 0x4fa4f9c0f71971 0x29f24fac06701c6 0x21d2391c5490e46 0x24124fbc007017e)) (q (w 0x27dc44149ff985e 0x15e423282089417 0x282c28e81a5135e 0x151429f8208942f) (w 0x282a104ca0b142e 0x6944bc4a178a92 0x8261048a17143b 0x82610484cd1415))) (q (q (w 0x29ea42fc42d10bd 0x2c3a50bc42b0852 0x19444f082470b66 0x2fc4074a258caa) (w 0x9b42ce4a27903a 0x67c5ab4a3b84ca 0x24ba523c5551483 0x4a4445492f8a86)) (q (w 0x18ee0fa863a949b 0x19ca35cc07b0d71 0x2640194a5d91a6 0x29a60fa88d48067) (w 0x3342538c97908c1 0x141c3a04a8782c2 0x6443d64a9b8906 0x86419f8c1c954f))))) (q (q (q (q (w 0x134446242238446 0xbf617e85f0918b 0x2b632181610159 0x29ca555c07b1819) (w 0x54c0e683df0c3a 0x10c02243df829a 0x200428b8d50808b 0x225c0d5862b020a)) (q (w 0x18ac08283de94e7 0x52c3548aaa87bf 0x10f447046a9820a 0xf8c20a86950156) (w 0x12cc45a83bb0a52 0x11cc241897d096a 0x4a41d78d471116 0x1aa40888145039a))) (q (q (w 0x18ac08288011aa2 0x29cc175884b0ac2 0x2ae26b819f07be 0x29320a2c1a711b1) (w 0x736055887d000e 0xf7e09584d119d9 0x36541ef8d0f0f09 0x1c44584d105d6)) (q (w 0x2282354c0ab10fa 0x1eb402e82991b86 0x73407e89890296 0x222c26886a91096) (w 0x2ac43e881d000e 0x1b3409040ab833e 0x11dc23c83ed1a22 0x27540a141cd8bfe)))) (q (q (q (w 0x297c3264299827a 0x293c297852b07da 0x1eec0798a368c9b 0x209c24883fd00ea) (w 0x14c447940f39202 0x12462608d5687fb 0x1be2b5806f0be1 0x2f8c26883df01a1)) (q (w 0x19140af87e481a3 0x1ad424189388983 0xf8c23380d508da 0x2912354c3ad00fa) (w 0x1c0c32646cd8326 0x1eb618583688f0b 0x1c021dac3b5093d 0x1f406947e58466))) (q (q (w 0x149a069c4bd0796 0x1952400c3ef07ee 0x2631889b90012 0x35b2069c4d101a5) (w 0x69412948d990b2 0x15ac203865091c3 0x2eac2cd48f389fa 0x17fc23985fb05ce)) (q (w 0x24e61a186a08b37 0x64c0ca80d10f6d 0xa41d340d1831a 0x297c5c98c2f12fb) (w 0x1f4c14a87030e4a 0x9340e7856d0ae2 0x13ec5a480d113ab 0x208c4178053106a))))))) (q (q (q (q (q (q (w 0xbb4410882b1066 0xc8a068c82714b2 0x16d453d834b1c7e 0x36fc27d86311372) (w 0x14c42c88351562 0x20cc4138823105e 0x66c18043239056 0x8345c98023074e)) (q (w 0x7bc1bb8a3f0422 0x19441238b11050e 0x1c411882f0caa 0x66e029883509f6) (w 0xddc1d387251405 0x125424985d90052 0x280e2fb86330c6a 0x201c2168a6f1059))) (q (q (w 0x36446282ee946f 0x28fc1ab8c2f070a 0x293641b8823105e 0x17a43cc8571031a) (w 0x201c0038281053a 0x293e029883509f6 0x6b452684c11155 0x293c2f8845d0f32)) (q (w 0x20dc00387d5146e 0x194432a83070a52 0x20d427d882f1406 0x1306403883300a6) (w 0x1fa51bc1f51059 0xa42608bbb0bca 0x17fc15c84950926 0x19440cd82e305d2)))) (q (q (q (w 0x13ec1ae882f1406 0x20cc51b8053106a 0x5e432b407f900e 0xc0c40685b30ca2) (w 0x17dc2ec417989f6 0x2f420cdcdf90ca2 0x1b8c37586fb0e52 0x84410680230602)) (q (w 0x15ac228819b0bd2 0x13ec51b817900fe 0x208c4178053106a 0x34419188071066) (w 0x1fe415882714b2 0x1c6432884fd0dfd 0xadc2e5834d05be 0x3624174852b0bf2))) (q (q (w 0x7d41de8dd105ce 0x208c417882d0236 0xf74414883306ba 0x347c41640d1900e) (w 0xf7441487b701a2 0x255c4c340d1900e 0x8320bcc48b0c32 0x117414e85f31062)) (q (w 0x12c429480568337 0x29a456e81110bf6 0x1e645f186a90776 0x20b40fa81790336) (w 0xeb441980d11202 0xd74403848b0c4e 0x20ac03f83dd1052 0x504103883280af))))) (q (q (q (q (w 0x64c08d8cef027a 0x20a42458823105e 0x67c4c940d187ba 0x1edc48080f305f6) (w 0xbb4403848b01a2 0x20ac03f80571042 0xf7446c882880af 0x20d403f882b00ae)) (q (w 0xd2c004405380a6 0x1fe0e68bbc80af 0xb7c688885d1c0d 0x4a41ab894681a3) (w 0x5e62418c4281e7 0x7d459f8b9905d1 0x294c65f419b868a 0x3540bc420780a6))) (q (q (w 0x8bc4148007104e 0x209c24f841302f3 0x3540298829000e 0x8be414800712ae) (w 0xbee06a890f00a5 0x237406c846b02f1 0x1edc4148053031e 0x5e617d8821045e)) (q (w 0x5e43cc84d508d1 0x5e60298829000e 0x8be41385171891 0x332217dc54f11c1) (w 0x1c41385170a9e 0x134c0bc80531052 0x14c4148007104e 0x11c40294179906e)))) (q (q (q (w 0x23540fa88068647 0x5e402981d10776 0x2b435a4413905a 0xcf42358465034a) (w 0x151c487882107f2 0x20dc0bc862d00a6 0x104c3db883301aa 0x14c26683230f32)) (q (w 0xfdc2eb40d582f2 0x14c26681788647 0x14c41b8c8707f3 0x34143dd446981aa) (w 0x151c3ea8cad14e2 0x14c0d7883702f2 0x121c24983a30983 0x3540bc84730912))) (q (q (w 0x14c234857509e2 0x14c28584c08747 0x130401986b48983 0x4b42bd851b0a16) (w 0x6bc0bc83a31526 0x11a42ba883701aa 0x151c2ba822f00a6 0x354029846902f2)) (q (w 0x5e40d78a51106e 0x209a019c0d500a6 0x2bf434e813d01ba 0x1f4c031805f0dfa) (w 0x63c0a0822312c6 0x5e40298823105e 0x20cc019879901aa 0xcc20987b68067)))))) (q (q (q (q (q (w 0x6f41fc83248067 0x14c0bc80331042 0x9f41034033906e 0xcc41a86c90d0e) (w 0x5e441b80530faa 0x17e0d280528067 0x2a2a031c4cd14e1 0x17c2668ce714e2)) (q (w 0x18b402985470faa 0xcc088883702f2 0x46c6e28dd08067 0x2627b800880bf) (w 0x95429b85b50e9d 0x209c1ee88291a8a 0x14c2b08823105e 0xd2c1a486311c7e))) (q (q (w 0x21644198a7b1562 0xd2c00440d58066 0x29409e40098066 0x1c1c11982a1027e) (w 0xb840fe86f90e02 0xddc537859d0b6a 0x24482885f1b32 0x1c52c81d10f6e)) (q (w 0xd2c53d80d50916 0x21645588e3f0692 0x1584411882f105a 0x179c318883300a6) (w 0x216455840098066 0xcc00483450bce 0xeec53788068013 0xcc42c882d0012)))) (q (q (q (w 0xce0f789d08013 0x14e53c8b87171d 0x22052c42d0b2d 0x10244f140d58656) (w 0x15042a58b8e82f3 0xd140fa8a5c840f 0x9f60898bce845f 0x3b2192c10b1aad)) (q (w 0xaa41c540ed96ea 0x143c5194327864e 0x250436989e48657 0xe8e45f86730866) (w 0x22ac15485ef1215 0x9161228a6287bb 0x1d1a1dac5130769 0x1d45fe43f98572))) (q (q (w 0x102409187868813 0x222c003887c8247 0x16245f08bb08827 0x13062a8832288d3) (w 0x135608480f70f0d 0xe322a0c10911e9 0x307c43d457586ba 0x22c426f859b167a)) (q (w 0x44456880550ab6 0x7d4001862d19e2 0x1562ba8da91112 0x252c49a8137041d) (w 0x33c41a48113022e 0x22cc2bac1f51362 0x2294177881b00aa 0x227c09982bf10ca))))) (q (q (q (q (w 0x15ee656878680ab 0x34422a1c543150d 0x18c44d088bf11e6 0x2cf43088ac28b13) (w 0x3de09680f702ba 0x28a43018bb90f05 0x2c1407b87870a82 0x9ba07bc4c90902)) (q (w 0x99c2e981fb158e 0x1c43d42678696 0x2c722a0c0bf04df 0x15445d845d7861a) (w 0x134c13788888bcf 0x99449246a9899a 0x1ad617382e513c2 0x34c432b840b1791))) (q (q (w 0x288c2fb80e70926 0x1b2615884fb11ae 0xb140ec80d90ff1 0x1b2443d84d7132a) (w 0x22c402a87c90562 0x444533889e8df7 0x32f40f8814b0e53 0x206c26b8003130e)) (q (w 0x1f240da82b101fe 0x5e41d3474780aa 0x1c946d584990bee 0x83c14282c103ba) (w 0x1eac44f81f51b86 0x13ec0a5898900ba 0x1c44488a5061a 0x1f240da82b10e52)))) (q (q (q (w 0x1bec3a3887b00aa 0x1c44441799162 0x1f240bc84d1050b 0x206c3a3887b00aa) (w 0x1bee0208bba82f3 0x1e1c23c840b0056 0x24d46d589f10932 0x13ec06c80ef01f6)) (q (w 0x1d1c43d81790e53 0x5e602a87c91162 0x10643108b250d6d 0x14940ba841d0842) (w 0xafc06c81b50662 0x36fc713807e8833 0x99c49282f91582 0x18f436a407f847e))) (q (q (w 0xd7403f88b316c6 0x15043238865114a 0x24d4428889f0802 0x1fe3e482b10832) (w 0x10663168b610981 0x249417a8db91035 0x227c45282b104ce 0x52c03a8786883b)) (q (w 0x30dc5d844218d72 0x36e419e89af02ba 0x1344210881b113e 0x24d420e88508dab) (w 0x191c09486d501b2 0x10763e485411112 0xf2c3f18bd91761 0x222426880ef0f0e)))))))) (q (q (q (q (q (q (q (w 0x118236ac0030a82 0x134400183750832 0x1b5421044198c5a 0x10640da84d10d72) (w 0x10661ae85411112 0xcf457883510bcd 0x18b420c8111094e 0x6d420e88b316c6)) (q (w 0x191c3e4835d00fe 0x1e1a03fc5411112 0x4ac09284a512e6 0x10ec5d8441989a2) (w 0x12f41d68ce107c6 0x355c25280750796 0x21ec3118c990832 0x150444484d100fe))) (q (q (w 0x1544673407f8f92 0x1fc0bc44198c5a 0xf5447f407f80aa 0xf1c26c87231762) (w 0x1076077878682f3 0x235408883810d72 0x227c1dd881b03ea 0x14fc285857907ae)) (q (w 0xf5e1e584d90386 0xf5c230854912f1 0x13640e1800302f2 0x26645d84179912a) (w 0x2844c28baf07a2 0x70c26c80ff0a2e 0x5e4444800710f6 0x74444440a1912a)))) (q (q (q (w 0x2a6c43d8179800e 0x2840bc43d18f92 0x11a20bcc8950f92 0xf5e44a84df14ee) (w 0x70c234c517175d 0x1d4252453f89b2 0x144c1d483e3093e 0x21ec29f8bb108d6)) (q (w 0x136405083d102f2 0x1543e4807f112a 0x343c1ef878680ab 0x301c3c3407f97d6) (w 0x1c43d893f1722 0x13645f5807f1112 0x28600482eb0386 0xb5c4ed80311565))) (q (q (w 0x22cc3188655060e 0x2ec41eb84f108ca 0x18742398483093e 0x43447b83af076a) (w 0x18ac2a088b10ac2 0x1e1a086c00710f6 0x1c43d810d1722 0x15405087c90012)) (q (w 0x2dc401883e2821b 0x25d4610846505ae 0x1e1c00184611762 0xc42858a328063) (w 0x152419487d912f2 0x240868889158a 0x141c661403180aa 0x158426f83d709da))))) (q (q (q (q (w 0x62c0278e00821b 0x11342e28673067a 0x2a041e4854d013a 0x18c4003887b1762) (w 0x2b7a04ec5411162 0x18ac49d809d0a0e 0x15e20bcc00710f6 0x2a0404e85290a26)) (q (w 0x5e423984830966 0x1c43d810d1166 0xc465688890236 0x15405087c90012) (w 0x163a018c6a90362 0x22ac5d8809300e6 0x287c0af80870f0e 0xcac0b8817517da))) (q (q (w 0x6b400184f10652 0x2ec42ee86c4813b 0x21c0428787046a 0x5d45f68a1f02be) (w 0x286195800302e2 0x59c0ae80b70261 0x2640c4818b07ba 0xd5c0508d2308ce)) (q (w 0xca429485311166 0x2294001835d115e 0x2740d687c91112 0x21ec02a87ab0012) (w 0x22242a088b1050a 0x206a04ec031112a 0x22243e4809d19de 0x240858031112a)))) (q (q (q (w 0x276142887b00aa 0x6a40a68d950245 0x274175893f09ae 0x154004828510f6) (w 0x13440d4807e813b 0xc94004407f85d6 0x227c0888a688143 0x187461084bf0776)) (q (w 0x308c3ec81e905ae 0xc2ad862d0986 0x2ec205bcac50c52 0x44467281c10d5a) (w 0x2ee444f81f505ce 0xb5c30882af0c3a 0x43631483b103d2 0x2b3c2b7845316a9))) (q (q (w 0x25ac5ba8a070ada 0x227c3d581f50322 0x154c00b84010db2 0x10458285290ab2) (w 0x22cc40d8865114a 0x1f6408687868247 0xca456280b70246 0x2403f87c91036)) (q (w 0x274018889500aa 0x2dc192887a816f 0xe3404e80550012 0xd4c0c140b786ba) (w 0xd3c059816b02c6 0x4bc3d580730126 0xc06c87d912d6 0x62a086c07f0f92)))))) (q (q (q (q (q (w 0x119c2f780170aa6 0xd3c05980bb010a 0x4bc03980930db2 0x4c603c87648247) (w 0x48c3c383b103d2 0x227a0b1cac50006 0x2dcc11986eb18fa 0x644034896b169a)) (q (w 0x206c08681630f56 0x2dc264887b071a 0x21941ae807f0f92 0xc444a80550012) (w 0x25ac3d54031813a 0x61c224818280ab 0x27615a8ddc80ff 0x223405bc00710fd))) (q (q (w 0x59e26984e6821b 0x5ae441800710e9 0x1f2a0bcc2430591 0x2fe400441838156) (w 0xc9623084c48383 0x12521a9cc8d1101 0xc24333438d9236 0xb1406d8d92875f)) (q (w 0xf460c989c4876b 0x4a1ebc55516ad 0x1c44043b7876e 0x1126189870287bf) (w 0x1932226c6a70c99 0x20344a044a58532 0xde295803689bf 0x85a273c33f0f59)))) (q (q (q (w 0x1242d74217860e 0x13b615882e505c6 0xba2283c3df10e5 0xfe663282e507f2) (w 0x1e3a289c3110b59 0x2c6a29fcc65062a 0x39c29f458f8252 0x69c148453f81be)) (q (w 0x25c1ad81888523 0x8ac443801c812f 0x7607a815d012e 0x25c0b680850455) (w 0x2ec400b84c68b5f 0x11945408926898f 0x4c69b446b88d6 0xe0c28584c68bcf))) (q (q (w 0x6c26343838a36 0x131e2958e1e8037 0xb7a00bc0170bcd 0x10c471645e78b9a) (w 0x18466328b73169a 0x6a333cbbb065d 0x6a354c5110a4a 0x1bf228fc50d0a3e)) (q (w 0x29d442886ad9462 0x241a362c2b118ca 0x1b562f685f3080a 0x27ca375c1b70afd) (w 0x121423547238a2e 0x1d1e19f8938890b 0x13c427d8bf3101d 0x1d962918a288e9f))))) (q (q (q (q (w 0x1282191c62d0645 0x18fc28686230076 0x128619480088077 0x2ea3c7c32913b9) (w 0x2b443fb4197832e 0xe6440747999836 0x1eb629083988f57 0x2415781110451)) (q (w 0x156c3c78a8511f2 0x27243d6880f09f6 0xaa4455832106ae 0x6e404380bd054e) (w 0x205c227845d0f2e 0x207440d835d0fa2 0x1ba114c81f0f32 0x27243d6880f09f6))) (q (q (w 0xa0415382a906ae 0x1f440dc8087017a 0x1eaa037c62d103a 0x1e5c47484f109f6) (w 0x1dea037c81d00de 0x132451489331912 0x15bc40785290902 0x1e5c474819109f6)) (q (w 0x8a4037841508da 0x1e6440e881b0c5a 0xea42c1406f903e 0x13ec0a1880f01b2) (w 0x8a6474819109e2 0xd5c2ad812d1409 0x1cc03c877b054f 0x17411487970372)))) (q (q (q (w 0x1e6440e881b00de 0x68c153406f903e 0xca446680088453 0x1f6417742a9860e) (w 0x68c2c3838502ea 0xaa447487970102 0x3dc407880109f6 0x251c153812f0ef6)) (q (w 0x15843e883570346 0x155c3cc881d0266 0x23322c1c81b028e 0x242ff85b50ed6) (w 0x3643ec8dab13e2 0x1dec341808102da 0x44409781890552 0x1a1440784f1054e))) (q (q (w 0x27ec0d183d702c2 0x190c2a88357136e 0x205c0378583090e 0x18b43cc881d06ba) (w 0x1d52037c81f1036 0x156c1ab81290c5a 0x207c03787b5036a 0x13b412e8b108aa3)) (q (w 0x7640f38935046a 0x16c43bd83b70b1a 0x19440048059048e 0x18bc46884c511ae) (w 0x181430986150c2e 0x290447c84fb0aa2 0x3cc09482a7101e 0x205c1ab8c510ab6))))))) (q (q (q (q (q (q (w 0x1e6440e835d0fa2 0x6d440f862d0952 0x2202cc06f0f6a 0x13c440d8bc311fa) (w 0x202c4f08ba70caa 0x1bcc1de843480df 0xd3438c871b0dfe 0x17dc23988f300de)) (q (w 0x12cc407804d04ca 0xdc25b8d0711ca 0xd7440b880b1182 0x207402c8811193e) (w 0x1fa037c81f0f32 0x1d40a3877b02ba 0x135c0a589850d72 0x1c407407f81fe))) (q (q (w 0xf5c3da807f01e7 0xb9211ac1110236 0xd5c11a88e500de 0x207c02c88110346) (w 0x1594512881a80df 0x203c46787b50972 0x14bc1ae88171016 0xb9415788e30a56)) (q (w 0x207425380090652 0x1d4a12ec0070f32 0x1be427e85b9168e 0xd342ca87190dfe) (w 0xd9417382651196 0x9741ae85f90c6a 0x2074037852f0a56 0x204440588170f32)))) (q (q (q (w 0x2052153c81f00b2 0x2c44132826d1b12 0x205c32a8651048e 0x2d040c0426586ba) (w 0x2ae42c980c88303 0x1ed4010869d08fa 0xd3415b82e70e9e 0x206c0fb880b0302)) (q (w 0x367437f8719102a 0x99427e85630aca 0x14bc295825d06ba 0x207402c881100de) (w 0x202c40b881f0f32 0x68c1ab8235054e 0x16640f80591022 0x2a5a037c557028d))) (q (q (w 0x15745fd40c98aba 0x243c66283828303 0x153c0de868b0afe 0x134c40741bd86ae) (w 0x13344088235800e 0x207c02c8813037a 0x6f6302821a80b3 0x7ee0fd81fd0fc9)) (q (w 0x7f61e384d10b1d 0x1dea10dc3c70b1d 0x2ecc58284bd025a 0x2c143bd425d8992) (w 0xa9e48f800884cb 0xca650b85330ad5 0x1d40b080d70ef5 0x52c0a386090c16))))) (q (q (q (q (w 0x3fc5f783a91a9a 0x1f4426b8da31736 0x51c241898681af 0xd9626b80ff130a) (w 0x12dc4728c6d160d 0xcf403f8111006e 0x28b45f288bf11e6 0xfdc212821b1022)) (q (w 0x19a440b81b506ca 0x135c02c86311036 0x355c08582ee80ff 0x19543cb8307113a) (w 0x1a3c31887d111d2 0x206c33486470ac2 0x2cb403f87b500b2 0xdc026842e85df))) (q (q (w 0x272c6b68be511e6 0x2044516811b1ba2 0x18c440d8669102e 0x1fc3da82ef00b2) (w 0x1d04242857880ff 0x1c8a177ca9b09a6 0x204c269877b0c4e 0x204c26983e100fe)) (q (w 0x32b4409436580fe 0x30a21b2c36500fe 0x204c42a83b790ce 0x70c269846900fe) (w 0x38021f0c07f1026 0x204c26984650792 0xf861f0807500fe 0x70c1f0886701ad)))) (q (q (q (w 0x117a06bc07f1026 0x46c2e38a63022a 0x14dc1a58500822b 0x29ec5588dbf1c7e) (w 0x2b4a1f0c63104aa 0x1bd439a83c5081a 0x173c2e6805f03fe 0x46c318811507c2)) (q (w 0x30c43378ad283ff 0x7fc02f8001009a 0x35c3da811507c2 0x18c403f83651022) (w 0x206c02c88171016 0xe6440840018916 0x148c2458001144e 0x17c2000c001103a))) (q (q (w 0x51a03fc5cf164e 0x176206bc9af15ce 0x2ffa0ffc4fb1c7e 0x424697436581ca) (w 0x20240c987b48213 0x204c079800109ae 0x231c3bd4235846a 0xbe240841b005e)) (q (w 0xbc24e804f1b09 0x18b40a38c150752 0xbe24084c915c2 0x171c5588c951039) (w 0x202449e881f102a 0x2f64017404f8002 0x206c2648627009e 0xce4004402f878e)))))) (q (q (q (q (q (w 0x42e0858008809f 0x2219cc8090622 0xc4451140fd81fa 0x51c2308b1a8753) (w 0x51a206c7d119ca 0xaf4004441b8ab2 0x317c15982c4857b 0xace1b4836d04c2)) (q (w 0x1dea217c4f50ad9 0x95c51080830126 0x57c190833b0496 0x5bc0ba86f102ba) (w 0x2ada041c0870fa2 0x2c8c2f842578c0a 0x2fc43b433b8b9e 0x246448644359152))) (q (q (w 0x352c336811488bf 0x46c43d8a8904f2 0x2213cc00710ea 0x2fc13c42eb85d6) (w 0x2f7411c87dc88d3 0x1216187878d06da 0x3172280c6e107d9 0x2b9c00d446f88de)) (q (w 0x59434583168aa3 0xcce1998008862f 0x220f1c1e30011 0xb44004458391a2) (w 0xb5616a800885a3 0x222c7c8bd0011 0x41400442d385a6 0xb5e16b8008820b)))) (q (q (q (w 0x22167c2cf0011 0xafc087459591de 0x16e63148008821f 0x22083c1070011) (w 0x3c400440f581ea 0x406080800881e3 0x22305c6250011 0x79400446138c56)) (q (w 0x7a60f4800883cb 0x7aa176c2bf05d9 0xcdc00441eb857e 0x18964a88008866f) (w 0x22314c2bf13d9 0xcd4004462b910e 0x19b64ad8008866b 0x22370cac50011))) (q (q (w 0x218c00446f38fce 0x1bfe5b280088deb 0x22391c73f0011 0x27e4004473f9212) (w 0x1d3e52d80088e83 0x223a9c97b0011 0x32dc004476b962e 0x1e6660b80088f1b)) (q (w 0x223d5c9490011 0x309400447438e86 0x89e15f82268f5b 0x222c5c58b0011) (w 0x232400447b7980a 0x1f4e15f87ee8f77 0xaea115c22b0011 0x1d3400442bb857e))))) (q (q (q (q (w 0x1f5658a80088e9b 0x223eec9430011 0xc74004471f8e3e 0xa2615f8288863b) (w 0xe21ffc3ff0011 0xafc4d34039857e 0x19e615f86788fc7 0x25b21c8c3910011)) (q (w 0x1e2400447e5857e 0x1ade15f86b68f13 0x22128c2bf04a1 0x5400447d98fb2) (w 0x2ae0558008802b 0x220c1c1830011 0x58c00443fb87f6 0xc9e193800882c7))) (q (q (w 0x2200ec01d0011 0x1e3c00445af8b5e 0x2612e80088f1f 0x29fa041c2bf0105) (w 0x15342be425d822e 0x1a3463d42bf88ca 0x1f9c52189828fcf 0x147415f88cd060e)) (q (w 0x14a3f3c68d10e2 0xafc3f387bf09b2 0x220a029c68d0a3a 0x11942be8529071e) (w 0x198c40885bf1306 0x1a343d5863f01aa 0x14c39f810d1112 0xe8a029c1b10a3a)))) (q (q (q (w 0x153c07442bf985e 0x10cc48243a38222 0x18fe3188673117e 0x184630888610339) (w 0x3f41ff81270029 0x84c02e86110f7e 0xfb436e8653047e 0x3444641873905be)) (q (w 0xe1444482810742 0x214c442835d0ac2 0x13dc31888110362 0xd241a5833d09fe) (w 0x21c402984130942 0x194c11f86108743 0x1ce416f83ed0dba 0x13dc3188d111906))) (q (q (w 0xffe1a4834b09fe 0x173442f8a6f1105 0x2224429888507fe 0x15841d082eb0f7e) (w 0x14c209881106ba 0x123461e43a190e2 0x29bc32781c910a2 0x217c44485cd1b32)) (q (w 0xe844d0886f0e06 0x214c442834b0692 0x14c20986311022 0x13dc27f863f10e2) (w 0x104c42988850ac2 0x19aa1d0c87100a6 0x19544dc8247110a 0x14c20986310742))))))))) (q (q (q (q (q (q (q (q (w 0x184602182e687ff 0x198e158853f01f2 0x198c24c8025074d 0x1262331c6310caa) (w 0x1b760ee82c1074e 0x83e49a853f041d 0x83a3d5c9a3027d 0x1c841ff86630dba)) (q (w 0xd2c1a486a10dfa 0x19541238853110a 0x22242d988110c62 0x104c43883a11372) (w 0x14fc15f420f80a6 0x91c31889b1061a 0xd7404842bf917e 0x2baa1ffc247110a))) (q (q (w 0x173460580c1072e 0x198e32f87948a7f 0x7cc29f8499185e 0xffc4f082f71582) (w 0x1b4c2f285cd057e 0x16cc1078673117e 0xe8432a89b91112 0x104c42988850c62)) (q (w 0x83e408887100a6 0x267a15fc1f51105 0x3f43dd42f78222 0xffe15f88108743) (w 0x1a0417b844b0705 0x6c42a783570316 0x444107810d0d16 0x62c15f82e88317)))) (q (q (q (w 0x18434c418b9022 0x194c37482110dc6 0xafc17385f90572 0xe2c3df828113ea) (w 0x214c3f484a10742 0x21c40d880530826 0x83c086868b1022 0x180215fc18b067a)) (q (w 0x345432a81c9091a 0x15cc0f981f50c6a 0x39c06f8a7505ce 0x221415f82b110a2) (w 0x21c4029841310a6 0x1a6458440539022 0x8441068061047e 0xae417587bf13ea))) (q (q (w 0xa041ff82e70562 0xc1c17a83890716 0x6c4429835d00a6 0x434345881110e2) (w 0x14e0c5833d041e 0xe8c10883271411 0xa0402982e11022 0xe2417587bf0716)) (q (w 0x1a2c0d8818b067a 0xafe250820f021a 0x23e4341832112bd 0x153c4a7868106c6) (w 0x44434587e90082 0xaa44ec838885ef 0x245448743218266 0x37c066849509e2))))) (q (q (q (q (w 0x14c19087bf0ac2 0x1a2c0c5833d057e 0x21c40d8820f021a 0x3346fd8930819b) (w 0x14c15f82f70642 0x434345818b067a 0x21c44298811041e 0x148400d40538362)) (q (w 0x329c70d40cd8a1e 0x2d7a0c5c2b105ce 0xd240c5420f81c2 0x62e0ee81db1362) (w 0x379c17a8b23070d 0x2ac47038d990bda 0xafe3188e3f14f6 0x8aa17bc4650a11))) (q (q (w 0x15ea190c62b14ca 0x186c14b43278dc2 0x1eb40f4858f0762 0x16e40d2832712f2) (w 0xc8c17b4297899a 0x1122191c5470afe 0x25c31543878616 0x37dc18040978b5e)) (q (w 0x1f8c2c643018b6a 0x127424f86190206 0xe8601888488207 0x14e41f385bb1bcd) (w 0x381c4d98cf48747 0x1dd41d143ff931e 0x237c1ff83870ec2 0x22fc2e385d10ba6)))) (q (q (q (w 0x213c43b86311562 0xe8e1a284a90ac2 0xffe0fa805f1b11 0x21d21f0cd6d07c1) (w 0x21ec3188871022a 0xe1c08b8b96822b 0x21cc2e983b909de 0xe8c45f8ab1085a)) (q (w 0x12a44278877167e 0x21d44078345022a 0xee624385428747 0x24c2224c4650dd5) (w 0x17fc23c82e709d2 0x59420a82628897 0x4ac0a541658a8e 0xfc2131c07509a2))) (q (q (w 0x1dd207dc0fb01de 0x102c0e643f18e2a 0x16ea205c4950932 0x2dac4a0448d881e) (w 0xb4c30e81c6893b 0x20fc17581050c4e 0x1b2a0e3c83f0942 0x39c27689950e8e)) (q (w 0x20441578a66893f 0x112e2fd844a89d3 0x9a6134826d1361 0x13be112871b0699) (w 0x142614382690be1 0x35ba29fc65b0b85 0xaf44bf878b00ea 0x3f416782d303d2)))))) (q (q (q (q (q (w 0x25fa2bdc3070b72 0x3c4bf45af83d2 0x44427488828b77 0x16e42dd83fb05aa) (w 0x286c44442d58b5e 0x512274c8110af6 0x634694414581fa 0x5141fd45af85aa)) (q (w 0x5320a2c4e90b5e 0x1e844b380fd122a 0x15ec274818d028a 0x5220a2c2d51022) (w 0x7a43c5807512fe 0x160c25082bd063a 0x51441f85b901fa 0x5160a2883f0352))) (q (q (w 0x52610c848d1b6d 0xc7a0a2c2eb0289 0xf0c1f18731089e 0x284c29983bb0096) (w 0x7d41c78dbf0b3a 0x1c2c0f888830b8e 0xeb440887e9110a 0xbb216ac4d70b0a)) (q (w 0x54a0a7c14f0702 0xd5c18fc17705da 0x96401f4381829e 0x1a120f3c1e70b1a) (w 0xc7a12cc53b0702 0x2fc4348431f8bde 0x9fc37243818d26 0x6a40a9818906fe)))) (q (q (q (w 0x135c0a7831f0702 0x220c4d4888e829f 0x284c0fa81b506f6 0x52a0a9c48108e6) (w 0xd40a98111036a 0x79c24585c30b1a 0x22320a9c6270c32 0x1ec405f835305aa)) (q (w 0xeec000803102a6 0x120412c81d3029e 0x18640f3860f0c2a 0xf241fa839d0c4e) (w 0xf8c2218441088a 0x16140f884d707de 0x34f20a7c003075a 0xf241fa814f05da))) (q (q (w 0x16140f883ad07c6 0xb5a0a7c00309ae 0x53c0f4871f0a7e 0xfd41ce846303ce) (w 0x187431383ef0792 0x7c426b83e30c32 0x53e1d685850006 0x120c0a78521002d)) (q (w 0x17e4329414f8b0a 0xeb40a78b9a82a7 0x6260888cf0829f 0x22320e9cd25073d) (w 0xc7c295852d0d0a 0x34ec32582df09ca 0x5b410685f302aa 0x40da829d0842))))) (q (q (q (q (w 0xe841838c6509ae 0xd20aac8190622 0x1ff42f885c70cf6 0xe8440488430d2a) (w 0x10840c487a4806b 0xd400081b502aa 0x122c40c8d9b0622 0xd633c81d909ae)) (q (w 0x37cc2c8864b0c01 0x83418a85f30be2 0x22443d1829d1032 0xd4409888f112a) (w 0xd60ec801f18ca 0x108418f86851169 0x225c2b8818d1c26 0x170c2c680351116))) (q (q (w 0x185430784d703ce 0x13c422781f108e6 0x1094001846b0936 0x186421d8467087a) (w 0x105400b8627075a 0x12040a785850906 0x7c426b849b03a6 0x90201ac5850006)) (q (w 0xd45cd4155850e 0x40c3eb4035875a 0x189c00b851f082e 0x19920c4c4830c2a) (w 0x185429186270206 0x22240ea87a08207 0x40c2d880bf1022 0xeb401a818908ce)))) (q (q (q (w 0x53c227848109ae 0x1ff46de40358b0a 0x204c44788951132 0x384c3b3884c8207) (w 0x113c0e081030ae2 0x18ec446410389e2 0x71c40888831112 0xdf43d041038206)) (q (w 0x1a5405f83531022 0x70434a418986ba 0xcf40c481c7017e 0x10ec081867b0d0a) (w 0x105400b843d08ce 0x53c23580350f1a 0x185430e84830902 0x1c2c2c280030c1e))) (q (q (w 0xd628a8352802f 0xffa081caa70f95 0x5f46ce414f8236 0x1a7a0c4c69d0ade) (w 0x42c61441c183b2 0xa6455a87fa838f 0x12c20eac64d03a7 0x14bc2e483bd14ae)) (q (w 0x7c6010844c83cf 0x352a120c0670285 0x119c00d42598a62 0x153c3e882ee84ff) (w 0x289a14cc1a50a2e 0x171c40d42d5800e 0x206c16f82be863f 0x205c53d82550a6e))))))) (q (q (q (q (q (q (w 0xd041a382d51016 0x32c440d4255863e 0x26b212ac2d504aa 0x6943ed431f8a2e) (w 0xce460c43418cd2 0x202416a87b511f6 0xdee17b85788673 0x152c40d8339036e)) (q (w 0x145c0008341103e 0x204405f831f0f2e 0x205218fc3f703ae 0x1a442bb852917ca) (w 0x219c05f8299103e 0xb54000831f1036 0xce214cc1d71022 0xa64238879701fe))) (q (q (w 0xc7c4338001076e 0x134c0eb88111036 0x95612a88148533 0x954000c0011011) (w 0x15bc228881a84ab 0x16440481930a5e 0xc7e14c881304aa 0x840a080470d4d)) (q (w 0x13d41f6811b096e 0x205c196856d1a9e 0x20240c982d51016 0xa64409825500b2) (w 0x79416b4339863e 0x1ac40be806c8683 0x5f60c982db1282 0x25bc61684fd0d5d)))) (q (q (q (w 0x88c4b184b902fa 0x205c01081411bb6 0x64c16a848b1016 0xc7c12a80591012) (w 0xa6440983390a56 0x1a3c1c4417d8236 0x22fc19e81a90942 0xa9c02c86690a62)) (q (w 0x204c05f82d51012 0x88e0be87b50532 0x6542b684f11aa1 0x67c08286130fa2) (w 0x204c111817d0f6a 0x14846a842558532 0x4140cf86130fa2 0x2d6a153c17d0f6a))) (q (q (w 0xd6c153801b0192 0x325c40f8695136e 0x88c1ae881305aa 0x1dea153c0bf0532) (w 0x26422788db0522 0x165427880cd0ad6 0x8ac3158321010a 0x1f4412a8797054e)) (q (w 0xb5464b881f020a 0x88c0be87b5033e 0x385212ac2991026 0x92471d82d703da) (w 0x6040598439067a 0x1dec5f780710522 0x78c11840718132 0x74042807100ee))))) (q (q (q (q (w 0x1ed40cf81050c26 0x8ac12a852902fa 0x18ac16a8c97103e 0xa6440982230fa2) (w 0xd0c19f878480e3 0x332059cce9032a 0x2cc3cb832100e2 0x1f4440b822b046e)) (q (w 0x325c40f81051016 0x5f43da819f05aa 0x206c14c88130446 0x17743c18da280e3) (w 0xd6c1b1868117de 0x325c40f869500e2 0x2fc1ae819f05aa 0x204c111817d0f6a))) (q (q (w 0x1c612a85290532 0x3a419e8cf91441 0x67c46d8bef0302 0x26433480591012) (w 0x1ed400d80c908ce 0x19a402c88090622 0x942059c79705aa 0x1dea03bc08700ee)) (q (w 0x57404180770cba 0x5bc01c82270496 0x2cc290808702ea 0x67c07f80710f2e) (w 0x1a544db817d0f6a 0x2fc14c866900b2 0xa7c0ca89c48073 0x164404881b0072)))) (q (q (q (w 0xa6440982d50cd2 0x118c3da403980e2 0xc444c784f102fa 0x207c00082d500e2) (w 0x5f43da80ff0072 0xe462888108073 0x1de19f880880e3 0x12046448109130d)) (q (w 0x20e01c88110992 0x297c10f84530545 0x14a4217856f1a9e 0x1a8438187050106) (w 0xdb4130848500ee 0x1c43da81931386 0x16431688090622 0x204c4058817103e))) (q (q (w 0x1c601c88110532 0x13d411e8b6d0939 0x64c37b836d09fa 0x18c4188898f17ba) (w 0xa6440980710002 0x106a03bc8171016 0x13c462140838aa6 0x1ed426580ff0902)) (q (w 0x1de01c881100ee 0x1dc32a83110001 0x2f02000c0710c62 0xecc39140718a42) (w 0x1de01c88110a42 0x1dc04184610011 0x401c88110fa2 0x24287876a8013)))))) (q (q (q (q (q (w 0x600080391022 0xe4408802f17d1 0x20441cc8001103a 0x1c9c3b140018072) (w 0x198418388cc8013 0x2bdc34687430f6a 0xf0a017c001101e 0x17ac53084570e56)) (q (w 0x16c427040398b8e 0x13401788130072 0x224c53182450c5e 0xbe408880b102e) (w 0x188401783a51011 0x203c5f28007103a 0x34a017c81b0002 0x1e5c2ad80398252))) (q (q (w 0x16440487d1032a 0x440780071022 0x103203bc02f103e 0x1ba041c4d10252) (w 0x13443e880d30832 0x1dec10b81b280df 0x2b9c037812b024a 0x117440e873b0f2e)) (q (w 0x15bc27d84f308a2 0x205c03b81cf0ada 0x164404881f1016 0x1c408881b005e) (w 0x52037c001101e 0x36419b804105e2 0x4f401088bb00da 0x440781110282)))) (q (q (q (w 0x20243da81931036 0x9343f587dc80ef 0x2024405881705e2 0x68451c40b380b2) (w 0x1dea064c08100f2 0x177c19240b38166 0x51c0368557004a 0xf2c2188af30286)) (q (w 0x203c40587d10082 0x96359862d0002 0xc1c19b80e50565 0x2cc2e080c880db) (w 0x1dc012806d17be 0x297c3108ae70d66 0x13cc2278451103a 0x15b42b78a070f2e))) (q (q (w 0x1ed40c98c9b039e 0x206c003881100de 0x4407880b102e 0xbc02c8809103e) (w 0x151c13d40258ac2 0x1fdc31086870c5a 0x2872036c0010fa2 0x944098547099a)) (q (w 0x15e2037c02f103e 0x1e5c0dd8547099a 0x11c440d880911f6 0x206c40488fb0f2e) (w 0xc44178829680ef 0x151c404813300ee 0x1ed203bc06d103a 0x16403780770106))))) (q (q (q (q (w 0x204c017881f0c5a 0x440787f1004a 0xbe32183b8804b 0x1be040810702e9) (w 0x205203bc2391329 0x3942764025804a 0x19a449e843e8107 0xcec69d886a8167)) (q (w 0xf5425d40c98b8e 0x51c24385430c1a 0x10940d2897914a2 0x24140128529099a) (w 0x13ec27f84dd1026 0x12a4012880b102e 0x125207fc001101e 0x4a4520410583f6))) (q (q (w 0x165c2fd81050f6a 0x136c29c842d0b3a 0x202c4958a5105ee 0x440784a90a52) (w 0x205c37c8757067a 0x1c045ce893d1026 0x38fc65882f50696 0x19a440588170b8e)) (q (w 0x26e43188655048e 0x205401280ff1036 0x12ec1dd80b281ff 0x2f7c3068615099a) (w 0x2ce1ae881b0cca 0x10fc3978bc710d5 0xd7c21486f90ce6 0x2a542f5871d059a)))) (q (q (q (w 0x205c71780b30b62 0x171c18384a90a52 0x1cbc63840b39036 0x2e0433986f90bea) (w 0x2c8c12f886a820b 0x41417a89108213 0x17ac11d84290212 0x171c2548817152a)) (q (w 0x19cc17a891c8257 0x16c412386650c5e 0x206c2e380b30256 0x20540128817060e) (w 0x2ce07f881d0c42 0x253439787930459 0x2942095c6f90e06 0x117440981419256))) (q (q (w 0x2a542f582a1089e 0x36fc37c812b0e0e 0x440785c71016 0x41449e88170952) (w 0x171c33484a9102e 0x17ac6df894c8257 0x171c09583e50852 0x10a451583768257)) (q (w 0x124c4be849482df 0x2e7c3d987250bf6 0x5020bec5c70ac6 0x5f44098a51131a) (w 0x16dc11e85f1089e 0x5bc254880b102e 0x6ce000880f0b8e 0x504409845702f9)))))))) (q (q (q (q (q (q (w 0x6cc2f582cd089e 0x12a4405881702de 0x5062e38001101e 0x1f3c271834b0ce5) (w 0x4242148a95080e 0x171c0a0812b0192 0xe43cb41099016 0x1f440c981950f6a)) (q (w 0x2cc084881a8257 0x2ce07f8815004a 0x3fe1ea842308c1 0x6542f88a9906d5) (w 0xbdc3cb8cab1026 0x42640d844f0402 0x5062df86b70f11 0x2efc0a08ccb0d29))) (q (q (w 0xec430c83c708c2 0x121c30487d10212 0x18b402c88090c2a 0x9429480b3103e) (w 0x1ed45c187968283 0x44402e807b00f2 0x4240a084bd07c6 0x18b401285290762)) (q (w 0x185402c8809103e 0xe7a084c0b3090e 0x1f442448109160a 0xfa084c0250a52) (w 0xec40f4879907b6 0xfc0458460807f 0x12ec64487d113f6 0x18b401285290212)))) (q (q (q (w 0x274c01fc0b3103e 0x203c3da8809103a 0x3224096877b0002 0x207c08488eb0c5a) (w 0x2cc02c80250a52 0x64c45d803e8117 0x1ed4045806d1026 0x440781111012)) (q (w 0x164475812d0ef6 0x9429481091912 0x23b4059881f0c5a 0xfe059881f0212) (w 0x28fc036c42501ad 0x18f440d8d5d0f2e 0x1b3427984f9103a 0x12a440588170ae2))) (q (q (w 0x64c000880f103e 0x1ed405980591012 0xfc26884cd1026 0x1e64098408b804a) (w 0x11741b2879703d2 0x10a42b1881b039e 0x205c00783b10116 0x20240c98001101e)) (q (w 0x204c3da80b300b2 0x9401f84d1099a 0x38c37d877a801f 0x2ffc3708b9301ba) (w 0x202c40b8365147e 0x22e2548001101e 0x158c04584571035 0x2cc02c88090326))))) (q (q (q (q (w 0x134426688130f6a 0x28fa06bc025007e 0x35c2b884f309f2 0x12a4012880b102e) (w 0x202426688130326 0x13443da80b300b2 0x3c01f8001101e 0x206c6558376801f)) (q (w 0x10a4366881d00da 0x1644048001101e 0x133440987b50166 0x96012803f09a2) (w 0x16e431089df1039 0x204c3da8025001e 0x203c01f84cd09a2 0x2cc02c88090002))) (q (q (w 0x3e000880f0fe2 0x242012c1e905ad 0x45c4f082e903f2 0x26c402484a6807f) (w 0xac4698849e80db 0x34c2059c3110752 0x38c2ea40d78bf2 0x38e24984950806)) (q (w 0x42624c840317fd 0x93c19784590f2d 0x264417282810092 0x123c370893d1356) (w 0x38c2ff810901ca 0x15b4408844f0a66 0x205c3f98571159e 0x64c334800f09e2)))) (q (q (q (w 0x1dea024c001101e 0x1ae407e86e104c6 0x4c6094819f09a2 0x4c442389d71039) (w 0x2044268800f0436 0x1ed4000880f000e 0x943bd40498092 0x51c1ba8c21079a)) (q (w 0xcdc31684d108c2 0x1f443fb85110a4a 0x3f42dc800f0002 0x11d429585d88283) (w 0x207418181311022 0x14a421485670282 0x12440f800f09e2 0x32ea0b7c001101e))) (q (q (w 0x1f40988811046a 0x15b40c681950f2e 0x203c00784f102de 0xcdc10541318002) (w 0x163c167866d0b1a 0x3c2dc83b103d2 0xf9c218853c82df 0x5bc3bd808b0082)) (q (w 0x13c42b6880b0dc2 0x203c06c8811001e 0x15b421481090002 0x1ed41788193170a) (w 0x3c27888170262 0x4407804906ba 0x149c20085d88083 0x13ac23a852f0a56)))))) (q (q (q (q (w 0x3f404b8811103a 0x1ed43cb812b0282 0x6340c981950a52 0x1f4402085710ad6) (w 0x207c2b0800f09e2 0x106000880f0092 0x1182045c0010fed 0x207420c84bd0a4a)) (q (w 0x1ed405984d10252 0x3c27887d1102e 0x44078049103e 0x2ce04584a90082) (w 0x10a405980e50211 0x205c294812b0ae2 0x4407800f09e2 0x4aa020c08b0082))) (q (q (w 0x22c020856d0ab6 0x12440f800f09e2 0x48c3cc81628083 0x23a43cb81ad0fa2) (w 0x202400784f11036 0x1cb463840498082 0x205437185c71c4e 0xac2fb85fb03be)) (q (w 0x125424c8997047e 0x13c402480e513d6 0x203c02c881b001e 0x10440488110002) (w 0x134410d86a88093 0x204400780490f6a 0x14b42fd81fe8093 0x171c5f28e270f66)))) (q (q (w 0x18c44dc85b3102a 0x202c40b8049103a 0x16440d800f09e2 0x440780411012) (w 0x106000880f000e 0x19aa024c00101e5 0x26e44c78ab10b6a 0x171c00784f1102e)) (w 0x45c8151036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1744936),(1,163),(2,17614035677211269466238532514847277060),(3,712789),(4,1764733063250213232327679675793414),(5,26643054691),(6,1805979735667294212),(7,1802280),(8,123709823836305),(9,119860593524869),(10,6936804515419081547828),(11,1745049),(13,14631420108),(14,77077212084472447358869556),(16,17593863946245),(18,9002857882566674915380),(22,314474552821496191459587948569),(23,140202833830103),(24,1581168),(25,27490945146916),(26,1139532216122646624),(27,53332421566486),(28,999917325649125521),(29,5131999341297973902823682334802054),(30,7637821338010592051336),(31,262462633429285465652918951943),(32,794664),(34,5838544903),(36,712744),(39,123709488275508),(40,6494006103054195196039),(41,1013427578131193942),(42,5313166749715681976340),(43,4686035995257477783604),(44,12953042984),(47,572018181410177049),(49,68010268689594547740885152),(54,4161183751),(55,8117414157132810461236),(56,7859236316688711581841),(59,32988906004525),(63,572019281391910959),(65,387356301359226901),(68,6936754982421592703109),(69,69827377397800),(72,32038895677780574549164076),(75,631416521395998292612352188468),(77,2150173131189928839054456693186604),(78,549493036447866899),(79,38085074315868360040349718),(80,14430150708),(82,495452590437032015),(85,138548733771828),(86,9408947485160693547168),(87,122106193763040056035655730),(90,534838459649439110713926000649),(91,139652204838999),(92,7674638256168252833927),(95,16980287575),(97,508942496182009897),(98,418881500093194260),(100,572019281995890735),(101,106113677393944),(102,14832804046),(103,9076811514592278274198),(104,1416267480067650637452562045243227398650413102),(105,8191322731717636309137),(106,139101174472756),(107,563017579560869933),(113,262471096943148539071091556377),(116,9445881505701604622486),(118,207993875794613579707081441286),(120,84122639949876),(122,10000425012),(123,14899929301),(124,14647097636781151133702),(125,923326994321678470),(126,10268876852),(127,584374197506527093828806262924),(128,84122639835188),(129,9297843639466133823521),(130,2576138398512739563921089086472236),(131,10000310324),(133,14295408692),(134,139652339761278),(135,7822104116319625445429),(138,7896161296496068296729),(143,47832111587335),(144,10256777048638680662034),(162,963876433397727284),(163,119860593524776),(164,13429792697192867651637),(167,572013783363690521),(169,68726724984883),(170,508963388110790697),(173,5608377720134768689176),(178,77077323008161509956657305),(179,123709353992340),(181,14363033702),(188,490925348289355796),(191,4685981960860659458085),(192,9408771827179080302737),(193,138546787024920),(194,572019281995980887),(196,170158797699022539169002473085546618994692),(197,314468808947915308549957525529),(203,4340950691436439894696506841768078),(205,67103352950395507508256809),(222,1130524467044843668),(224,743156067835846697),(227,123709823819828),(228,27381252195),(229,7674633752568625463432),(230,21103644581454906052675932435790528536),(231,508960089911697440),(232,123709488152729),(233,123615875086331373792002073),(234,20771479608897131142536899933054959641),(235,15101255893),(240,1315079681447600132),(242,11611185204),(243,508963389251969103),(244,11074052148),(245,94569074032693),(248,170159960956085298319662189667197290430470),(251,6912925703),(254,14430101657),(259,9408852910117939150934),(260,16980385894),(263,238718270792998917),(270,1918569481602930360324),(272,1148557006153965730),(274,1806001728584532012),(276,140202162528403),(277,1148513574035144756),(279,572017632728326185),(281,14942245541958624911366),(288,184665178586120197),(294,62126769430560),(297,1013431976244936864),(299,138004548583588),(300,572017632325853206),(302,22541666254855),(305,968361891083747463),(306,8191327264453851906088),(307,69825900986415),(308,7449518127),(309,16912310364),(311,14227996759),(313,1153060607593136290),(316,116556756082713),(318,17614360195764927892965315670062587908),(319,119860794851473),(322,14362214485),(324,64986847074670685694623797),(325,110621398517234025747955790),(330,14610384306913283522592),(338,68726725247027),(340,106115556352025),(342,508950742452011053),(349,684608721716158485),(350,12013690932),(351,38388006967750141965844546),(357,227806659927785096856752668676),(359,846777896022474804),(360,9002857885867223318580),(361,9002857885867223187508),(363,9002857882567748780084),(364,563017031214661709),(365,1819512527936544812),(367,309519165997544756919495245870),(373,106115288473652),(374,12886417461),(375,8302034753247149047968),(379,15101280465),(381,140202833780944),(382,713087618841427170989495820312),(384,2535581007852476854415173825634308),(385,563003285440143392),(386,1022421581635739802),(395,77077323008161510090875033),(398,7121289979352054923316),(401,9445881507353825304736),(403,123709487611956),(404,572025878663102543),(405,986405429000274068),(406,51682885181459),(407,262471096758649569837196713990),(409,12684992564),(410,9445872477611964604468),(411,16980090932),(413,572024230469304367),(416,9002857882568352759860),(423,7121240438656440869006),(424,9445881522749001294014),(425,139103255052384),(426,69825297276990),(428,140200551743650),(440,508966138030661649),(443,62128782958640),(445,8302034753247485034656),(446,436884902143926289),(449,15101305038),(451,15089999660526313381934),(454,4685968442364458082324),(455,572019281996005417),(456,8117553797861739757620),(457,123314603001751481291939888),(458,262474421489161483201370275844),(459,32039670540121858879045636),(460,14765711573),(461,1148557008301678808),(463,950348591616016516),(464,917568),(465,7821991513130640351257),(466,572019281996005441),(467,178125984538628),(471,382841706414252057),(474,163426221028544491710826356742),(480,56630687506439),(481,1468220762757849094),(482,1468229558850871302),(487,14765695123),(488,4612122903328927907865),(491,1148538314254712982),(494,67102504229050576308150414),(495,123159664394325),(496,314474553079809161883411972162),(501,10805051408),(502,15053020595190753755202),(504,2990397),(505,56631426015279),(508,3910988990995329368068),(510,572025878663061551),(516,972878685320454279),(517,172881555277442533867509609379640297848852),(520,139100905013300),(521,138552828133500),(524,1148538315999994006),(526,84122639843460),(528,7969714099905612644498),(538,68176902283348),(547,1076479072627450006),(548,9445746397715736682649),(549,255041643134230378742605348868),(559,9445872500154905600084),(560,981902929958592674),(564,139096744452121),(567,8302016734450324480084),(575,14757800630218742456338),(584,118211795271732),(592,12953559092),(593,14499438108649850052614),(594,20771479608897131142536893335381155860),(595,4161183766),(597,633893310382759229058416877628),(598,1787976885251268612),(599,572024227046481959),(606,999917878962077846),(608,1153061708849963223),(609,140202229817479),(611,563003285842878544),(618,14295408774),(623,20771337592412197324946041076980236332),(627,68723839295520),(631,38085074315869460088864812),(640,2150173129678328833665702167773200),(641,62129655373872),(642,2515281263461055152098503842873376),(643,123159665344608),(644,508950741915131945),(649,562985691710398505),(652,1153045214095073440),(655,139103053717710),(672,16979460183),(673,137454054760658),(680,139102852333713),(687,876624),(697,262463237744544753136515039236),(698,38387305946415151781847065),(707,8117436684477937098892),(708,2576175536713696800435846708215861),(709,140754468642868),(711,101166680678452),(717,9076798001586788524070),(719,1148555360443424943),(722,7181492262),(724,936836693155217543),(725,2535563669437339004807910449528836),(726,292768064666509353),(732,2007092),(734,1639378441399271468),(746,3911115110478942609412),(747,68725651234869),(749,13503584176538181550126),(752,123709488226454),(755,2576175538829833561149505236582446),(759,106115691282594),(771,1022438075987951764),(773,16980549684),(776,27490340904967),(783,9372080965826292457557),(786,1153060609606778932),(788,58033051441898526293164057),(797,572019281995767849),(799,2576175536713659888931101622157374),(804,262472304688200871703444914192),(806,1010196855158174857030407831584),(812,4612194960922965811241),(815,37936372719621),(817,309519165997544756919696490537),(819,2150163224646857276082675511246852),(821,4685950410921437724716),(826,29139205824517),(830,73752813663472761250160660),(832,1153061708313116862),(843,8301755493232384573575),(844,1751936540138848260),(845,1769950938648330244),(846,1787965337157812228),(847,508963387104108580),(848,1751958533056086060),(849,1823994134176776196),(850,50583239294995),(851,1842008532686258180),(852,16980353230),(853,139103322169537),(854,2150098843603642681608406432948245),(856,3318025),(858,37480611406061045452939286),(860,972865490711134341),(861,1260136400556353030129405377748824362762518532),(862,3099161102320341663748),(863,3252501),(864,532371647400013275798445359238),(865,3318037),(866,309517048569435383161589932057),(868,4612190474917672091701),(873,572024230469156911),(874,2292179711394395754880083071205420),(876,112710680453255),(879,3318049),(880,14429610036),(883,50583239565331),(886,3350821),(887,828746454142197769),(888,9335043388883439091857),(889,77380587377136756774281268),(890,604171564735598769665130831893),(892,1769972931565568044),(894,1783483730447679532),(895,134698496589876),(896,1819512527466643500),(897,1842030525603495980),(900,1157564200911634496),(903,1576329145255452749),(905,105561505751093),(907,9445881522747592081561),(915,5838979091),(916,5645374791625587990581),(920,3252551),(921,140204712927420),(922,3318087),(924,14794766178158820032578),(926,14610298737421724516418),(927,1148557007965921332),(928,77380587498732847335899188),(930,1148557009174118593),(931,1751958533525987372),(932,508929300431577105),(933,140204712927425),(934,1112492474402766900),(935,77379074744119408820912144),(936,4612194960923569856553),(937,1153060609606819892),(938,77078245480477031539146902),(941,572019282331172911),(942,3318111),(943,563001636575420442),(946,139102718173317),(948,563009333223759925),(951,68723839246356),(952,3285357),(953,200665972908036),(957,80273342496808),(958,3136315798696392441860),(963,9798992004),(964,9335070434673411792948),(967,137451907014708),(970,37783101318059662709923844),(974,1008926177124515936),(980,563012081197621296),(981,14647012045846028025860),(982,101167016222772),(987,9408979010356340080692),(995,563012080190865453),(999,37480722203628425615786028),(1001,8264825944947502260245),(1002,139102516609076),(1004,10000318516),(1006,139100570148916),(1007,117661972496408),(1008,14905446628856040955950),(1010,9297843628468399939605),(1018,120960574963860),(1023,436884902009765913),(1025,885524789128048197636),(1026,9408979006508989161634),(1030,68725181653069),(1036,563000534983155748),(1042,2150098844208105591415719610859524),(1053,2150098844208105591415721020260358),(1064,4026966036),(1071,69827377619015),(1077,67627347927078),(1084,38085074315869460290175015),(1102,9445602263833815302289),(1107,68725584339004),(1109,869296994543485073),(1115,9445746397715736731808),(1116,1139548160517644476),(1117,382835107532316694),(1119,69827377741886),(1121,20937491084451323974811396770854281238),(1122,118207768854673),(1126,46733271146521),(1129,69827243286566),(1131,563017030140862524),(1133,936832844864536709),(1134,47830903496724),(1138,51682885394454),(1139,572019281995571222),(1140,508960090381033489),(1142,1148536666665402521),(1144,954847243776589908),(1145,563017030140936269),(1153,9408979022452780179644),(1154,262472306053458114634320543810),(1155,279808000370424893023302664236),(1160,37480611406061045989883948),(1161,119307280056404),(1163,7932847631706153353351),(1168,9003002018649834406093),(1169,262463238002884740209226858500),(1170,37480611406061045989883941),(1172,123709487784071),(1174,9408979022453115945148),(1175,9445746396066469290144),(1176,25994340200031293565616132),(1178,3557064724),(1179,5132068673494926788620288161873952),(1184,262470492037476332793191841836),(1186,968383332164452484),(1187,9408807865323961450646),(1189,2576128482901506729126833940480006),(1190,4575283464424686731308),(1193,436871705521209361),(1194,1148557009576632508),(1195,84122639433780),(1196,1148541614467727558),(1198,1153060607593439420),(1200,1108004270019068039),(1201,35737282281494),(1202,138545646542934),(1204,9297843613625530097688),(1205,436871705521192977),(1208,69825498669118),(1211,9445881507353825247385),(1212,1013431976446238880),(1216,508966136890007593),(1217,981902380739707084),(1221,572019279445434400),(1223,69827377725500),(1226,4026966052),(1229,302088200514816231442559287346),(1230,2271904730338006202848682145497134),(1232,69827377405997),(1233,1787965337627713540),(1234,17614360195767043513140630773060124676),(1237,69823350833184),(1239,16980336855),(1240,4161183782),(1241,68725852823612),(1242,6789122479188201341063),(1243,17114554581),(1244,69827377856604),(1245,69823350874150),(1246,12818202662),(1247,9445881489759759892633),(1248,117661972824128),(1250,562985691106377760),(1251,37783101264002721608179737),(1253,572010484829044761),(1254,563017031214440493),(1255,9445881507352281546914),(1257,562996687028002841),(1258,20771479608897131327089916211506921504),(1260,12416385077),(1261,47834259308569),(1264,4094124054),(1267,9445746397715938082969),(1268,46732801245209),(1269,414377898519330841),(1271,60480052248614),(1272,563009333223923732),(1275,16979378263),(1278,139102651064468),(1279,2150173131189781296628164591108116),(1280,9445881522748867059900),(1285,16980295782),(1286,932333093527847048),(1287,9445881522749001547966),(1288,963876433934598160),(1289,3557081110),(1290,5570347030),(1292,21104029996757999467943174895263260718),(1293,508942496047636512),(1297,563000534983155732),(1303,58337681405932864185581713),(1304,8052379075887457743594241323638805),(1306,135802438254779),(1309,56629546967087),(1310,563017031214342189),(1311,311992929939422362203222278210),(1314,563003285440167968),(1315,1148538314254655638),(1316,508960090381361169),(1317,436900846203306001),(1320,1013430876867526816),(1322,292756517445337105),(1327,123314603042287727034376258),(1329,572024230469492830),(1330,8117414164280642797713),(1332,56629546786838),(1333,12027628455864977121286),(1334,2150098845719558045365482201071620),(1335,60480052314153),(1338,562979093835259945),(1339,9445746394417000456352),(1340,9445872500154570481824),(1341,69827377872990),(1342,9445746394417134698656),(1345,1130522268155822230),(1348,116556756279380),(1350,1143993478645424169),(1351,9445881505696973373481),(1352,238713322386694149),(1357,15101288661),(1358,8117414159882596286597),(1359,684626311486185496),(1360,1071978770998018193),(1361,1134986279256465449),(1362,954842291477291049),(1364,572013781887393833),(1368,69827377872958),(1370,391835709717291015),(1372,47833453633555),(1374,508967235126427693),(1375,7584178224),(1376,4094124070),(1379,6912614447),(1381,4160954387),(1382,53332421550148),(1383,572010485097603104),(1384,140204712845505),(1385,47833453936665),(1386,37480611392548597437677612),(1387,8191210140627239051399),(1388,1004420927289540672),(1390,56631426072617),(1395,16980222097),(1399,936845490254913669),(1402,130299712094288),(1403,1139534415212847257),(1404,69826572509251),(1407,47830433693704),(1408,7584178256),(1409,572019282331623504),(1410,122060287959175),(1411,32040297760945562395926534),(1413,37782916774043436552929324),(1416,38085074315869460290191404),(1417,8389484636),(1423,9408965508355497582782),(1424,508963389318750249),(1428,9408979022453853921468),(1429,38387564236863727164506116),(1431,1382790495990665293686189290620777462394667014),(1432,1153061705292939440),(1433,633902074024950215651345022992),(1434,262474119257666047147430453287),(1435,1365167157742242177030),(1437,9445872500154771898583),(1442,7969961814928219381896),(1444,68725651284027),(1446,382828510462550021),(1448,1135029716073300092),(1449,37480611392548597437677605),(1450,168797668150216573936684183442075429158916),(1452,8523702366),(1454,1639378441399410732),(1461,572024229395554336),(1463,25389877416324768745963524),(1465,22542136057863),(1466,22542538678277),(1468,311992929976338370547801489474),(1470,972895723387936791),(1471,572024229395554366),(1472,69826370846779),(1475,9445872500154771898528),(1476,14905446628855839596585),(1477,69827176546369),(1482,572019281593229374),(1484,999917878961037335),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1488,1004420928631717972),(1489,1004420928095387712),(1490,906210194089666827543604756526),(1492,123615875104352918053109764),(1499,562985690770808864),(1501,342311506039324676),(1509,56629211316271),(1511,17614360195764927892965315670062546948),(1513,10773132748769539981316),(1515,1010196854899879905402200621122),(1517,5172623582532897679568312717508646),(1519,76473561164705937688625340),(1522,572025879736934494),(1523,572010484829118496),(1530,508966138030718993),(1533,8191286718314249896081),(1535,262471096758649569834780794900),(1540,7969961814928219381908),(1541,26391030702085),(1549,140204712829121),(1552,999917878962077875),(1555,5132068673496107380231658717814817),(1556,123709823819924),(1559,52232909922324),(1561,77380661434355422500454590),(1562,68725986992195),(1564,436884899660742676),(1566,67076786634805),(1567,8187830325),(1568,1153060607929000129),(1571,2550317075),(1578,722976025442998593239973699588),(1579,972891882010124421),(1581,5838782483),(1583,292763115857379348),(1584,6912761897),(1585,5192923324204827137579403676155928),(1586,67),(1587,1153061708313141438),(1588,37783470270965980770877486),(1592,12027772588649064611918),(1594,69823350931504),(1595,2150150837085292667578302660231172),(1596,972861642219094161),(1599,69827377741889),(1600,9445602261634255159359),(1605,9076798001593970114695),(1608,69825095983126),(1609,572024230469492801),(1611,572025878663061569),(1612,139102651064525),(1613,508960090515251217),(1615,6308945939),(1617,3099161103420054618116),(1618,118761685901447),(1619,69822545518633),(1622,15101255815),(1623,15101239444),(1624,572025879736934462),(1632,292763115857453076),(1635,62129789599789),(1638,69823350874134),(1639,572004985794371609),(1641,508967236401635369),(1643,123153825849411),(1647,7181180969),(1655,436896995362414609),(1656,56628405936150),(1661,69826370871318),(1663,1013394038865428625),(1667,51682885287958),(1672,314468809833471633322033012780),(1673,9408852905718483189922),(1675,563003285440069692),(1678,51682885484569),(1679,463918595072925721),(1683,563017029805056045),(1684,6789122479188201341073),(1690,572010484829167641),(1692,4686036006805369921598),(1695,307043285955867485617433182274),(1707,14430150804),(1710,76473782561602588071436305),(1711,121502545199184),(1713,9261373532570748764310),(1715,9261373532570816012438),(1717,4686036006804967399511),(1718,572025879535558743),(1721,1918569482702643314692),(1727,14905446628855973748768),(1729,28412966872728175315566596),(1732,60480052051990),(1733,60480052076566),(1741,68723436593188),(1743,13503521126143398363185),(1746,47832916992025),(1748,463918593932075033),(1749,563003285440184340),(1751,572025878663061566),(1755,68726724976693),(1756,56629010014249),(1759,8523726907),(1761,56628070391816),(1763,68723436593172),(1767,508967237542346769),(1768,51682885287961),(1784,15089914069593136472110),(1786,436884902143983641),(1788,68726725238869),(1789,46732801286149),(1791,122604069830694),(1795,69827377856572),(1797,68723839246372),(1799,8523595835),(1803,17614360195764928003663795611616092181),(1810,4161232934),(1819,262472304909615844883737878544),(1823,563017031214809165),(1829,119989097627484737488863255),(1830,119989097627492434540044326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2595268 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c045851d1039 0xbc2045c0411026 0x51a045c08b00b2 0x204c007851b0a16) (w 0x4b413240b38082 0x204c0248811099a 0x151461087ad0082 0x142c05984610bc2)) (q (w 0x3c3e8808b0a36 0x204c0248811099a 0x27fc1c6408b8082 0x206c4dc85c70b66) (w 0x13c4405881700b2 0x203c04580e5102a 0x147440e87b50002 0x204c0598425001e))) (q (q (w 0x207431480490082 0x13c4000880f0a3a 0x1ed40208813001e 0x315c3bd40018116) (w 0x118423285e1024a 0x24a428d850b0166 0x12440884cd0002 0x1f4400780411026)) (q (w 0x3e320878e8003 0x10605380a906d9 0x223400380bf10fd 0x1c02940498d56) (w 0x122045c48b00b3 0x2e1c17b40a78e96 0x70c26c868d0b02 0x22e045868d08be)))) (q (q (q (w 0x22c3df80bf0fbd 0x2cec28c8c628117 0x22c57b80cb099a 0x14a045c68d0ac2) (w 0x1aac04580a704f2 0x1672045c68d1882 0x12bc4d840a79732 0xf4445840a98696)) (q (w 0x2ce42487c9112a 0x165a065c6930b15 0x17d443580f9009a 0x2d2432a8a230dfa) (w 0x2a7c6e740f38622 0x27c2084c7c90f22 0x1524347412389f6 0x68c114838b030e))) (q (q (w 0x45c34c412b82ba 0xcc459441318226 0xe220a0c6210b62 0x27641ab88e91422) (w 0x240c27880170f7e 0x22c44086890c46 0x24420a3c3311112 0x282c59081f51582)) (q (w 0x240c27884950bf6 0x214449a81db0c42 0x21c41988647110a 0x58e1ae8889028e) (w 0x2fd40fa86111005 0xe2c1408a0b1b86 0x1a243f482210282 0x222404583311102))))) (q (q (q (q (w 0x6d415880df01ce 0x21c40b180e50fbe 0x51441f4141828e 0x4040f4831c828b) (w 0xaf42dc82d2828f 0x107c59440f181e2 0x58e30580d50e7e 0x5be63283290399)) (q (w 0x26d20bec5291abd 0xbac0d48787024e 0x12840a382eb01e2 0x14dc04d40f181fa) (w 0x18c46348ba4824f 0x2c3c082030c02 0x31dc37e870318b6 0x2e020a3c1dd0562))) (q (q (w 0x154c3ce41b385ea 0xec23041b58ab2 0xee1e584811932 0x2f427584150025) (w 0xdfc0ba816d007a 0xc5a009c08106f2 0x16cc581403d899e 0x2f60138ca28103)) (q (w 0x41c012416d80da 0x6ee28b81c6804b 0x70e3c881930f45 0x63e0c781950f81) (w 0x3d60ae80f502e1 0x13c41b08d391371 0x634227857d0956 0x73622883c282e3)))) (q (q (q (w 0x10d20efc2570cc9 0x151c10341e3800e 0x6d62a481b483db 0x1b620c7c18f0385) (w 0x18b426041c38342 0x7ee2698a7683f3 0x5920ffc4cd0645 0x1a2c4e74165899e)) (q (w 0x81e00182ee8403 0xf72105c5a31339 0x6400e42178346 0x762e785e68033) (w 0x2b210dc5a10601 0x68404b40ad8aaa 0x3fe1e980fe812f 0x24c210fc1dd18ed))) (q (q (w 0x1ca407e422198ca 0x4ae096812a8447 0x20f2113c00707c1 0x31c35e422d802e) (w 0x8d6313858c8463 0x1a745c481490529 0x1dd441d80db0d46 0xc440e98ab51522)) (q (w 0x74e2d881228293 0xb1a11ec11510f9 0x916070813f0046 0xd640bd83330111) (w 0x8aa044c10702ee 0x1a9435141778b3e 0xcec4a0417b8466 0x18c427e85330ac6)))))) (q (q (q (q (q (w 0x92e27d87688493 0x248a0a6c2ed0299 0x93e17389b10096 0x284a128c54910e1) (w 0x17ec08d89db0b26 0x95e15b80ae84ab 0x1ef211ac6070469 0x3a212fc7cb017e)) (q (w 0xdb40c6855b0252 0x9ca074c8950536 0xd441c586a904ee 0x21ca130c331141e) (w 0x99606c80e51aae 0x17142fe89bd163d 0x9ce0fa8a6f15ba 0x52c0a882ed0201))) (q (q (w 0x5462028b788203 0x9de003801710e5 0xac42d6806d0011 0xa449a40098686) (w 0x244c0a5427b8056 0x2144186821e8523 0x10b42594295926a 0xb6c7124297896a)) (q (w 0x192214cc28f1712 0x20143ce429f8616 0x58e1a987ed02c6 0x27ba150cd8b10e9) (w 0x22c41e42a383ea 0x7e40b2801a854f 0x24bc2a6801a82cb 0xb3626988b68567)))) (q (q (q (w 0xab2169c2771101 0x18bc46b42ad8476 0xb5619e83610cfe 0x17ac663840f1299) (w 0xcfc1a186850b8a 0x6a175c529067a 0x9f2177c94707ae 0x824450430198be)) (q (w 0xc761df8596862f 0x3ce07985b3120d 0xc7e343863d0ea5 0x25400d43218826) (w 0x25605c80bb010e 0x344a05ccad1112d 0x171458f40bb8006 0xc9630a84ba8647))) (q (q (w 0x53420c80fb0035 0xc0fe84c30252 0x6a194c19f09a2 0x13440fe81290832) (w 0xcee08887548673 0x104a144c19f0511 0x60400d43518e66 0x322a1adc1a7148e)) (q (w 0x18743ec835f8796 0x2752168c2d1059e 0x2d24323826b18ca 0x2bd45ef436389f6) (w 0x13c42798a3f0866 0x140c26f85f286cb 0x280400d43759bf2 0x1a24402862103f2))))) (q (q (q (q (w 0x11b413f43798006 0x2eec2e4831c84ff 0x19542d987950bea 0x13ec68b88a70cae) (w 0xde606a8378863b 0x6e4043835705dd 0x15bc1b285708703 0x3940914365839e)) (q (w 0x158448987168713 0xd74194438d8d0e 0x13cc5ae86d4873b 0x1bf407c86a50eda) (w 0x774021824f0e8e 0x370c139833f03b6 0x2f2c6dc8cf10d3e 0x191c63282b103ea))) (q (q (w 0x1bf2127c29b0c7a 0x2d344d18cc1049a 0x3941d781931176 0xca43e143a998ca) (w 0xea41ae855b049e 0x1aa127c00119be 0x188416d8d5d0d62 0x370c0ed81dd0086)) (q (w 0x282c6dc8cf10d3e 0x337c14d83a9049e 0x152035c0010c7a 0x67c0d087c90576) (w 0x156c19e81110eaa 0x22246dc8cf10c5a 0x18f4000806b113e 0x67c3e04055800e)))) (q (q (q (w 0x1bf42ad89a30eaa 0xcfc08881db03ba 0x33c434f862d067a 0x22541a98bcb1b72) (w 0xac431e8055111e 0x1560008cdf18ca 0x4441dd8d630cfd 0x36e46788a8f067a)) (q (w 0xb5450d406b8c5a 0x1ac45083110ea2 0x15434a862d0ab6 0x3ca127c00106ba) (w 0x229c1258bcb1692 0x220c27d831114ea 0xac4003824f0826 0x1540008cdf18ca))) (q (q (w 0x22c418886c881e7 0x1f4a079c05501e6 0x1dbc0888dc30dde 0x225444b8cf10536) (w 0xbb402a80f3111e 0x20fa02ac00106ba 0x3944b540f38282 0xca43aa87b907d6)) (q (w 0x33c419e811115b2 0x18f433488431b72 0x15400380f30c5a 0x1c0798ad10002) (w 0xca0a0c00100aa 0x2f6c6d58b110582 0x9ca125c4fb14ea 0x12fc25e86150776))))))) (q (q (q (q (q (q (w 0x13442ad824f8c5a 0x1df2139ccf10222 0x1f941078113022e 0x166c12582b10f96) (w 0x33c431682b10cd2 0x36e419e81f50b4a 0x50402a82730ab6 0x13446b3424b8002)) (q (w 0xd5c31681290eaa 0x2eea139c1a30ab6 0x126435282bb8b66 0x3941c4820f04ba) (w 0x210c27d82730f86 0x50402a824b1142 0x112a125c2b10002 0x319449a8dab03ba))) (q (q (w 0x28ec588432983ea 0x39c110831d0096 0xac453a80070652 0x13ec3738cf11b72) (w 0x45c15d849881cf 0x39c0728389041e 0x221427d8cf10dce 0xac412584131106)) (q (w 0x1540008669000e 0x39e02a83a10282 0x28ec39b84270785 0x45c58886a702aa) (w 0x1f04466820f0226 0x33c405c8a7504e6 0x1c1ef82b11b72 0x224444788951082)))) (q (q (q (w 0x19a402a80e710ae 0x1a2c0b240558002 0x1334127403d807a 0x1542a38cf10222) (w 0x44412740b98002 0x30220a0ccf101cf 0x824450876f01b2 0x133c42182ed036e)) (q (w 0x274c18b403d807a 0x59405d884282cb 0x2e401e87c313b2 0xc1c1a8403d80aa) (w 0x76c4d288250ede 0x370c34f80430046 0xac40fa8cf11796 0x214c442883f0536))) (q (q (w 0xf402c816b1112 0xf60008055000e 0x21e458882870419 0xd6c07d86f08087) (w 0x81449a40558d52 0x2ee1568b108173 0x3ee186863511ad 0x18642448789073d)) (q (w 0x7f44768b050832 0xc268855b0252 0xc8a055c03d0156 0x7d41748d8b067a) (w 0x16f41f8831a82cb 0x2c7c2e285ed048e 0x73c1b5833d05ea 0xb420b5c29b1436))))) (q (q (q (q (w 0x1f0c19b81b78382 0x182c1ae819305e2 0x4055862d02d6 0x16f20b5c63d007a) (w 0xbc40db41c18ee2 0xd74055862d066e 0x223c01e860b0002 0x2b320b5c55b02d6)) (q (w 0x91c3e785bd0ee6 0x6de2f885ed08a2 0x6dc2e28b510d01 0x37d45a681cf067a) (w 0x21a434a81930ffe 0xa6c0b588970f96 0x2ac000866906ba 0x16a403c878682d7))) (q (q (w 0x8261158085141a 0xfac573801b0b3e 0x26bc227845d0f36 0xc33483650dc2) (w 0x12a4305863d0c5a 0xf420888451072 0x167c23382088443 0x26bc31e8ae70036)) (q (w 0x6340c8879b0dc2 0xde431680030442 0xf4055866902b6 0x7e40b1420982d6) (w 0x82433488410e12 0x5920b1c03d02d6 0x1df20fcc62d0676 0xb5c06c813d0226)))) (q (q (q (w 0x2dcc5a6820d03b2 0x1e1c4a28c8a8413 0x4e03c80128443 0xe1403cc221020e) (w 0x8241408aa31662 0x166c0fc86150c2e 0xaa40fa81a30452 0x212c316800306ae)) (q (w 0x56c0b185b91142 0x4055866902d6 0xae43be415b807a 0x18409c813b05ce) (w 0x1860fa8dc300ce 0x28bc45580791661 0x8a40fc86150c8a 0x63408183570942))) (q (q (w 0xf4316800302b6 0x228444b80010156 0x2d440b581631096 0xdd203cc66902c6) (w 0x172c01180ab8436 0xa6c151869f1b86 0x34c3d241038f8e 0x30d400181290206)) (q (w 0x65427d8b491626 0x1a541b1862d05aa 0xf403c864706ba 0x40c3e140d38002) (w 0x30d431682d501a6 0x64c27d8b491626 0x191c1ae869506c6 0x156c01e800100f2)))))) (q (q (q (q (q (w 0x8746b98c4681a7 0x370c2f282a482b7 0x12c0238d8b05ce 0x166c6d58b7502b6) (w 0x210c34a81f5151e 0x18b401e813301e2 0x1e427d86470002 0x2c4c2ea404781a6)) (q (w 0x12c09b880282b7 0x362c5378dc30182 0x56c6fc85e30bd2 0x166c6d5849316ea) (w 0x117422b84fb03ea 0x2dcc06e866682b7 0x56c3e18bff169a 0x15c421484571626))) (q (q (w 0x58e27d862d0ada 0xa4c6c585e51615 0x36ac0308135050e 0x1ee40b5c1f50b36) (w 0x58c27d862d1086 0x28fc2e480a48413 0x36ac61785b30bf6 0x14210ecc350246)) (q (w 0x1cc049805b0702 0x4c3c38945025e 0x57c4558a2f1662 0x4e25086e1012e) (w 0x242028c45102b5 0xd5c5ed8ac1055a 0x1f0c0fa805102aa 0x14627d8b130c5a)))) (q (q (q (w 0x88202dc4fb02d5 0x16cc2398bbb003e 0x36ac352849904ba 0x4a0adc4fb0246) (w 0x634001815b01b2 0xd5c37081910f4a 0x58c028862d00b6 0x1e406980470412)) (q (w 0x11e2ad8001007a 0x198a028c0dd0b55 0x13ec09184990bd2 0x16e2288dab08ee) (w 0x934189830b0155 0x40a055c29b1436 0x1b52069c0c30616 0x86c11b8bdb09ee))) (q (q (w 0xd8419f834301d2 0x8c05580d3067a 0xa6c0fa869f1b86 0x18b407888410d2a) (w 0x37644888570c8e 0xb5a074c0ab0d3d 0x882081c107153a 0x185c01281238006)) (q (w 0x7e437086050c2a 0x12840d1802586ae 0x215c5a680e91082 0x3743e0862d1122) (w 0x1e4000803d111e 0xa6c030415b808e 0x2104250802482c7 0x166c0ad818d02c6))))) (q (q (q (q (w 0x223c06e87c103ea 0x1e4000862d007a 0x193c0bd4025808e 0xc4c18582db06ea) (w 0xa6c1268a1b06d6 0xbba023cb4d16e6 0x4c3ec812f0386 0x962ad80248027)) (q (w 0x5941dd861512b1 0x93c088854714d2 0x25e419c40798a8e 0x6ac01284cf0a8e) (w 0xccc1a040dd804a 0x18c4ac415b8b72 0x58e2a386150c86 0xc9c00d858f02ed))) (q (q (w 0x1a2c31682f1005e 0x13340ff897902c6 0x942a3803d0006 0x1f6400a402f81ba) (w 0x940d2802e802b 0xbe0738164804b 0x37631e84d10ab6 0x2a3c01783bb0649)) (q (w 0x1a54268855b0c5a 0x4012889f01ba 0x1a8c14c820c805f 0x594168811303b2) (w 0x156c316863d066e 0xb2c6d540dd83ea 0x37445884fb0606 0xbc431681f50b36)))) (q (q (q (w 0x16e40c98b73169a 0x156c4328895007a 0x2124000802f0f92 0x9444f8025114a) (w 0x1e2017c0250062 0xbc000889f099a 0x4441ad4025804a 0xabc17182e7067a)) (q (w 0x25546ae82d70f42 0x3f431e860b066e 0xd0c10d8656805f 0x2ac0698b4906c2) (w 0xa6c6e1802309f6 0xbc3df40ab8d3e 0x220434f81d903ea 0x2b045a9402f800e))) (q (q (w 0xbc0c987ff049a 0xa6c34f80ab0826 0x22044428853007a 0x40fa8007004a) (w 0x1edc2ae86a8805f 0x114402840ab8e7e 0x2d342b68571043a 0x1c33481cf16e6)) (q (w 0x285206ec4fb0002 0x7d46e180610272 0x362c09a821c80c3 0x2c2c2f485e50ad6) (w 0x37403082870526 0x1efc055841309f6 0x220c017883f028a 0x214c01e80030cd2)))))))) (q (q (q (q (q (q (q (w 0x1c0128881110a 0x14402d402f8002 0x2dcc5a68a4508a2 0xaf40ad4051839e) (w 0x4ec0ec867c8157 0x3a206ec211041a 0xa6c34f8dc30046 0xae423c860081cf)) (q (w 0x214c073888281d3 0x1c02c883f110a 0xbc18f84130002 0x1402073c025007a) (w 0x2604281880d0082 0xd0c1b0821b114e 0x370c0698023067e 0x39c441829b0d3e))) (q (q (w 0x214c01e831f0826 0x16441f8561110a 0x40128007005e 0xbdc0f6857e8083) (w 0x34e343839b14f2 0x220c023829b00c1 0xf4442832110a6 0x1c02c883f0082)) (q (w 0xa14012802f0002 0xe43cf4025804a 0xc3348d5d1742 0x1bfc43e863d10f6) (w 0xbe0128873073a 0x334c12384571299 0xd0c34285c50bda 0xdac5d0833d067e)))) (q (q (q (w 0xbc3de81930ffe 0x18b4334887d0c7a 0x9443d829b10e6 0x31c300402f8002) (w 0x1c0c075862f0392 0xd0c60586c30cfe 0x1ac16d833d067e 0xac432c87510ede)) (q (w 0x108201cc29b0c5a 0x67c07e86e109a2 0x4cc0948039007b 0x21ec3348ba110ee) (w 0xd7a01cc001004a 0xcf433f80150c2a 0x1ffc6fa89c5060e 0xe43de82f10326))) (q (q (w 0xbc32386951742 0x21ec334835d0536 0x9443980010c5a 0x13440a08874805f) (w 0x20f407886691742 0xe60008025005e 0x44430a83d90989 0x21d4678814103f2)) (q (w 0xd5c3348ba10c5a 0xbc41e80010346 0x6b40094041804a 0xc4b580138f3e) (w 0x1041ab86691742 0x443980390f7a 0x11e012802f107a 0x4c409b86e317a5))))) (q (q (q (q (w 0x254c009405996ea 0x21d40fa804700b2 0x19a45d0884f0006 0xe43de804106ae) (w 0xbc41e800110e6 0x1e443a4013804a 0x40128013099a 0x11b40e580548027)) (q (w 0x1f41ad81c3010e 0xbaa017c1a70302 0xdf4524856f0c06 0x18f40ca845d1aba) (w 0x7bc184821e8073 0x1c9c4d885ad126a 0xbc694833d01b2 0x67c1ae82ed0006))) (q (q (w 0x4009887110ee 0x33c443a402f804a 0xe43cf802f0222 0x21f4000887310f6) (w 0x5f43a2402f804a 0x16c42e283571866 0x2a9422e8bf50be2 0x4439887b0f3e)) (q (w 0x98201cc689004a 0xcc459888ab146a 0xe41ab81bf0d12 0xc43e802f107a) (w 0x33c40a3402f804a 0x2f4004833f0a5e 0x1d440138d830462 0x47c3b78e0b0622)))) (q (q (q (w 0x214201cc2b114ea 0x2ec08e80650d7a 0x47c6dc8cf11b86 0x21dc33488750562) (w 0x21c4000887b0a12 0x2a9422e80250026 0x4cc01780390f3e 0x21ec009887110e6)) (q (w 0x40128877109e 0x47c35e82948083 0x77440140478562 0x370c08e820d00ab) (w 0xac408f8cf103ea 0x4c438800110ea 0x7740234061804a 0x33c4277811d1b36))) (q (q (w 0x21d41588a751b72 0x28c3348061050e 0x4cc01780390082 0x21ec009887110e6) (w 0x940008877109e 0x1ef46d48874805f 0x944388001005e 0x316c59b402f8026)) (q (w 0x7d40fb869f1b86 0x357443a80418536 0x21c443e86ff0c7a 0x3c441e813310e6) (w 0x9443d8013005e 0x11740c440478002 0x10462d8023032a 0x7d40fb869f1b86)))))) (q (q (q (q (q (w 0x58404b40238536 0x8c43a40418aaa 0x4cc078883d008e 0x443d884f10ee) (w 0x4c012887310e2 0x7042f64047805e 0x2b5418d826d0e22 0x167c2a8406185ea)) (q (w 0x2b403082370456 0x37d419e80030342 0x115c43b8d5d0f3e 0x1bfc3ff8307126e) (w 0x64c43e863d005e 0x414d80470f7a 0x1d34012887310f6 0x30e4178830701b2))) (q (q (w 0xbc1ae829b0ffe 0x21ec02387bd0236 0x4c43888730002 0xd5c3794061804a) (w 0x1e7c030883d0d12 0x21c4001887d19de 0x11c3de802f10e6 0x18600080250026)) (q (w 0x1bb41c38c0b18a9 0x1ffc32684a50626 0x1ae14d8df50326 0xe542fc856505b1) (w 0x316c173806703e2 0x7dc6e18d1f1ba2 0x1e608d803703ea 0x115c52f8b071751)))) (q (q (q (w 0x1e443a407d88a2 0x21ec43b884f00c2 0x4c43880470f7a 0x25e012800110e6) (w 0xba417382b709dd 0x2ee0fa8874815b 0x25c1438293015a 0x1ef4030806b0236)) (q (w 0x19a4439802f008e 0x443d884f10ee 0xbe012801310e2 0x27da023c025071a) (w 0x400988711b52 0xc7c01280470f7a 0x11e012802f10fa 0x1c3c4d983770135))) (q (q (w 0xb6c10f875d193e 0x1d447058009067e 0x244c4bb40098622 0x319c2e285f1089e) (w 0x2441e868b06ae 0x19a43de82b114ea 0x11c2b0884f10ee 0x21ec0098871005e)) (q (w 0x20f2030c001004a 0x276453a80090402 0x19a403081330562 0x158442788770006) (w 0x4c438802f008e 0x26000802510f6 0x80c509811119fd 0xc1c428899501b2))))) (q (q (q (q (w 0x1a2c5528281137e 0x21ec004829b107a 0x18601780250002 0x1ef44ec8c811b49) (w 0x20f40e2868b00c2 0x24140829b154a 0x21ec0098871005e 0x2d2004c001004a)) (q (w 0xb74108820d1226 0x194351406185c2 0x2ec62d8211008a 0x20f414d887705b6) (w 0x4c438800901e2 0x94000884f10f6 0x195c0a884b280d7 0x17dc31989810a06))) (q (q (w 0xa6c18989cd0b6a 0x21dc030806b012f 0x19a442781ab0ac2 0x3c441e829b12ae) (w 0x4c438802f008e 0x1ef4004800110f6 0x1a5c3c34061804a 0x174148406b803e)) (q (w 0x1ac2b9809b8422 0x213c43b818702ba 0xfe2063c1ab0ac2 0x31c08888f1003e) (w 0x1f1c1b387270616 0x255c2a7887700c2 0x11c078883d0536 0x21ec0098871005e)))) (q (q (q (w 0x943de80090002 0x15cc055806a80c3 0x255c42781ab10ee 0x26c078883d0616) (w 0xa6c4ab81ab0ac2 0x23c2035c0f1107a 0xd9c393806b0112 0x18419e83590f8e)) (q (w 0x3c441e829b0006 0xbc02380090f7a 0x443d801310e2 0xb847254061804a) (w 0x23c456b878680d7 0x1bc04c83828113 0x11bc183808911b6 0x66400c80411436))) (q (q (w 0x158443d800312ae 0x6ac2a780f1107a 0x1d1c36b879f0f7a 0x184017800110ee) (w 0x24078883d067a 0x1cf2020c0250f7a 0x140c32b806b080a 0x16d404b86331302)) (q (w 0x21dc0208313139a 0x3c441e829b0ac2 0xbc02380090f7a 0x213c43d801310e2) (w 0x1063348001004a 0x6640f78e4d0db5 0x1f1c1b58367053e 0x20f414d80610082))))))) (q (q (q (q (q (q (w 0x213c43b87bd01e2 0x21c401780470ac2 0x4012887b0026 0x302c57f40098012) (w 0xddc1e2404180ce 0x7cc2b98c9f1572 0x1cd419f829b03ea 0x18608d809705b6)) (q (w 0x316c10880450d45 0x46c04b82db00c2 0x1041fc829b0082 0x11608d829b012e) (w 0x46c63385c50541 0x24022883d0d16 0x4c4388561008e 0x443b884f10f6))) (q (q (w 0xcf401780250cd2 0x7d43bb8ba480c3 0x13434d82150b6a 0x2b2c1fc82e9085a) (w 0x1040308ad31a3a 0x11c42788770cd2 0x21c408d800110f6 0x1ae00480250026)) (q (w 0xfe415b8e370041 0xa74149806105ca 0x46c022806b050e 0x213c43b86690012) (w 0x21c401780470ac2 0x4012887b0026 0xae406082e68013 0x961588a748027)))) (q (q (q (w 0xbe32a82470ca1 0x7643df80fd05ad 0xb8c1068139055e 0x11e6e181f505d2) (w 0x1a8c11981131871 0x1eac37e406198ca 0x2261478bb680d7 0xd0c19f83110d89)) (q (w 0x2241418148812f 0x2f2c1808c388137 0x214418481930562 0x22055c1930cea) (w 0x25c28940c181ee 0x31e17887d4812f 0x2142060c55b0181 0x2e2a073c935124a))) (q (q (w 0x1a6a08ec5a70b46 0x20c363849904f6 0xac4632806d0242 0x6cc48841218dce) (w 0xb1c0ed83188273 0xe5c4cd413b858a 0x16b40368a6c8283 0x2d120a3cca7068a)) (q (w 0x26bc1bd4149833e 0x43a0a8c549034a 0x18342a1410f82ba 0x212a067c487019e) (w 0x21ea0adc84109f6 0x21d20b0c8b109f6 0x1ef20b1c8a109f6 0xa342f8416592d2))))) (q (q (q (q (w 0x5de30f887e82d7 0x5ee18683150df9 0x22720bec0030bdd 0xc45541878006) (w 0x65600184608313 0xd3a0cfc0030b0d 0xc03141a18006 0x696001821680c7)) (q (w 0xea07fc00301fd 0x13340a840038006 0xeec0e8403b8a3a 0x2b2c1d78bce82a3) (w 0x45c1e141a78562 0x2e7452f8080822f 0x14dc53d40818a5a 0xac446141b38b9a))) (q (q (w 0xbdc17d41bf8236 0x327c70785728383 0xdbc53241c39a0e 0x16fc2e0808e838b) (w 0x5f60e2817c811f 0x1d6a0e2c2ad1221 0xe520e5c7cf050e 0x46c4e58245006e)) (q (w 0x7c6298832d0562 0x1b3a0fcc135096d 0x14b425381591346 0x18e4707834905fe) (w 0x36c4ca802718ca 0x5fa0acc2b1058a 0x9c06d8bcf0486 0x31941588995058a)))) (q (q (q (w 0x5fe11d8abc804f 0x19c2040c08117c9 0x1b120ffc5cd0a66 0x282c450420182b2) (w 0x30405f80f28413 0x2e2c045884481e7 0x169c2d188ad1152 0x85e045883e842b)) (q (w 0x86e6668113028d 0x1aa0e5c1cb1281 0xa9c43e406b9b8e 0x85e10b888a843b) (w 0xb12110c1391075 0x304441415382a6 0x30444542299146 0xc5c447422b916a))) (q (q (w 0x1de45cf828a8463 0x168c6b688908467 0x2134060883e846f 0x220406088988487) (w 0x5661868158848b 0x9f2123c2b11c2d 0x22b2125c2b11796 0x21b2127c8850182)) (q (w 0x2142130c8530182 0xac408d89350d6a 0xc540bc815284db 0x7d42d2857482f3) (w 0x370c56384ee84e7 0xd14041427b9b72 0xc3c03b8c7484fb 0x366c0b682e480ef)))))) (q (q (q (q (q (w 0x2f20b6c2b10692 0x1dbc4ca806d04fa 0x2f61888345199a 0x220213ec49908fd) (w 0x8744394217842e 0x5ae22e816a8507 0xa2e44689fd10fd 0x85c06080491131)) (q (w 0x30445940498456 0x26dc0e0428d9112 0x24d411f88508383 0x3944fe8874851f) (w 0xa7e147829181b2 0x2bc1c9856504f9 0x344b88b951c1e 0x244411086a30d4e))) (q (q (w 0x223c08982e10742 0x80c0458143027e 0x9741628843040a 0x77410d8ca70316) (w 0x226c1148291126a 0x205463282b10952 0x394145400d853e 0x15645fd40af81b2)) (q (w 0x82400688a08287 0x284c05c8afe801b 0x5fc09c40b98236 0x99c2e38dbf004e) (w 0x1eba101c3a10562 0x6542ac84471542 0x364286851f12d6 0x132464c8d570732)))) (q (q (q (w 0x31840888273111a 0x3407980bf19e2 0xbd409d40f38002 0x4c407288cd0e1a) (w 0x33c4139820f10fe 0x319400482b11b72 0x5cc577810e8263 0x6c0438175033e)) (q (w 0xcc413f81430d52 0x6da043c1a3135e 0x4e414380c908ae 0x3cc09840c98b8e) (w 0x92a079c00d0002 0x333403b83690612 0x43e632811d068a 0x43c12780af0155))) (q (q (w 0x12a40c9867518ca 0x2be00680f30182 0x31941878309048d 0x91a087c2b11796) (w 0xda44ca8239067e 0x64c055810f06da 0x2ae1588bcb18ca 0x2ac087c1e31109)) (q (w 0x4ee004810c8263 0x3cc00680af0261 0x4b43b28786815f 0x6d40018b05097a) (w 0xe82001cc990992 0xa3c13381390b8e 0x394079c2b1119a 0x2242001c0030506))))) (q (q (q (q (w 0x19a4001812d842a 0x1c05f821c8007 0xc098c353042e 0xc02482428007) (w 0x292001c1310952 0x2e2c08286770bea 0x1d62024c345023a 0x10b463885390e62)) (q (w 0x19dc2fa86370b2e 0x2962e983470ce6 0x125c23b853906a9 0x1c0401585d10eba) (w 0x1dc4f481a70092 0x394052811d068a 0x75c427402b875e 0x2aa4001404990a6))) (q (q (w 0x29600680af0002 0x30444c81d710fd 0x7b40b48166820b 0x1a1c06982f70aee) (w 0x134c446892d0736 0xd4c05f8623006a 0x1eba069c1050276 0x295444c851d0022)) (q (w 0x3940008009021a 0xc05280d30916 0x80a001c00d015e 0x46001800d1152) (w 0x3400888a90155 0x5fc01340118006 0x9b46df8267048e 0x21a41d085c70562)))) (q (q (q (w 0x225c0eb888b1152 0xb340fd82b2804f 0x333c01340a589a6 0x21f444b81d71116) (w 0x9e0018011001a 0xac07288a901e5 0x44013800710d2 0xed2008c003001a)) (q (w 0x1c641a6821905ea 0x7dc13683f30946 0x21a41588da504aa 0x34008822b1152) (w 0xc45480ab0006 0x70444b4027801a 0x22d400480270057 0x2c2013c0030022))) (q (q (w 0x1a40c8829d08ba 0x1e1c039809480d3 0x9fc0c4809595de 0x346d480268157) (w 0xe00180110456 0x362d0838910ed 0x25c400e82491371 0x2f9a008cab1117e)) (q (w 0x9e298885f03f2 0x7c2057c00910fd 0x18c411b853111e6 0x13f45eb40b18ac2) (w 0x35e06b8d2681a7 0x3ce34581b10149 0x4140578881111a 0x220c0eb8874820b))))))))) (q (q (q (q (q (q (q (q (w 0x33c0314131911e 0x50e0eb82648273 0x157a082c1050485 0x27c42788a51089e) (w 0x22140eb887701ca 0x59e42281b10b42 0x5a62788529040d 0x324425881190789)) (q (w 0x4661f4853508f6 0x5ce05780d9195d 0xa6c1b6818d0149 0xd7418888890d22) (w 0x2960eb86690c8e 0x94c2948a631105 0x6c41d08a9b05ee 0x4052883f0c62))) (q (q (w 0xe8a052c1d70006 0x2ec0c5419593a6 0x2ee1588877058e 0x383c1a489b30c7d) (w 0x381c3628655081e 0x28c40bd419f8c62 0x2ec0cf830d02f7 0x12443b89a10152)) (q (w 0x20fa024c5610c62 0x8140c5405380a6 0x27a40b3806b80d6 0x31940bc8dfb0152) (w 0x654318804901ca 0x1260018001014a 0x37ec653806b13d1 0x8d2052c0e502f2)))) (q (q (q (w 0x36dc27881d90b62 0x5ea05dc5d71b36 0x24d20b3c20102b2 0x329c3188c3f00d6) (w 0x1ae158820f1342 0x1ac0b381431101 0x26846538631187e 0x50c4b288908287)) (q (w 0x29443941438c8e 0x1aa052cc651122 0x56400686fd1462 0x319465389a1014a) (w 0xc02480010286 0x219457c885a801b 0x26841a486ac8093 0x1246d280b9194e))) (q (q (w 0x2d640d881688093 0x12602487131626 0x12425480070229 0x1260018001001a) (w 0x8cc10587310231 0x14c4058802711e6 0x225431883fd1ada 0x70a013c2370172)) (q (w 0x369408d82270cde 0x28f411b80b901c2 0x1243188cd7004e 0x360008003001a) (w 0x9e00680e502e5 0x6a024c24f012d 0x27c08885e1019e 0x15244bc82b110a2))))) (q (q (q (q (w 0x122c004810d099a 0x12412181050362 0x93c001802702f2 0x9e0008561001a) (w 0x17f415a86bb0451 0xb140ee85b309ea 0x5e46e381531446 0x126130824f0592)) (q (w 0x1ae53a85f91479 0xa1c50981370421 0x36c05d86c50ae6 0x93c02480d901c2) (w 0x1261d6806b04c2 0x9a428481cd14dd 0x1a9c37e82290e6e 0x27c10781131346))) (q (q (w 0x98412782b104ba 0x10c2b989b0813f 0x27c07080db0582 0x9841278049061a) (w 0x126146806b138e 0x1c8435081550451 0x16cc0ee83a700b6 0xe244f585d70932)) (q (w 0x2443f817701ca 0x914146806b0092 0xc323824f004e 0x2e2013c00d0002) (w 0x428b8c2901b2 0x340138007015e 0x2cc0c9809a8093 0x191c1ae8865112a)))) (q (q (q (w 0x12401380010006 0x2da02dc8a50742 0x25c000409b8012 0x9fc04a40978006) (w 0x27e6d4888e812b 0x206409a856511c9 0x284a052c2c90586 0x36c09a80bb0ae6)) (q (w 0x7741d680b901b2 0x27c03581d5014a 0x34024809b00b6 0x31940018001004e) (w 0xfb452f87a8813f 0x27c03581be814b 0x9c006805b012e 0x25204bc0030002))) (q (q (w 0xf3c3d381b9136e 0x2afc278845d0502 0x1c4c58988ad1602 0x26c00180971122) (w 0x16c00680270092 0x2482006c7c90007 0x2584066801b0c06 0x3dc26a85590aa6)) (q (w 0x9e26484811aae 0x1b445ce81570ebd 0x8942d9870105be 0x26e405481ff0dce) (w 0x18c427d80fb1342 0x12600187c518ca 0x6144d08e3f024d 0x32c431885c717ca)))))) (q (q (q (q (q (w 0x1c12f87c518ca 0x1c12f405b8006 0x27e5be8a6e812f 0x171c054c38f19e2) (w 0x13343e687c90f86 0xc3e080010182 0x2c60e087cc815f 0x1f7c3e487c300b6)) (q (w 0xc3e080af0f7e 0x9c02487bc80b7 0xc06087cd00b6 0x7cc4014049801a) (w 0x132404340af8426 0x1ee429483bb097a 0x1674088833d0212 0x36e42e38aa9071e))) (q (q (w 0x1f2c3e181f519e2 0x1efc06087cd0092 0x4006805b0006 0x371c06c80ba8093) (w 0x1c3de83ad012e 0xb7a043c0030092 0x11745fa85cb098e 0x319454f87910212)) (q (w 0xcc0b580548167 0x21c13d84ef04d2 0x7d46b58db918b6 0xac408f80390f86) (w 0x12404b800700d6 0x1f14000805b001a 0x5c001c00318ca 0xce2a48138801b)))) (q (q (q (w 0xc35c841d0299 0xbb40a480028073 0x49407782888093 0x1ec03a87870006) (w 0xc26880030092 0x171c05480008093 0x7ac04680fe80ab 0xeac33281df1506)) (q (w 0x26bc354801b0b7e 0x4a426883310d72 0xc0fe80490352 0x1b04095405b8c42) (w 0x98c210833d02ba 0x88c090830718f2 0x16c4508163131e 0x154447800d10ea))) (q (q (w 0x4a426884a90266 0x12401880030352 0x9ec05a804280ab 0x35c2eb831d0446) (w 0x16c0bb822b0dce 0x5c43f80311bf6 0x22644518db90562 0xd742548055115a)) (q (w 0x12400181a909a2 0x742018c0c10002 0x4a426880310066 0xc602480030352) (w 0x87c4ca8b2f1269 0x47c2988e0f193e 0xc408780030266 0xce0008ca70562))))) (q (q (q (q (w 0xc099816d1b8d 0x12dc42f85888087 0x1a745ba82e1006e 0x10c64f86fd052a) (w 0x329c6d78531046e 0x47c2b0802518ca 0x2222024c0010562 0x156006826f0062)) (q (w 0x48418484f90395 0xd142d68971172a 0x40998c6500ee 0x221400182d300aa) (w 0x34004888d10e2 0x2bc106405b8062 0x24440e2823b08ba 0x40018133124a))) (q (q (w 0xe3c505406b80aa 0x4004888d00aa 0x1d600680310826 0xb4c07380df00d5) (w 0x21c46fd88850006 0x34004888d194e 0x1ae02d80010062 0x1b409084f90281)) (q (w 0x8641a486390192 0xac40998c6500d6 0x21c46fd888500aa 0x14b4299805b0002) (w 0x34004888d00ea 0x1ae001803105a6 0x1b7c52f82fd039d 0x19bc38087031a22)))) (q (q (q (w 0x265404181db0692 0x14cc296806b10a2 0x1540998c6500ea 0x21c4442800305a6) (w 0x4004888d194e 0x16e006803100b6 0x7242d9816f1879 0x1c0438189b90102)) (q (w 0x9431884fb01f6 0x21c44468ca700b6 0x40998c65110a 0xc16980550012) (w 0x24d202dc031001a 0x87c14d81471816 0x1247078c9f0066 0x21fc43b8ca70a62))) (q (q (w 0x3194169805b000e 0x3400480010006 0x72a019c0550062 0x18dc613845b08aa) (w 0x188407481990c5e 0x3e449a894b0392 0x1f8428e86fd0dbe 0x16b41b583091be2)) (q (w 0xd1414d841303e6 0x2f403b8aa91376 0x3194442805310e2 0x158402a80030266) (w 0x24019810d194e 0x1260008031001a 0x244c08884090071 0xa0c0458ccd05da))))))) (q (q (q (q (q (q (w 0x4340d585610826 0xe600180310012 0x12b404e8cf10015 0x31940ee80050017) (w 0x1637e82b10002 0x302c4788cff1549 0x1240038003003e 0x36400680330002)) (q (w 0x7c00580ea803f 0x4cc6328005126a 0x1bf435f86310006 0x21dc01c80250086) (w 0x4346538049000e 0xc400680090066 0x1c400d40038002 0x14a40cd40058656))) (q (q (w 0x158433480ca8017 0xcdc45c400d8006 0x284445401f8006 0x1f415640258006) (w 0x7641a18ad50d3e 0x27840108b73006e 0x4f406c82cf1bea 0x286c14d82f1060e)) (q (w 0x22a4434811b0002 0x5c3e5819306ba 0xc600188b1004a 0xc444b804f1115) (w 0x171c67d40338006 0x46c25488b10412 0xce00b87cb0066 0xc4019802b1169)))) (q (q (q (w 0xba40268b2a8057 0xd1467d8ad31596 0xc614d80410236 0x12a4000814f0411) (w 0xce00b87cb004a 0xa4c38c80410d35 0x172c15b80ad069a 0x362c62d82e705d2)) (q (w 0x22a443483c103ea 0x8243e580010236 0xac25488b10066 0x147a012c017004a) (w 0xe6424884c9194a 0x31a015c003004a 0x40c04740338006 0x5d400f80950c3a))) (q (q (w 0xe440de837f0fea 0x42c2c583cf0346 0xeb42dc85230faa 0x94006800301aa) (w 0x5c60d8032801b 0x9405f800d111a 0xc0e3400d8056 0xac0068881006a)) (q (w 0x227a006c025017e 0x9c3df401f803a 0x1f2464987c2804b 0x3431880170f72) (w 0xc07880248057 0x31942e38226804b 0xc25080048067 0x1f2401987c2800b))))) (q (q (q (q (w 0xac07887c5004a 0x1f0a012c003001a 0x1f043e28c650046 0x943e680c10f7e) (w 0x5c00087c9001a 0x19437681e08047 0x370c1068219014a 0x117414e80b3098e)) (q (w 0x7d43e28c650146 0x65a015c00303ce 0x2640c081a50032 0x26dc002827f0aba) (w 0xc1ab810b0372 0x1efc0158791000b 0x1f0c3dc87cd0182 0x1f0400087c90046))) (q (q (w 0x2c40068017004a 0x222200bc025002e 0x8a200cc0030142 0x42c16781d90d3e) (w 0xa6c4d5836d060e 0x912011c0030032 0x4c2012c0030376 0x122c01286311926)) (q (w 0x640118193001a 0x4cc000835d05e2 0xa5c5354019802e 0x1a7423e8c5b1572) (w 0x8e08d8c650e62 0x2240118cdf0df9 0x258c2738021156a 0x2252010c00d0236)))) (q (q (q (w 0x112012c0030376 0x31940128cdf0062 0x640108193001a 0x45a00cc001002e) (w 0x17f437c82e70e5e 0x16742cc85b510be 0x171c1a4834b057e 0x221444181f51962)) (q (w 0x341d0802718ca 0x223400287a08043 0x8a40fa8749004e 0xe8409980210486) (w 0x8600080170032 0x8dc02f88f31669 0x158412c89cb0a62 0x223a012c6310236))) (q (q (w 0x6cc01280030376 0x53c08d8c910742 0x8400c8001001a 0x641d04025802e) (w 0x1e414980ac804f 0x7d46c585a50b96 0x1e92015c11b18ca 0x4cc4518843000a)) (q (w 0x4677802b0952 0x9c00680170042 0x3b2002c019004a 0x8c36d400d8006) (w 0x237409f8067033a 0x7dc62d8749001a 0x3608d8c6503ea 0x228c42180f3111d)))))) (q (q (q (q (q (w 0x64002848b001a 0x9c01280170042 0x2c45f40058002 0x21fc43a800b868a) (w 0x7d46ff819a801b 0x23143d74017868a 0x2ac44b8801e8033 0x2d241a2800b1372)) (q (w 0x292407e80188017 0x3427d800b1166 0x140048c6509a2 0x14b400e400b8006) (w 0x26e445f8ab10616 0x1f340b28345131e 0x31940c1800b0f92 0x2e00180050012))) (q (q (w 0x3600181290079 0x9d40978073122d 0x5419a82ab04e2 0x1f744d78337012a) (w 0xd141b5818d031e 0xbc43e487cd0536 0x1a4c000800b001a 0x15841ae80050012)) (q (w 0x11c441400b8006 0xd141b58c75060e 0x2c444888d0536 0x1400480010b72) (w 0x3c43e6400b8006 0x1efa006c0030486 0x239a00ac003028a 0x210c2e3838f013e)))) (q (q (q (w 0xc078884909a2 0x14004800d0002 0x25c200ac00b002a 0x124c01485d500ae) (w 0xbc2d9840b02de 0x59431889b903fe 0x1f14004800d0306 0x6600180050f7a)) (q (w 0xe3c29985631a7d 0x13e43e1801f8b8e 0x143de8c6509e6 0x1a6a010c6470f92) (w 0x12543978b750026 0x14cc02585fb0786 0xe3c4738a6f0b32 0x1f0c009c5c703ea))) (q (q (w 0x3463280190042 0x143de80090f92 0x2e00580150002 0x104c2a083a513ed) (w 0x14c42548005192e 0x14004800b016e 0x12a407889c0801b 0x1ef200ac003000a)) (q (w 0x2c0028015000e 0x2dac6cf400b801a 0xa6417c8dbf03ea 0x4744d583691712) (w 0x363bf8193068a 0x41c00d85590245 0x25743a0860d0b7e 0x26bc19b862517be))))) (q (q (q (q (w 0x1a4c00185b90dc2 0x21ec4c58000802b 0x64c002800910fe 0x26ac14d800c8033) (w 0x1a7c2ed400d8326 0x5fc156823f0856 0x93414d8df505b6 0x1dfc6bf800d1166)) (q (w 0x2dcc5a68cdf00c2 0x1400480190002 0x292a006c00b0326 0x25ac4d18b55173e) (w 0x2dba00ccb7312a6 0xa744b589531816 0x90435340218006 0xcf40be8acb01b2))) (q (q (w 0x4bc04981a10716 0x1e7c3a7806f0f0e 0x68c2508b730042 0x342011c0030dc2) (w 0x15a445f8e0f00fe 0x13d406980230aca 0x7fc43b84f109fa 0x8e004887f0c62)) (q (w 0x2ac4008847f04ad 0x2e7439c8d111596 0xbc01685b30a5a 0x12a40ff80231372) (w 0x21f411e868f0c62 0x21dc004887f0ac2 0xc002887b0002 0x4bc0d080948023)))) (q (q (q (w 0x24c0d18023935e 0x2f9c6488504804b 0x94438811b0a62 0x843cf806f0f0e) (w 0x191c43d887716e6 0x2443f81a301ea 0x8a010c00301aa 0x3d403787870126)) (q (w 0x8e00180d50346 0x1e7c011846910e1 0x2443f80210322 0x1441e80110002) (w 0x3194005800d09e2 0x3e001800e8043 0xc4d786e10129 0x2413c887e8047))) (q (q (w 0x3c0c48022804b 0x1e7c0128871035a 0x20f4008802111d2 0x340028c6510f6) (w 0x32c442140118016 0x263c4dc85b50cd6 0x21340ad884b1092 0x140048561108a)) (q (w 0x2d3400c40218006 0x58400f81628033 0x1427d84f309f2 0x14cc1cb80e28047) (w 0x2b3c2b68571039e 0x2282012cb4d16e6 0x8c4588d350026 0x319400580110002)))))))) (q (q (q (q (q (w 0xcbc32f869c804f 0xe842d985e50e7a 0x25c45588b7f007e 0x26e4017866b1596) (w 0x9ac0138631131e 0x2c00680110046 0x8e001800118ca 0x21437a81d304b5)) (q (w 0xe2c599833d03ca 0x1400487af0b72 0x9e00184a10346 0x195401781ef0121) (w 0x1e3c182862f01ba 0x6241b982f302be 0x12840c380270502 0x5dc47480510f5e))) (q (q (w 0x8c45688b3116a 0x16e434780210002 0x44006856118ca 0xc002800b0012) (w 0x1400a89c08043 0x18345d18122802b 0x25742df81e90dc2 0x1a4c5ef80150cc2)) (q (w 0x104400285b91382 0x64400c40158006 0x1e9200cc4f909e6 0x3d4011c00f0156) (w 0x9e00189af0346 0x13e400f80191416 0x6627884f30c8e 0x16844428371004d)))) (q (q (q (w 0x191c1d0801f0032 0x104427c84f3000e 0x1400484f1002a 0x210a00ac0030ac2) (w 0x23a400380130046 0x541d08025031a 0x44632800d0002 0x844d786e10016)) (q (w 0x4c50540198006 0x541d08019000e 0x3400880210002 0x252009c00b18ca) (w 0x1b844d781a30502 0x22144228abf0f4e 0x1c1d088e90026 0x440108001002a))) (q (q (w 0xc632800b001a 0x17c421b8a3e8027 0x2a3422e80691936 0x2ac45988ad0f5e) (w 0x3c00384f309f2 0x68c09d89af0dc2 0x5600180050012 0x5447480ab0f5d)) (q (w 0x3c37089af0346 0x4c42688b30276 0x319400880210002 0x3400280090016) (w 0xc16b400b8006 0x3e00185b8801b 0x1282008c00303d1 0xc0c140138006))))) (q (q (q (w 0x6600187d8802b 0x3c200fc003064d 0xc02c40218006 0x134400b82448007) (w 0x1252011c0211082 0x2c44a4025818a 0x133400b8000804f 0xa341d0889f004e)) (q (w 0x1443d82850952 0x2c011888e802f 0x2c3e080010952 0x17ec01289048047) (w 0x29bc2cc8c2f085a 0x239c00185c7071e 0x4447800383ea 0x21cc44884a90046))) (q (q (w 0x2c6328017000a 0x8e00580050a0e 0x9643a8a89045d 0x5c005863b0461) (w 0x54453740278002 0x1ee4014c8430b8e 0x8c00a808b004e 0x210a00ac001002e)) (w 0x4b400188a10116 0x1400a80270506 0x19a400b800b18ca 0x5601180010952))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,40),(1,21103786607845173831623756555070283801),(2,213),(3,712789),(4,2089172),(5,97),(6,1098981675118133396),(7,245),(8,1351813),(9,1581245),(10,14429446268),(11,112),(12,1220742),(13,14631420108),(14,314474553079813667132507963450),(15,15101255812),(16,1581209),(17,1835135),(18,954832945628586025),(20,557138004525464254896774053929),(29,16980386007),(41,1013427578130317376),(49,8302034752147771941024),(77,14228111447),(83,67103352950386161659199511),(97,508942496182009897),(128,65289078529574342988202117),(157,14363033726),(184,5192853998652575074272923622055969),(270,1013426472713093184),(276,8456552534),(277,138546921832534),(278,105563384610880),(286,9298122900026627358745),(289,105561572687936),(290,123153758814294),(296,1013432525932642388),(315,123155570753623),(526,84122639843460),(548,9445746397715736682649),(652,1153045214095073440),(673,137454054760658),(722,7181492262),(797,572019281995767849),(873,572024230469156911),(932,508929300431577105),(1119,69827377741886),(1129,69827243286566),(1161,119307280056404),(1172,123709487784071),(1212,1013431976446238880),(1216,508966136890007593),(1217,981902380739707084),(1267,9445746397715938082969),(1292,21104029996757999467943174895263260718),(1335,60480052314153),(1342,9445746394417134698656),(1348,116556756279380),(1368,69827377872958),(1484,999917878961037335),(1552,999917878962077875),(1586,67),(1599,69827377741889),(1622,15101255815),(1732,60480052051990),(1761,56628070391816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2595268 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0xd140f788d30da5 0x14644bc801a804f 0x14a41ae8691099a 0x5c44c0801d09b6) (w 0x30c1b5830b031a 0x2ac434888bf0a52 0x191c011866918ca 0x414d834506ba)) (q (w 0x8b200ac017002a 0x6e00287bd0042 0x362200ec0210051 0x7d453784cd1732) (w 0x12a443a8a8904a2 0x15240538d888053 0x1f0c0fa85c7099a 0x7d42d280028057))) (q (q (w 0x30842a180628007 0x4400686170c3a 0x3c009801f0032 0x133465685490362) (w 0xac0018843001b 0x2c63280050052 0x400a801d0952 0x872001c0170046)) (q (w 0x140008023004a 0x10044f38982801f 0x1a4450c85290892 0xd1448980c318fe) (w 0x6c3de802706ba 0x21c40078647047a 0x2c632800510ee 0xc0118669002e)))) (q (q (q (w 0x18ec441400f8002 0x14007800700a6 0x40018023002e 0x1e01d822a8007) (w 0x3e3e082770489 0x6ac080841d0295 0x8a46e1812900ba 0xa6c1ae80031252)) (q (w 0x3c2678001002e 0x1f32007c00b0006 0x3c09d40118012 0xc00880210486) (w 0x14001809b000a 0x460048898801f 0x6bc53e800d0d21 0x7d43a487af08e2))) (q (q (w 0x1c26686470452 0x44000800f0012 0x1400580170006 0x1409d40018952) (w 0x10006 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h78 h79 h91 h100 h114 h116 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u114 (R u100 Z2676 100) 114) 116)
  have u120 := (R u116 (R u114 (R u100 Z2685 100) 114) 116)
  have u124 := (R u116 (R u114 (R u100 Z2687 100) 114) 116)
  have u84 := (R u116 (R u114 (R u100 Z2689 100) 114) 116)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2595268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4014,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z986 u84 84) u91 91) u115 115),Z1905,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u78 Z284 78),Z4124,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1182,(R u121 Z2093 121),Z3261⟩,⟨Z499,(R u85 Z1475 85),(R Z2351 u14 14),Z3524⟩,⟨(R u79 Z770 79),Z1651,Z2487,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4035,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1053 21),(R u101 Z1941 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z349 u69 69),(R Z4152 u115 115),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1203,Z2166,Z3323⟩,⟨(R Z534 u15 15),(R u78 Z1529 78),(R u78 Z2373 78),Z3632⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3908⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,(R u21 Z1082 21),(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨(R u1 Z408 1),Z1305,Z2220,Z3417⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1557,Z2411,Z3668⟩,⟨Z821,Z1785,(R u114 Z2797 114),Z3931⟩⟩,⟨⟨⟨Z149,Z4093,Z149,Z149⟩,(R u21 Z1131 21),(R Z2033 u36 36),Z3207⟩,⟨Z473,(R u27 Z1358 27),(R u37 Z2287 37),Z3475⟩,⟨(R u79 (R u78 Z648 78) 79),Z1609,Z2435,Z3757⟩,⟨(R Z908 u50 50),(R u116 (R u100 Z1864 100) 116),(R (R Z2855 u115 115) u120 120),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4019 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1001,(R u37 Z1910 37),(R u121 Z2933 121)⟩,⟨⟨(R u78 Z290 78),(R Z4129 u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1190,(R u121 Z2106 121),Z3294⟩,⟨(R u78 Z503 78),Z1501,Z2358,Z3547⟩,⟨(R u79 Z774 79),Z1655,(R u116 (R u114 Z2580 114) 116),Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4040,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u37 Z1960 37),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z372,Z4158,Z372,Z372⟩,Z1222,Z2170,Z3328⟩,⟨(R u79 Z545 79),(R u78 Z1538 78),Z2382,Z3639⟩,⟨(R u79 Z809 79),(R u100 Z1749 100),(R u101 (R u85 Z2736 85) 101),Z3913⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4075 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u101 Z1999 101),Z3166⟩,⟨(R u1 Z417 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2251 100),Z3427⟩,⟨Z612,(R u27 Z1566 27),(R u79 Z2415 79),Z3691⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1798 100),Z2812,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z158,Z4099,Z158,Z158⟩,(R u21 Z1142 21),Z2046,Z3211⟩,⟨(R Z480 u14 14),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3493⟩,⟨(R u78 Z709 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2450,Z3773⟩,⟨(R u114 Z929 114),(R u37 Z1879 37),Z2875,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1914 37),(R u121 Z2938 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4135,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1194,Z2135,(R (R Z3312 u120 120) u124 124)⟩,⟨Z512,Z1513,(R u78 Z2365 78),Z3602⟩,⟨Z795,Z1659,Z2607,Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u37 Z1971 37),(R u57 Z3106 57)⟩,⟨⟨(R Z378 u136 136),(R Z4163 u120 120),(R Z378 u136 136),(R Z378 u136 136)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3357⟩,⟨(R Z562 u91 91),(R u78 Z1542 78),Z2388,Z3645⟩,⟨(R u79 Z813 79),(R u114 (R u100 Z1754 100) 114),Z2753,Z3920⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4082,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),Z2019,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z434 65),Z1336,(R u100 Z2258 100),Z3446⟩,⟨Z616,Z1583,Z2420,Z3745⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1845 100),Z2823,(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z172,Z4114,Z172,Z172⟩,(R u85 Z1156 85),(R u100 Z2055 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z488,(R (R (R Z1445 u84 84) u91 91) u124 124),Z2329,Z3501⟩,⟨(R u78 Z720 78),Z1634,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3814⟩,⟨Z943,(R u101 Z1890 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4004 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4029 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1046 21),(R u101 Z1935 101),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z335 79),Z4140,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1199,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3318⟩,⟨Z521,(R Z1524 u14 14),Z2369,Z3608⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4065,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R u57 Z3118 57)⟩,⟨Z403,(R u57 (R u27 Z1251 27) 57),Z2206,Z3384⟩,⟨Z570,(R u78 Z1546 78),(R Z2404 u15 15),Z3661⟩,⟨(R u78 Z817 78),(R u114 Z1758 114),Z2773,Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4086,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),Z2026,Z3198⟩,⟨Z459,Z1340,(R u100 Z2267 100),Z3470⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1595 79),(R u79 Z2426 79),Z3753⟩,⟨Z883,(R u116 (R u100 Z1852 100) 116),Z2830,Z3988⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4119,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1169 85),(R u57 Z2074 57),(R (R Z3237 u59 59) u191 191)⟩,⟨Z495,(R u21 Z1456 21),Z2340,Z3517⟩,⟨(R u79 Z761 79),Z1645,Z2483,Z3821⟩,⟨(R u27 Z953 27),(R u101 Z1896 101),(R u57 Z2925 57),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4015,(R u1 Z5 1),(R u1 Z5 1)⟩,Z990,(R u37 Z1906 37),(R u121 Z2930 121)⟩,⟨⟨Z286,(R Z4126 u115 115),Z286,Z286⟩,Z1187,(R u121 Z2096 121),Z3262⟩,⟨Z500,(R u85 Z1481 85),(R Z2353 u14 14),Z3525⟩,⟨(R u79 Z771 79),Z1652,Z2488,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1057 21),Z1957,(R u121 Z2978 121)⟩,⟨⟨Z353,(R Z4153 u115 115),Z353,Z353⟩,Z1205,Z2167,Z3325⟩,⟨(R u79 Z539 79),(R u78 Z1532 78),(R u78 Z2374 78),Z3633⟩,⟨(R u79 (R u78 Z806 78) 79),Z1712,(R u37 (R u21 Z2716 21) 37),Z3909⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4072 u115 115),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R u121 Z3143 121)⟩,⟨(R u1 Z411 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2221,Z3418⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u27 Z1558 27),(R u79 Z2412 79),Z3670⟩,⟨Z822,(R Z1787 u36 36),(R Z2803 u120 120),(R Z3933 u115 115)⟩⟩,⟨⟨⟨Z152,Z4094,Z152,Z152⟩,(R u21 Z1133 21),(R Z2034 u36 36),Z3208⟩,⟨Z474,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3488⟩,⟨(R u78 Z702 78),Z1614,Z2437,Z3765⟩,⟨Z926,(R u100 Z1866 100),Z2862,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4020 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1911 37),(R u121 Z2934 121)⟩,⟨⟨(R u78 Z291 78),Z4131,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1191,Z2117,Z3300⟩,⟨(R u78 Z504 78),Z1504,(R u78 Z2359 78),Z3551⟩,⟨(R u79 Z775 79),Z1656,(R u114 Z2586 114),Z3870⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R u37 Z1961 37),(R u121 Z2982 121)⟩,⟨⟨(R Z375 u136 136),Z4159,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R Z1230 u84 84) u120 120),Z2181,Z3351⟩,⟨Z547,Z1539,Z2383,Z3641⟩,⟨(R u79 Z810 79),(R u114 (R u100 Z1750 100) 114),(R u101 (R u85 Z2742 85) 101),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4077,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u101 Z2000 101),Z3167⟩,⟨(R u1 Z420 1),Z1325,Z2253,Z3428⟩,⟨Z613,(R u27 Z1571 27),Z2416,Z3696⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1800 100),Z2813,Z3938⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4100,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1143 21),(R u100 Z2048 100),Z3225⟩,⟨(R Z481 u14 14),Z1432,(R u101 Z2311 101),Z3495⟩,⟨(R u78 Z715 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3774⟩,⟨(R Z930 u84 84),(R u37 Z1885 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4025 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z331 79),Z4136,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1195,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u27 Z515 27),Z1515,Z2366,Z3603⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),Z2610,Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4046 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R u37 Z1972 37),(R u57 Z3111 57)⟩,⟨⟨Z400,(R Z4164 u120 120),Z400,Z400⟩,(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3359⟩,⟨Z565,(R u78 Z1543 78),Z2390,Z3647⟩,⟨(R u78 Z814 78),(R u114 Z1755 114),Z2767,Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),Z2020,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z437 65),Z1337,(R u100 Z2260 100),Z3447⟩,⟨Z617,(R u79 Z1587 79),(R u79 Z2421 79),Z3746⟩,⟨(R u85 (R u65 Z868 65) 85),(R u116 (R u100 Z1847 100) 116),Z2824,Z3983⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4115,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1157 85),Z2064,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z489,Z1447,Z2330,Z3503⟩,⟨(R u78 Z721 78),Z1637,Z2462,Z3816⟩,⟨(R u27 Z944 27),(R u101 Z1892 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4030 u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1049 21),(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z343 79),(R Z4148 u115 115),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1200,Z2150,Z3319⟩,⟨(R u27 Z522 27),(R Z1525 u14 14),(R u78 Z2370 78),Z3610⟩,⟨(R (R Z800 u14 14) u15 15),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3903⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4066,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),(R u101 Z1986 101),Z3129⟩,⟨Z404,(R u121 Z1268 121),Z2217,Z3385⟩,⟨Z576,Z1548,(R Z2406 u15 15),Z3663⟩,⟨(R u78 Z818 78),Z1765,(R Z2776 u50 50),Z3927⟩⟩,⟨⟨⟨Z139,(R Z4089 u115 115),Z139,Z139⟩,Z1128,Z2027,Z3204⟩,⟨Z462,(R u27 Z1352 27),Z2276,Z3471⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1599 79),(R u79 Z2427 79),Z3754⟩,⟨Z894,(R u116 (R u100 Z1854 100) 116),Z2832,Z3989⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4120 u120 120),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1170 85),(R u57 Z2076 57),Z3258⟩,⟨(R u78 Z496 78),(R u21 Z1461 21),Z2341,Z3519⟩,⟨(R u79 Z762 79),Z1647,Z2484,Z3822⟩,⟨(R u27 Z954 27),(R u101 Z1898 101),(R u57 Z2926 57),(R Z4009 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4016,(R u1 Z6 1),(R u1 Z6 1)⟩,Z992,(R u37 Z1907 37),(R u121 Z2931 121)⟩,⟨⟨(R u78 Z287 78),Z4127,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1188,(R u121 Z2100 121),Z3263⟩,⟨Z501,Z1496,(R Z2354 u14 14),Z3545⟩,⟨(R u79 Z772 79),Z1653,(R Z2511 u50 50),Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4037,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R u121 Z2979 121)⟩,⟨⟨Z370,(R Z4154 u120 120),Z370,Z370⟩,Z1206,Z2168,Z3326⟩,⟨Z542,(R u78 Z1536 78),(R u78 Z2375 78),Z3635⟩,⟨(R u79 (R u78 Z807 78) 79),Z1730,(R u37 (R u21 Z2719 21) 37),(R Z3911 u115 115)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4073,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1084 21),(R u101 Z1997 101),(R u121 Z3144 121)⟩,⟨(R u1 Z414 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2222,Z3420⟩,⟨Z599,(R u27 Z1560 27),Z2413,Z3689⟩,⟨Z823,(R Z1788 u36 36),Z2806,Z3934⟩⟩,⟨⟨⟨Z153,(R Z4095 u120 120),Z153,Z153⟩,(R u21 Z1140 21),(R u100 Z2042 100),Z3209⟩,⟨Z475,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3489⟩,⟨(R u78 Z704 78),Z1620,Z2439,Z3767⟩,⟨(R u114 Z927 114),(R u37 Z1873 37),Z2863,Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4021 u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1912 37),(R u121 Z2935 121)⟩,⟨⟨(R u78 Z293 78),Z4132,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1192,Z2124,Z3306⟩,⟨Z505,Z1507,Z2361,Z3598⟩,⟨Z777,Z1657,(R u114 Z2592 114),Z3871⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4043 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1065 85),(R u37 Z1969 37),(R u121 Z3037 121)⟩,⟨⟨(R Z376 u136 136),Z4160,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R Z1231 u84 84) u120 120),Z2183,Z3352⟩,⟨(R u79 Z551 79),(R u78 Z1540 78),Z2385,Z3642⟩,⟨(R u79 Z811 79),(R u114 (R u100 Z1752 100) 114),(R u101 (R u85 Z2745 85) 101),Z3916⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4078,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),Z2009,Z3168⟩,⟨(R u1 Z421 1),Z1331,(R u100 Z2254 100),Z3430⟩,⟨Z614,(R Z1577 u15 15),(R u79 Z2417 79),Z3703⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,Z2814,Z3939⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4101,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1144 21),(R u100 Z2050 100),Z3227⟩,⟨(R Z484 u14 14),(R (R (R Z1442 u84 84) u91 91) u124 124),(R u101 Z2317 101),Z3496⟩,⟨(R u78 Z718 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3810⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4027 u84 84) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨Z333,(R Z4137 u120 120),Z333,Z333⟩,Z1196,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3316 u120 120) u124 124)⟩,⟨Z516,Z1518,Z2367,Z3604⟩,⟨Z797,(R u37 (R u1 Z1672 1) 37),Z2613,Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4048,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1973 37),(R u57 Z3112 57)⟩,⟨⟨Z401,Z4167,Z401,Z401⟩,(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3372⟩,⟨Z566,Z1544,Z2394,Z3649⟩,⟨(R u78 Z815 78),Z1756,Z2768,(R Z3922 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),Z2021,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),Z1338,Z2262,Z3449⟩,⟨Z618,Z1588,(R u79 Z2424 79),Z3749⟩,⟨(R u85 (R u65 Z873 65) 85),(R u116 (R u100 Z1850 100) 116),Z2827,Z3984⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4117 u115 115),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z491 78),(R u21 Z1449 21),Z2332,Z3505⟩,⟨(R u78 Z723 78),Z1641,Z2473,Z3817⟩,⟨(R u27 Z945 27),(R u101 Z1894 101),(R u57 Z2923 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4032 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1050 21),(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z344 79),(R Z4149 u115 115),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1201,Z2164,Z3321⟩,⟨(R u27 Z528 27),(R Z1526 u14 14),(R u78 Z2371 78),Z3612⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u101 Z1987 101),(R u121 Z3132 121)⟩,⟨Z405,(R u121 Z1271 121),Z2218,Z3412⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1553,(R Z2408 u15 15),Z3665⟩,⟨(R u78 Z819 78),Z1782,(R Z2778 u50 50),Z3929⟩⟩,⟨⟨⟨Z141,(R Z4090 u115 115),Z141,Z141⟩,Z1129,Z2031,Z3205⟩,⟨Z463,(R u27 Z1353 27),(R u37 Z2278 37),Z3472⟩,⟨(R u79 (R u78 Z645 78) 79),Z1606,(R u79 Z2428 79),Z3755⟩,⟨Z897,(R u116 (R u100 Z1858 100) 116),Z2852,Z3990⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4122,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1171 85),(R u57 Z2080 57),Z3259⟩,⟨(R u78 Z497 78),(R u21 Z1462 21),Z2343,Z3521⟩,⟨(R u79 Z766 79),Z1649,Z2485,Z3823⟩,⟨(R u27 Z956 27),(R u101 Z1901 101),(R u57 Z2927 57),(R Z4010 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4017 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,Z995,(R u37 Z1908 37),(R u121 Z2932 121)⟩,⟨⟨(R u78 Z288 78),Z4128,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1189,(R u121 Z2102 121),Z3293⟩,⟨(R u78 Z502 78),Z1500,Z2356,Z3546⟩,⟨(R u79 Z773 79),Z1654,(R u116 (R u114 Z2579 114) 116),Z3867⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4039,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z371,(R Z4155 u120 120),Z371,Z371⟩,Z1216,Z2169,Z3327⟩,⟨(R u79 Z543 79),Z1537,Z2376,Z3637⟩,⟨(R u79 Z808 79),(R (R Z1735 u36 36) u50 50),(R u37 (R u21 Z2720 21) 37),Z3912⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4074,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u101 Z1998 101),Z3158⟩,⟨(R u1 Z415 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,Z3424⟩,⟨Z605,Z1562,Z2414,Z3690⟩,⟨Z830,(R u100 Z1796 100),Z2811,Z3935⟩⟩,⟨⟨⟨Z155,(R Z4096 u120 120),Z155,Z155⟩,(R u21 Z1141 21),(R u100 Z2044 100),Z3210⟩,⟨Z479,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3491⟩,⟨(R u78 Z706 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2444,Z3769⟩,⟨(R u114 Z928 114),(R u37 Z1875 37),Z2869,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4023 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u121 Z2937 121)⟩,⟨⟨(R Z296 u69 69),(R Z4134 u115 115),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1193,Z2126,(R (R Z3311 u120 120) u124 124)⟩,⟨Z509,Z1511,(R u78 Z2362 78),Z3601⟩,⟨Z794,Z1658,Z2606,Z3872⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z3105⟩,⟨⟨(R Z377 u136 136),Z4161,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1235,Z2188,Z3353⟩,⟨(R u79 Z556 79),Z1541,Z2387,Z3644⟩,⟨(R u79 Z812 79),(R u100 Z1753 100),(R u101 (R u85 Z2746 85) 101),Z3917⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4081,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),Z2011,Z3178⟩,⟨(R Z429 u137 137),Z1335,Z2256,Z3445⟩,⟨Z615,(R u79 Z1582 79),(R u79 Z2418 79),Z3742⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1817 u115 115),Z2815,(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4102,(R Z165 u36 36),(R Z165 u36 36)⟩,(R Z1154 u151 151),Z2052,Z3231⟩,⟨(R u78 Z486 78),(R (R (R Z1444 u84 84) u91 91) u124 124),Z2325,Z3500⟩,⟨(R u78 Z719 78),Z1633,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3813⟩,⟨(R u27 Z941 27),(R u101 Z1889 101),(R (R Z2882 u52 52) u184 184),(R Z4003 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4028 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1045 21),(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z334 79),Z4139,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1197,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u27 Z520 27),(R Z1521 u14 14),(R u78 Z2368 78),Z3606⟩,⟨(R (R Z798 u14 14) u15 15),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4049,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u37 Z1974 37),(R u57 Z3117 57)⟩,⟨Z402,(R u57 (R u27 Z1248 27) 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3375⟩,⟨Z567,(R u78 Z1545 78),Z2399,Z3651⟩,⟨(R u78 Z816 78),(R u114 Z1757 114),Z2769,Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),Z2025,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z455,Z1339,(R u100 Z2264 100),Z3469⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1589 79),Z2425,Z3752⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1851 100),Z2829,Z3987⟩⟩,⟨⟨⟨Z178,Z4118,Z178,Z178⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z492 78),(R u21 Z1452 21),Z2335,Z3506⟩,⟨(R u79 Z756 79),Z1643,Z2482,Z3820⟩,⟨Z946,(R u101 Z1895 101),(R u57 Z2924 57),Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4033 u84 84),Z35,Z35⟩,(R u21 Z1052 21),(R u101 Z1939 101),(R u121 Z2945 121)⟩,⟨⟨(R u79 Z346 79),(R (R Z4150 u115 115) u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1202,Z2165,Z3322⟩,⟨(R u27 Z532 27),Z1527,Z2372,Z3613⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 (R u65 Z1703 65) 101),Z2700,Z3907⟩⟩,⟨⟨⟨Z87,Z4069,Z87,Z87⟩,(R u21 Z1081 21),(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨Z406,Z1288,Z2219,Z3415⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u27 Z1554 27),Z2409,Z3666⟩,⟨Z820,Z1784,(R u114 Z2796 114),Z3930⟩⟩,⟨⟨⟨Z146,Z4092,Z146,Z146⟩,(R u21 Z1130 21),(R Z2032 u36 36),Z3206⟩,⟨Z469,(R u27 Z1355 27),(R u37 Z2284 37),Z3473⟩,⟨(R u79 (R u78 Z647 78) 79),Z1608,Z2429,Z3756⟩,⟨(R Z906 u50 50),(R u116 (R u100 Z1861 100) 116),(R (R Z2854 u115 115) u120 120),Z3991⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4123,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1180,Z2086,Z3260⟩,⟨(R u78 Z498 78),(R Z1470 u157 157),Z2346,Z3522⟩,⟨(R u79 Z769 79),Z1650,Z2486,Z3824⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
