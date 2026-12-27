import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s1510869 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (lf 1053944579064430754) (lf 15906611405) (lf 8523833403)) (node (lf 18143082831881) (lf 11363716799950764670996) (lf 12618104422856248672278) (lf 3211553)) (node (lf 7896026205551489900678) (lf 139101174472891) (lf 53332690001951) (lf 3490133)) (node (lf 15100813471) (lf 869299194305118384) (lf 1007723) (lf 98965710602256))) (node (node (node (lf 1409359877) (lf 12214689846) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 13893165199) (lf 139105067049149)) (node (lf 1220629) (lf 11437512780695877238806) (lf 14564384921) (lf 3260715)) (node (lf 1269787) (lf 35738356244535) (lf 140202833862871) (lf 3473761)) (node (lf 123708011454609) (lf 696389) (lf 13503584176538449985582) (lf 12886147136))) (node (node (node (lf 1543626759) (lf 15033172035) (lf 1543626759) (lf 1543626759)) (lf 3288719377) (lf 123159329751244) (lf 140204511707326)) (node (lf 117110136316053) (lf 106115288719513) (lf 9224371956933029675162) (lf 3178813)) (node (lf 14832279693) (lf 106115691405495) (lf 53332690051105) (lf 3408241)) (node (lf 3557072901) (lf 963883583311200390) (lf 974931) (lf 13087522846))) (node (node (node (lf 84122371432581) (lf 14362173526) (lf 84122371432581) (lf 84122371432581)) (lf 3959873587) (lf 12544200348022960848916) (lf 3514795)) (node (lf 118207768879251) (lf 12819325083) (lf 123709890928845) (lf 3408201)) (node (lf 122606218076311) (lf 7084410014100092207262) (lf 7315677253) (lf 3416479)) (node (lf 1333091880531165192) (lf 1925327) (lf 1024117) (lf 1335363)))) (node (node (node (node (lf 9518817198302440767492) (lf 117659824472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 7449747535) (lf 16980598971)) (node (lf 7674566190327676371080) (lf 846777897163571364) (lf 122610110881943) (lf 3211559)) (node (lf 101715631349911) (lf 106115557138605) (lf 69825364451415) (lf 3424599)) (node (lf 106113677910161) (lf 869298094524989600) (lf 2056427) (lf 13087408144))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 6510223439) (lf 1139548160517701820)) (node (lf 1243039678052057092) (lf 101717107957911) (lf 15101272217) (lf 3375413)) (node (lf 12550660251) (lf 35738356211743) (lf 140202833862815) (lf 3375461)) (node (lf 417827) (lf 5704818693) (lf 7449976913) (lf 14362542166))) (node (node (node (lf 10134560903) (lf 1925315) (lf 10134560903) (lf 10134560903)) (lf 4362477585) (lf 6107603027) (lf 3162371)) (node (lf 117110136283269) (lf 12953526453) (lf 68725718605909) (lf 3350935)) (node (lf 990895282853200020) (lf 106115691372703) (lf 1585320401457250336) (lf 3506545)) (node (lf 1368103) (lf 1477224662940811272) (lf 1007667) (lf 10604077086))) (node (node (node (lf 112709673787525) (lf 15033262176) (lf 112709673787525) (lf 112709673787525)) (lf 12148170899) (lf 12544308438262509764628) (lf 3211535)) (node (lf 100615582834823) (lf 35738222026805) (lf 15101305037) (lf 3539273)) (node (lf 8191075032088930599054) (lf 35738356260913) (lf 1603345246266867780) (lf 3539325)) (node (lf 162730942447624) (lf 1679437) (lf 958517) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 7449862223) (lf 68727732019261)) (node (lf 1204243) (lf 846777897163456660) (lf 972895731106496662) (lf 3408169)) (node (lf 119307817394325) (lf 139101174472877) (lf 52232641437727) (lf 3440987)) (node (lf 12953329817) (lf 680003) (lf 892973) (lf 15771762704))) (node (node (node (lf 13221601413) (lf 12885778496) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 663629) (lf 14093884496544902529118)) (node (lf 12147925139) (lf 855785096552530086) (lf 6376087579) (lf 3522869)) (node (lf 12684894363) (lf 69823350956063) (lf 140202699579599) (lf 3506533)) (node (lf 1466531) (lf 1630279) (lf 202317522141232) (lf 16912679036))) (node (node (node (lf 13355901063) (lf 17047249022) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 14430150867) (lf 3252619)) (node (lf 47832446984211) (lf 1531963) (lf 68725718556749) (lf 3473729)) (node (lf 1302559) (lf 140200686117023) (lf 123709890896033) (lf 3539315)) (node (lf 12282355879) (lf 647235) (lf 111830139851395718072385586) (lf 12080021539))) (node (node (node (lf 9961593097067841052678) (lf 16912449643) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 1482805) (lf 990910679573217428) (lf 3211543)) (node (lf 118209782145171) (lf 68723839311925) (lf 16980353237) (lf 3260747)) (node (lf 53328528793617) (lf 11806208975238779502624) (lf 1859783) (lf 3441023)) (node (lf 1433773) (lf 7315497029) (lf 7986667575) (lf 1925155)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 8707709976289488437388) (lf 14966989007) (lf 14020088513050675216444)) (node (lf 10403094675) (lf 34638307581975) (lf 14564384981) (lf 3522857)) (node (lf 7969822190145161576596) (lf 16980091061) (lf 123710025195735) (lf 3318163)) (node (lf 15101075617) (lf 1728707) (lf 1957999) (lf 1245219))) (node (node (node (lf 7231862348606289805445) (lf 14227767363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 663569) (lf 14093884494345342271550)) (node (lf 12147957909) (lf 855784546461073558) (lf 14832853147) (lf 3473719)) (node (lf 14832607387) (lf 69823216672815) (lf 8265145767599913156766) (lf 3285391)) (node (lf 3557072901) (lf 14430101703) (lf 958547) (lf 98966650126366))) (node (node (node (lf 1140924421) (lf 15772319828) (lf 1140924421) (lf 1140924421)) (lf 1466419) (lf 14430134419) (lf 3350935)) (node (lf 10256632915856606773254) (lf 12819341499) (lf 15101305051) (lf 3211591)) (node (lf 105014166282395) (lf 105015642808479) (lf 1013431976714698912) (lf 3219847)) (node (lf 3288653861) (lf 1794253) (lf 1859795) (lf 12885426211))) (node (node (node (lf 96217938927759) (lf 139654889193596) (lf 96217938927759) (lf 96217938927759)) (lf 11363716799950764785700) (lf 1761367) (lf 3326235)) (node (lf 118209782145159) (lf 11658900736126696767532) (lf 53332690034775) (lf 3375445)) (node (lf 1297089471455674384) (lf 106115691421873) (lf 130857051930790) (lf 10201726992)) (node (lf 1532079) (lf 14027432077) (lf 8523849851) (lf 16912769148))))) (node (node (node (node (node (lf 548869) (lf 12080144436) (lf 548869) (lf 548869)) (lf 1417261) (lf 15906480269) (lf 114248139091603012690067514)) (node (lf 26939175854089) (lf 103916265447603) (lf 12618104419007622332438) (lf 3244321)) (node (lf 7896026205551422750854) (lf 12685107381) (lf 69825498701903) (lf 3539285)) (node (lf 88521357598865) (lf 869299194305118368) (lf 1941739) (lf 100065222246416))) (node (node (node (lf 2483200005) (lf 15772074038) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 16040845519) (lf 139105000063196)) (node (lf 46732801122323) (lf 11437512784544503480342) (lf 15101272277) (lf 3309867)) (node (lf 1270046982769172498) (lf 35738356244511) (lf 123710025162911) (lf 3490145)) (node (lf 1335331) (lf 5704818693) (lf 17114718415) (lf 1245251))) (node (node (node (lf 2617368583) (lf 15033983072) (lf 2617368583) (lf 2617368583)) (lf 4362477613) (lf 114912791199888) (lf 140204511576254)) (node (lf 12147925125) (lf 12953526455) (lf 1810525) (lf 3277117)) (node (lf 14832607373) (lf 106115691405471) (lf 53332689952801) (lf 3441009)) (node (lf 98967590576290) (lf 5436399625) (lf 974899) (lf 116558836432926))) (node (node (node (lf 79174032212100) (lf 15772336214) (lf 79174032212100) (lf 79174032212100)) (lf 3691405331) (lf 12544308438262509879316) (lf 3547567)) (node (lf 87421443301511) (lf 12550824091) (lf 139103322218709) (lf 3424585)) (node (lf 105014032031887) (lf 9371810785588751548590) (lf 6644342821) (lf 3441021)) (node (lf 162730942447652) (lf 1794243) (lf 8389566549) (lf 1597603)))) (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 6375989319) (lf 17114816731)) (node (lf 7674638256168252850316) (lf 846777897163571348) (lf 122609976533143) (lf 3227943)) (node (lf 119307817394327) (lf 12953559221) (lf 52232909938719) (lf 3473751)) (node (lf 123705863954577) (lf 1597507) (lf 1941613) (lf 116557896908816))) (node (node (node (lf 11074084997) (lf 116561118134336) (lf 11074084997) (lf 11074084997)) (lf 11879702671) (lf 663631) (lf 139104060407996)) (node (lf 10268876947) (lf 105015777091735) (lf 1008925627905638552) (lf 3391797)) (node (lf 14698143899) (lf 69823350956087) (lf 140202699612375) (lf 3391845)) (node (lf 811043) (lf 117111747289221) (lf 202317522370640) (lf 15033630816))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (lf 532529) (lf 5704933395) (lf 3187075)) (node (lf 1237015) (lf 12416622745) (lf 53332555767885) (lf 3375425)) (node (lf 990895282853200012) (lf 140200686117047) (lf 1585320401323032608) (lf 3539313)) (node (lf 3691372583) (lf 180324605132808) (lf 811091) (lf 15771877406))) (node (node (node (lf 11611021453) (lf 15772418144) (lf 11611021453) (lf 11611021453)) (lf 12550856883) (lf 121510330785989) (lf 3244303)) (node (lf 118207768879239) (lf 68723839311931) (lf 16980386013) (lf 3162443)) (node (lf 8191210140627843072142) (lf 35738356260897) (lf 1603345246266867748) (lf 3359103)) (node (lf 162730942431240) (lf 5436448837) (lf 7852433461) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 139650057355316) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 7449731087) (lf 68726792364093)) (node (lf 1543675923) (lf 1499191) (lf 999917878962077846) (lf 3424553)) (node (lf 101715631349897) (lf 16980123837) (lf 69825364418591) (lf 3178845)) (node (lf 15100813465) (lf 811075) (lf 8389501005) (lf 138548129792016))) (node (node (node (lf 11074183301) (lf 15772155968) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 6510223437) (lf 14093884496544902529086)) (node (lf 14295408787) (lf 855785096552530070) (lf 104576584825608357357961242) (lf 3359031)) (node (lf 14832378011) (lf 34638576148511) (lf 122609976598687) (lf 3539301)) (node (lf 1859747) (lf 5839118407) (lf 202317387923504) (lf 17046896766))) (node (node (node (lf 7305658333200028598407) (lf 117661971955796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751766673) (lf 14698586323) (lf 3293443)) (node (lf 47830836371463) (lf 4228358203) (lf 12839492372788973043788) (lf 3506497)) (node (lf 86441664369572614550798358) (lf 105015911309471) (lf 1013431976714764496) (lf 3252619)) (node (lf 11745419399) (lf 12175328519692063703106) (lf 2056419) (lf 12080930868))) (node (node (node (lf 9961593105863934074886) (lf 16913358972) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 29140480991253) (lf 972894631594852500) (lf 3293463)) (node (lf 100615985488007) (lf 68723839311917) (lf 16980353229) (lf 3293515)) (node (lf 53330676293663) (lf 1441187619047604256) (lf 1958087) (lf 3473791)) (node (lf 1417379) (lf 14027432133) (lf 1777849) (lf 1335403)))) (node (node (node (node (lf 1597587) (lf 116560447045686) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 16040730831) (lf 14020088513050138345532)) (node (lf 10403111059) (lf 11437260579116744491030) (lf 119311441764505) (lf 3162411)) (node (lf 7969822186296669536392) (lf 16980091053) (lf 140202833862875) (lf 3375457)) (node (lf 106113677861009) (lf 1859779) (lf 8523735119) (lf 1335448))) (node (node (node (lf 1543577607) (lf 14228676692) (lf 1543577607) (lf 1543577607)) (lf 4362477615) (lf 6510223377) (lf 115457101795695841518534718)) (node (lf 14295441557) (lf 106115288719541) (lf 14967070875) (lf 3506487)) (node (lf 12684894357) (lf 69823216672799) (lf 9371954918371161129118) (lf 3309935)) (node (lf 434213) (lf 118211393151111) (lf 958515) (lf 100066161770526))) (node (node (node (lf 73733) (lf 138552693194836) (lf 73733) (lf 73733)) (lf 3691421747) (lf 1744981) (lf 3416479)) (node (lf 10256777031044682629126) (lf 12685107379) (lf 139103053766869) (lf 3227975)) (node (lf 122606352326807) (lf 140200551833775) (lf 1013431976446263456) (lf 3309947)) (node (lf 2617548809) (lf 1925325) (lf 1859763) (lf 12886237248))) (node (node (lf 113810124972175) (lf 11363716799950764785684) (lf 52232641372183) (lf 3359007)) (node (lf 6715326495144419672198) (lf 11658900734477227950124) (lf 69825498701915) (lf 3391829)) (node (lf 10805829785) (lf 106115691389105) (lf 893035) (lf 86871082516496)) (node (lf 1925295) (lf 14832738501) (lf 8389615707) (lf 17046683683))))) (node (node (node (node (node (lf 548871) (lf 13087703092) (lf 548871) (lf 548871)) (lf 4094009381) (lf 1695823) (lf 17114833147)) (node (lf 82209907429036952849072140) (lf 103916265447589) (lf 12618104422856248573974) (lf 3293473)) (node (lf 101715094462613) (lf 139100906021045) (lf 53332689936415) (lf 3359063)) (node (lf 106113677910169) (lf 869299194305052832) (lf 1958123) (lf 105562780467216))) (node (node (node (lf 4630683653) (lf 138550679928886) (lf 4630683653) (lf 4630683653)) (lf 91277957943850287122137102) (lf 14966972559) (lf 139105000063164)) (node (lf 46732801122309) (lf 93696104730988573316399126) (lf 123709622493337) (lf 3326251)) (node (lf 1270064576834265106) (lf 69823350956091) (lf 140202833862863) (lf 3514795)) (node (lf 303139) (lf 565253) (lf 17114718383) (lf 1597592))) (node (node (node (lf 2617434119) (lf 876611) (lf 2617434119) (lf 2617434119)) (lf 401453) (lf 1728595) (lf 140203706269886)) (node (lf 14295408773) (lf 12416639129) (lf 53332555817045) (lf 3326269)) (node (lf 846764701211852940) (lf 140200686117051) (lf 1585320401457348688) (lf 3457393)) (node (lf 94569074278532) (lf 180325276237892) (lf 1007715) (lf 117658348077086))) (node (node (node (lf 1207006484530044932) (lf 138552827412566) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12282405043) (lf 12544308434414017740820) (lf 3383707)) (node (lf 100615985504407) (lf 16845856923) (lf 15101305045) (lf 3457353)) (node (lf 122608365592731) (lf 9371810785588751483038) (lf 7852630085) (lf 3473789)) (node (lf 1333091880531165192) (lf 1925339) (lf 8389566517) (lf 14227767331)))) (node (node (node (node (lf 1204357) (lf 12080472116) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 7449731143) (lf 17114816699)) (node (lf 7674638256168252850312) (lf 828761849185206420) (lf 999917878962176198) (lf 3309863)) (node (lf 101715094462601) (lf 139101174472885) (lf 69825364451359) (lf 3490135)) (node (lf 123708011454623) (lf 565315) (lf 1024109) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 117660629778496) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 6510223439) (lf 2089087)) (node (lf 99516071190675) (lf 105015642841255) (lf 6376104027) (lf 3473717)) (node (lf 12550627475) (lf 35738356146207) (lf 122610245099679) (lf 3424613)) (node (lf 1351843) (lf 112163408068740) (lf 202317522370608) (lf 1245291))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (lf 401425) (lf 6107619411) (lf 3195139)) (node (lf 30238650327059) (lf 12953526425) (lf 68725987057749) (lf 3408193)) (node (lf 990895282450497676) (lf 106115691307167) (lf 123710025212113) (lf 3359091)) (node (lf 3691307015) (lf 180325276237832) (lf 811059) (lf 138549069316126))) (node (node (node (lf 13758505101) (lf 138553498501216) (lf 13758505101) (lf 13758505101)) (lf 12282388627) (lf 121510599237829) (lf 3457297)) (node (lf 118209782161559) (lf 68723570860085) (lf 139103053717709) (lf 3195211)) (node (lf 1318945) (lf 1441187619047702576) (lf 1603345245595533348) (lf 3383707)) (node (lf 385069) (lf 6241787981) (lf 8523800663) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 105565330604086) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 100949364644900102929432590) (lf 14020088513050675347548)) (node (lf 1812111379) (lf 34638307680295) (lf 999917328870719638) (lf 3457321)) (node (lf 6789122479188201341064) (lf 12685058221) (lf 105784551419033653416149022) (lf 3277149)) (node (lf 12953329809) (lf 1614019) (lf 8389501005) (lf 139647641436176))) (node (node (node (lf 13221666949) (lf 138551351017536) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 794705) (lf 14093884496544902398014)) (node (lf 117110136283283) (lf 828762948696850582) (lf 14967087323) (lf 3408183)) (node (lf 12684845205) (lf 69823216705591) (lf 140202699579551) (lf 3211631)) (node (lf 1351717) (lf 5839052807) (lf 974965) (lf 10603487262))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (lf 105564995961004) (lf 14295916691) (lf 3318163)) (node (lf 47832447049751) (lf 4094124083) (lf 123709890978005) (lf 3522881)) (node (lf 86441664369572614550798350) (lf 140200551866551) (lf 8302034753247350751392) (lf 3449251)) (node (lf 12282290311) (lf 1695949) (lf 2056403) (lf 12214255651))) (node (node (node (lf 9961593105864873598982) (lf 17046683755) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 33538661720085) (lf 990909030104334484) (lf 3326231)) (node (lf 118208171532423) (lf 68723570810925) (lf 9298167940976811344076) (lf 3342667)) (node (lf 53330676293649) (lf 1441187618913386528) (lf 1958055) (lf 3506559)) (node (lf 1532077) (lf 14832771277) (lf 1769656) (lf 1925283)))) (node (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 14027448463) (lf 114852565098911132447113276)) (node (lf 12013756563) (lf 11437512784544503578662) (lf 15101272279) (lf 3195179)) (node (lf 7969822190145161576584) (lf 9298023808194401697964) (lf 123710025195679) (lf 3408225)) (node (lf 123705863905425) (lf 1613893) (lf 8523735087) (lf 12080840756))) (node (node (node (lf 2617319431) (lf 14362001475) (lf 2617319431) (lf 2617319431)) (lf 401455) (lf 123709085573265) (lf 140203773386943)) (node (lf 99516071190661) (lf 101717107974297) (lf 14698569883) (lf 3522871)) (node (lf 14832378005) (lf 69823216607263) (lf 9371950412022486253726) (lf 3342703)) (node (lf 303109) (lf 13893165191) (lf 1007735) (lf 105563719991326))) (node (node (node (lf 139273) (lf 139652204838996) (lf 139273) (lf 139273)) (lf 3959857203) (lf 51132995510293) (lf 3449251)) (node (lf 87421443301523) (lf 12685107355) (lf 14832853205) (lf 3342663)) (node (lf 122608365609119) (lf 140200551833759) (lf 1013430876934635680) (lf 3375485)) (node (lf 3288653833) (lf 1695939) (lf 1728691) (lf 548899))) (node (node (lf 113810124955783) (lf 11363716796102272647188) (lf 12618104422856248672326) (lf 3490079)) (node (lf 7895918115861830975622) (lf 106115557187765) (lf 53332690001999) (lf 3424597)) (node (lf 10805829777) (lf 106115557171361) (lf 909419) (lf 9663963152)) (node (lf 1532067) (lf 15906480325) (lf 8389615675) (lf 17046986878))))) (node (node (node (node (node (lf 548883) (lf 116560312827956) (lf 548883) (lf 548883)) (lf 7315365933) (lf 6376005711) (lf 16980599003)) (node (lf 6493974569610265067656) (lf 103916265447573) (lf 103367511432038389123694614) (lf 3326241)) (node (lf 119307280507029) (lf 16980091067) (lf 69825498701855) (lf 3408215)) (node (lf 123705863954585) (lf 869299194036617376) (lf 1925347) (lf 9664225296))) (node (node (node (lf 9463472261) (lf 12885450816) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 1712209) (lf 139104999932092)) (node (lf 1243022085866012676) (lf 105015777091763) (lf 14564368537) (lf 3457327)) (node (lf 10671579283) (lf 35738356211759) (lf 123710025097375) (lf 3539297)) (node (lf 319523) (lf 5704884293) (lf 140203773255855) (lf 14228324436))) (node (node (node (lf 4765048839) (lf 1925187) (lf 4765048839) (lf 4765048839)) (lf 4362477613) (lf 5839167571) (lf 1148555359906676926)) (node (lf 14295670933) (lf 106115288703129) (lf 68725987057755) (lf 3277119)) (node (lf 990879889287708812) (lf 106115691372719) (lf 1585320401457348640) (lf 3482023)) (node (lf 98967120789636) (lf 1477224662940811272) (lf 1007699) (lf 123155906297886))) (node (node (node (lf 9731940485) (lf 139652339056726) (lf 9731940485) (lf 9731940485)) (lf 12550840499) (lf 102762974726246480931749908) (lf 3178765)) (node (lf 118208171548823) (lf 1548349) (lf 139103322218701) (lf 3490121)) (node (lf 122608365592719) (lf 1581121) (lf 7315431461) (lf 3506557)) (node (lf 162730271342600) (lf 1053962173398220994) (lf 958549) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 15772057652) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 5302181903) (lf 2072701)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 999917878962176150) (lf 3375401)) (node (lf 101715631349909) (lf 12953559213) (lf 69825364418639) (lf 3539287)) (node (lf 10805780625) (lf 581699) (lf 893005) (lf 123154966773776))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 6510223437) (lf 69826438225983)) (node (lf 117108257235091) (lf 105015642742935) (lf 6376087635) (lf 3506485)) (node (lf 981886983952621714) (lf 69823350956079) (lf 140202699612319) (lf 3457381)) (node (lf 1368227) (lf 116561454579844) (lf 1657385143260282928) (lf 1925272))) (node (node (node (lf 11208417415) (lf 17046683715) (lf 11208417415) (lf 11208417415)) (lf 4362477585) (lf 5839151123) (lf 3227907)) (node (lf 47830836371475) (lf 864792845495992472) (lf 68725987057741) (lf 3440961)) (node (lf 990895282853150860) (lf 140200686117039) (lf 123709890961569) (lf 3391859)) (node (lf 10846928735012479320070) (lf 180325276221448) (lf 679987) (lf 139648580960286))) (node (node (node (lf 13758472325) (lf 139653010145376) (lf 13758472325) (lf 13758472325)) (lf 6863008549520194945170) (lf 990910679573217476) (lf 3178773)) (node (lf 118208171532435) (lf 35738221977645) (lf 14832804045) (lf 3244363)) (node (lf 35736342749201) (lf 1441187619047702560) (lf 1603345246266621988) (lf 3408255)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 8523800631) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 12214362166) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 14027448519) (lf 14020088513050675347516)) (node (lf 10134659219) (lf 30239992635415) (lf 123709622509781) (lf 3506473)) (node (lf 7969714099905612644488) (lf 139100905971885) (lf 105785658228184424664121374) (lf 3211615)) (node (lf 15100813457) (lf 1630403) (lf 130307833036972) (lf 10604445726))) (node (node (node (lf 13221798021) (lf 139650862661696) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 6510223377) (lf 14093884496544365527102)) (node (lf 10268876933) (lf 855785096552431766) (lf 16846135515) (lf 3424567)) (node (lf 12684845197) (lf 69823216705567) (lf 140202699514015) (lf 3244399)) (node (lf 368677) (lf 12027664488512300269574) (lf 1007733) (lf 10940039198))) (node (node (node (lf 73735) (lf 14227955796) (lf 73735) (lf 73735)) (lf 97318457409680) (lf 14698602707) (lf 3326211)) (node (lf 47832446984199) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3547567)) (node (lf 86441664369572614550765582) (lf 140200551866527) (lf 1013431976714764448) (lf 3187075)) (node (lf 819750800901554310) (lf 1679555) (lf 2056371) (lf 12215148598))) (node (node (node (lf 87420906365063) (lf 17047576702) (lf 87420906365063) (lf 87420906365063)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 3244315)) (node (lf 118209782210711) (lf 11658630518499585720364) (lf 1826911) (lf 3359055)) (node (lf 1297071879269629968) (lf 106115691421881) (lf 1630375) (lf 3539327)) (node (lf 1925293) (lf 15906513101) (lf 2056315) (lf 16912449571)))) (node (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 14966972615) (lf 14020088509751603462204)) (node (lf 14161240211) (lf 11437512784544503578646) (lf 123709622509721) (lf 3244331)) (node (lf 7969822190145161560200) (lf 1564735) (lf 123710025162959) (lf 3440993)) (node (lf 123708011454617) (lf 630853) (lf 7449731119) (lf 12215058486))) (node (node (node (lf 4764803079) (lf 14362894422) (lf 4764803079) (lf 4764803079)) (lf 4362477615) (lf 123709085556881) (lf 140204511707358)) (node (lf 117108257235077) (lf 12416639157) (lf 16846119067) (lf 3391803)) (node (lf 14832607393) (lf 96114251522628260181950494) (lf 1843297) (lf 3375473)) (node (lf 3557138469) (lf 14430036103) (lf 974947) (lf 10603749406))) (node (node (node (lf 84122371432583) (lf 123159664394326) (lf 84122371432583) (lf 84122371432583)) (lf 3557187603) (lf 12544308438262509879364) (lf 3482023)) (node (lf 100615582834835) (lf 12819325107) (lf 16980353243) (lf 3375433)) (node (lf 105014032031895) (lf 140200551768223) (lf 1859683) (lf 3391869)) (node (lf 3288637449) (lf 1794255) (lf 137454121795762) (lf 1597475))) (node (node (lf 927837191354310790) (lf 93091568025196665124454420) (lf 12617996332616565440534) (lf 3522847)) (node (lf 7896026205551489900690) (lf 12953559227) (lf 69825498701911) (lf 3473749)) (node (lf 12953329823) (lf 7121298999747529801888) (lf 876643) (lf 10939924496)) (node (lf 1925307) (lf 13758931085) (lf 8523833435) (lf 100067638165556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7a301c5810c05 0x994159487b8eaa 0x21fe2fc863490fb 0x1202440c5ef0676) (w 0x171c22f4883888e 0x1d8c37f88858c2a 0x1cb4397865d0cbe 0x197e2c683a10ade)) (q (w 0x221e1a2834f0401 0x22262e085c70c69 0x1d04445c7610e55 0x12142e0847e911b) (w 0xc2c163828a88ff 0x1706298848c890b 0x1aca447c76d0e09 0x141c44048918eda))) (q (q (w 0x22563b0875e9127 0x226630a88978e3a 0x4ba44dc5d50c7d 0x22760a3814f05ba) (w 0x227e31a85c9053d 0x197433087710d76 0x1202330c7090e1a 0x11c2450c5c30b9e)) (q (w 0xa7a451c6230baa 0x188a452c0d504b6 0x111c23148a78c0a 0x22ae3b6876a9153) (w 0x38c00e48ad8eba 0x35424148af81ba 0x22ce22385f11163 0x35428986610901)))) (q (q (q (w 0x1d0245ac5ef088e 0x16ac30a88b7912a 0x204445388129173 0x22f60c3811c9177) (w 0xd0e1a1834d0401 0x189a1a6c1850239 0x1d8436648bf8c0a 0x230e3ac86ec9183)) (q (w 0x23160cf81850f8d 0x1c6a463c30d117d 0x232e3b588c98eda 0x1996332874d0ba1) (w 0x1d360c685290aad 0xada466c8910d51 0x172c2b648cf86ba 0x234e1ae82b291a3))) (q (q (w 0x1c7446ac7610df5 0x2366464870491af 0x1c9439148db88fa 0x152446ec6d30e47) (w 0x1aaa470c37111bf 0x1d5437e48e39182 0x239e291848e91cb 0x11f4474c5c70c61)) (q (w 0x23b6302862491d7 0x1b2a477c32b0c69 0x19c406c48f18eda 0x23ce44886ca81b3) (w 0xcfa47ac1910229 0xcfe2e4825d0c62 0x9de14085bb04ed 0x19ca140c76d0e7d))))) (q (q (q (q (w 0x30442e46558caa 0x1c6437946739026 0x23de0f783d30d46 0x2d447cc2690515) (w 0x103c20988ea91f7 0x104e1868626881f 0x118623085b908d1 0x11a60f786590d49)) (q (w 0x152a352c45108e1 0xd440b548eb8e3a 0x23fe2e6856c91fb 0x802480c3190c4d) (w 0xc7c1b949038c12 0x241e0bd8116920b 0x242605c80bb100d 0xdca485c4f108e1))) (q (q (w 0x19d2486c54911ba 0x82410046758cb2 0x24463b086aa921f 0x9f438087250d5d) (w 0x1d1c37f491388ca 0x15b423289158e5e 0x246618c828a922f 0x1daa1aac3550401)) (q (w 0x24761b9891b91e2 0x1c0248fc8e306e9 0x17ac48947018e4a 0x64c0c8882e9243) (w 0x64c0bd87c69247 0x249e2c5862a924b 0x124a494c20d0401 0x17fc31a492b8a46)))) (q (q (q (w 0x24be2ee82b4925b 0x156a351c6a303dd 0x1daa498c1870a52 0x24ce31982818502) (w 0x23f249ac4eb1201 0x120247ec18d0a52 0x1f0400e49379112 0x3ac07087b78f6e)) (q (w 0x22bc3e247c181ce 0x24e63e087eb107e 0x20ec3f388af0f85 0x6c415a87d6915f) (w 0x99448c493b835e 0x64418983889233 0x24fe3aa8762927b 0x6ec125891f04ed))) (q (q (w 0x25063a085b2923f 0x250e3d382cb100d 0x25163ce82bf0f3d 0x251416282cb0ffd) (w 0x251e195829c928b 0x1d7a4a4c58d0c2d 0x23061b7875f9182 0x1aae35587610d21)) (q (w 0x6ec125827903c6 0x1a4c3aa86ce9297 0x253e0b98796929b 0x1c224a8c4c308dd) (w 0x254e3b887098eaa 0x25560b9833106e5 0x1c7c4abc7550dc5 0x256e302863e92b3)))))) (q (q (q (q (q (w 0x1ade3b887550d6d 0xf324aec635053a 0x1de24afc65d0dc6 0x1d4c327496180ba) (w 0x259618b820092c7 0x1d0c4b3c7550d25 0x25ae2d981e312d3 0xa2c4b2c30512c9)) (q (w 0x244b186ee92db 0x22642a2496387a6 0x18624b7c4cf1133 0x23243594897912e) (w 0x25c612d82789193 0xa324b9c5c50ad5 0x13fc23e497584ca 0x1d8437049778bda))) (q (q (w 0x17bc4a349798df6 0x25ee12d829c928f 0xc6c100497d8bde 0x26060a7897f860e) (w 0x18d24c1c1bb0ad9 0xcc428385491196 0x5a417083629197 0x196432b416982d6)) (q (w 0x195e2e5856886c7 0x196c37d872b08be 0xd4c10782008cb3 0x99443e828d0516) (w 0x1bee392870c8cb7 0x2c447c470d8d76 0xc7c2fb86348e57 0x26160dd81e291f3)))) (q (q (q (w 0x24624c3c26b0401 0xcac4be49898186 0x262e30385de92fb 0x25724c6c5f90c31) (w 0x17e42f785070676 0x26463ae8618931f 0x264e2a388dd06dd 0x185246dc8db0a8d)) (q (w 0x197637e865d0ec6 0x17c423e46fd88c6 0x238c1b74995888e 0x152a4ccc27b132f) (w 0x225c2a3499b886a 0x267e46c8546933b 0xdca452c5f11149 0x183410049a18496))) (q (q (w 0xdd43af86168c1b 0xa823afc2f10bca 0x1c94373470d8e1a 0xf344d1c6970dcf) (w 0x2696125843503d2 0x1d7e125858d0ebd 0xe241c3830f0685 0x10ec2a449a782fe)) (q (w 0x26ae1d0845e9353 0x224d6c8e50ec5 0x2682327c6510c9e 0x111424746518656) (w 0x261c15949af89ee 0xa224c3c1af03a2 0x21ec34949b184ca 0x1a6633186988d27))))) (q (q (q (q (w 0xf1a35ec6630d79 0xf3243dc54b12b2 0x198c35849b3886a 0x25d615f8974936b) (w 0xf1243dc43710f5 0x1a7c0f749b7886a 0x26e62e285688d3f 0x802377c6ef07a5)) (q (w 0xc0c10042fd85fa 0x1d1c3a24303862a 0x16cc4ddc7210e8b 0xf124dfc54b137b) (w 0x175c14749c18742 0x271618c89c39202 0x182c297812b0981 0x272644586e0938f))) (q (q (w 0x70e142820f0385 0x1a42142c24b1309 0x198c3a549cb9116 0xa2a331c6d50b66) (w 0x83c14549cd8066 0x1b963a386e4841f 0x11924e7c09d04dd 0x19c0a749d192f2)) (q (w 0x275615f89b093a7 0x18d24ebc2bf10f9 0x132c22f49d98b92 0x192c324800893b7) (w 0x192e36683748c93 0x120a4eec7470d29 0x162430649df8e1a 0x17c419482a28c1b)))) (q (q (q (w 0x13fc4cf897693c3 0x278e3028640933f 0xa6a4f2c44712ed 0x1c1214dc2a30b86) (w 0x114424742a391e2 0x75c132896c8e0b 0x6ec0f348f1835e 0x279e093814892db)) (q (w 0x15224f4c0550119 0x11024f5c47f11b2 0x63c043808d00da 0x27b646e854a811b) (w 0x2224f7c6df1381 0x1db434749f180c2 0x27ce14286b38d66 0x242a470c33111c1))) (q (q (w 0xcec45a49f588aa 0x277e2f889de916b 0x25ea4fbc0a10231 0x265c13c49f98652) (w 0x27ee2c68614932f 0x216443184a70e09 0xb9417185de93fb 0x32c02a811493ff)) (q (w 0xf4c46187169403 0x280e03389f09187 0x1d9218ec2dd0639 0x172434a86170e8e) (w 0xbc42f2894b050a 0x1d9c4fd46958b1a 0xbf618482fc8ecf 0x8f431882810b59))))))) (q (q (q (q (q (q (w 0x23cc14d4a058b3a 0x114423948f386e6 0x28263b68728940f 0x282e28983310c69) (w 0x283616280e50565 0x9f4507c5cd0ad5 0x1d54358872d1423 0x1ac63b487630dae)) (q (w 0x15bc2e6845d04f9 0x1aa439486150ad6 0x16340dd85e50eba 0x24ce49985ac9427) (w 0x3f250ac48d1011 0xbf250bc019002a 0x28661c3838304a2 0xe0c1c48253110d))) (q (q (w 0x287624e85f49437 0x18942eb82090511 0x28243b54209841a 0x282614085b08ed7) (w 0xd9250fc4a30be9 0x802510c1f103ea 0x82c12b4a238b4a 0x28961c38383045a)) (q (w 0x1cb24bcc979079d 0x15bc30b893f927e 0x28a628f848c944f 0x273613289cd13a9) (w 0x28ae22b85190919 0x28b6186887305f9 0x28be17f830f0401 0x1192518c5290c85)))) (q (q (q (w 0xa22519c3a10bce 0x28d60fa8267038a 0x16c251bc7550e85 0xac1464a398e7e) (w 0x28ba51dc0bd023e 0x28f61c38389068e 0x15a2396c7550e59 0x162c3124755922a)) (q (w 0x2906385847c947f 0x290e22383a108c9 0x155a522c5230ab5 0x15e2523c51909b2) (w 0x724524c5990762 0x19042ba82b09497 0x16345134a4d8696 0x144c3e64a278742))) (q (q (w 0x28f2527c86510f2 0xad2528c20104a6 0x3b4529c4910aee 0xa0614085b294ab) (w 0x1cba52bc4a90be9 0xa408c472f8e8e 0x2e41484a59823a 0x1b8e51b86e294b7)) (q (w 0x17421c83cf0b66 0x29761138386946f 0x297e18482fd0686 0xe0c1c482530685) (w 0x94403c823694c3 0xc2417e8a5f0686 0xc2c148423794c2 0x297e2eb828a8687))))) (q (q (q (q (w 0x119426180a10c4e 0x28fc2b74a6388be 0xa4414581b50bae 0x29960e882b0947f) (w 0xac2533c3410401 0xac1484a698696 0x13c0eb40298052 0x21ca535c22f055e)) (q (w 0x8a44874a6d8c4a 0xa2c1488267121f 0x3042394a6f8712 0x185445b85b294e3) (w 0x197632e845e94e7 0x29c253ac439079d 0xfdc2ae4a7788a2 0xd8e1b1800894f3))) (q (q (w 0x124a53dc5f914e5 0x1741e74a7d8a42 0xd1c52e82b094ff 0x2a060ea82b494bb) (w 0xd92541c5ed1415 0xd6c1aa4a8585b2 0x190411882b086ab 0xad2118c60506b6)) (q (w 0x2a1e132887d045e 0xa32542c87d150a 0x1484247420f841e 0x3400581029513) (w 0x2a364e883ca9517 0x1b52371c6e30b61 0xdc61b886d58dae 0x21f2547c4390b65)))) (q (q (q (w 0x196c5424a9186aa 0x2a4e132828b150e 0x21f254ac24d0ef1 0x8c44b2487d8696) (w 0x1834320423184ca 0x2a661268792952f 0x3fa54dc24d0f15 0x299207fc1010026)) (q (w 0x13c158410186b6 0x2a7e1ac8a64953b 0x25d2513c5e3144d 0x10e43bc4aa1836a) (w 0x2a96116860c9547 0xc0618883010401 0x1902553c20d0c49 0xb42394aa98bae))) (q (q (w 0x2ab62ba86409557 0x289a557c24d0f09 0x1b5c33f4a278bf2 0x1b5e2b9863e8cff) (w 0x15e2505c5f91415 0x2472558c63f0ba6 0x234a559ca0b0662 0x2092469c26501ca)) (q (w 0x189255ac7cd01aa 0xa2c53785d70b06 0x712537c30d0706 0x29aa108c02f0422) (w 0x6b41084a6b835e 0x9be0d8826e8423 0xeb21e0c3970781 0xe541d743ad872a)))))) (q (q (q (q (q (w 0x75e0d781d6875f 0x7122cbc5830b2d 0x6b40e341c5835a 0x70e0d681c2838f) (w 0x21f2171c2e3139d 0xaf4469487d8576 0x273e24d8a7691a7 0x1212487c1ad121d)) (q (w 0x69c0e744858172 0xede1c783b6839f 0x27322d0c57d0b41 0x63c50149cd857e) (w 0x29de16485f49407 0x260a477c5ef11dd 0x3544f04ab78bd2 0x282e2f68a0a93c3))) (q (q (w 0x1982104c3170411 0x17a435843178bde 0x7f60fe8a348cc3 0x197a358c18914c1) (w 0x143c207465f8bc2 0x25762f7895c881f 0x28da37ec5e30df9 0x17b45594a35849a)) (q (w 0x8de0c48236946f 0x294232dca870cb5 0x96c19f4a51832a 0x194e3298008867f) (w 0x7ba004c64d0011 0x1a740f7464d8d36 0x7be35081ee8d37 0xb5a112c6a70449)))) (q (q (q (w 0x1bac1e942d78d7e 0x1a8637683d28d3b 0xf4a353c6f107a5 0x1bd41e946bf8de6) (w 0x105637b841487a7 0x1742259c7110965 0x1d442e846eb8e9e 0x180e3ad86028ba3)) (q (w 0x105233dc76d0cf5 0x1d8416b44158eda 0x1bae3b086ea85af 0x892336c7470cd9) (w 0x1c9433e42258e8e 0x19363ab864c8cfb 0x2234ec7570d39 0x1d6434d40098eb2))) (q (q (w 0x1a863ac86a08d37 0x1b6a345c7530d15 0x1ce40f746db8ea6 0x1a9e39c86a683df) (w 0x194a342c7190d09 0x1c6435f46538e32 0x19e636486788d7f 0x1a1a362c6c90d89)) (q (w 0x212400e46878d92 0xf761ee801c8d93 0x721ccc3990039 0x1f7c00e4395872a) (w 0xe2e1c5801c8ddb 0x721cbc3970039 0xf5c00e439b8736 0xf8e1f1801c87af))))) (q (q (q (q (w 0x72378c83b0039 0x213400e46f39052 0x1bde428801c8deb 0x72388c83f0039) (w 0x1e9400e47199032 0x1ce6421801c8e4b 0x723a3c8050039 0x6c1f3401d8f12)) (q (w 0x1d3e3f183e68037 0xf9a008c01107cd 0x1fd43a74017802e 0x1b263fa86c887cf) (w 0x1bb2171c1b105c5 0x1f841c546ed8346 0xe6e0d9839a8717 0x1bca378c7e70de1))) (q (q (w 0x1fe437a46f38fb6 0x1bde3fe86f68deb 0x1c62388c7eb0e21 0x1e6c39247198fae) (w 0x1ce63f787388e4b 0x723a3c7d30e8d 0x261c15b401d8efe 0x103e2f6840e8e9f)) (q (w 0x232a3a8c5e91295 0x170c19f475382e6 0x1d5e0dd8a10867f 0x9e23acc1bb0add) (w 0x7123adc1bb11fe 0x1d86146820f0056 0x17a4488888b0eb5 0x1b34445856a8eb7)))) (q (q (q (w 0x16343af83750b8a 0xe523afc5e90376 0x9e23b6c0e901be 0x1d8c4da872d141e) (w 0x6ec2c686170ed2 0x35414f477f8bca 0x17844a447898652 0x1f7e35e829e8f4b)) (q (w 0x149400b47e38eee 0x85431347f58a36 0x175440cc597100b 0x228c238847707fa) (w 0xaca41dc4e31053 0x1634547483f86aa 0x8d41b04843849e 0x2126302895b0c86))) (q (q (w 0x11fc22783b50c9d 0x142c35f484d8902 0x206431148518a22 0x228e18b88829033) (w 0x232e07480df0e8d 0x23fe0f589690b65 0x190c322820b1549 0x25261a883870706)) (q (w 0x1ab44a5c72f0ad5 0x17a43bf82790b8a 0xe1a4b4c58d0376 0x94c5334987869e) (w 0x283e1c4838304a2 0xc041288347070d 0xbc43af4a11941e 0x17244b4475f8496)))))))) (q (q (q (q (q (q (q (w 0x1664319477f8efe 0x25a62e985f70af2 0x8ce1148233010d 0x99c530c0330511) (w 0x8a41008a6783fa 0x29bc1c483830412 0x1d1421a85b28413 0x16341ba8a8f8da2)) (q (w 0x8440a74aa58496 0x171430a4ab38522 0x178444588950ad6 0x112c22489629573) (w 0x2af621a83ce9577 0x172c14881b50ad9 0x179c230845f0142 0x2b061098596957f))) (q (q (w 0x2afe46a888b157d 0x1252560c4011581 0x8344814ac389ee 0x17d2481c62b0c4e) (w 0x18143214ac58932 0x8261868208958f 0xcc564c2130389 0x189c2eb82890516)) (q (w 0x299c1454acb8c56 0x944100426784ce 0x154047425384a6 0x2b3627d892c94cf) (w 0x10b6216843307a5 0x2b3e2d8862f0a91 0x16b2568c24b06e9 0x78a569c57b0afa)))) (q (q (q (w 0x94a56ac1a7034a 0x1f5e3c188230fae 0x2b3e393874b159d 0x258e0de858f12c5) (w 0xaca56bc263053d 0x15843754ad98692 0x2b76262845e95b7 0x1b0a56fc535158d)) (q (w 0xeb217dc2fb03de 0x100431346c3806e 0x5c00d86f295c3 0x132c47b4ae38022) (w 0x18d42a2859b0c02 0xa82572cacd0c72 0x5c37b4ae7839a 0x152a574c8770022))) (q (q (w 0xcdc31a4aeb8866 0x6940d5856a866f 0x6540bf877a95db 0x2bc633f815295df) (w 0x1c6c35e88ab113d 0x16342b4489f8e4e 0x2bce1c683931096 0xbda57ac5f90f49)) (q (w 0xc7c1c242f78d82 0xffc01883ac95ef 0x2be6063814f08ea 0x2bee1c8838d08bd) (w 0xa2a57ec0250add 0x15aa57fc2650576 0x87c14e4b018afe 0x69c0d281e6843f))))) (q (q (q (q (w 0x2c164dc86149607 0x2bf2583c5350c85 0x15f43184afd837a 0x162c3114b098b02) (w 0x2c02586c6051617 0x26e430b4b018af6 0x2c3e21483cc9373 0x28b2588c0370729)) (q (w 0x11d2516c30d0ff2 0x18d2589c451018e 0x6b45884b15863e 0x2c5e27b84929623) (w 0x1962571c83315c5 0x2c5a1f5c3eb07de 0x72c40b43ef8762 0x18ca58bc0090d36))) (q (q (w 0x90c3514b198c02 0x5c388423b8476 0x90e431801b0022 0x25662a48959079d) (w 0x25361b9894d03d1 0x18da58dc44908bd 0x246c31bc6390b7a 0x1724477463986e6)) (q (w 0x246e44888ab053e 0x2bfe18580c715fd 0xeb258ec8ab0c69 0x2c7e238847307f6) (w 0x263205ac00d016a 0x141c43c48c19182 0x7144d8498d8f9a 0x712590c9890632)))) (q (q (q (w 0x2c8e15f89b1139a 0x2c8a58ec5f71639 0x2a164eb8a851442 0xfec592c0110759) (w 0x1afa593c47108e6 0x1bba594c50309f6 0x2b72595c50309f6 0x272c2b64add8892)) (q (w 0x2cb60d281ab1606 0x2ba643b801b15d1 0x11c2597c5ef0c65 0x1962598c4510932) (w 0x23b4313858b0986 0x105c2204b338c0a 0x286411a82fc966b 0x8de0c486b1046e))) (q (q (w 0xa260d881ad0511 0x124259bc5d70519 0x2cee07a8b39877e 0x2b062eb8ac10c49) (w 0x179c266858d0cb1 0x2cfe2fc8898967b 0x2cca5a0c88b0ad1 0x224414f4b338bce)) (q (w 0x17bc48d4b438d96 0x227e2f7889e9237 0xf9a5a2c5fb0c29 0xe6c1cb81b11316) (w 0x2d1e195891a9317 0x23b2530ca610515 0x11641cc4ae195c2 0x2d2e2fc86309693)))))) (q (q (q (q (q (w 0x2d3615f82311645 0x2d3e06383030515 0x2d34312821313a9 0x8c615f86050462) (w 0x84610885dd051d 0x15225a6c4cd0cbd 0x2d4621483c50816 0x17841cf85950ad1)) (q (w 0x2d5657d883896a7 0x117a5abc3fd0759 0x22125acc7310e02 0xf122cac595074e) (w 0x1522442c38f071a 0x14ac24645058a0a 0x107c24583c096b7 0x12842fa448b80a2))) (q (q (w 0x5060a0808896bb 0x24ce2c685f91265 0x16c25afc4e308ed 0x39c4734b618e8a) (w 0x236424048e7893e 0x7544974b638a8e 0x2d9e030811e96cb 0x2da6076892f0921)) (q (w 0x26fa5b5c43b0b65 0x4725b6c24f0876 0x2dbe02f818301c6 0x2dc62d889bb0a95) (w 0x47a5b9c0370389 0x712024c1190092 0x2dde1468b75841e 0x10342ce860111ed)))) (q (q (q (w 0x22ac23e86370c6a 0xd441c14b79911e 0x2df61aa89e296f7 0x1522561c4451585) (w 0x26aa5bfc1730a02 0xd7c32149ab8bce 0x2e0e2d286409703 0x4525c2c88f0901)) (q (w 0x21a5c3c0b700c2 0x89e0eb8079044e 0x275a5c4c5ed10fd 0x2a0254ec265153a) (w 0x171c5c24b8b81e6 0x17b42a487530e36 0x16945548a68970b 0x94c4d34aa983a2))) (q (q (w 0x8341c04b8d85fe 0xecc2078414971f 0x103e455888f0b36 0x10560ca82530711) (w 0x28ba358cb8d0d61 0xd441c18645045a 0x1c125c6c9a702fe 0xd0448747058932)) (q (w 0x138c31549b19362 0x2e4e3aa84649723 0x120a0d0c1a11421 0x82c0434a11911e) (w 0x195e32b8464972b 0x51a230c3a108c1 0xa725cbc15b02c2 0x243a5ccc1a70352))))) (q (q (q (q (w 0x2e6e1c4838305c2 0xa6c1e581dd06e5 0x1cc436a86bd0dce 0xe341c78ab70e66) (w 0x2e7619481730726 0x12ec247812b01f5 0xbc43bf4b9f897a 0x2e742ab88409743)) (q (w 0x39c3df81090196 0x12ec25e8b9f091e 0x1e8a5cec8170972 0x26c5ce4b9f8942) (w 0x12ec25e8b9f091e 0x11bc01a8470973b 0x2e9616687a29747 0x1e8a5cecb9d104e))) (q (q (w 0x2e744018ba78596 0x67e0cf8556973b 0x2e765ce8b9f0be9 0x2bea5d4c2591475) (w 0x2c4257dc4cd0bc6 0x9a6148828b04d2 0x11d2095c12b0f7d 0xc5c2434bab84d2)) (q (w 0xcac18b4bad8a26 0xe3c4db4baf89fe 0x2ec637289b7871a 0x2e043df4bb38e16) (w 0x120c4bb80d5109e 0x2e062f88391071e 0x2ec441c86ff15f5 0x4aa5dac5f5094e)))) (q (q (q (w 0xe3c5d9848301aa 0x2e7441e85f10722 0x64c2ab4b9d902e 0x12ec5ce88411767) (w 0x21025dbc7a30972 0x2edc3d184a9173a 0x12a40c38556973b 0x67e254819e976f)) (q (w 0x22c2095c1730255 0x2602458c391071e 0x211c3f0806700f2 0x2606578870e80f3) (w 0x96c17886651321 0x22724c8c3930722 0xe3c5d64af180de 0x121a5d6c0d50722))) (q (q (w 0x26061c8838f1302 0xe2a5dcc5250c89 0x5aa5ddc01b0022 0x18aa5dec55b083a) (w 0x168c2bc4bbf8626 0x2f0e18986269783 0x18a25cdcb9b0521 0x3141c54bc589e2)) (q (w 0x181449a4bc78132 0x1f7e3ef870e9793 0x278a5e5c1270f7d 0x2f3e1af8bcd8b4a) (w 0x2f4629983b90919 0x2d7c29383f71649 0x6045e385570aba 0x189c31182dd025e))))))) (q (q (q (q (q (q (w 0x128c2718ba30baa 0x1c1a5afc38b108e 0x32c40184830eb6 0x53c08b82cb05ce) (w 0xe341c8838f023e 0x354280898097a7 0x5ec3df832917ab 0xc42f88bd302da)) (q (w 0x2cc423b883d005a 0x1e8c25380bf09e2 0xe2c0908b5f1082 0xc645d38a6096bf) (w 0x117c5d886fe97af 0x260a5ecc38d0722 0x1cbc4c1c393071a 0xe341c8845f0dfe))) (q (q (w 0xb2c5304bdb8bd6 0x2f6c401831917bb 0x17bc4274bdf8f46 0xe442fb86050cca) (w 0x19c3c34be18726 0x2f8e0b68175029e 0x2f8442786cb0ca1 0x96c5f186270c0a)) (q (w 0x205c3d180b70bd6 0x1b541ba46518716 0x92c1e58be38dd2 0x1284073811700aa) (w 0x2f9605b838d071e 0xcac4f282a306dd 0x2f9c5e7884e97cf 0x1e8c1c78be5107a)))) (q (q (q (w 0x128408b4be59072 0x246c4f280cb107a 0xcac1b686cb111e 0x278c4274be7871e) (w 0x21c11c822d17ce 0x1e1c03080790466 0x4bc5f281750a82 0xb744bf81370262)) (q (w 0x1e8c05b865105ce 0x2f7c2618bd71006 0x20e41c588470fc2 0x205c5ce882716be) (w 0x18141af8a3080f3 0x149c1fb8010826f 0x8b62548bb70aba 0x2f8402a86df0791))) (q (q (w 0x5843118427022e 0x12a45db822d0aba 0x200c12d85eb0f46 0x6042758319026a) (w 0x211c1c782dd025e 0x8b43d14135871a 0x189c304812f0302 0x4d442384eb0c56)) (q (w 0x2d7c41c80791082 0x209c1c58b9d102e 0x4d62d1863e80f3 0x13c441c85e717b1) (w 0x24d442089010986 0x1e603c82e30bae 0xb2406181331735 0xc4c2eb82e30826))))) (q (q (q (q (w 0x8ce1648a60845b 0x130c2788bdb1071 0xe0c114890285c7 0x1824097817f134e) (w 0x211c3f082e30c4e 0x8cc4018ba50626 0x2e744238313045a 0x156a03cc0790716)) (q (w 0x26d4399422d887a 0x1242171c27d0467 0x24a2328c48f083e 0x1f841c183890452) (w 0x24a61668191108e 0x1e8a4d3c499091d 0x4b6312812d1252 0x6c3d184a10ca1))) (q (q (w 0x24a604d809f108e 0x24a45afc4f30c4d 0x2e6e165828a9253 0x267c27b8135109d) (w 0x236e1c8838f11b6 0x236c4cfc1731795 0x210246dc4c30be2 0x2f2a46dc8db09d6)) (q (w 0x236c3134ba5975a 0x2ede2f88bd491b7 0x236e5af88db0035 0x20f25e5c4eb0c4d) (w 0x4b4413892911b6 0x17bc5d2412d908e 0x1dac2b448db8656 0x20e42c586350bce)))) (q (q (q (w 0x6c2738b310c56 0x127424784f70a3e 0xe3442388db107a 0x26c04f80990726) (w 0x14ea46dc32b0bde 0x12842478491083e 0x1efc5d6883d0f46 0x236c093884f0bde)) (q (w 0x213c04d809f0656 0x236e164828a883f 0x2d72494c4ed1661 0x13c45984ba5859a) (w 0x2f5e5d287a297ab 0x121c38786bd1149 0x2f5c41e80d50a26 0x200c09387bf0676))) (q (q (w 0x17bc20f882711b6 0x4b42fb8605109e 0x27404c8391071e 0x1745f183c6825b) (w 0x1bec45843c78492 0x200c12d87890d76 0x17c409387bf0632 0x1a440f5441f904e)) (q (w 0x1d6c0dd824b17af 0x200c08b8055071a 0x209c17383190262 0x26c25080990626) (w 0x4b4189841f107a 0x2e7440b80790f46 0x11c41fd847280f3 0x18443d87868133)))))) (q (q (q (q (q (w 0x4b61c6838f00aa 0x18409681750f0d 0x5840af8642825b 0xca45db41318206) (w 0x107e0b6817b0f7e 0x26442fc8131109d 0x45c16588030bca 0x484096841f023e)) (q (w 0xe2c5e380791096 0x20f42f885d5094e 0x17d2096c81708a2 0x21ee2538131859a) (w 0x11dc016803117a5 0x209c20f812d0986 0x114441e85f110f6 0xe2c5e38121102e))) (q (q (w 0x8cc13c412d894e 0x96c17881bb156e 0xb3416588271006 0x4cc016811f0bc2) (w 0x129c096847108e6 0x212c40b8393071a 0x4b61c58bc700f2 0x107e356872f0ad9)) (q (w 0x1e8a4c8c3b90b81 0x1e8a096c841025a 0x14c44d34bd3894e 0x23045db884f107a) (w 0x209c4cf832905e2 0x17943d18119059a 0x11c4261809b0242 0x2e6c3d1409b813e)))) (q (q (q (w 0x4cc00d809b1006 0x2f4c23880990272 0x27c04e81270f7e 0x205c4238bc7025a) (w 0x210403c884b173a 0x14cc1dc84948137 0x1cbc2f18af2813b 0x212c4208afb0dfe)) (q (w 0x64408c409f9072 0x9241b9412d859a 0x1e404d809e8267 0xb9417086428137) (w 0x4e62fc88ee813f 0xb2c460cba11005 0x1e404d884b14ae 0x267e2f08af280f3))) (q (q (w 0x2e7644589a79096 0x209c5e3c2cd14ad 0x2bca03cc09b00f2 0x26e2f286650e52) (w 0x5b421384c30aa9 0x1d941b985b30c2a 0x222c39786d50e82 0x17842c68af30e66)) (q (w 0x1e43d14bd39096 0x260c0dd82e280f3 0x2f6e0c5855a85c7 0x123a5efc457025d) (w 0x4ba5f1c48d00a2 0x2f8c4ff84bb0a6a 0x27fe00984510932 0x2f662f184cd17b1))))) (q (q (q (q (w 0x21040c984e90aad 0x115c1dd801717b2 0x3ac4238be30926 0x1efa5f2c8390942) (w 0x1484291884f1102 0x2f6439488411156 0x13dc41c85e315e6 0x2ce25ecc84b17ca)) (q (w 0x3ac2508bd908a2 0x2f6603c88170f46 0x2f1423783fd0b2d 0x7d416e82e509e2) (w 0xefc2488161025e 0x114424c8be30976 0x5865ec80790026 0x7f2172c0eb0f45))) (q (q (w 0x5b40aa41fd8596 0x15402e8073022e 0x2c5c0f581cb0cd2 0xbbc12589f90652) (w 0x1f741e8812d104e 0x1c0028003108a 0x26d413c84a1102e 0x28435e86990cfe)) (q (w 0x2adc0dd82e30e66 0x1e8c0fe880304b6 0x4bc16882dd05ca 0x205c1c9838d0f7e) (w 0x1e400580130242 0xe0b088390bce 0x15b440181b51389 0x222c05084c31306)))) (q (q (q (w 0x1bfc37084651356 0x210421a8bb11382 0xe3c27b80030a46 0x2f641c9838d0722) (w 0xe0b088390bce 0xefc00182e50925 0x2f8a001cb9f00f2 0x2e7c00184bd0976)) (q (w 0xeec249400380f2 0x114424c8be2800b 0x17641728490800f 0x130c5864073877e) (w 0x222c4d58af30ad2 0x20e44db86e111aa 0xe445cf807313fe 0x1ce4278393071a))) (q (q (w 0x3d45f1809f17bd 0x210424e8a7d0a42 0x17bc42783bf00e6 0x4c40b80030b6a) (w 0x12e45d9400380f2 0x2f4a039c0ff025e 0x17dc18f8827049e 0x18fc32288fd0f0e)) (q (w 0x5c2d1807d087a 0x155c2ad84eb09d2 0x155a03ec8470302 0x12fc25c864302b2) (w 0x6641b0407d80fa 0x18fc32185570b4a 0x1f409784bf0972 0x1f603c8013013e))))))))) (q (q (q (q (q (q (q (q (w 0x6644c08329104d 0x3fe06a85f102da 0x566194816f02a5 0x56441382570709) (w 0x3fc2ae843f0f0e 0xb84243870f0cfe 0x3540fa81f905ba 0x1fd43df812f09d2)) (q (w 0xe3c27b84bb0a52 0x4c0908391108e 0x38c3d140ff8be2 0x27c03e807302b3) (w 0x1e4009881701fe 0x16aa039c003107a 0x10d403ec569111a 0x212c2cc858d0bc2))) (q (q (w 0xe4c1c68ac70c8a 0x92c21a894081ff 0xe342b481619116 0x7f62f0858d0726) (w 0x92c21a86e30795 0x15d42b9805300aa 0xe341c7895b0b32 0xb440fe884a85a3)) (q (w 0x3fc0b18351104e 0xb3450d415982b2 0x209c3c385a5145e 0x4ac0b8863f0f46) (w 0x4bc5db84bf02da 0x3fc0ac831f0f7e 0x205c42387e1013e 0x20f403c80130242)))) (q (q (q (w 0x4e03988410006 0xe441c78bb11481 0x4c27b80798be2 0x20f440b80731082) (w 0x13fc03c40138006 0x212c2fc809a80e7 0x26e12d83930722 0x189c26184f116a9)) (q (w 0x2f84380827905ce 0x1ccc3948731136a 0xe342f481bb156e 0x200c04d825b0726) (w 0x26e2f885f5174e 0x213a04fc1810aad 0x20f440b80130136 0x12a43d140138006))) (q (q (w 0x20f207fc8410137 0x298a039c0ff00e6 0x18142f38b810606 0x212c27b86ff0e16) (w 0x21045da80791762 0x129c25482cb1072 0xe4442387e10f46 0x1cc427883d071a)) (q (w 0x26dc4e48ab680e7 0x210407fc393071a 0x1cc40187a30952 0xf144e48af280e7) (w 0x4a095c38d071e 0xe40b800300e6 0x242a009c4ff0271 0x114424d80738176))))) (q (q (q (q (w 0x58e53c862a82b3 0x7f626184e516a9 0x22c43d181870f7d 0xb7622a847085a3) (w 0xb8642380171775 0x45a002c0eb0009 0x147c17042e38142 0x182c26042e58a32)) (q (w 0x106c32243bb8a36 0x175431143d18832 0x121e1f983f708de 0x14f225ec2cb0be9) (w 0x64c2ae44bf830e 0x64c0cc82ce8a7b 0x1b8c0fe855c8dc7 0x2adc2f487310e02))) (q (q (w 0xe4c1c68ba71006 0xcac14f41fd8bea 0x1f762948bda8dc7 0xdb2422c24b17a5) (w 0x2bc1c5488d8496 0x17dc19588449163 0x205c1dd84c1109e 0x67c413860f0006)) (q (w 0x223c16885568007 0x20f42f888850dbe 0x1e8c26c800308ae 0xe0fe8427102e) (w 0x267a0cfc1c90af1 0x1741e486e11116 0xe3c170843d0f0e 0xc3078427071a)))) (q (q (q (w 0x23544d5400383fa 0x1741e486e105a3 0x20e4170843d0f0e 0xe3c26184e309ae) (w 0xeee213838d0722 0x7242bc85d31031 0xf24374869903d2 0x105c3c3824d00ba)) (q (w 0xe3c170843d0836 0x2062260c427071a 0xeec26088458c0e 0xe001884b03fa) (w 0x213c3df833b1759 0xb842f8851b0a3a 0xc1728419107a 0x209a001c1fd102e))) (q (q (w 0xb2414a82971236 0x213c2f3880317c2 0x121c3028839156e 0xfd41c9838d0c46) (w 0x7a44d385f507ee 0x1b8436f86991116 0x17412683c90dd2 0x205c1c6838f09ee)) (q (w 0xc21f8787084e 0xf1c413429583fa 0x18ac17385f506fa 0x155c0b6838d071e) (w 0xf245ce86e0852f 0xa5c1c6838f00ba 0xfdc1fa8427052a 0x7f4001843f0f0e)))))) (q (q (q (q (q (w 0x26dc42040038136 0x2cca04dc6e50006 0x256c2d2883912ca 0x1e8c42789a7094e) (w 0x1e44bb888b09ee 0x2e7c442883d0dc2 0x1f841c78ba70bea 0x205c1c68391108e)) (q (w 0x210421a809b0e16 0x1b9c44240798006 0x1e44018ab70e62 0x210421a8393071a) (w 0x92c2d840038006 0x26e178827880f3 0x22c20fec0b90231 0x126c3524295817e))) (q (q (w 0x115c24742978182 0x210428087be85c3 0xeee162800285cb 0xb960ce818305c9) (w 0x213a1e3c31f06d9 0x25dc261858b114e 0x222c44789ab0ad2 0x1b8436f812b11aa)) (q (w 0xe441c789b7086a 0x4ae2f38393071a 0x20e4260c4a70be9 0x130c585412b8256) (w 0xb1409546a58ad2 0x25fc314412b8006 0x15a4261884b0b16 0x23544458b5515f6)))) (q (q (q (w 0xe4c1c688470fc2 0x15dc24843939072 0xadc15985778bba 0x1efe250800301da) (w 0x17544db83930dc1 0xc156822f14aa 0x20e43df85e70942 0x8be095883d0776)) (q (w 0xad413280ff1005 0xeec00180ed045e 0x11ca07fc12b107a 0x20f425084510176) (w 0x210207fc0ff0256 0xb1407f822f94ae 0x177415940ff8006 0x1efe271846e8727))) (q (q (w 0x46a40bc0c10519 0x2da201ac02d006a 0x14ea025c04b009a 0xd41d7484787b2) (w 0xa5422a8098875f 0xc0ea83ad0716 0x2304413438b81fe 0xc26082c1057a)) (q (w 0x213e447847c904f 0xe2a442cb8f11d9 0x129c07f8035094e 0x1ca1c5c003058a) (w 0xb14253838b125e 0xe2e413884b0006 0xf2c172805d0f0d 0x1cc444786e708fe))))) (q (q (q (q (w 0x200c2f489830e52 0xeec2538975023e 0x20f45888295005a 0x3b407480df0eda) (w 0x1f841c7838b0196 0xa5607f8003071a 0xeba095c12b045d 0x4ac41e80ed0942)) (q (w 0x3fe001829501fe 0x3fa095c68b039d 0x1bc207fc003058a 0x216400b80110036) (w 0x2b405e86f0845f 0x123c1df8b48852b 0x2dc37842e58926 0xce447b438b8156))) (q (q (w 0x5cc3bd438d866a 0x16d414f43af82ea 0x2941b143bb8b76 0xd7c583468b8146) (w 0x6c392476d8c0a 0x1e1e3d78011002e 0x188c10a82d90401 0x4f41c442158c4e)) (q (w 0x115c5ad48278522 0x10dc0b8854888af 0x230605e820e9163 0x45247ec5d714b9) (w 0x32c3da80a10306 0x1c04150878908ca 0x1ccc398877d0d7a 0x2cb42b6805500ba)))) (q (q (q (w 0x6a40d383a10bce 0x1f9422381ab034a 0x242e25084a70fd2 0x26e0d281a90135) (w 0x246e35d86fb1105 0x24be2f888a501aa 0x26a4a0cb4d0fc9 0x5ec08f409b8bca)) (q (w 0x260e36589a09303 0x2c82168c2d10e39 0xd924cfc2bf03e2 0x1bb4079836704ce) (w 0xafc132828b012e 0x1fc44cf8965139a 0x2b2a1b2c62d0346 0x1f644d88389027a))) (q (q (w 0xafc132828b06ca 0x68c3f8899f12ca 0x68c3f88230827b 0xa2c05886ec86cb) (w 0x1fc44cf8965139a 0x75415f82650346 0x9943fd813d056a 0x23c209ec365057e)) (q (w 0x2624376436583a2 0xac454e83648ddb 0xafc09e87f104ca 0xd9404b86ec86cb) (w 0xafc09e89d7153a 0xd9624e8a76827b 0xafc0d284c11281 0x4f63cc813d0fee))))))) (q (q (q (q (q (q (w 0x222c2f0858d0ad5 0x4f452b87ec8ddb 0x2bb209ec799057e 0x17842c68ad51396) (w 0x25063ec88f18496 0x18524c4c4a714e1 0x24fe2c68aed127e 0x6944cfc3a10ad9)) (q (w 0x162c57649a18356 0x12024dbc88b134f 0x12c08e48e991d2 0x27e61258ad4938b) (w 0x1ed24ffc5dd0519 0x290606580d5117a 0x1e6452ac4a90979 0x1404041815694bb))) (q (q (w 0x66c3da877d01aa 0xe2418f816d030a 0x4f43ea830d0702 0x20e11c8a5d0fda) (w 0x2b54041824b0fb1 0x1aec4ee867d03ce 0xb2c0d281a70d72 0x242c2fa40838f32)) (q (w 0xc340c283828cfb 0xc7c3da867d0fb2 0x20c1508b9901aa 0x1f542f881a9034e) (w 0x20e3cc82cb027a 0x20c3f48b5d0f31 0x20c16587988107 0x19f61658b5c8107)))) (q (q (q (w 0x17c43f4877d8f32 0x1fda485c13d0faa 0x1f640418a7991e2 0x24fe2f0893e95e7) (w 0x6a42f184470dd5 0xc7c1c34afb8356 0x1bb435a4b079732 0x22a2585c1ab034a)) (q (w 0x178c266869111aa 0x28411c87e515aa 0xd3408a8b07094e 0x29743f680830fee) (w 0x1e640c280cb0592 0x242c15080d50f6a 0x4f43ea81a9034e 0x1a4209ec77d0fd2))) (q (q (w 0x4f402a81e70dda 0x6ac0d281a71616 0x1302041c0830fee 0x20c579413d8596) (w 0x17e427f86308107 0x1bb601683ac869b 0x1df6239811f0132 0x2bb2485c5990b55)) (q (w 0x1f442f2893f0c26 0x24440d282790106 0x20c3e885e51116 0x26c3e8493f8352) (w 0x1844576409b8106 0x17940d281a904f2 0x244444580830fa2 0x250249fc93f0c23))))) (q (q (q (q (w 0x1f942608799059a 0x15452049418f32 0x1f640f382cd0542 0x69c49f869111e2) (w 0x23c625481a50352 0x23c43f6cb4d0fd9 0x1ad2478c941034a 0x23c435a8afb0c22)) (q (w 0x12a43f646119282 0xb144a081a50bea 0x18463cc86110faa 0x165a478c2e7124d) (w 0x2baa10bc403042e 0x1ca44d049278996 0x6ac0d485f70cca 0x199604187d10bd6))) (q (q (w 0x2f0a49fc9151355 0x1cc438089ab0986 0x20c3e885eb1342 0x18443fb84470cca) (w 0x26864ee89f89283 0x269c31249f98d72 0x2444445827905ce 0x92c3328ad50d22)) (q (w 0x6940d489410fb2 0x20c3e885eb088e 0x295a332c6110fee 0x175423a4941858a) (w 0x290616285f4934f 0x19943f28a5d894e 0x6143ec4aeb8f32 0xda405087b5022e)))) (q (q (q (w 0x9e406580d500aa 0xa845818ad504fa 0x1af434c89b51732 0x1f440d281a9034e) (w 0x129c57587d50106 0x1f621b4c6650fca 0x189416682e70ea2 0x6a40d385d50982)) (q (w 0x19943f286110fee 0xda4399856b0b16 0x1f442f481a50356 0x1f9425380730106) (w 0x1e6430887f70cca 0xda627886268357 0x134a20cc4190ab9 0x2aa4180461187da))) (q (q (w 0x1fc40d1834b11da 0x1ed610685968ccb 0xc04332838115c2 0x2aa43f881a30c0a) (w 0x17c43ea82c30696 0x68e0d585ed0ff6 0x129c25487ed0fc9 0xb0c0d285f50f32)) (q (w 0x1fdc0d585f10faa 0x26dc47641a38346 0xb9c3fb86658d22 0x69c3a88695050a) (w 0x16d404187d10352 0x17b43fd81a30fb2 0x2b3c1b941a38356 0x1a5622880728357)))))) (q (q (q (q (q (w 0x1e640d181590fd1 0x26e04d87f68fdb 0x1f623f6c7ed14f1 0x68c3f487ed174a) (w 0x268435647ed8f32 0x1fa45d287988fe3 0x1fc63f887d90346 0xb143ea89f912f9)) (q (w 0x20c3e881a70f32 0x2b541738664834f 0x69c12582790ff6 0x1fa40d281a916ba) (w 0x1fb43f285eb0346 0x1e643f880830fa2 0xe22041c7f10136 0x2e943f4409b8336))) (q (q (w 0x1e6404187d90346 0x58e27381628107 0xf3a0d1c3ff0759 0x3fc3d141a580aa) (w 0x69e15f8a9c81ff 0x121a0d4c0c10529 0x17c43c4429587ea 0x19962f48758890f)) (q (w 0x19623acc60515c1 0x179c1f546598bce 0x1e26185882687d7 0x26e23abc5e90ead) (w 0x143c20747998bc2 0x143e2f688e8881f 0x2a123d1c4ff1709 0x115405a47d1857e)))) (q (q (q (w 0xd362f6834c816b 0x2aa21f5c3ed07d5 0x10ac20747d586b6 0x131426583d2881f) (w 0x84c5b984748fb3 0x24044e1862b0baa 0x1f9627880c70632 0x1fa63158217029d)) (q (w 0xe8422f87010ecd 0x1fc622387ed8bc6 0x117a0e0c1c104f9 0x111c1d087f792f2) (w 0x172c2b1865c8ff7 0x24022b1c5e30b8a 0x18aa32ec60709be 0xafc2fa482787fa))) (q (q (w 0x119434587d891d3 0x25e604185eb1356 0x107e2f4841f04f9 0xb5616982d50539) (w 0xc4c4d0c4eb0fd1 0x21e446987cc936f 0x234e40887b1104a 0x26e607580e10ded)) (q (w 0x145e35087170a2d 0x16e41cf858f0ad1 0x88c2d047178b96 0x192433780a693f3) (w 0x2f45b340a78106 0x3045ba881694f3 0x141c2808866950b 0x1f1427f87ce953b))))) (q (q (q (q (w 0xcec49b4a9d953a 0x1e92554c0d50a26 0x1614511497392e6 0x10642ab4a238af2) (w 0x34406b80a68833 0x87411185b095ab 0x2bae24b87be95c3 0xdb2576c88b0ead)) (q (w 0xcac2f7825b1686 0xa7402280da95e7 0x282431b40db853e 0xfc42c888f69413) (w 0xfc6041856d0ad6 0x2bee3b486d506d9 0x2c0e21f843d0021 0x2c1e2a483ed0a8d))) (q (q (w 0x258a572c08315c9 0x20c32449638106 0x2604180088c93 0xd8a55dc0831575) (w 0x20c32743638106 0x194e04186528c9f 0x11a2351c0830d45 0x20c34f44698106)) (q (w 0x1936041864c8d3f 0x7ba34dc0830d35 0x20c42641ef8106 0x23de04188f6909b) (w 0xbea11dc0830475 0x20c5bc42fb8106 0xe36041838c9617 0x2762041c0830d15)))) (q (q (q (w 0x129c3d4468b8b86 0xe7c2b449d98932 0x12843d34b0d91ee 0x5cc4cc4b1190a6) (w 0x141c31a85b70d16 0x1a9c38a4b178662 0x54c02081548d4f 0x18440518083024a)) (q (w 0xf4c34e86790e26 0x151c2a48b070812 0x1c8c365867b0afa 0x194c35140418da6) (w 0x24c04a8152824b 0x5564ec8b10812b 0x2c5c1b780ff0081 0x21fc56686350c02))) (q (q (w 0x141c198863702e6 0x5cc0dd89968083 0x16d428383310d16 0x1b541b740418082) (w 0x5cc19880410eee 0xbc097814c8083 0x28220a6c00d0066 0x10d42d845b5886a)) (q (w 0x19e627f86368c23 0x6c00880170e71 0xd8c1e9471390d6 0x13cc26f87868e2b) (w 0xdd4190823a932f 0xecc1e2423b86de 0x1e1a588c429160f 0x278c56385a3096a)))))))) (q (q (q (q (q (q (q (w 0xc3447688c70802 0x231c1648788962f 0x2c5c4438213041a 0xc3447687af0f36) (w 0x1e7c45287968f13 0x231e18f834b06a2 0x9f21fdc3fb104d 0x1e7c12d88278376)) (q (w 0x36258bc7a10586 0x24c05340098012 0x13f427c86ee81b3 0x2cb62f68acc9643) (w 0x1e1a5a4c1bb1699 0xf6c1f282910172 0xde41bd8b5587c2 0x21645a6871296b7))) (q (q (w 0x15e41e08499093a 0x6d40e2800b03ae 0x161c0fd858503ee 0x2d6c1f083db07ca) (w 0x18942fa88731646 0xdec2c1858903ee 0x12a43c34b5b86f2 0x2d9e1f283e107b6)) (q (w 0x16243128b4910e5 0x2d9c4354b698b06 0x6ec47f4b6996d2 0x2164260878691ff) (w 0xf941f083db16d2 0x2d6c407837906f6 0x7aa1bdc37b0bea 0x7aa5adc3cf1346)))) (q (q (q (w 0x280414f4b698376 0x17e43f84a0183d6 0x160c2c486248fe3 0x2dd616185f496e7) (w 0x21cc5bcc31316e5 0x7ac35582789703 0x1aae2f481bb04b6 0xf941f083db0f0d)) (q (w 0x160c2c48622970b 0x11dc376811e971f 0x133442c84a70176 0x16342fc88990986) (w 0x2e04376c3db0bc2 0x2f1c389843509fe 0xb3443b82570336 0x16142c481f70c82))) (q (q (w 0xf941f083db03f6 0x2e121bdcb8506f6 0xf841f28243174a 0x12021bdc37b07b6) (w 0x13c0eb4b8181a2 0x2e6618f8640970b 0xdec0fd81f704a9 0x2e761d889c086f7)) (q (w 0x2baa5aacb55101d 0x11445d14aeb88a2 0x15aa5d3c4e3173f 0xdb25d6c205040e) (w 0x2e3c43948e391c6 0x2ec605c828c971f 0x2e3a5dac75b0dc1 0x1b225c7c4c3099a))))) (q (q (q (q (w 0x132430a46c98156 0x138c2ae45fb8bf6 0xb9c1788a6c976f 0x1cf2536c5830b12) (w 0x9d41ba4bbb88d2 0x2f0e329868c84eb 0xe844d585630ea9 0x21645c78447169a)) (q (w 0x17845d284c110c6 0x2de443987af0b1a 0x21ac5b385f48ac7 0x25722b1c56310d7) (w 0x13fc2a24b679652 0x27241e24b79886a 0x2ec08c49c98ad2 0x1a6436881aa971f))) (q (q (w 0x13dc48641ab93ba 0x2f164f1895b063e 0xa440bd814d0389 0x130c26689091566) (w 0x2a944df880f05ce 0x2f14439858d0ebe 0xf940ff858503ee 0x10d42b188330496)) (q (w 0x50c04541f78f5e 0x256c476862302ce 0x160c2c2858913c6 0x1841d6408b86f6) (w 0x129c05d8477023e 0xf6c26184cd10b2 0x6d45aa41678f5e 0x187c55c82e705e2)))) (q (q (q (w 0x16cc3a0889502ce 0x22c43985e10b1a 0x5d40b987910f96 0x158c419824b02da) (w 0xf8429f83db0882 0x203a045c1f7086a 0xadc4eb81c9050a 0xcc441187cb01ca)) (q (w 0x158c419831f0656 0x59e04588770f5e 0x39c4fe8b9d0925 0x218c3e589570942) (w 0x13dc27f85070d9e 0x1ebc0b3890d06e6 0x10d404588770356 0x59e2b188330496))) (q (q (w 0x6ae2c8858f11ed 0x7de08c8a590d91 0xf042bc81d701ca 0xf840fd858516de) (w 0x299c3fd41d78b0e 0x216426181430bce 0x75c2538b730c46 0xdec2c1858910c6)) (q (w 0xf8429f83db0882 0x1e440b687af086a 0x59c0b987cb02ea 0x7da0a1c5631066) (w 0x1ebc25080e716de 0x1f2c0ba879102da 0x158c419816702e6 0x1bb40a1887283af)))))) (q (q (q (q (q (w 0x59c0b687af086a 0x21dc0eb886309fe 0x2474477408b8116 0x59e45087e28287) (w 0x75e30a89ad1355 0xb92045c08b10d5 0x7de0c380e714b2 0x1eba0fdc4310b65)) (q (w 0x9e20ffc08b059a 0x24441bdc1bb0bd2 0x96c1edc36d0d9a 0x203c1f0c24b14da) (w 0x1ebc16282cb1046 0x190418f81ff1066 0x22c2c2858910ee 0xf9657d87a483ff))) (q (q (w 0x96c220c24b07b5 0x203c19583e08ac7 0xb1416588331046 0x22c0ff87af059a) (w 0x7fe12e82788117 0x2c6a1f0c6db076d 0x15b22c1c3a10992 0x2c621d4c1bd0752)) (q (w 0xfac2d94585864a 0x73432743eb8b1e 0x131c21645878d3e 0x1a222c4c5470a92) (w 0xc9435146c98d36 0x13ac5df46ed865e 0x35445084868f23 0x35c32747af8a02)))) (q (q (q (w 0xdb40ec897a8f97 0x1f8e0e6865283b3 0x2afa407c191171d 0xe8446848238742) (w 0x21660ba81329067 0x1a8a431c0a50c9d 0x21ce35f886b836e 0x2b2a023c04703cd)) (q (w 0x17f430b4877861a 0x234611c83848bfb 0x1ec2486c3a713b5 0x1e743d587b31792) (w 0xad40d78a90923b 0x26b604582bd04ca 0x83c0ea80ad0e71 0x9944d682b51182))) (q (q (w 0x2aca4d6c86f057a 0xb1e16380b90616 0x275e05c82bd1231 0x1c524edc2eb0bf9) (w 0x1a7a4fec3a30766 0x1e243d94a678256 0xb1a3c4c79d0f62 0xd2c15942c78322)) (q (w 0x2a542d94a6d8582 0x189c47c83829523 0x17dc58a82b291f3 0xd1c0d78200962b) (w 0x22c15982b50682 0x8401181ea8567 0x1ec415e88249633 0xcde3008336857b))))) (q (q (q (q (w 0x18d420685ff07a5 0x81c17c4b1b8c6e 0x2d56445856f0eb6 0x14a5b7c3490705) (w 0xb4c31a405380ee 0xd2c3ed42d38c02 0x2dce04589e316fa 0x22c1a587db06a9)) (q (w 0x91411e869e971f 0x134426486ee973b 0x2f26275882e978b 0x1a7a0ffc2ed03fd) (w 0xe0a191c323065a 0xa641b64bd38626 0xfe01f804697b3 0x120c022803b03cd))) (q (q (w 0xb9c1e3403b807e 0x11e1a58ac6807f 0x79e0d881af0561 0xf1e1da80570795) (w 0x256a1e5c0e90de9 0x34456b4bdb8b4a 0x221e045888695af 0x1d3a100c08b0401)) (q (w 0x22c32d474f8116 0x25fe045897e8cb7 0xbf2181c08b0605 0x22c51742fd8116) (w 0x28f60458a3c945f 0x243a528c08b14a1 0x22c1aa490f8116 0xc06045830086ab)))) (q (q (q (w 0x2a4a4b2c08b12c9 0x22c50c4a938116 0x20fe045883e9433 0x822008c08b0021) (w 0x22c50742098116 0x286e0458a1a941f 0x94a481c08b1205 0x22c00b42538116)) (q (w 0x6e045801a802f 0x2c9a3fac08b0fe9 0x22c5924b278116 0x2d3e0458b4e964b) (w 0x8c211bc08b046d 0x22c35842318116 0x2e360458b8c8d63 0x26c20d0c08b0341))) (q (q (w 0x22c20a49b18116 0x8560458214882b 0x2c0a5bec08b16f9 0x24c004408b8116) (w 0x8f42d9400981fe 0x1bd2581c5ab0b42 0x6343cb4bdf81ba 0x1d1a0c6c8c50f56)) (q (w 0x92c2d948c58022 0x202c163882e97c3 0x193417b4be38f56 0x23dc199851685ef) (w 0xa241044333871a 0x275c0bd87ba8513 0x4400d87188a2f 0x2f9600d86f48c9b))))))) (q (q (q (q (q (q (w 0xf12435c65310d5 0x221a203c40b080e 0x5c46243098612 0x207a5f3c01b0817) (w 0xd7c1004be9914a 0x4400b8be497d7 0xba417786a297cb 0x2fbe1da848297db)) (q (w 0xa360d881ad0519 0x18a4035806d0b2d 0x35c5f74bf1829e 0x5ec0c7877a97df) (w 0x2fd62c6856e97e7 0x285e0d78a170569 0x1ce25fbc97f117d 0x1ef25fcc0ab016e))) (q (q (w 0x8025fdc19102f6 0x53c0a4806b0252 0xd4c100412992fe 0x1e243d0435386b2) (w 0x2ff605280088f13 0x1c925ffc4df15c5 0x1c4a600c0b10186 0x2092601c52f0a6e)) (q (w 0x6fc13c43cb8796 0x25ea602c2ef037f 0x301e2d089f9064e 0x802326c0170c99) (w 0x176c1584c098682 0xc3452f84129817 0x297e1a38c088827 0x2f9a604c59d0c65)))) (q (q (q (w 0x452606c51d0a4e 0x16b2607c0a1124a 0x2940924c118b3a 0xdac13b41258146) (w 0x64c25481189827 0x26ee4dd85b0982b 0x99410782b31525 0x305e45b87a48567)) (q (w 0x206431183f70ab1 0x220a60cc6050a52 0x1c1a60dc4ff175e 0xc6452d4c1d8cb2) (w 0x307e114816a94b7 0xa42610c4cd0fe1 0x1ca2611c0b90606 0x12fc2a9484f909e))) (q (q (w 0xf541ec83f70aba 0x1d2a25fc8190c46 0x24545314c258daa 0x23b251fc5e7147e) (w 0x15b22cbc7590b2e 0x2de2531c5e716b2 0x2d664d588d791ae 0x23665bc88d912ed)) (q (w 0x28fa5c9c5e71725 0x3743a34c278632 0x1364274801a9853 0x1d563aa845e9857) (w 0x1d5438085c50ecd 0x1d9e2c685e308be 0xfc2616cc2506e5 0x1b7c5884c2f8b8a))))) (q (q (q (q (w 0x1a9422f4c31881e 0x169c32346a58bce 0x256c11a82148b4f 0x27a11ac605158e) (w 0x2a2c01a4c3389d6 0x30d62d1895a806b 0x1d52613c0b9184d 0x30ac20547558742)) (q (w 0x4840a9440b89b2 0x135c2738be69857 0x304611f8c10986f 0x2f7a61cc0a11725) (w 0xed438a4bdf81c6 0x38c06e86f69877 0x30fe37089c0987b 0x24ba5b6c17516d9))) (q (q (w 0x166c47b4c418652 0x134426488f69887 0x1d9e1d08766988b 0x2af42a4805902ed) (w 0x1bfc46a86e50e3a 0x1a1c041836308ca 0x132c26287d913fa 0x10d407f85eb088e)) (q (w 0xd6415c40598766 0xd6612d84868573 0x27a4fec055181d 0x28bc1c4409f8a52) (w 0xed44bc4c0f8322 0x274455e4c479382 0x31262e2863493a3 0x246e280891b090d)))) (q (q (q (w 0x16cc22f860315b5 0x150c2a082e90d7e 0x17ac1b9836d07d6 0x22443a286cb11aa) (w 0xfae12d829f0d72 0xc84193890d11ed 0x244446a8c0507d6 0x246a190c25b0bd6)) (q (w 0x198c1b643eb81aa 0x1d0460385aa8a87 0x163c1d386590d6a 0x1cf43ec842d07a6) (w 0x198e3ef88828c07 0x10ec0ba88df10b1 0x245c2e6827e921b 0x96c371491b8bd6))) (q (q (w 0x2b6e04187d88dc7 0x2fda127c24f16d5 0x5d44d44bf789d6 0x37407186f29353) (w 0x23264648544980b 0x1c744ca805916f1 0x16637c88d5111e 0x301e207873f0b55)) (q (w 0x311a625c4a90ab5 0x1c1c38588d50dca 0x1a92623c3a1088e 0x189a352c8d51116) (w 0x1e6c5fb4c4d92fe 0x13dc6204bf78f56 0x2fdc09b8bdb0f2e 0x14dc61a41378f56)))))) (q (q (q (q (q (w 0x2ffe2798bfe9883 0x240a386c70d0901 0xe844894c4f8452 0x111c628c5eb0376) (w 0x32c4fe4c5384b6 0x1a6414f88a503d6 0xc7c22f87030d7a 0x1fa41c182390986)) (q (w 0x6ec1d08313127a 0x96c2f584470322 0x6644db49fd8142 0x314c05089fd0f56) (w 0x25e4068805893fb 0x30c46238bef0902 0x111c1d08435116a 0x27f427f85ed01fe))) (q (q (w 0x1a4c0f549fd8bda 0x18ac2c586648d27 0x25e262ac4c308ba 0x30c46238bef00b2) (w 0x13fc1d08435116a 0x1662f680ff088e 0x100c3c385f30831 0x13ac5e5814f0c0e)) (q (w 0x1643d581990f22 0xb3405080a30626 0xed44ef405993fa 0x1646284791839a) (w 0x2d5202cc25b088e 0x192419a87070d82 0x111c3c886631106 0x29412d85ed0bd6)))) (q (q (q (w 0x277e1d081bb0146 0x81e10382d305f1 0x22ac39782790cca 0x1c0c37c86ff136a) (w 0x17ac30784c31356 0xbe61d081bb04b6 0x1abc588870112f1 0xb9c3ad82790dc2)) (q (w 0x192436082f90fd2 0x277c06a80d717f6 0x183c22381bb0742 0x28412d85ed0bd6) (w 0xbe627f80a3014a 0x1d6c08b86e10349 0x1fa44ef82e70196 0x157427b84270742))) (q (q (w 0x2f2449184a90aae 0x183c05082f9105e 0x3fc02c87a118a6 0x2a545518b5a80b3) (w 0x6ec1d081a112c2 0x17d43cd845b0956 0x68623c879f0586 0x130c0d2c2d10a89)) (q (w 0x1f6438e8b7885a3 0xed44bc808311aa 0x10d46188c4712ee 0x3fc17cc3a1088e) (w 0x17421c87fa8d83 0x1fa450784c30f1e 0x6443f7881f0626 0x17ac0508a570d82))))) (q (q (q (q (w 0x1b0602c81a1059a 0x29fa491c05d14e9 0x1f5c04d4977886e 0x18244bb8b150f06) (w 0x162c17386250bae 0xb340dd86651236 0x1be44558703136a 0x119437f872f0dca)) (q (w 0x120406585eb0742 0xe8423286f9111e 0x13fc2f685eb088e 0x111c46b84628137) (w 0x1e3c0cd8a0e8faf 0x1b9413f82e71246 0x1c0c37f85cd136a 0xe840dd8465122e))) (q (q (w 0x26c52b87ef103e 0xb342f584470d82 0x81a04dc0590342 0x1f6448d86650d8a) (w 0x26d4455872f081e 0x1c0c37c86ff0fae 0xbe41d08a330376 0x20544a0882f09fe)) (q (w 0x17b402c809b0f42 0x17ac07f860f088e 0x13dc497879680b3 0x19044ad831f06a2) (w 0xb0c3cf85a30c0a 0x2f2c4cb84ab0bea 0x11e422d8313117e 0x26e02c87b30c0a)))) (q (q (q (w 0x163c0658b211105 0x15c2b781150c9e 0x311c39785bf00aa 0x10d437f8a630ff6) (w 0x111c1d089ab0376 0x13cc57484050bd6 0x8a448184c309be 0xc4c49e81910706)) (q (w 0x29405087fd10de 0x6861668a570146 0x130c103c93f0cc9 0xe8447688bf0b16) (w 0xc044438b8284ff 0x1b16189827e8d83 0x6823ebc05d1365 0x31420d0c4470d8a))) (q (q (w 0xe840dd89170b9a 0x684362c4470bd6 0x26e02c80ff0136 0x81a0d0c9150cc9) (w 0x108c56342078742 0x9fa46bc6050c82 0x24bc40a4915888e 0x2dcc3de831f09ee)) (q (w 0x16945e7864112b6 0x245418d897f0c0a 0x16404d88370fb6 0x17d42a784aa80b3) (w 0x1e741648a6f0826 0x111c5ac409b8f36 0x130c0c887e8922b 0x2e6a48dc80b122a)))))))))) (q (q (q (q (w 0x246c20982911582 0xe8451f4413859a 0xb3452b84129237 0x104c48d88128827) (w 0x202a209c2cd088e 0xc4c209493f922a 0x26e23c845b0136 0xc34104854f1595)) (q (w 0x11e42fa84ab0413 0x104e3ce82c90f36 0x1f4c49f84c31205 0xe0c11482891026) (w 0x295c08883130712 0x26c20982cd0262 0x24f204dc05908b6 0xb344768597041a))) (q (q (w 0xc343e986c08223 0x18143c481110622 0x164307809b0c5a 0x111c1d08c268137) (w 0x1e8440081118596 0x26da02cc0590136 0x1b94491409b8142 0x9dc47887568453)) (q (w 0x104e26189148513 0x1fa40e281810299 0x270c304862b0426 0x153e6208360829b) (w 0x220c37d87751611 0x221a360c5ed09fe 0x24f44768383041a 0xb343abc3130322)))) (q (q (q (w 0x240e02c87f31062 0x1eb402c86c110ea 0x9cc0f546c180b2 0x1ddc3b786990dd6) (w 0x8e418f80550c76 0x64449e8383022a 0x15f42c080a10626 0x2e4a139c5eb0afe)) (q (w 0xb3413985818742 0x17b42bf857b088e 0x16441887ad09fe 0x30e2139c6c10196) (w 0x15ec223891b0742 0x2034164830d0afe 0x9ce02c883104e6 0x9cc43a89030f59))) (q (q (w 0x2f1c3d6427380b2 0x164418827310d2 0x35c0e6870c80b3 0x15fe0c28b6e84e7) (w 0x18d42ce859b185d 0x1b7231dc3370c6e 0x1c742a246c18106 0xc444438bcc8dbb)) (w 0x70d8602 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,8191327264457945718919),(3,122060220833927),(4,1992383480595245744132),(8,119860593524869),(9,115457101809195093984813111),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(20,846777897163235461),(26,534854781771479588856430534789),(29,103374078581015020780683271),(31,1441256896803119152),(32,4685909879624235917343),(35,1148557008100139191),(36,7969822190145161560199),(37,65289927187904617560219783),(41,59847953106111429574983815),(44,139094060081216),(57,1139529467276443801),(60,202317522141249),(62,4280140080439831953476),(65,15089819494550180372486),(69,1013429776952729733),(70,67707446749695258907492488),(74,86441664369572614550757395),(76,972894631594926228),(77,1139534413736181781),(78,968389382498410646),(79,1148541614803320991),(83,2435204416456364179460),(90,118761551470739),(108,2435204417556077133828),(109,6288235307460345300722147330867218),(127,67),(128,1148519072331612335),(136,1139510221795418197),(146,2150145887743171664255145149112326),(148,626464157218677832465725423761),(149,1787958741967364102),(150,972883632652992660),(152,14497095833),(153,1441187619047473169),(154,140204511576271),(155,5172640892533777672603610095476789),(156,14093884498192558989367),(158,14295670937),(160,66800826099900788803485832),(161,314473645684265489935932719136),(166,626473528275608982026374783124),(170,14563328084),(172,139102651064473),(176,196270074110017),(177,9335065929974206136480),(179,948365437604033328960510550038),(180,5152281742740121736583994464714894),(198,106113677393950),(207,130857051930663),(208,187473980850229),(209,13221601412),(210,3579091739247865643088),(211,104465887043719),(212,815235655193903188),(213,32947139699609123282173998),(223,11363716799950764785709),(224,11363716796102272516101),(225,12685090981),(226,11544076420),(227,12080947332),(231,1324087980348203014),(235,37783433390988083417751634),(236,6491138631658601506050866701312037),(243,104465954168995),(247,1806001728584532012),(251,557140121031371550552155742361),(253,202317387898928),(254,7969822201690503454870),(255,11363757363134139375652),(256,102266259734690),(259,486439342995816501),(260,76472860102845698959384738),(263,828761849185280148),(264,950362887616102541),(266,9335178522162974015650),(267,1941645),(271,93696104699460627078701094),(274,128452426897000134244352014),(275,450660652856521586483122995334),(276,28521824273),(278,8302034751047723122833),(279,981901280825409620),(280,1148557005482795170),(281,2924853),(282,1148557008100360354),(283,7121271974299998347409),(285,122113314174702019414515744),(289,981902380337037398),(295,1657384043010334737),(297,869296994543485073),(307,103366643876021),(308,7268863942938726662278),(311,837769598330101906),(313,35666780058375669298905095),(314,96716463884617087231197205),(315,1387141674136010772),(319,9408978991657393995829),(320,210563725131824),(322,162732083421222),(324,107605762279583057193500692),(326,101167217795220),(330,1139529467276435661),(331,990910129817165977),(333,1396149973036613654),(337,2810177),(345,76773578771606326192816276),(348,6752310067929776644246),(350,1135008823070654518),(355,120959232549017),(360,8153897781426228183120),(361,14093884494344268259387),(362,11437512783995016241190),(363,126035017979635242799349786),(366,990910679572709523),(368,999919528296767638),(369,7969714099905612546069),(370,8191327264454925795460),(379,32038895677780574549164076),(380,314468810091766587698415312917),(381,37480611392548597437677612),(382,869298644079460514),(384,1139516821281816738),(385,103915996954786),(388,9408708777335999340706),(395,12655038443398636167190),(398,9298023808193998979227),(400,171550178179491095704797404115404240200439359254049829992421261334),(401,14610298723676822274079),(409,144295676237479092629783422816950273032236),(411,14093884494344268242975),(415,7748667831708851914846762539794462),(417,869295895300309140),(422,14093884498193632993367),(425,860288145685758111),(426,1148522920622260386),(428,11437373174605322559519),(433,1842008532686258180),(434,123709488111797),(436,139104999874748),(440,15975173135897138167840),(445,169328817643570),(453,954847243642388564),(454,2576128490155799620174094440783916),(457,950363987329343638),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(468,1603345245595672581),(470,13691822212),(471,711647912471830561),(475,1468220762757849094),(477,1396180210076278806),(480,117661570228358),(483,180325745983495),(485,76167972019532010070442038),(488,140201759989950),(489,15053020595190753755202),(491,923326993851793540),(493,2398355985748044693552),(494,932334193106534532),(496,1787976336301154310),(497,986377388634980484),(498,4612235493320216248368),(499,119860593524899),(501,292183168932591710165287714847),(503,972895727079120967),(504,59152998834415690269835019083449745444),(509,139101979844796),(515,180326282944580),(517,8302030241950336450612),(519,227057674674255),(521,995365343147515989),(522,7121289991448763318417),(524,1013430876934627488),(527,3615868112362147184660),(534,15053020599039849799746),(544,292768064666509362),(555,1148538315999994054),(560,186923151433748),(564,1842030525603495980),(575,1540282755446259734),(578,106115020243097),(579,11437373174605322534943),(581,14966907031),(601,126941712488478997090025498),(606,14496997529),(607,628950013739449272675765764249),(608,14295695513),(642,12986944721041146249247),(647,115465033918161135642271766),(651,9334867741350541312030),(670,1013430876934635673),(673,3984857043629741932592),(679,631425892231451408153907216558),(689,292768064666525749),(699,972895729025867926),(703,7121289990349184557209),(704,486442641530699796),(705,1531292600568078421),(706,14093884494345342033979),(707,2150098843603716468584701136879620),(708,1010265462141159845005571407904),(714,114860497212373625362620493),(715,140204712624300),(720,1648386740299874350),(723,9408965499558397722799),(730,4685968444013859553328),(736,9408812373322977894598),(744,130568490055422470280331314),(765,14020088509751603454037),(766,14020088509751603200059),(769,4549523542421438387291939859421415982835884085),(774,1148555905367113890),(776,202317522280496),(795,1720444884026638398),(796,38387453479834795660148768),(797,4259926916113732481058193531796040304807936031),(804,1751936540138848260),(805,1873533183140954144),(806,981897982156128310),(807,1787965337157812228),(808,972895731106570390),(809,1823994134176776196),(810,3318039),(811,107606942254149055151636500),(812,1878060424416108612),(813,55617340025844523399823508),(814,16980336821),(815,68725651447844),(816,1715930835213123604),(817,292182262238226997544139243542),(818,195720318058549),(822,3481873),(825,9371635122109512581172),(826,3350807),(828,14093884489946423287870),(829,3383583),(830,14429888665),(831,3547423),(834,3318049),(835,3350817),(837,1720444882952634419),(841,194067023822856),(842,1139529467410686105),(844,3547433),(845,1769972931565568044),(846,14352044320389790793794),(847,1783483730447679532),(848,14499618272979467206722),(849,1819512527466643500),(850,126039851873280177113546820),(851,12876304794493026664514),(853,270246217769156616),(856,869295894025199761),(857,2548009),(859,3137847),(862,3547447),(863,14942340130748496445506),(864,12064553466461813907462),(865,13691822245),(866,47834460495892),(868,1328620168083259436),(874,3547457),(875,140204511576263),(877,3252551),(878,1873550777609060432),(881,93696437024588977114882070),(882,3481929),(883,3514697),(885,126035018231867610875183154),(886,14905541226988472623148),(887,14610298737421724516418),(888,954843394345042004),(889,864771401797632064),(890,1134987379439861884),(891,1143994578694602878),(893,3514711),(894,37783433354950489835978772),(896,3514709),(898,122060220833942),(900,3449175),(902,1148557006153949346),(904,963850593599782998),(905,1008926177124515936),(906,262470492037476332790507159556),(907,23891435597),(908,819735405523927094),(913,3514721),(914,83572682702980),(917,103366442524819),(918,3449189),(919,3481957),(924,1008886589873487968),(930,3481969),(931,810728206269186100),(934,9408852908468805836959),(935,855785096552480918),(936,292766964685094950),(937,38387896309796549140422687),(938,4280131067742616461394),(939,9408978994412817498265),(940,140204712763580),(941,229252738285621),(943,68723839246368),(944,828761849185075337),(947,68725651447890),(949,3137893),(950,1148557007630229663),(958,65289853518022463259353236),(959,8389099573),(963,119860593524888),(964,684616420914888756),(968,3210102794234831749127),(972,14021128846213328175164),(977,314466089639706037113791438870),(978,208915598884924),(983,103374594995273491332653087),(986,15906472113),(987,711649014467035166),(991,9335065929974743187652),(992,968358042658701342),(997,119989097627488584571437060),(1000,9371810781190369296534),(1002,1148524020201087151),(1003,180326417088529),(1004,123314344747336099095494722),(1006,9408852906269245431953),(1007,12654997893409333985302),(1009,14942159967519330418692),(1010,16980287669),(1012,1139531664621568148),(1014,563017029805318226),(1016,572025878327517269),(1018,1148541615004549255),(1019,35062243352584862296473608),(1021,4280059004100794777608),(1026,1139548160584810669),(1031,7969952812678377578646),(1035,7859141737249454194841),(1036,139104999932108),(1041,15385431335370928914517),(1043,1387172460461703188),(1044,1139531666501050516),(1049,1603345244723240996),(1053,1139534415280119956),(1055,77075810226508334890238102),(1057,202318528651281),(1058,139102986657996),(1059,9371954918370355814558),(1060,77078356052838589796892830),(1062,983027758704023976657954193412),(1063,13171506745067535220806),(1064,122407650373614628820762655),(1068,1441205211435089937),(1073,119989023840511190087385094),(1077,262463237744553758135337140228),(1081,262470492037476332793191841829),(1083,1139531664957309109),(1085,14295769241),(1086,1148524020133961878),(1087,14093884498194169839678),(1088,14093884498192558907423),(1089,12618104422856248696854),(1090,77078355922233101225754797),(1091,1148524020670759074),(1092,1720444882952806462),(1093,3416421),(1094,175926223028284),(1095,3383639),(1096,3383607),(1097,14093884498192760234015),(1098,3416445),(1099,13023964333070359429180),(1100,309521886338974382107604516944),(1101,140203706269907),(1102,66498963579883553704525964),(1103,13023973324872827199510),(1104,1540282755446104086),(1105,314472436758544967143413702678),(1106,11437373172956055117855),(1107,140204713017564),(1108,12544308438262644121620),(1109,3383679),(1110,3137917),(1111,7822108621017824526366),(1112,1585320401456848913),(1113,12617964806318856790047),(1114,572004987136565279),(1115,3121521),(1116,37783433390989184003178576),(1117,8707854093673433104436),(1118,68010047175512486482985096),(1119,140204712886460),(1120,6789217068525815013509),(1121,12950091770787864870978),(1122,65894058146388948185825332),(1123,93701159728911094555271221),(1124,1400672816735158352),(1125,6752319063033396625460),(1126,2548021),(1127,9408668240539762811030),(1128,869299194304921649),(1129,9297726534876007923742),(1130,3416405),(1131,140204712779966),(1132,4685909894469455069254),(1133,869298094323679380),(1134,2892097),(1135,1445708813008764960),(1136,2576106208444092040377174826680351),(1137,1391648023146627120),(1138,3449173),(1139,1013428127752511641),(1140,14497013941),(1141,1873550777474744352),(1142,140204713017532),(1143,14093884496543291547703),(1144,139102985756733),(1145,19647332212727234408218646),(1146,7121271958906030162056),(1147,262470492037476332793191841836),(1148,63475768793111411696942294611937640542),(1149,959370087072440467),(1150,9261134820897629528224),(1151,486432743778287624),(1152,139104999932085),(1154,1441256888481480736),(1155,7969709596305985273992),(1156,84122639433780),(1157,202326179414096),(1158,436900845264027665),(1159,105015844151461),(1160,3416373),(1161,287227781813447336650000859156),(1162,572010485164728405),(1163,35062464713513746005524500),(1164,1139511873076895892),(1166,684616420915150900),(1167,292766964684947476),(1168,25692699239112873404039188),(1169,22012264465),(1170,88520954478622),(1171,1585320400853245984),(1172,1139528917520588948),(1173,8302007728899599098006),(1174,14093884494344268505150),(1175,28412966877252667945951263),(1176,9408852906269245431961),(1177,4686036009554215944240),(1178,139104999973045),(1179,945889557857612051978509598742),(1180,689133764974657566),(1181,101166009729078),(1182,1139516820946288793),(1184,15100993689),(1185,116560648372276),(1186,12415582260),(1187,11437553318590417354790),(1188,77077212224097230953644191),(1189,1914093620555431972),(1190,2398355979149968146440),(1191,711652310518341665),(1192,972894631594852445),(1193,3137879),(1194,11806488217657465503775),(1195,3449161),(1196,3579091732649654616072),(1197,140204713033950),(1198,38387896201690914952200230),(1199,231452566929416),(1200,10201726985),(1201,269902968419197937926159876102),(1202,1139514621721690274),(1203,3449129),(1204,115461676930526082587607102),(1205,486432743442661412),(1206,162731277991944),(1207,309521886338974382107604418637),(1208,11363716799950899028004),(1209,114861087508183985141809188),(1210,100617461989524),(1211,180326417072145),(1212,56494339996462971996124668918069895174),(1213,11437512784544503603238),(1214,11437553318590417379366),(1215,139100905914530),(1216,7969822189595405746312),(1217,226503757905952),(1218,162731278073894),(1219,9408708773486836179104),(1220,959382182505652377),(1221,626461136084909589234153734276),(1222,9372080983420290474079),(1223,38388006895662307465281567),(1224,1148536666665402575),(1225,29319919527907518889558048),(1226,12617996332616766767159),(1227,139103053660312),(1228,287221736446443471758726266900),(1229,193520556802080),(1230,309521886338924840862301519904),(1231,1603345245595672612),(1232,1139534413400637588),(1233,2695465),(1234,436887651124297736),(1235,1130524467044843668),(1236,1585320401457127441),(1237,186923151433810),(1238,67706598221985866740383840),(1239,972895727079120979),(1240,58337718299419912026103985),(1241,180326417088520),(1242,3547445),(1244,9371914347487110922366),(1245,194071184932912),(1246,194071050715184),(1247,3984933619668022067232),(1248,180325611864134),(1250,534855083523314630902685024391),(1251,1148538865957093535),(1252,4280131067741811032132),(1253,2924841),(1254,103366375415941),(1255,968391031027835033),(1256,35062427820025598586290184),(1257,8117414157133011886213),(1258,103366375415972),(1259,139100503318681),(1260,14564368470),(1261,14020088509751603241019),(1262,3481897),(1264,11437373174605322436639),(1265,140204713033918),(1266,12618144956902162473030),(1267,8117414157133750108307),(1268,7674638256168252850185),(1269,29319919505397767626555414),(1270,1445708812874547232),(1271,226505100230726),(1272,62870046267194771252543621),(1273,170978420629542),(1274,1139529467275935891),(1275,7969822190145161576469),(1276,1648386740299874343),(1277,1711436586065756252),(1279,950360688592978068),(1280,3457018430670170445522812942214049404515909668),(1281,936832844864536709),(1282,4686022498755199877167),(1283,972895731307806868),(1284,4685968442363652587568),(1285,14093884498192089227295),(1286,855784546461016217),(1287,58337607600940520094040209),(1288,15237542077474378661910),(1289,1855551774141358133),(1290,67103352927916547201744948),(1291,64684320575458385245487256),(1292,58337681387915715420618897),(1293,77076142290422957662797969),(1294,15101255864),(1295,15101239480),(1296,1144019871287582878),(1297,77077359820568918949675170),(1298,8818412966427202158736),(1299,572025877857533988),(1300,8302007728900404797638),(1301,1013430327178879174),(1302,869298644079460476),(1303,106115557081250),(1304,1148555359033999519),(1305,186922681647124),(1306,7248314385),(1307,38388006850631808615448607),(1308,226506777952304),(1309,65288783476258500376731781),(1310,7121271975400449523872),(1312,14497013913),(1313,1531287650819547156),(1314,8302007728900270194847),(1315,1013430327178879136),(1316,124255954919495),(1317,124252263604263),(1318,9408965483613935558834),(1319,9372081014208897974367),(1320,58337533813964226061156497),(1321,65289927304998759641268374),(1322,15100977305),(1323,15101001881),(1324,7969822190145161576581),(1325,1139511872942538905),(1326,14295687321),(1327,869299743725289634),(1328,846777897163571333),(1329,3615976216347537866788),(1330,855785096552530095),(1331,32038674285319895036256262),(1332,9408708773487305965734),(1333,12819161239),(1334,9408708772937214402710),(1336,7969952822025031950489),(1337,37783433390988083417710640),(1339,14497095861),(1340,65288783476248604302254213),(1341,38388006981259840262373424),(1342,9408852906269715513494),(1344,828762948696719495),(1345,14093884496542821785631),(1346,7859141737249454104708),(1347,828762948898250902),(1348,9408852906269715611798),(1349,963870386419851397),(1350,35061985084650433605173256),(1351,176478864810032),(1352,1657408235420614736),(1353,628931575185540759222739976340),(1354,10201727025),(1355,9408911438768468492450),(1356,138548129792049),(1357,116557896908849),(1358,1144031963700273247),(1359,828762948696924319),(1360,100617461858341),(1361,10201727057),(1362,563003284097826848),(1363,1139548157296124077),(1364,115465033918165533218758687),(1365,7969952822021810364549),(1366,140204511314087),(1367,105562780467249),(1368,1148548761762971814),(1369,8117414170329366134932),(1370,9297978755151536250903),(1371,195719646969909),(1372,1878069771338743844),(1373,262468981064678267941168398340),(1374,180326417072136),(1375,126037453499358649667723332),(1377,968382781602914387),(1378,14430150840),(1379,140204712902846),(1380,15906152580),(1381,1139531664621764789),(1382,14093884494344469831742),(1383,130568674428267821642678304),(1384,175926223011872),(1385,24696938544),(1386,26296571794562482562048004),(1387,11437512798288868728851),(1388,7121271975400583717014),(1389,2150175606465360032561456377667590),(1390,12544308441011691626564),(1391,1148557007630352543),(1392,202315508604967),(1393,981897982156210240),(1394,34897276695313299220736059383628371407701358788652),(1395,11437512780695877107719),(1396,1144034165945630846),(1397,1139534415213011140),(1398,1878170376652365844),(1399,106113676853264),(1400,544759511306622051278283489413),(1401,38385793119740276307787798),(1402,208915733127228),(1403,869298093987987519),(1404,8117526774614171492512),(1405,1715907196317302832),(1406,1603345246266236933),(1407,117110941868213),(1408,195720855248932),(1409,13578452024990328553550),(1410,114861087508183985142071364),(1411,1477228511902687300),(1412,1720444884563615838),(1413,4605276766547232621471992846694181155251929132),(1414,484581366492117963356714798398534962233388),(1415,1477234009393643528),(1416,1477234009930588228),(1417,990910129817288885),(1418,7748501970111999375172974651818078),(1419,93094114090244638316601364),(1420,162730942308357),(1421,67798375979971741657494453086925111358),(1422,15238141078217467609150),(1423,972894631594459268),(1425,103366375415980),(1426,119860593524933),(1427,8043753310768959438996),(1428,122408425186410819356295234),(1429,119688342092277903713206338),(1430,14093884482799195054142),(1431,14093884496544365264951),(1432,120960709206164),(1433,15385733114479583600708),(1434,123159329734855),(1435,1130504673687797908),(1436,972895731106103431),(1437,972895731106177159),(1438,1878069770600489028),(1439,314474553190480614179082043472),(1440,1878064823536468036),(1441,11843341154166113714198),(1442,14020088509751603462235),(1443,15237582613718174720022),(1444,68725986992181),(1445,14093884498194169970782),(1446,68725986992164),(1447,7859141737249454276770),(1448,12987985061900917964832),(1449,195721459155021),(1451,15906414724),(1454,14429913241),(1455,139104999809212),(1456,233653603532848),(1457,292183169190877664491052728342),(1458,950360688727081095),(1459,551278538381069840603236832342015021039654),(1460,162731278073864),(1461,1657384043010195473),(1462,486442092244508689),(1464,4058720595962860273696),(1466,14497095863),(1467,828761849185075332),(1468,1585336894333091927),(1469,9408708775686396182687),(1470,9408979019151762096290),(1471,12986944724889504325663),(1472,103367511432038389123571731),(1474,100067236438167),(1475,6789122479188201316485),(1476,14093884498192559169598),(1477,828762948696793223),(1478,9408839382824369012895),(1479,1148522920622260288),(1480,1139540463198052540),(1482,57128128270896396512624776),(1483,8228238736213790589068),(1484,140204511707199),(1485,846776247694598292),(1486,217710416314417),(1487,990910679707459717),(1488,8389140533),(1489,990910679573217413),(1490,14429986969),(1491,9335065929974877429893),(1492,65288783476248604302155827),(1493,544758000333941088814342766726),(1494,1603345245595476013),(1495,103670074941846170930438166),(1496,828761849185206425),(1497,1013431976714764441),(1498,180874226663477),(1499,9335065929974743171232),(1500,1148548761964372158),(1501,1652879341253935148),(1502,557140121031335525053537443990),(1503,139104060408001),(1504,1148542163686572198),(1505,1328598175166021636),(1506,119688268305299409180672066),(1507,15101075609),(1508,1139532214645293120),(1509,139104999973052),(1511,140204712517791),(1512,972895731106570399),(1513,1139516821349007520),(1514,139102651064468),(1515,228701640097800),(1516,96716463916146133651742743),(1517,140204712902831),(1518,846776247694598277),(1519,9297875169613139968124),(1520,202317387923521),(1521,1008927269253021748),(1522,1135026966690889852),(1523,981897982156111924),(1524,767590530917881425898661912607),(1525,9408699767386824523935),(1526,14905446628856040955950),(1527,12618104419007622209543),(1528,76473782453557432929124497),(1529,88520953937936),(1530,1603350194605817892),(1531,1148557004878577760),(1532,1008890439170834528),(1534,25691666153878105062809606),(1535,1139532215585603648),(1536,99516004081798),(1537,9408848406517640323168),(1538,7084265880767993774144),(1539,4685968450060703891535),(1540,14093884496544902135855),(1541,1022421581367271590),(1542,8302039248048468779060),(1543,7121271971552024608921),(1544,1657394489108996143),(1545,93089686470811944692752404),(1546,1013411081497002132),(1547,202868284932156),(1548,9408979012007419445407),(1549,314472436869225431585872338966),(1550,1544794051990691908),(1551,67101913924231918769062030),(1552,572025878663061589),(1553,6789217066326187851929),(1554,3023169),(1555,76471347307680071313670212),(1556,54407528636407517608443956),(1557,86443915016481287933517846),(1558,1661864000788758560),(1560,572010484829118532),(1561,1139534415682797727),(1562,140204712902863),(1563,9335065932723052249140),(1565,2150158273491163044394182490865668),(1566,9371662145907978174590),(1567,228704123486278),(1569,2576140874392338474293128824471596),(1570,2535563671855448907461402672087084),(1572,14093884494344604074046),(1573,1013431975908999321),(1574,1139548159443583138),(1575,9335043398231032996002),(1578,107603732844931156522999829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1510869,get4 s1510869 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1510869 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ef2481c34903cd 0x139c571491b8a4e 0x1a2c13e493f89ae 0xd5e1ab8bea8d17) (w 0x1c0458883c712f1 0x25e61d084470dce 0x14e40b2815d028d 0x2df20aec9e312b6)) (q (w 0x8ac12a41658b4a 0x1d3a4dbc08f0112 0x1dac580435386a6 0x2c2c365476b9612) (w 0x1044aa833105de 0x472020c4ff0bda 0x25ea4e1c2c501ca 0xc9c0e582850d66))) (q (q (w 0x1b345ec88828d67 0x1d443548911111e 0x9cc3298bed04f2 0x6ec12585eb088e) (w 0x277e2f886b304b6 0x73419086910509 0x13e4301808301ae 0x111c2f889df09fa)) (q (w 0x3fc05180a50c1e 0x1c2a190c0590496 0x10b4240859b16c2 0x111c0418bfd0fb2) (w 0x131427f85ed01fe 0x1a44383803a8c07 0x1a64384803a93fb 0x310a01dc7770ee2)))) (q (q (q (w 0x171401d86310b3a 0x1d6c2b682ef05d2 0x10430189fd1116 0x111c22e84cb098a) (w 0x6ec3b589df0496 0x3fc27f85eb0bda 0xdb201dc0a50146 0xe9c020c75b0d9a)) (q (w 0x20c32983d317da 0xe9e07f80a3014a 0x35c0e689f30dc5 0x17b419586b3074e) (w 0x2041b943a78496 0x89436581e100e2 0x25f435c889113ba 0x2fb4335859d0396))) (q (q (w 0xcac12586530c9e 0xca451887b880e3 0x2f0c0e74081863e 0xa140f58ae100ae) (w 0xc844bc86970e92 0x28c05288750376 0x164125843501fe 0x15145698ada83c3)) (q (w 0x1c743a083c71622 0x9fc173875b0dc2 0x10d407f84470742 0x25fa112c0590496) (w 0xfc4f14321979e 0xfe2c5859911da 0x896362822503c1 0x26aa0f0c1e10d89))))) (q (q (q (q (w 0x1b5446a83730a82 0xc7c03c874b0e82 0x7844ad8ac70b32 0x92c21a84f7088e) (w 0x189a0f0c22500b2 0xfdc40c42258642 0x1b8449187948643 0xb9c574875b087e)) (q (w 0x15743f483a10c0e 0x13ac0c98419097e 0x1b1405087b30952 0x11760f0847910de) (w 0x2df43e3831f17d1 0x16945e786b513c6 0xb9c4bf831b0eb6 0x111c3f783a104fe))) (q (q (w 0x1e6c0b28bf684ff 0x12a429e44bf9282 0x14f409b879e8a7b 0x206418d83f7097e) (w 0x9fc2758bcb0c46 0x11740f0860500b2 0x7861908622826f 0xbe213fc1d10571)) (q (w 0xae607f87ab0f5a 0x12ca01dc03b1229 0xf4c33b81230a12 0x2a0c041864f05d2) (w 0x26d445589fd04f2 0x163c2e685c5080a 0x1c0c37c88d511ca 0x26ac1038a630e26)))) (q (q (q (w 0x111c26184f309be 0x28c05285ed0bd6 0xe840dd886901fe 0x2c6a091c0590076) (w 0x2ff42c8858f0646 0x220c33280830c9e 0x22ac39789fd08fa 0x1be437f88d5111e)) (q (w 0xe840dd85ed088e 0x28c07f80a513be 0x10ac20789ee840f 0xb9c62a42f98766) (w 0x452190c88b0eb6 0x1543c780cb031e 0x1c1c0f589231106 0x26ac19086910dc2))) (q (q (w 0x277c40f82c5040e 0x29405085ed088e 0x21a412580ff0146 0x16401d83a10376) (w 0x12ce072835288bb 0x1fa440f831b058a 0x14243e38925074e 0x48c17c845d0a26)) (q (w 0x28401d87ef10d2 0x4dc36282b900b2 0x1a3457081ce8077 0x7ac23e86530786) (w 0x1c1c3a089fd050a 0x81c4d583210d22 0x2942f6844713be 0x16412580ff0146)))))) (q (q (q (q (q (w 0x16c2091c3a10376 0x1b343a0836d0c5e 0x1fa421382e70eb6 0x144c3cb81810ab2) (w 0x2841d0812309ee 0x13ac02c824b0f5a 0x81e01d86c5026e 0x17ac0dd876b0245)) (q (w 0x64c2ab84f70bda 0x4dc10384a909d6 0x28e201dc03b0d8a 0x48e215840f0b36) (w 0x2f8209bc23f17d9 0x1b543a28079007e 0xfe12587030dfe 0xfc103c5e71485))) (q (q (w 0x8fe4098059086a 0x24c44ad841b186d 0xae625485291832 0x142c2c085110355) (w 0x220c2e682610396 0x1ee406a848713c2 0x6744a285f10572 0x248c3ce878114ae)) (q (w 0x1bfc35e888f0dca 0xe8410387030df2 0x200c4068059088e 0xec11f880b1026) (w 0x25fc2d2815c847f 0x20641ea83d90806 0x26ac26188bb0c4e 0x1f4c3078479007e)))) (q (q (q (w 0x10d429f88130c0a 0x233a0aec44700b2 0xd7407289e30aea 0xae60c382b885f3) (w 0x198c38385cd0d49 0x17c41d084471106 0x168c61b82148643 0x13dc4ad8ac717b6)) (q (w 0xae43dc80d50642 0x1e7452b89450102 0x202c30287d300b2 0x204c11f80a102ba) (w 0x1bb457240818076 0x18445f0859d0b22 0x1afc45587450e3a 0x131437c86ff11aa))) (q (q (w 0x203448a82070996 0x92c09185ed1006 0x57602c843509fe 0x1f4c3ff89450965) (w 0x23745bf423f8f3a 0x2c2c36f42b992aa 0x80c02a86ed157a 0x251411f80e5022a)) (q (w 0x17b4401880d0ffe 0x2af211fc79d09fe 0x8458c83219346 0x8fc60d8ad50043) (w 0x132c26286bf02f6 0x203422383a1122a 0x28409185ed1006 0x10d415c87b90f3a))))) (q (q (q (q (w 0x57602c815d0496 0x155c2ad843d186d 0xdb41738163181a 0x1ffc45a832b0f72) (w 0x1e742548941033a 0x1b5437289230f02 0xe8410387030dfe 0x57440580590496)) (q (w 0x1a6458c423f8076 0xe841e786e901b2 0x312c2738c0c874f 0x11760c384a90aba) (w 0x35c08b8055074d 0x30ca259c0a10196 0x109c25988a309ee 0xcac3dc818708ba))) (q (q (w 0x12a44a087ff116a 0x92c2f688030f3a 0x8fc0ae880b00b2 0xc8a01dc0810076) (w 0xbbc01e832d0256 0xdd41b9828503d6 0x6ec12586d50d32 0x4ae46f83748103)) (q (w 0x9da0aec0b713a5 0x12ec097423f91c6 0xcac471827a8647 0x35c3c844b384b6) (w 0xe2e05d838a8977 0x2b5a25fc497174d 0x17bc371450b8be2 0x180e1c88aba8a23)))) (q (q (q (w 0x29a1bcc3791361 0x17a40e040a781fe 0x36607f80d88383 0x160a1d4c5e70751) (w 0x6c450b45838bce 0x198e2f08bf48c63 0x2fba335c5e113f5 0x141c45846778be2)) (q (w 0x196e146865a8d2f 0x1fea352c1730f45 0x17b455446c58bce 0x7de29181f68dc7) (w 0x2a4a0d5c57b0355 0x17a458b4791851a 0x1fee2f389168f47 0x9ca46ec5d71629))) (q (q (w 0x15ec4b142738be2 0x238e1c78b1a8af7 0xfc2451c5ed1145 0xc6439543f19602) (w 0x2eac0058ac8922f 0xa2c2eb86290bba 0xc64063829109e2 0xde615d83788c53)) (q (w 0x306a0fbc49f03ed 0x17c41f549638bda 0x238e58488e287d7 0x296c47682130b2d) (w 0xb2c61349798632 0x25f622383a10f66 0x24742308435007d 0x16430789010986))))))) (q (q (q (q (q (q (w 0x25e2230c60504e2 0xec4be84610596 0x1e1c4b2875888c3 0xad40798a20923b) (w 0x2c8c60081d5034e 0x18b41b383191232 0x3ce4eb8265057e 0x69e18c84eb1595)) (q (w 0x1624bcc9bd0a91 0x104c55940f381e6 0x207c18c85170172 0x207c21a824b0572) (w 0x251402c80f30f3e 0x25140d340f384e2 0xd8a079c0f304e2 0x2744209c7d900b6))) (q (q (w 0x3441d085e7122a 0x258c125812301ae 0x3fc22387ad0f56 0x71410986248a2f) (w 0x32c5f981150056 0xcac27f8963121a 0x1a6450041c580b2 0x249451987030d7a)) (q (w 0x9642eb824b038a 0x2e452d8b9b036a 0xcac2f684470632 0x16428b82cb116a) (w 0x6ac2c041c581e6 0x10c402d87148a2f 0x179c1d089c1151a 0x160651986ff0dca)))) (q (q (q (w 0xea43fd81cb10d5 0x17242e28601128e 0x173413085168e2b 0x14242c0847b053e) (w 0x1c5431988ef0b3a 0x22ac397850b0cee 0x1be437f86bd111e 0x48c1d08a330e06)) (q (w 0x17b422387ad0496 0x16452a832b01fe 0xec23081c501e6 0x18943da838881e7) (w 0x118619d88a4838b 0x11a223dcbbb0b41 0x24443454509864e 0x20436687770a2f))) (q (q (w 0x6ec198824b06e6 0x145e45585168b03 0x1a3a345c6cb0d9a 0x145e0dd86910a2e) (w 0x1c5605082bf1231 0x92c1d3805b014d 0x258c04980d7086a 0x9c402c87b30f3e)) (q (w 0xec3d587150006 0x1f8c5f643a781e6 0xea38ac6b3050a 0x53a088c3a70222) (w 0xfc4d543a787fe 0x111c48084c3086a 0x44401d80590c0a 0xc161828266807f))))) (q (q (q (q (w 0x2162190c32103d5 0xffe0ba843b13da 0x169e29b835f0b4d 0x35445082a306e5) (w 0xfac28081730652 0x1ed6030811687d7 0x7c40fa854f11ad 0x19743ac85970e26)) (q (w 0xfc3f782310632 0x1641b381110076 0xc6432e814c807f 0x3cc05084eb126a) (w 0xd8201dc03b007e 0x31242b6403f85b2 0x1a44347888b1156 0x3ce60f816880b3))) (q (q (w 0x512088c1ab0ad1 0x6c462414d824e 0x14420b4c51b0fea 0x155a16cc70f0d7a) (w 0x24622a7c4d70a3a 0x38c614465d9802 0x244444582888fc7 0x244457642898376)) (q (w 0xda617383688feb 0x1a4428b89111825 0x1a2c1b9486b83d6 0xf601e81ce8d17) (w 0x2b3c13e85a9067d 0x1a6448887f51156 0x6ec2f486910d1e 0xa1401e81ea867f)))) (q (q (q (w 0x1a6c3638689067e 0xbbc345832f03de 0x17a448f858105d2 0xf20f7c24b0376) (w 0x7ba19fc69b0d12 0x22fc3d941ef89fe 0x247c17384f103de 0x7be01d87a70f5a)) (q (w 0x8963d986050449 0x145c2ce8a670509 0xba4177836b0b6a 0x1b2228bc24b0bd2) (w 0xa145f0803d0b22 0xc9419789dd0e8a 0x145c13b823f0d5a 0x10d412581bb00ae))) (q (q (w 0x6ec2f484ff10d6 0x253c27882250496 0x1e9c3d6879b03de 0x88419f403d8076) (w 0xdcc0f7c2e905de 0x1e1a112c24b123e 0x157420c8295108a 0xa140f5822502da)) (q (w 0x138c14486cd0d22 0x92c01e87ab0946 0x1e743d687a70376 0x26ec2a4403d8076) (w 0x8fe05989f4844b 0x1eca197c2c3143d 0x23b431280cb11ba 0x162c17385c31142)))))) (q (q (q (q (q (w 0x223c455827704fa 0x1c7438d89b50fea 0x6ec2f485490e4e 0x13fc02387b284ef) (w 0xd245e9433f89ee 0xc4c507451782da 0x145c3cb81710ef2 0x2efa28bc79b02da)) (q (w 0x1c3445f458189e2 0xcfc28b82768b87 0xb0c50f87ab086a 0x1e743cf87a70f42) (w 0x11da01ec03d0076 0x201445340338066 0x6bc15a42778c0a 0x13b43c3433f8362))) (q (q (w 0xdca345c4db0d13 0x4de376836f026e 0x53a1a9c33f06a5 0xe22363c067018a) (w 0x15e2364c383189e 0x91c3764805882e 0x1bba123c36f06ea 0x1204426844d0e2e)) (q (w 0x223c27f840f06eb 0x18c648186308e2f 0x4dc12381ed17d9 0xc7c6058578826f) (w 0x143c44483b10b32 0x223c455848108fe 0x91e05989e683db 0x2f9a287c5e9104d)))) (q (q (q (w 0x143a413c419052a 0x235c345486b936a 0x1e1a450c8c70b86 0x153c20c855d052a) (w 0x138c29f8797031a 0x170c35a87b308c2 0x128c27182cf0512 0x1e6c3ce8293143e)) (q (w 0x1dda0c6c03b0f4e 0xd8c471428990d6 0x223c1cf83a508fa 0x6ec13e86a9083e) (w 0x142c2db85c504e6 0xc2f886351112 0x118627f825b0526 0x1c5c2e583a5083d))) (q (q (w 0x1aa444784ff0902 0x193a38bc6ad0e5e 0x26144b68b9d00b6 0x1c5c06b80d10532) (w 0x96c14980030be2 0x6ec19a86ad13ba 0x118412d850f0f5a 0x96c28786a91122)) (q (w 0x1e7401e818d0f56 0xf43ce825b0512 0x168c34582148533 0x2b1c4ad879706be) (w 0x1e9c3cd84f70a02 0x31321afc6050076 0x1a2e5e7846189e2 0x1aa444884870f2e))))) (q (q (q (q (w 0x181401d87a70f36 0x1c5c2f4827a8e2f 0x1e7412d87a106d2 0x1ecc01d87a70c0a) (w 0x1c7213dc03d0532 0x162c21a85450fea 0x170c38684c30c4a 0x1ecc302835f04f6)) (q (w 0x1e6c0c687ab0532 0x20a201ec03d0f3a 0xe6423a418d89e2 0x5c0088b250036) (w 0xe7c61d427b87ce 0x269a14cc3cf079a 0x49c3784369875a 0x49e0a4814f00ce))) (q (q (w 0x7aa23ac4a31075 0x259c5b4427584ea 0x1a3c5b447178d9e 0x21ae2f689369053) (w 0xcac2888baf0d6e 0x277438a46b789fe 0x2fc40368368917f 0xda6278814f0d8e)) (q (w 0x1182345c6050d15 0x1814278827702ca 0x1b5434c827482cb 0xc4c0bf87e884eb) (w 0xf541ec8538918b 0x22229cc8491032 0x25a246ec031005a 0x19bc05449018762)))) (q (q (q (w 0x2132054c0ff0c92 0x2e02324c64f01a6 0x5f4094466f889e 0x11fc02289a48253) (w 0x12021dac3b500ae 0x260548009089e 0x22010c0250041 0x13fc2f6888f076a)) (q (w 0x92c01084350572 0x15c12f86528013 0xdb40f582790dda 0xb9c2f481bb0b22) (w 0x2f843bc816d06d2 0x1c6c39f89a90a92 0x24365868f0d52 0x3fc050824b0042))) (q (q (w 0x13fc01d87a70f5a 0x6545484009886a 0xc4c2c088f90b16 0x1c84455874509e2) (w 0xb0c28b85490e36 0x13fc2f680090f42 0x1e9c23a87ab086a 0x1e7414980a10076)) (q (w 0x2a2004c03d0f66 0x1adc01080d70126 0xc4c3f440258496 0x1e5c27888c484bf) (w 0x1e8444788ab0dc6 0x1e9c23a87ab004a 0x97a15cc03b0142 0x2de42a484c302da)))))))) (q (q (q (q (q (q (q (w 0x943d082b90e36 0x1eac21a87b309fe 0x28401d87a708ea 0x1e7401e80090f3e) (w 0xce40e5897a8013 0x1e9c3cd88a0804b 0x92c095425f8076 0x1e6c0b2412b886a)) (q (w 0x11840fc853882cb 0xd9c30284f10d16 0x11d40b2879b08f2 0x1e9c004803d0142) (w 0x130c46441658076 0x5943d085c304be 0xd7c3cd879d086a 0xf405084750f56))) (q (q (w 0x2601d87a70012 0x9ec4f884250aa9 0x11dc1d580310116 0xf6252847108a6) (w 0x2b9a0b2c0570ca5 0x297c3a7425f81ae 0xce61d687be8573 0x58c2758419045d)) (q (w 0x96c1bd435f85ce 0xed6173837a86d3 0x113e3d982cd106d 0x118616682cb1001) (w 0x1eba29cc45308dd 0xd822aac891111e 0x11ba1b0c1f103ea 0x170e3118ba316ae)))) (q (q (q (w 0x15b2345c39d0cc9 0xce2371c1bd074a 0x1c4a19cc4e31746 0x175419c474f91ae) (w 0xdf61be855c8f5f 0xfea450c62703c2 0xce4237829506fa 0xce627188a10baa)) (q (w 0x189c5ab85d50f7d 0xa1c064837d9722 0x92c4b081ea87f7 0x78414a87ae8f7f) (w 0x149461a47af89c6 0x231627b847e9143 0x35418b816710d5 0xe4423e41678676))) (q (q (w 0x8e457b4317871e 0x21340678648871f 0x2be4108814e8723 0x134e35384d28423) (w 0x2af2324c05f0229 0xdd2353c05b074a 0x3443e543758766 0x1afc5f6823a8f97)) (q (w 0x191429487968477 0x232622989c690d7 0x2d1a339c6730f65 0x11fa47cc51301aa) (w 0x1664504437586ea 0x1c602d80709207 0x152248ac05d17ad 0x1902349c05d0d26))))) (q (q (q (q (w 0x1c9c2cc86d5120a 0x24162808b7f044a 0x5cc5bf80810e4d 0x143c37180a88103) (w 0x17242e289b51116 0x1c9c38e80d3019e 0x17a45bf86a50ea6 0x92421b8692819f)) (q (w 0x159c0f540d382ea 0x10d41258abd17c2 0x10de3a286e513ba 0x6322b3c7e50011) (w 0x159e2b384a70176 0x18ea349c05b03d5 0x242408f463b925a 0xf1452586108ea7))) (q (q (w 0x1a443708741130a 0x1d6c32547e5886a 0x59e28981668c97 0xcd630083350c69) (w 0x2c92289c3a11679 0x11c404c84dd1322 0x1284520491988e6 0x208443087ad123f)) (q (w 0x24b612585ac9043 0xe8420f85cf0ff5 0xe4c24747fb8376 0x24d624e8b748727) (w 0x161a49bc2c315b1 0x16342d645878396 0x6e41d189128b5b 0x181c1ec88188373)))) (q (q (q (w 0x30945f0491389ae 0x6c40d985de92d3 0x201c01d880892fb 0x269619787e69347) (w 0x269415d820916e9 0xcbc42942098012 0x8261618209143a 0xcbe24685710bbd)) (q (w 0x8244d2c03b0f51 0x1f9a104c941126a 0xec11749358076 0xe5457549a78486) (w 0x8bc00b801b07ce 0x8b21f3c43f0116 0x16dc30f422d8a3e 0x166c31b461b8c36))) (q (q (w 0x1374464461f8a06 0x26a62908ac69193 0x26c60fa81f904ad 0x23da0dfc2f5037d) (w 0x16cc0f183ed040a 0x91412582f6840b 0xe642464205840a 0x262c24842f7872e)) (q (w 0x1fa40b185d5020a 0x13ac0c98bcb0832 0x2e8437a849d05ce 0xcac4d486f687db) (w 0xe84020498b863e 0x2e8437a898b0496 0x1bc41f38bb68083 0x740ce822d0082)))))) (q (q (q (q (q (w 0x244c1f686ab00ba 0x1c645d0824b0dea 0xf92020c49d058a 0x1bc21f2c32b0bf2) (w 0xf9e26184cd1626 0x9c417389090515 0x262e25488e887db 0x83a48fc91f10a5)) (q (w 0xac415a8355020e 0xd5454b49bb84ca 0x7442ba81a9041e 0x1f9c4dd826503aa) (w 0x6a24ddc8e9058a 0x39415a865b03aa 0x299417e465b84ca 0x32c352882b14be))) (q (q (w 0x1f9c1078b9b0566 0x26ec42e891f04ca 0x10d4162865b0f86 0x6a2159c98b10aa) (w 0x23a415981071502 0xe2a083c2c504ca 0x6a616282b503aa 0x213a144c2590511)) (q (w 0x18042bc83f10762 0x22242cc859d0b8a 0x187c33c8635165a 0x5542f684ff0512) (w 0x17a42ed80a11072 0xc7c0d485f50376 0xb141c581d5056e 0x250442a8107100e)))) (q (q (q (w 0x2a6c48185788513 0x2ab2026c05f009a 0x2412159c5d7055a 0x1f0c41581730496) (w 0xacc15b88cf0696 0x21545208155086a 0x175c144885d14ae 0xe2a0d4c2c50352)) (q (w 0x29320d4c1a901d2 0x82c100860d05b6 0xd2c3ea83870706 0xa24040882a8513) (w 0x215c072810b0f86 0x2412040c2930fce 0x181417c87c302e6 0xbe65d0824b10b6))) (q (q (w 0x29b41a582b3056d 0x10d404082f91056 0x2904254815510aa 0x41c40382c510ba) (w 0x454030878a8103 0x1a7a159c16d02e2 0xe4419b863b067a 0x1c6c445888f1156)) (q (w 0x20e415985490e3a 0x10d427f85ed10ae 0x82c1c342b3803e 0xacc3e181850afe) (w 0x80c15b81d50de2 0x23d217cc7e70572 0x1f0c15986f1009a 0xbe418f82ad0692))))) (q (q (q (q (w 0x17a40d485db04da 0x13fc08388070376 0x215421a81550102 0x1f9c15c82030952) (w 0x18c08a404d858a 0xacc5288191055b 0xad449b81d50f86 0x7c40fa8203009a)) (q (w 0x6a416287e70572 0x201c0dd85e90102 0x12a442a8155020e 0x80e34b878a809b) (w 0xd1c0f6871b14a2 0xb143f382af0682 0x12a442a84ff0bda 0x1f0c06581550102))) (q (q (w 0x80a157c04d01ca 0x7b4135871b04a6 0x13fc2f687e70562 0x80c0e88a2e8407) (w 0x1f0c15783870706 0x13406580e50216 0x1f9c254815510aa 0x20ac5ba8081058a)) (q (w 0x25540bd87c2809b 0x1540f589dd0da2 0x1bc20e8c11b0232 0x18418d806b029a) (w 0x1f0c08a835300be 0x34c067878b17e6 0x7440aa85ed09fe 0x2040dd81a9058a)))) (q (q (q (w 0x250442a84350496 0x201c0268ba110b6 0x1a943e140cf820e 0x32c07680e510a6) (w 0x250442a8435019e 0x1bba026c081009a 0x103c240884d089a 0x226438d8593111e)) (q (w 0x10d42fc85ed16f2 0x33e04b80fc8103 0x28f2083c04d0f4d 0x664185838306f2) (w 0x1fec2e58a32829b 0x14c42958be68353 0x6b40d88bb083a3 0xe843ad87e48363))) (q (q (w 0x165c3f387ef05ce 0x18144be84510082 0x7cc1258ba10ff2 0xb2c3a386f30366) (w 0x64007801516ba 0x1c64162893a8407 0x3b400a800f0032 0x5400780190e32)) (q (w 0x6c616581b084d7 0x643798ba10fa6 0x296a157c015001e 0x2d9a0d6c1ad0596) (w 0x28c2e2858f0b0e 0x143c55b856f0042 0xe843f289111116 0xba4010c1590fce))))))) (q (q (q (q (q (q (w 0x1acc1ed82ef17da 0x1fbc2f4824b0376 0x1fcc3f081b3143a 0x96c3fe832b0bde) (w 0x3c00a81ad0e8e 0x1fba159c26b0032 0xbbc5f682e90042 0x6ec35983db0082)) (q (w 0x1fcc3f081b30bd2 0x1d1c12d832b0bde 0x3c125826b035a 0xacc3fe8019002a) (w 0x1bcc10182af0ff2 0x8600a800f0032 0x1fe401d85670de1 0x1fac0d887471742))) (q (q (w 0x64379879b0042 0x1452010c015001e 0x15c30141ad9186 0x80e04c83ac8363) (w 0x5aa157c0a310c5 0x130c335416b8842 0xad661686108567 0x79a17cc3670041)) (q (w 0x79e17c87db0586 0x54007826b0e49 0x1c241ba426b8032 0x17a40dd863b0ee2) (w 0x2de426182c70e8e 0x1b7c38d87290d4e 0x1fac31885ed03da 0xb0c19f80cb04d6)))) (q (q (q (w 0xd243fe87b70a0e 0x1c640f3831f171e 0x54007801903e6 0x1f6c3f987e1035e) (w 0x242c2bc41e785f2 0x10d40d981af03db 0x1d04377858f035f 0x222c22683b10766)) (q (w 0xdd4240847f109a 0x79c2f887f30fc2 0x9ae2b389348367 0x105c4d9842113d1) (w 0x6bc00e83b10782 0x16342d98239049a 0x3c00c826b0ff2 0x1b9423c8435002a))) (q (q (w 0x15240b6870b0e8a 0xcde447871b086a 0x15a44458741035d 0xe942b387f90b1a) (w 0x16e42e586f10762 0x1204441847f0366 0x540078019066e 0x203a0d7c1e70be2)) (q (w 0x1b720d9c2cd094e 0x1f9c0f3c4cd0a26 0x1e6c06584350366 0x1f6c0d7826b0ff2) (w 0x10d40f341af85f2 0x1c445d2879a8367 0x540078019035e 0x1c920d7c2f90fb6))))) (q (q (q (q (w 0x3c17c87db10f6 0x1c920f3c0150032 0x3c38887db174a 0xbe427f80150032) (w 0x77c1e741af835e 0x163437087410b66 0xe8421a8513169a 0x79e0f387e703bf)) (q (w 0x79c3fc83130b2d 0x1f6c0f981af0ffa 0x131c5a241af85f2 0x7ce2e2894a83cf) (w 0x6bc3f784a90e49 0x17d400c8015001e 0x9ae2728476835f 0x3c0d782cd0e49))) (q (q (w 0x155a007c0150032 0x3c010401587ea 0x1e9445b85ac801f 0x4ec1be40198496) (w 0x138c41d87af0aba 0x6be26a85568277 0x123209dc4970275 0x39c49542f9893a)) (q (w 0x1043a34337893e 0xf8c3c38a1d0596 0x10600783d707ba 0xe641cb84a10921) (w 0x5cc3c38939001e 0xf741f180410e26 0x10623c800f07ae 0xe5c17cc52105f1)))) (q (q (q (w 0x1c9219ec00f0732 0xb6c2cb433f8942 0x3ec33e826f03ea 0x12442fa85350552) (w 0xe6c2ef833f091a 0x18140078399072e 0x186426680a88553 0x10c01185bd012a)) (q (w 0xa6c4b8829f1332 0x22442f2871904b6 0x55c36688951222 0xbc41b786cb0cf6) (w 0xdca011c0cb0f6e 0x4840a440439686 0x13d40a980b9031e 0x1c9c17389cf0cfe))) (q (q (w 0x151c4c987b701f6 0x124427b85350196 0x1bd438983e7091a 0x266c289871c8243) (w 0xf9c02084990de2 0x52637a800f072a 0x740a488e90241 0xe5c1ca83e707fe)) (q (w 0xcf438980410732 0xf8c1ee82a90dea 0x8a00ec00f07ae 0x123424884f70a6a) (w 0x48607687248047 0x1d1c19f84910046 0x1041cc8397003a 0xaa437a833d0e26)))))) (q (q (q (q (q (w 0x3c1eb83e307ba 0x12540738724803b 0x8e1cc83970a6a 0xe641cb81210921) (w 0xbda090c33f001e 0x8c3db4149867e 0x3c09087190652 0x13442ca401d803a)) (q (w 0x1c645a389828047 0xe5c24880cb01da 0x7437b80410732 0xf8c1ee83d70f0e) (w 0x10627b833f001e 0x106020800f0291 0xcc449c833f0921 0x7437b87870082))) (q (q (w 0xf5c1ee839707c6 0x7623c800f0732 0x236a020c49908e5 0x1e1a090c26505fa) (w 0xf7400e8ae3174a 0x52600783d707c6 0x118c37e81f30dfd 0xe644c4872482a7)) (q (w 0x75a0abc00f072a 0x72c19941d78bc6 0x1f2c24082a1053e 0x13342f88447178a) (w 0x26520f9c4c909a2 0x7cc150c3b3080e 0x15a40de81b70b9a 0x223c372872f0cc6)))) (q (q (q (w 0x1c0c37c86ff0d7a 0x1e1a0f9c3a10bc6 0xaa6266871314aa 0x1bd42c6844703ae) (w 0x90c0ab86f1134e 0xf8c1eb83dd0292 0xaa422f42db801e 0x17142b487310e02)) (q (w 0x111c2c683a105b6 0x269c37a85e30486 0xf741eb83e30292 0x55e0ab86f1001e) (w 0xaa621a8513187d 0x90c01d8ba10de9 0xf8c1eb83dd0292 0x2f1c3c342db801e))) (q (q (w 0xb6c5718b490e26 0x524121803b0dea 0x3c1f183d707ba 0x1c920a4c1570e8e) (w 0x2ec39242db894e 0x11ca199c1490de2 0xe641ca833305b6 0x52600781490de2)) (q (w 0x28da135c4a504d5 0x16dc3aa42db82de 0x29a2199c5c70b8a 0x99415d887d009e) (w 0xcf619986148577 0xcfe06f80e90e21 0xd06030805f0e21 0xa4404c86c308e5))))) (q (q (q (q (w 0x10f421f8ae886f3 0x222c419845e86fb 0x26221c5c5e711aa 0x2172101c4a70406) (w 0x152a1c8c813027a 0xe443d9439b899e 0xf5e27888788723 0x21e2019c0370065)) (q (w 0x21a1eec5671742 0x94451743e3883a 0xf9e13881c684a3 0x219a1ffc52d05c1) (w 0x11cc228840787ba 0xdc41b80bf094e 0xde3d9887b07ce 0xf9e27e842913d5))) (q (q (w 0xe42020c4510081 0x151201bc85d006e 0x421c8c3c507de 0x28a21f7c4ef09ba) (w 0x12e4097441d8772 0x51c18e814e825f 0xb0616089c4863b 0x9aa226c4dd08e1)) (q (w 0x5bc099426b8176 0xaac2b98a7c8267 0x118e29086430c7e 0xbe42b982ab0c89) (w 0x127423185d51512 0x11ca17cca1d0a42 0x222c2b4839d1212 0x178422d8be10e82)))) (q (q (q (w 0x118e2af85d90b1a 0x116c261890908e1 0x125623085f488ff 0x287a231c43508c6) (w 0xfcc29e449788c2 0x2f9c27080bb08ee 0x129622984a70a4a 0x9ac0a7803d0345)) (q (w 0xb9c3c089090326 0x22543a286171086 0x178422d876f0ee6 0x28343dc403d8b1a) (w 0x18d450587ff063e 0x12e62f685f911de 0x1dbc01e88950565 0x129440985f90972))) (q (q (w 0x114440485dd09ee 0x153c413403d892e 0x61c25384e308ba 0x11762fc87ec8567) (w 0x14f224bc7f11021 0x29ec21384a589ca 0x155a25cc58d0bc2 0x204c29484d589ca)) (q (w 0x12a415988110972 0x295c230824b030e 0xe8451a87808567 0x2f9c625843d0973) (w 0x61c27484d9181a 0x204a27ac2b3100e 0x27c213851594f6 0x12a42c684f50a7a))))))))) (q (q (q (q (q (q (q (q (w 0xacc40385e30496 0x2f9a159ca5708c2 0x268a27ac43f087a 0x11845d2854f943e) (w 0x153a2bfc8111002 0x124a2a7c81116ba 0x10642a98109082e 0x13a457845938a3e)) (q (w 0x43c01c459587b2 0x16e62b389a28073 0x44c01c45bd9012 0xff420183f70aba) (w 0xe631386230386 0x13dc3c082490285 0x15742a9816d033a 0x1814409832b0bee))) (q (q (w 0x164c4898be70072 0x1ffc254854f0b7a 0x44e408857f1282 0x255c0e489010791) (w 0x1b2c367894d1156 0x1e04099816f00ba 0x44c21384f50496 0x1ee425f88070742)) (q (w 0x15fc19585d511ce 0xe430288130bde 0x16f42c9891317ce 0x25043ff84a90a9e) (w 0xee424940399022 0xe2089c51f0212 0x145201cc81109d6 0x92c246889b0b1a)))) (q (q (q (w 0x312c21384170836 0x1784254851f0226 0x201a089c4610072 0x312c21386c509ca) (w 0xb6c02e88130a4a 0x118401c82b30f72 0x50e26181131012 0x45c62584250281)) (q (w 0xf7c25480610116 0x1e0412481428283 0x44c54584610282 0xb1401c84c30566) (w 0x309409941138326 0x165420541419086 0x44c0c9800d016e 0x295c26180390566))) (q (q (w 0x50e456866a8227 0x16ca0e1c5f91102 0x93421c82e7182e 0x1840138781029e) (w 0xb6e2fc80b70b1a 0x5740a7806f0885 0xf942ae841905ce 0x47c23089450496)) (q (w 0x44c01c84a905b6 0x5a201cc0b70326 0x27c2ab84190b2a 0x64c05b80391026) (w 0xe6089800d0952 0x14f41fb81411175 0x12a42fa89450652 0x67427a855c80df))))) (q (q (q (q (w 0x1bc25484948227 0x1be25481130f02 0x75a0a0ca250c81 0x5a62c684470666) (w 0x138440888071012 0x2f9c03784c3186e 0x146c29085250f72 0x125a037c8130a52)) (q (w 0x139423c88071346 0x2f9a0ebc4c300de 0x75c404851f09d2 0x9b452941d7896a) (w 0x70c15987b885b7 0x2022159c06f09ee 0x24243a3804b1152 0x305408e80a10156))) (q (q (w 0xacc3ff89451196 0x64c335876311ca 0x17e42f080390952 0x17c25c404b80de) (w 0x47405589090e8e 0x25142548193182a 0x163401c87ff1196 0x2ec01e8470823b)) (q (w 0x311201ec1d70952 0xf942cd82eb05e6 0x281419582b39266 0x16342fc84610496) (w 0x92c15943338bde 0x18d2159c5ef0656 0xe2418f82390502 0x166c62242818706)))) (q (q (q (w 0x6dc45583351696 0xb9c3d28a270eba 0x20042ae84270502 0x75c2548a050566) (w 0x64c2f7858d0bf2 0x47401e88070666 0x203427b806f0096 0x181c5f3403d9006)) (q (w 0x157420c81e1052a 0x75c2548475021e 0x12e01e88110a9e 0xcd431d85ff10e5) (w 0x166c455888b11de 0x18e436586cd0b3a 0xfa43c0816f0266 0x148c5f381130f72))) (q (q (w 0x268c2f389130a3e 0x17bc125804b100e 0x25042bf87ff0656 0x1bc0eb803d1022) (w 0x12a4406880309ee 0x12e2548bb2807b 0x106c31f406f807a 0x29ec5f385f71026)) (q (w 0x109c1fa84d914e6 0x11840c9824b1896 0xf4408858d14ae 0x1bc26188070bce) (w 0x1d1c22c841c821f 0x43c61b89a3000a 0xf401c84a900de 0xe62728bb2800b)))))) (q (q (q (q (q (w 0x162548005007a 0xf607580e10e8d 0x144027874503d9 0x12042c687470e16) (w 0x204422285d908aa 0x32c2b38b1f086a 0x232c3ff85f1094e 0x1ee401e88090a02)) (q (w 0x13e002880b0fc6 0x122c46c889b1025 0x111426183b10ae6 0x146002880b1012) (w 0x1902037c4ff0101 0x2062d1857914d6 0x204c04084ef17cd 0x20442f0805100de))) (q (q (w 0x17542ec84530ace 0x200c02084731012 0x7c25380cb101a 0x130c002880b009e) (w 0x1d042e28b4080a3 0x16342f085ab1172 0x29ac23185788103 0x2c9c25b84b50c8e)) (q (w 0x1784037881308d6 0x2034065804f003e 0x204404085991006 0x1441ce84a70ace) (w 0x1440584350986 0x89c29b8ab0821f 0x63c08f82c50206 0xb4005800d021e)))) (q (q (q (w 0x178403788130062 0x2034065804f003e 0x163451a87811006 0x159c40880810b32) (w 0x1441ce84a71012 0x1440584350986 0x2cd42108a02803f 0x28d43c0801f0782)) (q (w 0x20242b388110b1a 0xeac1ce800b000a 0x70a00fc04f00a2 0xb7c32388130a0e) (w 0x12dc40885df04de 0x15cc2458b2709b6 0x1ffc26185710772 0x70c0398810805b))) (q (q (w 0x12d459385c11026 0x1ee4016848d09ee 0x7c07680e70ffe 0x129c261805108d6) (w 0x14405804f001a 0x5741738798803f 0x1c1c4458895031e 0x163427f85ed0902)) (q (w 0x1b7c2df8a10805b 0x15e41d883c51392 0x204c2d1864114d6 0x163451a8781005a) (w 0xeac4088be70bc2 0x17642298809073a 0x11dc2de85d5088a 0x10d400f84711662))))) (q (q (q (q (w 0x32c002880b009e 0x129c24a401f894e 0x13e2b38810805b 0x2042028c58b12d1) (w 0xb3c562406f82b2 0x15c4248406f80de 0x1ce15382ab0bbe 0x1d6426d899117cd)) (q (w 0x1bc443837704ee 0x2b1430287d300e6 0x1be22884991022 0x14ac5f384ed0b85) (w 0x11440378ac711ae 0x1be40886050932 0x13e037804f1011 0x256c4f18535007d))) (q (q (w 0x17d417c82ce807f 0x13c4d1849d000a 0x10d45b8406f9022 0x1ce408895b0b32) (w 0x1d6439382e706e1 0x1cc27b81d10a8e 0xc7c408804f1346 0xd743dc81730496)) (q (w 0x1ce037880b1002 0x74431e803f0eb1 0x43e07387b8807f 0x15cc5b8849302e6) (w 0x92c2fa82cf086a 0x166402789a31002 0x1e72089c81112b6 0xfc089811d8942)))) (q (q (q (w 0x202c02789a300e6 0x181410a84c300de 0x150a01fc8110fa6 0x22ec2c5824b086a) (w 0x7443ac82e709e6 0x7e43b6835b1092 0x2004037880b007e 0x204402789a30c5a)) (q (w 0x137c5f3403f863e 0xd3c10a895b0b46 0x268c3ac81d10c0a 0x1f4c4438311009e) (w 0x1c3201fc811007e 0x2b1c0e887590fa6 0x204402789a3007e 0x13dc095880080df))) (q (q (w 0x2b1c0e8875905ce 0x1ee4037880102e6 0xfc4d4880b15be 0xfe408804f1346) (w 0x13e40884790b71 0x13dc283810f0e09 0x1ce29980fa80df 0x3ee2a489271655)) (q (w 0xb9407a80ef05ed 0xf405f801e81df 0x3d621a8078807b 0xe844d581b11579) (w 0x1e72087c6a7101a 0x43c089c80702b2 0x166c46a89570b1e 0x2dc44df871d0e3e))))))) (q (q (q (q (q (q (w 0xfc40988110a96 0x6c621a804f1012 0x235432c858f021d 0xe8421a83910e3a) (w 0x26ac4d78544821f 0x1b8437288d50e42 0xfc409859b021e 0x43e21a804f1012)) (q (w 0x255c39183a10721 0x43c03c87430e92 0x12840ac80e7100e 0x6c40b9879d0f72) (w 0x10d402788091022 0x15041b9410f8496 0x3ec5a883e08363 0xcac3ff40fb886a))) (q (q (w 0x15043dc85b51386 0x15c0c780fb02e6 0x248c55e878100aa 0x56440383a11382) (w 0x255c391879d0942 0x200c03c87430e92 0x13c4048811101a 0x92c21a803f1026)) (q (w 0x2af402b83b680f3 0x27da07dc4351382 0x22244778a33128a 0x16440d586ed0c02) (w 0x2354455874917c2 0x3ec37086df0dce 0xe8435f86a10db2 0x39c40384c50996)))) (q (q (q (w 0x1e743dc84a102b2 0x200c0b681730a82 0x13c4048811101a 0x70e21a803f1026) (w 0x1c842a4862f06e5 0x75e37486e50daa 0x7b635086d901f5 0x200c26284cb0742)) (q (w 0x70c0eb8113101a 0x43c03c859d0b36 0x202401f88131022 0xfe1258435009e) (w 0x11bc5d18b570b01 0x1e624c845109e2 0xfc4008ba50f39 0xb3a01fc04f1012))) (q (q (w 0x4ea027c0e701ee 0x143ce410f897e 0xfc089c80b000b 0x12441df8148807f) (w 0x70e0d9803e8277 0x1e020ebc909003d 0x5b40b8830f1436 0x1ee43ff80d516c6)) (q (w 0x1f4c1a888870696 0x1ee43ff85010be2 0x111c26683510696 0xb40c888070706) (w 0x44c3ce803f06ce 0x5c42fb899c84df 0x133412987810282 0x64440383870bc6))))) (q (q (q (q (w 0xd9c280879d005a 0xd3c17f82e7007e 0x202c3e9826f145e 0x225c2a24253800a) (w 0x1e7213bc5e3099a 0x17dc13b8807005a 0x1e0427b81410876 0x1ee40bf86b1171a)) (q (w 0xd3c002880b04a6 0x1f4c13782e7145e 0xb6404803f06ce 0xb4129c2cd0f39) (w 0x6444c38c0e805b 0xd9c2308b5c84df 0x1b5a016c79d005a 0x254433542778c16))) (q (q (w 0x1ad4404889508a2 0x9844ae829d09fe 0x6dc403838d11ee 0x15a42b5839d0742) (w 0x17e440688030b1a 0xfc5a985e10bde 0x1e9416a82048503 0x1a643a087650cd6)) (q (w 0x1ccc445872f0d7a 0x17e440688030502 0x166c01f858d0bde 0x6dc122896a840b) (w 0x18bc4b7838c8503 0x130c5cf42958bf2 0x144c077866b100e 0x13fc35a8809112a)))) (q (q (q (w 0xa544ae829d09ee 0x8142e6898f0f72 0x17e43e9880d1006 0x16742cd85e10bde) (w 0xfc2c684350502 0x131c27d889881df 0x16342f085f901de 0xb44098435007e)) (q (w 0x1d8c0ee895e81df 0x8162fc861514f6 0x13dc27f87051011 0x22ac14f887f0196) (w 0x1ba436f82610d7a 0x9141e688f7052a 0x17bc406880303ba 0x131c267859d0b36))) (q (q (w 0x77601f8435040a 0x2bbc3ce80550ea5 0x255c44989b30fae 0x16cc39f87431156) (w 0x204c154880703ba 0xfc2c685e1005a 0xec4129843501de 0x13dc27f8a1483bb)) (q (w 0x91623f879c840b 0x226412281b3100d 0x7742bc85d9040a 0x163407784350392) (w 0xb440985f90b32 0xfa077c03f0bc2 0x10d42d541dd8b1a 0x8160ee87730e8a)))))) (q (q (q (q (q (w 0x1334403806f0f39 0x10d445c406f807e 0xd345a5880900de 0x178407781dd040a) (w 0xb440985f90bde 0x3dc1c9406f807e 0x13dc28387b90692 0x77607b893681df)) (q (w 0x14e2102c0ed0f39 0xf6425a8ba3075a 0x114438286510a76 0x70c40342458a7e) (w 0x8140a882450387 0x1ffc016881301de 0xada077c25300de 0x9161a489370aee))) (q (q (w 0x94c10280ef0f72 0x70a037c06f0ffe 0x3be016881309fe 0x1e7422d81d7101d) (w 0x94c037880901de 0x3be2fc866a80df 0x20220e1c4a70f39 0x70c4038c21023a)) (q (w 0xb4409803f00de 0x28f41288a0e805b 0xb6016811280df 0x170208ec1d1091d) (w 0x106c20b81c39136 0x75e1958b2e83a3 0x81625080e705c1 0x94624c84510919)))) (q (q (q (w 0x2aaa129c3d5108d 0x24244834281817e 0x47405d8098852b 0x114424d803d1026) (w 0x1ffc0a181388133 0xf438284f714ba 0x2004228849b08fe 0xfc04c85f9005a)) (q (w 0x19fc615403d8f3a 0x1c1404b83968133 0x2cc4003c251000e 0x25e22884991746) (w 0x200208ec4290a09 0x2764238402d805a 0x222c44a87988287 0xe842c6865684a3))) (q (q (w 0x79a153c88b11aa 0x24c13e41e78bc2 0x1ae4356851101b6 0xaae2f7832b04b6) (w 0x1e4216ac0e91501 0x83e132820f107e 0x2c605880c30291 0x2aba061c9a50f4d)) (q (w 0xb7e4b081e90496 0xad207ac0f510d9 0x254c47742b582e6 0x38c32442f7932a) (w 0x127c28c855a81c7 0xbfe2948c0285f3 0x812199c0ed067d 0x63c0ae42058a5a))))) (q (q (q (q (w 0xcfe2f8866e82bb 0x74219ac5ef0669 0x178c2fd41d18a62 0x97e2f8825e869b) (w 0x267a0b3c5ed02cd 0x17940df435b8bce 0xd7624f8592837f 0x70a074c0e90581)) (q (w 0x30410141c38a62 0xb061d983e68407 0x83a1b8c3a10715 0x5f4093420f851a) (w 0x5f60638210824f 0xcf20dcc0a50371 0x178c0a942118bce 0xa3618b837482a7))) (q (q (w 0x1fa18bcb010c75 0x1fe04780890456 0x78a044cc090d45 0x3ac39c408f843e) (w 0x128c04f421f81c2 0x13645d9409f89ca 0xb7605982dc8457 0xcf6164830b0705)) (q (w 0xdd629180151489 0x9521bbc2b301dd 0x2f920fcc1f503f2 0x28c42ab860b07ea) (w 0x246c43c85291262 0x61c254831f0656 0x2f9420d880484ab 0x2f921c5c5d30c16)))) (q (q (q (w 0xe2c31f841b0456 0x14a4498855707ea 0x25ec0e481870952 0xfa12ac5f104aa) (w 0x14740d7438b897a 0xe461f9826a835f 0x2f9422980bb08e1 0xe440c984a90832)) (q (w 0x9dc515439189ca 0x312c1fa81d117ca 0x1ec424e85210aae 0x14f20e8c7b10326) (w 0x24bc42d839109c2 0xca43d884a90716 0x149428d87cd17ca 0x68a13bc4f70a52))) (q (q (w 0x4cc0a7879300ce 0x2ec135819309ca 0x2bcc47c82e70d96 0x287c16588110496) (w 0x22d442d43938656 0xa4c3e68ab50726 0x1e4a1c9c27710f2 0x1bfc02f86e51246)) (q (w 0x28405684650dea 0x32c45e8a590232 0xb2c1d085e71146 0x21e419584f7007e) (w 0xe4c0c384a904ee 0x2fb43554397888e 0x17c44388891004a 0x924414824900ba)))))))) (q (q (q (q (q (q (w 0xe5c13b887900ba 0x1b2c0bc81368493 0x11f209bc53f10e2 0x4dc44788ab11c6) (w 0x21e419585f10492 0x2f941f4815104ee 0x194c1c9851d0a4e 0x13dc13980d106c6)) (q (w 0x6e442587cb0d06 0x111c1cb825b0bd6 0x4dc16c8882826f 0x21e427b85f1072e) (w 0xe9c135413784ee 0x92627082e70176 0xb6612d832b0881 0x287c16588110492))) (q (q (w 0x149c5f2813710b6 0x21e41c981870a3a 0xe409bc7b104ee 0x1d6a01cc85b0f62) (w 0x21c435a86b9117e 0xb62124c3a11096 0x194c124802517da 0x6ec1d089210146)) (q (w 0x96c2f584bb0372 0x111c3d88a551022 0xe42f8884b10e2 0xe425487b08073) (w 0x130c02587b08073 0x4dc35a88d51356 0xc7c1e8404b888e 0x8ac274829f17ca)))) (q (q (q (w 0x61c12a85570196 0x96c1ac87cd1262 0x4dc2f884a90716 0x1ec4025803910f2) (w 0x146c2708be48097 0x4de625855d0a4a 0xb34412804b1069 0x17d40e88865058a)) (q (w 0x2482025c85b0952 0x1aaa0dcc7fb0b9a 0x12a409b41d180ba 0x12e02581930722) (w 0xdd4522841717c9 0x61c2548337040a 0x209401c8834826f 0x12c43c82c5059a))) (q (q (w 0x17d409b803990ca 0xcec45141378952 0x25043e68825156a 0x21e450e8865149e) (w 0x287c42d81370096 0x2f9201cc039040b 0x312c17c851f09d2 0x8ae29e80390326)) (q (w 0x5bc02e871706e5 0x2f9421f8a990f26 0xd740c985570a32 0x204416688350952) (w 0xb14412833b0596 0x1f340258879040a 0x9261158039026e 0x124c0b780cb0085))))) (q (q (q (q (w 0x10f420b8a990f26 0xfd42a88a4717ca 0xe411582490a9a 0x20442f7833b04b6) (w 0xb341658825106a 0x4dc3e68205058a 0xe6254804b10f2 0xfa021c2a31105)) (q (w 0x243c148404b94ee 0x4de19e838904ce 0x2da201cc0390f61 0x1b540ec416f8d32) (w 0x9b450641d98d7a 0xcc450687cc840b 0x30c43ec422b863e 0x10d44908083034a))) (q (q (w 0x111c42588710742 0x6ec01c886d09fe 0xe443684ff04e6 0x926408825b088e) (w 0xc7c1a888a50f99 0x20d416681910706 0xb9c05280a30e2a 0x1a644da827904fa)) (q (w 0x212c438870f0d7a 0x1ec412d85eb0be2 0x2dea12ac8790376 0x1c54136c835059a) (w 0x21e4425887105ce 0x8e402a86aa84ef 0x9be166826f022a 0x20d41258bd90509)))) (q (q (q (w 0x25c448886cd04de 0x32c43c87f904ee 0x1acc5f6426f82f6 0x9e4173826d04fb) (w 0x5ec13786911222 0x21c405080a50ca6 0x21e412d85eb1096 0x9b41d0892084db)) (q (w 0x220c19f8ab504b6 0x9cc3d881bb04aa 0x96c2f88293088e 0x20c3ec89aa84ab) (w 0x1a3c46a889104be 0x28c0bd82770d22 0xdec28787b1014a 0x17c4223884b10e2))) (q (q (w 0x14043e684fd04b6 0x97e12a803910da 0x9b64d58adb0351 0x1abc488870113fa) (w 0x95427e81bb04be 0x111c42588710492 0x20442f8803910da 0x1af42c389468493)) (q (w 0xbdc38785c90c02 0x9564b180d113ca 0x1be421788ab11c5 0xecc3ec89ab034a) (w 0x6f40db836304aa 0x35c19585f1088e 0x2dda12ac96301a2 0x19142eb83571182)))))) (q (q (q (w 0x130c559425f8c7e 0x3d41818741157e 0xe843fc85990b4a 0x1d845cb811484df) (w 0x19043c985d700da 0xc54095835702ea 0x2f942618ab305ce 0x13dc2978537034a)) (q (w 0x2e40bd826f04be 0x1fe43d882cb086a 0xfac3e68249088e 0x4ae01c886d0496) (w 0x69402c841303d5 0x48c1d085e704aa 0xcac06b80d1086a 0x4ac43c84ff12c6))) (q (q (w 0x111c42588710496 0x1662f8803910da 0x28b2095c4c3058d 0x21e450c8a1b069e) (w 0x1c743c98b790336 0x26ac36288d500ba 0x12c25584350256 0x1fe402c88350592)) (w 0x21b4223845b08f2 0x12e12482710072 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,15100969012),(3,8191322759755786788996),(4,139100301754455),(7,163),(8,119860593524869),(9,115457101809195093984813111),(10,8302034751047857709216),(11,119860593524871),(12,563017031013113916),(13,119860593524883),(14,968354193227153473),(15,7859123707455969853492),(16,1573027),(17,14021056788619827257421),(18,11437553347727475515439),(20,846777897163235461),(22,12080119860),(25,990910679572848773),(26,534854781771479588856430534789),(27,139649050722388),(28,16913277052),(29,16979255381),(30,118211795648564),(31,12080611380),(32,118211795779732),(33,11843341171760447528982),(35,1148557008100139191),(36,7969822190145161560199),(37,1134975281657454647),(38,116560514719828),(39,7932964744540468797591),(40,176487521714241),(41,59847953106111429574983815),(55,7121271975399509983377),(56,11601851291988629965073945456115211427791635554310),(57,552186244921855674144104005766),(60,139102651064513),(62,4280140080439831953476),(63,515045321926098099812703469702),(64,563010432735510596),(65,15089819494550180372486),(68,8195039304453185191606208185188396),(69,1013429776952729733),(70,67707446749695258907492488),(71,767612289221266579862289956900),(74,86441664369572614550757395),(75,999920077985456290),(76,130871938887318910103969814),(77,1139534413736181781),(78,968389382498410646),(79,140202833780895),(83,234198726703366148),(84,378313914779222020),(88,12147925126),(90,118761551470739),(97,139102583947416),(103,7895918115861831000198),(105,436900845263814673),(108,234199826416320516),(109,6288235307460345300722147330867218),(113,55616491376532992417734791),(116,65289927228437014676447367),(119,208915733127260),(121,5152281742740121750094793346826382),(122,13577938668509952065601),(125,99143944922432099513385028),(127,67),(128,1148519072331612335),(131,14228578388),(135,139103322169557),(136,7220825050611112224958839314137134),(137,12080382004),(142,1585320400450224159),(144,7121267470701176307860),(145,69824827482160),(146,2150145887743171664255145149112326),(147,544757697290698821731009740884),(148,76472675441733133778714769),(149,106115020038237),(150,972883632652992660),(151,995397782834733202),(152,14497095833),(153,1441187619047464977),(154,140204511576271),(155,7121289990349050347668),(156,14093884498192558989367),(157,7969961829221199396996),(158,14295670937),(160,77078245241768658699813008),(161,990909030103941206),(164,9798992004),(166,8301904129064732893346),(169,37782916774054983438204948),(170,14563328084),(171,99515601305732),(172,139102651064473),(174,990895282383364229),(176,196270074110017),(177,9335065929974206136480),(178,1823994134176800772),(179,69824827285535),(180,68725651464277),(181,67103020836979225140650134),(183,238047824576520),(190,990909028627816608),(198,139102718173332),(207,130857051930663),(208,187473980850229),(209,13221601412),(210,3579091739247865643088),(211,139103321915573),(212,186922681409556),(213,4021795574920528740398),(214,2150173131189928875084353894891550),(215,8302021240249243664543),(216,96717644665413729882980400),(217,68725987065941),(220,3136315825087020564500),(223,1387177408264028205),(224,1387137825643855877),(225,9408911453064871403718),(226,76473782381502589549609120),(227,12080947332),(231,1324087980348203014),(232,270246217769156625),(235,14093884496544365289527),(236,1072091739731173935371474346021),(238,968380035039117471),(239,8389402709),(240,139104999932113),(243,1711436585126076507),(246,54500498002787109491648959899415117890),(247,262462935697633858557747453961),(249,6916611192499949217855951417655351),(251,8302003208255125577881),(252,12886433969),(253,202317387898928),(254,7969822201690503454870),(255,11363757363134139375652),(256,102266259734690),(257,959382181498790020),(258,855784545185898643),(259,186922815889428),(260,139103321989303),(263,7084378487253365866644),(264,1711436585126035541),(266,9335178522162974015650),(267,1941645),(271,8265109703064537825376),(274,4058720597062371901472),(275,450660652856521586483122995334),(276,28521824273),(277,623977094723809038644799873087),(278,8302007728900203085969),(279,981901280825409620),(280,1148557005482795170),(281,2924853),(282,1148557008100360354),(283,7121271974299998347409),(285,435579043755355389315240166094248790573088),(287,139102718173331),(289,981902380337037398),(290,65289927228437565975814294),(291,8117526762517664358547),(295,1657384043010334737),(296,1878069771338547260),(297,1144037465621373086),(307,103366643876021),(308,7268863942938726662278),(309,123709353918617),(310,6896281737849483886245686989463558),(314,130868618288730361081012232),(317,8117549294262783934612),(318,122105861690096240822771765),(319,824256600089026710),(320,7969952822022145908869),(322,162732083421222),(324,9408708773487305834656),(326,881516675482676841161454436356),(330,65287861012938630558810164),(331,990910129817165977),(332,54500497985455042025896464396077563908),(333,1396149973036613654),(336,103375259033023050030809143),(339,1878069771875557396),(340,68725986992198),(341,70454722600942188428667790495108595742),(342,455610297135183834202619560068),(343,14647097636781151133702),(345,2576175536713549185937665373429806),(346,4058720581118245339167),(348,7121271975400181088406),(349,1148524020133961863),(350,1135008823070654518),(352,436896997912608790),(360,8153897781426228183120),(361,14093884494344268259387),(362,828762948696744071),(363,126035017979635242799349786),(365,65289927304998759641038995),(366,120960776315027),(367,1333171053019660326),(368,999919528296767638),(369,7969714099905612546069),(370,8191327264454925795460),(381,37480611392548597437677612),(382,869298644079460514),(383,1148540514217484384),(384,1139516821281816738),(385,103915996954786),(386,139100771778741),(388,9408708777335999340706),(395,63477857651021070496060933488509222943),(398,623988277804270929959900577932),(400,436886550471802888),(401,1004404982089474194),(407,9224371954733737984178),(409,824242854582845526),(410,1720444882952609847),(411,1013428126947205273),(412,9335065929974743048377),(415,1540282755446136851),(416,7895895594564756512854),(417,869295895300309140),(422,1711436585126027349),(425,828762948294140054),(426,1148522920622260386),(427,1148522919883980959),(428,11437373174605322559519),(429,195719647109156),(430,8302025743298712772761),(431,626465669999509052205881262141),(432,864796144030818462),(433,1842008532686258180),(434,123709488111797),(436,169328817659957),(440,229254349103140),(443,7707630123940456203232824573485102),(444,65289853518024663893450900),(445,169328817643570),(446,9371959419221404950654),(453,118757524471860),(454,2576128490155799620174094440783916),(455,869298092913451057),(458,887298196832829572),(460,950348591616016516),(461,12987070831176628936736),(468,195719647109125),(470,13691822212),(471,711647912471830561),(474,169337474687026),(475,1468220762757849094),(477,1396180210076278806),(483,180325745983495),(485,76167972019532010070442038),(488,140201759989950),(489,15053020595190753755202),(491,1144035815682195580),(493,2398355985748044693552),(494,9371905325440153690165),(497,63174011819632395212128392),(498,4686035980413802307632),(502,6789217068524472270909),(503,121510330744965),(504,7220825050611112224957739265540132),(509,626465670073296029052153798805),(511,986407080079646870),(515,9371909876871154114613),(519,227057674674255),(522,7121289991448763318417),(524,1013430876934627488),(527,3615868112362147184660),(534,15053020599039849799746),(539,233652730994696),(550,986407079945846932),(551,139650392899648),(555,1148538315999994054),(558,572025878327500882),(560,101715093749812),(564,1842030525603495980),(570,139103322153108),(573,38085258972469627871150124),(575,7969952822022145548340),(578,106115020243097),(579,11437373174605322534943),(594,123709354016921),(601,314471831225602389870454898708),(605,391858251249369095),(606,14496997529),(608,14295695513),(617,307041169708493863709275947074),(618,1013431976446304416),(644,123616576058108073826770988),(645,1396163717401862163),(647,169328347856916),(648,11437553318590417379350),(649,229256563794005),(651,76471679362600694138544161),(670,123709823778969),(673,3984857043629741932592),(682,15237447501881062907935),(689,292768064666525749),(691,16980287575),(701,32946549349748970031824902),(705,186925366075477),(706,14093884494345342033979),(707,262463237744594294381683556356),(708,1010265462141159845005571407904),(715,140204712624300),(720,1648386740299874350),(723,1148555357825917087),(726,202318529019952),(730,4685968444013859553328),(744,130568490055422470280331314),(766,14020088509751603200059),(769,32039670540121858879045636),(774,1148555905367113890),(776,202317522280496),(781,1711436585126035516),(783,1720444883154100286),(788,139102516609205),(795,1720444884026638398),(796,38387453479834795660148768),(805,2509049960989184098336),(806,981897982156128310),(807,1787965337157812228),(808,972895731106570390),(809,1823994134176776196),(810,3318039),(812,1878060424416108612),(814,9334881264245931180166),(815,68725651447844),(816,1715930835213123604),(817,195721458909220),(818,195720318058549),(822,3481873),(825,1143996227424780340),(826,3350807),(827,1540278906819895303),(830,14429888665),(831,3547423),(834,3318049),(835,3350817),(836,9335047916675745300632),(837,195726291075125),(841,162730942431237),(842,1139529467410686105),(843,1585336894332592145),(844,3547433),(845,1769972931565568044),(846,14352044320389790793794),(847,1783483730447679532),(848,14499618272979467206722),(849,1819512527466643500),(851,22012502021),(853,270246217769156616),(857,531460493849042991),(859,38386973832963681350492182),(862,3547447),(863,14942340130748496445506),(864,12064553466461813907462),(867,8117526762517664243845),(868,76472675527315822027751584),(874,3547457),(875,140204511576263),(877,3252551),(878,1873550777609060432),(881,195720855175173),(882,3481929),(883,3514697),(885,126035018231867610875183154),(886,14905541226988472623148),(887,14610298737421724516418),(890,1134987379439861884),(891,1143994578694602878),(893,3514711),(896,3514709),(900,3449175),(905,1008926177124515936),(906,49183829430838356197426626065659478020),(913,3514721),(917,103366442524819),(918,3449189),(919,3481957),(930,3481969),(934,9408852908468805836959),(935,77078356061860083910819936),(936,292766964685094950),(939,9408978994412817498265),(940,140204712763580),(941,229252738285621),(943,68723839246368),(944,828761849185075337),(947,68725651447890),(949,4686004483257111658532),(958,65289853518022463259353236),(959,8389099573),(963,119860593524888),(964,684616420914888756),(977,11364027598903326449684),(978,208915598884924),(983,1139534415280120017),(986,65287897906426778783719557),(991,1333149062249586724),(992,968358042658701342),(1000,9371810781190369296534),(1002,1148524020201087151),(1004,123314344747336099095494722),(1006,9408852906269245431953),(1007,12654997893409333985302),(1010,15348708936173010460720),(1012,1139531664621568148),(1018,229255422582804),(1019,35062243352584862296473608),(1021,53881774448660),(1035,7859141737249454194841),(1036,139104999932108),(1040,7181353014),(1041,15385431335370928914517),(1057,202318528651281),(1058,139102986657996),(1064,122407650373614628820762655),(1068,1441205211435089937),(1077,9408911458010995556382),(1081,262470492037476332793191841829),(1083,1139531664957309109),(1085,14295769241),(1086,1148524020133961878),(1087,14093884498194169839678),(1089,12618104422856248696854),(1090,77078355922233101225754797),(1091,1148524020670759074),(1093,3416421),(1094,175926223028284),(1095,3383639),(1096,3383607),(1097,14093884498192760234015),(1098,3416445),(1100,309521886338974382107604516944),(1102,66498963579883553704525964),(1103,13023973324872827199510),(1104,140204712927439),(1107,140204713017564),(1109,3383679),(1111,7822108621017824526366),(1112,1585320401456848913),(1113,12617964806318856790047),(1120,6789217068525815013509),(1122,1540353673946251286),(1123,93701159728911094555271221),(1124,140202431127711),(1126,2548021),(1128,869299194304921649),(1129,9297726534876007923742),(1130,3416405),(1131,140204712779966),(1134,7674732831760427630725),(1135,1445708813008764960),(1136,2576106208444092040377174826680351),(1139,1013428127752511641),(1140,14497013941),(1141,1873550777474744352),(1142,140204713017532),(1143,14093884496543291547703),(1144,139102985756733),(1145,19647332212727234408218646),(1147,262470492037476332793191841836),(1149,959370087072440467),(1150,9261134820897629528224),(1151,486432743778287624),(1156,84122639433780),(1158,436900845264027665),(1160,3416373),(1161,16980386011),(1162,228701640097809),(1163,139100570427539),(1164,9408812373323179245716),(1166,631425892637342822671936929944),(1170,88520954478622),(1172,1139528917520588948),(1174,202317522370625),(1176,9408852906269245431961),(1177,4686036009554215944240),(1182,1139516820946288793),(1183,9335065932723052347456),(1184,15100993689),(1185,116560648372276),(1186,12415582260),(1187,11437553318590417354790),(1188,77077212224097230953644191),(1190,2398355979149968146440),(1191,711652310518341665),(1194,11806488217657465503775),(1195,3449161),(1196,3579091732649654616072),(1197,140204713033950),(1198,38387896201690914952200230),(1200,10201726985),(1202,1139514621721690274),(1203,3449129),(1206,162731277991944),(1208,11363716799950899028004),(1209,114861087508183985141809188),(1210,100617461989524),(1211,180326417072145),(1212,3984933620767533695008),(1215,139100905914530),(1216,7969822189595405746312),(1218,162731278073894),(1222,9372080983420290474079),(1224,1148536666665402575),(1227,139103053660312),(1232,1139534413400637588),(1235,9335034403677772824780),(1237,186923151433810),(1238,67706598221985866740383840),(1240,12550807696),(1242,3547445),(1243,62871226944392128122421384),(1244,9371914347487110922366),(1246,194071050715184),(1247,3984933619668022067232),(1253,2924841),(1254,103366375415941),(1255,968391031027835033),(1258,103366375415972),(1260,14564368470),(1261,14020088509751603241019),(1262,3481897),(1276,1648386740299874343),(1279,950360688592978068),(1282,4686022498755199877167),(1283,972895731307806868),(1284,4685968442363652587568),(1286,855784546461016217),(1287,58337607600940520094040209),(1289,1855551774141358133),(1292,58337681387915715420618897),(1293,77076142290422957662797969),(1294,15101255864),(1295,15101239480),(1297,77077359820568918949675170),(1299,572025877857533988),(1305,186922681647124),(1306,7248314385),(1309,65288783476258500376731781),(1316,124255954919495),(1320,58337533813964226061156497),(1323,15101001881),(1324,7969822190145161576581),(1325,1139511872942538905),(1326,14295687321),(1328,846777897163571333),(1330,855785096552530095),(1332,9408708773487305965734),(1334,9408708772937214402710),(1336,7969952822025031950489),(1337,37783433390988083417710640),(1339,14497095861),(1340,65288783476248604302254213),(1341,38388006981259840262373424),(1344,828762948696719495),(1346,7859141737249454104708),(1347,828762948898250902),(1349,963870386419851397),(1351,176478864810032),(1354,10201727025),(1357,116557896908849),(1358,1144031963700273247),(1359,828762948696924319),(1360,100617461858341),(1361,10201727057),(1362,563003284097826848),(1363,1139548157296124077),(1368,1148548761762971814),(1369,8117414170329366134932),(1372,1878069771338743844),(1374,180326417072136),(1377,968382781602914387),(1378,14430150840),(1379,140204712902846),(1382,14093884494344469831742),(1384,175926223011872),(1385,24696938544),(1386,26296571794562482562048004),(1390,12544308441011691626564),(1391,1148557007630352543),(1393,981897982156210240),(1396,1144034165945630846),(1402,208915733127228),(1405,1715907196317302832),(1406,1603345246266236933),(1407,117110941868213),(1408,195720855248932),(1409,13578452024990328553550),(1410,114861087508183985142071364),(1411,1477228511902687300),(1414,484581366492117963356714798398534962233388),(1415,1477234009393643528),(1416,1477234009930588228),(1420,162730942308357),(1422,15238141078217467609150),(1423,972894631594459268),(1427,8043753310768959438996),(1428,122408425186410819356295234),(1429,119688342092277903713206338),(1432,120960709206164),(1433,15385733114479583600708),(1435,1130504673687797908),(1436,972895731106103431),(1437,972895731106177159),(1439,314474553190480614179082043472),(1444,68725986992181),(1447,7859141737249454276770),(1449,195721459155021),(1454,14429913241),(1455,139104999809212),(1458,950360688727081095),(1460,162731278073864),(1461,1657384043010195473),(1462,486442092244508689),(1466,14497095863),(1467,828761849185075332),(1468,1585336894333091927),(1471,12986944724889504325663),(1474,100067236438167),(1475,6789122479188201316485),(1476,14093884498192559169598),(1477,828762948696793223),(1482,57128128270896396512624776),(1484,140204511707199),(1485,846776247694598292),(1486,217710416314417),(1488,8389140533),(1489,990910679573217413),(1490,14429986969),(1492,65288783476248604302155827),(1494,1603345245595476013),(1498,180874226663477),(1500,1148548761964372158),(1503,139104060408001),(1504,1148542163686572198),(1507,15101075609),(1508,1139532214645293120),(1511,140204712517791),(1512,972895731106570399),(1514,139102651064468),(1517,140204712902831),(1518,846776247694598277),(1519,9297875169613139968124),(1520,202317387923521),(1521,1008927269253021748),(1522,1135026966690889852),(1523,981897982156111924),(1526,14905446628856040955950),(1529,88520953937936),(1532,1008890439170834528),(1535,1139532215585603648),(1538,7084265880767993774144),(1539,4685968450060703891535),(1540,14093884496544902135855),(1544,1657394489108996143),(1550,1544794051990691908),(1553,6789217066326187851929),(1561,1139534415682797727),(1566,9371662145907978174590),(1570,2535563671855448907461402672087084),(1573,1013431975908999321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1510869 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2202cc4350349 0x23f412b41a58216 0xe1c1c1820b0282 0x64414441418696) (w 0x12c41282c30ff2 0x1ba105c8350f62 0x12c41282c30ff2 0x3405582ac8493)) (q (w 0xc3c168814e84ab 0x2dc08a80270572 0x13fc16184470ff2 0x1bd2013c03910da) (w 0x5c44ac425584aa 0xadc1a487cd0742 0x2094161805d03aa 0x21b421d84ff0096))) (q (q (w 0x9c12a41718072 0x10ec02588250586 0x5c401c886d0f26 0x9e43c82490f26) (w 0x1c6c34b806f0f25 0x39444187cd111e 0xb0c3fc80270196 0x13fc2f6804b104a)) (q (w 0x9e01c886d10f2 0x9a0b8c3491419 0x20d410587b10322 0x1c3c0b98098804f) (w 0xbc44187cd028e 0x39406f83cb0216 0x2e410789750196 0xd9c01c886d0986)))) (q (q (q (w 0x12c41282bf004e 0x266261815c805f 0xf1c02b816f0dd1 0x1f942af835a828f) (w 0x6ec37f88d50e5e 0x88c07a416f8742 0x1d6c3a4898517da 0x1ba437086e70d32)) (q (w 0x194c0b7826d1622 0x6e405280a3028e 0x111c42588710742 0x9c125803910da) (w 0x2e43d840f58376 0xafc1b380cb041e 0x9c0258825007e 0x25419685a0828f))) (q (q (w 0x1afc1b18a330e76 0x15c02d867f11aa 0x1c7426284cb0fb2 0x256411282c10e4e) (w 0x5cc0a38b7f00b2 0x111c42588710a02 0x21b421a80270496 0x3d41d088d30072)) (q (w 0x8ac01740958096 0x116c23c84ab00b2 0x21b427f85ed088e 0x209401f88e904ca) (w 0xe401380950096 0x37c1e5402f81ea 0xa042ee8a3a8097 0x12e025882480b3))))) (q (q (q (q (w 0x256030805f0de9 0x37e10185dd1509 0x37a07ac03910d9 0x166060811f00b2) (w 0x120c5f283b11781 0x51e22285d908a6 0x25202cc2cb00b1 0xdbc3c982e711f6)) (q (w 0xde2101c0f510b2 0x219414b8451027e 0xca410186cb0aaa 0x1f3402c816d01ea) (w 0x80e06082cb0236 0x20d2105c19100b1 0x83a101c20b0406 0x80c41282bd0416))) (q (q (w 0x4fc01942038182 0x12c1328a61102e 0x1641018109104a 0x3ac09f82688067) (w 0x4240608297139e 0x37a025c0590406 0x80c084804b1516 0x5ec019829300b2)) (q (w 0xac4ff403380b2 0xca025c0c10502 0x60c0714033894e 0xbc33e886480b3) (w 0x2dd2019c03310b6 0x221209fca6d034a 0xea430141a58622 0xc2c16481368407)))) (q (q (q (w 0x2d4c10141378332 0x172c4d542038b96 0x36a105cb5309a2 0x112c1e9838d0cea) (w 0xc5a112c5cf0892 0x1c7438d888b1156 0x10b41cd422b8d2e 0x162427e84f907a6)) (q (w 0xc9457d85fc8493 0x15455e425585d6 0x11dc3dc839d052a 0x242400f84a716fe) (w 0x1d243ce89570e46 0x163421a85b30e86 0x2024261824b007e 0x7e0898807007a))) (q (q (w 0x202c409843514f5 0x4d627b8134807b 0x13bc26e854517ce 0x1e7448484a708ee) (w 0x222c3918569073a 0x1d043a485f70b8a 0xf421a85b314e6 0x201c00f80051016)) (q (w 0x92c01f858d0bc2 0x1d042898112800b 0x7e01f858d0b66 0x92c00f84350225) (w 0x2c3a002c02d000a 0xeac23b401f8766 0xf621f855c805b 0x24fa01fc0b70f69)))))) (q (q (q (q (q (w 0x44e5d280e702d6 0x72c35e8699011d 0x135c2738242811f 0x90e3a28b6a82d7) (w 0xa7c58c80930e29 0x1b3c44887f512ce 0x17bc12586cb0d9a 0x2f8212bc25b0656)) (q (w 0x25541558745086a 0x6ec2f4883d04ae 0x96c1ed8bed0caa 0x1acc430832b0496) (w 0x24c28742578bde 0x1ddc35e89b5053e 0x18442cd81ab159a 0x96c1ed82e90e2a))) (q (q (w 0x92c2f786b30656 0x36c46681c08127 0x1d1404980011632 0x20f40b982ab13ba) (w 0x2fb432a81bb0bd2 0xcac125825b07b6 0x95c2f786b310c2 0x22ac56681aa8127)) (q (w 0xdcc31c86cb0b36 0x95c2c78b290126 0x1acc1ed82e917da 0x92c41e886104b6) (w 0x452049c32b0bde 0x1e340e0c3410596 0x19405c817b010a 0x36c03a80910002)))) (q (q (q (w 0xcd42d48507153a 0x72c06581ab0b0a 0x18b44a3829f039a 0x1b4433688910b22) (w 0x1a8433886690f52 0x17bc566869d0cce 0x22ac30f8861107a 0xcac12583730d96)) (q (w 0x98404440018b1e 0x187c35f80010b92 0x17bc41e8861159a 0x1b2c45585910b1e) (w 0x6195824b06e6 0x161c32980571299 0x98460486a30dc6 0x16ec2e485cd04c6))) (q (q (w 0x16442f7883d10c2 0x1b3444586cb1156 0x196195824b06e6 0x1d62e885610789) (w 0x12bc03a85650789 0x10442d488f7076e 0x163c41e86350c66 0x255c36588ab0daa)) (q (w 0x218434f86db0d9e 0x10140b540758b22 0x17dc2ff86230356 0x21942c5883d00ea) (w 0x1a4c32740758b1a 0x1bbc0d680cd0af6 0x2162c7883d10c2 0xb9c044c4eb0c55))))) (q (q (q (q (w 0x166c04284b105ae 0x1d43008585066a 0x251c14f81cd0396 0x21942c5853f00ca) (w 0x22ac44886cd0b1a 0xdcc36789670d96 0x1962f7832b0496 0x1412d827d07b5)) (q (w 0x2b3430f80010d7e 0x1b2c455806510be 0x92c41e886106e6 0x62c7832b0bde) (w 0x36c06580910381 0x1ea405c8891053e 0x214c1d080fa80cb 0x19436f82cb0c52))) (q (q (w 0x5b42c6886510be 0x1a8433886d90f52 0xcac2f7883d10c2 0x5d43c681730b1e) (w 0x217c0008093000a 0x245c1a0811480cb 0x1af414f80cb0596 0x19203ac0b90eee)) (q (w 0x17bc03a8acd0c3e 0x5b42c688650656 0x140ba878d0f52 0x642f80010126) (w 0xc6400082591735 0x1ea404980050172 0x642f858d10ca 0x190a032c34714c9)))) (q (q (q (w 0x7644b840758c16 0x29242d84085936a 0x3ac59c4091878a 0x9341218764819b) (w 0x130c14582e70c36 0x11dc41787850bba 0x42c0c3818308e6 0x20d42c68c05017a)) (q (w 0x36c253811e81b7 0x52206dcc05017a 0x216a085cb77015a 0x18520b5c865005e) (w 0x243d841ad8cc2 0x7660cc84d48383 0x130c309868b08ed 0x95e29582e08487))) (q (q (w 0x3c607c80f10291 0x81c2c683a10341 0x146c03a41a190be 0x97e01d885e80eb) (w 0x91e36382470291 0x2b0a0b4c4cd02d1 0xaa40d987670762 0x11142464263899a)) (q (w 0x6cc3b383b109ee 0x90a134c4cd0552 0x222c55c87f50142 0x159c41242438376) (w 0x70a136c8151742 0x20720e1c5a30772 0x2e84412826d02b2 0x1e7c4a282cd102a))))))) (q (q (q (q (q (q (w 0x130c1b888ea84db 0x5cc32582e70fd2 0x209412581bb086a 0x206c1d088151742) (w 0x9ce17389a084df 0x22c03f80690c99 0x2da402e8783045a 0x244c139875b0d22)) (q (w 0x1eec0a4826f103e 0x3840848105021a 0x128416580eb009e 0x20545d088250496) (w 0x206c1d08945059a 0x139c01e406984da 0x1fe0ce822d0c9a 0x1994173858b0111))) (q (q (w 0x7ac348888b0eb6 0x244c03f878300ba 0x1ba203fc1bb0942 0x1740ba897704ea) (w 0x45c02a83208113 0x2840448783031e 0x1fc40f816f0352 0x9b440d83a100d2)) (q (w 0x209412581bb0942 0x251416688151742 0x1fe02e832080d3 0x1a640e80690f3d) (w 0xb344a28ba11029 0x1a401d802f0f3e 0x1d9a034c26d1036 0x5a4017408b899a)))) (q (q (q (w 0x207a0cec03b0213 0x1e7c034819d14ae 0x9b45ae881c84db 0x1302136c0690f3e) (w 0x1e7c136881b00d2 0xb1416187a080d3 0x9be51387b284db 0x522139c8e90009)) (q (w 0x2f405683331502 0x2e8413940ad84ca 0x28d43bc427380d2 0x9cc13685f484eb) (w 0xc0c4ea427380d2 0x16840f1821b036a 0x1024350873513f2 0x1a443a0892d0b66))) (q (q (w 0x92c3d680ff001e 0x198c0508aa084ef 0xe842f3888b054e 0xbcc0db826e84f3) (w 0x18b4091825511ee 0x9e43a082771822 0x92c3b384d10992 0x3fc007814d0f42)) (q (w 0x111c2c685e70f5a 0x258454a8b68829b 0x6640378699036f 0x2e8433287a10e66) (w 0x1634007814d000a 0x2e84136414d8742 0x41c3d4814d128a 0x9cc25184a9093a))))) (q (q (q (q (w 0xb9c513414d80d2 0xafc4ba828b036a 0x10fc3c3425584ca 0x8b60cb822d0aba) (w 0x222c3ad88f10add 0x13ac11687bf0d22 0x244c2f481bb0742 0x30c3d08107093a)) (q (w 0x1a41048941000a 0x69a104c14d0072 0xe40348209057e 0x43c3d441a7829a) (w 0xe44a081a70ace 0x52201cc069029a 0xc0c4e6872b1716 0x99415f800f153e))) (q (q (w 0x19140ad80ce829b 0x29a414485750242 0x21f415d834b0faa 0xa2a067c265057e) (w 0x2ec3be415b8606 0x4ea0d3c5dd0322 0x8fc5d1813b81e2 0xb6c09d420989e2)) (q (w 0x2e840e0426f81e2 0x14162826d0f52 0xa620e0c069057e 0x7bc0f5401f803e) (w 0x1a445688373050a 0x7be12581bb0d9a 0x28c139cbd5020d 0x29413942778142)))) (q (q (q (w 0xe8432542738142 0x2cac31c42798496 0x23b43d986ed0b3a 0xa5607f858b0b1e) (w 0x2fb414a83a10add 0x2a413c82e705de 0x17a407f86530c9e 0x9cc13b824b0376)) (q (w 0x41a13ccba10f62 0xa561ce80410742 0x15c19042978142 0xa5c14cc24b0376) (w 0x20840f7888b04f2 0xafc00281c108f2 0xa5e03482c504da 0x1d441ed8221039d))) (q (q (w 0xdc43b742218496 0x1ecc0948c090986 0xdac5f688ed0436 0x2a4346822105ce) (w 0x11e4410800f0ca6 0x9dc05081bb01fe 0x7045d087b104e6 0x1de44a782bf000a)) (q (w 0xb14136829702ea 0x17142df85cd00d2 0x73c11186108153 0x222c34c8741050a) (w 0x2a4346856d0e66 0x3fc14a82990ca6 0x28412581bb0bd2 0x2e843d8827304ee)))))) (q (q (q (q (q (w 0xb1415f80050382 0x265a054c06904da 0x176413f8129013a 0x5842b7409d8bb6) (w 0x284054858b052a 0x9b40dd85e90382 0x2a603482bf000a 0x41c0b0c16f0351)) (q (w 0x27642288208839f 0x2a40e7820988f2 0x9b45d0824b0f62 0x1a415f8005058a) (w 0x2d940a440a98382 0x2a45ae413b8276 0x141c46f89548383 0x2a42fa41cf82e6))) (q (q (w 0x6961a581a48437 0x141c4ac8a5112c1 0x7c40fa81a50f66 0x6961d082b90a2e) (w 0x88602b888b04f1 0x144ac81ef02c2 0x20843d987d10a0e 0x11e40aa83a102a2)) (q (w 0x5cc1258069086a 0x88e10d84a10f42 0x7bc32582e71665 0x5cc1118231000a) (w 0x3c0d287a10496 0x11e40aa83a11042 0x2a410d84a1086a 0x98c3d841a580d2)))) (q (q (q (w 0x86c2508155034a 0x2b1408341a588f2 0x15c13c421b83be 0x58411083208447) (w 0x1e84125817303de 0x41c1d084791042 0x2a410d87b10412 0x1a40d280ed0376)) (q (w 0x130c2c58bbe8443 0x1c7444583710cca 0x11c3d985070a92 0x8842fa84890a2e) (w 0x41c1d084350376 0x2a410d87b10412 0x11e03481a501da 0x1ec4023865d0009))) (q (q (w 0x69407680f90436 0x1e5a023c0a900d2 0x48410740f9829a 0x3e407680ad150e) (w 0x2fca07cc479001e 0x88c190412180ba 0x92c0dd83a102c2 0x2e8c3288688834b)) (q (w 0x222c0d2810708a2 0x1e845d081ef0f62 0x3e400284791042 0x1a407b83ff0152) (w 0x69602381c10f2e 0x9ba10dc0f70489 0x1f9209dc13b08b2 0x4a404e84c306e2))))) (q (q (q (q (w 0xe840b080a1013b 0x5d41048779020e 0x2e843d8813b034a 0x3c10d87a10496) (w 0x7c407c80050376 0x11c3cb80f706a6 0x4ee0e080a900d2 0xc84050809d12c1)) (q (w 0x6ec3d0824b02c2 0x2761d080f7000a 0xc042eb8aa70701 0x1ec404e81dd0692) (w 0x7c409d815503be 0x7043cb80f706a6 0x1a4007804701f2 0x2c2023c4790152))) (q (q (w 0x19417e409d9502 0x41a032c265139a 0xf6a058c03b0ace 0x3de12e82e9064a) (w 0x41c2b381550be9 0x2e8426087b081f3 0x4ec26087a08277 0x1a408380a901f2)) (q (w 0xdc4173809881f3 0x1f140b981ef0c96 0x63c08a80e50666 0x1740d4878d0142) (w 0x92c190816f00aa 0xec0618821105a 0x6ec5a483a102d6 0x2a402380f908b6)))) (q (q (q (w 0x1fc3c6409980d2 0x64449e806f0472 0x1fec2e581b880df 0xec03780c281f3) (w 0x116c5a483a102d6 0x21ec3d4406f8376 0x129c5ba4115820e 0x1afc2cd8c068277)) (q (w 0x226435184cf098e 0x10d42f685f9140a 0x5b411c897882c3 0x1ecc1a582890702) (w 0xbb409d87ad02c2 0x16343bf82e705ea 0x140408385e901fe 0x10d4007806f022a))) (q (q (w 0x5bc52e87b082df 0x5be007806f020e 0x5c209dc13b0f2d 0x5020b8c4a7034e) (w 0x5c43d9817f141e 0x1dac0b04141801e 0xbb40a084ff0bda 0x16343bf82e705ea)) (q (w 0x3fe2f481bb01fe 0x296415b81d50291 0x129c0728185040a 0x4ec1a480ff0f62) (w 0x41c08a856702de 0x2bd2037c00f00de 0x53c39782e70eca 0x3fe1ce80310cc6)))))))) (q (q (q (q (q (q (q (w 0x1524280817f0f2d 0xdc436e411582da 0x2a4023806e8277 0x2dda037c09900d2) (w 0x3f204cc265018e 0x2c064820f029a 0x130457f8099001a 0x2ddc05687a8801b)) (q (w 0x238204cc26500ca 0x10d43e28a9d02e6 0xa2c10782e701ca 0x20b412587a9015a) (w 0x26613288670132 0x26402680b10211 0x23a204cc00f001a 0x1400680990956))) (q (q (w 0x6d40508152801b 0xc0c13289d50516 0x3c26684470b1a 0x33a04cc2650202) (w 0xba058c265027e 0x2d3c08340998132 0x8c404c82650202 0x2b40ad4099801e)) (q (w 0x3408080990f52 0x11c037800504ca 0xe4034800f0152 0x222c44a8972801b) (w 0x191a023c58d0bc2 0x2f842cc83c3118a 0x1c1c3a081e50b5a 0x6d40e480470d22)))) (q (q (q (w 0xd5430689750562 0x273446080bd05ce 0xb544d6810b0196 0x404316858d001e) (w 0x20bc3d5824b04ca 0x1be42f800f0162 0x42c02680bd04a9 0x9943d582d50982)) (q (w 0xa32026c06f10de 0x159c42a406f874a 0x13443680998076 0x2745bb404d90be) (w 0x83a04ec26501e2 0x1943d580ed015a 0x3c0268479013a 0x3a45fc812c809b))) (q (q (w 0x1960c884a101da 0x13441e9842b160d 0xf1c22f85830106 0x19442f81a1088e) (w 0x198c39886e70e02 0x6ec43488410742 0x145d0882f0bd2 0x1eaa026c7ab009a)) (q (w 0x21b401d885f16ba 0x297442a404d809a 0x3401c8069009a 0x13601c800d0f56) (w 0x3402682c50f55 0xf22006c0690072 0x15c10140398742 0xe84372872f079e))))) (q (q (q (q (w 0xe840dd80f8809b 0x137c279822e80cb 0x20e1f78ba280d3 0x17d404ec2cb0f65) (w 0x2b612585ac8153 0x2a4254819d10dd 0x12054c7b310ce 0x198a058c0a900ca)) (q (w 0x7fc34f808f0e66 0x3412d8875037e 0xa8437740bd8376 0x1cbc380820b0b06) (w 0x1ab4357888f0dca 0xe8415780bd0d52 0x1412d80b10976 0xbc22385e30152))) (q (q (w 0xc43385f10076 0xbe43a800d0526 0x2a6356872f0cc5 0x272c4b640b18742) (w 0x64408f80550cc6 0xbc42c38837089e 0x7fc05080a3014a 0x2c4287837b037e)) (q (w 0xe840dd87b30942 0xbc43a82930006 0x2c600685eb04b6 0x23cc4fc859f17d9) (w 0xca40b982b507b6 0x45c06580e70f9e 0xabc329818f0e6e 0x15c05080a30f2a)))) (q (q (q (w 0x19402a805d00b6 0x21d414980030642 0x2f612581bb04b6 0x58c3ca82e703a1) (w 0xd7429e8ae906fa 0x244c25084eb0326 0x92c05e886f143a 0x1ecc5d284a1106e)) (q (w 0xbc05888790742 0x19f401740b1801a 0xbe3d980b1000a 0x2c612d81bb083d) (w 0xbc42e80bb0f65 0xfc02f8398817b 0x1ec5ca405f822e 0xeac0188ae9063a))) (q (q (w 0x17c61e810d0d8e 0x5cc0ba87cf0f2a 0x21e4260875f02da 0x114c22a80050ffa) (w 0x21bc3d984a708e2 0xbc42e80bd106e 0x2f459888670ace 0x11c2064c02f10ba)) (q (w 0x33e25382cb13fe 0x2f406480e58f66 0x2f6017803710ba 0xbc42e803701c9) (w 0x326017885d018e 0x20dc5d0810f10f1 0x21740648005017a 0x217441b8407005e)))))) (q (q (q (q (q (w 0x2f60648005005e 0xbc42e844f143d 0x113c2fa40c986ce 0x11a439e8b0281cb) (w 0x1b843a0808f1622 0x90c17a82ed0e66 0x6ec2c6877f0cc6 0x23e12d84350be2)) (q (w 0x217443a800d10f2 0x4c400440e9805e 0x324437827101d2 0x1ecc33980ce8193) (w 0xdc42e80c9000a 0xb241a14037805e 0xdc25387b28193 0x2f41ce802f10ba))) (q (q (w 0x33e1b380e4806f 0x396017885d0932 0x2a60dd80a90a1d 0x2f401b80e510cd) (w 0x222c44a8b04806f 0x1205ec58d0bc2 0x20dc1eb8ba1013a 0x217401b846d0bea)) (q (w 0xdc23680cf005e 0x113a01bc02f10ba 0x13043d9409d86ce 0x276017885d013a) (w 0x33e228849908dd 0xf74002813d0f65 0x27441b802f10ba 0x26e459c86f6813b)))) (q (q (q (w 0x1043d980af017e 0x27443384510932 0xbe017803710ba 0xb201bc083163d) (w 0x2dfa016c01107de 0x16ba04ec5550e36 0x5fc39f837f0472 0xe343cb840f0b36)) (q (w 0xa4c001831f0676 0x166c2d540bf8f5a 0xa92072c435005e 0x90410e817701aa) (w 0x23dc343859d0b5e 0x1c8c2a480e507a6 0x1dcc3ba86bd0e8a 0x133c05f8b890eee))) (q (q (w 0xa4c0018899098e 0x13fc3d6800d0be2 0xd9c21a802f0bf2 0x8fc0628148817f) (w 0x75a062cb3b17aa 0x16ac2e2873f1156 0x161c4b6407d80fa 0x47c0df81ff00aa)) (q (w 0x28c0528699136a 0x2a439981910142 0x1412d81bb0cca 0x21a41d0858d0cfa) (w 0x3414985e30006 0x3ac0a440e5859a 0xb3450e80e481d3 0x15c1578b9c81cb))))) (q (q (q (q (w 0x7fc2c3896d130a 0x1ccc34c89b5037e 0x2a42b780a3014a 0x178c14980030b1a) (w 0x3b60dd83a104b6 0x1eac1b280f1800a 0x39600680e50f5a 0x394250849d0f55)) (q (w 0x1d9c2618be281cb 0x341b3886901da 0x3e6072885f088e 0xb3416487ad01e1) (w 0x1fda078c00d0bea 0x81c4b08aa303e6 0x4dc13380a1082a 0x178c14980030616))) (q (q (w 0x163422383a10f36 0x1eb407680050592 0x3407884a90f52 0x16ca072c0f901ca) (w 0x13dc213887f071e 0x1dbc27281d90aba 0x1dfc17382430e82 0x52a078c58d0bde)) (q (w 0xfe44d880f98646 0x10642ae8787007a 0x139416e809f03b2 0xf625182e7070a) (w 0x1ea406a85bf00dd 0x1d3406784f70f2e 0x171430e84c30aae 0x1da4332856b073a)))) (q (q (q (w 0x1ab44da888f0e5e 0x128c3d6837b0d52 0x6ec12d858d0bc2 0xfe41a280f880df) (w 0x157428d8787007a 0xb7404f81d90832 0xbc03782e709ca 0x14251800d01e2)) (q (w 0x1e9c0cc8a1f0592 0x21ec42a403d978e 0xf6072803d0f56 0x2f1c5d2825f10a9) (w 0x10fc0db406f90f6 0x130c20c855d0f0e 0x172c4ee870108ce 0x1e8c05886ad0d5e))) (q (q (w 0x66404d83a10bd6 0xd9424e8913000a 0x3422d80c3143a 0xce450f409b86ce) (w 0x1eac04d87a70946 0xf601e80f500de 0x11d450f83fb059d 0x128c006829309c6)) (q (w 0x121c0c5879680df 0x185c5f085c91546 0x1b4444888950e8a 0x5b456886cb0d9a) (w 0x1204dc58d0bc2 0x1e1a04fcba1018e 0x2c620c855d07e6 0x65c3df89cb0cc5))))))) (q (q (q (q (q (q (w 0x26c173828f036a 0x1774229839d0162 0x2cc423884770f52 0x2e84002800d013e) (w 0x1bc3d884e50946 0x2bf4053406f8f42 0x26ac10386770c26 0x235444587090a16)) (q (w 0x1ddc3b787710d7a 0x223204fc4470bc6 0x1e5c19480d50086 0x10e2f884f70a52) (w 0x150c3c3831f00e9 0x1564213843d087e 0x26c3b384c30086 0x28d43d48779088e))) (q (q (w 0xbc1d0858d093a 0x10e006824b07ca 0x190c2cc85f70031 0x1f743cb40198c8a) (w 0x2f841948779084e 0x1b343a0836d1086 0xbc1d0804304a2 0x1634125800d07ca)) (q (w 0xcac193847a8087 0x29e24e87a88137 0x28cc26181f30aba 0x15c06c86030ece) (w 0x72c0f4829b00b6 0x34149800308f6 0x1024213858d0f5a 0x14340bc40b18862)))) (q (q (q (w 0x4e434d88f70d02 0x2a8c0cb80b11822 0xa4c00188430862 0x1dbc34886b51742) (w 0x2f84204809b06e6 0xbac3a080ad0b1a 0x1bc3d3804305e6 0x92c3d8800d0f5a)) (q (w 0x1eac366803d0f42 0x24cc2ce83768137 0xa4c00185ef0656 0x76c01c40b18496) (w 0x1d0c35e8957053a 0x10ac2068be10e96 0x157445980a68073 0x65c1e1842702f2))) (q (q (w 0x7a45f0884306e6 0x1d1437d86cb05be 0x1ae435d889113ba 0x11ec34081cb053a) (w 0xa4c00180390d42 0x10c17582f30496 0x13442618663069a 0x15a42df85cd017a)) (q (w 0x1eb444a80b10742 0x178c2c687a1001a 0x1eac03787a70f62 0xe604d888b007a) (w 0xe418f832910d5 0x2254058802f0b32 0x1bc3d387b10136 0x343d6803d0f42))))) (q (q (q (q (w 0x10fc13a40398f56 0x14a40c087870ab2 0x1d46228797080a 0xc18f83270652) (w 0x29e26187ad0526 0xa7402280d9054d 0x1d2c35e80a7053e 0x17342df8039015a)) (q (w 0x2f43318569037a 0x2254058802f0742 0xbcc175809b1116 0x178c5d0858d0086) (w 0x1e843d6800d0f62 0xf43d5806f0f4e 0x12742918c328073 0x16742cd81108087))) (q (q (w 0x18dc19a85c50bfe 0x22ac149800311de 0x116366888b0d96 0x2a8c31580510265) (w 0x1e8411683190ef2 0xb3c48984eb0f2e 0x12740068293143a 0x10e03780c30086)) (q (w 0x22842908bdb1239 0xcac02140519226 0x28741678051005e 0x1eac03780390186) (w 0x8400682930f42 0x44c2ab4039807a 0x10e0c383370a46 0x20b401d85671055)))) (q (q (q (w 0x10e41784a90086 0x10fc3c2858d1469 0x157420c851d15c6 0x130c22e40518aae) (w 0x12a40c383a100a2 0xfcc13d4051888e 0x9ac05d84a50832 0x14441581af09ca)) (q (w 0x68a028c1870952 0x9ac05d814f01fe 0x1be0dd877f05ce 0x14601780511059) (w 0x114404dc0ed1055 0x1440fb88e708c2 0x20bc3de804301ea 0xbc195833b1062))) (q (q (w 0x2b8a021c31f001a 0x24c42ab83d107ea 0x312a028c1870a52 0x1c2a00ac4a9002a) (w 0x29e44183a10452 0x1e14053826b1055 0x17c427b83f3087e 0x220a053c521105a)) (q (w 0x20ac2c683a1183a 0x130c27384e101ea 0x17c406a80a70aba 0x5427b8521105a) (w 0x56254800d15c6 0x52053c5a31771 0x1d402887bd0326 0x1f0a028c0a70952)))))) (q (q (q (q (q (w 0x3d403ac03b0ace 0x148429487c51742 0x3d41788018814f 0x12f400280a7158e) (w 0x3425480510652 0x26442f4051863e 0x2e8407a8adf014f 0x3d2056c4bd000a)) (q (w 0x217c42a803b1742 0x2c6456a84808163 0x94427b86910e0e 0x2e455982e70032) (w 0x130c0f989251466 0xb2c1d087670b1a 0x3d412580b1000a 0x21542f8803b088e))) (q (q (w 0x2b425084a710be 0x21a418f82930006 0x3441783290f8e 0xe4010804300a2) (w 0xd843a74019807a 0x189c3ac859709be 0xa4c0a8856305ce 0x2e8407a8605001a)) (q (w 0x168c3894043905e 0x1d6417f84df12b6 0x2f3c10a83db05ce 0x181402187c7015a) (w 0x96c1258ba101ea 0x20bc2fa82cb000a 0xe841284043801a 0x3d444686cd0b1a)))) (q (q (q (w 0x14642f88550076 0xa740f5805b0b0d 0x22444b380ad8a16 0xa4c00186cb0d9e) (w 0x184c51a40b18be2 0xe8c342845f02f2 0xa740e585870d46 0xa4c001850b090e)) (q (w 0xbcc2f184470be2 0x21440bc40d985d6 0x161c351833f0d0a 0x78c02d805d0396) (w 0x1aec4ee86fb03d6 0x225401180d90d72 0x178c149800311aa 0xbcc17580b106e6))) (q (q (w 0x1a4405640238496 0x96412580230d6a 0x2e41488b9b036a 0xbcc17580050596) (w 0x3d402882e705e2 0x217c42a85f10076 0xc02184a1094e 0x6401c80210526)) (q (w 0x3401e882f10d2 0x27c60482b28047 0x217c42a81b50cbe 0x19f409e80b90522) (w 0xb9c17880050596 0x6401c82930006 0x17e400685ef10d2 0x8c01e802f105e))))) (q (q (q (q (w 0x20bc006824b07ca 0x10e011802f007a 0x143c065805505c5 0x14612d851116d2) (w 0x92c1b9816d03f9 0x2ea414f405b8596 0xb2c02d80cb043e 0x17bc2508051000a)) (q (w 0x146125837302da 0x1af434c89b5014e 0x16e00687770daa 0x7d40fc83e3136d) (w 0x13cc0a28713025e 0x1e3c0ae806709be 0x87c07087c70266 0x5b4082810d009e))) (q (q (w 0x27e417824b06e6 0x2eb447b81ab03f5 0x17142ff859d0b36 0xcd431a86370b6e) (w 0x29e2f782930006 0xee42ea8b5f0e25 0x12841708493091e 0x47c165809e815b)) (q (w 0x4cc3c78061016e 0x2b4073821f0f8e 0xdcc0b680a709ee 0x224444587450d96) (w 0x3443486b50d72 0x217c250805b05ce 0x20bc017824b0132 0x1412c8bdc80c3)))) (q (q (q (w 0x32c10f8511053e 0x734092409f8bde 0xbbc4c286b30a1e 0xa4c001825b05d2) (w 0xb9c05640b18496 0x3665d68b0c815b 0x1b5434c89b500a1 0x166c0d580d90e66)) (q (w 0x16dc2e285ff0b3a 0x13dc19a86350c6e 0x21a41498003015a 0x34173809f0bde) (w 0x16c04c885f00c2 0x217a028c82f005e 0xda400280990cfa 0x1441b686cd1222))) (q (q (w 0x3d4417824b001a 0xe401e80230086 0x1ebc2ae40238032 0x2c4042404389c6) (w 0x23bc3bb8699136a 0x78450485f70afa 0x155c2ae84f7084e 0x13ac2f5824b0bde)) (q (w 0x58c275884480a3 0x1441ed82e706be 0xbc0c980430496 0x12a4307838b04b6) (w 0x744d34051801a 0x138c00880170036 0x78429e405b89ce 0x244c30288a100b6))))))))) (q (q (q (q (q (q (q (q (w 0x105c558405180a2 0x3a4172405b8b46 0x2165d0800480c3 0x6402880f5097a) (w 0x6601c80230952 0x12a42ab84e50135 0x1ef2028c1931062 0x149428d8529002a)) (q (w 0x8c006819300a2 0x5601e80190072 0x22ac1218a131055 0x1463bf858d0ede) (w 0x266418809b0019 0x64c04c84e500dd 0x8c00c8015005e 0x1200ac03d0072))) (q (q (w 0x12a400a806f897a 0x245200ac0390046 0xb9c3c2875b049a 0x2b8c1d08163087e) (w 0x78402186071056 0x2f240c9853d0832 0x20d41c581bb0952 0x8c2548019002a)) (q (w 0x2ffa00ac03d0072 0x664ad82350b46 0x162c1bd82330cc9 0x2ffc3ac88a705ce) (w 0x64298852b15c6 0x2af200cc00d04b6 0x1fa402a82e7176a 0x8e027817b022e)))) (q (q (q (w 0x25741dc8423033d 0x181c2e985f70a76 0x1ef4129833b1032 0x13dc09d84c30046) (w 0x10d40dd825b0a7e 0x194050803b105a 0x1dbc39783168073 0xb9c1bd875b0d5a)) (q (w 0x8ac3c2818f0fd2 0x8c3de85070676 0x17a412d82930006 0x1ef2011c5ef0376) (w 0xee42838493009e 0x8c2618bff0276 0x28400c802f0072 0xec1d0882d00ca))) (q (q (w 0x342fa84bd0042 0x6600a84350376 0x20ac2b381591059 0x6641a838b0032) (w 0x2e8c05780cd0729 0x8e2288b31019e 0xda01cc25b0769 0x20ac05d84510ca2)) (q (w 0x224c3de80e71692 0x17e425e800500a2 0xf600680150032 0x20b4021c4ff02c1) (w 0x1dfc17a82ed007a 0x12f400285e10b1a 0x20c400682930006 0xd201ec0150032))))) (q (q (q (q (w 0x11843c28a790306 0x23c1d68a35000a 0x20c400682930b1a 0x6401e839d105a) (w 0x118406f4035802a 0xd41d5808f000a 0x5400c8831001a 0xd61ce882d007a)) (q (w 0xd4027c1691055 0xd641680150032 0x13bc23d840515c5 0x11cc23b823d08a6) (w 0x1d0405d85b30b56 0x20ac17a82ed0486 0x20c400680ed0efe 0x36c08140518b1a))) (q (q (w 0x17743b0800b0236 0x29c406080b501be 0x1184027800d0526 0x10d401a8051000a) (w 0x5400c860f105a 0x9a44154035807a 0x142047c9cf009f 0x23c0028015086a)) (q (w 0xd401e8019002a 0x13744c88b2680a3 0x20ac050802308a2 0x3412d80ed0152) (w 0x30448c40239062 0x8c002804f08a2 0xbc00a80190042 0x1441ce8035007a)))) (q (q (q (w 0x18407082e48033 0x111c04580268047 0x129c416882b0076 0x6600a80190942) (w 0x2de40e28b1d0e35 0x130c279831f09fe 0x1d5c3648383005e 0x216c3f385f10626)) (q (w 0x5400684a702aa 0x640988191059a 0x1e340dd807e804f 0x18242428415000a) (w 0x1b2427981c50bae 0x64449e83130472 0x5ac01d83a10fd6 0xb3400a802708b6))) (q (q (w 0x1d92013c019174a 0x2041088411009a 0x16341d081b30116 0x218401ac435099a) (w 0x542538ba510a6 0x286c1848a18807b 0x13e0b48014809b 0x5b40cd8a9b137d)) (q (w 0x24240da80c880a3 0x2a6c5b587411572 0x163413884a70f16 0x1fe026802e80c3) (w 0x1fc040c4ff167d 0x13c2c6805100c2 0x178401e82cd0256 0x9c21a800f094e)))))) (q (q (q (q (q (w 0xba028c0150032 0x163402140619436 0x2a6c02e88fe8087 0xbb402180610f16) (w 0x215c3bf82e705ea 0x6416682930006 0x3400a8435001e 0x5a40c880270b1a)) (q (w 0x129c2f0803d002a 0x1440028019004e 0x2342007c0190262 0xbc08a85b3118e) (w 0x10c35a871d0e82 0xb9c17682f50486 0xa4c001858d0efe 0x1ec42f287ad001a))) (q (q (w 0x17d416480050012 0x3c3d08015086a 0x45411c89bc8013 0x22c200cc3830702) (w 0x1aec3bc85010e46 0xd4446384150f2e 0xbd405f8019068a 0x16343bf82e705da)) (q (w 0x1412d85f3086a 0x543d0879b001a 0x159c3d885e10012 0x1e5a004c00f0f4e) (w 0xcfc27b85011292 0x223c4ab81e7003e 0x1d0439f8743112a 0x258451a85b3074a)))) (q (q (q (w 0xc0268779152a 0xb243cd87ad0526 0xa3200cc58d086a 0x6243cb850101aa) (w 0x1d1435385b3152a 0x1c84445888f12ae 0x45438e871b0e3e 0x163421a85f10f5a)) (q (w 0x130c185817c803f 0x6600f8018804f 0x9c00c8081005d 0x2421a858d003e) (w 0x1e9c2b387b10bc2 0x5400787a1001a 0xec0b487b08013 0x2600780150012))) (q (q (w 0x114426180c70285 0x29dc3d040198f52 0x543d6803502aa 0x10200fc00f0012) (w 0x1d8c050872d0d16 0x17842fc80ef035a 0x1e1a013c1bb0b1a 0x14ac10c814b0802)) (q (w 0x2cc0e3806b0646 0x221c1a28351000e 0x26441c280370106 0x243d484510f36) (w 0x1e00787a1032a 0x1e5c2618b3b048d 0x1c0178893004e 0x16cc11c8a95032a))))) (q (q (q (q (w 0xb9c12187410ede 0x114400f80050efe 0x163401a87a702aa 0x1ea43d087ad001a) (w 0x3c00a84350012 0x2403c87a8800f 0x7e00787a10f62 0x9d2013c2c910ed)) (q (w 0x18ac3f4858b032a 0x1403280a10626 0xe843d087b1004e 0x3c003801f0f4e) (w 0x15c36080fa804f 0x1b844cb8abd080a 0xc0dd806506e2 0xf626183a10526))) (q (q (w 0x141c4b082370f2d 0x1b8438e8545157a 0x208a020c4350f36 0x1e241648041061a) (w 0x9c261803d000a 0x1ec400f87a70742 0x1e8400a800d000e 0x1132003c00f0012)) (q (w 0xbcc284400988a6 0xc55283730492 0x4d2007c24b0526 0x29cc2a287870bee) (w 0x92c0be84c309de 0x1c8c5d080050bc2 0x163421a8be10e92 0xd43d380071192)))) (q (q (q (w 0x190200fc0150f5a 0x1e941ab85a50bee 0x7c17383150606 0x4c017800f02da) (w 0x2254455872313b6 0x1cfc3a487970daa 0x2f8404e874b0e82 0x17842c68005086a)) (q (w 0x541b380211742 0x1ea400680070f5a 0xb2c53c80de803f 0x2a3c1b94027894e) (w 0x34194824b0b1a 0x10600a800702e6 0x37c060804b1301 0xb2c01a885302aa))) (q (q (w 0x1043e28ba1000a 0x7c003801510c2 0x10e2ee847e8083 0x1e2c17381751549) (w 0x524140802914f2 0x1243b080dd0bba 0x140bd811f0232 0x7c00380151742)) (q (w 0xa6020801502d2 0xdb2024c1690f15 0x2cdc14882e71732 0x13602780408097) (w 0x2ae417384c3024d 0x308a023c58d008e 0x11c0da804b0b4a 0x1b544558013005e))))))) (q (q (q (q (q (q (w 0x2f843a587410e7e 0x12402c804d086a 0x10400a83670042 0x92c00f84a7001a) (w 0x1c5d080050b1a 0x215c4ed800e8027 0x133436a88950e46 0x2db43a587410e92)) (q (w 0x16340098175049e 0x1c02085e1002a 0xa400f84a7001a 0x2e8405c8004801f) (w 0x3e00f8007001e 0x7c00782cb0109 0x10d404e400f800e 0x5400380410027))) (q (q (w 0x129c0214029801a 0x10d43e183ed137e 0x1f241258aa5006a 0x2e8400282cb0052) (w 0x7c00a8007001e 0xd43e140298b1a 0x5cc1d787c9004e 0x3c5d0800502da)) (q (w 0xa400f8015000e 0x7e0428006801f 0x11cc3a0839d0179 0x2f8400c80c708a2) (w 0xd421a87a702aa 0x1c00a87ad0b1a 0x19f400f800f08f2 0x1b5a007c00f003e)))) (q (q (q (w 0x216a00cc4570a56 0x7e05080bb00ca 0x45c58f84550129 0x34c0658793007e) (w 0x8ea013c4ff0d6e 0x1b441cf84fd09f2 0x10dc190817501a6 0x45c02f80550f26)) (q (w 0x6ec43882930006 0x5ec2f886b30496 0x51a014c0130f9a 0x191c5c2831f0fbe) (w 0xf542d185370b4e 0xa40658bdf005a 0x96c14985d508aa 0xa600987cd0be2))) (q (q (w 0x1ec46e822700b5 0xc4190805d0f26 0x14dc0058281073a 0xa401b8b1f08e6) (w 0x1f340bd8027005e 0x5ac43280090026 0x6ec1b380210526 0xcc002801f0496)) (q (w 0x540068007001e 0x263402289548013 0xbc073832b0f9a 0xdc1ce89910ca2) (w 0x92c2f48451140e 0x3c0198005003e 0x2400a800d000e 0x23cc0e58bec804f))))) (q (q (q (q (w 0x1f34194817307b6 0x63c08b80cb01ce 0x15402b86530f26 0xc8405180a50112) (w 0x9c42d83a100ca 0x6ec125801f0012 0xcc438800504b6 0x1c00a82930006)) (q (w 0x229a004c00f001a 0x70c2c5801109e6 0x16fc30285690032 0x96c288829f005e) (w 0x7e00680070776 0x9e01785070089 0x38400e801f0715 0x2400780cb01d6))) (q (q (w 0x224400680070652 0x7e366888b0d96 0xac2ee8b3900c5 0x46408d828b031e) (w 0xa6165831914b6 0xc6c18381d31445 0x5c2ec875912fe 0x5e12b83bf1672)) (q (w 0x7400d80390eb1 0xbc12b8531002e 0x8401184f7008a 0x24006800706ce) (w 0x6e2f486cd1222 0xdcc36689110071 0x42016c32902e6 0x9c12b87590386)))) (q (q (q (w 0x142f4801b005a 0x5cc1b9801f0052 0x3400380150652 0x59413e401b8012) (w 0xf6c19080a3014a 0xc12d81bb00ca 0x7e19585ef0526 0xac1908121023d)) (q (w 0xa452d87c1036a 0x9e00480150596 0x1b407084f31139 0x640e187c10022) (w 0x1dec5f98605022e 0xc84044802f00aa 0x140dd8065003e 0x6c3e487c3004e))) (q (q (w 0x240068007002a 0x134a00dc0070496 0x4742a58549095a 0x5cc21a83a1073e) (w 0x1b4c3a2872315a6 0xca40b983730da2 0x3400a82930006 0x9e003824b001e)) (q (w 0x6c01383a10f85 0xb2c18c8ab28037 0x9456688f6804f 0xbc2f7832b0c3e) (w 0x2f842c5858f11da 0x2244455874b1602 0xb9c17782e91116 0x1aac348868f0d32)))))) (q (q (q (q (q (w 0xc12581bb16d2 0x17a400680070526 0x154012c015086a 0x5ec0148117000a) (w 0x1a54004801b01ce 0x10cc439401b8012 0x16dc2e285b30ad6 0x2b3447783350356)) (q (w 0x166c455888b0e8a 0x1b34368857d0b3a 0xc1b986390d96 0xcac2f7824b0526) (w 0x7e1d0801e8053 0x187c47785c507e1 0x1ab4455872f159a 0x1acc28784f70d52))) (q (q (w 0x96c2f481bb01ee 0x2e405b80050046 0xa4c00185ef0656 0x28400683670042) (w 0x1c12580150036 0x2dc00b801c8047 0x1c1b380210156 0xbc0e185f5020a)) (q (w 0x5e00d80090046 0x12ca00dc06510a5 0xbc27b832b014e 0x1a404688a701e6) (w 0x162c03b8053077a 0x1740bd85b30f16 0xd6403a88af086a 0x72402a801b0076)))) (q (q (q (w 0x1d1414281eb1602 0x224445589dd0e5e 0x6ec28786a90d5a 0x140a4825b0bd2) (w 0x92c05c80ab016e 0x2841b3853f0526 0x3400a80070176 0x235a00dc009002e)) (q (w 0x4a40a2806902be 0x1adc0178bcf12fe 0x1e2c06588af00ce 0x9402a805d022e) (w 0xec00983670042 0x5ec0068015000e 0x47c01588ae803b 0x144a18a5b0232))) (q (q (w 0x4c03a817b003a 0x3400380150076 0x2f8200ec0090036 0x23b4599858b0e82) (w 0xb45e787c48047 0x7c017802312fe 0x10d412583a100de 0x5400e886110a6)) (q (w 0x3400383670042 0x6c0c680170012 0x130c41140098012 0x1d045f980b91566) (w 0x28d40e782cb0632 0x421a800517c2 0xe8429f824b0126 0x1284253816b02aa))))) (q (q (q (q (w 0x1c006800f0012 0x1c40124001802a 0xa4c00183db0246 0x35c068885702ce) (w 0x5435b825b0656 0xec0dd800d000e 0x3c25084a702d6 0x227a00bc0070496)) (q (w 0x55c5bc8b870196 0x245c01380e30986 0xa43c5816d1212 0x5c0028943121a) (w 0xec0b384ff00ea 0x1c00a832b0002 0x1284253816b001a 0x296a000c00f0012))) (q (q (w 0x259410088ed0426 0xc140098075179e 0x8400a80051286 0xbc006800706ce) (w 0x129c0b5803b0002 0x5e00780090942 0x834034807b010d 0x23b42cb8627042e)) (q (w 0x5ec3c58bcf12fe 0x4c02a805d00ea 0xd9c0108015004a 0xbc302800d000e) (w 0x12840b5803b0002 0x5c00484a7001e 0x2f3c0b987c48027 0x8c173897f0c96)))) (q (q (q (w 0x8400a824b086a 0x4017800706ce 0xe8400784a702d6 0x24250801302aa) (w 0x10d418c8022802f 0x5541d08017000a 0x5ac000802f0026 0x5400484a1094e)) (q (w 0x3ea000c00f000e 0x255c2818b2b0db6 0x150c36780450b1e 0x179c149800306da) (w 0xcac21a824b0742 0x1b540d888228013 0x1b6c07d86e90dc2 0x92c1d085031656))) (q (q (w 0x8942af86ea8027 0x1af44ab87450122 0x1dbc3b887730392 0x1804169895d0eee) (w 0x16742cd82fb04c2 0x16442c780130b6a 0x142f382930006 0x73c19585ef0742)) (q (w 0x2600484350496 0x255c56e84cb03d9 0x1d0c2cd88d51046 0x245f0807d0e82) (w 0xe842f382930006 0x2f42001c435000a 0x18ac31289970baa 0x73c3cb80c30b16)))))))) (w 0x10d41258023005e 0x1e9c1d083190be6 0x43d88015000e 0x9801e)))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,153),(1,255922914744621838423152685994826382368820),(2,1474612),(3,64),(4,116560649166957),(6,54),(7,125),(8,119860593524869),(10,96),(12,1148555358631559383),(15,314468810091757569503306096688),(16,1573027),(17,77078355899657371479736385),(22,57125323937905744063889439),(23,2080894),(29,16979255381),(30,626464458638183222217122701365),(57,552186244921855674144104005766),(75,999920077985456290),(90,118761551470739),(97,139102583947416),(98,9335025397028341039263),(103,120960709206212),(225,140202229817551),(282,1148557008100360354),(297,1144037465621373086),(407,9224371954733737984178),(470,13691822212),(691,16980287575),(808,972895731106570390),(812,1878060424416108612),(874,3547457),(940,140204712763580),(963,119860593524888),(1093,3416421),(1109,3383679),(1143,14093884496543291547703),(1172,1139528917520588948),(1260,14564368470),(1423,972894631594459268),(1432,120960709206164),(1489,990910679573217413),(1520,202317387923521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1510869 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x15a42a085c511dd 0x222c32c88ab06e6 0x1d2c3a0873f0daa 0xcac001800917c2) (w 0x10d418c8023005e 0x1eb400680070496 0xec1d085e7002a 0x3c00087b10f4e)) (q (w 0xb43cb4003800a 0xbc01182350a6a 0x92c21a803d003e 0x30c1d0803b0006) (w 0xd9c01080150f4e 0x1ec43d6800d000e 0x1942001c001001e 0x2c008832f00e6))) (q (q (w 0x2cc458f84db0c42 0xa1c05a82831252 0x3414985f5059e 0x11444ec800706ce) (w 0x3c3d885670f52 0x94a002c0030002 0x33c5d183ad018a 0x8400a853f012e)) (q (w 0x1ea4228800706ce 0x1ec4001856713b2 0xc2788001001e 0x1e000800f0f62) (w 0x1d640e180190f0d 0x1ea400280070c0a 0x1ec4001856713b2 0xf0002)))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h36 h44 h50 h56 h64 h78 h115 h116 h122 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have good : Claims4 f s1510869 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u57 Z3118 57)⟩,⟨Z358,(R Z1314 u28 28),(R Z2193 u44 44),Z3470⟩,⟨Z563,Z1530,Z2389,Z3713⟩,⟨(R u78 Z807 78),(R Z1654 u128 128),(R u37 (R u21 Z2720 21) 37),Z3901⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4059,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),(R u101 Z1997 101),Z3194⟩,⟨Z459,(R Z1365 u28 28),(R u124 Z2259 124),Z3522⟩,⟨Z618,Z1554,Z2414,Z3761⟩,⟨Z823,(R u50 (R u36 Z1726 36) 50),(R Z2832 u51 51),(R Z3925 u12 12)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4085,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u56 Z1192 56),(R (R Z2058 u100 100) u120 120),(R (R Z3259 u123 123) u128 128)⟩,⟨Z501,Z1426,Z2325,Z3598⟩,⟨(R u78 Z715 78),Z1580,Z2439,Z3827⟩,⟨(R u50 Z903 50),(R Z1813 u100 100),(R u57 Z2921 57),Z3968⟩⟩,⟨⟨⟨Z178,Z4127,Z178,Z178⟩,(R u57 Z1248 57),(R Z2139 u44 44),Z3337⟩,⟨Z542,(R u85 Z1487 85),Z2366,Z3653⟩,⟨Z763,Z1600,(R u50 Z2547 50),Z3875⟩,⟨(R (R u20 Z1010 20) u28 28),(R u101 Z1896 101),(R u57 (R u50 Z2951 50) 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4040,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u121 Z3138 121)⟩,⟨Z401,(R Z1336 u122 122),Z2203,Z3500⟩,⟨Z597,Z1537,Z2394,Z3719⟩,⟨Z811,(R Z1658 u128 128),(R u101 (R u85 Z2746 85) 101),Z3905⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R u36 Z2016 36),(R Z3209 u122 122)⟩,⟨(R (R Z481 u12 12) u14 14),Z1370,(R u124 Z2268 124),Z3563⟩,⟨(R u78 Z647 78),Z1559,Z2418,Z3775⟩,⟨(R u21 (R u1 Z847 1) 21),(R u50 Z1732 50),(R u56 Z2862 56),(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4094,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u20 Z1199 20),(R u57 Z2070 57),Z3317⟩,⟨Z505,(R u124 Z1433 124),Z2335,Z3613⟩,⟨(R u78 Z720 78),Z1585,(R (R Z2460 u44 44) u64 64),Z3831⟩,⟨Z936,(R (R u36 Z1841 36) u52 52),(R u57 Z2925 57),Z3975⟩⟩,⟨⟨⟨Z286,Z4135,Z286,Z286⟩,(R u121 Z1271 121),(R Z2143 u44 44),Z3384⟩,⟨Z546,Z1501,(R u78 Z2370 78),Z3660⟩,⟨Z772,Z1608,(R (R u50 Z2562 50) u52 52),Z3879⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z1905,(R u57 (R u50 Z2955 50) 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u37 Z1972 37),Z3167⟩,⟨Z406,(R Z1340 u122 122),(R Z2220 u123 123),Z3509⟩,⟨Z604,Z1541,Z2400,Z3737⟩,⟨(R u78 Z815 78),(R u37 (R u1 Z1677 1) 37),(R u56 (R u50 Z2766 50) 56),Z3913⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4073,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R u56 (R u36 Z2023 36) 56),(R Z3232 u64 64)⟩,⟨(R u78 Z491 78),(R Z1389 u123 123),(R u37 Z2291 37),Z3570⟩,⟨(R u78 Z700 78),Z1563,Z2425,Z3782⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3938 u12 12)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4102,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,(R u121 Z2093 121),Z3322⟩,⟨Z528,Z1447,Z2346,Z3617⟩,⟨Z724,Z1589,Z2476,Z3841⟩,⟨(R u115 Z980 115),(R u37 Z1878 37),(R u57 Z2929 57),Z3983⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4158,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1288,(R Z2166 u122 122),Z3424⟩,⟨Z554,Z1513,(R u78 Z2374 78),Z3666⟩,⟨Z786,(R Z1630 u64 64),(R u116 (R u115 Z2623 115) 116),Z3883⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),(R u57 Z3015 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1128,(R u101 Z1986 101),(R Z3181 u64 64)⟩,⟨(R u65 Z437 65),Z1358,(R u124 Z2252 124),Z3515⟩,⟨Z614,(R u78 Z1545 78),Z2409,Z3756⟩,⟨(R u78 Z819 78),(R u101 (R u65 Z1703 65) 101),Z2806,(R Z3920 u12 12)⟩⟩,⟨⟨⟨Z87,Z4081,Z87,Z87⟩,Z1182,(R u56 (R u36 Z2030 36) 56),(R Z3236 u64 64)⟩,⟨(R u78 Z497 78),(R Z1393 u123 123),(R u101 Z2311 101),Z3577⟩,⟨(R u78 Z707 78),Z1571,Z2430,Z3823⟩,⟨(R u20 Z897 20),(R u115 Z1808 115),(R u57 Z2917 57),Z3964⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4119,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1235,(R u121 Z2106 121),Z3328⟩,⟨(R Z533 u12 12),(R u85 Z1475 85),(R u78 Z2359 78),Z3644⟩,⟨Z753,Z1596,(R Z2485 u128 128),Z3868⟩,⟨(R u20 Z990 20),(R u101 Z1891 101),(R u121 Z2942 121),Z3987⟩⟩,⟨⟨⟨Z334,Z4167,Z334,Z334⟩,(R Z1310 u28 28),Z2170,Z3449⟩,⟨Z558,(R Z1524 u14 14),Z2383,Z3707⟩,⟨(R (R Z799 u12 12) u14 14),Z1634,(R (R u115 Z2646 115) u123 123),(R Z3895 u12 12)⟩,⟨(R u85 Z1066 85),(R u101 Z1935 101),(R u57 Z3106 57),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4036,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1076,(R u101 Z1941 101),Z3129⟩,⟨Z359,Z1315,(R Z2194 u44 44),Z3471⟩,⟨Z564,(R u78 Z1532 78),Z2390,Z3715⟩,⟨Z808,(R Z1655 u128 128),(R u101 (R u85 Z2736 85) 101),Z3902⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R (R Z3205 u122 122) u128 128)⟩,⟨Z469,(R Z1366 u28 28),(R u124 Z2261 124),Z3524⟩,⟨(R (R Z639 u5 5) u14 14),Z1556,Z2415,Z3762⟩,⟨Z830,(R u36 Z1727 36),(R u115 Z2849 115),(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4086,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u20 Z1193 20),(R (R Z2060 u100 100) u120 120),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u78 Z502 78),(R u124 Z1427 124),Z2329,Z3602⟩,⟨(R u78 Z717 78),Z1582,Z2444,Z3828⟩,⟨(R (R Z931 u84 84) u114 114),(R u36 Z1825 36),(R u57 Z2922 57),Z3970⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4128,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u57 Z1251 57),(R Z2140 u44 44),Z3339⟩,⟨Z543,(R u85 Z1490 85),Z2367,Z3654⟩,⟨Z764,Z1601,(R u50 Z2551 50),Z3876⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1898 101),(R u57 Z2952 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),(R u37 Z1969 37),(R u121 Z3143 121)⟩,⟨Z403,(R Z1337 u122 122),Z2214,Z3501⟩,⟨Z598,(R u78 Z1538 78),Z2395,Z3721⟩,⟨Z812,Z1659,Z2753,Z3907⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4068,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1158 85),(R u56 (R u36 Z2017 36) 56),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u78 Z486 78),Z1373,(R Z2271 u100 100),Z3564⟩,⟨(R u78 Z648 78),Z1560,Z2420,Z3776⟩,⟨(R u21 (R u1 Z849 1) 21),Z1756,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 (R u20 Z1200 20) 56),(R u57 Z2074 57),Z3318⟩,⟨Z512,(R u124 Z1436 124),Z2340,Z3614⟩,⟨(R u78 Z721 78),Z1586,(R (R Z2461 u44 44) u64 64),Z3832⟩,⟨(R u20 Z941 20),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2926 57),Z3976⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4136,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u121 Z1274 121),Z2148,Z3385⟩,⟨Z547,Z1504,(R u78 Z2371 78),Z3661⟩,⟨Z775,Z1609,(R (R u50 Z2563 50) u52 52),Z3880⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z1906 37),(R u57 Z2956 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u37 Z1974 37),Z3178⟩,⟨(R u1 Z408 1),Z1341,(R Z2221 u123 123),Z3510⟩,⟨Z608,(R u78 Z1542 78),Z2401,Z3742⟩,⟨(R u78 Z816 78),(R u37 (R u1 Z1678 1) 37),(R u56 Z2767 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R u56 Z2025 56),(R Z3233 u64 64)⟩,⟨(R u78 Z492 78),(R Z1390 u123 123),Z2299,Z3572⟩,⟨(R u78 Z701 78),Z1565,Z2426,Z3783⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1770 36),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3939 u12 12)⟩⟩,⟨⟨⟨Z139,Z4114,Z139,Z139⟩,Z1222,(R u121 Z2096 121),Z3325⟩,⟨Z530,(R u21 Z1449 21),(R Z2354 u14 14),Z3618⟩,⟨Z747,Z1591,(R Z2482 u128 128),Z3854⟩,⟨(R u115 Z981 115),(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z3984⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4159,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1296,(R Z2167 u122 122),Z3428⟩,⟨Z555,Z1515,(R u78 Z2375 78),Z3668⟩,⟨Z787,(R (R Z1631 u28 28) u64 64),(R u116 (R u115 Z2626 115) 116),Z3884⟩,⟨(R u85 Z1061 85),(R u101 Z1932 101),(R u124 (R u116 Z3098 116) 124),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4054,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u101 Z1987 101),(R Z3182 u64 64)⟩,⟨(R u65 Z443 65),(R Z1362 u28 28),Z2253,Z3517⟩,⟨Z615,(R u78 Z1546 78),Z2411,Z3758⟩,⟨Z820,(R u101 (R u65 Z1704 65) 101),(R u56 Z2814 56),(R Z3921 u12 12)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4082,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u20 Z1187 20),(R u56 Z2031 56),Z3237⟩,⟨(R u78 Z498 78),Z1421,(R u101 Z2317 101),Z3578⟩,⟨(R u78 Z709 78),Z1572,Z2432,Z3824⟩,⟨(R u50 (R u20 Z898 20) 50),Z1809,(R u57 Z2918 57),Z3965⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z4122,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u57 Z1239 57),Z2117,Z3331⟩,⟨(R Z534 u12 12),(R u85 Z1478 85),Z2361,Z3645⟩,⟨Z757,Z1597,(R Z2486 u128 128),Z3871⟩,⟨(R u20 Z992 20),(R u101 Z1892 101),(R u121 Z2943 121),Z3988⟩⟩,⟨⟨Z335,(R Z1311 u28 28),Z2188,Z3460⟩,⟨Z559,(R Z1525 u14 14),Z2385,Z3708⟩,⟨(R u78 Z804 78),Z1637,(R u37 (R u21 Z2710 21) 37),Z3897⟩,⟨(R u85 Z1068 85),(R u101 Z1936 101),(R u57 Z3111 57),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4037,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1081 21),Z1958,(R u121 Z3132 121)⟩,⟨Z377,Z1325,(R Z2195 u44 44),Z3473⟩,⟨Z594,Z1533,Z2391,Z3716⟩,⟨Z809,(R Z1656 u128 128),(R u101 (R u85 Z2742 85) 101),Z3903⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4063,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1154,(R u101 Z1999 101),(R (R Z3206 u122 122) u128 128)⟩,⟨Z479,Z1367,Z2262,Z3525⟩,⟨(R (R Z643 u5 5) u14 14),Z1557,Z2416,Z3763⟩,⟨(R u21 (R u1 Z836 1) 21),(R u50 (R u36 Z1728 36) 50),(R u115 Z2850 115),(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4091,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 (R u20 Z1195 20) 56),Z2064,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u78 Z503 78),(R u124 Z1430 124),Z2330,Z3604⟩,⟨(R u78 Z718 78),Z1583,(R (R Z2456 u44 44) u64 64),Z3829⟩,⟨(R (R Z932 u84 84) u114 114),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2923 57),Z3971⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4131,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u121 Z1265 121),(R Z2141 u44 44),Z3341⟩,⟨Z544,(R u85 Z1493 85),(R u78 Z2368 78),Z3656⟩,⟨Z766,Z1603,(R u50 Z2558 50),Z3877⟩,⟨(R (R u20 Z1012 20) u52 52),(R u101 Z1901 101),(R u57 Z2953 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u121 Z3144 121)⟩,⟨Z404,(R Z1338 u122 122),(R Z2217 u123 123),Z3505⟩,⟨Z599,Z1539,Z2398,Z3722⟩,⟨Z813,(R u37 (R u1 Z1666 1) 37),(R u56 (R u50 Z2764 50) 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4069,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),(R u56 Z2019 56),Z3211⟩,⟨Z488,Z1378,(R u37 Z2278 37),Z3568⟩,⟨(R u78 Z650 78),Z1561,Z2421,Z3778⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1761 u100 100) u114 114),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 (R u20 Z1201 20) 56),(R u57 Z2076 57),Z3319⟩,⟨Z524,(R u124 Z1439 124),Z2341,Z3615⟩,⟨(R u78 Z722 78),Z1587,Z2463,Z3833⟩,⟨(R u20 Z944 20),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2927 57),Z3979⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4139,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u121 Z1277 121),Z2154,Z3395⟩,⟨Z548,Z1507,Z2372,Z3663⟩,⟨Z777,(R (R Z1628 u28 28) u64 64),(R (R u50 Z2565 50) u52 52),Z3881⟩,⟨(R u21 Z1044 21),(R u37 Z1907 37),(R u57 Z3011 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1111 85),Z1983,(R Z3179 u64 64)⟩,⟨(R u1 Z411 1),Z1352,(R Z2222 u123 123),Z3512⟩,⟨Z612,(R u78 Z1543 78),Z2404,Z3746⟩,⟨(R u78 Z817 78),(R u101 (R u65 Z1692 65) 101),(R u50 Z2770 50),Z3917⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4077,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R u56 (R u36 Z2028 36) 56),(R Z3234 u64 64)⟩,⟨Z495,(R Z1391 u123 123),(R u101 Z2304 101),Z3574⟩,⟨(R u78 Z703 78),Z1566,Z2427,Z3820⟩,⟨Z883,(R u36 Z1774 36),(R u57 Z2914 57),Z3961⟩⟩,⟨⟨⟨Z141,Z4115,Z141,Z141⟩,(R (R Z1230 u84 84) u120 120),(R u121 Z2100 121),Z3326⟩,⟨Z531,(R u21 Z1452 21),Z2356,Z3619⟩,⟨Z748,Z1592,Z2483,Z3861⟩,⟨(R u115 Z982 115),(R u101 Z1889 101),(R u121 Z2940 121),Z3985⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4160,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1305,(R Z2168 u122 122),Z3430⟩,⟨Z556,Z1518,Z2376,Z3670⟩,⟨Z797,(R (R Z1632 u28 28) u64 64),(R u116 (R u115 Z2627 115) 116),Z3885⟩,⟨(R u85 Z1062 85),(R u101 Z1933 101),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),(R u101 Z1988 101),Z3183⟩,⟨(R u65 Z449 65),(R Z1363 u28 28),(R u124 Z2255 124),Z3519⟩,⟨Z616,Z1548,Z2412,Z3759⟩,⟨Z821,Z1712,(R u56 Z2815 56),(R Z3923 u12 12)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 (R u20 Z1189 20) 56),Z2046,Z3257⟩,⟨Z499,Z1423,(R u101 Z2320 101),Z3579⟩,⟨(R u78 Z710 78),Z1573,Z2434,Z3825⟩,⟨(R u50 (R u20 Z899 20) 50),(R u115 Z1810 115),(R u57 Z2919 57),Z3966⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4123,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u57 Z1242 57),Z2135,Z3333⟩,⟨Z539,(R u85 Z1481 85),(R u78 Z2362 78),Z3651⟩,⟨Z760,Z1598,(R Z2487 u128 128),Z3873⟩,⟨(R u20 Z995 20),(R u101 Z1894 101),(R u121 Z2944 121),Z3989⟩⟩,⟨⟨Z344,(R Z1312 u28 28),(R Z2191 u44 44),Z3465⟩,⟨Z560,Z1527,Z2387,Z3710⟩,⟨(R u78 Z805 78),Z1644,(R u37 (R u21 Z2716 21) 37),Z3898⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),(R u57 Z3112 57),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4039,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R u121 Z3137 121)⟩,⟨Z400,Z1326,Z2196,Z3475⟩,⟨Z595,(R u78 Z1536 78),Z2392,Z3718⟩,⟨Z810,(R Z1657 u128 128),(R u101 (R u85 Z2745 85) 101),Z3904⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4065,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),Z2011,(R (R Z3207 u122 122) u128 128)⟩,⟨(R (R Z480 u12 12) u14 14),Z1368,(R u124 Z2265 124),Z3540⟩,⟨(R u78 Z645 78),Z1558,Z2417,Z3764⟩,⟨(R u21 (R u1 Z842 1) 21),(R u50 Z1729 50),Z2852,(R Z3929 u12 12)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4092,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1197 56),(R u57 Z2067 57),(R Z3263 u123 123)⟩,⟨(R u78 Z504 78),Z1432,Z2332,Z3610⟩,⟨(R u78 Z719 78),Z1584,(R (R Z2458 u44 44) u64 64),Z3830⟩,⟨(R (R Z933 u84 84) u114 114),(R (R u36 Z1840 36) u44 44),(R u57 Z2924 57),Z3972⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4132,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1268 121),Z2142,Z3372⟩,⟨Z545,Z1500,Z2369,Z3658⟩,⟨Z770,Z1606,(R u50 Z2560 50),Z3878⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R u57 (R u50 Z2954 50) 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1107 85),(R u37 Z1971 37),Z3158⟩,⟨Z405,(R Z1339 u122 122),(R Z2219 u123 123),Z3508⟩,⟨Z603,(R u78 Z1540 78),Z2399,Z3724⟩,⟨(R u78 Z814 78),(R u37 (R u1 Z1672 1) 37),(R u56 (R u50 Z2765 50) 56),Z3909⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R u36 Z2022 36),Z3231⟩,⟨Z489,Z1384,(R u37 Z2287 37),Z3569⟩,⟨(R Z670 u69 69),Z1562,Z2424,Z3780⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1762 u100 100) u114 114),(R (R u56 Z2883 56) u64 64),(R Z3935 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4101,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1202 56),(R u57 Z2080 57),Z3321⟩,⟨Z525,(R Z1441 u84 84),Z2343,Z3616⟩,⟨(R u78 Z723 78),Z1588,Z2474,Z3835⟩,⟨(R Z962 u51 51),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z2928 57),Z3980⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4140,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1282,(R Z2164 u122 122),Z3412⟩,⟨Z551,Z1511,(R u78 Z2373 78),Z3665⟩,⟨Z785,(R (R Z1629 u28 28) u64 64),(R (R u50 Z2567 50) u52 52),Z3882⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u57 Z3012 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4051,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R Z3180 u64 64)⟩,⟨(R u65 Z434 65),Z1355,Z2250,Z3514⟩,⟨Z613,Z1544,Z2406,Z3752⟩,⟨(R u78 Z818 78),(R u101 (R u65 Z1698 65) 101),(R (R Z2802 u114 114) u120 120),(R Z3919 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,(R u36 Z2029 36),(R Z3235 u64 64)⟩,⟨(R u78 Z496 78),(R Z1392 u123 123),(R u101 Z2310 101),Z3575⟩,⟨(R u78 Z705 78),Z1569,Z2428,Z3821⟩,⟨(R u50 (R u20 Z896 20) 50),(R Z1791 u51 51),(R u57 Z2915 57),Z3962⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z4118,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R (R Z1231 u84 84) u120 120),(R u121 Z2102 121),Z3327⟩,⟨Z532,Z1470,Z2358,Z3620⟩,⟨Z749,Z1595,(R Z2484 u128 128),Z3866⟩,⟨(R Z983 u84 84),(R u101 Z1890 101),(R u121 Z2941 121),Z3986⟩⟩,⟨⟨⟨Z331,Z4161,Z331,Z331⟩,(R Z1309 u28 28),(R Z2169 u122 122),Z3445⟩,⟨Z557,(R Z1521 u14 14),Z2382,Z3680⟩,⟨(R (R Z798 u12 12) u14 14),Z1633,(R u116 (R u115 Z2630 115) 116),Z3886⟩,⟨(R u85 Z1064 85),(R u101 Z1934 101),Z3105,Z4013⟩⟩⟩,⟨⟨⟨⟨Z35,Z4056,Z35,Z35⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R Z3184 u64 64)⟩,⟨(R u65 Z450 65),(R Z1364 u28 28),Z2256,Z3521⟩,⟨Z617,Z1553,Z2413,Z3760⟩,⟨Z822,(R u50 (R u36 Z1724 36) 50),(R u56 Z2816 56),(R Z3924 u12 12)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u56 Z1191 56),Z2052,(R (R Z3258 u123 123) u128 128)⟩,⟨Z500,(R u124 Z1424 124),(R u101 Z2322 101),Z3591⟩,⟨(R u78 Z713 78),Z1579,Z2435,Z3826⟩,⟨(R u50 Z901 50),(R u115 Z1811 115),(R u57 Z2920 57),Z3967⟩⟩,⟨⟨⟨Z172,Z4124,Z172,Z172⟩,(R u57 Z1245 57),(R Z2138 u44 44),Z3335⟩,⟨Z541,(R u85 Z1484 85),(R u78 Z2365 78),Z3652⟩,⟨Z762,Z1599,Z2488,Z3874⟩,⟨(R u20 Z1001 20),(R u101 Z1895 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3990⟩⟩,⟨⟨(R Z352 u69 69),Z1313,(R Z2192 u44 44),Z3467⟩,⟨Z561,(R u78 Z1529 78),Z2388,Z3712⟩,⟨(R u78 Z806 78),Z1653,(R u37 (R u21 Z2719 21) 37),Z3899⟩,⟨(R u85 Z1073 85),(R u101 Z1938 101),(R u57 Z3117 57),Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
