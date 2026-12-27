import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2722111 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (lf 811043) (lf 1794253) (lf 1117020816129425608)) (node (node (lf 110512261111943) (lf 10469859356) (lf 110512261111943) (lf 110512261111943)) (lf 15906250925) (lf 123709085524113) (lf 17114800375)) (node (node (lf 46730922074131) (lf 17047027838) (lf 46730922074131) (lf 46730922074131)) (lf 8120606745) (lf 51133398294557) (lf 3326211)) (node (node (lf 84122707067016) (lf 15772319828) (lf 84122707067016) (lf 84122707067016)) (lf 46734412161093) (lf 12986944728738600452128) (lf 3195211))) (node (node (node (lf 2483200005) (lf 10939924496) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 14027432077) (lf 139104127590573)) (node (node (lf 42334217805837) (lf 126454441230366) (lf 42334217805837) (lf 42334217805837)) (lf 7449468943) (lf 14430134419) (lf 17114833147)) (node (node (lf 117108525670547) (lf 1597494) (lf 117108525670547) (lf 117108525670547)) (lf 16980091067) (lf 139103322218653) (lf 3277083)) (node (node (lf 120409073901723) (lf 136354475212896) (lf 120409073901723) (lf 120409073901723)) (lf 125908377182341) (lf 59930162274341) (lf 3473751))) (node (node (node (lf 1543577607) (lf 10200834072) (lf 1543577607) (lf 1543577607)) (lf 97318121808009) (lf 7449731087) (lf 1144045712696983726)) (node (node (lf 87420906365063) (lf 14228414548) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 120960574849172) (lf 69826438225983)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 69823216705591) (lf 53332689936415) (lf 3244331)) (node (node (lf 121506572181645) (lf 2064491) (lf 121506572181645) (lf 121506572181645)) (lf 127007486189767) (lf 13208364209916567371846) (lf 3375461))) (node (node (node (lf 13355901063) (lf 16912678936) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 6510223439) (lf 1007667)) (node (node (lf 7674638247921714299016) (lf 17046683683) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557072917) (lf 1108007568553853078) (lf 141304359002337)) (node (node (lf 87421443301511) (lf 17047249022) (lf 87421443301511) (lf 87421443301511)) (lf 12752224432) (lf 140202699612319) (lf 3326271)) (node (lf 999903581552459918) (lf 12101532526851584983048) (lf 7047274569) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (lf 1859747) (lf 1794243) (lf 909419)) (node (node (lf 92919001325701) (lf 10603487262) (lf 92919001325701) (lf 92919001325701)) (lf 12684992653) (lf 1008921229322158224) (lf 17114783959)) (node (node (lf 46731190542357) (lf 109963242962996) (lf 46731190542357) (lf 46731190542357)) (lf 12819341499) (lf 51132995575837) (lf 3416479)) (node (node (lf 10268868744) (lf 123159664394326) (lf 10268868744) (lf 10268868744)) (lf 55530236715013) (lf 141302345474257) (lf 3342667))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 15906611405) (lf 1957999)) (node (node (lf 112710479126669) (lf 1376291) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 51132995510293) (lf 9372081034554964132026)) (node (node (lf 117108525703317) (lf 15033172022) (lf 117108525703317) (lf 117108525703317)) (lf 12685058221) (lf 139103053652125) (lf 3522845)) (node (node (lf 981886983952621714) (lf 15301697636) (lf 981886983952621714) (lf 981886983952621714)) (lf 1630279) (lf 13134568226422339960868) (lf 3211615))) (node (node (node (lf 2617434119) (lf 10200989720) (lf 2617434119) (lf 2617434119)) (lf 792726454291169416) (lf 16040730831) (lf 7449976913)) (node (node (lf 113810124972175) (lf 15033720928) (lf 113810124972175) (lf 113810124972175)) (lf 11879686289) (lf 1540278906820018198) (lf 1720444884026638398)) (node (node (lf 47830836387863) (lf 15301640259) (lf 47830836387863) (lf 47830836387863)) (lf 11732412989545260630046) (lf 69825364418591) (lf 3506477)) (node (node (lf 990895282651873428) (lf 16913465464) (lf 990895282651873428) (lf 990895282651873428)) (lf 127008023109831) (lf 128108608413863) (lf 3506533))) (node (node (node (lf 13745036271623) (lf 10940022812) (lf 13745036271623) (lf 13745036271623)) (lf 1053944579064430754) (lf 53331750395921) (lf 1666398938913718322)) (node (node (lf 1204243) (lf 1376323) (lf 1204243) (lf 1204243)) (lf 103366241173652) (lf 6241869851) (lf 17249067233)) (node (node (lf 118208171532423) (lf 125357748158536) (lf 118208171532423) (lf 118208171532423)) (lf 17181425840) (lf 140202699514015) (lf 3227973)) (node (lf 53328528793629) (lf 128107132035269) (lf 66527500738633) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (lf 10773132750418740527108) (lf 5436448837) (lf 1958123)) (node (node (lf 110511187435657) (lf 10603642910) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 6107603027) (lf 140754200477928)) (node (node (lf 46731190509573) (lf 125356405981236) (lf 46731190509573) (lf 46731190509573)) (lf 12550824091) (lf 139103322218715) (lf 3178761)) (node (node (lf 10404369013426501156891) (lf 15772336214) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 97926681079912863791333380) (lf 140752589668560) (lf 3391829))) (node (node (node (lf 10000375941) (lf 123154966773776) (lf 10000375941) (lf 10000375941)) (lf 10847144907794593103878) (lf 1695823) (lf 8523735119)) (node (node (lf 774704907479523460) (lf 442403) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819226767) (lf 12544200348022960848916) (lf 139104127525053)) (node (node (lf 99516339626117) (lf 1925174) (lf 99516339626117) (lf 99516339626117)) (lf 16980091053) (lf 1826911) (lf 3227941)) (node (node (lf 51131384569883) (lf 139653278580836) (lf 51131384569883) (lf 51131384569883)) (lf 47833655336967) (lf 130307497435301) (lf 3440993))) (node (node (node (lf 9597689991) (lf 116558433779736) (lf 9597689991) (lf 9597689991)) (lf 1044931881915941000) (lf 13893165199) (lf 1657385143260479568)) (node (node (lf 113811198828687) (lf 15436374118) (lf 113811198828687) (lf 113811198828687)) (lf 3557187603) (lf 122609976631447) (lf 141304358887647)) (node (node (lf 47830836371475) (lf 1925187) (lf 47830836371475) (lf 47830836371475)) (lf 17114325167) (lf 123710025195679) (lf 3424565)) (node (lf 86441664369572614550798358) (lf 7896134315035445444742) (lf 9076843046387410583718) (lf 3424615))) (node (node (node (lf 40133852209157) (lf 10469531676) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 5436416017) (lf 2023603)) (node (node (lf 10403094675) (lf 14362673238) (lf 10403094675) (lf 10403094675)) (lf 4228309031) (lf 14967070931) (lf 17249018081)) (node (node (lf 963857191810515078) (lf 136352864600136) (lf 963857191810515078) (lf 963857191810515078)) (lf 581699) (lf 9371950412022486253726) (lf 3342663)) (node (lf 53328528777241) (lf 936859236700815496) (lf 128108608659625) (lf 3391859)))) (node (node (node (node (lf 1089541) (lf 83572547584016) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 7315628109) (lf 7315693645)) (node (node (lf 1155085) (lf 116558836432926) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 14430150867) (lf 17181909224)) (node (node (lf 86321931657363) (lf 136351522422836) (lf 86321931657363) (lf 86321931657363)) (lf 33539064504349) (lf 123709890928845) (lf 3522835)) (node (node (lf 120407194837147) (lf 125359358771296) (lf 120407194837147) (lf 120407194837147)) (lf 125908377215173) (lf 106993846205060452603936802) (lf 3539285))) (node (node (node (lf 13221666949) (lf 16912613392) (lf 13221666949) (lf 13221666949)) (lf 783718705347707014) (lf 6375989319) (lf 140203773452495)) (node (node (lf 17043571204103) (lf 1597603) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 120960574963908) (lf 1139548160517701820)) (node (node (lf 6641530511650192507012) (lf 13422362691) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139100905971869) (lf 53332690001999) (lf 3309863)) (node (node (lf 85837127663781805736230924) (lf 16913317990) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 98530627489893313900199942) (lf 1062975421309026468) (lf 3539297))) (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 1433773) (lf 8781650092566125265038) (lf 1657385142991847472)) (node (node (lf 26940249612297) (lf 16643981347) (lf 26940249612297) (lf 26940249612297)) (lf 837768498751226002) (lf 1108007568553951430) (lf 9445881521099197104318)) (node (node (lf 47832447049751) (lf 16644595832) (lf 47832447049751) (lf 47832447049751)) (lf 1144019321196232862) (lf 140202833862863) (lf 3506487)) (node (lf 105014031999119) (lf 57729259987013) (lf 7047274597) (lf 3178861))) (node (node (node (lf 92918464454791) (lf 117658213859356) (lf 92918464454791) (lf 92918464454791)) (lf 90673421238059478307602444) (lf 123709085573265) (lf 1859795)) (node (node (lf 14161240211) (lf 1376363) (lf 14161240211) (lf 14161240211)) (lf 11437260579116744491030) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 18143619751945) (lf 123159530176596) (lf 18143619751945) (lf 18143619751945)) (lf 1630403) (lf 53332555735073) (lf 3457353)) (node (lf 1335331) (lf 1044949476249731208) (lf 136904835899593) (lf 3408249))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 1925325) (lf 1117020816129425576)) (node (node (lf 84122371432581) (lf 136349911810076) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 1008921229322191048) (lf 16712130791)) (node (node (lf 29139004465171) (lf 12080037940) (lf 29139004465171) (lf 29139004465171)) (lf 1531963) (lf 53332555767885) (lf 3350935)) (node (node (lf 10268885140) (lf 136353669906516) (lf 10268885140) (lf 10268885140)) (lf 55530505183301) (lf 1585320401457250336) (lf 3244363))) (node (node (node (lf 4630683653) (lf 11275468816) (lf 4630683653) (lf 4630683653)) (lf 6641602578041397330052) (lf 14832738501) (lf 139104127393965)) (node (node (lf 86321394720901) (lf 136350046027806) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 8043744303020015894674) (lf 16980599003)) (node (node (lf 117110136283283) (lf 13422362678) (lf 117110136283283) (lf 117110136283283)) (lf 103916399665309) (lf 139103053717709) (lf 3326235)) (node (node (lf 837756402579759250) (lf 16913268832) (lf 837756402579759250) (lf 837756402579759250)) (lf 7822338331541218279556) (lf 13134568226422340206660) (lf 3490135))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (lf 128104984289445) (lf 100949364644900102929432590) (lf 1076488969238724782)) (node (node (lf 96216999387271) (lf 14362001443) (lf 96216999387271) (lf 96216999387271)) (lf 11879702673) (lf 1761367) (lf 1720444884832075870)) (node (node (lf 30238247673875) (lf 14362894422) (lf 30238247673875) (lf 30238247673875)) (lf 69823216705567) (lf 69825498701855) (lf 3260715)) (node (node (lf 121508719730837) (lf 2064619) (lf 121508719730837) (lf 121508719730837)) (lf 127008023060679) (lf 13208364209916567371814) (lf 3391845))) (node (node (node (lf 13356032135) (lf 139648178307096) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 53331750395977) (lf 811091)) (node (node (lf 936845489248256140) (lf 17046986878) (lf 936845489248256140) (lf 936845489248256140)) (lf 11363464594523139899412) (lf 9076798001593970114710) (lf 17249067261)) (node (node (lf 118208171548823) (lf 116561655005256) (lf 118208171548823) (lf 118208171548823)) (lf 140750240579760) (lf 140202699579599) (lf 3350935)) (node (lf 999903581552427150) (lf 12101532530700077023240) (lf 66527500755017) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 1925339) (lf 876643)) (node (node (lf 110511187370117) (lf 10940039198) (lf 110511187370117) (lf 110511187370117)) (lf 15906349229) (lf 1008921229187940496) (lf 16577781975)) (node (node (lf 46730922074117) (lf 116560312827956) (lf 46730922074117) (lf 46730922074117)) (lf 12685107355) (lf 12839366271999406604316) (lf 3547567)) (node (node (lf 17044376608787) (lf 125358687682646) (lf 17044376608787) (lf 17044376608787)) (lf 55531042086981) (lf 1153045214564942032) (lf 3359055))) (node (node (node (lf 10000343173) (lf 109960827043856) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 14832738445) (lf 8523735143)) (node (node (lf 112711552868493) (lf 1376419) (lf 112711552868493) (lf 112711552868493)) (lf 12819226791) (lf 1531274456545771588) (lf 141304224653533)) (node (node (lf 99516071190661) (lf 15301640246) (lf 99516071190661) (lf 99516071190661)) (lf 12685058205) (lf 8265136760400524181660) (lf 3522847)) (node (node (lf 1286173) (lf 15772450916) (lf 1286173) (lf 1286173)) (lf 47834058006599) (lf 130307766132933) (lf 3318163))) (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957412) (lf 14027448463) (lf 7449976881)) (node (node (lf 113811198713999) (lf 15301640227) (lf 113811198713999) (lf 113811198713999)) (lf 11879653521) (lf 1540282755446259734) (lf 14093884496544365527102)) (node (node (lf 30238247673863) (lf 15302418532) (lf 30238247673863) (lf 30238247673863)) (lf 12819325087) (lf 105785658223678075989245982) (lf 3211569)) (node (node (lf 990895282651873420) (lf 139654620758136) (lf 990895282651873420) (lf 990895282651873420)) (lf 118211393151111) (lf 9076870068535266394310) (lf 3539301))) (node (node (node (lf 40133852209159) (lf 11275567132) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 5436448785) (lf 2056439)) (node (node (lf 1543675923) (lf 1597608) (lf 1543675923) (lf 1543675923)) (lf 99517749035156) (lf 6376087635) (lf 141304224751841)) (node (node (lf 711652314142883974) (lf 126457259802696) (lf 711652314142883974) (lf 711652314142883974)) (lf 17181409456) (lf 9371954918371161194702) (lf 3162439)) (node (lf 53328528793625) (lf 128106595131529) (lf 8121032777) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 10773348923200854310916) (lf 6241787981) (lf 1925347)) (node (node (lf 110512261177481) (lf 10603749406) (lf 110512261177481) (lf 110512261177481)) (lf 3288719399) (lf 5704933395) (lf 140754200477928)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 16845856923) (lf 139103053766869) (lf 3326223)) (node (node (lf 10404369013426366930962) (lf 136353804124246) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 117111747322053) (lf 140752589652176) (lf 3424597))) (node (node (node (lf 11074117765) (lf 125353990062096) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 5436465223) (lf 8523735087)) (node (node (lf 918828891648401540) (lf 1335350) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 1531274456545656852) (lf 1153060609606910172)) (node (node (lf 117108525670533) (lf 16643981366) (lf 117108525670533) (lf 117108525670533)) (lf 16980091037) (lf 53332690034775) (lf 3309861)) (node (node (lf 51129505521685) (lf 15435915366) (lf 51129505521685) (lf 51129505521685)) (lf 56629748359175) (lf 1062977070778040516) (lf 3473761))) (node (node (node (lf 10134560903) (lf 117657945423896) (lf 10134560903) (lf 10134560903)) (lf 385069) (lf 16040845519) (lf 1657385143260479536)) (node (node (lf 927837190414786694) (lf 1925155) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550840499) (lf 118211661586583) (lf 9445881521099734106334)) (node (node (lf 47832446984211) (lf 1597547) (lf 47832446984211) (lf 47832446984211)) (lf 17114325151) (lf 123710025162959) (lf 3522869)) (node (lf 86441664369572614550765582) (lf 8486430125394151096454) (lf 9076870068535266164902) (lf 3457383))) (node (node (node (lf 40133852274697) (lf 13087506460) (lf 40133852274697) (lf 40133852274697)) (lf 3020201997) (lf 6510223377) (lf 2056419)) (node (node (lf 12013707411) (lf 15033761888) (lf 12013707411) (lf 12013707411)) (lf 4228309015) (lf 14967070875) (lf 1157564759124410592)) (node (node (lf 1253401) (lf 16913072200) (lf 1253401) (lf 1253401)) (lf 680003) (lf 1843297) (lf 3375433)) (node (lf 53328528777233) (lf 8560226109437932765320) (lf 136904835915977) (lf 3539315)))) (node (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 14027432133) (lf 7315693613)) (node (node (lf 15944059559941) (lf 117658348077086) (lf 15944059559941) (lf 15944059559941)) (lf 3154436111) (lf 14698586323) (lf 2056315)) (node (node (lf 99516071190675) (lf 16912908340) (lf 99516071190675) (lf 99516071190675)) (lf 33538661785629) (lf 139103322218709) (lf 3178773)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 117111478853765) (lf 15504023779) (lf 3359063))) (node (node (node (lf 13221798021) (lf 139647641436176) (lf 13221798021) (lf 13221798021)) (lf 1035923583015338118) (lf 7449731143) (lf 140203773452463)) (node (node (lf 25840603766799) (lf 13422362659) (lf 25840603766799) (lf 25840603766799)) (lf 3288702993) (lf 120960574963860) (lf 1153060608667254972)) (node (node (lf 7822122132367603810436) (lf 13423370312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139100905906333) (lf 69825498701911) (lf 3326247)) (node (node (lf 86322065875085) (lf 139653412798566) (lf 86322065875085) (lf 86322065875085)) (lf 98531217785703672605851654) (lf 1062977070777794724) (lf 3228003))) (node (node (node (lf 11208351879) (lf 10201423896) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 1712209) (lf 1657384043480219696)) (node (node (lf 114908697059465) (lf 16644333688) (lf 114908697059465) (lf 114908697059465)) (lf 1482805) (lf 999917328870719638) (lf 9445881518900173848766)) (node (node (lf 47832446984199) (lf 2064451) (lf 47832446984199) (lf 47832446984199)) (lf 17248542909) (lf 123710025097375) (lf 3522871)) (node (lf 855771350710796430) (lf 40136939708425) (lf 66527500755045) (lf 3309933))) (node (node (node (lf 110510650499207) (lf 123155772080156) (lf 110510650499207) (lf 110510650499207)) (lf 11879686309) (lf 123709085556937) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 1925288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421721) (lf 1810525) (lf 3227907)) (node (node (lf 2214797321) (lf 125358553464916) (lf 2214797321) (lf 2214797321)) (lf 1728707) (lf 1585320401457348688) (lf 3490121)) (node (lf 303139) (lf 12175328519692063703106) (lf 136904835899561) (lf 3424633))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 1695939) (lf 1117020816129196200)) (node (node (lf 92918464454789) (lf 16912711708) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 941365585509941392) (lf 16712130775)) (node (node (lf 46731190509587) (lf 12080144436) (lf 46731190509587) (lf 46731190509587)) (lf 8254906427) (lf 53332555767837) (lf 3375365)) (node (node (lf 84122707067016) (lf 16913170516) (lf 84122707067016) (lf 84122707067016)) (lf 55531042054213) (lf 1585320401323032608) (lf 3260747))) (node (node (node (lf 4630814725) (lf 98965710602256) (lf 4630814725) (lf 4630814725)) (lf 8412490009117514285188) (lf 15906480325) (lf 1067481769849749676)) (node (node (lf 95117487743109) (lf 16912728094) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 1744981) (lf 16980598971)) (node (node (lf 86321931657349) (lf 14227767350) (lf 86321931657349) (lf 86321931657349)) (lf 139100906021045) (lf 121510330736797) (lf 3375389)) (node (node (lf 981871590655615122) (lf 139653010145376) (lf 981871590655615122) (lf 981871590655615122)) (lf 8412634141899923931268) (lf 13134568226422340206628) (lf 3539287))) (node (node (node (lf 4764803079) (lf 11275534360) (lf 4764803079) (lf 4764803079)) (lf 128104447385737) (lf 14027448519) (lf 1144045712696787118)) (node (node (lf 113809185431687) (lf 14362632278) (lf 113809185431687) (lf 113809185431687)) (lf 11879686313) (lf 1540282755446358086) (lf 1720444884832075838)) (node (node (lf 47830433718291) (lf 15033172035) (lf 47830433718291) (lf 47830433718291)) (lf 69823216672815) (lf 69825364451415) (lf 3309867)) (node (node (lf 846763051944411276) (lf 17046683755) (lf 846763051944411276) (lf 846763051944411276)) (lf 118210990497927) (lf 13208337187768711561254) (lf 3424613))) (node (node (node (lf 7305658333200028598407) (lf 86871887822876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 5436448841) (lf 811059)) (node (node (lf 936845489248256136) (lf 12080971828) (lf 936845489248256136) (lf 936845489248256136)) (lf 103915996881045) (lf 1794139) (lf 141304358969569)) (node (node (lf 118207768879239) (lf 117661166649416) (lf 118207768879239) (lf 118207768879239)) (lf 17181425852) (lf 122609976598687) (lf 3547567)) (node (lf 18144022470681) (lf 12101532530700077006856) (lf 8121032805) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 1053962173398220994) (lf 1007723)) (node (node (lf 110512261111941) (lf 11275583518) (lf 110512261111941) (lf 110512261111941)) (lf 15906218125) (lf 1728595) (lf 2039929)) (node (node (lf 46732801155093) (lf 117659824472116) (lf 46732801155093) (lf 46732801155093)) (lf 12819325083) (lf 12839352759550854397980) (lf 3383707)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 55531042021381) (lf 123709958095056) (lf 3490127))) (node (node (node (lf 11074084997) (lf 116557896908816) (lf 11074084997) (lf 11074084997)) (lf 56628540137479) (lf 15906480269) (lf 7449927759)) (node (node (lf 95118293049477) (lf 12080021539) (lf 95118293049477) (lf 95118293049477)) (lf 11745419407) (lf 1531274456545771540) (lf 141304224653501)) (node (node (lf 117108257235077) (lf 15435874358) (lf 117108257235077) (lf 117108257235077)) (lf 16980091061) (lf 9298167940976811278492) (lf 3326241)) (node (node (lf 51129505521691) (lf 136354743648356) (lf 51129505521691) (lf 51129505521691)) (lf 56630151028807) (lf 130307766132901) (lf 3375457))) (node (node (node (lf 4765048839) (lf 13087473688) (lf 4765048839) (lf 4765048839)) (lf 1044928033423917192) (lf 14966972615) (lf 7449944145)) (node (node (lf 96217938911367) (lf 15302156388) (lf 96217938911367) (lf 96217938911367)) (lf 797232803100295312) (lf 12617996332616565440534) (lf 141304358985967)) (node (node (lf 47830433718279) (lf 15435874371) (lf 47830433718279) (lf 47830433718279)) (lf 17114325179) (lf 123710025195735) (lf 3326257)) (node (node (lf 990895282651824268) (lf 17047715966) (lf 990895282651824268) (lf 990895282651824268)) (lf 127007486173319) (lf 9076870068535266394278) (lf 3359079))) (node (node (node (lf 13745036271621) (lf 98966515908636) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 6510223433) (lf 2023651)) (node (node (lf 82814444134824463330082835) (lf 13423149128) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846776247694688404) (lf 14967087323) (lf 17249050873)) (node (node (lf 963857191877664914) (lf 13422649416) (lf 963857191877664914) (lf 963857191877664914)) (lf 1597507) (lf 8265145767599913156766) (lf 3211591)) (node (lf 53328528793617) (lf 128107132035209) (lf 136904835916005) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 6241755205) (lf 2056427)) (node (node (lf 110512261243017) (lf 13087522846) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 6107619411) (lf 17181909238)) (node (node (lf 46732801122309) (lf 12080472116) (lf 46732801122309) (lf 46732801122309)) (lf 9224227824150620029082) (lf 121510733455517) (lf 3391763)) (node (node (lf 87421711769747) (lf 16913186902) (lf 87421711769747) (lf 87421711769747)) (lf 125907840344261) (lf 1859683) (lf 3473749))) (node (node (node (lf 13221601413) (lf 126453501706256) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 6376005711) (lf 69826438291535)) (node (node (lf 918828892453707908) (lf 1597475) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 117112149942421) (lf 1153060609606910140)) (node (node (lf 117110136348821) (lf 2064438) (lf 117110136348821) (lf 117110136348821)) (lf 103915996946589) (lf 69825498701915) (lf 3211559)) (node (node (lf 51131384602653) (lf 15772467302) (lf 51131384602653) (lf 51131384602653)) (lf 56630687948871) (lf 1062977070778040484) (lf 3490145))) (node (node (node (lf 11208302727) (lf 123155503644696) (lf 11208302727) (lf 11208302727)) (lf 483373) (lf 14966972559) (lf 13577299093589848621104)) (node (node (lf 927837191354310790) (lf 1335403) (lf 927837191354310790) (lf 927837191354310790)) (lf 12148170899) (lf 122609976533143) (lf 9445881521099734106302)) (node (node (lf 30238650327047) (lf 1925315) (lf 30238650327047) (lf 30238650327047)) (lf 140200551866527) (lf 140202833862871) (lf 3359031)) (node (lf 86441664369572064459407374) (lf 8486466157489704943750) (lf 9076870067985174806694) (lf 3506535))) (node (node (node (lf 9739988966106397196292) (lf 109961632350236) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315234853) (lf 123709085573321) (lf 2056403)) (node (node (lf 10403111059) (lf 15302197348) (lf 10403111059) (lf 10403111059)) (lf 3691307031) (lf 14698569883) (lf 3162371)) (node (node (lf 18143619768341) (lf 139651399532616) (lf 18143619768341) (lf 18143619768341)) (lf 811075) (lf 53332690051105) (lf 3408201)) (node (lf 53328528744465) (lf 1044945627757707400) (lf 136904835915945) (lf 3252619)))) (node (node (node (node (lf 2483101701) (lf 86871082516496) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 14832771277) (lf 13429720636300764741676)) (node (node (lf 24740957921293) (lf 123155906297886) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 14295916691) (lf 8523833435)) (node (node (lf 117108257235091) (lf 139650057355316) (lf 117108257235091) (lf 117108257235091)) (lf 12685107381) (lf 123709890928797) (lf 3375385)) (node (node (lf 102815008776339) (lf 15033262176) (lf 102815008776339) (lf 102815008776339)) (lf 125907571875973) (lf 8634112179769926238370) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 85772107743256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121824421) (lf 5302181903) (lf 131407143362735)) (node (node (lf 43432789811215) (lf 13423108168) (lf 43432789811215) (lf 43432789811215)) (lf 1369121227842879504) (lf 117112082825364) (lf 2089087)) (node (node (lf 7822230218758660702340) (lf 14227767363) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 9298010295745849426076) (lf 53332690001951) (lf 3162411)) (node (node (lf 103914386186389) (lf 16643981419) (lf 103914386186389) (lf 103914386186389)) (lf 98531217821735768159698950) (lf 1892455) (lf 3309923))) (node (node (node (lf 13355835527) (lf 15771828248) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 53331750412361) (lf 1007715)) (node (node (lf 792713258540826760) (lf 2064419) (lf 792713258540826760) (lf 792713258540826760)) (lf 29140480991253) (lf 1108007568553951382) (lf 9408965512754617893054)) (node (node (lf 87421443301523) (lf 2064579) (lf 87421443301523) (lf 87421443301523)) (lf 17248542897) (lf 140202699612375) (lf 3473723)) (node (lf 999886538786652302) (lf 12101532530700077023300) (lf 57731273498697) (lf 3342701))) (node (node (node (lf 92919001325703) (lf 125354795368476) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 114912724066449) (lf 1728691)) (node (node (lf 1220629) (lf 16644374648) (lf 1220629) (lf 1220629)) (lf 8120623157) (lf 53332555817045) (lf 3252619)) (node (node (lf 10330320810210796666888) (lf 126458065109076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1859779) (lf 12986944728738600452128) (lf 3539273)) (node (lf 319523) (lf 1695949) (lf 128108474212521) (lf 3449251))))) (node (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 1466531) (lf 1794255) (lf 893035)) (node (node (lf 110510650499205) (lf 139648446742556) (lf 110510650499205) (lf 110510650499205)) (lf 15906218149) (lf 1008921229322190992) (lf 17114783975)) (node (node (lf 46732801122323) (lf 13087703092) (lf 46732801122323) (lf 46732801122323)) (lf 94905178124558541550665754) (lf 53332555702301) (lf 3391749)) (node (node (lf 10268885128) (lf 139652204838996) (lf 10268885128) (lf 10268885128)) (lf 46734143692805) (lf 141302345490641) (lf 3293515))) (node (node (node (lf 78582687194285503361908741) (lf 9664118800) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8412526040113556504708) (lf 13758931085) (lf 1135037413930401964)) (node (node (lf 95118293082253) (lf 139648580960286) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 51132995625029) (lf 17114816731)) (node (node (lf 99516339658901) (lf 14362001462) (lf 99516339658901) (lf 99516339658901)) (lf 139100906021021) (lf 139103053717661) (lf 3440925)) (node (node (lf 981886983818403986) (lf 126459138850916) (lf 981886983818403986) (lf 981886983818403986)) (lf 8412670172895966150788) (lf 13134550210374361710628) (lf 3277149))) (node (node (node (lf 2617368583) (lf 98966247473176) (lf 2617368583) (lf 2617368583)) (lf 128104984289417) (lf 14966989007) (lf 7449976937)) (node (node (lf 96217938927759) (lf 15033172003) (lf 96217938927759) (lf 96217938927759)) (lf 97318390276241) (lf 1540282755446358038) (lf 1720444884831944766)) (node (node (lf 30238650343447) (lf 15033983072) (lf 30238650343447) (lf 30238650343447)) (lf 69823216672799) (lf 69825364418639) (lf 3326251)) (node (node (lf 990878240020267148) (lf 17047576702) (lf 990878240020267148) (lf 990878240020267148)) (lf 127007083520135) (lf 13208364209916567142438) (lf 3457381))) (node (node (node (lf 1122313) (lf 10469269532) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 6510223437) (lf 679987)) (node (node (lf 936845489248239752) (lf 1376310) (lf 936845489248239752) (lf 936845489248239752)) (lf 103366241173668) (lf 6376104027) (lf 17249067257)) (node (node (lf 118208171532435) (lf 123158724870216) (lf 118208171532435) (lf 118208171532435)) (lf 140750240579760) (lf 140202699579551) (lf 3178821)) (node (lf 18144022470673) (lf 128106595147913) (lf 7047258185) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 1679437) (lf 1941739)) (node (node (lf 92919001391241) (lf 98966650126366) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488437388) (lf 5839167571) (lf 25233924200)) (node (node (lf 29139004465157) (lf 123157382692916) (lf 29139004465157) (lf 29139004465157)) (lf 16845889723) (lf 123709890978005) (lf 3490055)) (node (node (lf 50029859676187) (lf 14362173526) (lf 50029859676187) (lf 50029859676187)) (lf 97926090784102505085681668) (lf 140752589668572) (lf 3375445))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (lf 10846928735012479320070) (lf 8707854109071898083468) (lf 7449927727)) (node (node (lf 112711552966797) (lf 12080930868) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 1531270608053633044) (lf 141304224522429)) (node (node (lf 117110136316053) (lf 876598) (lf 117110136316053) (lf 117110136316053)) (lf 12684992669) (lf 9298154428528259072156) (lf 3178789)) (node (node (lf 51129237069837) (lf 16913301604) (lf 51129237069837) (lf 51129237069837)) (lf 56630687899719) (lf 128108474179749) (lf 3408225))) (node (node (node (lf 79187223900077411688054791) (lf 109961363914776) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1044931881915957384) (lf 16040714439) (lf 7449944113)) (node (node (lf 113810124955783) (lf 15435874339) (lf 113810124955783) (lf 113810124955783)) (lf 3691421747) (lf 122609976631495) (lf 141304358953199)) (node (node (lf 47832447000599) (lf 15436636262) (lf 47832447000599) (lf 47832447000599)) (lf 12819226783) (lf 140202833862875) (lf 3375413)) (node (lf 1302559) (lf 127008023044231) (lf 8781695141208057757862) (lf 3408231))) (node (node (node (lf 40133315338245) (lf 10469425180) (lf 40133315338245) (lf 40133315338245)) (lf 4094042157) (lf 53331750363153) (lf 2023635)) (node (node (lf 10134659219) (lf 14228455508) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 14832853147) (lf 17249050849)) (node (node (lf 963857191877664902) (lf 15772221512) (lf 963857191877664902) (lf 963857191877664902)) (lf 565315) (lf 9371954918371161129118) (lf 3227975)) (node (lf 18143888220177) (lf 1044949476249747652) (lf 128108608659657) (lf 3359091)))) (node (node (node (node (lf 873787397950718084) (lf 3539327) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 7315497029) (lf 1941613)) (node (node (lf 6198790635083801870468) (lf 109961766567966) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449485359) (lf 5839151123) (lf 16712122600)) (node (node (lf 83417800140907063963435012) (lf 15772057652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1548349) (lf 139103053766813) (lf 3424531)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 112713432342661) (lf 6913040483) (lf 3490133))) (node (node (node (lf 11074183301) (lf 136349106503696) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 7449747535) (lf 69826438291503)) (node (node (lf 1171471) (lf 1335363) (lf 1171471) (lf 1171471)) (lf 8781505959783715618958) (lf 121510330671253) (lf 1153060609606779068)) (node (node (lf 117110136283269) (lf 17046683702) (lf 117110136283269) (lf 117110136283269)) (lf 139100905971885) (lf 53332690034719) (lf 3227943)) (node (node (lf 85837127663781805736280084) (lf 136354877866086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 56630687883271) (lf 1044961022799544484) (lf 3514795))) (node (node (node (lf 13355786375) (lf 125354526933016) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 16040714383) (lf 1657385143260282928)) (node (node (lf 1187857) (lf 1925283) (lf 1187857) (lf 1187857)) (lf 12550824083) (lf 135804653068439) (lf 9445881521099733975230)) (node (node (lf 47830836371463) (lf 16643981379) (lf 47830836371463) (lf 47830836371463)) (lf 140200551768223) (lf 123710025162911) (lf 3473719)) (node (lf 105014032031895) (lf 1646665) (lf 1908841) (lf 3539303))) (node (node (node (lf 84122371432583) (lf 116558702215196) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 114912858284177) (lf 2056371)) (node (node (lf 12013756563) (lf 15436415078) (lf 12013756563) (lf 12013756563)) (lf 34638307581975) (lf 16846119067) (lf 3187075)) (node (node (lf 1677910025) (lf 117661971955796) (lf 1677910025) (lf 1677910025)) (lf 1614019) (lf 53332689952801) (lf 3424585)) (node (lf 10625473221738958618640) (lf 1044949476249747592) (lf 128108608430249) (lf 3375481)))) (node (node (node (node (lf 4630585349) (lf 9663963152) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 15906513101) (lf 139104127590605)) (node (node (lf 42333143965709) (lf 125354929586206) (lf 42333143965709) (lf 42333143965709)) (lf 7449600047) (lf 14698602707) (lf 8523833403)) (node (node (lf 99516339626131) (lf 548918) (lf 99516339626131) (lf 99516339626131)) (lf 12685107357) (lf 139103322218701) (lf 3522841)) (node (node (lf 120407194820755) (lf 15772418144) (lf 120407194820755) (lf 120407194820755)) (lf 125908377247941) (lf 1876069) (lf 3424599))) (node (node (node (lf 1105927) (lf 86871619387416) (lf 1105927) (lf 1105927)) (lf 92919941079177) (lf 7449862223) (lf 140203773255855)) (node (node (lf 9961593105863934074886) (lf 14227767331) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702697) (lf 990909030104334484) (lf 69827243663455)) (node (node (lf 7822230220957683957892) (lf 14228676692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1564735) (lf 69825498701903) (lf 3195179)) (node (node (lf 103914386186381) (lf 16644923512) (lf 103914386186381) (lf 103914386186381)) (lf 118211393167559) (lf 61029942616103) (lf 3342691))) (node (node (node (lf 11208417415) (lf 136349643374616) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 5436465225) (lf 1007699)) (node (node (lf 936828446616682632) (lf 2064547) (lf 936828446616682632) (lf 936828446616682632)) (lf 4094074901) (lf 1108003719927611542) (lf 141304359002361)) (node (node (lf 118207768879251) (lf 17046683715) (lf 118207768879251) (lf 118207768879251)) (lf 17248526513) (lf 122610245099679) (lf 3244351)) (node (lf 999903581552459926) (lf 99135754491495030974873608) (lf 8121032807) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 126454307012636) (lf 110511187370119) (lf 110511187370119)) (lf 11879686285) (lf 123709085556881) (lf 1126035161941164210)) (node (node (lf 15944596496403) (lf 2064552) (lf 15944596496403) (lf 15944596496403)) (lf 8120623129) (lf 53332555816989) (lf 3293443)) (node (node (lf 84122707067016) (lf 14227955796) (lf 84122707067016) (lf 84122707067016)) (lf 1613893) (lf 1585320401457348640) (lf 3162443)) (node (lf 417827) (lf 1679555) (lf 136904835670185) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13124e7c3af0989 0x24b24e8c3b50a72 0x86c17749d38bbe 0x123c26349d58262) (w 0xd341a8826893af 0x276e32f86c693b3 0x164a4eec5f707e5 0x20243e149df8dd2)) (q (w 0xba24f0c7e30f87 0x158c26c49e38656 0x20343cd49e58d12 0x1d524f4c77313cf) (w 0xad40694755901a 0x19c433d85cc93d7 0x2d406280e093db 0x19d436940e1881a))) (q (q (w 0x199c26349ef8cde 0x1acc33a84ba93e3 0x27d635086b293e7 0x13724fbc48f0959) (w 0x203440549f98d12 0x5740b0801693f7 0x123c0ac84c893fb 0x136c33784e093ff)) (q (w 0x13862a983bf09b7 0x280609b839b0979 0x280e37686f11345 0x1a54502c66b0d65) (w 0xd3c1344a078dda 0x165c2e04a098696 0x1a8437186b69417 0x283e09784ba941b)))) (q (q (q (w 0x1e3a508c5ff0d31 0x19a2509c79b101a 0x27323f7c70d0fde 0x1e0250ac6e70dda) (w 0x1a8435b4a17900e 0x286e1968a0c9433 0x202c50ec80d0f59 0x12ba510c583143f)) (q (w 0x288e24784c51426 0x1d42512c6e90b1d 0x1ebc2c047518ffa 0x177c32c4a278e12) (w 0x28ae1a986d69453 0x28544e486e31395 0x1f4c3f487a0945b 0x28c65088922945f))) (q (q (w 0x198c2d34a339266 0x28ce51988e6946b 0x1ebc51bc8090f21 0x28ee2fe85b29473) (w 0x161250eca1d0f35 0x1c263c887090f5e 0x1b2251eca1d0989 0x28fe3d6870d1016)) (q (w 0x1ed2520c3c30ba1 0x20542c087b58f6e 0x289e51387909487 0x1e4a522c3c309bd) (w 0x12c439387938ffa 0x197c3614a478372 0x12ca525c4c51493 0xe4c25c4a27944e))))) (q (q (q (q (w 0x293e35086b4949b 0x85410e89ab04d1 0xf1426d4a518406 0x28663708a1894a7) (w 0x2956436812f10ed 0x9a252bc67105d1 0xe4c2604a59858a 0x297621686b894b7)) (q (w 0x297e3408685132d 0x29864b1812f1211 0x260a531c80d0fc1 0x612532c919025e) (w 0x4bc4c34a67825e 0x1eac3c34a69923a 0x29ae12b83fb0e8a 0x2594536c6850d29))) (q (q (w 0x29c616a82e894df 0x11045254a738246 0x17fc34b443d887a 0x292e1e280168883) (w 0x1ada53ac21505dd 0xd4c1b44a77865a 0x95c381874694f3 0x29ee4ed84b08e8f)) (q (w 0xd8a53ec4990975 0xcb410a8a7f93b2 0x2a0e19c86b69503 0x242a542c6a504d1) (w 0x295652a81270252 0x12ea543c62b0d91 0x106c1fb4a898a4e 0x9ec1344a8b87ea)))) (q (q (q (w 0x236c4ac8016951b 0x1f1c3f4879492b3 0x2a462d384af151f 0x12ca549c5e510ad) (w 0x1edc3cb4a958e12 0x2a5e36f86928f2f 0x932525c3791495 0x1fea54cc203040a)) (q (w 0x28dc3fc4a9b8ffa 0x2a7e1408268953b 0x136a550c34f0696 0x20343e64aa38aae) (w 0x2a9634e86c68f9b 0x95a553c6a309f1 0x1a0434a47458e8a 0x286628d8a189553))) (q (q (w 0x28a4531ca631015 0x93a555c62b0d92 0x2abe2fb8aad846e 0x1a3a541c5211505) (w 0x8541284ab1953a 0x276c2634ab3858a 0x1c343cd880b156b 0x2ade2c187ad1017)) (q (w 0x62255cc2bf049d 0x225400b4abb824e 0x5940af88959116 0x27f444d4abd82c6) (w 0x2af655e88c51286 0x24fc46089fd1131 0x2ade29d8ab693fb 0x1a5a55fc33306d5)))))) (q (q (q (q (q (w 0x19c0c44ac18d06 0x2b1604881869587 0x622563c6e7130d 0x6ec06e4ac9824a) (w 0x2b3621286269597 0x1134567c4f30ad5 0x16da568c1e303b6 0x17245604ad38732)) (q (w 0x2b561bf83dc8b93 0x1e7e40887fd0f3d 0x1ff43bb4ad7898a 0xf8c56cc7b10eef) (w 0x1a843694adb8b06 0x2b7e3fa86fa95bb 0x189a570c0030e82 0x2b8e2d985b7050e))) (q (q (w 0x189c140828704a1 0xc9419b826895cb 0xc56f8782864b 0x1fd43c14adf87f6) (w 0x2ba629d84c495cf 0x2bae3c888090ee9 0x2141284aed87ba 0x66428b84f895df)) (q (w 0x2bce169826895e3 0x16d257ac61f0b65 0x1a9433f4af78c3e 0xcec1344af985ae) (w 0x287c3634327864e 0x1c0638187008677 0x2b32381c2d501f5 0x16d412885b70502)))) (q (q (q (w 0x198c2d14acd843a 0x2bf63da857a95f7 0x2bfe255837f0b65 0x1d64580c7b70f45) (w 0x2c0e08f8a708eb3 0x2c1619f869b0d8d 0x12b2583c6a30cfd 0x1a4a584c5050226)) (q (w 0x28f42bf4b0b8d06 0x2c3651c857e947b 0x1612587c48f0989 0xbec4924b1188da) (w 0x1dee3db877a9627 0x282238fc70b0e3d 0x2c561b58369065e 0x9a4504831f06c9))) (q (q (w 0x160a58bcb15058a 0xe142554b1988e6 0x2c76084886c9637 0x1bee37e86fb0005) (w 0x123c2568a1315d1 0x24241c289108dfb 0x24ac1c28922963f 0x1d6e385875a9643)) (q (w 0x1b12591c23504d1 0xae43258361067e 0x2c960cb81ca8c97 0x95a385c70b0ea5) (w 0x11b41ee475395c2 0x1d063a0825695c3 0x9a23c1c78307f5 0xc8c1344b27863a))))) (q (q (q (q (w 0x1fa43f34323866a 0xf723f3c7b3066b 0x179c1ee4b2995b2 0x128457c4b2b870a) (w 0x2cb63e1877495f3 0x1a4a597c28305d1 0x1fa43bc4b318dda 0x2c760868b1c8ef3)) (q (w 0x12ba07bc0f705b1 0x11cc41542d995d6 0x28c0e64b3388da 0x2cde31085b4966b) (w 0x12aa59cc6610d8d 0x1bd40014b3b8a06 0xbec49a46f58dee 0x2cf628284ac8def))) (q (q (w 0xd8259fc5050afd 0x1e6c264423d847a 0x1c36256878f0e1a 0x2ba25a0c6a10da9) (w 0x14144374b43891e 0x2d1e1d085b6968b 0x160a5a4c1950391 0x13025a5c4cb143a)) (q (w 0x5040f14b4d8742 0x23c429d8900969f 0x394054848296a3 0x11b45a54b5381ba) (w 0x44c28286fc96ab 0x2d5e04180de8dfb 0x39406e84210905 0x14143848b0896b3)))) (q (q (q (w 0x3f42564b5b891e 0x2d7e24c84dc96bb 0xc4e18983110cfd 0x1ea25b0c06702fd) (w 0x285e2a583fb142e 0x34a5abc0a316ad 0x2540c44b63855a 0x2d9e236892296cb)) (q (w 0x1d6617c87590991 0x24a2593c329164d 0x10942da4b6985f6 0x126425e4b6b8b6e) (w 0x2dbe40687c096db 0x1b2a5b8c4d91219 0x17025b9c5c10cba 0x2c9a5bac4c90cc6))) (q (q (w 0x2dde1b483650586 0x12e25bcc10910dd 0x2dee28d86950cde 0x19c435a85ad05cd) (w 0x16b634c86950cd6 0x1ad41b2862113b1 0xb9a5bec6a1065a 0xa0435a867704f6)) (q (w 0x2e0606881e096ff 0x1b0a5c1c0c701c9 0x63c5354b858c56 0x298c32c418f831a) (w 0x2e263fe8810970f 0x1a0c2f6859b0ba1 0x127c2a684d89717 0xdac13d82ee971b))))))) (q (q (q (q (q (q (w 0x2e462a489ca971f 0x284e4eb8a130959 0x2e4e19689c3164d 0x2e5618f832f04d1) (w 0x2e5e2e38a2f0991 0x974169822505cd 0x2e6e40487ce9733 0x17125cec44f0c89)) (q (w 0x27a41f04b9f8cc6 0x2e862f9869693d3 0x61a3f2c7fd0fc9 0xebc3864ba380aa) (w 0xb4175470d891e 0xbe25d2c12b0312 0x20443ab86cb0cc2 0x1f443e987fd0fd2))) (q (q (w 0x1edc3ea85c4974f 0x17023d1c7a30cca 0x1e8c3ac4ba98cba 0x11ec2c947598992) (w 0x2e9c2e147a38a3e 0x1f163fe87c4974f 0x1ad25d5ca8f0b45 0x2e243e84bad8c2e)) (q (w 0x1f4e3f487d29713 0x16423c8cb9b0f21 0x22c5644b9b8aae 0x2ec605d818e975f) (w 0x62c05c80bb0ea5 0x79c0e881d3031a 0x27342a488a48173 0x1fa43e340bb932a)))) (q (q (q (w 0x61c01581828ea7 0x1a0c2f686968f8f 0x2ece09382ee8fd3 0x28245dac2a306d1) (w 0x28225dbc329164e 0x2ee61b2836b0592 0x282416180c7056d 0x2ee41948b27176e)) (q (w 0x2eee33b82e8976f 0x12bc27d80fd0d6e 0x2eb42d44bbd8956 0xbbc174820b0cee) (w 0x2e7e5cf84c8977f 0x131c5e0c9e70fed 0x2f162478bc38d1e 0x1adc28d85210275))) (q (q (w 0x2f1e002800d0dde 0xbba5e4c1970629 0x12b25e5c02b005a 0x8e254ec68f153a) (w 0x25f211cc2ab00be 0x2dbc3cd4bcd8c56 0xebc1c284c90b4e 0xa94546479b8b2e)) (q (w 0x2dbe02b85d0951b 0x2a325c7c329171d 0xdac17482ef05a6 0x2f065e0868e979f) (w 0xd825e8c12f0979 0x15245e24bd386b2 0x2f5e33d82e697ab 0x11c41f24bd98b6a))))) (q (q (q (q (w 0x2f7633d82ea97b7 0x2f425efc68b0ba9 0xaa436a4be18932 0x2f9620f859297c7) (w 0x63a380c7010005 0x79c0db81b9013a 0x6de2a684da813b 0x78a5f3c33f06c9)) (q (w 0x3040724be9818e 0x2fb62cb85c297d7 0x1fea597cb2f05d5 0x140b847e58fca) (w 0x147c31247fb800e 0x1ad435b85ad050e 0x1a5433882e70cd6 0x2fc616c83e097df))) (q (q (w 0x17125f9c62b0ca5 0x2fde1d78bf58b2e 0x2fe630b869b0d71 0x1aea3cfc79f098d) (w 0x32422c4bfb850e 0x18ac1d78b9697fb 0x5bc006816c972f 0x5be504836882db)) (q (w 0x171c5ffcb890d91 0x1f42600c3af0c56 0x146c25d47d18ffa 0xcc419082689807) (w 0x964130833c980b 0x301e2cd85ca867b 0x12f2509c48f1425 0x4b40c48c09805e)))) (q (q (q (w 0x1d943954c0b8cde 0xfec57387688e57 0x16c431243918722 0x19f421282eb165e) (w 0x146c50784c113e6 0x183c4f94ae7825e 0x2b9e097851b15ce 0x303645281591269)) (q (w 0x1ad2607c6730b71 0xba45e786770c1e 0x1b6a5e7c32d06ca 0x24b236cc6d90cd6) (w 0x1ada36dc8a102b2 0x26ba608cb7f150a 0x5c2609c973070a 0xa141124c1585aa))) (q (q (w 0x115c4f54c178066 0x16e02d8b6293d7 0x305a11cc2050471 0x18543544b638406) (w 0xf561bc83d48d53 0x1902321c6110c85 0xde41e946418c22 0x16761be859c87a7)) (q (w 0x128a1e8c37907a1 0xddc1d344a386f6 0xe8e1bb83a2874f 0x8ea1d2c3770749) (w 0x1844322423b840a 0x189630786248c8b 0x892313c60f0c4d 0x80c11142258406)))))) (q (q (q (q (q (w 0x89e10182268447 0x3da60bc6850d21 0x1a1434b40f78622 0x2a361018a8c8623) (w 0x278a308c6111739 0x181c30e49e3824e 0x8be0fe822e8c3b 0xee2118c1fd0461)) (q (w 0xdc41de43b986e2 0xeee1b883ba877b 0xe3a108c1fb0421 0x182c2cc438f86de) (w 0x84e0fd82128b33 0x2e82557c081155d 0x17745fb4b9d8d06 0x2dee3758b7a9743))) (q (q (w 0x2b9219bc33716fd 0x9945cc4ae58c1e 0x10f62a3843c96ff 0x2e5a5ccc5e11801) (w 0x80c5404b978bc2 0x38600880e09503 0xa37fc6ff0005 0x1c1c01340038df2)) (q (w 0x9e38280268df3 0x3b2027c70f009d 0x1c5c07647058e2a 0x3b638c80ec8e0f) (w 0x95a387c73d04ad 0x1d0c12b47158e7e 0x9e63a4827884af 0xfea183c75d060d)))) (q (q (q (w 0x1e041fd47178efe 0x1cf63c283fa8e33 0xfea39fc78707f5 0x1e2c22143fb8f12) (w 0x110e3c684428e87 0x16623a4c7bb0b31 0x1ef42cc475d8f7e 0x1dfe3f886688b33)) (q (w 0x1d0a334c7f30cd1 0x202437c4743901a 0x1c1640487048df3 0x1c1a3bfc8090efd) (w 0x1edc02747078ffa 0x110e3db8442809f 0x3b2394c7650e51 0x20143b540ed8eca))) (q (q (w 0x1c3e402870e8ecb 0xa38bc8050e2d 0x201c38a4003900e 0x1c6640387188e2b) (w 0x1cda398c7f50e61 0x1fd43b447378fea 0x1dae3fa876e8ed3 0x95a3a4c7f50e91)) (q (w 0x1f7c39e42578fbe 0x1bfe3d586fe8e7b 0x1d8239fc7ab0e7d 0x1d8c38947618ec6) (w 0x1c8e3b187228e27 0x1cb239dc7630e75 0x1d8c3a6472d8ec6 0x1d8e4aa80168e9b))))) (q (q (q (q (w 0x5a202c405002d 0xddc00b437b86f6 0x1dbe45a801686ef 0x5a3c0c953002d) (w 0xde400b436d86da 0xdf61be801686f3 0x5a1ffc3ff002d 0x23ac00b44098812)) (q (w 0x1e1e4a580168f0b 0x5a3c4c93b002d 0x257400b478b927e 0x1eae4b080168f1b) (w 0x5a3dbc943002d 0x253c00b47bb9242 0x1efe42680168f7b 0x5a3efc947002d))) (q (q (w 0x20a400b47f1920e 0x5e43980168fe7 0x103200ac0150819 0x2c20647f59172) (w 0x46008840c8017 0x1d8a206c8d70fe9 0x8242ce476391ae 0x3de10380f68b3b)) (q (w 0x1e023b7c1f90edd 0x22dc1b6478191aa 0xdf6104837c86db 0x16623aec2010eb9) (w 0x8043a445998402 0x1e1645587848e93 0x1e223c3c8cd0f0d 0x23043c54789917a)))) (q (q (q (w 0x1e3646f878c8f17 0x1eda3d5c8e30f55 0x22cc3dd47b7918a 0x1ef646887bc8f77) (w 0x1f7a3dfc8430f7d 0x22bc3f847df9192 0x1fce41087f28fe3 0x2b3200bc869002d)) (q (w 0x1b8c5be47f58bf6 0x38600280e08ffb 0xdea3cdc5dd0f35 0x12ec260849d0736) (w 0xb411248058a36 0x2562403c2eb165e 0x26fc0058011002a 0x153c2ac80109013))) (q (q (w 0x189414586b6901b 0x130421286751043 0x20a628d89f30976 0x2136126827b044d) (w 0x21ce11b85f7155e 0x22d610e82d505d5 0x22e608e812d0f09 0x235e48483af1225)) (q (w 0x132c24b83b10df5 0x18ac48948eb898e 0x26c41c28974920f 0x24ee2f289109243) (w 0x24aa49fc5e51361 0x17ac4b449438bca 0x17a449149478bca 0x17944d7494b9256)))))))) (q (q (q (q (q (q (q (w 0x208641086b2929f 0x24424a9c4b9084a 0x291a4aac9090bd2 0x74a4aec38d0136) (w 0x74c05e81d11762 0x1a3c3f2865a817b 0xda23f2c5eb08e2 0x13ec2c0496186a2)) (q (w 0x2b361bf84be948f 0x2df615282b101b9 0xb4c5d8c03705cd 0xcdc152826916fe) (w 0x2dfe5e7836b06ca 0x7325fbc767071d 0x2b7a5b1c2ef16c6 0xf92600c4930922))) (q (q (w 0x42454a4c1988da 0x82c2d34c1b8a0a 0x12ac07e866305de 0xa1c3124c1d8966) (w 0x28dc3e18c1c983f 0xb9c2148c1e9843 0x19ac33886b50d6e 0x1adc1408a84983f)) (q (w 0x1a8436b4a858d76 0x2dfe1968b7e9847 0x309616482c304d1 0x2a920a1c1430df5) (w 0x119c1fd4c278a6a 0x19dc35c4c2988c2 0x30b630c86509857 0x1b4a617c67509bd)))) (q (q (q (w 0x1ada618c6290a62 0x15ec36384fb0d36 0x157c24f8af09867 0x59c07d4af18d46) (w 0x47c0ca82d50942 0x1cfc3ed861c986b 0x30de20b84b28fb7 0x15fa61cc4fd0955)) (q (w 0x30f627e8c3b8a6a 0x224261fc6891845 0x1892620c93706a6 0x276c2564c438852) (w 0x1eb451b89fb188b 0x2022623c57f0f5e 0x1a9435b4c498aba 0x159c1a98c3e9897))) (q (q (w 0x13fc61d45678dc6 0x31363158bec9877 0x313e1a385430d91 0x149c628c1350975) (w 0x315621486b698a7 0x202262bc3bf13c9 0x293c35b84290a26 0x148c5264c598d42)) (q (w 0x15942af880898b7 0x165c31585c098bb 0x19445fc86c298bf 0x2c00887aa97f3) (w 0x21c0734c61938e 0x1b8c6114c638146 0x319e03d8bea98cb 0x372634c6170ca1))))) (q (q (q (q (w 0x1612635c0c1014e 0xd0c3634c6d88ce 0x8042d288ca8687 0x52c0a14c6f83f6) (w 0x1b8c1a98c228287 0x294e0b48a5298e3 0x742639c5431145 0xe9263ac8170e56)) (q (w 0x12fc63bc427006a 0x136a63cc135039a 0x319c4ac4c7b8aca 0xa5c3624c6798c6) (w 0xdbc2554c7d852a 0xa5c3644c7f86e6 0x1b8c5274c81852a 0x321630585a49907))) (q (q (w 0x1ffa643c04b0b89 0xe2c6004c898ea6 0x322e63f84ad0966 0x10fe21c843f0b81) (w 0x3236196832b1109 0x168a024c049190d 0x3fc2864c878b2e 0x1cf437d87a70202)) (q (w 0x182436140ff8f06 0x286c4e24c8f8c1a 0x10642d14c919382 0x32561e185ca9927) (w 0x1aca64bc499097d 0x10dc3614c998c2e 0x321264dc53f0b06 0x12646284c858c0e)))) (q (q (q (w 0x327601d837698a3 0x2c00a80110f0d 0x328624c8a44993f 0x2e4a651c1370f19) (w 0x3272652c32d11be 0x1a7c3624c9d8406 0x12f4211852c994f 0x32ae3e987fe9953)) (q (w 0x1e0a656c01506f1 0x32c61de8caf8ed6 0x5400580110f6d 0x2b641f24cb39322) (w 0x202265ac58315b3 0x1ae265bc5290a2e 0xe241f04cb98d4a 0x2fe38980be9977))) (q (q (w 0x12ec25e84230749 0x32f600381230e27 0x32fe45285431399 0x330629f85350e7d) (w 0x330e29f85350f05 0x33162828109188d 0x318261cc4911871 0x293a630c9c7002a)) (q (w 0x11142414cc78dbe 0x2ddc1598b269993 0x1612593cbb9176e 0xb9a234c50308d2) (w 0xef25bbc2070406 0x2b642bd4bb78eda 0x332e19582ee95b3 0x25bc44b8b271055)))))) (q (q (q (q (q (w 0x2c9c4194ccd917a 0xf1465648339356 0x48c1bc4cad877e 0x280624c8a00999f) (w 0xfd2668c07b07ed 0x1032669ca8b074e 0xdf41bc8207160e 0xfdc545848699ab)) (q (w 0x336622383f699af 0xfba2cec6130b39 0x12f266dc3f7005e 0x28e42564cdd8246) (w 0x2ec41744cdf8afe 0x338615986429763 0x331a61fcc3f15ba 0x1ed42bf4ce398aa))) (q (q (w 0xe5c23e83f099cb 0x12841bd4ce7810e 0x15fc50f86c299d3 0x33b606080dc99d7) (w 0xef2677c4490c89 0x10e42c147718ee2 0x24f2678c45d07ba 0x10941d24c7f98fe)) (q (w 0x10fe21f858299e7 0xdea67ac04d0771 0x10cc2e04cf7878a 0x10fe21f8437886e) (w 0x8ba67cc3a907b9 0xf7449c4cfb8766 0x136267ec37106de 0x9d41084cff8aba)))) (q (q (q (w 0xe3408584b28423 0x1ec454d868e9a03 0x1732682c57f1a07 0x1a04683c5cb0b92) (w 0x342e07a81a89a13 0x15ea686c2a906cd 0x1ed44004d0f88da 0xcb41744d118afe)) (q (w 0x131c32f8b849a27 0x345e23785829a2b 0xa405a4d1983ea 0xba268dc0e301ca) (w 0x11d42c84d1d824e 0x23fa690c55b1a3f 0x2c2a8858f0a22 0x34841ea83f108f6))) (q (q (w 0xe437886990be6 0x58c3c2808b0312 0x348e47d815d02c2 0x77c0ee82b101a5) (w 0x11ec00a80d38aa2 0x101c0694d2588ea 0x1634375852e81a7 0x14be00a855b1a42)) (q (w 0x14bc37887a311fd 0x3c408c8d2501a6 0x1fc04887851172 0x348c3e38183030e) (w 0x2840dc40d391f6 0x1cac39480b9013a 0x62c38340a183ce 0xfec04e87010e4e))))) (q (q (q (q (w 0x19a4258869d0716 0x257411680a10f32 0xd1c089848f174e 0x23bc3158431059e) (w 0x24042b888e702b2 0x23c427d851b0a22 0x1a545368a070d02 0xcf40f387a30c4a)) (q (w 0x23e447488a910d6 0x175c18b82db111a 0x23d42f988f70b2e 0xa4429886990bf2) (w 0x28419988fe8143 0xda413e8823059a 0x23fa297c6f106ca 0x23ec29782c3180a))) (q (q (w 0x1bc41b483651156 0x1444005813e8a5f 0x70c077833d0a36 0xfb41668189030e) (w 0x163c240847508f6 0xda413e852f0b22 0x23ec37883650d32 0x1bac34a41c385b6)) (q (w 0x70e06981c2867b 0x1a642fc8b7f11fd 0x70c47288ab11f6 0x1b9455441c38de2) (w 0x19a655483588a5f 0x352383c32d11fd 0x257622a82b100b2 0xc421581c10169)))) (q (q (q (w 0x70606f80e504fe 0x164c0c4818712ba 0x9fe24080910b22 0x97418482cd06d5) (w 0x1206378827f0cd2 0x6240c387fb027d 0x16441f68475002a 0x281c050851b0a22)) (q (w 0x2afc3128a6d11ca 0xdac47f87a316fe 0x208c2408259054a 0x1bc434c85f904fe) (w 0x22ac47d80d30386 0x34e2478a9c8143 0x23940e1c2fd11cd 0x46c03f878487db))) (q (q (w 0xb32240c183030e 0xcb41b582a5066e 0x1bbc13f83ed0cd3 0x62213fc0a111fa) (w 0x12044aec08b0256 0x1ba45c789d88903 0x9fe13f88fe971f 0xfb25d3c6ef179d)) (q (w 0x23fc3778365065a 0x9fe05088fd04fe 0x12040ae81610f09 0x239c17e88e512ba) (w 0x28605088fd04fe 0x130213fc5e30d1d 0x11e40e043ed8a36 0x19a40088077018a))))))) (q (q (q (q (q (q (w 0x46c09583650f0a 0x22ac47d8ba7065a 0x70628f85110dde 0xbd43e6862b0b8d) (w 0x27dc1d7870d0f1e 0x24042eb88f111ee 0x14bc34c8a6d0d06 0xbf408988fd067a)) (q (w 0x148443581c111ca 0x239c05088ed09f6 0xcfc5b941c18dde 0x1f4c40a83690cd3) (w 0x18ac3d08b01184a 0xebc58784850642 0x23dc29884470d6e 0x24042eb88f1083e))) (q (q (w 0x1a0c2c9858f0cd6 0x14bc34c8a6d140e 0x23b445588fb067a 0xa9460849f78dde) (w 0x2394196836506d6 0x7044fb88fd05fa 0x239c05088ab11f6 0x16ac41040a18dde)) (q (w 0x2dec335841f0383 0x23f419e8699140e 0x164c57388e505fa 0x1bbc05088ef0a36) (w 0xcd432840a191ce 0x281e40a86c893ef 0xf4a573c6f10d31 0x137c2a98d2380ae)))) (q (q (q (w 0x1545b74d2589ba 0x349e2f588ec96df 0x2aa2050c0a111fd 0xbd42e24d298dce) (w 0x1f3426284cb0cc6 0x11bc4114d2b93ce 0x34b6033807707c6 0x313c0f4845b1485)) (q (w 0x13ec25b888d07e2 0x20840b080610c56 0x316c03f85f9030e 0x19ac094886b1172) (w 0x290e34a868311ee 0x1f4c40a862b16e5 0x22343d08b01068e 0x61c0a081610996))) (q (q (w 0xebc69587731a5a 0x1a0c47b8a4311da 0x29b434a88f116a2 0x34a448088ff0dda) (w 0x28447982fd11fa 0x23fa45cc5d71172 0x34ae34a8a438dda 0xbf445c88fd0cde)) (q (w 0x290c34c48b991ce 0x22e417e88fd1a5b 0x279c26348b991ce 0x34aa698c7ad1a5f) (w 0x11b456c4d339816 0xdfc1f584fb11da 0x12745a884bd0976 0x34a4699878502be))))) (q (q (q (q (w 0x70c47e8d2d0bae 0x6240c1806700a6 0x70e05088f31172 0x15fa45ccd2916a1) (w 0x2fb447a4ad99a62 0x23b440885f90fa2 0x18ac2eb8b990d92 0x34b621286249733)) (q (w 0x160a698c6170b45 0x179447a4d339a06 0x34d63718b4091eb 0x17ac699c46d1a65) (w 0x34e62828a129a6f 0x2b6269dc0830311 0x34f64788b51091e 0x1ad269fc6ed0d29))) (q (q (w 0x2c5419983651542 0xbd41798b989543 0x21ac08985051426 0x19ac34188f71542) (w 0x23fc3768d3f0d32 0x23ec45c8d291202 0x23cc17e88fd1156 0x23c40e188ef0142)) (q (w 0x185c5f948b991ce 0x24042eb82b911ee 0x2afc33586830d6a 0x34fc1998d290d32) (w 0x2c2443588ff0dda 0x1e743d08a37066a 0x22340ac853d098e 0x23cc478848f1172)))) (q (q (q (w 0x23f40e188ef0142 0x196a0e1c8e705fa 0x1fc1bd48b988e6 0x17e62fc86969543) (w 0x70c5ccc6851a55 0x70e47382fd11fa 0x2f2c3c282d513c5 0x2aec195818300a6)) (q (w 0xebc5a54abb824e 0x3506236853d1a57 0x2aee0e18abb11c9 0x137c26e844d07a5) (w 0x1e126a1c6850942 0x6240ae81610106 0x5840c34d458306 0x17026a4c0771a8f))) (q (q (w 0x1e126a5c62d075a 0x35246a2812b0236 0x19643f385849a8b 0x353e23985849a9b) (w 0x1ff26a8cd03167d 0x1b8c5bf88ab11f6 0x208a6a9c8ab11f6 0x7a40f9888d1a8a)) (q (w 0x35560ac89d69a8b 0x70c4728d5311fd 0x355e08d81829aa7 0x35666ab87c70f09) (w 0x34da538c11b14e1 0x1a2c47b4d5b8a86 0x15c47684df0bc6 0x123c47881870902)))))) (q (q (q (q (q (w 0x2a6c256868f091a 0x2cfc3d787b1146e 0x35146ac818301fa 0x15c0c344818a0a) (w 0x12042988b5109b6 0x27b447b44819ab2 0xbe45d882290b7e 0x1a3c31486610bae)) (q (w 0x2a6c3838c4f0d8e 0x1eb43d8875b13f6 0x150c1a38b3f0f72 0x57c0b18785111a) (w 0x5044738d3d02ca 0x14146a989010902 0x2aec4358d4511de 0x28447981c311ca))) (q (q (w 0xcb42d68c1e8903 0x23fc2dfc6ed1a7e 0x70c472848111fa 0x2aee3388d128903) (w 0x70c4728481025e 0xe9403f81889a27 0x340c2c24d3d8076 0x23f423685eb1aa7)) (q (w 0xe642d788ed0d2e 0x148c4358d451a7a 0x283c6298c9d09f6 0xbbc33e82d517a2) (w 0x4bc05088f305d2 0x344c0e188e50902 0x70e0e188e5065a 0x283e0c180530311)))) (q (q (q (w 0x23fa629c65f15b1 0x30c42e041c38386 0x60a689c3af139e 0x2cbc1124d3d82c6) (w 0x35160f98d4e965f 0x1ae26acca371611 0x1a7c5354d5d8c42 0x1b24363843b0c66)) (q (w 0x357e4f389fb098a 0x3926adc1e91ab5 0x284a6b0c0c708b6 0x44c5094d6382b2) (w 0x359e1a983649acb 0x2d826b4c7ad0af5 0xb842d34b6181fa 0x2c045034d6b895e))) (q (q (w 0x35aa503c9cf0c56 0x2d0a6b5ca370f86 0x13ec6824d6d8752 0x35c62cd85b49adf) (w 0x239a6b9c49909bd 0x70c4228d7585fe 0x239417d88e69aef 0x35dc69488fc9af3)) (q (w 0x1a0437386929aef 0x35d66ba88fc9af7 0x35f618f8c251629 0x28326bfc17715b5) (w 0x35e26c0c3330a4e 0xae43294d83865a 0x361669a83630c52 0x211219dc33b0afd))))) (q (q (q (q (w 0x341a6c3c1c31aea 0x362634185ed0b36 0x362e34185ed0d25 0x239c47b814f1a29) (w 0x2114342868311e2 0x34fc4fd89e70386 0x24042bf87ad11fe 0x29b268acd871aee)) (q (w 0x18c43614d778dda 0x5140a687009b1b 0x363e3c183fb11d6 0x18c41d5843d0e85) (w 0x170221ec9fb13ce 0x36462658743945e 0x364e3d9861713ed 0x21143358d830d6d))) (q (q (w 0x13ec6c386950386 0x361c52188ff1a2a 0x298e53186509a2b 0x2ee26c1c4990971) (w 0x21ac5218d7d9afa 0x22340fa882303e2 0x70c4228d1503d6 0x208e6c388fb1156)) (q (w 0x2a42435c6811845 0x30941b0488d870a 0x208c5cc8b509487 0x286c47f48239a52) (w 0x2e6637386d696a3 0x70c42288231ae9 0x34560398bda9047 0x2dd64f387cd16e9)))) (q (q (q (w 0x284a6c3c2f10d89 0x1bc46ba4d958a92 0x208c47981c3108a 0x8942d688fe9047) (w 0x2ec4173836b04f6 0xbfc47e86950ce2 0x70c422882311ce 0x146c35d42258e0e)) (q (w 0x6c60d881d084f7 0x12ba383cb890d89 0x5dc26448239756 0x1e544f3877907c2) (w 0x5de24784af0f1e 0x70c42282251af1 0x2bee57d84ae844b 0x16925d5c3850965))) (q (q (w 0x2b626bac5970bb2 0x13ac2564d79892a 0x53c26444eb89ce 0x366617f891e9b2f) (w 0x12ea6cdc6f10b1d 0x2b226cec4b90072 0x17d41e94d9f8112 0x101c26c86970bfe)) (q (w 0x23a434284f309ea 0x368e17d89049b43 0xbbc17482d51939 0x368e1968da29b4b) (w 0x23a26d3cda5097d 0x14142594da99422 0x3c41b64dab8212 0x13bc27a8d9d0976))))))))) (q (q (q (q (q (q (q (q (w 0x36be3148d889b5b 0x1a546d8c6ed12b5 0x36d6375858e9b67 0x21c26dbc6ed14ed) (w 0x36dc19989050dfa 0x25144ad86ed0d6e 0x257c6d6893d1b36 0x36844a08db30d02)) (q (w 0x13bc27984f706e2 0x36b60f68b189b43 0xa1c1b682210c49 0x36ce17482ef05aa) (w 0x46c6dcc12b06d9 0x241419686b91b66 0x13bc27b840105fa 0xbf448244f792b6))) (q (q (w 0x14f40f48ad89b67 0x13dc4ab4dbb82b2 0x130227bc91f1b42 0x255a6dec1330736) (w 0x247c6d08dbf85fe 0x2b8227bc4f71096 0x36861b783710bd6 0x1a1c31c83c10b95)) (q (w 0x370610e82ee8783 0x16362a984750b19 0x23a26e1c68b1929 0xdc42644dc5812a) (w 0x156436c4dc786e6 0x54005836c9b93 0x373603383e09b97 0x137a644cc890b4d)))) (q (q (q (w 0xccc35d4dcf8d16 0x374e04a81849ba3 0x36e2522c68b1489 0x32243474db981e2) (w 0xb5410d836c9913 0x375619682e905de 0xbf44828db912b6 0x12f26dcc91f0386)) (q (w 0x8744744dd78732 0x376e29386b89bb3 0x188435083310d69 0x377e17f884a9bbb) (w 0x1fba6dcc91f1b72 0x37861ba83730d36 0x4940e680290301 0x2a0e3758a829bc7))) (q (q (w 0xa940d48b1711d1 0x22dc1b58365061a 0x13dc19986ed12a2 0x164258bcdb912ae) (w 0x1c2c3e54de588f2 0x379e18683648f97 0x1bb458b81a70616 0x13de6dc895709ee)) (q (w 0x2c5e26e844d09bd 0x379a6f4c6ed06c9 0xa9454f4de78dda 0x254445b836506d6) (w 0x37ae34284dc953f 0x1bb435a8de7153d 0x2a7c3358d3e953f 0x379e047817e953f))))) (q (q (q (q (w 0x60a435c6df10d5 0x36aa6f6c0f501e2 0x368c4254def946e 0x247c27b8a9f1bda) (w 0x12f227bcdb912ae 0x12ea54fc4bb0846 0x2240c44ca99952 0x23a20e1c1c31b47)) (q (w 0x13dc4ad4db98bfe 0x37b63738a6c89ef 0x23a26f8c141030d 0xcfc1b44df38bea) (w 0x37de6f9894c9beb 0x24e26fcc5d70d31 0x17ec4744dfb9b72 0x1b9434086929bfb))) (q (q (w 0x37fe297895e8dcb 0x380626c806109b9 0x380e1b7837115c1 0x38160b483cb09b5) (w 0x3802703cd7712b5 0x138a704c6850932 0xe8c2db4e0b82d2 0x27843284af795ee)) (q (w 0x37cc56049e18b46 0xdcc08684ae9583 0xcb45f74df386de 0x2fbe4a286f112a2) (w 0x19ac1d284250d65 0xf5c28d869516f6 0x25140028dfd0de2 0x69c2798db496f7)))) (q (q (q (w 0x19ac35b830b037a 0x1bc40068b7b0d22 0x1a425bdc9450a36 0x27cc1f6866f0b56) (w 0x1bc45bd8c031052 0x1ada1f6c9450a36 0x12bc0de878f1bc2 0xdbc1b980fd027e)) (q (w 0x6f6482893d059e 0xdc458785311b69 0x23a403e81888d23 0x1e7451b8df31096) (w 0x1400681bd0d22 0x241449e89450de2 0x2d3c38641bd97de 0x33c18681130ab6))) (q (q (w 0x6940d388710022 0x13ec27785210a3e 0x24141f6893d037a 0x2534006895117de) (w 0x1f40c341bd928a 0x25040de895a87db 0x1b4c67086d6837b 0x36e457389448d23)) (q (w 0x381c56081bd1272 0x257a0dec91f09ee 0xdcc1b88ae91552 0x1de42f08e0293e7) (w 0x36a449c89f30f42 0x2b044a68e071282 0x1a3a0decdb1037a 0x17ac4f9c77b1002)))))) (q (q (q (q (q (w 0x1f41274aa99b42 0x288e511893c9583 0x2c625a7c49918b5 0xf2c2714b7b83ea) (w 0x2a260948a8897df 0x1fc0c34ce18932 0x36a650483609b43 0x23a26dac6750d6d)) (q (w 0x1bbc2c74de180fa 0x19ac33a8e009be7 0x381e5f286ba9bfb 0x294a706c2cf0efd) (w 0x4bc5114e0f8aae 0x371c4a04a2381fa 0x36ca708c14102ca 0x28dc257893d025e))) (q (q (w 0x62470880fd0f3a 0xdbc1b98de1030e 0x6f44ab84f71bbe 0x128407d41bd923e) (w 0x13de0af811b05aa 0x372a6d9c20b0499 0xaac1b44dcb8022 0x372a709c24b1bc3)) (q (w 0x17f44744dcb92a2 0x60607e81809c2b 0x28dc4f384af1c22 0xdbc1b987f90fee) (w 0x61c02f824c9c2f 0x1fc70a80a1043a 0x386614686268143 0x386670c8e150b75)))) (q (q (q (w 0x11d470dce1507f1 0x19cc28884f89c3b 0x88401e85b71c32 0x127c2a6836d0256) (w 0x38746e581bd09ee 0x16da70cce150142 0x38641ea859b1bb2 0x28470e8e1507ea)) (q (w 0x386423d8e1a9c33 0xb546ec82ea9c33 0x38641ce836d0236 0x12746eb40a18142) (w 0x2866e280a09bb3 0x377a70cc59b0b6d 0x622050c91f0142 0x371617f884b1b8a))) (q (q (w 0x371470dc12f1bbd 0x5940c34dc5923e 0x212c70b868e9c3b 0x1fc4a485e505fe) (w 0x212c08d812b06da 0x2846e2893d05fe 0x2d9424040a1923e 0x247c6ef80a11b8a)) (q (w 0x1dec56183e08143 0xdbc1b8868f1002 0x212c05089390bd6 0x19c0c34ac39b32) (w 0x1de41b68e1107c2 0x1e54095811b13ce 0xbfc257884b0f1e 0x2b0c07e8e1b127a))))) (q (q (q (q (w 0xdc405089390bd6 0x28648f836f06e6 0x2b0e22384490db1 0x24146ccc2fd123d) (w 0x2541fb40a18142 0x12e433a86b29b8b 0x174a6efc41b083e 0x2b9a708c68b0786)) (q (w 0x147c4ad4e178bfe 0x386c37885929c37 0x255a70dc0a112ae 0x255a70fc0a10d2a) (w 0x255a710c0a10d32 0x224a6ffc0a11bfe 0x13346e581590ab6 0x16442c9853109da))) (q (q (w 0x1f545808a6d1282 0xdc46ff862b0b82 0x255c48f837506e6 0x38842eb8e1b0142) (w 0x2844ab8e211bee 0x37fe14586269bef 0x2844ab86f11bed 0x386e2c386949bef)) (q (w 0x366a710c5f50d2d 0x386c70f85898b12 0x366e6fb80a112ae 0x17043ea877b19f9) (w 0xdd41b883d70bc2 0x2534340895f0c56 0x284449c4e1b8d06 0x37dc22d8e1b9c36)))) (q (q (q (w 0x2844ab8d9b11d2 0x2844ab8df70b12 0x16242c38e1a8b13 0x2844ab88e91b36) (w 0x2512050cdf708b6 0x1de42eb80a11c06 0x1a8468945879bf6 0x1dcc34087cd12b6)) (q (w 0x25045748cfd12be 0x23a42fa894d14da 0x1e846dc893908da 0xdcc1b885d70b0e) (w 0x1a64050894506ea 0x16262508a448b0f 0x161a67eca210d91 0x247c6df85879b62))) (q (q (w 0x366e22383f09a27 0xfdc07d807f0809 0x136c26f84470ce2 0x57c1b64db1877e) (w 0x1fc1b64db982ca 0x37de24e87029b7f 0x37ee03e808906d9 0x247c17e8a671209)) (q (w 0x344c425858712ae 0x37dc6fd4e038282 0x23a40de81411c06 0x247c17e8905025e) (w 0x344c425858712ae 0x7a429e857e9bef 0x21c44f388930f5a 0x1c0c4f18dc702ba))))))) (q (q (q (q (q (q (w 0x13dc24e82d51282 0x4bc0508945037a 0x1362381cd131096 0x4bc0c4489387a6) (w 0x37dc3818dfb1b8f 0x23a427d82fd120a 0x212c48f858712ae 0x27641b247039a26)) (q (w 0x17ac49c80951566 0x212c4a888b70dc6 0x23a434785d71a26 0x1fe417e8905065a) (w 0xdcc27d84ab146e 0x247c381893d06de 0x61a6fbc58712ae 0x22dc5e7812b1b72))) (q (q (w 0x2ba44a084f71bf6 0x24143c789e706e2 0x12ac47481bd05fa 0x24f41b7837309f6) (w 0x255c05089450e06 0x344c425891f0b0e 0x35c26fbcdf712be 0x177c4a4894d043a)) (q (w 0x37dc2eb86ab0bca 0xbf448288e90d1e 0x13ec2558a370ff2 0x1c0c49e836f06e6) (w 0x256c2c38957123e 0x35c609381c88e07 0x288a6fbc2370499 0x344c425836f06e2)))) (q (q (q (w 0x256c50d895f0a76 0x255c48f82fd120a 0x2844a287030b0e 0x380e2f2868e9447) (w 0x1fdc5118dc11292 0xcb44af8ae913ce 0xbf447489051436 0x1c0c48f837306e2)) (q (w 0x255c050894512b6 0x36644ab491f8b0e 0x4bc53e4a238b0e 0x6140b28dd49b33) (w 0x6f427b88e91bf6 0x2504511890512b6 0x3756689884b123e 0x212c0de83391ae1))) (q (q (w 0x24144ad87031a26 0x17a43474d719446 0x31fc51b87f91c37 0x24f46b888710a0a) (w 0x250451189051b32 0x344c4258703123e 0x161c4ab80a1128a 0x334c2eb868e9c3f)) (q (w 0x3754095836d078a 0x23a46fd8e1f1272 0x141463f8a370ff2 0x366449e8d7110e2) (w 0x2524511890509ee 0x255c0508945037a 0x1c0c689884b0b0e 0x360a27bc91f1282))))) (q (q (q (q (w 0x2f5c2db48718732 0x38541968481043a 0x24e4689884b10e2 0x255c05089451552) (w 0x250427b895b0b0e 0x288c4828703123e 0x372c2ae89f88903 0x3f43158db112be)) (q (w 0x28dc3e684af0b82 0x177c34787f90fee 0xe546dc8a45129a 0x22dc1b88481073a) (w 0x6f41ba836f06e6 0x212c438893d1c2a 0x251455489391a26 0x13dc2c389570142))) (q (q (w 0x6f6381891f1282 0x372c03f8cd909b5 0xe546dc836d195a 0x38544a888b7073a) (w 0x2514554893909ee 0x212c2c389570142 0x6f424f84a11a26 0x36fa240c91f1282)) (q (w 0x372c1df83f50116 0x127c24085b30c3e 0x38540de86790942 0x250427b8aa91272) (w 0x344c425895b123e 0x2844a2858712ae 0x6f624f84dc8143 0x3762240c11b1169)))) (q (q (q (w 0x1b7c34a44f7823a 0x168c27d8c988b0f 0x212e16e877e8e07 0x12e2474ccab0d1d) (w 0x1b844fa491f8a36 0x4bc17549398a36 0xbc01c8184928b 0x2536200856e9293)) (q (w 0x61a4a8c4fb0d71 0x67418a495f812a 0x336c21283a6833b 0x543c549f987de) (w 0x288e4c080110016 0x2aa608d812b0f15 0x136c26e83cf19d1 0xaa43224c7f8d16))) (q (q (w 0x87416982e69933 0x296615f8a5899b3 0x336e01c84b7074d 0x141458481e91619) (w 0x106427383fa961b 0x32863458ca099d3 0x344e1a0834514d5 0x17042e2829d045d)) (q (w 0x2ff623b8bfc9ae3 0x32e26a5c5e11a95 0x1c0265cc269064e 0x1efa6d8c107022a) (w 0x21740058011002a 0x69e18681a69b73 0x36fe23a847b0021 0xa2c184c30904d1)))))) (q (q (q (q (q (w 0x9226e5c6b70d66 0x922014c0330052 0x33fa6eac0370056 0x77267fc689093e) (w 0x146452641a7834e 0x232c2fd88a8949b 0x1e6e247879a9bb3 0xebc5d08a2f0995)) (q (w 0x385627d8a129bf7 0x233a70fc5ff1151 0x17fc2fa88bb1bf6 0x150c2bf4e2383fa) (w 0x389e31585c29c4b 0x7ec714c3850b4d 0x32ac2e14e2b8402 0x46c095876e9957))) (q (q (w 0x18ac655868e8edf 0x292652484c69957 0x389e10081fd1c4d 0x38b628f86250d69) (w 0x2964608830f19b2 0xdac1b28337057e 0x234c0fc88a9065a 0xc943b78da49823)) (q (w 0x9342db8235046e 0x3042717c59b1b4b 0x8d41254c118dde 0x87466c826914b2) (w 0x18842ef88a9119e 0x175c19688d303f2 0x233c29d8dfa9c63 0x7f4340868311c2)))) (q (q (q (w 0x1d6c19f82f89bf7 0x2e8447087d710d6 0x388c46785310a76 0x7f46fd86930bea) (w 0x17ec34c4dfb83fe 0x53c6fd88cb1c47 0x38ce60888c71162 0x38ce7198a6d1185)) (q (w 0x38ce7198a111175 0xf8c45f806714cd 0x5043ea877b1656 0x37ec5d083af08da) (w 0x17d445d88cb119e 0x7f42eb85ff0bf6 0x29b44618c11118e 0x1a644588e331082))) (q (q (w 0xd9419b8a0894cf 0xcb446981f906d6 0x299e53388a89bf7 0x38ba6ebc4991bad) (w 0x233c4658095043a 0x177c2f288bb1152 0x234c0fc85d70bd6 0x3692717ca6711b2)) (q (w 0x234c0fc8095043a 0x22ec637859b0bde 0x18ac2368649119e 0xd1c2a18c4f1866) (w 0x1f0c6fd88891152 0x1ed43fb89fb0ff2 0x3044463868f1002 0xcb417f88411c5e))))) (q (q (q (q (w 0x30ce53388d91162 0x33646ee8a5914fd 0x2384527861718de 0x1a3c3fc87c31866) (w 0x2104454832d1c5e 0x7e453388d905fe 0x2f62533c8b111a6 0x2bca53fc21d0bfa)) (q (w 0x7e417782e9042a 0x1b8c5334af391a6 0x30ce2cd8c9497b3 0x7f43768cab11b1) (w 0x1bb453341fd8402 0x8dc3b78af2992b 0x2d0c4614af3846a 0x4bc3b788bf079e))) (q (q (w 0x27b42e982e90752 0x15ea3b7cc11118e 0x19dc29d86b909f6 0x4bc5f082e91186) (w 0x38ac30b837f117e 0x232c637846d0b4e 0x7ec2fb85f11176 0x2d0e60888c70402)) (q (w 0x173c4618d6d117d 0xba4336868b025e 0x2bcc5a189ed0ede 0x22c417f88411152) (w 0x2c623b7cc11118e 0x18a43b749ed83e6 0x1fdc4f387f90f86 0x1a3c19688010f6a)))) (q (q (q (w 0x7f44678c9511b2 0x1dbe5338bd911c2 0xb2c32c8473103d 0x92a40fc8a90572) (w 0x22a45798b43042a 0x7e450482ff1082 0x1ed43fc87c311a6 0x313c444832d1002)) (q (w 0x1dbc40f87f713f6 0x236434787ff066a 0x23840fe88cf192a 0x30444638a6717b2) (w 0x1dbc40f83611162 0x1a3c3ff8335065a 0x30444638c9511b2 0x232c7188a7e83f3))) (q (q (w 0x17ac2f288a91176 0x299c19686ed11b2 0x2ffc2e141f983f2 0x1dbe21283a283fb) (w 0x2d920fcc1f911b9 0x1094572481f825e 0x3362420c5b50b6e 0xbf44584889863a)) (q (w 0xf42463c8d91163 0x22b2469c5cd089e 0x1942458c1f91162 0x22c446c4a678c52) (w 0x238471388ce9163 0x22ea46cc6810d06 0xc5c1714a7f9c3e 0x10b4146862495e7)))))))) (q (q (q (q (q (q (q (w 0x2f662818c6c9687 0x17b445d8e2b1195 0x1f0471388cf0be6 0x1dfc3f788e10f9e) (w 0x8040ff869b0d42 0xccc43345f38bae 0x12bc27d81130d6e 0xe143e487971636)) (q (w 0x37640fc88ad1c56 0x123c45885f30bae 0x1a644588a7f11ba 0x237445886ed1162) (w 0x219e29086b68be7 0x237445dc6ed0d31 0x238633a84be919f 0x12f435a80fd15e5))) (q (q (w 0x169c2d2837f0c2e 0x1f5c3e7870b0f86 0x232c335866f11b2 0x22a437685fb0d2a) (w 0x22b410081fb03fe 0x22fc46785d703f2 0x2e0a0fdc8dd0be6 0x111c2c941ff8582)) (q (w 0xb0634e877e8403 0x326c219865f15d1 0x22b40fd88c68be7 0xa0431241f983f2) (w 0x29b437688dc83f7 0x16220fcc1f91186 0x147c703458982be 0x664354867e9153)))) (q (q (q (w 0x2e1207bc31301ee 0x7e445841999712 0xc4e1ba859883f3 0x1d722ccc3750e91) (w 0x108c66d437586ea 0x1d2624c8dea8d53 0x2aa23aec6e31bb9 0x1a042c348ad825e)) (q (w 0x22c62ed8bf48b0f 0x341a45fc5db17d9 0x10746ef48c38d06 0x232e3408b98918f) (w 0x317a467c60719d1 0x346a148d98bb2 0x29fe3508ce291bb 0x21ca540c6e31501))) (q (q (w 0x181c3ed4873800a 0x2aa63448c3e8fb7 0x384a419c8cd1065 0x7c460d4af3857e) (w 0x10f62a3843c9707 0x33125c4c5fb0621 0xff42444b9983e2 0x19b42e944898916)) (q (w 0x127465e448b8b9e 0x174e36f8a7e8b9f 0x281a439c08110e5 0x117c21e4a078a76) (w 0xfd401c8cd2887b 0x23f4049883694ff 0x23f4040895897eb 0x13f428183fa97ff))))) (q (q (q (q (w 0x212e42584ae9823 0x1aec60dcb430399 0x317e3708adc987f 0x1aea636c66b0d25) (w 0x36c46084c6f884a 0x32560fc8b1b095e 0xebc24b81450991 0x32ae2fd824a9937)) (q (w 0xe9265ec14f0e19 0xdea2d7c03b0b5e 0x19f4016880700fa 0xebc2e048078406) (w 0x2b3266dc597198b 0x279c26283dd091a 0x2b36400877b0fee 0x374264fc9ab193d))) (q (q (w 0x198c54e4ce38dc6 0x33a620f8624953b 0x341e0b2815f0f55 0x350e0068005027d) (w 0x13140a283b515bd 0x132256fc1f913ae 0x18642d14d6d875e 0x333a6d2c6630706)) (q (w 0x376625d8ccf826e 0x7e437a871b022d 0x1c6e0958d3a822f 0x25126abc15f1aad) (w 0x368a597c12f165e 0x14b425f4ddd825e 0x377e1ff840906ee 0x37ae2a1853d132d)))) (q (q (q (w 0x37ac44d853b114d 0x4bc4038dde9bd7 0x18ec24548078406 0x1b3c366867e9bf7) (w 0x1b3e0ac8ad88d9b 0x5642a483471569 0x384e11982489c0f 0x387e0b0815d0fbd)) (q (w 0x2a7c25e8b650749 0x4bc6e082e90cfa 0x4bc12281889c4f 0x93c56088069c57) (w 0x874195832d1bba 0x38be1208188900f 0x93c40380950b9d 0x201e0978e2f043a))) (q (q (w 0x38ac403823f0311 0x201e6ee8e27025e 0x1f452c8e1304d1 0xb546548ddf0816) (w 0x201c17582070cfa 0xca4196831d0656 0x201e6ee812f1c4e 0x207640e81f310c9)) (q (w 0x20740f481ed1035 0x806100858e903b 0x275a6eec6df15b9 0x56c08b4ddf943a) (w 0x1962709c14f02a6 0x363214ec293053a 0x9c43ed4d8d8cbe 0x2e12713c6510cb2)))))) (q (q (q (q (q (w 0xd5c5c04a219442 0xac414483089703 0x77c0ee81c70392 0x48c45a85ce838f) (w 0x14c02b84da8613 0x2e1e5c386c89c57 0x169420b861b14d5 0x2e3220bc1f90b4e)) (q (w 0x1b0a717c68b0786 0x2922718c69d0a8a 0x892719c1490a92 0x104c2bf4e3592be) (w 0x7e405c44138b06 0x63e0fc818e8173 0x1bd204ec1f90139 0x7e400146f583f2))) (q (q (w 0x30060fc8c008007 0x1bea380c1f90e01 0x7e437f46fb83f2 0x1d160fc87448dff) (w 0x1d1a05ec1f90179 0x7e43a0474783f2 0x1c3e0fc870e8e83 0x95a38ac1f90e29)) (q (w 0x7e4475425783f2 0x322e0fc8c8a91d7 0x3fa535c1f914d5 0x7e40a140ff83f2) (w 0x357e0fc8d5e8287 0x344a6c7c1f91b1d 0x7e46d84d1383f2 0x36c608c895883f3)))) (q (q (q (w 0x38de2fa85fb134d 0x38e634b86831259 0x38ee08c812512b1 0x30ca71ec73d0f4d) (w 0x1bfc3a24c338bde 0x1bfc39c822e9c7f 0x942075c0eb0092 0x922720c5ff012a)) (q (w 0x8a46264e43811e 0x17dc04a89b70492 0x17640fe4c4d8bae 0x24da0fec5970c56) (w 0x8ba722c6930d02 0x2e1a723c7410e6e 0x11b432c4e4988da 0x393629d8c469c97))) (q (q (w 0x336c1c28d6b0f9d 0x165c4464e4f8b2e 0x1a0434189ba911b 0x2c00887de9ca3) (w 0xfea729c99f002a 0x145c6dc4e558e02 0xeac1ee4e578a52 0xb543df4e5988ba)) (q (w 0xdaa72dc2e71796 0x114c6dc4e5d972a 0x13b46dc4e5f89da 0x1a1c69a8c230c72) (w 0x320c50d84290dc6 0x397c6114e61865a 0x286c21486e31a6a 0xe4272fc32d1906))))) (q (q (q (q (w 0x34343214e6388da 0x22244224d0d865a 0x2174140862504d2 0x343431f83631086) (w 0xcb464184290dc6 0x3412686ce611436 0x360441e8d0583d2 0x20fc0ac8bc510a2)) (q (w 0x36e42ac856910aa 0x343436c853109da 0x217c42488530bbe 0x397c42c86810d12) (w 0x10a427d86e31cc2 0x34361968c831436 0x276414086e306d5 0x320c42e88431a1a))) (q (q (w 0x108c6374d0d865a 0x93c016824a98df 0x19c42fb85cc9cbf 0xa2c0e64e618cf6) (w 0x814591428b851a 0x309405280dc9647 0xeac2624e658106 0xf3c2e84e678a8e)) (q (w 0x39ae34582371cd3 0x39b629c85330f05 0x622737c3811ca9 0xe8c0178e718072) (w 0xe6c09684c09ce7 0x130401583f09ceb 0x17d447d44c18736 0x39e617e89309cef)))) (q (q (q (w 0x33e273dc05707a1 0x18c2e54cf986fe 0x1dac1dd4e7d8b9a 0xf3c70543bb8f06) (w 0x3a060ac8bc49cff 0x3a0e30786150d69 0x62273cce79122d 0x1c32742c18701de)) (q (w 0xbf44df4e8789f6 0x3a2e17f89309d13 0x7cc746c5051aa5 0x17e634285f89d1f) (w 0x1a1470484991125 0x1b9c34086d49127 0x270c6528e829d23 0x4b40c44e9384c6))) (q (q (w 0x32943718e829d2b 0xf72741c2631386 0x3a2c4df4e97875e 0x3a66092817e9d17) (w 0x34d274dc153098d 0x13ec6a94e9d8d0e 0x46c09587629d3f 0x3a8e08e81829d43)) (q (w 0x3a4c377852b0d71 0x102c20186151386 0x17c5d144038c1e 0x57c08e81848817) (w 0xe407883789747 0x140428487829d4b 0x16d208bc6fb022e 0x99c13189ab14a2))))))) (q (q (q (q (q (q (w 0x247a133c6130c1e 0x13ec25546138932 0x3a9e0b1817e94a3 0xfda54bc681152d) (w 0x56c5cf4ea98122 0x5746f34b9f876e 0x192466d4eab8232 0x58c26d4ead9656)) (q (w 0x3ac633882e69d5f 0x2bfa759c06307a5 0x1bb44e14aff946e 0x331275bc6991d6b) (w 0x28843d6865d0f9a 0x18ac23685e10b06 0xe3456f4eb98a76 0x39de73b8eb69d77))) (q (q (w 0x23642368afd0fa9 0x14ec508896f075e 0x273c3318cc495fb 0x264457e89c69d7b) (w 0x1a5453684fb0d02 0x26d430786150d66 0x3adc2fd89ab1cee 0x123c7274afd9386)) (q (w 0x271c4c889810c56 0x161c48b8a6d0a36 0x18544e18e930d66 0x39dc4da85d70c1e) (w 0x17fc4b785fb1356 0x23ec57e899f1d6e 0x14ec2bd460f9d6a 0x2cb41ee461588da)))) (q (q (q (w 0x60a4d5c5a312df 0x50469749b58252 0x186c30c8a6a95fb 0x2b5e56b8b849a5f) (w 0x393e0b187c718fd 0x204433187d11989 0xebc3158b8515ae 0x331603b818695af)) (q (w 0x3a2a73bc385095d 0x93a42ec85d0c1e 0x168a745c22900ce 0x1f62108c5a70422) (w 0x3634262470f8e1e 0x53438047d98866 0x18cc3a04eb5828a 0x196413886509d6f))) (q (q (w 0x3b0628185849d7f 0xf72761c7150e69 0x8c221ac4350872 0x1bbc7494ec39d86) (w 0x14846e849c39386 0x1cec1174dd18dde 0x61c03e8ea09d27 0x1d8a762c85d0306)) (q (w 0x355c0b28ea11b46 0x270c73c47639d8a 0x267e4cf860f137e 0x270e498860f1d11) (w 0x49c0c14e89922e 0x3b1632e85c29d43 0x60a763c62b170a 0x2f140938ec98282))))) (q (q (q (q (w 0x201c65289810806 0x98c4e1891711f6 0x183c4df857310ba 0x98e4cf89c70a76) (w 0x245a201c0891d31 0x1bea131c2631d06 0xa7c2e1491782b6 0xbf4131429f8532)) (q (w 0x98e30789bf1262 0x264442e876311f5 0x183c4df8e7904c6 0x9de13b865a84c7) (w 0x99a3b1c05709c5 0x175c30789bf0bca 0x98e74488fb04c6 0x99e1c58c930955))) (q (q (w 0x142e39e87a70a15 0x183e35c869b0d85 0x24da39eca670db9 0x76a3d3c9351436) (w 0xcac5b1485d832e 0xeac72a48fb824e 0x1bbc1b54931870e 0x1ba453c4981865a)) (q (w 0x26464c089cd114a 0x211c4308d0d10c5 0x1adc5828364933f 0x14042848e54937f) (w 0x182c3f749c38222 0x10ec32849c78c1a 0xe041fd4a678866 0xd0e34f8342960b)))) (q (q (q (w 0x1fba5b1c0c100c9 0xccc43743138626 0x259c29088748fdf 0x2c1658284aa9927) (w 0x26944878a1b1345 0x324664889149a1b 0xbba73ccce31239 0xec44984e83994a)) (q (w 0x1bbc4d24e898702 0x54c2644e998dc6 0x1e9e3d389029d97 0xc4e35f862b0625) (w 0x270a766c6730b65 0x238c5e749c3820a 0x2e3c1b24ecf9d32 0x18841114ed184c6))) (q (q (w 0x3b3e767891c9da7 0x9a24ecc26313b1 0x98c070426984c6 0x28261318a0881c3) (w 0x2c52540c2631501 0x98c3fa4b1584c6 0xc9e13183268feb 0x2b8a191c2630645)) (q (w 0x98c5ca4ae384c6 0x1ff613187fc972b 0x2ee2546c2631519 0x98c0b74bb984c6) (w 0x30161318c0482df 0x2a192c2630649 0x98c5bf400b84c6 0x2a161318a8496ff)))))) (q (q (q (q (q (w 0x42612c2631849 0x98c00a401184c6 0x2036131880c802b 0x2c9a5c7c263171d) (w 0x98c6564b2784c6 0x290e1318a42995b 0x372a6bec2631af9 0x98c52c4dcb84c6)) (q (w 0x36fe1318dbe94b3 0x71a65cc2631971 0x98c6d441c784c6 0x39761318e5c9b53) (w 0x2c8a732c2631cc9 0x5743c6426384c6 0x2e4a76ac1831647 0x1ba476883690552))) (q (q (w 0x3b465c786d98db2 0x1fc276bc2b906c1 0x2ddc5bf4ed98016 0x3b6e4e184ae96ff) (w 0x1ae4216828b0c49 0x543dd428b839a 0x17dc1f7442d8016 0xd9415f8ca49dbb)) (q (w 0xd9418e8a589dbf 0x21541a986e906d2 0x3b864218863107e 0x24d2076c18b01d9) (w 0x3b964308ee385fe 0x218c773c2ff126d 0x247418088629dd3 0x3bb617e88489dd7)))) (q (q (q (w 0x2e7c4dc4eef908e 0x41411482350df6 0xbbc15f8c8d0492 0x5843c6821b1d06) (w 0x25cc04a818302ba 0xe341c58e6d114a 0x279c3e68b1b0956 0x1a3c3fc87f7146e)) (q (w 0x24d4050848f01fa 0x2e7e0698ee5044a 0x1b665c786e90db1 0x3b7a5c7c8ab11e6) (w 0x268c4c883530dd2 0x34a4c8cb8f114a 0x2e7c4c88b8f81fa 0xbf449a49918a62))) (q (q (w 0x2644741c91b173f 0x3b7e51b8b1a9323 0x2c6a778cb6512e5 0xbf448e4ab19562) (w 0x2d9455889749de7 0x34c480848f01fa 0x264677289911563 0x268c37488df1da1)) (q (w 0xca44ec4ed181fa 0xd9277ac36906d6 0xafc1628b9313b2 0x3b440694ef59dea) (w 0x3bde17e87f09da3 0x14f42988ed11d05 0x26467728ab11322 0xdbc6a98bd91cc5))))) (q (q (q (q (w 0x2ac634788010f6a 0x398e00a80111db1 0xd941b582c513b1 0x81c10182ea9da3) (w 0x19dc30b873c9db3 0xbac2dc835b0ce2 0x26bc10e8dc117ba 0x8c55885771dea)) (q (w 0x28dc19a84ab06fe 0x14cc34787f90ffe 0x3b64298848f0a72 0x3b6436c89a301fa) (w 0x2644741853101fa 0xbf43dd46d9844a 0x4c004800f0e7b 0x2ac617e89369323))) (q (q (w 0x2bcc5c94ef9923a 0x1b644e64efb843a 0x2400787ba8db3 0x1b640694efd8026) (w 0x3bfe1808eec8db3 0x3c061968b771da1 0x8944cf82ff1206 0x3c0e36c8eff0dc6)) (q (w 0x3c165048a5906c1 0xbbc174821505a6 0x3c26776899e9e0f 0x3ba2785c2ff1205) (w 0xb4c52c4f039e06 0x2ddc17782e91502 0xc8452c4a81865a 0x22bc4478a791da2)))) (q (q (q (w 0x543c24f0d8dc6 0x29641b44f0f8016 0xcc41908f1193b2 0x3c02789c6e31da2) (w 0x22bc7894f018dc6 0xbf477e8f129e2b 0xccc6b34f179e2a 0x240078017112a)) (q (w 0x359e3718f130026 0x1b641128f011e2d 0x58410d87aa9e2f 0xba40c182ef05aa) (w 0x24041968b8f1e33 0x36a410c8250971f 0x37ac5c78ef89e37 0x1a947164f1d8986))) (q (q (w 0xcdc52c8a851112 0x38b61968981057e 0x3c7474c89a51df2 0x3c0c78b890111c6) (w 0xd5c13446d98db2 0x33c0d381e29e07 0x1246b841a782c2 0x38662f88e188093)) (q (w 0x132278bc473104d 0x165c2d344c98762 0x3c7e119824c9e3b 0x2c7441e8113108d) (w 0x29c0548624963b 0x1eea790c1cd0d72 0x1eea791c0130012 0x65c0ca8269015a)))))))))) (q (q (q (q (q (w 0x2b679181cd0392 0x2062264c15b0991 0x2182791cd5308e6 0x286c7724f2585fe) (w 0x2752793c6d909f6 0x5740b0878d0656 0x229447f88850306 0x13ec7938a1b01fa)) (q (w 0x3ca636c85050a7a 0x784153805b0051 0x6fc05183571702 0x86c4ea803d0646) (w 0x5843c680090112 0x2214093818302ba 0x3c9c50d88a511fe 0x123c79484af06fe))) (q (q (w 0x141429e84fb0a62 0x1b6434787f9146e 0xf63748ef48053 0x34320dfcef111fd) (w 0xa601486d909f6 0x2d42153c21d1c31 0xf25a8c6d909f6 0x2d445c0ca1b11be)) (q (w 0xa636c84fb0052 0x211a5a8c0f50391 0xcbc7884d0d85fe 0x1ba418fced1063e) (w 0x3bc678a891a865f 0xa60148f1191ca 0x12bc1ee83b11385 0x1fe44008a370ef6)))) (q (q (q (w 0xbf44944f15891e 0x3ca618088489e4f 0x2b645983270159 0x3cae4598f131269) (w 0x3cbe17e8f2d91ce 0x3cc649b80298052 0x3c82576caed095d 0xba41778677043a)) (q (w 0xbfc4314f338672 0x3cde79880291e6b 0x247419c81271e31 0x37ac282888705fa) (w 0x273448086d90986 0x1b6679b8f310052 0x26944718e991c59 0xa44e689011e33))) (q (q (w 0xa47988ef30db2 0xbfc17e899e8053 0x1b4a779cf2d0db3 0x11361ea844d089e) (w 0x34c369c0fd0305 0x2d04229856c9e63 0x504798456d9846 0xbf448d4f31978a)) (q (w 0x5646b388851d42 0x3cc42828bc50282 0xa47798f2d044a 0x3bce78b85829acf) (w 0x2c00a8011002d 0x3cb614186ba9e2f 0x2f125bccb791091 0xf44814f378052))))) (q (q (q (q (w 0x8946b389291166 0x3cee10585a49e73 0xbfc4238e811dc1 0x359c01482251e72) (w 0x3ce676c803c9d03 0x286c4d184fb1701 0x6540e34b8189f6 0x8945c08f30838f)) (q (w 0x3bc40148d671d02 0x4c43df4029844a 0x16da5c0c83d023e 0xebc5ee89b90be2) (w 0xdfc6098973043a 0x3a0658084c49acf 0xfd41f885fd19d1 0x3a2476d4ce9812a))) (q (q (w 0x3b6e280848f0756 0xa2076c2d101d9 0x4478740299e5e 0x10b6008842c9de3) (w 0x221a787c0291dd1 0x2e3c7508f2f8a0a 0x273449b8159114e 0x3c3c4d28f370282)) (q (w 0x27325c7c029123a 0x24745c785731e32 0x2ac25c7c0291202 0xfea014cb8f0052) (w 0x30f42098eb50866 0x14ec0ba810b0b06 0xcb4783417586e2 0x21246aa883f10c2)))) (q (q (q (w 0x3f40ba8843108e 0x1ed429d8bc5044a 0x1fdc4f38ae91002 0x5d624780290d1e) (w 0xb4c2fb82630ba1 0x2b7c174892d0cf6 0x295c4958215071a 0x123c6468dc105de)) (q (w 0x24aa1c6c8491246 0x17dc2fe892d1d76 0x47c3dd808107ea 0x123c424886f13aa) (w 0x1fdc4f38c8d06fe 0xdc41c689230d1e 0x279c574804b0752 0x105429d8bc50fee))) (q (q (w 0x12b428284fd095e 0x1fe451b848f02ea 0xe3611280290d1e 0x399c1c38d8f1091) (w 0x2ba41b8853b071a 0x12bc20a87f713ce 0x123c0ba84ad09fa 0xa434787f9146e)) (w 0x19dc52e438d9206 0xba479982150166 0x10ce4ea82ef039a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(19,124521868339641412000743429),(20,4649124500410815144021),(30,1148541612185690274),(36,886453928013460644046087569431),(39,129659876868988179732037639),(45,113260906021007),(78,3166850113202627131669033295454382120826470417),(80,67),(86,626464157218664320016837558326),(92,389300641935207681905832873525591345864708),(93,1144052858179797087),(94,3189150858733424164177580376726053472253952017),(95,15089787958355189424134),(105,4464580490782332067860),(112,4422080338314117699579800034803847),(117,487301631484059928958990654722889727778820),(118,1072080858955935917306779172883),(123,5152356035464600899817050412916891),(127,17614157431096058850378155918396276740),(139,144295177574126863061208438789530416365572),(161,14647012062339038109700),(182,117658348617879),(183,1153018273174143135),(186,3083225873284932545918510815412245),(187,257517825444211009154460098580),(192,84122706968597),(199,2150128559605231334346751075393563),(204,1616862093402497118),(206,75564874335441879278280851),(211,549711271537546043973914738823),(216,5801001907481576369783034735730710),(219,1013430327111630998),(222,1108007568822427798),(223,138548733968456),(224,633901773896644844117984641221),(225,10268868741),(227,549711874340248885204196950163),(252,15089819494550180372486),(253,130307430383793),(254,4685936921015491215398),(255,7674633757517367353480),(256,140752589652175),(264,881501563393400308432514744324),(265,1315106069726666756),(273,810742502202318980),(274,168),(275,1026919682631049348),(279,1324087980348203014),(280,1324114368627269638),(284,105014636109975),(285,126455515504774),(286,855787294636171429),(299,1806001728584532012),(305,1040433780048076967),(307,881516070503235683983752314957),(308,102266259734690),(315,13577272056596035665965),(316,129359047465727611898200076),(317,9445872506202488479932),(319,206716307038281),(325,76473782489603824013254804),(334,1657381842846081063),(335,13208337187768711503919),(339,1040457421158785193),(352,15385156568508619440178),(364,1481731012152557588),(387,128150638163960843855085594),(388,959376683940782227),(392,16712007895),(393,1022660578643478133876143570994),(399,1153061703682113693),(401,851279847053607069),(402,1139514621721690274),(403,1139514621251829917),(407,1148541611380326557),(410,3481969),(411,1153060604975915181),(413,38387896215219308503482400),(414,139104933036257),(417,1720444882952609823),(438,80273342496835),(442,224307217989731),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(454,3083225873284932545918510815428660),(455,11953868503918762827780),(456,2150183033198643116711202311913476),(465,954875284611965060),(466,1026932878649892996),(467,1026937276964839556),(476,12027664488512367419398),(477,2150187984958800258232302042628102),(478,12027736550504854511622),(480,9408884439714182586569),(488,963883583378350214),(489,1035941177416278150),(490,1035945575865442438),(502,92919001432199),(509,15053020595190753755202),(511,923326993851793540),(513,761194658957279365),(514,932334193106534532),(516,986377388634980484),(517,11208433799),(518,119860593524899),(521,1585320401457225760),(523,484579704875981214396874133141171615416356),(534,119860593524790),(537,76472675504793974593527956),(538,12101532538946816909380),(539,13208337187768711651407),(542,1860056470931497033),(543,886471457437845056170932953120),(544,136905708085417),(545,129661352860747545828704270),(550,633902378359595182179548192902),(564,12986944723789791100945),(576,1031423831812808851),(580,123159329702032),(581,1071984270166769830),(593,981902380739747986),(608,8117526773515532419205),(612,12617964804669790674951),(621,122060220711062),(624,1013428127551529110),(629,1531276106215890964),(635,1031441426146336915),(645,262472305979671133941301526556),(663,17114800353),(691,140204712845471),(694,5192928284428498070106432943407262),(707,17114833145),(708,1040449724912705683),(710,1013430876867518665),(716,218259904036963),(718,15436906723),(726,9445872513349582291125),(727,1049450876786745509),(735,16980582581),(740,136904701436071),(743,1026937826452086931),(745,1148557009912176828),(761,7748752081750438496603893685411872),(764,136904567349449),(775,945862663279975253389777682526),(776,139654017376430),(777,1139534415213011140),(778,12987079838376689066057),(782,1639370194458083372),(786,130307430383788),(787,138554371571884),(800,139654017630382),(801,131407076245678),(802,139654017433774),(805,14094159218871219626033),(820,7748766891393960289271083610914886),(840,77380661420849021262217422),(852,125359158239381),(870,9482775003198496850098),(871,240188780772717484929842413599),(873,10268885013),(876,83571340419127),(877,1035914782559625239),(882,140204444549345),(890,1751936540138848260),(891,16911867929),(892,126033025614159698469126149),(893,1787965337157812228),(894,38386973832974677473402909),(895,1823994134176776196),(896,1842008532686258180),(897,7221171720673890716718013046562884),(898,126033542186047456325828627),(899,1616862093402554430),(900,1535780805421957152),(901,3547445),(902,31133234447846165530722324),(903,1643872141999194156),(905,8412674679794329354372),(906,1769972931565568044),(907,14352044320389790793794),(908,14499618272979467206722),(909,99516071157893),(911,3547417),(913,3350811),(916,3547421),(917,3547423),(918,3350817),(920,3252517),(923,3252519),(925,3350823),(926,657599221734514741),(927,14942340130748496445506),(928,1783483730447679532),(929,12654961887705280823366),(930,1819512527466643500),(931,1842030525603495980),(932,1121518367436087446),(934,3350833),(936,3449141),(937,3481957),(938,3383607),(940,2109625640725028670359478737354774),(941,3547447),(942,140204712960173),(944,3350847),(945,74357129229057799958372487),(946,3187015),(948,3252549),(949,3252551),(951,1067469673342738564),(952,15053002578593220976646),(955,3449161),(956,3481929),(957,3514697),(959,1878068121400131634),(960,80273342496875),(961,14610298737421724516418),(962,92368775725188),(963,1026900988382969956),(964,900800198816596040),(965,954843394345042004),(966,138548264091780),(968,2941269),(969,3449173),(971,3514709),(973,31133566489239492302766102),(975,1724930340168548374),(977,1153060607928934601),(979,120954735214644),(981,1143994578694602878),(986,3514721),(987,963850593599782998),(989,80273342496822),(990,1035908187637710950),(991,684627416702812184),(993,3416421),(994,3449189),(995,10268885125),(997,2924853),(998,3383655),(1000,3449191),(1001,3481959),(1004,115465033918152339079438415),(1005,32946918338680239438708780),(1007,1008886589873487968),(1010,544994933439070225),(1011,3023201),(1012,16711999717),(1015,139100904931356),(1016,810728206269186100),(1017,657604719426961424),(1018,76171514145718916993065096),(1021,117658348609669),(1022,1148557008569802914),(1026,76472860084835697019748486),(1027,1008923426667438233),(1028,1117012568181407864),(1029,15237582613719651172374),(1030,1148541615004549255),(1038,711654512695975969),(1039,959377233696596121),(1040,9445872513899271258316),(1041,267426484283635822124312592404),(1044,9445872501804441968788),(1049,9445759885970804342800),(1056,76170886956420410062962824),(1061,8458606640825314068308624958464037),(1062,574473093641759578005508784260),(1070,7010605008561659625614),(1075,9445872513899069669533),(1077,1148557009912316094),(1080,1031445275377049801),(1081,8523422693281852891271),(1092,125906632220841),(1094,257522661737839327822798422036),(1097,75264118773201901591314632),(1098,711649014467035166),(1108,1153060607928934588),(1110,815235655193903188),(1112,13208413748962578186278),(1114,1031423831812767891),(1116,13577290084191100600337),(1117,16980582632),(1119,13208413752811003355174),(1121,1121527164670107874),(1123,1153060607123661005),(1125,1148555360644874430),(1127,15053034108739421585474),(1129,4990047236500344315685013342699654),(1131,8486403092793753395252),(1132,1612358492500041798),(1134,9187514494832574906515),(1136,1130524467044843668),(1140,24093073512),(1141,983027757818548728225922727940),(1146,125355600846953),(1149,8412706189046654935193),(1155,1035926878865449012),(1163,119989097627488584571437060),(1167,1139534415078768836),(1168,9371972920119111884869),(1176,144294679154210597108698960016868626284550),(1180,1148557009039925461),(1181,1026919679208005684),(1183,1144039658134380649),(1185,125352446599222),(1186,959366238378950809),(1187,125357748330601),(1188,108312164221061),(1189,1026930674324283446),(1190,9371954918370355814558),(1191,138553766912105),(1192,1139548160517439581),(1193,633901773896644841369205645522),(1194,8412616116501197168692),(1196,1116972980930379896),(1198,110513066549381),(1199,110512261243030),(1200,140754602557615),(1207,13171443686975231017028),(1216,139103321890992),(1224,10939736117),(1231,83571339853848),(1237,267426484283635819374929559620),(1242,117108525703318),(1247,115461861645694490096164958),(1249,262471398990104467994314973190),(1251,227056332455986),(1255,12618036868861838114889),(1256,12618036870511105556559),(1257,126451958226998),(1258,846776247090651269),(1259,1540282755446382614),(1260,140200551743650),(1261,1720444882952806462),(1262,69823140833611887920095368),(1263,140202833838288),(1264,33249445004552116728627268),(1265,99517748977817),(1266,1148536116574019782),(1267,3383639),(1268,12654934849062871531528),(1269,131401304367238),(1270,1585320401456832529),(1271,1153061708313116883),(1272,1540282755446104086),(1273,22079807592),(1274,1153061709319864540),(1275,1914090322020597840),(1276,71637415128354257066598598),(1277,3383679),(1278,7822108621017824526366),(1279,12617964806318856790047),(1280,968391031363379333),(1281,17249017952),(1282,1153060609405583580),(1283,38387195238940658578825278),(1284,105014904504479),(1285,13208364209916567396422),(1286,140204712886460),(1287,10268868743),(1288,140754200109225),(1289,3468402264857574031380),(1290,17249017982),(1291,2555846082063747991168796903096350),(1292,1148557008301629628),(1293,140204712886453),(1294,2892119),(1295,3137889),(1296,38387896242242555669512224),(1297,981901280825409620),(1298,140202833854684),(1299,240188780772708476631948460052),(1300,13577348634285194215472),(1301,9445881521099733975199),(1302,17248010360),(1303,2941271),(1304,1153058405146492982),(1305,140745542008886),(1306,13134550210373355077668),(1307,3416405),(1308,2892117),(1309,8707894651363880632489),(1310,29319919527919614859722784),(1311,1589840494832894014),(1312,74357498236005668642955430),(1313,855787295776981137),(1314,1040449725517078678),(1315,12987503176741796053024),(1316,115465033918161135642271766),(1317,7933005284632488460420),(1318,1013427028241260745),(1319,1153061709319864508),(1320,1531345375045763140),(1321,999917328266420359),(1322,689132662241525788),(1323,135802303979668),(1324,102266461036706),(1325,990909029768831124),(1327,136905774579798),(1328,7379386762146062336052),(1329,1724939137671037008),(1330,9150274193224595308596),(1331,1657384043480211527),(1332,9371635122109512581172),(1333,262470492037476332793191841836),(1334,17181909207),(1335,1153058407226982472),(1336,103366240968851),(1337,117110606307475),(1338,846776247359185044),(1339,1153060609606779061),(1340,140754602557599),(1341,7748722306208515335563014614532116),(1342,120960709206164),(1343,70126110207819738898407560),(1344,1148557005348479124),(1345,9335178538108174377117),(1346,77380587498732848208527522),(1347,1720444883556876350),(1348,1139527817807241369),(1349,1044947826982305928),(1350,105015844151461),(1351,2924885),(1352,257522057164249056065618214932),(1353,1026904286045216792),(1354,29319845709414273399390228),(1355,140204713124072),(1356,127554691555464),(1357,3449209),(1358,4464580494630958309396),(1359,117112082899092),(1360,63778253305456582278062212),(1361,1013428126947205270),(1362,1720444882952871998),(1363,9335052421375286984858),(1364,77380661434351023514378446),(1365,38387859348752758043295792),(1366,8560329678483520290951),(1367,1040442026653720711),(1368,139646433435701),(1369,1044934630963486856),(1370,115465033918152339079282710),(1371,38386973832971928157290518),(1372,1044931332160143496),(1373,139104798285972),(1374,689133764974657566),(1375,140754468339869),(1376,8560081976655523029127),(1377,1153061706366836926),(1378,110511187476625),(1379,1157562007659987028),(1380,86321931550853),(1381,53198529038822694076924040),(1382,62644331958884154706329068028169887814),(1383,9371954918370892693659),(1384,628941247698974383220349649038),(1385,8560320698775009566884),(1386,12101951378660031799366),(1387,38387896246749453831823433),(1388,29319919527919614859411478),(1389,257520848090832965900962103304),(1390,9445881522749001547998),(1392,12101532540045925859396),(1393,9298203974172413624516),(1394,9298226493818341236872),(1395,16712007905),(1396,12618144956902162448454),(1397,2793801),(1398,257517220870652264244409040916),(1399,8560081976655388745861),(1400,1139531116677685405),(1401,1153049059701104804),(1402,9335097462319832735940),(1403,626467786025566783427505848452),(1404,9335160511064610136211),(1405,881516070650823149021578166292),(1406,1860069665540857938),(1407,1032513327947685111154065711186),(1408,3514711),(1409,103366241001619),(1410,67797524066767048029186841210625007682),(1411,9335160511064878760114),(1412,12544222866021097578525),(1413,140754200363239),(1414,29319919496391666742583325),(1415,1540282755446382662),(1416,1585320401322975264),(1417,116553870123033),(1418,1153018272503029917),(1419,1108003719927685270),(1420,1585320401456857105),(1421,12544240884268099321929),(1422,810733705034899477),(1423,8412616116498780954676),(1424,1026930671908069430),(1425,9297875169613139984516),(1426,8117414171977157157004),(1427,1153021021282099345),(1428,13023869734385554604100),(1429,12101519022650443767878),(1430,2924873),(1431,68916630846258663591714948),(1432,139104933036264),(1433,109960827248721),(1434,8117414155483744444549),(1435,9335097462319832473764),(1436,1720444882952634419),(1437,12544222866021097775172),(1438,12544222866021097381908),(1439,12986944728738130296861),(1440,9445881522749001547966),(1441,15906668685),(1442,702614874425565238),(1443,8560320698775009263749),(1444,8117414156583860076691),(1445,29319919505397767626555414),(1446,1031445275242299525),(1447,1139528917520589001),(1448,8117414155483945795731),(1449,554659404659050865896937603208),(1450,29319919505393919335858198),(1451,7674552683927042113669),(1452,67707446857794294348103816),(1453,29319661241973535297241117),(1454,1531305793096949842),(1455,1108007568553975958),(1456,84122706026505),(1457,59847953106111429574983815),(1458,110512261243028),(1459,109957673001014),(1460,123151745196057),(1461,1044961022799618212),(1462,118211795779732),(1463,9076843046387410083975),(1464,74357129206533206764601396),(1465,7748766872050519959116362566647870),(1466,124825649627337670324174870),(1467,12617949347),(1468,702645110458204181),(1469,1585320401456799761),(1470,860283745827127432),(1471,9445872501801958678696),(1472,6678405983748827086872),(1473,3579051200253008257049),(1474,1720444884832018526),(1475,38387453524886736060530736),(1476,136904567349417),(1477,1121523316177813670),(1478,1108009218089869510),(1480,9372062948129113825311),(1481,103915996954786),(1482,103915527094429),(1483,38387195193901912921784342),(1484,38386973864499874327928857),(1485,1153045214095081631),(1486,16711999689),(1487,16912425013),(1488,13208332683068834390054),(1489,968391028141875336),(1490,99517748945029),(1491,1139534412930891924),(1492,13208422760010325221446),(1493,12544240884268099248148),(1494,1153060609606516845),(1495,110511455936645),(1496,103366241173637),(1497,846776246755106969),(1498,140750240473255),(1499,14462706768234515324934),(1500,1153024869572796561),(1501,138001327235220),(1502,841876607301413200737071677508),(1503,7221171720671603667255883295662148),(1504,23019331688),(1505,4464580491881843671062),(1506,4464580491881843695638),(1507,76473782476075430529114247),(1508,75564874335441879278280861),(1509,103366240837765),(1510,1035944471051493460),(1511,1153060604975792276),(1512,959382182505652377),(1513,9371792768440791842974),(1514,38387859353252509715259414),(1515,124807187701924),(1516,1585320400853245984),(1517,12101532526851450347528),(1518,124806717800596),(1519,8781690634858913120422),(1520,968391031027835033),(1521,77380661420849018577494191),(1522,1153051811836035277),(1523,17181409343),(1524,8191210148874180280465),(1525,7674638255618496987271),(1526,13208364209916567396390),(1527,74357129229057803783684231),(1528,257517220870620737397615394824),(1529,13577375654783514107952),(1530,1117003217701371920),(1531,14315051745353585434628),(1532,63478101351928034480901812768012484688),(1533,9445872497403912102053),(1534,71939277553794800009076881),(1535,9150490364358582894712),(1536,262468981064678267941168398340),(1537,1139534415078768788),(1538,139100905914530),(1539,9076870068535266418886),(1540,959382179284066437),(1541,135803981471877),(1542,138549069013015),(1543,1130533264211607716),(1544,123314344747336099095494722),(1545,1135032463845400645),(1546,7896021713497137275014),(1547,140754200363223),(1548,12101532540045925842952),(1549,8744783632612264747156),(1550,7221379674952900441184299689615428),(1551,9445872512250003554485),(1552,1032498818955718821412696924228),(1553,9445881522749001416894),(1554,102266460979345),(1555,1720444883154198590),(1556,15053020599039849799746),(1557,1139540462862303411),(1558,13577299091390624038989),(1559,1130538760830238870),(1560,9445881521099733065823),(1561,9076870067985376272585),(1562,968373436358566035),(1563,12544276913065118244884),(1564,1531277205727518788),(1565,12987079838376621506589),(1566,12987079838376621940768),(1567,77380587534779238151594132),(1568,105011816611870),(1569,130307430523052),(1570,945888953394594157173219508244),(1571,314466089898014508338383159316),(1572,77078171589914098054824056),(1573,1153060607593251003),(1574,487325560224952354817216188726437334679653),(1575,14093884489946423025695),(1576,990910129817165981),(1577,37178048044889095121666070),(1578,9445872513899875115196),(1579,1148536116574019785),(1580,633902378470284644474674446456),(1581,1139527817807634633),(1582,9150589481488032718968),(1583,9408979023553500029150),(1584,1144034165945630846),(1585,7674750854955835465861),(1586,1148557009710989502),(1587,5030552625516973389041000359534712),(1588,1657454962383061072),(1589,53199119352651849338519687),(1590,140754334720232),(1591,1153060606586691772),(1592,1148557009710989471),(1593,9150296699128104362079),(1594,115758115495227372037423126),(1595,125357748953229),(1596,564567156693471051244407005341),(1597,968387732626989206),(1598,1720444884831576111),(1599,8523395679379461947524),(1600,1720444882952527919),(1601,140204713017532),(1602,1603340298196131876),(1603,13134568226422474448964),(1604,4464580495730872451108),(1605,6896281739058667973788143892611076),(1606,12685058076),(1607,210015244607582),(1608,120954735648820),(1609,9335047906772287815708),(1610,3791270980257251462960290220463081835398078470),(1611,990910129817288852),(1612,139654017433777),(1613,12618036865012607426579),(1614,108312969494662),(1615,1026940575633997924),(1616,1040449725718405270),(1617,9298118379386046660742),(1618,12685058222),(1619,1720444884026376251),(1620,76170591758968490734878868),(1621,9187509969790390550692),(1622,65894390187793823386845316),(1623,12064648055249806393410),(1624,2150187984959095415146879673450502),(1625,981902380337037398),(1626,257520848090832965900827885576),(1627,9335169515514481582200),(1628,76473265944715673285705885),(1629,99135754586070623149162501),(1630,255043456596755788029891911700),(1631,1144052854421200991),(1632,122408425186410819356295234),(1633,119688342092277903713206338),(1634,84122707042439),(1635,1148557009912430780),(1636,1008921229187940551),(1637,99516809453716),(1638,9445633785175398924304),(1639,7859209291242790887558),(1640,8560226109437932347527),(1641,70126110207819738898301060),(1642,5132058759699407531524040141357188),(1643,70125962606845551457730696),(1644,1031427681311695017),(1645,108202919607636520111628361),(1646,959382182505652371),(1647,29319919527918515347783700),(1648,1139528917520195737),(1649,1148557009039884445),(1650,1932097572764876832),(1651,923348437818286213),(1652,71636271295104899744080025),(1653,38387896273767753061204000),(1654,6493970066010503446663),(1655,139654017458350),(1656,871608923411475773052359835680),(1657,1067478469435760772),(1658,12027664488512367419431),(1659,64987548235618360952504452),(1660,12101960436988187902025),(1661,88859848099756237593624615),(1662,38387453493361538668937248),(1663,140202431144134),(1664,12544240884268098854917),(1665,23690420328),(1666,36573843403010711197311005),(1667,9371914347487110922366),(1668,9408961004756541432034),(1669,981886983952621719),(1670,810731503931023412),(1671,1585320401457348681),(1672,1697910392141611040),(1673,2576128490155799620174094440783916),(1674,12101532526851450413073),(1675,12986944728737324990481),(1676,12986944728737324933137),(1677,62871669684270893469147278),(1678,846776247694631065),(1679,1153045214564835529),(1680,1153045213558153375),(1681,1035941177416278153),(1682,609136020865038158979241525385),(1683,109962438058089),(1684,2089209),(1685,255044968012293734397047472150),(1686,130307430326444),(1687,269902968825080357342314709038),(1688,13135149190774271000644),(1689,4464580493531580801056),(1690,1148557009711120574),(1691,544988887534608416),(1692,29319919505400513654079508),(1693,84122572824709),(1694,118208171548820),(1695,16980582646),(1696,31133418915280302805082134),(1697,954862087519248519),(1698,1585320401322614801),(1699,87421443178631),(1700,87421443252359),(1701,1612345298024783945),(1702,33249297399069380650074144),(1703,1585320401322639377),(1704,36573843403010710727557149),(1705,4464580493531446640672),(1707,118209647943827),(1708,15385021453372368527389),(1709,4686017983608351088669),(1710,9335178527112722612397),(1711,562167573797991605099480959979389916266540),(1712,6494042131301458313297),(1713,28413151353713248679747604),(1714,28413151353713248545513494),(1715,5111662450846064102584130269143109),(1716,1855536379099578448),(1717,1032473428562000832011971362869),(1718,12618036865013211799574),(1719,8154005873315648618528),(1720,886453928013460644046087569414),(1721,1108003720128938134),(1722,1603340847884836900),(1723,16980582615),(1724,29319919527921814218211350),(1725,17114800360),(1726,1153010575720292497),(1727,2109610787560103656660681550405655),(1728,140204712829085),(1729,120960709206212),(1730,7464560636522284991637218300625000),(1731,14093884496544365207591),(1732,136905171460325),(1733,140754200355045),(1734,1720444882952806479),(1736,272378244514564324466885181462),(1737,1589900967972503632),(1738,38386789365533937760387092),(1739,12617964804669589348377),(1740,990910129817165977),(1741,8228180212511533465736),(1742,120960574963845),(1743,92919269892229),(1744,110511187476615),(1745,92919001415813),(1746,13134550210373355151433),(1747,66498779337639292866560134),(1748,846773498512949407),(1749,12544222866020157857817),(1750,1585320401456848913),(1751,136904701681775),(1752,74959193782878819228614776),(1753,1044928033423687717),(1754,1153060607593439420),(1755,1139548161390117045),(1756,981897982155882520),(1757,29319845718422571293335581),(1758,990909029500035205),(1759,1013429776953188487),(1760,1031427680908943508),(1761,8781695141208057897161),(1762,8560226109437932544153),(1763,117110136316040),(1764,9445881514501254799550),(1765,77380587633858430155210914),(1766,12101681162681919782980),(1767,1040449725517054102),(1768,139104060448925),(1769,905316444102901908),(1770,792726454291046533),(1771,1031442526463664276),(1772,66498779337645340180627590),(1773,9335178530960543547549),(1774,9408979025203304448222),(1775,1589822351347458070),(1776,140749300949159),(1777,8117414155484080029829),(1778,1153045214564835473),(1779,761192459732680849),(1780,139104932577468),(1781,1144031963700273247),(1782,17114800343),(1783,15385021453371428806681),(1784,10268770327),(1785,139103322226908),(1786,17181311039),(1787,8560329674634894049415),(1788,17181909097),(1789,9408884439712303276198),(1790,138003609215111),(1791,138554371571901),(1792,1108007568553951367),(1793,25233924197),(1794,999917328669073543),(1795,14094852773211485429791),(1796,1121518367436087431),(1797,74357129229057803179778183),(1798,15385134050509878386741),(1799,1013428127148531847),(1800,8781695141207319584934),(1801,215421516141055859897210675204),(1802,8153884266779054882836),(1803,136904298799273),(1804,1040457421158686884),(1805,206716307021897),(1806,118207768756359),(1807,8264857501485405077600),(1808,136905708331177),(1809,140754200338601),(1810,12987079838376688615455),(1811,7464199112388218563836118896836674),(1812,107598235323386772274618404),(1813,122060220211335),(1814,9445872500152221376674),(1815,1040455223679312073),(1816,1720444884026613847),(1817,115465033918161135172050969),(1818,13490135190),(1819,1121524411662123108),(1820,136904767750198),(1821,9150292209824074612856),(1822,12876304794493026664514),(1823,262463237744553761983627837444),(1824,9187383869000824160409),(1825,6494015113553259995281),(1826,1153058409374793782),(1827,32038674285319895036256262),(1828,314470019275885660304069607472),(1829,13577299091390355546160),(1830,314466089824205014045408100372),(1831,8523395679379462021273),(1832,136905774579814),(1833,1008926177124515936),(1834,262470492037476332790507159556),(1835,9335047910074916995096),(1836,99135754568063921825587268),(1837,56826191981916165036359704),(1838,1153018273308360861),(1839,1044931881915957381),(1840,8781690621112601616550),(1841,981897982156111924),(1842,56221433915197022134190213),(1844,74357498236005668642668679),(1845,8560329705974398263431),(1846,119687567288493311217205314),(1847,17614096571487847391846150224063021060),(1848,108312164106373),(1849,954875284611965081),(1850,990909029500002437),(1851,12544240880419607224340),(1852,76473265944718970813661236),(1853,963883583378350217),(1854,9076870068535266394247),(1855,74357461301979076927676551),(1856,1932095923027591238),(1857,16912908409),(1858,10268860552),(1859,66796951954847347794690068),(1860,2150158273491421285300415744196626),(1861,1044931881914916873),(1862,36573843403005762589687837),(1863,36573843403005762589663249),(1864,1148555360645005502),(1865,1842001937495810054),(1866,117108257128581),(1867,99135754595085519656919108),(1868,141304223744096),(1869,12617996332616565317651),(1870,1148557009174192318),(1871,8154005873315648503840),(1872,99516339658902),(1873,117108257243283),(1874,7342691439533838475398),(1875,968361341327933576),(1876,8560226109437932413073),(1877,6235715655576511996049),(1878,59489605711627347496351491513511387206),(1879,999917328065093785),(1880,135802303979684),(1881,1035941177416278183),(1882,15089828501747556081668),(1883,14610393324560650289196),(1884,4685936918815998287904),(1886,886468435344661454830715985993),(1887,1657385142991847469),(1888,12986944723789992796192),(1889,32040297616812779986280454),(1890,13208422760010325221414),(1891,115465624213968196417077286),(1892,10268868631),(1893,12617964804669589348371),(1894,1130533264413204676),(1895,9372085481522493915188),(1896,1153061704957239458),(1897,76473302878739515617616004),(1898,9297875169612938657924),(1899,12752224305),(1900,12148039828),(1901,462801633169899980844313658383171229728774),(1902,8523332621290513662121),(1903,15385039471619370270793),(1904,54710129021675303019462680),(1905,16912424985),(1906,16912679033),(1907,139646433435673),(1908,139648178307193),(1909,1144013271600185465),(1910,83571004317720),(1911,98966248038424),(1912,119860593524904),(1913,12987156399570488311840),(1914,1153061704487477410),(1915,6641485465757173096503),(1916,139650057355385),(1917,77379812776014699077902498),(1918,1335350),(1919,10201538613),(1920,140204712566953),(1921,9408699767386824523935),(1922,6936813535814825033887),(1924,83571340419096),(1925,98964167098393),(1926,9408978987264984383518),(1928,17114234932),(1929,140204712468642),(1930,4203834766928447364812296779480037495224680477),(1931,981897982155915292),(1933,574473396168357883242259669128),(1934,13134550211474074664996),(1935,8560077473055761301639),(1936,626473226154834526316583354513),(1937,376377297736842223751069433880),(1938,138548666638391),(1939,123153423269941),(1940,83571004325941),(1941,17114144822),(1942,9445872506202152607909),(1943,9371648620262064889941),(1944,46245877180751448111767637),(1946,1143997876692525111),(1948,1148541612185690260),(1949,13134824933800324931682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722111,get4 s2722111 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722111 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216454382f71d8d 0x2e0404083f50bee 0x3a24646884f0866 0x54c4238861107a) (w 0x13f4282838d05fe 0x12bc256837f09f6 0x2ba41b883a902ea 0x28dc4f387cd13f6)) (q (w 0x2f1434787f90fee 0x894014848f0a76 0x78402c81de82eb 0x29760cb8f04871b) (w 0xe3652e8a090719 0x211a56fca5d0391 0xb1456f4b8f9e16 0xb2c0594d5586c2))) (q (q (w 0x2b7c0e283610856 0x38b2215ca5d1412 0x210c4308adf8dde 0x2e9c49a4d8f90aa) (w 0x24d25d3c2ef0406 0x2e9e4948ba7065a 0x24a44598adf1269 0x363c17f822502ea)) (q (w 0x5d65c7822502ea 0x22726c7c33f03c5 0x308270fc1831c3e 0x20e43fc84711e2a) (w 0x10ac16588850d1e 0x2ec60989af1b52 0x387c5b28adf12e6 0x370410182150436)))) (q (q (q (w 0x28435e84c305de 0xa429d85490a8e 0x270c3808b049c3f 0x1fdc51b89e70992) (w 0x444082868f0ff2 0x387c1968c8d037e 0x28424780fd174e 0xa429d85470a8a)) (q (w 0x44603e8d46820b 0xe1c6b38ecb0e01 0x279c1fd84af0992 0x1fe43fb8509146e) (w 0x6fc5b2868f01a6 0x387c5d3832d191a 0x151c2a280a1091e 0x34e08280290a76))) (q (q (w 0x22242fe8a5904a1 0x4443ef4105843a 0xa429d8549113a 0x6fe069812b0236) (w 0x2b7c05d81110f19 0x46c01486bd0986 0x34e0df80d30256 0x34c12f8ca516ed)) (q (w 0x5fa069c175044a 0x71a0dfc07d02c2 0xb1450441c782ba 0x5ba284c36506d6) (w 0x5be198832114b2 0x2c1637789c38a12 0x22bc487888f1236 0xa429d854901a6))))) (q (q (q (q (w 0xfb400b40d3844a 0x3a840c1811b0256 0x3cc45e285050282 0x34c7648bc4974f) (w 0x37c45e24d6782ea 0x2e9e5d387df00fa 0x37c60a083ed0f19 0x2f1270fcb7715bd)) (q (w 0x2e9e5d38e1f1be2 0x2964119807d0491 0xb9446f878d1be3 0x2e9c196831d194a) (w 0x8946b3811b0256 0x3cc218ec0d302ea 0x5644814ba78a0a 0x4641f687f0994b))) (q (q (w 0x2f144368141024a 0x8940ba890f174e 0x34e18e80d31ace 0x2c144478ca517a9) (w 0xc74457891b01a6 0x39ba069c029044a 0x1cec1184175870e 0x40408587008463)) (q (w 0x2e9e31986c4863b 0x71a5eacb651245 0x8bc5f641c78026 0xb061ba82c0994b) (w 0x1f0c51b859704cd 0x2e1434e850a86eb 0x1974363450b876a 0x15442ad8e629acf)))) (q (q (q (w 0x38b64598b048ab7 0x14ec4488929126a 0x1efa733c0290a92 0x399c1124e6f8602) (w 0xebc4f484c49ccf 0x28dc36984ae93d3 0x1a3c5e287f90282 0x34c7948e67091e)) (q (w 0x55c76d87ee9d77 0x224426289bf02a2 0x28dc4f389fb0dde 0x2f143fc87f71c5a) (w 0x399c014848f0d1e 0x24d475d836f09f6 0x378c1f687ba82a3 0x3a2443787ef01d2))) (q (q (w 0x279c27e8505098a 0x5443fb81411252 0x399c247868f178a 0x24d475d836f09f6) (w 0x8bc39b878282a3 0x3b1c2cb8501053e 0x24ac1da850b150e 0xfd42fb85fd125a)) (q (w 0x27ec26283a90096 0x2f143fb89e70f9a 0xa424785730d1e 0x10541b7837f1cce) (w 0x54449180951d76 0x10c464c848a82af 0xeec2fb8aaf046e 0xa7e1d48923125a)))))) (q (q (q (q (q (w 0x3b1c60882991d25 0x1eec14f83b5150e 0x12c0c181250232 0x279c3e689fb098a) (w 0x2f1443787f70282 0x24a427e85050d1e 0x1af4247815102ae 0x10541b78e670052)) (q (w 0xa60698f291d76 0x3cc20a8c1410da5 0xa418088491cce 0xcfc76b402981a6) (w 0xa411241578cb2 0x5d438082c08053 0x34a14fc387070a 0x2702014c02905fa))) (q (q (w 0x1b0c29d899d15be 0x235434787f713f6 0xa447c86090c1a 0x168a069c029122a) (w 0x2d7454042c1870a 0x28dc64889c109f6 0x23e4247868f0ff2 0xa406989c5122a)) (q (w 0x1dfc167892e81a7 0x123c306868f0ff2 0xa601480d30c16 0x1742069c2bf1729) (w 0x1732285c5f511a6 0x217a369c5d10c22 0xc52469c8830212 0x28bc6b649bf81ea)))) (q (q (q (w 0xf5c48988d71416 0x1b962fd86e49503 0x169a5e2c7e70cb1 0x228a6f1c9af1826) (w 0x5d42574e6783d2 0x219e37588669d13 0x2362744ca371d11 0x17d45854e938f22)) (q (w 0x3b2610c8b369d77 0x3b2e0ae816112b1 0xcac4ea8a750855 0x3b6e119824e94eb) (w 0xd8407280c71725 0x116c23988370596 0xfb44ac4f0591b6 0xbbc10d8eca9e0f))) (q (q (w 0x3a844ea8eca9e1f 0x11b43844ea18672 0x3c3c0c147099636 0x236c56f89a09e1f) (w 0xcb409384329e2b 0x8c61188c108867 0x2a1c318863305f2 0x20da78cc6c91672)) (q (w 0xd842c182cb03ea 0x2ffc78c833f1e0a 0x25641c2803f12e2 0x29d407e811f095e) (w 0x141444189d511b6 0x74c02382f89e53 0xd1c0f58b391e32 0x10cc42f8f291146))))) (q (q (q (q (w 0x1cac51b87ad102a 0x1e744f38b010eb6 0x272c29d89d70f4a 0x13ec2828a1b1106) (w 0x20da219c32d091e 0x1f402c8f2981ca 0x305422d847314b2 0x3c3c0c1857b05a6)) (q (w 0x279c07e87ad05d2 0x236c26189d71426 0x14ec78089ca9e63 0x228a798c32d1e62) (w 0x3f446981eb14ea 0x236c2478a1315b2 0x307c5154f3390be 0x272c51688a30d42))) (q (q (w 0x3ccc298853b0a7a 0xcb42cf84331e62 0x2faa219c9c91e2a 0x116c782883706ba) (w 0x1ebc2bf857b03e6 0x12b44ac8a3700fa 0x46c09585050a76 0x142444189cb01fa)) (q (w 0x217c7508f131e1e 0x10cc0ac814f1146 0x123c4e4832d1e2a 0xa446d89330142) (w 0x2fae0938a749457 0x275446d8bff0209 0x87419582ef023e 0x31ae03c8c6a9d43)))) (q (q (q (w 0x26025d4c62b1751 0x26b446d888914b2 0x2eca782c0291392 0x14147984bb38672) (w 0x3c3e10e8bb31106 0x34641248079106d 0x9a44b889590466 0x220c3108ea113aa)) (q (w 0x13ec28287ad0d72 0x217c4eb8f3313ce 0x19dc44488db14b2 0x87419682e705aa) (w 0x272c63888a29a33 0x3464298853b0a7a 0x2684787832d1d62 0x27244d6821d1e0a))) (q (q (w 0x2cdc1344c718052 0x16e421183a29a33 0x2cdc31085fd0d72 0xb9c6d4812b0cee) (w 0x222452c82ef17ae 0x53c451885f065a 0x8744e48c7102b2 0x24cc2528a2b135a)) (q (w 0x37da515c02911b6 0xf1c53f4c718bee 0x2f5c68c4df78bee 0x944151832519b2) (w 0x2542fe8d19849a 0x2ffc78f4ea1843a 0xb5401c837704d2 0x2f5c17385b7166e))))))) (q (q (q (q (q (q (w 0x87446d8cd905de 0x5743dd4cd98bfa 0x332e0938cca9e0b 0x27ec7038d471149) (w 0x1e343c7807d13ce 0x3f408d812b095e 0x280c34a4f0f891e 0x273478782eb0ce2)) (q (w 0x14bc2b9859f1826 0x3c7e50483649e2b 0x2c2a76ac1bf1da9 0x1e6c4dc85f51406) (w 0x3c3c76a8c0d1e63 0x86c4b98c13139a 0x14bc49a8f150416 0x30362cf8a2b0ae6))) (q (q (w 0x3b562fa863b1a11 0x1e32787c07d0f55 0x384a78ac08900fa 0x1e6c44689e90036) (w 0x3c541274f33891e 0xb4c16a826314b2 0x3ccc4dc85f513c6 0x14ec665820b042a)) (q (w 0x304c4b988df0142 0x278e0d589a30b3e 0x169c6b680211c25 0x28dc3e189e7095e) (w 0xebc1ee87750ee6 0xc8a010c48f0b2e 0x2f761778bdd1daa 0xc8c13482d31a39)))) (q (q (q (w 0x378c1d4896e9997 0x3b5411a85951bf6 0x2f7410582151996 0x11b401089b90bea) (w 0x6ac09389e3139a 0x304c4b988df0142 0x18524b7c9a30b3e 0x2c9c45249e38a0a)) (q (w 0x7cc0f48a151072 0x28dc3d789e30e12 0x25bc44285051636 0x24d446f89731346) (w 0x1c26515848f181a 0x20ca4b7c1bf113d 0x7cc0f4889f0dce 0x2c9e3b785b49067))) (q (q (w 0x17ec34b866d0fe9 0x1c244d784811e2a 0xe9c1fc47099456 0x29fc031823a97bb) (w 0x390412682eb0546 0x1a0c33880950bfe 0x11145ee40638882 0x61a5eeccd307fa)) (q (w 0x2f741ea8c0d80c2 0x18e031821b19a6 0x25433686830fea 0x129438485ff0882) (w 0x168a384ca2b0986 0x336c3fac3dd0c92 0xebc74984ae97bb 0x248c4968b211bc7))))) (q (q (q (q (w 0x2f943594dfb891e 0x4444504be59042 0xebc46c4e138f7a 0x1e2408888969c83) (w 0x37ec7038e131c82 0x165c1d78bdc8223 0x44472889751242 0x1f344fd87790ea6)) (q (w 0x12b43c7879513ce 0x19ac3418be509f6 0x123c375852f067a 0xb4c52c836a8223) (w 0xcb43768b7705ce 0x169c5968b2a9243 0x2b02596c597075e 0x19ec2e6850b0552))) (q (q (w 0xce46658d1d046a 0x332e2fa8b309583 0x24a42368b2d125a 0x2cb619e89231642) (w 0x2a3e5df8a8f1779 0x2c6c21a801b022d 0x1dec3cb8b0f07c2 0x56c3e087c913ce)) (q (w 0x22343cd85a702a6 0xe142478597075e 0x174c3128cc6822f 0x80c3768bce87c3) (w 0x174e51587091242 0x17d410a82031581 0x2ef651c8b1a9583 0x266a51cca390c29)))) (q (q (q (w 0x332c4dd887f13c6 0x22342578a370f5e 0x3c7a4f1c48f070a 0x14146dd88970dda) (w 0x278c5dfc87512ce 0x4442478b2d07c2 0x1b1c3768be693c7 0x19743c7853b13f6)) (q (w 0x2a442578e511336 0x1a0c2478385111a 0x22345df8922911b 0x46c172811113c6) (w 0x123c2e980fd024e 0x86c10a820b0406 0x44651587091242 0x1e1c503834712dd))) (q (q (w 0xf8416a89a71362 0x130c19c8d1d1582 0x26644b4821b042a 0x287457445d3867a) (w 0xd5c435488d8c2a 0xf8451e83250a62 0xd5e44689b11066 0xd5c1d78e371661)) (q (w 0x123c2828dbb113e 0x21f409385d286af 0x123c19e899906ae 0xd5e4b482150406) (w 0x22321f0c6eb183d 0x21f41f089990a0a 0xebc55d812705ca 0x1a0434189b1134e)))))) (q (q (q (q (q (w 0x4444b4892b06ae 0x1c24515848f1242 0x87454c8d188223 0x1f41be8af686af) (w 0x87424083570112 0x28ac25281110bf6 0xd5c03141118e12 0x4442ff8095173a)) (q (w 0x28ac26184a50e12 0x2c046cb886080c7 0x378a088c8d90faa 0x2de21f0c48f070a) (w 0x25ca2e9cdfb0656 0x174c4dc8111075e 0x25ca088c48f05de 0x44407e89b907c2))) (q (q (w 0x2c2a088c9af00c6 0x4442e9c5f50de2 0x234401e41119456 0x365c4ff8ee08e13) (w 0x1e3c4f38709075e 0x123c79c80fd095e 0x1f4c5ee47098ae6 0x1e743d087c30ef2)) (q (w 0x25cc1c287089067 0x174e2e98935139a 0x174c466803d1361 0xf60318a2b0222) (w 0x18ac6b68a2f19b5 0x44642a899b029e 0x165c1d7862b1b21 0x14ec43089b9029e)))) (q (q (q (w 0x26bc4b9848f0222 0x34a44e64111926a 0x1a5c2fa81110ba7 0xf60318a2b007a) (w 0x25cc4e683e11371 0xbac07e86830d02 0x26bc515803d0ce2 0x21840a78f30807b)) (q (w 0x82c0318a2b126a 0x26bc4b98573007a 0x26e40a7879a8e13 0x1a0c105893510c2) (w 0x17d40888a2c90d7 0xa443586970d2a 0x18c384803d1456 0x2a3a01ec9af12e6))) (q (q (w 0x44607e8b790672 0x1e543e687791d59 0x44441184af0f1e 0x3aec4968597075e) (w 0x4461c2848f0dd6 0x1c2649685f51c71 0x3ae44f481791bf5 0x24dc29d87090b7a)) (q (w 0x212408889290b0e 0x387a088c385091e 0x1a0c7104709865a 0x42c1d880fe90d7) (w 0x12bc1ee8e590a06 0x28dc3bc8b1b1872 0x11b44eb879d0f42 0x21644dd814f0a76))))) (q (q (q (q (w 0x24861c2848f1336 0x223423681b30041 0x215443183e11d72 0x22361d78385091e) (w 0xebc44688331b2d 0x161c43589210b2e 0x123c1c281110e12 0xf40318a2b0142)) (q (w 0x2a0c19c8bba8223 0x223613686529067 0xd0468984170c36 0x170c5438e310456) (w 0xdd43e98335102a 0x1e8458083b50f86 0x165c4eb8d910f3a 0x25d44b5853b0c56))) (q (q (w 0x1c244b3858710d6 0x444491884f029e 0x18c51580a1091e 0x20cc43e4111807a) (w 0x361a419c0fd0212 0x36dc34d8b970c56 0x269c6b68b01102a 0x24860a786eb1d76)) (q (w 0x13ec4908a1b1361 0x1bac75d89a7197a 0x3642419c833091e 0x18ac1d78ad70cba) (w 0x21ac4d889a70a76 0x53c41989990b0e 0x4444b4892b10ae 0xf60318a2b007a)))) (q (q (q (w 0x16dc2da80390edd 0x19b433882eb0223 0x17ec10e86970edf 0xf651584a5007a) (w 0x1d661db822d0eb1 0x20ce5158e170079 0x2772490c06310c1 0x326467783fd074e)) (q (w 0x2abc1e3848b0552 0x1a4a154c081046e 0x17fc19686ed183e 0x28ac01e892112df) (w 0xb4c10a82689243 0xc8c4eec2e905de 0x1e340408eda8647 0x275419182d5057e))) (q (q (w 0x3b64646888505d2 0x105a191c0fd0212 0x3b1c1da82291b66 0xd042cb862b1b22) (w 0xaa478c89b9068a 0x2c0c3c6803f0102 0x13f4646888513aa 0x26bc1918a130a0a)) (q (w 0x1d6c3e187d3102a 0x1e943ce87a11602 0x53c4d1853b13ae 0x28425286bd126a) (w 0x20cc515803d0bfe 0xb1c63543239242 0x11841da8b4a9067 0x35ec4e649218a72)))))))) (q (q (q (q (q (q (q (w 0x28ac01e85ff0646 0x1bb46368db68647 0x25bc19149e389f6 0x37fa191ca2b007a) (w 0x3ac42db85b5072a 0x8742ff84410cda 0x18bc11585c292df 0x28ac4b7803c943b)) (q (w 0x1bac508496f8646 0x8741968e5a945f 0x2a0e19682e6947b 0x8743ef8a8f85aa) (w 0x2a4654787ba8fbf 0xcb440d8b030fe5 0x1eaa55dc1f103ea 0x2aec56c853b151e))) (q (q (w 0x1f7c4f18a91029e 0x2340498a2f147a 0x25bc1ab8a970102 0xf42ff8323043a) (w 0xf60318a2b091e 0x232a031c5fb15cd 0xf448d432386a6 0x13ec3c884aa8fbf)) (q (w 0x2f944888b1f11b2 0x1a64335891d0bf6 0x244c247833d0a5e 0x28bc3758ebb11ae) (w 0x165c3fa8a808f23 0x24242478911163e 0x1f7a3fac8d71226 0xa401e89190f22)))) (q (q (q (w 0x232e3768eba8f23 0x1e843e187790fea 0x24643ef89d70f3a 0x1e44487853b0052) (w 0x396460847f5807a 0x1c0451b87791636 0x27a400e879d0f42 0x45e2478117139e)) (q (w 0x39624b7c65d082d 0x244a4f1c43d0ee6 0x54c0ad81171196 0x240c050853b0fea) (w 0x243c01489190fbe 0x2c7c48489110f22 0x141476f4117807a 0x11b459580210eea))) (q (q (w 0x1b7c75d891311ae 0x242458f8117123a 0x1f7c48180a1091e 0x1e4448780291232) (w 0x22ea010c03d1222 0x246401081178bfe 0x8601e87df0052 0x246401085fb1175)) (q (w 0x8601e87df0052 0x24643fa85871239 0x840a787df0052 0x12aa3fac03d1206) (w 0xccc43647038e06 0x13ec28286b711af 0xfec18e8a1293d3 0x38c41da83b713d2))))) (q (q (q (q (w 0x241c335837511b2 0x1bb475d86931226 0x1e8458087d3102a 0x247429d89d70f3a) (w 0x24443fa85ff152e 0x24643ef80a1091e 0x53c3c8890f0052 0xdd601e89030042)) (q (w 0x15ec509831d1851 0x3b1c718822d13d2 0x2054489866b120e 0x3aec34987d30f5a) (w 0x1bb43d089e71602 0x2a5c48e853b13ae 0x840a783750bf6 0x2843ef8791121e))) (q (q (w 0xf448180291232 0x1f4c40a8b728043 0x18d426287a11602 0x252201ec3b50a8e) (w 0x1a1c62f43758ff6 0x2f5c08847918c72 0x87475847df9b82 0x25261968ed08feb)) (q (w 0x27a6288851f1cc5 0x1ad41b286211411 0x28dc4254a2b82de 0x123c6b6879b0f3a) (w 0x169a3cdc597070a 0x1f0c3bf84af05ba 0x58459142dd946e 0x212e314848a8b4f)))) (q (q (q (w 0x28be2a383b51b21 0x16ea51ec0610f19 0x2a062fe821f073a 0x1e32547c3b11ca9) (w 0x19b42db4a919b3e 0x2a5e0b08f048cdb 0x2aee0b0815d0f55 0x28f2383c70717d9)) (q (w 0x2d940778a7f024a 0x2bb2560c0950bfe 0x123c1c2846d075e 0x934151823a95d3) (w 0x75c0e442a384a2 0xd7c1c641d79aaa 0x464783438d858a 0x2102576c4030306))) (q (q (w 0xae432c48418b36 0x2c2e17d893295ef 0x29740e54b2390be 0xfc2596c2c506be) (w 0x280c4e44bbb88a2 0xa44e44bbf8052 0x228c0ac893297bb 0x87c42082a297cf)) (q (w 0x11464a42a38bf6 0x26bc4f18c1907ba 0x1e7451b848f1826 0x11b41eb87a10ef2) (w 0x3c54151878c9083 0x26e2151c16102ba 0x313c50386291b12 0x210415188a5068e)))))) (q (q (q (q (q (w 0x2c0440a8021091e 0xd1c54349e3926a 0xa8c4dc88a5140f 0x278c4b98ac10fd2) (w 0x20545848885126a 0x275c3ce8b01146e 0x8424784a50282 0x14ec4308bdd0142)) (q (w 0xa8e5df8029145a 0xebc4e7865d0e85 0x18ac29d874395ae 0x187434f870e93c7) (w 0x194436182711902 0x185431485031c96 0x1eb440a859f1b12 0x279c5808841066a))) (q (q (w 0x26e4236853b0f42 0x7da387c48f13c6 0x1ebc60c858300de 0x12bc3ca8a370ef2) (w 0x24c439681f90e02 0x141428184fd1822 0xeac23680a1091e 0x28dc14f84aa83ef)) (q (w 0xeac0fb857b0f5e 0x1314264815302b2 0x11b44f1870f13ae 0xb3c29d80a1091e) (w 0x7dc4af897283ef 0x28b443082a3126a 0x2f745df80210052 0xa8e0fa8d4e853f)))) (q (q (q (w 0xa7e01086f7053d 0x2d6a264cd651105 0x2c2c010470f83e6 0x21062a788088e5b) (w 0x1a4a498c62b19b5 0x34c58a4ac18bf6 0x19c5f840d38a12 0x2d6e0c1818701fa)) (q (w 0x39b25dfc20d14d5 0xbec4964bf18e6e 0x142e341850a98d7 0xb8a636c2fb1245) (w 0x32f62da8c958416 0x331e7118a1112d1 0x35b2665c5fb1255 0x2d6c3ea81411602))) (q (q (w 0x26bc60983af1262 0x2b9c2fa85fb1372 0x26e2498c973091e 0x7dc49a4d199d76) (w 0x28444b989311346 0x2f7414f802110c2 0x34620fbc0210dee 0x44c508897315d2)) (q (w 0x268c46f831f110a 0x1a0456089af0a5e 0xa7c5ee81f7139a 0xed472a41f78042) (w 0xea4425429f876e 0x212e37781f6876f 0x220a498c0291342 0x275c6cf879d1ab2))))) (q (q (q (q (w 0x2ba624781411d96 0x19c07e82d91831 0x123c57481870306 0x20546b342d98052) (w 0x275c3ce8b011ad6 0xb644518159068e 0xa442f848f0a76 0x24cc4988a2d070a)) (q (w 0x24c601489710042 0x1ab431082411b51 0x61c1bf85b30b6e 0xa446d8ae905b2) (w 0xec402183e28483 0x205417c86151e32 0x2c043ad87790f5a 0x275c3d287a113ce))) (q (q (w 0x9044518159068e 0x278c4db859b0be2 0x212c4d0853b08da 0x25c442f8957091e) (w 0x24c44d68933059e 0x28b4010802903ee 0xb2c63340438052 0x15ec22d8473106e)) (q (w 0x57409281d709f6 0x36ca0ebc8db1d96 0x197411484170bee 0xbe43188633136e) (w 0xd0c54386c7184e 0x75c4518347189e 0x205458488830666 0x1d6c51b87c30f5a)))) (q (q (q (w 0x1e943ce89e71602 0x7dc247814113ae 0x14ec04a802912ae 0x105a120c021059e) (w 0x1a7c50e8745041a 0x1f0c3bf87d30e7e 0x1e743d0850309fa 0x123c4eb8a13145e)) (q (w 0x18ac2cb82cf0a76 0x14ec17a81fc85b3 0x11cc32c493185b2 0xb2c3e688370fc2) (w 0xbdc1b08bed0572 0x18ac16c8931067e 0x4644ac8873136e 0x8416d83330806))) (q (q (w 0x167c014895703ee 0x94216cc0fd0482 0x30146d48285189a 0x20dc16580e703fe) (w 0x15fc2bd81f308b6 0x1e3c51b87cd0f5e 0xb644418b090a0a 0x7dc010848f0306)) (q (w 0x90429d809511b6 0x60a498c0291342 0x228c586888305b2 0x14ec49982411262) (w 0xa4247884b1342 0x26fc52c42418042 0x93c030837906ba 0x26dc34d8e610916))))))) (q (q (q (q (q (q (w 0x2a1c36386290452 0xb3c1a38c4f05f2 0x75c45189330ff6 0x205458488830666) (w 0x2c043ad8a370f5a 0x275c3d2879d13ce 0x236c24784c30282 0x268429d85fd012a)) (q (w 0x36c216cc0290dde 0x2cb2425c1830806 0x15ac20085170166 0xe3452e81db08aa) (w 0x3c6c16282cb06ba 0x3c62059c4030666 0x1e94580875b102a 0x5641a389d71426))) (q (q (w 0xfc07e80b31146 0x255c261884b0306 0x268429d86bd11b6 0x7fc6028f1a871b) (w 0x7cc22d88370596 0x228c3d7857f0af6 0x2c242828b0d146e 0xb64499838d1106)) (q (w 0x17f437789a10a76 0x842478241135a 0x25401488db03ee 0x217c0218029145a) (w 0x31c13440438052 0x1bbc29d89a083ff 0x1cb40214241945a 0x147c40440438052)))) (q (q (q (w 0x2e4445142d98a22 0x15ae46d8b051e26 0x163c69085111011 0x2682396c9710f46) (w 0x24c601481f70ad6 0x14ec4e588db1e25 0x24c601481f71262 0x25c24dfc3d10ba9)) (q (w 0x30fa596c9a10f46 0x44c44185210666 0xb146744b9181fa 0x4fc0308abf1ba2) (w 0x257c74287fb02e2 0xe144b8809516ca 0x28dc5c884af06fe 0x129458289d70f3a))) (q (q (w 0x8416d848f0986 0x217c02188db03ee 0xa44d089310b3e 0x34842a888089723) (w 0x2e445828be68aa3 0xa446d81f71342 0x7e60fc8c109723 0x142441b8dad1145)) (q (w 0x220c55f83330596 0x279c51b87ad1612 0x236c24789d70f3a 0x10c0fb802117bb) (w 0x24c65c889310052 0x36c25c8c0291265 0x100e0c1840310e6 0x2e440ac89c31145))))) (q (q (q (q (w 0x10c46d81f71262 0x1cb44d049318052 0x2e460898e148e5b 0x25c43968b2d0aa1) (w 0xafc54245519342 0x6c2396cabf0666 0xa7c5b941b1836a 0x9470c89b70c56)) (q (w 0xdfc0d882e30416 0x284c25784150a02 0x1cb4441811301da 0x24c44d68957091e) (w 0x272c1a38021059e 0x28dc3d2870b0e56 0x20543d087d30f3a 0x24cc0ac89d71602))) (q (q (w 0x3c4c58288a30086 0x7dc4d0856b11b6 0x1484264429f8052 0x24cc0ac829f09f6) (w 0x26842b58b051146 0xa446d81f70042 0x228c0ac8bdc853f 0x272c284853b0993)) (q (w 0x142646d831f0666 0x228c498c53d1ac5 0x220c08985051386 0x8414f89330a12) (w 0x10c01488db03ee 0xe5476686b28087 0x2c2c021429f8c3e 0x1bb4021c0290042)))) (q (q (q (w 0x7e425541f783ee 0x1c8c0c981d483f3 0x3c646088001008e 0xd1c1a1863105f2) (w 0x3622000c4fd189e 0x18ac3a140478c22 0x75675d892c8327 0x324c2cf866b17c9)) (q (w 0x2844663869512ce 0x1c8e508896a8a13 0x1a6c51b87c30e05 0x123c6b6879b0f3a) (w 0x1c0a3a1c597070a 0x28dc3e182dd0d36 0x282c31780ea85bb 0x1d0c16e87cf1742))) (q (q (w 0xebc24783850b2e 0x192450540eb822a 0xb743ba87cf1656 0x4561c285971046) (w 0x15862b085690859 0x266a2b4c33d1349 0x221a317c52f1d76 0x2f9408a85210226)) (q (w 0x25d42fd83af1362 0x15a4508866b0d32 0x37722b4c48f134a 0x2c3c66d85310c52) (w 0xe1416e879d0f9e 0xebc340848f0b2e 0x14bc56089988e07 0x37340bf479b8d02)))))) (q (q (q (q (q (w 0x1d0c16e81410eea 0xebc2478597070a 0x2dce10585b69047 0x1f9e32887e70b05) (w 0x18e49580631251 0xcf44cc40eb81d6 0x4540314c3f9582 0xebc050848f01d6)) (q (w 0xb72031ca3103aa 0x278a075c597070a 0x3aec49682dd891e 0x1242318bf093c7) (w 0x1e743e783dd139e 0x1d0c1c280eb0eea 0x7dc010848f0b2e 0x17ec496892b075e))) (q (q (w 0x3aec05089e31c8a 0x28c401081f700c6 0x7b42be406383ee 0xb2c27d846d1076) (w 0x2c244438abf0e5a 0x1e744f38a370f5a 0x270c4538deb13fe 0x130c560868111c6)) (q (w 0x233418f49e3891e 0x270c4534bf19362 0x1d0c381815911c6 0x14140898930989b) (w 0x2fc44e1887d113e 0xb744f18c4d119a 0x18c01081f7075e 0xb2c6d6883485bb)))) (q (q (q (w 0x1eb4584887f157e 0x131c3ce89e7146e 0x270c36d88a10a7a 0x8424782dd11a2) (w 0x25d216ec1f71d76 0x2c2443a831f140e 0x1e745808a37102a 0x225c0ac853d098e)) (q (w 0x123c50888bd1386 0x5643cf8c4e906b 0x20d4391479f8a76 0x7dc75d802105ba) (w 0x5646ca42dd80c6 0x270c08984fb112e 0x22f44ba850917ca 0x161c2cf866b12ce))) (q (q (w 0x142666386951422 0x1e7428080ed1d11 0x1c343ac803d0f4a 0xf60ac834713fe) (w 0x2b043358a2b107e 0x20f458e83e110ae 0x28401082db091e 0x3aec42c83af1086)) (q (w 0x1a9452c450183ee 0x1c36199886706d6 0x218c372870310ad 0x215442c870d0a02) (w 0xb742848ebb1086 0x140601081f700c6 0x1d0c1c2814116b5 0x2f92372c3af091e))))) (q (q (q (q (w 0x19ac08981591d0e 0x266461f887d113e 0x4fc41146e58dca 0x270c0098009119a) (w 0x1b9616d84a50dca 0x270c089803d1139 0x17ec57388c910f6 0x840fb848f0dca)) (q (w 0x142428083af0142 0x840fb806305ba 0x185c19a8654807b 0x11c431586b50f42) (w 0x227441886a513fe 0xebc4e1870d14b2 0x2afc16582b90666 0xcf4335886688e3))) (q (q (w 0xf419984711192 0x7dc03182dd0a12 0x15245c8403d8042 0x1b6c450887f17ca) (w 0x2c1438685fb0cd6 0x266c4688699067a 0x7dc75d8021007a 0x1e6c2b4403d85ba)) (q (w 0x26ea238c509189a 0xb7401e84710c5e 0x7dc0108ebb00c6 0x18e01082fb007b) (w 0x1b1a16ec1f71461 0x84c12a82530692 0x35c4332865d05c6 0xc3af872f0e6a)))) (q (q (q (w 0x5140a486fb0dea 0x2e5a0a2c3af029a 0x17ec0f2817d1d16 0x2964448892b0fde) (w 0x13143d2871f02de 0xc84086848f075e 0x1e943858317028a 0x2c0440a87a10fa6)) (q (w 0x28dc25783870142 0x1e7407588b3021a 0x3ae24783af098a 0x29641b1862b0cd1) (w 0x22cc07586b70d4a 0x1f4c40a84ad09f6 0x1e743d08b01146e 0xebc086848f098a))) (q (q (w 0x51645989c281d7 0xb7407585491122 0x7dc01e802100c6 0x4546658e4481d7) (w 0x4342478a31075e 0x18c0ea80eb03aa 0x89401081f7007a 0x18e1528a84807b)) (q (w 0xf42075c33310cd 0x2ef42bd405d80ba 0x123c51c84ac822b 0x5be3ae89d8829b) (w 0xccc50641d58dae 0x1b542298c2283cb 0xcdc50442538d42 0x53212ac98106ca))))))))) (q (q (q (q (q (q (q (q (w 0x5d216ec1130a0a 0xa044ec417586de 0xccc55f8a4f06ca 0x1406560822488e3) (w 0x131c2e182f70d95 0xbde3ce87cf101e 0x29dc27d8b5d14ad 0x28dc7068915065a)) (q (w 0x1834247853b05ee 0x19ac376860b0c12 0x1a0c4d98681138a 0x13ec2c74509925e) (w 0xbdc3c78531095a 0xb3c7068113138e 0x182c304860d091e 0x2b7c2d68b7e85ef))) (q (q (w 0x24542b4c32d0dda 0x2674075888105ee 0x27144d9892f0a12 0x34fc33586810d06) (w 0xf601e88d50dda 0xf601e86ed1bf1 0x9a2075c2830445 0x13b440442f7819a)) (q (w 0x30145278a0d0852 0x308c74e82530c76 0x142646d875d13b2 0x16cc01986ab0399) (w 0x1a1c28445ad8b6e 0x18be0938bce8a13 0x3f43d68afd0305 0x19a63198a6a8ccb)))) (q (q (q (w 0x309c364838b08c2 0x2054255857b0686 0x279c5808a370f5a 0x18c44b746d58f3a) (w 0xd0c36486c70c66 0xe7409285ac8db7 0x1b966dd89328b5b 0x123c30a86650299)) (q (w 0x199602188fc829b 0xeea381c03d0052 0x119c3ec864d1c62 0x3b4c2db470d8af6) (w 0x270c26447238b66 0x14ec01e88db11fa 0x1d0e01e84c99266 0x100c0a08ddf03ad))) (q (q (w 0x27ec3d7870c83af 0x1e3c51b804b13ce 0x44c58486fd1426 0x9e2201c53b091e) (w 0xb7c323864f0132 0x1e7c36a81c505c2 0x228c08c80f5068e 0x24cc24781d702e2)) (q (w 0x5044eb8b011426 0xb6c2cf88731096 0xccc29d84c311fa 0x25c44db84031106) (w 0x5c408c8b508133 0x220c199884b03ae 0x130c04c84fb0a0a 0x25c447e88730a76))))) (q (q (q (q (w 0x2664db82db0b3e 0x15ea0e2c03d11f9 0x1eb440a864d0002 0x2c043cf875b0e56) (w 0x275c45187a513ce 0xe342d681411d96 0x15cc2eb848f0356 0x100a0ebc0950a76)) (q (w 0x75c0e242798a0a 0x166c4b88933059e 0x26dc42f8099135a 0x1d0c13c88830666) (w 0x26601e80a10e06 0x4fc0e2c5210e59 0x75e4af8e850ff6 0x23f404a82df96ca))) (q (q (w 0x2644d086ef0aa2 0x236c42f84c3094a 0x26601e897105b6 0x2644e58f1311f9) (w 0x386204cc03d11b6 0x6c41bf82e30416 0x220c0898a13095e 0x1cac3858a37038a)) (q (w 0xb3c4eb87a50f3a 0x228c4998159068e 0x23f44d689c30ad6 0x123c26489a10bce) (w 0x20d8c03d11b6 0x1cac40a8933059e 0x228c3d28b010eb6 0x2bb40a08ae913ae)))) (q (q (q (w 0xb7447e8883029a 0x6c437782411342 0x601e885f0142 0x14240a6c5e71359) (w 0x2640008a2d1396 0x601e89b70e06 0x23f44e186e51145 0x18bc441848f0a0a)) (q (w 0x2b7c47e409991b6 0x217c46d80991342 0xe7411085b68133 0x46c15489588363) (w 0x10cc49941c58256 0x26b40e281830282 0x26437188fd1d42 0x175c05084a512e2))) (q (q (w 0x24644db88db0e06 0x26601e885f0002 0x166c6e0821d0221 0x175c2f388fd135a) (w 0x2464196809907ae 0xf425289b70002 0x26677680018e06 0x13ec55b81511c99)) (q (w 0x209c542847303da 0x224419f82cb057e 0x2a644e1836506d6 0x25449141c58bae) (w 0x2f5216ec2fd038a 0x129417e892903ae 0x2a644e182db0986 0x248a0ebc5d7012a)))))) (q (q (q (q (q (w 0xb740eb840385fa 0x1c0c0008099044a 0x2a6452c824e85bb 0x132404a84028993) (w 0xb74198832104c6 0x438185d7044a 0xbf449642dd8132 0xb7600082dd0a13)) (q (w 0x5400583770e45 0x308c12984ed0022 0x293c21488ab02de 0x166c4808687141a) (w 0x3a722a8c5d711ea 0x5bc602856b8c76 0x154447a89011156 0x16b62f289988aa3))) (q (q (w 0x15b2323cf13127d 0x5bc5068c2309da 0x130c2b98ab10d0e 0xb7c4d2456d9386) (w 0x3c4c4ba80951386 0x130c25286470ada 0x25454c456d85b6 0x1732326c8bd0c8f)) (q (w 0x166c4ba86870c76 0x92c1278227012a 0x301452c82631cbe 0x19342b683310642) (w 0x15b616d85d70aa2 0x26ec4688f1311ed 0x1c0c04c82dd0ada 0x36ec48140998002)))) (q (q (q (w 0x1b3a2b6c50505bb 0x2a140f6890309f6 0x18ee16582bf104a 0x18ec55f856d10d9) (w 0x15b64e1888f091e 0x15242b682df121d 0x24244e18095111e 0x15b626184a5108e)) (q (w 0x3b2452c82630495 0x18ee2cd8889043a 0x21f42828dbb1255 0x193e24785e5113e) (w 0x2b7c4e1862f0b5a 0x175c2b6863b1526 0x16b632688428adb 0x16b404c856d0001))) (q (q (w 0x15b638185d7044a 0x211c48480950991 0xcc4190832d04c6 0x1c0c2eb82250ada) (w 0x193c4cd456d8132 0x23dc56f89c31d42 0x23444b589130c5e 0x4381856d10b2)) (q (w 0x1ff4480456d8132 0xcb42a88b7711ea 0x24722a8c8f70aa2 0x3c0449f462f9e26) (w 0x18be2eb862f0c76 0x244c75085e5134d 0x15442d6862f12d6 0x175c04c856d133e))))) (q (q (q (q (w 0x244a04cc0010e06 0x17ac04c45518a12 0x386204cc0010e06 0x22b6c39d043e) (w 0x4549863b1dde 0x1c0c2eb82250b5a 0x193617e89428c5f 0x2b62059c1610165)) (q (w 0x7b42d8814112a2 0x19ac41383f300ca 0x2244677864508ae 0x122c2e882cb057e) (w 0xf1c11b8aaf0166 0x1b8c37784c318e2 0x2bfa1f9c0950b36 0x7243ce84fb0d56))) (q (q (w 0x60c0a080f513ae 0x1eea327c48f0232 0x14ec327856d07e6 0x21bc1f9c59b091e) (w 0x1bbc17e892904f2 0x1aae32684030bae 0x122c44786290f3d 0x1fc41e382370166)) (q (w 0x123c26183f30c9e 0x14ec2cd80950dc6 0x2ce2b686ef121e 0x7cc56c815119bd) (w 0x123c78d82cb104a 0x223a0a8c90f0a0a 0x21b4282815105ba 0x243c04a853b0166)))) (q (q (q (w 0x123c35589091276 0x1b8c77c86ef0bae 0x46c2f287868167 0x175c5d882e90552) (w 0x98c2644151928e 0x2acc0a882d30553 0x2cc31d8947012a 0x405084a50c5e)) (q (w 0x8942d680990dc6 0x1542059c7030bae 0x179404a89a7020a 0x175c2d6885912d6) (w 0x20f413c884682a3 0xb76050886310aa 0x25d4484827910e9 0x93c16e809512ce))) (q (q (w 0xc84199832d04c6 0x544059833106be 0x1c0c2eb80a1044a 0x26437186ef0002) (w 0x638180010bd6 0x24540eb82fd0389 0x26a4789863b138a 0x235447c80950bca)) (q (w 0xa42eb89b310b6 0x44b6803d137a 0xb3c1f988808133 0x28dc3bf89151612) (w 0x23e44d4880f0c76 0x27142f2853b191e 0x26437786e3133a 0x182c30688d5091e))))))) (q (q (q (q (q (q (w 0xa42eb89b310b6 0x44b6803d137a 0x23e404a82a88133 0x25b404c83310642) (w 0xa42eb89b310b6 0x17ac01e8001137a 0xf400089bd0052 0x2664de86648003)) (q (w 0x15245ee82df1341 0x25c404a84c3094a 0x270c45181591232 0x272a059c8db10be) (w 0x24cc46d80b31da2 0x23f42ec89ad1d42 0x236c42f80010132 0x3b1a059c03d12e2))) (q (q (w 0x32e20a8c7cd13f6 0x15ec441861709f6 0xcd43d68b090cae 0x1e743d089e7146e) (w 0x1c3c44141c591b6 0x7142638141071a 0xafc162883708e6 0x228c78d82b90596)) (q (w 0x236c4de848f0f3e 0x246449986ef1342 0x23f44d680951d42 0x18ac04c85d70bb2) (w 0x25c40598a2d0482 0x401e885f11b6 0x7162ef80288167 0x262059c0010166)))) (q (q (q (w 0x37842644099807a 0x217c47e8a59012a 0x2642eb897111b6 0x2cc46d8c050642) (w 0x2446b04099807a 0x7cc3d788370af6 0x2c244518cdf146e 0xd7c4d08b0d0a0a)) (q (w 0x44c04c86ef0482 0x25c44418919180a 0xf4247885f11b6 0x266059832d0666) (w 0x2760dc809f0139 0x26600081c50131 0x447e85e10085 0x27e01e89bd0132))) (q (q (w 0x26404f85e30051 0xf458540018002 0x2c2c00040998002 0x2ce0a78432813f) (w 0xf44ab89bd0002 0xf44998cd9135a 0x25c404c891911fa 0x27642b54099807a)) (q (w 0x24620ebcc050662 0x404c832d1616 0x189435c4099807a 0x27e04f89188483) (w 0x1e2213cc3011e15 0xb7600a800b0022 0x250a16fc3011205 0x239c2eb89d30c76))))) (q (q (q (q (w 0x22cc17f802904f2 0x266000809905fe 0x27a13cc5df134d 0x17ac014409f807a) (w 0x27e04c809f071b 0x2ca1f9c21d0fbd 0xfcc4d6800112ae 0xf5c04f832d0bae)) (q (w 0x23f40218099094a 0xf4499803d137a 0xf617f892a8003 0x604c838d0001) (w 0x37da021c39515e9 0xd5478140998102 0x2ce23b80de813f 0x156a1aac6431681))) (q (q (w 0x34844f4858f0f46 0x152620f88208867 0x1aca1aac25306a9 0x3cb459b45498a92) (w 0x21042c7455b8c42 0x182e0928b348ad7 0x3e607c84f50945 0x34406682b5137d)) (q (w 0x346342833c819b 0x3692251c68b1865 0xdcc60044f58bce 0x18be2ef8bf28c1b) (w 0x36b2076c10301d9 0x2ddc4ee41038a86 0x193e0048e648c87 0x393a1c8c36f0721)))) (q (q (q (w 0xdc41dd46658aae 0x1aae71688e68777 0x11c20d3c00d034d 0x181c69744718dc6) (w 0x18ee2f8863a8d9f 0x2b5a066c2ad0199 0x17840c942ad8bc2 0x2f60f380bc8327)) (q (w 0x2c0a20bcc85082d 0xa1c69646d58672 0x1ae433e84bf0b62 0xbbc29382e90cee) (w 0x1a6225fc339026a 0x19bc25c84250382 0x1a54335851b0d66 0x177466d41c18dd6))) (q (q (w 0x69e20381a68dcb 0x25220e3c119038d 0x14445f246eb8dc6 0x7ec1b546fd8d46) (w 0x108c35941fb8d6a 0x1c0e62a8a4e8847 0x1c360c486a907e1 0x347a2b5c2010ad5)) (q (w 0x15ac16c870f8ab2 0x26843708971165a 0x2ce06480b28ad7 0x166c2f686391a11) (w 0x1c8e089886e8bdb 0x190a396c3350ead 0xf1c1bc4743864a 0x26c42ed89ba8eaf)))))) (q (q (q (q (q (w 0x215c2ed88588eb3 0xc9462582688bb7 0x9e62f282788ebb 0x25aa3afc5df1225) (w 0x1a8c410477f8bbe 0x1f665e285828f37 0x28323efc4fb1621 0xb0c542482383ae)) (q (w 0x17cc2c1436786ce 0x185c324860e8be7 0x28c09981cc8c1f 0x144428f8a228267) (w 0x166c2f78ad28c93 0x20d622380e49063 0x16e2064c0c903c6 0x196a420c61f073e))) (q (q (w 0xdaa13ac27504da 0x2022031c36500c6 0x2022425c5130a46 0x219e33a86a318b6) (w 0x24ca232c4650ca1 0x2d1a439c2251196 0x372a43dc59b043e 0x1192440c6730412)) (q (w 0x119671883fb0c32 0x227618c831b0e89 0x23ac24a84f50f05 0x148c2b0489f898e) (w 0x3104343882318ca 0x158644888b3126e 0xb7e42482df10e5 0x4845a4487385fe)))) (q (q (q (w 0x239e17d82de9143 0x21cc47388cb1231 0x1e8c6dc4873844a 0x211c17e885e91cf) (w 0x211216fc2df10e6 0xb7e43982df1196 0xdda439c5eb0ca1 0xe7c2068011002a)) (q (w 0xe0c547439f8742 0x131247ac3e507c6 0x18a47cc37106e6 0x24fe19989318dde) (w 0x22aa4a4c2ff1231 0x3c10282090a16 0x259e24a84c692a3 0x125c74d496f8a8a))) (q (q (w 0x232e46582249333 0xf342ea845700c9 0x26762988df2879b 0x3724d4c0c101bd) (w 0x16c457940c38186 0x1bf4359891f0be2 0x15c42d8c6a30936 0x37cc4988201180a)) (q (w 0x22cc35586ef0ae3 0x1aae28d822505fa 0x231c60285b11011 0x1bbc2c989310402) (w 0x89428d86ab11b6 0x16c479389a08b63 0x1bbc58285708b63 0x16c4457890f0a36))))) (q (q (q (q (w 0x247a2b8c4c3044a 0x21ac47945b1874a 0x24922b8c5710382 0x260c00086ab85fa) (w 0x23ce00085711216 0x15c4479886b11dd 0xaac60248f38002 0x20824dfc36906d6)) (q (w 0x126c25c49c78a26 0x2b3c0f149dd8a26 0x278e06380c903b6 0x25c24ffc21505cd) (w 0xd62503c83700e6 0x20fa1acc25904ba 0x218a509c159029e 0x12e2515c93705f6))) (q (q (w 0x3c9c4874a318cea 0x2a161a88dc89473 0x2a3e42c86e5109d 0x2a0e10182071505) (w 0x16c628d8d9d0b61 0x1fd254cc6291d79 0xdec48f47f5865a 0xe7c206800b002a)) (q (w 0x146c6f9854f101a 0x12e2406c9390c3e 0x10340088ab386ee 0x19d4096811d118e) (w 0x2f9441485930dfa 0x1dc06146fd8a36 0x18fc54240c38812 0x277c40685488c7f)))) (q (q (q (w 0x3c22406c6a10a36 0x240c18088298d7a 0x20a428d8a1b05fe 0x1dfe2f5877e9053) (w 0x29dc10e867705cd 0x146c10049df865a 0x2a1623a858a94ef 0x1bf255bc0ef0271)) (q (w 0x9ea37ec51b0402 0x19dc19689ff0c4a 0x133213dc51b1042 0x16c2410c6cb0cbe) (w 0x146c2a488c70cea 0x2b3e206837a8b63 0x23b647685e111ed 0x21622acc5590f21))) (q (q (w 0x16123c8c87f03e2 0x2b5e23188f78a0e 0x2ba642181f110d1 0x2bb607182891a35) (w 0x301461280cb1a35 0x2062065c3310642 0x7cc40c4af39632 0xcb446b4af5907a)) (q (w 0x2bf604883f891af 0x2a1c5c283050691 0xab432f81928693 0xab651886b68327) (w 0x306c6ed86751511 0x28c619985270252 0x143247bc46711ed 0x306c6ed450d9c7a)))))))) (q (q (q (q (q (q (w 0x2c2e518887c95ff 0x15ea57fc52715fd 0x17ca586c4670a0e 0x1ed43fb89fb13ce) (w 0x323c4e245f39002 0x2a1c14c8348938b 0xeea1a4c9fb02a2 0x12e26284c70096)) (q (w 0x1fcc1ddc2cb0491 0x81445e8473012a 0x4c004800f0406 0x15fc27f8c28963b) (w 0x3c4c49b4b2d8b06 0x2d266028360966b 0xdac1b482b11809 0x2d46165808f01ca))) (q (q (w 0x2d6e40087b51de5 0x3a140c380590f75 0x2d225aec9231cea 0x2d26165808f13c6) (w 0x22440c3812d152d 0x248c0f4809516ca 0xeac44f4b7790de 0x93c11a8c04913f)) (q (w 0x3d40b84b7f9e36 0x17c4245817f046e 0x7b4413892d011e 0x17f41fc4b91839e) (w 0x1fca5cbc399012a 0x3c10182051c86 0x32425dec0130012 0xeac2bd850d09f6)))) (q (q (q (w 0x132c23684f5092a 0x5647038b0b098e 0x34cc050800103d2 0x279c3fc87c305fa) (w 0x20043da87f713f6 0x643f84b0b8d1e 0x379c1d8815d0e02 0x2f160508acd037e)) (q (w 0x37403284211991 0x3040b0823701ca 0x2f14096811d0fe2 0x64c21e891307f6) (w 0x3c3404782cb123a 0x2844478915104a 0x13fc40387f707ae 0x13ec2b981f30a0e))) (q (q (w 0x2f1640087b50af6 0x2f3e4038a3110d9 0x2c2c5e7846d1789 0x1a3c3fb89e71332) (w 0x34cc112857305fa 0x28c6518886e9617 0x2f165858d3303d2 0x50454b801911d5)) (q (w 0x9ac6af4a978142 0x2d2419f8a0913b6 0x2cd421e8783152e 0x22cc79588271122) (w 0x279c05084c3125e 0x1fdc5858a9793f6 0x2f142b982250d1e 0x13fc699850703e6))))) (q (q (q (q (w 0x1a3c40087b51a1e 0x2d4a518cb0b1462 0x1fc40d48059080e 0x5fc1b080f5061a) (w 0x724099808f0596 0x370443688250a4e 0x7a40f68a5511ae 0x2dfa0d4c573039e)) (q (w 0x2c2e2f8808f0596 0x295446b842b10d9 0x3b24585882503e6 0x244c2cd85f110f6) (w 0x22bc786891d0326 0x41eb81a9111e 0x8942b982fd100e 0x7243148b908353))) (q (q (w 0x3604199893717f2 0x4a456683a9075e 0xcd4236886f0a4e 0x1a3c3fb87ff13f6) (w 0x6a411284c303d2 0x2a5a215ca311a66 0x15cc0f98b0d09fe 0x2b254bc46d0af6)) (q (w 0x224452e81bf04b2 0x4a419981c91166 0x15ec27d8a9710de 0x1fdc40087b508da) (w 0x34cc0d482250d1e 0x2d42056c42b1462 0x2c74412891d0dc6 0x11cc22d8573100e)))) (q (q (q (w 0xbf405682251c0e 0x3a140b087f08353 0x223c04a8e75030e 0x13ec0d488071212) (w 0x27ec3da85830afe 0x15cc3fb880113ce 0x6a617e80ad044a 0x1a3a215c8071211)) (q (w 0x2d7407241a98352 0x248c04a88270596 0x6a4056822508e6 0x15fc27d858308b6) (w 0x6a634788010f6a 0x1fc40f48161111d 0x3a14097812d14aa 0x10ac04a8b65030e))) (q (q (w 0x2dda518c57305fa 0x28c44918b650252 0x89400080ad0352 0x6a60a98916815b) (w 0xbf44038f0d1239 0x14f429d82250ae6 0x18243284917815a 0x1b8c0a246098c0e)) (q (w 0x14ec11289371122 0x2b648b80ad0a7a 0x1b620a2c6790085 0x12a48bc6bd015a) (w 0xd8419f8a8713b6 0x30ec579846d0596 0x27ec3da85830826 0x216c3fb88010be6)))))) (q (q (q (w 0x211c196868f0a76 0x12fc41e8bc105fa 0x89443182fd108e 0x28c617f8917015a) (w 0x1ae40a884fb1ad1 0x8dc22d828d10b2 0x92407280dd0452 0x19dc3df80790182)) (q (w 0x8544ff81370246 0xd841a78a090e86 0x2bd40f482cb107e 0x211c19684bf107a) (w 0x210c431853b05fa 0x28c448b80ad044a 0x2b4424428d85fe 0x240c18080ad851a))) (q (w 0x8bc45f4743851a 0x1d0c6b78a1a845f 0x27ec7198348922f 0x1d8434787f713ce) (w 0x21bc681862b165a 0x2b41468937097e 0xa3449789170e86 0x693))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,6235476935654773530676),(19,124521868339641412000743429),(20,66527433515093),(30,125352446558233),(33,9335097462319832735945),(35,9372067512760630042798),(36,886453928013460644046087569431),(37,56826647007791321735487001621160362056),(39,129659876868988179732037639),(45,113260906021007),(46,963883583378350223),(49,1153060607593250978),(76,69823878752916079658573959),(78,3166850113202627106908418604445470220431294481),(79,1148522919883980959),(80,67),(86,76472416948593431595900952),(89,7637857357461762179208),(92,389300641935207681905832873525591345864708),(93,1144052858179797087),(94,389300641935232441916208542080267184160785),(95,15089787958355189424134),(97,4442283510990026319052137879928964),(100,62568921720526025079791752),(101,626460531658893264570501267601),(102,609136323133382041685091147919),(104,139104932864215),(105,1153014424212332701),(112,4422080338314117699579800034803847),(117,851279296895164548),(118,130869245478019521155612691),(123,5152356035464600899817050412916891),(124,117661972979867),(127,17614157431096058850378155918396276740),(129,1585336894332592145),(130,8449514108801221148808),(136,70126147164364328548991125),(138,250093207855174734044971270217),(139,139104932667561),(153,8117526762517462917253),(161,14647012062339038109700),(162,9335097462318826102985),(166,1117018059967373385),(168,15237582619218283315238),(171,13577650375460295147583),(182,117658348617879),(183,1148557008569884834),(186,262470492295739760873408970758),(187,257517825444211009154460098580),(192,84122706968597),(199,2150128559605231334346751075393563),(201,572013783833829449),(204,1616862093402497118),(206,75564874335441879278280851),(211,8191286701271551254663),(212,14647106643980540108804),(216,8560320698774204096645),(219,1013430327111630998),(222,1108007568822427798),(223,761195758468890759),(224,139104932864213),(225,10268868741),(226,66527366406229),(227,8191345248066774179987),(234,633902378470293669817414828194),(235,1148557008704086178),(242,140204712886429),(251,9482387620504831451221),(252,462801633251024666592253287776828581388294),(253,9445872513899271127228),(254,4685936921015491215398),(255,6862963503626974273679),(256,140752589652175),(264,881501563393400308432514744324),(265,1315106069726666756),(273,810742502202318980),(274,168),(275,1026919682631049348),(279,7261830583424462606339795862274054),(280,17614339990118186069326309215617474566),(284,105014636109975),(285,126455515504774),(286,855787294636171429),(288,76473782489603825087250604),(297,9445881522749001294014),(298,77380587521250846613717151),(299,1806001728584532012),(305,1040433780048076967),(307,881516070503235683983752314957),(308,102266259734690),(314,1657381842846064677),(315,13577272056596035665965),(316,126459139006569),(317,633901773084934050683045716137),(319,206716307038281),(325,76473782489603824013254804),(326,76472416948593431595900983),(334,1657381842846081063),(335,77380587552798586611278025),(337,1585320401322582033),(339,1040457421158785193),(340,8560329683981280026760),(342,9445872497405590012092),(352,107598382910851810973098057),(364,9335169517714511872120),(366,981897982156275784),(367,139103724535960),(379,6862963503626974257287),(387,128150638163960843855085594),(388,959376683940782227),(392,16712007895),(393,1022660578643478133876143570994),(398,15089819494548301324294),(399,1153061703682113693),(401,1148555360644874399),(402,1139514621721690274),(403,1139514621251829917),(407,1148541611380326557),(410,3481969),(411,1153060604975915181),(413,38387896215219308503482400),(414,139104933036257),(417,1720444882952609823),(420,42041155819556467665221385960928329760),(426,77380661434359820144066734),(427,9335097462316812542088),(428,139650795937950),(435,77380587498733948458254481),(438,80273342496835),(442,963878632757076101),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(454,66526292648009),(455,11953868503918762827780),(456,262473514794756239832910438404),(463,1031444175731146949),(465,954875284611965060),(466,1026932878649892996),(467,1026937276964839556),(475,1044962118283944007),(476,12027664488512367419398),(477,761199607497760904),(478,12027736550504854511622),(480,9408884439714182586569),(486,609136323133350497794323972231),(488,963883583378350214),(489,1035941177416278150),(490,1035945575865442438),(496,38387195256955057289633812),(502,92919001432199),(505,70126147101307335890870441),(509,15053020595190753755202),(511,923326993851793540),(513,109959283540021),(514,932334193106534532),(516,986377388634980484),(517,11208433799),(518,119860593524899),(521,1585320401457225760),(523,59152755433121046056936128967443071012),(529,9445872513899808006341),(533,67707705112207478527426612),(534,119860593524790),(537,77380587521257993372164148),(538,12101532538946816909380),(539,13208337187768711651407),(542,1860056470931497033),(543,886471457437845056170932953120),(544,136905708085417),(545,129661352860747545828704270),(550,633902378359595182179548192902),(562,4549872033103966259350101494120514441735381058),(564,12986944723789791100945),(568,140204712411293),(576,1031423831812808851),(580,123159329702032),(581,1071984270166769830),(593,1071983720276877513),(607,139102516584605),(608,8117526773515532419205),(612,1044937379474096264),(621,122060220711062),(624,1013428127551529110),(629,1531276106215890964),(634,1603336998251765833),(635,1031441426146336915),(640,140754200477925),(644,126451958202421),(645,616563963369094323334083297414),(646,262471399174598936929398964252),(663,17114800353),(676,9445872513899271258321),(680,126455917781094),(684,1148557008704381135),(685,77380587552798587014054061),(688,9335092949917400219678),(691,140204712845471),(692,1139547610023370914),(693,9408979024645091754056),(694,1040457421494231173),(696,76776124638478873618284631),(707,17114833145),(708,1040449724912705683),(710,1013430876867518665),(716,218259904036963),(718,15436906723),(723,1134994527540666500),(726,1044928033221836824),(727,1049450876786745509),(728,77380587534781988608811208),(735,16980582581),(740,136904701436071),(743,1026937826452086931),(745,16913473662),(749,8486529178192438960152),(758,1148554809681158351),(761,113945944408574368682729504),(764,136904567349449),(772,202317321011280),(773,8117414155484079988869),(774,32039670540121858879045636),(775,945862662689535294306683437137),(776,139654017376430),(777,1139534415213011140),(778,12987079838376689066057),(782,1639370194458083372),(786,130307430383788),(787,138554371571884),(791,13577375661930608123952),(797,9335092958717185171618),(799,1153061707440578735),(800,139654017630382),(801,846776247426293908),(802,139654017433774),(803,1044945625811280025),(804,9335065932723455115348),(805,14094159218871219626033),(806,125352446599221),(807,6862968002277859770501),(818,8523409190178344132761),(820,2576140874392338483305826174320684),(822,1112516666678870180),(840,77380661420849021262217422),(852,125359158239381),(853,116556353404981),(870,9482775003198496850098),(871,32946955232168386186657838),(873,76775866388575340004229286),(874,139100368904339),(876,83571340419127),(877,4259926916113489062430877611627308053745139743),(882,13208364209366677250121),(885,1148557005348479138),(890,1751936540138848260),(891,16911867929),(892,126033025614159698469126149),(893,1787965337157812228),(894,9445872501804441968793),(895,1823994134176776196),(896,1842008532686258180),(897,9445881522749269713084),(898,126033542186047456325828627),(899,314473646274736963223181312038),(900,139103321890985),(901,3547445),(902,68916926115773679280529544),(903,1153061707440578761),(905,8412674679794329354372),(906,1769972931565568044),(907,14352044320389790793794),(908,14499618272979467206722),(909,99516071157893),(911,3547417),(913,702608274738290709),(916,3547421),(917,3547423),(918,3023159),(920,3252517),(923,3252519),(925,3350823),(926,657599221734514741),(927,14942340130748496445506),(928,1783483730447679532),(929,76472417214315155929440343),(930,1819512527466643500),(931,1842030525603495980),(932,1121518367436087446),(934,3350833),(936,3449141),(937,3481957),(938,3383607),(939,8523301094991194112132),(940,9371981942711529709673),(941,3547447),(942,77380587498728999716487330),(943,1035926878462746676),(945,74357129229057799958372487),(946,3187015),(948,3252549),(949,3252551),(951,74659729681894429093699748),(952,15053002578593220976646),(955,3449161),(956,3481929),(957,3514697),(959,126457259958377),(960,80273342496875),(961,14610298737421724516418),(962,92368775725188),(963,1026900988382969956),(964,900800198816596040),(965,954843394345042004),(966,138548264091780),(968,8486204919017993150497),(969,3449173),(971,3514709),(973,9445872501804106473676),(975,38387453493357690512400415),(977,1153060607928934601),(979,120954735214644),(981,1143994578694602878),(986,3514721),(987,963850593599782998),(989,80273342496822),(990,1035908187637710950),(991,684627416702812184),(993,3416421),(994,3449189),(995,10268885125),(997,2924853),(998,3383655),(1000,3449191),(1001,3481959),(1004,33249297399070480161701920),(1005,32946918338680239438708780),(1007,1585388571379441696),(1010,544994933439070225),(1011,33249445004549917436936224),(1012,16711999717),(1015,139100904931356),(1016,810728206269186100),(1017,657604719426961424),(1018,1139546510780178601),(1021,117658348609669),(1022,1148557008569802914),(1026,76472860084835697019748486),(1027,1008923426667438233),(1028,1117012568181407864),(1029,15237582613719651172374),(1030,9445881522747592057038),(1038,711654512695975969),(1039,959377233696596121),(1040,7748727257969262781902771817267222),(1041,1148557008704340130),(1044,9408979012006949617785),(1048,1040457422299799716),(1049,6383334645262242160775),(1050,8228180198764080906376),(1056,9335083949870810767524),(1061,9335169515514951745656),(1062,574473093641759578005508784260),(1070,7010605008561659625614),(1075,76473819473160116897390712),(1077,16711999657),(1080,1031445275377049801),(1081,13577348634285529759817),(1085,8560329707623531487365),(1088,9445872501254350430382),(1092,125906632220841),(1094,13577299093589848334373),(1097,75264118773201901591314632),(1098,711649014467035166),(1102,14905446626656480772125),(1103,484618917142421687413391613703024135028740),(1104,8117526762517597233299),(1108,1153060607928934588),(1110,815235655193903188),(1112,13208413748962578186278),(1114,1031423831812767891),(1116,13577290084191100600337),(1117,16980582632),(1119,13208413752811003355174),(1121,1121527164670107874),(1123,1153060607123661005),(1125,16980582631),(1127,15053034108739421585474),(1129,9150287705672744869909),(1131,139100904914972),(1132,1612358492500041798),(1134,9187514494832574906515),(1136,1130524467044843668),(1139,633901772974222057194904551448),(1140,24093073512),(1141,983027757818548728225922727940),(1142,126457260343401),(1145,9372085527155850346583),(1146,29961965646353279914391515904291907012083186728964),(1147,1585320400316006429),(1148,188022797295683),(1149,8412706189046654935193),(1155,1035926878865449012),(1163,5172640910970818835498183168811040),(1167,1139534415078768836),(1168,3800466176182080241686),(1176,1139534415548350626),(1180,1148557009039925461),(1181,1026919679208005684),(1183,1139534415548137629),(1185,125352446599222),(1186,959366238378950809),(1187,125357748330601),(1188,1116991667325796377),(1189,1026930674324283446),(1190,9371954918370355814558),(1191,138553766912105),(1192,1121523315171197091),(1193,633901773896644841369205645522),(1194,8412616116501197168692),(1196,1116972980930379896),(1198,110513066549381),(1199,110512261243030),(1200,140754602557615),(1203,1540282755714834454),(1207,1540300897656692758),(1216,139103321890992),(1224,10939736117),(1228,1540282755446136851),(1230,139103322210399),(1231,83571339853848),(1236,7674561686727914750087),(1237,267426484283635819374929559620),(1242,117108525703318),(1247,1153060604640288930),(1249,1153060604170485919),(1250,210023767433310),(1251,77380587633862830081089740),(1255,12618036868861838114889),(1256,12618036870511105556559),(1257,126451958226998),(1258,846776247090651269),(1259,1540282755446382614),(1260,140200551743650),(1261,1720444882952806462),(1262,139102919499972),(1263,9445872502353861976233),(1264,33249445004552116728627268),(1265,42207532655818064223487422192606650504),(1266,1148536116574019782),(1267,3383639),(1268,9335065932723052249140),(1269,131401304367238),(1270,1585320401456832529),(1271,1153061708313116883),(1272,1540282755446104086),(1273,22079807592),(1274,1153061709319864540),(1275,1914090322020597840),(1276,71637415128354257066598598),(1277,3383679),(1278,7822108621017824526366),(1279,846776247694762153),(1280,968391031363379333),(1281,17249017952),(1282,1153060609405583580),(1283,9150485859658302169097),(1284,105014904504479),(1285,13208364209916567396422),(1286,140204712886460),(1287,10268868743),(1288,140754200109225),(1289,711652309847171095),(1290,17249017982),(1291,2555846082063747991168796903096350),(1292,1148557008301629628),(1293,140204712886453),(1294,13208337187768711438383),(1295,3137889),(1296,38387896242242555669512224),(1297,981901280825409620),(1298,140202833854684),(1299,240188780772708476631948460052),(1300,13577348634285194215472),(1301,139648178307125),(1302,17248010360),(1303,314470019275912684101796749334),(1305,140745542008886),(1306,13134550210373355077668),(1307,3416405),(1308,123157382897760),(1309,8707894651363880632489),(1310,1135016517638963332),(1311,1589840494832894014),(1312,74357498236005668642955430),(1313,855787295776981137),(1314,1040449725517078678),(1315,12987503176741796053024),(1316,115465033918161135642271766),(1317,7933005284632488460420),(1318,1013427028241260745),(1319,1153061709319864508),(1320,1531345375045763140),(1321,999917328266420359),(1323,135802303979668),(1324,102266461036706),(1325,990909029768831124),(1327,136905774579798),(1328,7379386762146062336052),(1329,1724939137671037008),(1330,9150274193224595308596),(1331,1657384043480211527),(1332,9371635122109512581172),(1333,262470492037476332793191841836),(1334,17181909207),(1335,1153058407226982472),(1336,103366240968851),(1337,117110606307475),(1338,6678482552090996744340),(1339,1153060607929000143),(1340,140754602557599),(1341,7748722306208515335563014614532116),(1342,120960709206164),(1343,70126110207819738898407560),(1344,1062975419631083653),(1345,16980025507),(1346,9445746397716005118153),(1347,1720444883556876350),(1348,1139527817807241369),(1349,1044947826982305928),(1350,105015844151461),(1351,886434588742342355112417746968),(1352,9297920207808571261062),(1353,1026904286045216792),(1354,29319845709414273399390228),(1356,886468440103921425847780302921),(1357,3449209),(1358,4464580494630958309396),(1359,117112082899092),(1360,63778253305456582278062212),(1361,1013428126947205270),(1362,1720444882952871998),(1363,9335052421375286984858),(1364,77380661434351023514378446),(1365,38387859348752758043295792),(1366,8560329678483520290951),(1367,1040442026653720711),(1368,139646433435701),(1369,66498779337624996866474116),(1370,115465033918152339079282710),(1371,6641530511650326749316),(1372,1044931332160143496),(1373,9371662145907978174590),(1374,689133764974657566),(1375,140754468339869),(1376,1153058410315161769),(1377,1153061706366836926),(1378,110511187476625),(1379,1157562007659987028),(1380,86321931550853),(1381,53198529038822694076924040),(1383,65894242622850078675615876),(1384,628941247698974383220349649038),(1385,8560320698775009566884),(1386,12101951378660031799366),(1387,12986944719391476154397),(1388,29319919527919614859411478),(1389,257520848090832965900962103304),(1390,9445881522749001547998),(1391,1139534412930949282),(1392,12101532540045925859396),(1393,9298203974172413624516),(1394,9298226493818341236872),(1395,16712007905),(1396,734172511369699361),(1397,2793801),(1398,62871669742819887648219278),(1399,8560081976655388745861),(1400,1139531116677685405),(1402,5756068777312087449624),(1403,1657421977034227792),(1404,9335160511064610136211),(1405,881516070650823149021578166292),(1406,8560226109437798195345),(1407,76473782489599975722557588),(1408,3514711),(1409,103366241001619),(1410,1139534412125585567),(1411,9335160511064878760114),(1412,12544222866021097578525),(1414,1585320401457225757),(1415,1540282755446382662),(1416,1585320401322975264),(1417,116553870123033),(1418,1153018272503029917),(1419,1108003719927685270),(1420,1585320401456857105),(1421,12544240884268099321929),(1423,8412616116498780954676),(1424,1026930671908069430),(1425,136349643374645),(1426,8117414171977157157004),(1427,574473397570472579475550011524),(1428,13023869734385554604100),(1429,12101519022650443767878),(1430,1010265461440143036156815343645),(1431,68916630846258663591714948),(1432,139104933036264),(1433,109960827248721),(1435,9335097462319832473764),(1436,1720444882952634419),(1437,12544222866021097775172),(1438,12544222866021097381908),(1439,12986944728738130296861),(1440,9445881522749001547966),(1441,15906668685),(1442,702614874425565238),(1443,8560320698775009263749),(1445,29319919505397767626555414),(1446,1031445275242299525),(1447,1139528917520589001),(1448,77380587444679206312812689),(1450,29319919505393919335858198),(1451,7674552683927042113669),(1452,67707446857794294348103816),(1453,13909493603255965892640),(1455,1108007568553975958),(1456,84122706026505),(1457,59847953106111429574983815),(1458,110512261243028),(1459,109957673001014),(1460,123151745196057),(1461,1044961022799618212),(1462,118211795779732),(1463,9076843046387410083975),(1464,74357129206533206764601396),(1465,1044961022799544357),(1466,124825649627337670324174870),(1468,702645110458204181),(1469,1585320401456799761),(1470,860283745827127432),(1472,6678405983748827086872),(1473,3579051200253008257049),(1474,1720444884832018526),(1475,38387453524886736060530736),(1476,136904567349417),(1477,1121523316177813670),(1478,1108009218089869510),(1479,98966248038452),(1481,103915996954786),(1482,103915527094429),(1483,8449568166842304110745),(1484,38386973864499874327928857),(1485,1153045214095081631),(1486,16711999689),(1487,16912425013),(1488,13208332683068834390054),(1489,968391028141875336),(1490,99517748945029),(1491,1720444884831682607),(1492,13208440781555660283974),(1493,12544240884268099248148),(1494,1153060609606516845),(1495,110511455936645),(1496,103366241173637),(1497,1139510222534189209),(1498,140750240473255),(1499,14462706768234515324934),(1500,1153024869572796561),(1501,7674777890300112265352),(1502,792726454089752592),(1503,17614319690372888063741565640496234533),(1505,4464580491881843671062),(1507,76473782476075430529114247),(1508,75564874335441879278280861),(1509,103366240837765),(1510,1035944471051493460),(1512,959382182505652377),(1513,9371792768440791842974),(1515,124807187701924),(1516,1585320400853245984),(1517,12101532526851450347528),(1519,8781690634858913120422),(1520,968391031027835033),(1521,77380661420849018577494191),(1522,9445872513899271299292),(1523,1116979577060253719),(1524,8191210148874180280465),(1525,6678482552090996744345),(1526,13208364209916567396390),(1527,74357129229057803783684231),(1530,1117003217701371920),(1531,14315051745353585434628),(1532,63478101351928034480901812768012484688),(1533,9445872497403912102053),(1534,71939277553794800009076881),(1535,9150490364358582894712),(1537,1139534415078768788),(1538,139100905914530),(1539,9076870068535266418886),(1540,959382179284066437),(1541,135803981471877),(1542,109411675734151),(1543,1130533264211607716),(1544,123314344747336099095494722),(1545,1135032463845400645),(1546,7896021713497137275014),(1547,140754200363223),(1548,12101532540045925842952),(1549,8744783632612264747156),(1550,7221379674952900441184299689615428),(1551,9445872512250003554485),(1552,1032498818955718821412696924228),(1553,9445881522749001416894),(1554,102266460979345),(1555,1720444883154198590),(1557,1139540462862303411),(1558,13577299091390624038989),(1559,1130538760830238870),(1560,9445881521099733065823),(1562,968373436358566035),(1563,12544276913065118244884),(1564,1531277205727518788),(1565,12987079838376621506589),(1566,12987079838376621940768),(1568,105011816611870),(1569,130307430523052),(1570,945888953394594157173219508244),(1571,314466089898014508338383159316),(1572,77078171589914098054824056),(1575,14093884489946423025695),(1576,990910129817165981),(1577,37178048044889095121666070),(1579,1148536116574019785),(1580,633902378470284644474674446456),(1581,1139527817807634633),(1582,9150589481488032718968),(1583,9408979023553500029150),(1584,1144034165945630846),(1585,7674750854955835465861),(1586,1148557009710989502),(1587,5030552625516973389041000359534712),(1588,1657454962383061072),(1589,126450682732569),(1590,109955995050009),(1591,1153060606586691772),(1593,9150296699128104362079),(1594,115758115495227372037423126),(1595,125357748953229),(1596,564567156693471051244407005341),(1597,968387732626989206),(1598,1720444884831576111),(1599,8523395679379461947524),(1600,1720444882952527919),(1601,140204713017532),(1602,1603340298196131876),(1603,13134568226422474448964),(1604,4464580495730872451108),(1605,6896281739058667973788143892611076),(1606,12685058076),(1610,11363937476332505939988),(1611,990910129817288852),(1612,139654017433777),(1613,12618036865012607426579),(1614,108312969494662),(1615,1026940575633997924),(1616,1040449725718405270),(1617,9298118379386046660742),(1618,7261830580099695241470681117212678),(1619,1720444884026376251),(1620,76170591758968490734878868),(1621,9187509969790390550692),(1622,65894390187793823386845316),(1623,12064648055249806393410),(1624,2150187984959095415146879673450502),(1625,981902380337037398),(1626,257520848090832965900827885576),(1627,9335169515514481582200),(1628,76473265944715673285705885),(1629,99135754586070623149162501),(1630,6247566535749404354346261582069780),(1631,1144052854421200991),(1632,122408425186410819356295234),(1633,119688342092277903713206338),(1634,84122707042439),(1638,9445633785175398924304),(1639,7859209291242790887558),(1640,8560226109437932347527),(1641,70126110207819738898301060),(1642,5132058759699407531524040141357188),(1643,70125962606845551457730696),(1646,959382182505652371),(1647,29319919527918515347783700),(1648,1139528917520195737),(1649,1148557009039884445),(1650,1932097572764876832),(1651,923348437818286213),(1652,71636271295104899744080025),(1653,38387896273767753061204000),(1654,6493970066010503446663),(1656,871608923411475773052359835680),(1657,1067478469435760772),(1658,12027664488512367419431),(1659,64987548235618360952504452),(1660,12101960436988187902025),(1661,88859848099756237593624615),(1662,38387453493361538668937248),(1663,140202431144134),(1664,12544240884268098854917),(1666,36573843403010711197311005),(1667,9371914347487110922366),(1669,981886983952621719),(1670,810731503931023412),(1671,1585320401457348681),(1672,1697910392141611040),(1673,2576128490155799620174094440783916),(1674,12101532526851450413073),(1675,12986944728737324990481),(1677,62871669684270893469147278),(1679,1153045214564835529),(1681,1035941177416278153),(1682,609136020865038158979241525385),(1683,109962438058089),(1684,2089209),(1685,255044968012293734397047472150),(1686,130307430326444),(1688,13135149190774271000644),(1690,1148557009711120574),(1691,544988887534608416),(1692,29319919505400513654079508),(1693,84122572824709),(1694,118208171548820),(1695,16980582646),(1696,31133418915280302805082134),(1697,954862087519248519),(1698,1585320401322614801),(1699,87421443178631),(1700,87421443252359),(1701,1612345298024783945),(1702,33249297399069380650074144),(1704,36573843403010710727557149),(1705,4464580493531446640672),(1707,118209647943827),(1709,4686017983608351088669),(1710,9335178527112722612397),(1718,12618036865013211799574),(1721,1108003720128938134),(1722,1603340847884836900),(1723,16980582615),(1724,29319919527921814218211350),(1725,17114800360),(1726,1153010575720292497),(1727,2109610787560103656660681550405655),(1728,140204712829085),(1729,120960709206212),(1730,7464560636522284991637218300625000),(1732,136905171460325),(1733,140754200355045),(1734,1720444882952806479),(1735,999886538518151231),(1736,272378244514564324466885181462),(1737,1589900967972503632),(1740,990910129817165977),(1741,8228180212511533465736),(1742,120960574963845),(1743,92919269892229),(1744,110511187476615),(1745,92919001415813),(1747,66498779337639292866560134),(1748,846773498512949407),(1749,12544222866020157857817),(1751,136904701681775),(1754,1153060607593439420),(1756,981897982155882520),(1758,990909029500035205),(1759,1013429776953188487),(1760,1031427680908943508),(1761,8781695141208057897161),(1762,8560226109437932544153),(1763,117110136316040),(1765,77380587633858430155210914),(1767,1040449725517054102),(1768,139104060448925),(1769,905316444102901908),(1770,792726454291046533),(1771,1031442526463664276),(1772,66498779337645340180627590),(1773,9335178530960543547549),(1778,1153045214564835473),(1780,139104932577468),(1781,1144031963700273247),(1782,17114800343),(1783,15385021453371428806681),(1784,56221507733704562818883719),(1786,17181311039),(1790,138003609215111),(1791,138554371571901),(1792,1108007568553951367),(1793,25233924197),(1794,999917328669073543),(1795,14094852773211485429791),(1796,1121518367436087431),(1797,74357129229057803179778183),(1798,15385134050509878386741),(1799,1013428127148531847),(1800,8781695141207319584934),(1803,136904298799273),(1804,1040457421158686884),(1805,206716307021897),(1806,118207768756359),(1809,140754200338601),(1810,12987079838376688615455),(1811,7464199112388218563836118896836674),(1812,107598235323386772274618404),(1813,122060220211335),(1815,1040455223679312073),(1817,115465033918161135172050969),(1818,13490135190),(1821,9150292209824074612856),(1823,262463237744553761983627837444),(1824,13208440770560342548553),(1827,32038674285319895036256262),(1828,314470019275885660304069607472),(1829,13577299091390355546160),(1833,1008926177124515936),(1834,262470492037476332790507159556),(1835,9335047910074916995096),(1837,56826191981916165036359704),(1838,1153018273308360861),(1841,981897982156111924),(1843,9150296695278269636637),(1844,74357498236005668642668679),(1845,8560329705974398263431),(1847,5608467797629438206005),(1848,108312164106373),(1849,954875284611965081),(1850,990909029500002437),(1851,12544240880419607224340),(1852,76473265944718970813661236),(1853,963883583378350217),(1854,9076870068535266394247),(1855,74357461301979076927676551),(1856,1932095923027591238),(1857,16912908409),(1858,10268860552),(1862,36573843403005762589687837),(1863,36573843403005762589663249),(1864,1148555360645005502),(1866,117108257128581),(1867,99135754595085519656919108),(1868,141304223744096),(1870,1148557009174192318),(1871,8154005873315648503840),(1873,117108257243283),(1874,7342691439533838475398),(1875,968361341327933576),(1876,8560226109437932413073),(1877,6235715655576511996049),(1879,999917328065093785),(1880,135802303979684),(1881,1035941177416278183),(1882,15089828501747556081668),(1883,14610393324560650289196),(1885,140754200354985),(1887,1657385142991847469),(1888,12986944723789992796192),(1889,32040297616812779986280454),(1890,13208422760010325221414),(1892,9335097462319832473769),(1893,9150301217023463555192),(1895,9372085481522493915188),(1899,12752224305),(1902,8523332621290513662121),(1905,16912424985),(1906,16912679033),(1907,139646433435673),(1908,139648178307193),(1909,1144013271600185465),(1910,83571004317720),(1912,119860593524904),(1914,1153061704487477410),(1915,6641485465757173096503),(1917,77379812776014699077902498),(1918,1335350),(1919,10201538613),(1927,76773025234156882953797758),(1928,17114234932),(1929,140204712468642),(1930,1135000025098764425),(1931,981897982155915292),(1934,13134550211474074664996),(1936,626473226154834526316583354513),(1937,376377297736842223751069433880),(1938,138548666638391),(1939,123153423269941),(1940,74961075454353280875823120),(1943,9371648620262064889941),(1946,1143997876692525111),(1949,13134824933800324931682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722111 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x310461187f5183d 0x14c449b86e3065a 0x28c62fe8ad28ec3 0xd2429d853d0ec1) (w 0x284112828d0e86 0x198c79d82508693 0x12c2fb80930596 0x11b4307892316b6)) (q (w 0x15fc2098c3b09f6 0x279c4fd87b50b06 0x1fdc40085f30f86 0x24ac437868f0ff2) (w 0x894196863b097e 0x24b4459892f0e86 0x245c49b8349051a 0x14f42b0404b851a))) (q (q (w 0xa34496804b0a76 0x20cc6d4404b8692 0x4cc45082cb0f76 0x1fbc44888270a4e) (w 0xa3411288b310de 0x12c0fa81eb03e2 0x2b62ef804b815a 0x2162099c2fd1275)) (q (w 0xbf4215428d85be 0xe643ab83f48693 0x10ae43d809509ee 0x175c2b981330692) (w 0x4ce02585eb044a 0x4cc4a1842b1245 0x8942f585ad0aa2 0x2b4146804b0bae)))) (q (q (q (w 0x12c180875e815b 0x2b6056817305be 0x2162099c5eb1245 0x2f5c5184349900e) (w 0x2a4a215c21d065a 0xd2440388430c76 0x10ac3bf43498bbe 0xbfc1a4442b84f2)) (q (w 0xd262b982250096 0x20c42f588bd0c75 0x250a215c42b043a 0x12c112842b0692) (w 0x177c42c404b815a 0x440a28c5a815b 0x27741fa844507aa 0x5161cc8095172e))) (q (q (w 0x2b21a4c2ff0159 0x175c13c877f028a 0x244c2f1890887ab 0xdfc246891e8857) (w 0x116c29883dd139e 0xebc28d85930b1e 0x38cc219888e8ac3 0x218a219c91d120e)) (q (w 0x201c51c45f394d2 0x89402588550096 0x1bf637786fc8c1f 0x183a235c46b0ca1) (w 0x23a454747438dfa 0xcb41c982ac8eaf 0x3bb4423827b84f6 0x20a4431862b0eae))))) (q (q (q (q (w 0x9e43a188570dde 0x1d0e112860f0a36 0x1d0c3abc2ff1251 0x2a0c45747618096) (w 0x20ce02587569063 0xbfc49b8e411245 0x20a434787f70f9a 0x21ee01e81731066)) (q (w 0x9ee377851b04f5 0x279c4fd83010865 0x20a413d868f0fee 0x89443d87610dde) (w 0x10ce13c874302e6 0x3c3a3a1c1370f7d 0x1c465d4761823a 0x21ee0258f269053))) (q (q (w 0x512406ca771019 0x1bbc2b041458bfa 0x20043bd892313ce 0x130c0a2868f0fee) (w 0xbf442482250866 0x201c487456190f6 0x8941ea856110aa 0x3b3a43dc4c30096)) (q (w 0x474c880d0be6 0x22f456f48e98096 0x26740c949179212 0xf542b088e9122e) (w 0x10cc0a2887b0a36 0x277a0a2c4c3044a 0x51442388e98dde 0xf542b0887b0a36)))) (q (q (q (w 0x51621982250986 0x146c17f88e91205 0x10cc0a283011066 0x2b7c2a84145844a) (w 0x2344025899b044a 0xb2c1b04145828a 0x12c3ab860e87ab 0x154644f84ca8867)) (q (w 0x10cc0a286fd05bd 0xc945fd875c8ac3 0x15843848432864b 0x1b8c4064561844a) (w 0x10cc0a2804b0ae2 0xc8404782a88097 0x164c49888c7090a 0x12c28d88e8828b))) (q (q (w 0x12e2b08433044a 0x1be2154caa50db5 0xe24087809b00de 0xd04363409b841e) (w 0x17dc2e8410f8d3e 0x11b430444338786 0x15c624c84d88ac3 0x1c1a304c48d09c5)) (q (w 0x2722307c3450456 0xaac5da46db8002 0x1bf63708aa88df3 0x2e3a132c2650345) (w 0x14442c747079dfe 0x2c7c57d89108ebb 0x81c104867e901b 0x99600982649067)))))) (q (q (q (q (q (w 0x243243dc3310d75 0x23ba44fc90b0002 0x43c548e98096 0xefc26c49178096) (w 0x26762a98a849337 0x32a4eec385190d 0x154c4cd40cb8666 0x277e2a98d1e9337)) (q (w 0x4fa518c7a31de2 0x44604a39802a 0x45114a55918a 0x19e42ea4a239966) (w 0x136252ec68b09b2 0x2a162db866d0cf2 0x3792547c68918bd 0x375405a4a978aa6))) (q (q (w 0x2d444df8b7d08fe 0x2afc0c48331180a 0x23c1b58369177a 0x35e37780d70596) (w 0x164c28d85111471 0x2afc06b8709090a 0x11fe3778225057e 0x209c41b82fd1049)) (q (w 0x5541838e3e937f 0x83431880b9031e 0x26c4fd82e30d96 0x1dcc3bc872b0e16) (w 0xe141ef877d0eea 0x25c44e58883135a 0xbf44c189bd1146 0x2e622d833f059e)))) (q (q (q (w 0x2c840c7c9f307bd 0xc1e4998923124a 0x24244858b1f031d 0x26fc18380b91232) (w 0x1a6c2e685d70be2 0xa4438480a10ce6 0x97c78989c30df2 0xacc1b58317157e)) (q (w 0x116c37782bf06d2 0x137c69283a90d66 0x3a142508067140a 0x14c409f80e902be) (w 0x164c2c788c7083e 0x3f423f840f0a3e 0x2afc06b870914da 0x2e611286ef057e))) (q (q (w 0x57c3dd8ef712b1 0x29b405c8183141e 0x2e611286ef0e12 0x1be405c8dd51b45) (w 0x2e611286ef057e 0x22a2074c54d0eb9 0x1bbc004800b180a 0x22bc17e88da831f)) (q (w 0x22a460283079166 0xf7e38486ef14da 0x28dc4fd81131889 0x14c43fc87f71e2e) (w 0x17ac34784fb0a42 0x1e2c24285930b22 0x1eac1bb8347123e 0x270c789837b112a))))) (q (q (q (q (w 0x202416e8011085a 0xf7c2068e63002a 0x3a453680b9031e 0x89406b87090dde) (w 0x209c5d687e48173 0x3b20c7c2fd1246 0x27444e86ff0926 0x185c32a87ed0e52)) (q (w 0x18ac115822d0d6a 0x5041148a5d136e 0x3b60f389bd09b6 0x26dc30b862b0ca9) (w 0xbe21efce190d6a 0xb3c07683df0e5a 0x20dc45189cb1106 0x2840c789831266))) (q (q (w 0x175c19f84db0282 0x1f9441240ed950a 0x29b407689191212 0x13ec21880d70e12) (w 0x80428d8e730a42 0x58c2248a8f08b6 0xdac15c836509b6 0x185c1fe822503f6)) (q (w 0x154c2c884450d6a 0x3f418786ef0172 0x646d1803714b2 0x3014202836b06ca) (w 0x136c0af8165044a 0x154c3778591088a 0x1be412440198172 0x2246d18037057e)))) (q (q (q (w 0x57c18384050032 0x164422284db02ca 0x89438480b90aa6 0x92200cc6ef14da) (w 0x1be47788095057e 0x644ef80e90f46 0x28c400c40b98dde 0x374206bc6ef01d2)) (q (w 0x1c24162813f19d2 0x30141b580d716ca 0xdec1bb891f195a 0x2c0088015081a) (w 0x644ef80e90f46 0x2afc09f40d78dde 0x1bbc5b28709057e 0xcb4546836481db))) (q (q (w 0x2e407682231302 0x247c06b825904c2 0x54206837b06ee 0x277c074800b0022) (w 0x6637780190f46 0x1efa05cc55702d5 0x3b63dd80d785fe 0x2e426f418f8032)) (q (w 0x63c404868509b2 0x3a46568019080a 0x17f411240b98dde 0xfc41fb83a70447) (w 0x154c28d83079c56 0x2e46df8011133a 0x2e637780e9195a 0xc1a187c9df0819))))))) (q (q (q (q (q (q (w 0xdec6df80110aa6 0xc3c65680b90932 0x89205cc6ef01d2 0x19ac61743078492) (w 0x8921efc6b3061f 0x10b61f880818102 0x2e637787a30171 0x5aa23fc0150016)) (q (w 0x13c42b74557800a 0x1b22278c4db09be 0x3a5a32ac53f0c62 0x24448446cb8bc2) (w 0xc840ce472d904a 0x146425c419d8d4a 0x13623bec2dd073e 0x13623f2c6710cfa))) (q (q (w 0x2492454c37906f6 0x18724dfc9270002 0x30b230ec7470fba 0x14ec0c947dd88ce) (w 0x28c601b811093e7 0x2d5251cc46f15b5 0x30c42654a85875e 0x2b92546c9e716ea)) (q (w 0x12c4bc402f805e 0x2e4c3214aa58002 0x296444486008c87 0x1742124c249049a) (w 0x398a566c2050412 0x227a569c5630aba 0x231256fc90d0096 0x34452a4af38002)))) (q (q (q (w 0x8145ef4a558382 0x17ec3c24afb8412 0x8140238b8a9617 0x1b7c1aa404784be) (w 0x17d43234b1d8d02 0x824102800f0a16 0x2400987848c8f 0x12644194b35801e)) (q (w 0x155454748338d42 0x2d262fb8224951f 0x251610182071289 0x22ba419c6891065) (w 0x127c2064945928a 0x8b41d985c696a7 0x1a1469f88de8b8f 0x1edc17e8b5591b6))) (q (q (w 0x2d6e004800f0026 0x23225aec1f31a2d 0x2dde57385ad13e6 0x23264648a5511bd) (w 0x2ddc2ff878913e6 0x89446d8d2911c6 0x3c004801305fa 0x17fc2d64a5596b6)) (q (w 0x1eea2d6c78507ae 0x3c004801314aa 0x2d6e4af878494ab 0x29545bbc83111bd) (w 0x26464c88b7694ab 0xd4c4454b7792b2 0x1506298854118ca 0x16b64c885ad11b5))))) (q (q (q (q (w 0x2df637485550b21 0x2dae104820316d5 0x3352313c5b50c4e 0x4c2ea83c916a6) (w 0x824102800f0012 0x230c3668c1696a7 0x184424c8209040e 0x97c10488c3159a)) (q (w 0xf5c4a842078d06 0x1fdc34788db0986 0xeea366c5e713ce 0xf8c45587f300ce) (w 0x1ef452a83af03ea 0x2400985830d9a 0x11b41028203001e 0x279c3d687a10ef2))) (q (q (w 0x142c46d43bb8bce 0x240098917044a 0x130c1048205001e 0x132c1d788d111be) (w 0xf421ddc3d70776 0x3c0238b8b0bda 0xb2c6554047840a 0x2a140fa87f31156)) (q (w 0x4c02387bd14aa 0x814101800f0012 0xeec46684c307ae 0x80c12d8626808f) (w 0x245c46f425b8412 0x24009804712b2 0x232c46d4047801e 0x3c0048013122e)))) (q (q (q (w 0x130c3238b348777 0x53c52a88d11086 0x3bda285cefd008e 0xa43c58b35100e) (w 0x3c00980090bd6 0x53c421850b12b2 0x3c0048013008e 0x3bda023cefd0ae6)) (q (w 0x1ed42bd84fb1b32 0x17ac236868f1002 0x11c3db878b1dfa 0x142e00780130012) (w 0x4c0048efd01ae 0x2b542dc40d7801e 0x2bec2f6c61f0752 0x18a4468868b16a6))) (q (q (w 0x28344718bf90c56 0x141446f88690666 0x1ed419a857b09f6 0x20043ff89fb0ef6) (w 0x80c06b868f0fee 0x11c3db846d0412 0x17ac00780130012 0x18a457d88d081af)) (q (w 0x28344718bf90c56 0x1c543a582bc8c4f 0x21a419986268c8f 0x2cac28288df0752) (w 0x1fdc4fd80470f6e 0x13ec3ff83350ef6 0x1a3c40087b50af6 0x2400980d70f0e)))))) (q (q (q (q (q (w 0x189e23685eb001e 0x31e2366c0d90579 0x2ba417e88af0656 0x189c3c584990a16) (w 0x20043da857b09f6 0x17ac06b868f1a6e 0x1edc77e846d07ae 0x3c0098009008e)) (q (w 0x96e585825a81af 0x142e00780090026 0x1bb4313cac11155 0x23423f9c6850a16) (w 0xe8a3f4ca550fd2 0x2dac2db88d1040e 0x80c00485d70bc2 0x31ba103c3d70412))) (q (q (w 0x2d52455c6ed0666 0x4c02387b701ae 0x2562023c00f0012 0xd4c58e40d785fe) (w 0x12c1dd888b11b6 0x97c41988c50a7a 0xeee1a08ca684bf 0x1edc4c88d7711b5)) (q (w 0x237c12f88e30a76 0x11c00780090026 0x246bb87b684bf 0x14ec46f800f0026) (w 0x37b45794833808e 0x230441988e311be 0x6c72a483384be 0x2c6c5d5849309ea)))) (q (q (q (w 0x30e43e188d5116e 0x11c21a87f9146e 0x1dec1f28b2b008a 0x20cc4ac868f1002) (w 0x4c3c383850bce 0x97c460800f0012 0xbfc52a48c388da 0x140c3c1876b077a)) (q (w 0x10d41f280451186 0x28dc3bd8c391656 0xa434787f91002 0x179c1c2883312b2) (w 0x3c00480130f0e 0x3bf423688d5116e 0x10d612f88c1008e 0x189a419c3351c4d))) (q (q (w 0x2d4a313c6ed0d0a 0x1a2c2f6c5d50bda 0x389c314862b11a2 0x20043ff877b066a) (w 0x189c4ac85eb0d1e 0x1edc50688e30a7e 0x21a446f83330002 0x13ec27385030a0a)) (q (w 0x80c00780090026 0x11b445b8209040a 0x167c12f88c1008e 0x80c2f64627886a) (w 0x152a102c209040a 0x1ef452a862b03d6 0x1c6431487a9040a 0x11b446a88b71c4e))))) (q (q (q (q (w 0x1edc21a859f008e 0x237c00780130012 0xc52a8bb6840b 0x11424981790036) (w 0xe041ee84ab0966 0x354c01488b7040a 0x1fe451b846d0c4e 0x1ffc19a88010ef6)) (q (w 0x97c46085eb0d1e 0x14fc2a088e2840b 0x238c2b3888a8a83 0x81229bc5350a6e) (w 0x1edc46f85370a82 0x97c46085eb0052 0x11c00780130012 0x194461b8e26840b))) (q (q (w 0x295429f862b02f2 0x1a2c34487bd11c6 0x22dc46f8537040a 0x354c21a859f008e) (w 0xa43db846d0c4e 0x28dc00780130012 0x1a3c3ff83350ff2 0x256412f88c10bd6)) (q (w 0x81600780090026 0x1fcc462800104b5 0x3c0048013040a 0x81621a825f1182) (w 0x4285838d12b1 0x230400780090026 0x20c21c6c43504be 0x2bec3de8a5505f6)))) (q (q (q (w 0x237c29b8e270c52 0xf8c1c083a90872 0x1ffc3bd833507ca 0x25642f5868f1002) (w 0x11c77e846d116e 0x10d42cf825f1182 0x241c687b7040a 0x5a023c00f0026)) (q (w 0x306445587751bde 0x23041eb837f0746 0x81c3f4820504be 0xe343db8435008e) (w 0x5e00780130012 0x80c00b8b0b0b6d 0x2421a80470412 0x11c12d800f0026))) (q (q (w 0x3c0048013086a 0x11e17f87ba802f 0x1702102ccaf0771 0x16b2103c5c319ea) (w 0x826009800f0012 0x256410482ff1df9 0x22f400780130012 0x45c46f4209802e)) (q (w 0x1e1400b88bd0412 0x232400780090026 0x109c20d80e6802f 0x147462842098746) (w 0x2400b8b7684b7 0x1fc2004c00f0026 0x58c551400f8e7a 0x9c46a58a6a802f)))))))) (q (q (q (q (q (q (q (w 0x194414c865d060a 0x18ac0a88a29170a 0x97e4fd87cd0bd6 0x130c55e83470f75) (w 0x1ffc19a825e8533 0x1a3c28184fd0fee 0x1e0427d84b90f16 0x241bd837706da)) (q (w 0x54212fc46d0bbe 0x97c2bd87ad05e2 0xb7212fc5df08da 0x5c729825f16b6) (w 0x25643de8347112a 0x137c342868b0f76 0x1024202837b06f2 0x14c414c800907fe))) (q (q (w 0x241bc829909b6 0x40408586fe802f 0x42e3b283bc8203 0x17442e582af0c89) (w 0xbfc536880884bf 0x101400b87bf0f76 0xa66004840907fe 0x1e32182c5df0d1d)) (q (w 0x1eec06b82990dda 0x81a00bc0170f7e 0xa663c180d78ed6 0xe363428d3f0f19) (w 0x1e321d1c5311151 0x2b8c64f441b865a 0x2562213c5d70bca 0x63e3c6838d031e)))) (q (q (q (w 0x1e1c3c486cf0581 0x2f8415385f70f16 0xbfc3e18db90f0a 0x175c34787bb0ff2) (w 0x18a4319868b0b96 0x1b2432e869f0f7a 0xdb41be86c7150e 0x309c32a837706f2)) (q (w 0x394c1c68959002e 0x10241ff8405031e 0x27fc12040178012 0x1fd433586710a56) (w 0x1e144548be117d6 0x22543dd82ff1b72 0xddc00b85310a86 0x1e3420d838d12b2))) (q (q (w 0xffc202818f1ca6 0x1ef200bc0090812 0xe344ac868b060a 0x63e00b88111536) (w 0x175c2ef825f0f79 0x24202837906fa 0x256435e818f0d1e 0x5c4088a9b071a)) (q (w 0x3e1c68959001e 0x3c3d586eb0f19 0x1cf43f887850012 0x5c6f68808802f) (w 0x241ff8409080a 0x892007c00f0f56 0xdec55940179422 0x24c243418f8012))))) (q (q (q (q (w 0x39ba160c3ef07ea 0x256448b852d0252 0xde41bb82c10bfe 0x102416e800f1966) (w 0x1e1400483ff080a 0x1cf44ac4305831e 0x4e404a83f50bfe 0xddc25e83050a3a)) (q (w 0xb6c16e837b06f2 0xffc202818f0f0a 0x3b20c7c0090812 0xa42eb83f5012a) (w 0x3c659837906ee 0xffc202840905ba 0x63c3c587850012 0xb0670b82c0831f))) (q (q (w 0x1e140c788090bfe 0x102416e837906ee 0x63e00483ff080a 0x17fc1bc83770581) (w 0xffc202840905ba 0x2f4407642c18012 0x245c21380210f16 0x1e041be82c112b2)) (q (w 0x3c659837b06ee 0x241ff84050812 0x354a076c18f0fe2 0x3b43c2418f83e2) (w 0x327c153878481db 0x10242f085e70f7a 0x241ff840506ee 0x7dc75d42c181da)))) (q (q (q (w 0x32cc000878c85bb 0x10241ff8405001e 0x247c72943058012 0x27cc2c387aa86db) (w 0x32cc3c6886b0f7a 0x10241ff8405001e 0x1e341b680ed0012 0xffc20283770812)) (q (w 0xc143c5800906f6 0x245c3c640ed8f0a 0xffc202800f1966 0x3b44ac80090812) (w 0x3b62a98e00801f 0x1b2a182c54d1c01 0xdb624784ab15d6 0x12f21bec6e10eb9))) (q (q (w 0x114658438d825a 0x11b45958c1914ce 0x10261c2850309fa 0x106e08d812b0f6d) (w 0x1eda213c9fb150d 0x1eda21ac08300ee 0x26a221cc07d0112 0x16bc25e450b80f6)) (q (w 0x285434a451d953e 0x14de2ff87130cde 0x295c25d86af1399 0x14dc34b86990cde) (w 0x1a5460f89cc8a6f 0x86c29b82e5142a 0x1e45564537843a 0x247429b89868a83)))))) (q (q (q (q (q (w 0x37229bc9011396 0x6f22a5c0e70896 0xa0c11345ad8abe 0x90c34a836b1816) (w 0x16be57386f10bf6 0x2aec0c387610305 0x4b401681888ba3 0xb6c2d745d18ba2)) (q (w 0x9741418bd28b5f 0x624096822704b2 0x335a2f6c5fb0486 0x6940308975080e) (w 0x7b409487ab1a82 0xc5441d81891d0a 0x1324165835f06ba 0x50445389a5049e))) (q (q (w 0x17c74287aa86bf 0x19c452f87fb06be 0x1a6434b83110cd6 0x61c43589bb0bda) (w 0x272c48085af05b6 0x11bc0ac8d2a86bf 0x24dc52f8deb03da 0x1a5c188883b12ea)) (q (w 0xd7c122808f012a 0x269443589bb114e 0x17444e589010b5e 0x11745a542459202) (w 0xa0c504435f8a72 0xa0e5dc82cb06d2 0x28240638b9507a9 0xb4019821701ba)))) (q (q (q (w 0x914515402d8596 0x136a10bc9870a6e 0x87448042459b36 0x2ac4534446f923a) (w 0x218c180846e8a6f 0x85c29b821708df 0xec68381828a6f 0x261c29b8499097a)) (q (w 0x113c22984da8a6f 0x85c29b846e8a73 0x24dc6e98f3488df 0x14de01d84990e26) (w 0x14dc2d7cd071dd1 0x47477545378076 0x137c1e787ab199e 0xec24c88e30d16))) (q (q (w 0x165c64445378a6e 0x82c29b89bb0eb2 0x11bc480837f1362 0xec2d78987042e) (w 0x2f8448e446f842e 0x24dc17f82fd10c6 0x11be10b898708de 0x85a29bc49d19b9)) (q (w 0x173c0b845af9dce 0x207c10e8183141e 0x24dc17e891d0be6 0x11bc10b89870ba2) (w 0x85e48085af10c6 0xe32237c54d0379 0x11ec572438d8736 0x16be1ce8a8107f2))))) (q (q (q (q (w 0x173e24e81230975 0x37fa2e8cefb07e5 0x3cc1bc45ed865a 0x14bc4c345f3806e) (w 0x14bc4d1462792f2 0x7044e645878b0e 0x189e3138587134a 0x23fa34bc5fb11fd)) (q (w 0x61c0c1811d1e2a 0x204c41046af8382 0x18ac3ea87d31602 0x25cc4d783af1c82) (w 0xd1c47f8e171c46 0x5040b088a50176 0x265434186af1372 0x14bc5018a6d0d2a))) (q (q (w 0x1e3425285730c4e 0x5860e0812d023a 0x6241f586970e25 0x302c3378161097a) (w 0x280c5738695126a 0x14b20b0c5730382 0x211a1f5c3fd080e 0x314c67546278e5a)) (q (w 0x32b41df800a8d2f 0x1fc457c82628d5f 0x39ac3458ec90866 0x23943af859b0ada) (w 0x398a219c5d71276 0x15b62768447083a 0x19142e48e7b1571 0x114c34186d104be)))) (q (q (q (w 0x22604482248b93 0x1fc2368c07d11c9 0xfe2375c16502be 0x2eec5ab473d883a) (w 0x246a3acc08b08ee 0x1a745c2475d9aee 0x1db43b587191986 0x2f6421f82988ebf)) (q (w 0x35e06b87408533 0x246c484811711c9 0x21ac4f98912822f 0x239408b8f11123a) (w 0x45c3ae890c822f 0x5a40b388a8822f 0x1409c476198fe 0x1cc63988cc28ecb))) (q (q (w 0x246c3ae81c1113d 0x398a08bc117121e 0x9b46ba475d933a 0x2bba317c61b0c5e) (w 0x109401747818596 0xbe10f85b50b6e 0x23923c2c1171231 0x2364489478792be)) (q (w 0x8923c4c3a90786 0x258472e47a98882 0x14c429d8b708f57 0x1efe0f4886c8f7b) (w 0x3da3f4c75f040d 0x17ac48440f781f2 0x1c403586fa81f3 0x223c46b8bb88df7))))))) (q (q (q (q (q (q (w 0x7d40f581f1104a 0x2086757888e8fe7 0x20c60fa81ed108e 0x243c21988251d3e) (w 0x15b422d847508ee 0x2b7a41dc44515be 0x34ec41248698032 0x49422d8d5303da)) (q (w 0x25543458c069117 0x21b2215c5d70856 0x116c6a981e91116 0x243c41d842b09f6) (w 0x223c375844910d2 0x15b422284db02c6 0x10ae4818d0d15be 0x58c0ee80db030d))) (q (q (w 0x7a40f9888f104a 0x15b427d845b1aa6 0x145c43684ef15be 0x27a4487841d1cc6) (w 0x10cc56f40db8856 0x107424180db0867 0x36e5c7842b13d2 0x1baa215c5f10449)) (q (w 0x27bc4f244ef9d2a 0x1e1406d891a8adb 0x1124222856c81b7 0x20ee34285708adb) (w 0x2082434cb970449 0x243a410c5310a86 0xe2c2bd890b0c26 0x246456f84150822)))) (q (q (q (w 0x10461bf891b022e 0xe3c309846d121d 0x45c48c8adf1216 0x3b7220ac37f1236) (w 0x116c20a8b1f0f12 0x1d9c13688e50cb6 0x94208871714d6 0x241c36785a306fe)) (q (w 0x241415486330c62 0x1974364810f122a 0x2b7c1a386c70d3a 0x1f343fc87c31236) (w 0xcd440087b50fee 0x45c48c868f0ffe 0x10cc48c426d8b3e 0x15947314411822e))) (q (q (w 0x8c1c844158abe 0x58c20a8be88723 0x7a40f8888f108e 0x243c24385051aa6) (w 0x30141ad88d70dde 0x100435186b90d66 0x246456f88af080e 0xd6e06d845b022e)) (q (w 0x389c219c9071239 0x21b419a8ce3090f 0x140c27e85050ffe 0x243c4188d530d1e) (w 0x11dc23a84a3104a 0x1abc21884470892 0x104445789051cc6 0x21c4485845b0b3e))))) (q (q (q (q (w 0x45c48c8adf01b6 0x1ae474788d68c27 0x11f4339890f104a 0xd6c309804308f6) (w 0x21c4485845b0822 0x45c48c8adf01b6 0xcd40f2848686b7 0x13f428287ff10da)) (q (w 0x20c46a9868f0a06 0x11d42518825121e 0x10c4223844908ee 0x22bc4828e630d5e) (w 0x242c22d859f0822 0x246456f80db10e2 0x128c4834449822e 0xcd45fc84878c52))) (q (q (w 0x1a3c3fb87ff13f6 0x2bc448e888f0a86 0x104443688d703ca 0x128e08b891915be) (w 0x159c0b18a450865 0xcd444788470ca2 0x354c3ff81e903e2 0x24642088adf0d1e)) (q (w 0x242c2518505022e 0x246456f849f10e2 0x1bbc0744433822e 0x107c2248433121e) (w 0x116c06d835b0c2e 0x36e08b891915be 0x1bbc074829f0eb9 0xd6e08b891915be)))) (q (q (q (w 0x10ce344816f04a5 0x240c08182ff0c4d 0x11264578a09111e 0x112412c88810ab5) (w 0x15ea224c1171232 0x235c33a87bd0a0a 0x31a435d86b3140a 0x36ac46b83668ab7)) (q (w 0x11cc412872d108e 0xfdc1bf84490ab6 0x36c1eb88af07de 0x20043da87f9146e) (w 0x243c34787ff066a 0x21c4208890b06b6 0x45c48c8adf090e 0x2b7c4578433123a))) (q (q (w 0x389a1b3c1171232 0x10544188bd9187a 0x24142398103111e 0x2b7c243859f0822) (w 0x3272224c1171232 0x16cc2da816702d2 0x19ac339867509c6 0x282476b455b8d72)) (q (w 0x156c30b86210ca6 0x2b7c45784150196 0x246434787ff066a 0x313c48140cb822e) (w 0x27ec065888f0ab7 0x112441284870fee 0x10c41b386e3123a 0x20043da87ff066a)))))) (q (q (q (q (q (w 0xd6c48784110d1e 0x246456f88711216 0x398c35780db022e 0x45c48c8adf115e) (w 0x8a404984c88197 0xc8431585c30162 0x3ac10c891d0666 0x1b8c01986b91226)) (q (w 0x19cc2ca859b0b76 0x10c1ca829f085e 0x1a3c3fb87cd0c3e 0xce08b89190822) (w 0x223c058c5431a09 0x1b8c48e8aed018e 0xccc08b89190822 0x3ae4578c050586))) (q (q (w 0xd9e16180c715d9 0x150c48e88231551 0x223c0f48b3f0a62 0x235c28280eb06ce) (w 0x1ed44578333180a 0x1044485868f1002 0x45c48c8adf10e2 0x346c0d081fe81d7)) (q (w 0x223c20a8af1154e 0x121c32982b90ab6 0x1ae448e86170c42 0x27ec45780eb141a) (w 0x1a3c3ff83350fee 0x2b7c24f84070822 0x3ae35181171232 0x20942398e8f0945)))) (q (q (q (w 0x243c01980cb01d6 0x2b7c438890b06b6 0x36c20881171232 0x32e0b181868067) (w 0x2094075c88f0122 0x63c0f981e9108e 0x2b7c27d84111aa6 0x2464019851710da)) (q (w 0x3ac42341a1822e 0x21b456f81f103d2 0x45c48c80330a2e 0x2cf41c884aa81d7) (w 0xf0c2cd825e83ff 0x121c10389130d16 0x130c0e78567142e 0xf5c08b891915be))) (q (q (w 0x1c643b684070822 0xd6e482891509ca 0x756371868903a9 0x3ac331835b167d) (w 0x1f343da882503fe 0x119c2398461146e 0x223c3fc87f71002 0x2474058868f0342)) (q (w 0x13b4436890b03aa 0x139435185170a26 0xf5c56f88af122a 0xcc27d859f0822) (w 0x244a075c1171232 0x166c3e689fb0fd2 0x1a3c02187f70b2a 0x245448284a50a56))))) (q (q (q (q (w 0x15cc20883d70986 0x45c48c8adf090e 0xfba021c46108ce 0x6865a783990d5e) (w 0x7cc4238afd1049 0x10c1ca8d53031e 0x13ec20881ab0a56 0x2b7c0d0890b0ae6)) (q (w 0x10e08b8919115e 0xfdc0c7c0930449 0x1abc2188449104a 0x10c43685291cc6) (w 0x1ffc19a88010f6a 0x684208890b0d1e 0x45c48c88af15be 0x7fe0f48d508087))) (q (q (w 0x14c4569852910da 0x1a842b381d5111e 0x6844858043123a 0x246456f88af01d6) (w 0xcc06d8411022e 0x10e00c8b8e8067 0x2b7c01980db921e 0x2392019c1171232)) (q (w 0x10ca019c0330bfa 0x7ac2c140eb8dc6 0x13472341a18a86 0xd6e2aa86fc809b) (w 0x133c1f884250845 0xe460458aa086cf 0x2b7c25088af030e 0xdea211c1171232)))) (q (q (q (w 0x2a423e8ce70a16 0x1f343c484db082a 0x159c48e868f0fee 0x7d4436888f104a) (w 0x108c42381f103d6 0xcc4888411115e 0x45c48c8adf0942 0x4f46128c628847)) (q (w 0x11f40e58f21032e 0x2ca09ec0a90a52 0x3c73180870146 0x235c4478169027a) (w 0x211c0f881eb10da 0x128433a8033115e 0x20c44128499093e 0x2b7c21184d309a2))) (q (q (w 0x2942043c1171232 0x1fe4305837f146e 0x1a3c43688d70eb2 0x223c67381e91cc6) (w 0x209404381630dd6 0x108c26984d11062 0x242c24f848d0822 0x45c48c8adf0932)) (q (w 0xfc45d783a6810f 0x3a7c14540a388ee 0x246433a80330822 0x1bac12240b3822e) (w 0x11cc0598125074e 0x398c35780a3104a 0x21c24c849f0066 0x246456f84a10722))))))))) (q (q (q (q (q (q (q (q (w 0x28e19988af022e 0x107c0928cf707e1 0x14a435c8c1b084a 0x19d401983330146) (w 0x246456f84a10722 0x61a051c8af022e 0x39c41f840b38dd6 0x61c2698d5308b6)) (q (w 0xe4404384110166 0x21b428288af0942 0x2b7c24c890b0146 0x24645c781171232) (w 0x45c4a44087822e 0x2b7c04380da8147 0x2b7a043c1171232 0x10e08b89190086))) (q (q (w 0x2ff2059cc3d0531 0x20940b184150a72 0x1ed41368b19111e 0x1a3c3fb880113f6) (w 0x208401989110822 0x21c7318c57123a 0x10c48788af0d5e 0x36e08b891915be)) (q (w 0x4f60b1841509b5 0x240c05180db108d 0x10c3f9890e8147 0x136206dc0a3115e) (w 0xe9c3458b5708aa 0x2d441f88ce10c06 0x1cb443684771d52 0x223c0f681e9104a)))) (q (q (q (w 0x28c06d8847027a 0x2b7c4578e630d5e 0xcc1eb81171232 0x28e021890f010e) (w 0x21b446b85170d6d 0x10c48781e901b7 0x36a0e5c88f0d46 0x271c48540db8d46)) (q (w 0x208448e42458d46 0x2aa448e428b99fe 0xa2c1e187890533 0x45c48c8adf0a62) (w 0x10c48780331222 0x1e2448e428b880e 0x246456f8567027a 0x4f60198911022e))) (q (q (w 0x4f406d81cb1aa1 0x1a3c3fb87cd0516 0xcc05182450822 0x45c48c8043121e) (w 0x28e08b8919171e 0x13ec29487bf0afd 0x14c419886230d76 0x2d04554888f13b2)) (q (w 0x247431486890ace 0x1f343da87891416 0x244c34787f71002 0x104445783a90786) (w 0x2b7c1fe80331222 0x45c48c8043121e 0x14c42a1829881b7 0x4f608b891915be))))) (q (q (q (q (w 0x211c41281eb1631 0xfc430180950126 0x31bc35d841f07de 0x7fc43688d70a52) (w 0x1ed406d83fd027a 0xcc208868f1002 0x2b7c0518b4f1216 0x45c48c8043121e)) (q (w 0x141446b86ba827b 0x299c2bd861709f6 0x241c3f484610a7e 0x223c2b3891d11b2) (w 0x24144898597027a 0x103c1eb84c3122a 0x1ed43fb89fb0f9a 0x1a3c3ff83351002))) (q (q (w 0x242c01989110822 0x243c56f80a3169e 0x4f608b89190086 0x4f45228163171d) (w 0x45c48c8adf010e 0x188c4ec8d848397 0x21b429486bb0c2e 0x223c2b781ff03ae)) (q (w 0x1a2c26c85310396 0x1a3c3ff8335027a 0xff40438411115e 0x2b7c5a7890b0802) (w 0x45c48c8043121e 0x240a043c0a301b6 0x1a3c3fb89fb04da 0xcc48884110147)))) (q (q (q (w 0x24742a181171232 0x10c48780870dc6 0x2b7c0b187868067 0xcc44781171232) (w 0xce08b8919171e 0x28a021c3fd1299 0xe0459d40878a86 0x1b0c21d83dc8147)) (q (w 0xef206dc53f08ba 0x4f61ee83e5008a 0x72e29f845d0af5 0x93a0ffc2890169) (w 0xcc48d4245909a 0x166c2f88e6a84db 0xa2e06d860c8513 0x3c4c714891d003a))) (q (q (w 0x106448d865f0cc6 0x20345d58e771832 0x28dc3e189fb0ef6 0x1a3c3fc87f71002) (w 0x24242f588af122a 0x7658f89110f0a 0x1e1414ccadf1235 0x1e1470e8298877b)) (q (w 0xd1c67e43ef80fa 0x1056322848a8823 0x29aa211cb8f0f09 0x18bc50e87dd0776) (w 0x373a217c62b0b2e 0x3a8c3f84433879e 0x11260968c088877 0x1baa21dc4990876)))))) (q (q (q (q (q (w 0x10ee368843b0112 0x13ba230c08f0449 0xfbc3f844878876 0x2e8c0c288e5025a) (w 0xde20c2c4870876 0x20ec704874901de 0x121e02183a48877 0x1d920c2c1850845)) (q (w 0x3a9427c4423801a 0x10bc71344a38972 0x2414483846d0caa 0x10be6138913122a) (w 0xb0c6128b951649 0x133e35386908587 0x1b5c6e582b315b9 0x10ec53e44d18d42))) (q (q (w 0x3b2221dc4991b3a 0x348a277c59b0be2 0xf9e58b84df07ce 0x142e612834b10b9) (w 0x1221c7c01f071d 0x279c26584c50cc6 0x12c49e40498f9a 0x127c583453992b6)) (q (w 0x47c098800e8ab7 0x214400088528263 0xe7e1cf85b28b77 0x264a2e1cd2711f9) (w 0x1012301c9830002 0x1d0a309c11d025a 0x4b44ac46278246 0x1bbc12a4645823a)))) (q (q (q (w 0x188c43d4255865a 0x6fc581878a8ca7 0x3a368c12713aa 0xbbc11082e905aa) (w 0x1bf600489d88dd7 0x1bd408084931ced 0x1ac038872f0e66 0x7860cb81e08203)) (q (w 0x18fa324c51b0c91 0x153c1be463f8dd2 0x153e10185f286fb 0x193a2f9c12f0c4d) (w 0xb6c010462784ba 0x15a654185688c9f 0xc9231dc0090c75 0xd2c0ce43258406))) (q (q (w 0xc1624f8304833b 0x24fa2b6c5630ad9 0x181c30e45218a42 0x80e10182828c0f) (w 0x28ba141c68b0ec1 0xeac1af461d8c6a 0x1bd647c88ea86bf 0xd9a2d7c08d0b5d)) (q (w 0x79c04e43678cea 0x79e47c8550813b 0xaa2232c5e708c9 0x2a4c01442a9990a) (w 0xca413180ac8aa3 0x15472d40ad9112 0x29641258251015a 0x210c2a88889043a))))) (q (q (q (q (w 0x2b611280290bae 0xb9c5e580f3008d 0x98c4e9404785de 0x94402a80470652) (w 0x175c4448a590496 0x24112821d05fe 0x250c01440478052 0x1c1c056804705fe)) (q (w 0x2574326893a808f 0x3a1404c8a7f06f2 0x2404a8b6504f2 0x2b64a382250bae) (w 0x3ce07c82fd0265 0x2e4c12582350efd 0x87444483f314b2 0x8942eb800901e6))) (q (q (w 0x11d420a40f3815a 0x13246e289d304c2 0xfbc205806105fa 0x3a1409f800f065e) (w 0x2d9471a85af020a 0x2405680f3012a 0x42528225008e 0x246a023c0290bae)) (q (w 0x25ca056c861021a 0x2c00740f38bd6 0xa9c10e8b2684c3 0x1a1422043298b36) (w 0xde62a18410865f 0x3b021f7c00112f5 0x4ac6d1440b88c6 0x166c2f78a408823)))) (q (q (q (w 0x12c4be44158d16 0xacc32044638002 0x5a41e581e308b2 0x2460488dc68797) (w 0x265222cc8e911fd 0x5da264c985008e 0x193c1d78861015a 0xf82056c8ff1382)) (q (w 0x14bc0c189cd01fa 0x26bc4b98c13015a 0x3ad42a38464815b 0x1f8440988290326) (w 0x1f543e687d30ef6 0x21844e68e410c56 0x2b44c281610b0e 0x26bc2b9895b1382))) (q (q (w 0x17ec4dc8973075e 0x2b9c2eb85ff0bea 0x26ba056c99511fe 0x1e8471187d30dca) (w 0x27042f08d6d03ee 0x385c4b94177891e 0x26e431581770327 0x23fc297886b139a)) (q (w 0xf864c280ad132a 0x13c17c80b71b1d 0x1e0c38086fb045a 0x326c33384f507f6) (w 0x15143ad8b011ada 0x1f5c3ea85310176 0x1b94414861d1b22 0x17ec49a89af0b2e))))))) (q (q (q (q (q (q (w 0x1dcc4ad89c10d32 0x17841d78b750f82 0x161c4e6862b132a 0x64c501886b1372) (w 0x15cc1f0816110c2 0x5da027c0ad11fe 0x5844e689850c56 0x13c0a089950a5e)) (q (w 0x3aec4dc8a1112e6 0x1bec47a40ad91fe 0x164427a845b0f06 0x15145808d6d1936) (w 0x36443ea88290a62 0x1b943b987c10c3a 0x18ac4d78b750b2e 0x1a644e685d70bf6))) (q (q (w 0xebc05688610b0e 0x284475d89731372 0x23fc2b9895b1382 0x280c0278141132a) (w 0x280c536404f8ae6 0x2292027c573009e 0x7d441c40ad868e 0xc246ab84c88177)) (q (w 0x22120bbc0951e2a 0x11c4e441939a72 0x3b8c4e4422d809e 0x237c0828e8287c3) (w 0x23fc0798095129e 0xf8443089c90052 0xf440308ad081e7 0x184422780cd0566)))) (q (q (q (w 0xace4f98972819b 0x270416e43d19372 0xdb216ec8ff01e6 0x2b044428c130a0a) (w 0x27cc4e68681063e 0x28444b9846d11be 0x23fc07989c103ee 0x26e218fc22d1346)) (q (w 0x26ba16ec31f05ba 0x17842f389b91b16 0x12ba1b6ca1112e6 0x25cc21e83d903f2) (w 0x275c0a0815b12be 0x1eb451b89e7161e 0x28b429d85830f5e 0x123c4ad89c1126a))) (q (q (w 0x3cc346822d1346 0x3cc47f836d11fe 0x2a420fcc86105ba 0xe451e436d9d0a) (w 0xfe45b2895f1d0a 0x20e44b9808f07ee 0x7e422d847308da 0x8b44d182dd0bae)) (q (w 0x20e20fcc8ff10c2 0x229412781ed0596 0x2ebc1b685a700be 0x1e0441c42dd812a) (w 0x221409f81f3006e 0x2d944af8e8505ba 0x1b2a01bc0950bfe 0x17ec4dc8c1308da))))) (q (q (q (q (w 0x3cc11689a30bea 0x28b209fc97311fe 0x4fc12882030c2a 0x1de43d7808f0596) (w 0x1e5451b88a51072 0x141458481e903e6 0xdc4b9868d091e 0x23fc16d886103f2)) (q (w 0x129411689a301e6 0x17842a089b8827f 0x3aac01681f70f1a 0xb2c46f89c11afa) (w 0x36bc3cf402d91fe 0x179c49a89b9135e 0x27040fb8a2d0bc2 0x1a3411689a3091e))) (q (q (w 0x3972101c8ff01e6 0xb445282030df2 0x237c165824f04a2 0x115c0ee402d91fe) (w 0x33412f80f70b4e 0x36242cd802f0b92 0x179c4dc89af0d06 0x34c0fb86e70bc2)) (q (w 0x129426188df1382 0x25cc47f80f3045a 0x20e4047802c819b 0x25cc06688a503da) (w 0x268c07988ff006e 0xb6c43084a5045a 0xb609f888503f2 0x175c2fa831f1371)))) (q (q (q (w 0x1bdc47f80f3005a 0x166c0178328805b 0x17842f389b9135e 0x26ba017c5d712e6) (w 0x2e7408289b90bb2 0x64a01bc8df012a 0xb04321811f01fa 0x17644dc8aaf046a)) (q (w 0x93c12889af0436 0x20e404982cb020a 0x275c4f387ad16f6 0xbc01b8861029e) (w 0x35ec4e689350a76 0x8b44d184a511be 0x842eb80f3022e 0xb64e088ff005a))) (q (q (w 0xbe224867d1749 0xde0b2815f0f19 0x272447f81770311 0x24e09789a3009e) (w 0x24c2b9880711fd 0x33637a87408127 0x26546ab8f150311 0x34e0498985005a)) (q (w 0x5d2079c1e9167d 0x61a07bc4910926 0x4ac08d80371e2a 0x2614016899501a6) (w 0x3dc25640938126 0x5946d040d38966 0x24e04988fe81ef 0x12cc73b84190c19)))))) (q (q (q (q (q (w 0xc743b8411f870a 0x21b406d8e78827f 0x47c27d85050cbe 0xe1448a84b31cee) (w 0xce30b80331212 0x33420bbc71717ed 0x5246a04193878e 0x7de22e85828293)) (q (w 0x7e62598b611831 0x166c2e58cf90b65 0x80e31489070d16 0x389c362865f0145) (w 0x242c482859f0406 0x28e2368c27030a 0xe043a586cd1831 0x9c436786070e2a))) (q (q (w 0x14d43608e4b10e6 0x72c23685850af6 0x246413680f8845b 0xcd4116425f822e) (w 0x20043ff877b0f6a 0xd041a2825f0d1e 0x24244878905122a 0x240c0c2890b04da)) (q (w 0x1732116c1171232 0x1ab470c8a09047a 0x28c4e184ef0c52 0x166c2f8891b1c4e) (w 0xe1458f842f0d16 0x58c0fc837f0702 0x11b42bd8543111e 0x242c4728905115e)))) (q (q (q (w 0x1f343fc87c3146e 0x309c3ff83350ef6 0x72c11687f713f6 0x61434788010f6a) (w 0x240c383826d1212 0x3e448781171232 0x7e613681171232 0x3e608b80f91231)) (q (w 0xcc32e80db027d 0x246c08080710422 0x27ec3fc87c3146e 0x1ffc19a84090fee) (w 0x11448a89050986 0x24242368b2b1832 0x3e434788010ef6 0x2464487826d03f2))) (q (q (w 0xce0c2890b022e 0x21e08b80871231 0x239448781810039 0x21c447801d82c6) (w 0x19c0228033108e 0x2c7c59585bd1832 0x20043bd89110c02 0x61448580f90d1e)) (q (w 0x243c23681171232 0x181a019c26d1212 0xeec439834504e2 0x406483842f1452) (w 0xcc2cf85f11226 0x1f343fc87c30a06 0x1ffc19a87f713f6 0x7e448580f90d1e))))) (q (q (q (q (w 0x24640c2890311ca 0x2424487846d022e 0x16f4080403384da 0x11b408b89191206) (w 0x80c1388e4a8203 0x20043bd86170c0e 0x246434787ff066a 0xd042cf846d022e)) (q (w 0x398a0c0c903068a 0x80c2e5861f0792 0x2bc40c088730c52 0x20043bd8347111e) (w 0x166c345891b08da 0xcd42cf81011226 0x1fdc3e689fb0ffe 0x240c34787f90f86))) (q (q (w 0x7220c0c1171232 0x156c0cd8e190a9e 0xf74731832706fe 0xea41e4823504c6) (w 0x187c31485cb0b9a 0x60432a80a31c4e 0x1a2c144859b09de 0x22bc2cf81011226)) (q (w 0x246c27e8503120a 0x1f343fc87c3146e 0x20043bd87f713f6 0x3e434787ff066a) (w 0x13ec485850510da 0x24640c288e503f2 0x2424487846d022e 0x1c1a019c03304da)))) (q (q (q (w 0x223c0338045003a 0x2c7c59580871832 0x1dec23680331222 0x242c07c868f1002) (w 0x243c08b8919030a 0x246414c826d1212 0x3a140b8401d822e 0x74788891c8067)) (q (w 0x39dc1d48608803b 0x1dec3fc8a371656 0x344c5d340879002 0x6448d40a394d6) (w 0x45c48c801d0e0e 0x101c267401d877a 0x1964138864681f3 0x103435741018ca2))) (q (q (w 0x226c6f580f2822f 0x60c08d87b681e7 0x226c38d8d49157a 0x7a4429882f0303) (w 0x1ed42bf81f103e6 0x6164c488790a0a 0x69a0c0c1cf0301 0x3742108483088e)) (q (w 0x1de060807701ca 0x37a060c32d1bd1 0xb3423c80c5086a 0x14441528cb3016a) (w 0x1c241b283370a3e 0xcb4377898100c6 0x1edc09388c50126 0x288a05ac11b0256)))))))) (q (q (q (q (q (q (w 0x3763d1837d0e1e 0x80420f837d1965 0x37e28d89390b26 0x46e288851f1965) (w 0x3c920cdc32d0039 0x69e49a804b0126 0x420fcc1231945 0x5da076c30501da)) (q (w 0x1a9c36b40238046 0x80e282898482ef 0x344a108c04b07dd 0x782116c9db1b1a) (w 0x78661282c91412 0x2e1211ec5631891 0x474007425f9752 0x9b60b2843284c7))) (q (q (w 0x3a138c07f1a8d 0xa26138815d82ba 0xa664ca802d1309 0x8ea152c55d01f1) (w 0x197c19d423b8556 0xf7a155c53b15b2 0x296a160c41d083e 0x3dc00742cd8a32)) (q (w 0xb764ae8d5701ef 0x572182ca0f001d 0xbbc10d8183037e 0x6fe04a810482bb) (w 0xc7e0ef845503b5 0x69e4ca81a70531 0x1012193c09310c1 0x118c4c6402b8056)))) (q (q (q (w 0xdb655289888653 0x213a108c2111315 0x157c6dc43bd98da 0x87e10f822487b3) (w 0x26221efc04f1345 0x5a421943ef8002 0xc8c44843f98f76 0x14c429d853d126e)) (q (w 0xb5409182ec880b 0x106629989668813 0x10860ad83b10995 0x10be1b082b90cad) (w 0x10ce613820b082d 0x262221ac3390da1 0x120421c445d95ce 0x594007435786ae))) (q (q (w 0x11e6435822488c7 0x164a1f7c3ef12f1 0x31fa247c51b0b62 0x57c63f446388c6) (w 0x58c63d446388c6 0x133e60e801c8993 0x150c1a381e90675 0x62422480368677)) (q (w 0xde24c89b50252 0x360c21d8d9d090d 0xba6174801c8893 0x2b3a243c6df09a1) (w 0x44130400b8016 0x299c1ee4261802a 0x117e3f1877508be 0x2b722a0c63119f9))))) (q (q (q (q (w 0x2a2a2c6390ac6 0x13fc6bc400b8022 0x28fc2bf45338a66 0x145c29482608a8f) (w 0x144c29182608a2f 0x9822a7c8230a53 0x3c41bb455199fe 0x3c625c8d9d09f2)) (q (w 0x164223dc47b04c1 0xd6e2aa835b0ada 0x156e4b18001009d 0x156e2ad86f114dd) (w 0x385c2ad81c1009d 0x1bb419782988ab7 0x1a2407c45879422 0x144c25184ba81f3))) (q (q (w 0xcac00e45a78d46 0x113622684c08b5f 0x130634284991335 0x2f22200c4010f35) (w 0xcae19582d30696 0xde21a5c5130801 0x197c67544018c56 0x53c0f886968b63)) (q (w 0x113c56e45c98a76 0x113e344856313ca 0x3b0a2f7cbb10039 0xefc26445f5853a) (w 0x59e0b384da8993 0x181e30d888d0b49 0x18263198c810cb1 0x122308c02908b1)))) (q (q (q (w 0x96c00e4049875e 0x4d609a801c84b7 0x2ca2093c1270039 0xb5400e461d88da) (w 0x18cc63e865885ab 0x2704025897e8c83 0x23cc12a88988c87 0x95646086bd1c0e)) (q (w 0xdb412a8f13130d 0x95602588c10986 0x184402588c11e25 0xbf400e436d8052) (w 0x27f41f688ac8c9b 0x104644c841102ba 0x2f0c20c84f50a19 0x10442dd814f03e2))) (q (q (w 0x25ec21e86151a6e 0x14ec326832d0c76 0x9541b689871c0e 0x14e432184c30c22) (w 0x1fe43e180290096 0x1ed43fb89fb13ce 0xca212ac68f1002 0xcfc1ae8a87155e)) (q (w 0x27b441643298986 0x21dc456832907aa 0x22644e1843502ba 0x279c4fd87b51c0e) (w 0x14ec70187f71002 0x6fc19683ef12f6 0xbf400e84590e12 0xbfc42888c10986)))))) (q (q (q (q (w 0x17c41f9415d8002 0x2df4374856c8653 0xdb60b28ca0865b 0x7210ac2150039) (w 0xbac00e42e785ce 0x4be097801c85d7 0x72176c2ed0039 0xb6c09c42ef85de)) (q (w 0x48e091801c8273 0x72095c12b0039 0x86c00e4137826e 0xb4e169801c8437) (w 0x7210ec21d0039 0xb6c11342218442 0xb96172801c844f 0x7219cc3390039))) (q (q (w 0xcdc00e43ef8ffa 0xfce5eb801c866f 0x72208cc350039 0x308400e4435983e) (w 0x14e660a801c88b3 0x722b6c8b50039 0x323400e45f19436 0x18ee666801c8c23)) (q (w 0x72321cda70039 0x22b400e464d9b82 0x195e500801c8c9f 0x72240c4810039) (w 0x376400e468394ae 0x1b06403801c8d2f 0x72366cd570039 0xc2400e46d18e36)))) (q (q (q (w 0x1b5e597801c8613 0x7237ac2db1a85 0x3ac400e46f9903e 0x1c1e47d801c8df7) (w 0x72082c1050039 0xa9c00e470f9702 0x1c56581801c854f 0x7238bcef50039)) (q (w 0x29d400e47098e12 0x1cb63b7801c8e37 0x72397cbb30039 0x15a400e44bf897e) (w 0x1b5636a801c8ad3 0x720d8c1b10039 0xb6c16f47338fea 0xa3616d828c85bf))) (q (q (w 0x72192c3250039 0x92400e427b84f6 0x1d0616d8ab68493 0x722e7c5cf0039) (w 0x17b400e45d18ba2 0x14de29b801c8bdb 0x9123a1ca730039 0x17cc00e424585b6)) (w 0x4c6098801c8be7 0x7216dc2db0845 0x24400e44238dd6 0x24e049801c8123)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1769950938648330244),(4,163),(5,981900731069595794),(7,9798992004),(8,119860593524871),(10,119860593524883),(11,17181909193),(12,139103322169497),(14,1474612),(16,6235476935654773530676),(17,2150158272584468679683760567369749),(19,124521868339641412000743429),(20,66527433515093),(21,7637681711578803675270),(22,16912146517),(23,959366236701008005),(25,7895918116411586707590),(27,1135025317892825241),(30,125352446558233),(33,1144037465621373086),(35,123703179010133),(36,1022627332334852472087108984886),(37,139102516093015),(38,32039153918684608174850087),(39,16913473761),(45,113260906021007),(46,963883583378350223),(49,1153060607593250978),(59,554657590384801166672232849543),(64,13490004103),(67,62644859323837021561507459522722603028),(68,10268778629),(72,959377231817351220),(73,16912687156),(76,69823878752916079658573959),(77,126034243265919892595023877),(78,386578382959305066761281567924922548912145),(79,1148522919883980959),(80,67),(81,519972560624343499849060016147181626384428),(86,1134993976039301175),(88,38387859353258007743160349),(89,267919558568473523121783448369511009861862884087709728),(90,8301998703005626703958),(92,9335065929424181543044),(93,1134986277444395033),(94,389300641935232441916208542080267184160785),(95,15089787958355189424134),(96,139104932577461),(97,4442283510990026319052137879928964),(100,62568921720526025079791752),(101,118208171548808),(102,56826646987982164859416668932908695556),(104,139104932864215),(105,841831266642862133021270769670),(107,3991983132392807325053002493891056829720805420),(109,7748692595648605558154338106941508),(110,77380661434348274198413513),(111,77380661434348274198421590),(112,4422080338314117699579800034803847),(116,1153060607929049303),(117,9408979014206107541666),(118,9076811512392852275335),(120,5071152112789361026919937648795782),(121,871586562342371328102475931677),(123,968384431072100484),(124,9445881510103007060183),(127,17614157431096058850378155918396276740),(128,911157118285257446600089124880),(129,1585336894332592145),(130,8449514102203681407028),(133,14352026303792258015238),(135,1720444882952609847),(136,70126147164364328548991125),(138,250093207855174734044971270217),(139,8043748803320638677191),(141,9335065932723589333078),(143,56494400865979539472231711412655800324),(145,117107988783156),(147,86321931657268),(149,84122639835188),(151,117108257234996),(152,86321663098932),(153,109959283810358),(154,117108525670452),(155,117107988668468),(156,5756068780064155664437),(158,6653437518339196800118881595760708),(159,2069018730951779147328130038013958),(161,14647012062339038109700),(162,23386847557382483340182463953476018018725781586073),(164,31133418915280302805082137),(166,1117018059967373385),(168,15237582619218283315238),(171,13577650375460295147583),(174,76472380415405900360769591),(176,136904298897561),(179,999917328065093779),(182,117658348617879),(183,1148557008569884834),(186,262470492295739760873408970758),(187,9445881518899100082366),(192,7896021702501685403734),(194,1062220261448776395945690185813),(199,13490069641),(201,8560329696077853892743),(204,1616862093402497118),(205,16980090932),(206,1139513522008613011),(208,12987079838375883300889),(211,138552827879545),(212,14647106643980540108804),(216,8560320698774203703348),(219,1013430327111630998),(222,1108007568822427798),(223,8449514108801221148825),(224,139104932864213),(225,10268868741),(226,66527366406229),(227,8191345248066774179987),(229,12987079838376689000521),(234,77078356178959722744570018),(235,1148557008704086178),(240,67101913865684573723173006),(242,140204712886429),(243,7221384601927126756510013545693188),(251,12986944728737727979552),(252,1135024216233648262),(253,9445872513899271127228),(254,4685936921015491215398),(255,918838238302544004),(256,140752589652175),(257,1135023660840230941),(258,2150158273188931589491075288940550),(259,7261909808262209505806627541467208),(260,64080448024510723427205252),(264,1139536064412590180),(265,1315106069726666756),(266,95119098552372),(267,139649050722388),(269,92919806599220),(270,125905424130100),(271,15369281669),(272,125905155432500),(273,15638241481),(274,168),(275,1026915284114505781),(278,63473212927221098099349964316182241324),(279,7261830583424462606339795862274054),(280,17614339990118186069326309215617474566),(284,105014636109975),(285,126456656355462),(286,9408956492909435781240),(288,76473782489603825087250604),(290,70126110014145709307101237),(292,5030607094576212267981453449560116),(297,9445881522749001294014),(298,76473081031380084468555831),(299,1806001728584532012),(301,1013428127953821748),(303,115465624213968196417077318),(304,14631420108),(305,959350843269759108),(306,89620802142363),(307,881516070503235683983752314957),(308,102266259734690),(310,1040449725516685447),(312,110511590154375),(314,1657381842846064677),(315,13577272056596035665965),(316,126459139006569),(317,76472970819349934492688436),(319,206716307038281),(321,8523395679379462021252),(324,905310946544771204),(325,285876298435555995379905212253715866271834723064004612),(326,1139494275453984792),(332,16913187028),(334,1657381842846081063),(335,77380587552798586611278025),(337,1585320401322582033),(338,9445881518899636953303),(339,1040457421158686772),(340,63477857651016838702289960075111202847),(341,38386973855493774584840214),(342,9445872497405590012092),(345,9298059802900989485143),(352,77380587476226396823011478),(353,66497450955877259135819916),(358,1013427027905683604),(361,12550823988),(362,12013690932),(364,9335169517714511872120),(365,702645114753835061),(366,118210990350489),(367,139103724306485),(370,103914923008052),(371,103366039732276),(372,103366039601204),(373,97867541938228),(374,846774597487591476),(375,103365100077108),(379,6862963503626974257287),(386,84122572832900),(387,96768164659336),(388,959376683135295540),(391,138003139313814),(392,16712007895),(393,1022660578643478133876143570994),(398,15089819494548301324294),(399,932349587141902486),(401,1148555360644874399),(402,9445872497402972512308),(403,16912916504),(404,69823915646403678597193897),(405,1126002723327828125),(406,140202833797327),(407,136903627710633),(410,3481969),(411,1153060604707446836),(412,139100905775156),(413,38387896215218206508572701),(414,139104933036257),(417,1720444882952609823),(420,1035911485299957815),(421,1153060608130375893),(426,77380661434359820144066734),(427,626467786025512723187466707030),(428,139650795937950),(429,9445881522747927699671),(431,3579060206902842753046),(435,5192923323600253524790751226568840),(438,8523364153085175996551),(442,963878632757076101),(443,887298196832829572),(444,38387453493353840409575455),(445,950348591616016516),(446,140204712927451),(454,959382182840967301),(455,11953868503918762827785),(456,7785431311701242953865),(463,71335183677961896652873934),(465,74356870735914802328141919),(466,1026932878649892996),(467,1026937276964839556),(475,1044962118283944007),(476,12027664488512367419398),(477,1720444884026351671),(478,109961363914805),(480,9408884439714182586569),(485,5152301558848911588035202345189511),(486,609136323133350497794323972231),(488,9298194951023595626583),(489,1035941177416278150),(490,104466222489745),(492,67405547471320955692974104),(495,16913473632),(496,16913465369),(499,74357535124984168784773257),(501,1135030266232430748),(502,92919001432199),(503,1148557008569647156),(505,124807187562548),(508,69823399128539872667664438),(509,15053020595190753755202),(511,923326993851793540),(512,38387195238936808475852831),(513,109959283540021),(514,9224493486494681063478),(516,959370086870974611),(517,12986944723789791436832),(518,119860593524899),(520,968361341596360756),(521,1585320401457225760),(522,1040457422434017446),(523,59152755433121046056936128967443071012),(524,1540284404982276118),(525,7896021699202881994838),(528,12617996332615961337863),(529,1031427678694064180),(531,1860056472005361726),(533,15638257893),(534,936859236700815495),(535,13577659425540906254416),(537,34897321348528111394905332454234348476499594002478),(538,9445872512250003554356),(539,13208337187768711651407),(540,7895967656007152246870),(541,9187478468785342161058),(542,1860056470931497033),(543,886471457437845056170932953120),(544,136905708085417),(545,129661352860747545828704270),(548,345768261637986337654366577307038319394974),(550,2854842514969544029909340807686408023141564549),(551,9445881522746920943823),(556,1032498816114906718314271637556),(558,1121523864926158934),(559,15348177515266009800772),(560,10268844169),(561,8523395679379461972100),(562,555404300916011506268322922775512043036738),(564,12986944723789791100945),(565,13577299093589848596497),(567,1108009218089869462),(568,140204712411293),(572,2040039),(573,1013429776953229513),(575,76472860107361394691244233),(576,1031417233669251124),(579,77078356174465468966076578),(580,123159329702032),(581,1071984270166769830),(583,9445872501804441968840),(593,41542878107970445532528149560772698246),(607,139102516387892),(608,9187491976835310936265),(612,968387732828315801),(615,7221379674950059629081201264328756),(616,77380661434359819607441570),(621,122060220711062),(624,1013428127551529110),(629,1531276106215890964),(631,1139537714687090857),(632,628947897159989211547749826710),(634,1603336998251765833),(635,1031441426146336915),(640,140754200477925),(644,126451958202421),(645,53500944979185885357678734),(646,262471399174598936929398964252),(651,139103053660317),(654,8597142120531425009812),(656,139103321735325),(660,139103053717710),(663,17114800353),(665,3579078225696647258134),(667,117111142899764),(668,7896012694752540540980),(672,38386973864497126689980448),(674,77380661434359820211380431),(675,38387453493361539474243616),(676,9445872513899271258321),(677,932341889620869256),(679,9408979015305484943522),(680,1148536116305559750),(683,711652314142883973),(684,1148557008704381135),(685,136904298537032),(688,1657383493724545097),(691,140204712845471),(692,139104932864052),(693,9408979024645091754056),(694,1031417233333706804),(696,1108007568553976006),(707,136903426384041),(708,1040449724912705683),(710,1013430876867518665),(716,218259904036963),(718,15436906723),(723,626464763342024317485643481222),(726,1108005919286091926),(727,12684861492),(728,38387453493361539474415648),(733,1139528367697231896),(735,16980582581),(737,136352864993385),(739,108202919607636518232317959),(740,314470019017608721424500105241),(743,120960574447668),(744,633895426261216008082967248948),(745,16913473662),(749,8486529178192438960152),(758,130305819648052),(759,103366039478324),(760,140204712886324),(761,959348643239198744),(762,7464189208867978022722121358434310),(764,136904567349449),(769,1139547059529613432),(771,111234309981779505667915821),(772,115465993148849670004015151),(773,8117414155484079988869),(774,32039670540121858879045636),(775,314473646274736963223181254703),(776,12684001308),(777,7859245309593845407878),(778,12987079838376689066057),(782,13023869743731403440196),(786,130307430383788),(787,779206857906569349),(791,111234310058350045316292653),(797,9445633725250673033232),(799,140202833731759),(800,115465993148859566279753775),(801,66498779337639290651852852),(802,9150544411403207360632),(803,3910970979345934680080),(804,1139534415615606868),(805,14094159218871219626033),(806,1031427680103465012),(807,689132665597231156),(809,1153060607593390253),(810,1720444883154100286),(811,968391031362986036),(818,8523409190178344132761),(820,2576140874392338483305826174320684),(822,1112516666678870180),(833,135802303709236),(840,77380661420849021262217422),(843,66498779337645338905329716),(852,125359158239381),(853,116556353404981),(855,8043748802220925706402),(864,1008923425862000692),(869,12101528030949210136644),(870,118207768846388),(871,32946955232168386186657838),(872,84122371399732),(873,76775866388575340004229286),(874,139098758209588),(875,68916630832742366144659508),(876,83571340419127),(877,136347495620693),(882,13208364209366677250121),(890,954848892909838389),(891,16911867929),(892,959377232891158580),(893,135802303840308),(894,17114325164),(895,1823994134176776196),(896,1842008532686258180),(897,9445881522749269713084),(898,126033542186047456325828627),(899,8412706181899091124276),(900,139103321792564),(901,3547445),(902,68916926115773679280529544),(903,5608481308422950846488),(905,8412674679794329354372),(906,103364630306868),(907,1153061703682113588),(908,14499618272979467206722),(909,6235729167475174178868),(911,3547417),(913,702608274738290709),(916,3547421),(917,3547423),(918,74659729681894429093560372),(919,1139500876215558196),(920,88558502237201202464522306),(921,1139546510780080180),(923,3252519),(925,3350823),(926,8560284658432313163912),(927,14942340130748496445506),(928,5756068781163868618805),(929,117110606028852),(930,1819512527466643500),(931,1842030525603495980),(934,3350833),(936,3449141),(937,3481957),(938,3383607),(939,123153423269913),(941,3547447),(943,7748690119767936687079829908586562),(945,74357129229057799958372487),(948,3252549),(949,3252551),(955,3449161),(956,3481929),(957,3514697),(958,567044548113797287115417518152),(959,126457259958377),(961,14610298737421724516418),(968,8486204919017993150497),(969,3449173),(971,3514709),(975,38387453493357690512400415),(977,1153060607928934601),(979,120954735214644),(980,16712122569),(981,1153061704151875741),(986,3514721),(987,963850593599782998),(989,80273342496822),(993,3416421),(994,3449189),(995,10268885125),(997,2924853),(998,3383655),(1000,3449191),(1001,3481959),(1004,33249297399070480161701920),(1005,32946918338680239438708780),(1007,1585388571379441696),(1010,122060220711091),(1011,33249445004549917436936224),(1015,139100904931356),(1021,117658348609669),(1026,76472860084835697019748486),(1028,1117012568181407864),(1029,15237582613719651172374),(1038,711654512695975969),(1041,1148557008704340130),(1049,8620296459796363778001112220139586),(1050,8228180198764080906376),(1056,9335083949870810767524),(1061,9335169515514951745656),(1075,76473819473160116897390712),(1076,1031441426616492185),(1080,1031445275377049801),(1081,13577348634285529759817),(1097,75264118773201901591314632),(1102,14905446626656480772125),(1104,8117526762517597233299),(1112,13208413748962578186278),(1116,13577290084191100600337),(1117,16980582632),(1119,13208413752811003355174),(1123,1153060607123661005),(1127,15053034108739421585474),(1129,9150287705672744869909),(1132,1612358492500041798),(1134,9187514494832574906515),(1136,1130524467044843668),(1139,633901772974222057194904551448),(1142,126457260343401),(1146,29961965646353279914391515904291907012083186728964),(1147,1585320400316006429),(1168,3800466176182080241686),(1176,1139534415548350626),(1185,125352446599222),(1186,117108928356404),(1187,125357748330601),(1189,1026930674324283446),(1193,633901773896644841369205645522),(1196,1116972980930379896),(1207,1540300897656692758),(1228,1540282755446136851),(1229,9076811512392852299977),(1230,9445746396616157946057),(1231,83571339853848),(1237,267426484283635819374929559620),(1247,139102583947318),(1249,1153060604170485919),(1250,210023767433310),(1255,12618036868861838114889),(1256,12618036870511105556559),(1257,126451958226998),(1260,140200551743650),(1261,1720444882952806462),(1262,107598382910852910686052425),(1263,1153045214095073481),(1264,33249445004552116728627268),(1265,42207532655818064223487422192606650504),(1267,3383639),(1269,131401304367238),(1270,1585320401456832529),(1272,1540282755446104086),(1273,572013784035156041),(1274,1153061709319864540),(1275,1914090322020597840),(1276,71637415128354257066598598),(1277,3383679),(1281,17249017952),(1282,1153060609405583580),(1283,9150485859658302169097),(1284,105014904504479),(1286,140204712886460),(1287,10268868743),(1288,140754200109225),(1289,711652309847171095),(1290,17249017982),(1292,1148557008301629628),(1294,13208337187768711438383),(1295,3137889),(1296,38387896242242555669512224),(1298,140202833854684),(1299,240188780772708476631948460052),(1300,13577348634285194215472),(1301,139648178307125),(1302,17248010360),(1304,70126147164364328548868229),(1305,140745542008886),(1306,13134550210373355077668),(1307,3416405),(1308,257520848090801439051752808456),(1309,8707894651363880632489),(1313,855787295776981137),(1315,12987503176741796053024),(1316,115465033918161135642271766),(1317,7933005284632488460420),(1318,1013427028241260745),(1319,1153061709319864508),(1321,999917328266420359),(1322,10939588632),(1326,8781690632659889864870),(1327,136905774579798),(1328,7379386762146062336052),(1329,1724939137671037008),(1330,9150274193224595308596),(1333,262470492037476332793191841836),(1336,103366240968851),(1339,1153060607929000143),(1340,140754602557599),(1341,7748722306208515335563014614532116),(1342,120960709206164),(1346,31133418946813199529541654),(1347,1720444883556876350),(1348,1139527817807241369),(1349,1044947826982305928),(1350,68626588210679803741823939762308300822),(1351,1148557009174143191),(1353,1026904286045216792),(1354,29319845709414273399390228),(1355,1153045214095073425),(1356,886468440103921425847780302921),(1358,4464580494630958309396),(1362,1139533859148005463),(1363,9335052421375286984858),(1364,77380661434351023514378446),(1365,38387859348752758043295792),(1368,139646433435701),(1370,115465033918152339079282710),(1374,689133764974657566),(1375,140754468339869),(1377,1153061706366836926),(1378,110511187476625),(1379,1157562007659987028),(1380,86321931550853),(1381,53198529038822694076924040),(1384,628941247698974383220349649038),(1387,12986944719391476154397),(1389,257520848090832965900962103304),(1392,12101532540045925859396),(1395,16712007905),(1400,1139531116677685405),(1402,5756068777312087449624),(1403,1657421977034227792),(1407,76473782489599975722557588),(1408,3514711),(1410,1139534412125585567),(1412,12544222866021097578525),(1414,1585320401457225757),(1416,1585320401322975264),(1417,116553870123033),(1418,1153018272503029917),(1419,1108003719927685270),(1424,1026930671908069430),(1425,136349643374645),(1429,12101519022650443767878),(1430,1010265461440143036156815343645),(1432,139104933036264),(1433,109960827248721),(1435,9335097462319832473764),(1436,1720444882952634419),(1438,12544222866021097381908),(1440,9445881522749001547966),(1441,15906668685),(1442,702614874425565238),(1443,8560320698775009263749),(1444,15638257865),(1445,29319919505397767626555414),(1446,1031445275242299525),(1447,1139528917520589001),(1452,67707446857794294348103816),(1454,12986944728737324965905),(1455,1108007568553975958),(1457,59847953106111429574983815),(1459,109957673001014),(1460,123151745196057),(1462,118211795779732),(1463,9076843046387410083975),(1465,1044961022799544357),(1468,702645110458204181),(1469,1585320401456799761),(1470,140202833797328),(1473,3579051200253008257049),(1474,1720444884832018526),(1475,38387453524886736060530736),(1476,136904567349417),(1478,1108009218089869510),(1482,103915527094429),(1484,38386973864499874327928857),(1485,1153045214095081631),(1487,16912425013),(1488,13208332683068834390054),(1489,968391028141875336),(1493,12544240884268099248148),(1495,110511455936645),(1500,1153024869572796561),(1503,17614319690372888063741565640496234533),(1507,76473782476075430529114247),(1510,1035944471051493460),(1517,12101532526851450347528),(1521,77380661420849018577494191),(1522,9445872513899271299292),(1523,1116979577060253719),(1526,13208364209916567396390),(1527,74357129229057803783684231),(1530,1117003217701371920),(1535,9150490364358582894712),(1537,1139534415078768788),(1538,139100905914530),(1542,109411675734151),(1543,1130533264211607716),(1544,123314344747336099095494722),(1545,1135032463845400645),(1548,12101532540045925842952),(1549,8744783632612264747156),(1553,9445881522749001416894),(1554,102266460979345),(1555,1720444883154198590),(1557,1139540462862303411),(1564,1531277205727518788),(1565,12987079838376621506589),(1569,130307430523052),(1571,314466089898014508338383159316),(1575,14093884489946423025695),(1579,1148536116574019785),(1580,633902378470284644474674446456),(1582,9150589481488032718968),(1584,1144034165945630846),(1585,7674750854955835465861),(1586,1148557009710989502),(1587,5030552625516973389041000359534712),(1589,126450682732569),(1593,9150296699128104362079),(1594,115758115495227372037423126),(1595,125357748953229),(1598,1720444884831576111),(1600,1720444882952527919),(1601,140204713017532),(1605,6896281739058667973788143892611076),(1610,11363937476332505939988),(1611,990910129817288852),(1612,139654017433777),(1618,7261830580099695241470681117212678),(1619,1720444884026376251),(1620,76170591758968490734878868),(1626,257520848090832965900827885576),(1627,9335169515514481582200),(1628,76473265944715673285705885),(1630,6247566535749404354346261582069780),(1631,1144052854421200991),(1632,122408425186410819356295234),(1633,119688342092277903713206338),(1634,84122707042439),(1641,70126110207819738898301060),(1647,29319919527918515347783700),(1648,1139528917520195737),(1650,1932097572764876832),(1654,6493970066010503446663),(1656,871608923411475773052359835680),(1657,1067478469435760772),(1661,88859848099756237593624615),(1662,38387453493361538668937248),(1663,140202431144134),(1664,12544240884268098854917),(1669,981886983952621719),(1671,1585320401457348681),(1672,1697910392141611040),(1673,2576128490155799620174094440783916),(1674,12101532526851450413073),(1684,2089209),(1686,130307430326444),(1688,13135149190774271000644),(1690,1148557009711120574),(1691,544988887534608416),(1694,118208171548820),(1695,16980582646),(1696,31133418915280302805082134),(1698,1585320401322614801),(1701,1612345298024783945),(1702,33249297399069380650074144),(1704,36573843403010710727557149),(1705,4464580493531446640672),(1709,4686017983608351088669),(1710,9335178527112722612397),(1721,1108003720128938134),(1723,16980582615),(1725,17114800360),(1727,2109610787560103656660681550405655),(1728,140204712829085),(1729,120960709206212),(1737,1589900967972503632),(1741,8228180212511533465736),(1742,120960574963845),(1743,92919269892229),(1748,846773498512949407),(1749,12544222866020157857817),(1754,1153060607593439420),(1758,990909029500035205),(1761,8781695141208057897161),(1771,1031442526463664276),(1773,9335178530960543547549),(1781,1144031963700273247),(1782,17114800343),(1784,56221507733704562818883719),(1786,17181311039),(1790,138003609215111),(1792,1108007568553951367),(1793,25233924197),(1794,999917328669073543),(1795,14094852773211485429791),(1797,74357129229057803179778183),(1798,15385134050509878386741),(1799,1013428127148531847),(1800,8781695141207319584934),(1805,206716307021897),(1806,118207768756359),(1809,140754200338601),(1810,12987079838376688615455),(1811,7464199112388218563836118896836674),(1812,107598235323386772274618404),(1813,122060220211335),(1815,1040455223679312073),(1821,9150292209824074612856),(1828,314470019275885660304069607472),(1829,13577299091390355546160),(1835,9335047910074916995096),(1843,9150296695278269636637),(1844,74357498236005668642668679),(1850,990909029500002437),(1851,12544240880419607224340),(1854,9076870068535266394247),(1855,74357461301979076927676551),(1856,1932095923027591238),(1858,10268860552),(1862,36573843403005762589687837),(1864,1148555360645005502),(1866,117108257128581),(1870,1148557009174192318),(1873,117108257243283),(1875,968361341327933576),(1881,1035941177416278183),(1883,14610393324560650289196),(1887,1657385142991847469),(1889,32040297616812779986280454),(1890,13208422760010325221414),(1893,9150301217023463555192),(1905,16912424985),(1906,16912679033),(1907,139646433435673),(1910,83571004317720),(1919,10201538613),(1929,140204712468642),(1934,13134550211474074664996),(1937,376377297736842223751069433880),(1938,138548666638391),(1939,123153423269941),(1940,74961075454353280875823120),(1943,9371648620262064889941),(1946,1143997876692525111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722111 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72017c02f0039 0x2d400e42dd85ba 0x6160c2801c816b 0x72193c3270039) (w 0x60400e441b8836 0x69e0d3801c8303 0x72060c0c10039 0x7e400e44098812)) (q (w 0x1bae538801c83f3 0x720dfc1bf0039 0xd5c00e45bf8b7e 0xcae195801c86af) (w 0x25f200ec3290039 0x264a194c98308f2 0x1bd450746db8db6 0x89417e87088deb))) (q (q (w 0xaa41338bbe8e93 0x1fe43e18a370bca 0x18c4363865d13b6 0x1fdc4fd86c90c66) (w 0x1d663a489be8e97 0x81e2cb862b040d 0x214a3acc7590531 0x1494130475d85fe)) (q (w 0x298c54345158a2a 0x163c2c9853108b6 0x17ec22e45258c56 0x14844ca458f91e2) (w 0x249a3b0c8c510f2 0x2014430476585fa 0x21123b3c843001a 0xd6a3b7c85f0ab6)))) (q (q (q (w 0x156c112435b8dc2 0x11ee23a847a8ee3 0x164423d8e2f01f1 0x11cc79440f98aaa) (w 0x8e436e459188b6 0xf0431c85f714ba 0x136433c867509b6 0x315a11cc3c30d16)) (q (w 0x4b45a643c18932 0x2e3417e86968bef 0x10ec4db849901da 0x38bc496854d11a2) (w 0x59417f88588d2f 0x12ec07883c509b6 0x10ec4db86970cd6 0x38bc2a6892d11a2))) (q (q (w 0x29342c682610932 0x126452640f18932 0x4c25180148d2f 0x1d0409c84e109b6) (w 0x1a5c24c866b1b3a 0x128e77f8b228027 0x4c5af8d9d0e81 0x1b7670785310932)) (q (w 0x1b7432b85cf001d 0x2e44e446dd9c1e 0x1dd605c8f248e83 0x1d043ba80b91269) (w 0x195c2e780090876 0x3bc0b547418a62 0x1d0416d801316be 0x137a36ec5310dba))))) (q (q (q (q (w 0x3b40b5846f022e 0x153427c41179336 0xddc2708265081a 0x5ae08b866b02d6) (w 0xf1427081b70021 0x93c15c8aaa8023 0x3cd445288ff068e 0x116c1f489c9126a)) (q (w 0x3c7401e8856836f 0x24d201ec80f0f86 0x272401e86c9015a 0xb9c10582170c56) (w 0x1ae40db83f70bae 0x68c12e830b1a5a 0x98201ec37f094a 0x17c01e84f90b1a))) (q (q (w 0xf1400884d700a6 0x367425c813902d6 0x19ac33886850d12 0x3c44388499022e) (w 0x6f201ec6dd0d2e 0x138400a854d0026 0x1a5c00685cf01de 0x383c32b800e8027)) (q (w 0x2b46ce8138815b 0x4e24c8013007a 0x12e41bb81650021 0x5cc73a811d14aa) (w 0x4634b80f10932 0x4c12d86850945 0x3b4007403d8022 0x4c6de8121007a)))) (q (q (q (w 0x12ec34b84990022 0xf843b340118932 0x130427080ef02be 0x1464287851b002a) (w 0x38ac01540138022 0x272200ac4b707e2 0xe6c00781651dca 0x13842a98015097a)) (q (w 0x98423d86af0982 0x143c28d84990012 0x4600980110a32 0xca2009c2ff10a1) (w 0x57449240158e92 0x2492015cf13130e 0x1ccc21a40138026 0x66c37685ff0d26))) (q (q (w 0x2b617f8924807b 0x230401e802b1305 0x130c477802b92ee 0xf416e8976807b) (w 0x3b602589be807b 0xbaa016c0010059 0xd1c0fe40ef8ce2 0x7a471240f18a86)) (q (w 0x2df420e8a24822f 0x4641ff41218aaa 0x10e40c44139824a 0x576478812f0902) (w 0x2652077c0ef0d29 0x1fec46288f1160a 0x15a44ca416b8f8e 0x13d4107860c8347)))))) (q (q (q (q (q (w 0x1f142e384b105c6 0x1c9c3e687930ea2 0x46c218809d0e4a 0x30141488be509f6) (w 0x91c417836b062e 0x1edc0898e85011e 0x1d84335889b070a 0x148458289770dea)) (q (w 0x18ac4ca8161067a 0x68c16788f10ab6 0x26344a088c5131e 0x1bc44c5816b08f2) (w 0x15cc22e85d7124e 0x297c34a408f9326 0x163c4c986f1011e 0x1472047c9930ae6))) (q (q (w 0x1a5434c80ef0cde 0x287c62740ef825e 0x34fc4ca411b8af6 0x291c35941619326) (w 0x194443c861703d2 0xae419a87b5157e 0x2a1c5c38813102a 0x26342f0862b08da)) (q (w 0x28444b2866b08f2 0x23c4c486811bd6 0x1bb44e1889b068e 0x58452f8927118a) (w 0x1fec3e341619326 0x23c40b0899482d7 0x2314789899482c3 0x106a0d1c8f1132e)))) (q (q (q (w 0x2af20dbc183198a 0x25dc0c285430da2 0x6f60b087591312 0xd5c0df86f30ba1) (w 0x85e34785d711e2 0x5743ac868d118a 0x96e0d186bd02c2 0x49c2d7864d11e1)) (q (w 0x96c40081bd04bb 0x6de0ae81b70346 0x262443c85051a89 0x25dc12e88010f6a) (w 0x20bc0b0815d0eb2 0x68c35e8217036e 0x5743ac868d118a 0x1074296415d82c2))) (q (q (w 0x107c222800a836f 0xe642fe8a3b07ea 0x241c8849b0cf2 0x6f6112886909ee) (w 0x8942fe8c0d07e9 0xe3427b800f00fe 0xfd203fc399037a 0x87411241bd8102)) (q (w 0x2ee05d8860842f 0x2e24e849b0015 0x292212dc2d50cfd 0x89212ec9e713f6) (w 0x1fc591408d811a 0x48c2b688fc84cb 0xb760468bff04ca 0x375c32b8123001d))))) (q (q (q (q (w 0x2408288fc85d7 0x996132810585ba 0x2922165c2cb0449 0xb764fd89e70a76) (w 0xc2e29d862b04b9 0x1d1219ec0450e01 0xd0a1abc6ff021e 0x11b467e43438a86)) (q (w 0xe4623d858a86ef 0xee21f4c681090d 0x11b443943b98ebe 0x190414e8ec487ff) (w 0x1fdc4fd87cd0c56 0x3b12206c7ff066a 0x2ca149cc7d0526 0x1fdc40087cd0f6a))) (q (q (w 0x1a9419540b38c56 0x197469886b88657 0xdf41c8441b8d36 0x9821c8c5550dc2) (w 0x2a3c1ad851f0c72 0x1dc44e5435b8722 0xd6c1eb82ff0723 0xe4221cc6ef01d2)) (q (w 0x265c00089870096 0xdea1c8c43907ae 0xb6c337849d089a 0x202446382cd149a) (w 0x208c602837d0c7e 0x146c50c8d810be2 0x1a84377860311b6 0x1d62166c1730a5e)))) (q (q (q (w 0xbfc16642db894a 0x372166c4390722 0x12c06f40dd8dde 0xd6a06ec6ef01ba) (w 0x15aa06fc6ef01d2 0x15cc06f80dd0a5e 0xd2c63040dd87ae 0x261c28d807f0402)) (q (w 0x644cb87a30002 0x1bbc16680dd10c6 0x8041a5826081bb 0x1bbc3d1851b00fe) (w 0x416d808e81bf 0x156c17e8602811f 0xf5c06f803d044a 0x12c3b7403d811e))) (q (q (w 0xf5c01e88530b76 0x3a44ef88e6807b 0xf6377803d0032 0x11fa06fc6ef0f45) (w 0xd8a100c6ef01d2 0x91c31282cd86b2 0xe9c00683f1012e 0x1ac45cd8a970172)) (q (w 0xefc4fc86ef133a 0x91e008820108ea 0x1cca16dc0070aad 0x16ac1fb434b85f6) (w 0x266c1a5809707e2 0x2e4123800d0942 0x138454b8b9b05b6 0x37c10083bf08ea))))))) (q (q (q (q (q (q (w 0x5cc06e86bd0dde 0xbec0cd400d807a 0x2e637789de812f 0x80428f80970d75) (w 0xf4377800d0172 0x25e17f803c801b 0x3404b87710c05 0x9ec112400d87ae)) (q (w 0x1bbc0cd82ad0732 0xf417d800d0a36 0xf615f8224801b 0x1bbc53b4097856e) (w 0x376068885e8173 0x37e17e80b90b76 0x181c1dd874708c9 0x1f0c3f088130522))) (q (q (w 0x1f3c3e687d3180a 0x167c372859703f6 0x18ac21883fd0142 0x25ec71182248403) (w 0x19ac2eb89870402 0x25fc69f8ae70a5e 0x180c4b188c1002a 0x37c00c808f02c2)) (q (w 0x2e400686ef05fa 0x1df44a340b985f6 0x12c4b2849901d2 0x7044b840df8dde) (w 0xbec42740df81be 0x258c00089650032 0x605c800d01be 0xbec42f40df8bd6)))) (q (q (q (w 0x34406f801901d3 0x91e17d85ba8403 0x42eb8ae70299 0x388c476427b81be) (w 0x9ec00686ef08f2 0xb7c2778144855b 0xb642e185e1136e 0x2413d82ad0c06)) (q (w 0x175c05c800d0dde 0x606f82010002 0x3a206fc2fb10a5 0x372074c2fd0382) (w 0x3a412382fd05f6 0x1924004893081bb 0x2e406e8019011e 0x14946128df481d3))) (q (q (w 0x2f944c3861f090a 0x164c33580090a5e 0x192469f8a050c2e 0x180c3778019011e) (w 0x2e4006801505fa 0x37400c808f0002 0x30a000c0e90642 0x2c6128c03023a)) (q (w 0x231c24281ff04c2 0x424785930bee 0x3a41908333180a 0x37400c808f0c92) (w 0x3437780b90012 0x2e38482248003 0x66c17440018002 0x5610d82ee801b))))) (q (q (q (q (w 0x2362047c61f04c1 0x86c11240b98332 0x1ad462186b68187 0x3a610c822481bb) (w 0x51642b85e9109d 0xcf20ccc5dd13b9 0x6e1f283dd0036 0x24920ffc2031109)) (q (w 0x16c0ed4201968a 0x101c295405b863e 0x4493420387fa 0x86e2d88cde8433) (w 0x249c346816101bd 0x91e53186c481bf 0x1b1a06fc0df0b7d 0x1b04112427b98ea))) (q (q (w 0xab47468976855b 0x6240178abc857f 0x58216cc12f0306 0xb6e0ae898b0bca) (w 0x25da156c2ad12ed 0x356c07989650122 0x226c081882f0d7a 0xb6c34788010f6a)) (q (w 0xaa2048c1a302c2 0x1cbc493820b068e 0x28444d809110f2 0x1fdc4fd87f90f86) (w 0x262c16d81a30d1e 0x2464ca816102ba 0x15ec2398181105d 0x49c38d870709f6)))) (q (q (q (w 0x1a3c40087b5118a 0x2440b0815d05b6 0x2440c282ac8123 0xb6c34788010ae6) (w 0x6046f5409182c2 0x3ce0d186bd0122 0x20bc23981f3057d 0x58416d857301e6)) (q (w 0x49c38d822481e7 0x2446f580f310f2 0x2460d186bd118a 0x5c436b86f90611) (w 0x283c01781cf0a72 0x1d640c482d90306 0x5740488989016a 0x944112402f82c2))) (q (q (w 0x2d609581c28123 0xbc05a86cd001d 0x3ce3448176816b 0x892093c2150449) (w 0x5940c3812b80fa 0x5de2fd822482bb 0x320a0c0c2370449 0x6160cd85f10852)) (q (w 0x856212841f07e1 0xba211bc6790799 0x57405a42518cf6 0x2954468402f805e) (w 0xaa60b283ec816b 0xab64b1850510e9 0xafe4c38bcd1c95 0xb663e3807d001d)))))) (q (q (q (q (q (w 0xb6e0af816512b1 0x89211ac2350449 0xf54112401d803a 0xc2633b82e885bf) (w 0x27641348be306c5 0x1bac00a8304863f 0x11c36d4015844a 0x66c04943058986)) (q (w 0xc140174015802a 0xcf6016802e860b 0x26b21a5c9451181 0x26f4010435b84ca) (w 0x404940218052 0x4bc0178047124a 0x1c5c1124047802a 0x541828a6486f7))) (q (q (w 0x15a40274047808e 0x161c0104047808e 0x8600a812f005e 0x842ec85871359) (w 0x54097802f038a 0x5cc52a8225037e 0x8401580928043 0x5409784c3044a)) (q (w 0x320c0494021805e 0x82c17285a50c2e 0x894114807d0492 0x1fdc3e187cd1742) (w 0x16f42cb8e1b0ff2 0x178c017817314aa 0x193c0108a6114ca 0xfbc049402b802a)))) (q (q (q (w 0x4bc4bd817314aa 0x261a015c02b002a 0x84530802b13e6 0x11c00a812f12f2) (w 0x27cc530402b805e 0xbc02389790042 0xdea010c015025e 0xac0108987158e)) (q (w 0x5cc52a8015025e 0x262010c02f005a 0x25f41a5864f037e 0x8940108015025e) (w 0x954049402b867a 0xca40158a610bd6 0x844be8925005e 0x5600a812f067a))) (q (q (w 0x892010c5870449 0x112c06a402b9712 0x964164862701ce 0x237416c402f8106) (w 0x11e23c81630196 0x1f623c815f11b9 0x892041cd9f001d 0x35dc45283d7008e)) (q (w 0x11e346802d02c2 0x1294049c02112e5 0xb40b08d77008e 0xaa404140478d1a) (w 0x10040f48225110a 0xf5c236807d126a 0xf7c02384791372 0x1a3401681611aee))))) (q (q (q (q (w 0x5846bb84a50126 0x35dc2e9868d005a 0x11e346802d02c2 0x11e40b183e70195) (w 0x13ec224407d8d0a 0x8943da8b890b02 0x11b449a8c4f102a 0x13c0b980b512e6)) (q (w 0x32fc4dc89cd0c56 0x1f445281e91bda 0xf7c01b88850932 0x35dc02389850622) (w 0xde34287a908f2 0x3c44528289030d 0x19bc1c682450452 0x89422085ff012a))) (q (q (w 0x25cc03f89af002a 0x26e4346816113e6 0x34a44e683df08f2 0x13e49a80370532) (w 0xe9203ec9530d65 0xb14166407f86ea 0x37c2041c6b10c4a 0xcc41908c05044e)) (q (w 0x4b430980830d6a 0x14a4291807f097a 0x544e18e2300fa 0xdc0b98479016a) (w 0x1a04337866b0dda 0x5c112804f1a7e 0x258a03fc04f0dda 0xdc0b089f30042)))) (q (q (q (w 0x44bc868d0652 0x11c03f804f124a 0x11e405a8f128043 0x13c010898702e6) (w 0x86112804700fe 0x248a01bc5ff0449 0x11e448886f1ab6 0x13e5d18e1d0f75)) (q (w 0x89203fc2fd0029 0x16240074083849a 0x26617f88548127 0x12645a785a70d5d) (w 0xddc4e540b5878a 0x17842f589b681ab 0x6fe3508702825f 0x982076c0ed124d))) (q (q (w 0x72122c55d0ac6 0x3bfa00ec3d70b5e 0x8843dd424982e6 0x1f9426d82ed02d2) (w 0x3f40bc83e30752 0x5ec1d983e2849b 0x13ac6a5849302ea 0x17ac54e84ad0966)) (q (w 0x1fdc3e687f9146e 0x5d613f88010ef6 0x5e41268b2107c9 0x10442d7817502f7) (w 0x21bc2bd85310492 0x7c43bd87b51122 0x9fc6a9880103d6 0x249c23683d7125e)))))))) (q (q (q (q (q (q (q (w 0x5ea0bac5eb0052 0x72086c3d7021a 0x4345d5892b0602 0x15ec2988283000e) (w 0x1fbc51b877b0f6a 0x1fe4400889110de 0x354c34781eb03e2 0x249401489271166)) (q (w 0x11b40ba892d126a 0xa2a003c9250bd6 0x306432f806b00e2 0x27ec3fc8a37095e) (w 0x1a3c400877b0fee 0xa9c112401d8bd6 0x1dac09e837f1642 0x18c43158783125a))) (q (q (w 0xf5c49780a107fe 0x140c2f5802908da 0xfe4302410d89fa 0x303c2d9821d0442) (w 0x19d4339837f1642 0x185c08641758d72 0xa449383d702ea 0x43627d89330bd6)) (q (w 0x1c40bc8cf101fd 0x43460c801d00d6 0x1e9c0d088910822 0x1ed419a82490672) (w 0x1a3c40087ff0ef6 0x80428184fd126a 0x24bc050800709f6 0x17ac014892708da)))) (q (q (q (w 0x892003c9251266 0x47c0cc401d865e 0x3fe00a899e80d7 0x3812086c2d70339) (w 0x11e4449411f8aca 0x5e634482a482eb 0x8e20bdc6870a89 0x1a840ea419d8ac6)) (q (w 0x876004846283ab 0x183a017c005005d 0xdc409f42218c6e 0x8e1b78022827f) (w 0x3ca11cc2970525 0x33c1e540f393b2 0x81e2ec82068493 0x892116c3730459))) (q (q (w 0xb1c112424d858a 0x90e121822484ab 0x89204ac0950449 0x1e41124085810a) (w 0x8ce119822480f3 0x89211fc23f0449 0x93c112424b8496 0x93e10b85b6844b)) (q (w 0x1aa12cc09507e9 0x14fc608406b875a 0x216213fc5850b06 0x97a141c4790042) (w 0x38a12fc8150faa 0x16d2028c0e700a2 0x3a52071c59b0856 0x12c42842898112))))) (q (q (q (q (w 0x3b449a428b90c2 0xa5e17e84c30527 0x35ea152c2fd1121 0x60424542a782ee) (w 0x87c5a342a9878e 0x61a10fc42b0b36 0xe845b642c589a6 0xf3c11b84f0858f)) (q (w 0x3a11bc68b04da 0x78c0ca819705ee 0x1fc49441df83be 0x20a03fc0211342) (w 0x294017426d8416 0x29603c8cec805f 0xc1a164c75710a9 0x49c04842cd8416))) (q (q (w 0x156119805504d2 0x1bf433e812705cd 0x66c3448253089e 0x157404789f485af) (w 0x23e07581d50a52 0x98216cc17b0a9d 0x2492172c51f0a22 0xb9426842ed8002)) (q (w 0x5e4090826085cb 0x121401780f285ef 0x484332821d04c2 0x1554004832d16fa) (w 0x3ce19682f6805f 0x16d202ac0550495 0x3a090c62101d2 0x242125c12b0112)))) (q (q (q (w 0x2122140c281050e 0x1a344948923000e 0xbde2b0896c850f 0xc164928029124d) (w 0x6e08384a90035 0x1802083c26f04ed 0x9be1838225042e 0x39405480c504c1)) (q (w 0x7a46a940c580a2 0x2244236820110de 0x242b384711252 0x9de491877f126a) (w 0x1b62190c01505fa 0xb5c130432d8d7a 0x9da16bc6e3030a 0x3ca13bc321065a))) (q (q (w 0x1bc5ed43218dd2 0x9de190827680df 0xc12190c0150025 0xcb613b877f05fa) (w 0xa442982ff0609 0xcb400a82770efe 0x4e19680150026 0x3de5d78e8501ed)) (q (w 0x9de1058229060d 0x19f409883c51c15 0x3da196c2e705de 0x14c40ea40f7812a) (w 0x22440f489351aa2 0x3dc17e886f1252 0x177c04a80090196 0x1af40e281a30026)))))) (q (q (q (q (q (w 0x14c455441c58a12 0x12342bf86e318ae 0x224458481e9126a 0x28dc43789290402) (w 0xbf440087b50ff2 0x32c0e282790d1e 0x68c00980f7012a 0x1af40e282790052)) (q (w 0x1ba407987588347 0x7ac43040f38346 0x6fc13041a3914a 0x2437180eb02f2) (w 0x9e64e98304838b 0x712079c0f31dfd 0x315c2a843058336 0x6c433e83951496))) (q (q (w 0xfcc38a82e7049e 0x85c11180090b5e 0xb2c0c78090865f 0xcf657a8f228673) (w 0x1ed415182ff104d 0xb240ff833d1002 0x85c182832f0672 0x3cc00a80130446)) (q (w 0x66c0fd43058d1e 0xcbe37186a1030a 0x1af41a5cee301fd 0x3cc182832f01e6) (w 0xc141a489d2860b 0x3e2182c0f3002a 0x4e00983050dd2 0xd2400a80290eb9)))) (q (q (q (w 0x4c079801504f2 0x4c19086ab0027 0xa60f888f68027 0x152c147841f0905) (w 0x2152079c0a701ce 0xe74049407f80fe 0x6041e18b4904b2 0x2a2c13040f9882a)) (q (w 0x2d2404a8cff033a 0x7a454a419d8786 0x1c8c43782011122 0x24d423684710ace) (w 0x9e600489231642 0x18a415c81e91a99 0xd8c43782011122 0x159c0b781d71d3a))) (q (q (w 0x9e423686e308e2 0x244918133126a 0x14aa13cc9290026 0x208c0df855d0a2e) (w 0x5ec00481d703aa 0xbf413c417b8dc6 0x6fc0ce8efe837f 0xb43b241bf8026)) (q (w 0x67401741bf837e 0x6fc3ac8eff0dd2 0x17ac427402f8026 0x7562cd824e837f) (w 0x236040808d001d 0x75e053825501cd 0xbba12acee3064d 0x16dc08884250bda))))) (q (q (q (q (w 0x166c21582170b6a 0x4c0bd8ee284f3 0xc1601786bd01fe 0xc1417f832f1269) (w 0xc1601786bd01fe 0x3fc076c2ff01d9 0xc1401786bd034e 0x1b842ac82e4860b)) (q (w 0x2d8a172c5550d0e 0xf3c0c0807902d2 0x1d64172834a865f 0x2435e802f060a) (w 0xbe35580138026 0x4e01780130641 0x108a017c3f30221 0x712088c5af0262))) (q (q (w 0x5442442e582f6 0xc8600a8856860b 0x3a1a4c16917dd 0x136203cc079010a) (w 0x1a245a78245016a 0x3a042c0090932 0x14540db8a4b085a 0x126432b84b90a6e)) (q (w 0x2d613083930012 0xf4a0dbc6e31551 0x4c77f857102ba 0x92c0c442458d12) (w 0x57426e861302be 0x2424c86891092 0x916009824505fa 0xf4c759805704dd)))) (q (q (q (w 0x1af412280fe80af 0x2d62137c301048b 0x3b8a1a5c05900a6 0x24d20dbc245036e) (w 0x6dc20382ff05ae 0xc1a0dbc26f048a 0x2145cf4227844e 0x96a122c013036e)) (q (w 0xbac52586a70b3a 0x13641228657016a 0x441e080851c02 0x4c24c8689036e) (w 0x1b8c16c40118012 0xa2410e40858012 0x2d677f80130022 0x3b8c05a86bd01fd))) (q (q (w 0x460098011010a 0x1f2042c1811cd1 0x1b8c3508529011e 0x4c24c82fd126a) (w 0x23e00480110ac6 0x2e8c0c4812d001d 0x15740c28260816b 0x23c12a80110ac6)) (q (w 0x207423080b48023 0x24dc2a18890811f 0x4469b893515e2 0x4455840b585fa) (w 0x1afc706889081ff 0x129c1c28e270b32 0x140c661876b027a 0x11b42de84c31132))))))) (q (q (q (q (q (q (w 0x261a0dbc5430a7e 0xecc035421d9e5e 0xaf41c288d900de 0x10347258ebf1c4e) (w 0x21fc3a6801b0c56 0x28dc20585051822 0x1fdc3e687f90f86 0xcd440087b50ef6)) (q (w 0x33ea035c46d0ffe 0x1cec46c8bed0776 0x141c46787db14d6 0x21dc11c83ff1d7e) (w 0x1ac15f897d179a 0x34dc6a9821d0a7e 0x1fdc4fd87cd08da 0x1a3c3ff83350ac2))) (q (q (w 0x354a035c4e50022 0x28c2037c011043a 0x21f4753842b0b36 0x1aac23685051656) (w 0x138c12583a30752 0x6dc0b18e7f033e 0x1dec19a8aa70ac2 0x1ffc29884fb03fe)) (q (w 0x34dc6a987f91002 0x1394236806f0d1e 0x24035868b093e 0x2bc441e406b816a) (w 0x150c282883f10c2 0x218c2368d371aa6 0x284008806b10a2 0x34dc2a182a480d7)))) (q (q (q (w 0x142c56581dc80df 0x3c12480cf0912 0x71c1258ea7024a 0x14c42b9806f02c6) (w 0x11b46a980ff09f6 0x2d600480111a6e 0x38342e5842b1255 0x123433c86290d7e)) (q (w 0x21c2718e270b32 0x6dc00d8cc302c6 0x16f4236827f0a06 0x139c29887f90d16) (w 0xcd440087b50ef6 0x158407f86ab0ffe 0x34dc6a987ff066a 0x28405a83c90d1e))) (q (q (w 0x2d677f846d0862 0x11b46a982fd0401 0x1ac13080b5019f 0x389a035c3010806) (w 0x1f34315840d194a 0x2d63ff83350fee 0xbf401f846d125a 0x1a3c2078ea70272)) (q (w 0x67e00481c70496 0x5fc380803f0271 0x129c713831305a2 0x1a2c09e8087070e) (w 0x71c125819f0b7a 0x1fdc261806f02c6 0x1ffc19a84fb0a62 0x330c3b587371982))))) (q (q (q (q (w 0xfec2368d530036 0x34dc29f840f0a6a 0x28434788010ef6 0xcd417b8eff0012) (w 0x1ac07f868f0ffe 0x36a2037c4030d56 0x21e05580c7180a 0x39a055c06f019d)) (q (w 0x11841658b59010e 0x150c22d8b33112e 0x213c6a88d5312e6 0x25d41808875055a) (w 0xff403780ab12c6 0x242b9801100d6 0x1be092800e80d7 0x2bc043c623051d))) (q (q (w 0x2ae00483331b52 0x494069803f001d 0x3252067c0fd0232 0x10ac00d85b7020e) (w 0x24b4608859b14d6 0x2a1c32a892b0c66 0xcfc59c874b0d92 0xb2c30582df0412)) (q (w 0x40c1a1882708c2 0x6ac44889350fde 0x1fdc4fd88030e16 0xcd440087b50ef6) (w 0x13f427d868f0ffe 0x15d44e285790a06 0x1fdc4fd801100d6 0x18a473e401b8d1e)))) (q (q (q (w 0x2c84713859b0856 0x24b409e868b070a 0x1dec261803f016a 0x2d63ff83351002) (w 0x92a037c11900dd 0x34e75381c9032a 0x1e0c39d876b0169 0x2d628184fd1822)) (q (w 0x2d432a863102ad 0x24d43f780d300de 0xcd43fb89fb0356 0x6c27d868f0ffe) (w 0x15d44e285790142 0x1a3c3fb89fb0022 0xd8200dc06b01fe 0xbf400d406f8666))) (q (q (w 0x3ec33884e28037 0xf8c25081950752 0x3a9c0b180670496 0x14c42bb85431122) (w 0x2d45b3857a816b 0x1fe451b892f019e 0x20043da81cb0ef6 0x6c17e80ff0d1e)) (q (w 0x6e2018eed00d6 0xcd43fb89fb0c11 0xc0400d40b58ffe 0x4449b401b8d56) (w 0x166c2158b72819f 0x18ac44e892d05c6 0x2c846608e270c82 0x199c32f837f0702)))))) (q (q (q (q (q (w 0x1c8c58484b31756 0x1c2c050892310de 0x27ec3fc8a371006 0x1a3c3ff83350fee) (w 0x15d42bb85350a7e 0x1ac00d80cf125e 0x248c1008d0e80d7 0x1a3c40087b500d6)) (q (w 0x4cc35582fd0036 0x9a40cb805a8037 0x2824165803d0da6 0x166c19981211b52) (w 0xbf400d405b8012 0x1ae29f85408037 0x13207dccfd0cd2 0x18742c140ff853a))) (q (q (w 0xd6c4b8413388da 0x4e64db812f0bb2 0x91a0abc55f04c1 0x13412f41978c56) (w 0x1bdc430404d82a2 0x434134419f9aee 0x181c07f41ab818e 0x165c0a8825f0686)) (q (w 0x3fe4fd85430c56 0x6aa0a8c19f1645 0xb2c633859103ae 0x11cc4b8883717ea) (w 0x67e004845b08da 0x13207fc5d901fd 0x1ed434f861b052a 0x1f9c3ec8cfd0f5a)))) (q (q (q (w 0x176431585831442 0x6ae14d8ec2809b 0x25c441b8a071471 0x71e3458e7e836f) (w 0x24ca0ebc4551069 0x57413142098002 0x260c24c84bb1b3a 0x1a2c0b1805a843b)) (q (w 0x60471d405b8856 0xb2c16d822502fe 0x77a11cc60b08c2 0x984055824d06ba) (w 0x2457881630492 0x93401e8cb8848b 0x2ae004861f0156 0x7740f081bb0149))) (q (q (w 0x2024122844b0912 0x18c0f280ab18ba 0x49457881630666 0x3172052c0091c76) (w 0xf40ef8cb90c3e 0x2940748da91412 0xccc0b180d3024a 0x13ec10e85051106)) (q (w 0x29600481511342 0xeb422180b716b1 0xcd42308e270862 0x204c40a82b9106e) (w 0x10046278e4903da 0x18ac23680a1068e 0x892055c9a10a86 0x8a415c883708c2))))) (q (q (q (q (w 0x10040788e4903da 0x11b43158543068e 0xc7c1a6836481a7 0x6ee3d586a1049a) (w 0x4bc05280ab1145 0x24cc28184fd136e 0x272c2cf80f712e2 0x874282888303ca)) (q (w 0x268427d89c902a2 0x60c0a082f8814b 0x39f42e68e3b0452 0x1ee41bc875b0c52) (w 0x20dc1a3810303da 0x166c02d82391146 0x272c052868b0856 0x24cc167833303ca))) (q (q (w 0x220c07b897108da 0x5444e4821d0a0a 0x38ea02dc9a109f6 0x2960658d3d0256) (w 0x272c51686890375 0x2ae00489c90666 0x26b44db860101a5 0x8da069c971029a)) (q (w 0x38ec16d812b0302 0x22416d4125824a 0x34c09281830312 0x29445180ab0d7a) (w 0x220c07b893300b6 0x54427d821d0a0a 0xa24131405b9342 0x29600c89c88113)))) (q (q (q (w 0x13202dc15100b6 0x16a026c5430802 0x3a02dc1510042 0x287406b40ab821a) (w 0x35e2d6826081a7 0x282207bc00904d1 0x2458a41258012 0x7760048b948377)) (q (w 0x30120f0c0091771 0x2461241e58012 0x8e600486ae846f 0x36a2122c0091485) (w 0x240b742478012 0x926004882282df 0x27a031c00900c5 0x24161409f8012))) (q (q (w 0x96e004861284ab 0x3aa131c0090875 0x241f440eb8012 0x9be0048a4a84d3) (w 0x1520efc00903bd 0x18ac62740098012 0x1eb44db893313f6 0x150c58b85810d16)) (q (w 0x3ac16389cb05b6 0x70c38940558932 0x34f4451808f00aa 0x12640ae852904b6) (w 0x11b402d8983043a 0x84a02acb2312e2 0x6e4139822d0e62 0x28a0dcc2cf05c6))))))))) (q (q (q (q (q (q (q (q (w 0xc6c18c822d0a7e 0x12b432f84910372 0x1c2c3948a3713f6 0xe043dc87af0f5a) (w 0x11b454a8585070e 0x10ac11d40a38226 0x91c07483070122 0x3245ac40e986c2)) (q (w 0x3a40f2834f018e 0x1184165816300ee 0x7cc0f488371146 0x26f402d89330146) (w 0x26844418b2312ae 0xda2051c59f12e2 0x5ec1aa80c7807a 0x272c516868902de))) (q (q (w 0x268402a84a50146 0x1c442de810a8147 0x83c04880750c02 0x11602280670416) (w 0x197418c86410d9d 0x11471482e30b52 0x72c29a88370596 0x255c261857b1a8a)) (q (w 0x1c2c1678b2302e6 0x1d4c3c789fb0f32 0x2cac51b87af066a 0x1e543bc8c1908da) (w 0x534089805b1756 0x1164b889ad070a 0x1bf4126833106d5 0x7a42be853118ca)))) (q (q (q (w 0x28b434485671146 0x28dc3d780451396 0x24cc05189ad1756 0x220c02d80550226) (w 0x1164d0897108da 0x61c69e811d0495 0x1144e4405582c6 0x2e8c1c6800e808b)) (q (w 0x2544c1849902ba 0x18ac627893280eb 0x32c45180f9136e 0x28e3d689fb012a) (w 0x27ec3158c4f01fd 0xdfc1a38a7a8193 0xf0c5a482591266 0x28c4d680c9136e))) (q (q (w 0x28dc3e189fb066a 0x1ebc3d687b30f6a 0x1d44de805b0b02 0x25406588a30a86) (w 0xc416d40a39646 0xb2c56280e70312 0x25422d8473106e 0xe5439e829e8063)) (q (w 0x32611180eb04c2 0x80c62b83311b69 0x1a2463286910dfa 0xbd405e40e98d42) (w 0x34d404e833f0636 0x17042e286290c5a 0x2b1426f88370752 0x228c4ab89bd00b6))))) (q (q (q (q (w 0x1d408980950196 0x1ca439586891646 0x1eb43e68a1d0f72 0xf415782cc813b) (w 0xc5c0f28b4105c6 0x107432986bb0dfa 0x13541cb821507e2 0x1a24591809505b6)) (q (w 0xb041b340bd847a 0xb3c05e809d058a 0x165c2ec80750226 0x2540bc80c9135a) (w 0x14c4591819d136e 0x1ee4385823d081e 0x3a429889330b02 0x28c4e58a2d033a))) (q (q (w 0x1d425281130062 0x25406588a303d2 0x1144d0888300b6 0x2c8a018c9c91646) (w 0x228a018c031014a 0x150c08d4045868e 0x774092836480b7 0x1d60dd803d049a)) (q (w 0x61c0c181190495 0xb6c1258ac8813b 0x2c8c018809d02be 0x28e0c082248063) (w 0xcc40f28125018d 0x14d441940a580c6 0xe141c087b30a7e 0x11b42c28a950436)))) (q (q (q (w 0x27e310809e817b 0x31e2f085e7134d 0xc60a880210061 0x20dc50381ef02f9) (w 0x197c58089d08193 0x14ec1da80b904be 0x97c32f8e8081d3 0x7d40db40b98172)) (q (w 0x7941b240eb906e 0x1b8c53c8353007a 0x60405580f681ff 0x122c59b80ab846a) (w 0x42e215821f0b36 0x42c4d6820f03cd 0x180c4c989bd0416 0x8fc0bf41138062))) (q (q (w 0x87c085848b1d96 0x53420b410b8856 0x3f40858119935a 0x381c451811305c6) (w 0x18cc49986630682 0x25bc2638ab50c52 0x279c4fd825d13e2 0x1ebc3d6870b0f86)) (q (w 0x2d2c2c183a90f72 0x272c4f9853b136e 0x11b43018b2312ae 0x25c4018899306be) (w 0x9ac0c685f48237 0x1bf40e882f9029a 0x27c4129833f02de 0x279c19a884b1266)))))) (q (q (q (q (q (w 0x924343875b0e56 0xec43dc87ad0f66 0x35045a58583136e 0x3fc44188a30a7a) (w 0x26f408d8d810dc6 0xc44c989c90c06 0x228a08dc97108da 0x14ec29e89cb01fe)) (q (w 0x3fc733888282a3 0x604007416f9b02 0x10ac085848b023a 0x1ab4217410b843e) (w 0x13ec0528cbd0c2e 0x1d3c3d687e10c2a 0x494085862905ba 0x180c215859b0242))) (q (q (w 0x26dc59189c908da 0x296018899313e6 0x336106820f0199 0x33417187cb082d) (w 0x131c08786330cc6 0x279c4fd825d12de 0x13a40c840cd859e 0x1bfc24b8705035a)) (q (w 0x47612b87450e42 0x18cc1a28c81170d 0x2c0440a810f023a 0x83410781e70f3a) (w 0x1eb43e082e30c2a 0x26b40a680cd0e9e 0x11b44de8957014a 0x180c0b789cb02a2)))) (q (q (q (w 0xea416781cf1392 0xc44c983b10756 0x7cc0ca8882819b 0x11844f5883703b6) (w 0x5fc092824b0256 0x166c0858ecb0242 0x180c591842b043e 0x1bc441411d8062)) (q (w 0x185432d81b30572 0x1f243e187b50fc6 0x1b3c331833f082e 0x131c55a810f0c66) (w 0x279c4fd825d12de 0x2382037c46d12ae 0x306c0e68ddb18ee 0x13ec0d988830666))) (q (q (w 0x53403787ad0c2a 0x3f4170811d135a 0x5441d483ab019a 0x5bc4e589f3136e) (w 0xc44c989c90c06 0x114402e406f92e2 0x3f408e405d95a2 0x484092805d014a)) (q (w 0x10ac10f859b1d96 0x272c4f989b70ae6 0x2c8c4e4860302de 0x2964b880311326) (w 0x196c31980d90c8d 0x33610685a10ca2 0x2384441833315fd 0x33417180fd0366))))) (q (q (q (q (w 0x5341f18ae106fe 0x43c27d80a5135a 0xcd43d688150c2a 0x279c580870b0ef2) (w 0x1bc26587a50f42 0x25c423689bd059e 0x5bc4e5899302a2 0x272401886030236)) (q (w 0x101c1a5406f9266 0xc3407a8d0b12b2 0x182c16582df02fe 0xccc29381c908c2) (w 0x7b444188370252 0x2c8c03788a303d2 0xc44e486030ae6 0x4b4765406f8236))) (q (q (w 0x1432052c1870312 0x12540e88a6b031a 0x1e7c303822b0e56 0x205c23387c10fc2) (w 0x2484185862b03fa 0x4e42cb8a87009a 0xb44de8957136e 0xca026c3470556)) (q (w 0x20dc22d8ac50326 0x202c3d681030b06 0x9944d6804d1692 0x228c1a3899302a2) (w 0x27243018095014a 0x8a41db84cc8067 0x27ec17c89db0d92 0xb8a066c75513ce)))) (q (q (q (w 0x256407e818104da 0x1d3c742818902d6 0x264c0a88b49019a 0x2944518347059e) (w 0x2724301806f012a 0x220a066cb230062 0x1e7c0f4848d1512 0x26dc31589c9009a)) (q (w 0x54413289ad019a 0x25405288a31326 0xc44e4860300de 0x12d41f8404d9646) (w 0x79203ec07d0a92 0x1c340fd8ac306a2 0x18403e884b0a46 0x3a140c4816b12b2))) (q (q (w 0x180c0528265030e 0x28b4030c9c90d42 0x1bc04a804d1396 0x1364998b230062) (w 0x260a037c24d01ed 0x3a8c4ac407d814a 0x294138808b1d96 0x272407f8be68117)) (q (w 0xda401e81e4814b 0x13cc1cf40cd86ca 0xad431e81e303b6 0x3662cd81e50d5a) (w 0x326422b845303c5 0x42c06680d906c2 0x10ac090812500ba 0x278a02ec6030b36))))))) (q (q (q (q (q (q (w 0xf6c2d140d988c2 0x131432e86cf11ea 0x276c3638c27021e 0x279c4fd843d0eee) (w 0x1ec417987c30136 0x20dc4f687af0f5a 0xd840f2829101b2 0x15cc0a089bd12ae)) (q (w 0x2944e589c902a2 0x228c0a9897108da 0x2c8c018899302b2 0x196c30d874481b3) (w 0x26c19a86330dfe 0xc0c3d787b30fb2 0x20dc07b89ed03e6 0xae4165803d049a))) (q (q (w 0x25c423689bd12ae 0x1dc322817e81eb 0x18cc1ab407788c2 0x1eb467e809b13f6) (w 0x20dc4f681f30f5e 0xcfc092826b00ee 0x255c44180f501b2 0x11b40a88603137a)) (q (w 0x5344d6815b02a6 0x26dc0ac88a300ba 0x264c05289cb13e6 0x2c8c2b981411392) (w 0x5fa06cc9710062 0x4a4450811b8496 0x228c06c83330a4e 0x504591899302b2)))) (q (q (q (w 0x24cc01889c90c06 0x1f45f340d9809a 0x2540188993005a 0x13406c807d9646) (w 0x1cfc21e87ac809b 0x227428384ff0b06 0x366236853b036a 0x3ea08ec12503bd)) (q (w 0x6d428384ff068a 0x14ec18c831b01b2 0x238457f40d988da 0xd60e6821f006a) (w 0x4a44508ecb0235 0x101c5ac40fb9646 0xc3407b8d0b0562 0xb2c16f80a702fe))) (q (q (w 0x1eb408140a788c2 0x29c0ac880b106e 0xd407d88a3068e 0x220c09481cd0392) (w 0x26f44ab84fb01b2 0x15cc02683171646 0x26dc01689830a76 0x272c018899313e6)) (q (w 0x42c08c40a792e2 0x18a433183a90226 0x106426384cb068a 0x2c8c4ab880b05ba) (w 0x27cc4db802d1306 0x14ec0878971087a 0x264c4fd8e071146 0x3ada06cc9e70062))))) (q (q (q (q (w 0xcfc04d86c90352 0x3d403b8361106e 0xc5c4de89571106 0x10844cc802d1306) (w 0x41c4d6853b021e 0x3640a0805d029a 0x381c45187af0f86 0x26dc3d689e713f6)) (q (w 0x11b4591857313e6 0x18543d98335009a 0x264c4e58971014e 0xd407d405d8062) (w 0x228c02e85270252 0x1eb44f389fb1c0e 0xc5c59180a70c2a 0x26dc0168983009a))) (q (q (w 0x272c018899313e6 0xd649989c912e2 0xcfc17c81ab03a5 0x1a1c3ad872b04a6) (w 0x16041d889b70f72 0x5444518b4b150a 0x26f407f80a502de 0x25c423689c91266)) (q (w 0xc644c98a0d09f6 0xb3c6c088830636 0x1af45168c591266 0xc4301804d062e) (w 0x2c8a01ac0351392 0x272430180350116 0x7b4019405d8062 0xc402e88a3106e)))) (q (q (q (w 0x24cc01a8b2300fa 0x17c11340339396 0x3a141b0817106b2 0xcc1658ac502d6) (w 0x1740268317012a 0x272430182651646 0x182019c0350062 0xcc4e486e3012a)) (q (w 0xce01880351646 0x268401ac2091391 0x31ac14140338066 0x27cc43a404d88f2) (w 0x1fa02ec87f110e 0x11e41e8406196d2 0x28ac01889950066 0x27cc635828c80ef))) (q (q (w 0xcc01880df08f2 0x49203eca2b077a 0x22e06681e10662 0x18403b807d00c1) (w 0x1f6010803280ef 0xbec41f407780ee 0x1a84298853d0646 0x1f3454c8e908137)) (q (w 0x284c3d6835313ce 0x178404d8a850b06 0x13623686a1009a 0xebc2f08d7f1509) (w 0x134424892d080a 0x37c23686a108f2 0x13603b80310066 0x7a457a808b107d)))))) (q (q (q (q (q (w 0xcc36f804d03e2 0x1f7c134404d80ee 0x2a1454685310f5a 0xebc35086df0d02) (w 0x53c437409b8bc2 0x11e443f883d0136 0x26e019803101be 0x7d4432808b1035)) (q (w 0x13441e809b03d6 0xef403b80330dbe 0x2182026c06100fa 0x2182030c07d05f6) (w 0x13403040778042 0x28ca026c04d126a 0xbec49a80330dda 0xdc45d406187ae))) (q (q (w 0x18401980770066 0x84428404d809a 0xb40e082ec80c3 0x15cc01883df01be) (w 0x584429407d8066 0x13603e804c8117 0x18a03ec0df1329 0x26e19985270dda)) (q (w 0x18a052c4791372 0x280c053c3330a4e 0x33603e89f307be 0x26e066809b12e5) (w 0x26c4e68a15014d 0x68c0a4409b814a 0xf7c03b8973114a 0x1b9c0108d8100ea)))) (q (q (q (w 0x1f402680a50136 0x1da026c0310066 0x13400b86ed0dee 0x2c4c03040178066) (w 0xcc03e802d002e 0x11dc13040178062 0x125c00f80028063 0x1ddc4e787350d96)) (q (w 0x1eb43d889e70092 0xebc56d85830082 0x53c542846d0bc2 0x844274003950a) (w 0x86010883e803f 0x3062019c2fd002d 0x5a012c071004a 0x10601988490602))) (q (q (w 0x24b2024c5650691 0xea46b9404d8d16 0x1d6176898480e3 0x1ba03bc2191329) (w 0x4430406f807a 0x33c493409b9092 0x29e55289a2814b 0x30ec66081f70e7d)) (q (w 0x1b3c23540cd95ae 0x2d2470840cf94d6 0x1de03b898881b3 0xc203ac07512f1) (w 0x198c20b403188fa 0x2594016896281bf 0x3c03d80c481eb 0xc6018823718c6))))) (q (q (q (q (w 0x261a03dc56502ad 0x59c00740c58026 0xe6c11c8565023e 0x29f425e85130a52) (w 0xb414540fb8932 0x41e3b2801681ff 0x5941258ac9001d 0x24d204ec09d02be)) (q (w 0x10417e80198032 0x5c7938017020e 0x27604e80408217 0x42e0858297002d) (w 0xdb412c839b0125 0x24d2049cb490786 0x44e01980170096 0x46600b8033014a))) (q (q (w 0x21ba083c113020d 0x248c4488ce11ab6 0x5c0838055126a 0x10401981190216) (w 0x41c0498926820f 0x24e02081130066 0xcc04989bf0531 0x58c26480d6820f)) (q (w 0x8043918a2681af 0x150c19c8ac9103a 0xec22d80d71122 0x96454583f706fe) (w 0xf0c6698925014a 0x6c07c80951692 0xcc08384c3009a 0x5c2de810b0126)))) (q (q (q (w 0xbf4149403b8082 0x24e0f980cc809b 0x274026c04d002d 0x12641c6804e813b) (w 0x7a42a18d51124a 0x274065886f1122 0xcc49b8041012a 0x13e00b804d0022)) (q (w 0x1a3c2a184fb1a21 0x22404788910976 0x12640ae805519c2 0x24dc020804f0036) (w 0x5c02680110066 0x5c4e98033126a 0x24a200bc03b0066 0x10401980170032))) (q (q (w 0x2d3c07d4017809a 0x6e00b80148033 0xf140de40339dca 0x5c1cc82eb0446) (w 0x1d1404981008077 0x18ac20683bb1d7e 0x20043da87f713f6 0x10623687ff066a)) (q (w 0x3da026c42b0109 0x2dbc041404f807a 0x47c29440558302 0x5c0918137001e) (w 0x2164020868e810b 0x12fc41e885b0142 0x17ac424801110c6 0x13400b803b109e)))))))) (q (q (q (q (q (q (w 0xbbc1f986fb0be6 0x215400b819b042e 0x136019801b0136 0xc1c29880530ec5) (w 0x185c01e82330fce 0x1bec6ae8c2b01ee 0x66c17382d30cee 0x2242029c017042e)) (q (w 0x14c27d80850162 0x21bc02580a50932 0x4dc00785eb097e 0x11b40cd874305de) (w 0x5c10b803b1246 0x24b42158e7c8113 0x7c404486290c56 0x19dc0078bc71252))) (q (q (w 0xfcc37d82e7026e 0x21bc0cd874305de 0x13417f8217014a 0xcc25f804b0036) (w 0xbfc149404d802e 0xcc025804d10a6 0x27c52740338036 0x214451404d9846)) (q (w 0x272c315840100a6 0x12644db812f038a 0xec4b8846d1266 0xac177813712b2) (w 0x5c10b819b0812 0xe6433687a88077 0x14e00b8177042e 0x12fc44181f10075)))) (q (q (q (w 0xcc00d885f1392 0x8244d0403b802e 0xcc4e4803b0113 0x4144f989708077) (w 0x16f401d8993002e 0xcc4e480890066 0x1bec02a8958811f 0x87c42085ed0e86)) (q (w 0x166c10b842b01c6 0x15600b80331392 0x28b40cd86fb0099 0x228c00b89cb1392) (w 0x85c00185310a7a 0x26dc047897112ae 0x12fc44181f11326 0x15401d885f1392))) (q (q (w 0x5c01981050036 0xe01989c90112 0xac02982b300f9 0xc23c89b907be) (w 0x273415380028067 0x1bec59840338066 0x5dc01dc0170336 0x5c0018033042e)) (q (w 0xce1f985b48007 0x218a026c01b1091 0x214a029c017002a 0xc9a02ac017002a) (w 0x8cc0414089802e 0x6c4046800f01ee 0xfcc16a82d30242 0x88c044819b05ce))))) (q (q (q (q (w 0x30aa041c017042e 0xb9c08f83271cae 0x185c41f85af0222 0xcd44398c4f107a) (w 0x1ffc315804113f6 0x11b434788590fee 0x20c42781bf04f2 0x14c18280a1042e)) (q (w 0x6c02a885b0026 0x217a029c0170006 0x5600b8053002a 0x24413e82810065) (w 0x2142019c017042e 0x54001801b005a 0xcaa029c2ff002b 0x9d45354083802e))) (q (q (w 0x244019804e811f 0x444173808105a6 0x5c11182170b5e 0xdfc0ea89d28067) (w 0x21bc1008b831aa6 0x209c0fa84730066 0xa1c10b82230672 0x24942b9801502e6)) (q (w 0x14e00b800300a6 0x104457880830061 0x66c4e44093802e 0x36ac1bf824f07e6) (w 0x20dc15187af146e 0xcc44183390a0a 0x88c10b80031306 0x2560298015002e)))) (q (q (q (w 0x15c07580a904a9 0x14c462e8cb70752 0x5a4700811f09be 0x260c01689930222) (w 0xc13c812f0df6 0x66c173867d12e2 0x27600b82171392 0x16e204fc1eb0801)) (q (w 0x7c401c8b111b26 0x274441813b0a0a 0xb54315809f1146 0xb9c4db812f1396) (w 0x9e417282ef07e6 0x5cc2b982170336 0x25c42368933002a 0xb44c989c9012a))) (q (q (w 0x5c02980031306 0xbe01782ee802b 0xe600a800300c1 0x5dc00b8003005d) (w 0x22a017c017042e 0x14e34685f9005a 0xcdc02d81250041 0x18ac031836b09f6)) (q (w 0x267c376819b0182 0x11b400b8283064e 0xe400d8053003e 0x7e00b8305002a) (w 0x2612010c02d00f9 0xc10b81770076 0x17e40104039802e 0x16ba010c0150072)))))) (q (q (q (q (w 0x178405e4053802e 0x18444b9810903e2 0xec0ff80170c56 0x85c017803900a6) (w 0x28b400b800302ee 0x85c39685010d1a 0xe600b800302ee 0x8401c803b1371)) (q (w 0x5423c821702ee 0x5600b801f0142 0xba200fc01705cd 0x5c1774021802e) (w 0xee00b81348073 0x4da02dc0170245 0x5c16a4061802e 0x22e00b82d280c7))) (q (q (w 0xfca04ac0170335 0x5c208409d802e 0x2c600b84348153 0x116205ec017099d) (w 0x5c31d40c1802e 0x35e00b85ee8197 0x195a071c0170c85 0x5c34140eb802e)) (q (w 0x3ee00b86fa81f3 0x1c52082c0170e1d 0x5c36a4107802e 0x42e00b81b08213) (w 0x12fa088c0170649 0x5c3a14113802e 0x2e00b800a8233 0x69a08dc0170be5)))) (q (q (w 0x5c0fc4121802e 0x4a600b81308247 0x612095c017042d 0x5c006412d802e) (w 0x4be00b8250801b 0x30a098c0170611 0x5c09340c3802e 0x3be00b80ee824f)) (w 0x9ac0170659 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980385847),(1,1876181),(3,9150539877012153483289),(4,8560127016499953066036),(5,2072801),(6,16980000916),(7,9798992004),(8,17114521721),(9,17114497145),(10,1876065),(11,53),(12,9335020892328396316820),(13,153),(14,16711868617),(15,12617924772),(16,12617924756),(17,262470492258846274375459053589),(18,99135754568056222425227269),(19,124521868339641412000743429),(20,1585320400315981849),(21,16711983319),(22,712789),(23,136904567226556),(24,8043685741927584645265),(25,15369576605),(26,16644841592),(27,16712016073),(28,12617810068),(29,14295474325),(30,1450159),(32,62642445429858548473012516138407878685),(33,1144037465621373086),(34,9150296699128104083511),(35,60452120854490119932747830),(36,9076766473647597805703),(37,139102516093015),(38,442392),(39,12483698860),(40,936845489248239751),(41,1548445),(42,14362001432),(43,74961887246232402982731828),(45,14295408787),(46,76775275948608552878923804),(48,14295408773),(49,1466515),(53,4685909887871848267808),(55,1523889),(56,1108003720128544839),(58,14227865684),(59,14362083414),(60,9799082121),(61,122609976574111),(62,16711860310),(63,15033171992),(64,13490004103),(65,139100771573917),(66,9335047915026477473941),(67,76472122102469014796402828),(68,2064408),(69,1532083),(70,13490077833),(71,500913258488159020521642916801049138675749),(72,127555161325704),(73,9335020885728507961489),(74,2072765),(75,1071961176664227982),(76,1008889887535661111),(77,15100739608),(78,15235252388),(79,38387195238936808475844633),(80,67),(81,1044962118955237511),(82,69277353426998),(83,123153423269975),(84,118208171581587),(85,9335092927380164173956),(86,116556353404953),(88,1153060609405518012),(89,4203863350979798868713107732818927190660366368),(90,13909417045910591504431),(92,38387232159458101148966982),(93,1134990678645547041),(94,881516073602302200815576326212),(95,15089787958355189424134),(96,126037453139026699012972612),(97,1351813),(98,116556689252436),(99,126459138875465),(100,5679688767733557450794167292837908),(101,1153031460601708560),(102,8215247437653889348809568934952989),(103,4103486858385460435806502781271592207036809233),(104,139104932864215),(105,3991983132392807325053002493891056829720879148),(106,5152346093858843145334888935702560),(107,12617924741),(108,1071983719337238694),(109,7748692595648605558154338106941508),(110,9445872513899270996140),(111,59152755433118627947042482677159936036),(112,4422080338314117699579800034803847),(113,8117526774614171222150),(116,38387232159458101350293583),(117,118211795820677),(118,139102583201817),(119,1153058408100331673),(120,38387195256960552834220063),(121,4543754984059695882088566936969352),(122,117661972889672),(123,12483674284),(124,16577429652),(125,16577429668),(127,83571004596248),(128,911157118285257446600089124880),(129,1585336894332592145),(130,684629065969401880),(131,12617752723),(132,16979828883),(133,1044961022799585413),(134,139100771573907),(135,1720444882952609847),(136,1153060607593136293),(137,16980287645),(138,250093207855174734044971270217),(139,12987079838376688607261),(140,14295728275),(141,117107988676632),(142,8191129075284660371588),(143,118211392823431),(144,16913186937),(145,138552760508550),(146,12819202207),(147,1417381),(148,10537312390),(149,1876133),(150,17114833101),(151,15235252372),(152,16845865108),(153,31435650401709160040792096),(154,609133602644400985754874142877),(158,6653437518339196800118881595760708),(159,252565763055637102942576877574),(161,14647012062339038109700),(162,8412616101108034379800),(166,1117018059967373385),(182,117658348617879),(186,9187478466036428816584),(192,15503515783),(199,13490069641),(203,38387896264764402701041726),(204,13134568225872584286281),(207,76473708391844515706314833),(208,12987079838375883300889),(224,139104932864213),(227,8523395679382683246727),(235,1004416528169443464),(243,7221384601927126756510013545693188),(253,9445872513899271127228),(256,954848889419833398),(258,2150158273188931589491075288940550),(259,886463600268567790120465973320),(264,1139536064412590180),(269,314470019017617731374547206164),(272,38387896246749454301323311),(273,15638241481),(274,127555161342088),(279,7261830583424462606339795862274054),(280,17614339990118186069326309215617474566),(288,76473782489603825087250604),(289,15637815461),(290,104466222629009),(291,103365905580191),(294,1450157),(303,15790984941429569863750),(304,14631420108),(305,1121518367771648213),(307,881516070503235683983752314957),(311,968384434159108228),(315,96766150369317),(317,314473645684251962642765398038),(321,16710942744),(323,8265096218104245985334),(329,14362288182),(332,16913187028),(337,1585320401322582033),(340,1071984270166794375),(356,123155503849568),(357,1450129),(387,96768164659336),(389,15237582618668124790806),(391,138003139313814),(392,16712007895),(398,15089819494548301324294),(400,125351036878872),(404,116556286443604),(407,1040449722094067847),(410,3481969),(412,127556839047313),(413,38387896215218206508572701),(414,386283236751391287641543245848),(428,139650795937950),(431,3579060206902842753046),(455,11953868503918762827785),(466,1026932878649892996),(476,4259615213976105129298435426925399016731066374),(477,1720444884026351671),(492,67405547471320955692974104),(495,16913473632),(496,16913465369),(501,1135030266232430748),(509,15053020595190753755202),(518,13909417045911195484207),(521,1585320401457225760),(525,881489780646695517812570234948),(531,1860056472005361726),(537,34897321348528111394905332454234348476499594002478),(539,13208337187768711651407),(543,886471457437845056170932953120),(559,15348177515266009800772),(564,12986944723789791100945),(572,2040039),(621,122060220711062),(660,139103053717710),(665,3579078225696647258134),(675,38387453493361539474243616),(712,74959894709606876525109329),(740,314470019017608721424500105241),(749,8486529178192438960152),(786,130307430383788),(791,111234310058350045316292653),(805,14094159218871219626033),(810,1720444883154100286),(852,125359158239381),(871,32946955232168386186657838),(896,1842008532686258180),(905,8412674679794329354372),(908,14499618272979467206722),(911,3547417),(917,3547423),(941,3547447),(948,3252549),(949,3252551),(955,3449161),(957,3514697),(961,14610298737421724516418),(968,8486204919017993150497),(971,3514709),(980,16712122569),(986,3514721),(993,3416421),(998,3383655),(1000,3449191),(1010,122060220711091),(1011,33249445004549917436936224),(1029,15237582613719651172374),(1075,76473819473160116897390712),(1112,13208413748962578186278),(1116,13577290084191100600337),(1119,13208413752811003355174),(1129,9150287705672744869909),(1132,1612358492500041798),(1185,125352446599222),(1189,1026930674324283446),(1237,267426484283635819374929559620),(1261,1720444882952806462),(1264,33249445004552116728627268),(1267,3383639),(1273,572013784035156041),(1275,1914090322020597840),(1277,3383679),(1281,17249017952),(1290,17249017982),(1294,13208337187768711438383),(1295,3137889),(1296,38387896242242555669512224),(1300,13577348634285194215472),(1302,17248010360),(1306,13134550210373355077668),(1307,3416405),(1321,999917328266420359),(1333,262470492037476332793191841836),(1342,120960709206164),(1347,1720444883556876350),(1353,1026904286045216792),(1400,1139531116677685405),(1403,1657421977034227792),(1414,1585320401457225757),(1430,1010265461440143036156815343645),(1432,139104933036264),(1436,1720444882952634419),(1438,12544222866021097381908),(1441,15906668685),(1444,15638257865),(1447,1139528917520589001),(1454,12986944728737324965905),(1468,702645110458204181),(1469,1585320401456799761),(1473,3579051200253008257049),(1474,1720444884832018526),(1484,38386973864499874327928857),(1526,13208364209916567396390),(1530,1117003217701371920),(1535,9150490364358582894712),(1545,1135032463845400645),(1555,1720444883154198590),(1564,1531277205727518788),(1571,314466089898014508338383159316),(1575,14093884489946423025695),(1593,9150296699128104362079),(1605,6896281739058667973788143892611076),(1611,990910129817288852),(1612,139654017433777),(1619,1720444884026376251),(1620,76170591758968490734878868),(1626,257520848090832965900827885576),(1627,9335169515514481582200),(1633,119688342092277903713206338),(1647,29319919527918515347783700),(1650,1932097572764876832),(1657,1067478469435760772),(1664,12544240884268098854917),(1671,1585320401457348681),(1673,2576128490155799620174094440783916),(1674,12101532526851450413073),(1684,2089209),(1691,544988887534608416),(1698,1585320401322614801),(1704,36573843403010710727557149),(1705,4464580493531446640672),(1721,1108003720128938134),(1723,16980582615),(1729,120960709206212),(1741,8228180212511533465736),(1742,120960574963845),(1749,12544222866020157857817),(1761,8781695141208057897161),(1790,138003609215111),(1793,25233924197),(1805,206716307021897),(1851,12544240880419607224340),(1907,139646433435673),(1934,13134550211474074664996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722111 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xc82004c0170011 0x5c02b4137802e 0x4a433e81c6802f 0x8202bc039003e) (w 0x5403f402180a6 0x88c085813a80ff 0x2682019c0030066 0x18c019802f05fe)) (q (w 0x25404e8039003e 0x1fc0b980150256 0x222017c0151346 0xce17f802f0002) (w 0xac01980011391 0xf7c4e4402b805e 0xc00082988067 0x260a000c02f0056))) (q (q (w 0x2c49a4003818a 0x5400089290017 0x3ac529800e8003 0x5408f83d8802b) (w 0x645a7805b0236 0x16c03d80148057 0x3a00ac019169e 0x43a00cc05b00c2)) (q (w 0x91a017c583143e 0x44c044405b80a6 0x400d8a9280c7 0x404a824080f7) (w 0x12dc6cd852880ff 0x3e407d812700fe 0x2346b984db061e 0x3ac04a811904de)))) (q (q (q (w 0x3dc2298096818b 0x1a8c3528dfd0ade 0x49c183409780fe 0xaec45c410b849a) (w 0x206419a86cf14d6 0x204c0c684310522 0x9ec2b780f703ae 0x37f435d835d0d8e)) (q (w 0x25c34d86a30d4a 0x13ec27f850700fe 0x216c09b80a10d7a 0x20fc0f48543012a) (w 0x4ae000810b0036 0xc5407b803d06c1 0x42c13787e51bfa 0x3ac00780c500be))) (q (q (w 0x46428981a5011a 0x3da01ec015012a 0xe40458243056e 0xfdc1f886a9001a) (w 0x14a401e844708a6 0x1641378015012e 0x3c062805f0216 0x25408c808d01d6)) (q (w 0x4ac672403d8002 0xd6434786251002 0x1ec0a0805f00b2 0x23400780c5007a) (w 0x46435e80eb169e 0x1341a38543012a 0x18c41e883f03d2 0x213a03dc0010036))))) (q (q (q (q (w 0x150c0f4807b1a6e 0x6c031883d107e 0x9ac05a8a6a80f7 0x11b45868655184e) (w 0xb2c1b0833f024a 0x2840878b5d1032 0x27ec04a801b10b6 0x1a3c40087b50fee)) (q (w 0x2d60938124812f 0x3c07bc0c30071 0x46e08c811b021f 0x10429881c710b1) (w 0x514427868f012e 0x46c026807b0056 0x216c0508089012a 0x6c031883d0932))) (q (q (w 0xae00d88510002 0x2dec59682a1017d 0x1ed40e986c90caa 0x1fdc400872b13f6) (w 0x380c0f585431006 0x24ac497889110de 0xfc0a0833f05fe 0x2d3c00780c5007a)) (q (w 0x44c05086bd01d6 0x10600080950232 0x44c02082ff008d 0x10fc1dc404187c2) (w 0x3da023c59711b2 0xaa031c00f00c2 0x18ac117407b85fe 0xfc0e3892d081a)))) (q (q (q (w 0x43fb87cd1256 0x3c03080e2812f 0x13ec0668739012e 0x20042988d530f6a) (w 0x7c470d8d3708da 0x46443789231296 0x24d404a8113002a 0x10403d892b125e)) (q (w 0x401584990142 0x10607d8134801f 0x2b2030c129021d 0x82007c02b001e) (w 0x46403140218076 0x6c00782c88057 0x18ac06c8858801f 0x22c2031c6290036))) (q (q (w 0x4ba03dc635040a 0x6045a48dc3020a 0xbe40aa807b10b2 0x197413380630452) (w 0x1b1c59c89db0c52 0x1f344fd8c4f184e 0x1fdc3ad8a370f86 0x28434788030ff2)) (q (w 0xd1c2a1885b026e 0x6c41e805307ae 0x400d8a930002 0x3433d8dc280c7) (w 0x176c07e80890c52 0x354462385470bae 0x6c031850503d2 0x18e00083470a86)))))) (q (q (q (q (q (w 0x1b1c06084fb0835 0x2243e189fb012a 0x1a3c1c287f90fee 0xd1c0318145109e) (w 0x409b801b0a86 0x8a4085805a80c7 0x11cc32c88bf0572 0x23401888190c56)) (q (w 0x6c0548af10106 0x402018c001026e 0x35141dd80d3086e 0x14143158a1d0c5e) (w 0x21642cb8031107a 0x18c41f885b026e 0x1fe43e183d70036 0x1ed43fb89fb0f9a))) (q (q (w 0x1a3c3ff83351002 0x2bdc11240318002 0x2d2415481810c52 0x23440c847300c2) (w 0x6c04a80a90126 0xce405a836080f7 0x20f4282833d0596 0xcd40188b4900f6)) (q (w 0x18c41f868f0ffe 0x22454980950036 0xc6000801b001e 0x664315864b1451) (w 0x1c643b6846d027a 0x13ec281841b01b6 0xcd404a8c39017a 0x28dc3e189fb0ef6)))) (q (q (q (w 0x1fdc40087ff0112 0x213c34783850ff2 0x4dc42d8031028a 0x4050800f0036) (w 0x42c02782248063 0x20c04680610302 0x13e5a480950152 0xc2031c13f1ced)) (q (w 0x2d24051403185fe 0x11c413892d0596 0x27ec3da84130206 0xfc3fb88010f9a) (w 0x23403089431c06 0x28404a892f07ae 0x408485431256 0x129400d828680f7))) (q (q (w 0x21bc4a18d50811b 0x7ac2a1808d00f6 0x402689351122 0x7d4234804680f7) (w 0x184413892d007e 0x24bc0548093009e 0x250c04a80a1009a 0x1ed43fb89fb0f9a)) (q (w 0x44958e031002 0x2d240938090808f 0x2cc1b0892d024a 0x209c33182cb031e) (w 0x21bc1518b3d03e2 0x1ed4023820116f2 0x380c3fc8801146e 0x2541438943000e))))) (q (q (q (q (w 0x1ec050892b126a 0x6c018892f009a 0x1e000800f094a 0x89409380c30155) (w 0x35c09d400f8122 0x6c045810d001a 0x2d240074031812a 0x6c0038098801f)) (q (w 0x152003c0071252 0x1c493800705fe 0x11e034817c800f 0x1eb2026c0071391) (w 0x2d242c089b7084e 0xd7427d82250b22 0xcfc04a80dd0d72 0xb2c02840558002))) (q (q (w 0x684081845b106e 0x8c2028c01b10be 0x74c32a8a870536 0x1d6c39589fb05f2) (w 0xd1c02887b90f5a 0x217c4de8957028e 0x27da028c03f0036 0x26dc3d985d90c56)) (q (w 0x228c0cf804f0b06 0x1ae430b8b4300a2 0x24cc4c189ad09f6 0x25408480610226) (w 0x146000869b0cc2 0xfec02d80450ca9 0x22c093838b00de 0x27ec00680390956)))) (q (q (q (w 0x1eb407e831d146e 0x1442bf8cdf0f5e 0x6c42f89bd12ae 0x44c49989ad1306) (w 0x2540848061007e 0x36000869d0cbe 0x7d44518093106d 0xe600d885f03d6)) (q (w 0x5a408e81270081 0x3429885431146 0x42403080050072 0x18ac031400d812a) (w 0x27844d5879708be 0x106c30b87c90f86 0x197c32e869b0d72 0x47c6394041870a))) (q (q (w 0x10427d8cb7022a 0x344b8814d08da 0x217c4d089ad0cbe 0xfc08989830036) (w 0x424003899300c2 0x36000804d012a 0x116c41b82cb01c9 0x74c0d08103016e)) (q (w 0x205c40a872b0f6a 0x217c0a383470d8e 0x28844db40418036 0x104451819f009e) (w 0x144998bff0072 0xe604a810900c2 0x7ac65a80670081 0x106236801b10be))))))) (q (q (q (q (q (q (w 0x16c0578127010d 0x2bc408f806f04c2 0x53402088a30106 0x26b401c8971070a) (w 0x44c49989831342 0x404a810900c2 0x15c09a86008073 0x47409380fb0012)) (q (w 0x228c041816900de 0x3401c85310a86 0x264c4d08061000a 0x1340848095000e) (w 0x1b401340098002 0xfec380837f106e 0x6bc4fd83f101c2 0x82c27f85070316))) (q (q (w 0x1bc21880fd088e 0x7c19d827b0d8e 0x1a9443381311bfa 0x15433b869b0d46) (w 0xd6402f80590c4a 0x2041e2803d018a 0x26f44ab86bd169e 0x26842a1888303e2)) (q (w 0x51c04a802b007e 0x24cc1a3801b10be 0x272006c0011146 0x1f0c4fd85950866) (w 0x1a2c1e781810baa 0x18cc4db87af0f5a 0x684035802f0c52 0x53423680d5013e)))) (q (q (q (w 0x24cc1a3800d12e2 0x26b44ab86bd0056 0x217c44181f1012a 0x268445185430036) (w 0xd1c5cc400d8002 0x150c00689831266 0x6c42f89a11146 0x3e4024400d9106)) (q (w 0x7e24c80850a52 0x16943198631011d 0x1ae41c186170fce 0x1a6c32e869d0836) (w 0x1ecc19a87af0f86 0x322013c46d0b06 0x175409782f301fa 0x1a2c1e7832f0302))) (q (q (w 0x288436189b70c52 0x1c7c4fd80270d8e 0x160c01787b90f5a 0x7c44d689bd12ae) (w 0x7c00a897108da 0x5f2013c0010056 0x1f340a188d907b6 0x1f8407e8cc30e3e)) (q (w 0x325c1c183890fda 0x185c67989e10ca2 0x165c236869b0d72 0x138a01cc0010c56) (w 0x19ac0378049002e 0x185c36786b90606 0x5e0e38169012a 0x1f843e682f117d9))))) (q (q (q (q (w 0x88400b8651032e 0x71c4db862b0072 0x9c29885350a7e 0x25c40a6846d003e) (w 0x12640158015000a 0x2544d689bd12ae 0x24cc00d885f03e2 0xbcc02340158002)) (q (w 0x28dc41b8d011916 0x1ebc31882450e3e 0x15fc10d833f0f72 0x217c0f889bd1732) (w 0x428289ad0036 0x3e00789b6802f 0x330c5fa876b040e 0x1f343d780290546))) (q (q (w 0x26f44ab878f146e 0x14fc00d885f135a 0x3a00fc00107ae 0x1f340be820700ce) (w 0x26b43dc87ad0e3e 0x41eb801b10be 0xa1407d84dc801f 0x1644073812503b2)) (q (w 0x116c41b8bf5048a 0x1dac00785850546 0xe2c246814b1986 0x36ac68084ad1916) (w 0x7c44de8957003e 0x14144d6801b10be 0x5c29f853100de 0x404a89931266)))) (q (q (q (w 0x11b41c28b82801f 0xc4469800f12e2 0x26b400680151306 0x6c42f89931342) (w 0x1c0048883009a 0xfac0ba40078002 0x49c079400984c6 0x14c054805b00f2)) (q (w 0xec389400d8596 0x26ba007c0010932 0x329c06740158002 0x27ec3f58d13143a) (w 0x1dec29a853f0f9a 0x1cc68a8cb50ee6 0x186430d80bb1072 0x270445289e1001a))) (q (q (w 0x27c00a8597070a 0x24d4315801b08da 0x261404489b90142 0x144b980c7001e) (w 0x11e4029810700c2 0x160008007003a 0xea444281f10265 0xe9402181691ae6)) (q (w 0x36746c1801906fe 0x126435e868514fa 0x3600080090a62 0x1ed40b4807104bd) (w 0x343c2b78ca90246 0x3427d83eb09da 0x126435e86850112 0x25cc4dc80090a62)))))) (q (q (q (q (q (w 0x7423c83110bae 0x2212004c005000e 0x44c28c131706 0x244b9846d0112) (w 0xf7c003801d000a 0x1f40038d77000e 0x3fc42f4005800e 0x2609089c8800f)) (q (w 0x26ba006c2931265 0x3e00089ad0422 0x2e200ac9f31259 0x3bc42740178bb2) (w 0x3c7200cc699006e 0x20443e88bed04ee 0x18ac29d841b170a 0x7618587c10bb2))) (q (q (w 0x74011838f02f9 0x1e0c41b87690596 0x20427d850716f6 0x25c42e4871d0f5a) (w 0x18ac2ec80e90616 0xac252853b13e6 0x14cc4de8957012a 0x44c44181f1029e)) (q (w 0x13ec03f401d8096 0x1bc2e483fd0d4a 0x89408586291932 0x1af45a480810552) (w 0xe2451a401f8302 0x1ddc0f384c7004a 0x1eb43d887c313ce 0x11b40a685830f5e)))) (q (q (q (w 0x744db801f12e2 0x254015853b029e 0x44c44181f1137a 0x2400680010096) (w 0x142618007001e 0x27cc00c40078036 0x2604482830dda 0x116c44281f10b05)) (q (w 0xea433883f70042 0x5c3d48037031e 0x27cc4d789731072 0x429d800916f6) (w 0x1941588110801b 0x13ec1d4830706c6 0xb2c03c816d0452 0x73c0788117002e))) (q (q (w 0x32c4b4882b00ba 0xac08c80b10f52 0x3404a86ed0226 0x27cc18587ad16f6) (w 0x6c29d84c30d7a 0x4004814f08f2 0xd1401280de801b 0x202c3bb81e7098e)) (q (w 0x1eb43d887c313ce 0xd7c2c1802f0f5e 0x14cc4b585d708da 0x21fc3c887a91662) (w 0x25437681130162 0x344dc89a71366 0x6c29d80a1029e 0x26000800908f2))))) (q (q (q (q (w 0x1bb405887a91245 0x540008935012a 0x1400384790012 0x130c0768298800f) (w 0x2600d802d10a2 0x2c407a80371661 0x260c19486ed13e6 0xb414c80950012)) (q (w 0x400380050986 0x2540588694800f 0x268c4d08a030013 0x40038005014e) (w 0x26c17f800a800b 0xd2003c0050036 0x15cc003803301a2 0x142b98077000a))) (q (q (w 0xd40e080748017 0x142b9802d0066 0x218a002c0070016 0x1e00288530022) (w 0x6c4318ee71395 0xbfc003400b800a 0x1e002801b014a 0x44003804b0241)) (q (w 0xe00280030016 0x254350812d03f5 0x2c003ca2d1392 0xe00180050002) (w 0xc2528013000d 0xe00280010016 0xc50a80091399 0xc69480050002)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  intro h20 h28 h44 h56 h58 h59 h62 h64 h80 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722111 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R Z2694 u120 120)⟩,⟨⟨Z177,Z3955,Z177,Z177⟩,(R u85 Z1106 85),Z2055,(R u121 Z3026 121)⟩,⟨⟨Z463,(R Z4033 u20 20),Z463,Z463⟩,(R u28 Z1410 28),Z2336,Z3327⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4119,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1723,(R Z2459 u64 64),Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3899,(R u1 Z43 1),(R u1 Z43 1)⟩,Z929,(R u101 Z1935 101),Z2797⟩,⟨⟨Z267,Z3974,Z267,Z267⟩,(R u21 Z1145 21),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨⟨Z492,(R Z4052 u91 91),Z492,Z492⟩,(R u96 Z1530 96),Z2371,Z3446⟩,⟨⟨Z660,Z4138,Z660,Z660⟩,Z1758,Z2560,Z3721⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3920,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,(R u37 Z1974 37),(R Z2854 u120 120)⟩,⟨⟨Z331,Z3996,Z331,Z331⟩,Z1214,(R (R Z2169 u108 108) u122 122),Z3231⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,Z1566,Z2391,Z3521⟩,⟨⟨Z715,(R Z4158 u62 62),Z715,Z715⟩,Z1797,(R Z2615 u59 59),Z3775⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3938 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u56 Z2019 56),(R u57 Z2925 57)⟩,⟨⟨Z402,Z4015,Z402,Z402⟩,(R u28 Z1302 28),(R Z2221 u108 108),Z3293⟩,⟨⟨Z543,Z4102,Z543,Z543⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2424,Z3612⟩,⟨(R Z774 u80 80),(R Z1842 u44 44),(R u56 Z2653 56),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z181,Z3961,Z181,Z181⟩,(R u85 Z1110 85),(R Z2062 u120 120),(R u121 Z3037 121)⟩,⟨⟨Z472,Z4038,Z472,Z472⟩,(R u85 Z1475 85),Z2347,Z3331⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4124,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,Z1728,Z2475,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3905,(R u65 Z62 65),(R u65 Z62 65)⟩,Z936,(R u101 Z1939 101),Z2806⟩,⟨⟨Z288,(R Z3981 u20 20),Z288,Z288⟩,(R u85 Z1159 85),Z2135,Z3155⟩,⟨⟨Z498,(R Z4056 u91 91),Z498,Z498⟩,(R u96 Z1537 96),Z2375,Z3458⟩,⟨⟨(R Z670 u69 69),Z4142,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1765,(R Z2567 u58 58),Z3752⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3924 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1036 u92 92),(R u101 Z1987 101),(R u56 Z2862 56)⟩,⟨⟨Z335,Z4000,Z335,Z335⟩,(R u96 Z1222 96),(R (R Z2194 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z519,Z4087,Z519,Z519⟩,(R Z1574 u32 32),Z2401,Z3533⟩,⟨⟨(R Z720 u80 80),(R Z4165 u62 62),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1808,Z2630,Z3782⟩⟩,⟨⟨⟨Z146,Z3942,Z146,Z146⟩,(R u85 (R Z1075 u69 69) 85),Z2026,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z406,(R Z4020 u20 20),Z406,Z406⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2285 37),(R u96 Z3300 96)⟩,⟨⟨Z556,Z4106,Z556,Z556⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2428,Z3635⟩,⟨Z781,Z1856,Z2661,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z904 u20 20),(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z185,(R Z3965 u91 91),Z185,Z185⟩,Z1129,(R u57 Z2070 57),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,(R u85 Z1490 85),Z2358,Z3351⟩,⟨⟨(R Z642 u5 5),Z4128,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1735,(R (R Z2486 u80 80) u108 108),Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3909,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z959 u20 20),Z1958,(R u56 Z2814 56)⟩,⟨⟨(R Z294 u69 69),(R Z3985 u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1169 85),(R Z2142 u58 58),Z3204⟩,⟨⟨Z502,(R Z4060 u91 91),Z502,Z502⟩,(R u96 Z1541 96),Z2382,Z3491⟩,⟨⟨Z681,Z4147,Z681,Z681⟩,Z1774,Z2586,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3929,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1041 u92 92),(R u101 Z1997 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z346,Z4004,Z346,Z346⟩,(R u57 Z1245 57),Z2209,Z3245⟩,⟨⟨Z525,Z4092,Z525,Z525⟩,(R u96 Z1588 96),Z2412,Z3566⟩,⟨Z747,Z1813,Z2644,Z3787⟩⟩,⟨⟨⟨Z156,Z3947,Z156,Z156⟩,(R u21 Z1080 21),(R u56 Z2030 56),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z437 65),(R Z4024 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 Z1346 28),(R u101 Z2313 101),(R u96 Z3309 96)⟩,⟨⟨(R Z564 u91 91),Z4111,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u37 (R u1 Z1672 1) 37),Z2434,Z3651⟩,⟨Z790,(R Z1866 u108 108),Z2677,Z3835⟩⟩⟩,⟨⟨⟨⟨Z35,Z3895,Z35,Z35⟩,Z922,(R u37 Z1913 37),(R u56 Z2765 56)⟩,⟨⟨Z247,Z3970,Z247,Z247⟩,(R u21 Z1140 21),(R u121 Z2093 121),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z486,Z4047,Z486,Z486⟩,Z1506,Z2366,Z3410⟩,⟨⟨Z648,Z4133,Z648,Z648⟩,Z1752,Z2511,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3916 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z983 u91 91),(R u37 Z1969 37),Z2849⟩,⟨⟨Z305,Z3992,Z305,Z305⟩,Z1182,(R (R Z2164 u108 108) u122 122),(R Z3209 u122 122)⟩,⟨⟨Z506,Z4079,Z506,Z506⟩,Z1545,Z2387,Z3505⟩,⟨⟨Z697,(R Z4152 u62 62),Z697,Z697⟩,Z1787,(R Z2592 u122 122),Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3933,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1060 85),Z2009,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z370,Z4011,Z370,Z370⟩,(R Z1282 u91 91),(R Z2217 u108 108),Z3261⟩,⟨⟨Z531,Z4098,Z531,Z531⟩,(R Z1605 u91 91),Z2416,Z3578⟩,⟨Z767,Z1821,(R u56 Z2648 56),Z3810⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,Z1102,Z2046,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),(R Z4028 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1367 u59 59),Z2325,Z3319⟩,⟨⟨Z576,Z4115,Z576,Z576⟩,(R u101 (R u65 Z1698 65) 101),Z2450,Z3656⟩,⟨Z830,(R Z1870 u108 108),Z2687,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3864,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),(R Z2695 u120 120)⟩,⟨⟨Z178,Z3958,Z178,Z178⟩,(R u85 Z1107 85),(R Z2058 u120 120),(R u121 Z3027 121)⟩,⟨⟨Z465,(R Z4034 u91 91),Z465,Z465⟩,Z1447,Z2340,Z3328⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4121,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,Z1724,(R (R Z2460 u44 44) u64 64),Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3900 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,Z930,(R u101 Z1936 101),Z2799⟩,⟨⟨Z284,Z3978,Z284,Z284⟩,(R u85 Z1156 85),Z2112,(R u121 Z3137 121)⟩,⟨⟨Z495,(R Z4053 u91 91),Z495,Z495⟩,Z1532,Z2372,Z3449⟩,⟨⟨(R Z665 u69 69),(R Z4139 u62 62),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1760,(R Z2562 u58 58),Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3921,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1028,Z1983,(R Z2855 u120 120)⟩,⟨⟨Z332,Z3997,Z332,Z332⟩,(R u96 Z1216 96),Z2170,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z515,Z4084,Z515,Z515⟩,Z1569,Z2392,Z3522⟩,⟨⟨Z716,(R Z4159 u62 62),Z716,Z716⟩,Z1799,(R Z2616 u59 59),Z3776⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),Z2022,(R u57 Z2926 57)⟩,⟨⟨(R Z403 u80 80),Z4016,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1313 u58 58),Z2222,(R u96 Z3294 96)⟩,⟨⟨Z545,Z4103,Z545,Z545⟩,(R u96 (R Z1654 u92 92) 96),Z2425,Z3613⟩,⟨(R Z775 u80 80),(R Z1843 u44 44),Z2655,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z182,Z3962,Z182,Z182⟩,(R u85 Z1111 85),(R Z2063 u120 120),(R u121 Z3039 121)⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,(R u85 Z1481 85),(R Z2353 u62 62),Z3339⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,Z1729,(R Z2482 u108 108),Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3906,(R u65 Z63 65),(R u65 Z63 65)⟩,Z954,(R u101 Z1940 101),(R u56 Z2811 56)⟩,⟨⟨Z289,(R Z3982 u20 20),Z289,Z289⟩,(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),Z3198⟩,⟨⟨Z499,(R Z4057 u91 91),Z499,Z499⟩,(R u96 Z1538 96),Z2377,Z3467⟩,⟨⟨Z671,Z4143,Z671,Z671⟩,Z1770,Z2579,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3926,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1037 u92 92),(R u101 Z1988 101),(R u56 Z2863 56)⟩,⟨⟨Z336,Z4001,Z336,Z336⟩,(R u96 Z1225 96),(R (R Z2195 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z520,Z4088,Z520,Z520⟩,(R u96 Z1582 96),Z2408,Z3546⟩,⟨⟨(R Z721 u80 80),Z4166,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1809,Z2641,Z3783⟩⟩,⟨⟨⟨Z150,(R Z3943 u20 20),Z150,Z150⟩,Z1076,(R u56 Z2027 56),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z408 1),(R Z4021 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2287 37),Z3302⟩,⟨⟨(R Z559 u91 91),Z4107,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2429,Z3642⟩,⟨Z784,Z1860,(R u56 Z2664 56),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z906 u20 20),(R u37 Z1907 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z186,Z3967,Z186,Z186⟩,(R u21 Z1130 21),(R u57 Z2074 57),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,(R u85 Z1493 85),Z2361,Z3390⟩,⟨⟨(R Z643 u5 5),Z4130,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1749,(R (R Z2487 u80 80) u108 108),Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,(R u37 Z1959 37),(R u56 Z2815 56)⟩,⟨⟨(R Z296 u69 69),(R Z3986 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),(R (R Z2143 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨Z503,(R Z4062 u91 91),Z503,Z503⟩,(R u96 Z1542 96),Z2383,Z3495⟩,⟨⟨Z684,Z4148,Z684,Z684⟩,Z1775,(R Z2588 u122 122),Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3930,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1044 21),(R u101 Z1998 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4006,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1268 121),Z2211,Z3258⟩,⟨⟨Z528,Z4093,Z528,Z528⟩,(R u96 Z1589 96),Z2413,Z3570⟩,⟨Z749,Z1814,Z2645,Z3789⟩⟩,⟨⟨⟨Z159,Z3948,Z159,Z159⟩,(R u21 Z1082 21),(R u56 Z2031 56),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z440 65),(R Z4025 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u28 Z1347 28),(R u101 Z2317 101),(R Z3311 u120 120)⟩,⟨⟨Z565,(R Z4112 u62 62),Z565,Z565⟩,(R u37 (R u1 Z1677 1) 37),Z2435,Z3652⟩,⟨Z792,Z1867,Z2681,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3896,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,(R u101 Z1932 101),(R u56 Z2766 56)⟩,⟨⟨Z258,Z3971,Z258,Z258⟩,(R u21 Z1141 21),(R u121 Z2096 121),Z3105⟩,⟨⟨Z488,(R Z4048 u62 62),Z488,Z488⟩,Z1517,Z2367,Z3412⟩,⟨⟨Z654,Z4134,Z654,Z654⟩,Z1753,(R u121 Z2516 121),Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3917,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z988 u91 91),(R u37 Z1970 37),Z2850⟩,⟨⟨Z308,Z3993,Z308,Z308⟩,(R u56 Z1198 56),(R (R Z2166 u108 108) u122 122),(R Z3210 u122 122)⟩,⟨⟨Z507,Z4080,Z507,Z507⟩,Z1546,Z2388,Z3506⟩,⟨⟨Z702,Z4153,Z702,Z702⟩,Z1788,(R Z2593 u122 122),Z3769⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3934,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1061 85),Z2011,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z386,Z4012,Z386,Z386⟩,Z1288,(R Z2218 u108 108),Z3262⟩,⟨⟨Z532,(R Z4099 u62 62),Z532,Z532⟩,(R u96 Z1636 96),Z2417,Z3579⟩,⟨(R Z771 u80 80),Z1822,Z2649,Z3816⟩⟩,⟨⟨⟨Z174,Z3952,Z174,Z174⟩,(R u85 Z1103 85),Z2048,(R u121 Z2943 121)⟩,⟨⟨Z455,(R Z4029 u20 20),Z455,Z455⟩,(R u28 Z1397 28),Z2329,Z3321⟩,⟨⟨(R u28 Z582 28),Z4116,(R u28 Z582 28),(R u28 Z582 28)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2456 u44 44) u64 64),Z3658⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),Z2688,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R Z2698 u120 120)⟩,⟨⟨Z179,(R Z3959 u62 62),Z179,Z179⟩,(R u85 Z1108 85),(R Z2060 u120 120),(R u121 Z3028 121)⟩,⟨⟨Z466,Z4036,Z466,Z466⟩,(R u21 Z1462 21),Z2342,Z3329⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4122 u62 62),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1726,(R (R Z2461 u44 44) u64 64),Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,(R u101 Z1937 101),(R Z2802 u120 120)⟩,⟨⟨Z285,(R Z3979 u62 62),Z285,Z285⟩,(R u85 Z1157 85),Z2117,(R u121 Z3138 121)⟩,⟨⟨Z496,(R Z4054 u91 91),Z496,Z496⟩,Z1533,Z2373,Z3451⟩,⟨⟨(R Z666 u69 69),Z4140,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1761,(R Z2563 u58 58),Z3724⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3922 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1031,(R u101 Z1985 101),(R Z2856 u120 120)⟩,⟨⟨Z333,Z3998,Z333,Z333⟩,(R u96 Z1219 96),(R (R Z2191 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z516,Z4085,Z516,Z516⟩,Z1571,Z2394,Z3524⟩,⟨⟨(R Z718 u80 80),Z4160,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1800,(R Z2618 u59 59),Z3778⟩⟩,⟨⟨⟨Z139,Z3940,Z139,Z139⟩,(R u85 Z1069 85),(R u56 Z2023 56),(R u57 Z2927 57)⟩,⟨⟨(R Z404 u80 80),(R Z4017 u20 20),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1331,Z2276,Z3296⟩,⟨⟨Z547,Z4104,Z547,Z547⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2426,Z3620⟩,⟨Z778,(R Z1844 u44 44),(R u56 Z2658 56),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z183,(R Z3963 u20 20),Z183,Z183⟩,(R u85 Z1112 85),Z2064,Z3052⟩,⟨⟨Z475,Z4040,Z475,Z475⟩,(R u85 Z1487 85),(R Z2354 u62 62),Z3341⟩,⟨⟨Z621,Z4126,Z621,Z621⟩,Z1732,(R (R Z2483 u80 80) u108 108),Z3686⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3907,(R u65 Z64 65),(R u65 Z64 65)⟩,Z956,(R u101 Z1941 101),(R u56 Z2812 56)⟩,⟨⟨Z290,Z3983,Z290,Z290⟩,(R u85 Z1167 85),(R (R Z2140 u44 44) u58 58),Z3199⟩,⟨⟨Z500,(R Z4058 u91 91),Z500,Z500⟩,(R u96 Z1539 96),Z2379,Z3475⟩,⟨⟨Z675,Z4145,Z675,Z675⟩,Z1771,Z2580,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3927,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1039 u92 92),(R u101 Z1995 101),(R u56 Z2865 56)⟩,⟨⟨Z343,Z4002,Z343,Z343⟩,(R Z1231 u120 120),(R Z2196 u59 59),Z3239⟩,⟨⟨Z521,Z4089,Z521,Z521⟩,(R u96 Z1583 96),Z2409,Z3551⟩,⟨⟨(R Z723 u80 80),(R Z4167 u62 62),(R Z723 u80 80),(R Z723 u80 80)⟩,Z1810,Z2642,Z3784⟩⟩,⟨⟨⟨Z152,Z3944,Z152,Z152⟩,(R u21 Z1077 21),(R u56 Z2028 56),(R u121 Z2936 121)⟩,⟨⟨Z429,(R Z4022 u20 20),Z429,Z429⟩,(R Z1339 u122 122),(R u101 Z2304 101),(R u96 Z3303 96)⟩,⟨⟨(R Z561 u91 91),Z4108,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1659,Z2430,Z3644⟩,⟨Z786,Z1863,Z2675,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,Z920,(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z187,Z3968,Z187,Z187⟩,(R u21 Z1131 21),(R u57 Z2076 57),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,Z1496,Z2362,Z3403⟩,⟨⟨Z645,(R Z4131 u62 62),Z645,Z645⟩,Z1750,Z2488,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,(R u37 Z1960 37),Z2823⟩,⟨⟨(R Z298 u69 69),Z3990,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),Z2152,(R Z3206 u122 122)⟩,⟨⟨Z504,(R (R Z4063 u62 62) u91 91),Z504,Z504⟩,Z1543,Z2385,Z3500⟩,⟨⟨Z687,Z4149,Z687,Z687⟩,Z1782,(R Z2589 u122 122),Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3931,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1046 21),(R u101 Z1999 101),(R u56 Z2882 56)⟩,⟨⟨(R Z352 u69 69),Z4007,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1271 121),Z2214,Z3259⟩,⟨⟨Z529,Z4094,Z529,Z529⟩,Z1595,Z2414,Z3572⟩,⟨Z750,Z1817,Z2646,Z3791⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3949,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1083 21),Z2042,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z443 65),(R Z4026 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u28 Z1349 28),(R u101 Z2320 101),Z3317⟩,⟨⟨Z566,Z4113,Z566,Z566⟩,(R u37 (R u1 Z1678 1) 37),Z2439,Z3653⟩,⟨Z795,(R Z1868 u108 108),Z2682,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3897,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,(R u101 Z1933 101),(R Z2778 u62 62)⟩,⟨⟨Z261,Z3972,Z261,Z261⟩,(R u21 Z1142 21),(R u121 Z2100 121),(R u57 Z3117 57)⟩,⟨⟨Z489,Z4049,Z489,Z489⟩,(R u96 Z1527 96),Z2368,Z3432⟩,⟨⟨Z656,Z4135,Z656,Z656⟩,Z1754,Z2537,Z3718⟩⟩,⟨⟨⟨Z87,Z3918,Z87,Z87⟩,Z1016,(R u37 Z1971 37),Z2851⟩,⟨⟨Z309,Z3994,Z309,Z309⟩,(R (R Z1203 u20 20) u32 32),(R (R Z2167 u108 108) u122 122),Z3211⟩,⟨⟨Z509,Z4081,Z509,Z509⟩,Z1551,Z2389,Z3517⟩,⟨⟨Z703,Z4156,Z703,Z703⟩,Z1791,Z2594,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3935,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),Z2016,(R u57 Z2923 57)⟩,⟨⟨(R Z400 u80 80),(R Z4013 u62 62),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1296,(R Z2219 u108 108),Z3263⟩,⟨⟨Z539,(R Z4100 u62 62),Z539,Z539⟩,(R u96 Z1641 96),Z2420,Z3594⟩,⟨(R Z772 u80 80),(R Z1839 u44 44),Z2650,Z3817⟩⟩,⟨⟨⟨Z175,Z3953,Z175,Z175⟩,(R u85 Z1104 85),Z2050,(R u121 Z2944 121)⟩,⟨⟨Z459,(R Z4031 u20 20),Z459,Z459⟩,(R u28 Z1398 28),Z2330,Z3322⟩,⟨⟨(R Z587 u44 44),Z4117,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2457 u44 44),Z3660⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2689,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z180,Z3960,Z180,Z180⟩,(R u85 Z1109 85),(R Z2061 u120 120),(R u121 Z3036 121)⟩,⟨⟨Z469,Z4037,Z469,Z469⟩,Z1470,Z2344,Z3330⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4123,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,Z1727,Z2469,Z3668⟩⟩,⟨⟨⟨Z61,(R Z3902 u91 91),Z61,Z61⟩,Z934,(R u101 Z1938 101),(R Z2803 u120 120)⟩,⟨⟨Z287,Z3980,Z287,Z287⟩,(R u85 Z1158 85),Z2122,(R u121 Z3143 121)⟩,⟨⟨Z497,(R Z4055 u91 91),Z497,Z497⟩,Z1536,Z2374,Z3454⟩,⟨⟨(R Z669 u69 69),Z4141,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1763,(R Z2565 u58 58),Z3746⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3923,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1034,(R u101 Z1986 101),(R u56 Z2860 56)⟩,⟨⟨Z334,Z3999,Z334,Z334⟩,Z1220,(R (R Z2193 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z518,Z4086,Z518,Z518⟩,Z1572,Z2399,Z3525⟩,⟨⟨(R Z719 u80 80),Z4161,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1801,(R Z2619 u59 59),Z3780⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,(R u85 Z1073 85),(R u56 Z2025 56),(R u57 Z2928 57)⟩,⟨⟨(R Z405 u80 80),(R (R Z4018 u20 20) u91 91),(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2278 37),(R u96 Z3297 96)⟩,⟨⟨Z551,Z4105,Z551,Z551⟩,(R u96 (R Z1656 u80 80) 96),Z2427,Z3632⟩,⟨Z779,Z1854,(R u56 Z2659 56),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,Z1905,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z184,Z3964,Z184,Z184⟩,Z1128,(R u57 Z2067 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z476,Z4041,Z476,Z476⟩,(R u85 Z1488 85),Z2356,Z3347⟩,⟨⟨Z622,Z4127,Z622,Z622⟩,Z1734,(R (R Z2484 u80 80) u108 108),Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z957 u20 20),Z1957,(R u56 Z2813 56)⟩,⟨⟨Z293,Z3984,Z293,Z293⟩,(R u85 Z1168 85),(R (R Z2141 u44 44) u58 58),Z3200⟩,⟨⟨Z501,(R Z4059 u91 91),Z501,Z501⟩,(R u96 Z1540 96),Z2380,Z3488⟩,⟨⟨Z680,(R Z4146 u62 62),Z680,Z680⟩,Z1773,Z2583,Z3759⟩⟩,⟨⟨⟨Z113,Z3928,Z113,Z113⟩,(R Z1040 u92 92),(R u101 Z1996 101),(R u56 Z2866 56)⟩,⟨⟨Z344,Z4003,Z344,Z344⟩,(R u57 Z1239 57),Z2207,Z3242⟩,⟨⟨Z522,Z4090,Z522,Z522⟩,(R u96 Z1587 96),Z2411,Z3563⟩,⟨Z724,Z1811,Z2643,Z3786⟩⟩,⟨⟨⟨Z154,(R Z3945 u91 91),Z154,Z154⟩,(R u21 Z1078 21),Z2029,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z434 65),(R Z4023 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2311 101),(R u96 Z3306 96)⟩,⟨⟨(R Z563 u91 91),Z4109,(R Z563 u91 91),(R Z563 u91 91)⟩,(R u37 (R u1 Z1666 1) 37),Z2432,Z3645⟩,⟨Z788,(R Z1865 u108 108),Z2676,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3886,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,(R u37 Z1911 37),Z2753⟩,⟨⟨Z188,Z3969,Z188,Z188⟩,(R u21 Z1133 21),(R u57 Z2080 57),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,Z1500,Z2365,Z3405⟩,⟨⟨Z647,Z4132,Z647,Z647⟩,Z1751,(R u57 Z2490 57),Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3915,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,(R u37 Z1961 37),Z2824⟩,⟨⟨Z300,Z3991,Z300,Z300⟩,Z1180,Z2161,(R Z3207 u122 122)⟩,⟨⟨Z505,(R Z4064 u91 91),Z505,Z505⟩,Z1544,Z2386,Z3501⟩,⟨⟨Z694,Z4151,Z694,Z694⟩,Z1785,(R Z2591 u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3932,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z353,Z4008,Z353,Z353⟩,(R u121 Z1280 121),Z2215,Z3260⟩,⟨⟨Z530,Z4097,Z530,Z530⟩,Z1599,Z2415,Z3577⟩,⟨Z762,Z1818,Z2647,Z3792⟩⟩,⟨⟨⟨Z172,Z3950,Z172,Z172⟩,(R u21 Z1085 21),Z2044,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z449 65),(R Z4027 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1358,(R u101 Z2322 101),Z3318⟩,⟨⟨(R u28 Z573 28),Z4114,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u101 (R u65 Z1692 65) 101),Z2444,Z3654⟩,⟨(R Z798 u32 32),(R Z1869 u108 108),Z2683,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3898,(R u1 Z39 1),(R u1 Z39 1)⟩,Z925,(R u101 Z1934 101),Z2796⟩,⟨⟨Z262,Z3973,Z262,Z262⟩,(R u21 Z1144 21),(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨⟨Z491,(R Z4051 u91 91),Z491,Z491⟩,(R u96 Z1529 96),Z2369,Z3439⟩,⟨⟨Z657,Z4136,Z657,Z657⟩,Z1755,Z2541,Z3719⟩⟩,⟨⟨⟨Z88,Z3919,Z88,Z88⟩,Z1018,(R u37 Z1972 37),Z2852⟩,⟨⟨(R Z323 u5 5),Z3995,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1213 96),(R Z2168 u122 122),Z3225⟩,⟨⟨Z510,Z4082,Z510,Z510⟩,Z1553,Z2390,Z3519⟩,⟨⟨Z705,Z4157,Z705,Z705⟩,Z1796,Z2601,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),(R u56 Z2017 56),(R u57 Z2924 57)⟩,⟨⟨(R Z401 u80 80),(R Z4014 u62 62),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u28 Z1300 28),(R Z2220 u108 108),Z3291⟩,⟨⟨Z542,Z4101,Z542,Z542⟩,(R u96 Z1647 96),Z2421,Z3609⟩,⟨(R Z773 u80 80),Z1841,(R u56 Z2652 56),Z3823⟩⟩,⟨⟨⟨Z176,Z3954,Z176,Z176⟩,(R u85 Z1105 85),Z2052,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z460,(R (R Z4032 u20 20) u62 62),Z460,Z460⟩,(R u28 Z1404 28),Z2333,Z3325⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4118,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1712,(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),Z2693,Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
