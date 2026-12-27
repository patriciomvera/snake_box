import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2710530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767363) (lf 57349) (lf 57349)) (lf 12685107355) (lf 68725987057741) (lf 9482770506747171700960)) (node (node (lf 10537312389) (lf 139654620758136) (lf 10537312389) (lf 10537312389)) (lf 141300197744829) (lf 9445746397716005126304) (lf 3260743)) (node (lf 1008911880453062800) (lf 876623) (lf 13503521126143666798638) (lf 3473785)) (node (lf 12819243183) (lf 123709085556937) (lf 17181909236) (lf 876574))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (lf 68723570810925) (lf 139103322218701) (lf 3514795)) (node (lf 10805747849) (lf 1630403) (lf 1099008066820260004) (lf 3391829)) (node (lf 125905692565637) (lf 7315628109) (lf 62129722499121) (lf 3408255)) (node (lf 106114751783081) (lf 1744981) (lf 2072701) (lf 1925155))) (node (node (node (lf 13490069641) (lf 138552693194836) (lf 13490069641) (lf 13490069641)) (lf 103915996946589) (lf 69825498701855) (lf 3326241)) (node (lf 51131384602653) (lf 117111747289221) (lf 893035) (lf 3408225)) (node (lf 876589) (lf 7449731143) (lf 1153054011597390000) (lf 131951059927056)) (node (lf 8855301943827497320592) (lf 188022327492678) (lf 2089087) (lf 16107503728))) (node (node (node (lf 7674566190327676371080) (lf 139653010145376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 140200686117051) (lf 1585320401457348688) (lf 3211577)) (node (lf 53328528793617) (lf 44535120453641) (lf 110016382146554406048989228) (lf 3244399)) (node (lf 11879686309) (lf 53331750412361) (lf 1728691) (lf 10469859356)) (node (lf 846776247694688404) (lf 6241869851) (lf 141304358969585) (lf 139650057355316)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033172035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 9224227824150620029082) (lf 68725718556701) (lf 9482761497348356702400)) (node (lf 14295408773) (lf 141300197728433) (lf 13060772240729089523746) (lf 3457353)) (node (lf 1351717) (lf 1794253) (lf 16175194287) (lf 3187075)) (node (lf 11745419407) (lf 123709085524113) (lf 2056315) (lf 17046683678))) (node (node (node (lf 13221798021) (lf 125357748158536) (lf 13221798021) (lf 13221798021)) (lf 106115557187765) (lf 121510330736797) (lf 3358995)) (node (lf 17044376608787) (lf 46734412161093) (lf 1099008066820014244) (lf 3539285)) (node (lf 1026919682631049348) (lf 15906513101) (lf 13577312605488242360368) (lf 85771570872336)) (node (lf 132504104607919) (lf 1531270608053633044) (lf 14020088513050138345532) (lf 17046683683))) (node (node (node (lf 24740957921293) (lf 876630) (lf 24740957921293) (lf 24740957921293)) (lf 7084401006900703232156) (lf 52232641437727) (lf 3195179)) (node (lf 8117288054694580748428) (lf 8412634141899923931268) (lf 1941739) (lf 3514795)) (node (lf 1433773) (lf 100949364644900102929432590) (lf 811091) (lf 10469228572)) (node (lf 11289668610479358230546) (lf 136904298930389) (lf 1720444884026638398) (lf 105565196386356))) (node (node (node (lf 3422724115) (lf 138553766936676) (lf 3422724115) (lf 3422724115)) (lf 17114325179) (lf 1585320401457250336) (lf 3277117)) (node (lf 53330676293661) (lf 12101532530700077023240) (lf 132507057823917) (lf 3408241)) (node (lf 12684992677) (lf 62127843434513) (lf 16712114389) (lf 139648446742556)) (node (lf 1098981675319459988) (lf 14967070875) (lf 141304358904001) (lf 116561118134336)))) (node (node (node (node (lf 4630683653) (lf 1597547) (lf 4630683653) (lf 4630683653)) (lf 68723839311931) (lf 123709890978005) (lf 3227907)) (node (lf 117110136348821) (lf 1153027620231053472) (lf 59930430971973) (lf 3244363)) (node (lf 99517413531813) (lf 1794243) (lf 17114718415) (lf 3391869)) (node (lf 8781505959783715618958) (lf 8855378520966094717072) (lf 8523833435) (lf 548899))) (node (node (node (lf 40133315338247) (lf 138551887888456) (lf 40133315338247) (lf 40133315338247)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3277083)) (node (lf 10404369013426366930962) (lf 55530236715013) (lf 15973761190) (lf 3473751)) (node (lf 1433767) (lf 13758931085) (lf 141303419363537) (lf 98965710602256)) (node (lf 106114751766673) (lf 9003002018649834406084) (lf 141304224653501) (lf 1597608))) (node (node (node (lf 95118293082253) (lf 16912449622) (lf 95118293082253) (lf 95118293082253)) (lf 1564735) (lf 140202833862875) (lf 3326251)) (node (lf 10551816850933027127310) (lf 47833655336967) (lf 1941613) (lf 3391845)) (node (lf 128655344124076) (lf 14027448463) (lf 2007267) (lf 105563585773596)) (node (lf 1482805) (lf 16711885013) (lf 1153061709118554302) (lf 116560312827956))) (node (node (node (lf 46731190509587) (lf 16644923512) (lf 46731190509587) (lf 46731190509587)) (lf 4362592317) (lf 141302345490593) (lf 3440961)) (node (lf 12953329821) (lf 114912455614601) (lf 139104127590605) (lf 3359091)) (node (lf 15906349229) (lf 53331750363153) (lf 16980549813) (lf 12885426206)) (node (lf 12752142502) (lf 53332555817045) (lf 141304224751809) (lf 12885778496)))) (node (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (lf 35738221977629) (lf 139103053766813) (lf 3391749)) (node (lf 1777813) (lf 581699) (lf 13134550210374361710628) (lf 3391821)) (node (lf 125906229469349) (lf 7315529805) (lf 1974385) (lf 3506557)) (node (lf 35737416605713) (lf 6107619411) (lf 16980599003) (lf 704547))) (node (node (node (lf 11342520453) (lf 125358553464916) (lf 11342520453) (lf 11342520453)) (lf 139101174472885) (lf 69825498701915) (lf 3522845)) (node (lf 1286173) (lf 125907840344261) (lf 66528037642341) (lf 3277149)) (node (lf 92919873962120) (lf 6376005711) (lf 1153054011731837104) (lf 109960827043856)) (node (lf 132503030800529) (lf 9003002017000365523092) (lf 9445872513900345000124) (lf 15033761888))) (node (node (node (lf 25840603766799) (lf 15772418144) (lf 25840603766799) (lf 25840603766799)) (lf 69823350956063) (lf 139653010940110) (lf 3391797)) (node (lf 18144022470673) (lf 1646665) (lf 68727060930637) (lf 3178861)) (node (lf 3288702989) (lf 16040845519) (lf 2056403) (lf 116558702215196)) (node (lf 3557072917) (lf 16711885001) (lf 141304359002361) (lf 12080472116))) (node (node (node (lf 46732801187861) (lf 136355548954736) (lf 46732801187861) (lf 46732801187861)) (lf 4362575905) (lf 141302345375905) (lf 3547567)) (node (lf 12953329809) (lf 936859236700815496) (lf 9298226494919463764140) (lf 3375481)) (node (lf 7449485359) (lf 123709085573321) (lf 2039929) (lf 14227767326)) (node (lf 4228358203) (lf 51133398294557) (lf 141303956250849) (lf 138551351017536))))) (node (node (node (node (node (lf 286725) (lf 14228676692) (lf 286725) (lf 286725)) (lf 16845873339) (lf 68725987057693) (lf 9482770506747171569856)) (node (node (lf 12147990677) (lf 139654889193596) (lf 12147990677) (lf 12147990677)) (lf 106115691323553) (lf 9445746397715736690848) (lf 3342663)) (node (lf 303139) (lf 12175328519692063703106) (lf 13503584176538449985582) (lf 3506553)) (node (lf 11879702671) (lf 132505178579145) (lf 140754200461528) (lf 16107044894))) (node (node (node (lf 13221601413) (lf 116561655005256) (lf 13221601413) (lf 13221601413)) (lf 68723570810909) (lf 123709890863261) (lf 3547567)) (node (lf 14563942549) (lf 1728707) (lf 1062975421309026468) (lf 3424597)) (node (lf 125906229436549) (lf 100344827939109294114897932) (lf 13577312605488510992464) (lf 3441023)) (node (lf 97318524493969) (lf 51132995510293) (lf 1711436586065690716) (lf 16107044899))) (node (node (node (lf 110512261177481) (lf 139652204838996) (lf 110512261177481) (lf 110512261177481)) (lf 139100905971885) (lf 69825364451415) (lf 3227941)) (node (lf 85837127663781805736280084) (lf 125908377182341) (lf 909419) (lf 3440993)) (node (lf 483363) (lf 5302181903) (lf 1007715) (lf 136349106503696)) (node (lf 1466419) (lf 188022797295686) (lf 1720444884832075870) (lf 16644374648))) (node (node (node (lf 7674638247921714299016) (lf 15301697636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953575599) (lf 12986944728738600452128) (lf 3227961)) (node (lf 53330676293663) (lf 57729796874309) (lf 110016824868412175078228012) (lf 3285391)) (node (lf 12685025453) (lf 62127843434569) (lf 1126034062429536434) (lf 131951865233436)) (node (lf 1098981675319574692) (lf 8255168603) (lf 141304358969569) (lf 12885450816)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (lf 1548349) (lf 68725718491165) (lf 3162371)) (node (lf 14295670933) (lf 869299194305052832) (lf 1876195) (lf 3490121)) (node (lf 55528894341157) (lf 1695939) (lf 140203907735759) (lf 3219847)) (node (lf 16040452263) (lf 132505178546321) (lf 8523849851) (lf 1376291))) (node (node (node (lf 7231862348606289805445) (lf 13422649416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106115557187741) (lf 139103053717661) (lf 3178773)) (node (lf 32437673631771) (lf 55530505183301) (lf 15235342503) (lf 3359063)) (node (lf 11745435815) (lf 14027432077) (lf 13577312604388730732592) (lf 9663922192)) (node (lf 106114751766697) (lf 12544200348022960848916) (lf 1711436585126035516) (lf 12080971828))) (node (node (node (lf 42333143965709) (lf 1925206) (lf 42333143965709) (lf 42333143965709)) (lf 9298023808194401697964) (lf 69825364418591) (lf 3244331)) (node (lf 8117414157133615939732) (lf 8412670172895966150788) (lf 1958123) (lf 3539297)) (node (lf 1532077) (lf 14027448519) (lf 679987) (lf 10469269532)) (node (lf 1482931) (lf 15101272277) (lf 141304358887615) (lf 12080144436))) (node (node (node (lf 10109185075051814354963) (lf 139653278580836) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 17114325167) (lf 1585320401323032608) (lf 3350935)) (node (lf 53330676293649) (lf 12101532530700077006856) (lf 139104396091597) (lf 3441009)) (node (lf 11611185293) (lf 53331750395977) (lf 16712114357) (lf 286750)) (node (lf 1564851) (lf 14698569883) (lf 141304358772929) (lf 12885606464)))) (node (node (node (node (lf 4630814725) (lf 16107044931) (lf 4630814725) (lf 4630814725)) (lf 68723570860085) (lf 139103322218715) (lf 3252619)) (node (lf 117110136283269) (lf 1153027620096835744) (lf 59930162274341) (lf 3260747)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 17114718383) (lf 3416479)) (node (lf 1450033) (lf 1728595) (lf 8523833403) (lf 1597475))) (node (node (node (lf 1188959098322862084) (lf 139651399532616) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3293467)) (node (lf 120409073885339) (lf 55531042086981) (lf 15168225446) (lf 3490135)) (node (lf 97318121824421) (lf 15906611405) (lf 141303419363505) (lf 105562780467216)) (node (lf 132504104607917) (lf 8117540287063797563540) (lf 139104127525053) (lf 13423149128))) (node (node (node (lf 95118293049477) (lf 17046683734) (lf 95118293049477) (lf 95118293049477)) (lf 69823350956091) (lf 140202833862863) (lf 3277107)) (node (lf 10551960982613844549658) (lf 12027628456416746422278) (lf 68727060930661) (lf 3424613)) (node (lf 1417261) (lf 14966972615) (lf 2007251) (lf 10469531676)) (node (lf 33538661834773) (lf 136904298930377) (lf 1153061709118423230) (lf 12080300084))) (node (node (node (lf 46732801122323) (lf 16912449643) (lf 46732801122323) (lf 46732801122323)) (lf 35738356260897) (lf 123709890896033) (lf 3473729)) (node (lf 15100813469) (lf 119310502125705) (lf 139104127590573) (lf 3391859)) (node (lf 15906218125) (lf 62127843385361) (lf 16443547861) (lf 548894)) (node (lf 8120705077) (lf 68725987057755) (lf 141304224686305) (lf 15772155968)))) (node (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 68723839311925) (lf 123709890928845) (lf 3416479)) (node (lf 1319049) (lf 680003) (lf 13134568226422339960868) (lf 3359055)) (node (lf 125905424130181) (lf 6241755205) (lf 62129856946257) (lf 3539325)) (node (lf 62126769446957) (lf 5839151123) (lf 16980598971) (lf 15033172003))) (node (node (node (lf 13490004101) (lf 14227955796) (lf 13490004101) (lf 13490004101)) (lf 106115557073053) (lf 53332690001999) (lf 3359007)) (node (lf 51129237069845) (lf 125908377215173) (lf 62129454227529) (lf 3211615)) (node (lf 96768366002312) (lf 7449747535) (lf 1085498367919390896) (lf 116557896908816)) (node (lf 132504104607889) (lf 9003002018649834291348) (lf 9445872513899808129212) (lf 15302197348))) (node (node (node (lf 43432789811215) (lf 131956428636256) (lf 43432789811215) (lf 43432789811215)) (lf 69823216705567) (lf 139652943790286) (lf 3424565)) (node (lf 35736342749213) (lf 44535120453701) (lf 68727060930605) (lf 3260781)) (node (lf 7315267629) (lf 14966972559) (lf 2056371) (lf 10469687324)) (node (lf 33538661720085) (lf 1117015867454554312) (lf 141304359002353) (lf 131953475846196))) (node (node (node (lf 46732801122309) (lf 138554572243056) (lf 46732801122309) (lf 46732801122309)) (lf 11806208975238779502624) (lf 9445746397716005191888) (lf 3227973)) (node (lf 15100813457) (lf 972888033719779464) (lf 1957999) (lf 3408249)) (node (lf 7449600047) (lf 132505178595529) (lf 25233924200) (lf 704542)) (node (lf 94905178124558541550665754) (lf 53332555767885) (lf 141303956250817) (lf 139650862661696))))) (node (node (node (node (node (lf 155655) (lf 704579) (lf 155655) (lf 155655)) (lf 12819325083) (lf 68725718556749) (lf 9482770506746634698944)) (node (lf 14295474325) (lf 141300197744817) (lf 9445746396616225063072) (lf 3375433)) (node (lf 417827) (lf 1695949) (lf 17114734831) (lf 3539321)) (node (lf 16040468655) (lf 132506252353741) (lf 16712106200) (lf 16643981342))) (node (node (node (lf 11074183301) (lf 13422477384) (lf 11074183301) (lf 11074183301)) (lf 95507501207548606221221916) (lf 139103322218653) (lf 3383707)) (node (lf 14563844233) (lf 1859779) (lf 1099004218327990436) (lf 3473749)) (node (lf 810742502202318980) (lf 14027432133) (lf 13577312605488510992432) (lf 3506559)) (node (lf 132503030849705) (lf 1531274456545771588) (lf 1711436586065690684) (lf 16643981347))) (node (node (node (lf 13490266249) (lf 15033172054) (lf 13490266249) (lf 13490266249)) (lf 139100905971869) (lf 52232909938719) (lf 3260709)) (node (lf 85837127663781805736230924) (lf 8412670172896167502018) (lf 876643) (lf 3473761)) (node (lf 876603) (lf 7449862223) (lf 1007699) (lf 138548129792016)) (node (lf 3959857203) (lf 1540282755446358086) (lf 1720444884832075838) (lf 16912810108))) (node (node (node (lf 7674638256168252850312) (lf 131956697071716) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 17114341567) (lf 1585320401457348640) (lf 3522875)) (node (lf 35736342732817) (lf 12101532530700077023300) (lf 139104396091621) (lf 3342703)) (node (lf 11879686285) (lf 62128917192783) (lf 16980582645) (lf 136349911810076)) (node (lf 1098981675319574676) (lf 14967087323) (lf 141304358969537) (lf 13087801408)))) (node (node (node (node (lf 1589380) (lf 15301640259) (lf 1589380) (lf 1589380)) (lf 35738222026805) (lf 105181121531399715726917660) (lf 3187075)) (node (lf 99516339626117) (lf 1153027620231151792) (lf 1876069) (lf 3162443)) (node (lf 55528894275589) (lf 1794255) (lf 140203907735727) (lf 3309947)) (node (lf 12819226767) (lf 132506252353681) (lf 8389615707) (lf 12080021539))) (node (node (node (lf 4764803079) (lf 131954818023496) (lf 4764803079) (lf 4764803079)) (lf 139101174472891) (lf 139103053652125) (lf 3277077)) (node (lf 50029859676187) (lf 55531042054213) (lf 16040648871) (lf 3408215)) (node (lf 11745435815) (lf 14832738501) (lf 132507192107217) (lf 9663963152)) (node (lf 97318390276241) (lf 1531274456545656852) (lf 141304224768237) (lf 12886278208))) (node (node (node (lf 86321394720901) (lf 16107044950) (lf 86321394720901) (lf 86321394720901)) (lf 9298023808194401632412) (lf 105785658228184424664121374) (lf 3260715)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1925347) (lf 3342691)) (node (lf 1925293) (lf 14966989007) (lf 1666398938913718322) (lf 11275567132)) (node (lf 12550840499) (lf 136903762026697) (lf 141304358756543) (lf 13087703092))) (node (node (node (lf 1220629) (lf 16107044971) (lf 1220629) (lf 1220629)) (lf 1144019871287689390) (lf 123710025212113) (lf 3375425)) (node (lf 10625612834976808796176) (lf 114912455614661) (lf 139104396091565) (lf 3457393)) (node (lf 15906218149) (lf 62128917192781) (lf 16980549861) (lf 1376286)) (node (lf 1466535) (lf 9224371956933029675162) (lf 141304224751857) (lf 123158187999296)))) (node (node (node (node (lf 78582687194285503361908741) (lf 16107724912) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 68723570860061) (lf 139103053766869) (lf 3326211)) (node (lf 1319061) (lf 1597507) (lf 13134568226422340206660) (lf 3293515)) (node (lf 125905692598437) (lf 5436448837) (lf 16040714415) (lf 3441021)) (node (lf 62126769446959) (lf 5839167571) (lf 114248139091603012690067514) (lf 13422362659))) (node (node (node (lf 9731907717) (lf 14227783764) (lf 9731907717) (lf 9731907717)) (lf 106115557138605) (lf 1826911) (lf 3326235)) (node (lf 12483526811) (lf 55531042021381) (lf 15973531814) (lf 3539287)) (node (lf 792726454291169416) (lf 15906480269) (lf 132507057660081) (lf 9664225296)) (node (lf 106114751733905) (lf 9003002018649834406036) (lf 9445872513900345131228) (lf 14228455508))) (node (node (node (lf 112710479093893) (lf 125359358771296) (lf 112710479093893) (lf 112710479093893)) (lf 35738356146207) (lf 123160269373646) (lf 3309875)) (node (lf 10551960982613844549646) (lf 13893181639) (lf 62129722662989) (lf 3457381)) (node (lf 3288703013) (lf 16040714439) (lf 2007219) (lf 13087506460)) (node (lf 4094074917) (lf 15101272265) (lf 1153061708313116862) (lf 123157382692916))) (node (node (node (lf 29139004465157) (lf 16913358972) (lf 29139004465157) (lf 29139004465157)) (lf 4362592305) (lf 141302345474209) (lf 3506497)) (node (lf 106113677893777) (lf 972891882211819716) (lf 8855504637150434525356) (lf 3506547)) (node (lf 1433647) (lf 62128917192721) (lf 16443547829) (lf 1597470)) (node (lf 20938489908) (lf 53332555816989) (lf 141304224686273) (lf 131954281152576)))) (node (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 68723839311917) (lf 139103322218709) (lf 3449251)) (node (lf 1777825) (lf 811075) (lf 130307497435301) (lf 3178833)) (node (lf 99517413499013) (lf 7315497029) (lf 62129856913489) (lf 3359103)) (node (lf 62125695672337) (lf 14698586323) (lf 17114816731) (lf 15301640227))) (node (node (node (lf 110512261111941) (lf 131955623329876) (lf 110512261111941) (lf 110512261111941)) (lf 139101174472877) (lf 69825498701911) (lf 3440927)) (node (lf 51131384569883) (lf 117111478853765) (lf 66527500738633) (lf 3318163)) (node (lf 96768365985928) (lf 5436465167) (lf 9445818464107209818288) (lf 9664380944)) (node (lf 7084346957107568115856) (lf 1540282755446358086) (lf 9335178535360133824700) (lf 1376363))) (node (node (node (lf 13825851535) (lf 136354475212896) (lf 13825851535) (lf 13825851535)) (lf 69823216607263) (lf 1843297) (lf 3506485)) (node (lf 53328528793629) (lf 57729259987013) (lf 68726792429645) (lf 3309933)) (node (lf 4094009381) (lf 16040714383) (lf 1859795) (lf 123155772080156)) (node (lf 11363464594523139899412) (lf 6376104027) (lf 141304359002337) (lf 136351522422836))) (node (node (node (lf 10182836931262867980292) (lf 139654083887216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106115691421873) (lf 8302034753247350751392) (lf 3260741)) (node (lf 15101075617) (lf 972891882211819656) (lf 69826572574799) (lf 3424633)) (node (lf 7449468943) (lf 114912858284177) (lf 141303956283609) (lf 15033171998)) (node (lf 12819341499) (lf 68725987057749) (lf 141303956119745) (lf 13422362691))))) (node (node (node (node (node (lf 286739) (lf 1597526) (lf 286739) (lf 286739)) (lf 16845856923) (lf 51132995575837) (lf 9482770504547611443392)) (node (lf 12147925125) (lf 106115557105825) (lf 1859683) (lf 3408201)) (node (lf 811043) (lf 1679555) (lf 16175194319) (lf 3162491)) (node (lf 12819226791) (lf 132506252353737) (lf 17181909208) (lf 16912449566))) (node (node (node (lf 13221666949) (lf 123158724870216) (lf 13221666949) (lf 13221666949)) (lf 95509714830349899919622172) (lf 139103053717709) (lf 3178761)) (node (lf 118757994430600) (lf 1613893) (lf 9003074083391570215076) (lf 3490133)) (node (lf 1026915284316102788) (lf 14832771277) (lf 13577312605488510795824) (lf 3539327)) (node (lf 106114751783057) (lf 1531274456545771540) (lf 1711436586065559612) (lf 16912449571))) (node (node (node (lf 1155085) (lf 15301640278) (lf 1155085) (lf 1155085)) (lf 139100905906333) (lf 69825364418639) (lf 3162411)) (node (lf 6936696433977169445004) (lf 7822338331541218279556) (lf 1007723) (lf 3490145)) (node (lf 10994736881380318609442) (lf 7449731087) (lf 1007667) (lf 139647641436176)) (node (lf 3557187603) (lf 123709622493385) (lf 1720444884831944766) (lf 17047027838))) (node (node (node (lf 7674638256168252833928) (lf 136354743648356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200686117039) (lf 12986944728738600452128) (lf 3178813)) (node (lf 53328528777233) (lf 12101532526851584983048) (lf 132507057823949) (lf 3375473)) (node (lf 15906250925) (lf 53331750412305) (lf 16712114405) (lf 138548935098396)) (node (lf 1098977826827436180) (lf 14832853147) (lf 141304358904033) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 35738222026781) (lf 105181121517887267174711324) (lf 3195139)) (node (lf 117108525670533) (lf 1153027620231151776) (lf 59930162520133) (lf 3195211)) (node (lf 10773132750418740527108) (lf 1925327) (lf 132507191861423) (lf 3375485)) (node (lf 16040583343) (lf 8855446076609906966728) (lf 8389615675) (lf 12885426211))) (node (node (node (lf 1122313) (lf 136352864600136) (lf 1122313) (lf 1122313)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3326229)) (node (lf 10404368998033204142098) (lf 46734143692805) (lf 15973761222) (lf 3424599)) (node (lf 1384615) (lf 15906480325) (lf 132507192107185) (lf 11275468816)) (node (lf 132503030833321) (lf 121510599237829) (lf 141304224768221) (lf 1376323))) (node (node (node (lf 95117487743109) (lf 16643981398) (lf 95117487743109) (lf 95117487743109)) (lf 9298010295745849426076) (lf 105785658223678075989245982) (lf 3309867)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 2056427) (lf 3375461)) (node (lf 1532079) (lf 16040730831) (lf 2056437) (lf 98966515908636)) (node (lf 1532083) (lf 14564368585) (lf 1153061709118554334) (lf 109963242962996))) (node (node (node (lf 29139004465171) (lf 16643981419) (lf 29139004465171) (lf 29139004465171)) (lf 1581121) (lf 123710025113761) (lf 3408193)) (node (lf 10805813393) (lf 110514274869385) (lf 132507057627309) (lf 3482023)) (node (lf 12684992653) (lf 62128917192777) (lf 16980549845) (lf 12080021534)) (node (lf 1564839) (lf 1810525) (lf 141304224751841) (lf 125357211287616)))) (node (node (node (node (lf 9463472261) (lf 16643981379) (lf 9463472261) (lf 9463472261)) (lf 35738221977645) (lf 121510733455517) (lf 3350935)) (node (lf 1220745) (lf 565315) (lf 13134568226422340206628) (lf 3342667)) (node (lf 99517145063557) (lf 6241787981) (lf 9372026984762365821102) (lf 3473789)) (node (lf 62125695688721) (lf 6107603027) (lf 17114833147) (lf 14227767331))) (node (node (node (lf 110510650499205) (lf 123159530176596) (lf 110510650499205) (lf 110510650499205)) (lf 106115557138589) (lf 53332690034775) (lf 3440925)) (node (lf 14631256219) (lf 97926681079912863791333380) (lf 130857051930790) (lf 3178845)) (node (lf 96768366002340) (lf 5436465223) (lf 1153054011731837136) (lf 13087408144)) (node (lf 132504104607913) (lf 9002984002601856041108) (lf 9445872513900345131196) (lf 1376342))) (node (node (node (lf 17043571204103) (lf 15033262176) (lf 17043571204103) (lf 17043571204103)) (lf 69823350956079) (lf 139653010940122) (lf 3375413)) (node (lf 1318945) (lf 113263121064130) (lf 62129722662957) (lf 3506533)) (node (lf 4094042157) (lf 13893165199) (lf 2056419) (lf 109961632350236)) (node (lf 4094074901) (lf 16711950553) (lf 1148555359906676926) (lf 125356405981236))) (node (node (node (lf 46731190509573) (lf 17046683755) (lf 46731190509573) (lf 46731190509573)) (lf 4362592289) (lf 141302345441441) (lf 3522881)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 9298240007368015970476) (lf 3252619)) (node (lf 4228259887) (lf 101553901350691461298487312) (lf 16443416757) (lf 13422362654)) (node (lf 20938948672) (lf 68725718605909) (lf 141304224555201) (lf 136352327729216)))) (node (node (node (node (lf 10000375941) (lf 17046683715) (lf 10000375941) (lf 10000375941)) (lf 68723839311901) (lf 123709890928797) (lf 3482023)) (node (lf 1777801) (lf 1614019) (lf 1099008066820260036) (lf 3375445)) (node (lf 125906229502117) (lf 5167947789) (lf 62129856716849) (lf 3383707)) (node (lf 62126769446929) (lf 119860996235458) (lf 17114816699) (lf 876579))) (node (node (node (lf 11342585993) (lf 136353669906516) (lf 11342585993) (lf 11342585993)) (lf 139101174472861) (lf 53332690001951) (lf 3522847)) (node (lf 51129505521685) (lf 125907571875973) (lf 66528037642313) (lf 3375457)) (node (lf 368675) (lf 6375989319) (lf 1153054011731607728) (lf 123154966773776)) (node (lf 8855234388183685070992) (lf 188022797295698) (lf 9445872510601273245884) (lf 1925288))) (node (node (node (lf 6493974569610265067656) (lf 138553498501216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953575611) (lf 53332689952801) (lf 3522869)) (node (lf 35736342749201) (lf 57729796874311) (lf 68726792429613) (lf 3211631)) (node (lf 7315365933) (lf 1712209) (lf 1859763) (lf 125354795368476)) (node (lf 103915996881045) (lf 8255152219) (lf 141304359002305) (lf 138550545711156))) (node (node (node (lf 10182981046450943836164) (lf 138555109113976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106115691421857) (lf 9445746397716005191840) (lf 3227975)) (node (lf 123708011454609) (lf 972891882211803272) (lf 69826572574767) (lf 3449251)) (node (lf 11879702695) (lf 132506252353743) (lf 140754200461528) (lf 15301640222)) (node (lf 12685107379) (lf 53332555767837) (lf 141303419248833) (lf 13423370312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d922cac4c70b29 0x82c10c85bd0856 0x7842aa81e8910b 0x23408e824103c3) (w 0x23408b81e0910f 0x222e2c585c69113 0xe92446c395077d 0x1a94447c5a30a8a)) (q (w 0x1b5430e861f0e2a 0xab425d849b0da6 0x99c0a8461f89a6 0x15142e3426184c2) (w 0x224e01d800c9123 0x1b4244ac5eb0909 0x153c2dd48978e26 0x8dc0f245bb8b7e))) (q (q (w 0x226638f86aa8b7f 0x1c4c388489b8d0a 0x168c44fc6c1113b 0x137420084651143) (w 0x128c2a884a89147 0x12a62af84b08947 0xed427280270591 0x15bc2cc85b50762)) (q (w 0x80405b48a5873a 0xeca453c0c9019e 0xed21d9c3bb0aa6 0xeee2b785b50ab2) (w 0x15bc454c5970b69 0x22b61ca83a69157 0x1c72457c0870019 0x22ce38788b18e3e)))) (q (q (q (w 0x162c22585a70b8e 0x22a62ec88a8916b 0x22de2b5857110fd 0x22e62f885ef0fd9) (w 0x22e442f85fd0ff1 0xf441ec88229173 0x20bc1e7883e9177 0xf5c41348bd9176)) (q (w 0xf5441748bf87b2 0x1f4245fc8bf10ba 0x1be2460c7cf079e 0x16e2461c71d0e3e) (w 0xed2462c5970bbe 0x1c7c34f48c78116 0x1bc42a648c98d56 0x1c4c33746f18c4a))) (q (q (w 0x17942ec87f89197 0x220c2f887fa919b 0x1c2c34748cd919a 0x1b6e37186da919f) (w 0x1ee2468c0fd0ef9 0x16e2469c7b50796 0x15c446248d58b2e 0x1c7c35f48d78472)) (q (w 0x11a446dc71d11b3 0xef446483a891bb 0x15fa470c39511bf 0x178c2c3457f8aca) (w 0x165c12185b891c7 0xf3c41b48e58bba 0xf2c41148e7904e 0x119a473c8e707aa))))) (q (q (q (q (w 0x23ae30d88e98d82 0x11a2476c6bf08d1 0x23be33a86210d8e 0x21fc44085df0fed) (w 0x14142e848f1919a 0x23d638986a091e7 0x236435548f78d82 0x11aa47cc46311b3)) (q (w 0x23ee350861b0d82 0x12ca47ec8d90779 0x1b2436348ff825e 0x23be477827a9203) (w 0x170a475c8eb0d41 0x1bfc35149038b16 0x3141d58637120b 0x24262a285c2920f))) (q (q (w 0x23742e3490b877a 0x1f9c1ea87ec91bb 0x20cc1ea8860921b 0x1ddc1ea877c921f) (w 0x244e2cb85b69223 0x235248ac577118d 0x3c43a449178bba 0x1d3c04587589233)) (q (w 0x24760d581509237 0x247e3e783d90fb9 0x1212490c1b70525 0x22c3d54923870e) (w 0x1c7c37349258f6a 0x15ac2b287de8dcf 0x16ea494c585124f 0x15bc41f492b89ca)))) (q (q (q (w 0x22c41e492d8aca 0x1af434a492f8fb6 0x24c60a383030c9e 0x24ce2b885650fb9) (w 0xd0e1a183471215 0x782485c1b70519 0x185c32849358222 0x9841464651828e)) (q (w 0x54249bc2390222 0x2143e849398b36 0x79248dc91b0106 0x24f62bb893b8396) (w 0x24fe17d832505f9 0x19624a0c16102a1 0x206400646598e26 0x20941ec884e9033))) (q (q (w 0x1b5437786a49287 0x251e09784b4928b 0x5424a4c24503c9 0x1b24353494b84d2) (w 0x253e2ec8580929b 0x25463ea80fd0f91 0x254e41b80fd0fd1 0x255642280fd0fd5)) (q (w 0x255e07980f10fd9 0x1bf24acc0f30ef9 0x23d437d495b8dfe 0x257e2c885c692bb) (w 0x245a327c64f028d 0x1c7248bc56f083a 0xcb418946e78dce 0x120c242835307ca)))))) (q (q (q (q (q (w 0x258e4ae857a92c3 0x6bc09e49658752 0x6ac088813c92cf 0x25ae0db829092d3) (w 0x1c744b6c891077d 0x1afc38ec6250d56 0x1dd4006496f88d2 0x25c60b685388eeb)) (q (w 0x15c44a44973827a 0x10f44b749498396 0x25d60db813a92df 0xa4a410c8210019) (w 0x1c524bbc0f1047e 0x134c2d549798dfe 0x25f620185a692f7 0x214a4bfc5690b09))) (q (q (w 0x162c269884d0bc2 0x169a4c0c5a70b56 0x204006498387de 0x232e4658710930b) (w 0x224c4c3c081014d 0x4bc3da4893801a 0x262e15d84a49313 0xf362b483cd0b09)) (q (w 0x140418188cf0dbd 0x263e37f86ae931b 0x165c2e749918e46 0x192c37b86109327) (w 0x5b427b49958012 0x4f24cbc49f094a 0x266627b816702da 0x266e118824302a1)))) (q (q (q (w 0x169a450c8a108c1 0x169a4cec61b0e22 0x2686235899f913e 0x125a4d1c6f70d21) (w 0x72c0f349a58a86 0x26a621e83bc934f 0xb9435087130d0d 0x26b627884a09357)) (q (w 0x26be119824702a1 0x23724d8c8db0b8d 0x185246ec2590882 0x152424a46158c2e) (w 0x186c35086d1074a 0x1b460e785628c2f 0x170a4d9c8990e1d 0x1c8c23085a30a36))) (q (q (w 0x189430e86bf0e1e 0x26d61de86ab0d5e 0x25224dbc6c90d65 0x9cc445408d811a) (w 0x1c3c39184650b4e 0x1abc312861d0d7e 0x162c1ca83bd0d56 0x162c2d1427387fa)) (q (w 0xffc03c83a69373 0x26f62b585809377 0x11aa4dfc58b0b4d 0x97c14749c1913e) (w 0x27162b285809387 0x1f9a47ec8fd08c9 0x11924e3c7ef055a 0x13bc18949c991ee))))) (q (q (q (q (w 0xa8429f85390696 0x272e4cf846489df 0x273629f81670a6d 0x1a2a4e7c59f02a1) (w 0x134429c468b8d92 0x274e1ba846893a3 0x1c524eac2ad0749 0x15141d349d7920a)) (q (w 0x188438a86a70b4e 0x187632d865d0c3a 0x184630986110011 0x1f1a309c567093d) (w 0x23244d4465b825e 0x16024ecc395074e 0xca427c49db8ace 0x1f5a4eec5390a7e))) (q (q (w 0x1b924efc7cf055a 0xc742d149e18ca2 0x27960e581e293c7 0x1f6a4f3c12d02a1) (w 0x1f5c3e484d30bf6 0x27ae26987c093d3 0x197a4f6c2510b89 0x26540a346238c46)) (q (w 0xab44d583ac8cbf 0x21f443584bb06de 0xdbc17249959066 0x192e32581469357) (w 0x168c4f7c9d7074d 0x27ce09787b293e3 0x1eb24fac5430929 0x1a4418149f7825e)))) (q (q (q (w 0x27e611481508d23 0x27ee120822f02a1 0x16aa4fec7f30ea2 0x15142d348cb9196) (w 0x1a8438883a513ff 0x1bbc376461b8c36 0xb92500c6c50ddb 0x21ea501c2ad0976)) (q (w 0x21f2502c5d90bc2 0x281e50288830bda 0x1a1a504c12f0f89 0x940f24a0b912e) (w 0x283e0b481e4941b 0x1602508c5ed0b01 0x28562b28a138be2 0x33a344c6ef0d11))) (q (q (w 0x13cc2504a17809a 0x286e2a385c69433 0x182e306860b0011 0x9ca306c3ff08c9) (w 0x133c4e74273887a 0xe541fe88fc939f 0x287e15383a4943b 0x211c26885450c26)) (q (w 0x1a844c085ab0b4e 0x1aac1e046a18e22 0x1742312c69f0c4a 0xe544d447118b2e) (w 0x5442d686d09443 0x289616184a49447 0x11a2310c6210e31 0x289e1e188d991b2))))))) (q (q (q (q (q (q (w 0x28a63db843d0f8d 0x80c515c39f0ac5 0x794516c16902a2 0x28be0e58131134e) (w 0x11a4518c0e30edd 0x2884355871f0d7e 0x1f243f0836f087a 0x17b42f885d90fb6)) (q (w 0x247c3e887df0fa6 0xf442c082cd0af2 0x2362519c9270b0a 0x28ba46cca2106de) (w 0xc3c1868a33115e 0x16141e883d905ae 0x28be25582a1124e 0x1e4519c3ff13b1))) (q (q (w 0x220c0658767146b 0x81c4208851085e 0x11742cd82030b3e 0x1f0446c87c6840f) (w 0x1ed43db87b31452 0x15943e248d981ae 0x18251cc585146f 0xe7c5114a3b806a)) (q (w 0xb1c01484a11432 0x73c5154a23858a 0x127c2d684f302a2 0xffc51989948b5b) (w 0x23624cac74d00f2 0xb3450485d90bda 0x26543db48d9825e 0x158c103815100a6)))) (q (q (q (w 0x158a00fc01f03da 0x261406785af03da 0x1edc4ca82a1135e 0x17b41cf88d9003e) (w 0xc1451185ad0bb2 0xc341668a371412 0x28bc097813105ae 0x1db200fc2a10956)) (q (w 0x7c00641ed81c6 0x7e09787b50542 0x7c103ca370b01 0xf444bf401f825e) (w 0x4bc1ec8a388b5b 0x7c18782d68b5f 0x7e15085ad0b5e 0x19402f832b071d))) (q (q (w 0x16be2f6853e8657 0x161246cc42b0769 0x23ec4dd499587b2 0x161a504c39507fe) (w 0x18740ee4a2387b2 0x28be00b80ce9457 0x28ce11180dd1395 0x278251bc4d30b45)) (q (w 0x5ec2a68501020e 0x146c10981d30676 0x170c44584c102be 0x1bd42d185a708c2) (w 0x1b2438786bf0e46 0x1abc359871f0dfe 0xe5451089d90d56 0x10f40e9c3fd0b16))))) (q (q (q (q (w 0x1de437ac77b0d67 0x276600f82cd0b5a 0x278626d82210b49 0x1ed251ec36b08c1) (w 0x110400f82cd03a6 0x1edc2d6812f13b2 0x263c1de41d3825e 0x10fc07188fc93b3)) (q (w 0x74e0e9865a947f 0xb341ca8a3f13ed 0x7c1fe81d30bca 0x29062b38584947f) (w 0x224a4c0c981108e 0xeb403c875b01de 0x260438a86ff0d46 0x1cf402082ff054e))) (q (q (w 0xdbc1ba8943104a 0x1c4c360846b06be 0x1fac10d80e30d42 0xa842bc8a3f109a) (w 0x74c2f285e10956 0x1aea51fc01f07fa 0xe5c2278303119e 0x1bfc15386a3074a)) (q (w 0x2604020871505fe 0xdd44a188250e7a 0xd7c19c836d06de 0xff42bc846508d6) (w 0x17a227c849100a 0x10405348cf8312 0x35c2bc8943104a 0x28ea4c0c0eb0e7a)))) (q (q (q (w 0x265c1638a43809a 0xd2c1ab88470ace 0xdbc16b8a03060a 0x1cf44c2898105b2) (w 0x35c07480eb0eb6 0x1c4c34386c1089e 0x21343f5821b0d42 0x168415082cd1096)) (q (w 0x92a227c3fd0742 0x9a42eb42018402 0x290c00646a18b3e 0x3a406b87491097) (w 0xb5c1a583570e56 0x260607582a105b2 0xf64501c045014d 0x224e1ec8892948b))) (q (q (w 0x1ce44c28a450e5d 0x3a406b82a10e52 0xa84449498581d6 0x291e1ec80a69127) (w 0x134c2c285670ebd 0x1a8c37f87150b56 0x224c523806d074e 0x7c1fe83d90082)) (q (w 0x26044c28777148f 0x179451f844f072a 0x12ac0e985c10bc2 0x3a406b801f0436) (w 0x28fc0e985e10f06 0x291c44987629303 0x189631289ba9127 0x224e1ca82cd1126)))))) (q (q (q (q (q (w 0x134c2c285670efd 0x1a8c37f87150b56 0x3bc3c187491376 0x7c1fe83d91126) (w 0xdbc5044893872a 0x3bc3c187770e92 0xdbc01f87c0930b 0x31402389f300c2)) (q (w 0x282435186ff0c6e 0xe541fe89bb00f2 0xa8442546378436 0x18dc3a483570696) (w 0xb5c1a58357130a 0x28fc22782a11126 0x74c2e085e10bca 0x260400f821b0956))) (q (q (w 0x1a8e0cf827a8c6f 0x1b1c23583750e55 0x67c39546c787fa 0x10d42eb825104f6) (w 0x1c642d3858911fa 0x1e0c36386c90cea 0xb3410d89810c6e 0x113c1ca83fd095a)) (q (w 0x17042f085e5147e 0x113e255801f03a6 0x1dc231bc2230ea1 0x74c2f2844f147e) (w 0x74c2d6898883a7 0x113e2b5858483a7 0x28da363c5ad0fa1 0x10fc3b746c98e32)))) (q (q (q (w 0xb345188a1d1097 0x1f4c2d687d1003e 0x10f44da489383a6 0x17ec3f087db0b16) (w 0xe5444987c90bca 0xb343e987d107fa 0x74e2d681d3003e 0x932449c23513f1)) (q (w 0x15ac49d48fd82d2 0x72c51689a69303 0x4c42b584ab0542 0xb5c187830d1302) (w 0x74c457844f07b2 0x1eaa0e9c2a10b5a 0x1f1c16687b70d66 0xb5c1a985cf0f6a))) (q (q (w 0x161c2a7856b07b2 0xa8409785ad0b02 0x7e0e9801f095a 0x74e35982730f91) (w 0x1ee2139c3d70b0d 0xb5c1e9830f825e 0x161c2a785cf06a6 0x7c25682a10b02)) (q (w 0xf5c22744ab8cb6 0x125415383b2915f 0xe924c0c54307de 0x261615685ab13ae) (w 0x196c2f1801f061d 0x9642e3430f8956 0x275c2d344ab8896 0x88c03c8409115a))))) (q (q (q (q (w 0x26260c4805c8cb7 0x224a4dac0d700cd 0x27e6148828f034e 0x98250ec56b0b05) (w 0x8e42db828f09e6 0x6c41304a2d8b2e 0x78a518c28f0526 0x59c2db855b02c2)) (q (w 0x291e20483a6947f 0x2b605580ad1261 0x29262b483c90b05 0x17e42c04a4b8bfa) (w 0x5240a5826c949b 0x293e24584b284db 0x542528c55503e1 0x25e43694a538a26))) (q (q (w 0x295e24d85a514ab 0x72c506ca0d13c9 0xa4c0b081e094b3 0x223446483a694b7) (w 0x8e443a88929193 0x8ac11d815094bb 0x297e4e383a88457 0x169a530c3d30b09)) (q (w 0x298e20489ef93de 0x49c0f14a658b16 0x782533c14b039a 0xd5428b4a698212) (w 0x29b650582e694d7 0x49a537c16b019d 0x122c2584a718052 0x1bae37f86ea94e7)))) (q (q (q (w 0x21c053801b03cd 0x29de0d4829094eb 0xa4414982630455 0x54411589c294f3) (w 0x29ee53c81b30352 0x29f621083810909 0xeac53fc9d70b51 0x1b4a540c2b309ba)) (q (w 0x251424a46d38dfe 0x2a0e01d8986928b 0x22d2542c0590159 0x197a543c2230812) (w 0x2ac054805700b2 0x2ae06c80d301aa 0x12da544c4d30b49 0x222a545c4fb059a))) (q (q (w 0x134c52b4a8d84a2 0x112c3c34a57855a 0x1b52547c8511106 0x17e42c346d58dde) (w 0x7940fe88fc8ddf 0x5fc14848fd83ce 0x224c0d882929523 0x3fc4fc826704c2)) (q (w 0x98c0d9815093f3 0x2a4e147829304be 0x2a5653c81a90455 0x1bf254bc13103e1) (w 0x15ec2d3897992f2 0x1be254dc58b1533 0x102454d4a9d9132 0x230e461857a953f)))))))) (q (q (q (q (q (q (q (w 0x2a862bd8a9d077d 0x97c0a84aa3872a 0x2a9e4c8888c954b 0x222a554c26503e1) (w 0xa9c24c48c39186 0x6400d81e09557 0x15ec4ae83a6955b 0x2abe27285b692bb)) (q (w 0x133c26485b710e9 0x2794149816102a2 0x112c46144cf94ba 0x25060c0894090eb) (w 0xa4c0f281e9039a 0x297654e857a83d3 0x171254ec08b076d 0x112c5514ab18e42))) (q (q (w 0x15442af81e29567 0x15442af81e6956b 0x2ae60c28290956f 0x98414881850ba1) (w 0x185630a80089577 0x30c06280490159 0x25e42bd4abd81b2 0x6a444949798b56)) (q (w 0x98c54881f0957f 0x2a3c55188509583 0xa4413188929587 0x96445a4ac58526) (w 0x252e135894a958f 0x932564c4090b4d 0x6f60b181bd029e 0x2b2e2ba812303cd)))) (q (q (q (w 0xe94566c0bb01a5 0x1bfc34f863d0752 0xefc35586af0e3e 0x7c2355c395055a) (w 0x9ac2e8818b8316 0x258c52346af8b2e 0x283c0f346ff872a 0x1bae37586fc941f)) (q (w 0x29a237ec6fb0af5 0x10245634a698416 0x19e433b4acf843e 0x2b46393827b0cef) (w 0x7c2569c25904f5 0xdcc2954ad584a2 0x266c04c81e495af 0x72c2ee85710d5e))) (q (q (w 0x26464c883be95b3 0x2b6e2c5844b0956 0x2b760e586af1335 0x160a56fc9cf0ba1) (w 0xbf2570c56b0bfa 0x10741da4ae3870e 0x8f4116815095cb 0x2ba603c8a4695cf)) (q (w 0x2bae0a4814f049d 0x2bb657381850e21 0x614577c55b0ba1 0x122c2574af19582) (w 0x23261ca88c895e7 0x276257ac01d076d 0x9ea391c7230896 0x12aa465c4d31196))))) (q (q (q (q (w 0x276612c858b15a2 0x188635386210b55 0x18fa353c58b14ad 0xf4c2c3463f8cf2) (w 0x2be62c584aa95ef 0x26c1e082cd05ed 0x174c28689ce95f7 0x9442e94afd8baa)) (q (w 0xc0c4d1867a95ff 0x134c26c89a3856e 0x29c653881e69603 0xeec2b084ed09ca) (w 0xf2c20e88c70766 0x127427a4b038116 0x158419781e7141e 0x107446383b30776))) (q (q (w 0xeea24ec08b0796 0xf2c20e849d0992 0x2a4a24ecb030116 0xa4a463cac5157e) (w 0x16da55fc2350366 0x7940f4855b0992 0x21a20f4c239051e 0x222a562c831055a)) (q (w 0x5ac0934b038896 0xa8416b4b058042 0xb1614f82c485af 0xb2a1cfc2a3073d) (w 0xa7c16342cb853e 0xb2614f82c8858f 0x13d228bc4cb0a2d 0x132427b44f58992)))) (q (q (q (w 0x13e626484f889ef 0x269a583c56b13c9 0x132c53549a78ad6 0x2c262fc8af694d7) (w 0x138a2dfc0830b7d 0x130427044e38982 0x72608281c889c3 0xb4a15bc297056d)) (q (w 0x40c08742d38532 0x140e2618502821f 0x1222280c4c30a01 0x15c44724489898a) (w 0x26b62b689ac91cb 0x28624c5c5731315 0x3bc5214a198ada 0x28962b98a249487))) (q (q (w 0x28fa54ec5771539 0x6bc4b94a3f8486 0x258614f896092e7 0x26620a6c14d09dd) (w 0x17ac4fc44c98992 0x1a9e25d86a689df 0x22924ccc4051501 0x15bc44248a58622)) (q (w 0xd0e2238342910b 0x295a4fcc4031465 0xa245764a338976 0x2a062608b0094af) (w 0x22516c56d1459 0x186400a40098c1e 0x1ae314806a802b 0x51a307c647028d)))))) (q (q (q (q (q (w 0x19340a346198c92 0x18a632981c8828f 0x7ea0e4c6550391 0x1a3418141fb8cca) (w 0x192634783028c8f 0xc0a326c6930605 0x1a5c18146538d2a 0xc8e34c83228607)) (q (w 0x12221a4c69b0691 0x1bcc2a644898d9a 0x195638685948a9b 0x18ea2cac7070b29) (w 0x1c7c035463b8e3e 0xd2638f834880d7 0xc8a00ac7130029 0x1c4c2a643238e26))) (q (q (w 0x18e633c86388a9b 0x183a0fdc67903f5 0x1c24323460f8e12 0x165638485948c8f) (w 0x1862004c70b0011 0x1c2c32446198e16 0x190e37b86428c93 0x19ea331c6f70cc5)) (q (w 0x1bdc33f46658dee 0x191637186448cf3 0x1a0233dc6e30cf9 0x1b8c0a3467d8dc6) (w 0x1936371864c828f 0x194a319c6bd0c65 0x19ac31a46538d7a 0x18be335862e8c6b)))) (q (q (q (w 0x32320c66b0c81 0xa8c006430b8616 0xa7e14f800c8547 0x32335c7930019) (w 0xa54006467f9022 0xa86150800c852b 0x32152c2a50019 0xc440064307860e)) (q (w 0x1a063d8800c8623 0x32346c80f0019 0x200c006468f8ffe 0x1a563f2800c8d27) (w 0x3234bc81d0019 0x201c0064699902a 0x1af6405800c8d37 0x32366c7cd0019))) (q (q (w 0x1d5400646e38e6e 0x2e0058312801b 0x1222189c56b14b1 0x15c451f4489820e) (w 0x1bde18488a48de7 0x295a383c0e311b9 0xa5c540470984fa 0x1c362ef8a2c8e17)) (q (w 0x1c4e2d584d1094d 0xed41d982bd0545 0x1d9a38fc56f083a 0x49a39bc2190436) (w 0x1d560f38a0f0036 0x1e4e438800b1031 0x1ec61c382bf05fd 0x15042cd81af0491))))) (q (q (q (q (w 0x15b427285bb0b6a 0x1f9647e81f08f9b 0x1ffe27383850a6d 0x13d4401c1710b71) (w 0xecc1978559100f 0x10741dd856f076a 0x203e0c081c09017 0x167c507824d03c9)) (q (w 0x153c47948118ab6 0x20760448680902b 0x21c60cf84d315ad 0x1842452c5050a71) (w 0xefc1e1839b05a2 0x112422286528737 0x21ac156883291bb 0x28fe15082fa945b))) (q (q (w 0x45c0f34a57853e 0x15c4540c1cb14b3 0x1f6c25c87d695af 0x21ac25c887c95db) (w 0x20cc25e886a9603 0x1dfc25e87769617 0x12e425f8828961b 0x20e425e8822961f)) (q (w 0x21a425c887a9623 0x20462a788109627 0x2c5641c84b91079 0x2c5e10d821f0e9d) (w 0x1f5a403c8070b69 0x1aa58cc7cf097a 0x2502035c1c70152 0x4ec09c81f104d2)))) (q (q (q (w 0x2a609785050952 0x22742d589811511 0x21c426986e9112e 0x34c54280d4838f) (w 0x14aa02dc0d500b6 0x12fc1b9857b0dd6 0x20b40cf87388dd7 0x13a409689ce9303)) (q (w 0x141445285d10962 0x4bc2584a858916 0xa4258ec5051637 0x1c26573870904ce) (w 0x2a92442c4d11109 0xa4c14781a70362 0x2c7e1318290954b 0x2c865528ae7034e))) (q (q (w 0xa3a591c2a70771 0x940f147098e12 0x6040a88a67039a 0x7a4149828f0de6) (w 0x78458280ce94cf 0x125c2a185a2964b 0x1262593c897113a 0x1b42a481e10212)) (q (w 0x23d444b83ad074a 0x16e40b38938875b 0x165c2e949398b76 0x8e42b88a669653) (w 0x6c40d3815094cf 0x2cb6128828a9657 0xc0a4afc43912bd 0x1492597c36506da))))))) (q (q (q (q (q (q (w 0x138a598c4c10986 0x1192271c6530dba 0xfc421c895f11b6 0x2cce03683a88873) (w 0x13d259ac2650f11 0x22441d34b378666 0x1b0435f88f51162 0x6140a84b3988ca)) (q (w 0x2cf600586949677 0x24c259fc04d00cd 0x118427e859307f6 0x2d064af85c90b8e) (w 0x2d0e026803700cd 0x11aa5a2c5df1651 0x96c2e3436d86da 0x41c24b879c968f))) (q (q (w 0xd142914b498206 0x206c2698494868b 0x2d2e14b829d101a 0x20e45a6c58b1511) (w 0x199c1124b4f9082 0x134c1fe8b26844b 0xcc401182c88ccf 0x2d462c785a68663)) (q (w 0x5e42e24215842a 0xa5c1d2417782ee 0x177c4894b538536 0x2d5e262849696ab) (w 0x994146823515f9 0x55c2d54b598bd2 0x8461088b5096b7 0x2d462b882391275)))) (q (q (q (w 0x27925aec5050a7d 0x126a5afc5710472 0x170a5b0c31b0642 0x171a5b1c4c70986) (w 0x2d9e1298b658b26 0x2da62ed85df0fe9 0x2da43fd85f510f9 0x1fe42f4888296d3)) (q (w 0x12525b4cb6910f6 0x2c40694b6b8642 0x2d5e2608b5696db 0x55e26f81570b49) (w 0xa7a4fac9f50b49 0x26940ab4b6f8052 0x56c5ad415789be 0x175c282860896b7))) (q (q (w 0x141425a4b718ba6 0x1fce3f98b3c96e7 0x21f259ec6e10a01 0x244a5bac7470376) (w 0x15c41218b7789da 0x27b627d89ec96f3 0xc6618a8319111d 0x12c25bdc6e50a01)) (q (w 0x4c42584b7d8a0a 0x176c5bc4b7f8a12 0x2d640d98afc9703 0xa325acc5e904ca) (w 0x2d9c4984b8384c6 0xe5e1cb83a496cf 0x2e1621684190f25 0x2bf25c3c59b0b79))))) (q (q (q (q (w 0x2b7a5c4c5e904c2 0x17a40d981a904c2 0x2e2e2cd85b695bf 0x22741d284910b45) (w 0x142425a4b8d91ea 0x11042c589ca971f 0x2e4e47a83a89723 0x5425cac40308c9)) (q (w 0x9825cbc1b30352 0x82c30d4b7996f2 0x134c30b43ad875a 0x13fc5a04b9987fa) (w 0x24fc16582fa9683 0xbf400e82f4927f 0x2e6e47b83a685fb 0x236c2e14b9d88ca))) (q (q (w 0x27ec0f248db88ca 0xd3c28b4b9f8122 0x2e8e1fe861e9743 0x223a5d2cb531001) (w 0x227447a84dd0566 0x223e09581f089bb 0x15ea54cc5451531 0x2ea63618ba792b6)) (q (w 0xc3c2584bab88ca 0xa82187c5c1095e 0xec420d84110016 0x2eb61a982d68823) (w 0x1db25d7c36f08c1 0x20c4a44bb1887e 0x2ed62fd85869767 0x7925dbc0e90c19)))) (q (q (q (w 0x17f42c34bb98106 0x15fa5dec3d51777 0x2a1c3a6457f8bde 0x1a043da87b71506) (w 0x1f1c12c8a610ad2 0xf542bf87c50bc6 0xf545de87ad0b0e 0x15ac5304bbf8eda)) (q (w 0x1a025dfcbbf0f56 0x2b3c3e34bc19506 0x2b3e2f785e30f8a 0x1a025e1c5e30b05) (w 0x15a41db4bc58076 0x25761ca895c978f 0x1d343da80790f6e 0x16ec1f78425083a))) (q (q (w 0xa4c3e081670972 0x97c57381511526 0x1efc53387ab04c6 0x2f265df87c30f76) (w 0x15c45e5ca750d01 0x2f360f987ab0396 0x5842db85570941 0x2b9c0a8829309e6)) (q (w 0x2f242b6826304be 0x1efc5e687ad0bee 0x2f265df87c307aa 0x29c54380890f69) (w 0x1d34340803b0f6e 0x1eb413287c71782 0x29a543c25103e6 0x296a5e7c03b010e)))))) (q (q (q (q (q (w 0x296e2f58261046a 0x2f3e3d58bcf0d01 0xf545e487c5150e 0x2a1e3b68bbf0f86) (w 0x17dc0f4c57103d1 0xf545e280a69793 0x2f3e1ea8bce978b 0x174401384ad05f5)) (q (w 0x2f4655480970d02 0x1ed422584091191 0x1b434080890f6e 0x7fc5e88bd38f8e) (w 0x2bac0b181510406 0x16843df828f0522 0x2f4a575cbc10e9a 0x2f043a68aeb0bd6))) (q (q (w 0x2f3c0e881f30f5a 0x1db45df87c307aa 0x1eea575cbc5150e 0x1f1a5e7c4b914e6) (w 0x1ed45e78ab30e22 0x1f0434080890f6e 0x2b9c5cb817f030a 0x17dc1478291045a)) (q (w 0x2bac3e28bcd0f5a 0x1efc3b68a87178a 0x2a1e5df87c307aa 0x232c12c88e30f8d) (w 0x15a43dd87b50812 0x1f1410f8a610ace 0x2c243e0857f033e 0x134c25c897895d7)))) (q (q (q (w 0x1f1c2f388f292f3 0x186a584c25104b2 0x256c2d5857b0922 0x87c3378671113a) (w 0x1d3420480fd0f5a 0x5c42a0467181e6 0x23cc4a5811d03c2 0x1edc45a87c70bce)) (q (w 0x9ec0c980950d02 0x1f041c38b090ce2 0x1ed410f840912f2 0x15d42bb87c50f76) (w 0x1f0c3df854f0ae2 0x1cbc07e87ad15d6 0x1db4079874d01f6 0xbfa338c3d501ae))) (q (q (w 0x67c3e08979870e 0x1f1c33b8ad29613 0x17cc57d8add0d6a 0x2c2410587bf070e) (w 0x79434081e70052 0x1eb404d86710396 0x1db407d872f01fa 0x1c7c3da839501ae)) (q (w 0x2bee3db809507aa 0x2acc3e385dd0d5d 0x1ed457d87c10972 0x1f0c3df871f1336) (w 0x1cbc07e87ad15d6 0x1db4079874d01f6 0x19c40f283d501ae 0x1a0456587bb0f6e))))) (q (q (q (q (w 0xbda57dc0950396 0x11e423886a1095a 0x12b423782fc88e3 0x7c423885d10ba6) (w 0x93410189d90f8e 0x2c2457d87c511fa 0x7943db80290416 0x1a0404d81e7141e)) (q (w 0x1cbc07e87ad012a 0x35c3b680f301f6 0x1eac33881cb07aa 0x1eb457587c303e6) (w 0x3f43b6874d0e5e 0x2a1c06b80f301f6 0x2540f2420387aa 0x25b2126c5710396))) (q (q (w 0x226445887b70896 0x9640cf827b0cda 0x17742f987c70f82 0x3ec397876d01ae) (w 0x93410580fd0f5a 0x11c622586aa88df 0x1a0456587b70f76 0x96406b81cb012a)) (q (w 0x127456e87b50f8e 0x1d343d6824d08de 0x1efc07980fd0eda 0x964238424d8ae2) (w 0x1eec3d687c701b6 0x2d4456c88d30e9a 0x29d40468acb0f6e 0x934340876d010e)))) (q (q (q (w 0x11743df81cb0ae2 0x15fa046c2030f66 0x10741d9424d87ae 0x11c627285b488df) (w 0xc242cc856d0722 0xd34156845b0f76 0x23d4242847f0752 0x223446486ad07de)) (q (w 0x1db422583950f66 0x1eac03c87b70f8e 0x98c0b381be88f3 0x10941478a930b76) (w 0x17dc5908977047e 0x1c2224ec7bf01fa 0x11e43a644ad84ca 0xc2437b839088f3))) (q (q (w 0x121423f834d08b6 0x11e623c87b5083a 0x1f1c3e084bf1565 0x2c7a2bfc7bf095a) (w 0x2a4c1168ae7172e 0x234c3db857f0ce3 0x12743b684ad08f2 0x1eb407e85f71642)) (q (w 0x1eac12687c303e6 0x1ecc22e87bf011a 0xeb437e408d8406 0x2b2c3404479855a) (w 0x258c523806d093b 0x102454c84790f76 0x72c24e457f8396 0x12f43dd8095093b))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c0f987ab0afe 0x87c10187b304e6 0x3cc3a680fd0f5a 0x1502350c08d0f8a) (w 0x1f04239841b09f2 0x12f401481c70766 0x6f424e87bb024e 0x15dc50781e503ce)) (q (w 0x7cc3d589250396 0x3ec39782030f66 0x1d3407e87ad043e 0x1ed404687c501e6) (w 0x49e22e86a111a6 0x1ed40938a490f85 0x29043dd41278d42 0x9ec337889d1512))) (q (q (w 0x1f042c58259033e 0x6f62f185f90f8e 0x15dc1d98a0f14e1 0x1eec25e857f0f6a) (w 0x1eac0e58095093a 0x11dc0de87c303e6 0x1eb410f812708ea 0x3f43b6874d0e5e)) (q (w 0x1ecc06b80f301f6 0x49e04687c50406 0x24942bb8755014d 0xe420e3c7ab0f6a) (w 0x1f1c23e847f0bce 0x2acc186830907d2 0xd43db88a70192 0x20c0538681002e)))) (q (q (q (w 0x15fc23c874d07de 0x1a0200bc7b3097a 0x1d3404180a7155a 0x1db2239c20b043e) (w 0x72c0e38473002e 0x2a5a00bc7bb0f56 0x2c944fd81c784d6 0x1d343b68af90f8e)) (q (w 0xea41f7840900da 0x1be447a83ad1162 0xab41ca857b0df6 0x12f400b88d30f6e) (w 0x1ecc22e87bf0f76 0x1a0200bc7ab0396 0x1eac00b849d010e 0x2343e2820303e6))) (q (q (w 0x72c5e54017824e 0xf5c3d5856b075b 0x37c0de858688e7 0x6f61eb80350e5e) (w 0x1d343da8acf0b0d 0x6f405380810112 0x86c34087b70eda 0x5c3e183d708e6)) (q (w 0x5e093808d0f8a 0x17ac139857b0f85 0x162c44b87c70df6 0x134c3d68a8913ea) (w 0xf5c5dd41bd855a 0x784041874c88e7 0x7542d187ab0812 0x125424d85430212))))) (q (q (q (q (w 0x225c37e44778416 0x1c540de847709f3 0xab423987c3174e 0x5c3d682030f66) (w 0x1f143e087bb09a6 0x207405341bd811a 0x6f423bc7b511a6 0x11da0dec12708ba)) (q (w 0x160a23bc12708ba 0x1eb41eb85fd0ace 0x1bfc3a6457f802e 0x1f1434080810f6e) (w 0x2cea350c06d011a 0x174c2ea81630b3e 0x17ac132828f0522 0x1efc3b68ab30f8e))) (q (q (w 0x1f0c3db8aa3086a 0x49c0de84770afe 0x1f0a0dec0170f5a 0x6f425f847788e6) (w 0x1eb410187b30f82 0x2a543a641bd802e 0x1efc46387ab0cb6 0x5c3d685ff024e)) (q (w 0x2a4c04687c50b16 0x1eb42ff81270f7e 0xd2c16b457f802e 0x2b7c257853f0cb7) (w 0x1edc2bf87c70a0a 0x11743df80a711a6 0x122c0de85ff024e 0x11cc3e184bd0f76)))) (q (q (q (w 0x80c3d980170f5a 0x12c40f782908dfb 0x1c263df850515be 0x1ed42bfc57f0f6d) (w 0x49c38487c7103a 0x12f43dd848b0bfe 0x5c3d684730f86 0x982384c2030f66)) (q (w 0x14e4148875589d2 0x25b62828adf11fb 0x1bf60de87090df9 0x1eb4384c50515bd) (w 0xa42524c7bf002e 0x49c5248a7184ca 0x5c3d681bd0bfe 0x2a561eb86ee950f))) (q (q (w 0x6f437786a10f85 0x6f609380a70dfa 0x29c0de881d0f69 0x2acc3b641bd824e) (w 0xf5c46987c30f6e 0x1bf454387c7037a 0xb4400441bd88ba 0x1a241d482e700e6)) (q (w 0x223435686b111ea 0xab43408395001e 0x160c3d585670f76 0x1e2c0fb8ae10cc2) (w 0xf5c225802f0f5e 0x1db455987c30bfa 0x1eb410187b3037a 0x1f02004c7b7002e)))))) (q (q (q (q (q (w 0x11cc3e184bf0afe 0x1eb410187b30012 0x141447e4009802e 0x12f43e087bb1492) (w 0x1efc23987c3097e 0x17ac09382030f66 0x197a2bfc0170f5a 0x136c038807705a2)) (q (w 0x1bfc204821505d2 0x5d43a683730dd6 0x13bc44982370e5e 0x1ef43d7878b0f7e) (w 0x1c0c34586fb113a 0x2bc411541758af6 0x5d43d58ae90e9a 0x64c1ca87bf04fa))) (q (q (w 0x1bec47a85eb14e2 0x99414741758af6 0x1f043d985eb02ea 0xf5c2b38bc2842b) (w 0x29c4524821484fb 0x1f14101827d0f86 0x6f40178127011a 0x15fc00b87ad0bd6)) (q (w 0x1cba10ac0090f8e 0x5d42698a310dd6 0x29c40c98a490f82 0x6f401781270f7e) (w 0x1eb42f5808d0f8a 0x243e3857f002e 0x8543dd82030f66 0x1edc00b87ad08ee)))) (q (q (q (w 0x153c0b084a68013 0x173c3dd848b04c2 0x13ec26884d30baa 0xbac294852b054e) (w 0x17ac3df848306be 0x20741d941758326 0xd7c23682eb054e 0x2c3404215805e)) (q (w 0x114c10a88950836 0xbc3df817508a2 0x1c0c380868b0dda 0x29c452487c10af6) (w 0x80c3d985eb0afe 0x6f400b87ad024e 0x117400488d30f6a 0xeb20bac08d0f8a))) (q (q (w 0x234c3da87ab0aee 0x2a6c110864a842b 0xfbc1cd825d04b6 0x1db41d9844b1606) (w 0x25c340800f003a 0x22643de87af0f16 0x96e2bd86f91162 0x1a041d6c01b1449)) (q (w 0x96c25e87bb0916 0x80c3d987b7042a 0x6f4093808d0f8a 0x117400488d30f6a) (w 0x292c3e181750f8e 0x5c3d680090f6a 0x1f1445187ba8013 0xedc348856f0ae6))))) (q (q (q (q (w 0xb3c2a283930732 0x22641e1839b077e 0x3841f784630d7e 0x1cbc1d9843f06e2) (w 0xd400e876d0f66 0x1a043db800f0076 0x1ee43de87af0f16 0x5e40e80a70012)) (q (w 0x1afc046c899077d 0x5d62c589f8824f 0x1eda0dec89f08cd 0x8563dc82039762) (w 0x49c232425b8012 0x11b61b88a26824f 0x1eda23bcba908d1 0x100c5d544db887e))) (q (q (w 0x15fe25c87c089df 0xdc43d9465f8f76 0x1afc1d98469057a 0xefc093889907de) (w 0x1cbc06b80950d02 0x1edc21f839301f2 0x14bc5aa46a18eda 0x1c442868ae7051a)) (q (w 0x272c2c488f28ddf 0x1bbc3e284030446 0x1bf63df881509b6 0xeda0bac44102e9) (w 0xaf4340481d812a 0x6cc29c481d903a 0x170c161812509f6 0x1394458849f0942)))) (q (q (q (w 0x11a43dd86bf0916 0x20743d98371097a 0x110407c872f01ae 0x2541da41b38eda) (w 0x2eac44fc3ef112b 0x1f1422081d10366 0x1a8437e87c702ea 0x3c43a6876d01ae)) (q (w 0x228e11e81248367 0x127c25085b70586 0x12f43dd848b09ca 0xfbc5d5881d0f66) (w 0x1f140d98589112a 0x1f1c22081d102ea 0x3c43a686a10dfa 0x1f120d9c76d01ae))) (q (q (w 0x1f1c0d9856f02ea 0x3c43a6876d0dfa 0x12fc3d941b381ae 0x256c2bd86fd903a) (w 0x35c40ec4690d86 0x100c25c8baa912b 0x15bc2b987c50f76 0x6cc3e08375112a)) (q (w 0x3c43a680d709b6 0x1a843b680f90e5e 0x162c4ce87208367 0x225620182231116) (w 0xdd43e084ed0a81 0xc7c06248d386be 0x125c49881d503b2 0x12e427f84fd092a))))))) (q (q (q (q (q (q (w 0x13b427987c10f76 0x150c2c985b709a2 0x17242e3895f0b12 0x1afc31c88971162) (w 0x1e2c23386cb0d82 0x1f140a987bd0f5e 0x15bc469889f112a 0x1f1c22088950f8a)) (q (w 0x98c12f826502a2 0x6cc128827f0506 0x1cbc3b686a10f7e 0x1eb4078874d01f2) (w 0x35c2d687c303e6 0x6ce00487b9002e 0x17d43e083751039 0x3e439780d70ade))) (q (q (w 0x13ba0eac76d09b6 0x134c3dd85730dfa 0x119c360889d0b56 0x88c20180d706ea) (w 0x17a40ba87c684ff 0x7543e2827f0f82 0x1db435081b309b6 0x3c407c874d0e5e)) (q (w 0x16b43e181f30f5a 0x5e00487b9002e 0x1db4574854513f1 0x272a0d9c0f10e9a) (w 0x23d457482230a8a 0x7561fe84650d82 0xef41d282dd0af5 0x2f043d987b7072a)))) (q (q (q (w 0x256c0d981d50e9a 0x1afc36188f51132 0x6ce1fe84650d82 0x1ed400487b90406) (w 0x177c256427f802e 0x11045a287c689df 0x1c42350c4350eda 0xe543db46fd8bbe)) (q (w 0x183436088f51376 0x1ee435080f10e9a 0x227e25f857a903b 0x1b0c5e0895b0f66) (w 0xdd450484690e9a 0x23ce2fa867091a7 0x20743db88d30f82 0x1efc13f87c50d42))) (q (q (w 0x5c3da80090f72 0x12fc1b7847684ff 0x234e1ff88c8903b 0x2f04053874d00da) (w 0x1f0440e87b30082 0x1efc3508b210bea 0x6ca47ec0f90f6e 0x1edc47e87c51762)) (q (w 0x243dc827f0e5e 0x29a0d9c0170f6a 0x1cbc040827f806a 0x1db406e80e10e9a) (w 0x6cc47ec0d70d02 0x161a0d9c0090f72 0xe540934a318bca 0x292e3db8a291493))))) (q (q (q (q (w 0x28c647e8a3107fa 0x1f142b285f10b05 0x1ee40d987c31462 0x6ce00b87b50012) (w 0xff44e581d71671 0x5c3da88fd0b16 0x1ee43b6844104a2 0x6cc13287c70012)) (q (w 0x1e41ff8b389463 0x2a1e06b80f10e9a 0x1d340298081019d 0x23f452583ef07fe) (w 0x1f145738a870d02 0x1f1c3b684411462 0x98c12f826502a2 0x1ee43df81b304a2))) (q (q (w 0x6ce00b87b50012 0x1a7c518c8991119 0x2a1e2b285849497 0x1f1c2d585e113d5) (w 0x272c360858b113a 0x16142b387bb08ca 0x1ed410d83fd0b0e 0x38c0f987c3002e)) (q (w 0x6cc3d680090f72 0x1eb40f987c31472 0x243dc84db0366 0x6ce2f08586802f) (w 0xe9a00bc0170ed9 0xdd429544db83ae 0x8ec55d822a93d7 0x2a5e21f81269473)))) (q (q (q (w 0x23f43db876d072a 0x2ab41fe87c4955b 0x1ed400487b91292 0x2ace00b87ab0106) (w 0x2ab255dcba90c19 0x1ed43dc874d07fe 0xa3a556cab30012 0x49a559cabf04c2)) (q (w 0x2a741d9839307de 0x2b665d4846a959f 0xa43db843f159d 0x79c47e86810eda) (w 0x22c00487b90396 0x5c3d58aad0aee 0x272c2a28126802f 0x2ab619a84f691fb))) (q (q (w 0xa3c2f4857f1545 0x2e322bfc7bf04c2 0x17d45334acf8b16 0x12e43e08acf0f8a) (w 0x1efc2bf87c71546 0x1eec1ca83bf0d5a 0x1ee40f681268aff 0xf3c3da83950012)) (q (w 0x15fa533c0170f6e 0x1f1208ec1e1023a 0x47410582390b56 0xe9444e87bb0922) (w 0xe541df86ad11ea 0x2adc252411d9546 0x4742ba81230aff 0x1ab447a83a5054e)))))) (q (q (q (q (q (w 0x299c3d68395077e 0x1f0c1e787b504b6 0x47600b87b707b2 0x1edc1e78a490f69) (w 0x35c00487b9002e 0x243dc8bb1023a 0x25243a6411d8f6e 0x4741fe83ff0f8a)) (q (w 0xf3c3da80090f72 0x27042d5411d802e 0x26408e86809383 0x12e43dd411d802e) (w 0x69c1ab805c9493 0xd7c030806705f2 0xe94230804d054e 0x23d435f874d0e5e))) (q (q (w 0x1ab444c807901c2 0xefc46481270eda 0x1ed41ca86810076 0xbe63d587b7079e) (w 0x1d3436088f51375 0xbe406b80f108ca 0x1edc1ca87b9042a 0x8563d583cf0f6a)) (q (w 0x1a0217cca310d7d 0x28c60788099142e 0xbe423480e10ed9 0x17d43e0872f06ea) (w 0x3c411f8a31051e 0x1edc14785df1452 0x24c2518c23f01e2 0x171c1a084ff0b26)))) (q (q (q (w 0x226445883bd0b92 0xa9c59980ce94cf 0x122c50c849f02d6 0x15ec25c87bb09e6) (w 0x1e2c533869f0df2 0x54c1ca87bd0f5e 0x15b4524857a959f 0x1f045338acf0df2)) (q (w 0x1f1c514815311e6 0x98c12f826502a2 0x3c411f8a3104a2 0xffc1f887c50e9a) (w 0x8541f783fd07f6 0x4743d581f30f5a 0x1ed43e187b7072a 0x1e2c3df83cf07b2))) (q (q (w 0x243dc87bd0f5e 0x2d042e4411d802e 0x1be438188b11202 0x38440e42158af6) (w 0x21406780510e5e 0x1e2c25f82150f6a 0x3c41b787bd0f5e 0x5440a98251047e)) (q (w 0x110413187bf04be 0x28c613287c70eda 0x17c42b2893914f1 0x1efc1318a310f86) (w 0x1a02518c23f01e2 0x33c0b281bf009a 0x3c411f828b0132 0x2dc1ce83b882cb))))) (q (q (q (q (w 0x33c065802307b6 0x5940a780990d02 0x3c411f828f0be2 0x5942b783da82cb) (w 0x1ee4518828f0be2 0x8fc07885190f66 0xa3c2f883da82cb 0x594215823f01e2)) (q (w 0xdbc25f82149463 0x19845b28618842b 0x172427f821503ee 0x54c23086bf1162) (w 0x1db40a887c70882 0x944131825f04ca 0xfbc21587b51462 0x1ebc3c587bf02ca))) (q (q (w 0xdbc13780170f7a 0x243dc811d0f66 0x2d4405184ce82cb 0x1f0c3d589330be2) (w 0x1ebc3c582151376 0x5440a985a10f7a 0x23d413187bf04be 0x1afc45888910d82)) (q (w 0x11041b780dd08d2 0x9943e382510eda 0xf4444f87c28147 0x1b0c4ad80a30f6a) (w 0x1f1c22080dd08d2 0x28e1b782650eda 0x7de3d5892516a1 0x207410ac0dd0ed9)))) (q (q (q (w 0x28c1e887c30d42 0x18665d48460899f 0x1ecc267857907b5 0x2645a846618f72) (w 0x10d45948a288d43 0x26ec47a86c108c2 0x1edc1ca86a10f56 0xffc33087c30be2)) (q (w 0x1d3405184cf0f6a 0x1ecc1b7801702ca 0x28e00487b9023a 0x59606e84411039) (w 0x1edc3b6843f0c31 0x12fc00487b906de 0x133e08e87b30f86 0x3c167839b0d21))) (q (q (w 0x1ebc3c586810786 0x1be444c8bb10f7a 0xfcc20087b70af6 0x1f1400487b9099e) (w 0x1ecc3e184bf0146 0x26e43e344cf823a 0x160424f85e509a2 0xab43dd85670916)) (q (w 0x23d444e83a5054e 0xe541fe84610d82 0x1edc3da8bb10c33 0x28c3e284cf07a2) (w 0x5c00487b906de 0x1602051c11d0f66 0x133e2fd8265102a 0x1eac3a682511129)))))))) (q (q (q (q (q (q (q (w 0x6ec4638a790522 0x18641b8872f01f2 0x133c3e385fb0f7e 0x1edc3da8203040e) (w 0x16ea103c3d10bf6 0x12841d782c31146 0x1eec272848b093e 0x1b0c4ad857b097a)) (q (w 0x744397837108d2 0x15bc0fb80d701f2 0x81c3e187bf11e6 0x25b43dd41f78742) (w 0x15ec2c584bd0f8e 0x1b0c44e895b0b4e 0x1d3420184610d82 0x274549820b14f6))) (q (q (w 0x1f0c0fb87c50f7e 0x22543e343af840e 0x29c43d5874d04a2 0x6ec4638a7b0522) (w 0xebc1b8872f01f2 0xf6c3df81f70f8a 0x1ecc05187c1040e 0x243dc8017023a)) (q (w 0x1eac492893c83ef 0xe841288281112a 0x82c10a89ca875f 0x162c20183af0516) (w 0x17d43e285e90f8e 0xdc439781bb01f2 0x27c59f8680842b 0x6ec10a874d075f)))) (q (q (q (w 0xd7c1b8872f01f2 0x12841f78a6e842b 0x15cc24584e908c2 0x12f439287bb1202) (w 0xa04461888b02a2 0x1efc128826304be 0x17a43e385f50f8a 0xe6c59e85c2899f)) (q (w 0xb3c12e88991162 0x11a4513896f0d7e 0x198625481f08c33 0x17c11585310312) (w 0x6ec026828b075e 0x1db430c80e10e5e 0x1efc04f8681001e 0x1f1c2c587af0f16))) (q (q (w 0x3c42fa87c50bd2 0x3c404284cf0f82 0x1f0410387c3042a 0x1eac492893a8313) (w 0x1eec10582230ae6 0x2ea444e84bd0b4e 0x1d3420184610d82 0x1f1c2c582150312)) (q (w 0x7dc2fa85e90f8a 0xf6c1d087c30f6e 0x1ecc05187c1040e 0x243dc8017023a) (w 0x28e00487b90406 0x626274811f0941 0x22320fbc0791191 0x28343404207931e))))) (q (q (q (q (w 0x7cc3d581cb0ae2 0x1eb44e282158f86 0x8543d643af8146 0x3a450442158146) (w 0xea40ec8498899f 0x226407188ec8c33 0x12c2350c3bf0eda 0x186200fc4af003e)) (q (w 0x1a8230cc8f5112e 0x28a43e0839506de 0x17642f687b70f6a 0x1ee41d7821507a2) (w 0x4743d980170012 0x11a210ac0a30f5a 0x1eb21d7c0e3087e 0x1ecc1b780a30d42))) (q (q (w 0x2ec400487b9023a 0x1f02350c0090f72 0xf6c2b286a11422 0x47400b80090742) (w 0x205637c857a8d43 0xefc3dd8899097a 0x1eac4928203093a 0x1ed41e887c303e6)) (q (w 0x5c00487b90d42 0x28c3d6811d0f66 0x22561f78baa8d43 0xa43dd83b9097a) (w 0x72c0f38681093a 0x80c3a680e91147 0x7cc3d58925048a 0x1ed41e8856f0f86)))) (q (q (q (w 0x1ee43508393072a 0x4743d980170012 0x1edc10a80a30f5a 0x1a8624584a0842b) (w 0x23223cc4bd08f1 0x15ec45186f90726 0x1eec2bb80e3097a 0x1edc1ed82030eda)) (q (w 0x1ecc3dc8099093a 0x1f0c0f987ab0f86 0x28c3d6811d002e 0x122c30942038012) (w 0x16ac15387bb09a2 0x23d444e861b13aa 0x54428987c6893b 0x1eec08f888b003e))) (q (q (w 0x22c42af81cd13aa 0x1afc0f281e111ea 0x1d3423280830d82 0x82c138821f04f2) (w 0x1ed41fe83950f7e 0x1f1400b87b707a2 0x1ecc05187ad042a 0x96c00487b9023a)) (q (w 0x1f1a08fc2030ad6 0x1f042c085e11116 0x1184232836f04ee 0x47c24e86c10e42) (w 0x1ed41fe83950ad6 0x80c00b87b707a2 0x28c3d682150f8a 0x243dc811d0f66)))))) (q (q (q (q (q (w 0x7b4232411f84b6 0x1eac10d849d0d82 0xe541fe825b023e 0x80c1e887b70f6a) (w 0x28c3d682150f8a 0x1ee400b811d0f66 0x63c0c540178012 0x1afc2a2808c8147)) (q (w 0x2aa208ec4690e0e 0x47e098851315de 0x16240c5c9b108c9 0x7a0f6c5b707de) (w 0xd0c1a442038916 0x22c444c84fd059e 0x170c27d8202842b 0x96e35f88b10407))) (q (q (w 0x273a138c6e70a45 0x252c2ea85d30146 0x9e62f285d284ef 0xd0e1e382bb0761) (w 0xea205ec0bd01a5 0x12761568349928a 0x2c82309c4351119 0x67c29440ff81fe)) (q (w 0xec401383b48dcf 0x228e01c89868e0f 0x782461c3fd16a5 0x2eda492c3b916de) (w 0x3844e94933887a 0x10fc06e8126927b 0x25b61e5891492b7 0x23e04782bd0765)))) (q (q (q (w 0x173a4b7c11903c1 0x15445349b18a0a 0x142c22985d480ab 0x28261ff8ba493a7) (w 0x16f2514c2c30771 0x16da518c56f0856 0x13cc2b68597047a 0x29be2b78ae49493)) (q (w 0x201434f88991441 0xa5c14d8299074a 0x2b7e2ec8b28959f 0x792570c0e308c9) (w 0xa644d54ae58ad6 0x134c31049ab852e 0x203410d88c307fa 0x15a42b387cb1002))) (q (q (w 0x18862b2881b0ad6 0x1a9425d86d51695 0x203428288c31026 0x15942b3830f1036) (w 0x2d2a575c5810aa2 0x203425d82e51416 0x15ea505c2970532 0x2002577c68b0e06)) (q (w 0x21446c4af191c2 0x15b423848d98ade 0x17dc07e847e88e3 0x1b40458af095f7) (w 0x2c262728b8a95e3 0x12923d8c03b0f61 0x15b45574b218916 0x11442ce83ec955f))))) (q (q (q (q (w 0xec42ac85b49667 0x2cee2b783250652 0x14a25a0c58b0de1 0x28625a5c19f06e6) (w 0xe414a4b6582c2 0x2e364b183a49717 0x28244004ba587fa 0x2e2e5c587ae9413)) (q (w 0x79a5d3c43f0ee5 0x2e9c3d7811915e2 0x7cc3e581cb0aea 0x2bc640282970532) (w 0xecc24f83330865 0x22c2ae839d16a2 0x15d40e585bf153a 0xef435688f51412))) (q (q (w 0x15d42df8ba70ea6 0x201414d82990396 0xa6431245bf9012 0x2012312c8050536) (w 0x8fc5174a09974e 0x230c1f7881b052a 0x238403680a7074a 0xa5c312875301e2)) (q (w 0x1ab447a85bf0f96 0x2bc43f18a09077a 0xa6c40288090532 0xa542ae83ac8b7f) (w 0x20042b98097076e 0xbfc3fe43ad8b7e 0x1cd4234835f06e2 0xa52312c0d701f2)))) (q (q (q (w 0xeb431280a70112 0x226435f85bf1002 0x2bc43f18a09077a 0x201414d82991012) (w 0x16fe0978138875b 0xa5400486258236 0x1eba004cb8b075a 0x290440b43ad8c4a)) (q (w 0x29741e040098012 0xa6c14c88050e6b 0xa5404f83ac8ea7 0x122c08d84a4875b) (w 0x261d680089187 0xfbc26888a9103d 0x15944ea84951352 0x282c47a88971132))) (q (q (w 0x26ac1b786870d0a 0xa5c14d82990976 0x29aa1d6c80d053a 0x23fc3f180a30bca) (w 0x15442aa8621003e 0xf642c285870f5e 0xeb628c83ad0ffa 0x241d685ad1001)) (q (w 0x205c25c8734875b 0x203414d8299075a 0x45c14a43ad8012 0x4e43f181f30f96) (w 0x1ebc097804512ea 0x1be42bd84bd0ffa 0xa645d383bd1132 0x207a14ac8130536))))))) (q (q (q (q (q (w 0x206c2fd85e103a6 0xa645438587089e 0x28420e9c5ad1002 0x178457546218aca) (w 0x206c1fe8acf103e 0x74c1ec87fd0c42 0xa5440b85ad1002 0x2440683ad1026)) (q (w 0x2be43b941d3900a 0xf5c2c242959162 0x1a160e98809075b 0x162c54482950e1d) (w 0x1f8c409881f0436 0x161c23985f90bc6 0x2014342856b0f96 0x20341eb824d1036))) (q (q (w 0xa560e988090012 0xe1c342c04505fd 0x204c3fe87af0d0f 0x2440684b9097a) (w 0xa5440b81d31012 0xa543a988168e6b 0x12f43a947358e6a 0x74c40483d50ffa)) (q (w 0x244068295102e 0x15bc1d840098e6a 0x177445541d3883a 0x15dc0f34295883a) (w 0xf6452047358116 0xa42df87ae8ea7 0x26004829f003a 0x4640e5857503cd)))) (q (q (q (w 0x1ebe01e81388ee7 0x1a4a01bc03705ed 0x61428b4809810e 0x4640e681e2901b) (w 0x204e0d0891c83c7 0x26bc28481a50a71 0x69409d481f8b76 0xf6454348a9825a)) (q (w 0x26ec06e89c8923b 0xa409249ab87fe 0x282624588fe9393 0x236e1fe858b11b5) (w 0x282e07580e30e55 0x28460a889af170d 0x28be039807b0c29 0x54252ec94b0e21))) (q (q (w 0x16e42da817103fa 0x162c111897c950f 0x88611085a692fb 0x2a7602283cf014d) (w 0x2b3e1b880e108d1 0x8ac51c855b1581 0x28e613285eb051e 0x49a575c9b71119)) (q (w 0x272a578c39507fa 0x7c24e5c403043e 0xb341e14b87825e 0x21c5654b8b896a) (w 0x2ec60b18134974f 0x1ea230fc61f0f29 0x98c4474b419682 0x2eee1eb8bc2976f))))) (q (q (q (q (w 0x134c5a48a550b45 0xfbc54d4a558f3a 0x15dc0498a589537 0x40c15684988127) (w 0x10fc5514a59820e 0x2f060438ad6977f 0x45c5e1c0390b7d 0x6409c4bc58cd6)) (q (w 0x4c45394019822e 0x2f165e2878a94e7 0x2ce25e5c43f0ed5 0x2ce61ff844101ba) (w 0x16da484c909077d 0x1c425e6c42109ea 0xfbc2304bcf8a0a 0x44409b4bd18b7a))) (q (q (w 0x2f5604381e097a7 0xb1a5ebc5e10b01 0x3f41484bd9865e 0x162c21e85c297b7) (w 0x22b61fe88ac97bb 0x2d225c7c12d171d 0x27725efc79d09a6 0x78a5f0c5e90a0a)) (q (w 0x29da114c5750452 0x2acc55f889304c2 0x774111874a94ef 0x40c082806d010a) (w 0x1e2a559cbc50f1a 0x1d2c0788abf953a 0x1e3410d82230f1e 0x1e5c32c8ab3178a)))) (q (w 0xaf43354be38f2a 0x260c5f2c3cf0766 0x2f8c32c8ab3113a 0xed25f1c7970f2a) (w 0x15a41e883b59306 0x260e32c8ab3113a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,67),(5,1053962173398220933),(6,10470064156),(10,126033025614159698469126149),(11,168),(12,815244452427899013),(15,136905171419233),(27,65289669010057028514750597),(42,66498963782546637051822213),(45,3189150858733424164177580376735061221398781969),(53,124824616379946375282065427),(70,227055460081746),(71,8117540287063193264261),(73,959366238378991749),(81,16040476847),(84,1148550411835482248),(85,389300641935207681905832887037490209366020),(86,17613853160286055090968586459025743899),(94,708130115659372115452030607389),(127,9445872505102976688273),(135,1315079681447600132),(142,314466089897991987591668563999),(143,1153061705292955823),(147,3579091739247999860768),(163,14794766160564486242338),(166,77380144857956366622785709),(171,940942028866989159237143601188),(178,38387859393790403114426397),(186,4686035998005518393373),(187,1720444884831576111),(196,9003096601389706944685),(197,38387896215219308503482400),(217,140204444623064),(222,14056855885013754445856),(227,17114218671),(228,1819486138784964626),(233,9335065929974743187652),(234,37782510954692559136620573),(240,103366241058964),(241,9003042535651572883625),(244,9445872482560035258516),(246,348491185511900002340614545331755707514912),(251,3468402264857574285341),(253,130870721258093759498174490),(256,9298023808193998979227),(257,115461603283139935385428062),(259,231453506592853),(264,1711436584052072507),(266,1022576860013884418400430186569),(272,14020088513049064284205),(274,117268165960611931365933084),(276,1031430430090764457),(277,1053948428361777309),(294,16980582625),(301,106696891090933873868808286),(304,1148546560793501868),(310,139650863194285),(312,14130714927699797540944),(313,17181909217),(315,9445881512302029979820),(316,9408965514402811355326),(318,140204444524769),(319,972865490375549061),(330,1148557009039925461),(335,1613956),(336,1630340),(337,1728644),(338,1859716),(347,11953940561512800755716),(354,1026937276964864197),(355,954875284611965060),(356,1026932878649892996),(357,1026937276964839556),(361,1468216364308684806),(363,13826064583),(380,194070111248469),(382,972891882211819653),(385,15053020595190753755202),(387,1679492),(389,1695876),(391,140204444598498),(392,1794180),(393,136901815607429),(396,114860497212360430753292365),(401,126034501605920164077404172),(405,4868332964281059952614886513688712),(408,125357748953229),(417,73752924618709015365042377),(418,111225344855152483168288847),(420,267426484283635822124312592404),(438,12987016787981905797152),(459,1531274456948449348),(461,983027757818548728225922826244),(463,14631469267),(470,16712106209),(471,12986944724889504325663),(473,990910679573102740),(474,7707919829416659544676775962296380),(477,77380587570808037050065044),(486,16711852233),(520,4949487367239440447556698884333764),(540,4685909893919564873760),(551,16711876789),(566,29319919505393919335858193),(567,9335065929974743072916),(568,9445872513900143747292),(569,16711950529),(571,4464580493531580858400),(572,54708505568571483967103049),(580,224307083763778),(590,267426484283635822124312633364),(593,129757741613220),(596,15973376166),(597,14093884496542821785631),(598,9445881522748195872928),(612,9298240007366002417800),(615,29319661241973536102719517),(621,12544200348022960791605),(622,15385147562958699274317),(624,13429734148748914294828),(625,2515288693821595319438654726225964),(631,1148557008905445536),(634,1080994217999302828),(635,1135039063399170220),(636,23958855784),(640,1648379043718479918),(641,1648386740299874350),(651,1144046262788145326),(678,1878068121400131634),(703,9003042540049216602260),(714,14352134411077055889466),(726,2040021),(727,9335174030111373131952),(733,1153060608667254972),(735,11342741640),(773,14351864145614343290884),(774,12986944728738130296861),(775,14352044302795457003554),(776,14647012050793696116740),(777,188031454339157),(778,15089733908562725355524),(779,126034501659974905484714052),(780,1032473428562000832011971362869),(781,15385147558010427047996),(782,11400650838089163833364),(783,495213798815434141925321768995),(784,16980582641),(785,3547445),(786,125905423892613),(788,1801471740275482642),(791,3350805),(793,3318043),(794,3350811),(795,7084252354570109820981),(796,3547421),(797,3383583),(799,3547423),(800,3350817),(801,3252517),(802,3285285),(803,14352044320389790793794),(804,14499618272979467206722),(805,14610298719827390726178),(806,14794766178158820032578),(807,14905446625006743552034),(808,15089914065743839068194),(809,14942340130748496445506),(810,14905536733288342437946),(812,3416373),(813,14027391175),(815,1080989266169765993),(816,15973466278),(817,3252537),(818,3252549),(819,1032479775865302696979031826468),(821,1081379),(824,9445872508951871365280),(827,3547457),(828,3252551),(829,3285317),(830,3285319),(831,1081451),(832,1376388),(834,972891882211803305),(835,8892344072204908527785),(836,3481929),(837,3514697),(838,15301902436),(839,13422854216),(840,14610298737421724516418),(841,14228160596),(842,12885983296),(843,16912515196),(844,16107208816),(845,1081430),(848,134156258156708),(849,96718234826099057001496593),(851,314474553079768617940953825316),(853,2048756128993477216217928395120669),(855,1153061709319389359),(857,38388006895679902000398389),(862,15033466976),(867,136901277941812),(868,15790975944126590918748),(870,12080676916),(872,1126034062429536443),(873,3449189),(874,3481957),(877,3285357),(881,9664757776),(883,111225344864159681416273937),(885,4464621031974131597329),(886,3481969),(887,633902378470266645471206842558),(888,1860053722890649650),(889,1153060604975915181),(890,38388006895678801481998366),(891,633901773564526881900697657544),(894,1148557009173881022),(895,37783396443445195127889940),(899,9003002018649834406021),(900,1148550411835678897),(901,309519165997544756919897989124),(902,77078356106902126760206496),(904,1153061709319880894),(905,7707919833346148010728638538022972),(910,1860056471401324606),(911,9335065929974743113876),(913,14130777965448451899423),(922,117110136520868),(923,1134992872366907445),(937,16711983305),(938,77077913398557907808166079),(953,125906229469332),(954,1081374),(969,1117012568181407864),(983,905316444975431813),(984,8892362091552227008645),(998,42540427911503349861769561325069213852),(1010,623995531359193124633513787540),(1017,981897982156210240),(1023,9445818464106740195533),(1025,77380587633871627382128813),(1027,633901773896676373164203933900),(1028,116560380469332),(1029,633901773527669425848832401556),(1030,1144046262788145329),(1031,8855301951524280041616),(1032,77078319289954831235776660),(1033,1053948428160475305),(1034,27649843304),(1036,16644079736),(1038,4464621025928227135520),(1039,633901773564598947741340868765),(1040,17046732926),(1061,810701265616691252),(1080,911161652015335430037306875921),(1082,38388007003775639040278559),(1090,5132068674704774976970396268994613),(1091,99517413433477),(1092,846776247090651269),(1093,1720444885033271358),(1094,188022797295701),(1095,104465551450281),(1096,1720444882952806462),(1097,1053948428361834670),(1098,8154005873315648618528),(1099,3416421),(1100,3383639),(1101,2810185),(1102,3416445),(1103,206716307120201),(1104,37783433354953239219109968),(1105,972870438983278725),(1106,1153061708514558128),(1107,8117549265122437005452),(1108,132502896582792),(1109,9445881522748330311893),(1110,12544348973408069525524),(1111,16711950517),(1112,3383679),(1113,3137917),(1114,38388006873161902319960095),(1115,134702322122872),(1116,1157562001754161216),(1117,136903760969800),(1118,119305065365576),(1119,119305065463880),(1120,977380080823631924),(1121,1099004216314503301),(1122,9408979022452780179644),(1123,9445818461905300660384),(1124,423388948346871828),(1125,2535581005434108737882547498123296),(1126,1157562001888608320),(1127,53199193175658590463164552),(1128,106113677393950),(1129,3579091736499086139412),(1130,9445881522748867182780),(1131,1148557007965921461),(1132,1139529467276443805),(1133,38388006954232195318456352),(1134,122407650373614628820762655),(1135,28412966877263664068984852),(1136,3468379745758919294996),(1137,140204444491992),(1138,9408979012007419617453),(1139,119303454752840),(1140,15348127970173423058976),(1141,12581116359116990316576),(1142,1855536379099480096),(1143,240188780329896536974230421536),(1144,1157494381789249600),(1145,1139543212580937888),(1146,3416405),(1147,2892117),(1148,12654903335411828523040),(1149,1535780805421957152),(1150,37782510954696409709248544),(1151,15168225449),(1152,3514721),(1153,1720444885033402462),(1154,3449173),(1155,1866192158128120523177374324523020),(1156,14094852773213029253207),(1157,9445818439365111021737),(1158,977386678698704960),(1159,1144033610820223048),(1160,119303454654494),(1161,9445881522748867313852),(1162,990910679573217461),(1163,1148557008301629628),(1164,106113676853276),(1165,81919253839900),(1166,16980582601),(1167,977380083239551028),(1168,9445818439364976648352),(1169,77380144799410672119652512),(1170,73752592523266993828569236),(1171,136905640345652),(1172,136903694188596),(1173,9445872508951536042172),(1174,139104663568468),(1175,1080945831702069300),(1176,2150158270771006118241827568320546),(1177,106390158035979087915786269),(1178,846776247359185044),(1179,5192928284428055208616731950260389),(1180,633901773675270397285614624942),(1181,134153036538004),(1182,12987016787982039638033),(1183,68916741666347340694356100),(1184,1053947328648847525),(1185,119305065381960),(1186,12581165904211053658180),(1187,15973531817),(1188,139100368904340),(1189,140203437580460),(1190,3514709),(1191,140204713124084),(1192,810736450055700532),(1193,954851638131720256),(1194,88517129191488),(1195,88521222914112),(1196,88521222914078),(1197,3579082729299630088221),(1198,4464580490782332067860),(1199,1720444883154198590),(1200,633896030576569881606447734944),(1201,22885113960),(1202,4464580486933705687060),(1203,1085462629294833800),(1204,869294245496037512),(1205,9445818439365110866080),(1206,1013430876733325493),(1207,1031427680908943508),(1208,9445818464103182999717),(1209,9445818464102981640328),(1210,1085473624411127944),(1211,1153060605781213341),(1212,8892344072204908527752),(1213,14020088508101866258492),(1214,14020097521897922011165),(1215,16711876821),(1216,8855337954475728445489),(1217,1032517256255536959981676363811),(1218,309517654545131344502293340220),(1219,972865490979455109),(1220,13825794191),(1221,1031448573777617060),(1222,277332120402534598015944507438),(1223,3449175),(1224,210562785665106),(1225,1153061709319880926),(1226,16712106185),(1227,623995533130319274531454812356),(1228,309521885785468468857410125844),(1229,1139539361270243502),(1230,1878069772278267964),(1231,1589839396126556220),(1232,37783433305410893599178784),(1233,2150183033198643116711202311913476),(1234,13134635782615975370788),(1235,136901345706132),(1236,12618144956902162448454),(1237,29319919496391666742583325),(1238,1139536614974398628),(1239,1139539361270186141),(1240,1153061709118578910),(1241,3121495),(1242,7674638247921580048417),(1243,3514711),(1244,1711437685778645084),(1245,12544222866021097578525),(1246,17181909173),(1247,1711437685778513980),(1248,37782916796576829731733536),(1249,1153027620096925856),(1250,17181942009),(1251,8412616123095850721344),(1252,887308094182588581),(1253,37783433305411992103944221),(1254,1153054011731607725),(1255,140204578291884),(1256,1153054011731345517),(1257,9445881516150522241214),(1258,12544240884268099321929),(1259,3121493),(1260,314474552120375782775898505247),(1261,17181909221),(1262,633901471333153051283838861484),(1263,8412616116498780954676),(1264,14020088513050473570349),(1265,14020088513049064480837),(1266,134153036538020),(1267,1053944578930188455),(1268,636376444237482486235549663284),(1269,111225344855152483302244369),(1270,1720506462113882234),(1271,37783433282889047305846804),(1272,37783433354950489835978772),(1273,13423140936),(1274,940942028867007175288410374204),(1275,12886270016),(1276,37783433305411991298629661),(1277,1053946228801650845),(1278,7084401004151520624668),(1279,1711436584052219964),(1280,3023201),(1281,972888031773327508),(1282,1157565308677881968),(1283,1157562001888608368),(1284,15369552041),(1285,79171347292193),(1286,1098981675319574661),(1287,1098977826827509908),(1288,626471413061316077540284399773),(1289,139104933019841),(1290,16980582593),(1291,66497856775238581375606917),(1292,1139536614974136484),(1293,1720444882952634419),(1294,140754200232117),(1295,1531332181376016466),(1296,12618144956902162473030),(1297,17181909193),(1298,1031448573777313925),(1299,3579091736498750930976),(1300,73752924596187168735658117),(1301,309512818251412942844479176724),(1302,9371972920119111884869),(1303,123615801299355078483943430),(1304,9335178530960543547549),(1305,309521886228262385869476298788),(1306,38386973832974677473402909),(1307,14020088513050473963612),(1308,9408893443612687466653),(1309,7674566190327676371077),(1310,12986944728738600427593),(1311,972888033585070212),(1312,16711983320),(1313,936835043887792261),(1314,1121506819476553876),(1315,12544348966810663755796),(1316,9445881522747860328621),(1317,187473041481813),(1318,136905574195425),(1319,15369552038),(1320,16443228326),(1321,1148549312323993772),(1322,68913383953553574272401443),(1323,118760745795716),(1324,13134550210373489336355),(1325,631420150497895528918162866324),(1326,9445881522748464644268),(1327,841868142865338988141386137620),(1328,136905574064329),(1329,37783433251362199170162708),(1330,38388006841633956014825492),(1331,37726427264749282296679796130851239875188439220258),(1332,99515734925349),(1333,1144046262788087982),(1334,13171443683126738976776),(1335,9335065929974743187604),(1336,1153061705292841120),(1337,15973785775),(1338,9002983985007522218117),(1339,77380661380310025062752416),(1340,9445786914166779674781),(1341,9445818461905300488349),(1342,77380587521266241387438240),(1343,12581242475300793319484),(1344,1098977826223325317),(1345,972888031169323141),(1346,77380661380307276082315433),(1347,633901773896676369865131942062),(1348,14020088513050473963580),(1349,124255954919495),(1350,1720480069539831902),(1351,139654889177183),(1352,9445602264932722991264),(1353,9445818461905300717728),(1354,16712081633),(1355,3579082729299630096415),(1356,4612231011163079073852),(1357,8154032906459895627836),(1358,959377232891216020),(1359,38388007003775638906044445),(1360,544992735825420370),(1361,544992735825420373),(1362,9445786914167584981137),(1363,210562785665109),(1364,140200686010534),(1365,13134969046789176180772),(1366,1135039063398908045),(1367,9445872513900143747260),(1368,1873567272162672702),(1369,1387225793218715683),(1370,124807187701924),(1371,124806717800596),(1372,9445809432165856174240),(1373,36573843403010710727557149),(1374,25942836127355921462632720756362311845709443399697),(1375,959377232287137827),(1376,1153027619425738912),(1377,9372080964728391532629),(1378,9298185943824139460677),(1379,38388006873161902521286687),(1380,14020088513048594579485),(1381,1031423832416747653),(1382,708130115659372099509044879381),(1383,12986944728737324982289),(1384,14130498728526183006240),(1385,96718751334932020552007711),(1386,11946737727),(1387,1139510222869659781),(1388,4464580493531446640672),(1389,4686035992509906690079),(1390,9445881522748195840181),(1391,1148557009912316094),(1392,12986944728738600329247),(1393,8892344072204908544136),(1394,1121499673456427156),(1395,1139539361538744494),(1396,12544348966810663952413),(1397,235851553103957),(1398,8855464075059792781364),(1399,22079807592),(1400,4612122919274128515104),(1401,15973785798),(1402,73752444949314401467441285),(1403,140754200305865),(1404,14093884498192089227295),(1405,9335065933273747882177),(1406,9445881516150320775340),(1407,1153061709118423103),(1408,9372026978707803414633),(1409,14093884498192089202719),(1410,125355601207437),(1411,136901815607460),(1412,77380587606848379813331131),(1413,9371972920119112179817),(1414,1026930674324283422),(1415,1026930674324349033),(1416,8412670170691841892436),(1417,9298240002412830990441),(1418,8855464092651978825812),(1419,810733703222796349),(1420,8412616116501197168692),(1421,15973761193),(1422,140203907629225),(1423,1153027619291521184),(1424,134155788124324),(1425,9003002017000365129797),(1426,564567155771003225575670390932),(1427,126035128867289459990429732),(1428,1153061709319749822),(1429,1053948428160475281),(1430,869298093987987519),(1431,123314603042287727034376258),(1432,1657386792460812336),(1433,9408852908469007302810),(1434,106115690905630),(1435,1080994217999442092),(1436,38386973823954831217500180),(1437,77380587498748243787522253),(1438,1783487032539594798),(1439,62870636594536924620849285),(1440,124830962384203741735043107),(1441,62871559003799854209179781),(1442,1148557008100139198),(1443,14093884496543291498527),(1444,1603406818918072355),(1445,111225344864159680946511889),(1446,14020097521898996146236),(1447,940910600596194861120471334972),(1448,139101174407316),(1449,186923151433795),(1450,9408979022453853921468),(1451,1603340298196131876),(1452,1148550411030372533),(1453,1711436584051941421),(1454,1153061708514328752),(1455,139101174407332),(1456,13134550210374026240036),(1457,210015244607582),(1458,1139536614974169261),(1459,4259615213975922570278424086425014243451830306),(1460,1157494381789184064),(1461,107598235323386772811522116),(1462,47525620721578902731620967879989755922),(1463,1613989),(1464,631425591586668714559125586110),(1465,140203907399846),(1466,9371815281487770419216),(1467,77380661434358721370620077),(1468,633902378470253130821282554037),(1469,1837530228068040750),(1470,140203907629222),(1471,16175087791),(1472,1148557009375109293),(1473,1153027620096835759),(1474,9335169515514481582200),(1475,12752142505),(1476,9408924973759827812524),(1477,1540361925585256535),(1478,4464580490782197825604),(1479,132504440135849),(1480,38388006895682649101434911),(1481,1878047779361161236),(1482,12987070831177568092189),(1483,1085496166010273969),(1484,1032479775865302696979031826500),(1485,1589821251701587988),(1486,29319919527918515347783700),(1487,73753109032085114106265757),(1488,1144046262788169902),(1489,37783101282034714451451940),(1490,37783396443450692686463044),(1491,125906229543045),(1492,23690420328),(1493,4464580493531580956704),(1494,14966915271),(1495,12987016787982040137801),(1496,6973648475517619568776),(1497,16980025501),(1498,136905372664001),(1499,106114818891945),(1500,1098981675319574685),(1501,140204444647649),(1502,136904298799297),(1503,4464580493531111137311),(1504,139100369002629),(1505,11342741637),(1506,1482787),(1507,9187451443338951557268),(1508,9335065917328211574932),(1509,53332690001955),(1510,42540427933790804778689814218281549996),(1511,1153061709319905470),(1512,7140034653712133191623697752637520),(1513,815248301188522150),(1514,103366241058949),(1515,140204444647665),(1516,1067469673342738564),(1517,1153045212618539184),(1518,14093884498193632993367),(1519,13135108669923302113315),(1520,631425591254564273034647437484),(1521,15385147574503034388515),(1522,990909029499961379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710530,get4 s2710530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12621dac5730769 0xa9c1da879d097a 0x227444b81070206 0x25aa1dac6591566) (w 0xed41d94be784ca 0xf0a1dac6591566 0x2fa62bd86f91132 0x2fa425f84bd09c1)) (q (w 0x191c36d843b059e 0x100c03f862b0c5a 0xc841da83cb0f36 0x1e942d285a707de) (w 0x1c00181dd1306 0x1e7c3c8813f0206 0xe6444e86590f2e 0x1e342a6839317c6))) (q (q (w 0x1e0828107178a 0x12c403fc35505ad 0x2824097848b0643 0x11b2315c2d9076b) (w 0x1dac39680e1087e 0xd5c1a5866b1486 0x11b616c82cd05ae 0x125c26989750f45)) (q (w 0x2824097879d097a 0x41c081866b0072 0x29c1e5879b08da 0x225c3c5866b0072) (w 0x18b607886591566 0x2f1c053801d0cd5 0x3c431687a507a2 0x86c111878f0e96)))) (q (q (q (w 0x1e5c32c8ab3000e 0x1e342a6839317c6 0x1e0828107178a 0x12c2316c4fb0a45) (w 0x1d5445246db8aa2 0x7cc3c64755950a 0xfbc54b4983978a 0x3f45f2876b0f36)) (q (w 0x1e3c2a28a9d01ae 0x1e92521cab31306 0xf363c58a43079a 0x1e3c38485e90ea9) (w 0x260c3c587a30f3a 0x1d563d084bf097a 0x1d54521c5ad0f49 0x162c3d483cd0f2a))) (q (q (w 0x1d56097813a879b 0x2f1e3358a858072 0x46c2518aad0055 0x6ac3d18bdf0586) (w 0x19ac01c8bc7036e 0xf342d0878b1566 0x1e944c1878f112e 0x19643cb80070b5a)) (q (w 0x1ea4581876a800f 0x1d2a1e6c25104ca 0x1e6c4c1c76b02ea 0x2f143c680fd01e2) (w 0x18ac01c8128955b 0x4ac3ca813b026e 0x214115823b157e 0x7cc3c7878b0f42))))) (q (q (q (q (w 0x1e6c4c18bc50f1a 0x2ab4148828b0bfe 0x7cc3c7878b036e 0x2a24c1cbc50f1a) (w 0x1ea42f482910136 0x1e3c0db83cd1306 0x1e343d081f30f16 0x1c3908797178a)) (q (w 0x127c19482fe879b 0xaec2458045132e 0x1e543ce83cf0ae6 0x1e8c3d084bf0972) (w 0x16841e6878b0af6 0x290c00386fb0f2e 0x147452a40078f2e 0x10f45ee820308c2))) (q (q (w 0xff439086c10b16 0x187c3ce43cd800e 0x16042c3856707b2 0xff41e687a90bca) (w 0x1c08184730f36 0x1ea4282830e879b 0x275434f86f10b16 0x159c1ec879d0f2a)) (q (w 0x4142c085870aa2 0x1c1fe8395020e 0x260e0e781f08c3f 0xa442e9859f1025) (w 0x10d421f879b0bd6 0x1e84356888d0ed6 0x1e3c132878b000e 0x265e5e2878d03e6)))) (q (q (q (w 0x1e74335811b0945 0x124626882a70922 0x16ac2488bbf0ed5 0xff41d383a503ae) (w 0x2ba43a58a390f36 0x1e844cb88f5113a 0x7cc3c78007072a 0x12465e2878d0f16)) (q (w 0x1ab4446844b0ed5 0x12443d4858b0a9a 0x1c1ca8107020a 0x1d2c21f81d48923) (w 0x3f4078879b0ed6 0x1e3c24881d581ae 0x1c5e2878d03e6 0x2f140ea878c8923))) (q (q (w 0x1e42048a2a83ab 0x1e3408181050446 0x4145154997978a 0x28ae5e2878d0206) (w 0x1cb409781b50275 0x1e6c21f812701c2 0xe43b580a707ae 0x28ac03683950cd6)) (q (w 0x12443d2800703aa 0xff4239879a83ab 0x12443d281d50e5b 0x17ec30f41d5800e) (w 0x12443d284730f36 0xf3447a84da9487 0x7543968a430f46 0x1c1ca8bc50f1a)))))) (q (q (q (q (q (w 0x7563c584910f4a 0xf3624889db0f49 0x1e745d1861f0f45 0xf643cd8795079a) (w 0x1c081858707ae 0x2d021e6c4910f4a 0x27543d1869f0bc2 0x40c08283fd1746)) (q (w 0x1a9c3d144db820e 0x1e6c2f185f90f52 0x1c1ca810309b6 0x1e3c10d84910f4a) (w 0xf345e2878d03aa 0x1bc43878a8889b7 0x17e43d487a30b16 0x187e08381050bc6))) (q (q (w 0x291406b8a970ed5 0xff4515806d0f16 0x136c3ca861f0f36 0x2f143c6821b072a) (w 0x12443d281d50f1e 0x28220eac3cd000e 0x11b450443cd859a 0x265c3cd874b0f16)) (q (w 0x1d4c3ca800707ae 0x12443d281d50f3a 0x7543ce85670b0a 0x204a003c4910f4a) (w 0x25dc07881d59386 0x75414944918f42 0xffc3cd80fd03ab 0x75c24883a70e96)))) (q (q (q (w 0x2f143c687a10416 0x187e1ea892289b7 0x13e625e84f914b1 0x3f4396c1f30f1d) (w 0x1e523a9cbc50f1a 0x11c430f879d09f2 0x1d2a30fc5f30ea6 0xfbc21283a700f2)) (q (w 0x772491cbc50f1a 0x15b431185b90416 0x13e42bd879d0e0a 0x1e340818105097e) (w 0x184c23f4997978a 0x1d4c4cb879507aa 0x1e9c2c4861f0f46 0x2f143c68079000e))) (q (q (w 0x184c2fb872c8c27 0x41c08286f11132 0xe544918bc50f1a 0x2422309c0070f4e) (w 0x165432384fd088e 0xf7c18d840d0d6e 0x1e440a183a70752 0x117445888990f3e)) (q (w 0x1624491861f0f46 0xe5408381050de2 0x41e30980070f4e 0x1e2c3c7823f0921) (w 0x12465e2878d03e6 0x5ce19a817309e9 0x1e7219ac3d51405 0xcd43ca84f9076a))))) (q (q (q (q (w 0x1d4c083806d0f16 0x1656504879c820f 0x2232236c4f908da 0xdb227cc79b1796) (w 0x226427c436d87f6 0x19a2083c7a5020e 0x12e411382b70cf6 0x1e6c3d189bb097e)) (q (w 0xc6c26d85f70bea 0x4141d383a903ba 0x50c09f81030006 0x1e343c5878f0f4e) (w 0x46c3354003978a 0x1e7402285bf027f 0x1e8c23684b90f2a 0x12442fb85f50f36))) (q (q (w 0x1e2c00180790e96 0x1e9c2bd81f30f1e 0x2f143c68395000e 0x1e9408386570df2) (w 0x1dac21f860c8007 0x75406b80fd0f36 0x1e2c3d084910e96 0x12e41668594820f)) (q (w 0x1e6c3d487a31442 0x50e2fb85df0bea 0x1d2c105807903b9 0x1e2c0a18491020e) (w 0x1bec2bd81f30f1e 0x23d431188990d82 0x1e9400186a90d3e 0x1c3d38103020a)))) (q (q (q (w 0x2714001cbc50f1a 0x2232081c0070f4e 0xebc3b54105887a 0xdbc08288990d7e) (w 0x1ea43d189950f2a 0x17642f6879b0f1e 0x159408185ef0be2 0xe00387a70006)) (q (w 0x1612081c5590771 0x1e5c2b7810787a2 0x50e00387a70006 0x201a0eac34d0909) (w 0x116c1ce85990686 0x19c459d834d0722 0x3fc57d8485095a 0xf2c2b787a101fa))) (q (q (w 0xc5c20740ff883a 0x1e7425c8b48844f 0x122c09f898a8687 0x4bc258835505ae) (w 0xc3cb8a090916 0x17dc07f413f8f16 0x2d5408f8ae681ff 0x47e3d085df04ca)) (q (w 0x157c1e18a8b1211 0x2f421c8c43d03e2 0x172457385890a36 0xe4412882630b8e) (w 0x4bc08f87a9087a 0x22c4480834309a2 0x1be438188971132 0x1e7425c857b0df6))))))) (q (q (q (q (q (q (w 0x1e2c2b787a1027e 0x7cc3c780ff0f36 0xc3cb8bc50f1a 0x50c3d280070f4e) (w 0x4bc04d813a8007 0x1e8c47981b701ff 0x7cc3c5878f0006 0x1c3d381430f4a)) (q (w 0xe5e2878d0f42 0x14142c08551061d 0xb3417d40078bc2 0x4fe01c80a6823f) (w 0x174a001c0030f31 0x4bc09b41438b12 0xa7614e84888687 0x2f3a207c5df1491))) (q (q (w 0x22c404446d8bb6 0x12462b68b088913 0x78a256c3d50f61 0x105437b41e38aea) (w 0x1ae037806a89b7 0x21c2037c3c70e3d 0x165c40844f98976 0x137620284dc8a37)) (q (w 0x138a2cac5df126d 0x15dc5cf44e38982 0x187e2f48a768c27 0x249232bc5e916f1) (w 0x3c451c46698aee 0x5560aa81568cd7 0x4720abc4470429 0x177c377411d887a)))) (q (q (q (w 0x115c1868458842b 0xc66202831888af 0x24fa0abc36302ad 0x1d0a1b1c2fb004e) (w 0xc0a22cc7c30086 0x33a338c3f107f6 0x19ee2dd817382e6 0x1d42377c5dd1325)) (q (w 0xcbc2dd46f7884a 0x1cb604386948e3f 0x1d2e1b784d31381 0xef417283931645) (w 0x1c0c34586f91132 0x192435d844c8ea7 0xaac26a8494889b 0x278c1d242ab8a92))) (q (q (w 0x135644e88f5080a 0x29a13fc08704fd 0x24a35dc3cb01fa 0x10cc1dc476b8396) (w 0x10ce1838311053e 0x1e2e220843f10a5 0x1e2c3bd843d0f11 0x1e3621f881c8f17)) (q (w 0x2c3c43284bd1059 0x8e42bb84328f1f 0xa8c045876b046e 0x144c25a44338ed6) (w 0x1e5626986ea8f23 0x24ea3cbc78b1755 0x10ce04585770866 0x294a3ccc9a51511))))) (q (q (q (q (w 0x1e7625b879b8996 0x1e7e1ba83711059 0x11820eac1d508fd 0x2aa217cc3fd05f2) (w 0x8742d347a1825e 0xc7426b89308f47 0x135e0018499092e 0x24c201bc2bd006d)) (q (w 0x1e960018443088e 0x1e9e234831708c9 0x2b2055c0030155 0xc55e40ad8006) (w 0x182e001860a8f53 0x184230ac0030c29 0xc32746118006 0x16e001805a8c9f))) (q (q (w 0x192a328c0030ca1 0xc307464b8006 0x51e00181468c1f 0x2d9a1cdc0030735) (w 0xc49847b18006 0x20460018a669013 0x1152001c003145d 0xf44427487187ca)) (q (w 0x147c19d898c9247 0x2426184690f4e 0x19c4233492582f2 0x66c28f84fd0ca2) (w 0x7a498c1790986 0x9ea49bc5850aa2 0x1964480866f124a 0x257c2e480e30cba)))) (q (q (q (w 0x5a32cc2590882 0x17b441e465d825e 0x161c4bf89259082 0x64c1a18016927f) (w 0x286c32c81dd0212 0x23ba1a1c2590882 0x262e49b88bd06de 0xf4442089251389)) (q (w 0x13ec4c58925927e 0x11040f9888b0b92 0x24fe1a1825901c6 0x214416dc2db1441) (w 0x262e1d483d91062 0xf6441682db1099 0x23bc1d4898b0c42 0x19bc47a866d1132))) (q (q (w 0x13ec448893704f6 0xada16dc88b0b92 0x202400986650216 0x1e9c1d4836f0d22) (w 0xb6c27f84fd11de 0x257c2e484c31122 0x23d42e380090b26 0x9ec33a89010cde)) (q (w 0x19640ee8343127e 0x9642208a1b01c6 0x42e09781348027 0xade2df80391031) (w 0x19640ee81090026 0x110450d81f3002e 0x1cc5b6401384b2 0x18d435b8acd044e)))))) (q (q (q (q (q (w 0x1e9c19d83030c8e 0x130c113c46508d2 0x19d4480866d0c76 0x7cc1df884e85b7) (w 0x9642208891131e 0x18f436182268687 0x130c07180090686 0x164c4af888b0b92)) (q (w 0x4c12c84410b8e 0xc0c31a8b6c844f 0x172427d89368687 0x251a32cc2590882) (w 0xd0a332c9a9059a 0x1afc23487a70676 0x130c35a88990c7e 0x21321a1c07300f2))) (q (q (w 0x184437046658cca 0x26a41a082d10a02 0x1b2c31f80d48cdb 0x11041a3833b08d2) (w 0xaa419186c0868f 0x56c0ac87a706d6 0x18d40a3864d0ce2 0x16bc42841478c62)) (q (w 0x18ec35f846906be 0xd1c0a380b101a6 0x130c27d88910cda 0x1cc03c81790326) (w 0x1724004834300f6 0x250c49b40b18882 0x11042e484fb0af2 0x199405883bf04b2)))) (q (q (q (w 0xd0c44584fb1122 0x257c2e385930012 0x96422080e30b92 0x18fc3198b6c8163) (w 0x24c40cd86cb0c9e 0x38c03c80730162 0x171c2c9895f0986 0x9642e481790012)) (q (w 0x248c41a40b18882 0x226432c83bf0af2 0x38c28f84690d7e 0x110412c85c91122) (w 0xb6c13d80b1124a 0x17240718009002e 0x171c2c9895f1116 0x89c00982590882))) (q (q (w 0x2c61b788248027 0x1d520a3c48b1635 0x1d5400b4159808a 0x19dc13d819302b7) (w 0x38c12c80130e4e 0x20c41b8874482f3 0x26041b78740844f 0xfc11386210f3e)) (q (w 0x2404234815902f2 0x64c00b84410e4a 0x4c393867704f6 0x26220bcc0e304b2) (w 0x3bc09d806506ba 0x20f439d853b007e 0x208c268852106e2 0x27e41fe85a50eb2))))) (q (q (q (q (w 0xd7c0ac81790b16 0x64c00b846508d2 0x2274392890104f6 0x19dc2d684410e42) (w 0x38c12c80130e4e 0x1d0c01f875482f3 0x11040ac882f159e 0x9ec0c987251202)) (q (w 0x19dc0f98179002e 0x38c12c80130e4e 0x10dc1f88b9c8027 0x5e6451881882b3) (w 0xb6e42c800b0d79 0xc8e27583830a6d 0xb921a1c6150605 0x2e521a3c361059e))) (q (q (w 0xdbc4d1436b81d2 0x1486196871e8a3f 0x16dc2dd85990861 0x4ec00d81368863) (w 0x16be4f384b48a6f 0x17a319ca6d0929 0x17e01a8b2b009e 0x148a090c1210945)) (q (w 0x22c427e85c30672 0x18d638086ed0df2 0x18ee21d84370d21 0x2b8232cc94b0bad) (w 0xf3c1d9466587fa 0x1efa336c2bd0112 0x19e4169466f825e 0x22435d46758d22)))) (q (q (q (w 0x1ade04480a68cf3 0x132c266866f0961 0x12fc57782e48997 0x19be0e58734899b) (w 0x125a361caab0771 0x253a24bc15d02be 0x45c09c46e18aca 0xfdc2d1471f8072)) (q (w 0x1944372479f8b1a 0xdbc21e84608dcb 0x168c4eb89d48f7f 0x248e15683a890b3) (w 0xe5a492c3fd08f1 0x1b621cbc2ad07ee 0xf742d146d98c1e 0x84c2d249318b1a))) (q (q (w 0x94c327493f8b1e 0xe5426a425384ae 0x135600e82c684af 0xc6618c84d90a55) (w 0x250e1598b6b0749 0x131c0a286290de1 0x193435c840c828b 0x5162628144881b)) (q (w 0x1a0c181839705a5 0x11243b846298c2a 0x195632a86f08d07 0x21a2316c62d0bad) (w 0x67c29546b996a2 0x162c12b830292bf 0x15024c0c443088e 0xb3c1a1498989ca)))))))) (q (q (q (q (q (q (q (w 0x17dc14942af855e 0x2ecc3b4498b8472 0xfe42038342931f 0xd04291407780ee) (w 0x164c5a34337866e 0x1854314829c8687 0xfe62828af2853b 0x252a2c9c4cb14b9)) (q (w 0xfdc34846158996 0x1bdc3f6494b880a 0x21f40788a7a8def 0x216a4cbc4cb0ed2) (w 0x1d824d2c5dd0bb6 0xaba4d4c857084a 0xf04157c2a905a2 0x11144e0c073072a))) (q (q (w 0x1fd433587629387 0x278e265887d10b6 0x1fb24cbc9970ff5 0x14aa501c5f30bea) (w 0x28ae5978303063a 0x2182517c2651689 0x19ac3b34a398bee 0x132c44187f910be)) (q (w 0x177c2ee87ec9487 0x292451c87fa9493 0x29262458b7c9473 0xf02529c2650ba5) (w 0xc181833f867e 0xf0252ac009072a 0x44d18a5985a2 0x1f242cb8a5294bb)))) (q (q (q (w 0x1c403b4a678fc2 0x1f242ef8a6680ef 0x296c1474a678fc2 0x492536c4cb01fa) (w 0x122c24f412589e6 0x986265826094ef 0x25820a8c4cb02a1 0x132c2ca49618996)) (q (w 0x277626589dc8b2b 0x27ea4d7c4cb135d 0x132c44949fb8996 0x8ae265822a9127) (w 0x29e2386c4cb0e19 0x132c4634a798996 0x25062658940918f 0x2b9a545c4cb1525))) (q (q (w 0x132c4cd4a938996 0x2a5e2658adc9337 0x2a054c4cb0151 0x132c552400b8996) (w 0x24e62658938954b 0x184a555c4cb1711 0x132c52d46138996 0x856265821494b7)) (q (w 0x1042556c4cb172d 0x132c30f44118996 0x195e26586568c3f 0x23ca384c4cb0e11) (w 0x132c27748f38996 0x29ee2658a7a89df 0x19aa13bc4cb04ed 0x132c543466b8996))))) (q (q (q (q (w 0x204e2658812950f 0x284240fc4cb103d 0x132c5f04a118996 0x196626586589567) (w 0x17a2d7c4cb0b5d 0x132c4f3405f8996 0x279e44981e08997 0x29b414881851125)) (q (w 0x216a536c5eb01fa 0x3f43ae4abd96b2 0x29b42ea4abf81e2 0x17fc4634a5b94b6) (w 0xa2a536c763118f 0x95c4044acd8326 0x2b7644e82110f46 0x2b9e42a85751275))) (q (q (w 0x1d7c0e58ba70019 0x2c9c53485aa95df 0x1fb455e886094d3 0x3c43b44abd8faa) (w 0x896307822495e7 0x27ec307c0a30cb1 0x79c0f0854f0482 0x21843ae81cb0106)) (q (w 0x299c3ef4b098faa 0x1964051899a94cf 0x72c2cb8a0f03ca 0x2c8e2b888611637) (w 0x2394595c6150ba5 0x279a472c5dd0b2e 0x57408749e7822e 0x227426986670b56)))) (q (q (q (w 0x17ac2f4885a82bb 0x29a644e8a68965f 0x16aa59dc2cd0781 0x167c4094b4183b6) (w 0x8aa5a2ca530522 0xa441478b478342 0x3dc5a4c2650bd6 0x18ec33181f496b3)) (q (w 0xe543c38ba50566 0x216a0fac1d10012 0x187c3c146638c3e 0x29a437d4b6791a2) (w 0x1e1c534c4d30af6 0x1b44ae4b6796ce 0x7d60fa8b6716d7 0xa425b3c5e90f05))) (q (q (w 0x1d240788b6d966a 0x6dc5bcc76f00f2 0x5725b3cb670f06 0x227426986671682) (w 0xacc31d86430f0e 0x1bec47a83a5056a 0xe5400b8b670af6 0x5764ae81f50012)) (q (w 0x2cbc3c181b716d9 0xce41a241f591a2 0xad62698931089a 0xad442f83351061) (w 0x1bb44ea83a50566 0x1bec38088f5113a 0x1db40fa857b0012 0x1b40ae88d1072a)))))) (q (q (q (q (q (w 0x258c4ea415d92ba 0x5760ae877083eb 0x1b419a81f51065 0x7d64ae87c7072a) (w 0x2af20aec15d0f11 0x1b453481d101fa 0xad452d8662856b 0xad60368a69165e)) (q (w 0xce62f580fd14b5 0xad603682b510be 0xa44149823504c1 0x224c130828e868b) (w 0xd161a281a10356 0x1bfa15ac2b512b9 0x10fc4a88abf00f2 0xa4c11d82608cc7))) (q (q (w 0x216c0db823b8522 0x2d045934667965e 0x134c2bd86fb113a 0x257403c875d0cce) (w 0x1e44f146678faa 0x199c2f58be70fb6 0x16ac0ed89de9263 0x1bec44e8b270c2e)) (q (w 0xcd449884d30af6 0x76e333848d00da 0x257230bc2651689 0x76e21f866303b6) (w 0x198e2cf81ab049d 0x294c05c8291051e 0x17ac07e8a4304ca 0xad400b81db10be)))) (q (q (q (w 0x76e0ae843f086a 0x76c43080fd03e9 0x2b8a0edc15d087e 0x7d61ea80451676) (w 0x18542e7854f141d 0x179c28285d50396 0x2dac3f68a690fea 0x121c58e42b58ff2)) (q (w 0x227c0ec89e30932 0x1a9447a86d50df6 0xe543f389c713aa 0x1e43fd87ad091a) (w 0x1e43a88957066a 0x25743f687ad00da 0x76c3fd82b50f92 0x57621a815d087e))) (q (q (w 0xa5c56c836d0a3d 0x76e2bd87031202 0xa5e08c85750afd 0xad64b782351555) (w 0xa3c14981ab04c1 0x45427484a086db 0x3b401882e889d3 0x268c3208003055e)) (q (w 0x4400483191456 0x1e0a157c07300f2 0x174c59782e9887e 0x79c11a855b04c2) (w 0x219408c857512de 0xa9c14b4235886a 0x10fc3c3877f174a 0xad442a4297872a))))) (q (q (q (q (w 0x18b215ac61f01fa 0x129c140855b09a2 0x15d44b78ab703ce 0x117c1a2877f0232) (w 0xa9c00881db01ae 0x1c0447a86ed074a 0x10ec21b857b0df6 0x1b421a8395087e)) (q (w 0x227415387128633 0x15ec4b186fb074a 0x15d44b78ab70416 0xc6442a885f0232) (w 0x10d40368339072a 0x8d414b82b48633 0x8d603684350632 0x3c41748b2f0c2d))) (q (q (w 0x10d43ed80790ec6 0xba621f8b78856b 0xc664a88079157d 0x17a40db82e914e2) (w 0x57400b8235056a 0x64c59a828a856b 0x1a2c44e8787055e 0x35c38086ed0e06)) (q (w 0x23d41d2801103b6 0xba61ca857b0df6 0x2024320819701d9 0x2d6c2c7831d0606) (w 0x2415785a70b56 0x1bb4381868b113a 0xe9400881db0e02 0xe542bd86fb11ea)))) (q (q (q (w 0xba4105878700f2 0x440ed845f0ede 0x15ec37d88f5074a 0xe5421f843b086e) (w 0xad40ae8017046a 0x169c2c48a5281db 0xdb437d820b113a 0x1f7c3ea85eb0af6)) (q (w 0x17ac3be41db886a 0xcfc22642af86da 0x169c2d583e3063a 0x23d444e8899074a) (w 0x242bd86fb0df2 0x1e1c1ca82af0416 0x1c2c0eb85aa855f 0x227444c83a51382))) (q (q (w 0x15ec37d86f911ea 0x1114224807b072a 0x1e400482af1486 0xad4076831903b6) (w 0x3b600b815d046a 0x82c38941db8f16 0x4642ba896f156e 0x1f844e18788846b)) (q (w 0x3f419a8833046a 0xe9415381db10c2 0x1be447a889d1132 0x220c435857b0df6) (w 0x5741ca806d01da 0x3b64ae80170012 0x2bf20edc43f0ee1 0x270c3b842af8c2a))))))) (q (q (q (q (q (q (w 0x1fb43f183350fce 0x1d444ab86f91132 0xa9c11a87c900f2 0x22741ca88f5074a) (w 0x1fbc036857b0df6 0x3b40ed87ad0ff2 0x28ba076c95d02ba 0x2d7a0aec0ed086a)) (q (w 0x73440942358232 0x8e40f081e50b2a 0x195c48542b58ae2 0x984409829085d3) (w 0x177c1b6823d045a 0x8e42ef82e88633 0xba44b484f485d3 0x2d541b683330142))) (q (q (w 0x15c411c88d7056a 0x98414640a18bbe 0x284114840f1026 0x2f32050c5df0472) (w 0x204c49c82290b36 0x262c49081a10de6 0x204a114c5710472 0xad6149828f04be)) (q (w 0x8b45498813163d 0x218407e82e9856a 0x1f1c19cc78b1472 0x4e20aec0ed02ba) (w 0x5740ed433f8236 0x15c454b893a868b 0x19ea226c06d086f 0x16ec2b686ef0a5a)))) (q (q (q (w 0x117e24085970b72 0x255c22f82471655 0x1f2403c87510dee 0x165c21a806d089a) (w 0x26423f444d8fda 0x1fec226895c894f 0x5741a280ed1472 0x57630a8b8681db)) (q (w 0x2a21a2c1cb170d 0x27543bb844d808a 0x1b421f876d052e 0x15ec37d88f512ba) (w 0x11742bc8609072a 0x134015429784de 0xa5e14b80ec89eb 0x10fc28fc1f30edd))) (q (q (w 0x15fe10d85aa8a5b 0xa5e07682970a59 0x11413b811112cd 0x275453487770f06) (w 0x72c3b987870efe 0x10fc21a8395002e 0x1bec47a895d00da 0x10fc28f82970af6)) (q (w 0x1f8214bc78b01da 0x2c34b451f83e6 0x83410b864e8b13 0x209c226885a8b1f) (w 0x1bec47a839513aa 0xf5402282fa8b2b 0x1bec47a83a5054e 0x221c13b4617872a))))) (q (q (q (q (w 0x187e0e587570d1e 0x187c05c851b1361 0x165430b882d0bce 0xa5c1378435059a) (w 0x23d41ca89d5002e 0x1b4534857b0df6 0x22641e080ed12ba 0x16562bd83950df2)) (q (w 0x218441981f510f9 0xe544ea8a690b2a 0x23d44ae806d052e 0x15ec37c88990df6) (w 0x221c30a4595802e 0x2bbc097868d03e2 0x1a4452e861100e2 0x1654435877f0892))) (q (q (w 0x226403680170ee6 0xe940088b530df2 0xe542bd86fb11ea 0xcd22cac1cb12ba) (w 0x1eec414875f01e6 0x87c57381e50aea 0xaa418e85ab0416 0x1b414b85950566)) (q (w 0x23d41d2889d12ba 0xe54076857b0df6 0x11e43bf42a98396 0x1df407983350eee) (w 0x7942ba80170e92 0xf8c2d3820b043e 0xa5c0e582a9088a 0x1bec44e895d00da)))) (q (q (q (w 0x25ea154c0ed0af6 0x7d407987db162e 0xe543ea89df066a 0xc7600b81f3091a) (w 0xe541f1c3cd0781 0xaa418e84798fae 0x22641ca88f5074a 0x15ec37d889d0df2)) (q (w 0x3b414b895d00da 0xaa607681f3002e 0xac0f0816f02b9 0x1140e58697022e) (w 0x1f141538ac516d6 0xf540228ae28057 0x12340158b8c82df 0xae1548883072a))) (q (q (w 0xac4348b6b0ee5 0x20c2015c2a90f8a 0x3cc19a87871386 0xe9403680790ece) (w 0x1be447a8899074e 0xac2bd87df0df6 0xaa43e2881b10be 0x266a015c395052e)) (q (w 0xf5434342978a1a 0xc762cb860e8553 0x794507899b0f16 0x15c421a895d00da) (w 0x177421b45958396 0x2f044108b6b1646 0xac21a8595002e 0x47e08f83c0886f)))))) (q (q (q (q (q (w 0x12ca2cac9590e91 0xfc053460f8abe 0x7cc28287da8c2f 0x10dc29689a51326) (w 0x187e21a80ed0056 0x83c46e81c90ca9 0x9ec18a84e3091e 0x1c40cf85290a4a)) (q (w 0x3cc07d874f0e62 0x1be44ae800901ae 0x1c0437687050cee 0x15ec37d88f5074a) (w 0x111422483950c3e 0x1bbc27d85a10ede 0x2ca430a815304a2 0x3b429687d50bba))) (q (q (w 0xae21b84350056 0xcd44ef848d08f1 0x14b43d587d50056 0x22644ae806d086e) (w 0x1bec47a83a50df2 0x7cc1ca80ed0af6 0x3b421b851f01da 0x1c618e899a8057)) (q (w 0x1e1a076c5711635 0xff41ff87491766 0x4ea107c02b087e 0x134c24d43158372) (w 0x15d408c8b20886f 0x11e608b86bc888b 0x15c44f2824300e1 0x11e4584840910be)))) (q (q (q (w 0x83c01584350f72 0x185444740718396 0x83e0e5824113fa 0x9ac30a89fb1269) (w 0x20c0e58b870483 0xe45d881e088f3 0x185400684e38222 0x14b609781cb03e2)) (q (w 0x14b430fc0870019 0xac204801708f2 0x1854271869688f3 0x138e09781cb03e2) (w 0x239427180870d2d 0x10d40388479002e 0x117a038c02b07de 0x212a22fc5dd135e))) (q (q (w 0x874087447980e2 0x1f5c26989f50936 0xf0400782cd1412 0x2a210ec7ab0d9a) (w 0x12041af82eb005e 0x1f3c10e87db0bce 0x277a10ec7ab066a 0xe5419a821d07c6)) (q (w 0x3cc3d583ef086a 0x226437d889d112e 0x15ec381868b0df2 0x10243a7866b0f92) (w 0x252c32184790faa 0x87603887cb0056 0x1dba24dc0810d99 0x1d3c24d821d0892))))) (q (q (q (q (w 0x876038802b0812 0x1dc05d805701a1 0x1f6c1af86e680af 0x277c1ea81f508f6) (w 0x226437680570752 0x1be4380863f11ea 0xfbc1ca87050df6 0x1d3c06b87ab0f96)) (q (w 0x15ec07d873101e6 0x15b422485dd086a 0x129c22f40578fbe 0x17742cb85d304d6) (w 0xb9416880768177 0x1c0c47a868b0752 0x1d3c2bd83950df6 0xd7c3e789df0176))) (q (q (w 0x15c23f848107aa 0x9441358a870ada 0x1bbc22485d309f6 0x299c3b785970bba) (w 0x11e43ea821d0fbe 0xfbc21a80710f96 0x4bc30740578056 0xe541e082cd0f42)) (q (w 0x1ee42bd86f91132 0x1fb2038c02b07fa 0xff4038807783e6 0x542038c0570056) (w 0x1dc2068c1a5035e 0x13bc3b841f59232 0x7cc0fa821d8f0e 0x1c421f802b07fe)))) (q (q (q (w 0x28bc03b41f580ae 0x7d442f8057086a 0x294c3b8407180e2 0x1de3c385970bba) (w 0x7d63a6866b0f59 0x7d43a48b490ee1 0x1d4222fc45d0b2a 0xdda23cc0fd01e6)) (q (w 0xb94173889f0062 0x1ac444c86890df2 0xcd43f382d10782 0xe5403683a30006) (w 0xc6202800908ba 0x20419a8a09138d 0xea41e082cd0d2a 0x1bec37c88f51132))) (q (q (w 0x2d24018857b072a 0xa42018c47903ea 0x99415a8a530cc6 0xc43a882e78bd6) (w 0x101418186470d3a 0x74401583dd0b42 0x117c224800900ae 0x1c423c81f5086a)) (q (w 0x28bc05d87508063 0x10d423c80311486 0x1c422e802b07de 0xfb2018c05703e6) (w 0xe043f981f5816a 0x24343f3847b06f2 0xc0e2a980fd08ba 0x1a54035800f0c21))))))))) (q (q (q (q (q (q (q (q (w 0x297c34f889914b2 0x15b418182d900d7 0x1a441358269150e 0x165c2ee86830ba6) (w 0x10d41ca87f900ee 0x2e400483dd07de 0x101c204805700f2 0x1c407e802b0062)) (q (w 0x1eb203bc05703e6 0x1fe2181c7c5145e 0x15b403542e785ce 0x9ac1ea890d150e) (w 0x17745178b2908fe 0x1a4418182e70b2e 0x10d41ca821d0892 0x11740e883dd07de))) (q (q (w 0x1e405c800900e2 0xc4203840900ae 0x15c0f980770056 0x15d408c89e48063) (w 0x4d40c089fa80af 0x208401c81171112 0x1f840e5812f03e2 0xac20487690f8e)) (q (w 0x228c410406b8062 0x28b203bc90f00e3 0x8761ca82d907c6 0x87452c8a550751) (w 0x1bec37c88f51132 0xe5407b80770af6 0x218420287c707ba 0xac204876907fa)))) (q (q (q (w 0x1fea015c06b0062 0x1ac015821d83e6 0xce43fd402b8062 0xb9e5e0882080d7) (w 0xc401588830f8e 0x220c3e3806b0a3e 0x1e82015c0310056 0xac55140318aaa)) (q (w 0x1c441ac84548057 0x10643f9406b9652 0x11a41ba87328607 0x266a19cc0d701de) (w 0xc8c2db8541030a 0xc8e2b884eb0706 0x16ea1bbc11113c9 0x6bc276813d02d2))) (q (q (w 0x2d643e443dd8bb6 0x27543bf43ed8faa 0x6bc45244198eee 0x6ac148445f89da) (w 0x54224dc5eb04ca 0x282451644a784be 0x1dba271c2cd05b2 0x14b6015851f8896)) (q (w 0x217a114c5f70451 0x2f243c3460f96a2 0x45c3ba460f8c1e 0x134c536462d83c2) (w 0x2a7c2d2875d0ebe 0x1dcc316820b046e 0x162c21e844b11a2 0xac2bd86fb113a))))) (q (q (q (q (w 0x2344036860f0c5b 0x183e015843d0896 0x1bfc31680830c3d 0x8a43c3460f8c1e) (w 0x5c468860f0efa 0x183e015844b087a 0xac30fc44b0ee1 0x129a307c52d0c1e)) (q (w 0x183c551426384c6 0x1bc403481c8894f 0x268c10889b9091e 0x194c2c580110746) (w 0x72615288fe8023 0x94c27084ff0b89 0x1e8c56e89b9055a 0x22741ca83a30022))) (q (q (w 0x95c32986dd1162 0x27b425b40118b16 0x1534243812f03e2 0x1dd2108c1cb00d2) (w 0xb34108807d001e 0x162c45888990782 0x441d284090896 0x5c47a86f9072a)) (q (w 0x260431784470886 0x129c2bd86fb0012 0x1dcc3bf40118056 0x2444541407d855a) (w 0x16540e487770e92 0x94e01c868e8423 0xf04166807d0421 0x441d486ff072a)))) (q (q (q (w 0x226437d88f5072a 0x112c21e857b0df2 0x2962008c0170056 0x1dd203ec6f91132) (w 0x17040088ac315ae 0x4600b802b0896 0x112c00880870ee9 0x51a008caa30056)) (q (w 0x14b2108ca0914d6 0x150c2e340118022 0x460088aa2888f 0x4e21e6c3cd13bd) (w 0x28243bf8b610212 0xbac166802f025e 0xea452a83170782 0x23d444b88990d16))) (q (q (w 0x1bec37c870300fa 0x112c00883950af6 0xe545c6802b0886 0x165419a877680fb) (w 0xe544b2806d00f2 0x1f4225843d0022 0x112c21e877d0056 0x29ea03ec0170056)) (q (w 0xf8c3bf448f8bfe 0x22642258395055a 0x129e015857b0df2 0x1ddc4888a830ee9) (w 0x10242ca8749094e 0x14b6015844b087a 0x15ec37c889907c5 0x2bec0f9877087c7)))))) (q (q (q (q (q (w 0x14b43c384a71222 0x10f421a801107de 0x1f603e802b0896 0x23d419a83e30831) (w 0x1bec03680790b2a 0xe5403e857b12ba 0xac225843d0022 0x10f4225877c8023)) (q (w 0x1492008c0110056 0x26bc067402b89fe 0x2a8c008801680fb 0x1f9c15487f48023) (w 0x129e07888f287c7 0x22c42e28251170d 0x130c263857b0df2 0x443de81cb0a4b))) (q (q (w 0x183e5668b308a5b 0x1d8410588890cfd 0x131c26084090b4a 0x2824431462d8fb2) (w 0x18be1e08b57059a 0x14b6008852d0fb1 0x282443182ad0929 0x443de84c50982)) (q (w 0xb4e33e82d28c83 0xfbc472862d10e5 0xb4c0a2806912ba 0x10fc16688570c82) (w 0x153444c87810782 0x1bec37c8897113a 0xc0426383950af6 0x14b443b87bd098a)))) (q (q (q (w 0x1a621a80110fb2 0x514322810f0c5d 0x1400088971132 0x15ec03486fb0df2) (w 0x443de8141072a 0x94430740019546 0x21dc24785c510da 0x1fc442b8aa901ee)) (q (w 0x1d84105821b07fa 0x130457485a50b46 0x21da034c4c3098e 0x26a407980bb0a4a) (w 0x1e02087c76110ae 0x1e40878141887e 0x1ef4097806910e6 0x1314263854d0386))) (q (q (w 0x1be445887010dda 0x15ec37d88f5113a 0x10d400883950002 0x225c59d8640821f) (w 0x1be41ca86fb1132 0x177423d41458af6 0x148c225835f10ee 0xaa41ea886d0f02)) (q (w 0x215c21a84c30982 0xea41f782a70282 0x1a4439810f12ba 0x15340e187bd025e) (w 0x1c0437684c5098e 0x23d444e86f91162 0xe54000857b0df6 0x2a8c00881451056))))) (q (q (q (q (w 0x109407980ba8003 0xad45a38a788023 0x29fa087c0f100d3 0x50657484090446) (w 0x5163c288af0edd 0x1df2169c1cb0fc9 0x58c09b4145828a 0xc8619084b28603)) (q (w 0x1e0a263ca6b0961 0x82c3bb86a7149a 0x79453081090efe 0x15ac4d381cb0ee6) (w 0xb4a292c7850ede 0x14b62b582d3825e 0x112c21e80010289 0x15362f78580828b))) (q (q (w 0x20622e2c7df124e 0x4ac4fd860f9112 0x72c440824103e2 0xbc26986328c5b) (w 0x4ec43e8487059a 0x20cc52684b10b5e 0x9ac0c08a2d10d6 0x8bc09580a303e2)) (q (w 0x7945078a6113f6 0x72c3b9862d0ad6 0x228c366402f8002 0xc82117c0f307ae) (w 0x15442e981ef05b2 0x2bdc3e78bbb0a9e 0x18be00087dd0bc6 0x9da017c02f0fc2)))) (q (q (q (w 0x18b450788830bc6 0x18ce45b81cb1292 0x1094320c26b150d 0x249c56f85dd0b2e) (w 0x18cc3ee87e10fbe 0x2182017c001005e 0x4ac0f8826b0f16 0x18b42b581e513f6)) (q (w 0x280429446338396 0x190e42587d48a53 0x10d4000802f0c66 0x4d40b18614805f) (w 0x1916097863383e2 0x206401c811703c2 0x1b400088810396 0x191c126852c8c8f))) (q (q (w 0x1e12296c26f00da 0x193e42e8647887e 0x45c41080ed05a5 0x14b4327856b134e) (w 0x10d4137806d0002 0x1f84317864281db 0x10d40a2802f01da 0xe5456d40ed80da)) (q (w 0x2f0456d887e828b 0x41ca88190f0a 0x12644ca8ac485a7 0x222c2e388690a86) (w 0x27ec09581f104a2 0x15ac0f287731292 0x1b44d381090396 0xe5456d85248c87))))))) (q (q (q (q (q (q (w 0x193e12686968a4b 0x44d381170a4a 0x24cc3be465580da 0x24cc00646578e92) (w 0x1c9432186550d7a 0x22644db88970d7e 0x269c08b888d0d5a 0x190e076806d05a6)) (q (w 0x171403680010a49 0x149600086430fba 0xe5432acadb0edd 0x1dbc1b783ae8cc7) (w 0x226435f89950f9e 0x18843ed8927111a 0x14943ea86630fbe 0x432187dd01da))) (q (q (w 0x7c413588208a4b 0x79408b89fb0256 0x4316856b134e 0x2a443c462d8396) (w 0x87c2d584d30c87 0x3a423286c1113a 0x19f656b88188ccf 0x20bc022866710fe)) (q (w 0x119436088f513aa 0x1d9442e83ff01d2 0x1dcc1ca888110ce 0x574410466780da) (w 0x15ac4d38a0f022e 0x72c316852d0cce 0x1f6a0aec06d0002 0x38c093452d800e)))) (q (q (q (w 0xff41ca876f0c5b 0x199e00087dd124e 0x22641d283cd0785 0x199436086bf11ea) (w 0x1f7a1e6c39507fa 0x26543b783cd129e 0x2bc449343cd8cce 0x1f742f182728ccb)) (q (w 0x9cc1e687d484e7 0x14940ae87dd0fc2 0x1dc2076c00101da 0x72c2b581e5046e) (w 0x1e14457877c82bb 0x183a139c43d0896 0x275c51b43cd846e 0x231c417887913aa))) (q (q (w 0x1dcc43380fd066a 0x1e12292cb5110fe 0x149442e812701ba 0x162c1e687650812) (w 0xe543fb8b5110fe 0x171a292c27300da 0x223412889b70e4a 0x1fe4095858b03e2)) (q (w 0x7944a4823713f6 0x3745c846678396 0x1dd434b800d07fe 0x22bc34a8b510d7a) (w 0x79410589a7022e 0x15ac33381cb0ad6 0x9ce03682730a4a 0x149607b85fd00d1))))) (q (q (q (q (w 0x7e40bd815f0449 0x222c48185a70b46 0x16020afc58b07fa 0x8963ef85f1124e) (w 0x2bac38c872502be 0x2e428f85250faa 0x4fc366467f8f92 0x1dba341c3d701fa)) (q (w 0xffc343c12701ba 0x1d3c28f86830faa 0x9cc3ee87c90cfe 0x279a139c06d072a) (w 0x1fdc55488190256 0x19fe0e5806d1102 0x2e411b820f0ff5 0x1a545db8892841f))) (q (q (w 0x15ac4d381e5022e 0x8de03681cb0cfe 0x1dbc21f86650b01 0x17941f6806901ae) (w 0x1a1a1f6c7c90fc2 0x1a0c3ea83ff1096 0x1f743e483ed0e9e 0x1b40768273046e)) (q (w 0x1e12076c001072a 0xffc5cd423795b6 0x298a139c3951266 0x241a332c58b043e) (w 0xace20382b30096 0x206401c81170c89 0x2062203c0010396 0x101c0f04645822e)))) (q (q (q (w 0x2062203c0010c8a 0x4203867f810e 0xb4e00082d31102 0x1a5c3ba8adb1041) (w 0x45c09581f104d6 0x2ecc5dc89a713f6 0xe542b581cb0106 0x96459c440785a6)) (q (w 0x22bc3ba800d0d7a 0x12aa341c9a7022e 0x101c3414687954e 0x1622341c0ed05a6) (w 0x9cc33282db0bde 0xc44183830b0b06 0xe540438099001a 0xb4c07686830ad6))) (q (q (w 0xa8c2b1430b880e 0x72c410851b054a 0x146e2b589a7022e 0x21c04b86331041) (w 0x18520efc1df0396 0xc4c58388210222 0x4bc0e581f103be 0xb4c203830b0a36)) (q (w 0x41e641df84de 0x199a169c0010fee 0x7940ae820f0896 0xb4c041856b0396) (w 0x2aa4440415d83be 0x224c2d3812b0b16 0x782107c1cb0416 0x253438c820f0c8a)))))) (q (q (q (q (q (w 0x2d4443f8409148e 0x43fb87650cfe 0x298452f420f872a 0xffc35687ed11ea) (w 0x1dc422588c9111a 0x15ac1ca87730a36 0xb4e107872d0ea2 0x283c4498263111d)) (q (w 0xc2e2b581cb15ca 0xb4c1858099089d 0x3b40ef815d041e 0x77e0b4830082bb) (w 0x15940f781fd0496 0x2942107c0010fba 0x9bc107c20f025e 0x1704137826c85a7))) (q (q (w 0x38c1b7811c8603 0x8bc3e787d50617 0x18843b787db132a 0x7f413783010496) (w 0x1f840ef8614845f 0x43ee81ef045e 0xc82117c15d05a6 0x5743ee8301932a)) (q (w 0xb4c0f8855f0002 0x1f7a189c22f02ba 0xc4c09589af0caa 0x92a189c15d072a) (w 0x7c40e781df129e 0x277a0efc0010fba 0xea4125c27d14c2 0x1ab41fe88f50faa)))) (q (q (q (w 0x26bc3ef888d1192 0xbc3f081df0256 0xe54169822f0626 0x40ae87dd01da) (w 0x25c319422f84de 0x77c0f5861502d2 0x83c18987e1025e 0x77e137815d045e)) (q (w 0xe540f5c655124d 0x125c0cd827a841f 0x103440487d701c6 0x13fc2a183df028e) (w 0xd0c18d84fb09fa 0x1c941d485c90b8e 0x26dc33b88f5112e 0x232444686b50d5a))) (q (q (w 0x1f6c3e583950896 0x43ee87df0c42 0x3b412886630ede 0xc02117c0b902ba) (w 0x83c11781f10abe 0x83e000815d0fba 0xea42f18af713bd 0x1ab41fe88f50faa)) (q (w 0x159c1ca888d1192 0x43ee822f924e 0x176446a427d8fc2 0x92c3ea83fd0fbe) (w 0x1ab41f788f50752 0x9f41ca888d1192 0x3b4107802f0fc2 0x77c000815d0fba))))) (q (q (q (q (w 0x2642c2402f825e 0x1f741ca81eb0133 0x77e017800102ba 0x10d421f862f0fa9) (w 0x43ee876f045e 0x3b40ef87e10132 0xbc000815d0fba 0x2663918af8805f)) (q (w 0x9cc33285c50fa9 0x134c29641df872a 0x291c4a687190b56 0x249c3eb8b170812) (w 0x77c3f083950ace 0x7ae00087dd0e9e 0x23d4360884b06d5 0x17643ea87df148e))) (q (q (w 0x1f840f585811776 0xe54017874f03be 0x40ae87dd01da 0x22c438c815e805f) (w 0xff41d3869f129a 0x149428f87d5044a 0x1f241ca80b907da 0xa344f6853882bf)) (q (w 0x169c3ed820b036e 0x1c6426889e909a6 0x1a7c4a689f11162 0x1f5c2048a470b16) (w 0x77e3e48567124e 0x17f43ea843d11a5 0x1f741ca81df0b02 0x8ba0efc7c90002)))) (q (q (q (w 0x9942a78279086a 0x77c3f085e50b02 0xbc3e4815f0e9e 0x4076815d0fba) (w 0x3b608a8a18805f 0x4ea0aec0430629 0x57e0c9819f08b2 0x1e140efc43f0c59)) (q (w 0x83e1c6848483d7 0x694112c50f0a79 0x23ea117c99b0b66 0x11c2125c9d506de) (w 0x139425042798be6 0xb4e50c815084fb 0x8a2180c19f1195 0xc2422d422981fa))) (q (q (w 0xe1c23d82cb06a6 0xc4e2f982a902de 0xaa418984210595 0x78c55a82d28597) (w 0x4e409e817f1336 0xb4e07a828a83c7 0x782189cbd90941 0x92a18dc08313f6)) (q (w 0x11ea125c3ff01d2 0xc14184832908b6 0x27521b5c8070b6a 0xffc499838d91ee) (w 0xf7e47b87be879b 0x78455b85b10941 0x78e08c81e287db 0x2f62015c1770055)))))))) (q (q (q (q (q (q (w 0x5de25284a1004e 0x542203c5d91379 0x7940f081cd0222 0xe9222dc9fb03c3) (w 0x150c3644471928a 0x134c1d28471129a 0x146e07b8068892f 0x2582117c37f045d)) (q (w 0xaa40b780fd070e 0x9f401c82a48a3f 0x1e4a292c11903c6 0x11c22b1c45108a6) (w 0xe5411b4471855a 0x42f38881046f 0xb44039829c8b07 0xf041d48495066e))) (q (q (w 0x226448286d30dda 0x43438787150e2e 0x10141568a331512 0xa761ca84d3130a) (w 0xf0419b82d10c51 0x225c44c894d0dd2 0x1cc03d86cf0dae 0xa742a18349092a)) (q (w 0xe541568985080a 0x3cc0bc429d89a6 0x15fa1a4c45d117e 0x2ba4204894d0e32) (w 0x205c14e8348880b 0x134c20287650436 0x21e40008395005e 0x219c2c183498002)))) (q (q (q (w 0x1e0a24ac00110fe 0x160e43e839515b6 0x11742ca8a450831 0x1da407980768833) (w 0xe8c20c84ab00ef 0x1b40ec8a33086e 0xe54269840508ba 0x1b4c482870f1162)) (q (w 0x106610d8a890e2a 0x7140fd8005015d 0x65413a87a50cea 0x18c41af852b0336) (w 0xcdc21a864d08fa 0x16541ca83c1111a 0x2410d845d15f2 0x1dc1ca802f080a))) (q (q (w 0xea41f783f7055a 0x117420c899913e2 0xe54269840507ae 0x1c3c45888990e36) (w 0x1c5c3768715120a 0x160c017821b1512 0x1da40798070800b 0x162c43e84d3080a)) (q (w 0xbc1ca83d7000a 0x193a002c5f90bc6 0x1d9c07980719146 0x1a1a03bc3d700f2) (w 0x2be4418787151e 0x18643568a8f1119 0x16fa0cac395055a 0x188c0ee819b8212))))) (q (q (q (q (w 0x114547888d0d6a 0x150c03b81951062 0x1de01780af0a8e 0x1cdc07983d700e1) (w 0x178c002802f00ee 0x2b6c3bf4005892a 0x178c435839500e3 0x1624a800510d2)) (q (w 0x1de09d82d51019 0x2064057c0390c49 0x144416b41958002 0x46c15f84a2838b) (w 0x9d60ca800483f7 0xeb2190c12f0641 0x9d400283378ace 0x1143128818800b))) (q (q (w 0xff41ca81ea84eb 0x1442e81eb90fe 0x2b6c3be43c18002 0x2232202c86107ef) (w 0x77c3c489bf1366 0xe5420283fd0f16 0x1016017821b0bc2 0x4bc18785cb03e1)) (q (w 0x209c4ca85510aaa 0xbc004821b053a 0x47a20cc85510b6 0x1ddc38783d91132) (w 0xa7401c857f054e 0x1e0c3ba84d3092e 0x86c1ca81df0efe 0x10641fe8009005e)))) (q (q (q (w 0x9bc2028605080a 0x2b8208fc3c1000a 0x3bc522429d887e 0x10660be8808880b) (w 0x47406a85c90676 0x85c10683fb07e2 0x38c12c863f0e4a 0x1ad44db801303be)) (q (w 0x206c1ca888d0f0e 0x217c0178883087a 0x1d12106c11f000a 0xdbc1ba8831080a) (w 0x226404086bf08d2 0x38c4d5888d0ece 0xe543c38697087e 0x217c017820d140a))) (q (q (w 0x161e0811f000a 0x18ec1a3889b1119 0x1ec00186110ce2 0xed208fc3fb00e6) (w 0x14106c567132a 0xe5c43340058782 0x228c0a38809117e 0x1d9412e84fb09fa)) (q (w 0x278458189030686 0x227412b872515d2 0x223435689b711ea 0xe5440c87850896) (w 0x21e4440858b0012 0x1fdc2ff85eb01fa 0xcee000802f10ba 0x2ba423c88a30ea1)))))) (q (q (q (q (w 0x112c44686ad11ea 0x178c34a87710ff6 0xd1e1ca85fd07ae 0x94427d812f0cc1) (w 0x26dc3928b031206 0x1794430844b111a 0xcec1a387ed0efa 0x219a19dc005005e)) (q (w 0x4ac29b43478c4a 0x21fa1cbc2890456 0x14000833b1172 0x222c1058b2c8677) (w 0x26dc44e87250b4e 0x22340db80d70d5a 0x162c21e8601024e 0x1fdc22e83950b82))) (q (q (w 0x2d0a1e0c87f07fa 0xdbc3a1882f036a 0x1d9406b80e106be 0x10fc4ad812705f2) (w 0xff41ca88190f0a 0x17a4000887910fe 0x1fdc19d83c11102 0x5e21e0c001000a)) (q (w 0x14dc40c440581e2 0x1b642704437825e 0x1f9c156821302f6 0x168c1108bdd1116) (w 0x1c9452283a50b4e 0x35c47a889d04ae 0x49c03686ad136e 0xff41ca88c9111a)))) (q (q (w 0x1fec017843d0b16 0xf0422e86050a32 0x84e19d80050ff2 0x35c1b78a450fcd) (w 0x232409382f900da 0x1fe40ed83fd072a 0x84c2f0833b0fea 0x2cfa0edc0050782)) (q (w 0x1d8c3a08213836a 0x35c070835f0072 0xbe43c1869900f2 0xff41ca88c9024e) (w 0x1794017887d087a 0x2218bf6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,15089819494550180372486),(2,636377348754798118590929870913),(3,17114800369),(4,67),(5,119860593524869),(6,10470064156),(8,1148557008301703325),(9,4685909879624235917343),(10,126033025614159698469126149),(11,168),(12,815244452427899013),(15,136905171419233),(21,945897415875457571913424764975),(23,6235476935654773530676),(24,140204175794345),(27,65289853509024612403519621),(42,66498963782546637051822213),(43,125906699329705),(45,389300641935232441916208542080817074249745),(47,58337533764411983830040709),(52,1153027618821636253),(53,9445881522747524989118),(55,1139534415078695060),(56,68913457754033520026206273),(59,628946084324599057570254340232),(62,76472675441732034132869260),(63,16040657095),(70,227055460081746),(71,8117540287063193264261),(73,959366238378991749),(76,38388006850641155940950047),(80,1148557006153883817),(81,16040476847),(84,140203907162248),(85,47522051017481406482645614444041871364),(86,2150128559605231334346751075393563),(87,15369314437),(88,900782054391332945),(93,77078356066365883634942109),(94,708130115659372115452030607389),(104,132503634845865),(118,1139536614974136489),(127,11812544673),(129,9261364524271848161428),(130,1540300898059346005),(131,16712106197),(133,96768365985928),(135,140750441750685),(142,38386973832971928358617119),(143,1182081069105538065314697599449037001768214534),(144,1062975419295572101),(146,76473302878739515617616004),(147,3579091739247999860768),(159,972870438983204997),(160,37783433354946641343717405),(161,1153061707239112827),(162,4686035992510108016671),(163,15973785769),(166,77380144857956366622785709),(168,12483674284),(170,114861087508177387602190381),(171,15237582624165011775561),(172,29319808824936074953621524),(173,1441928),(174,1085478022457639057),(175,614079014243731411896248049713),(178,38387859393790403114426397),(183,1085491218744918185),(185,594282856124500891624589729940),(186,4686035998005518393373),(187,73752924623208216073109653),(188,9150557930998920880248),(196,9003096601389706944685),(197,38387896215219308503482400),(202,9150616477790318026837),(205,11342512165),(217,140204444623064),(222,14056855885013754445856),(226,140203773198535),(227,17114218671),(228,13288939652),(233,9335065929974743187652),(234,9445746396616225054880),(237,636377349603632073858746081365),(239,3579082729299630366751),(240,9002857884217687482516),(241,1139536611954204808),(244,9445872482560035258516),(245,76171476761267485381664833),(246,348491185511900002340614545331755707514912),(250,75566055071195379099189404),(251,3468402264857574285341),(253,1062975419631083653),(256,9298023808193998979227),(257,115461603283139935385428062),(259,231453506592853),(262,16711983273),(263,77380144799410672119316625),(264,1144046262116794537),(265,515041393249234759391317655685),(266,9408979022454189465790),(270,1144019866925080629),(272,349851649331017060968008488857758614610005),(274,77380144848943670346776751),(275,9298059812248247607377),(276,1139534413736353961),(277,106115557081245),(279,5192923329040788692973502147764393),(282,1139536612759609513),(283,74958086852117661016039489),(285,9445881489758954455197),(288,9408699764637844086932),(293,279804977834492412866719129629),(294,16980582625),(297,109962505297992),(301,106696891090933873868808286),(304,140200686117036),(305,12953575596),(310,139650863194285),(312,14130714927699797540944),(313,38386973832974677137661972),(314,1117018615159529592),(315,1153061707239014572),(316,9335178533710396661980),(318,9335151512112632447140),(319,972877036052947077),(330,1148557009039925461),(331,9408979020804787773621),(334,12986944727638753157151),(335,1613956),(336,1630340),(337,1728644),(338,1859716),(340,1085491218744901801),(341,107598567378292547061915721),(343,1153061708514443436),(345,2048733844561317598386226358026257),(346,1153027620096778400),(347,136350784585848),(354,1026937276964864197),(355,954875284611965060),(356,1026932878649892996),(357,42208120912556818846592186433345495172),(361,7121298999746992775313),(363,13826064583),(365,1008926177124515936),(371,1144053405721108606),(372,1153060605781156000),(380,4612122919274128515152),(382,972891882211819653),(384,2535581005434108737882547497992209),(385,76472712479359561232523328),(387,1679492),(389,38387564173822132165812255),(391,140204444598498),(392,1794180),(393,604183958513321706073128992900),(394,1085460430070096008),(396,1148557006153785504),(397,99517480599709),(398,9408979010355333554348),(400,15168241833),(401,77380587633869975967047861),(405,4868332964281059952614886513688712),(408,125357748953229),(410,1013420428419661972),(411,16711983329),(412,871567822036807934734259437632),(413,636377348754798118591533867093),(415,1031417234541576325),(417,1720444882952609823),(418,12752167081),(419,9150346243672680366180),(420,337599989389405125569602069835850476855361),(433,68916741666347340694462600),(437,42540448223629862202429939193430638808),(438,9445881489759759835296),(443,1098981675319533737),(454,13023856230184547663945),(456,115465034201918700706865239),(459,9482495752529983545477),(461,119998505593084561551015940),(463,14631469267),(470,16712106209),(471,12986944724889504325663),(473,990910679573102740),(474,15369568425),(477,77380587570808037050065044),(480,636377351669667410114215862357),(486,2576116112871359032631466687733789),(494,77078356138422375007199368),(495,103065612104101949751353417),(497,68009309341783829925920832),(502,77682819061745436815818900),(507,67704531934416691828244545),(508,140203907653830),(514,9150557944193664393336),(515,140204713124021),(518,2515281263158786803703400460992540),(519,1148557008569901229),(520,604182749218571719067553030340),(524,2251609936497372893390938084573199),(536,5192923329947888899567644306800796),(537,1008923427472842921),(539,136351254388856),(540,4685909893919564873760),(546,125907236200617),(547,1720444883288440894),(550,140203907424425),(551,16711876789),(555,17047486687),(556,1117003217701371920),(557,9002826355171669549204),(559,9445881522748665471145),(566,140204713058494),(567,9335065929974743072916),(568,267426484283635825972804730953),(569,16711950529),(571,4464580493531580858400),(580,12147925076),(583,1085491218207735965),(584,9445872508951535780027),(589,9408852893622512984224),(590,267426484283635822124312633364),(593,129757741613220),(595,139104395731101),(596,15973376166),(597,14093884496542821785631),(598,1085493419378811013),(611,9372026977613191168166),(612,9298240007366002417800),(613,102266125492391),(614,4464621016580968988740),(615,29319661241973536102719517),(618,954875284611965065),(619,3969686470582679748221268326546125840978395172),(621,77380587593325485431103688),(622,1878069770868924493),(625,76773025112526153614680133),(628,9003096601389706879145),(631,140204712665248),(634,59243416400319521383055493),(635,1135039063399170220),(636,111225787599526599590420497),(640,1648379043718479918),(641,1648386740299874350),(651,1144046262788145326),(653,1153045212618367133),(655,77380144799408472089698473),(656,1153060606586691772),(658,9335151512112632078505),(660,13023910283276955811888),(662,1148554806257647668),(667,96768366002309),(678,139104933019873),(689,9408956494009484279928),(703,14020088505352482988085),(711,14905446628856040955950),(713,1153061709319880876),(726,2040021),(727,1071965575448985769),(733,1153060608667254972),(735,11342741640),(773,1751936540138848260),(774,12986944728738130296861),(775,9150431836807028252792),(777,959366238379032733),(778,17114325164),(779,972870438983205009),(780,1032473428562000832011971362869),(781,15385147558010427047996),(782,11400650838089163833364),(783,864760953819553856),(784,16980582641),(785,3547445),(789,15369314377),(794,113945944521174806136946767),(795,7084252354570109820981),(796,3547421),(799,3547423),(800,77380661434362020107092159),(801,9408956463217319542896),(803,1116958684795887703),(804,14499618272979467206722),(805,1783483730447679532),(808,1842030525603495980),(809,14942340130748496445506),(811,871577493258762288747283750942),(812,1148555359906676908),(813,14027391175),(814,167),(815,1080989266169765993),(816,15973466278),(820,8117526774614171492500),(821,140202833617053),(822,120960574890117),(823,14295670948),(824,123314344747336099095494722),(827,3547457),(828,1013427027099844741),(829,5192923328738667914020240177209492),(830,9335169493521765924984),(831,136351589769336),(832,1376388),(834,972891882211803305),(836,3481929),(838,15301902436),(839,13422854216),(840,14610298737421724516418),(841,14228160596),(842,12885983296),(843,16912515196),(844,16107208816),(845,1081430),(848,134156258156708),(849,96718234826099057001496593),(853,2048756128993477216217928395120669),(855,1153061709319389359),(857,38388006895679902000398389),(859,972894628238917765),(860,8412584591855373484132),(861,1013427027099943048),(862,15033466976),(865,59155595265130047685563758155202838564),(867,136901277941812),(870,12080676916),(872,1126034062429536443),(873,3449189),(877,16443621542),(880,17114833145),(881,9664757776),(882,1652879341253935148),(885,4464621031974131597329),(886,3481969),(887,1148557009174143198),(890,38388006895678801481998366),(894,1148557009173881022),(899,9003002018649834406021),(900,140203907358897),(902,9408979014204630933664),(910,1860056471401324606),(911,99517145071749),(918,105565264191552),(922,117110136520868),(933,309519165702428384634585186336),(937,513186355233304162831088211282757472034886),(938,11812544648),(949,117110136447109),(954,1081374),(965,17046446175),(966,36574175444400188403482655),(967,1080989268317249641),(968,140201021530278),(969,1117012568181407864),(970,37783396483985287550468113),(971,9371490982180479008800),(972,7708197100478707265419444872511524),(973,140203773083820),(974,9408857399971791863974),(975,1711436585126027349),(976,140200686010537),(979,1585320401457225760),(980,3166850113202627131669033295454382120826470417),(983,905316444975431813),(984,519972560299795235629690440237428496515116),(991,106390158108042179981795401),(998,42540427911503349861769561325069213852),(1017,981897982156210240),(1023,9445818464106740195533),(1025,77380587633871627382128813),(1027,633901773896676373164203933900),(1028,262470492037476332793191841836),(1029,633901773527669425848832401556),(1030,1144046262788145329),(1031,8855301951524280041616),(1032,4605276765716465124106420426129301742576713772),(1033,106115355779241),(1034,27649843304),(1036,16644079736),(1038,4464621025928227135520),(1039,77380587593334831548014749),(1040,17046732926),(1061,810701265616691252),(1068,309521886043794948981476966473),(1080,123160269398222),(1082,38388007003775639040278559),(1090,5132068674704774976970396268994613),(1093,1720444885033271358),(1094,188022797295701),(1096,1720444882952806462),(1098,8154005873315648618528),(1099,3416421),(1100,3383639),(1102,3416445),(1103,206716307120201),(1104,37783433354953239219109968),(1105,972870438983278725),(1107,8117549265122437005452),(1108,132502896582792),(1109,9445881522748330311893),(1110,12544348973408069525524),(1112,3383679),(1113,3137917),(1114,38388006873161902319960095),(1116,1157562001754161216),(1117,136903760969800),(1118,119305065365576),(1119,119305065463880),(1120,977380080823631924),(1121,1099004216314503301),(1122,9408979022452780179644),(1124,423388948346871828),(1126,1157562001888608320),(1127,53199193175658590463164552),(1129,3579091736499086139412),(1131,1148557007965921461),(1132,1139529467276443805),(1133,38388006954232195318456352),(1135,28412966877263664068984852),(1136,3468379745758919294996),(1137,140204444491992),(1139,119303454752840),(1140,15348127970173423058976),(1141,12581116359116990316576),(1142,1855536379099480096),(1143,240188780329896536974230421536),(1144,1157494381789249600),(1145,139104395731104),(1146,3416405),(1147,2892117),(1148,12654903335411828523040),(1150,37782510954696409709248544),(1151,15168225449),(1152,3514721),(1153,1720444885033402462),(1154,3449173),(1156,14094852773213029253207),(1157,9445818439365111021737),(1161,9445881522748867313852),(1162,990910679573217461),(1163,1148557008301629628),(1165,81919253839900),(1166,16980582601),(1167,977380083239551028),(1169,12544240880419607224340),(1170,54708505568571484302647369),(1171,136905640345652),(1172,136903694188596),(1173,9445872508951536042172),(1174,139104663568468),(1175,1080945831702069300),(1177,106390158035979087915786269),(1179,136905171337313),(1180,77380587606836832189685934),(1182,12987016787982039638033),(1183,1711436585125765173),(1184,105015844151461),(1185,881516070503235683983752314957),(1187,15973531817),(1190,3514709),(1193,954851638131720256),(1194,88517129191488),(1195,88521222914112),(1197,3579082729299630088221),(1199,111225344855152482161532945),(1200,77379554463061318557016224),(1201,22885113960),(1204,869294245496037512),(1205,9445818439365110866080),(1206,1013430876733325493),(1208,9445818464103182999717),(1209,9445818464102981640328),(1210,1085473624411127944),(1211,1153060605781213341),(1212,8892344072204908527752),(1214,14020097521897922011165),(1215,16711876821),(1217,12752216230),(1219,972865490979455109),(1220,9445872508951535943856),(1222,277332120402534598015944507438),(1223,1144053405720756252),(1224,210562785665106),(1225,1153061709319880926),(1226,16712106185),(1227,9445876949321391800348),(1229,139100905971886),(1230,1878069772278267964),(1231,1589839396126556220),(1232,37783433305410893599178784),(1235,136901345706132),(1237,29319919496391666742583325),(1238,1139536614974398628),(1239,139100905914525),(1240,1153061709118578910),(1242,7674638247921580048417),(1243,3514711),(1245,12544222866021097578525),(1246,17181909173),(1247,1711437685778513980),(1250,17181942009),(1252,887308094182588581),(1253,37783433305411992103944221),(1254,1153054011731607725),(1255,140204578291884),(1256,1153054011731345517),(1257,9445881516150522241214),(1258,12544240884268099321929),(1260,314474552120375782775898505247),(1261,17181909221),(1262,77380550699847784177467564),(1264,14020088513050473570349),(1266,134153036538020),(1269,111225344855152483302244369),(1271,37783433282889047305846804),(1273,13423140936),(1274,940942028867007175288410374204),(1275,12886270016),(1276,37783433305411991298629661),(1277,103915996954781),(1279,1711436584052219964),(1281,1157564208629153856),(1283,1157562001888608368),(1284,15369552041),(1285,79171347292193),(1286,1098981675319574661),(1288,76473561164703735578198173),(1289,139104933019841),(1290,16980582593),(1291,66497856775238581375606917),(1293,1720444882952634419),(1294,140754200232117),(1295,1531332181376016466),(1296,12618144956902162473030),(1297,17181909193),(1298,1031448573777313925),(1299,3579091736498750930976),(1300,73752924596187168735658117),(1303,140204712902849),(1304,9335178530960543547549),(1306,38386973832974677473402909),(1307,14020088513050473963612),(1308,1157564200911634496),(1309,7674566190327676371077),(1310,12986944728738600427593),(1311,972888033585070212),(1312,16711983320),(1314,1121506819476553876),(1316,140203907653798),(1317,187473041481813),(1319,15369552038),(1320,16443228326),(1323,118760745795716),(1327,841868142865338988141386137620),(1328,136905574064329),(1330,38388006841633956014825492),(1333,1144046262788087982),(1335,9335065929974743187604),(1337,15973785775),(1338,9002983985007522218117),(1339,134156258156740),(1340,1153027619291398301),(1341,1153054008711315613),(1342,77380587521266241387438240),(1344,1098977826223325317),(1345,972888031169323141),(1346,11812544645),(1347,77380587633871626241040558),(1349,1153054008711544992),(1350,1720480069539831902),(1352,9445602264932722991264),(1353,139101174472878),(1354,16712081633),(1355,1153061709319479477),(1356,4612231011163079073852),(1357,8154032906459895627836),(1358,959377232891216020),(1360,544992735825420370),(1362,1153027620096704657),(1363,210562785665109),(1364,140200686010534),(1366,132504104681649),(1367,9445872513900143747260),(1368,1873567272162672702),(1369,77078319244938626976841900),(1372,9445809432165856174240),(1373,36573843403010710727557149),(1376,1153027619425738912),(1379,38388006873161902521286687),(1380,14020088513048594579485),(1381,1031423832416747653),(1383,12986944728737324982289),(1384,14130498728526183006240),(1385,96718751334932020552007711),(1386,11946737727),(1388,4464580493531446640672),(1389,4686035992509906690079),(1398,8855464075059792781364),(1401,1144020419029745692),(1402,73752444949314401467441285),(1404,14093884498192089227295),(1405,9335065933273747882177),(1407,1153061709118423103),(1408,9372026978707803414633),(1409,14093884498192089202719),(1410,125355601207437),(1413,9371972920119112179817),(1414,1026930674324283422),(1415,1026930674324349033),(1416,8412670170691841892436),(1417,9298240002412830990441),(1418,8855464092651978825812),(1419,810733703222796349),(1420,8412616116501197168692),(1426,564567155771003225575670390932),(1427,126035128867289459990429732),(1428,1153061709319749822),(1433,9408852908469007302810),(1435,1080994217999442092),(1438,1783487032539594798),(1441,62871559003799854209179781),(1445,111225344864159680946511889),(1446,14020097521898996146236),(1447,940910600596194861120471334972),(1448,139101174407316),(1454,1153061708514328752),(1456,13134550210374026240036),(1457,210015244607582),(1458,1139536614974169261),(1460,1157494381789184064),(1463,1613989),(1464,631425591586668714559125586110),(1465,140203907399846),(1466,9371815281487770419216),(1467,77380661434358721370620077),(1469,1837530228068040750),(1471,16175087791),(1472,1148557009375109293),(1473,1153027620096835759),(1474,9335169515514481582200),(1475,12752142505),(1477,1540361925585256535),(1479,132504440135849),(1481,1878047779361161236),(1484,1032479775865302696979031826500),(1486,29319919527918515347783700),(1488,1144046262788169902),(1491,125906229543045),(1492,23690420328),(1494,14966915271),(1495,12987016787982040137801),(1497,16980025501),(1498,136905372664001),(1499,106114818891945),(1502,136904298799297),(1504,139100369002629),(1505,11342741637),(1513,815248301188522150),(1514,103366241058949),(1515,140204444647665),(1517,1153045212618539184),(1518,14093884498193632993367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2710530 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c39c80390425 0xdbc1ba8a450eae 0x1b403c80d706be 0x1e2c464812705f2) (w 0xbc11083fd072a 0xcec1e081db0bca 0xfbc50b87448427 0xe5c41887bf159e)) (q (w 0x1e1c451808107b2 0x10f42fd887b0d2e 0x1afc4dd876701e2 0x2234356889911ea) (w 0xf040ed802f072a 0x1410988f1087a 0x2322002c33b0002 0xa144c141db887a))) (q (q (w 0x8dc43f42139026 0xd241a342218002 0x440c80390152 0x884440885d10fe) (w 0x88600087f70002 0xe1c0b789610551 0x88400081ea846f 0x1d920f5c0010fee)) (q (w 0xdc44754221821e 0x3e43b287431376 0x147a12bc0d701e2 0xa16417885d117e) (w 0x93c17cc1cf0f41 0x1e453288810936 0x146c15a87650416 0xcee07e887f03a2)))) (q (q (q (w 0xd1e1d388f708c1 0xcee1ca833b10b9 0x1e1421f89ab0441 0x6341484221872a) (w 0xbc110833a8693 0x7ae0f58001000a 0x1604110c5510641 0xcea1cbca230677)) (q (w 0x1451181eb000a 0x9a44a0400583d6 0xdb6115836c83d7 0xf06078822b0525) (w 0xa421b6c0f106d9 0x99e1b682670342 0x4bc47f82f30275 0xc6018858086db))) (q (q (w 0x99a23cc10903b9 0x250c206426781e2 0x17242a1859109fa 0x225c39289d50956) (w 0x223435689b711ea 0x1e43c2844b04b2 0x142d0802f072a 0x223223ec001102e)) (q (w 0x1a7c44c87850896 0xab41ca847d0752 0x1fdc2ee8881105e 0x21742f988790bee) (w 0x12aa23ec001000a 0x225c39284990a86 0x16fc35689b70212 0x112c156809f111a))))) (q (q (q (q (w 0x10162028606892b 0x47407783710e85 0x17d43fb80e302f2 0x26ac3b28405105e) (w 0xe542e0843d0f0a 0xe8422e83db0002 0xb343c881c0880b 0x10fc2df8a270226)) (q (w 0xe429b80d701de 0x4bc40c81790f0a 0x21e41b784cf0eca 0x220447885df0bb6) (w 0x11f422e83db080a 0x142d0802f0742 0x28220e0c001105e 0x219a202c147038a))) (q (q (w 0x40e08195832a 0x13fc0cd84d68383 0x17242a1859109fa 0x225c39284ab0686) (w 0x112c40b86ad136e 0x1e14225888d04b2 0x66e0008879008a 0x42fb85f30fee)) (q (w 0x5f43d8447d800a 0x1c9406a85c9067a 0xc5c35a89b70c7e 0xe5408e81df111a) (w 0x9640718439087a 0x1e140bec013042e 0x217419ec817062f 0x10e623e8001005e)))) (q (q (q (w 0x40978213086d 0x10de00084390fee 0x10e616682a711bd 0x10dc433800104e9) (w 0x13403e44378002 0x1d0c0778b430346 0x1afc1d7835f06ea 0x77c44683ef1132)) (q (w 0x1f6040843f072a 0x7c40e7879b0951 0x26ac03e876488fb 0xe5440c8785087e) (w 0x4002802f092f 0x12ae000885d0933 0x21742ed849910f1 0x10dc47888810bba))) (q (q (w 0x70400080050b42 0x17dc21e885c8383 0x10de2d087f711e2 0x126609782130275) (w 0x220426bc44b0f09 0x109421a80bb09c3 0xbc03c876501e6 0x13f6000885d000a)) (q (w 0x112c01c80a91101 0x135a27fc7851032 0x109405d44d78002 0x22043c280db0eca) (w 0x400280d709ae 0x2d459940bb886a 0xde41c085530f26 0x20bc45f847b150e)))))) (q (q (q (q (q (w 0xea41d382ad07de 0x2ca4134826b0b2e 0x206205ac85d0022 0x1d0c01f810b0226) (w 0x19dc13d8193033e 0x1d9410c80b50d52 0x2ca412886150022 0x21e405d84d71102)) (q (w 0x14017839509fe 0x442e84350382 0xd3c3c940b589fa 0x29f423f84830826) (w 0x2ee42e882f117e 0x1fdc07e831909c1 0x4002885d016a 0x2d40008646816b))) (q (q (w 0x10340ec8b60816b 0x96406f80d307c2 0x182c31380330f0a 0xb9417582d1059e) (w 0x23d444b868913aa 0x1ad435686b10c7e 0x16841ca8881111a 0x1ec03980b5102e)) (q (w 0x22fc156848106be 0x3cc002842508fe 0x217401780790eca 0x1400880010382) (w 0x217401780790eca 0x111c30c40338002 0x26dc39286ad072a 0x12d2039c2ad111a)))) (q (q (q (w 0x20645d685370a5e 0x964039407b903e 0x220419a882f0f0a 0x1e43b280f300da) (w 0x1ce000885d005e 0x3cc21280551031 0x1cc22984510f26 0x1b403c87650066)) (q (w 0x217405a8005005e 0xaa40cd40338002 0xea415382ad105e 0x220444686ad11ea) (w 0x2ea039c001072a 0x36c12886ef0d56 0x2ca43c280110eca 0xcc03980050382))) (q (q (w 0x2ee00080b510ba 0xacc02d82070c79 0x54c05d80fb0e86 0x94430a821901b6) (w 0xe540088b290eca 0x1e140e08817005e 0x2d40198073000a 0x29f2008c00110ba)) (q (w 0x2ee42e882f117e 0xab4069ca4b0751 0xe54069410b872a 0x34c15382fe81a7) (w 0x20bc45f80450702 0x114c22887930216 0x217401980730022 0x19ea008c001016a))))) (q (q (q (q (w 0x25dc212823f036e 0x3f403680790eca 0xad45608a928067 0x1e4c2cc836b0aaa) (w 0xa1445f80bb03aa 0x23241d483ef055a 0x223435688f50066 0x443fb80fd0632)) (q (w 0x704002802f072a 0x442e80b5091a 0x419e802e8023 0x190a019c0011102) (w 0xe41ed8073892e 0x11741d0881902f2 0x1d9401980050177 0x34e000802f00f2))) (q (q (w 0x47c175802d05c9 0xab44ea8371005b 0xc338411f872a 0x2a425588788007) (w 0x1a2408f882f008a 0x223435686b111ea 0x3bc3a1845d102e 0xbc03c876501a6)) (q (w 0x1ca069c0010066 0x4085882f008a 0x47e0cf89ea80e7 0x140198073005d) (w 0x24f43c2403381a6 0x6d40db874310f2 0x1afc4dd876512ee 0x2234356889911ea)))) (q (q (q (w 0xbc01987f7072a 0x2d400081c1000a 0x75c00940118022 0x9e42ab827c8067) (w 0x440ca40738ada 0x68449c40118002 0x2f205ac977047e 0x142454940bd8182)) (q (w 0x656469876481a7 0x12540cdc3b510a9 0x26543be88270b0a 0x168445c856510c2) (w 0x4400285ef0bb2 0x442ec878a8383 0x18620ecc1c1000a 0xe8c190877f090e))) (q (q (w 0x26543bb87bf041a 0x1afc3568565072a 0x76444687831132 0x142f681c1005e) (w 0x7040eb80130022 0xe8c0164207805e 0x29143f3836f0f7e 0x81c3fa87510672)) (q (w 0x1ac444c86890d7e 0x442f685f1111a 0x240ec81c1000a 0xb6017807900da) (w 0x17b4103c17d0f05 0x70400480050022 0x8343bf4279805e 0x1062106c777055a))))))) (q (q (q (q (q (q (w 0x85c06a85c906ca 0x4c12c811d0686 0x2654106428581c6 0x4413c82850aca) (w 0xfc41fd8009000a 0x1ad431f81c11192 0x23d41d489b70e4a 0xe540ec888d0d5a)) (q (w 0x297a106c02d005e 0x23d41068995076a 0x15941ca888d0d5a 0x76400280110be2) (w 0xc1d2402d805a 0x138c16882cf11ea 0x38c1d78a270d82 0xdbc0ec8789072a))) (q (q (w 0x281c2b289951066 0xbc0e085a1119a 0xe00880050bb2 0x289c36084e31725) (w 0x1e241ca80e3075e 0xdbc00481d90006 0x281c2b289951066 0xb40e085a1119a)) (q (w 0xe00880050bb2 0xc00289c50021 0xb600189c4800b 0x5a0e0c42d0605) (w 0xe34230402d805a 0xe541ef83a683b3 0x9e62078260841b 0x165c2e883591651)))) (q (q (q (w 0x1e41ff820c850b 0x159450987f0841b 0x141c25a402d805a 0xb4627682608567) (w 0x1f9c25d83b50fdd 0xb42b287ad132a 0x28544e285ed0fea 0x70c56a8a1a805b)) (q (w 0xb96283853e8387 0xccc175c3e50f25 0x144c5498913118a 0x98459486fd050a) (w 0x1482130c56d081e 0xa44e482c7047a 0x15b4272849f0942 0xffc3b243038916))) (q (q (w 0x98a12bc25701e2 0x20c0f4433996ca 0xce414941e981e2 0x2ae45394339851e) (w 0xce411e8a9304c6 0x26ac3c243398916 0x1f0a19ec0f10eca 0xb400083438022)) (q (w 0x127c09284a4869f 0xd6617487c2824b 0xe54016843d067a 0xdae21e81f686cb) (w 0x1f0c1bcc0450931 0x15b4092438d905e 0xdae1ff836a824b 0xd96016838d06c9))))) (q (q (q (q (w 0x17dc1c6c0fd06b1 0xd96016836510ba 0x141423682d10a71 0xdd447442d18e12) (w 0xffc3a1843f11ea 0x35c07c87851376 0xe5413383190eca 0xb416888790f86)) (q (w 0xc6407e885c8747 0x23c444087c30746 0xd9601685a106ca 0xe5421e825706b1) (w 0x95c1c6885c84af 0x5e43b24257805a 0xf6c19e820d0f86 0x17dc21b887910ba))) (q (q (w 0xe541d082570bea 0x21e20bcc2d9005a 0xb44106c8670976 0x5e4478888104c2) (w 0xb41a785a106ca 0xafc09184a482f3 0x1f7433f8b5084af 0xb1a0bcc02d02f2)) (q (w 0xcf609182618a42 0x84413181a10519 0x12845b7849e86b3 0x6dc07f829286cb) (w 0x14e42728128871b 0x132c28481370a6e 0xe3411e822d1526 0x260a1d1c1d1036e)))) (q (q (q (w 0x4bc09d88130506 0x1141294283856a 0x46c52b42538506 0xf7e07e82b48753) (w 0x4ea129c253002d 0x3f419c43e19026 0x1e3c3ab836b104e 0x8fc26583e1008a)) (q (w 0xe8c129823d045a 0x94e0bc834f002e 0x15b4557855706c9 0xb443e3433989ca) (w 0x2c14f81248747 0x9e4594828507ca 0x1f1c46289130666 0xe8c32f856d0916))) (q (q (w 0x2a4c28986fc824b 0xe8c32f87c704f2 0x10fc4644125824a 0x1d8c3c1807907fe) (w 0x103621f89aa8667 0xccc25c877f0ebe 0x12e442a4333872a 0x3f4199840f90b6)) (q (w 0x99e58082670632 0x1e2c4d5810f0ed1 0x1aa199c3950f12 0x9e44628b2907ca) (w 0x117419984198ada 0xf7e1ef88608667 0x106618c80fd0831 0xe34133833307be)))))) (q (q (q (q (q (w 0xcce28984b084cf 0x4a4022848b1066 0x132c29b81370276 0x8f41168a931026) (w 0x94c0e8812504ce 0x49a129c179069e 0xf7e1ca8267887a 0x5a216c06d16a1)) (q (w 0x15d42924437871a 0x122c0768358888f 0x11ee2e08aed06b3 0xffc06e842d1739) (w 0x10b61ca87830ec6 0x3745ce806d0d71 0x12e43bf875f07fe 0x16841ca843d085a))) (q (q (w 0x8d411481e9081e 0x94c0bc843708f6 0xf820f4c34f002e 0x8e426587cf008a) (w 0x7a4114c23d045a 0x21c20f4c253002e 0x1c34594828501fa 0x197c3e3827911ae)) (q (w 0x2bb2092c1250746 0x2c0213cc7e10832 0xe3413c82350142 0x9e6022813a8143) (w 0x7a409282290141 0x2860bc834f04a6 0x128424f82390679 0x15b424584e50606)))) (q (q (q (w 0x127a092c7c10f76 0x9f4272811b04c2 0x1e3a0f4c56d0916 0x8a62e0838d06b2) (w 0x94e16881e91615 0x94c3c7841910f9 0x12f409283a10452 0x8a61d082d9097e)) (q (w 0x142429f865b0b5d 0x8b411e81b71526 0x204c29b869884a7 0x8b411e84cb04a6) (w 0x12f4092822904a7 0xe8405082d9097e 0x230a050c179069e 0xde43c74125857e))) (q (q (w 0x9861508a088453 0xc0e2b682d1824a 0x1d5c07888a30d1d 0xc0c1ed882706d6) (w 0x17d401683a10452 0xc0c57642298bee 0x8a62fa82290f9e 0x2c042b681251041)) (q (w 0x177c2fa82291066 0x1a6425c868c8453 0x132c1f0433d941a 0x25a419e81cd06b3) (w 0x15c411a878f008a 0x2842fa81790452 0x1d5a114c34f002e 0x209c41987cf06d6))))) (q (q (q (q (w 0x8e4265813b008a 0x8f4144822d047e 0x177c2fb80170452 0x228c34c42298142) (w 0x118211cc5f501e2 0x23d416f82898d82 0xe544dd8a3507fe 0x8e43b1433d887a)) (q (w 0x216c11a87db067a 0x1e3c1ed8b690f82 0x17dc11482d9097e 0xd3c0bc80a10bea) (w 0x28601685a10742 0x20ac3de80450505 0xc0c43141798142 0x17d443684b90f7a))) (q (q (w 0xb4437800102f2 0xd620bcc0a11056 0x8f411687bd008a 0x5e6050882b02f2) (w 0x218c2fa825303d1 0x12fc25e87bd10da 0x21bc000817905b2 0x28601683a10142)) (q (w 0x24ac21883270a81 0x1ea20bcc56d09ca 0x29ca025c0c50096 0x131c2594185830a) (w 0x8b61c389888453 0x14e211ac3e90411 0x145416b40d381a6 0x23fc10881470473)))) (q (q (q (w 0x1244556423d8916 0x49c1f780cc84a7 0x1fb44d580e10ea2 0x7c41f1844b040a) (w 0x8401280290ee2 0x3443998129039e 0x16fc09d8315035e 0x1f241ca848d025e)) (q (w 0xa0e3fa87e7008a 0x15040bc837b0381 0x139449580d1045a 0x1fd414187ef0922) (w 0x2843f387ad0742 0x282403b814682f3 0x146425c87ef025e 0x43d6804502f2))) (q (q (w 0x1f9c2e0802d0fee 0xb5415940778142 0x1fd40f487ee82f3 0x1dc16c84bf097a) (w 0x1fdc00087ad0742 0x7c203bc0a1005a 0x70606881ff03fa 0x1eb402289f70276)) (q (w 0x12e43fa87e700ee 0x28401687f70002 0x496092869480ef 0x15b40f4c7e70f5a) (w 0x1de05080770fde 0xc94196881f0f99 0x9f424f811b058e 0x1fbc272856d0916)))))))) (q (q (q (q (q (q (q (w 0xb6425f84bd0fea 0x2a43fd41ff8f5a 0x1f9c3d6804500ee 0xb43fb800103fe) (w 0xcca03bc0a10742 0x492116c1510996 0x1fd425c87ef0ada 0x1eb40ff87e700ee)) (q (w 0x2843fb80010742 0xdec1724077805a 0xe0c2758540824b 0x166c06881250fe6) (w 0xc443f941258b32 0x27dc0e58179141a 0x1eb409283230ae2 0x425e87e700ee))) (q (q (w 0x496050802d0fee 0x14fc0ffc2f11151 0x90c28481a50b5e 0x1dc092899b0462) (w 0x425e87e70f5a 0x496050802d0fee 0x13943d681190d41 0x15c405081250fde)) (q (w 0x1454258412580ee 0x166c3f981510996 0x61409b42b38b32 0x46402b899b025a) (w 0x1fd425c87ad0fde 0x1fdc0008077024a 0xa0a03bc02d0142 0x43d684bd0972)))) (q (q (q (w 0x26ac3b841258fee 0x11445489af0ea2 0x1f9c501843d024a 0x12f43d687f516d2) (w 0x42d083950972 0x1f2403b802d0fee 0x292c1d241258142 0x16ba0c2c43d072a)) (q (w 0x14240d2853b05da 0x16f43a889af0466 0xacc0c283ef07fe 0x3b424f82a70572) (w 0x1394501856d0916 0x1dc28c8b690fde 0x2843f387ad0b42 0x69429d4185824a))) (q (q (w 0xcb41928a110a12 0x9f424f811b058e 0xcf43a8848b01da 0x2da43d6818505b2) (w 0xe8428c8a0309ca 0xb43fb80010b42 0x1fbc2b687c900ee 0x7a20c2c0a1024a)) (q (w 0x15b40c287f5097e 0x1fdc00081250fde 0x782092c02d0142 0x1eb402288a90e5a) (w 0x16bc0ff853a830b 0x16c41218509034a 0x15c40c2899b0462 0x1f9c03b87ad024a))))) (q (q (q (q (w 0x14943f741858142 0x1fdc0008185097a 0x1eb40928571005a 0x16c402b41858142) (w 0x1fbc08c848b0942 0x1eb40c287f50972 0x403b81250ae2 0xb601680a10fee)) (q (w 0x16ec03bc4ed02a1 0x16e42ab859b16fe 0x49601d88188143 0x26bc123850d0b25) (w 0x142c17585d2830b 0x13b427585930c2a 0x176c2cb89130b72 0x16d4194880683d3))) (q (q (w 0x8c62898a7283ff 0x1e4c0e780b30411 0x13cc27881510c2a 0x165c11889af0b7a) (w 0xe0417f40b38ada 0xa142288793048f 0x285a141c5dd1652 0xfac1cf42858102)) (q (w 0x8260e786d10412 0xaaa159c1cb174d 0x15b413e42ab8976 0x95e2ba825684fb) (w 0xc207bc0f7091d 0xf5411b40318bca 0x6162ed8184846f 0xc7208ec0e30239)))) (q (q (q (w 0xe640ac42b98292 0x8be2f9822e82b3 0xb2a02dc0d900b5 0x158433442cb87aa) (w 0x2442b8842b03ca 0x3e402f4091848a 0xb96139875680bf 0xbae2c283d91065)) (q (w 0x1da176c5650dc2 0x1de2dc85bb0b36 0xebc28e89910b91 0x2e741fd88110d7e) (w 0x38c12c821702b2 0x20b400287770026 0xe54310891d1056 0x566016843d0012))) (q (q (w 0x24a210bc8bf0b09 0x168410b8159123e 0x56617680170aca 0xbac48e8bb305c9) (w 0xb42038565042e 0x12ec002415982b2 0x1b8410bc87710fa 0xb641da886a85cb)) (q (w 0x188417286e105d7 0x216a172c01702b2 0x22642f685ef020a 0x248c25d869f0b02) (w 0x1dfa082c565072a 0x1884432836f023a 0x41431582ed90aa 0x4162b2854d005a)))))) (q (q (q (q (q (w 0x131424e83b510c5 0xe5408280050982 0x5c0ac82e505b2 0x5663108216820b) (w 0x26f41f680a50b09 0x2962b281e30232 0x5f210bc15910d5 0x2174440886f102e)) (q (w 0x4143c2802d0fba 0x5bc21c82a882fb 0x2f43b2416f872a 0x3cc33b863f04f6) (w 0xefc19a86b501ae 0x57c40c80251192 0x5bc43c812f0b7e 0x5f4085882f008a))) (q (q (w 0x9642258017072a 0xb408287851102 0x112c0b783b4817b 0x220405e8867002e) (w 0x42e0be81050f0a 0x219c08582750479 0x2f60828017017a 0x25cc1ee850b1709)) (q (w 0x8d4035410b8bb6 0x42c30a827702a2 0x6140f485550d5e 0x654085c5db0b2e) (w 0x1e1442e843f008a 0x57e05e8017020a 0x4bc4d88bad16e5 0x2f42cb85db02be)))) (q (q (q (w 0x125c417415f802e 0x1f740af88790976 0x21bc01680170022 0x2ca0afc10510ba) (w 0x1d941f781470a22 0x57c43389ab173a 0xe5442e843f01c6 0xb400b87850fba)) (q (w 0xada059c0bd020a 0x11b440c853703d6 0xa4141415f825e 0x4ec0b086150252) (w 0x5be246812f0b7e 0xf540b7827510cd 0x1014433416f808a 0x21e40b7882f0976))) (q (q (w 0x2f4059815f82be 0x41443780170022 0x1f0c5e088188167 0x183a059c1050166) (w 0x26b426a40bd848a 0x122c08c844503c6 0x7a414b8592820b 0x5be5c085db0ae2)) (q (w 0x9ac30a899b06ed 0x15c40e5812f03e2 0x616372850282fb 0xb6425d810510cd) (w 0xb2c01485be820b 0x11e20cac0450552 0xacc43541c38386 0x21f44c788210496))))) (q (q (q (q (w 0xdbc3b141e99066 0x24cc32b83af0eae 0x7a41df88990d7e 0x2ecc1ca878b0c42) (w 0x8c40a841e9805a 0x82630a848b0412 0x1764419815905d5 0x56648e8017138a)) (q (w 0xb441380330eed 0xce0ac80b3123a 0x81e004820710b5 0x2474118c3b5002d) (w 0xb410384bb05da 0xcc4e285ed02b2 0xed425d82ec840f 0xb400b820710da))) (q (q (w 0x27142f68159123a 0x9c45b142078066 0x215c436843d06de 0x8d600284c10986) (w 0x56400b8033040e 0x1f5a019c9c50bda 0x5663ed84bb076a 0x1f6401787cf0c42)) (q (w 0x93400b891d0066 0x16841ec89288067 0x7a4413420783a2 0x81e0198407040e) (w 0x8d425d81e910b5 0xb417689c50bda 0x81c16c80a5042e 0x153400b8033080e)))) (q (q (q (w 0x11408540338aca 0x2cc03c8765002e 0xc5c44040a58066 0xb440b80a50217) (w 0x1f74417885d10de 0x1f43c240a58066 0x1d9405288791032 0xb405987dd00f2)) (q (w 0xcc417885d002e 0xe54133888080fb 0x782052c3ff01d2 0x5f405241e19336) (w 0xb403e80bd0eca 0x1f6019885d002e 0x217440b886f0215 0x2a404d80ba814b))) (q (q (w 0x1d9401680a510ba 0xcc00b80b300f2 0x2f41e687648177 0xb41ca844710ce) (w 0x1f7403e885d002e 0x220205ec0330176 0x2ec3ee80bd02de 0x8cc10440bb8066)) (q (w 0x1d940528597045a 0x2cc1d087dd00f2 0x122c076856d005a 0x2ec43c84bb10ce) (w 0x21bc00b801100fa 0x2ec43c81050066 0x5c00883a100fa 0x120203ec03310de))))))) (q (q (q (q (q (q (w 0x206403d85370a6a 0x1094079881f025e 0x1d9407983350be6 0x1b400b807d00f2) (w 0x8f203dc0330166 0x21e425d886702be 0x3cc19a807b105e 0x4403e80790eca)) (q (w 0x2cc036801710de 0x1b433e80330fba 0x4601980170166 0x176c236845f0c29) (w 0xb40f987e10067 0x23203dc0170022 0x8140f8407d887a 0x26bc06880cd039e))) (q (q (w 0x58409480250042 0xfbc2df88a90276 0x183423280450e9e 0x10f403e80e30d7e) (w 0xe5458c87d50ede 0x5c03d812f0002 0xb40f98011005a 0x7cc016408d8022)) (q (w 0x65458c40a58022 0x4400083a1014a 0x23403d85c1002e 0x1394245836480f7) (w 0xb9a03dc07b0ada 0x15c40f0408d8066 0x1ec0468016814b 0x12d45e082a0811b)))) (q (q (q (w 0x26dc39285c909f6 0x9441ca843d077e 0x5c0e5812f03e2 0x2ee5e086bc8167) (w 0x1ec00b808d0166 0xb2c25e868e8167 0x2342e08bc10d1a 0x5c00880010742)) (q (w 0x16ba046c0b300f6 0x2f60a7850905ae 0x2abc117800b0549 0x9f420984210aae) (w 0x17cc046811900e6 0x1ce00b807b0166 0xb403dc1f315d9 0x236008800100e6))) (q (q (w 0x2f04059c2a10391 0x8b2046c017011a 0x18540f8855f039e 0x63c10840cd825e) (w 0x1f3c406827881a3 0x7cc3ed84bf019a 0x51c09780ed06aa 0x4016848b1412)) (q (w 0x5c04680730022 0xb1c1778a088023 0x11144d681e3003a 0x4408c83a10916) (w 0x1fa2008c017011a 0x14a4234402d9426 0x23601283b280e7 0x15bc2cb88031155))))) (q (q (q (q (w 0x14dc0b6812881db 0x109c3c94105826e 0x6040a8410b882a 0x22c427d890882bf) (w 0xb3435f84b51132 0x5be21e8a2708d2 0x5f6245811b1449 0x15142e184fb1715)) (q (w 0x226421e807d0303 0x44c2df407d9162 0x3460688146832b 0xe6c1cc82ab0d21) (w 0x6041df41c9877e 0xa7a0c0c8991162 0x4bc03e41e18586 0xa6414d83bc80fb))) (q (q (w 0xe6c1a08b3c83c7 0x12ca0f4c3c31212 0x5ec44842078472 0x22c40f48909077e) (w 0xc2422a41e99132 0xe4c5504209860a 0x110c1cc83be842f 0x2bec30f87fa845b)) (q (w 0x22435e422f886a 0x8d6136880e8467 0xa40f880fb026a 0xe42378561014e) (w 0x7cc40c80890e0e 0xf2c20e856f04de 0xba211cc017025e 0x25434a82458bee)))) (q (q (q (w 0x2c3c2bd424b8112 0x17dc3fb87f500de 0x34444c880b0df2 0x15841c981f1077e) (w 0x8e4117824b14de 0x10741e58017025e 0x15ec0be840e81a3 0x1df422581810df2)) (q (w 0x218400b812f0d7a 0x2052068c0d110ba 0x1f3c22584bf0302 0x4bc366866d0ede) (w 0x1f743ed841d002e 0x34606887e10faa 0x136c1c2800b0165 0x107411b848503aa))) (q (q (w 0x3fa0eac5f30796 0x4bc0ea80a10382 0x2862f9841d0ade 0x75606881c1802e) (w 0x23ca117c65116f5 0x1fb407fc1b701fe 0x75442e81f3002e 0x7043ea423981a2)) (q (w 0x15bc08380d10472 0x20fc0f987d0820f 0x1ed20e0c011020e 0x20dc0e087e9048a) (w 0x254a0e0c011020e 0x1f4441f81c103e6 0x20dc1268011020e 0x852083c011020e)))))) (q (q (q (q (q (w 0xa1c11241c184ca 0x201a10aca930b66 0x994104806b082a 0x1ae2cb856f145e) (w 0x15bc20a839d0761 0x8962b781c08413 0x7d211cc04512e9 0xa7a0fac599073a)) (q (w 0x7c2122c3b10e0e 0x99e1db824b8ac2 0x132c29c84e50209 0x9ae04e82e8820b) (w 0x9b61c985490d85 0x9c63fa80330f59 0xd3427681630a79 0x201c19783b284eb))) (q (q (w 0x9de2cb856f1156 0x264a13cc61508d9 0x9d6285859304ea 0x41213dc4511361) (w 0x7d427582db0a1e 0x2d40db826b0776 0x115c0a781490ade 0x2a4c03b40b5844a)) (q (w 0x1dc11980b480ef 0x85205ac4330ade 0x98c485819106a2 0x5240db82e90256) (w 0x109c20a82db0a1e 0x414549838c820b 0x158404982c8820b 0xf2c4b6808b08de)))) (q (q (q (w 0xa8c0e94093883a 0x9dc04a84848257 0x15bc2cb81ff0796 0x6a45494191883a) (w 0x7d607e823683a7 0xbfa0ffc0f90e8d 0xefa10ac3cf0082 0xf3c19842258726)) (q (w 0x28c42ac88d90772 0x2140788173019e 0x8ce11f842b0ade 0x1d7a0b9c1731461) (w 0x1da211bc7ef0466 0x5ca13bc5df0466 0x5ec28041738856 0x9f62a288910b86))) (q (q (w 0x1e22141c3931451 0x21f2143c76901ba 0x1ac0ff429780d6 0x117414b837505d2) (w 0xa440c68a9283ff 0xfc07c80650526 0x35c1744297836a 0x1d8c06e87828533)) (q (w 0x176c07682788537 0x22434a42798fc2 0x1a52152c7e7153a 0xeca154c7e70cda) (w 0xb3c0e442ab853e 0xace2fa82988393 0x5c22e84330edd 0x144131828a856f))))) (q (q (q (q (w 0xaec1e786848587 0x1a3c14183be858f 0xa0c044868e8507 0xa0e1af82c70ade) (w 0x9f400a82e10779 0xac40868075008e 0x1b7c1cd806716d2 0xfc07c81b5052e)) (q (w 0x21b43a086490d22 0x10cc07f88650fb6 0x2264004845d0b42 0xdc41b0835f1162) (w 0x1f401987fa802b 0xfd400a80338fea 0x5c2bd86f90df6 0x3fc1198762802b))) (q (q (w 0x5c2bd86f90066 0x11a423287a7002a 0x15ec40e87031202 0xce03e8278802b) (w 0xcc03ac76b0165 0xfbc00a81f3002e 0xefa019c81508ca 0x42444b889904da)) (q (w 0x15ec39a86fb0df2 0x21943ed892f0396 0xfbc019856f0022 0x7cc234846506de) (w 0x265a00acba9002a 0xacc03e8b6904e2 0x15ec37c85a10a32 0xce00a80dd002e)))) (q (q (q (w 0xa6413b812f0301 0x7243a940ff81ba 0x1a54007836f0856 0x1fc43fa8751010a) (w 0x374019823701fe 0x225c00a80090ade 0x15ec37c88990df6 0xacc3b88009802e)) (q (w 0x4d2019c015002e 0xfc0da812f0386 0x13bc15b872b0f12 0x22c4382862301ae) (w 0x2400b857b0df2 0x5406080bf01ce 0x2e43b8829b175e 0x15ec3818901002a))) (q (q (w 0x1d2205fc0330012 0xcc05f87710466 0x2443b740098012 0x38c07481f30e92) (w 0x5a004c0150012 0x2600480158c56 0x17d413582250489 0x19b434c40338ade)) (q (w 0x9441c840bf905a 0x20cc1df89f31122 0x226439c80f90632 0x177c41040ff9162) (w 0x3fc336807d03fe 0x5c01980bf06ea 0x11a437c88990012 0x1c0c480846507de))))))))) (q (q (q (q (q (q (q (q (w 0xfbc00482a90af6 0x15ec381890108ca 0x11a423283ef0506 0x1be438188991202) (w 0xce00480170af6 0x7cc3e7876b0d1d 0x2fe00b80090066 0x3fe33681f30d99)) (q (w 0xf3c07f82171229 0xce44a8033017e 0x35c18c807d1065 0x3406e8774817f) (w 0x35c54e8089010a 0x436071877681ff 0xa942bd80bf0df1 0xcc06b80ff021a))) (q (q (w 0x292004c0170012 0x1dc2019c76f0116 0x10fc21a878b145e 0xae205fc1f30012) (w 0x2fc3b780330396 0x5c0048435087e 0x1fca004c0090f16 0x18540f84033884e)) (q (w 0x11415d8a3e817f 0x20ca07fc17d079e 0x3fc3f3410d897e 0x1fd425c84bf0fde) (w 0x4ec0d181008387 0x2a7404880a5025a 0x1f9a048c08b008a 0x21f2052c7ef097a)))) (q (q (q (w 0x6dc052410d821a 0x7fe09780b30a6e 0x2dbc33682090065 0x5e411c85bf0d2a) (w 0x4bc0ff83cf008a 0x127a019c0170012 0x1394245817d053e 0x5c2b7803303ff)) (q (w 0x82600582a28067 0x40210bc1f31631 0x2243368a9d0856 0x117410b815d0166) (w 0x4bc019826f0012 0x7fc00b8075002e 0x260a019c0170ade 0x11403ac3e104be))) (q (q (w 0x5763c7812f0386 0x70e3fa84b90fdd 0xcc004815d002d 0x1174048807a82bb) (w 0xcc004878f002e 0xb5a004c15d04de 0x51c504835501fe 0x1ee4004c0170012)) (q (w 0x1be045806e8067 0x1fb450181050169 0x784237407b8012 0x78409540918796) (w 0x2461e580910112 0xc1a05ac5dd0321 0x22c049846f0582 0x218451c806a8127))))) (q (q (q (q (w 0x2401987ed00f6 0x1ac2e080d080d7 0x1fb42bc807b0866 0xf0a035c0330012) (w 0x2ec3ea407b8392 0x24035803303e6 0x28405a81d480d7 0x5c03580090af2)) (q (w 0x1ac1e580928143 0x28403780170142 0x5f435e406b80d6 0x2603580090066) (w 0x26004809100d5 0xce2f685f50fed 0x1ae25d82ad1731 0xc6c0d188cf0269))) (q (q (w 0xfc077804d022e 0x12bc0a6815080df 0x155c2ce859f16fe 0x17a428287090ba2) (w 0x282400b409184ca 0x28647f80168127 0x2d642f85f910f5 0x1d2a05dc0eb08d1)) (q (w 0x22cc5a740d18806 0xb5a075c5a115f2 0x12c425980ff8a0e 0x4ae4e885a8820b) (w 0x1f4a0a6c1871521 0x5a0aec7d10022 0x61e07e85f705d2 0x1a3a0c8c135002d)))) (q (q (q (w 0x1f3a0d1c12f0e3e 0x1faa0e4c7310082 0x246c0f241d58002 0x7860e8820b043e) (w 0x79c34981170f69 0x7fe244856b0396 0x1ed210bc2190025 0x25c34980250b7e)) (q (w 0x172c5c387b4812f 0x161c2a88555061e 0x1a4a112c8430b0a 0x210c066809f032a) (w 0x208a0cac7b5044a 0x86c420891d0616 0x6540ff87d10026 0xb2112c779106a))) (q (q (w 0x4c40df402d8aca 0x98c2df816f0516 0x1cec029802101c2 0x1a42029c285019e) (w 0x55c1df839b0732 0x228435f84d91132 0x55e1b7858b0f7e 0x7c42af82070951)) (q (w 0x14c140822b0262 0xdbc3ac815707de 0xf6404e809f02ea 0x20042c28581117a) (w 0x146404b85791076 0x17043c58779106a 0x1fa4349800f032a 0x1f44112802d1082)))))) (q (q (q (q (q (w 0x23fc3da402d83fe 0x155400f80a314d6 0x14642e0802d0aa2 0x3ac41a402d832a) (w 0x29043f487790436 0x9341eb84731082 0x7fc3e8802d106e 0x4c3bc402d832a)) (q (w 0x1f445da87e90436 0x654310884103fe 0xb441e8a95106e 0x25e2fd8a7a80a7) (w 0x1fa4051c21b0025 0x1de40ba8759012e 0x2a5441b8053013a 0xb441e86211082))) (q (q (w 0xb60ff87d1032a 0x2ca029c01d0991 0x25e09781390072 0x3ae0088009106d) (w 0x5720abc5690b01 0x288a0b7c7d30012 0xfbc2d541958bc2 0x6fe15384930766)) (q (w 0xe9a0ffc5fb1445 0x1ac14442079532 0xeca035c36f07fa 0x2cc3404225883e) (w 0x8961e582248467 0x8de2a2854308e1 0x1a6a11cc089076d 0x45c34d42459786)))) (q (q (q (w 0x5c0f987d3048a 0x151c2a589ee848b 0x256a0eec61d03ba 0x1e243c589f90a8a) (w 0xff4441424d8806 0x16b4421426b8022 0xa4046426d9102 0x69e0d3822a811b)) (q (w 0x9c621d8361144d 0x2a099c1330425 0xa2a109c429082e 0x1a613180690266) (w 0x1a2099c3e7016d 0x33a034c0cf02d6 0x2082064c0c90402 0x5c0f987e1022e))) (q (q (w 0x26d43a3420184da 0x2b3c2328b7506be 0x2c9c48084d308c2 0x2c2c2bd86fb0e06) (w 0x6c010811b10d6 0x20cc21f81091042 0x8ac04f88a88037 0x43c078860100d2)) (q (w 0xfbc2018769010a 0x220c2bc83cf0036 0x2bca00dc8610012 0x2084012813f049a) (w 0x218400488830036 0x6e3c484330fc2 0x2084012c025027d 0x210c00d83cb01fa))))) (q (q (q (q (w 0x8043fd885304da 0x6dc09b401b8f8e 0x4fe15e823880d3 0x1322100c0850449) (w 0xafc0fd82ff0702 0x29c00e829e83f7 0x2d7200ec0f30402 0x2be43b742258bce)) (q (w 0xc2421180548473 0x22c411c87d280ab 0x162c26985a50e1e 0x2c5c07988a28473) (w 0x1f5c1eb87ab0472 0x249c23987c9066e 0x238c3f04239875a 0x1f6a11cc3d70472))) (q (q (w 0x5a11cc239152a 0x9b6053824d8072 0x1b3213bc23710b1 0x3ec10742398472) (w 0x9e64bf87d0841f 0x57213ec18f02a1 0x9f20aec7df0b5a 0x7f42a0853f02e2)) (q (w 0x12ec4ed87d682e3 0x5c2fe833a84fb 0x186c558428185b2 0xa4c148820b04a2) (w 0x35c46d42838b16 0xff400f84fb0506 0x15a43eb87d1055a 0x11042c085510ace)))) (q (q (q (w 0x1f542fd81b70ede 0x14a141c15d0502 0x46c25084a5065e 0x1f5421e87d280a7) (w 0x1f5a144c7dd0502 0xff4035846104b6 0x96e1b7815d0b16 0x22c451b82030fad)) (q (w 0x80e36086bf113a 0x1f6c144825b0d8d 0x1f7414087d50506 0x1ac0ab87d084b7) (w 0x276c3eb82810faa 0x55e296815d0bca 0x1f540ab884b0fa5 0x1f7412d87e10502))) (q (q (w 0x80c23341578f56 0x1d3c398840306ea 0x162c06b80f101f2 0x162c101425b82ba) (w 0x3843b7420382ba 0x8ca140c37508ce 0x1b40ed87d10112 0x80c14081c9014e)) (q (w 0x1f6c3e9843d04b6 0x7263e783d903fe 0x5740e483fd0d8d 0x55c3e78bbd0faa) (w 0x288c3e741c98fba 0x7243f085e502ae 0x267c23041578fba 0x8ea0edc3fd0393))))))) (q (q (q (q (q (q (w 0x9f4296420381e2 0x2a9211dc7d9005e 0x94a0d3ca79034e 0x222a0d4c1a91526) (w 0x139c53b425395a2 0x1f4c00087d084b7 0x11343d5427d8796 0xb5c1fc428195da)) (q (w 0x7ee0fd8a568507 0x332101c5e90405 0x258c103428982c2 0xa5e1638016840f) (w 0x5a0d4c5f50351 0xec15140438086 0x5740b787dc8077 0xf419f42998b42))) (q (q (w 0xa8e0448af48537 0x264a152c03f002d 0x165c2e98a87031e 0x27d2154c56f0bb6) (w 0x145a159c897113a 0x20402a42b7831e 0x58c0af405581e6 0x6ac5e9415f83fa)) (q (w 0x58e1a2812f04c6 0x45c0978019134d 0xae607489ca8033 0x2b2a163c2b70961) (w 0x15d4091825702ee 0x95e0e5848b0466 0xa7a0c4c5750311 0x8ca164c4a5144a)))) (q (q (q (w 0x122c2ba82c90246 0x37c3be412384ae 0x18544c142578e7e 0x9f613e87dc8593) (w 0x1f443ee80010fa5 0x20fc008884e8597 0xb862f18a1c85b7 0x240a0a3c147002d)) (q (w 0x17a0bdc88b02f6 0x3bc142405f8296 0x7d62ff81f48297 0x9f2142c5db16ed) (w 0x17d419c427d8472 0x1de2fa807685cb 0x5c213ac5db04e9 0x130c117417182be))) (q (q (w 0x9c61678270845f 0x2f2173c1e30735 0x36402540bd8292 0x1ee0f1807a8097) (w 0x19c030818300b9 0x60e0d187ce81b3 0x4bc58c871f0d19 0x1141d482808347)) (q (w 0x440a287de83c7 0x60c25e81a28503 0x2bb20c1c1f3076a 0x295c38f802912f2) (w 0xf540228097025e 0x5c0c181f30347 0x78c04b42e98002 0x48c3b782810fc2))))) (q (q (q (q (w 0x60c0f983d505d2 0x2c0a0c1c001002e 0xf8a0f1c44b154e 0x25c28c84bd16de) (w 0x1a52140c1c30fde 0x414080970236 0x25a0c1c183002e 0xcd41b182a1004a)) (q (w 0x5c07e804507aa 0x5440b48096804b 0x5c40fe837f017a 0x17fc0db82910526) (w 0x5c07e80250f1e 0x7ea05ec231004b 0x2f40fa804507aa 0xe8400b8183004a))) (q (q (w 0x9ea012c0010022 0x116a05ec5e70b3a 0x5c647f8b8f0aa2 0x155c4e7817f0961) (w 0x20c425f887a82ff 0x1ddc25f87828307 0x2e005823283f7 0x15d422281190625)) (q (w 0x943f542318916 0x28c213dc7f70fd2 0x10fc23b4281935e 0x8ba174c37501c2) (w 0x17e416341f983f2 0x161c0978b870bc6 0x23fc19082d507a6 0x8be3e285550aa2)))) (q (q (q (w 0x1602163c3c90b09 0x8bc16342d5845e 0x12ec1da8868858f 0xb1c420800305d7) (w 0x117405a87c510e6 0x2984418885105aa 0x3ec30b40b5845e 0xb1e2fd8580845f)) (q (w 0x41216ac2590f0d 0xb5a082c12f06da 0x23fc409835506da 0x157c0e784a90b0a) (w 0x20c2176c12f0aaa 0x21a41f084bb008a 0x2edc5c3821104be 0x21ec018812f05da))) (q (q (w 0x6dc2a881048063 0xc4082c2c7176a 0x2d4012887e8063 0x97e0b187de8423) (w 0x1f14097829b04c1 0x21fc0008b130306 0x20c15081708307 0x7cc3b387df0e3e)) (q (w 0x1f409786bf1266 0x1f14108885f10fe 0x26ac12f41719106 0x1f1408787670f0e) (w 0xe540c181710ff2 0x84442f8883087a 0x6dc5428696821f 0x43c30187c50c02)))))) (q (q (q (q (q (w 0x10343c3410f8422 0x44c34b41718ece 0x1f1408780cd012e 0x20c1398766821f) (w 0x60e108885f00da 0x163e288730009 0x20c425d89db10d1 0xc4087425f9446)) (q (w 0x20c2139c7c504c3 0xa6e00287c505d6 0x155449b85cb170d 0x181414d899507b2) (w 0x1464108885f04e6 0x43c3e2800504be 0xe54077817084bf 0x1a5a0b8c21110be))) (q (q (w 0x29141c58685004e 0x7a4476402787b2 0x3c010806706be 0x217c503843d1036) (w 0xfc0dc813d0422 0x1f1443d80271062 0x9e12f8697021e 0x1d9c11383d91145)) (q (w 0x49c3c383ff023a 0x1fe421e80270d2e 0x217c1ca85fb140e 0x21ec08787c50422) (w 0xcec3e2402784be 0xb7c23141e9821e 0x23d444c86c11442 0x2882139c43d0d3e)))) (q (q (q (w 0xe9416e82e311f2 0x9ce21e839504e6 0x43c0138a2303d1 0x21ec003810e804f) (w 0x4743c341e984be 0x3c407787f9044e 0x20c413983ff0ece 0x163a08ec21110be)) (q (w 0x194c00980d500b2 0x11a41b3878705aa 0xfc41fd863f0d7e 0x223409386b51132) (w 0x7fc3fc81710e8a 0x220c21e8005023a 0x97c43d802703d2 0x217c1ca881b10e6))) (q (q (w 0x1e1a002c10f0422 0x84442f800501ba 0x21cc01880028027 0xf02001c7c5021e) (w 0x6d409d8003029a 0x3843a2803f0f8a 0x217c3e280d70f0e 0x38c3c340038422)) (q (w 0x84442f80030ff2 0xe00280130ece 0x21a424580530461 0x1643d88310976) (w 0x1f140018261005d 0x1d543e2401390e6 0xd140f585be804f 0x5742c08605004e))))) (q (q (q (q (w 0x43c00189270f8a 0x251a013c2110026 0x9c17983450b96 0x142c086050b0a) (w 0x249c1d08873005e 0x43c3e2800302ba 0x1a5a002c2110026 0x1fe40c180279502)) (q (w 0x145eb88830026 0xc49387c502ba 0x158453a4003821e 0x9c3e240058546) (w 0x2142009c5770116 0x4c013c8410006 0xc609780748027 0x100c336891b0555))) (q (q (w 0xa643ef87d107de 0x14e04280a6807f 0x1b6a02cc2c10765 0x62a03ac585025e) (w 0x22e12c80e30882 0x356182830d085d 0x4bc30285cb14a1 0x1d62c2858700ea)) (q (w 0x1f242c5808b0edd 0x5741fe857902ae 0x8e43ea87d1021f 0x1f840ca8074823b) (w 0x15e40ab85a1023a 0x25fc3d5823902ba 0x8e408787d480eb 0x290425d87d6821f)))) (q (q (q (w 0x1eac3e987d9005e 0x43c3f081b30fb6 0x34203ac0750f9e 0x9e2068c0e9043e) (w 0xf4408e407580ea 0x17840ac410f80ea 0x1f843d5823b005e 0xf443e987d1021e)) (q (w 0xbe3e780750fb2 0xba087c1130f5d 0xe42017c07507b2 0x22c43e9843d151a) (w 0x4bc2bd86f91132 0xbc3ee87e10f56 0x1d40b787de80eb 0x2aa03ac02f0fba))) (q (q (w 0x18fc44b889d02aa 0x2c5c393872104a6 0x3cc57c82590e9e 0x112c39887c901ae) (w 0x1f5c11786bb014e 0xe40be80890ede 0xb2c3ef86cd001e 0x1f5413e87d302de)) (q (w 0x1f843e587d900ea 0x1d63d5802f0fba 0x78c04588c1007d 0x12f40d182590faa) (w 0x1f5c58c858b0f92 0x46c3b787df0062 0x1b343e9816f0072 0x25c01787dd0fc2)))))))) (q (q (q (q (q (q (w 0x25a01fc7ab00ea 0x1f7a03ac0cd022a 0x6b4398816f0f2a 0x2a409a87db0326) (w 0xfc03a87d7025e 0x1b32017c02f0fba 0xbe3e7802f0072 0xbe01781130d99)) (q (w 0x1e742898bad0bad 0x156c2af81cf02a2 0xfc0178615170e 0x43c366402f825e) (w 0x4bc01f802f019a 0x5444e786d0805f 0xfe2cb86088073 0x5a017c02f0f55))) (q (q (w 0x96443a40a98372 0x33624581888157 0x1202cc41b00b1 0x162bb809f0136) (w 0xf7a087c3fd074d 0x15140c5411587fa 0xba08ec43d024e 0x114018413582c6)) (q (w 0x210a0a6c82d0f82 0x1d620aac853004a 0x5a0abc75b004a 0x98a0acc14d03ea) (w 0x4bc148806902d2 0x1ce2034c1b7056a 0x102c31f820f00b6 0x222c45a872707de)))) (q (q (q (w 0x54c3bb88330896 0x1ff4128826304ca 0x239c0c388311056 0x3dc3ab845d0742) (w 0x54e2ff8a8b0416 0x3f40a9896b0f65 0x5640a685ff104a 0x208c0128824829b)) (q (w 0x256a0a6c159029a 0x24fc4044153872a 0x48e091802e82b3 0x9a075c0eb1089) (w 0x46c00b415d8b5a 0x2d605a885e8237 0x159c00b82d10769 0x203414485be82c7))) (q (q (w 0x12c41b6835505e6 0xada0b4c12f11fe 0x5a41aa85870b96 0x154452888ff0962) (w 0xc820b4c12f132a 0x172c0b7c1f10abe 0x5ba0b8c581025e 0x8451d416f825e)) (q (w 0xc409d80b3046a 0xd7404b809d013e 0x5c40c782b71742 0x8840b78585025e) (w 0x18411a417182d2 0xa84018813b0042 0x4bc04b809d013e 0xb5c1ab834b02de))))) (q (q (q (q (w 0x860b482210b0a 0x19641508113012d 0x12c45d685570042 0x4bc0b48171128e) (w 0x134c25d82768043 0x8601080168063 0x134c44b889d0f31 0xb41ca83f680c3)) (q (w 0x188405a88450b5a 0x1e010800710c2 0x1ee400381050fd9 0x267435640078042) (w 0x1c54a8020812f 0xe5421e81d8800f 0x2d64b889dc813b 0xbd2082c397002d))) (q (q (w 0x1c8416688f5143e 0xbc1ca8bdd0d66 0x113c3f584fb0a62 0xb41fe83d9126e) (w 0x17b43fc80070b5a 0x5a601081050bf6 0x2f740bd81f90b4d 0x253445887191116)) (q (w 0x21644ea84df0d3e 0x10f404e839506c2 0x1fac04ec3fd0b16 0x16b401681690fce) (w 0x14640b187ef0ff2 0x4142fd85ed000e 0x6405941698042 0x28c3bd4019805e)))) (q (q (q (w 0x660b480070032 0x1eda059c5ad0059 0x4142f688510032 0x17b40ae40198042) (w 0x2ca0aec021020a 0x14640b187bb013a 0x57400c80070042 0x26fc1fe80b282df)) (q (w 0x57410d807d0e1e 0x5bc003801902d2 0x5740b480a30eee 0x22c3bb407d800e) (w 0x1c0b488bb07fa 0x15ac2c2815d0b16 0x1c203ec07d005e 0x16b40168395013a))) (q (q (w 0x640b4851902c6 0x1f4010815d000e 0x1a6a038c9950033 0x169c38788b117ba) (w 0x5a42c5821b07fa 0xb427d856b005e 0x1c2a8801f0ad2 0x15a42f6802700e2)) (q (w 0x1f6010810500e2 0x9c16680a30de9 0x17b4016807d05fa 0x15f42b4801902d2) (w 0x7c298856b005e 0x8400380710aa2 0x14dc4104019820a 0x24dc29987c7025e)))))) (q (q (q (q (q (w 0x4142f08019000e 0xa743c4401f8042 0xe544ea88f50d82 0xb4429883304d6) (w 0x21ac00385ad07b2 0x178400c87fb02c6 0x41400f80210bf6 0x444568002800f)) (q (w 0xfcc2c681c88033 0x864f08158803f 0x134c20482370281 0xab4159402d8976) (w 0x6fc030407189a6 0x1f644e84d30566 0x22e3f480110fd5 0x23a059c19f15a5))) (q (q (w 0x59c090408f8856 0x153c2ac83b6820b 0x40e2a781028243 0x4be14881d3051d) (w 0x162041c083005d 0xba02cc3cb0112 0x79c01741118222 0x5660f2802e8283)) (q (w 0xba043c087005d 0x15c4017415d8ad6 0x5a62bb802e82c7 0xba0b7c575005d) (w 0x72c0174117822e 0x5f60e8824e82e3 0xba0c1c1d10491 0x4640174189839a)))) (q (q (q (w 0x4a60e881288233 0xba0c5c243005d 0x27ec017418f93ca 0x68e4d3802e832b) (w 0xba0d9ca97005d 0x184c01741b994ea 0x726592802e837f 0xba0e5c27f005d)) (q (w 0x249401741cd8ed6 0x7665d9802e83a7 0xba02bc057005d 0xc6c01741e58482) (w 0x41e0e8810683cf 0xba0f4c345005d 0x784017406f80de 0x3260e880c883c3))) (q (q (w 0xba0e8c2e1005d 0x2f5401740138026 0x7d6337802e83d7 0xba002c005005d) (w 0x4d400b402f819a 0x1e7c0158020819b 0x22742c584d30c6a 0x1bb437c88b10df6)) (q (w 0x1e410340218e02 0x2a2c0ab820b0812 0x8442685ff01ee 0x21242bd86fb09ba) (w 0x61c0138835100a 0x532010c15501fa 0x8601084bd0972 0x211c00b80af0d35))))) (q (q (q (w 0x5f2010c0cd0042 0x19ac24d82b505f2 0x61c06680210bd6 0x13d2010c01701fa) (w 0x224136402b8102 0x9bc4aa80210796 0x213a010c69b108a 0x1752010c021000e)) (q (w 0x7a201fc5d7007e 0xf2c00e408983ca 0xf941938792803b 0xe0088002815f) (w 0x1d92066c2231591 0xa9405340f782ae 0xb8c16f88e0826b 0xff40008395068e))) (q (w 0x228c397414d8006 0x4d409380e10dc6 0x1d7a09ac43f01e2 0x54a0abc74d076a) (w 0xa9c00307fa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,8322211925),(2,117107183362100),(3,249),(4,139102516093015),(5,14631420108),(6,10470064156),(8,16979255381),(9,16912449588),(10,1876041),(11,168),(12,1531277205459083284),(13,139649050722388),(14,123709353599124),(15,4612122919274396909628),(16,12952797270),(18,123703179010133),(19,16913170556),(21,7231862353554427674757),(22,309519165702374335941498544157),(23,132506520494132),(24,37783101282031965672456265),(25,1157564208629350464),(27,65289853509024612403519621),(28,9408938480159857950892),(29,14161617033),(31,631424382291869182459486142654),(33,13490069641),(37,386578382959305066761281567924922548912145),(41,972894628239089800),(42,123708816728197),(43,125906699231284),(44,123709353992325),(45,47522051017484428944849675546907615249),(47,869289845570257029),(48,126035128889807458127020068),(52,1153054008711389344),(53,37783101282034715055530057),(55,761194658420269108),(56,1032479775865302696978226421820),(57,279807698175895012607363776544),(58,17114636457),(59,9335151512112028197038),(61,7221384604042931439805398319177732),(62,8458299659200478544801664596746300),(63,16040657095),(65,10537312308),(67,10000310324),(68,1148510824249327668),(69,139102449565760),(70,990910679572848773),(71,9335025395928023670917),(72,17114734785),(73,1876166),(75,1544803399852851260),(76,38388006850641155940950047),(78,314474553042875136391544217673),(80,1851590),(81,4686035998006323879967),(82,8412616123098266935360),(84,16174686353),(85,38388007003775639040303135),(86,2150128559605231334346751075393563),(87,9150589484786903531640),(88,900782054391332945),(89,792320012706673068033370742801),(90,77380550699847784177467557),(93,12986944728737795022865),(94,140203907621083),(95,140199679328422),(100,5111711971772292256281481385705525),(102,14020088513048594522141),(104,37783101282034713646080029),(105,77380587593334829736239280),(106,1135030266232471759),(108,7674773364157073948808),(117,139103254290528),(118,9445881522747256512685),(123,1117016416874364956),(127,132507191804103),(129,1130524467044843668),(130,1031432078687051909),(131,1144053400016183349),(133,9335169515514951745656),(134,9372026963314640625769),(135,12544348973407935283220),(136,95119098552372),(138,4686035998007800537120),(139,92919806599220),(140,125905424130100),(141,15369281669),(142,4685909894469454905376),(143,111225344855152483302383633),(144,1130522268021588116),(145,1876020),(146,136352931848312),(147,3579091739247999860768),(148,1026915284114505781),(149,7707949547534310950463459444883516),(151,9445872508949119877280),(153,14832582811),(154,4381478366699724061378477703184415),(159,9002984002601856082053),(160,1098976176620339252),(161,1153061707239112827),(162,4686035992510108016671),(163,1949925),(165,990895282651799685),(166,36573585135079031621361684),(168,12483674284),(169,436896998315253789),(170,1144038014638342265),(171,109961632579612),(172,1098981675118002228),(173,1441928),(174,16712114228),(175,12819341489),(177,16980549684),(178,38387859393790403114426397),(180,16443416628),(183,16443547700),(184,1466420),(185,5132068672287477158941551637012628),(186,4686035998005518393373),(187,73752924623208216073109653),(188,132505044328614),(189,1720444885033271343),(190,9298010295745312423989),(191,1148555909662122156),(192,1860077914092716119),(193,7084401006900166230069),(194,38085258972469627871150124),(196,12550823988),(197,139100905906228),(199,134153036398644),(200,96768164659336),(202,103915527053364),(205,1008916279035986016),(209,136900204724276),(211,1153027618217631889),(212,1139543212245393585),(217,1153061709319479348),(220,9002983983357046595636),(222,14056855885013754445856),(223,959364588843016244),(224,1148557009576927425),(225,8855464081656862548032),(226,140203773198535),(227,17114218671),(228,564567155770944674382266662964),(229,972865490174124084),(230,117109330845748),(232,1148554809278398516),(233,37783396429939893804277812),(234,864757655888633920),(236,16979828788),(237,37783433305411993446514748),(238,37782326446705681499455508),(239,3579082729299630366751),(240,73751042600378757529706548),(241,4686035992510107992095),(242,9408699758039968940084),(243,95668518756404),(244,12752068660),(245,103365099954228),(246,348491185511900002340614545331755707514912),(250,14295531572),(251,3468402264857574285341),(253,1080973869852729374),(256,123709353918621),(257,1148550409084076189),(260,119860929085644),(262,9150666049822886010953),(265,995412629462950021),(266,959381083329691793),(267,4685909879623765975069),(270,1144019866925080629),(274,1148550411231822000),(276,1144046261915467942),(277,106115557081245),(278,188025011920983),(281,132),(286,1144046262117007529),(290,8120877121),(291,8302007723402242588808),(293,14161526950),(294,1122437),(299,1008885487811174433),(301,1099010815599157444),(305,12953575596),(307,73752444949306707704856724),(312,436896997912944672),(314,1148557009375322301),(317,1117016416874659904),(320,9335178530960543432861),(321,1148550411500241096),(322,9408979022454189424813),(323,1144000075715584033),(330,1148557009039925461),(331,125908377272521),(335,1613956),(336,1630340),(338,1187977),(340,9408979020803647176917),(341,990910679572709508),(343,1153061708514443436),(348,4612235510914549817373),(353,58337607564899078355689613),(354,1026937276964864197),(356,140200283308198),(361,7121298999746992775313),(363,13826064583),(365,139104865648760),(370,1139543212245393596),(371,14648255077280830267396),(372,36574175475930884292730897),(384,2535581005434108737882547497992209),(405,4868332964281059952614886513688712),(417,9150125550796318367829),(420,9445602257236141539471),(471,12986944724889504325663),(474,15369568425),(508,140203907653830),(519,8855464099249048592480),(520,604182749218571719067553030340),(556,1117003217701371920),(566,140204713058494),(574,140200484634790),(593,129757741613220),(595,139104395731101),(596,15973376166),(598,1085493419378811013),(614,4464621016580968988740),(615,29319661241973536102719517),(628,9003096601389706879145),(635,1135039063399170220),(636,111225787599526599590420497),(689,9408956494009484279928),(703,14020088505352482988085),(778,17114325164),(795,7084252354570109820981),(796,3547421),(799,3547423),(800,77380661434362020107092159),(803,1116958684795887703),(805,1783483730447679532),(812,1148555359906676908),(814,167),(816,15973466278),(822,120960574890117),(827,3547457),(828,1013427027099844741),(841,14228160596),(842,12885983296),(845,1081430),(849,96718234826099057001496593),(859,972894628238917765),(862,15033466976),(873,3449189),(885,4464621031974131597329),(886,3481969),(900,140203907358897),(910,1860056471401324606),(933,309519165702428384634585186336),(954,1081374),(965,17046446175),(966,36574175444400188403482655),(967,1080989268317249641),(969,1117012568181407864),(971,9371490982180479008800),(974,9408857399971791863974),(991,106390158108042179981795401),(1023,9445818464106740195533),(1030,1144046262788145329),(1031,8855301951524280041616),(1036,16644079736),(1038,4464621025928227135520),(1080,123160269398222),(1090,5132068674704774976970396268994613),(1093,1720444885033271358),(1094,188022797295701),(1100,3383639),(1102,3416445),(1103,206716307120201),(1107,8117549265122437005452),(1112,3383679),(1113,3137917),(1114,38388006873161902319960095),(1118,119305065365576),(1143,240188780329896536974230421536),(1145,139104395731104),(1146,3416405),(1150,37782510954696409709248544),(1152,3514721),(1153,1720444885033402462),(1154,3449173),(1156,14094852773213029253207),(1163,1148557008301629628),(1165,81919253839900),(1174,139104663568468),(1183,1711436585125765173),(1195,88521222914112),(1199,111225344855152482161532945),(1210,1085473624411127944),(1212,8892344072204908527752),(1214,14020097521897922011165),(1219,972865490979455109),(1222,277332120402534598015944507438),(1232,37783433305410893599178784),(1240,1153061709118578910),(1254,1153054011731607725),(1257,9445881516150522241214),(1260,314474552120375782775898505247),(1273,13423140936),(1275,12886270016),(1279,1711436584052219964),(1285,79171347292193),(1298,1031448573777313925),(1309,7674566190327676371077),(1310,12986944728738600427593),(1316,140203907653798),(1319,15369552038),(1320,16443228326),(1323,118760745795716),(1330,38388006841633956014825492),(1337,15973785775),(1340,1153027619291398301),(1345,972888031169323141),(1353,139101174472878),(1357,8154032906459895627836),(1364,140200686010534),(1369,77078319244938626976841900),(1373,36573843403010710727557149),(1379,38388006873161902521286687),(1383,12986944728737324982289),(1388,4464580493531446640672),(1389,4686035992509906690079),(1404,14093884498192089227295),(1407,1153061709118423103),(1410,125355601207437),(1413,9371972920119112179817),(1414,1026930674324283422),(1416,8412670170691841892436),(1418,8855464092651978825812),(1435,1080994217999442092),(1445,111225344864159680946511889),(1446,14020097521898996146236),(1463,1613989),(1464,631425591586668714559125586110),(1465,140203907399846),(1471,16175087791),(1473,1153027620096835759),(1494,14966915271),(1517,1153045212618539184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2710530 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x54c1ed813502ad 0x10fc1fe814d00da 0xe840128003072a 0x1b600084bd05b2) (w 0xb64036819b0f71 0x1b600084bd004a 0xed4440809d10cd 0x146400182d90122)) (q (w 0x219c03a823c8123 0xb64048887900d6 0x1ae21f87c30006 0x3f42ff80690f85) (w 0x21e425d834280d3 0x21bc00a886700d2 0x213c036806b10ba 0x1a62fa812e802b))) (q (q (w 0x362010c0210fd5 0x229c1868309071e 0x1ae0778081009a 0x822036c0b115b1) (w 0x127c17d83290696 0x15741e782bb0ae6 0xee14b803b073a 0xf3c01d813f0465)) (q (w 0x7cc3f5403b8ae6 0x24608c801680eb 0x5a04ec39d0411 0x6dc00b405780ae) (w 0xf601e80168163 0x242208cc1b5002d 0x4be4588899087a 0x4d62cb85cd0c81)))) (q (q (q (w 0x2ea09fc5e713a5 0x68400b40bb86e2 0x54e08b8016829b 0x2cdc2dc415783d6) (w 0x22cc57c41878b6e 0x13a400b419b969a 0x12ca0d0c48b0ae6 0x11aa0dac4b1038a)) (q (w 0x20fa073c37501ce 0x5161e5884f028a 0x1cf20dbc37312bd 0x9143f541c581c2) (w 0x4f609e801683d7 0x1d0a088c111002d 0x4b400b41f98396 0x153c2ad8158825b))) (q (q (w 0x3362c580cc82b3 0x17c033835100b9 0xd407c81490362 0x76042801c80bb) (w 0x17e11184030b55 0x5a09cc139002d 0xd2c29f41b192ea 0xfe428282830e12)) (q (w 0x1bc3ba41ff8bd2 0x68c07b42078e92 0x73403781170eba 0x1de4012878480df) (w 0x7e440c41178ef6 0xa7c10086928347 0x1439d41cd801a 0x246c05381cd0396))))) (q (q (q (q (w 0x1cf40e5869a83f3 0x7440d181f9004a 0x7a404181e483a3 0xf2c0e841e5802e) (w 0x35c06d80df01ee 0x72a0e8c1e5000e 0x9439587790796 0x1e143bd877501ca)) (q (w 0x7940e880d70e92 0x9a409941cb800e 0x2c1443880c716e2 0x79c0ac81c901aa) (w 0x71c0448195037e 0x9bc0b881d90106 0x72c091800701ae 0x3a407187488113))) (q (q (w 0x1df406d875c818f 0x22604481cb018e 0x21c00680db0ee9 0x1de4012877a81ab) (w 0x3dc06d81168267 0x1caa07bc3cb07ae 0x1d243ba80e5006a 0x3401a872881cb)) (q (w 0x29c07280db01be 0x3607b80d501ae 0x1cf43a180250e75 0x1e1406f81a281ab) (w 0x6e411940e581ae 0x73207bc17102ba 0x4ca08bc69b004a 0xd400280d501be)))) (q (q (q (w 0x27c07b80e5022e 0x1600680b901ae 0x943bc8b110155 0x4c0448155048a) (w 0xf541e5812303b2 0x20c06b8005014e 0x51444040ab801a 0x29c1eb80ab0f0a)) (q (w 0x7640418013000a 0x1604480d7001a 0x3635e80e30ee9 0x1ee2009ca0b04ad) (w 0x21c06d80e300de 0x36002800d0026 0x1df407482070ed9 0x160028013001a))) (q (q (w 0x2ba006c111031d 0xd40154013869a 0xd607a81a68057 0x782037c4c30309) (w 0x78c00140838436 0x2ae261898c810f 0x2ca038c4bb00e1 0x45400140af81be)) (q (w 0x2e60d580168167 0x5a06ac1ad002d 0x44c00b40df835e 0x3de0d2801681cb) (w 0x5a022c045002d 0x4ec00b4113826e 0x4560fe817c802f 0x29c10980a90201)))))) (q (q (q (q (q (w 0xf3c336801712f2 0x5a053c1b1057a 0x11409c4117808a 0x7c407282628267) (w 0x3dc0a841378272 0x197455440f781be 0x28616b80a08277 0x208a0a2c4d1036d)) (q (w 0x93433c4155913e 0x1fc53941598466 0x1fe098878f149e 0x1be4098c65d0301) (w 0x5f6225889f02bb 0x8a20aec15d0af5 0x5743c7807f0916 0x1704225817d13e6))) (q (q (w 0x5643be407f8a32 0x43bc815d0f16 0x7cc03f81fb0ee2 0x64203fc5190b82) (w 0x7cc010417d81ca 0x6060a981f48043 0x616245811b1449 0x103c0c7c65d0361)) (q (w 0x5440e78136832b 0x4e405c814d0252 0x8ca094c65d002e 0x46c09c41378d6e) (w 0x1df4225815d032a 0x1974003885d0d7a 0x21c0c0883682bb 0x7c412886bd0efa)))) (q (q (q (w 0x1fb2043c65d02e2 0x217404381f302ba 0x9341194087800e 0x172043c08702bb) (w 0x9340be405d809e 0x158401c82330172 0x4ec32e85550abe 0x197428984a882fb)) (q (w 0x21840bec17d0276 0x7cc42e4181810e 0x6560c087ed000e 0x56c5b9824d0541) (w 0x68e04388610cba 0x21820d2c04502b5 0x3dc32e80870592 0x48a043c1a301be))) (q (q (w 0x1820cac855032a 0x5c40fa80830212 0x20dc37d81f302d2 0x65425c80010af6) (w 0x6043f6808710b6 0x1c42e80eb10be 0x20e088811280c3 0x6a427280d305c9)) (q (w 0x8944e6817e810f 0x3f414940d38a0a 0x59c0b6813c81d7 0x58c0c5800c81fb) (w 0x44e0ea87e8801b 0x61a0b3c0611089 0x58c0d9800d00ae 0x1b442640578b2e))))) (q (q (q (q (w 0x1de2036c00107fa 0x208c41e88350f1a 0x177402b416380da 0x3cc541823280af) (w 0x75c00c416987aa 0x22744ff810e8033 0x642087c3fd11ea 0xb4a0afc1ef02be)) (q (w 0x10c09e416d8232 0x12fc08940438232 0x7cc0bfc7e70fea 0x58430a847c8303) (w 0x19740228133002e 0x29220c0c181030f 0x3dc0ad418b93ee 0x12a40f8826902ba))) (q (q (w 0x1fba0cac5050cba 0x61c3f384bd0316 0x44e0c081f30226 0x10fc1ca80e1024d) (w 0x157c32e81b4824f 0x5a0c0c1130276 0x8cc01c803d0172 0x92c2af84a90a26)) (q (w 0x99432e813b14a2 0x502089c1130302 0x2dfc0bb81510312 0x122c017809102de) (w 0x197400680be805f 0xc0f5400d82e2 0x143c7806c8123 0x2440c3817f0246)))) (q (q (q (w 0x2c32002c1670226 0x914000839503be 0x61c08983fd005e 0x1f9a002c091000a) (w 0x48c0c387ef03a6 0x59c0898091000a 0xbe0b8813a800b 0x9ea002c113000a)) (q (w 0x140128579048a 0x6d2002c113005e 0x32036c65d0916 0x2240b1400d8226) (w 0x61c0178b150fd2 0x210441b81130246 0x642006c005001a 0x13e439d80d5054a))) (q (q (w 0x208c0aa87010dda 0x1fa430a8111030e 0xbc0f888411072 0x5c402b865d0246) (w 0x34002883d0226 0x185407b8082800b 0x5c432e81f104d2 0x2a002c113000a)) (q (w 0x14142f380bd0ffe 0x3607a832a8017 0xbe01e811b0279 0x18da01ec17d0ff1) (w 0x3743b840578436 0x56a041c0c70ea2 0x3c414540898152 0x1fb41fe87f88123))))))) (q (q (q (q (q (q (w 0x5345c140a98fd2 0x29e405c8262817b 0x128c08284f68173 0x145405040bf805e) (w 0x122c32e82290962 0x53401782328143 0xbe32e848b0452 0x1c5444c86d300f5)) (q (w 0x46400b407b8e1e 0x31e3a1865d08b2 0x1e4a07acbad0f39 0x4c435f40f78b3a) (w 0xdbc440843d08d2 0x5f4417884f10f2 0x52c40c41058fee 0x1d943a1823f0856))) (q (q (w 0x1fdc3c280dd01c2 0x416082887f05b6 0x1fdc088c0450251 0x21fc16d81050076) (w 0x44e3368818820b 0xa9407c834900c9 0x11a403b874306be 0x47435f83ef159e)) (q (w 0x37432380b10e3a 0x20bc3c284a70eca 0x4b404d801680cb 0x944034828d1526) (w 0x1fdc058803300ca 0x1fdc058884f034a 0x1940e0888080cb 0xc49681050fee)))) (q (q (q (w 0x2d32032c84f10fe 0x3c0c2886700f6 0x76c41f881910de 0xdbc427843d0b16) (w 0x2202007c879105e 0x1fdc032800f02fa 0x17c1ba81bc801f 0x3e43b287430806)) (q (w 0x10fc09b80d701e2 0xec433878509a6 0x1d0a034c84f079e 0x1b0408480e70086) (w 0xff403c810f03ba 0x10e0228069107e 0x180409380350e85 0x1e14427883f08ba))) (q (q (w 0xff4021876502fa 0x3c0228069107e 0x1942d087f710f2 0xd0451e80aa801f) (w 0x24041e1822d02f6 0x1c6444c88b1025e 0x205c201897d0e1e 0x213c440843d105e)) (q (w 0x7fc05a813c8087 0x1a62f480b10a0a 0xefc2a285050255 0x1b0435f889d1132) (w 0xa943a1837108c6 0x37402185e900d2 0x2c428c85a10806 0x213c3c2843f105e))))) (q (q (q (q (w 0x1a605882028087 0x22c4097817b0155 0x268413886bf0802 0xdc40708acf003e) (w 0x63a00fc58b087e 0x220400f8743054a 0x1e14021876500d2 0x14644278817105e)) (q (w 0xff404b888c803f 0x22040ba87648087 0x14e1e7805280f7 0x3c40298043107d) (w 0x10fc440858b00f6 0x213c00f80450f0a 0x2acc07e85388087 0xec2f480b10a0a))) (q (q (w 0x7dc41f407b808a 0x1a43b2840300f6 0x7c3c2843f0086 0x16843fb884f001e) (w 0x40c0b9400f80ca 0x7e06781850046 0x2dc0c6830d0019 0x5b4028820502a2)) (q (w 0x2062006c2a50232 0x7e16d8085003e 0x1804011c0b9051d 0x3043b2801f0087) (w 0x1efc23483ef01ae 0x21e41b781310d7e 0x10f422e882f0416 0x7b200fc84f1102)))) (q (q (q (w 0x944131807709da 0x23cc14680bd01ae 0x21fc001892d0066 0xce3fb80b1087a) (w 0x2b3c3a1805d1031 0x222c3c287251202 0x1d94048825104c6 0x7c05880330446)) (q (w 0x20bc007820b0fee 0x7e4278881087a 0x1fda019c1bb0585 0x8a00fc01f02fa) (w 0x117430087f701e2 0x88c3b285a10416 0x1d0a011c00f00ca 0xff4132816d024e))) (q (q (w 0x82c0228053107e 0x3c43c2884f003e 0x3c03282230eca 0x4da011c0230fee) (w 0x19a028c3cf024a 0x1041c581bb0066 0x20fc05980e10e86 0x213c440878500a2)) (q (w 0x3c4011801f0416 0x3c03282230eca 0x88c3b280690fee 0x1fdc007802300ca) (w 0x1afc1d78784801f 0x213c1b7843d0262 0x22040078879105e 0x9340448742803f)))))) (q (q (q (q (q (w 0x4c435f88190176 0x20bc440843d001e 0xaaa00fc01f109e 0x8e2158085011e) (w 0x21fc3b2883f117a 0x38c05182170166 0x2204007884f0f0a 0x83200fc01f05b2)) (q (w 0xfa019c82f00da 0x2d2c35184fb04a2 0x39401c403f84de 0x92c0c8855f1032) (w 0x64c32e851303e2 0x165c2eb84fb00e6 0xe6417836f125a 0x21fc30481430571))) (q (q (w 0x133c21f826f0072 0xcc01f8743054a 0x1b2c33b86c50dda 0x1e1443c836f075e) (w 0x213c41780e90432 0xe622e800f003e 0x35415280e50279 0x1d0c01c86151032)) (q (w 0x1b2c33b8219007e 0xebc01986c50dda 0x7c3c280e906de 0x1174427800f105e) (w 0x64c039403990f2 0x39425b819109f6 0x20645d6879d02ba 0x10fc0f8855f039e)))) (q (q (q (w 0xdbc00f80330cba 0x1e140748879105e 0x10601c884f001e 0xa94031816b0321) (w 0x4c0c9874306b6 0x4d447786a30216 0x24b402082510c2a 0x219c068887f0072)) (q (w 0x1b2c33b865d00da 0xdbc26783af107e 0x3a4417801f10f2 0x3c3c2843f0432) (w 0x142c0854013909e 0x176c2cb82a90b9e 0x7c0ca80128073 0xfc442811e8027))) (q (q (w 0xb6c43c800f08ba 0x206201fc01f0b2e 0x3d2020c2a500d6 0x7c40a4814f0abe) (w 0xfc26881350502 0x19740208743023e 0x1b2c36286770dda 0x165c3c280e3075e)) (q (w 0x4416d892d0856 0x1d9422e884f001e 0x20bc43c836f0026 0x10201fc01f0066) (w 0x13e43a5874307de 0x1b14376806d10ce 0x86c3c280e3075e 0x3c00f803f10fe))))) (q (q (q (q (w 0x4c3b2845d109e 0x4e417887906de 0x4c01fc195003d 0x106323884e8027) (w 0x196406a804f00c5 0xdc1aa835706a6 0x44c085837d1032 0xde2cb8045079e)) (q (w 0x4dc01b80230201 0x852011c045079e 0x119c1af8819057a 0x100c02f87191202) (w 0x35c02087650202 0x134c02283cf026e 0x9bc00f802310fe 0x219c43c845d001e))) (q (q (w 0x15fa01bc0130076 0xdd433683ef037a 0xdc07787431032 0x35c011887f09a6) (w 0x9bc22e8045026e 0x10443c800f003e 0x4c01d8867079e 0xff407188fc8027)) (q (w 0x20fc3c280030436 0x213c00780410026 0x9d4085400f807e 0x11b430a8135050a) (w 0x4e1d0892d0072 0x7e427800f020d 0x7c01981450529 0x20bc43c86730dda)))) (q (q (q (w 0x3c42e81590fee 0x60c32e82c8803f 0x22042ee891701da 0x21e420e801f015e) (w 0x1fdc3c287650432 0x3c42e883f02b2 0x8e0368880803f 0x67c10c887f13b2)) (q (w 0xf2c09b80fb0e86 0x1e1406d884f10f2 0x3c42e81590fee 0x1ba404a807c806f) (w 0xcc01b886709f2 0x7c43f89d91102 0x4dc07d8743033e 0xf2c4178879109e))) (q (q (w 0x1e143b280db0432 0x217441f81590fee 0x4da00fc15d001e 0xf2c00f80f302ba) (w 0x7e007885d107e 0x20bc00ac0150f09 0x8c4334037803e 0x21e403c802d14ca)) (q (w 0x1fdc10d882f072a 0x213c00f8003006e 0x219c16680928047 0x22043c2819b0132) (w 0x213c001821b072a 0x13407280c8805b 0x6dc1f787430056 0x1c426980310dd2)))))))) (q (q (q (q (q (q (w 0x2040368867058a 0xb4019881900aa 0x86c011876501e6 0x4400180370fee) (w 0x20bc00f83a1072a 0x21e4007885d109e 0x8e20e8112803f 0xae3c2819b10fe)) (q (w 0x11d40908aff0601 0x19b415e856307de 0x21fc40c809500b2 0x1d0c01588810046) (w 0x1fdc06b80fb0432 0xec0ac813710ce 0x1141ea8879109e 0x217400f81690eca))) (q (q (w 0x12c0634023801e 0x22c41e289030682 0x1c3c12e86391132 0x33422588b50e36) (w 0xe5443788171102 0xc111840900f2 0x1d944278023107e 0x3c42e878502d2)) (q (w 0x2fa015c17d003e 0xb615f811b048e 0x149c27d865d0cc1 0x94412a80ad06d2) (w 0x205c0cf83010092 0xc626980db10de 0x3ec06c83571475 0xc43a1838905ee)))) (q (q (q (w 0xeac023831f054e 0x241437680c50186 0x1c6c38a87170c72 0xb443384d30afe) (w 0x1fdc3c280db1032 0x1e420482230056 0x20fc16d83950006 0x1140b487650046)) (q (w 0x213c43c801f07aa 0x20fa00fc00f10ba 0x3c42e8159002a 0x213c0098106802b) (w 0x16a009c00f003e 0x1c9c20581990c7e 0x2be42258ac713b2 0x3dc2e9402384b2))) (q (q (w 0x3940c881ef027e 0x179c2b182af01be 0x206402c80231102 0x1d9410c801310fe) (w 0x35c07d80f30e86 0x213c4378817026e 0x20bc00a87f7003e 0x3c42e87850796)) (q (w 0x654440401382ba 0x1fdc00f878515b6 0x20fc0018395002a 0xe427882f0026) (w 0x2064014865d0271 0xc1ea804512f2 0x1c007885d003e 0x3ec15281368007))))) (q (q (q (q (w 0x1d9c004875a800f 0x4e0f98002801f 0x210a00ac0931071 0xaf4119401f800a) (w 0x8e1e3804512f2 0xa641284bd108d 0x3aa015c4ad05ad 0x17fc00e8bdb022a)) (q (w 0x34c4d8401d8162 0x860108002805b 0xc634d824d130d 0xb61bf84530059) (w 0x255c04680571535 0x8c09b8139014a 0x56434a87f9049a 0xf2c00180090cba))) (q (q (w 0x5643fa403380c2 0xce0308033006f 0xe632e815d0361 0x4c019883d04f6) (w 0x8403080250af2 0x5640e140338006 0x5643b8403f8006 0x11e52882668083)) (q (w 0x1a5404a880f057a 0x4cc09b801702c2 0xf2c32e8159000e 0xc03f8049808a) (w 0x84009851900c2 0x44403f404b8066 0x12c009827b0006 0x8403085790066)))) (q (q (q (w 0x8c58540338006 0x4e2011c003032a 0x19740ca801b02ba 0x8e011803e8037) (w 0x112426682b105cd 0x148c325806f059e 0x227444c86ed127e 0x67437d86f90e02)) (q (w 0xdcc375857b032e 0x1fe439987e709a6 0x1c02487ef0fe2 0x8c02083cb02b2) (w 0x4c004801b006e 0xcc0018025003e 0x1042003c02100c2 0xa7c283825b013a))) (q (q (w 0x6142b981470126 0x8403080070796 0x7c2e080a0803f 0x2a00fc0070076) (w 0x282005c5e7005a 0x743fd402380da 0x4c01181a10016 0x1840018009003e)) (q (w 0x2e01080070076 0x51c1aa802b0d25 0x8c4068116803b 0x19740a38355003a) (w 0xc002848d002a 0x18401280070016 0x1a52003c0030042 0xa9423083ef00d6)))))) (q (q (q (q (q (w 0x207439989010106 0x227c21f82e90e06 0x1fd43c7877106de 0x1fec3f3819500da) (w 0xc003801308ba 0x6c0be80428017 0xe8422e857901e2 0x2c0018009000e)) (q (w 0x760be8768802b 0x5340be860114f1 0x3c400d80150456 0xe84003845d0af2) (w 0x5600580030012 0x5f408682870f2d 0x5400e84030036 0xc00383a10016))) (q (q (w 0x18545b780468017 0x4e409b8161012a 0xf3c3fd89f7002e 0xec0228129008a) (w 0x220a005c0130016 0xc004800b007a 0x5f4429400b8026 0x2e009800b0fd6)) (q (w 0xc05281850d29 0x29c52b40158026 0xec02281c302f2 0x1d440428015079e) (w 0x1c3c37c897d0af6 0x243fc89f70262 0x1c005843d0006 0x5601c80098026)))) (q (q (q (w 0x28437c878f0af5 0xc2e080150262 0x56003800b087a 0x5400bc03b0221) (w 0x27c0d840098012 0xd40e240158cba 0x544268601103a 0x5d43ad80f10062)) (q (w 0x15e4412877b0f16 0x2c2e0800708ba 0x4c00487eb0006 0x93434d40158b42) (w 0x4c00487eb0362 0x34065401b8cba 0x10ac11f873d019e 0x3c06b80e1010a))) (q (q (w 0x6c4268165103a 0x2094428877b0f16 0x2c2e0800708ba 0x4c00487eb0006) (w 0x243f58017002a 0x1410e40098026 0x360f9808a8017 0x2e00180090015)) (q (w 0x1a7c007c0190b4d 0x1fa405481310e1e 0x1c22e843d03e6 0x24013858b0006) (w 0x3400180750016 0x51a005c0030012 0x2c2c086809301fe 0x4a40d8802e801b))))) (q (q (q (w 0x197400680450027 0x1442188530002 0x600580030012 0x20f40d8824d0d25) (w 0x24001865d00fe 0x3a006c0010016 0x3e1fe88f5113a 0x162c00786ad1119)) (q (w 0x421e8009004e 0x34008800d000e 0x1432e8012801b 0x3e02280030012) (w 0xc2006c00b001a 0x17d4043401181e2 0x2aec013884d0052 0x1d6c0ba816501ba))) (q (q (w 0x1e2c1ed88250022 0x3441a800f0ef6 0x11742bc800b0002 0xc0048005000e) (w 0x54a001c1710003 0x40ab40058002 0x4002815e8003 0x19740f88233049a)) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h76 h81 h91 h115 h116 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2710530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4081,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1481 85),Z2343,Z3311⟩,⟨⟨(R u76 Z496 76),Z4166,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1636,Z2485,Z3647⟩,⟨(R Z827 u79 79),(R u37 Z1880 37),(R Z2829 u51 51),Z3862⟩,⟨(R u85 Z1157 85),Z2048,(R (R (R Z3100 u92 92) u116 116) u123 123),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4102,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1518,Z2369,Z3337⟩,⟨(R u76 Z602 76),(R u101 (R u65 Z1698 65) 101),(R Z2589 u116 116),Z3708⟩,⟨Z928,(R u37 Z1913 37),Z2875,Z3882⟩,⟨Z1213,Z2117,Z3158,Z4006⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4122,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1543,Z2392,Z3475⟩,⟨Z687,Z1756,(R u37 (R u21 Z2710 21) 37),Z3759⟩,⟨(R u21 Z1048 21),(R u37 Z1970 37),(R Z2911 u116 116),Z3914⟩,⟨Z1232,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3211,(R Z4030 u20 20)⟩⟩,⟨⟨⟨Z401,Z4140,Z401,Z401⟩,Z1583,(R (R Z2456 u44 44) u64 64),Z3582⟩,⟨Z786,Z1825,Z2776,Z3821⟩,⟨(R u85 Z1103 85),Z2016,(R u121 Z2944 121),Z3955⟩,⟨(R Z1335 u92 92),(R u37 Z2285 37),Z3295,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4085,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1496,Z2348,Z3316⟩,⟨(R u76 Z500 76),Z1647,(R Z2511 u51 51),Z3656⟩,⟨Z883,(R u101 Z1891 101),(R u115 Z2839 115),Z3866⟩,⟨(R u85 Z1167 85),Z2055,Z3105,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1527,Z2373,Z3401⟩,⟨Z619,Z1723,(R Z2593 u116 116),Z3715⟩,⟨(R Z934 u81 81),(R u101 Z1934 101),(R Z2884 u64 64),Z3896⟩,⟨Z1217,(R (R Z2141 u44 44) u58 58),(R Z3183 u58 58),Z4015⟩⟩,⟨⟨⟨Z261,(R Z4127 u107 107),Z261,Z261⟩,Z1547,Z2400,Z3519⟩,⟨Z719,Z1761,(R u101 (R u85 Z2736 85) 101),Z3763⟩,⟨(R u85 Z1060 85),Z1983,(R u57 Z2926 57),(R Z3940 u79 79)⟩,⟨(R Z1256 u27 27),Z2261,(R (R Z3236 u59 59) u64 64),Z4035⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4146,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u91 Z1592 91),(R (R Z2460 u44 44) u64 64),Z3602⟩,⟨Z793,(R Z1843 u44 44),Z2792,Z3827⟩,⟨(R u85 Z1107 85),Z2021,(R u121 Z2975 121),Z3960⟩,⟨(R Z1340 u92 92),(R u101 Z2317 101),Z3299,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1504,Z2356,Z3321⟩,⟨Z504,(R Z1657 u92 92),Z2553,Z3665⟩,⟨Z920,(R u101 Z1898 101),(R u115 Z2849 115),Z3874⟩,⟨Z1180,Z2060,(R u57 Z3117 57),Z3989⟩⟩,⟨⟨⟨Z148,Z4112,Z148,Z148⟩,Z1533,Z2377,Z3446⟩,⟨(R Z643 u5 5),Z1728,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3721⟩,⟨(R u115 (R u91 Z980 91) 115),(R u101 Z1938 101),Z2893,Z3901⟩,⟨Z1222,Z2164,Z3199,(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z287,(R Z4131 u107 107),Z287,Z287⟩,Z1553,Z2411,Z3525⟩,⟨(R Z745 u11 11),Z1774,Z2753,Z3776⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1988 101),(R u121 Z2932 121),Z3946⟩,⟨Z1288,(R u76 Z2265 76),(R Z3259 u123 123),Z4039⟩⟩,⟨⟨⟨Z466,Z4157,Z466,Z466⟩,(R u28 Z1607 28),Z2471,Z3616⟩,⟨(R u76 Z815 76),Z1851,Z2796,Z3833⟩,⟨(R u85 Z1111 85),Z2029,(R u121 Z2979 121),(R Z3966 u79 79)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2330,Z3303,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4098,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1512,Z2365,Z3330⟩,⟨(R u76 (R u75 Z595 75) 76),(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3672⟩,⟨Z924,(R u37 Z1908 37),Z2859,Z3878⟩,⟨Z1196,(R u57 Z2076 57),(R u121 Z3137 121),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4116,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1539,Z2385,Z3458⟩,⟨Z671,Z1750,Z2658,Z3746⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1960 37),(R Z2907 u116 116),Z3906⟩,⟨Z1227,Z2168,Z3207,(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z308,Z4136,Z308,Z308⟩,Z1563,(R (R Z2433 u79 79) u107 107),Z3564⟩,⟨Z779,Z1818,Z2767,Z3810⟩,⟨(R u21 Z1079 21),(R u101 Z1998 101),(R u121 Z2940 121),Z3950⟩,⟨(R u28 Z1302 28),(R u76 Z2269 76),Z3291,Z4044⟩⟩,⟨⟨⟨Z478,Z4162,Z478,Z478⟩,(R u28 Z1618 28),Z2481,Z3620⟩,⟨(R u76 Z820 76),(R Z1867 u116 116),Z2804,Z3858⟩,⟨(R u21 Z1133 21),Z2042,Z3052,(R Z3970 u79 79)⟩,⟨(R u21 Z1449 21),Z2336,Z3307,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4082,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1482 85),Z2345,Z3313⟩,⟨⟨(R u76 Z497 76),Z4167,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1640,Z2486,Z3651⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R Z2832 u51 51),Z3863⟩,⟨(R u85 Z1158 85),Z2049,(R (R Z3101 u92 92) u123 123),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4103,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1519,Z2370,Z3339⟩,⟨(R u76 Z604 76),(R u101 (R u65 Z1703 65) 101),(R Z2590 u116 116),Z3710⟩,⟨Z929,Z1931,(R Z2880 u64 64),Z3883⟩,⟨Z1214,Z2135,(R (R Z3179 u58 58) u64 64),Z4009⟩⟩,⟨⟨⟨Z186,Z4123,Z186,Z186⟩,Z1544,Z2394,Z3491⟩,⟨Z694,Z1758,(R u37 (R u21 Z2716 21) 37),Z3760⟩,⟨(R u21 Z1053 21),(R u37 Z1971 37),(R u57 Z2923 57),Z3915⟩,⟨Z1235,(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R Z3232 u59 59) u64 64),(R Z4031 u20 20)⟩⟩,⟨⟨⟨Z402,Z4142,Z402,Z402⟩,(R u91 Z1584 91),(R Z2457 u44 44),Z3583⟩,⟨Z787,Z1830,Z2778,Z3823⟩,⟨(R u85 Z1104 85),Z2017,(R (R u121 Z2945 121) u123 123),Z3957⟩,⟨(R Z1336 u92 92),(R u37 Z2290 37),Z3296,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1500,Z2349,Z3317⟩,⟨(R u76 Z501 76),(R Z1653 u92 92),(R u121 (R u115 Z2516 115) 121),Z3658⟩,⟨Z901,(R u101 Z1894 101),Z2840,Z3868⟩,⟨(R u85 Z1168 85),Z2056,(R u57 Z3106 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z87,Z4108,Z87,Z87⟩,Z1529,Z2374,Z3412⟩,⟨Z621,Z1724,(R u115 Z2636 115),Z3716⟩,⟨(R u91 Z967 91),(R u101 Z1935 101),(R Z2885 u64 64),(R Z3897 u79 79)⟩,⟨Z1219,(R Z2142 u58 58),(R (R Z3184 u58 58) u64 64),(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z262,(R Z4128 u107 107),Z262,Z262⟩,Z1548,Z2401,Z3521⟩,⟨Z720,Z1763,(R u101 (R u85 Z2742 85) 101),Z3764⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R u57 Z2928 57),Z3941⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u76 Z2262 76),Z3246,Z4036⟩⟩,⟨⟨⟨(R Z429 u11 11),Z4147,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u91 Z1597 91),(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨Z797,(R Z1844 u44 44),Z2793,Z3828⟩,⟨(R u85 Z1108 85),Z2022,(R u121 Z2976 121),(R Z3961 u79 79)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R u101 Z2320 101),Z3300,(R Z4069 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4095,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1507,Z2358,Z3322⟩,⟨Z505,(R Z1658 u92 92),Z2560,Z3666⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),(R u115 Z2850 115),Z3875⟩,⟨Z1182,Z2064,(R u57 Z3118 57),Z3990⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4113,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1536,Z2379,Z3447⟩,⟨Z654,Z1729,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3722⟩,⟨Z1016,(R u101 Z1939 101),Z2894,Z3903⟩,⟨Z1223,Z2165,Z3204,(R Z4022 u20 20)⟩⟩,⟨⟨⟨Z290,(R Z4132 u107 107),Z290,Z290⟩,Z1557,Z2416,Z3559⟩,⟨(R Z747 u11 11),(R Z1788 u51 51),Z2764,Z3778⟩,⟨Z1076,(R u101 Z1995 101),(R u121 Z2933 121),Z3947⟩,⟨Z1294,Z2266,(R Z3260 u123 123),(R Z4040 u107 107)⟩⟩,⟨⟨⟨Z469,Z4158,Z469,Z469⟩,Z1609,Z2476,Z3617⟩,⟨(R u76 Z816 76),Z1853,Z2797,Z3835⟩,⟨(R u85 Z1112 85),Z2030,(R u121 Z2980 121),(R Z3967 u79 79)⟩,⟨(R u28 Z1407 28),Z2332,Z3304,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1513,Z2366,Z3331⟩,⟨(R u76 (R u75 Z596 75) 76),(R u37 (R u1 Z1677 1) 37),(R Z2567 u58 58),Z3680⟩,⟨Z925,(R u37 Z1910 37),Z2862,Z3879⟩,⟨Z1197,(R u57 Z2080 57),(R u121 Z3138 121),Z3999⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4118,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1540,Z2387,Z3460⟩,⟨Z678,Z1752,Z2659,Z3752⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1961 37),(R Z2908 u116 116),Z3907⟩,⟨Z1228,Z2169,Z3208,(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z309,Z4137,Z309,Z309⟩,Z1569,(R (R Z2434 u79 79) u107 107),Z3566⟩,⟨Z780,Z1819,Z2768,Z3814⟩,⟨(R u21 Z1080 21),(R u101 Z1999 101),(R u121 Z2941 121),(R Z3951 u107 107)⟩,⟨Z1305,(R Z2270 u107 107),Z3292,Z4046⟩⟩,⟨⟨⟨Z479,Z4163,Z479,Z479⟩,(R Z1630 u64 64),Z2482,Z3635⟩,⟨(R u76 Z821 76),(R Z1868 u116 116),Z2806,Z3859⟩,⟨(R u21 Z1144 21),Z2043,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R Z3971 u79 79) u107 107)⟩,⟨Z1470,Z2340,Z3308,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4083 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1487 85),Z2346,Z3314⟩,⟨(R u76 Z498 76),Z1641,Z2487,Z3652⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),(R u115 Z2837 115),Z3864⟩,⟨(R u85 Z1159 85),Z2051,(R (R (R Z3102 u92 92) u116 116) u123 123),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4104 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1521,Z2371,Z3341⟩,⟨(R u76 Z606 76),(R u101 (R u65 Z1704 65) 101),(R Z2591 u116 116),Z3712⟩,⟨(R Z930 u81 81),(R u101 Z1932 101),(R Z2881 u64 64),Z3885⟩,⟨Z1215,(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64),Z4011⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4124 u107 107),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1545,Z2395,Z3493⟩,⟨Z697,Z1759,(R u37 (R u21 Z2719 21) 37),Z3761⟩,⟨(R u21 Z1057 21),(R u37 Z1972 37),(R u57 Z2924 57),Z3916⟩,⟨(R u57 Z1242 57),(R (R Z2196 u11 11) u59 59),(R (R Z3233 u59 59) u64 64),(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z404,Z4144,Z404,Z404⟩,(R u91 Z1586 91),(R (R Z2458 u44 44) u64 64),Z3596⟩,⟨Z791,(R Z1839 u44 44),Z2790,Z3825⟩,⟨(R u85 Z1105 85),Z2019,(R u121 Z2973 121),Z3958⟩,⟨(R Z1337 u92 92),(R u101 Z2304 101),Z3297,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z4087,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,Z1501,Z2353,Z3318⟩,⟨Z502,(R Z1654 u92 92),Z2541,Z3661⟩,⟨Z903,(R u101 Z1895 101),Z2841,Z3871⟩,⟨(R u85 Z1169 85),Z2057,(R u57 Z3111 57),Z3983⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4110,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1530,Z2375,Z3417⟩,⟨Z622,Z1726,(R u115 Z2639 115),Z3718⟩,⟨(R u115 Z969 115),(R u101 Z1936 101),Z2888,Z3898⟩,⟨Z1220,(R (R Z2143 u44 44) u58 58),Z3186,(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z284,(R Z4129 u107 107),Z284,Z284⟩,Z1550,Z2406,Z3522⟩,⟨Z722,Z1765,(R u101 (R u85 Z2745 85) 101),Z3774⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3943 u20 20)⟩,⟨(R u121 Z1268 121),Z2263,Z3247,Z4037⟩⟩,⟨⟨⟨Z459,Z4154,Z459,Z459⟩,(R Z1603 u79 79),Z2463,Z3614⟩,⟨(R Z798 u12 12),Z1845,Z2794,Z3829⟩,⟨(R u85 Z1109 85),Z2025,(R u121 Z2977 121),(R (R Z3963 u20 20) u79 79)⟩,⟨(R u91 (R u75 Z1381 75) 91),Z2325,Z3301,Z4070⟩⟩⟩,⟨⟨⟨⟨Z61,Z4096,Z61,Z61⟩,Z1510,Z2361,Z3327⟩,⟨(R u76 (R u75 Z592 75) 76),Z1659,(R Z2562 u58 58),Z3668⟩,⟨Z922,(R u37 Z1906 37),(R u115 Z2851 115),Z3876⟩,⟨Z1191,(R u57 Z2067 57),Z3129,Z3993⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4114 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1537,Z2382,Z3449⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1732,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3724⟩,⟨(R Z1036 u92 92),(R u101 Z1941 101),Z2901,Z3904⟩,⟨Z1225,Z2166,Z3205,(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z291,Z4133,Z291,Z291⟩,Z1561,(R (R Z2430 u79 79) u107 107),Z3560⟩,⟨(R Z749 u11 11),(R u115 Z1797 115),Z2765,Z3780⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),(R u121 Z2934 121),Z3948⟩,⟨(R u28 Z1299 28),(R u76 Z2267 76),(R Z3262 u123 123),Z4041⟩⟩,⟨⟨⟨Z476,Z4159,Z476,Z476⟩,(R u28 Z1611 28),Z2477,Z3618⟩,⟨Z817,(R Z1865 u116 116),Z2802,Z3840⟩,⟨Z1129,Z2031,(R u121 Z2981 121),(R Z3968 u79 79)⟩,⟨(R u28 (R (R (R Z1415 u12 12) u20 20) u27 27) 28),Z2333,Z3305,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1515,Z2367,Z3333⟩,⟨(R u76 (R u75 Z598 75) 76),(R u37 (R u1 Z1678 1) 37),Z2586,Z3689⟩,⟨Z926,(R u37 Z1911 37),Z2865,Z3880⟩,⟨Z1198,(R u121 Z2096 121),(R u121 Z3143 121),Z4001⟩⟩,⟨⟨⟨Z183,Z4120,Z183,Z183⟩,Z1541,Z2388,Z3463⟩,⟨Z681,Z1753,Z2661,Z3756⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1962 37),Z2909,(R Z3908 u107 107)⟩,⟨Z1229,(R (R Z2191 u44 44) u59 59),Z3209,(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z4138,(R (R (R Z352 u67 67) u69 69) u79 79),(R (R (R Z352 u67 67) u69 69) u79 79)⟩,Z1573,Z2435,Z3569⟩,⟨Z781,Z1821,Z2770,Z3816⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),(R u121 Z2942 121),Z3952⟩,⟨(R Z1313 u58 58),(R u37 Z2278 37),Z3293,Z4047⟩⟩,⟨⟨⟨(R Z480 u12 12),Z4164,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1634,Z2483,Z3637⟩,⟨(R u76 Z822 76),(R Z1869 u116 116),Z2814,Z3860⟩,⟨(R u21 Z1145 21),Z2044,Z3090,(R Z3972 u79 79)⟩,⟨(R u85 Z1475 85),Z2341,Z3309,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4084 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1493 85),Z2347,Z3315⟩,⟨(R u76 Z499 76),Z1646,Z2488,Z3653⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R u115 Z2838 115),Z3865⟩,⟨(R u85 Z1166 85),Z2054,(R (R (R Z3103 u92 92) u116 116) u123 123),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4105,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1524,Z2372,Z3351⟩,⟨(R (R u76 Z617 76) u92 92),Z1712,Z2592,Z3713⟩,⟨(R Z932 u81 81),(R u101 Z1933 101),(R Z2883 u64 64),Z3886⟩,⟨Z1216,(R (R Z2140 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),Z4013⟩⟩,⟨⟨⟨Z247,(R Z4125 u107 107),Z247,Z247⟩,Z1546,Z2399,Z3517⟩,⟨Z718,Z1760,(R u37 (R u21 Z2720 21) 37),Z3762⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),(R u57 Z2925 57),Z3917⟩,⟨(R u57 Z1245 57),Z2260,(R (R Z3234 u59 59) u64 64),(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z405,Z4145,Z405,Z405⟩,Z1588,(R Z2459 u64 64),Z3598⟩,⟨Z792,(R Z1842 u44 44),Z2791,Z3826⟩,⟨(R u85 Z1106 85),Z2020,(R u121 Z2974 121),Z3959⟩,⟨(R Z1338 u92 92),(R u101 Z2311 101),Z3298,Z4067⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,Z1503,Z2354,Z3319⟩,⟨Z503,(R Z1655 u92 92),Z2547,Z3663⟩,⟨(R Z904 u20 20),(R u101 Z1896 101),Z2842,Z3873⟩,⟨(R u85 Z1170 85),Z2058,(R u57 Z3112 57),Z3987⟩⟩,⟨⟨⟨Z141,Z4111,Z141,Z141⟩,Z1532,Z2376,Z3420⟩,⟨(R Z640 u5 5),Z1727,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3719⟩,⟨(R u115 (R u91 Z971 91) 115),(R u101 Z1937 101),Z2889,(R Z3900 u20 20)⟩,⟨Z1221,Z2154,Z3187,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z285,(R Z4130 u107 107),Z285,Z285⟩,Z1551,Z2408,Z3524⟩,⟨Z723,Z1770,(R u101 (R u85 Z2746 85) 101),Z3775⟩,⟨(R u85 Z1066 85),(R u101 Z1987 101),(R u121 Z2931 121),Z3944⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u76 Z2264 76),(R Z3258 u123 123),Z4038⟩⟩,⟨⟨⟨Z465,Z4156,Z465,Z465⟩,Z1606,Z2470,Z3615⟩,⟨(R u76 Z814 76),Z1848,Z2795,Z3830⟩,⟨(R u85 Z1110 85),Z2028,(R u121 Z2978 121),(R Z3964 u79 79)⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2329,Z3302,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4097,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1511,Z2362,Z3328⟩,⟨(R u76 (R u75 Z593 75) 76),(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3670⟩,⟨Z923,(R u37 Z1907 37),Z2856,Z3877⟩,⟨Z1192,(R u57 Z2070 57),(R u121 Z3132 121),Z3995⟩⟩,⟨⟨⟨Z180,Z4115,Z180,Z180⟩,Z1538,Z2383,Z3454⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1735,(R (R u115 Z2646 115) u123 123),Z3742⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1959 37),(R Z2906 u116 116),Z3905⟩,⟨Z1226,Z2167,Z3206,(R (R Z4024 u20 20) u107 107)⟩⟩,⟨⟨⟨Z305,Z4135,Z305,Z305⟩,Z1562,(R (R Z2431 u79 79) u107 107),Z3563⟩,⟨Z777,(R (R Z1813 u67 67) u107 107),Z2766,Z3782⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),(R u121 Z2939 121),Z3949⟩,⟨(R u28 Z1300 28),(R u76 Z2268 76),(R Z3263 u123 123),Z4042⟩⟩,⟨⟨⟨Z477,Z4160,Z477,Z477⟩,(R u28 Z1612 28),Z2480,Z3619⟩,⟨Z819,Z1866,Z2803,Z3854⟩,⟨(R u21 Z1131 21),Z2035,(R u121 Z2982 121),(R Z3969 u79 79)⟩,⟨(R u28 (R (R (R Z1419 u12 12) u20 20) u27 27) 28),Z2335,Z3306,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4101,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1516,Z2368,Z3335⟩,⟨(R u76 (R u75 Z600 75) 76),(R u101 (R u65 Z1692 65) 101),(R Z2588 u116 116),Z3707⟩,⟨Z927,(R u37 Z1912 37),Z2869,Z3881⟩,⟨Z1202,(R (R Z2112 u73 73) u107 107),(R u121 Z3144 121),Z4005⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4121,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1542,Z2389,Z3467⟩,⟨Z684,Z1754,Z2664,Z3758⟩,⟨(R u21 Z1045 21),(R u37 Z1969 37),(R Z2910 u116 116),Z3909⟩,⟨Z1231,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3210,(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z400,Z4139,Z400,Z400⟩,(R u91 Z1580 91),Z2444,Z3570⟩,⟨Z785,Z1824,Z2771,Z3820⟩,⟨(R u21 Z1085 21),Z2011,(R u121 Z2943 121),Z3953⟩,⟨Z1331,(R u37 Z2284 37),Z3294,Z4048⟩⟩,⟨⟨⟨(R Z481 u12 12),Z4165,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1635,Z2484,Z3645⟩,⟨Z823,(R Z1870 u116 116),Z2815,Z3861⟩,⟨(R u85 Z1156 85),Z2045,(R (R Z3099 u116 116) u123 123),(R Z3973 u79 79)⟩,⟨(R u85 Z1478 85),Z2342,Z3310,Z4080⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
