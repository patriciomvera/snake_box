import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2755596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369177608216) (lf 57349) (lf 57349)) (lf 35736342732825) (lf 1859779) (lf 66527500738633)) (node (node (lf 92919001391241) (lf 117659019165736) (lf 92919001391241) (lf 92919001391241)) (lf 1368199) (lf 1695939) (lf 2056379)) (node (node (lf 29139004497941) (lf 125358687682646) (lf 29139004497941) (lf 29139004497941)) (lf 11215841098488869093392) (lf 990910679573217428) (lf 3326247)) (node (lf 88520954929301) (lf 106115557187765) (lf 139103322218701) (lf 3359063))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 123708011454623) (lf 125907840311429) (lf 16712016041)) (node (node (lf 112711552868493) (lf 15772057652) (lf 112711552868493) (lf 112711552868493)) (lf 385069) (lf 15906480325) (lf 3195139)) (node (node (lf 86321931657349) (lf 16912449643) (lf 86321931657349) (lf 86321931657349)) (lf 7084346957107568115856) (lf 136903762043081) (lf 3326257)) (node (lf 10404224882845128286226) (lf 9298023808194401697964) (lf 15101255887) (lf 3424613))) (node (node (node (lf 4765048839) (lf 98966650126366) (lf 4765048839) (lf 4765048839)) (lf 1351717) (lf 14430101703) (lf 16980484269)) (node (node (lf 927837191354310790) (lf 14227767363) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315267629) (lf 53331750395977) (lf 3244303)) (node (lf 47830433718291) (lf 99517749035156) (lf 9150593986187843141784) (lf 3440961)) (node (lf 86322065875085) (lf 12953575599) (lf 193520556802128) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 548899) (lf 40133852209157) (lf 40133852209157)) (lf 99517413499013) (lf 8560262142083443769540) (lf 1859763)) (node (node (lf 1812127763) (lf 116561655005256) (lf 1812127763) (lf 1812127763)) (lf 3288719375) (lf 15101206673) (lf 3277083)) (node (lf 118208171532435) (lf 16845856923) (lf 53332555767837) (lf 3162443)) (node (lf 88521357615255) (lf 1441187619047604256) (lf 1603338648727093284) (lf 92368640737296)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (lf 53330676293661) (lf 55530236715013) (lf 1908965)) (node (node (lf 6198790635083801870468) (lf 15771959336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727649128485) (lf 1053962173398220994) (lf 208915598770268)) (node (node (lf 46732801155093) (lf 138552827412566) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783057) (lf 1761367) (lf 3506473)) (node (lf 119307280507017) (lf 139100906021045) (lf 121510330736797) (lf 3244381))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (lf 106113677893777) (lf 8412670170696942895236) (lf 1941739)) (node (node (lf 918828891648401540) (lf 13087801408) (lf 918828891648401540) (lf 918828891648401540)) (lf 876591) (lf 15906480269) (lf 3285391)) (node (lf 117108257235077) (lf 1532083) (lf 136904298930389) (lf 3506485)) (node (lf 120407194837147) (lf 35738356146207) (lf 15101190303) (lf 3178861))) (node (node (node (lf 13355786375) (lf 109961766567966) (lf 13355786375) (lf 13355786375)) (lf 55528894308389) (lf 44535120453641) (lf 9298226494919463764140)) (node (node (lf 44533509398537) (lf 15033172035) (lf 44533509398537) (lf 44533509398537)) (lf 11879686309) (lf 14027448521) (lf 3178773)) (node (lf 47830836371475) (lf 12752142502) (lf 16846135515) (lf 3178821)) (node (lf 6936696433977169445004) (lf 12819325087) (lf 193520556703776) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 14362001443) (lf 40134926016521) (lf 40134926016521)) (lf 810742502202318980) (lf 8560262142083443769480) (lf 25099698262)) (node (node (lf 10403111059) (lf 13422649416) (lf 10403111059) (lf 10403111059)) (lf 11879702671) (lf 14698602707) (lf 3522845)) (node (lf 14429708439) (lf 68723839311931) (lf 68725718556749) (lf 3342667)) (node (lf 1318945) (lf 869299194305052832) (lf 1062977070778040484) (lf 13087408144)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 53330676293649) (lf 117111747322053) (lf 1908937)) (node (node (lf 15944059559941) (lf 12080144436) (lf 15944059559941) (lf 15944059559941)) (lf 10920940888539839889416) (lf 7315529805) (lf 139105000063196)) (node (node (lf 83417800140907063963435012) (lf 136354475212896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318390276241) (lf 14430036119) (lf 3244331)) (node (lf 7969714099905612644488) (lf 139101174472885) (lf 8265136760400524181660) (lf 3375457))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 123705863905425) (lf 47833655336967) (lf 68726792429645)) (node (node (lf 43432789794823) (lf 123158187999296) (lf 43432789794823) (lf 43432789794823)) (lf 1532077) (lf 14027448519) (lf 3416479)) (node (lf 117110136348821) (lf 169328817643556) (lf 136903762026649) (lf 3277117)) (node (lf 51131384569883) (lf 1432179320012783646) (lf 1794207) (lf 3342701))) (node (node (node (lf 13355901063) (lf 125354929586206) (lf 13355901063) (lf 13355901063)) (lf 88253503491431971867082756) (lf 12101532526851584983048) (lf 129757943038128)) (node (node (lf 7674566190327676371080) (lf 876611) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611185293) (lf 123709085556937) (lf 3277079)) (node (lf 10268893331) (lf 104465551376534) (lf 16846119067) (lf 3342661)) (node (lf 8117414155484147122316) (lf 1581121) (lf 15101206689) (lf 3441021))) (node (node (node (lf 92919001325703) (lf 16643981347) (lf 92919001325703) (lf 92919001325703)) (lf 1324083581831888902) (lf 745549) (lf 2040040)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 1744981) (lf 3178789)) (node (lf 18143619768341) (lf 68723839311925) (lf 139103322218715) (lf 3293521)) (node (lf 53328528793629) (lf 106115624206496) (lf 15638225063) (lf 123154966773776)))) (node (node (node (node (lf 2483200005) (lf 136349643374616) (lf 2483200005) (lf 2483200005)) (lf 123705863954589) (lf 117111478853765) (lf 15638241481)) (node (node (lf 86321394720901) (lf 117659824472116) (lf 86321394720901) (lf 86321394720901)) (lf 792726454291169416) (lf 14027432133) (lf 139104060407996)) (node (node (lf 117108257235091) (lf 136354743648356) (lf 117108257235091) (lf 117108257235091)) (lf 11879686289) (lf 136903762043093) (lf 3178801)) (node (lf 972865490711117960) (lf 103915996946589) (lf 9298167940976408625308) (lf 3514795))) (node (node (node (lf 1543626759) (lf 136349911810076) (lf 1543626759) (lf 1543626759)) (lf 8264866511433774596240) (lf 113812943986823) (lf 16980484325)) (node (node (lf 113810124972175) (lf 136352327729216) (lf 113810124972175) (lf 113810124972175)) (lf 128655344124076) (lf 1695887) (lf 3383707)) (node (lf 7822230218758660702340) (lf 1387141674136010772) (lf 136903761928345) (lf 3244351)) (node (lf 85837127537679366701088780) (lf 12953575599) (lf 1695903) (lf 3309943))) (node (node (node (lf 22541666164743) (lf 138549069316126) (lf 22541666164743) (lf 22541666164743)) (lf 125905692598437) (lf 128106595147973) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 16643981379) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 14027432081) (lf 3473689)) (node (lf 10268893319) (lf 12819341499) (lf 53332555816989) (lf 3424585)) (node (lf 10551681742394114621454) (lf 35738221944865) (lf 59930430971973) (lf 83572547584016))) (node (node (node (lf 110510650499205) (lf 11274838056) (lf 110510650499205) (lf 110510650499205)) (lf 1384615) (lf 1695949) (lf 2072827)) (node (node (lf 29139004465171) (lf 15772319828) (lf 29139004465171) (lf 29139004465171)) (lf 35737416605737) (lf 186922681532436) (lf 3211559)) (node (lf 1261025489527685140) (lf 68723570810925) (lf 139103053766813) (lf 3424597)) (node (lf 35736342749201) (lf 581699) (lf 127558517047462) (lf 138548129792016))))) (node (node (node (node (node (lf 155653) (lf 98966247473176) (lf 155653) (lf 155653)) (lf 53328528777241) (lf 1613893) (lf 66527500738601)) (node (node (lf 110511187435657) (lf 123156577386536) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 1794255) (lf 16846119099)) (node (node (lf 46731190542357) (lf 14362173526) (lf 46731190542357) (lf 46731190542357)) (lf 11215908654132681342992) (lf 972894631594852500) (lf 3408169)) (node (lf 84122774184073) (lf 106115557187741) (lf 123709890863261) (lf 3408215))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 88521223381137) (lf 125908377182341) (lf 15638012073)) (node (node (lf 112710479093893) (lf 136351522422836) (lf 112710479093893) (lf 112710479093893)) (lf 483373) (lf 13758931085) (lf 3227907)) (node (node (lf 99516339658901) (lf 16913358972) (lf 99516339658901) (lf 99516339658901)) (lf 1482931) (lf 119311441666201) (lf 3391797)) (node (lf 10404369013426366930962) (lf 9298010295745849426076) (lf 1843415) (lf 3457381))) (node (node (node (lf 9597689991) (lf 105563719991326) (lf 9597689991) (lf 9597689991)) (lf 29140078370853) (lf 14430036103) (lf 15906480301)) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (lf 4094009381) (lf 53331750363153) (lf 3260687)) (node (lf 17044108140551) (lf 846776247694688404) (lf 6241869851) (lf 3506497)) (node (lf 103914654638229) (lf 12953575583) (lf 1585320401323032608) (lf 3473785))) (node (node (node (lf 40134925950981) (lf 1597475) (lf 40134925950981) (lf 40134925950981)) (lf 125906229502117) (lf 7969930299079227113608) (lf 1728691)) (node (node (lf 10134659219) (lf 117661166649416) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 14430150867) (lf 3293467)) (node (lf 14429642899) (lf 9224227824150620029082) (lf 68725987057741) (lf 3244363)) (node (lf 10805829783) (lf 1441187618913386528) (lf 13134568226422339960868) (lf 98965710602256)))) (node (node (node (node (lf 1597573) (lf 109961363914776) (lf 1597573) (lf 1597573)) (lf 35736342700049) (lf 55531042021381) (lf 15638241481)) (node (node (lf 7379382255801213173892) (lf 136350717116456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 57727649128457) (lf 1679437) (lf 208915598770236)) (node (node (lf 29139004465157) (lf 125359358771296) (lf 29139004465157) (lf 29139004465157)) (lf 12953460911) (lf 188022327394326) (lf 3522857)) (node (lf 119307817394325) (lf 139100906021021) (lf 139103053717661) (lf 3277149))) (node (node (node (lf 11074183301) (lf 109961632350236) (lf 11074183301) (lf 11074183301)) (lf 123705863938193) (lf 8412670172895966150788) (lf 1925347)) (node (node (lf 1171471) (lf 109964048269376) (lf 1171471) (lf 1171471)) (lf 876603) (lf 8707854109071898083468) (lf 3293443)) (node (lf 117110136316053) (lf 1466515) (lf 123709622493337) (lf 3522869)) (node (lf 120407060603027) (lf 1432179870104240174) (lf 1843359) (lf 3195245))) (node (node (node (lf 11208351879) (lf 116558836432926) (lf 11208351879) (lf 11208351879)) (lf 55528088969221) (lf 44535120437257) (lf 15638077617)) (node (node (lf 82209907356971112272592904) (lf 15033983072) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12685025453) (lf 114912858284177) (lf 3277077)) (node (lf 47830836371463) (lf 12752142486) (lf 14832853147) (lf 3195205)) (node (lf 8117288054694580748428) (lf 12819226783) (lf 1585320401323032608) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 15033172003) (lf 40134926082057) (lf 40134926082057)) (lf 1026915284316102788) (lf 8560262142083443753096) (lf 2039929)) (node (node (lf 12013723795) (lf 15772221512) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 14430134419) (lf 3359007)) (node (lf 14429642887) (lf 68723570860085) (lf 68725718556701) (lf 3178833)) (node (lf 18144022470681) (lf 106115624304816) (lf 1044961022799544484) (lf 109960827043856)))) (node (node (node (node (lf 106662426886276) (lf 125354526933016) (lf 106662426886276) (lf 106662426886276)) (lf 88521357631641) (lf 125907840344261) (lf 1908905)) (node (node (lf 42333143965709) (lf 13087703092) (lf 42333143965709) (lf 42333143965709)) (lf 10920940892388331929608) (lf 5436448781) (lf 139105000063164)) (node (node (lf 83418980840616371454885892) (lf 138553498501216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879686313) (lf 972895731106496662) (lf 3260715)) (node (lf 972865490711134356) (lf 106115557073053) (lf 9298167940976811344028) (lf 3408225))) (node (node (node (lf 1543577607) (lf 125354795368476) (lf 1543577607) (lf 1543577607)) (lf 123708011454617) (lf 12027664488512300269574) (lf 68726792429613)) (node (node (lf 9961593105863934074886) (lf 125357211287616) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925293) (lf 1712335) (lf 3449251)) (node (lf 117110136283269) (lf 169328817643540) (lf 136904298930377) (lf 3309885)) (node (lf 51131384569877) (lf 12953575611) (lf 1761487) (lf 3285391))) (node (node (node (lf 13356032135) (lf 10604077086) (lf 13356032135) (lf 13356032135)) (lf 88255274414894044026257412) (lf 12101532530700077023240) (lf 15839396016)) (node (node (lf 7674638247921714299016) (lf 1925187) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218149) (lf 14027432137) (lf 3375385)) (node (lf 118207768879251) (lf 4228358203) (lf 1810525) (lf 3227975)) (node (lf 8117414157133615890572) (lf 35738356260913) (lf 1013430876934635680) (lf 3506557))) (node (node (node (lf 110511187370119) (lf 16912449571) (lf 110511187370119) (lf 110511187370119)) (lf 11745435815) (lf 745551) (lf 2040024)) (node (node (lf 15944596496403) (lf 123159530176596) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622121) (lf 51132995510293) (lf 3227941)) (node (lf 18143619751945) (lf 35738221912093) (lf 123709890977949) (lf 3342673)) (node (lf 18144022437905) (lf 106115489988768) (lf 15637995687) (lf 125353990062096)))) (node (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (lf 88521357598865) (lf 125907571875973) (lf 15638241449)) (node (node (lf 112709673787525) (lf 123157382692916) (lf 112709673787525) (lf 112709673787525)) (lf 1044931881915957412) (lf 14832771277) (lf 2048190)) (node (node (lf 99516339626131) (lf 138553766936676) (lf 99516339626131) (lf 99516339626131)) (lf 12953460905) (lf 119311441764505) (lf 3211569)) (node (lf 1269787) (lf 139100905971885) (lf 15101288663) (lf 3539297))) (node (node (node (lf 2617368583) (lf 138548935098396) (lf 2617368583) (lf 2617368583)) (lf 8265006124671624773776) (lf 14430052551) (lf 15906676941)) (node (node (lf 96217938911367) (lf 138551351017536) (lf 96217938911367) (lf 96217938911367)) (lf 1417261) (lf 1712209) (lf 3260685)) (node (lf 7822230220957683957892) (lf 103915996881045) (lf 9150593986187843240136) (lf 3277119)) (node (lf 85837127663781805736280084) (lf 12953575583) (lf 1008926177661403294) (lf 3375481))) (node (node (node (lf 40133852209159) (lf 11274616867) (lf 40133852209159) (lf 40133852209159)) (lf 99517145063557) (lf 110514274869385) (lf 2056403)) (node (node (lf 1204243) (lf 16644595832) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 15101206729) (lf 3490073)) (node (lf 118207768879239) (lf 12685107355) (lf 68725718605909) (lf 3457353)) (node (lf 10551816850933027127318) (lf 11806208975238779502624) (lf 59930430971941) (lf 85771570872336))) (node (node (node (lf 92919001325701) (lf 13087604776) (lf 92919001325701) (lf 92919001325701)) (lf 11342766215) (lf 1679555) (lf 16980599003)) (node (node (lf 46731190509587) (lf 136353669906516) (lf 46731190509587) (lf 46731190509587)) (lf 26941055115281) (lf 1531274456545656852) (lf 3227943)) (node (lf 1261021641035644936) (lf 68723570810909) (lf 123709890928845) (lf 3473749)) (node (lf 53328528793617) (lf 1614019) (lf 15570878630) (lf 85772107743256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105563317338136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35736342732817) (lf 55531042054213) (lf 57731139051561)) (node (node (lf 110512261177481) (lf 125355600674856) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663433) (lf 1925327) (lf 2072701)) (node (node (lf 29138736029701) (lf 15772336214) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783081) (lf 990909030104334484) (lf 3424553)) (node (lf 88520954929289) (lf 139101174472891) (lf 139103322218653) (lf 3539287))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (lf 106113677893785) (lf 7822338331541218279556) (lf 1925227)) (node (node (lf 112711552966797) (lf 138550545711156) (lf 112711552966797) (lf 112711552966797)) (lf 876589) (lf 15906611405) (lf 3252619)) (node (node (lf 117108525703317) (lf 138555109113976) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 136903762043033) (lf 3424565)) (node (lf 87421711769747) (lf 1564735) (lf 15101255839) (lf 3506533))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 10134560903) (lf 10134560903)) (lf 55528357437477) (lf 7896134315035445444742) (lf 139104127590605)) (node (node (lf 44531361882121) (lf 14362001475) (lf 44531361882121) (lf 44531361882121)) (lf 7315234853) (lf 12396576851988690042896) (lf 3326223)) (node (lf 47830836387863) (lf 103366241058964) (lf 190221686366234) (lf 3522881)) (node (lf 121508719763613) (lf 12819325087) (lf 193520556802080) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 13422362659) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565637) (lf 8560226109437932765320) (lf 137454121795762)) (node (node (lf 12013707411) (lf 123158724870216) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 14698586323) (lf 3440925)) (node (lf 10671546503) (lf 1548349) (lf 53332555702301) (lf 3260747)) (node (lf 10671579287) (lf 106115691421857) (lf 130307497435301) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 97926090784102505085681668) (lf 15638241449)) (node (node (lf 7379454313395251101828) (lf 138549740404776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920688686960707141640) (lf 5436448837) (lf 208915598639164)) (node (node (lf 46732801187861) (lf 15033262176) (lf 46732801187861) (lf 46732801187861)) (lf 11879702673) (lf 14564384967) (lf 3162411)) (node (lf 119307280490633) (lf 106115557138605) (lf 139103053652125) (lf 3293533))) (node (node (node (lf 13221666949) (lf 116558702215196) (lf 13221666949) (lf 13221666949)) (lf 123708011454621) (lf 1630279) (lf 2056427)) (node (node (lf 17043571204103) (lf 116561118134336) (lf 17043571204103) (lf 17043571204103)) (lf 10994736881380318609442) (lf 5436465223) (lf 3326211)) (node (lf 99516339626117) (lf 1482805) (lf 136903762026697) (lf 3178813)) (node (lf 981886983952621714) (lf 1432179870104240158) (lf 1794263) (lf 3244397))) (node (node (node (lf 13355835527) (lf 117658348077086) (lf 13355835527) (lf 13355835527)) (lf 55528894341157) (lf 57729796874249) (lf 15839592656)) (node (node (lf 82209907429036952849072136) (lf 15301640259) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906250925) (lf 15101206735) (lf 3293461)) (node (lf 10256777027746147745798) (lf 11946737814) (lf 2056411) (lf 3227973)) (node (lf 8117414157133615939732) (lf 1564847) (lf 15101305049) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 15301640227) (lf 84122371432583) (lf 84122371432583)) (lf 1026919682631049348) (lf 647245) (lf 25233924200)) (node (node (lf 14161207443) (lf 136352864600136) (lf 14161207443) (lf 14161207443)) (lf 11745419407) (lf 14698569875) (lf 3408159)) (node (lf 7895918115861830975622) (lf 35738221977645) (lf 105181121517887267174711324) (lf 3211601)) (node (lf 18144022470673) (lf 106115624304800) (lf 1062975421309026468) (lf 116557896908816)))) (node (node (node (node (lf 1089541) (lf 10201423896) (lf 1089541) (lf 1089541)) (lf 88521357631633) (lf 112713432342661) (lf 15638012073)) (node (node (lf 9887797121270329483268) (lf 109963242962996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940892388331913224) (lf 6241755205) (lf 139104999932092)) (node (node (lf 86321931657363) (lf 15301697636) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 123709622509781) (lf 3309867)) (node (lf 972861642219094152) (lf 139101174472877) (lf 9298167940976811278492) (lf 3440993))) (node (node (node (lf 2617319431) (lf 10469859356) (lf 2617319431) (lf 2617319431)) (lf 123708011454609) (lf 118211393167559) (lf 13429720636300764741676)) (node (node (lf 87420906365063) (lf 12885778496) (lf 87420906365063) (lf 87420906365063)) (lf 1532079) (lf 1695943) (lf 3514795)) (node (lf 6641530511650192507012) (lf 169328347742228) (lf 123709622395033) (lf 3162431)) (node (lf 51131384569869) (lf 106115691405471) (lf 14430101663) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 15771877406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 99517413531813) (lf 12101532530700077006856) (lf 15570960560)) (node (node (lf 7674638256168252850316) (lf 1597547) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906349229) (lf 114912724066449) (lf 3408153)) (node (lf 10671562903) (lf 4094124059) (lf 53332555817045) (lf 3342663)) (node (lf 1302559) (lf 35738356260897) (lf 1876195) (lf 3539325))) (node (node (node (lf 110512261111943) (lf 98967321215016) (lf 110512261111943) (lf 110512261111943)) (lf 11745435815) (lf 876623) (lf 16712007896)) (node (node (lf 29138736029715) (lf 125358553464916) (lf 29138736029715) (lf 29138736029715)) (lf 26941189333009) (lf 186923151433796) (lf 3309861)) (node (lf 10330320810210796666888) (lf 68723839311917) (lf 139103053766869) (lf 3375445)) (node (lf 35736342749209) (lf 1597507) (lf 15571108038) (lf 15771762704)))) (node (node (node (node (lf 4630814725) (lf 86871887822876) (lf 4630814725) (lf 4630814725)) (lf 106113677910169) (lf 125908377247941) (lf 128108474212521)) (node (node (lf 95118293082253) (lf 125356405981236) (lf 95118293082253) (lf 95118293082253)) (lf 1044928033423917192) (lf 15906513101) (lf 3162371)) (node (node (lf 117108525670547) (lf 16643981419) (lf 117108525670547) (lf 117108525670547)) (lf 11879653521) (lf 123709622509769) (lf 3244337)) (node (lf 32437673631771) (lf 139100905971869) (lf 1843419) (lf 3375461))) (node (node (node (lf 2617434119) (lf 10603487262) (lf 2617434119) (lf 2617434119)) (lf 303139) (lf 118210990497927) (lf 15906676909)) (node (node (lf 113811198828687) (lf 13422362691) (lf 113811198828687) (lf 113811198828687)) (lf 3288703013) (lf 53331750412361) (lf 3326221)) (node (lf 1237015) (lf 103366241173668) (lf 9150593986187843240088) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 1581247) (lf 1843297) (lf 3408249))) (node (node (node (lf 40134925950983) (lf 12080021539) (lf 40134925950983) (lf 40134925950983)) (lf 125906229469349) (lf 119311039013063) (lf 2056371)) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 123709085524113) (lf 3522841)) (node (lf 14429659287) (lf 16845873339) (lf 53332555767885) (lf 3490121)) (node (lf 10551816850933027127310) (lf 1441187619047702576) (lf 1603340847951945796) (lf 86871082516496))) (node (node (node (lf 110511187370117) (lf 109962437656616) (lf 110511187370117) (lf 110511187370117)) (lf 11745419399) (lf 1794253) (lf 16980598971)) (node (node (lf 46732801122323) (lf 138552693194836) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605713) (lf 119311307530389) (lf 3260711)) (node (lf 1261025489527685128) (lf 95507501207548606221221916) (lf 139103322218709) (lf 3490133)) (node (lf 53330676293663) (lf 1630403) (lf 15168225446) (lf 86871619387416))))) (node (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (lf 53328528777233) (lf 46734143692805) (lf 66527500509225)) (node (node (lf 110512261243017) (lf 11275165736) (lf 110512261243017) (lf 110512261243017)) (lf 26940786647049) (lf 1794243) (lf 68726792364093)) (node (node (lf 46730922074117) (lf 136353804124246) (lf 46730922074117) (lf 46730922074117)) (lf 11879702697) (lf 990910679573102740) (lf 3457321)) (node (lf 119307817394327) (lf 103916399665309) (lf 139103053717709) (lf 3391835))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (lf 123705863938201) (lf 8412634141899923931268) (lf 893035)) (node (node (lf 774704907479523460) (lf 12885450816) (lf 774704907479523460) (lf 774704907479523460)) (lf 483375) (lf 14832738445) (lf 3260675)) (node (lf 99516071190661) (lf 12148170899) (lf 123709622493385) (lf 3473717)) (node (lf 102815008792731) (lf 35738356244511) (lf 1843407) (lf 3539301))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 11208302727) (lf 11208302727)) (lf 29139809902597) (lf 1646665) (lf 139104127590573)) (node (node (lf 44532435656713) (lf 14362894422) (lf 44532435656713) (lf 44532435656713)) (lf 7315365933) (lf 12396644407632502292496) (lf 3522833)) (node (lf 47830433718279) (lf 12819161239) (lf 1810651) (lf 3547567)) (node (lf 103914386137229) (lf 1564859) (lf 1585320401323032608) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 14227767331) (lf 40133852274697) (lf 40133852274697)) (lf 125906229436549) (lf 8560262138234951729288) (lf 991319)) (node (node (lf 14161191059) (lf 125357748158536) (lf 14161191059) (lf 14161191059)) (lf 12819243183) (lf 14295916691) (lf 3490077)) (node (lf 118208171532423) (lf 35738222026805) (lf 68725987057693) (lf 3293515)) (node (lf 7010483411371519295630) (lf 106115557105825) (lf 1062977070778040516) (lf 9664225296)))) (node (node (node (node (lf 1597575) (lf 117657945423896) (lf 1597575) (lf 1597575)) (lf 53330676293657) (lf 97926681079912863791333380) (lf 2040041)) (node (node (lf 7379454317793297612932) (lf 105565196386356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10920940892388331929636) (lf 6241787981) (lf 1711436585126035516)) (node (node (lf 46732801122309) (lf 15772418144) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766697) (lf 14564384919) (lf 3195179)) (node (lf 720660063086346376) (lf 106115557138589) (lf 9298167940976811344076) (lf 3318163))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 106113677861009) (lf 47834058006599) (lf 1941613)) (node (node (lf 25840603766799) (lf 117660629778496) (lf 25840603766799) (lf 25840603766799)) (lf 1433773) (lf 5436465167) (lf 3350935)) (node (lf 117108525670533) (lf 33538661720085) (lf 119311307448473) (lf 3244349)) (node (lf 1286173) (lf 1432179870104141854) (lf 14698602655) (lf 3309933))) (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (lf 55528894275589) (lf 12101532530700077023300) (lf 15839592624)) (node (node (lf 6493974569610265067656) (lf 15302418532) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992677) (lf 14027448465) (lf 3227927)) (node (lf 10256777031044682629126) (lf 12752044182) (lf 1794203) (lf 3293509)) (node (lf 8117414157133615939724) (lf 1564831) (lf 15101304993) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 1925155) (lf 110510650499207) (lf 110510650499207)) (lf 1368103) (lf 630851) (lf 16712007896)) (node (node (lf 7748434236364146507923) (lf 138551887888456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855780697969049742) (lf 8043744303020015894674) (lf 3522847)) (node (lf 1253401) (lf 35738221977629) (lf 123709890978005) (lf 3260753)) (node (lf 35736342749213) (lf 869299194305052832) (lf 1062977070777794724) (lf 117657408552976)))) (node (node (node (node (lf 1409359877) (lf 15771828248) (lf 1409359877) (lf 1409359877)) (lf 106113677910173) (lf 125908377215173) (lf 16712016101)) (node (node (lf 9887797121271134789636) (lf 116560312827956) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 92919941079177) (lf 7315628109) (lf 1139548160517701820)) (node (node (lf 99516071190675) (lf 15772450916) (lf 99516071190675) (lf 99516071190675)) (lf 12953460909) (lf 119311441764553) (lf 3326251)) (node (lf 972865490711134344) (lf 139101174472861) (lf 9298154428528259072156) (lf 3490145))) (node (node (node (lf 4764803079) (lf 15771861020) (lf 4764803079) (lf 4764803079)) (lf 7084274890716363292816) (lf 13893181639) (lf 13429788191944845393964)) (node (node (lf 96217938927759) (lf 15772155968) (lf 96217938927759) (lf 96217938927759)) (lf 1925295) (lf 13893165199) (lf 3547567)) (node (lf 7822122132367603810436) (lf 1387141674136010772) (lf 136904298930329) (lf 3211583)) (node (lf 85835946946058649289785356) (lf 12953575611) (lf 1761439) (lf 3252619))) (node (node (node (lf 1122313) (lf 136350046027806) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 119310502125765) (lf 129757943038128)) (node (node (lf 7674638256168252850312) (lf 1925315) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 15101206733) (lf 3424537)) (node (lf 118208171548823) (lf 4228341787) (lf 68725987057755) (lf 3408201)) (node (lf 86440483642843358226989070) (lf 35738356162593) (lf 1876069) (lf 3383707))) (node (node (node (lf 84122371432581) (lf 105564391079976) (lf 84122371432581) (lf 84122371432581)) (lf 11342766215) (lf 12175328519692063703106) (lf 16712007896)) (node (node (lf 46730922074131) (lf 14227955796) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622097) (lf 186923151433748) (lf 3162407)) (node (lf 10330320810210796666888) (lf 68723839311901) (lf 121510733455517) (lf 3391829)) (node (lf 53328528793625) (lf 565315) (lf 15571108006) (lf 136349106503696)))) (node (node (node (node (lf 9463472261) (lf 10469269532) (lf 9463472261) (lf 9463472261)) (lf 106113677910161) (lf 117111747289221) (lf 16712016073)) (node (node (lf 112710479126669) (lf 12080472116) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881915957384) (lf 14832738501) (lf 3187075)) (node (node (lf 117110136283283) (lf 16644923512) (lf 117110136283283) (lf 117110136283283)) (lf 12953460881) (lf 123709622509721) (lf 3260721)) (node (lf 50029859676187) (lf 139100905906333) (lf 15101288607) (lf 3391845))) (node (node (node (lf 4764917767) (lf 92369580261406) (lf 4764917767) (lf 4764917767)) (lf 319523) (lf 13490512007) (lf 16980484301)) (node (node (lf 927837190414786694) (lf 13423370312) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094042157) (lf 53331750412305) (lf 3162383)) (node (lf 17044108140563) (lf 103366241173652) (lf 9150562459341049888920) (lf 3408193)) (node (lf 85837127663781805736230924) (lf 106115691307167) (lf 53332555735073) (lf 3424633))) (node (node (node (lf 22541666164741) (lf 12885426211) (lf 22541666164741) (lf 22541666164741)) (lf 125905424130181) (lf 128106595147913) (lf 1859795)) (node (node (lf 1812111379) (lf 16913031292) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 14027399313) (lf 3244315)) (node (lf 10671546515) (lf 16845889723) (lf 68725987057749) (lf 3539273)) (node (lf 10551816850933027094542) (lf 1441187619047702560) (lf 1603340847951945764) (lf 9663963152))) (node (node (node (lf 110512261111941) (lf 116559507521576) (lf 110512261111941) (lf 110512261111941)) (lf 1433767) (lf 1925325) (lf 2056411)) (node (node (lf 15944596496389) (lf 123159664394326) (lf 15944596496389) (lf 15944596496389)) (lf 35737416572945) (lf 990910679573217476) (lf 3309863)) (node (lf 1261025489527668744) (lf 95509714816837451367415836) (lf 123709890928797) (lf 3539285)) (node (lf 18143888220177) (lf 1728707) (lf 1908841) (lf 10200834072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249e36b87c10f29 0xc8c1a549298b8a 0xb3c16881c89257 0xedc1e082b8925b) (w 0x1e7e3e7879e876f 0x1ae635c87810a15 0x2a2497c17d0da6 0x42419940a98946)) (q (w 0x24ce3eb87809263 0x1e4c49ac7cf0f99 0x158c2e28689126f 0x19842fb49398c62) (w 0x18e401684269277 0x19ec34884ff0a02 0xd6c0d6493d89ca 0x140249fc1cb03a6))) (q (q (w 0x19e434849418cb6 0x69408d81c89287 0x4cc20c8502928b 0x25260808332928f) (w 0x1bf24a5c1450a15 0xefc15c46fd8f66 0x14e447043b5876a 0x14bc47d43bf8a62)) (q (w 0x20321dfc3bf11da 0xefc40c880b0a5a 0x14e429b88e4929b 0x244429a88ec929f) (w 0x14cc408494f929e 0x14ce4a788191016 0x22e24a7c6790d29 0x254648888570442)))) (q (q (q (w 0x1b9639287c10dc9 0x253a4a9c7cf0e7d 0x1f5c3c849558722 0x239429788f28f23) (w 0x14d429588e092af 0x1f04392495792ae 0x25662db88408e4b 0x10f402a495b9132)) (q (w 0x25761de869a80ab 0x258642c895f8cf2 0x1dda4b1c3cf0695 0x259e3c989658f9e) (w 0x179a4b4c6390bcd 0x1e443c0496b8c3a 0x1e4613c85f88f03 0x1d0c3cbc7990f2d))) (q (q (w 0x25be4a9872292db 0x144a4b8c7230669 0x1f043bc49738876 0x25de20884fe92eb) (w 0x1b0a4bcc6790d25 0x1c9419c46a98d52 0x19da361c3db0e82 0x150c2e146778c3e)) (q (w 0x208c095882c8a87 0x25f618782b892f7 0x174a4bfc4110a0d 0x2940e7498189b6) (w 0x261631c86989307 0x1d9a35ac6b50dcd 0xab423b87150f1e 0x261e13b834c8dcf))))) (q (q (q (q (w 0x4a4c4c31b07d5 0x9541a2498b887a 0x8741e183f0931b 0x154c1b28694843b) (w 0x1c5a0dbc1b9036e 0x14020dcc2ad0d5e 0x9dc1a7471789c6 0xe7434a498f8776)) (q (w 0x264e33e82b89323 0x1b3a4cac3a507c1 0x49444b46cf8f6e 0xcfa4bdc97b0246) (w 0xb2415c49978646 0x266e3e787229333 0x1a6246dc8db0025 0x1ca24cec58d0c7e))) (q (q (w 0x26863be899f8f32 0x241a4d1c4f9066a 0x238a4d2c5230a72 0x26964d288ed0a4a) (w 0x269e3d187b50ef5 0x141a4d4c5e109f2 0x26ae2088589023a 0x4a4d6c6791321)) (q (w 0x9e42fd49af8656 0x26ce1ce833e9363 0xae24dac273069d 0x25bc1f149b7878e) (w 0x1df63cc877c92df 0x1efa4c5c3fd1315 0x26ee3a089b98f82 0xd324dec9650f79)))) (q (q (q (w 0x1c5415649bf8cc6 0x185413d829e8e2b 0x10fc4d7834c9383 0xc6c1f849af84f2) (w 0x211e42380129387 0x26ca4e2c567037d 0xc6c14f49b38646 0x1c9639287d0938f)) (q (w 0xdec4e4c68d0666 0x1f424e5c1010ace 0x1c9434649cd8f82 0x1a324e8c339139f) (w 0x16244bf49d38ace 0x275e041819093ab 0x276617582e507d1 0xf7c4a9c9530f99))) (q (q (w 0x2776078819493b7 0x662392c7250661 0xbfc3f649df8242 0x1c143e0874093c3) (w 0x279620b85ea93c7 0x11aa341c6830cc9 0xcc24f3c41109a6 0x7f43fe49e9939e)) (q (w 0x1d663e0875893d7 0x172422989ed8f2a 0x27c603487d893df 0x1c444f9c7b70d45) (w 0xe6c15c49f5800a 0x1c163e0870493ef 0x1d8a1c4c38913ed 0x27ce23b800513e6)))))) (q (q (q (q (q (w 0x1a324fbc62f0d15 0x1a323e6c6b10f9a 0xc8c1a04937926e 0x191632285e893f3) (w 0xe2e1c5839f0571 0x1ab24fdc2490bc1 0x1ddc27a46ad8d5e 0x27f63ab86af8d62)) (q (w 0x26ca4ffc3290cc9 0x9241474a018236 0x281619482b89407 0x13da503c12d1365) (w 0x13d2504c561021a 0x1ace3e886b30ef2 0x18142f047798d1a 0x10143594a0b8492))) (q (q (w 0x28361d983ec8d67 0x283e2e2896d07bd 0x179a508c9670b89 0xd941f74a138c76) (w 0x276c3464a1583d2 0x12c4321848893b7 0x285e1fe86550c9e 0xdc449bc9370b89)) (q (w 0x1954166864c9433 0x28762f986709437 0xae2337c5190cdd 0x254c3454a1f8d02) (w 0x288e25886549443 0x1d72512c145125d 0x1adc36e475d8f32 0xfc41c983b48dbb)))) (q (q (q (w 0x13d2513c21707e6 0x40c4114a29880a 0x28b64ba87d09457 0x1f4c517c77d09ed) (w 0x4242af83710d1a 0x1a9435180048fa7 0x1a9651787288d47 0x24a40bf4a2f866a)) (q (w 0x195424e86489463 0x18142284a338c9e 0x28de3178688946b 0x5f251cc3650d19) (w 0x13a43414a3b80ca 0x1a0e0358a3489d3 0x28d644a84051139 0xd2a51ec55f09e9))) (q (q (w 0xcf251fc27f140a 0x1adc3854a418646 0x9d613a82b88e17 0xcd20e7c1a7039d) (w 0x1adc3954a438212 0x27d64fa82ac8d6f 0x172a522c2631481 0x100c2f54a4793da)) (q (w 0x1c4638882ac9493 0xae23b1c76308ed 0xe1c15c4a4b8702 0x1f3c36a43878732) (w 0x1d5a527c723149b 0x126c3264a518f3e 0x2956167833e94a7 0x28aa3adc7b50eb5))))) (q (q (q (q (w 0x19c3f04a2b8212 0x191c2f44a5780d6 0x83c101882494b3 0x29764b286d494b7) (w 0x1a7634f869d0009 0x9240bf8a4d12e1 0x1ac43bb84f68d3f 0x25c62b084f68eef)) (q (w 0x1b64383c7b50e0d 0x297e2b085c4949b 0x142a530c2030b89 0x18b450f4a63827a) (w 0x13dc52e8178943f 0x299e52e84f694cb 0x1cfa521c23d1485 0x7dc5124a698f9a))) (q (q (w 0x1b5e3e086d6944b 0x19e434d4a6b8e82 0x29be21185ea94db 0x5fa538c06b02f9) (w 0x18141484a73820a 0x27406a4a758492 0x1ac4391833294ef 0x1b6c4cf83328d63)) (q (w 0x142c3c085c88e47 0x29e607a8178933f 0x141a53dc31901a9 0x1ac53a4a7d8846) (w 0x139c195866494ff 0x4740d280ee9503 0x2a1613c88769507 0x342543c7290665)))) (q (q (q (w 0x14c433a4a8980ee 0xdec08689c88ceb 0xdec0f889369517 0x2a2604c8a88951b) (w 0x2fa1adc35b0741 0xbfc1f140bf85da 0x292e1c68a4a951f 0x2a2a548c4e30a05)) (q (w 0x1cac19a4a8b8ad6 0x1274327472b8e8e 0xbb40604a938caa 0x2a5e30b8670952b) (w 0x35a54cc30b07e1 0x67c3734a9b816e 0x29740bb419d833a 0x14a62948672833f))) (q (q (w 0x5b254ec60f0ce1 0x74a54fc009000e 0x67c27c4aa1813a 0x144a0cfc1eb0206) (w 0x260a551c16309d6 0x101427c49838b06 0x2a9e0b188da954b 0x2aa603580650fd5)) (q (w 0x2aae1c889231495 0x2ab61c183930571 0xfca557c3170571 0x299c0bb4ab1862e) (w 0x1d2e3e5874a9567 0xac4192826b0679 0x144029834c956b 0x38c01588da956f))))))) (q (q (q (q (q (q (w 0x2ae6191833f1482 0x17da55dc4db08d5 0x8c1a04abd8baa 0xcda55fc1270332) (w 0x2b06086833786f6 0xfc41f983b91559 0xae45568a0c9587 0x283656183170616)) (q (w 0x2ac2562c30b1495 0x13442e94ab1871a 0x1e82564c581158f 0x269c2ee47a18f82) (w 0xfcc18b83b48f83 0x187c4704acb87da 0x2b3e03e89de959b 0xd32560c7271581))) (q (q (w 0x2b460ae85130be6 0x2b4e137813d0699 0x64a56ac7b50f45 0xbba56bc1970042) (w 0xee45574ad9816e 0x2abe1f683f30766 0x2b043da87a31415 0xd223d1c249080a)) (q (w 0x27343df47b584fe 0x27360d383628f7f 0x732560c3bd0691 0x18e43494adb834e) (w 0x2b7e349892295bb 0x140a4ccc2e71331 0x28b43444ae18256 0x196434d4a2d89ea)))) (q (q (q (w 0x198419e4ae38bfa 0x2b9e2718ae095cb 0xd32356c6ad0009 0xee45254ae98502) (w 0x35a575c3f307e2 0xf344db4aed816a 0x19e41e6869a936f 0x24ac175834c95df)) (q (w 0x29541a04af18646 0x2bce1ae866494ab 0xd3a3a2c7470e89 0x26dc4954af585ca) (w 0x2be627080d895ef 0xe2257dc3bd1255 0x287c34d4afd95de 0x11c02580ce95ff))) (q (q (w 0x8841da83f09603 0x2c1602783489607 0xe1415c83b91531 0xe1415c4a99872a) (w 0xad41d14b07872a 0x197434d43a3855e 0x2c2e2ea85f49613 0x2bd61dc8af507e1)) (q (w 0x1bba586c0250a05 0x26ec1f046ef8e8e 0xc8c0aa8962961f 0x2bac5628aae9623) (w 0x1a4432c85ec955f 0x9c168826a958b 0x2a601480a895d7 0x2fa54ac04b1529))))) (q (q (q (q (w 0xff4222404b8096 0x11161ff84ee817f 0x1092215c3fb0855 0xfec213442587f6) (w 0x10a61fd8428884f 0x2b9a277c6290c91 0x189c31b46498a36 0x18d631386348c6f)) (q (w 0x103a138c23f04e1 0xfe4219440f87ee 0x94611e82508867 0x94a206c3f70819) (w 0x5944c74253847a 0x270603a89c0931f 0x285a544c2231511 0x121c49e4a178566))) (q (q (w 0x26be1fe89ae927b 0x12546c5671519 0x1a8400246ab8d56 0x1635380048d43) (w 0xab2353c70d0559 0x1c4c156470d8e1e 0x1c3e3b08476855b 0x11da389c76508ed)) (q (w 0x1da423b47618ece 0x15163c3854488ef 0x1baa334c7b90cd1 0x1f3c2a246eb8fae) (w 0x1b6e3cc86da8a8b 0x1b1a374c7470dd1 0x1f2439a46c78e8e 0x1afe3e486be8e6b)))) (q (q (q (w 0x1a9a37bc7c90ded 0x1f2438746a78f92 0x1d1e3e587aa8e1f 0x1c32350c7cb0d41) (w 0x1edc379470d8f96 0x1bee3db86fa8de7 0x1d4a3a6c7b70e99 0x1ecc35d47538f6e)) (q (w 0x1c7e3d9871e8d77 0x123b2c7b30edd 0x1ecc15640058f66 0x1c4e3d98712855b) (w 0x1b8a366c78f0d99 0x1e3c3a746e38f1e 0x1d9e3c787708e9f 0x1aaa3b4c78f0f19))) (q (q (w 0x1e3c3b046ab8f1e 0x1b1639e86c48ec3 0x1af2380c73d0e01 0x1cf439046bd8e7a) (w 0x1cf646b80128e43 0x4a240c4810025 0xfec00943ff87fe 0x1dbe431801287f7)) (q (w 0x4a3b8c8d50025 0xff400943f587ea 0x1006200801287fb 0x4a23dc47b0025) (w 0x21ec0094487890e 0x1e3646780128f0f 0x4a3c7c8bf0025 0x22a400947999186)))))) (q (q (q (q (q (w 0x1ece46f80128f57 0x4a3dbc8c70025 0x232c00947b99012 0x1f2e44980128f93) (w 0x4a3e7c7e90025 0x4424440139052 0x2e00584888023 0xd3a007c00f0911)) (q (w 0x11f449e4489947e 0x1fa612483348faf 0xcc2404c2490bc5 0x180c47348298492) (w 0x105c23548638c0e 0x224e26d887b8c32 0x236a454c99b1051 0x247c005800f0022))) (q (q (w 0x230e3cf85de917f 0x231e0ac815107f5 0x232e0ac815111b5 0x233e31d84d70c99) (w 0x23562ce85a7001d 0x270414e82c904d9 0xd2a46bc27b0c2a 0x26ec1ef48df936e)) (q (w 0x4640948786927b 0xc8c12d83409383 0x21443008848947f 0x23d430088e095cf) (w 0xdc41bb88229627 0x2254300889c962b 0x246c30088ee962f 0xd241e389989633)))) (q (q (q (w 0x184c49d829f053a 0x184c49d4b1b84f2 0x2c7e20185dc963b 0x1754590c2790bed) (w 0xf041f84b238c36 0x25be4b78330964b 0xfb2593c4030a09 0x2c041a64a999532)) (q (w 0xac19e4b0182d6 0x74a19ecab5064a 0x13ea55ac34515d6 0x1584081817f14ba) (w 0x2ca6523845494bb 0x1a6434a82cd1325 0x2cae28c86729327 0xd24120826f051d))) (q (q (w 0xcfa596c3231482 0xae219ec325067a 0x273218ac3150612 0xc5433e8325864a) (w 0x8f414749cd87de 0x5840774b2f847e 0x46c0d2832709d6 0x247c18a87f682c3)) (q (w 0x53c00286d0864f 0x41c07b803d0da3 0x1b740bf817d0526 0xd2a598c70b165e) (w 0x2cce19181690776 0x1c1c3e14b3590ae 0x213259bc66d0f87 0x7a40fb83e90776))))) (q (q (q (q (w 0x2cee2aa84f49673 0x2b4e1478ad302f1 0xeb61d682a7075d 0x5e21d7c5550b89) (w 0x2cfe07b8b3d827e 0x17143bbc7770f25 0x2d0e2d688be9683 0x2d1607882410685)) (q (w 0x13e42f08b478646 0x1a525a4c3f7119a 0xab43984b4b8cfa 0x2d41fd4b4d86fe) (w 0x2d4600286ca969f 0x2d4e21e811f07f5 0x17742ef824b0819 0x9040788ad296ab))) (q (q (w 0x2b4e1918a41067e 0x12841a1802f084d 0x1404282865d0a2e 0x162c09886950d32) (w 0x4cc3d54b5789c6 0x2d6e098850096b3 0x14025aec58712ed 0x16bc45f4b5f8266)) (q (w 0x443d54b618b6a 0x11525b1c00b001e 0x3625b2c06b080a 0x2bb25b3c09900f2) (w 0xf0c1f74aed80de 0x2dae5998a5a96d3 0x28045758b01108d 0x1f741918a41140e)))) (q (q (q (w 0x2ccc4594a01903a 0x1640a1817c9603 0x8f42ef886c96db 0x7dc5b5881c96df) (w 0x1a2c4904b6b8406 0xa42134b718c4e 0x4c40e985050946 0x2dd628b850096e7)) (q (w 0x20944558b778262 0x17c2064b7989c6 0x236a5bdc2950bc6 0x22fa5becb6715da) (w 0x14042d985770b12 0x2dfe09884e30a2e 0x13d2553c16b154d 0x2da45004b8187ee))) (q (q (w 0x2d9c57687b29403 0x21643fc816109be 0x19044bc4b839076 0xa941548302970b) (w 0x2e261918342970f 0x1640be803d0521 0x2e0a5c5c70b0dba 0x7a410181f7041a)) (q (w 0x2e3659988589707 0x1c6a5c7c13d15f5 0x2e4618186370e8e 0x28025c9c05f0521) (w 0xed41f74a018722 0x1a9c38c4b958c82 0x1daa5ccc303172f 0x18da5cdc4c50e1e)))))))) (q (q (q (q (q (q (q (w 0x1ab43a84b9d8582 0x2e7e1fb801b081a 0x5fa56cc3cb15b1 0xfdc3414ba18036) (w 0x58c3d94ba387f2 0x1c8423b4ba582d6 0xef41c783e88e43 0x2ea63138688974f)) (q (w 0x1aba5d5c2bf0d1d 0xda43464bad880a 0x18c63188688975f 0x210a5a8cb510225) (w 0x2dac5d38bb18b6e 0x2e9e0fb820f03d2 0x2e9c2e24bb385e2 0xbc433687c50f2e))) (q (q (w 0x25865998960976b 0x2ede02f810702fd 0x1ab25d0c05f1741 0x92c0bf817d01ba) (w 0xe3c41d4bb9850e 0xe444cb4bbb8722 0x2efe36e87c6977b 0x7725e0c5b710b1)) (q (w 0x1ac1484bc38346 0x1a745dc8b92978b 0x29025c9c7a90f62 0x2db45dc4bc78722) (w 0x77c25780b29773 0x1c7418182a30756 0xeaa360c7390d82 0x1c6439d83030546)))) (q (q (q (w 0x12bc05986bf0d52 0x1a8c06f81db03b2 0x5f40bc805f0d82 0x11c426246a996da) (w 0xc8c1a6447188e6 0xab439d83aa8d7f 0xd5e0ef81d906ae 0x178a360c3bd07d5)) (q (w 0x15b25e4c495092e 0x1e2c5e5c0f701e6 0x2f363b187130d46 0x2dd25c8c2c11721) (w 0x13cc2ee4bcf89c6 0x19041da4bd196aa 0x2e565ca8698876b 0x2f4e1a1865d0d29))) (q (q (w 0x44a5eac1b90f61 0x22d25ebc5550ab2 0x2e7a5ecc92112aa 0x2de44564b9f89e6) (w 0x25864b08bb096f3 0x22dc33c8afd0d29 0x77a5edcafb1176 0x19b20efc2df05c2)) (q (w 0x4f40be8bbf977e 0xa1c2a98bdb17bb 0x2de45dd899697bf 0x154c2aa855917c3) (w 0x15742b28be097c7 0x1640788be3179a 0x5f40bc806b00be 0x9c41484be18aa6))))) (q (q (q (q (w 0x2e4437b8065015a 0x2e740ef87a906ae 0x2f242ef89610582 0x1b643cf86eb0e0e) (w 0x154c5ec86d50da6 0x2ec45de8b8c815b 0x1d343c4856c86af 0x13cc5cf840d01e6)) (q (w 0xeac0d181da8dd7 0x1b7c38e83030546 0x158407b86a30e72 0x2f3c47e41db83be) (w 0x2f3c45546df91de 0x76c36f8bbd115a 0x1bac2f087a70dde 0x3c4236847306ae))) (q (q (w 0x1ac02f805900ca 0x2b40be817917c2 0xd2a056c55317b2 0x2bec5bc41db877a) (w 0x2b409e8bda86af 0x2ed45d98bdf0aa6 0x21cc4aa885e815b 0x23744aa88a68def)) (q (w 0x2ed42a986f7015a 0x1bde21d85f4815b 0xf3c42c471d8c22 0x1d1c5ce8bd08e73) (w 0x1d2e262876d0e96 0x29b23c4c4e30a09 0xd941ef8961874a 0x2f045c8cbd3171b)))) (q (q (q (w 0x11dc5c88920973f 0x2ee400286cb17ae 0x154c1968b9f16da 0x3c412582410e8a) (w 0xa1c0be817f01ba 0x83c33687c70dba 0xf7c1aa81dc9723 0x2db43518711074e)) (q (w 0x11d42578b9f06ab 0x2ed42a985c91722 0x1bbc3a282f905e6 0x92c12087c50f2e) (w 0x5f40bf80dd01e2 0x19b43e386dd050e 0x17225c8c0ad041e 0x2ed45c88b9f891e))) (q (q (w 0x19b43e28797041e 0x1d2c2e44b91815a 0x1e7c5e487c50f2e 0x5f403581790f7a) (w 0x1d2e33687c70dba 0x1ebc5c987691795 0x11cc37585e3173a 0x1ac02f82850e96)) (q (w 0x1c2c36e817d02f2 0x1e7c5e487c71716 0x177a142c66d0f7a 0x13143b68747173a) (w 0x1be413844739792 0xa440bf80dd0d42 0x11ce23985c88dd7 0x1a523a3c3550da1)))))) (q (q (q (q (q (w 0x2f043a5c679171a 0x17242578747027e 0x1bac035847308ea 0x1b743a282f90aa6) (w 0x1f143cb86ef0e16 0x1ef43cf87c71716 0xbfc17982850cda 0x2e842f04285841e)) (q (w 0x2ed45c8828508e7 0x1e7c3e386dd041e 0x2b6056866d0f7a 0xa1633c862f0d21) (w 0x177223ac87316de 0x2b41fb88dd050a 0x19b43de879f08ea 0x178a056cbb50aa6))) (q (q (w 0x1d24181840d0c66 0x189c2ef42858e32 0x18cc15f868a8607 0x10362718b76857f) (w 0x2e8c4608827117a 0x138c0988b2688eb 0x219c40f85e10bc7 0x130c1ab46eb847a)) (q (w 0x154c1ab40cb8196 0xd5c25e845286af 0x25c0658b870e1e 0xfc01c86bb0e3e) (w 0x44c5a886c90d96 0x5f40bf813d01ba 0x155c2b1832d1766 0x1bac3e386c70dba)))) (q (q (q (w 0x1d7423a87bd0f3e 0x157c2b3866d0f8a 0x92c14382bd0aa6 0x25e13f83868073) (w 0x16dc4248bcf1095 0x23da065c5530abe 0x12f4201870f0f12 0xfc06584530d06)) (q (w 0x44c5a886c90286 0x5f40bf80f101ba 0xa1c1258039041e 0x1b742ab8563065a) (w 0x1ef43cf86eb0f8e 0x19b43e2875d08ea 0xe62a9855f0ace 0x1722065c0dd16a1))) (q (q (w 0x11dc1aa8357895e 0x1aee10786ad0da2 0x2072365c02f07f5 0x1c7e424884b081a) (w 0x1aec09f87478b6e 0x1b743a285570ac6 0x1d7423a87970dde 0x157c2b386eb0f8a)) (q (w 0x1ef43cf83030aa6 0x19b43e3820f1716 0x2c9e035817e8edb 0xcb423980cb0eda) (w 0x1f143ae84750dba 0x159c3de879f0dd6 0x83c5c585530abe 0x1d1a3b6c66d0f8e))))) (q (q (q (q (w 0x2dbe2a9855f0ace 0x2dde1b483a707bd 0x1724257c4af03b1 0x37c5b78b770dce) (w 0x5e4035805f16a2 0x158c196876d02fa 0x1bbc36e87450aae 0x1f143ae84750f2e)) (q (w 0x154c2af85670dd6 0x2e2c3de879f0606 0xbe433687c7041e 0x2ed4056803905e6) (w 0x2cce599871e8edb 0xa9c16f82e11785 0x1434e86e1050a 0x1ac5bc8b33027e))) (q (q (w 0x1bac19680cb02fe 0x11cc5a8400588e6 0x14032817f01ba 0x1722002c6eb065a) (w 0xa160be80650d52 0xa1416f82e103ad 0x2de45a88b3301be 0x5f40bc806b00be)) (q (w 0xcb45d38b8b000a 0x1bac37786dd05e2 0x75e2618454800b 0x11d401c876d0009) (w 0x1f143cf875d0f2e 0x159c33687c70f7a 0x2b42af85630aae 0x10ca002cbb50aa6)))) (q (q (q (w 0x5f43b1803f0ea6 0x115422885bf097a 0x145c20188e700d6 0x140436e875d0f12) (w 0x1f1c3e284e30262 0x159c33688f51066 0x24542af85630aae 0xe62a98005119a)) (q (w 0xd42056c39d16ad 0x47c3c6428584fe 0x144c4a38501087a 0x1aea153c4e30a2e) (w 0x1ac0bf80dd01fe 0x245409e82a711ce 0x239a170c8cd10da 0x5e403580f116ea))) (q (q (w 0x1c3a354c4e302fa 0x94c22986f1097a 0x16401f8b8b11ce 0x4f417082a70002) (w 0x20cc2ac85650d52 0x1bbc3ae8797015a 0x1f1c3e287450dba 0xcb417982f90cda)) (q (w 0x2b62a988cd122a 0x94e34c864104d5 0xe445e38bbd0056 0x154c14180ad1166) (w 0x35c05a878c815b 0x214402b821516ce 0x36c07b813f02fe 0x2e2c5a2817e85c3))))))) (q (q (q (q (q (q (w 0xb82370c6dd00b2 0x5fc03588e709be 0x21b448a86bb01ee 0x2142170cbb7119a) (w 0x34c10a80ab06aa 0xd0c26f8aeb01b2 0x1ac07880f711ce 0xb840be817900ae)) (q (w 0x1bbc3cb8bb70dc2 0x1f1c3e287450dba 0xbcc17c866d0fe6 0x2454178828305fe) (w 0x15542ae88cd10da 0x246c2b08833073a 0x281c12940ab8646 0xa0c05588b3178e))) (q (q (w 0x1584419839d0aa6 0x246c05688f51236 0x1a641da89cc8157 0x22cc42887f3073a) (w 0x83c0fb820d1066 0x246c05581e90406 0x1448b85530072 0x2ae00c82908073)) (q (w 0x19b43e287970b89 0x2142129c20f015b 0x2eaa170c1f71602 0xb8405643558582) (w 0x16002803904a6 0x1d242e484bd16a9 0x1ef43cf86e70d4e 0x1c2c59787c50f2e)))) (q (q (q (w 0x1d141f183e106a6 0x1d1a01cc66d0f8e 0xea4171829300d6 0x1d141f0870b0072) (w 0xf8c1ba866d0f8e 0xe633687c70e8a 0x23dc41a85e30bb9 0x155c2b386870072)) (q (w 0x1ef43cf85530ac6 0x19b43e3874507c6 0xa3c5c582708073 0x1cec38686fd048a) (w 0xec43858b2f0e6e 0x1d141f083e306a6 0x1d42170c66d0f8e 0xed65bd82710e02))) (q (q (w 0x1aee125805f0529 0x154c2b384750071 0xe633687c50eba 0x1aac1bf80f31679) (w 0x3ce35387150e5a 0xa545e4806b0769 0x3cc12282c7051e 0x1e7c36e82e116da)) (q (w 0xf841a98b2f0f7a 0x1c2c35d874507c6 0x23a2079c66d0f8e 0x2e2428b80f1164e) (w 0x138c120840309fe 0x189c47b83030bba 0xed623885c885c3 0x1da41da8b9f0ad9))))) (q (q (q (q (w 0xdfc39887330eca 0x6de33c81b6876b 0x1bae271851712e5 0x6cc0d881b71781) (w 0x1ac03283b5036a 0xa841d482e30526 0x1e5c374870b065a 0xf8c1f083530f8a)) (q (w 0x6c633687c70e8a 0x17741b98bd50c6d 0x3cc1fb846f08ea 0xcb401c82e10362) (w 0x1ef43cf86dd0aa6 0x1c2c59787c50eba 0xf8c1f0835306ca 0xe633687c70e8a))) (q (q (w 0x2d3412282c70bbd 0xd4c59787bd0f3e 0x157c33687c70e16 0x4fc1d840f38ac2) (w 0x1b8439a869d02f2 0x1774191872d09e6 0x3cc31382a506fe 0x1ef43cf86dd065a)) (q (w 0x1aec1a98365165e 0x157c33687c70e16 0x184423240f38ac2 0x23bc3fc843b09be) (w 0x3dc27c8403129e 0x1ac02c80650d3a 0xdfc598872d00ae 0x2d2407982a10752)))) (q (q (q (w 0x1e7c4b28553065a 0xd4c1b28b2f0f7a 0x1aec3a283e307c2 0x157c33687c70e16) (w 0xe600280390ac2 0x5f40bf803d0195 0xd02079cb2f0526 0x5e414780f10482)) (q (w 0x24ac1a4813d04de 0x1ac5bc83bd0646 0x1d7435d847501e6 0x1f1c3e286dd0e16) (w 0x154c19685670cda 0x6ce36d81788363 0x140427f8b530a25 0x22ac2718517128e))) (q (q (w 0x10643c441b5915a 0x2ef43d588ad1156 0x6de36f816b02c6 0x1eca150cb591159) (w 0x2efc0bc42c78266 0x4f40db80f105c3 0x6da1a9c06b1256 0x6d40b581630542)) (q (w 0x6de59b8292836b 0x2f74191835104de 0x1b743858ad28543 0x2eec1bfc66d0f8e) (w 0xa52237cb79076b 0x90423ac66d0f86 0x20941ce81311712 0xa5236fc8bb115a)))))) (q (q (q (q (q (w 0x3c4120817f149a 0x2eec378c9971482 0x11be237806b0dbe 0x115436fc75d0f89) (w 0x12f420187018cda 0xf40788bcd0f12 0x2efc2a9817d02fe 0x217c45386bb0526)) (q (w 0x6d459b806b116a 0x6d60d88553115a 0xd4c1dc8aab06fd 0xee455586f086a7) (w 0x154c0da83530542 0x11bc2ac85650362 0xe42a980050362 0x1fac1148b728363))) (q (q (w 0xe3c27185010a2e 0x58405a8798836b 0x6d609881b48543 0xa521a9c9ad1175) (w 0x20921bfc17f168e 0x15842af855306a6 0x157c01c8005076a 0x6b201cc1b10ac2)) (q (w 0xc2c15c41b1842e 0x1ac2f1845486a7 0x80c52d8b79115a 0xa8406b43b5841e) (w 0x238426f831f16ce 0x2d3a0dac1b50fda 0x140427f80d7023e 0x137c18f84e3128e)))) (q (q (q (w 0x20ac3ed882d0a2e 0x15c035871f036a 0x138c0988504836b 0x2dac1c78a408543) (w 0xed40da82950482 0x8342df87c50eba 0x154c0f4820303ee 0x1433687c70e16)) (q (w 0xb944c941b58072 0x1bc26f805501ae 0x4b43d580b502ce 0x22ac0b0839d156a) (w 0x22dc42187e51176 0x7dc10781e914b6 0xc7c5ca4055841a 0x23bc47587eb1092))) (q (q (w 0x1fe418f8b8282cf 0xd4c50043b5841a 0x264431486410cfa 0x7a41418bbb0d32) (w 0x2eec0b383b516d6 0x7a40fb820d0406 0x6d42af8b6500aa 0x16fc33687c50eba)) (q (w 0x2b414185530072 0x1564dd866c8073 0x1aec079416787c6 0x1b74385837e836b) (w 0xed645b8b6286ff 0x1ef2237c48d0d5d 0x1236202866d0d5e 0xf822dfc3190ca5))))) (q (q (q (q (w 0x1b3c0a745e38752 0xf845d782e30e22 0xf45d48b2f0e8a 0x5fc06e870b0526) (w 0x229a0a7c6dd02fa 0x1af43b946f187c2 0x2562498095098a 0x1652249c6270bb9)) (q (w 0x2e12262c503093e 0x7dc5d846bd8736 0xcf415c470d841e 0x1c3638680388e3f) (w 0x2dac1de838f1659 0xe433687c70e16 0x35201cc0050e1a 0xa9a386c0b9099e))) (q (q (w 0x1712396c6a9027a 0x1f143cb87318abe 0x23d439ac20f0cda 0x19b43e386dd0e5a) (w 0x59c1b2894f1236 0x9bc1a84737841e 0x441fe4747827a 0x1d962a985c48ea3)) (q (w 0xdfc03588e70e6e 0x1f143cb816706ca 0x14107866d0f8e 0x27ca002c0391166) (w 0x2edc1d78b6d167e 0x23d45c786a886ff 0x1b744aa891b0e62 0x19b43e287970f8e)))) (q (q (q (w 0x19b43e287970eca 0x27432082d88d53 0x2d9c576878c85b3 0xf44580473789be) (w 0x1435481f710a2 0x12ec23440058072 0x1e5402285c90073 0x251c28080e307f6)) (q (w 0x145c15384ff0dae 0x27d2153c4e30e5a 0x2ddc5db8b6d167e 0xbe417987450dba) (w 0x1aa43cd85c48d53 0xbc432a46a98abe 0x1cb617f87f309be 0x180c2ff88631166))) (q (q (w 0xea41ba89f48ed3 0x2ddc5db8b6d167e 0x1d1436e83e107c6 0x1db62af85c50f36) (w 0x253c53682eb0711 0x16dc428876d1236 0x21b448a89170bf6 0xa9c47a8769119a)) (q (w 0x22cc431843b0bfe 0x5f2153c0050c06 0x4f42e28769924e 0x1dce27185170a26) (w 0x218c30185ff0e59 0x11a426f87f28e5b 0x145c3b9805700ca 0x1f0e1d2869a8ee7))))))))) (q (q (q (q (q (q (q (q (w 0x17143cd874507c2 0x154c39685f50cb2 0x10ec2ff88b3054e 0xa9e00288630c06) (w 0x28cc1c682d31481 0x1a6a396c9550c9e 0x17d418b8659076e 0x1cb648b843b0e5a)) (q (w 0xc5c35e8a930b1d 0x196434d83b70a8e 0x1cb42a987730bea 0x245c2ff85bd054e) (w 0x1443186030876 0x58418f8736854f 0x20cc45988510fe6 0x80c10781f7041a))) (q (q (w 0x218c30182a703d2 0x15643464005800a 0x1ec423b8167173a 0x2e2406586ad06ca) (w 0x17742f082410496 0x115401f84ad0982 0x13c4283840308a2 0x240c4628869065a)) (q (w 0x1d743de89350f3e 0x180c457866d0f8a 0x1b42065c0dd01e2 0x1304228837f007e) (w 0x2edc5b28405097a 0x3743e287970eba 0x1b74035817d02fe 0xfe301866d0f8e)))) (q (q (q (w 0x5fc01f80cb11e1 0x238c2a0806b02fa 0x231443485bd02de 0x19b43e386dd1206) (w 0xfe00289010c06 0x32e32f8b1f0a09 0x2e22153c2870bbd 0xa9c1488241012e)) (q (w 0x18bc06585f704de 0x4c448286110ca2 0x1fbc26f82f1105e 0x1f1c38588af05fe) (w 0x180c33687bd0f3e 0x9bc30885f6812f 0x2e240658241051e 0x25c0b383650d0e))) (q (q (w 0x1c2c2b3882f0262 0x19b43de879f0f8e 0x242204bc603115e 0x1f1c3a280970e96) (w 0x171430188af0cda 0x180c33687c50f2e 0xbcc17c8714812f 0xa9e13f85f68197)) (q (w 0xfc00280971201 0x24244d6882e807f 0x2b404bc55f0ac2 0xfc47889010c06) (w 0x1f143cb8765000a 0x1448086030cda 0xe3c0988996807f 0x24242b3882f06ff))))) (q (q (q (q (w 0x154c04b895511e2 0x25c30180ac812f 0x3c3db40979202 0x1cb648280110016) (w 0xfe0028097007d 0x2ce204bc3b907d5 0x22bc3f7838f063e 0x80c107820d105e)) (q (w 0x11ca002c005007e 0x1b845c48b510482 0x3743ab879f065a 0x1d7c36e817d02fe) (w 0x23c06080d2807f 0x1fdc10a81ad001a 0xac4164847908fa 0x109c25d84c3055e))) (q (q (w 0xbc22a81d104d6 0x2ad45c4803f15d6 0x2364438828302de 0xa8420183231232) (w 0x140428b88ed00d6 0x159c41c813109c6 0x157c47d89070aa6 0x27b422a403f800a)) (q (w 0x1d1c14846e18b92 0x1b5c382817d1772 0x215a39bcb770e82 0x1b9c39b87478b6e) (w 0xf3416d887105f2 0x1cde46c891d08ee 0x1d0436b87050369 0x12f437041b587c6)))) (q (q (q (w 0x158c19188b90e6e 0x1ac15084030aae 0x138c280851711da 0x154c2b388390262) (w 0x6d42af88fb120e 0x1ac01f8365070e 0x4c4280851711da 0x159c47d883909c6)) (q (w 0x247c19685530abe 0x22e4483891911b2 0x8545be403f800a 0x1aa442b8161036b) (w 0x21c426f8b7f11f6 0x1fdc17888d9123a 0x374089473785fe 0x2ca40be817f1742))) (q (q (w 0x1cdc476806b16ca 0x1e6c36e832d035e 0x32c36687950eb2 0x172c3c98935175e) (w 0x2dda3a5c871123a 0xec23accbaf12a6 0x29a41f143b18e76 0x3740d085448ebf)) (q (w 0x44c12584728343 0x1d8406e81a10d52 0x1ac25e817d02fe 0x1cdc3a588ed0c62) (w 0x1b8c49b83771072 0x21c419680cb0d9a 0x1b7448388d9123a 0x24d45d7879f0f36)))))) (q (q (q (q (q (w 0x1448c85c50f26 0x23ec3b687468227 0x236448e887116fe 0xf8c1bb8839120e) (w 0x6862e2879b0e8a 0x1ac0a7876d01e5 0xddc1ba81a111da 0x24d408983e30d76)) (q (w 0x1e4c3a286dd0e16 0x21c419685c50f36 0x1448c88d9123a 0xf844f1829281e7) (w 0x22e401f80f28227 0x103441c403f800a 0x154c2af856711f6 0x1cdc1bb883881e7))) (q (q (w 0x20e20a7c0f3126e 0x1db41bb88fb16fe 0x16dc42b814f07c6 0x1d1446c891d10e2) (w 0x22e407985c50f36 0xfc48c860511da 0x144a01fc005120e 0x118a079c43d02d6)) (q (w 0x11445f84d30822 0x138c2d985130b5a 0x26dc536414f887a 0x249448f86bd0343) (w 0x1c7a01fc005007e 0x1d041ef44738712 0x9fc52545458dae 0x2bec560816b1572)))) (q (q (q (w 0xfc483891f0646 0xedc57f403f800a 0x17f2354c3170616 0x102422846bb8882) (w 0x1c7e3088a928d9b 0x176427a47378d52 0x17664b289350d12 0x22fa3a5c00d0181)) (q (w 0x22e23b6c4c909a6 0xfc10781f7166a 0x109a002c005120e 0xfe2808503093e) (w 0x3423b9c009023e 0x2e42678595042a 0x19f434949538906 0x264633c866492ab))) (q (q (w 0x2db459f8bb70d45 0x26b62b389369327 0x127c4ddc00b084d 0x276a4e6c5010a06) (w 0xf7a4edc56706ee 0x16dc42549e39442 0x138c28c850093db 0x27d62db884893e7)) (q (w 0x1712500c5b710a1 0x16dc4224a0792da 0x2936526817c9443 0x157c5a04a5b8526) (w 0x2aae2b385c494d3 0xd4a55cc55f126d 0x130c3704353862e 0x2b4e35e83b68dc3))))) (q (q (q (q (w 0x1722002ca9d0009 0x144a493c17f124e 0x27f422a4aed8886 0x4c4099801293fb) (w 0x2c7e18f83f29603 0x1d4621a843d0ea1 0x2c02594c4e3128d 0x942304b01823e)) (q (w 0x10ac2304b2d88d2 0x2cc608f85028857 0x74a599c04508c5 0x161c4a14b35813e) (w 0xddc49b4b398c7e 0x2dc06a4b3d8ace 0xe1c19f40b7861a 0x1c841804b458262))) (q (q (w 0x75e03381d68e43 0x178a5a3c4bd0b91 0x2e0446045e385ee 0x2d3e25084269693) (w 0xc02318c9350c61 0x113c45e4b53972e 0x19425aac3f907ee 0xbf41f14b578c26)) (q (w 0x2d8e139834896b3 0x26c6311843b1361 0x17d25b2c2c504a1 0x184c5904b6b8c22) (w 0x26e42ec866c96db 0x17da2ecc7930f2a 0x1a2a50ec5f5143a 0x144405f4b6f86e2)))) (q (q (q (w 0x6b25bac051096a 0x14943394b7981d2 0x166423e859296f7 0x16663cb87c48b27) (w 0x1722296c52d0ced 0x297a5bec20d0986 0x48c19f4b7f8412 0x14de29b86729707)) (q (w 0x2a625c2c6390d21 0x10143bc4a99877a 0x2e1e0ae81928ef3 0x195a5c5c40508a1) (w 0xdec49b4b8d8c76 0x190434c4b8f8ace 0x5744df85129723 0x2e5603983fe9727))) (q (q (w 0x103a5cbc6170ce9 0x3623a4c69d0e92 0xcac3c34b9d813a 0x18f413185e8973f) (w 0x2e8e0fe85c89743 0x144a5d3c5d50bd1 0x2c144954bab89c6 0x12ec3294bb38646)) (q (w 0x9fc5848ac0976b 0x2ee6137834e976f 0x1d8a5ddc2cd07d5 0x138c27f4bbd8de6) (w 0x149c20b84fe9787 0x2f2628a8716978f 0x29123e0c7c109f1 0x7940e54bcb8732))))))) (q (q (q (q (q (q (w 0xd541f141e583c6 0x1754332435586ea 0x6ce0d98728979b 0xb42804bd18666) (w 0x80c52e4bd389fe 0x277e03d89de94bb 0x5e25eac55f1701 0x83c0bc4bd78202)) (q (w 0x14e629c867697b3 0x141a5edc6671189 0x17d25eec12f0832 0x180c2f04bdf886e) (w 0x2f8e051893e97c3 0x2f96008800b07e9 0x11425f3c10d0665 0x2fa61fb83f90c0e))) (q (q (w 0x2f861fb824917c1 0x1a625f5c2d304d1 0x15845a44bed872e 0x8cc11288c9104e) (w 0xe5c34a4bef9182 0x2fce36f866c97e3 0x2fa6035860717d2 0x22f25fac4170a05)) (q (w 0x2cb42154bf792e6 0x2fe631f86908857 0x1e9a5fdc3f713f5 0x12d42894bfd8d6e) (w 0xccc37281ba97ff 0x86c040818e8dcb 0x140424f85029803 0x131626285009807)))) (q (q (q (w 0x2a4a4f4c37113d1 0x7f42e24c058626 0x302617f83e0980f 0x21e2605c57b0a0d) (w 0x26742124c0d8c42 0x30460278512981f 0x13e2609c4d70ba5 0x5f260ac3f70212)) (q (w 0xdbc1994c1780ce 0x306e38c83009833 0x3076271851716b9 0x119a60fc4c908d5) (w 0x105c2834c21887e 0x139c2804c238256 0x2f960078be4984b 0x2f924aac63912a9))) (q (q (w 0xb9c3294be591a6 0x30a62738bf4984f 0x1a42615c5a717c9 0x10ec2fd4c2d8cb6) (w 0x30c608c83f4985f 0xcc2290c5210ce5 0x13ac4b94c3386e2 0x30c60948c30986b)) (q (w 0x136461bc09f01b1 0x23444308b529873 0x2d4e10483de90c3 0xfd261dc0730321) (w 0x308a61ec07100f6 0x146c38b4c238a5e 0x105c5e147178256 0x30fe1d283509787))))) (q (q (q (q (w 0xd341a783291331 0x21e413c829d053e 0x2f92620c8d30c0e 0x179a621c5b30b5a) (w 0x284c6214c458cbe 0x2fcc2284a138baa 0x310e1fb83f917e7 0x9e461e832b0699)) (q (w 0x179a623c60710f2 0x197c5f5c5eb17d6 0x284e5098bda9893 0x97c625c2790539) (w 0x30a2626c60710f2 0x1cc0cb4c298232 0x291e5238b54989f 0x12225aac15d17b5))) (q (q (w 0x2f52628c8d3136e 0x26f646e866d137a 0x182454b8a1311b1 0x314e078818e9427) (w 0x314a620cc471881 0x25943f384f90462 0x2fbc1d286f0988f 0x13c40c7834f03d2)) (q (w 0x2fbe33c8b848de3 0x2362629c5310ce5 0x19b262ac667153a 0x31663cf8c578f7a) (w 0x2a4262dc60317c2 0x317662a88c50a36 0x161c4538a1911b9 0x154c2a38be5077a)))) (q (q (q (w 0xd3c0cb84ff03d2 0x317461880530092 0x19242898891096a 0x23140ae851b09c6) (w 0xef41a7464998aa 0x2fda5f2c2791433 0x259462b4bf78c02 0x21c5f0887898bb)) (q (w 0x310c3de88bd0f3e 0x26cc02b88910cda 0x3c446e8827032a 0x2d2427c8bd50ac2) (w 0x5741fb8bf718ba 0xe2c4134c5d9182 0x158446e862f0d2e 0x2d245ea85dd0aa6))) (q (q (w 0xfdc46989650f3e 0x21e262fcc571182 0x318e3018c6184f2 0x26fc1a582eb18be) (w 0x57462e865b0cc6 0x22444d9882685d7 0x2f842b080f111ba 0x1e7c5a484f917aa)) (q (w 0xfdc33687bd12ca 0x31844dfc6011182 0xa6417886f09693 0x13e42f080f10482) (w 0x1ef43a289650f3e 0xcac61e866d0f8e 0x26fc5a48879069a 0x1bc630088c107ee)))))) (q (q (q (q (q (w 0x19241758523117a 0x233462a88c502ba 0x2dec46c46499426 0x192662a88c50c92) (w 0x26fe32485371191 0x17fc4668bfb1819 0x199c2d188c49427 0x26fc46c86491192)) (q (w 0x26fe2be84fe8c93 0xd025a4c2790699 0xb40ca4be18256 0x1245c94c0d804a) (w 0x30c45ed8b93808e 0x315a61ec193032e 0x277419c4c559152 0x1d5c22886b700ae))) (q (q (w 0x284c45488bd0f4e 0x14c433a85ff0c3e 0xfe41248c5b11b2 0x19d24eec5d707ee) (w 0xbc41ee4a138c42 0x9e41a7829b074a 0x1d143cf85e10482 0xfdc33687c70f7a)) (q (w 0x1e44330834c98bb 0x318c45e8419135e 0x23643098c5d0c02 0x19244ee88791426) (w 0x4ac52a8af693bb 0x229c4ee88910646 0x1c461849dd91a6 0x14ac1198193032e)))) (q (q (q (w 0x209c546884498bb 0x30c40928891131e 0x1b843f3498f8256 0x21c04081e9117a) (w 0x263c0ca819300ae 0x231428d84e317ee 0x236462e88c90cce 0x24da370c3f71426)) (q (w 0x894413856703d2 0x30f44ee82331192 0x2f6a4c7cc5311b2 0x23644c789dd8a36) (w 0x8bc046498f98a6 0x6540c98b9308b6 0x316c448408d981a 0x1b8443c808d0256))) (q (q (w 0x277427185130c92 0x22444bd89968dc3 0xd94278837106ee 0x199c37088c4951b) (w 0x2a344538c5311b2 0x182446646e1931e 0xccc448498f8dc2 0x1adc0ca80f10256)) (q (w 0x19b462187c700ae 0x2fde3248417117a 0x23345cb89dd11b1 0x31045fb89dd8dc2) (w 0x23643248417117a 0x1b844668a8d172e 0x130c523498f931e 0x232441387e70ace))))) (q (q (q (q (w 0x7a41198225045e 0x192420b88bd187a 0x1b844668b9711b2 0x31023f3c98f114e) (w 0x27743f3498f8bfe 0x22f45cb88d9131e 0x192437088cd082e 0x1f9e07883328dc3)) (q (w 0x250c250859d1855 0x1b8446e86490afa 0x1b8453688dc93bb 0x191c2ee88cc948f) (w 0xf7c1b286970c5e 0x26dc1e7884503fa 0xfdc4698a47074a 0x1ef43cf87c70e8a))) (q (q (w 0x19e433689dd1192 0x171234bc6e111ba 0x154c2c588270412 0x23243e287970d2e) (w 0x1b8446e866d13ba 0x209e5dd89788d2f 0x237434b895f114d 0x314c46c46978dc2)) (q (w 0x26bc2fc46978d2e 0x180c1a688790cc2 0x105c20c88cd18c6 0x19d446c898f117a) (w 0x1a5e34b85ff0c92 0x284c46c46e196aa 0x1ae43ce48458dc2 0x17fc422887917f6)))) (q (q (q (w 0x23644fc86751122 0x30c421188cd0dc2 0x54446388c50d96 0x1a5c09e815d02b2) (w 0x2f6a33ac64907f2 0x1a5e54e88d90876 0x1a5c21284990ca1 0x19d42fa8c510592)) (q (w 0x19242f288c70baa 0x1a462387bc8bcb 0x263c621866d00ae 0x230454e88d907ee) (w 0x2a8c5ed43f78cea 0x14d42fc828107ea 0x23641fb88bd0d2e 0x192446385d5153a))) (q (q (w 0x23142918c348d73 0x17e414083f50cce 0x192446385d50d2e 0x26f234bca9d11b2) (w 0x22f4212898f0c8a 0x175433a88c10d2e 0x23242f28649118e 0x179654e88d90d72)) (q (w 0x17542f28b2110f1 0x106c1fb88bc8bcb 0x940178c4b10f2 0x23721fbc6490bca) (w 0x25946288bd514b2 0xfdc464866d0f7a 0x31342ea86751182 0x2a7446c841b117a)))))))) (q (q (q (q (q (q (q (w 0x19242f28025005e 0x182454e88d916aa 0x147c37888c887ef 0x19242238429181a) (w 0x5741fb88cd0cea 0x2a7446c8667118a 0xbac2d188c88bcb 0x23142f288bd0a46)) (q (w 0x2a7446c86750cce 0x9c2175c3f7119a 0x6ac07743f78df6 0x18f42f441ab89da) (w 0x17961e7835089db 0x19161758be9100d 0x192630a807f0539 0x118a33ac37107bd))) (q (q (w 0x443cc469780f2 0x1ae647c800f0016 0xe1c192c3c90649 0xc6418682b9143e) (w 0x160c04f81ca8793 0x1b86182897c8d97 0x1a641c583070c9d 0x28240f88a108de3)) (q (w 0xbc134479d8ac2 0x25f62f382cf108b 0x1f724c7c5d50f21 0x27aa4d7c21103fa) (w 0x43c35649bd841e 0x157c35749dd81fa 0x3c00887b893d7 0xae24fcc8170016)))) (q (q (q (w 0x1a5434882d506b2 0x284e0f58bd69423 0x291e01580210531 0x296626181fb0b91) (w 0x263a546c12714a9 0x15ec4bb498f8c1a 0xcc4162868e92ef 0xb1649a899b06f2)) (q (w 0xad615782b50741 0xd221d0c23d1865 0x15140bc4b5584f2 0x291e1658a468a8b) (w 0x19c25b1c3b916c5 0x5742894b978c42 0x8f411f8bc49777 0x261e0b58986978b))) (q (q (w 0x15125eac66710d1 0x217c41e837703de 0x2b0409e8165074a 0x207c140834d0692) (w 0x3c409581310ffe 0x26dc5824bd78646 0x21bc5eb8a5515ee 0x58c5ea4b058646)) (q (w 0x1dbc08f8a5515ee 0x21c4191886f160a 0x2cdc5e24b05953a 0x2c165828866966f) (w 0x21c2594c5171651 0x2f525e2ca9d0cce 0xae450f89ff09c6 0x26dc1a485f104fe))))) (q (q (q (q (w 0x21c4191886f14aa 0x219c5828133153a 0x8f420285e08be3 0x2c14304886c960b) (w 0x219433687bd0f3e 0x2a7443885ff0c22 0x2b7423945f18be2 0x21bc57e8aef0d7a)) (q (w 0x184c2f888730cf2 0x17c60ae8bd488e7 0x2f5608b81270edd 0xa725ebc3231691) (w 0x26da5edc25b0042 0x1dbc022829d04aa 0x11cc437834717b6 0xc8c5eb8b5501c6))) (q (q (w 0x9dc074816c97d3 0x58c51f876e97ef 0xc8c4c38be9069a 0x2fa65e2886904f2) (w 0x251a5fdc1ef07bd 0x9fc55e4c0d8a5e 0x30ae1e68348957b 0x1c744344c3184fe)) (q (w 0x180c43685d50cce 0x2fa442d860710ca 0x2f52619ca9d10e2 0x2f56191834d0502) (w 0x217c1ef8365067d 0x217a61ec1e9045e 0x30f43ef82ff15f6 0x24ac1d28bd5031e)))) (q (q (q (w 0x15c59787450646 0x19b43e3870b0522 0x8f411f8a9d10e2 0x17c45f4885b1866) (w 0x1c722f8ca9d10e2 0x14742354b2f8baa 0x1784435840309ba 0x21a4597886d000a)) (q (w 0x19443287df178a 0x15c2f887ff166e 0x1ef4385879f0522 0x8f411f866d0f8e) (w 0x216c2398a9d10e2 0x5fa11fcc3317d2 0x2e4c0cb447380ca 0x17c631f897889bb))) (q (q (w 0x1dba3efc6630681 0x2e4e005800f0022 0x10925eac2550535 0x157c27b4be98942) (w 0x30f60ff817e9867 0x21724e1c3bd1385 0x14121d0c23f0742 0x7dc2e24c41882e)) (q (w 0x311e11483ee9887 0x2742626c3290691 0x8f41bd810d0ad6 0x260211ec23f10ba) (w 0x21c29d49818a6a 0x28a24e8c193031e 0x162c40f49a7934e 0x31461b2836f0d2a)))))) (q (q (q (q (q (w 0x217262dc65b0a09 0x29b2628c23f18a2 0x3144320885f076e 0xd94437867912f2) (w 0x317625985d298a3 0x317e26d85270ba5 0x1ffa582c6051609 0x2cac4334c6196f6)) (q (w 0x8fc521885c98c7 0x2c143d386b718c2 0x185c30f886d10ca 0x216c5e288690ce2) (w 0x2f144348c63172e 0x187e2af89c8847f 0x30d23d3c86f1725 0x126c3d3485d82a6))) (q (q (w 0x286c1e685b31422 0x19e453681a10b5a 0x1e9e5e2886910de 0x216a521c02f0849) (w 0x180430188651362 0x8fc4388bc510d2 0x25ce29189729727 0xf7c5828c5110cd)) (q (w 0x1f1c3de87450f3e 0x219442f81fd0cda 0xe941de885b10da 0x1824308886b107a) (w 0x168c2db8a6d0c26 0x8fc4388bc510d2 0x26723d3c7a70bfe 0x1e9c439483d872e)))) (q (q (q (w 0x216c30388648f4f 0x2e4c4368b23165e 0x21c45e288690cda 0xe844cd87bd047e) (w 0xca41a943a18f4e 0xef40ae83f10696 0x21a41d0885f10de 0x4a4262486b978a)) (q (w 0xcac2d680530ede 0x5741a7834b0a26 0x21a428d84e3077a 0x207c11e8867178a) (w 0x1a144358233044a 0x8f61d0885f0f4e 0x219442d8607166d 0x2f14434871d16da))) (q (q (w 0x1a6c32c823f10e2 0x217c11e87ff077a 0xbac403423d8742 0x2f0a175cc15047f) (w 0x14bc61443a18a2e 0x1e9e291885c8edf 0x1b2a3ffc5271125 0x15d43eb46cb8456)) (q (w 0x18c62b486308faf 0x235a2f1c1f90bc5 0x8244ed4807800e 0x53e28b814e903f) (w 0x1bc242dc47912a5 0x139c3b946f18c26 0x201e03a88068ee7 0x11ba39bc47f0e6d))))) (q (q (q (q (w 0xf345db446f891e 0x2360ae808c90bb 0x21644580850fed 0x217e2aa855d08ed) (w 0x219655489f11015 0x1d22433c40513f9 0x127c5214749847a 0x13e44ee885e90d3)) (q (w 0x1782435c23d1452 0xe6c34c486d97fa 0x9dc14e439b8c82 0x1844233427780e2) (w 0x34003813a90df 0x115e22b850090e3 0x8f434e86c90221 0x54c08b81928223))) (q (q (w 0x1b260f889ac8d3b 0x24423c0c7810a15 0x224e47f88738cce 0x242246bc66711fd) (w 0x20724a9c82f135a 0x1f6a4d6c7dd040e 0x26b64d681f103f6 0x2b024edc515137d)) (q (w 0x82c5ac49f184f2 0x1a5e20c869693fb 0x5f2521c65f0a09 0x1712554c14503ea) (w 0x672582c5c9091e 0x8f4350419d847a 0x1ab611e86ac8d43 0x1aaa351c23d0d45)))) (q (q (q (w 0x8f438a46ab847a 0x6e611e81b88e2b 0x1a9a388c23d0e21 0x8f415646a7847a) (w 0x1b4611e86d0855b 0x32a373c23d0dcd 0x8f45cc40cb847a 0x2d3611e8b4c966f)) (q (w 0x2d424c9c23d1325 0x8f44ee4b51847a 0x27762a385ba847b 0x2d6617884bb0cad) (w 0x241a5b6c4bd0dcd 0x203a5c9c8190a36 0x14c65c985190a62 0x2e4e08a812111b5))) (q (q (w 0x1c52389c7130f15 0xbf4373478b8d56 0x24ec1a642fd9736 0xb4c16486509733) (w 0x236c03881969787 0x1f224efc9df1196 0x243c008800b001e 0x18fc269864c978b)) (q (w 0x12f4217844e97fb 0x2aae1048aaa982b 0x2b4e40b8ad314d9 0x1a4c34c867b0b21) (w 0xa7c011829a8d27 0x30d632e86909853 0x3146119851f0ba5 0x318616b82d503a5))))))) (q (q (q (q (q (q (w 0x318e331815d0695 0x17e2132c2650bdd 0x275a632c27b0886 0x37408849d78a46) (w 0x237c1398a048223 0xdbc5f34a05869e 0x319e2af8c0697cf 0x2412395c72b0f8d)) (q (w 0x1bde37b8c698cce 0x154c2af86991245 0x18242fb4c6b8c52 0x31be124829498db) (w 0x18ac2fb80530be9 0x31ce091881698e3 0x66263ac15d0699 0x5f20ccc19701c6))) (q (q (w 0x4240bd4c7783e6 0x31ee08c873c98f3 0x18ac31684e30cc9 0x10b45314c7d8646) (w 0x23aa531c5fd06a2 0x18b434d4c7f8dee 0x21142f34c81877a 0x18a415988458bd2)) (q (w 0x4840c74c838c56 0x321e270864c990b 0x321a50ec62b1439 0xadc15983210c52) (w 0x143405f4c879902 0x18ac63886f7090a 0x17d237bca1d123e 0x199c48f4c898c56)))) (q (q (q (w 0xff2646ca1d1917 0x88c0c88121022a 0x29b41bb8922991f 0x8241f083e3074a) (w 0x205c0ae8c8f106e 0x1c2c149805700d6 0x181c33687c70e8a 0x3234482843b11d6)) (q (w 0x1bdc2fb8c7104de 0x247c643890f1912 0x22dc178862b143a 0x320415983211112) (w 0x2c3c33646f7856e 0x243c1d28209143b 0xbc431685a30d36 0x1bdc307891f0bfe))) (q (q (w 0x11d2587cc81116e 0x2b4223ac8a10492 0x1dc1fe84eb0656 0x5745878837191e) (w 0x320415b82b30642 0x11d2275c4430dee 0x11d648b82f1000a 0x1ac23a85a3121d)) (q (w 0x17fc44484eb102e 0x247c304861111d6 0x13ae28486f70c1e 0x205c47c84050d05) (w 0x11d2341c51f0a2a 0xe74491447580d6 0x157c63588a1106e 0x13e427a886b01f6))))) (q (q (q (q (w 0x130425e84770d5a 0x113c59d805d00c6 0x146c47c840508a2 0x1a0c4878475102e) (w 0x1ef43e289650eba 0x189421684eb0cda 0x23ac2ff888911a6 0x247c30489170c22)) (q (w 0x18e28486f70c1e 0x10141b28c6b0d5d 0x2f841d288f907ba 0x92445083230696) (w 0x1d14385828f0482 0x205c3e387bd02ba 0x22dc17884750cda 0x3ee28489171902))) (q (q (w 0x1cf441b8a951511 0x147c5518b0f0b4a 0xa043258321090a 0x17f413780fb121e) (w 0x183c48f862b00c6 0xacc304861111d6 0x1bdc2ff82b71902 0x1ac0db40fb9112)) (q (w 0x17f413780fb102e 0x2224178862b00c6 0x247c30888eb0bfe 0x247c63486f70c1e) (w 0x2c82031c6f70c1e 0x31cc41b40fb8c56 0xace27189da836f 0xade2be84e317a5)))) (q (q (q (w 0x18c07dc61301f5 0xc860948c7a80c7 0x6e21cec3230691 0x11a223ac36706da) (w 0xdd437344858106 0x1216291848489d7 0xf822d2c40513f5 0x8240db4625841e)) (q (w 0x156e2ad8688836f 0x31a2325c62d0f85 0xdc456f46838b46 0x18b6314862d06ca) (w 0x3042344c9b90cd9 0x83c0db46f780a6 0x1f0e19783e2836f 0x234e03186290c9d))) (q (q (w 0xcca4edc2410671 0x183c46949fb8d4a 0x1774528844e91a7 0x2b4650383e294a3) (w 0x177256fcc81116d 0x1e2a587c5e116ca 0x1a9c3d4478b857e 0x2d9635580ca9643)) (q (w 0xa52608c0cb07c5 0x2a0a122c24505f2 0x2a0e273832b02be 0x82c48784e10fe9) (w 0x192c1f04c69841e 0x31a427087f505fe 0x1d1403186290ca6 0x17244874c6b8f8e)))))) (q (q (q (q (q (w 0x19b43e2879718d6 0x193c2ff88d3123e 0x18a43298c690976 0x184c4444c6980c6) (w 0x18a4031864f18d2 0x172a40bc81715be 0x2b7e2608455092a 0x1a0e4698683123d)) (q (w 0x18402d86a10e35 0x51c356471b8602 0xdac3454c698282 0x19d6107867498d7) (w 0x172a530c56714c1 0x234c6454c718aba 0x31ee012850698e7 0x17ba53ec12f14f9))) (q (q (w 0x194a22fc45f08b6 0x1a0c4874c8189c2 0x172426187f48d07 0x321603d8c84921f) (w 0x11c03b81610e79 0x63c42a88370fea 0x7f41048211036e 0x6de341881703d2)) (q (w 0x248a39ec93d0cd9 0x6dc39e49239366 0xc8c495834d074a 0x205c0ae88d3123e) (w 0x320a49ecc73120a 0xcc412489170c12 0x228433687c70d6e 0x2224469891f127a)))) (q (q (q (w 0x1f9c6004c83916e 0x84435b88550fea 0x19b439e87c703fa 0x31cc482815d0d06) (w 0x320c40b88d3123e 0x22dc49e88a10c96 0x148c22c85128c97 0x146c012842488b3)) (q (w 0x205c23f8193031e 0x7a4117890e884b 0x17a422c88eb084a 0x90412489170bda) (w 0x1e5c199833101e2 0x19b43e387c50d6e 0x234c48f862b0c52 0x31cc4828683102e))) (q (q (w 0x318c49588a10c96 0x31cc482881702ba 0x14442fe44259112 0x89452f883688b3) (w 0x11fe341881703d2 0x109632583bd0849 0x5742128be50c95 0x10966398905102e)) (q (w 0x20dc2af81231245 0xd340db8a5f0b8a 0x57463e832311f2 0x1f143cb8683102e) (w 0x19b44508c73120a 0x282a0dbc8d3123e 0x192e3cf8629880a 0x22dc0db862d0849))))) (q (q (q (q (w 0x178c25f86e6836f 0x101e20384fa8c5b 0x11fc27dc3bd07d1 0x18c33687c50f2e) (w 0x247c0db842506ca 0xc8440b406391a6 0x7a43b285068643 0x1bdc1908193011a)) (q (w 0x138c3418a190a26 0x1f143cb88170a36 0x234c48f81b70cda 0x31cc482806311f2) (w 0x18c0ae881680c7 0x6dc5f28c73120a 0x31cc482881702ba 0x2362af8bac80c7))) (q (q (w 0x2f9a0dbc2111811 0x259450443218d6e 0x22243038c7e884b 0x247c03185ff0c56) (w 0x1a8a031c0fb11a6 0xf3c53640fb821e 0xa5416e827088ff 0x2dbc45a462b8522)) (q (w 0xdbc19c46838c4e 0x10bc23b47e78492 0x51c0a08c690e92 0x93419c43f987f2) (w 0x2c44427424d86da 0x1fd60318af68e93 0x205e30884db08c1 0x1f2241bc0cb07b5)))) (w 0x2a3452a8281022e 0x215619187f5069a 0x444c61108c1 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(28,8560262138234951237713),(31,68916741670855888258367620),(37,113260906021007),(42,21542936680),(49,235),(66,9150490359409638965264),(70,15385147562959034818633),(74,24483625863555102978187268),(75,106115489988783),(84,108313439240333),(85,89464347758918367367462917),(86,544992736026787872),(91,7674633752569565028492),(95,963883583378350214),(101,14905446628855839596585),(121,972895731106521223),(125,119989023840511190087385094),(136,163423802254450953630540414980),(137,257511175503540295367743766536),(167,9150553451591300604024),(176,968373436358566035),(179,4464580475937112850464),(204,972865490711109768),(206,2150128559605231334346751075393563),(207,25692182563632427506515976),(208,16980459692),(213,8080475631340185878675),(216,65893578449967793822720146),(217,1391629878721429524),(218,5030552625516973389041000359534712),(219,11806353092076256960529),(220,1842030525603495980),(231,66497856896837421320347788),(235,99135754568056224505602065),(237,12953469078),(239,10551758312384275669014),(242,8117283551094752051340),(270,106114684543129),(286,15089819494550180372486),(287,548888),(290,89464348029149190027550728),(294,11363649248705133256724),(296,10773132750418941878276),(297,4464580493531446517785),(306,8707908163811694452869),(312,161631296610310),(314,1053944578930188455),(315,1044928033289609351),(322,104465551450262),(336,8117535783463230546077),(339,15571108015),(342,1806001728584532012),(345,1139534415213011140),(346,1135012671898681519),(347,9335065929974877429893),(351,1711436584655921197),(354,1878069770264682541),(355,76170185763930494244798588),(364,76471494859125663271723153),(368,4464580457792821968916),(373,186922681524277),(382,144294679032498808326202026140991415001134),(385,1603340298196131876),(394,1053948428160475281),(400,1950105372258115613),(402,9224218816401206665373),(403,9150454357554480742416),(411,11363757328497979400212),(414,1026924081684324520),(425,128655813984433),(426,114859759342597481028755488),(427,1585320400450224143),(429,9298023808193998979227),(447,117110941851805),(451,1053946228801650845),(452,1139539361270243502),(453,1139539361270186141),(461,139102986346669),(462,12752167078),(464,1031445275377049801),(465,1135011022027219100),(470,174826644299806),(471,1585320401255964704),(472,1801474489457164318),(474,981897982156210240),(475,128655814025388),(479,977365239832674376),(484,8633891475346074869905),(506,80273342496835),(507,218256145440774),(508,17614299407966004495187798652459606020),(509,108311694327940),(510,109411205955716),(511,116008275722372),(512,124804368744580),(515,12544200348022356475909),(518,8117535783463566090397),(519,11953940561512800755716),(530,1878054376632131613),(531,1026932878649892996),(532,1026937276696404100),(533,574473094970082798742581878982),(537,1468220762757849094),(546,981902380739747986),(555,66498779337646440900501652),(556,124259243704471),(559,8707894637619850805385),(567,229253879308365),(568,1513259508011958288),(569,10330361346455935025169),(570,15089914069593136472110),(571,15053020595190753755202),(573,112709740839044),(575,2072735),(576,113809252466820),(578,70125630574459423940616337),(579,120406322233476),(580,128655612543126),(582,4464580495730469937225),(585,1603340298196131908),(599,86441184830787891767754774),(610,623989487689483388551901184148),(622,7969961801733610061959),(628,1017933926738911410),(629,20771337592410081520240230993746149422),(630,1044961022799356068),(631,1135037413527748780),(637,106115489988768),(656,16711868617),(660,16711950549),(662,16711852233),(664,977398225181523992),(665,977347096280104984),(667,16711950489),(668,16711753881),(673,12986944727088527310875),(674,19647332235236435579551764),(685,1711436585126027349),(713,1135030266232471708),(716,3088737),(722,107598235323379624643567657),(735,129756332138641),(748,13023964332519596982357),(753,1441187618040832017),(754,97867676246166),(760,16980222140),(783,4612122914324513988628),(786,11806353092076257017881),(788,13134536690777708732457),(789,89471357805394803795492870),(790,3568263527607189246879915393821370851401130001),(792,1878069770868924493),(794,1639370194458083372),(795,1639378441399271468),(802,66525352976425),(804,905316444975431813),(805,15385039467770274029609),(820,27112964182),(823,136904768676053),(826,96718677692073663508422681),(827,16711876809),(833,1711473419906539573),(836,28253823080),(841,76473265962750964663812252),(843,65289853509024612403519621),(846,7969961813278951940243),(847,30527332484806378459922440),(848,1769950938648330244),(849,1787965337157812228),(850,169880721203220),(851,1751958533056086060),(852,15705055409),(853,1823994134176776196),(854,1842008532686258180),(855,229254349103172),(856,229252201357332),(857,1715926989540073545),(858,3514653),(859,3547445),(860,981901280825409620),(861,124259244040358),(862,16980025517),(863,12148064406),(864,12953551024),(865,160950945671151468505186172948),(866,3350799),(867,3547409),(868,563003283762044957),(869,8301958157414907936913),(870,99135754586070623149162501),(871,3252503),(872,25994340227052891329839108),(875,3449113),(877,3514649),(878,3547417),(879,3088713),(880,1053948428160475305),(881,3318043),(882,27807507699133690547486740),(883,262470492037476332793191841836),(884,3547421),(885,118211795820694),(887,3547423),(888,9335115479466718339229),(889,3252517),(891,972895731106242695),(893,3252519),(894,3285287),(896,4464580484184322637832),(898,3449129),(899,3481897),(901,3547433),(902,7637744768021773295756),(903,14352044320389790793794),(904,1783483730447679532),(905,12876304794493026664514),(906,1819512527466643500),(907,990910129817165977),(909,12130544221903226470881691335905116169),(910,15168364745),(911,13758963888),(912,17614096554156082120596519043035627536),(913,154485410668564),(914,209460992057380),(917,207261498900500),(918,981902380337037398),(920,1585335794821406752),(922,37783396443450692686323737),(923,13758963905),(924,138551283908638),(926,4464580475937247166496),(930,3547457),(931,136353871233054),(932,1008905832601747486),(933,927837191354343567),(934,3252549),(935,3318085),(936,70730204196258027646017668),(937,3252551),(940,4612100385331193577503),(941,3481929),(942,3514697),(943,4612100385331260817440),(944,14942340130748496445506),(945,14610298737421724516418),(946,193528878342176),(947,3318097),(948,1589788262325731336),(950,1117012568382709880),(951,1031441426146336915),(952,80273342496875),(953,8412688192242479177875),(955,194069977014292),(956,4612140932572992053308),(958,3514709),(960,194069641347094),(963,756685010740740136),(964,990910129817288852),(965,517249969057446105599272303691146228449284),(966,1026900988382969956),(967,900800198816596040),(968,127558517047465),(971,3514721),(972,954843394345042004),(974,436895896656142365),(975,3416421),(976,3449189),(977,37782658488106155097006109),(979,118210990121107),(981,864771401797632064),(985,1134987379439861884),(986,12752142511),(987,963850593599782998),(988,684627416702812184),(991,3121529),(992,3984965149813551693844),(993,96716463884617087231197205),(996,1008886589873487968),(997,810728206269186100),(998,229256563753020),(999,657604719426961424),(1001,4612122914324849532953),(1003,1139531116745236680),(1007,116010624778388),(1011,93091014645392451370721300),(1012,1387164214124421140),(1018,12148113558),(1023,1031448024021803144),(1027,1026931228040044679),(1028,107598382910851808959569961),(1035,1013428676904665284),(1039,563003284097843229),(1043,1139516821349040301),(1044,1387164214594281513),(1051,8194885793539350070424046468931616),(1054,139101979811997),(1058,71335183677961894102401192),(1059,711649014467035166),(1066,1008905832602189920),(1069,623989487800123290906336002184),(1070,1581231),(1071,123314344747336099095494722),(1072,20251647521559262446026768),(1073,1026930674324283433),(1074,900803498021822473),(1075,31435797966661148203360264),(1076,995412079304810661),(1077,462801633332184016474497205829285567700998),(1078,1391669466240679972),(1079,972888033719779464),(1080,954862087519248519),(1081,136354475016279),(1085,8449581680390435315848),(1092,972891882211819716),(1097,136354475982944),(1108,1878056573977665577),(1119,1117012568181407864),(1121,1878060425221546020),(1123,108312164229252),(1125,1116976830361927800),(1127,127558718595277),(1130,128657961615495),(1131,123159664599136),(1133,1116972980930379896),(1135,128654807236758),(1171,3579028655863706583048),(1172,154487894016032),(1173,12752167062),(1174,6383316631413488566420),(1175,3210048738393241862152),(1176,1387155418501259289),(1177,3383639),(1178,3416445),(1179,563003285909766176),(1180,563005485268705312),(1181,15570722982),(1183,544759509646406076895413289100),(1184,1130524467246309524),(1185,16980476124),(1186,56826191963905616159858828),(1187,7969952822025367494789),(1188,1387141674135953433),(1189,1540278906014392345),(1190,977347095474798616),(1191,16980345020),(1192,9150310206077084893214),(1193,76170222544800059650179104),(1194,139103590383803),(1195,977365238222061640),(1196,118209580007454),(1197,98961818288158),(1198,2048193),(1199,2072769),(1200,2072639),(1201,11946680470),(1202,3416405),(1203,2892117),(1204,1139538264443338948),(1205,8707894651363880632489),(1206,2892097),(1207,2398346974700163596320),(1208,1531277205324406804),(1209,968389382095708310),(1210,3449173),(1211,8302007727800893153481),(1212,16980476092),(1213,689132662241525788),(1214,584377824689863841435209760933),(1215,8117540287063462060180),(1216,1013430875927609497),(1217,68009641365164960433545370),(1218,139103590645948),(1219,118209446748295),(1220,106115624304809),(1221,968384434159108228),(1222,846776247359185044),(1223,15369552041),(1224,139103389237426),(1225,983009019136208714960300400665),(1226,1441256888481480736),(1227,12617949332),(1228,1053947328648847525),(1229,3416373),(1230,139101979771037),(1231,3579060207452397240342),(1232,2793781),(1233,382843355278901268),(1234,977365239832690760),(1235,1607840598483181641),(1236,3837377677627759034388),(1237,7969952819276588228755),(1238,711654512695975969),(1239,711647912471830561),(1240,14430052521),(1241,139100368904340),(1242,104465350074518),(1243,15705039020),(1244,3449209),(1245,70730573144651400432124101),(1246,711652310518341665),(1247,9335065929974743187652),(1248,7859069664260307075112),(1249,12953395360),(1250,703187724824897537175839735820),(1251,1044941227764793480),(1252,563000534983155732),(1253,563003283292266521),(1254,4746648413806832134428326526255252),(1255,169882935853116),(1256,5030592243528567645568295047970964),(1257,1711436584387575837),(1258,7969952819276588228756),(1259,64987179116064012466552977),(1260,869298093920936096),(1261,1387199398966370324),(1262,1008927826928844958),(1263,614083547715527965501539106936),(1264,7822068051783042080809),(1265,4612172442925433061408),(1266,8560320698775009566884),(1267,8560262144832491298952),(1268,563000535318700068),(1269,1878069770600489028),(1270,118211727753246),(1271,31435650338658765257310216),(1272,12953469097),(1273,1121517267924459668),(1274,118210922348574),(1275,208923115102268),(1276,981897982155882520),(1277,414377898989232148),(1278,11806208974138261053457),(1279,137454121795771),(1280,125358754791454),(1281,89464348029142593159110694),(1282,1053946777953443990),(1283,176478126571552),(1284,1531277205324603421),(1285,13134536684180303421481),(1286,128655813771421),(1287,3579082717203660242976),(1288,9335178529861501706414),(1289,10330415389101976133654),(1290,869299193498804257),(1291,1044954973673488557),(1292,12953370774),(1293,15570960557),(1294,4464580475937247068192),(1295,16845750444),(1296,14428954654),(1297,127557241987248),(1298,3579060201952221798408),(1299,1053948427489239197),(1300,1531279404817883209),(1301,810733700538114069),(1302,563009333223923780),(1303,414377898519330836),(1304,3579082699059235029000),(1305,9298212983021069795500),(1306,8412616116498780954676),(1307,208923115102300),(1308,208919893876828),(1309,10330361346455935041553),(1310,1531292599292960836),(1311,99517144924293),(1312,12617949348),(1313,1022438075987951764),(1314,125906699329709),(1315,6973648475517619445893),(1316,1044961022799282245),(1317,1053948428361834670),(1318,1337586683192983560),(1319,2531609),(1320,32644834507269867032854596),(1321,129757943144653),(1322,99517749108884),(1323,756683907134595081),(1324,1585320400047562769),(1325,257506036793998641153001570312),(1326,3579051193653321211912),(1327,1585320400852877341),(1328,1585335794820947993),(1329,12618590864398670413911),(1330,3394583733124747935764),(1331,154487558414356),(1332,563003285439774740),(1333,2629913),(1334,2072766),(1335,8560320698775009263749),(1336,10330505466592283009046),(1337,10330415389651463372805),(1338,89464237222577360865640456),(1339,62870636653085369849487502),(1340,10330415389651463487507),(1341,7674624745369370738828),(1342,8449599696438547423365),(1343,89464237222577360865640473),(1344,137454121820307),(1345,117108659953811),(1346,105564323971112),(1347,235299515310100),(1348,7674552683927042113669),(1349,68725181423645),(1350,815249400700018821),(1351,11806208974137992675345),(1352,972895731307806868),(1353,15570935984),(1354,113260906135695),(1355,2040037),(1356,139103925969056),(1357,62870636662092569238446216),(1358,249),(1359,963857191877664901),(1360,66497856833787026402869393),(1361,118761685827731),(1362,1531279404348022804),(1363,1117010915222388856),(1364,10330568530181138620424),(1365,1585335794821242909),(1366,1053948428361777309),(1367,128655813943456),(1368,106115020202144),(1369,27808429941757935089778696),(1370,564567155771003225575670390932),(1371,13356122247),(1372,563003285440004128),(1373,8560302678878136598664),(1374,15571132591),(1375,7969808689242353901701),(1376,12953469094),(1377,1053948427489247389),(1378,9335115476717939490980),(1379,8302025743848334500000),(1380,9335065929974206242976),(1381,1053948428294553759),(1382,1121524414547656776),(1383,7969898751339095335045),(1384,3579082717203525926944),(1385,1139516820744765464),(1386,3481957),(1387,972865490711134341),(1388,792729752826011793),(1389,66497856896837421320347796),(1390,139105000005820),(1391,871608923411475771952847912968),(1392,7969952822025031950489),(1393,13289111718),(1394,124807187701924),(1395,8412616104406569263134),(1396,11946606727),(1397,125355601207437),(1398,972895731106103431),(1399,2072751),(1400,12148138134),(1401,1017928977191755954),(1402,106114617442454),(1404,8301827554674377588872),(1405,12953493654),(1406,139103925936309),(1407,12752109740),(1408,959366236432547868),(1409,8634089642526913167519),(1410,193520556679200),(1411,1139539361538744494),(1412,1556659),(1413,15571132614),(1414,7969952822021810364549),(1415,881501563393400291938766487556),(1416,12148007065),(1417,8412670170691841892436),(1418,810733703222796349),(1419,8412616116501197168692),(1420,9298185943824139755625),(1421,15704858760),(1422,12013871270),(1423,106115489857681),(1424,1643872141999194156),(1425,1876137),(1426,106114684674208),(1427,10330505466592283009044),(1428,968391031363379333),(1429,16711868629),(1430,8560262142083443769477),(1431,15369691337),(1432,7969952822025031950483),(1433,65289669010057028514799751),(1434,66498484090639526938181777),(1435,32038895664264827462058000),(1436,16980287693),(1437,1531277205727518788),(1438,563003284097597469),(1439,10330559504839942021139),(1440,436899747094331412),(1441,1117010918913966200),(1442,8634035592734449189021),(1443,1585320400450560032),(1444,11946762390),(1445,139102986404027),(1446,307041168527758110209454997532),(1447,1067478469435760772),(1448,207993875794555023565875363844),(1449,11806353092076257116189),(1450,12752142505),(1451,129756332163241),(1452,129757941997617),(1453,8117540287063797440669),(1454,9335025395928628043977),(1455,8117540287063797440645),(1456,1117010918779379832),(1457,106114818891945),(1458,2150098845719447346883892655210500),(1459,62871559003799854209179781),(1460,869298093987987615),(1461,15168250054),(1462,17614238560735380151456110419145769004),(1463,1711436585125814325),(1464,208924121587772),(1465,4624934147632914851794182187778205),(1466,13423403159),(1467,11806479192865621934111),(1468,981886983952621719),(1469,16711868569),(1470,1585320400047513617),(1471,1585320400853147677),(1472,186923151433795),(1473,846776247694631065),(1474,139105000005852),(1475,972895727750684820),(1476,103366241058964),(1477,99135754586077220420763656),(1478,1044961021591658672),(1479,563003283292291101),(1480,139102986404013),(1481,9150292209824074612856),(1482,7785431306752970793092),(1483,2039977),(1484,15570616470),(1485,262470492148165809933201719312),(1486,62870636653085369849487496),(1487,806236701269721128),(1488,1044961022799421613),(1489,1585320400517603359),(1490,1135025313731870844),(1491,129757943210148),(1492,208915598762076),(1493,972895731307823254),(1494,1878056576125411401),(1495,1711436584052072507),(1496,118210385412126),(1497,12752167047),(1498,15839133777),(1499,12953567407),(1500,12751912999),(1501,972895731106496665),(1502,10810269458237556883522),(1503,18858582120),(1504,138552894521374),(1505,127557308883109),(1506,1008926177124515936),(1507,8449622216635707965641),(1508,1013430876867567764),(1509,125906229502109),(1510,137454323122354),(1511,990910129817329812),(1512,2213847997219260776468),(1513,990910679573217413),(1514,8560104498502420471974),(1515,12148088982),(1516,10330613566177009647636),(1517,8560104494653659848837),(1518,8117540287063193264261),(1519,127558517121225),(1520,959366238378950809),(1521,4462669916623847844076646281920645),(1522,12953395350),(1523,1387155418836803613),(1524,1067469673342738564),(1525,70126147164355531113824388),(1526,1139540462862344349),(1527,16980418780),(1528,1139548159443738781),(1529,4464580480335830614024),(1530,8449581680390569533588),(1531,64683767101067584267813015),(1532,139104999932109),(1533,11806208975238779363357),(1534,139103791849673),(1535,972895731106570390),(1537,972894631594926228),(1538,127557107556521),(1539,1585320401322909727),(1540,11806208975237504303121),(1541,8302007727800557535380),(1542,7859258841835083341957),(1543,76472380410940788137238660),(1544,1000352269719158943043914375200),(1545,1013430876934611104),(1546,99135754568063921825587268),(1547,10330505461644010897425),(1548,1387144422915022868),(1549,14314894102872073764880),(1550,1139528917520589001),(1551,8560262141533687939208),(1552,8560262138234817020039),(1553,8449599694788474871961),(1554,990910679572709523),(1555,129756332286127),(1556,1044931881915957381),(1557,11946811558),(1558,139104060408019),(1559,127557778874534),(1560,1458351),(1561,1531292599292960788),(1562,139104060407987),(1563,62871706577752443885592712),(1564,7563957791726800871560),(1565,65289410570967669760229511),(1566,10330307299411780313096),(1567,97867676172351),(1568,8449599694789079015572),(1569,1585320401322631193),(1570,1062977070777917636),(1571,7121298999746992775313),(1572,70126147096801536703266948),(1573,127554691563656),(1574,12752216230),(1575,7969898751338826875015),(1576,8302025743298779947161),(1577,16711852185),(1578,4464580495728322191401),(1579,27918278760),(1580,23958855784),(1581,1130524467044843668),(1582,1013430876934627488),(1583,1013430876733251744),(1584,8744747577974843482260),(1586,1044959372793684103),(1587,12987070831176964382751),(1588,15089828501747556081668),(1589,1711436585125765173),(1590,15369781414),(1591,89464348029142593159110664),(1592,12986944723789992796192),(1594,118209446723737),(1595,10330316306611169271816),(1596,10330559516384411435016),(1597,8117540287059636330629),(1600,129757473013905),(1602,6235720159176139391109),(1607,534850246823776878918754173062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755596,get4 s2755596 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755596 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ca450c3991569 0xda434548b78246 0xfde1fb871091a7 0x23ae4018ad31035) (w 0xd2a47cc2810bf1 0x2aa482c063076e 0x6414a40ab802e 0x18442fd490f802e)) (q (w 0x247e37c862a922f 0xce217ac2f50e21 0x2c2a491c24306da 0x89c4c0493d8c12) (w 0x68603181a09367 0xd444dbc063136d 0xbd617d82f495a7 0x1c4217dc36b0661))) (q (q (w 0x131a57bc3a70752 0xe5c1f744c78ece 0xd944ed8ac48ecf 0x31b24edc639130a) (w 0x1742284ac58baa 0x1d244084c018862 0x201458888428e93 0x31b630485e698c7)) (q (w 0x2b12323c64704d1 0x17546364c7384de 0xede03183b698db 0x122215cc0630571) (w 0x18c513448980c6 0x28ce0318a32944f 0xe1a1c5c0630715 0x18c525438780c6)))) (q (q (q (w 0x2ab60318aac9497 0x2b2a561c0631585 0x18c5574acb80c6 0x26660318998955f) (w 0x2c1a581c0631605 0x18c1c44b0780c6 0x2bf60318afc8713 0x2c6a46fc06311bd)) (q (w 0x18c0054b1b80c6 0xc5603183148017 0x42007c063001d 0x18c46a401180c6) (w 0x1aa603186a891ab 0x26ea4e6c0631399 0x18c5a249bb80c6 0xd4e0318352968b))) (q (q (w 0x283254cc0631531 0x18c3a84a0d80c6 0x28460318a108ea3 0x1bc2370c0630dc1) (w 0x18c1e446f180c6 0x9d603182748793 0x2482031c0631409 0x2ee41484a059752)) (q (w 0x1d263a4889a9773 0x44263ec00b0f95 0x1a3a088c23f0296 0xc3456c4c7f8ad6) (w 0x443d94ad984fe 0x27c619189f09907 0x17ea643c61508c1 0x3c63e4c898c26))))) (q (q (q (q (w 0x9642764c7d8022 0x2c008878689db 0xfb41d986e09917 0x1b845924c8d87e6) (w 0x32466468385160e 0xd8c1a481e117ed 0x78603182b90652 0x2fde005800f1905)) (q (w 0x320e1b3836d0e29 0x200a649c3771041 0x28ae51587fb021a 0x3256109821b0fb5) (w 0x325440e82230fb9 0x22865e588a0992b 0xf344db83871319 0x2f2e0fc87d8931b))) (q (q (w 0x1f2264bc3a70dcd 0xae264cc1150242 0xae264dc3070626 0x74c0e6809d034e) (w 0xea43734c9d8716 0xf2c1e282b8993f 0x23ae47588049943 0xfac182830f03c1)) (q (w 0x26dc03141e1877a 0x328e320894280c7 0x4a652c2551481 0x329e0058011001e) (w 0x1ee2654c61508d5 0x32ae3fd811b025a 0x1952656c2f11329 0xa62657c4db0c46)))) (q (q (q (w 0xcac5a44cb1808a 0x161463089429967 0x184c189864e9287 0x322e0078c8a98c3) (w 0x1ab261dc5351875 0x113a65ac0f7020e 0x8b4506448f891e 0x2b0c1828aac996f)) (q (w 0x32e61128c8d991a 0x24624a1c94300c5 0x236a359c68d0d66 0x20620afc16502be) (w 0x265a65dc8390206 0x26341a48273070e 0x9cc6154cbd8646 0xf345084c2b870e))) (q (q (w 0x330616589b6997f 0x2d52661c3490532 0x33161918a55136e 0x199c663ca9d1145) (w 0x332e5b18a4a9993 0xf2c65083871949 0xc8c6158b82994b 0xb9c658816c9707)) (q (w 0xe1c1398349194a 0xb9e08d833b0646 0xd243328273143d 0x594650840107fe) (w 0x5b44db8bb29857 0xb9c52082551856 0x4b408d83230a12 0x290412a87f485cf)))))) (q (q (q (q (q (w 0x32f41738af1070e 0x291c65042e79706 0x60c6614347868e 0x5b219dc33b0646) (w 0x38c19d8137068e 0x290412a89b68677 0x9e419183490676 0xb9c662850909e2)) (q (w 0x1c0ac81368677 0x13c4662833b01c6 0x332a09bcbd705ce 0x4dc66342e78646) (w 0x15ac3bc41378cce 0x287c192433b86ee 0x160c45f43258572 0x1de62d383478b3a))) (q (q (w 0x291e11584e10ba6 0x22fa5c1c4e10ba5 0x8045324bb38b52 0x30ae40c88391976) (w 0x17a2652c5b1117d 0x30aa658c6390c36 0xd12615c8390ac2 0x28a265ec123070e)) (q (w 0xb45f4496792ce 0x425f4c5eb0bd2 0x269a662c5730b06 0x169c45f49a78aa6) (w 0x16e46524ccb8b3a 0x16462a38590994b 0x2d22519c3931465 0x2c6a666c2791276)))) (q (q (q (w 0x2064667c8cb00f6 0x2ade55b83fc99a3 0x118a669c60d1895 0x2c8431a44b7896e) (w 0x33463338cd09643 0x1c466accb311b5 0x33443338b1b00f6 0x2bda668c6671032)) (q (w 0xf2c1a84cd78d46 0x33662d588568797 0x7d45e84cdb828a 0x4241b885ab10ae) (w 0x244409b8cdb1222 0x22e466889250cce 0x22e466887d30cce 0x33463338925026e))) (q (q (w 0x20645458cb91071 0x199c49281370cce 0xd1c6094cb999a2 0xd1e2cf85a9117e) (w 0x1fdc2b580671565 0x7a411682351072 0x16ac42b81451386 0x24c24e1c1090cce)) (q (w 0x2da618d8b6906ca 0x5dc43383f908a5 0x75c04980910a86 0x6fc0dd80670986) (w 0x87c41c87f706f6 0x1b745b481e9042e 0x1d6c3bf86e90d6e 0x13dc4b287930ef6))))) (q (q (q (q (w 0x270c488855f0212 0x170a048c667026e 0x7dc4a58ab30892 0x1e4c0488857028a) (w 0x13dc3ba89651266 0x199c4e189110abe 0x32ba048c1370212 0x3142e140938636)) (q (w 0x32942698656818b 0x5dc09e806305aa 0xdec4e283eb018a 0x85c10f88390fee) (w 0x1b741e18b6903d2 0x1e4c3bf86e90d6e 0x157c08484f712ca 0xc6c49280931222))) (q (q (w 0x15c01c40c58c46 0x252c55985c3085a 0x31442b814503ee 0x1dd44b289330f26) (w 0x244429e855f09ee 0x24447686230126 0x199c492850909e2 0x32e4084816f19a2)) (q (w 0x167445f4039826e 0xe65cb80388123 0x2f42049c1f502f1 0x266c5f340c5828a) (w 0x6a60d481ca82ef 0x6fe1128aad07e5 0xd2210fcc8519a9 0x160445f43c39276)))) (q (q (q (w 0x2fc2fe43f38ae2 0x5445f188ca87f3 0x22fc11385851286 0x20e42d585a70b3a) (w 0xe409b80f1021a 0x114e33389111032 0x244447685331591 0x330c03d88ca8a7b)) (q (w 0x18bc34c8c351692 0x9e44d487c10482 0x312a2a1c667080a 0x1f064d482410c2a) (w 0x13443e084031951 0x150c4768533010e 0x169c2ce88bf0b02 0x206448884530072))) (q (q (w 0x190415c44538cce 0x2d222a1c69909a3 0x14ec4ef47c1963a 0x274410f8115100e) (w 0x199c28484f1199e 0x87e2de85d7065a 0x9e43e081851635 0x322210fc137043e)) (q (w 0x24cc2858279085a 0x87c41c8a090eea 0x199c40c81370cce 0x1904630421f88a6) (w 0x4f401c806308a7 0xe2c4a74063843e 0x4343528be6843f 0x1a962a985851072))))))) (q (q (q (q (q (q (w 0x199c0318b231231 0x188c5fe88be80c7 0x16a41a3853f0b3e 0xe428484f10432) (w 0x199c488806302de 0xccc1b2894e8433 0x7d40bc86d51336 0x161410c8857028a)) (q (w 0x4dc03181090072 0x244210cc6671222 0x16a633383478b56 0x215c0a287231425) (w 0x86441c836f0b52 0x4dc03181090cce 0x16a632086f08433 0x26da23fc47f0071))) (q (q (w 0x29942a98a6d0b52 0x11fc42b81451856 0x5bc01c8219041e 0x199c09b80630212) (w 0x8661db83ea826f 0x786648867903c1 0x78423fc85d160d 0x4dc45c816f0a12)) (q (w 0xe601c866700c6 0x268a031c1450125 0x28ba049c249080a 0x16444a741e18492) (w 0xe7c0d045918be2 0x1bc61068a3a8b53 0xeda3bac20d08e5 0x19044db47c18c82)))) (q (q (q (w 0x293c0bd486794da 0x268e16782689287 0x191e2f386470bd5 0x1aa453687c10c9d) (w 0x26a603988da8f83 0x106e20d82670bd5 0x270e44186031215 0x21d24e2c6031025)) (q (w 0x195a4e8c89d0c06 0x18e44c286930936 0x277e4cd87e88d27 0x1f0647686110f81) (w 0x44005800f0f1d 0x28be52783389413 0x22e24aac95506a5 0x28ee4af8a9d0cce))) (q (q (w 0x17da559c4370bf5 0x15e434a427584ea 0x2d264338978963b 0x196433e82a70a85) (w 0x184447645438d2a 0xb2c3274b698c1e 0x2a6a615c1a10c82 0x2da46154a9b861a)) (q (w 0x1f44d44c359692 0x312e10088309353 0x318642282c90bd1 0x12ec317842d14a1) (w 0x294632a864f0bf6 0x21aa642c2a70571 0x1d743be8c151802 0x282a3bec4050c0a))))) (q (q (q (q (w 0x236448e877d0f4a 0x16a441c477d880a 0x16144a78093021a 0x43441c877d1222) (w 0x303c34945858126 0x17a463082cf005e 0x18242ea88450bce 0x222c2c289190c72)) (q (w 0x111c54e84f11146 0x18245d34693986a 0x1a4c3528bee8efb 0x228c44585851232) (w 0x161651d8c35153a 0xf72349cca10911 0x1640be46a58e7e 0xf2e13f83ca8f4b))) (q (q (w 0xcc2422c09f0955 0x153c0d6486b8486 0x282e02e82928a9f 0xfe2607c06d11b5) (w 0xada1fcc0bd0176 0x184455942b78a2a 0x2f7e3088bde9567 0x442192c3870649)) (q (w 0xbb41fc4111828a 0x30563098ccc87f3 0x1a5434c867d09a1 0x19f612e8cb089a3) (w 0x30d6105806702fd 0x17fc615cc2b1691 0x28ec54e891d026e 0x28ee04c815e826f)))) (q (q (q (w 0x2eca09bc1370b09 0x18644b445858b3e 0x3246593888a9767 0x4dc654c6bd0341) (w 0x32be1008178826f 0xfca048cc5d0121 0x244429e80910b4e 0x82410787fa8123)) (q (w 0x14f6454870287e7 0x32c640081031041 0x200265cc86310f9 0x199c09b49c5938a) (w 0x32e43008884826f 0x25f43be4cb990c6 0x114c4db497d8baa 0x2d2c15c445394da))) (q (q (w 0x2c2004b4b8712 0x1a52666c00f0022 0xca413a46958cb2 0x9e44db83490cc2) (w 0x333e3088c2a84eb 0x1a7a668c9df0da9 0x11242e44cd580d6 0x1ac107869e99b7)) (q (w 0x1a4c157821e8d3f 0x80442b813d1072 0x1b54648806302f6 0x1a7c488857d13be) (w 0x228c445891900d6 0x30ac3078b6911f6 0x183c6154693826e 0x1a4e34988190c1f)))))) (q (q (q (q (q (w 0x1b9a01ac03504e1 0x1824615469f85e6 0x18e44be898499bb 0x3374349497d8c12) (w 0x337623f894e8d27 0x193a3e0ccd50f81 0x1754304863918c2 0xeec18f876698c3)) (q (w 0x80c42b87f71072 0x1f040f481f7041a 0x20644518c611232 0xac28347679116) (w 0x31862118a6f0f83 0x2a7434987671171 0x150c1f386548ecf 0x15f426d8c5f0c22))) (q (q (w 0x277c36a8c908a87 0x25f448c854311da 0x23ec2be888b1146 0x317e45c8911026e) (w 0x198458383f905dd 0x215c1dd835107de 0x4f40a2826f05e2 0x1c0c0bd8a75052a)) (q (w 0x1ac30289df0daa 0x150c48c88ed0492 0x222c451850912fa 0x7a409b88fb0afa) (w 0x22e43b3891118be 0x5ee3498a9d1032 0x181c2a1cbbf02fd 0xd9c065469380d6)))) (q (q (q (w 0x5ee333817a8ecf 0x74a4bec0cb07c1 0x1ae25dfc099025e 0x279262fc5710b02) (w 0xec2648c5d50c16 0x114c0bd43b1855a 0x15d42c388be82f7 0x338636e8a7299bf)) (q (w 0x162c2ba8587194d 0x175412f8a6e994f 0x338e32c8a1084bf 0x1e4620083fd0f21) (w 0x2d7631f8c2d16b9 0x236a616c11d0f95 0xaf41f14ce5823a 0xa5215ec36d0672))) (q (q (w 0x441fd4ce785fe 0x33a6211841d001e 0x26ec00883ff0a09 0x87a4ddc00f0016) (w 0x83c39e421f84fe 0x16c218892e99d7 0x247e350891e99db 0x33b2677c1470f49)) (q (w 0x7dc4204ced828e 0x1f0e3e1829499e3 0x682679c20b182d 0x33d62c58ca39946) (w 0x23ea67bc5a91339 0x10442824cf98cce 0x199c67a883899f7 0x4dc67c817b0202))))) (q (q (q (q (w 0x1d1438587c282f7 0x11e423e85ba8f87 0x5ee307817a8b77 0x228a2c3c58718f9) (w 0x161a0bdc17b0cce 0x183c0bd45878aea 0x327610a8c9c82f7 0x5ec67cc6671031)) (q (w 0x544659417b8c1e 0x46409487c88c1f 0x33f605a80d09967 0x441ff83fb137d) (w 0x1f5c26b800f0016 0x15f44c085d318ba 0x9242ef45d38a56 0x12261db84888faf))) (q (q (w 0x105c30c8c4517e9 0x12cc32949bf8c72 0x284432082cb19be 0xf345a48679136e) (w 0x311633183489693 0x29b2614c5ff1851 0x19c4764b499692 0x245a74cff8fee)) (q (w 0x19041658652969f 0x6cc3f44d018966 0x2cda681c1010406 0x28bc0bf4b3785ba) (w 0x2fc62c58bf0945f 0xdbc080872317b1 0xe141a9865297b3 0x340668081a0870b)))) (q (q (q (w 0x23b4682c06b1551 0x3426095833e9a0f 0x181412584090bc1 0x134658384d08497) (w 0x4d20ffc1ff182d 0x6c40e84c1781c6 0xc6c23f86c08363 0xe6e1cd8b4a9a17)) (q (w 0x172a5a5ca1b136d 0x339a2b2c4c10aca 0xbc43294ce780d2 0x343e18682b89a1b) (w 0x11aa688c08308c5 0xfc2689c52f0106 0x14bc27f4d15845e 0x14bc5fa4d17882e))) (q (q (w 0xab6156873a9a33 0x31a22b6c7130ad9 0x17c539471380be 0xdcc17c83e29a37) (w 0x34762ac85c486e7 0x1ab268fc5990cd9 0x1192690c10501ea 0xf8a691c61d082e)) (q (w 0x154c1b285cb16b2 0x19e431c8bef15ba 0x1f143cb87c70e8a 0x149c2be8b5c96b3) (w 0x34960948c4896bb 0x349e235804908c1 0x2fea0b2c16506a1 0x4cc3dc4bfb86de)))))))) (q (q (q (q (q (q (q (w 0x1324269800a9a53 0x1b3603086cc9a57 0x17d42fb8053017d 0x59614081649a5b) (w 0x2d221cec2790739 0x2b6464e4d2f8cce 0x327654e8d2e95b3 0x240a61fc26f187d)) (q (w 0x180c44388e91362 0x5744b94d2f8cce 0x17d450b82b89a63 0x196433f8681054e) (w 0x19fe1de86a90d36 0x159c1be46818bfe 0x177c5b88ba90492 0x19b43de879f126a))) (q (q (w 0x168c48a8887121a 0x19fc49086090c26 0xf441de868114da 0x240c15282ab0c4e) (w 0x1463982908557 0x23a440a824100d6 0x1c5c09888871712 0x20d447b839d081a)) (q (w 0xddc2a9855f113e 0x2dc45028b6f06ca 0x240c3138a6d1242 0x291444f437d916a) (w 0x18245ac892116de 0xf7c1b289b70c4e 0x1d141e7885303fa 0x20d250bc3a50f8e)))) (q (q (q (w 0x248440a881f197a 0x227c1288ca9000a 0x221a128c241054a 0x2dbc124892108a6) (w 0x124c2ef801d04a2 0xe941e68a17122a 0x1f1c385862706fa 0x22d433687bd0f3e)) (q (w 0x221c30388e8803b 0x34ba128cb23165e 0x94612889150c02 0x7633687bf0039) (w 0xa9600e85a31219 0x19a412889030556 0x114e48186f50e66 0xfaa152c2a51205))) (q (q (w 0xef4354885d1496 0xadc47b42a5854a 0x5e45b781091242 0x1f1c3de86dd126a) (w 0x740fa890d0cda 0x214c09e8627116a 0x1dc40ae881502d2 0x76481816302d6)) (q (w 0x20d415bcaad07d5 0x24345718d0304fe 0x168c2888915110e 0x1aa433f86090c26) (w 0xa9444f801d077a 0x57440a813d04a2 0x2f3c474401d9206 0x23dc355858b00b6))))) (q (q (q (q (w 0x42407a88351242 0x5f45098b6f01e2 0x1ef436e893502f2 0x2344313866d0f8e) (w 0xd1200ac01503ea 0xc8c13c825b1986 0x1459788e8854b 0x15c152888700d6)) (q (w 0x1b740bc817d01e2 0x168c486866d0f8e 0x22d40fa8015113e 0x74379872f0556) (w 0x5ac42988150ee2 0x4f40b4815d02c6 0x56481825108a6 0x157c40a871711ed))) (q (q (w 0x248450280050aa6 0x24d41be8ca9142e 0x19b43e387bd0e16 0x22d444385a3121a) (w 0x764818afb17ae 0xdf450b87d71229 0x1ef4385879f126a 0x168c486866d0f8e)) (q (w 0xa964818627116a 0x24541248c590605 0xa96152867f0c12 0x227c1528c15110d) (w 0x240c1288015003a 0x761de83f0802b 0x5600a8a9d1239 0x94610882ff02cd)))) (q (q (q (w 0xada152cb2d07f5 0x2dba155c2730636 0x349427f42b78c5e 0x8442e443038a0e) (w 0x2c0c1c0835286fb 0x23c2229cab11596 0x199c45744938cce 0x4fc0a186ac8bbf)) (q (w 0x7d43ee466988ee 0x7cc3f246f38416 0xd42379c6f31086 0xa1415c46f580a6) (w 0xe545c84285876e 0x225c09b88988e2f 0x29d416e82948e5f 0x177216ec24900d6))) (q (q (w 0x4f45e845dd880a 0x1efe2d5884c8e67 0x31da3ebc1090125 0x4dc35c483580ca) (w 0x135c62846b98e5a 0x1da60358768916b 0x23460b5816307f5 0x5e248ac37b1291)) (q (w 0x2b124a4c17d002e 0x21aa029c93d00a6 0x198c601486b86f2 0x284e1038b8e940b) (w 0x2f2217bc2f71735 0x25ec19f4a178262 0x2916196836506ee 0xfb41658a1f12b9)))))) (q (q (q (q (q (w 0x21761de885d07e2 0xfb2506c2251419 0x38c0b643ed955a 0x2c0e1058a8e9563) (w 0xa7413b807b0f21 0x31f213bc60f04f2 0xa92307c5b30b5a 0x1e9c29184610dee)) (q (w 0x199c44c42a58876 0x2cb630b8bea8f23 0x109a3bec6390ef9 0x12542474b5999d2) (w 0x12560fe873c891f 0x3ea56ec67915b9 0x3f427b40fb81fa 0x2b1e2bd8ac69713))) (q (q (w 0x17925c8c57f0a0d 0x82c2394bc982d2 0x285e2bf8a1688e7 0x1aaa4c8c3231321) (w 0x140a07bc0f7020e 0x146428141078a2a 0x2fae0358c78979f 0x140a5c8c52b1721)) (q (w 0x13c5604c518252 0x1eda62cc32315f6 0x1eda639c117024e 0x1a8263bc15102b2) (w 0x24d434746a181ea 0x8445474c798e7e 0xbfc0fc83e2951f 0x13042b185ca9987)))) (q (q (q (w 0x34962208b0a9a07 0x1f02697c3710f99 0x105c62447c1805e 0x34d61848aac9a67) (w 0x11aa699cd3317e9 0x12f44cf4d379a56 0x2f3e2718bce9a73 0x241648283290571)) (q (w 0x9e415c835f06a1 0x58c153832b1502 0x151c25a8ce8854f 0x5f2540c4e30a26) (w 0x29d269dc05b007a 0x2a526c06b149a 0x2a69ec5890aee 0x34fe3e0857b0ade))) (q (q (w 0xcda609c57b1825 0x152c0d643378202 0x2cc62738b30835b 0xd6e0e5835b03a5) (w 0xd4a6a0c1f10b89 0x8141f1433d867a 0x1064628420586ee 0x350e2bb850098a3)) (q (w 0x1e6a5c8c1251721 0x3941fe43218642 0x7e4604402b8056 0x2bdc17986249813) (w 0x2ddc1aa89930e22 0x1e4c3a286dd126a 0x16dc39888410f36 0x157c107889f1122))))) (q (q (q (q (w 0x351e57b83e09a8b 0x1d463a884350015 0x151c259849b18f9 0x1da63b485c89a93) (w 0x154c2b3897b0a01 0x10746054d4b89e2 0x11f42c18be29817 0x17763d085dc97c7)) (q (w 0x1f2a3d0c2311705 0x2a220a9c15b02a6 0x12de03e84cb096e 0x2cac44c8c9d1149) (w 0x29760358a5c8997 0x1cba544c5a31135 0x2e0e45284cb0b46 0x200a6a6c58d0c1d))) (q (q (w 0x28d44118a5d16f6 0x28442908d4d112a 0x132c39788970cf2 0x2e0c44d8a97114a) (w 0x29b41e68b9710ea 0x1c09a44cb914a 0x259e4b385c48e5f 0x6fa508caad07dd)) (q (w 0x22520dfc225164a 0xc2c5564a978a42 0x289e51382171596 0x2b0e5618d35163d) (w 0x2b2e354871f0c1d 0x26b458fc365126d 0x6fc1f58d150abe 0xd4c2db889b114a)))) (q (q (q (w 0xd2c19485a314da 0x332444c83bd02ba 0x157c2ec8730964b 0x208c41e88a51707) (w 0x182444e8a3514ba 0x226c4208a9303ee 0x200c2d185b70c1e 0x22543548cc7164a)) (q (w 0x28d666488991596 0x25561858b0712a9 0x396072854d0cc9 0x152454080eb0cc9) (w 0x138c07285010a06 0x18ec63640e58baa 0x31f452ecce901d7 0x97c3e580e51a4a))) (q (q (w 0x181c2ea887518ca 0x1182540c5ff112a 0x105c1d0843b1a92 0x183a1d0c5ff1502) (w 0x2a0621d8c870822 0x274454084d30c1d 0xa9a1d0c3a1162e 0x319412f87cb09da)) (q (w 0x181c43a85ff0baa 0xe8428b8b17112a 0x18402d86a284bf 0xe8668f85ca854f) (w 0x13b649e8053017d 0x2e524e8c63d18d9 0x18445fe4a8180fa 0x132c45187910c1e))))))) (q (q (q (q (q (q (w 0xc7c6234acb8d0a 0x2c963048d24962f 0x1e42036c06d19f9 0x132c5cac8a30b46) (w 0x19e45fc4bfd8d0a 0x132c45187910c1e 0x7c44b34bf98d0a 0x183c420858d1046)) (q (w 0x1e4456588950b6e 0x1a1426588a30aa6 0x226c5fc8587112e 0x10ca265c89d17fa) (w 0x259e2278455006e 0x2fe619581630699 0x2ff603a84391a45 0x138c44a851701e5))) (q (q (w 0x2c360948b0c988f 0x146c0a9818318f5 0x7ec30383a098cb 0x1f8c44a88a30986) (w 0x21045e7855310ea 0x1ec03b807d004a 0x54c0ab818318ca 0x138c4b9889482a7)) (q (w 0x7f458a893682af 0x22940ed8589111e 0x11042a3858718fa 0x146c2a9832b1546) (w 0x144c2168bf28307 0x4640c185070806 0x15c28d84e30f96 0x144a0c1c15704be)))) (q (q (q (w 0x161e28d84e30092 0x7ec289842d13dd 0x60c03b87e30986 0x146c27181570b0e) (w 0x256c544825f00ae 0x116c5ac41578a12 0x27cc5e78c030a8e 0x2ffc02487cb0232)) (q (w 0x55c4518b0d0a26 0x2a22024c51b09c6 0x2292024c04902a6 0x7c42e285670996) (w 0x29643f18c8f1046 0x175c21d8443112a 0x144c284895b0092 0x146c2d1889b17fe))) (q (q (w 0x1f143cb815d09c6 0x25ec2a98d408093 0x2274674850309fe 0x256c3e287970092) (w 0x226c5ff84f10a12 0x138c28d85ad0b46 0x97c336404982ba 0x314c45140498092)) (q (w 0x4bc61640498092 0x55e006872e82a7 0x3520c1c5770351 0x2ab40e741a9816a) (w 0x25620e7c309062a 0x200c2d1889b03ee 0x337445243098092 0xc5641185530ace))))) (q (q (q (q (w 0x24fa22dc4230f11 0xcac14244cb8012 0x24fc1c1839302c6 0xa16114809f03a6) (w 0xa143f18d1f16f9 0x16dc30785ad1006 0x12412f85a31136 0x2f9443a4285998e)) (q (w 0x3c40a9869302d6 0x1244018309050a 0x54c2834285998e 0x225462385170822) (w 0xc5430782850613 0xa162a985a31136 0x2b2c41185671149 0x183c2a988950612))) (q (q (w 0x2bb2184c5a31136 0x27cc27f815311a2 0x138c2a9851917a6 0x168c44d85671046) (w 0x32c5ab887482a7 0xc56447889f05e2 0x18941f183a909d5 0x13fa275c20f16ee)) (q (w 0x184c25085fb0a1a 0x21d425d831504f2 0x12f43b084eb0196 0xc243e287970b92) (w 0x227c2ab88910916 0x19b43e3874516ee 0x97c27185530c1e 0x226c10785b71082)))) (q (q (q (w 0x54c451888f0b46 0x54e0248803050a 0x183c0a98b391149 0xc26212879282a7) (w 0x1baa18ac5310a01 0x2f8a212c41911a2 0x161e11380090242 0x19b2350c1050d41)) (q (w 0x2dd41a8472f8c0e 0x9e43f1c93b0bf6 0x12c0f348238c26 0x12e19481a706a2) (w 0x2fa448c2091679 0x50c66b489d896a 0x5f417c889f827e 0x1f1c3a286dd07c6))) (q (q (w 0x181c0fa872f0e7a 0x4fc0a186a292b3 0xea41d386a692b7 0x25ee21f88f892e7) (w 0xd661918359067d 0x39c1ac80ed1255 0x265c071892a81cf 0x39c332835d06be)) (q (w 0xae2073c3230baa 0x39c2ea827f1742 0x17a416a834281cf 0x39c2fb40ed84c6) (w 0x111457940e78baa 0x18f424183430572 0x106c2f480bf17d2 0x242205fc00704ce)))))) (q (q (q (q (q (w 0x2fc1fe42d58cce 0x17dc2fa8abd0502 0x2fe07383230baa 0xb45f4897b07f5) (w 0x175413180ed0bd6 0xfea016c0e70646 0x99c076c5eb14de 0x17dc2fa828107fa)) (q (w 0x2fe05f80e70baa 0x3b413383fd0be9 0x23e2076c5d501ce 0x13a464242638886) (w 0x99c2f584210016 0x39c191802d07fa 0x11042ea826301da 0xb630480bf1616))) (q (q (w 0x207205fc2f30761 0x56457440e783ea 0xc8c52a88de81db 0x203409b880e86b3) (w 0x1fc40fc884e86bb 0x108667485e686bf 0x228a220ca8b1071 0x4dc48344458f22)) (q (w 0x15dc0ab44e991f6 0x1996272850309fe 0x222a47cc6671101 0x47c694497b8cce) (w 0x81617f8204932f 0x21ba4e8c41713a1 0x1b9a437c3fd07f6 0xf7c34782df0922)))) (q (q (q (w 0x12461aa8baf07c6 0x1df2347c1011879 0x21a631c8c6d10d2 0x17142e4855716d9) (w 0x199c42649f3960a 0x15bc2bd88be94df 0x2c2e2be8c5e95e7 0x26d258ac15d18ed)) (q (w 0x4ac4cb49b58772 0x25de2938976932f 0x2e2a083c4e3020d 0x56426e4b3d8c02) (w 0x246299809089bb 0x73a299c42f1a71 0xaa417b41cf8452 0x1ac4ac42a985fa))) (q (q (w 0xbf65d4849085ef 0x302248c11d12fd 0xba606c80d105d2 0xecc1db86e117a9) (w 0x19521d9c279073a 0x13cc3e646e189b6 0x104c07544f386e2 0x2d5e1fe893c92b3)) (q (w 0x31320d5c32b0355 0xdd44fe4b59936e 0x2db6354865493fb 0x196450f82e50bed) (w 0x177630085dc85cb 0x2eea5c5c6671249 0x31c25d0c3fd07fe 0x190c2554ba98982))))) (q (q (q (q (w 0x57446f40a5814a 0x2f3e08e8c249777 0x31ba5eac16b06a1 0x15bc5e34be38c0a) (w 0x2a745c5456f89ca 0x44e17f81129717 0x2c365868663157d 0x118a242c43b0909)) (q (w 0x2e2c4844bc79a56 0x45c57487b297cb 0x5745dd8359151a 0x2a361918b8b1212) (w 0x2eee0ad8523189d 0x209a5f4c58b0541 0x9e44e34827872a 0x54c12f80ac938f))) (q (q (w 0x2fce10788a3112e 0x2a5c518c06b1461 0x14643078c0301e2 0x225c271815317e6) (w 0x1c4c0bf460f841e 0x31e41f1471382f2 0x18ce17c83750c66 0xb5e16b84a909dd)) (q (w 0x1712254cd1f198d 0x1f4254bc5b719e2 0x200a344c68d0d12 0x12a41428049152e) (w 0x351a142ccc704be 0x107c28344a99326 0x309618c8d0e97e7 0x163a077c19b01dd)))) (q (q (q (w 0x27920cdc4790906 0x30b632f8c490046 0x27ba3c0c781180d 0x1ab24f7c4bd085e) (w 0x1e4c2e24c3d99da 0x31363358cc6988f 0x1ec423b86350ab5 0x192612b86488f63)) (q (w 0x9da53dc09d14f5 0x99213bc60d04b2 0xb3422f808b004a 0x9dc14d8cd30622) (w 0x1834028827504b2 0xa6a045c279131e 0x96613c83130c26 0x9963e581630f21))) (q (q (w 0x2c6c62688a3008a 0x96660a825904ae 0x198413bcb750bf9 0x9e412c89b716aa) (w 0x19241324259982a 0x96430a880704ea 0x31344518c150116 0x3134222408b84f2)) (q (w 0x996304867e84b3 0x9d615c8a1f13fd 0x226c142860f111d 0x12440184f10b46) (w 0x3514401428590ea 0x197c44d888f1a62 0x184438e85a30cfe 0x229444b808b10ea))))))))) (q (q (q (q (q (q (q (q (w 0x111644a82cd9596 0x223c63385990e5d 0x16dc44d8841146a 0x111453688a50b46) (w 0x31344518285112e 0x96612c808b10ea 0x19b43e28797152d 0x124401815304be)) (q (w 0x1e445448c4d1146 0x12662688a3112e 0x190434c8d490ca5 0xbc41b28c67114a) (w 0x1d143cb83e107be 0x54e0fe87c70f8a 0x199c44a82cd1131 0x13c443a81530e5e))) (q (q (w 0x223c1e788410092 0x9641d289b7077a 0x12662688a30116 0x12444d8c4d1729) (w 0x5f40a18cb48093 0x11dc3b182a702fe 0xebc5d48b47167e 0x54e21687808117)) (q (w 0x2ce05980df03b1 0xcf2045c1f70115 0x96618d839112aa 0x1cb212fccc10ca5) (w 0x15c42c082858b4e 0x1a62166c679170a 0x12212fc63f04be 0x292c024433d955e)))) (q (q (q (w 0x136c3088b6c888b 0x17442e7825e88bf 0x29b42ce85a70e5a 0x15c42c0872c84bf) (w 0xa162ce82848ae3 0x2d42163c11f058d 0x7dc3b445818156 0x174633388e28b33)) (q (w 0xed2306c5b31685 0x15ec5f9460f94ba 0x56e0ad8aec8c2b 0x6160c481851619) (w 0x172a0c4c32317c1 0x187a184c55f0612 0x293c347461f8212 0x6cc48a4649922a))) (q (q (w 0x1a3e0848a668367 0x11823c8c57b12fd 0x287c1b144398872 0x30ca1b1c2b9077a) (w 0x1ef44b287cb8212 0x201e4b28c329007 0x203a0f3c4b903cd 0x184455d44b98cce)) (q (w 0x105620a853500fa 0x21062ce85a70015 0x1caa40bc437102d 0x1cdc420472b8212) (w 0x21d6333882e9083 0x16742d386670e59 0x11c022834e911f 0x441fd8460912b))))) (q (q (q (q (w 0x16842cd8751001e 0x223c26d86110a3a 0x58c23d451d9082 0x1e4629387909083) (w 0x168c2e887370a39 0x23bc54580488a3b 0xc5c3608395071a 0x5742e843959056)) (q (w 0x223c1ca8488911f 0x284c4774395941a 0x89441583bd14da 0x1ed2447c22f0fd6) (w 0xc8c6848a4b07ca 0xf94447804887cb 0x238428e88e510ba 0xdfc0244395872a))) (q (q (w 0x14145a781b086ff 0x74432d855106c2 0xbec4ad82f48363 0x1c2c35b86f1052a) (w 0x92433687c70dba 0x22f443e8cb910ca 0x239c3f5880b11d2 0x8a442481d184ca)) (q (w 0xd862b3882b042e 0x2a428387890a81 0xfbc0e9831f062e 0x154c078810506c2) (w 0x159c415855f11c2 0xef44c4895f11de 0x32e2054c8e51016 0x7dc18bc54304ca)))) (q (q (q (w 0xd8643e88651016 0x1fac432820d062d 0x262443e80a9162e 0x159c415880b077a) (w 0x2a6472895f11de 0xc5e2ff8abd1971 0xf9614188650a86 0xb842a08c2911a1)) (q (w 0x311409e85010a0a 0x323415589b50386 0x154c1de83e510fa 0x2ab4185855f11c2) (w 0x257c47785671056 0x202c47287eb041a 0x9401782988387 0x1404282854111a2))) (q (q (w 0xc2c15589b5188a 0x239c65c8c54804b 0x9414cc26510fa 0x154c1de81c301e2) (w 0x2ab41b2855f11c2 0x23bc2b3882b0152 0xa62012c8e512be 0xd940128229191a)) (q (w 0x23bc2b3882b0152 0x239454e839512be 0x2ab456d40258a3a 0x2a610b830b06a6) (w 0x70e0fb83170159 0x7461de8b1703a1 0x70c1b08aad162d 0x174214cc80b077a)))))) (q (q (q (q (q (w 0x4140e842ab93ea 0xaac0e18299155a 0x1474472895f11de 0x9601283951016) (w 0x99436086131465 0x272c41580250636 0xe544af88ef1016 0xfaa012c51d11ca)) (q (w 0xef41c781c38d52 0xc7c58f83ea83a3 0x2abc57d81e30472 0x20ac10185670533) (w 0x23bc012804903a2 0xe5440583bd12be 0x206a012c51d11ca 0x159c41641d1951a))) (q (q (w 0x57446b42ab8abe 0x1e40b187c88617 0xb5c27780d30b76 0x137c32a86530c32) (w 0xc5c1858238862f 0xe3452583e705da 0x2b040f181c3071e 0xef45578afb18b2)) (q (w 0xaac49b430b8646 0x2a340c08187098a 0x1e4420418183d2 0xb5c27780d30b76) (w 0x137c32a86530c32 0x196c2a681810472 0x2abc57d869b03c6 0xe341db838f06ca)))) (q (q (q (w 0xbb413e838106a6 0xc8c560830b1496 0x61e1de81c28303 0x124012851d0302) (w 0xe4412c86c0804b 0x2402012c049004a 0xd9c49841818cce 0x9f655e827484b3)) (q (w 0xc2e08280f51879 0x6e218bc2491185 0x4dc41741b986ea 0xee43da4361905a) (w 0xe3645487928703 0xbe41c8c2f313e5 0xe560fe8b7707c6 0x12f423b830b0e25))) (q (q (w 0x17142e48b050aae 0xc2e45486d50f26 0x209a1dcc3711151 0x1402443e5877a) (w 0xf9e0a28598800b 0x7920d6c1ad0391 0x167c00585830146 0x238c3eb880e8147)) (q (w 0x15cc00541e59202 0x273c3f344ef8b06 0xe1c0e9454d86e2 0x15ce17d8b648aa3) (w 0x1666477817b11c5 0x2f4a2cfc8a90da9 0x2ba458045bb9a7a 0x2a1a3dac32306b2))))) (q (q (q (q (w 0x16ec01f47eb8f2e 0x2c69e8bf28b77 0x21062618308904f 0x1b2432c4e51a85) (w 0xcfc024406d8436 0x21f4202887e867f 0x225e00583fe911f 0x17ea44ccc931119)) (q (w 0x1f043ef489b809e 0x21da3efcb5f0266 0xddc41748999132 0x3c44b48a3915e) (w 0x22964a187e8912f 0xa9a468c7d311e1 0x2292498c17d01ea 0x16dc41f48a580d6))) (q (q (w 0xe3e1c780489287 0x322a4aac5ad1915 0x16342bc897f8b66 0x262651b86528b1b) (w 0x30da4c7c12513a9 0x12424dac229063e 0x29e2248c5890a2e 0x2b0c41049ff92b6)) (q (w 0x194a509c1e903e2 0x208458b836513ee 0x22324fbc31f0ace 0x12ec4fb8a1f92be) (w 0x29643f08a130b92 0x1e5c3de8935077a 0x21f4340866d0f8a 0x23e24fbca9d1116)))) (q (q (q (w 0x284e54e888b0b6e 0x22024bdca9d12f5 0x284c41f4a338b6e 0x16b43a849f793ee) (w 0x2f743c38aa30922 0x284e271851701e6 0x208443f897b1102 0x257c44685670abe)) (q (w 0xd424fbc55313ee 0x28d61de86630502 0x20fc08481f71681 0x3cc29185b71002) (w 0x28d657d8049146a 0x2a7444586810cd9 0xcac0ed4a379006 0x21fc51a87871497))) (q (q (w 0x58c3c34a359426 0x222a51aca3502d6 0x64a012ca9d004a 0x8940ae85230242) (w 0x9451b81219002 0x27dc509887f146a 0x2eec5cf4a35888e 0x484112815d03b6)) (q (w 0x28dc01241219002 0x16242bb897e804b 0x484012887f146f 0x310a012c447146a) (w 0x222c33687c50f2e 0x2b0c3f04121953a 0x484400822514b2 0x19b43e2879713ee))))))) (q (q (q (q (q (q (w 0x222c012887d0d02 0x9650f8943153a 0x76c37b89c11409 0x138c0ae851b1432) (w 0x143c5af87868243 0x1244958c5902c6 0x138c09088011396 0xb44424163877a)) (q (w 0x2a2c52f80490bb2 0x257c446816310fe 0x58e4108a9d1116 0x1222ecc1f11285) (w 0x48440089cb0532 0xef42de81630b26 0x20842ec895f111a 0x4842d6897e8243))) (q (q (w 0x9647c89f7004a 0x4866018cfb0a81 0x9654e80251115 0x58e33385a31101) (w 0x220c14cca9d1116 0x32c44b84025804a 0x184461745939042 0x1a065928cb88bb3)) (q (w 0x256c0bc81df0165 0x16e030805b054e 0x5fc0be801b12b5 0x13ac362805b08a2) (w 0x83c2b684770ec6 0x1f1c37786dd0e8a 0x13c43e2875d091e 0x60c4dd401b835e)))) (q (q (q (w 0x2643c4845b083e 0x255202dc2151a7a 0x222a059c5b31672 0x105c1814179953a) (w 0x184437041df8a5e 0x123e50b80488607 0x1a6a2b6c1310091 0x2ef458746c5984e)) (q (w 0x1bde1538a728dc3 0x34ba391c3710e45 0x48c02448f98abe 0x24ae49580488247) (w 0x322a4aac9eb0f25 0x155c49b49718b6a 0x4c6098855092ff 0x15fc2778cc50271))) (q (q (w 0x14ac09486148273 0xe661cc804889df 0x122130c2610091 0xd04024425584aa) (w 0x4ae09580488683 0x1221a1c3430091 0x25140244345868a 0x4d619681348aa3)) (q (w 0x4ea096c12d0091 0x46c024413b865a 0x45e08b80488237 0x12208fc11f0091) (w 0x4cc0244127824e 0x96e12d80488267 0x122191c3230091 0x99c024425d84ba))))) (q (q (q (q (w 0x9a6196826884cf 0x122136c32d04d9 0xe1c02446159482 0x251657d8048870f) (w 0x1224ddcb110091 0x295402449c195c2 0xe261c4804893ef 0x12250bcafd0091)) (q (w 0x2afc02447f58fea 0x28d65728048943f 0x1221d1c32d0745 0x1af4024416182c2) (w 0xa8615080488d7b 0x122520cb730091 0x251c02447738ee6 0x293e5a28048928f))) (q (q (w 0x12252acab50091 0x308c024440d881a 0x29ce5ed804894bf 0x312215ac32d0569) (w 0x2ca40244a79865a 0x2a3660680489513 0x1221e4c3c90091 0xcb4438469d8d3a)) (q (w 0x2a5e578804890e3 0x12245bc8b70091 0x1afc024485590aa 0x2abe63180488d7f) (w 0x122173c2e70091 0xcb451549f193e2 0x2ad665580489457 0x12255dcbd70091)))) (q (q (q (w 0x22840244325864a 0x26364c680489143 0x12255eccbd0091 0xcb43234abf9952) (w 0x106e20d80488c8f 0x12233ec67d0091 0xe6c024439d873a 0x291652280488737)) (q (w 0x2cb2229c4530091 0xcb40bd4ac3865a 0x2b2e1968c1682f7 0xd6a56dcd090091) (w 0xcb44d1435b865a 0x2b8659880489347 0x122572cc590091 0xb402449919322))) (q (q (w 0xd661ac8048805b 0x19921d9c3b30091 0x265c0244665865a 0x55e1968156932f) (w 0x30b2574cbe90091 0x28fc0244aed865a 0x6260c48048947f 0x1220e8c1d10091)) (q (w 0x1ed40244af198e6 0x6160c280488f6b 0x34ca163c2c70091 0xcb42cc4afb865a) (w 0x1f7e3ef80488b33 0x77a57ecb5b0091 0x4c402441df865a 0x4c619681388093)))))) (q (q (q (q (q (w 0x251209ccb15031d 0x7a45458a65027a 0x15ac119880f0206 0x257c5f2822d10ea) (w 0x2bd41f6410391e2 0x1ef408786b0865b 0x2a2c65b887487db 0x257c5f28103067a)) (q (w 0x2454407410391e2 0x24564af8909105e 0x2454119852b1825 0x19b43e386b7050a) (w 0x240248ac103196e 0x299630088811646 0x147448a8af58c0e 0x90409e8bb8922b))) (q (q (w 0x27dc1a081ff076e 0x1f1c07886dd0e16 0x19c191872f0d26 0x7fc4f8888083ff) (w 0x8cc11a880f0fde 0xdfc19e882f03d2 0x40c28e8af5122a 0x241a11ac8ff03ff)) (q (w 0x8d647f82350a6e 0xe7248ac2410689 0x2c9c476439d931a 0x6e61b481b893e3) (w 0x11ea57acbdd19c9 0x1ee2580cbdd023a 0x2ccc5d54b0d9742 0x1a8c5828762961f)))) (q (q (q (w 0x2e2a0b8c10502e2 0xb40024137826e 0x180430788b29623 0x20e2307ca9d1172) (w 0x7a442e4b1b90ea 0x28a44b287930e62 0x99448c81370abe 0x28a465b89109453)) (q (w 0x8cc19e81370882 0x20e2220ca291222 0x15c0cfccb7033e 0x222c01c85ff138e) (w 0x244448e84050fae 0x110440c81451452 0x271c1328918938f 0xe42ff83b2938f))) (q (q (w 0x10140cf4039923a 0x1ac5148911028a 0x20644e380391116 0xb448c40398882) (w 0xe633389c70072 0x236a0cfc70b123d 0x170a1d9c15d1496 0x1fdc26181e90eee)) (q (w 0x20e42b0810d045e 0x11061198911044a 0x4ec0c780471431 0x3600684f1035e) (w 0x3441c83bd0659 0x360ae83b30882 0xac41c981ad03a5 0x11c1db832c808f))))) (q (q (q (q (w 0x7545c9818f003e 0xe8a00fc0070012 0x24141a789d91532 0xb2c00e4047876e) (w 0x24944208326803b 0xac400e8a9909f6 0x7c41c81f1008e 0x57456b851f1222)) (q (w 0xc24492400d801a 0x89441c81e907ca 0x244411787f70986 0x57400684890466) (w 0x3172006c039120e 0x7623c84830b2e 0xf845a383af0d3d 0x7e0fe873f0f26))) (q (q (w 0x104c31d86190bcd 0x11e18d86c08073 0x2dbc0c7c4970c69 0x34da0d6c3710d1a) (w 0x139c01f422f8c32 0xc2654e8906807f 0xc9e5368cc10c9d 0xc642f7849f06b5)) (q (w 0xcb661c863b013e 0x63a1d1cadd1201 0xa8c17d8c6b0492 0x1ef449a87c70d6e) (w 0xfac1b28952831f 0x1aa453681e9044a 0x22bc1de823510ba 0x24244e5882e8547)))) (q (q (q (w 0x2df21d9cb07155a 0x2c5c3e287ef0f2e 0x1844417866d11c6 0x19fc1d989cb0bfe) (w 0xef453689091622 0x2edc47f880f1102 0x22bc1de81ff0546 0xecc5848b6287cb)) (q (w 0x23fc1f2804705ce 0x203c45781ff077a 0x114a023c3090546 0x49468c41ff8442) (w 0x2a04297887a8443 0x126c2ca42a38ede 0x77e30c81de85cf 0xece24d84c9112d))) (q (q (w 0xf963b784e50546 0x77a209c37b0d61 0x12c444b41df87ca 0x18744b58467093a) (w 0x139432f852f082e 0x77c151876f1502 0x77c1d98a5e83bf 0x77e3b784e50546)) (q (w 0xff2151c60b1841 0xece235846100e6 0x105c29780730545 0x165404386468547) (w 0xff4243840108ce 0xecc24d84db0546 0x88468b8c510c32 0x1dbc29781df1382)))))))) (q (q (q (q (q (q (q (w 0x18e421041df882e 0x203a110c595199a 0xa8e41789091396 0x136c26485470441) (w 0x186420b84610936 0x2fd40158bcc8767 0x1654015c4e50a92 0x31b21f2cc9112b2)) (q (w 0x10ec15184218c72 0xecc0ef84170cce 0x11062be88d68547 0xa8c22083e50765) (w 0x105c40b872c8547 0xa8c2bd86670ade 0x845768bf48547 0xa8a1f2c41700fe))) (q (q (w 0x882151c3b30876 0x186421b8af30056 0x324415183b312b2 0x1ffc2ca402b8a5a) (w 0x2bec32f80750072 0x55c3328bf5137e 0x77c20b802b000e 0x318409a40078c32)) (q (w 0x13fc283865f09ce 0x18640ef8417000e 0x1d460f800e800f 0x139453c83ff0072) (w 0x13fc53e8bcf0cbe 0xae0038619082e 0x29e41ff84c917f9 0x186420b84e7112e)))) (q (q (q (w 0x3c264843882af 0x22414b85fa8547 0x119c23089e509be 0x2fd408e83fd0802) (w 0x15dc15181df02ae 0x1864003802b0b12 0xf941174089882e 0x1c01585770112)) (q (w 0x1202003c619082e 0x197c44b82a30836 0x15b44ea8bf510ca 0x105c0038ae10c32) (w 0x13fc26d82208057 0x11ec24083ff08c2 0x1c570861907fa 0x349a015c02b082e))) (q (q (w 0x251a044c2a309a6 0xaa0abc41b0cbe 0x1c0ab84170112 0x151c27f40078c32) (w 0x1e20b800709ca 0xae003845d1279 0x2262c585750441 0x55e27384e5112d)) (q (w 0x11a110c0510de9 0x10dc005422f8cce 0x8c23289590a8e 0xac30c841704d2) (w 0xb44e88b231922 0x27442ea827c8047 0x1e00384fd0c32 0x310401c8bdf02ad))))) (q (q (q (q (w 0x8c20b80071486 0x8e4db869a800f 0x3482015c7970b91 0x32fa01cc71319de) (w 0x2974645427d8cf2 0x1ab214bccb90d02 0x9841a14037806e 0xa8e261837c84c3)) (q (w 0x220a1bec4bf0601 0x21dc1b8816313a6 0x2d1c43e43b3804a 0x158c2ab86e71426) (w 0x2dbc34682c10aa6 0x2ddc1f183df05be 0x220c43c888703fa 0xdc4333888102c6))) (q (q (w 0xecc410802510ee 0x22044a187930e7e 0x2e9c44243e58cce 0x2dbc12085db0c5e) (w 0xdc433685ff0662 0xf944cd802510ee 0x16b46018c8a87cb 0x138c28d81250b66)) (q (w 0x2dba20bc6671102 0xb061b883e30582 0xb7c43c888713e5 0xb0433a837107c6) (w 0x9443b8883041e 0x21dc5bb89428837 0x2c141be82a8886f 0x106c38c897f0b92)))) (q (q (q (w 0xb7c16084370d4e 0x2004107867507c6 0x1f143a28797082e 0xecc41083e50f8e) (w 0x221c012887706e2 0x22040b1888310f2 0x16bc4b8437d8cce 0x6bc0ae87b48767)) (q (w 0xf961be86671102 0x1a141f288990d19 0x220c1be851b1a96 0x199c44084e302c6) (w 0x162459a43e5804a 0x199c1d98880882f 0x3540eb87e08767 0x2ec3e282f10eba))) (q (q (w 0x1241b2866d02ce 0x12645208cb90f0e 0x100c20e841f0946 0x162420682a110fa) (w 0x21dc10784e30766 0x220c1f28801004a 0x22041be816102c6 0x32e438040498cce)) (q (w 0x100c20e8a570986 0x162420682a110fa 0x58c44186671102 0x1b7c0eb41618fc2) (w 0x21f420182970cda 0x58c441840d0542 0xeca0ebc6671102 0xdf4024821502c2)))))) (q (q (q (q (q (w 0x2202024c3e51002 0x22020b0c6670b5a 0x10ca14bc667052e 0x11243a9817d0286) (w 0x17242ab801b0ec6 0x1e5c5a385c5160a 0x19b43e387c50dba 0x83c3338161052e)) (q (w 0x9443b8049107e 0x58c44183e51002 0x30c43e888710f2 0x15dc14b83a08037) (w 0x1260b188830aa6 0x130c024816103ad 0xdf443e801b0fc2 0x20040128877041e))) (q (q (w 0x6e0b1888307ca 0x220400d8a370819 0x274a00dc37d0cce 0x9400d88211132) (w 0x6e34281631106 0x220c012889110ed 0x2a8c3c3404982c6 0x284c079843b1a7a)) (q (w 0xa5a0b0c4e30a2e 0x19b42d981610b5a 0x1f444dc80491042 0x6e33388810036) (w 0x223433380b31101 0x168c441401b8036 0x6e00d81788093 0x322a059c02510ed)))) (q (q (q (w 0x2c94304859d119e 0x2a7444586671102 0x199c519883e82c3 0xb447c879318ce) (w 0x58443b888d1106 0x2a74445802517de 0x21fa0b1c01b10fe 0x13aa0ebc01b0b26)) (q (w 0x99c1a142978552 0x9042ff8a4884cf 0x25d4198866d09ea 0x1f442ea86b71372) (w 0x21fc1b8868d0faa 0x154c54e888b0036 0xb4012887702c6 0x82419085c48553))) (q (q (w 0x9443b801b10fe 0xc842c688208643 0x220c0b18553005a 0x4dc440888d02c2) (w 0x58600d887f0552 0x197c66684d30549 0x16b448b871d0b66 0xe2a0b1c6110876)) (q (w 0x134c31f899d0d8a 0xaa62d986791916 0x83c0b08b831109 0x9443b85211116) (w 0xaa2012c01b10fe 0x2004012888d0b5a 0x322a012c04902c6 0x16a44a7899d0af2))))) (q (q (q (q (w 0x27ac44642a98b66 0x32e433687bd0552 0x22144478a9d1116 0x6c43f802502c2) (w 0x58465c8178804b 0x96012804882f3 0x12622a84ad1679 0x31e06380c907c5)) (q (w 0x96012897b1101 0x221443e81790919 0x2a74445856102c2 0x94410801b10fe) (w 0x22040b181d68193 0x220c064802512f6 0x1e4c5bf40c98532 0x6c43f80251042))) (q (q (w 0x6c4b280c88037 0x6e05982991106 0x11a012c6071415 0x2a7445f40b387a2) (w 0x5862e984e88193 0x1f0428388c706b1 0x16a0bcc1890256 0x1804405405b825e)) (q (w 0x7bc4f141d79026 0x10ec25c429986ee 0x180413c8c891016 0x202a154c813138a) (w 0x203c00d871d0c0e 0xaa433385d51646 0x74c2a989888553 0x29dc06c8043156a)))) (q (q (q (w 0x1fec04e84e10456 0x2ad44c384b88643 0xdf619187fb131a 0xe2e30884df1785) (w 0x1d143cb839107c1 0xda433687c70f8a 0x17721c8c49503fa 0x194c3e8880d0c5e)) (q (w 0x20442708321091e 0x1fec1be801b0722 0x20141d28815047e 0xaec1e787fd077a) (w 0xb440982a9136e 0xf1c6128667101e 0x18bc64088108643 0x1c7214cc299103e))) (q (q (w 0xc84405838b146a 0x309414c87fb070e 0xf341de8805074a 0xf3c3fe89b7078e) (w 0x286a14cc667101e 0x16cc2d689f909a6 0x44a190c9b70c22 0x9bc13c801b00d2)) (q (w 0xdf602a8c088227 0x184c64d82550535 0x202c089837d0036 0xa643ec81f90642) (w 0x20141d28667101e 0xf3c3fe83c7077a 0x2042089c2a9136e 0x199c40784950b46))))))) (q (q (q (q (q (q (w 0x1ff4154811306e2 0xef440283a5079e 0x113c00b80368227 0x2e5c00d401788aa) (w 0x4e60408138806f 0x10602e804108a1 0x253c59c8d010e59 0x260214cc57d0b3a)) (q (w 0x180433642a98462 0x12d42b8432191c6 0x174c4c08ac90856 0x136c29a861104be) (w 0x24043de8321059a 0xa1212fc309059a 0x5dc41785a9133a 0x97e14c88f104be))) (q (q (w 0x15c412f8aef0735 0x198419f425f8b4e 0xc2618d801a8533 0x251212ec25d0035) (w 0x1a7446d431b82ba 0x2a5a1bec5231776 0xc6c059439182ba 0xc6e51e81368167)) (q (w 0x2a6c1e48b9d0649 0xe8632e833e8737 0x111219fc323067d 0xcfe19f83230702) (w 0x236a038c0710035 0x199c08b812715ca 0xcf2059c0b3067e 0xcfc05986730316)))) (q (q (q (w 0x62e2c188b48167 0x288a14ec29d0035 0x182449e84ed0d52 0xd2c0ae8238867f) (w 0x13641f5839307e2 0xd4211cc6430ca6 0x8e413a827f08b2 0x1a6c32c865b0cba)) (q (w 0x16b42d98bc50d52 0x21ca11cc3bd0b6e 0xf2647f83b3953a 0x30144db43cd8472) (w 0x26c42d68823178a 0x244446b86130b66 0x32b454943e5953a 0x1f1c3a283eb8d36))) (q (q (w 0x213c5e281f50cda 0x22c42d985b70b5a 0xf944e18659079a 0x204454e89110baa) (w 0xf9654e891111ae 0x2f12206c15d0fe9 0xe04268441b8c7e 0x21342d588fe8857)) (q (w 0x1cb2219c1f5041e 0x206221bc547094a 0x199c42b44398972 0xac40114441909a) (w 0x2bac0e483a116f2 0x48c6188abd070e 0x23520e4c02d0646 0xf1c1cc8b791306))))) (q (q (q (q (w 0x13c0288ae3136e 0x7a42ce81c902da 0x29cc51f404f8b56 0xc8c6448613156e) (w 0x1ff2027c04f04f2 0x4436586f31796 0x544074859d0b4e 0x16ac1e8804f01c6)) (q (w 0x8040f787fc809f 0x38c07387fa81c7 0x2a740f78b1a81c7 0x16ac54e8441009e) (w 0x7d4408404f8b46 0x5a4073c9bd109e 0x83c44940e982ba 0x10e402780e9153a))) (q (q (w 0x72602780e9153a 0x293c52a819b13b9 0x48c618839d070e 0xc8c0e489bb116e) (w 0x13c074802d03d2 0x8240fe881c8393 0x1d240f788308733 0x5bc4dd839d8732)) (q (w 0x20421d0c1c9009e 0xe841f9c3f31896 0xfca027c04f0392 0x29ba071c0e30b56) (w 0x2a740fa88570b46 0x168c40741c98b56 0x2a740e488190cce 0x154413087b88393)))) (q (q (q (w 0x2ad410887d9013a 0xc940f481af1022 0x9821d0c38701ce 0x2742a887c9025a) (w 0xe84105820f0fe2 0x5941e58325070e 0x38c0e480e7079e 0x38e02781e90646)) (q (w 0x26bc3f881f90e91 0x2a542c7849b14ee 0x2664496819b0a96 0x48c5278abd1142) (w 0x7a4191839d116e 0x2a5c4dd816f1576 0x1fd4158892b0d7e 0xd620cdc04f01c6))) (q (q (w 0x7bc22041c98246 0x2a740c9851f1636 0x38c0cd81c91376 0x211a0cdc1e9009e) (w 0x49c08b801303de 0x26ec07681c90336 0x13e191804f01c6 0x38e3f786670fed)) (q (w 0x3b63e481fd108d 0x20620cdc9af06bd 0x20620e4c85703ea 0x7320fcc8390402) (w 0x21620e6c1a50236 0x3fc17b420b957e 0x1420d40ff8d26 0x2b744bc85a30b5a)))))) (q (q (q (q (w 0x22f2130c5090b66 0x264c38842b18c8a 0x99e096826686bf 0x328a1cec61b12d1) (w 0x1e3c20285e1134e 0x180c33387b70a46 0x2e8400d878d0492 0x2e821d0c6670f6e)) (q (w 0xe843cc83f38a36 0x34421d0c6670f6e 0x33443ba441b89be 0x11264af87b28883) (w 0x1eda227c0050035 0xfce3d983f3193a 0x120424386670191 0x162c09a40c988f6))) (q (q (w 0x113c281845389fe 0x19bc28c86170c42 0x1a4c5d98a08889f 0x249a22cc20f000a) (w 0x21bc23080570976 0x2b42ff86011412 0x116400d867d0f1a 0x2a4427f80f10aa6)) (q (w 0x121c24083fd0802 0x113c46d820f08f6 0x1f241ff83f30f72 0xfec22487ab0566) (w 0x2b606487b70f66 0x156425e844b0dc1 0x1e5c2b285c50b92 0x1ef43e280610f3e)))) (q (q (q (w 0x1e34300866d0a86 0x1dc422c801b0cfa 0x121c24083f50802 0x113c46d820f08f6) (w 0x1f241ff83f30f72 0x4c22487ab0566 0x1e3c3d983fb15d2 0x3243db80ad0a2e)) (q (w 0x113c12988da8897 0x11243d582b30f92 0x3243db83f30f72 0x112c07885050aa6) (w 0x94e1fd83ff0f66 0x17fc30080890f19 0x112c078850504a6 0x120405685170f1e))) (q (q (w 0x1f2422788db08f6 0x1ee406487b70566 0xfec3d983ff07e6 0x17b44d18adc8113) (w 0xfec200839d0c72 0x4046538504815b 0x329c4a7425381e2 0x1adc199836506de)) (q (w 0x1e34300866d0f8e 0x1f2422788db015a 0x1eac06487b70566 0x1ee404482530892) (w 0x1ecc1ff848107e6 0xad87f6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8412152194057900466201),(3,15369674953),(5,119860593524869),(6,614076595801589187452196003871),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,876630),(11,8296317647994327530687072294838290),(13,1376296),(14,76170628643448888942133404),(15,38000224642142680950745534671567756873911289323551),(17,2048172),(18,89464975092337560468635655),(21,235851754373152),(22,1876020),(26,161631296610313),(27,2039848),(28,1012719580152844824450391343129),(31,68916741670850387210559620),(32,99135754459967082857816071),(35,14362001472),(36,6652929962923052896213875816955912),(37,510088727061811315073701036176),(39,4362502177),(41,1876103),(42,21542936680),(45,532378599793567362925697572997),(49,10330568530181138620436),(54,7674561691126296838279),(56,84121834545192),(66,9150490359409638965264),(68,7858970574622003527732),(69,7140101458947501073167453675315225),(70,15385147562959034818633),(72,76473708396327772757753880),(73,3726625148993387438100),(74,24483625863555102978187268),(75,106115489988783),(81,68009678128039921961828485),(82,8117504253867792375965),(84,8117436684477735870612),(85,10920940888539839766533),(86,7858970574622003527753),(89,12953264180),(91,7674633752569565028492),(95,262462935697620345009482309662),(98,26296350424615404213313556),(99,11806281034482084618249),(100,80273342496855),(101,14905446628855839596585),(113,136353804320784),(114,8449595192839054729363),(115,1008893188150665249),(116,1008924524164948001),(117,15369609412),(118,67705675727145747735912481),(119,7748434234164989026331),(121,972895731106521223),(123,14942245541958624911366),(125,14647097636781151133702),(127,164714279341457695250605259276708781203481),(129,8301998720050741059670),(131,1013428127954141332),(136,26296055177628833498177540),(137,860271100101074968),(139,84122639949876),(141,86321663205428),(143,117107988783156),(144,5030592245342030360152408532910228),(145,86321931657268),(147,84122639835188),(149,117108257234996),(150,86321663090740),(152,68010231742031315801907253),(153,117107988668468),(154,5756068780064155664437),(155,8322211925),(156,51083019525953786267861078),(157,7822122130718134927413),(167,9150553451591300604024),(169,60147638608557099930869782),(171,117112150016204),(173,972895731106128007),(175,1116980128896811128),(176,76473708689113429878972536),(177,14430052505),(178,104465551319175),(179,4464580475937112850464),(184,3925075450783679209713823856126917268625047558),(187,1878047778220187677),(188,990910679572750388),(189,139098422173749),(192,125358687854692),(193,66196547657539709675143308),(194,7859002109165579575348),(195,1581244),(196,117108995465268),(197,8302003219802078027929),(199,113954688291365544941494313),(204,972865490711109768),(205,1008893187613794337),(206,2150128559605231334346751075393563),(207,8782540869858133471461247117475844),(208,2072748),(212,62870636594538024132509831),(213,986374640124461203),(214,114861382656080365515874348),(216,2799066147986894791331911815439690567355891852),(217,37780887361960107594399764),(218,5030552625516973389041000359534712),(219,11806353092076256960529),(220,15089999660526313381934),(223,106114684526745),(225,12953567420),(228,9150296712871999447073),(230,66497856775239681491230772),(231,66498041319241612252029068),(232,138546787024920),(235,8412616101108034379800),(237,12953469078),(239,125908377215129),(240,3726656680787848798228),(242,564565342824865011926733070377),(243,7637807818416556556438),(252,9150287705672744706081),(255,123708011438132),(258,11806479192864413949969),(261,86869740519454),(268,106115489988780),(270,106114684543129),(271,139102986231965),(272,109414159106183),(279,14362288192),(282,963876433397809238),(284,123159732297824),(286,15089819494550180372486),(287,548888),(290,89464348029149190027550728),(293,1603336997580382213),(294,11363649248705133256724),(296,36573843402994766131306513),(298,95119098552372),(300,11363577191111498047513),(301,92919806599220),(302,125905154768936),(303,9335065928871204012097),(304,9335020878574500782105),(305,127558517186695),(306,1876161),(307,8449455560355992346676),(308,774711505958502453),(310,1026915284114505781),(312,161631296610310),(314,124258908225708),(315,124258237071511),(318,16980345023),(322,123709421092950),(331,239463847423908321833486560805025994892155657390383129),(332,124807187431476),(334,1044926384022028328),(336,8117535783463230349364),(337,1585320400047841297),(338,70125630583470471687495833),(339,14647043593583743614985),(340,1013430875927552145),(341,954848891298914397),(342,1436706559140151340),(344,109959283499049),(346,1135012671898640437),(347,1711498158917820469),(348,12483674284),(350,96725429056282854917668884),(351,1711436584655921197),(352,114859759342582636816474144),(354,1878069770264682541),(355,9298118361792853803060),(358,1139536614907363414),(362,138552827412601),(363,138554371768461),(364,76471494859125663271723153),(366,732891939054826197901163962393),(368,4464580457792821968916),(370,138004279992492),(371,9298167940976811319452),(372,515045321926098099812703469702),(373,186922681524277),(378,14610298719827592028177),(379,20106723552424035064771149813984206852),(381,1387177408666705956),(382,517282369375186869726752533728843304239136),(385,15101141168),(388,12953460776),(389,1393940871415209480194240137420358345258434585),(394,66498779337617298539855896),(395,15385071003414905135145),(397,1531277205459083332),(400,13872915423709123878998),(401,1466420),(402,783720903834050612),(403,139104060506301),(406,2810209715104670895458106916153251977264955445),(411,11363757328497979400217),(413,4612140928723895984157),(414,12953321524),(415,125908444315841),(416,97867541938228),(417,846774597487591476),(418,103365100077108),(419,136350113136736),(425,12953534641),(426,114859759342597481028755488),(427,1585320400450224143),(428,10067542068),(429,5111711971772292256281481385705525),(430,1139528367697231896),(431,381133864946563471140994875046762207502361),(432,1139528367697264668),(433,7121289987050045800602),(441,11806208965891655467037),(446,614083246664664680361223979060),(447,117110941655092),(448,12953469103),(450,1139540462057038013),(451,103915527053364),(452,139100905914420),(453,110512529776785),(454,1589826197825953833),(455,106115556941876),(456,118209245290548),(458,479170744280076426255279550720858522984479),(460,711654509541597217),(461,62870046294222966287826996),(462,1139536614974324905),(464,5132014181162316535764210770976821),(465,1139528366086193238),(470,174826644299806),(471,1585320401255964704),(472,3910993502291873857566),(473,15033172055),(474,981897982156210240),(475,12953575596),(476,15385147562956887072809),(479,977365239832674376),(481,15570813094),(484,15034138720),(485,97868280225942),(486,15033966688),(498,1044959923153338464),(499,29319661219451688064376857),(501,11807042234638062329888),(502,1697903792789823493),(505,7859002106416599171196),(506,80273342496835),(507,3910970977696532979718),(508,8338892201599882748047),(509,108311694327940),(510,109411205955716),(511,116008275722372),(512,124804368744580),(515,12544200348022356475909),(518,118209043963956),(519,11953940561512800755716),(521,1878069767647240212),(522,1013422629590343813),(523,64382863906313925882445969),(525,7969898772232433508497),(528,16980418756),(530,118211795820741),(531,1026932878649892996),(532,1026937276696404100),(533,139102986444978),(537,963817603619627033),(539,1067474622084661334),(540,136353804386328),(544,30528955852333008231235601),(546,106115557081140),(553,42041216894598285814304541987262464053),(555,66498779337646440900501652),(557,8449599695888791535749),(559,15101141185),(567,229253879308365),(568,1513259508011958288),(569,10330469437794794242065),(570,15089914069593136472110),(571,15053020595190753755202),(573,112709740839044),(575,16980123837),(576,113809252466820),(578,8560257638483816030353),(579,120406322233476),(582,4464580495730469937225),(584,7933059331129169125523),(585,117661972242516),(586,36573843402994766265679903),(596,3568500365629846266118971612470086499058311193),(599,86441184830787891767754774),(603,534852666298923245296348700805),(604,117657945710616),(610,623989487689483388551901184148),(611,14942295089804420415504),(613,544759509646406076895413239941),(616,139102986444974),(622,972895727750684807),(628,1139547059529613432),(629,3568289390562598732611920067987327424508715033),(630,125908444365000),(631,1013427027905290373),(633,126035128763687424691183637),(637,106115489988768),(654,123708011126856),(660,16711950549),(662,16711852233),(664,977398225181523992),(665,3579060206902842753046),(667,16711950489),(668,16711753881),(670,1337624618693206057),(673,4464580457792821952520),(674,19647332235236435579551764),(678,309515538592784010789588803604),(679,102265185853586),(680,56825417196149820548546612),(685,1711436585126027349),(694,117108525670452),(697,3434484919370786177160433809689903797452718084),(704,402911604102222175156457729655256865980422),(706,1117016416337518712),(707,8301958157964865118341),(712,1139533865255665820),(716,7896107267044367990837),(719,1265567024655278121),(722,107598235323379624643567657),(733,564565947767651439914572292244),(735,129756332138641),(744,117661166936136),(748,14430052518),(751,117660630065216),(753,1441187618040832017),(754,97867676246166),(760,16980222140),(774,136353871921272),(775,65894316409819773692092480),(778,12617809972),(783,4612122914324513988633),(786,11806353092076257017881),(788,13134536690777708732457),(789,89471357805394803795492870),(790,3568263527607189246879915393821370851401130001),(792,1878069770868924493),(793,37782658519626953905217568),(795,1639378441399271468),(804,4611924725152235003912),(805,15385039467770274029609),(820,2150158270771006118226982751887364),(826,96718677692073663508422681),(827,16711876809),(831,1900737),(833,1711473419906539573),(836,563016480854868028),(839,1265562078530674713),(841,4464440851152645595156),(842,139103456428220),(843,65289853509024612403519621),(848,14499438108649850052614),(849,1787965337157812228),(850,1873533183275270192),(852,1581233),(853,1823994134176776196),(854,1842008532686258180),(855,229254349103172),(856,229252201357332),(857,614087172869493151178835959868),(858,3514653),(859,3547445),(860,9335034403677772824780),(861,124259244040358),(862,16979959860),(863,11141300276),(865,160950945671151468505186172948),(866,137454792868015),(867,3547409),(868,563003283762044957),(870,99135754586070623149301765),(871,3252503),(872,25994340227052891329839108),(875,3449113),(877,3514649),(878,3547417),(881,3318043),(882,27807507699133690547486740),(883,262470492037476332793191841836),(884,3547421),(885,118211795820694),(887,3547423),(888,10330613552982870114321),(891,8052809881137044388154088483864581),(893,3252519),(894,3285287),(898,3449129),(899,3481897),(901,3547433),(902,7637744768021773295756),(903,14352044320389790793794),(904,1783483730447679532),(906,1819512527466643500),(907,139102986444973),(909,12130544221903226470881691335905116169),(910,15168364745),(911,13758963888),(912,17614096554156082120596519043035627536),(913,1265580219130355732),(914,209460992057380),(917,1697903792319922201),(919,206716306792489),(920,1585335794821406752),(921,5571186955377132642324),(922,37783396443450692686323737),(923,13758963905),(924,138551283908638),(926,4464580475937247166496),(930,3547457),(931,136353871233054),(932,1008859096579031064),(933,927837191354343567),(934,3252549),(935,3318085),(936,981902929958609095),(940,4612100385331193577503),(941,3481929),(942,3514697),(943,4612100385331260817440),(944,14942340130748496445506),(945,14610298737421724516418),(946,193528878342176),(947,122105418783588687511167017),(948,29319402933491865948987414),(950,1117012568382709880),(952,80273342496875),(953,8412688192242478899252),(954,10330613552982870097937),(956,1117016417478353016),(958,16980418724),(960,29319845718415974894657558),(964,990910129817288852),(965,517249969057446105599272303691146228449284),(966,1026900988382969956),(967,900800198816596040),(968,1013427027905683604),(971,3514721),(972,954843394345042004),(974,436895896656142365),(975,3416421),(976,1013430876934185105),(977,37782658488106155097006109),(978,10330361346455935041543),(979,118210990121107),(981,864771401797632064),(984,67798335410197147198151780023988142124),(985,1134987379439861884),(987,963850593599782998),(988,684627416702812184),(991,123709420126238),(993,8782540869556344792471200375939080),(996,1008886589873487968),(997,12544348973407935045657),(998,229256563753020),(999,657604719426961424),(1001,4612122914324849532953),(1003,3726625148993387438105),(1007,990910679572586548),(1009,127556772151462),(1011,93091014645392451370721300),(1012,1387164214124421140),(1013,194067829268500),(1025,13909408034862441865241),(1027,1878069770600488980),(1028,107598382910851808959569961),(1039,563003284097843229),(1043,65894427121817113412665477),(1044,1387164214594281513),(1050,10330361345906179227665),(1051,8194885793539350070424046468931616),(1054,139101979811997),(1058,71334740861516989099909265),(1059,711649014467035166),(1066,1008890439237632052),(1069,623989487800123290906336002184),(1070,1581216),(1071,123314344747336099095494722),(1072,20251647521559262446026768),(1073,1026930674324283433),(1075,2072813),(1076,1139536614638911688),(1077,1387177408263987241),(1078,1391669466240679972),(1080,954848892909838389),(1082,117658214146076),(1092,972891882211819716),(1096,68725986828317),(1098,12751806599),(1101,127556637614215),(1102,117661167575174),(1103,2150098845719631791801134525636612),(1105,7896071240446439505981),(1106,30528070408617470172774420),(1108,1878056573977665577),(1119,1117012568181407864),(1121,1878060425221546020),(1125,1116976830361927800),(1127,127558718595277),(1128,529902414494705247877689942041),(1129,1711436585125814331),(1131,123159664599136),(1133,1116972980930379896),(1135,11946786966),(1141,684615317376630808),(1148,15385147560759206092853),(1159,10920940892388331790341),(1162,103364025548837),(1163,13490503846),(1167,6003850754157854623380473691291652),(1169,11363487112520941248532),(1171,3579028655863706583048),(1172,154487894016032),(1173,12751913012),(1175,3210048738393241862152),(1176,8052809881137044388154088483897365),(1177,3383639),(1178,3416445),(1179,563003285909766176),(1180,563005485268705312),(1181,15570722982),(1182,1876166),(1183,544759509646406076895413289100),(1184,1130524467246309524),(1186,12953239604),(1188,1261025489527685125),(1189,1540278906014392345),(1190,977347095474798616),(1192,9150310206077084893214),(1194,1589839394448777284),(1195,977365238222061640),(1197,14647012049144898576388),(1198,2048193),(1199,2072769),(1200,2072639),(1201,11946680470),(1202,3416405),(1203,812187197062818173496804843588),(1206,2892097),(1207,2398346974700163596320),(1209,14352044306644888551455),(1211,1013427028241260745),(1214,1000352269719158944143426002976),(1215,563003285842657312),(1218,139103590645948),(1221,968384434159108228),(1223,7969952819276588228761),(1224,139103389237300),(1225,983009019136208714960300400665),(1226,1441256888481480736),(1227,959348643239198744),(1228,105015844151461),(1229,3416373),(1231,3579060207452397240342),(1232,2793781),(1234,977365239832690760),(1236,9150490368207477612664),(1237,7969952819276588228755),(1238,711654512695975969),(1241,1013430875927584921),(1242,7674768878700193783944),(1243,1564844),(1245,10671562804),(1252,563000534983155732),(1253,563003283292266521),(1254,564566552341255224669725327508),(1255,169882935853116),(1258,7969952819276588228756),(1259,64987179116064012466552977),(1261,93096623194273017586163732),(1263,1878056573507805204),(1264,7822068051783042080809),(1267,8560262144832491298952),(1268,563000535318700068),(1269,1878069770600489028),(1270,118211727753246),(1271,31435650370187261385113608),(1272,693321382779867144933582512148),(1273,58488567378209362339718681320772436000),(1274,118210922348574),(1275,97868145918004),(1276,981897982155882520),(1277,414377898989232148),(1278,11806479192864682352657),(1279,8052809879020944493906429049200644),(1280,125358754791454),(1281,89464348029142593159110694),(1282,972894631259168916),(1283,176478126571552),(1284,981897982156275784),(1286,12953297049),(1287,3579082717203660242976),(1288,7121298993149788815517),(1290,869299193498804257),(1291,16980090932),(1293,15570960557),(1294,4464580475937247068192),(1295,7969795168547397214260),(1296,14428954654),(1298,3579060201952221798408),(1299,12953313437),(1301,702645110458195989),(1302,563009333223923780),(1303,18135842811238431282331656),(1304,29319845655349634978226196),(1308,208919893876828),(1309,74959267587870612826202232),(1313,1022438075987951764),(1314,53802844239533690669473844),(1315,9150598489233889042552),(1317,12953239699),(1318,250085952787394322802864758806),(1319,959364588843016244),(1320,70124191539217157421867076),(1321,129757943144653),(1324,1585320400047562769),(1325,257506036793998641153001570312),(1326,1031444175731146957),(1328,1585335794820947993),(1329,12618590864398670413911),(1330,7895751456832732340264),(1331,154487558414356),(1332,563003285439774740),(1333,2629913),(1334,2072766),(1336,10330505466592283009046),(1338,89464237222577360865640456),(1339,62870636653085369849487502),(1341,7674624745370176069774),(1343,89464237222577360865640473),(1345,117108659953811),(1346,105564323971112),(1347,235299515310100),(1348,968391031362986036),(1349,68725181423645),(1350,7859258841833204129844),(1351,11806353092076122742801),(1352,972895731307806868),(1353,15570935984),(1354,113260906135695),(1357,7674633752569565028488),(1358,249),(1359,963857191877664901),(1360,66497856833787026402869393),(1362,1531279404348022804),(1363,1117010915222388856),(1364,10330568530181138620424),(1365,1585335794821242909),(1366,106115557081245),(1367,864726316317130776),(1368,7895918115861831000198),(1369,13893181606),(1372,563003285440004128),(1375,2072628),(1376,12953469094),(1377,75264081897717704300724277),(1378,1876134),(1379,8302007727800557576352),(1381,5756068781163868618805),(1382,1121524414547656776),(1383,7969898751339095335045),(1384,3579082717203525926944),(1385,97868078956694),(1386,3481957),(1387,972865490711134341),(1388,9335043380636766339217),(1389,959370086669557812),(1390,16980418748),(1391,871608923411475771952847912968),(1392,972894630654926900),(1393,13289111718),(1394,12953116724),(1395,8412616104406569263134),(1400,7895895596213285339188),(1401,9150598491986426708088),(1402,5030582340612753309935096401281144),(1403,14610298723676822274079),(1404,8301827554674377588872),(1406,8117540287063797243956),(1407,12752109740),(1408,544758907139062834766384636038),(1409,11806208974137992618001),(1410,193520556679200),(1413,1139534415615606868),(1414,7969961794035753451544),(1415,534855084593338399711531925639),(1416,436896446344929305),(1417,8412670170691841892436),(1418,84122774044758),(1419,869299194304897169),(1420,9298185943824139755625),(1421,136353804419100),(1422,1139548159376588957),(1423,851249055560073248),(1424,32947139744644019507281964),(1426,15369691343),(1429,16711868629),(1431,15369691337),(1434,66498484090639526938181777),(1435,32038895664264827327799312),(1436,16980287693),(1437,1531277205727518788),(1443,1585320400450560032),(1444,139104865656952),(1445,15570960575),(1446,307041168527758110209454997532),(1448,207993875794555023565875363844),(1449,11806353092076257116189),(1451,125903880372356),(1452,12550766758),(1454,1139534415078727881),(1456,1117010918779379832),(1458,2150098845719447346883892655210500),(1459,62871559003799854209179781),(1460,15637348424),(1461,15168250054),(1463,1711436585125814325),(1464,208924121587772),(1467,11806479192865621934111),(1469,16711868569),(1470,1585320400047513617),(1471,1585320400853147677),(1472,186923151433795),(1474,139105000005852),(1475,972895727750684820),(1476,1531274456545533971),(1478,1044961021591658672),(1479,563003283292291101),(1480,1013427027301343385),(1481,9150292209824074612856),(1484,15570616470),(1485,262470492148165809933201719312),(1488,7969961797884849471620),(1489,1585320400517603359),(1490,1135025313731870844),(1492,12986944723789791436832),(1493,972895731307823254),(1494,1878056576125411401),(1495,1711436584052072507),(1496,118210385412126),(1498,15839133777),(1503,66498779238544706290983045),(1504,138552894521374),(1505,127557308883109),(1506,1008926177124515936),(1507,65894427067769522454855813),(1508,118209446723743),(1511,990910679572783251),(1512,2213847997219260776468),(1513,990910679573217413),(1514,968378385436033159),(1516,3578961113414436593686),(1518,8117540287063193264261),(1521,89464237222577361335427080),(1522,16913186940),(1523,1387155418836803613),(1525,84627943648308485461057558),(1526,1139540462862344349),(1527,16980418780),(1528,1139548158973976733),(1531,1135026966690889852),(1532,14429765779),(1533,11806208975238309601309),(1535,972895731106570390),(1536,99135754523020228232028167),(1537,972894631594926228),(1539,1585320401322909727),(1541,8449622214436684669076),(1543,74959046177398833338679416),(1544,1000352269719158943043914375200),(1545,1013428677710028960),(1548,1387144422915022868),(1549,14314894102872073764880),(1550,1139528917520589001),(1554,12483698833),(1557,2072808),(1560,1458351),(1561,1531292599292960788),(1562,10330505479785952739345),(1564,7563957791726800871560),(1565,68009493665100585403318407),(1567,97866601717799),(1571,228704928890912),(1577,16711852185),(1578,4464580495728322191401),(1579,27918278760),(1581,1130524467044843668),(1587,12987070831176964382751),(1588,15089828501747556081668),(1590,15839568068),(1594,118209446723737),(1599,14020088505352013185053),(1601,14905446628856040955950),(1607,534850246823776878918754173062),(1610,725163654659670032),(1611,17614096554156082120668585983056642079),(1612,8264848494286016135264),(1615,17614096554156082120668585983861948447),(1616,12819202207),(1618,136353133355128),(1622,1441256895997812768),(1623,10330469431197724491796),(1625,8265100695865148883040),(1627,15101075613),(1629,9150287705672744869909),(1632,12819341489),(1633,11806208974137992667153),(1637,136354543009912),(1639,2072777),(1640,1265567024185417748),(1642,30528070408617470642561044),(1644,136354542321694),(1645,12986944717192318681097),(1647,9335169515514951745656),(1648,15975119076206586167301),(1649,1139535515060002990),(1651,89464347903048400192700433),(1652,1031444175731146949),(1653,36573843402994766265679897),(1654,391853301903335431),(1655,10330568516987066195975),(1657,10330505479785952755729),(1658,16980287645),(1659,16980222109),(1660,136349643104280),(1663,9150485859658302169097),(1665,12987070831176427577376),(1666,84628017435291377369079833),(1667,5679688767732671858479633814249497),(1669,16980123817),(1670,15839395889),(1673,70125556787483128968192145),(1674,869299193499558033),(1677,10330415394599735599109),(1678,1585320401255530525),(1679,23690420328),(1680,15089733919008555704326),(1685,119860794826885),(1686,1044959372726878408),(1688,118211594494105),(1693,10330505465492771381255),(1694,995412629462950021),(1695,8302007727800624390277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755596 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282428b84531521 0x3243db8089015a 0xffc3d983fb07e6 0x22623d84870902) (w 0x22435c84010e39 0x1ecc240847b090e 0x94e311801a815b 0x11ec24080ad1411)) (q (w 0x16dc35c40ad890e 0x11ec3d984870112 0x1e5c04588470902 0x19b43e387c50dba) (w 0x2243cc83f50ee2 0xe743c642b3815a 0x100430386010036 0x2b415983f387f6))) (q (q (w 0xfec21042b38f66 0xe843d944218f66 0x11ec24382b313f2 0x1eca1d0c4210902) (w 0x88c09c44499a16 0x3f400b84c30f9e 0x2ea423b84f901e2 0x4c2db80ed168e)) (q (w 0x5dc3ae87971676 0x19b43de87c512ca 0x10141d084490f56 0xfd43b884210f1a) (w 0x2243cc81370d72 0x16f43d980ad07e6 0x11ec24382b313f2 0x168c35c40178902)))) (q (q (q (w 0x224240847b090e 0x5e3d980170f92 0x5c45f85251741 0x1ecc24380890d72) (w 0xda076c48108f6 0x121c00b88bf0fae 0x1e64056848108f6 0x22607687b90112)) (q (w 0x1e32056c39d1585 0x5c45f80ad0112 0x1ecc24383fb0802 0xa1200bc48108f6) (w 0x1f2c09b40898b46 0x3b60978826815b 0x2b1a09cc47914b9 0x13644da41778a4e))) (q (q (w 0xace1e0869a850b 0xb721cec731026d 0x29a409b42dd8c0a 0xb661cf82d88743) (w 0x29121cfc6271641 0xdc435843c186e2 0x12e1e2804a87e7 0x74a024c6010091)) (q (w 0xc3c00d41b18362 0xc46188801a861f 0x6a189c3130035 0x95400d425784ae) (w 0xc16182801a84ab 0x6a1e2c61b0035 0xc7400d44218c26 0xc1e183801a863b))))) (q (q (q (q (w 0x6a040c0810035 0x1ec00d4087810e 0x1d603a801a80f7 0x6a12dc25b0035) (w 0x9ec00d427384e6 0x9e613c801a84f7 0x6a03fc07f0035 0xa7c00d429b8536)) (q (w 0x9ae141826a8037 0x23a134c28304d1 0x10044c8408f8506 0x5e3d9801707fe) (w 0x145409a813109fd 0x155c2e24107820e 0x17ac16982688263 0x9e42fc41358bce))) (q (q (w 0xff43c782530802 0xff420085f48507 0x2e843db429f8842 0x1c3c742d38cce) (w 0xff630186070f1a 0x199c3db851b05a5 0xffe02e8b6485a7 0x2c32224c32315b5)) (q (w 0x199c3db816f0a3e 0x113e5ab878c8897 0x2eb43c785231741 0x1f242af866d0f7a) (w 0x180c33387b70896 0xb4c3cc8017089e 0x2a7446d42d3853e 0x19b2169c2d30897)))) (q (q (q (w 0x236c12486030e56 0x113c16987b9153a 0x2cac3cc4453853e 0xf43c5445988a6) (w 0x29fc16e8be305f6 0x4d222ec06b0492 0x3d422e878d0c12 0x1dc41fa869314e2)) (q (w 0x1adc385840107f6 0x1b7468d87bd126a 0x1e641fe866d0f8e 0x116446d801708a6) (w 0x171209ac2d30f72 0xc5e45483170d0e 0x4d43c780070f1a 0x19b43de87c50f2e))) (q (q (w 0x5c229879907fa 0xa0c09ac45911b6 0x100613c834e8507 0x1d8c4ad88470776) (w 0xb4c3dc877107ea 0x25fc5a3847b827a 0x150c0be8adf065e 0x1d743e386dd026a)) (q (w 0x180433687c50f2e 0x116446d80170506 0x120612782d30f72 0xa9c4bf8b470ec5) (w 0x1dc41fa80f5065e 0xa0c00b82d30f72 0x2d1a243c7c50f2e 0x180433687c50f2e)))))) (q (q (q (q (q (w 0x122622c88db0506 0x1e5c2e2855708f5 0x5c170866d0f8a 0x122430082d30f72) (w 0x18043368135090e 0x93c22c88db0506 0xac3e2424f8902 0x236c14186010cda)) (q (w 0x11ec0be402b88b2 0x1d8c08280f5054e 0x1dc41fa8557066a 0x1f1c35b86dd026a) (w 0x1f143cb8d03049e 0xb4c3dc86010cda 0x12f400b845911b6 0x1e5c2e282830056))) (q (q (w 0x236c300866d0f8a 0xae227828308b2 0xa5414882bf166d 0x93c0b987e8849f) (w 0x1c2c35b893505f6 0x92433687c70f7a 0x114c3cc877107fa 0x83422c88db002e)) (q (w 0x113c16987b90056 0x9cc55641738f56 0x5a41dd834f07d2 0x211c10687cf063e) (w 0x272c00981e903ee 0x5c3d581730056 0xa7a009c2d30f72 0x1ee4009820f026a)))) (q (q (q (w 0x1684083401385a6 0x1f2416984e307f6 0x4e22987990026 0x4c00bc0c90f6d) (w 0xae18483f08027 0xa7a064c1e302d9 0x1ee400985091622 0x5c2d187c905a6)) (q (w 0x41e1018692802f 0x59a09ac22b15f1 0x2b1458c416d841e 0x93e043829c82e7) (w 0x5ce0b985d917c9 0xa741a48257076d 0xa2c13c817284af 0x1ef40bf83e30cda))) (q (q (w 0x1ca44cd86db0e7e 0x4041b782011832 0x19ec1cb8b1c82e7 0xc4c18382b88403) (w 0x7c5a38c9e8507 0x2b6442b81fd0f26 0xffc501401f923a 0x7a145c60514ea)) (q (w 0x20e407885530aaa 0x92467387f7021a 0x1c0c1b889250c0a 0x7e049836706da) (w 0x1dec56a86371011 0x1814202801f09ea 0x3ec3d6836d06e2 0x13044b3401f8126))))) (q (q (q (q (w 0x8f43aa801f08da 0x24c3ab8605080a 0x24741b3828b0082 0x43c07e8605080a) (w 0x7e3ab87030126 0xcc43938ad50c51 0x5bc11f801f0492 0x9e4560401f8c96)) (q (w 0x43e23e81388083 0x3520d4c1cf0351 0x57a06cc0d90086 0x9c134415f825e) (w 0x73e2f684ab05a2 0x23a11ec4d70c76 0x56400b40218042 0x5a0ccc199032e))) (q (q (w 0x5a0ccc199112a 0x2e1c56b84dd022a 0x5a08ac15d044a 0xd3a134c12f023a) (w 0x2f7215fc27b02d6 0x1e9c00b42d19a7a 0x5740ca807d00e6 0x10ec32f85fc80e7)) (q (w 0x16cc47f407d9a62 0xfa42d68bc487d3 0x138c60143e991fe 0x204447f83e9024a) (w 0x2a7448843e991e6 0x162420e850687e3 0xfee0ae885487eb 0x17ea1fec49b0d31)))) (q (q (q (w 0x8ea1ffc43f04f6 0x2060ca81930102 0xc4405084d901a5 0x1340cb89b70476) (w 0x2046598071057e 0x16b42d98bab178a 0x2a42026c3d102ba 0xca412b40818846)) (q (w 0xc3c182826d0572 0x94c13c801b053a 0x65618e819a8327 0x31d400d83290505) (w 0x9e4210801a832f 0x9b63018a0284af 0x17da15fc1511495 0x2b14485430f84f2))) (q (q (w 0xd24660829a8623 0x8e611c88b0883b 0x18fc326832707f9 0xff62d985ad178a) (w 0x1b12211cabf1225 0x17c434883890936 0x235a1c4c6790c7e 0x24c472443f8b5a)) (q (w 0xff430486111216 0x2f1459c88f3021a 0x113e46b85b3087e 0x2f142278cf71061) (w 0x235c2d98423087e 0x10841fe44239226 0xff648988d70846 0x16cc1c485ad0769))))))) (q (q (q (q (q (q (w 0x127c636443f88fe 0x2fbc31c85ad076a 0x113e56e847f0b66 0x16b41da863f14a5) (w 0x1a62229c5b30842 0x16b41da863f064e 0xc9e22985b30842 0x786086856103c1)) (q (w 0x22b40f08cf71049 0x16b41da8b390712 0xc9e2d988b3064e 0xef458b43b5889e) (w 0x116600281d088a7 0x2fda1ffc25307fd 0x23bc2d987370b5a 0x16b428784c488db))) (q (q (w 0x1a6c32e81da88f7 0x293223ec3bd03b7 0x2c440fb848184de 0x574288881b15c6) (w 0x246c5e0847d027a 0x11b428483bd04ca 0xef40ae81da88db 0x121e308867e83b7)) (q (w 0x2c443eb82651235 0x121e09b848711de 0x6c214dc2550535 0xc1c52840298052) (w 0x195a0d8c42104e6 0x8f41e2863d0626 0x12ac095865f014e 0x33a4605863b09fe)))) (q (q (q (w 0x89c26b84ef0f42 0x233a053c52b1826 0x286c172423d8c12 0xc1e1168a1085cb) (w 0x44007800b002d 0x194a007c4cd0017 0x2a008c4d70c86 0x14542d0859b1826)) (q (w 0x166c0c5800a8913 0x4bc051418b8b42 0x2ec330801306a2 0x9fc17783f9017a) (w 0x28e1dd8a83060e 0x5dc2ce85a70015 0x1c403d80128177 0x9ec0b586be80e3))) (q (q (w 0x2f61b88ab880f7 0x2a0b5c55f0f99 0x1a0c49041778b72 0x125e67b882a891f) (w 0x33dc0bbc5b102ed 0xe240054499909a 0x12762d985ad0713 0x1f143cb82ab0b89)) (q (w 0x128e25e85c08557 0x5ce40d81731075 0x2a156c2ad0755 0x1b7404540b98172) (w 0x22e3e287970f8e 0x1c521d5c5b7109d 0x16b400544a58bc6 0x12d667b84b18b66))))) (q (q (q (q (w 0xed445d44bf9036 0x4dc1d18be4876b 0xaaa1d1c36506e2 0xaae456882d0412) (w 0x19ac58d88a318fd 0x13261048d1c898b 0x40a155c2ab11f9 0x23445d41038cce)) (q (w 0xf0a266c8ab1166 0x93c00d82c9136e 0x6e13c8253010e 0x2b12043c86917dd) (w 0x24ec63a424f84f2 0x6541f542c984f2 0x16b42db800b1526 0xb220cac6790b66))) (q (q (w 0x1540ca43c38842 0x202c409881b0c02 0xd4202ac4210786 0x44c2fd893b0a22) (w 0x93c02a82790592 0x22c33640558842 0x23744778b1910b2 0x24ec1f28bc91856)) (q (w 0x108400a82790bee 0xc3a045c16f0a12 0x93c04587d307ca 0x156210805502de) (w 0x22ea045ca851589 0x23462b4113864e 0x22c45986010226 0x15602a88ab1162)))) (q (q (q (w 0x15602a82790bb1 0x133c21b8ce31a59 0x1fbc18e86550c9e 0x6c43e287970546) (w 0x240419084050c02 0x23fc4718a6d010e 0x22e210813717ca 0xf1c038828304ad)) (q (w 0x24ec5cc834902a2 0x12e4089c42104f2 0x1541e4808b0fa6 0x2f942108c2a8117) (w 0x1f4c00d84b882a3 0x154045815111ae 0x4202ac0550bbe 0x196401180890626))) (q (q (w 0x8e21082790bee 0x15602a808b8cce 0x5460208661061d 0x2a4c25883d1045d) (w 0x15602a83090842 0x17ac31784031459 0x6562ea825d0bd2 0x18520d8c9eb0f79)) (q (w 0x1ec14f825b083a 0x1084191827917f2 0xa7a12bc055049f 0x65212ec07500fe) (w 0x1d45584195878a 0x95420e829d068a 0xd341a489b7079e 0x94c19182790036)))))) (q (q (q (q (q (w 0x1d655f8be48037 0x6c212ac25700aa 0x238c4808321080a 0x1542af81950cce) (w 0x95412b80550036 0x12c200dc2570792 0x15618484211526 0x6a0cac5a70711)) (q (w 0x25fc64f401b8116 0x340c33a8b77168e 0x24d43cb83710582 0x1ef43e288fd0e8a) (w 0x19b4615884b0f8e 0x23845898bc9041e 0x2b142ec893b101a 0x230447b82790226))) (q (q (w 0x154456842111e6 0x22e00d84930036 0x22c0d8c5a30925 0xa6a045c24f0036) (w 0xd241e389b70506 0x93e210832304f2 0x6e00d808b0925 0x22e50e87670e79)) (q (w 0x9560ea80e70951 0xcca12bc2231669 0xa04174429b81f6 0x1f9404f808300fa) (w 0x22a03ec8251156 0x1a8c35582bd15ee 0x50c02f87450d6e 0xb842a187c7027e)))) (q (q (q (w 0xd2a02fc1f70cda 0xc8c027815d132a 0x2ec40fb8804853b 0xb8658888048593) (w 0xa3a187c08f05d1 0x5641378af1122a 0x566191892b0692 0x1a8a189c90f080d)) (q (w 0x2bdc07a87c300b2 0x346c3a2862500be 0x19b43e386dd041e 0x345202cc16d06da) (w 0x2d1c3b04321877a 0x23ba193c3af1752 0x103a1a2c82b096a 0x3ec00184f90fd2))) (q (q (w 0x8fc01e8b05029a 0x1f1c35b874d0d9e 0x1f143cb87bd12ca 0x1fa42ae840e807b) (w 0xc07e8b8909f2 0x1ef44b287c70d6e 0x1aac01d81d88007 0xc9c3e386ef007a)) (q (w 0x5411f87c50f2e 0x4138403b826e 0x4dc00a87150076 0x29b448940018df6) (w 0x2c1420784f88077 0x9b41478247065e 0x25943e3870b0002 0xc9c00181a30f7a))))) (q (q (q (q (w 0xebc57b874d047e 0xdbc33687c50f2e 0x1b8c00d81fd02ce 0x541d383a90e2a) (w 0x29b45f24001826e 0x181c53688ee807b 0x29b448d40fb8036 0x2cbc0a6c01b0c06)) (q (w 0xf4000824781f6 0x742000c3a50076 0xe94000826d94da 0xec0fe896e8003) (w 0x9b400d836d0486 0xbaa000c3a50002 0x19b402c87bd12ca 0xf201dc01b07fa))) (q (q (w 0x16607d814d165e 0xee09b80150076 0x2d3446485611701 0x259436e816f04aa) (w 0x1f1c3a283e30f7a 0x99c5d240fb83ea 0x2f9441d832306a2 0x984489414d95ba)) (q (w 0x9bc0a6800511fe 0x3ec1b982c3051e 0x1d1438583e306ca 0x4dc00a866d0f8e) (w 0x16401d81f50036 0xe941d383a90002 0x16dc25a881c8003 0x20ba07dcbc10077)))) (q (q (q (w 0x3ee07d8be50932 0xdbc1fe820902cd 0xe9402c80fb029b 0x164202cc001026e) (w 0x8240d78ad106ca 0x1d2407d81d10ac2 0x4dc5884267826e 0xeac47f426d8036)) (q (w 0x402c826704da 0xed40234001826e 0x76c45d4059826e 0x4dc0238a6d1036) (w 0x277c25a883284cf 0x22ea136c01b089e 0x1e741368271890e 0x4243de8137008e))) (q (q (w 0x99c1fe801b0cda 0x409b8047048e 0x1af42064247874a 0x9c2136c1d111d6) (w 0x11c1368005089e 0x982138c01b026e 0x9b41388913087e 0x98609b80470036)) (q (w 0x16dc01d81e110a1 0xeac5e0801b089e 0x40238261048e 0xa6c57b4001826e) (w 0x2f8c13783108077 0x275c472805d004a 0x21ac01d80311932 0x39c0cd883102ba)))))))) (q (q (q (q (q (q (q (w 0xf8c17581e903fa 0x1d1438586b712ca 0x2a2c33687c70f7a 0x75400083710036) (w 0x1d7a0f0c509002a 0x91e1b881fd0abe 0x9864728b2f1215 0x91c0f086070c06)) (q (w 0x91c1e480010036 0x157c34441e18002 0xdc43af424786e2 0x66c4eb884884db) (w 0x3a42db87fd03d2 0x1f4c0f082470c0e 0x9b41b889c901e2 0x3a6000801b0abe))) (q (q (w 0xcb434682410e49 0x238c480808302ee 0x1fbc407882f109a 0x157c1b883d10d0a) (w 0x181c30186670fa6 0x84407482470bfe 0x2724078826d03d2 0xdc400d8a8b0abe)) (q (w 0xeac074c1e10002 0x3a607483c903c2 0x19b43e2879718cd 0x218c0b188128337) (w 0x6c301802d03c3 0x13c2e242479622 0x19b43e2879704db 0x91c00080e90abe)))) (q (q (q (w 0x91e074801b0a12 0x66c301802d1201 0x26ec407419b8cce 0x66c3338735109a) (w 0x26ec40942718036 0x2c4214dc02d10a2 0x9c4301829b0cce 0x6c00082470336)) (q (w 0xdd412a419b81d2 0x1b7414e83e31022 0x13c48688c90e8a 0x180c016890a848f) (w 0x91c1d542718cda 0x9c43e3866711fe 0x400d80e90336 0x1aa451c83ee81d3))) (q (q (w 0x5ae0b587bc8337 0xb8c147832f1865 0x5ac1bc836b055a 0x1ef44b287c70e16) (w 0x2cbc45542478cda 0x181c301867f1166 0x6c12382718bfe 0x2c7a123c509002a)) (q (w 0x7dc398428f83d2 0x70c147833c8537 0xa3e0ae892a8387 0x1e5c14d81c3100a) (w 0xa6e2af866d0f8a 0xe9400d824704e2 0x2ec41328a00848f 0xa54171803484cb))))) (q (q (q (q (w 0x99401ac2491406 0x1bf433687c70e16 0x3a412383ad0e76 0x6c13880010036) (w 0x2c44557426581d2 0x994284801b0386 0x157c07483a5048e 0x6074822f0002)) (q (w 0x4123c3cd1161 0x15a41cf400181d2 0xf22074c68d0d16 0x996472890b165e) (w 0xf414ac5a30001 0x24d407442ad874a 0xea41d3866d0f7a 0x5644c9880e81d3))) (q (q (w 0x5661b2837107aa 0x23141d28af701d2 0x1f1c38586dd0cce 0x199c3df801b0cda) (w 0xe940ac40e98002 0xd40274159918a 0x2bdc37d815907c6 0x1b7438587bf002a)) (q (w 0x6c33687c70e8a 0x54156829501d2 0xb9201ac0010cce 0x136c34d83030c22) (w 0x5662d1804681d3 0x401a82958cce 0x168c07488e2806b 0x932156c01b0c0e)))) (q (q (q (w 0x65467b89011456 0x167402382cd04be 0x3c41ad41958112 0x21d44918583013e) (w 0x7a40f7804f01c6 0x2f941ba83e31986 0x19ac3a286b7032a 0x22408180470036)) (q (w 0xaec2d185ab109a 0x433382ad006a 0xab433687c7074a 0x61d280010cce) (w 0x82401ac1fd01f5 0x13a081c3fd07c2 0xf74081819586e2 0x1f1c3a2810387c2))) (q (q (w 0x7be33380010cda 0x244c45d848704cd 0x92126ca6d0036 0x1ec456286ad04de) (w 0x23418984a3099a 0x7ec25d807d088e 0x2e242e285c103d2 0x259449a8797100a)) (q (w 0x1ef43e288030e16 0xa6c545866d0f8e 0x22c44538bb10abe 0x1a1433380150036) (w 0x122c2db81ef049a 0x962d685b30016 0x1e5c2e281e90335 0x19b43de87c5126a)))))) (q (q (q (q (q (w 0x93401283cd0abe 0x12d41cc402583de 0xff40fe87390b6e 0x19b43e3874507c2) (w 0x16203ec0250002 0x66e2118059877a 0x1f6012801b00fa 0x1d141f0819507b9)) (q (w 0x1f920cac66d0f8e 0x26dc0fd86430b7e 0x16b42d9800b1762 0x17042e284bb077a) (w 0x91c2af8d1f04cf 0x94000807d032a 0x1f624e8458804b 0x1f1c3a28103008d))) (q (q (w 0x199c00080250cda 0x16602c824c804b 0x1ef402c855f0589 0x70c17041038cda) (w 0x40c2af801b081a 0x199c023824700b2 0x99c01282bb03de 0x157c33687c50f2e)) (q (w 0x7bc023824700b2 0x1662d180258cce 0x97c40784331439 0x199c000805917ca) (w 0x5640008195004a 0x1a92012c0250cce 0x23ba02cc8f906e2 0x246a081cb2f010e)))) (q (q (q (w 0x181c2ff81031856 0x7820cac01b0c06 0x65402c802d1622 0x181c000850904c2) (w 0x16600d80250c06 0x90447c877d17c9 0x199c19888ff1202 0xe8c1ee873f1336)) (q (w 0x6c01286030002 0x401681808003 0x6c012860300b2 0x166138801a8003) (w 0x9400081e1845e 0x238c26d8b4a8003 0x6c30385ff0b46 0x40128667055a))) (q (q (w 0x963b28bee8003 0x7be1d383270e29 0x5742918c8f08d1 0x12fc30c808309be) (w 0x7bc4c98031068a 0x1fe407d8af70076 0xf5c1e980251076 0xbe417982ff002a)) (q (w 0xbac3e287970dba 0x1adc3de896517ce 0xc9c04540258f8e 0x1f143cb8667002a) (w 0x19b43de896505d6 0xd5c0ee403b8036 0x1f143cb87c70dde 0x213c5bb835e8117))))) (q (q (q (q (w 0x93207dc8110b6e 0x1a320cdc01b0336 0x11bc2e541dd86d6 0x68c045876110be) (w 0x1f143cb87bd075e 0x23e4136408b8dc6 0x1f143cb87bd0abe 0x70c55741a38cda)) (q (w 0xea0e1c55f0536 0xb45f38025006a 0x1adc33380010206 0x9600d866d0f8e) (w 0x9401acc2b17c9 0x16943f940258c12 0x1c7c329849709b2 0x16cc2d6800b0c7e))) (q (q (w 0x40e00082f10036 0xec001808b1781 0xd9c1ec83d305d6 0x20a4641874f08ea) (w 0x25945f381031236 0x1adc01282ff0f3e 0x5433687bd0f8e 0x400d82f30cce)) (q (w 0x94333801b00fa 0xb641c588e28007 0x26dc5bf83610b4a 0x2f9403a87ef1202) (w 0x1e5c0128003007a 0x19b43de87c50f3e 0x4178801b05fe 0x6c0cd84230cce)))) (q (q (q (w 0x2c25d8b8c8007 0x1f143cb85ad0b82 0xbc42af8609164a 0x68c023866d0002) (w 0x5aa012c6670006 0x22cc1de85c5142a 0xee3e287970abe 0xf645581631009)) (q (w 0x20ac405822509f5 0x18bc01e864f0c22 0x9241b288c30e56 0x1ef401d808d1152) (w 0x11c1788a8b0cda 0x6c00080030346 0x99a01dc0250cce 0x22cc01e840512aa))) (q (q (w 0xec00281c3077a 0x6c0d18047004a 0x96001855f0cce 0x1144143805d0ae5) (w 0xfb41f980fd09e6 0xb4130842d06e2 0x243446485d7127a 0x1f1c35b87bd0472)) (q (w 0x2a8201dc7c50eba 0x10340918223070e 0x20c407d803d8722 0x243446485530ad6) (w 0xbfc3f882f905e6 0xee402786dd0e8a 0x1f1c000803b1216 0x6c001866d0f7a))))))) (q (q (q (q (q (q (w 0x199c01288ff0472 0x1c741fd83e480bb 0x17424688e50c22 0x401d890b0772) (w 0x8e433687bd0006 0x6c333802511fe 0x17fc0ca80348007 0x121201ac003004b)) (q (w 0x218c3f9881309be 0xbfc4f4802d1622 0x180c2ff850900b2 0x6c00080030512) (w 0x27a201dc0350abe 0xc144802d0abe 0x60401a801b0002 0xec00d80030c06))) (q (q (w 0x180c132800303c2 0xe00d80030c0e 0x96455f40358b46 0x1b7435b89930e22) (w 0x2134219866d0f8e 0x2f9412f85ab06ba 0xbcc17c8035118a 0x199c00a801b0002)) (q (w 0xa54001403b8006 0x164012803a80b3 0x1b9c02b8048804b 0x234c09a8631080a) (w 0xb5c48084c50ab6 0x194c47186090c5e 0x24d43ae83030caa 0xbc433687bd0f8a)))) (q (q (q (w 0xbcc1e880250d0a 0x199c462890305f2 0x19ac01a80e309c2 0xc000801b05fe) (w 0x942ff8654804b 0xbfc01a80e309c2 0x4178801b0cd6 0xc33381590006)) (q (w 0x2e8c6128bb48003 0x6dc320884b0fda 0xe941e389b7079e 0xe9c4f9400394da) (w 0x184415b8650804b 0xea417889f311c2 0xb0439e816709b2 0x16b40fe8b770016))) (q (q (w 0x230447b89ed0b66 0x1f143cb87bd126a 0x23cc1b88a8f0fda 0x6c33687c70e8a) (w 0xc47e84930002 0x1f1c3a287c50f2e 0x400d88f30cda 0xa7401e89e0806b)) (q (w 0x44788b11101a 0x17142a986670036 0xc1558035009e 0x1f1c3e287450f2e) (w 0x23cc00d83d10cda 0x330434c40038002 0x684585800b0022 0x16742d38a6d10ce))))) (q (q (q (q (w 0xc00081b0806b 0x23d459784928007 0xc30388e10c06 0x2a001c0010036) (w 0x19a201dc59d047a 0x1b745388b471a06 0x1e5c0fb81310f8e 0x76c456403d8f8a)) (q (w 0xf2024c0010006 0x7dc3e3806b19c2 0x27b433688e100b3 0x2c442ff861111fa) (w 0x124406867f12be 0x22b446088f70a12 0x4479801b0006 0x40d880010926))) (q (q (w 0xe033871a8003 0x6e3e287971555 0x1d42024c41f18b5 0xb442d6898b1356) (w 0x2e9202ec5b30a2e 0xb1c1ac834104b6 0x1a8a033c07b0646 0x3d436e895b0f4a)) (q (w 0x1f1c17c8af7020a 0x19b40b68ceb00be 0x346c17b405f841e 0xf841d481b880eb) (w 0x11dc3b080cb02ce 0x181c0988b77168e 0x1e5c68187c70e8a 0x203dc72f0f8a)))) (q (q (q (w 0x49412b407d9672 0x23609482d28117 0x16cc2d6807d0015 0x3ee674878880fb) (w 0x110c0768bcf053d 0x108413c85fb0a1a 0x408981730b12 0x1f42d985ad0016)) (q (w 0x3f402a88ba81fb 0x1f403340fd80fa 0x27ca033c00101fa 0x1d1449a87970582) (w 0x1ef43e283a9074e 0xdc433684950f8e 0x75a07ec0e700fb 0x44c40280fd0272))) (q (q (w 0x2c2db85a30002 0x19c22385b30b5a 0x3f611f8509002a 0x40e03e8b8f1049) (w 0x16dc07e81130ff9 0xb041d4886081fb 0x1f424a816716ee 0x24d43e3874506e2)) (q (w 0x98a03ec66d0f7a 0xa0c54941358bfe 0x4d43308bd5078e 0x16cc2d6800b0bfe) (w 0x12f4390413584f6 0xb042e4897f05be 0xdc40738ceb02ce 0x16dc2d18a211762)))))) (q (q (q (q (q (w 0x16cc2d6800b0916 0x5bc284801500ce 0x1ef449a87c70e8a 0x19b43e2879716fa) (w 0x50c0b8415981fa 0x7dc0bf817d01ea 0x1844ff82a682c7 0x1f4453876302c6)) (q (w 0x1e5c5be8b470262 0x19b43e387c50dba 0xb040d6407d83ee 0x1b5436d89350e86) (w 0x113438781630f52 0x25fc30085c9168e 0xe7a0b1c1f706e2 0x2ddc1608b6f0752))) (q (q (w 0x1e4c3a289350cea 0x23320b5c1f70f36 0x5ac0b141718272 0x18040b8860f0c02) (w 0x1f6005848b00fa 0x1f40ac813915cd 0x2c2db800101fa 0x19c22385b30b5a)) (q (w 0x13203ec509002a 0x1424408851b07d2 0x16dc2d1800109e2 0x33cc082895a809b) (w 0x25cc38c8301186a 0x24d41f182c115ee 0x1ef41d487450dba 0xdc4336873d0f8e)))) (q (q (q (w 0x4e448540fd83ea 0x22c402680fd0c02 0x403e88c9109e 0x16b400585b70b46) (w 0x142400a80670b66 0x4ac601404d80aa 0x93a033c4e30a36 0x83c164404d809a)) (q (w 0xd94454891a80fb 0x566092808b01f6 0x2b9428789971805 0x16b400584e3128a) (w 0xe3c20b41638b66 0x1f643fd816b8ada 0x5660ac800a82e3 0x2fec1b982f3192d))) (q (q (w 0x19b43e38745029a 0x2ce423688ba829b 0x42d985ad0016 0x20ec2ac814c82e7) (w 0x17145a3855302b2 0x29643fc817303fa 0x168c40d8bc11242 0x16b40058b390916)) (q (w 0x1ef411f80010b66 0x181c33687c50f2e 0x22a4459414d809a 0x49404580fb06ca) (w 0x130c03d81030fca 0x1e5c2e285530b92 0x1ef449a848f0f8a 0x2ce402686070cda))))) (q (q (q (q (w 0x42d985ad0016 0xdc406581668117 0x210c04588048197 0x1d843d4818f0196) (w 0x122c2db848f0e1e 0x16cc2d6800b1672 0x1ef449a823f0002 0x17142ab85c9097a)) (q (w 0x181c33687c50f2e 0x300a045c14d009a 0xc7c19040cb824a 0x146c06587db0207) (w 0x16b4005800109c6 0x17242618b8f0b66 0x181c33687c50f2e 0x1241594159809a))) (q (q (w 0x364060808f0042 0x8a404f804981aa 0x1fec3ec831f050a 0x130c2a9808b02b2) (w 0x17242e28b8f0976 0x16b400585b70002 0x1f143cb84470b66 0x53402686070cda)) (q (w 0xabc3a58a7a8117 0x1624092835b127e 0x1f9441284d9013e 0x2c52c81f103fa) (w 0x3ec428415983d2 0xe644548589024a 0x2c0ac8bb106e2 0x564073880482b3)))) (q (q (q (w 0x32c08189ac82b3 0x16dc00084e30a36 0x40e2d985ad0016 0xa1404f85890091) (w 0x1f643fd84d9063e 0x40c3fe8a5903e2 0x53404581e902b2 0x19b43de87c50f2e)) (q (w 0x181c22385b70b46 0x16b40058b39009a 0x2012024c0010b66 0x58c40a823f00f6) (w 0x16dc03387fd009a 0x2c59c804903a2 0x22e00085b30b5a 0x7ec0f881711009))) (q (q (w 0x1ff404581e901ce 0x168c000804900ce 0x16cc2d6800b0b6e 0x50c124891e8093) (w 0xac40358bc11236 0x346c538870b088e 0x3ec07a87c70dba 0x17142a9869301e2)) (q (w 0x12433687c50f2e 0x2c59c804d0c0e 0x22e00085b30b5a 0xf4073c45d10a1) (w 0x2ce42db848f0116 0x1c2c22382b10016 0x29c43de89350d6e 0x3d43e386dd1a36))))))))) (q (q (q (q (q (q (q (q (w 0x154c34980f101f6 0x19b43e287970b8a 0x16b402686070092 0x16201ec0010b66) (w 0x214c0734059802a 0xf41e8817300b2 0x3c407a855301f6 0x1a4c5388d1b0b8a)) (q (w 0x16b42d980010a12 0x1b7422382b10b6e 0x24d43e386b70e16 0x19b43e287970f7a) (w 0xf602686070092 0x36418780210995 0xc7c142809f0b12 0x1f43ee881d09b2))) (q (q (w 0x2c0f4820303ee 0x3ec002402182de 0x171401e80f10aa6 0x1e5c5be80210d26) (w 0x1424024866d0f8a 0x16dc2d685b30002 0x860268607088e 0x108c1f980f11805)) (q (w 0x1ef428d84e31162 0x16b400580670cda 0x13430380010b66 0xf3201ec5a30042) (w 0x204401e85a30042 0x18aa01ec5a30042 0x1be407d890b0492 0x50c41886a10b12)))) (q (q (q (w 0x1a4c0be80f10202 0x16cc2d6800b0002 0x1ac2db884f1192 0x19b43e3870b0dba) (w 0x840268607007a 0x7d412340498b46 0xf42db884f0092 0x242a024c5a30042)) (q (w 0x3ec20180190bc2 0x6bc2c482a116a2 0x3c4464800b09e2 0x20c41bb80fe8033) (w 0x251445884230032 0x5f409e80dd0286 0x16b42d980010d26 0x16dc42788c9121a))) (q (q (w 0x1e7c3e386dd00d6 0x181c01e866d0f7a 0x1242d18021009a 0x20c40b587f08033) (w 0x7d40f581f31162 0xf4024801903d2 0x168c0008021109e 0x16cc2d6800b0b6e)) (q (w 0xea44b98c1a8033 0xb0431681670e7a 0x1f1c3a2837116ee 0x1e5c09887bd126a) (w 0x1182010c66d0f8a 0x145c20884d30876 0x4089880b04a6 0x642d985ad0016))))) (q (q (q (q (w 0x12659c88ee807b 0x16b400584e31a62 0x13600080190b66 0x166124886d1051) (w 0xfd428388e70806 0x1f61b88589024a 0x2c03e8b8f1055 0x146c00c85b30b5a)) (q (w 0x4e4431407d8002 0x4455807d0117 0x642d985ad0016 0x10ec444404d809a) (w 0x134208807d89a6 0x16cc2d6800b0a36 0x145c03e404d8002 0x64405807d8822))) (q (q (w 0x42d985ad0016 0x76c01ec03d009a 0x202c39b803c809b 0x16b40058019009a) (w 0x32c415403d8b66 0x6427189f503e2 0x16cc2d6800b0a36 0x464009404d8002)) (q (w 0x144417481910136 0x20c26a8463087a 0x134208898f135a 0x2c2db80010a36) (w 0x1360f485b30b5a 0x2eac23180450025 0x135402e849101da 0x145c20887d90ff6)))) (q (q (q (w 0x1ff440581fb03e2 0x16dc000803d009a 0x642d985ad0016 0x262c1738b0e8027) (w 0x2b8427f856d132e 0x2a2460e84111806 0x4c033880b0a2e 0x2c2d1800109c6)) (q (w 0x4e00c85b30b5a 0x1e5c2e480210091 0x2c245866d0f8a 0x27d400085b30b5a) (w 0x8600c88e9117a 0x17fc01ec2790bf5 0x5a022c50d0042 0x20ac2c480ed179e))) (q (q (w 0x2ce447789cb026a 0x2c45580450042 0x400c85b30b5a 0x94c23540218026) (w 0x141c078854300ae 0x17142e485530976 0x4c33687c50f2e 0x16b400584110a2e)) (q (w 0x2b2a022c0010b66 0x1fc24d85011602 0x1bac23384611136 0x104428b84e30876) (w 0x401080450bfe 0x5bc2d985ad0016 0xdc402440218026 0x23a445e800100be)))))) (q (q (q (q (q (w 0x2c4fa88ab0116 0x4c00c85b30b5a 0x4010807d0002 0x862d985ad0016) (w 0xacc1b1404580aa 0x196433081c70382 0x3ec05281cf0956 0x2c0008ce90c76)) (q (w 0x2572026c5b30b5a 0x1aa432984a118b6 0x239c124833501e2 0x5cc4e5882b009a) (w 0x17142e485530976 0x1f1c3e286b70f2e 0x16cc2d6800b0cda 0xf4400980010032))) (q (q (w 0x404580450042 0x1142d985ad0016 0x16b400580210e6e 0x135458740218b66) (w 0x162402e89d51602 0x20743ee85170822 0x80c10681f713ea 0x16cc2d6800b0b6e)) (q (w 0x114010824e808b 0x13600c80010026 0xa844158a610091 0x1f143cb85c50aa6) (w 0x14674800b0cda 0x1140108509009a 0x42d680190026 0x4026808b0b66)))) (q (q (q (w 0x1262d985ad0016 0xb9c4c58b0f002d 0x300c27f8ae10ada 0x145c5448c1d0822) (w 0x4c02280210092 0x2c2d1800109c6 0x4e00c85b30b5a 0x64009807d11c9)) (q (w 0x16cc2d6800b0b46 0x2fe403840138002 0x662108279032e 0x85461c80b901ad) (w 0x1161cb8b168043 0xaf2024c31d0041 0x1fda026c7450d6e 0x1263b680850092))) (q (q (w 0x23ec02ecb390c19 0x4640ad844a80bf 0x158402f406789c6 0x17e01b84b51072) (w 0x1c640c81250629 0x23ec27188390a12 0x216498854480fb 0x21409f86f712b5)) (q (w 0x1b5c3cb8b470ec6 0xdc433a87410e86 0x275445f4085841e 0x53c2d985ad15ea) (w 0x9e43f1408b8a2e 0x236448e8085074a 0x179204dc42111da 0x215c13c81691276))))) (q (q (q (q (w 0x1f404584210136 0x23ec2ab85630aa6 0x24942b388390abe 0xd2a01bc03700be) (w 0x17e65082b90652 0x1b743b48d1b113d 0x94373879b097a 0x2141d383a9041e)) (q (w 0xbe4121896e80fb 0x236448e837100fa 0x4e445f407d841e 0x1f43a34085964a) (w 0x29fc22d891880fb 0x1b440188d3b0896 0x29c40bf80f101ea 0x142438286d71a36))) (q (q (w 0x23b204dc06b11b2 0x138c284807100fa 0x1c647d88390116 0x1c203ec72302fd) (w 0x159c2b18557153a 0xde2a980370abe 0x1c601b805d1249 0x23ec2b084b51071)) (q (w 0xde01b892500e2 0x249200fc509003d 0x2a7401b4071896a 0x11cc5358b02806f) (w 0x2a742d189108173 0x87c35d4037806e 0x1a54100883d117e 0xdc45c8553072e)))) (q (q (q (w 0x33a425983848197 0x18e45c289db0cf6 0x1b544cd8553130a 0x1c476806b02fe) (w 0x23b2073c0371172 0x109427f40ff99aa 0x246407f81038a2e 0x20e4101810101ce)) (q (w 0x206448885530196 0x40a065ca9d09c6 0xc1404b40e789c6 0x2fc432e842a812f) (w 0x3fe01b88b90aa6 0x9cc1b28733069d 0x244410183b7012e 0x32c07f88390202))) (q (q (w 0x154c26887171032 0x25e01b8a9d1172 0x1c5c1cb83090431 0x11422087f68197) (w 0x261448c80cb076e 0x206408485530e2e 0x23ec2b08839072e 0x2a7445c8911012e)) (q (w 0x13644224045806e 0x27c0d440978c76 0x72a065c21709b2 0x2efc04c83830a9e) (w 0x2609780090452 0x22e207fc1ab0ea1 0x40e54e803700aa 0x1ac07d80f1124d))))))) (q (q (q (q (q (q (w 0x157c47d808b11da 0x16dc42b81f70aa6 0x67a07dc5671072 0x17243b4879b0286) (w 0x3d408281f700d6 0x3ec48c8249124e 0x22c476806b11b2 0x7dc2a9855f11f6)) (q (w 0x159c41c85b710ae 0x354021808e81f7 0xc7c0048285013e 0x12ec26187f70452) (w 0x18342d685b301f6 0x23b401b88b90b6e 0x20e440c81030116 0x24942af88fb0ace))) (q (q (w 0x2a742a98911008a 0x12c43548a928013 0x2a7445c80090bfe 0x19a004c5a3006e) (w 0x138c298831517a6 0x5bc2a9850911f6 0x283441c40438012 0x240218561008b)) (q (w 0x10e48880371172 0x8cc2b5848911f5 0x22e4004895f124a 0x20e2033c043006e) (w 0x22e402180670316 0x245bd8009006e 0x16242bb800a8013 0xdac1bc8710806f)))) (q (q (q (w 0x19e38688be8087 0x16cc2d685890015 0x10d45e3408b8116 0xb4403f84190906) (w 0x1b4407086e480ff 0x3560048928811f 0x23640048509011d 0x13444f8b52811f)) (q (w 0x23c2e2879b0e8a 0x32bc0bf803300c2 0x236448e800901aa 0x22e4080836f041e) (w 0x244440c80551072 0x1ac4623403391da 0x136004820f06e2 0x5f2030c20f0b89))) (q (q (w 0xd541d48003113e 0x1d1449a867507c6 0x215c030879b0f26 0x13408280f50b6e) (w 0x12d449283711252 0x83c46c891d0012 0xe47689111172 0x23ec026c7d300e1)) (q (w 0x154001803280e3 0x279c30640039032 0x145c06a817f00ae 0xce08088b9041e) (w 0x2401989fb11f5 0xce08088b906de 0x124407f408f84a6 0x2a9c00b8513023a))))) (q (q (q (q (w 0x138c28b807f01e6 0x22e4038808f1072 0x2064001808f1072 0x5fa001c0551222) (w 0xc476806b01aa 0x206408089110406 0x1c668891880ab 0x39c5ff8cde80e3)) (q (w 0x1fe28b84e3027a 0x1d445ff8697154d 0x137c073857519be 0x1c40ba80650fee) (w 0x80c271800300fe 0x145c40c81011222 0x1c641c8055183a 0x24941bd89cf066d))) (q (q (w 0x1c48c824900e2 0x2064004883900aa 0x162406540558006 0x16d402d844b16c2) (w 0x83402dc7f71506 0x215c0fb8a3080e3 0x206400488ed0b6e 0x5a03fc0031222)) (q (w 0x2a0c07985b505a2 0x1fa047c51709c6 0x2d8203fc0550116 0x172c3ca809b0b12) (w 0x2a0c0ea88ed0012 0x26c261805a8137 0x22e403888b911da 0x2fc4014842680b7)))) (q (q (q (w 0xe5c4c28bed0f12 0x1f32014c83d0b16 0xbd406680af0086 0x24d453881dd12b6) (w 0x1e6c3c986dd0d8e 0x1ac08284c30b96 0x2c7c58b404383ee 0x24941de80430fee)) (q (w 0x16c42b81f70052 0x236448e800911da 0x244404588b901e2 0x10e5bb8c108053) (w 0x1e6c0a187450d56 0x24a41b8806114e2 0x16dc42b805d124a 0x236448e800911da))) (q (q (w 0x3d4014808b041e 0x206402a807f020a 0x27c2014c0031222 0x156101810914ce) (w 0x2b7448c89df188d 0x42400488b908fe 0x244454589250406 0xa447d80031032)) (q (w 0x13dc4d087e680b7 0xf4401986191232 0xc004805500b6 0xa447d81091222) (w 0x114c3fb40339032 0xd9434781090eea 0x22e425a89250c3e 0x23ec48880030012)))))) (q (q (q (q (q (w 0xcc41c88190052 0x23ec0198839009a 0x168c48888190052 0xa618c80d28007) (w 0x202019c0e50895 0x24c48c404d8252 0x214026803280ab 0x14240b7853102b6)) (q (w 0x2a2c47d403389c6 0x22e40ed8002809b 0x186006885680b7 0x171c1b984bd0339) (w 0x1e5c39f83a90376 0x2a1c209881f0d6a 0xa038c20906de 0x43402a40198032))) (q (q (w 0x20e402e88fb010e 0xa2a02ac01911da 0xf7c5bb8a05187e 0x1c0c07880f90216) (w 0x122c45480710e7e 0xcc42b860d1232 0x236400485b70a36 0x8241b788ed123a)) (q (w 0xc0ae80191072 0x244402d8055124a 0x20e402a8925009a 0x1db415240558b46) (w 0x2dac48b85ad0cbe 0x15402dc6110876 0x18447d40558006 0x1f3439f804280bb)))) (q (q (q (w 0xa021c37103fa 0x24444768019003e 0x15428d8114803f 0xa030c8b90006) (w 0x22e403088fb001a 0x3647685b710ae 0x138c01985b30b75 0x15400181250a36)) (q (w 0x23e43c983268067 0x236404389250086 0x23ec0fe88ed123a 0xcc47d801f1232) (w 0x215c00c89110012 0x16c2d1800d0b6e 0x64a001ca9d0006 0x26020832b04ba))) (q (q (w 0x14cc23b8d2117a1 0x11e42c2400d99da 0x273407888a48033 0x1a6c48c84210cb6) (w 0xcfc2dc867f0b62 0x22e42de85410776 0x7e40c800311da 0x2a400c815f0095)) (q (w 0x28c2bf831f06a6 0x7c1a340198006 0x19fc5f58420803f 0x2064056877f0dba) (w 0x23ec1a38003120e 0x7e47688b9003e 0x924019c33f1231 0x4041bd8203145e))))) (q (q (q (q (w 0xc483817b124a 0x10640c88ed00d6 0xf2c177866107f1 0xeec1f78aad04fe) (w 0x79c0254043842e 0xeec18f8353034e 0x10441c8043042e 0x7c1dd813d0802)) (q (w 0x1fda020c8b90006 0x131a021c8190c92 0x1b3437f8455085e 0x1d6c48f862b0812) (w 0x181419b87270e0e 0x122c08789190492 0x20e402180c30b0a 0x2494015806b0032))) (q (q (w 0x104488895112be 0x51c47681d511b2 0x206400f83bb0282 0x6645c8003120e) (w 0x23ec20087d70065 0x7c09e83bb0032 0x22e440c800311da 0x7e5b4867e8033)) (q (w 0x6600c84471172 0xae45c842102a1 0xef457184811231 0x1ac512842d067e) (w 0x51445c88ed0056 0x6442b881903ee 0x7a015c003120e 0x7e45c802b088e)))) (q (q (q (w 0x51408081eb0365 0x241c00c88570057 0x22e44af89250006 0x21ac1fb40199032) (w 0x142c53a82dd0862 0x266c499870705f6 0x1ac36a86d30db2 0x9dc56940338492)) (q (w 0x196432e839304fe 0xef434d83ef060e 0x22e400c8839045a 0x22e4354801f1222) (w 0x22e400f891108be 0x7e59c8ca48033 0x10649d82211139 0x108413c83cf0bf6))) (q (q (w 0x54c2fd40438006 0x25fc00682790ac6 0xdc40218857028a 0x23640bd8421124a) (w 0xc4768907123a 0x206400c8911041e 0x241c0bd8924801b 0x14c44e40438006)) (q (w 0x83c1858919127a 0x10c4838371123a 0xc48888ed001a 0x3646c88190032) (w 0x108401e404b8b56 0x7240a2892f085a 0xc483804b10ae 0x2462029c0191032)))))))) (q (q (q (q (q (w 0x24bc2168033127a 0x215c0e481451a0a 0x241c48e80530096 0x206400188ed0032) (w 0xac66c40338086 0xc48388390057 0x12e00688190086 0x12c1158c391995)) (q (w 0x15c67f806b063a 0x2064476800d0066 0x215c00f84e8801b 0x6441c8bd9028a) (w 0xce40c8003120e 0xcc49287eb1555 0x20e4080801906de 0x2d7466540339032))) (q (q (w 0x2444006800309d2 0xac483404b8066 0x244441c88190006 0xae02589250066) (w 0x1722019c20f00f9 0x266c3cb873f018e 0x12401983330e52 0x215c01585b1001a)) (q (w 0xdc41078bd1028a 0xc48380190086 0x30940da40339032 0x2e44b187f70652) (w 0x2a0c2d8876d0066 0x23ec09e814510ae 0x241c10787d317a2 0xac00688190006)))) (q (q (q (w 0xce00c804306e2 0x312024ca83002d 0x241c2d588570392 0x10c1b888190006) (w 0xce01989110032 0x42447d8cf50055 0x482021c8190066 0x2acc2fb88bf0cbe)) (q (w 0x16f449b82790aa6 0xc10780f104a6 0x10c4928371001a 0x42447d85b10032) (w 0xd6a025c8190066 0xc3418c805f1476 0x3c410a8a83036a 0xf4401585b10eda))) (q (q (w 0x42447d89370aa6 0x24941b8800d0066 0x206400c820f0086 0x1fdc17f896e8057) (w 0x246402582490056 0xcc08488fb000e 0x20641078371001a 0xae00c8043124a)) (q (w 0x17dc32f84571485 0x12e1298279122e 0x12a029c42d0079 0x94c02987810aa6) (w 0xcc08488fb01e2 0xac42b8145001a 0xc48380191032 0x156454878280a7))))) (q (q (q (w 0x172402a84ad1295 0x167c01c8477071a 0x215c02989370ac6 0x2364107897f0056) (w 0x24640018907123a 0xcc08488fb000e 0x24941b8800d1032 0x332a00cc0190086)) (q (w 0x23ec00c89110f22 0x3401980f10212 0x257c45c400d9032 0x81c49b4019924a) (w 0xc7c41c87f70ace 0xae006821d144e 0x1aa40df86c91071 0x640158857001a))) (q (q (w 0xdec022402b9172 0xac45c800d0032 0x2d408c808c8033 0xa8c4b68a8e8057) (w 0xe603b8c0e8067 0x19a021c85b006d 0x60c1ad83191872 0x16f4021800d024a)) (w 0x642021c01907a2 0xefc54181251352 0x84c0aa844711f6 0x8b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1736825),(1,14429388853),(2,8412152194057900466201),(3,15369674953),(4,1026931228911509544),(5,14631420108),(6,136349643374645),(7,123709689569484),(8,123708816883885),(9,1761401),(10,876630),(11,9798992004),(12,1116958684795633717),(13,1697925785505505309),(14,76170628643448888942133404),(15,1139547059462070392),(16,65894131807252909323853960),(17,15100198952),(18,3925101313739088660782903041346037108388921375),(20,7674624737122832187528),(21,7859029131863660830863),(22,1876020),(25,3578997148810605830161),(26,16980385876),(27,121510330744989),(28,9150274191577006022776),(29,15369773262),(30,15570878504),(31,68916741670850387210559620),(32,8560253130486008234150),(33,2810231490516785053811613734653122115464339509),(34,74960817123383302754861140),(35,14362001472),(36,959354142341513348),(37,990909029499961384),(38,9150539892408470380573),(39,4362502177),(44,3837377668281373466665),(46,614082339675143057009929691189),(49,10330568530181138620436),(54,7674561691126296838279),(57,972895730502148244),(58,3122269042073628697510251163484095463016357913),(61,20771641868173959839391464044267569183),(68,15101165654),(71,968391031363199133),(72,76473708396327772757753880),(74,24483625863555102978187268),(75,8449599690390092619921),(82,8117504253867792375965),(83,567044548187606783057660059801),(85,10920940888539839766533),(89,12953264180),(91,7674633752569565028492),(93,123709353959584),(94,4612122914324849532960),(95,262462935697620345009482309662),(100,7895931626660713087110),(108,7674638256168252833927),(113,136353804320784),(116,15101141182),(117,15369609412),(118,8043753310768690602117),(119,7748434234164989026331),(123,14942245541958624911366),(126,170161290184098410164844868781086121123865),(131,36573585040478146920652820),(136,26296055177628833498177540),(137,10268090408),(139,84122639949876),(141,86321663205428),(143,117107988783156),(145,86321931657268),(147,84122639835188),(149,117108257234996),(150,86321663090740),(152,1585335794821455904),(153,117107988668468),(155,8322211925),(157,7822122130718134927413),(171,117112150016204),(176,76473708689113429878972536),(178,104465551319175),(179,4464580475937112850464),(182,36573843402994766131363865),(187,1671327),(188,990910679572750388),(192,125358687854692),(194,7859002109165579575348),(195,1581244),(196,117108995465268),(204,7969849211742925766788),(214,114861382656080365515874348),(219,11806353092076256960529),(230,66497856775239681491230772),(232,138546787024920),(239,125908377215129),(242,564565342824865011926733070377),(252,9150287705672744706081),(255,123708011438132),(258,11806479192864413949969),(261,86869740519454),(279,14362288192),(282,963876433397809238),(287,548888),(290,89464348029149190027550728),(293,1603336997580382213),(295,426024),(296,36573843402994766131306513),(298,29233155155864110894540176063082547909818365239321),(303,9335065928871204012097),(308,117108525670534),(309,1026915284114505769),(314,124258908225708),(316,1368104),(318,16980345023),(327,118210251923508),(331,239463847423908321833486560805025994892155657390383129),(332,124807187431476),(340,1013430875927552145),(344,109959283499049),(346,1135012671898640437),(351,12953264275),(352,114859759342582636816474144),(358,1139536614907363414),(360,7969952819826344042629),(362,138552827412601),(372,515045321926098099812703469702),(381,1387177408666705956),(382,517282369375186869726752533728843304239136),(385,15101141168),(395,8458636352293172715140918301499424),(397,1531277205459083332),(401,1466420),(402,783720903834050612),(403,1002837821204430749560088313888),(413,4612140928723895984157),(416,97867541938228),(417,846774597487591476),(428,10067542068),(429,5111711971772292256281481385705525),(446,614083246664664680361223979060),(447,117110941655092),(448,12953469103),(451,103915527053364),(458,479170744280076426255279550720858522984479),(461,62870046294222966287826996),(462,1585320400987529248),(463,4021840609816753848364),(464,436896998315261972),(472,3910993502291873857566),(473,15033172055),(480,6567730009708702474301),(484,15034138720),(485,97868280225942),(499,29319661219451688064376857),(504,15033368672),(511,13489987624),(518,118209043963956),(522,1013422629590343813),(525,7969898772232433508497),(528,1908776),(532,1026937276696404100),(540,136353804386328),(546,106115557081140),(548,117110606078004),(568,1513259508011958288),(571,15053020595190753755202),(573,623989487578789411657870401684),(574,1581206),(594,1000352269719158941943463141393),(599,86441184830787891767754774),(603,534852666298923245296348700805),(612,1585320401255800861),(628,1139547059529613432),(629,3568289390562598732611920067987327424508715033),(630,125908444365000),(654,123708011126856),(660,16711950549),(662,16711852233),(667,16711950489),(668,16711753881),(670,1337624618693206057),(673,4464580457792821952520),(678,309515538592784010789588803604),(680,56825417196149820548546612),(694,117108525670452),(704,402911604102222175156457729655256865980422),(707,8301958157964865118341),(716,7896107267044367990837),(744,117661166936136),(754,97867676246166),(774,136353871921272),(778,12617809972),(793,37782658519626953905217568),(826,96718677692073663508422681),(827,16711876809),(833,1711473419906539573),(841,4464440851152645595156),(849,1787965337157812228),(853,1823994134176776196),(855,229254349103172),(857,614087172869493151178835959868),(859,3547445),(863,11141300276),(865,160950945671151468505186172948),(877,3514649),(878,3547417),(884,3547421),(887,3547423),(888,10330613552982870114321),(899,3481897),(901,3547433),(904,1783483730447679532),(919,206716306792489),(926,4464580475937247166496),(930,3547457),(940,4612100385331193577503),(941,3481929),(942,3514697),(944,14942340130748496445506),(950,1117012568382709880),(953,8412688192242478899252),(956,1117016417478353016),(960,29319845718415974894657558),(968,1013427027905683604),(971,3514721),(975,3416421),(976,1013430876934185105),(977,37782658488106155097006109),(998,229256563753020),(1007,990910679572586548),(1027,1878069770600488980),(1044,1387164214594281513),(1050,10330361345906179227665),(1051,8194885793539350070424046468931616),(1070,1581216),(1073,1026930674324283433),(1077,1387177408263987241),(1080,954848892909838389),(1096,68725986828317),(1108,1878056573977665577),(1119,1117012568181407864),(1125,1116976830361927800),(1128,529902414494705247877689942041),(1131,123159664599136),(1135,11946786966),(1163,13490503846),(1172,154487894016032),(1173,12751913012),(1177,3383639),(1178,3416445),(1179,563003285909766176),(1180,563005485268705312),(1184,1130524467246309524),(1188,1261025489527685125),(1189,1540278906014392345),(1190,977347095474798616),(1195,977365238222061640),(1199,2072769),(1200,2072639),(1202,3416405),(1209,14352044306644888551455),(1211,1013427028241260745),(1214,1000352269719158944143426002976),(1215,563003285842657312),(1225,983009019136208714960300400665),(1228,105015844151461),(1229,3416373),(1231,3579060207452397240342),(1234,977365239832690760),(1236,9150490368207477612664),(1241,1013430875927584921),(1243,1564844),(1245,10671562804),(1253,563003283292266521),(1268,563000535318700068),(1271,31435650370187261385113608),(1273,58488567378209362339718681320772436000),(1275,97868145918004),(1278,11806479192864682352657),(1283,176478126571552),(1287,3579082717203660242976),(1291,16980090932),(1295,7969795168547397214260),(1315,9150598489233889042552),(1319,959364588843016244),(1325,257506036793998641153001570312),(1329,12618590864398670413911),(1330,7895751456832732340264),(1334,2072766),(1339,62870636653085369849487502),(1345,117108659953811),(1348,968391031362986036),(1349,68725181423645),(1350,7859258841833204129844),(1351,11806353092076122742801),(1354,113260906135695),(1357,7674633752569565028488),(1358,249),(1359,963857191877664901),(1362,1531279404348022804),(1364,10330568530181138620424),(1369,13893181606),(1375,2072628),(1382,1121524414547656776),(1383,7969898751339095335045),(1391,871608923411475771952847912968),(1394,12953116724),(1401,9150598491986426708088),(1403,14610298723676822274079),(1406,8117540287063797243956),(1407,12752109740),(1410,193520556679200),(1418,84122774044758),(1421,136353804419100),(1429,16711868629),(1436,16980287693),(1443,1585320400450560032),(1444,139104865656952),(1445,15570960575),(1448,207993875794555023565875363844),(1449,11806353092076257116189),(1452,12550766758),(1459,62871559003799854209179781),(1461,15168250054),(1464,208924121587772),(1467,11806479192865621934111),(1480,1013427027301343385),(1481,9150292209824074612856),(1485,262470492148165809933201719312),(1489,1585320400517603359),(1495,1711436584052072507),(1505,127557308883109),(1507,65894427067769522454855813),(1521,89464237222577361335427080),(1522,16913186940),(1536,99135754523020228232028167),(1539,1585320401322909727),(1541,8449622214436684669076),(1545,1013428677710028960),(1554,12483698833),(1557,2072808),(1560,1458351),(1565,68009493665100585403318407),(1571,228704928890912),(1577,16711852185),(1578,4464580495728322191401),(1581,1130524467044843668),(1588,15089828501747556081668),(1610,725163654659670032),(1622,1441256895997812768),(1627,15101075613),(1629,9150287705672744869909),(1632,12819341489),(1637,136354543009912),(1639,2072777),(1645,12986944717192318681097),(1651,89464347903048400192700433),(1652,1031444175731146949),(1655,10330568516987066195975),(1658,16980287645),(1659,16980222109),(1660,136349643104280),(1666,84628017435291377369079833),(1667,5679688767732671858479633814249497),(1670,15839395889),(1673,70125556787483128968192145),(1685,119860794826885),(1695,8302007727800624390277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755596 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x283a029c1130019 0x29b41d2827d0aa6 0x8241b78891124a 0x26402140558032) (w 0x1fdc0f4800d00ee 0x7f442b801f0422 0x7e02a88390032 0x5dc01c809f0085)) (q (w 0x84c54180330fee 0x24941b888ed001a 0x14c02a883919ea 0xbcc1cf40338032) (w 0xf8c414886b0d16 0x1d1435b893516ee 0x10e1b8879b0f26 0x1ebc414886b0359))) (q (q (w 0x1cfc3b0899b126a 0x158c0218395168e 0x215c1b8897f126e 0x33d449280530066) (w 0x23b400c891d11b2 0x4da019c0551072 0xcc47d8043817a 0xce00189070032)) (q (w 0x27c036801f0091 0x7f442b817709b2 0x8443fb80551072 0x7e00680190066) (w 0x72c24f80eb0d65 0x157c0c88039034a 0x2e4c00f88fb0a76 0x1364492806d06e2)))) (q (q (q (w 0x5540bb8cf7013e 0x8440fe87f710ae 0x15441c803303d2 0x642de800d11da) (w 0xac06b401f8006 0xae0aa821b0322 0x137c20c86111a25 0x1f5437481bc8067)) (q (w 0x76405882fd012a 0xe446580ee8073 0xcc00b84e70656 0x42c35180310296) (w 0x11c42a680f101f2 0x2bdc4b985c70ed6 0x20c26f802b10ae 0x2d4c1f187f705e2))) (q (q (w 0x1cfc3768793040a 0xdbc2b386330f9a 0x247446c88390412 0x14bc2238003120e) (w 0x24640298019001a 0x2d24492801f000e 0x1c45489188057 0x2d24492837100a6)) (q (w 0x642018c01f0032 0x20c26f8b671196 0xf8c3fb82f10446 0x7f4018873f151e) (w 0xdc4092804510ae 0x14c5a489250056 0x6400684f10a5e 0xc6457f402b803e))))) (q (q (q (q (w 0x1fdc04180211536 0x16c43b680430422 0x7c00683cf0426 0x23ec09b8a8b1072) (w 0xc48380190056 0x215c0fe8042803f 0x6401588fb003e 0x332a00cc003120e)) (q (w 0x14ac119801f9826 0x29dc06c80c08043 0xd6c15a82cb013a 0x16ac02e402b83a6) (w 0x2444476800d0042 0x14f45f140218032 0x332c2ce80a68063 0xdbc00680311232))) (q (q (w 0xbfc47680691072 0x169c01088b900a6 0x13a2010c0191222 0x14ac00f40399692) (w 0x169c488401f8462 0x2bcc01040438032 0xec48c87a311f6 0x6448880530086)) (q (w 0xe4492883911da 0x7c02640218006 0xe449280210fee 0x244400680031072) (w 0x13b448c40218032 0x14c03482ff0062 0x584492837111da 0x169c65b88b90006)))) (q (q (q (w 0x644888021044e 0x2a545ac4031801a 0x3640688319184a 0x27c0158b93031a) (w 0x13842ce87a1117e 0x32dc2d380310fee 0xc006822702c2 0x6448880210b56)) (q (w 0x6448880210ef2 0x861d280e88007 0xae47d810d0d86 0x198c19589770275) (w 0x3c436183a50696 0xc43c8802a8063 0x232c1b781ed0492 0x22e417f8ccb082a))) (q (q (w 0x16ac42b80530466 0x20e400c89110006 0xec48c402b801a 0x6448885a70056) (w 0xc62d3803a8057 0xe615f83bd0331 0x22e417f802107b5 0xce44cd873f0072)) (q (w 0x43401889190492 0x332c47d837b082a 0xac04880bb124a 0x111c029816f03da) (w 0xc2d588570a6a 0x20e400c8911001a 0x21c40288c3a8043 0x129c24f82e90836)))))) (q (q (q (q (q (w 0xaa4048801d1996 0x1fdc0418231003e 0x14d4223816f0042 0x3400185ab09b6) (w 0x26ca00ec0191222 0x2444001801d0ef2 0x23fa001c00d0032 0x2a74001400d91a2)) (q (w 0x6601f80168007 0x760018101020d 0x7e484895f115d 0xa010c6670005) (w 0x4c001402b8002 0xc461589088063 0x13c400040398842 0xfe00989088077))) (q (q (w 0xe600186670071 0x235c00e8cf5105d 0xfc01c802b0062 0x79401a401d8006) (w 0xfc00e8031059a 0x8401c84470006 0xae009884c803b 0x11a01ac013115d)) (q (w 0x10201cc0030026 0x9e4009803d079e 0xf60018421088e 0x3f201fc01311fd) (w 0xc48188c514ca 0xc01e802b0026 0x24042dc84ec807b 0x111c01580311152)))) (q (q (q (w 0xf439787bd06e2 0x106001801d0072 0x1a0c02081f500e9 0x1f1c3de86dd126a) (w 0xdc401e82b10e5e 0xc223803907a2 0x336c0be401d803a 0xf60a2894b03ee)) (q (w 0x7600186670039 0x203a007c4d7001d 0xc00e80418026 0x13b200ec0030cce) (w 0x4c48040438b4e 0xdc134804a808b 0x12613c8ab307fe 0x740188ccf0b31))) (q (q (w 0x12e001803105aa 0x20ba026c01311c5 0x1c00440518026 0x7402680350002) (w 0x12400640098006 0x13402880090026 0x12c4e585bd003a 0x2600186670006)) (q (w 0x240108023007d 0x180c62a40098006 0x40018007008a 0xd2006c00306e2) (w 0xc026800d0a3a 0x3600e80090096 0x19d40b682c1017d 0x24d43a28371041e))))) (q (q (q (q (w 0x1f1c35b82fb0f7a 0x92400186030cda 0x8404780468043 0x14400a8007008a) (w 0x4001802b1396 0xc5a00ac003009a 0x19b43de87c50f2e 0x13400380450c06)) (q (w 0x400a81f70006 0x74006803f0006 0x199c004804b0006 0x1e00180410006) (w 0x1a004c419002d 0x7a003c0030cce 0x361e4890904be 0x1a00ac113000d))) (q (q (w 0x1cf2006c031001a 0x20bc104836f12c2 0x2424001804719ea 0x7601883c911e2) (w 0x3200fc1df0301 0xc01d801d0b7a 0xc1288014801b 0x238a00ec00d06e2)) (q (w 0x1c0b7823f00f6 0xc44818003002a 0x12dc168402183fa 0x20c0c88b150832) (w 0x8e11181250a5e 0x5dc01b8ce9012d 0x8442685b90b62 0x20bc00e87ef0046)))) (q (q (q (w 0x760038031001a 0x1ef400e88a91201 0xc400180150cda 0xc000800d06e2) (w 0x7601883c9008e 0x1404010c5a702ad 0x14ac2bf81251816 0x16400a4023800e)) (q (w 0x8c480402b86e2 0x345c884030056 0x16f411a88af105e 0x40188007003a) (w 0x6c336401d8006 0x8e00e800d0006 0xf240ef80310085 0xae01880070046))) (q (q (w 0x8142a987a10fdd 0x924454873f13d2 0xdec00a802b1202 0xf24295800d003a) (w 0xe400380310046 0x2a006c0030002 0x762d38c130b3a 0x3600186670019)) (q (w 0xc4003801f0ba1 0xc00686030c0e 0xe0018001002a 0x1602003c6670099) (w 0x7f403d400d8006 0xc2bf8afc802b 0xc10a839a803f 0x1bc03c80168047))))))) (q (q (q (q (q (q (w 0xc600183408057 0xd0a01ac0031255 0xc2a840398006 0x10e001856c8077) (w 0x47a022c003022d 0xc09340478006 0x12e00181328093 0x1852026c0030645)) (q (w 0xc1c340518006 0x156001844480a7 0x27da02cc0031375 0xc50b405b8006) (w 0x17e0018a1e80bb 0x2d42030c0030ee5 0xc00240678006 0x1a60018a4e800b))) (q (q (w 0x2a32036c0031511 0xc35f406f8006 0x1d6001832480e3 0x2afa03bc0030221) (w 0xc57240798006 0x1f6001835880f7 0x622016c0030059 0xc0e8407f8006)) (q (w 0x20e00181848103 0x46a042c00306fd 0xc09140878006 0x236001812a8117) (w 0x4b2047c0030fbd 0xc0ff40918006 0x25600180b28127 0xdf204bc0030415)))) (q (q (q (w 0xc14c40998006 0x27600181cc8137 0x5e2027c003009d 0xc20640a38006) (w 0x2a60018448814f 0xa3a056c003049d 0x24400b40038006 0x2f9454e84e88123)) (q (w 0x2c600088fa815f 0x241a059c03f1221 0xecc05940b58002 0x1c4449489928173) (w 0x1d6417c82f30abe 0x24a412a40bd8abe 0x281c2af83e306ea 0x16c43b640bf8abe))) (q (q (w 0x11c02580168183 0x11e0438090802f 0x12e56781c5011d 0xb4018805b04d5) (w 0x22e404a88188063 0x23e59c8176810f 0x10c00f87910041 0x201c623401f8a4e)) (q (w 0x15ac0b78cbb03f2 0x2382010c0b11072 0x246058880d0a72 0x102061c0411031) (w 0x17cc23540418cce 0x1bc2728d2b178e 0x26dc47183490a5e 0x16c017815d0106))))) (q (q (q (q (w 0x23403f807d0062 0xbe06180ad009a 0x8ea025c52f0095 0xce02f804b0066) (w 0x12e0488667005d 0x12c4a6803311d9 0x23402c80a90062 0x2b4048804d012a)) (q (w 0x137c01580228067 0xbc0198cf88047 0x2534339402b8122 0x34fa015c02b0cd6) (w 0x13403f80310b4e 0xac2de8957011a 0x19dc21c402f815a 0xbc40585a30a4e))) (q (q (w 0x12015c0910056 0x14b4488402f8cce 0x104426980a48067 0x16e40bb8075006e) (w 0xaa01bc04d0796 0xbe01680ad005e 0xbc025c667007d 0x14b403c8924805f)) (q (w 0x1194140800880b7 0x12ba004c611122e 0x155c3c28b9b0dde 0x10b43c0894b133e) (w 0x36c06f89390012 0x1fdc033805709be 0x20d40318aa91292 0x247402d820f19de)))) (q (q (q (w 0x51429688d91232 0xb4056802b000a 0x2c1425682968013 0x252c5bb8ba30262) (w 0x1b7449987430f36 0x83c00486d30db6 0x247402d802b000a 0xb4056852d11b2)) (q (w 0x1bc409e80368013 0x14b454180230fee 0xb8c1464037815a 0xda401c83b10482) (w 0x6dc54789fd06ca 0x1b6436d87070e86 0x1fdc03282ff006e 0x2442b8a830046))) (q (q (w 0xac02681af0086 0x2b402d852d123a 0xde44888388013 0xbc02d852d0012) (w 0xc40368a9e8013 0x1ec42e801703c6 0x13429688b908fa 0x240194057815a)) (q (w 0xac0b7802f00ae 0x23b2017c0070013 0x26004802f153a 0x3a418183c71849) (w 0xac1e8816f046e 0x242d5801f0176 0x7c1178056803f 0x24015816f0b46)))))) (q (q (q (q (q (w 0x14a400388ec803f 0x19c2003c009003e 0x1e00380b1159a 0xbb43ee8c95019d) (w 0x59c1a4801505e2 0x26dc041802716e2 0xc403483c119ce 0x2a412082cf00fa)) (q (w 0x13c026807f00b2 0x1f1c385844710c6 0x6bc39787bd126a 0x10401680ad0086) (w 0x2e411f8cf50102 0x9440e40098cd6 0x1740408b710036 0x59c39e82f905e6))) (q (q (w 0x8fc02c80a906ca 0x24d42238863009e 0x1cbc3e287970f7a 0x2402080ad005a) (w 0x20e2004c66b0172 0x24dc2b38c3100a6 0xd9402e80b90102 0x13c02680a918a6)) (q (w 0x5454e8818802b 0x19a004c0070012 0xf467788510496 0x1e7c22382b1000a) (w 0x1e5c3dd89330f7a 0x1b740be80dd0f8a 0x1a4c035872f0f8e 0xb4056804f000e)))) (q (q (q (w 0xfc682884e802b 0x2b439787c70dba 0x25c00d8014803f 0x1b7400f8005007a) (w 0x1e5c3dd89330f8e 0x24003872f0f8a 0x11da00ac0ad005a 0x33bc634800d0992)) (q (w 0xac400289ef15be 0x3743e287970eba 0x2ac03586dd02fa 0x1a4c39787c70e16) (w 0xb4056844710c6 0xe41b28b710096 0x179413782910482 0x5f409e8015011e))) (q (q (w 0x3c436e870b126a 0x1cbc34987c70f7a 0x1c035844710c6 0x2b4027804d0012) (w 0xbcc275400d805a 0x9145bb813113e6 0x130438387430f36 0x27bc36c86db0dba)) (q (w 0x24943028aa907ce 0x247448c88d910ae 0xb4056800500d6 0x1e41f8804f153a) (w 0x642dc80ec802b 0x1340b280430b62 0x249401b802d079e 0x1e40b784470a82))))) (q (q (q (q (w 0x2b40028509002a 0x341f88a9d005a 0x8ba004c0070012 0x4e004800d8026) (w 0x240098a9d010d 0x1ec00b847a8027 0x56271808508fa 0x1e400a8b2b1171)) (q (w 0x217403080c8802b 0x22e42a0847d00f6 0x3454e802d002a 0x111c004801302de) (w 0x2a740584009800e 0x2032004c0090027 0x7200ac0b10a6e 0x6629580a30b9e))) (q (q (w 0x14a400c80411031 0x194a00ac009002a 0x141c250869b195a 0x742e780891282) (w 0xa4a00cc59d001e 0x316c13784a11a1a 0x2b4026869b06a2 0x7617880108037)) (q (w 0x6c1d289b707c2 0x3c00c80890b9a 0x218c2a180f10b3a 0x4f43858745088e) (w 0x1cbc3e386dd02fa 0x1c00a806b009e 0x199c01680ad0012 0x296c00e8274801f)))) (q (q (q (w 0x196c531826f04fe 0x169c34d800b0cb2 0x66056859d009a 0x444cc8cc100a1) (w 0x641e389b71996 0x51455486d31266 0x168c48385ab10ae 0x14a400789190c0a)) (q (w 0x24003801500d6 0x4c01680ad009e 0x168c54f8030800f 0x11f403d8093002e) (w 0x5bc294800d1172 0x1c00980ad009a 0x2ca003c009002a 0x16056802d000a))) (q (q (w 0x272004c4f1000d 0x14a006c03b094e 0x3604f800d016e 0x8ec05084d50051) (w 0x11454a80991352 0x18342d9808b0092 0x574053807300e2 0x1440c89a500b2)) (q (w 0x2400088ed120e 0xd9404d8b6a801f 0x157c3c08937085a 0x1c1d080f1026e) (w 0x1aac1d288368023 0x1dc0a4803506ee 0x102c008813d0296 0x259449a831b175e)))))))) (q (q (q (q (q (w 0xe843cd87930e8a 0x247402c8857180e 0x13c000891911b2 0x1c05681370abe) (w 0x2fa008c009005a 0x2b40038137017a 0x563cb839c8027 0xec417182930e12)) (q (w 0xbfc54781b706d2 0x2b4003813700ca 0x8c10a800c802f 0x5600a8742801b) (w 0x2c00687f7002e 0x18cc48e85b10b72 0x157c02780111032 0x215c06081371232))) (q (q (w 0x2405680070002 0x2f0c01c4017805a 0xda41d882db00ea 0x18cc54781b706ca) (w 0x1340b280470abe 0x16e4005800d0fee 0xf3c00b85b10bfe 0x13c00988570182)) (q (w 0x2064010891d11b2 0x4dc48c89110022 0x445c88ed001e 0xb40048007015a) (w 0x3c45c804f002a 0x2400380011222 0x2b45bb897c8017 0x1abc39f8793064e)))) (q (q (q (w 0x247403c89250abe 0x2464202804f11b2 0xe9402c88571222 0x241c00288190006) (w 0xb400480070002 0x24000800b1172 0x25943c9839c8007 0x22e402780030636)) (q (w 0x24440058919080a 0xb400480070002 0x291a002c5a30007 0x2d2a005c0090002) (w 0x23b426d80e90c22 0x3600480010006 0x10a446580a511bd 0x332c26b85870b06))) (q (q (w 0x16ac02684470002 0x1292007c02d0012 0x30045bb80e301ee 0x1d0c0058aa5048a) (w 0x1b6c4b287070eb6 0x1ac68386d50db2 0x215c00788190a7e 0x111c46c891d0b56)) (q (w 0x2bc48c8605080a 0x1c02780b50002 0x22e401680ad0012 0x3400280010006) (w 0xcec58d40038012 0x3400280af0006 0x1c00089191172 0x654e802d0012))))) (q (w 0x1341c08055030e 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h91 h92 h111 h115 h120 h122 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3922,(R u1 Z3 1),(R u1 Z3 1)⟩,Z789,(R u101 (R u65 Z1704 65) 101),Z2661⟩,⟨⟨Z184,Z4024,Z184,Z184⟩,(R u115 (R u91 Z982 91) 115),(R u101 Z1894 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z471,Z4125,Z471,Z471⟩,(R Z1205 u56 56),(R Z2166 u122 122),Z3506⟩,⟨Z592,Z1527,Z2369,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,Z813,Z1757,(R u120 Z2691 120)⟩,⟨⟨Z289,Z4045,Z289,Z289⟩,(R u21 Z1044 21),(R u101 Z1937 101),Z3319⟩,⟨⟨Z496,Z4158,Z496,Z496⟩,Z1229,Z2257,Z3551⟩,⟨(R Z639 u5 5),Z1548,(R u111 Z2413 111),Z3778⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3964,(R u1 Z104 1),(R u1 Z104 1)⟩,Z883,(R u115 Z1808 115),(R u120 Z2794 120)⟩,⟨⟨(R Z352 u69 69),Z4081,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1080 21),Z2022,Z3385⟩,⟨Z516,(R (R Z1338 u92 92) u122 122),Z2274,Z3616⟩,⟨Z702,(R u127 Z1588 127),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3861⟩⟩,⟨⟨⟨Z156,Z3989,Z156,Z156⟩,Z926,Z1865,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z417 1),Z4103,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1132 21),(R u120 Z2057 120),Z3446⟩,⟨Z551,(R u85 Z1493 85),Z2342,Z3661⟩,⟨Z751,(R (R Z1631 u28 28) u64 64),(R (R Z2565 u49 49) u58 58),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,Z793,Z1728,(R u120 (R u115 Z2674 115) 120)⟩,⟨⟨Z188,Z4029,Z188,Z188⟩,Z1002,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z475,Z4131,Z475,Z475⟩,Z1216,Z2170,Z3514⟩,⟨Z600,Z1533,Z2373,Z3745⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,Z817,Z1762,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z296 u69 69),Z4066,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1052 21),(R u101 Z1941 101),Z3324⟩,⟨Z500,(R u121 (R u91 Z1274 91) 121),Z2261,Z3569⟩,⟨Z648,Z1561,(R u111 Z2417 111),Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3969,(R u65 Z118 65),(R u65 Z118 65)⟩,Z898,Z1825,Z2804⟩,⟨⟨Z372,Z4085,Z372,Z372⟩,(R u85 Z1103 85),(R u120 Z2043 120),Z3412⟩,⟨Z525,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u101 Z2310 101),Z3632⟩,⟨Z718,(R u127 Z1595 127),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3866⟩⟩,⟨⟨⟨Z160,Z3997,Z160,Z160⟩,(R Z930 u81 81),Z1869,(R (R u59 (R (R Z3024 u27 27) u51 51) 59) u63 63)⟩,⟨⟨(R u65 Z443 65),Z4108,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1158 85),(R u121 Z2102 121),Z3458⟩,⟨(R u91 Z557 91),Z1504,Z2346,Z3670⟩,⟨Z777,(R Z1653 u92 92),(R Z2589 u122 122),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3931,(R u65 Z32 65),(R u65 Z32 65)⟩,Z797,Z1749,(R u120 (R u115 Z2679 115) 120)⟩,⟨⟨Z258,Z4036,Z258,Z258⟩,(R Z1013 u28 28),(R u37 Z1908 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z480,Z4138,Z480,Z480⟩,Z1220,(R u111 Z2214 111),Z3521⟩,⟨Z613,Z1539,Z2377,Z3758⟩⟩,⟨⟨⟨Z88,Z3952,Z88,Z88⟩,Z821,Z1774,Z2770⟩,⟨⟨Z318,Z4070,Z318,Z318⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z3331⟩,⟨Z504,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2265,Z3602⟩,⟨Z681,(R (R Z1579 u27 27) u63 63),(R u127 (R u111 Z2424 111) 127),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3973,(R u65 Z129 65),(R u65 Z129 65)⟩,Z904,(R Z1842 u44 44),(R u120 (R Z2908 u119 119) 120)⟩,⟨⟨Z401,Z4091,Z401,Z401⟩,(R u85 Z1108 85),Z2048,Z3427⟩,⟨(R u91 Z541 91),(R (R u91 Z1393 91) u123 123),(R u101 Z2322 101),Z3641⟩,⟨Z722,Z1606,(R u111 Z2470 111),Z3876⟩⟩,⟨⟨⟨Z175,Z4011,Z175,Z175⟩,(R (R Z962 u27 27) u51 51),(R u37 Z1875 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,Z1182,Z2117,Z3488⟩,⟨Z566,Z1513,Z2358,Z3694⟩,⟨Z781,(R (R Z1657 u92 92) u128 128),(R u115 Z2624 115),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3937,(R u1 Z43 1),(R u1 Z43 1)⟩,Z807,Z1753,(R u120 Z2685 120)⟩,⟨⟨Z284,Z4040,Z284,Z284⟩,(R Z1036 u92 92),(R u101 Z1932 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z489,Z4145,Z489,Z489⟩,(R u120 Z1224 120),Z2252,Z3545⟩,⟨(R Z617 u92 92),Z1543,Z2381,Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3958,(R u1 Z99 1),(R u1 Z99 1)⟩,Z825,Z1798,(R u120 Z2790 120)⟩,⟨⟨Z335,Z4076,Z335,Z335⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u111 (R u101 Z1999 101) 111),Z3341⟩,⟨Z509,(R (R Z1314 u28 28) u58 58),Z2269,Z3609⟩,⟨Z693,(R u91 Z1584 91),(R u127 (R u111 Z2428 111) 127),Z3856⟩⟩,⟨⟨⟨Z149,Z3979,Z149,Z149⟩,Z922,Z1847,(R u121 Z2939 121)⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,Z1128,(R u120 Z2053 120),Z3436⟩,⟨(R u91 Z546 91),(R u85 Z1475 85),Z2333,Z3654⟩,⟨(R Z746 u47 47),Z1620,Z2553,Z3895⟩⟩,⟨⟨⟨Z180,Z4020,Z180,Z180⟩,(R u115 (R u91 Z971 91) 115),(R u101 Z1889 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z465,Z4119,Z465,Z465⟩,Z1193,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3500⟩,⟨(R (R Z588 u28 28) u44 44),Z1518,Z2365,Z3710⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),(R (R u115 Z2644 115) u123 123),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3923,(R u1 Z5 1),(R u1 Z5 1)⟩,Z790,Z1712,Z2662⟩,⟨⟨Z185,Z4025,Z185,Z185⟩,Z989,(R u101 Z1895 101),(R u121 Z3150 121)⟩,⟨⟨Z472,Z4127,Z472,Z472⟩,(R Z1206 u56 56),(R Z2167 u122 122),Z3509⟩,⟨Z593,Z1529,Z2370,Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,Z814,Z1758,(R u120 Z2692 120)⟩,⟨⟨Z291,Z4047,Z291,Z291⟩,(R u21 Z1046 21),(R u101 Z1938 101),Z3321⟩,⟨⟨Z497,Z4159,Z497,Z497⟩,(R u121 (R u91 Z1265 91) 121),Z2258,Z3564⟩,⟨(R Z643 u5 5),Z1551,(R u127 (R u111 Z2414 111) 127),Z3780⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3966,(R u65 Z115 65),(R u65 Z115 65)⟩,Z894,(R u115 Z1811 115),(R u120 Z2795 120)⟩,⟨⟨Z353,Z4082,Z353,Z353⟩,(R u21 Z1081 21),Z2029,Z3386⟩,⟨Z517,(R Z1339 u122 122),(R u37 Z2285 37),Z3618⟩,⟨Z709,(R u127 Z1589 127),(R (R Z2457 u44 44) u47 47),Z3862⟩⟩,⟨⟨⟨Z157,Z3990,Z157,Z157⟩,Z927,Z1866,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z434 65),Z4104,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1140 21),(R u121 Z2093 121),Z3447⟩,⟨(R u91 Z554 91),Z1496,Z2343,Z3665⟩,⟨(R u111 Z757 111),(R (R Z1632 u28 28) u64 64),(R Z2567 u58 58),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3928,(R u65 Z23 65),(R u65 Z23 65)⟩,Z794,Z1732,(R u115 Z2676 115)⟩,⟨⟨Z189,Z4031,Z189,Z189⟩,Z1008,Z1905,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z476,Z4133,Z476,Z476⟩,(R u120 Z1217 120),(R (R (R Z2192 u41 41) u44 44) u47 47),Z3515⟩,⟨Z604,Z1536,Z2374,Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3949,(R u65 Z69 65),(R u65 Z69 65)⟩,Z818,Z1763,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z300,Z4067,Z300,Z300⟩,(R u21 Z1057 21),Z1957,Z3325⟩,⟨Z501,(R u121 (R u91 Z1277 91) 121),Z2262,Z3570⟩,⟨Z651,(R (R Z1575 u27 27) u63 63),(R u127 (R u111 Z2418 111) 127),Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3970,(R u65 Z126 65),(R u65 Z126 65)⟩,Z899,Z1831,(R u120 Z2904 120)⟩,⟨⟨Z375,Z4086,Z375,Z375⟩,(R u85 Z1104 85),Z2044,Z3417⟩,⟨Z530,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u101 Z2311 101),Z3633⟩,⟨Z719,(R u91 Z1596 91),(R (R Z2461 u44 44) u64 64),Z3868⟩⟩,⟨⟨⟨Z161,Z3999,Z161,Z161⟩,(R Z932 u81 81),Z1870,Z3052⟩,⟨⟨(R u65 Z446 65),Z4109,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3460⟩,⟨(R u91 Z558 91),Z1507,Z2348,Z3689⟩,⟨Z778,(R (R Z1654 u92 92) u128 128),(R Z2591 u122 122),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3932,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z804,Z1750,(R u120 (R u115 Z2680 115) 120)⟩,⟨⟨Z262,Z4037,Z262,Z262⟩,(R Z1014 u28 28),(R u37 Z1909 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z484,Z4139,Z484,Z484⟩,(R u120 Z1221 120),(R Z2220 u123 123),Z3522⟩,⟨(R Z614 u92 92),Z1540,Z2378,Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3953,(R u1 Z90 1),(R u1 Z90 1)⟩,Z822,(R Z1791 u51 51),Z2771⟩,⟨⟨(R Z323 u5 5),Z4071,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1064 85),(R u111 (R u101 Z1986 101) 111),Z3333⟩,⟨Z505,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2266,Z3603⟩,⟨Z690,(R u91 Z1580 91),(R u127 (R u111 Z2425 111) 127),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3975,(R u65 Z130 65),(R u65 Z130 65)⟩,Z908,(R Z1843 u44 44),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩,⟨⟨Z402,Z4092,Z402,Z402⟩,(R u85 Z1109 85),(R u120 Z2049 120),Z3432⟩,⟨Z542,(R u21 Z1449 21),Z2329,Z3645⟩,⟨Z723,Z1608,(R Z2487 u128 128),Z3878⟩⟩,⟨⟨⟨Z176,Z4013,Z176,Z176⟩,(R u91 Z967 91),(R u37 Z1879 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z460,Z4115,Z460,Z460⟩,Z1187,Z2135,Z3491⟩,⟨Z576,Z1514,Z2359,Z3696⟩,⟨Z782,(R (R Z1658 u92 92) u128 128),(R u115 Z2630 115),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3938,(R u1 Z44 1),(R u1 Z44 1)⟩,Z808,Z1754,(R u120 Z2686 120)⟩,⟨⟨Z286,Z4041,Z286,Z286⟩,(R Z1037 u92 92),(R u101 Z1933 101),(R (R u127 (R (R Z3259 u119 119) u123 123) 127) u128 128)⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,(R u120 Z1226 120),Z2253,Z3546⟩,⟨Z618,Z1544,(R u111 Z2409 111),Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3959,(R u1 Z100 1),(R u1 Z100 1)⟩,Z827,(R u115 Z1799 115),(R u120 Z2791 120)⟩,⟨⟨Z343,Z4077,Z343,Z343⟩,Z1076,Z2011,Z3376⟩,⟨Z510,Z1331,Z2270,Z3610⟩,⟨Z694,(R u91 Z1585 91),(R u111 Z2430 111),Z3858⟩⟩,⟨⟨⟨Z150,Z3981,Z150,Z150⟩,Z923,Z1848,(R u121 Z2940 121)⟩,⟨⟨Z406,Z4098,Z406,Z406⟩,Z1129,(R u120 Z2054 120),Z3437⟩,⟨Z547,(R u85 Z1481 85),Z2335,Z3656⟩,⟨(R Z747 u47 47),(R Z1627 u28 28),Z2554,Z3896⟩⟩,⟨⟨⟨Z181,Z4021,Z181,Z181⟩,(R u115 Z972 115),(R u101 Z1890 101),(R u121 Z3137 121)⟩,⟨⟨Z466,Z4121,Z466,Z466⟩,Z1194,(R (R Z2143 u44 44) u58 58),Z3501⟩,⟨(R (R Z589 u28 28) u44 44),Z1519,Z2366,Z3712⟩,⟨Z786,(R u101 (R u65 Z1692 65) 101),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3925,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z791,Z1726,Z2663⟩,⟨⟨Z186,Z4026,Z186,Z186⟩,Z995,(R u101 Z1896 101),Z3158⟩,⟨⟨Z473,Z4128,Z473,Z473⟩,Z1213,(R Z2168 u122 122),Z3510⟩,⟨Z596,Z1530,Z2371,Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,Z815,Z1760,Z2700⟩,⟨⟨Z293,Z4048,Z293,Z293⟩,(R u21 Z1048 21),(R u101 Z1939 101),Z3322⟩,⟨⟨Z498,Z4165,Z498,Z498⟩,(R u121 Z1268 121),Z2259,Z3566⟩,⟨Z645,Z1553,(R u111 Z2415 111),Z3782⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3967,(R u65 Z116 65),(R u65 Z116 65)⟩,Z896,Z1813,Z2796⟩,⟨⟨Z366,Z4083,Z366,Z366⟩,(R u21 Z1083 21),(R Z2034 u56 56),Z3390⟩,⟨Z519,(R (R Z1340 u92 92) u122 122),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3619⟩,⟨Z713,(R u91 Z1591 91),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3863⟩⟩,⟨⟨⟨Z158,Z3993,Z158,Z158⟩,Z928,Z1867,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z440 65),Z4105,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1156 85),(R u121 Z2096 121),Z3454⟩,⟨(R u91 Z555 91),Z1500,Z2344,Z3666⟩,⟨(R u111 Z763 111),Z1635,Z2586,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,Z1734,(R u115 Z2677 115)⟩,⟨⟨Z190,Z4032,Z190,Z190⟩,(R Z1010 u28 28),(R u37 Z1906 37),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z478,Z4135,Z478,Z478⟩,(R u120 Z1218 120),(R u111 Z2201 111),Z3517⟩,⟨Z606,Z1537,Z2375,Z3747⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3950,(R u65 Z70 65),(R u65 Z70 65)⟩,Z819,Z1765,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z305,Z4068,Z305,Z305⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),Z3327⟩,⟨Z502,Z1288,Z2263,Z3598⟩,⟨(R Z670 u69 69),(R (R Z1576 u27 27) u63 63),(R u127 (R u111 Z2420 111) 127),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3971,(R u65 Z127 65),(R u65 Z127 65)⟩,Z901,Z1837,(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨Z378,Z4087,Z378,Z378⟩,(R u85 Z1106 85),(R u120 Z2045 120),Z3418⟩,⟨(R Z536 u27 27),(R (R (R u91 Z1391 91) u92 92) u123 123),(R u111 (R u101 Z2316 101) 111),Z3635⟩,⟨Z720,(R u127 (R u91 Z1597 91) 127),(R u111 Z2462 111),Z3874⟩⟩,⟨⟨⟨Z172,Z4001,Z172,Z172⟩,(R Z934 u81 81),(R u37 Z1873 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4111,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1167 85),(R u121 Z2109 121),Z3462⟩,⟨Z560,Z1511,Z2354,Z3690⟩,⟨Z779,(R (R Z1655 u92 92) u128 128),(R Z2592 u122 122),Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3934,Z35,Z35⟩,Z805,Z1751,(R u115 Z2683 115)⟩,⟨⟨(R Z270 u5 5),Z4038,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1015 u28 28),(R u37 Z1910 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z486,Z4142,Z486,Z486⟩,Z1222,Z2250,Z3524⟩,⟨(R Z615 u92 92),Z1541,Z2379,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3955,(R u1 Z91 1),(R u1 Z91 1)⟩,Z823,Z1796,(R Z2776 u56 56)⟩,⟨⟨Z331,Z4073,Z331,Z331⟩,(R u85 Z1066 85),(R u111 (R u101 Z1995 101) 111),Z3337⟩,⟨Z506,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2267,Z3606⟩,⟨Z691,Z1582,(R u111 Z2426 111),Z3830⟩⟩,⟨⟨⟨Z139,Z3976,Z139,Z139⟩,Z920,(R Z1844 u44 44),(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩,⟨⟨Z403,Z4093,Z403,Z403⟩,(R u85 Z1111 85),Z2050,Z3433⟩,⟨(R u91 Z544 91),(R u21 Z1455 21),Z2330,Z3651⟩,⟨Z724,Z1609,(R u121 (R u115 Z2516 115) 121),Z3879⟩⟩,⟨⟨⟨Z177,Z4017,Z177,Z177⟩,(R u115 Z969 115),(R u37 Z1880 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z462,Z4116,Z462,Z462⟩,Z1188,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3495⟩,⟨(R Z586 u28 28),Z1515,Z2361,Z3707⟩,⟨Z783,Z1659,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3940,(R u1 Z45 1),(R u1 Z45 1)⟩,Z809,Z1755,Z2689⟩,⟨⟨Z287,Z4042,Z287,Z287⟩,(R Z1039 u92 92),(R u101 Z1934 101),Z3317⟩,⟨⟨Z492,Z4156,Z492,Z492⟩,(R u120 Z1227 120),Z2254,Z3547⟩,⟨Z621,Z1545,(R u127 (R u111 Z2411 111) 127),Z3775⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3961,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R u1 Z836 1) 21),Z1800,(R u120 Z2792 120)⟩,⟨⟨Z346,Z4079,Z346,Z346⟩,(R u21 Z1077 21),Z2016,Z3380⟩,⟨Z512,(R (R Z1336 u92 92) u122 122),Z2272,Z3613⟩,⟨Z695,(R u127 (R u91 Z1586 91) 127),Z2435,Z3859⟩⟩,⟨⟨⟨Z151,Z3983,Z151,Z151⟩,Z924,Z1849,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z408 1),Z4099,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1130 21),Z2055,Z3439⟩,⟨(R u91 Z548 91),(R u85 Z1482 85),Z2340,Z3658⟩,⟨(R Z748 u47 47),(R (R Z1628 u28 28) u64 64),(R (R Z2562 u49 49) u58 58),Z3897⟩⟩,⟨⟨⟨Z182,Z4022,Z182,Z182⟩,(R u91 Z979 91),(R u101 Z1891 101),(R u121 Z3138 121)⟩,⟨⟨Z469,Z4122,Z469,Z469⟩,Z1196,Z2147,Z3503⟩,⟨(R (R Z590 u28 28) u44 44),Z1521,Z2367,Z3713⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3926,(R u65 Z19 65),(R u65 Z19 65)⟩,Z792,Z1727,Z2667⟩,⟨⟨Z187,Z4028,Z187,Z187⟩,Z1001,(R u101 Z1898 101),Z3178⟩,⟨⟨Z474,Z4130,Z474,Z474⟩,(R u120 Z1215 120),(R Z2169 u122 122),Z3512⟩,⟨Z598,Z1532,Z2372,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,Z816,Z1761,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z294 u69 69),Z4065,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1050 21),(R u101 Z1940 101),Z3323⟩,⟨Z499,(R u121 Z1271 121),Z2260,Z3568⟩,⟨Z647,Z1556,(R u127 (R u111 Z2416 111) 127),Z3783⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3968,(R u65 Z117 65),(R u65 Z117 65)⟩,Z897,Z1818,Z2797⟩,⟨⟨Z371,Z4084,Z371,Z371⟩,(R u21 Z1085 21),(R Z2035 u56 56),Z3399⟩,⟨Z521,(R u91 Z1384 91),(R u111 (R u101 Z2304 101) 111),Z3620⟩,⟨Z714,(R u127 (R u91 Z1592 91) 127),(R (R Z2459 u47 47) u64 64),Z3864⟩⟩,⟨⟨⟨Z159,Z3995,Z159,Z159⟩,Z929,Z1868,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u65 Z441 65),Z4106,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1157 85),(R u121 Z2100 121),Z3456⟩,⟨Z556,Z1501,Z2345,Z3668⟩,⟨Z771,Z1646,(R Z2588 u122 122),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,(R u65 Z27 65),(R u65 Z27 65)⟩,Z796,Z1735,(R u120 (R u115 Z2678 115) 120)⟩,⟨⟨Z191,Z4035,Z191,Z191⟩,(R Z1011 u28 28),(R u37 Z1907 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z479,Z4136,Z479,Z479⟩,Z1219,(R u111 Z2203 111),Z3519⟩,⟨(R Z612 u92 92),Z1538,Z2376,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3951,(R u65 Z71 65),(R u65 Z71 65)⟩,Z820,Z1770,Z2753⟩,⟨⟨Z308,Z4069,Z308,Z308⟩,(R u85 Z1060 85),(R u37 Z1962 37),Z3328⟩,⟨Z503,Z1305,Z2264,Z3601⟩,⟨Z671,(R (R Z1578 u27 27) u63 63),(R u111 Z2421 111),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3972,(R u65 Z128 65),(R u65 Z128 65)⟩,Z903,(R Z1839 u44 44),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨⟨Z400,Z4088,Z400,Z400⟩,(R u85 Z1107 85),(R u120 Z2047 120),Z3425⟩,⟨(R Z538 u27 27),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u111 (R u101 Z2317 101) 111),Z3639⟩,⟨Z721,(R u127 (R u91 Z1598 91) 127),(R u111 Z2465 111),Z3875⟩⟩,⟨⟨⟨Z174,Z4006,Z174,Z174⟩,Z936,(R u37 Z1874 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,(R Z1180 u119 119),Z2112,Z3467⟩,⟨Z565,Z1512,Z2356,Z3692⟩,⟨Z780,(R Z1656 u128 128),(R Z2593 u122 122),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3935,(R u1 Z37 1),(R u1 Z37 1)⟩,Z806,Z1752,(R u120 Z2684 120)⟩,⟨⟨(R Z272 u5 5),Z4039,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1018,(R u37 Z1913 37),(R Z3209 u122 122)⟩,⟨⟨Z488,Z4143,Z488,Z488⟩,(R u120 Z1223 120),Z2251,Z3525⟩,⟨(R Z616 u92 92),Z1542,Z2380,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3956,(R u1 Z92 1),(R u1 Z92 1)⟩,Z824,(R u115 Z1797 115),(R Z2777 u56 56)⟩,⟨⟨Z334,Z4074,Z334,Z334⟩,(R u85 Z1068 85),(R u101 Z1997 101),Z3339⟩,⟨Z507,(R (R Z1313 u25 25) u58 58),Z2268,Z3608⟩,⟨Z692,(R u127 Z1583 127),(R u127 (R u111 Z2427 111) 127),Z3854⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,Z921,Z1846,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z404,Z4094,Z404,Z404⟩,(R u85 Z1112 85),(R u120 Z2051 120),Z3434⟩,⟨Z545,(R u21 Z1461 21),Z2332,Z3653⟩,⟨Z745,Z1614,Z2541,Z3881⟩⟩,⟨⟨⟨Z178,Z4019,Z178,Z178⟩,(R u91 Z970 91),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z463,Z4118,Z463,Z463⟩,Z1190,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3498⟩,⟨(R Z587 u44 44),Z1516,Z2362,Z3708⟩,⟨Z784,(R u37 (R u1 Z1666 1) 37),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3941,(R u65 Z62 65),(R u65 Z62 65)⟩,Z811,Z1756,(R u120 Z2690 120)⟩,⟨⟨Z288,Z4044,Z288,Z288⟩,(R Z1040 u92 92),(R u101 Z1936 101),Z3318⟩,⟨⟨Z495,Z4157,Z495,Z495⟩,(R u120 Z1228 120),Z2256,Z3548⟩,⟨Z622,Z1546,(R u111 Z2412 111),Z3776⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3963,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R u1 Z842 1) 21),(R u115 Z1801 115),(R u120 Z2793 120)⟩,⟨⟨(R Z349 u69 69),Z4080,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1078 21),Z2020,Z3382⟩,⟨Z513,(R (R Z1337 u92 92) u122 122),Z2273,Z3615⟩,⟨Z697,Z1587,Z2450,Z3860⟩⟩,⟨⟨⟨Z155,Z3987,Z155,Z155⟩,Z925,Z1854,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z411 1),Z4100,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1131 21),(R u120 Z2056 120),Z3445⟩,⟨(R u91 Z550 91),(R u85 Z1488 85),Z2341,Z3660⟩,⟨(R Z749 u47 47),(R (R Z1629 u28 28) u64 64),(R (R Z2563 u49 49) u58 58),Z3898⟩⟩,⟨⟨⟨Z183,Z4023,Z183,Z183⟩,(R u115 (R u91 Z980 91) 115),(R u101 Z1892 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z470,Z4124,Z470,Z470⟩,Z1199,(R Z2164 u122 122),Z3505⟩,⟨(R (R Z591 u28 28) u44 44),Z1525,Z2368,Z3715⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),Z2647,Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
