import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2753262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 57349) (lf 57349)) (lf 105014031999119) (lf 12819325083) (lf 13134568226422340206628)) (node (node (lf 92918464454789) (lf 3375485) (lf 92918464454789) (lf 92918464454789)) (lf 99517413499013) (lf 1613893) (lf 1941613)) (node (node (lf 29139004497941) (lf 10603749406) (lf 29139004497941) (lf 29139004497941)) (lf 3288703013) (lf 15906513101) (lf 16711876792)) (node (node (lf 18143619768341) (lf 125356540198966) (lf 18143619768341) (lf 18143619768341)) (lf 12550840499) (lf 118211594469526) (lf 3244315))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (lf 6509830175) (lf 68723570810925) (lf 65428391780391)) (node (node (lf 112711552868493) (lf 9664225296) (lf 112711552868493) (lf 112711552868493)) (lf 100617059377319) (lf 1630279) (lf 1648378493627318350)) (node (node (lf 99516339658901) (lf 1597475) (lf 99516339658901) (lf 99516339658901)) (lf 15906218149) (lf 16040714439) (lf 8389500989)) (node (node (lf 101715631349897) (lf 876611) (lf 101715631349897) (lf 101715631349897)) (lf 828761849185206420) (lf 1794139) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3457381) (lf 2617319431) (lf 2617319431)) (lf 88521223381137) (lf 4228341791) (lf 1071984270166769830)) (node (node (lf 927837190414786694) (lf 10201096216) (lf 927837190414786694) (lf 927837190414786694)) (lf 10920940888539839889416) (lf 1035945575395639430) (lf 15906709681)) (node (node (lf 30238650343447) (lf 16643981347) (lf 30238650343447) (lf 30238650343447)) (lf 16040468655) (lf 1008921229322190992) (lf 211114555015264)) (node (node (lf 87421711769747) (lf 125358687682646) (lf 87421711769747) (lf 87421711769747)) (lf 101717107859607) (lf 16980386005) (lf 3309873))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 29140078370853) (lf 516157) (lf 16712016103)) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (lf 8560118009301034123400) (lf 12175328519692063703106) (lf 2056371)) (node (node (lf 118208171548823) (lf 100067638165556) (lf 118208171548823) (lf 118208171548823)) (lf 97318524493969) (lf 14564368533) (lf 3457287)) (node (node (lf 10805813397) (lf 138553766936676) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 52232641437727) (lf 3244349)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (lf 855771900802154638) (lf 1548349) (lf 130307766132933)) (node (node (lf 756683911430455428) (lf 3506557) (lf 756683911430455428) (lf 756683911430455428)) (lf 8412490009117514285188) (lf 5704818693) (lf 13429788191944845393964)) (node (node (lf 46732801155093) (lf 123155906297886) (lf 46732801155093) (lf 46732801155093)) (lf 4094009381) (lf 1941709) (lf 8389615707)) (node (node (lf 1261025489527685140) (lf 136351656640566) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550824083) (lf 136904298930391) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3539287) (lf 9463472261) (lf 9463472261)) (lf 2214830097) (lf 139100906021045) (lf 108202919607636519910162470)) (node (node (lf 25840603766799) (lf 123154966773776) (lf 25840603766799) (lf 25840603766799)) (lf 127005875314855) (lf 5839052807) (lf 16040911023)) (node (node (lf 117110136316053) (lf 14228414548) (lf 117110136316053) (lf 117110136316053)) (lf 1433647) (lf 1712209) (lf 16980484285)) (node (node (lf 7969714099905612644488) (lf 16644595832) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 30239992635415) (lf 1794259) (lf 3457321))) (node (node (node (lf 4765048839) (lf 3408231) (lf 4765048839) (lf 4765048839)) (lf 725166411895472272) (lf 34638576148511) (lf 7047274597)) (node (node (lf 82209907429036952849072136) (lf 123155503644696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101716168335525) (lf 7047094281) (lf 130857723101360)) (node (node (lf 47832447000599) (lf 98967321215016) (lf 47832447000599) (lf 47832447000599)) (lf 12819226767) (lf 14698602707) (lf 3227907)) (node (node (lf 120409073901723) (lf 136353804124246) (lf 120409073901723) (lf 120409073901723)) (lf 828762948696850582) (lf 16980385949) (lf 3424565))) (node (node (node (lf 2751537159) (lf 3539315) (lf 2751537159) (lf 2751537159)) (lf 55528088969221) (lf 499761) (lf 15638241449)) (node (node (lf 14161207443) (lf 117658213859356) (lf 14161207443) (lf 14161207443)) (lf 483375) (lf 1794255) (lf 137454121795762)) (node (node (lf 100615985488019) (lf 117659824472116) (lf 100615985488019) (lf 100615985488019)) (lf 11879686313) (lf 1540295950055694406) (lf 3244303)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 1585320401457250336) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (lf 18144022470673) (lf 68723570860061) (lf 1062977070778040516)) (node (node (lf 24740957921293) (lf 83572547584016) (lf 24740957921293) (lf 24740957921293)) (lf 56628003282983) (lf 97926681115943859833552900) (lf 16980484301)) (node (node (lf 46732801122309) (lf 136350046027806) (lf 46732801122309) (lf 46732801122309)) (lf 7315234829) (lf 6376005711) (lf 2072827)) (node (node (lf 88520954929301) (lf 14362001475) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136125476) (lf 123709622493337) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (lf 6509830169) (lf 139100905971869) (lf 128108608643271)) (node (node (lf 87420906365063) (lf 138548129792016) (lf 87420906365063) (lf 87420906365063)) (lf 127005875298439) (lf 98531217821735768159698950) (lf 16040911055)) (node (node (lf 117110136283269) (lf 15033720928) (lf 117110136283269) (lf 117110136283269)) (lf 4228243495) (lf 6510223377) (lf 16779165886)) (node (node (lf 7969822190145161560200) (lf 123159530176596) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437512784544503578646) (lf 16846119067) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (lf 319523) (lf 12819325087) (lf 7047274537)) (node (node (lf 7674638247921714299016) (lf 15771828248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101716168335497) (lf 1477237857080344584) (lf 974947)) (node (node (lf 47832447049751) (lf 116559507521576) (lf 47832447049751) (lf 47832447049751)) (lf 1450033) (lf 1744981) (lf 3326211)) (node (node (lf 981886983952621714) (lf 15033262176) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107974297) (lf 16980222109) (lf 3359031))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (lf 88255274378863047984037892) (lf 1597507) (lf 893035)) (node (node (lf 1220629) (lf 10469859356) (lf 1220629) (lf 1220629)) (lf 1433773) (lf 1679437) (lf 7986798679)) (node (node (lf 118208171532423) (lf 12080472116) (lf 118208171532423) (lf 118208171532423)) (lf 1466419) (lf 12618104422856248573974) (lf 3358995)) (node (node (lf 52231030431771) (lf 16913358972) (lf 52231030431771) (lf 52231030431771)) (lf 8254906427) (lf 123709555343520) (lf 3522881)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (lf 2214846489) (lf 4094009373) (lf 1062977070777794724)) (node (node (lf 86321394720901) (lf 10939924496) (lf 86321394720901) (lf 86321394720901)) (lf 56628540203047) (lf 1026937276964839618) (lf 139104127590573)) (node (node (lf 117108257235091) (lf 12080021539) (lf 117108257235091) (lf 117108257235091)) (lf 11879686285) (lf 7449862223) (lf 2056379)) (node (node (lf 101715631349911) (lf 15301640259) (lf 101715631349911) (lf 101715631349911)) (lf 1387141674136010772) (lf 1008925627905638552) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (lf 123705863954589) (lf 1135011022429847708) (lf 131407143297191)) (node (node (lf 113811198713999) (lf 10939990040) (lf 113811198713999) (lf 113811198713999)) (lf 8486322024707295297670) (lf 127008023044231) (lf 16040960209)) (node (node (lf 17044108140563) (lf 15436374118) (lf 17044108140563) (lf 17044108140563)) (lf 7449600047) (lf 14027448465) (lf 8389599329)) (node (node (lf 50029859676187) (lf 15772319828) (lf 50029859676187) (lf 50029859676187)) (lf 105015777091763) (lf 16980336853) (lf 3391789))) (node (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (lf 1368227) (lf 12819226783) (lf 8121032745)) (node (node (lf 1543675923) (lf 10469269532) (lf 1543675923) (lf 1543675923)) (lf 6789194545579406164104) (lf 745549) (lf 811059)) (node (node (lf 100615582834835) (lf 126455112319016) (lf 100615582834835) (lf 100615582834835)) (lf 26941055115281) (lf 186922681532436) (lf 3522821)) (node (node (lf 10478020867438799912972) (lf 126459138850916) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 136901614297241) (lf 53332690034775) (lf 3522871))) (node (node (node (lf 84122371432583) (lf 3539321) (lf 84122371432583) (lf 84122371432583)) (lf 125905692598437) (lf 1614019) (lf 1941739)) (node (node (lf 29139004465171) (lf 10940039198) (lf 29139004465171) (lf 29139004465171)) (lf 1532079) (lf 7315496973) (lf 206716307161192)) (node (node (lf 7895918115861830975622) (lf 13087719478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959873587) (lf 118761685926086) (lf 3408153)) (node (lf 86441664369572614550765582) (lf 12819341499) (lf 15504023779) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 720663361889681550) (lf 12550824091) (lf 13134550210374361710628)) (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (lf 125906229502117) (lf 5704884293) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 13087522846) (lf 46731190542357) (lf 46731190542357)) (lf 4094042157) (lf 1679557) (lf 136904768684216)) (node (node (lf 13745439023113) (lf 126456051843126) (lf 13745439023113) (lf 13745439023113)) (lf 12148170899) (lf 123709622509781) (lf 3293467))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (lf 18143888220177) (lf 68723570810909) (lf 61029808136231)) (node (node (lf 95118293049477) (lf 13087408144) (lf 95118293049477) (lf 95118293049477)) (lf 96218610196615) (lf 5839118407) (lf 1648378493627121710)) (node (node (lf 117108525703317) (lf 1335363) (lf 117108525703317) (lf 117108525703317)) (lf 12684992653) (lf 13893165199) (lf 1711436586065690684)) (node (node (lf 119309428072601) (lf 1925187) (lf 119309428072601) (lf 119309428072601)) (lf 846776247694688404) (lf 8255168603) (lf 3375401))) (node (node (node (lf 4764803079) (lf 3506533) (lf 4764803079) (lf 4764803079)) (lf 123705863938201) (lf 4228309039) (lf 1071983720075411622)) (node (node (lf 927837191354310790) (lf 13087473688) (lf 927837191354310790) (lf 927837191354310790)) (lf 10920940892388331929608) (lf 4765294601) (lf 130857723298000)) (node (node (lf 47830836387863) (lf 16644333688) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 14430150867) (lf 3162371)) (node (node (lf 102815008792731) (lf 126458199326806) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 15101239453) (lf 3277107))) (node (node (node (lf 1140924423) (lf 3359091) (lf 1140924423) (lf 1140924423)) (lf 55528357437477) (lf 4228259873) (lf 15638257833)) (node (node (lf 10403094675) (lf 10469531676) (lf 10403094675) (lf 10403094675)) (lf 8560118009301034107016) (lf 1695949) (lf 1859795)) (node (node (lf 100615582834823) (lf 12080144436) (lf 100615582834823) (lf 100615582834823)) (lf 11879702697) (lf 972894631594852500) (lf 3178765)) (node (node (lf 12684894365) (lf 15435915366) (lf 12684894365) (lf 12684894365)) (lf 833265998702641304) (lf 12913153249393756454942) (lf 3211583)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (lf 855771350710796430) (lf 4094124085) (lf 130307766132901)) (node (node (lf 756688309476966532) (lf 3383707) (lf 756688309476966532) (lf 756688309476966532)) (lf 8412526037914533249156) (lf 6778560517) (lf 16980484325)) (node (node (lf 29139004465157) (lf 125354929586206) (lf 29139004465157) (lf 29139004465157)) (lf 3020201997) (lf 1679501) (lf 8389615675)) (node (node (lf 1261021641035644936) (lf 138550679928886) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 6863008549520194945170) (lf 123709622509721) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (lf 53328528777233) (lf 139100906021021) (lf 108203214755541699262988326)) (node (node (lf 43432789811215) (lf 125353990062096) (lf 43432789811215) (lf 43432789811215)) (lf 127004935774343) (lf 6912794631) (lf 1958095)) (node (node (lf 99516339626117) (lf 14362001443) (lf 99516339626117) (lf 99516339626117)) (lf 3288719399) (lf 6510223439) (lf 139105000063164)) (node (node (lf 7969822190145161576596) (lf 16912449603) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307581975) (lf 2056411) (lf 3506473))) (node (node (node (lf 79187223900077411688054791) (lf 3457383) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1008894837821505688) (lf 11732412989545260630046) (lf 57731273498665)) (node (node (lf 114908697059465) (lf 125354526933016) (lf 114908697059465) (lf 114908697059465)) (lf 92919941079177) (lf 1477237857751449668) (lf 130857454665904)) (node (node (lf 30238650327059) (lf 100066832859176) (lf 30238650327059) (lf 30238650327059)) (lf 16040583343) (lf 14430134419) (lf 3252619)) (node (node (lf 981871590655615122) (lf 138552827412566) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 16980287693) (lf 3473717))) (node (node (node (lf 22541666164741) (lf 3252619) (lf 22541666164741) (lf 22541666164741)) (lf 55528894341157) (lf 499745) (lf 136904835899561)) (node (node (lf 12013756563) (lf 123155772080156) (lf 12013756563) (lf 12013756563)) (lf 876591) (lf 1925327) (lf 8121147495)) (node (node (lf 118208171532435) (lf 123157382692916) (lf 118208171532435) (lf 118208171532435)) (lf 11879686289) (lf 1540282755446259734) (lf 3408145)) (node (node (lf 52229017165847) (lf 16643981419) (lf 52229017165847) (lf 52229017165847)) (lf 1531963) (lf 15101272273) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (lf 2214846493) (lf 4094074925) (lf 1062977070778040484)) (node (node (lf 42333143965709) (lf 85771570872336) (lf 42333143965709) (lf 42333143965709)) (lf 30239321546759) (lf 125908377247941) (lf 16980484269)) (node (node (lf 83417800140907063963435012) (lf 138549069316126) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 90673421238059478307602444) (lf 5436465167) (lf 16980599003)) (node (node (lf 101715094462613) (lf 14362894422) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674136125460) (lf 136903762026649) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (lf 6509830161) (lf 139100905906333) (lf 131407277777095)) (node (node (lf 113809185431687) (lf 85772107743256) (lf 113809185431687) (lf 113809185431687)) (lf 6715398561535624495238) (lf 127008023109831) (lf 16040911023)) (node (node (lf 6641530511650192507012) (lf 15301640227) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3154436111) (lf 12396644407632502292496) (lf 2048190)) (node (node (lf 1269787) (lf 125358553464916) (lf 1269787) (lf 1269787)) (lf 11437512780695877238806) (lf 15101288661) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (lf 417827) (lf 105015642808479) (lf 8121032805)) (node (node (lf 7674638256168252850316) (lf 136349643374616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 128105521160359) (lf 1477237857751449608) (lf 974899)) (node (node (lf 47832446984199) (lf 117659019165736) (lf 47832446984199) (lf 47832446984199)) (lf 3288719401) (lf 22817710148) (lf 3350935)) (node (node (lf 1286173) (lf 15772418144) (lf 1286173) (lf 1286173)) (lf 136901614297269) (lf 1008926177527169180) (lf 3408183))) (node (node (node (lf 1677860873) (lf 3449251) (lf 1677860873) (lf 1677860873)) (lf 88255274414894044026257412) (lf 565315) (lf 909419)) (node (node (lf 15944596496403) (lf 136349911810076) (lf 15944596496403) (lf 15944596496403)) (lf 1417379) (lf 5436448837) (lf 7986798647)) (node (node (lf 118209782210711) (lf 136351522422836) (lf 118209782210711) (lf 118209782210711)) (lf 3691421747) (lf 119311441748119) (lf 3178773)) (node (node (lf 52231030431767) (lf 138555109113976) (lf 52231030431767) (lf 52231030431767)) (lf 3959840795) (lf 1859683) (lf 3547567)))) (node (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (lf 53328528793625) (lf 8389107757) (lf 1892455)) (node (node (lf 95117487743109) (lf 92368640737296) (lf 95117487743109) (lf 95117487743109)) (lf 56628540137479) (lf 954875284410613892) (lf 130307497500845)) (node (node (lf 99516339626131) (lf 12080930868) (lf 99516339626131) (lf 99516339626131)) (lf 15906250925) (lf 14027448519) (lf 16846119099)) (node (node (lf 119307280507017) (lf 15302418532) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447589) (lf 1117012018962530456) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88521357598865) (lf 1135011022027194524) (lf 1071984270166999238)) (node (node (lf 113810124955783) (lf 92369177608216) (lf 113810124955783) (lf 113810124955783)) (lf 1384489) (lf 1035945575865442498) (lf 16040960177)) (node (node (lf 30238247673875) (lf 1925155) (lf 30238247673875) (lf 30238247673875)) (lf 91277957943850287122137102) (lf 15101206733) (lf 1024121)) (node (node (lf 10404368998033204142098) (lf 136353669906516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107957911) (lf 14698586269) (lf 3522863))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (lf 1466531) (lf 860289795624386718) (lf 15638257893)) (node (node (lf 3422724115) (lf 10940022812) (lf 3422724115) (lf 3422724115)) (lf 8560118009301034123428) (lf 745551) (lf 1666398940256026674)) (node (node (lf 118207768879251) (lf 11275165736) (lf 118207768879251) (lf 118207768879251)) (lf 3288702993) (lf 186922681532436) (lf 3547567)) (node (node (lf 10537361557) (lf 15301697636) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 53332690001999) (lf 3359035))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (lf 99517145063557) (lf 1630403) (lf 1958123)) (node (node (lf 46731190509587) (lf 92369580261406) (lf 46731190509587) (lf 46731190509587)) (lf 1532067) (lf 12249124497688531337228) (lf 136904835801273)) (node (node (lf 7896026202252887867526) (lf 116560447045686) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405331) (lf 118761685926038) (lf 3473689)) (node (lf 105014166282395) (lf 12685107355) (lf 8634112179769926238370) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (lf 855771900802187414) (lf 16845856923) (lf 13134568226422339960868)) (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (lf 125906229436549) (lf 6778626117) (lf 68726792429613)) (node (node (lf 29138736029701) (lf 116558836432926) (lf 29138736029701) (lf 29138736029701)) (lf 3288702989) (lf 15906480325) (lf 136904768684216)) (node (node (lf 10330320810210796666888) (lf 12214689846) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550856883) (lf 136903762043093) (lf 3391773))) (node (node (node (lf 4630814725) (lf 3473751) (lf 4630814725) (lf 4630814725)) (lf 2214830105) (lf 95509714816837451367415836) (lf 108203214782563847118798918)) (node (node (lf 1171471) (lf 116557896908816) (lf 1171471) (lf 1171471)) (lf 127005338443943) (lf 6912860231) (lf 1958119)) (node (node (lf 99516071190661) (lf 1597603) (lf 99516071190661) (lf 99516071190661)) (lf 15906349229) (lf 16040714383) (lf 139105067180221)) (node (node (lf 119309428007049) (lf 1597547) (lf 119309428007049) (lf 119309428007049)) (lf 846777897163456660) (lf 6376087579) (lf 3408169))) (node (node (node (lf 2617434119) (lf 3539301) (lf 2617434119) (lf 2617434119)) (lf 123705863938193) (lf 4228309023) (lf 1908841)) (node (node (lf 26939175837705) (lf 116558433779736) (lf 26939175837705) (lf 26939175837705)) (lf 10920940892388331913224) (lf 7047012361) (lf 130857723297968)) (node (node (lf 30238247673863) (lf 16912449571) (lf 30238247673863) (lf 30238247673863)) (lf 11745419407) (lf 14698586323) (lf 3187075)) (node (node (lf 120407194837147) (lf 14362173526) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552530086) (lf 16980385997) (lf 3375413))) (node (node (node (lf 22541666164743) (lf 3391859) (lf 22541666164743) (lf 22541666164743)) (lf 29139809902597) (lf 516145) (lf 136904835915945)) (node (node (lf 14161191059) (lf 13087506460) (lf 14161191059) (lf 14161191059)) (lf 385069) (lf 1679555) (lf 1859763)) (node (node (lf 118207768879239) (lf 13087703092) (lf 118207768879239) (lf 118207768879239)) (lf 11879702673) (lf 1761367) (lf 3195149)) (node (node (lf 12684861589) (lf 15772467302) (lf 12684861589) (lf 12684861589)) (lf 1116994424628740264) (lf 1843297) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (lf 1318945) (lf 8389107771) (lf 128108474179749)) (node (node (lf 1155085) (lf 3178881) (lf 1155085) (lf 1155085)) (lf 1368103) (lf 55531042086981) (lf 15906676941)) (node (node (lf 46731190509573) (lf 126454441230366) (lf 46731190509573) (lf 46731190509573)) (lf 7315234853) (lf 1695823) (lf 8255135803)) (node (node (lf 1261025489527685128) (lf 14227767363) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1482805) (lf 136903762043033) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 6509830173) (lf 103915996946589) (lf 108203214782563847118569510)) (node (node (lf 43433863667727) (lf 126453501706256) (lf 43433863667727) (lf 43433863667727)) (lf 100617059360903) (lf 56630687948871) (lf 1958063)) (node (node (lf 117108525670533) (lf 14362632278) (lf 117108525670533) (lf 117108525670533)) (lf 4228259887) (lf 6510223437) (lf 16846282943)) (node (node (lf 7969822186296669536392) (lf 16913031292) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579116744491030) (lf 1794203) (lf 3522857))) (node (node (node (lf 9597689991) (lf 3506535) (lf 9597689991) (lf 9597689991)) (lf 1335331) (lf 105015911309471) (lf 8121032807)) (node (node (lf 6493974569610265067656) (lf 126454038577176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 128104447402149) (lf 1477224662940811272) (lf 129757943038128)) (node (node (lf 47832446984211) (lf 11274838056) (lf 47832446984211) (lf 47832446984211)) (lf 16040452239) (lf 14698569875) (lf 3260675)) (node (node (lf 981886983952629915) (lf 125359358771296) (lf 981886983952629915) (lf 981886983952629915)) (lf 855784546461073558) (lf 14295867549) (lf 3506485))) (node (node (node (lf 1677795333) (lf 3375481) (lf 1677795333) (lf 1677795333)) (lf 55528894275589) (lf 401441) (lf 16712016041)) (node (node (lf 14161240211) (lf 125354795368476) (lf 14161240211) (lf 14161240211)) (lf 876603) (lf 1794243) (lf 8121147479)) (node (node (lf 118209782145171) (lf 125356405981236) (lf 118209782145171) (lf 118209782145171)) (lf 11879653521) (lf 1540295950055694358) (lf 3457297)) (node (node (lf 34636696870935) (lf 16644923512) (lf 34636696870935) (lf 34636696870935)) (lf 4228358203) (lf 15101272225) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (lf 53328528793629) (lf 4094074909) (lf 1044961022799544484)) (node (node (lf 9887797121270329483268) (lf 86871082516496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540153895) (lf 125907840311429) (lf 15906480301)) (node (node (lf 86321931657363) (lf 11274616867) (lf 86321931657363) (lf 86321931657363)) (lf 11879686309) (lf 6375989319) (lf 16980598971)) (node (node (lf 119307280507029) (lf 15033172035) (lf 119307280507029) (lf 119307280507029)) (lf 1387137825643986964) (lf 136904298930329) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (lf 88521357631641) (lf 851282596235411612) (lf 128108608413863)) (node (node (lf 96217938927759) (lf 86871619387416) (lf 96217938927759) (lf 96217938927759)) (lf 8486322024707362447522) (lf 118211393151111) (lf 16040714415)) (node (node (lf 7822122132367603810436) (lf 15302156388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449468967) (lf 15101206735) (lf 1949886)) (node (node (lf 17044376608787) (lf 126458065109076) (lf 17044376608787) (lf 17044376608787)) (lf 11437512784544503480342) (lf 16980386011) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (lf 811043) (lf 12819292335) (lf 66527500738601)) (node (node (lf 7674638256168252850312) (lf 138548666662936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 128104447402121) (lf 1477237857751433224) (lf 1007715)) (node (node (lf 84022336846697872777953286) (lf 123156577386536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3288719377) (lf 22817710100) (lf 3416479)) (node (node (lf 10478020867438799962132) (lf 136354475212896) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 101717107875993) (lf 1135030266031079580) (lf 3473719))) (node (node (node (lf 2751602697) (lf 3473785) (lf 2751602697) (lf 2751602697)) (lf 99517413531813) (lf 581699) (lf 876643)) (node (node (lf 29138736029715) (lf 138548935098396) (lf 29138736029715) (lf 29138736029715)) (lf 1532077) (lf 7315529805) (lf 7986667575)) (node (node (lf 118209782145159) (lf 138550545711156) (lf 118209782145159) (lf 118209782145159)) (lf 3959857203) (lf 119311441649815) (lf 3211543)) (node (lf 52231030431759) (lf 8254873627) (lf 6913040483) (lf 3342661)))) (node (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (lf 2214846481) (lf 8389107741) (lf 57731273252903)) (node (node (lf 95118293082253) (lf 98965710602256) (lf 95118293082253) (lf 95118293082253)) (lf 88858040197222780681601030) (lf 1026932878448541828) (lf 9298226494919463764140)) (node (node (lf 117110136283283) (lf 12214255651) (lf 117110136283283) (lf 117110136283283)) (lf 12684992677) (lf 16040730831) (lf 2072701)) (node (node (lf 119309428007063) (lf 15435874371) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163571364) (lf 1117015867454570648) (lf 3227943))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (lf 123705863954585) (lf 1564735) (lf 1071984270166999206)) (node (node (lf 113811198828687) (lf 98966247473176) (lf 113811198828687) (lf 113811198828687)) (lf 22542605918217) (lf 963883583311200390) (lf 16040927441)) (node (node (lf 47830433718291) (lf 1335403) (lf 47830433718291) (lf 47830433718291)) (lf 11879702695) (lf 14027432081) (lf 1024097)) (node (node (lf 10404369013426501156891) (lf 138552693194836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015777091751) (lf 16980336797) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 1859747) (lf 4228358193) (lf 136904835916005)) (node (node (lf 1812127763) (lf 92369446043676) (lf 1812127763) (lf 1812127763)) (lf 8560081976655523119240) (lf 876623) (lf 2056419)) (node (node (lf 87421443301511) (lf 136350717116456) (lf 87421443301511) (lf 87421443301511)) (lf 3288670225) (lf 14564368595) (lf 3358983)) (node (node (lf 10537361549) (lf 15772450916) (lf 10537361549) (lf 10537361549)) (lf 136901614280873) (lf 53332690001951) (lf 3391803))) (node (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (lf 125906229469349) (lf 1728707) (lf 1925347)) (node (node (lf 46732801122323) (lf 98966650126366) (lf 46732801122323) (lf 46732801122323)) (lf 1053944579064430754) (lf 14027432133) (lf 16712007896)) (node (node (lf 7896026205551422750854) (lf 117659958689846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 92484965266054652776169490) (lf 972895731106496662) (lf 3490073)) (node (lf 105014166282391) (lf 16845873339) (lf 1876069) (lf 3424585))))) (node (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (lf 855771900802187406) (lf 9224227824150620029082) (lf 128108474425541)) (node (node (lf 684626317392527492) (lf 3441021) (lf 684626317392527492) (lf 684626317392527492)) (lf 6641602578041397330052) (lf 6778691653) (lf 13429720636300764741676)) (node (node (lf 46730922074117) (lf 117658348077086) (lf 46730922074117) (lf 46730922074117)) (lf 7315267629) (lf 13758931085) (lf 2056315)) (node (node (lf 10330320810210796666888) (lf 15772074038) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388627) (lf 119311441764505) (lf 3440925))) (node (node (node (lf 78582687194285503361908741) (lf 3490135) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 53328528777241) (lf 103916399665309) (lf 108203214782563847118798886)) (node (node (lf 17043571204103) (lf 117657408552976) (lf 17043571204103) (lf 17043571204103)) (lf 100616656707719) (lf 6912925767) (lf 16040911055)) (node (node (lf 117108257235077) (lf 14227767331) (lf 117108257235077) (lf 117108257235077)) (lf 8707709976289488437388) (lf 1071971074416623758) (lf 16980598973)) (node (node (lf 6789122479188201341064) (lf 16643981379) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 8255135771) (lf 3424553))) (node (node (node (lf 4764917767) (lf 3359079) (lf 4764917767) (lf 4764917767)) (lf 123705863905425) (lf 4228243487) (lf 66527500755045)) (node (node (lf 82208726765350394861289480) (lf 117657945423896) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 97318121824421) (lf 7046995977) (lf 1071986469257216176)) (node (node (lf 47830433718279) (lf 16912769148) (lf 47830433718279) (lf 47830433718279)) (lf 16040452263) (lf 14295916691) (lf 3195139)) (node (node (lf 120409073885339) (lf 15772336214) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530070) (lf 15101173917) (lf 3391797))) (node (node (node (lf 1677795335) (lf 3506547) (lf 1677795335) (lf 1677795335)) (lf 55528894308389) (lf 516129) (lf 16712016101)) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (lf 483373) (lf 1695939) (lf 1728691)) (node (node (lf 118209782161559) (lf 116560312827956) (lf 118209782161559) (lf 118209782161559)) (lf 97318390276241) (lf 52232641372183) (lf 3244301)) (node (node (lf 6936696433977169445004) (lf 136354877866086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1116994424628641944) (lf 6510338129) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (lf 18144022470681) (lf 68723570860085) (lf 130307497435301)) (node (node (lf 15944059559941) (lf 3342721) (lf 15944059559941) (lf 15944059559941)) (lf 30239724216359) (lf 55531042021381) (lf 15906676909)) (node (node (lf 46732801187861) (lf 10604077086) (lf 46732801187861) (lf 46732801187861)) (lf 7315365933) (lf 5436465223) (lf 13946297033705294348346)) (node (node (lf 1261025489527668744) (lf 14228676692) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 29140480991253) (lf 136904298930389) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (lf 2214797329) (lf 139100905971885) (lf 108203214782563297027211302)) (node (node (lf 9961593105864873598982) (lf 136349106503696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 127005875364007) (lf 56630687883271) (lf 16040714415)) (node (node (lf 117110136348821) (lf 15033172003) (lf 117110136348821) (lf 117110136348821)) (lf 7449485359) (lf 5436448785) (lf 2048238)) (node (node (lf 7969822190145161576584) (lf 117661971955796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437512784544503578662) (lf 14698569883) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3539303) (lf 10134560903) (lf 10134560903)) (lf 303139) (lf 12819325111) (lf 66527500754985)) (node (node (lf 7674566190327676371080) (lf 10201423896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101716705222823) (lf 12101532530699875680264) (lf 1007735)) (node (node (lf 47830836371463) (lf 13087604776) (lf 47830836371463) (lf 47830836371463)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 3293443)) (node (node (lf 981886983818403986) (lf 126458870415456) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974313) (lf 16980287645) (lf 3522869))) (node (node (node (lf 2751537157) (lf 3408249) (lf 2751537157) (lf 2751537157)) (lf 88253503491431971867082756) (lf 1441185969645944864) (lf 1117020816129425576)) (node (node (lf 7748434236364146507923) (lf 126454307012636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 8121147447)) (node (node (lf 100615985488007) (lf 126455917625396) (lf 100615985488007) (lf 100615985488007)) (lf 797232803100295312) (lf 1540295949585793046) (lf 3522833)) (node (node (lf 52228882915351) (lf 16912449643) (lf 52228882915351) (lf 52228882915351)) (lf 4094124083) (lf 15101206689) (lf 3506497)))) (node (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (lf 18144022437905) (lf 8389107765) (lf 1062975421309026468)) (node (node (lf 9887797121271134814221) (lf 9663963152) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 56627600613383) (lf 125908377182341) (lf 139104127590605)) (node (node (lf 99516071190675) (lf 11275624488) (lf 99516071190675) (lf 99516071190675)) (lf 12685025453) (lf 7449731143) (lf 2056411)) (node (node (lf 88520954929289) (lf 15033983072) (lf 88520954929289) (lf 88520954929289)) (lf 11363464594523139899412) (lf 1117015867454570708) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (lf 88521357631633) (lf 1135011022429913244) (lf 127008828350631)) (node (node (lf 113810124972175) (lf 10200834072) (lf 113810124972175) (lf 113810124972175)) (lf 8486285992611741450374) (lf 127007486173319) (lf 16040960233)) (node (node (lf 1237015) (lf 15435874339) (lf 1237015) (lf 1237015)) (lf 4228243471) (lf 123709085573265) (lf 16779165886)) (node (node (lf 32437673631771) (lf 14227955796) (lf 32437673631771) (lf 32437673631771)) (lf 93696104730988573316399126) (lf 15101288605) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (lf 1351843) (lf 12819292319) (lf 7047258153)) (node (node (lf 7674638256168252833928) (lf 86871887822876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128105521160329) (lf 647245) (lf 1007667)) (node (node (lf 87421443301523) (lf 125355600674856) (lf 87421443301523) (lf 87421443301523)) (lf 3288703017) (lf 186922681532436) (lf 3514795)) (node (node (lf 10478020867438799962124) (lf 138553498501216) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 136901614297257) (lf 1135026967093543068) (lf 3506487))) (node (node (node (lf 2751668233) (lf 3506553) (lf 2751668233) (lf 2751668233)) (lf 95119098552453) (lf 811075) (lf 1007723)) (node (node (lf 46730922074131) (lf 10603487262) (lf 46730922074131) (lf 46730922074131)) (lf 1925293) (lf 7315497029) (lf 2039929)) (node (node (lf 6715326495144419672198) (lf 12214362166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187603) (lf 118211661586583) (lf 3375385)) (node (lf 86441664369572614550798358) (lf 94905178124558541550665754) (lf 106993846205060452603936802) (lf 3342663)))) (node (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (lf 53328528793617) (lf 33538661785629) (lf 61029808365607)) (node (node (lf 112710479126669) (lf 100065222246416) (lf 112710479126669) (lf 112710479126669)) (lf 88859811120685952352403462) (lf 1026937276495052932) (lf 1957999)) (node (node (lf 86321931657349) (lf 12215148598) (lf 86321931657349) (lf 86321931657349)) (lf 11611185293) (lf 14027448463) (lf 8389615725)) (node (node (lf 101715631349909) (lf 15436636262) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163571348) (lf 1117015867454554264) (lf 3309863))) (node (node (node (lf 1543577607) (lf 3391845) (lf 1543577607) (lf 1543577607)) (lf 123705863954577) (lf 4228341815) (lf 1044962122311188646)) (node (node (lf 783713206245908614) (lf 100065759117336) (lf 783713206245908614) (lf 783713206245908614)) (lf 10920940892388331929636) (lf 1035941177349128326) (lf 16040927409)) (node (node (lf 17044108140551) (lf 1925283) (lf 17044108140551) (lf 17044108140551)) (lf 12819243183) (lf 15101206673) (lf 991329)) (node (node (lf 10404369013426501148690) (lf 123159664394326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015777091735) (lf 15101239501) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1351717) (lf 4228358177) (lf 128108608659625)) (node (node (lf 10109040946669330530323) (lf 98966515908636) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 8560118005452542083208) (lf 876635) (lf 2056403)) (node (node (lf 100615985504407) (lf 138549740404776) (lf 100615985504407) (lf 100615985504407)) (lf 11215841098488869093392) (lf 14564368581) (lf 3383707)) (node (node (lf 12684861595) (lf 136354743648356) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 52232909938719) (lf 3522875))) (node (node (node (lf 84122371432581) (lf 3342715) (lf 84122371432581) (lf 84122371432581)) (lf 125905424130181) (lf 1859779) (lf 2056427)) (node (node (lf 15944596496389) (lf 100066161770526) (lf 15944596496389) (lf 15944596496389)) (lf 1417261) (lf 1712333) (lf 16712007864)) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (lf 12282405043) (lf 118761685827734) (lf 3522841)) (node (lf 105014032031895) (lf 12819325107) (lf 13134568226422340206660) (lf 3457353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15a2387c6770e1d 0x176c2b449f5894e 0x10b41d249f7895a 0xf1a4fcc12b0502) (w 0x9ec1d249fb86fe 0xc7c0f349fd8256 0x221441f49ff863a 0x1d7c410856a907f)) (q (w 0x280e0c68a018eee 0x4241c94a058bba 0x222c4104a0786e6 0x1f42505c7f91413) (w 0x283e3bb8a0d9116 0x28461b981890762 0x22144414a138212 0x28561a680c09107))) (q (q (w 0x62250bc6e50c79 0x1b7c3974a198292 0x287650487769437 0x1cc0c68a1f8ada) (w 0x288e369856c9443 0x28960a883730761 0x79a513c1610af5 0x5a514c1c10236)) (q (w 0x15ba515c15702ba 0x28be37a8a2d82a2 0xae2518c1010725 0x6ba519c343077a) (w 0x17d43124a35847a 0x1e164428784946f 0x28e6410888b1029 0x28ee3e488730f0d)))) (q (q (q (w 0x155a51ec8850fd1 0x218c36d4a3f9472 0xf7c4ae48638ebe 0x116417e4a4187b6) (w 0x1f2643987c89487 0x291642588611049 0xf2a523ca0d0f89 0x115c1e34a4988ae)) (q (w 0x293644288169497 0xe5a527c68b0c21 0x1f1a51dc1d91476 0x6fa51ec46f147a) (w 0x20620dfc5a707ea 0x169e3c383f590e6 0x29044a483e112e5 0x2946388872a9483))) (q (q (w 0x1f9a0aac77502a9 0x1f241cc4775941a 0xbf23e4c46f0fd6 0x4a44734a5384ea) (w 0xccc1d74a5591be 0x1f441d74333866e 0x295e1b98394866f 0x29664b981291375)) (q (w 0x25d23abc7570f11 0xb8a3c4c9bd0252 0x20b44054a5b84fa 0x297617784e10f6a) (w 0x297e33d86ad05f9 0xe7a530c2a70791 0x5a531c11d0706 0x9d41d24a65823a))))) (q (q (q (q (w 0x1a2c35686c494cf 0xbbc3a987b694d3 0x29ae15383ca8f6f 0x23ea536c6d90c05) (w 0x48c4b34a6f82a2 0x2582091ca550242 0x252a52ac94907aa 0x295652a83db07a2)) (q (w 0x1f1a538c31505f9 0x26a400b4a73910a 0xf544c249a99286 0xf844c44a7592b6) (w 0x20d43e64a7787aa 0xe5453dc81d14f3 0xdcc53fc55714fb 0x2104430881a9503))) (q (q (w 0x180c542c5571507 0x2a26218839e950f 0x2072545c44f05f9 0xf7437f4a8d906a) (w 0x90c11a8908951f 0x95c12c82de9523 0x21c643988709527 0x2a562ab8a4d10dd)) (q (w 0x20f454bc88b108d 0x2a6e37383c89533 0x17c23dac7b505dd 0x7141014a9d847a) (w 0x2a861b482e2953f 0x1a4c551c3690d99 0x23e44818016954b 0x5840b2815b1207)))) (q (q (q (w 0x264c5158906954f 0x247a515caa7125a 0x2a9e12c825b0792 0x2992544c37f1511) (w 0x1cf44e54a658262 0x23141ef89669553 0x22f41e988be9557 0xf641ef8960955b)) (q (w 0x1cf44de4aad955a 0x1f1c44287a4955f 0x2ace08f81b09563 0x2ad63d388730fd5) (w 0x22d238dc71b0dd1 0x97c15f4ab78442 0x1ff643987fc9573 0x235455dc7110e5d))) (q (q (w 0x1d44484abd8e7a 0x1ecc4358748957f 0x10bc17e4ac18006 0x1e9e43987a69587) (w 0xe82561c4291585 0xdcc1c84a5394a6 0x2b1e1bf83a0958b 0x1fea55ec6391579)) (q (w 0x184a564c817110a 0x1c5437446978d2e 0xdcc1d743898712 0x2b3604f80ce9597) (w 0x2b3e215843305f9 0x1d42568c2670c05 0xe0c07747518ea6 0x1d8c43d88048ea7)))))) (q (q (q (q (q (w 0x205c2a9476389c2 0xc7417e4ad38eaa 0x27ec1d0839f089a 0xe143744ad586fe) (w 0x2b6641a882695af 0x99c15f4adb8fae 0x2b7e1c282fc95bb 0x22fc45e8aad13f5)) (q (w 0x2b8e38986e895c3 0x180a572c10f0aa9 0x2352573c2670cae 0x105c5034ae98e7a) (w 0x2bb637a856895d7 0x1b1428d869509dd 0x1b0a577c47b0d96 0x1bf2578c6cb0636))) (q (q (w 0x2b6c2b54af38b0a 0x289637a8a2495eb 0x2bde3618af10d39 0x2be619e82cf0565) (w 0xeca57dc71905f9 0x50c5024afd95b6 0x228411b88e2940b 0x200641a880095ff)) (q (w 0xb0c2698b018f56 0x1dfe3ad877e9607 0x121c2a94b05831e 0x2c2608188de960f) (w 0xa1fac3f5110d 0xcda3a4c74b0e92 0x14a436143378ebe 0x1b2c280869c8e97)))) (q (q (q (w 0x8c40c745018d8a 0x1342585c077110f 0x70c1024b0d8cae 0x2c462a4871a961f) (w 0x25b2586c0771619 0x121c4c04b13890e 0x2c5e1bf839c962b 0xb0c3d6c75b0f59)) (q (w 0x1f663ad87d89633 0xe7c4fe8383002d 0x2c7615282fc9637 0x1f3a58fc10914ad) (w 0x2b04177475b8eb6 0x2b06081818e8f9f 0x2b1a590c283162d 0x1ecc1774b2387a6))) (q (q (w 0x2c9603b84d08f67 0xbf2404c80909c1 0x2c6c593c42d084e 0xff45294b1b87ba) (w 0x2aea529c67f0dc2 0x1c5c3974b298c72 0xb3c2808aef1657 0x1cd41a183bd0566)) (q (w 0x96459489f10dfe 0x2cb631c863500ba 0x13bc17e869b0c25 0xacc38b87190592) (w 0x1cd41a183bd0e5e 0x17412c847b0dfe 0x18dc31c863513e2 0x22143bc42c98966))))) (q (q (q (q (w 0x1a6e0c786378f8e 0x18e45968abb0591 0x1f1e41f87fa8593 0x132a164c73d0591) (w 0x20fc3d24b2d9002 0x2cc601a839e965f 0xe7a599c02d0115 0x4241ca4b35863a)) (q (w 0x1ffe43087fe966f 0x4245844b398ef6 0x2cee075838a9613 0x2c5a59ecac90aad) (w 0x1cc44d4b3f87a6 0xf4c4fd4b4180ee 0x2d1634c86129687 0xa5a3ca4d0ef1))) (q (q (w 0x15523a1c7450e86 0x6323a2c755102e 0xf4c37f47558462 0x2d2e50487c49693) (w 0x1dec3d4c8610f51 0x2d3e2cc86fc969b 0xb242a886350bca 0x2d4650e856e8593)) (q (w 0x2d4e37a81491432 0xdcc5aacafd0add 0x2cda5abc6f50292 0x19fc57d4b598eb6) (w 0x15545a3818895f7 0x2d765a3855496b7 0x2cde1278253166d 0x2c6e12c8b1b0565)))) (q (q (q (w 0x6325afc4810aa5 0x86c5024b61828a 0x1bd422283b4940b 0x2d96388873096c7) (w 0xeb257cc25915f1 0x10f41d6c3b50da6 0x2d9e0a188fe876b 0x63a5b4c6370729)) (q (w 0x146c25e4b6b80da 0xeca5b6c47b0d96 0x2c6c2ea4b6f86e6 0x12f427184e909d6) (w 0xa941ee87030b0a 0x17453286350552 0x257a381c47b04b2 0x125c30a4a658e7a))) (q (q (w 0x2dc639e898a9637 0x2db25b9c63515e5 0xcf402e86390c6a 0x2d241594b6d96e6) (w 0x9642f2870316da 0x1c0e594863500ba 0x2db619283fd0871 0x2ca41648703155d)) (q (w 0x2dce082818e8e07 0x2dd613386570581 0x1d7e3af87d10765 0xb2659482c9155d) (w 0xe4a5bbc09d01a5 0x63253cc77d14f2 0xdac0694b399672 0x2dee03b8b7496f3))))))) (q (q (q (q (q (q (w 0x2df62a383870dd1 0x262a5bfc4510e6d 0x2e064e5828d16ae 0x2e045c1c3bd0e69) (w 0x12cc39e86ff12ea 0x2af431c86350942 0x12f2381c7031652 0xb24381847b15e6)) (q (w 0x1b2a164c63500ba 0xf6425e8af90a36 0x11ec37e86ff0b1a 0xb2431c863500ba) (w 0x1c0e44587f88593 0x2af641a88430c09 0x1f44594c88b0f45 0x2e061ae88b08fa3))) (q (q (w 0x2b2a5aac6f516a9 0x150c2bd4b85888a 0x2e261a280cc970f 0x15ba5c5c71916fd) (w 0xede37a83b715b6 0x10ea5c6c31d0871 0x1bf221bc43705ea 0xd0c39a443b8b26)) (q (w 0x17412c82b3171f 0x1c5c5778afa9723 0xe4a5c9c2590cfe 0x2e4c3974b95948e) (w 0x2e44152805d15f2 0x1bf257cc6350c72 0x2e0c57c4b918b12 0x18d631a86ff0c72)))) (q (q (q (w 0x2be630a85050c25 0x121c1618b0109a1 0x8945a94b0180ee 0x150c2b14b838206) (w 0x2e5e445883c9727 0xb0a5ccc3450185 0x3c0bc4b9b80ee 0x40c4704b9d8026)) (q (w 0x2e860818554973f 0x1c025d1c58f0e01 0x1b9430b4ba58b12 0x2ea605a80d4974f) (w 0x2eae0db81b914b9 0x1bfa5d6cb47030d 0x140bc4baf8cc2 0x2b2426a4bb1800e))) (q (q (w 0xdfc5988b3e9593 0x2ece2a485789663 0x26a25dac4870aad 0x28e42aa4bb782da) (w 0x61a5ddc56d1773 0x29142b7418796ba 0xe04144839c977b 0x22144244bbf85ea)) (q (w 0x16c02e83c89783 0x2f163e384d09787 0x18f25e3ca0b09a1 0x16b40e74bc98bf2) (w 0x2f3602881ae9797 0x129c2aa8a390add 0xb41d04bcf8de2 0x18aa5e8c1250362))))) (q (q (q (q (w 0x209c36c8835109a 0xede378856f076e 0x15641fac3f50e45 0x2f4e41a8842904f) (w 0x7525eaca830bfd 0x1a043954bd78372 0x212e430884a97b3 0x17c25e0cbc1102d)) (q (w 0x2ca44234bdb8a6a 0xcf40b182b69653 0x2f761e283c704b2 0x1f3a5efc0a91755) (w 0x6dc0da80a70152 0x2a610881f703f2 0x154a5f0c8150aa5 0x12843214be39472))) (q (q (w 0x207655e881c97cb 0xf2255eca7b0ab1 0x21025f3c28d026e 0xac0d5484190c2) (w 0x19843824be9835e 0xe7c1fc8b8c97d7 0x2d41a74b8d8742 0x2fb615783c4869f)) (q (w 0x101a5f7ca0910d9 0x160c5c34bf18386 0x2fd6240860297e7 0x6ba5fbc68b0e55) (w 0x2e5c4104bf98b16 0x129c243856f0c06 0xcfc53848218bea 0x2e5e078855494e3)))) (q (q (q (w 0xe725fdc1290ac5 0x1b941d04bfd8dca 0x2fee2a18bfa97ff 0x185a3a8c7510005) (w 0xac41e4431b8636 0x300e25383b69803 0xada602c0b50411 0x1cc41e286ad0d4a)) (q (w 0x15a40f781d4980f 0x221443988230f0e 0x2a2a3c3c8171032 0xbe421c481788aa) (w 0x21ce14283a09033 0x15b2545c69f0e61 0xf12604c48717c6 0x11543988c0b868e))) (q (q (w 0xd0c1e44c0d8e22 0xbf2607c37f13f6 0x30462178429181a 0x304e38a8c0f05f9) (w 0xe8260ac5f50c4d 0x140be4b35966a 0xff4374417d800e 0x1fc63f987f0982f)) (q (w 0x18aa60cc81713f5 0x1bc42538c1b8bea 0x30461bf8c10983b 0x156a5e9cbd30ef9) (w 0x1540664bad975a 0x1c0c2684c1f80a2 0x1409a4703908e 0x1641e24847801a)))))) (q (q (q (q (q (w 0x308e2ca87009843 0x158a612c5f90c75 0x1fcc3c74c27805e 0x207640e85528f1f) (w 0x30a64c5841d11c1 0x1cd439986ad15f5 0x27a420e88ee9857 0x30be21e8732985b)) (q (w 0x30c636b87070762 0x30ce1bf815f1495 0x2e2c521ca431855 0x1b7430b4c358d4a) (w 0xbf42288732986f 0x5444c14c3995f6 0x121c4f04c3b921a 0xc418f8288987b))) (q (q (w 0x28562928a148063 0xc25ccc0551731 0x96415a403184ae 0xe2e12d838a856b) (w 0x12fa25dc47b0975 0x11fc2fd44bf88f6 0x12f623d84bc8bf7 0x153a24cc4790931)) (q (w 0x11e424d454f88fa 0x127623c849c8937 0xaca24fc479093d 0x96415c42b384b2) (w 0xade12c82b68573 0x1a72260c47b0981 0x95c14446798cf2 0xa1e12b82868513)))) (q (q (q (w 0x28ca145c2570515 0x100c59d469d84b2 0x1c963928b6c9467 0x2fea59dc3d11865) (w 0x95c5384b6d8b0e 0x1a26338868894e3 0xa72343c6710d0d 0x94414f429d84a2)) (q (w 0xdf6129837c853f 0x12c2248c4730921 0x93c13744b188ea 0x1a8e33986a284df) (w 0x17da350c6730d41 0x93c13845f78cea 0x9ce127827284e3 0x3072598c3d31661))) (q (q (w 0x1bc44fa4bfb8c92 0x27de37889f6983b 0x2bba5b1c15116c5 0xbec5df42f785ee) (w 0x2c0632b8b0095df 0x2b525dfc6cf1861 0x1bc44104ad5981e 0x1d3e3a780029043)) (q (w 0xa3a3c7470005 0x1d6401340038e9a 0x1d363ae804a804f 0x37a025c7610095) (w 0x1ebc17740df8ee2 0xbbe3d882ee8eb3 0xcea189c7b90625 0x1f0c1be433b8f76))))) (q (q (q (q (w 0x1d763ed83f686fb 0xfda3b0c7dd07ed 0x201427043f78fbe 0x1ebe40384e08ee3) (w 0x13823d8c80b09c1 0x203c27d44e1901a 0x1ee641d85f689f7 0x1b6a2fbc8390bed)) (q (w 0x21a436d47bb90ca 0x1b6e43386da8f87 0x1d32387c87f0e1d 0x222c06f474d9116) (w 0x1d76445875c81bf 0x1d82189c8850625 0x221427d4761910a 0x1eee44287ba89f7))) (q (q (w 0x12a3b6c8610ed9 0x20d43be404b90c2 0x1e3641a878c8efb 0x1dba3c5c7f30f15) (w 0x1fcc013476f8fe6 0xcee3f9833a804f 0x1d621fbc7f307ed 0x21ec3b8475990f6)) (q (w 0x1d9643e87648ee3 0x1d1a3c9c87d0f25 0x21f4177474790fa 0x1ebe43e87ae85df) (w 0x1e723cac86b0f29 0x216c001479d90d6 0x1e0e41687828007 0x1ec23a7c82d0e9d)))) (q (q (q (w 0x1f943cc47b1905a 0x1e863f287a08f33 0x5a273c4e7002d 0x11e400b447d88fa) (w 0x1f6e490801688f3 0x5a3eec9a5002d 0x11ec00b447188e2 0x11fe23f801688f7)) (q (w 0x5a272c4e5002d 0x253c00b44ed89da 0x1f964cd80168fbf 0x5a3f9c98f002d) (w 0x264c00b4805935a 0x202e4bc8016900f 0x5a406c99f002d 0x265c00b480f9186))) (q (q (w 0x20d64b28016905b 0x5a41cc8a3002d 0x54277401791ca 0x20ee49284ee802b) (w 0x13ba005c00b09dd 0x24fc41d40118022 0x17ee12e85fa89df 0x1f6a41dc25b1465)) (q (w 0x24f43ee47db849a 0x11c649184708fbb 0x1ee223fc25d08fd 0x9542fb47b984aa) (w 0x1f7e48b87de8bef 0x1fca3f2c9350fc9 0x251c40247f39252 0x201e4968806900b)))))))) (q (q (q (q (q (q (q (w 0x2032405c91f1015 0x22e4407480d9272 0x20b6498882c901f 0x20e241ac91b1069) (w 0x236c00b48399132 0x20863248820802f 0x1114512877508dd 0x99c53683908eeb)) (q (w 0x105420b88f490b7 0xddc1ba87ce90c3 0x2cd4016828890cb 0x20fc42d48678742) (w 0x544d4485b94e6 0x21a64f6800b0022 0x26a2435c83f0c01 0xec243dc16302b2))) (q (q (w 0x18fa43ec44502a2 0x1f641d8487f8552 0xe043478438910b 0x2ffc1d283a10c26) (w 0x2f3a445c66904fa 0x43c2118ae50f0e 0x14ec3614787894e 0x10e41cf48998d1a)) (q (w 0x228e3708719166a 0x9f4461c3830741 0x248640b83c691cb 0x1be2492c4810ac5) (w 0x297249fc10f152a 0x180c338830709ee 0x129c4b7494f8c02 0x25e635286c492cb)))) (q (q (q (w 0xd2c22d498f8cc6 0x264e3888abb0e66 0x1214049852f09f5 0x177c3d840938d06) (w 0x9ec1d044fb8bc2 0x15b24cdc37f132f 0x107446f499f8dda 0x194c4f049a5882e)) (q (w 0xf142278a70935b 0x198c50b82e105be 0x1e1a519c2a90d4a 0x198c50b47878de2) (w 0x2f7c0fc4a6d8d4a 0x2ae0fc80ab03ee 0x28923bac4150ee9 0x2a562228373172a))) (q (q (w 0x2f7e35282a90c79 0xf22618c6690bf2 0xd41ce4c33983e 0x2bbe5778381006b) (w 0x156a61fc1030ab5 0x310e0c78c41968e 0x29342ab4c458206 0x31262c28700988f)) (q (w 0x312e14882970f9d 0xe7a626c7110e65 0x1d22577c38115de 0x46c3f94c4f8276) (w 0x37606e81ba98a3 0x3052629c0ff031d 0xe045f84c55852a 0x6341d582c297e3))))) (q (q (q (q (w 0x31661bc87ce98af 0x316e128824f057d 0xe0c2a5816b01dd 0x315a62ec11b0382) (w 0x1d4262bc7ad0efe 0x63408380f7028a 0xdec1d84c5f831e 0x622631c13b18c3)) (q (w 0x2d6a632c0f70272 0x5040c64c678282 0x31ae14a862a98d3 0x1352079c0f30e9d) (w 0xeca636c077090e 0x18044994c6f8526 0x313e0a28c4e98e3 0x7da639c0770319))) (q (q (w 0x5c44d44c758f1e 0x5d45db4c7782d6 0x31e62398552976f 0xe941d1837f07cd) (w 0x1dc4428868898f7 0xc1c3444c7d8ce2 0xd3e229834e98ff 0x260c640c6a51575)) (q (w 0x321622b8c4c9907 0x321e23a84731619 0x18aa644c6750c01 0x93c1604c8b8db2) (w 0x12345694c8d84a2 0x320e641898a991f 0x3052648c0470c55 0x63a197c32f0656)))) (q (q (q (w 0x1892649c06b020e 0x1146484c958a32 0x325e3bf88789923 0x1cca64cc6f9031a) (w 0x13d463f4c9b88ae 0x327e21e83ae993b 0x17fa650c6a50d95 0x1dc1604ca38bea)) (q (w 0x31fc3db8856994b 0x115c4894ca78ce2 0x306e3758c1a9953 0x3222655c07709a5) (w 0x14ac2694c898ce2 0x32be01c8478995b 0x2d82658c077031d 0x443f24b6180ca))) (q (q (w 0x1cda659c00b002a 0x1ac1624cb58d4a 0x1ea41614cb784d2 0x2d341624cb98ef6) (w 0x200443b4cbb831e 0x32fe3528640997b 0x31a657c257195d 0x19d42ff40af815e)) (q (w 0x1aac55d40c78ce2 0x330e3498a509983 0x2bbc17e4cc5885e 0x80c0ee80d2998f) (w 0x5c405880110a72 0x2dc29c80d283bb 0x332e352863c9993 0x33361a983570f69)))))) (q (q (q (q (q (w 0x333e35482af0c79 0x540058011100d 0x205c3994cd1938e 0x250c669c711198a) (w 0x335e4f98cd593da 0x2aea663cac3198d 0x33146638cd98d5a 0xf9c4f989ed1286)) (q (w 0x16f443449ed99ae 0x1cf44f64cc78ba2 0x27b639f82bb02fe 0xb0a66bc6f318a9) (w 0x2cbc1604cdb9652 0x17d414a860319bb 0x338614a82c099bf 0x192c62a85170c55))) (q (q (w 0x145e14a86f30bea 0x15fa62ac3070c01 0x30aa671c1370942 0x3396593842d08aa) (w 0x1272673c1731495 0x33ae2b18ce98a06 0x1caa676c007023a 0xd2c61c4cef8e2a)) (q (w 0x3314678cc4d1576 0x33d65078c6299e7 0x1ba2673c37f19cd 0x334c5574cf78e22) (w 0x2f4e5e9818e99f3 0xe7c12f80f10c06 0x27a467285f5162e 0xdfc47a894713e2)))) (q (q (q (w 0x294421888da93e3 0x2aec33d86b719a6 0x26e467c49f193e2 0x33961e98c491252) (w 0xf4c58b8b310511 0x311439e89f099f3 0x1ea423282c293e3 0x19844f84cfb8ef6)) (q (w 0x195c67284871692 0x1cf44f049f187a6 0x277449a8cd319cb 0x1a4c39549f193e2) (w 0x5da67ec2fd1586 0x33fe2bd857900b6 0x34062a1858519da 0x2c008801508f9))) (q (q (w 0x1aac2de85d10dd2 0x1c4455d85fb0702 0x320c4c5861b1326 0x238448f89870e7a) (w 0x2c544f689f1188a 0x27c40bf8d0112f6 0x1342641c9ed00ee 0x4c43ff85630902)) (q (w 0x12840c6847b0ef6 0x15ec2bc813702e2 0x340e2a1858519da 0x247c4c38cf316e1) (w 0x27b403b89f11906 0x27c6005849c930f 0x340a641c5630a06 0x10f41d682951272))))) (q (q (q (q (w 0x198425f86ab0e6a 0x5c42bc8af30c8a 0x28340bf83a71a02 0x15ec09b818d0eee) (w 0x18f2680c5430b0a 0x1a943978d038dba 0xa544da8d058cc2 0x1ddc50683ad051a)) (q (w 0x341e2228141031a 0x342639786dd0c75 0x198468286a50592 0x342e3ec884e9a0b) (w 0xdc460a8d0d875e 0x1bcc39786e90d3e 0x344622c8c2a9a1f 0x2aba689c42d164e))) (q (q (w 0x24144dc892919e6 0x283c1d64d079a0e 0x33d40c64a0f831a 0x341a67acc4f0e92) (w 0x261c03b89ed1a02 0x341e56987789a03 0x14ac6364d15890e 0x315c66f88030962)) (q (w 0x1ecc23282631602 0x324c62f8c4f0fee 0x195c68a818d16c2 0x2c06221843f090e) (w 0x31c422846518ad 0x337c682893698af 0x1a7c3144c93849e 0x341439a8a97133a)))) (q (q (q (w 0x11d423b8c870ff2 0x10f462b8c931602 0x2432314c4870cae 0x27a44f2893919e6) (w 0x17fc64e8c6c93cb 0x1f4c3ea883f0ffe 0x214c3d98379075e 0x1bcc66f826919ea)) (q (w 0x51424386570bea 0x34144f24b01941e 0xcde19b87a293cb 0x2c043d982c306f2) (w 0x337c1348cf504c6 0x283c0a284870cae 0x2ad42374b018de6 0x109462bc2c3156b))) (q (q (w 0x1f8458082e906a6 0x337c134826319ea 0x51424386570de6 0xe3439e89e5141e) (w 0x283c0a08487188a 0x293463c42e98c52 0x109664383538ff6 0x1fdc25886f31829)) (q (w 0x2a5c4008c5f09a2 0x211441e88430efe 0xba426e8673018e 0x283c0a284870cae) (w 0x180a174c4250c52 0x93c12a8c8d165e 0x504683818c884b 0xba414a873d13ca))))))) (q (q (q (q (q (q (w 0xba632b8487084a 0x242c258c141141d 0x27846268cf3087a 0x13764ee89350e7a) (w 0x137414a8d0513b1 0x1dc68089ed05d2 0x111425842e9930e 0xa5466d862a8963)) (q (w 0x137632585f50de6 0x6320c2c77d0309 0x1f861618629969a 0x1cba3fbc5210e6d) (w 0x95c1ce467f8cfe 0x19ec33f498784b6 0x19fe37083a08cf7 0x160209ac1e10269))) (q (q (w 0x2c0609b89e58942 0x2cbe0978131002d 0x31aa174c23105d1 0xc40f34c158de6) (w 0xd940694c5f8746 0x327608e847a9927 0x1ba2597c11d165d 0x19f42fd4cdb8bf6)) (q (w 0x19f608e85628bf7 0x294201ac035073d 0x4dc1d64cf58a12 0x2f662048bd89a03) (w 0xbf268bc54b08f9 0xdac1b28afb16fe 0x2bde3558af696ff 0x2aa2687cc2f1a1d)))) (q (q (q (w 0x15746874d1985d2 0x17ec14a8d190e22 0x2d244be8d051386 0x16644f689c10cae) (w 0x1bf4174817f0bca 0x1e2c0ea455d93da 0x1ab422c87309a1f 0xf4c6088cf89a37)) (q (w 0x294435b873099f3 0x346c67e8ac308a2 0x25f414a84b1120e 0x34643888cc519f2) (w 0x271c15d86611386 0x157403b8231125a 0x2fb22aec9ed05d2 0x2c9c1cf49c788a6))) (q (q (w 0xc8459f49ed825e 0x1c446088cf90e56 0x2dfc3654cf987a6 0x34666608cd096ff) (w 0x30e268ec43d1899 0x5044834d1f9a36 0x32562528c949a43 0x348e24286830bfd)) (q (w 0xec2692cc791319 0x1892693c141088a 0x2a342a94d298d46 0xae416e4d2b9086) (w 0x34be34e82dc9a5b 0x1bcc2218299075d 0x34ce14d83b29a63 0xe8269ac4a10995))))) (q (q (q (q (w 0xa40694d3784be 0xa841e2402981aa 0x34e6186826e81a7 0xeb25efc66317bd) (w 0x156a69dc141088a 0x18f269ec48f020e 0x12fa31ac63b0c6a 0x35063198d3f8a42)) (q (w 0x1c026a1c0e703a1 0xd240604d458b1a 0x257a060c2050406 0x19e43644d478e76) (w 0x352e2a786e89a93 0x17fa413c6d5104d 0x35364138a85950a 0x13426a7cd410e5d))) (q (q (w 0x162c5134d51890e 0x355634686cc9aa7 0xada6abc1670af5 0x18e602e83470c72) (w 0x2526acc07f0361 0x152c2bd47638ec6 0x357632689589ab7 0x18526afc73f12a9)) (q (w 0x285439b4d6197fe 0xe8459a82889ac7 0x359e04e80d69acb 0x358a6b4ca970c59) (w 0xa0c3094d638dc2 0x121c40e4d6b8d1e 0x18ec164863c903b 0x35b62fc86128593)))) (q (q (q (w 0x18426b7c6670dfd 0x3326b8c65d0bf2 0x302a6b9c0b5067a 0x1bc42b64c0b8696) (w 0x35de1468bfa9aeb 0x30845a14d79878a 0x121c61f4c2186fe 0x35f602c82b69af7)) (q (w 0xb2632e85f90591 0x18926bfc30d18f9 0x360e2b58d81948a 0x2bea6c2ca450c55) (w 0x205c39a87331816 0x36262438a869b0f 0x15ba6c5c5f50c92 0xd0439a4d8d9412))) (q (q (w 0x364619e82b69b1f 0x2cd26c9c6e10e65 0x10b45904d9581e2 0x365e09588729643) (w 0xec4631829918b1 0x94c1d74c59875a 0x5242b74d9984a2 0x367603988a09b37)) (q (w 0x11d4294853f099a 0x36740c64d9f88e6 0x1c410b8c689b3b 0x3686506886c98d3) (w 0x368e3e6877d0311 0x89c6224da58726 0x31066208188988b 0x26aa6d3c103044e)))))) (q (q (q (q (q (w 0x20c5594da98e7a 0xe7c1c18cae9567 0x7144804dab874a 0xdcc080887d11c6) (w 0x4040c44dad8dea 0x36c611881889b5f 0xf740c680771299 0x2674635894c9b67)) (q (w 0x11d432286610cda 0x1bfc6dac84b08ee 0x54468d89009b6f 0x36e637a84750ade) (w 0x36d44c6881b18f1 0x1c0437f85931b77 0x1bd423a8d9a9b7b 0x370635687349b7f))) (q (q (w 0x370e39a834d0411 0x26426e2c86d0df1 0x194c2ff4dc79b36 0x11cc340868b1332) (w 0x1cec4d34dc988ee 0x28b623a8a2c9b97 0x268c4918dc119f9 0x19543014dcd8e22)) (q (w 0xf6c13e83a49b9f 0x374e352872e9ba3 0x289a63acc751051 0x26526eac5430b0e) (w 0x1cec4d54dd78e7e 0x90c11e81ca9bb3 0x11d463a85709bb7 0x184c163863c8ae3)))) (q (q (q (w 0x26742fc86a5131e 0x19643268999129a 0x372437c86450ca6 0x206c526884110de) (w 0x1aac39a4c7598f2 0x170463a898c9b93 0x11c26eec73b1356 0x14d46efc0150016)) (q (w 0x1bbc6ee8dd69bc3 0x147c1044dd792ee 0x43c1c94de38be2 0x32f665e86f89bcb) (w 0x11dc23982671b9d 0x379e19082869b9f 0x238a6f4c6b10c85 0x11d46354deb8382))) (q (q (w 0x14ec6f04c6b88ee 0x33f422c8dcc9bc3 0x373638889a31246 0x2402442c8851051) (w 0x1bbc63a4deb9bd6 0x37644bb85c1131a 0xbd417c8c3898eb 0x268c49181cf0396)) (q (w 0x15c26f6c5cf1bb3 0x2b422b8c1510bba 0x26626f7c47708e6 0x206c4208def0cce) (w 0x37c632284730aa6 0x1c0437e83e1129a 0x294434c89989be7 0x253417e8acf15ce))))) (q (q (q (q (w 0x24041f081c31b72 0x21046da887d0dfe 0x206c37a87d91412 0x154c4c8881f102a) (w 0x248c1b98df30b1a 0x1c4423b84731346 0x10c41ef80349b73 0xbf26dccdb912c6)) (q (w 0x70c68d84091986 0x5043ad8901140e 0x4242a98c41103e 0x1c4423989a31246) (w 0x15745f18dbe8387 0xe8c1ee8285129a 0x258c21880350256 0x36e446082310386))) (q (q (w 0x346a5f1cdd908e6 0x2f8c2384db98e22 0x375c4d38ded131a 0x31025f1c9770b5a) (w 0x37b60a482250206 0x16242ca89911182 0x17246ec4df388e6 0x2f8e2d68be3132a)) (q (w 0x100c0e884031b99 0x100e2d68be31076 0x211241dc5370be1 0x37361ca8be38eb6) (w 0x15ba6ecca1d0311 0x15ea6fac4750dea 0x37642b74df78b0a 0x16042908aba9bb3)))) (q (q (q (w 0x268c00a80e701da 0xf7c1cf4df999ea 0x1bf43308cda9bf7 0x336e4d1872b0d16) (w 0x37ae110822d1bd5 0x336e07580ed19b5 0x23022b8c6f50ae1 0x258c1cf8dfb1b66)) (q (w 0x1dfc3ec83b106e6 0x263457289629bfb 0x52446085931bf6 0x20a44118a4d1bfa) (w 0x174a6fec8e30dea 0x37f46cd88c10b26 0x37ac2b889010382 0x1bd40d98475132a))) (q (q (w 0x3ac67a8cdb185e 0x37cc471457181c6 0x15c42c7898d0b92 0x1c446fc899119b6) (w 0x258c6dc8ac28ae3 0x258c6f886fe99b7 0x268c4918db91586 0x8ec04281a69be3)) (q (w 0x19ac58389989be7 0x37c46da894d1036 0x1bd42c9898d0dfe 0x6ac0fd8c4c9be3) (w 0x7ee07380e31be2 0x43c6f8cabd0725 0x181c24e4df988e6 0x164c21d85cb0ac6))))))))) (q (q (q (q (q (q (q (q (w 0x1c443748df9131a 0x7ec1ef896306e6 0x38c00381c111c6 0x38e20480eb01da) (w 0x21f43eb8ad91459 0x734218896306e6 0xfec37a80e31202 0x39c2c68d5a81c7)) (q (w 0x38e2b880e31322 0x3ae07380ed0af5 0x40c61f8d0f103d 0x26346f581df11c6) (w 0x3ac2c48585132a 0x3ae20481b308e6 0x258c2188b8311c5 0x36fc414875b140e))) (q (q (w 0x336a0d9c40908ea 0x248c3bf8db10202 0x366c41481491346 0x238c0e685c1132a) (w 0x263437a83fb08ea 0x3ac4c881df0366 0x100c2b880e31182 0x375c4d385ad12ee)) (q (w 0x3ae281856281c7 0x6ce4d5873d1329 0x6ca0fdc5930e01 0x12cc2bc40e381c6) (w 0x1bcc3288c6a8367 0x15c61188db28807 0x290a303c4010e65 0x181a521c9a31246)))) (q (q (q (w 0x191437e4405880a 0x2e0e1f08d6e8c0f 0x100c324894d1332 0x336e34f8624987f) (w 0x30aa687c9a31bc1 0x90c0e682f50802 0x248c68785f1153a 0x269c07185ad0b2a)) (q (w 0x198437e4d0f9bae 0x37ae592894c9bc3 0x258a6e3c5891b8d 0x11d46e34df9951e) (w 0x37f62c78d249b8f 0x375c6ffc6fd134d 0x36fc0848a3e9c03 0x16242c78991131a))) (q (q (w 0x170c4714e0388e6 0x38160848101131a 0x37366f782671b99 0x37346f7c66d1299) (w 0x191470286671332 0x258c1b98e031c02 0x38c68788c112ee 0x2c32700cdd7134e)) (q (w 0x31ac701c84d1002 0x2534330899d0de6 0x11cc23a8ba507ba 0x2b646cd4e058c8a) (w 0x1bd423a8e07909a 0x26746358dee9c13 0x264437a8e090cc2 0x321a6f7c6451c0a))))) (q (q (q (q (w 0x264437a8d9b1416 0x1bf45478589129a 0x37f2505c4751bde 0x1bf46e38823149a) (w 0x381c6354c878dea 0x19ac32e894d133a 0x11d437a8c870c8a 0x371e33386fc990f)) (q (w 0x321c4c88def8b12 0x23047008a0b1332 0x375c4d380e31a1e 0x8fc2f840e392ee) (w 0x34ec29f89011417 0x213c1ae87d91142 0x11d4635829509ba 0x15ea635c9990c8a))) (q (q (w 0x206a643c57900b6 0x36ea687cc791b6a 0x150c6434dbb8b0a 0x36ec687898d1bfb) (w 0x37f26ddc0e312ee 0xba44604dfd8b0a 0x15942c4858d132a 0xdcc0848dcc85d3)) (q (w 0x163417488c112c6 0x12d42bf42e99332 0x16b40e181ce9b9b 0x258c4ca88c10462) (w 0x1bf454785890b1a 0x100a0e1c00d080a 0x230403b86510e06 0x70c4a686fd0b1a)))) (q (q (q (w 0x37f44c6847308ea 0x2a3c57589628387 0x100c4a6881f0eb6 0x230463c8815152e) (w 0x70c4d586fd0b1a 0x38c4bb8dfd131a 0x174424d41c39b76 0x25341558cbe9c03)) (q (w 0x3826352863a9c0b 0x195c4cc8e0b8bf2 0x32fc25c82ab129a 0xba47024e0d8972) (w 0x12e437e8585131a 0x1a2c30942e98bf2 0x1dc1a984d09c0b 0x16142c6898d1182))) (q (q (w 0xd4e23984750dfa 0x2532707c49b0c29 0xba431f82ab06a6 0x2674174c4b91c1a) (w 0x38c4bb8dbb0386 0x267433082e88387 0x38c4bb81c30de6 0x171c29a80108387)) (q (w 0x268c0e782390be2 0xba62d68405001a 0x1cbc39986b308b5 0x101417481d10b62) (w 0x2652174c0e3001a 0x155a174c2e91a0a 0x2dfa1a9c4730212 0x240445086a51b3e)))))) (q (q (q (q (q (w 0x1bec6d98219045e 0x1dfc0a489a31246 0x366c41287ff1052 0x37aa2d8c6f508ea) (w 0x16c437f86450cca 0x366c41287ff08e6 0x36da2d8c6f508ea 0x1dfc2d889950ae2)) (q (w 0x5246cd8829104a 0x367e4c886f508ea 0x36d46d9c81b0aa5 0x164c1ef898d0dfe) (w 0x1bd42398d9f1182 0x34ac5734d9f9322 0xb226dbc47708e6 0x36dc4cc8dbb8d4a))) (q (q (w 0x198437f83e1129a 0x164c2ca898d132a 0x1cc436e86349b6f 0xec421e8db50d4a) (w 0x366c41488250fb2 0xdcc6db88c10292 0x1bd423a8d9f12c6 0x25dc0e182e91322)) (q (w 0x367e33686fe85d3 0x100c4a68deb87ba 0xd4c4b188251096 0x26346df8823149a) (w 0x38362ca88c10b1e 0x2652708c66b0dfd 0x19b437e4e139c1a 0xf8403e8a349c2b)))) (q (q (q (w 0x23044808137129a 0x36fc5178df50806 0x349440a8a09152e 0x384c4ca84750aa2) (w 0x376c0ae82089beb 0x1cc0c64ddb801a 0x83411f8d9c9c2f 0x366c414877f17b6)) (q (w 0x23040a486f508ea 0x73c05d84011bb6 0x16fc2e180110396 0x268c2d68df5131a) (w 0x26744ca8e13001a 0x25dc0e180e31322 0xc6452141cb85d2 0x8ec06780d5080a))) (q (q (w 0x240446088a10162 0x36fc294853100c2 0x2b6426584d1145a 0x1944201884d1002) (w 0xc6637a847308ea 0x36fc46083e11b79 0xdb436544058dea 0x14a4298869f1142)) (q (w 0x11cc23a84cb0c4a 0x5240c64a2d88ee 0xb841f088c10462 0x1b2c34f862f051a) (w 0x14c4450836d00f6 0x11dc23a85290992 0x36d451688290efe 0x101441287ff1096))))) (q (q (q (q (w 0x1a2c6d444c98dea 0x30fc4604a438d9a 0x36761b688a100e6 0x36b44b1857114b5) (w 0x14f429c80111b62 0x23040a480731142 0x1846ce8a43187e 0x19244cc84c9099a)) (q (w 0x1ffc4258db5145a 0x20a441287d90efe 0x11d418c894d080a 0x1bd407184731346) (w 0x26744bb81c31322 0xe4a071c1cb05d2 0x12d42c041c386e6 0xba639f89a68397))) (q (q (w 0x1bbc6ee431981c6 0x26544bb80e3134e 0x1b7c64340e38632 0xb7c1b182b88633) (w 0x1bbc37c440585c6 0x13360088dde8993 0x13322b8c68b19dd 0xcfc36444cd9346)) (q (w 0x290e35584cc945b 0x185252dc1651b99 0x8940c44c3f8bf2 0x367643786f899df) (w 0x1cd26d4cb4b0725 0x32c0604dad8a3a 0x80c0d4804d0a3e 0x32e1ef87008183)))) (q (q (q (w 0x26726dec66d0e09 0x376e3308dcd8806 0x31aa6eecc751bfd 0x1bf4379866700ee) (w 0xf741ef894d1182 0x100c54c8ae698d7 0x199c3368999129a 0x11cc63589631bba)) (q (w 0x269c6f0899d08ee 0x269c380897718ea 0x15246434c6b98ea 0x38342d8899c9bbb) (w 0x208c526835312c6 0x264437a84751b36 0x165446089770b12 0x269c635858f131a))) (q (q (w 0xf846a245b198ea 0x31d620b839098d7 0x258a6efc71117ed 0x212441f8ae70196) (w 0x253423b89771bb6 0x11cc33389990cda 0x2a5c6e64df58dfa 0x36de4bb8df51b6e)) (q (w 0x258c6db88151a49 0x37d42c986ff07be 0x1bd42c9898d1a1e 0x25dc6fa858d1322) (w 0x36de1f086fe9a1f 0x343c4a68dcd8cda 0x14f404f80d69a1f 0xb744ff8c2a813f))))))) (q (q (q (q (q (q (w 0x238c4508aff06da 0x404480806100e6 0x36c4693818d01e2 0xec4146843d0462) (w 0x2a3c4b1837316ae 0x524071892308ea 0x36d4414877f0fb2 0x230437a8dbf104a)) (q (w 0x25dc2d889951a1e 0x253403b875481c7 0x524414877f01c6 0x343c46089771b7e) (w 0x62a071c5b1132a 0x10c45fb4755968e 0x36ec4ce4b578e22 0x31e440a8a970806))) (q (q (w 0x26544bb80e30aba 0x36d668788c10b62 0x2a5c2018d051339 0x36d44b18353102a) (w 0x16c44ca8af3131a 0x343c46080e31322 0x1c0c6ed440392ee 0x11d403b84030c8a)) (q (w 0x343c460897708e6 0x19b41a98df88807 0x38c579899086a7 0x36d6201894d0cda) (w 0x207c3bf8109110d 0x23046da898d06a6 0x25342d889951a1e 0x25343368df90806)))) (q (q (q (w 0x77415c48878806 0x2bfc67a85bd1b72 0x240447189ab1a0a 0xa3469d8415082e) (w 0x281c12f840905ba 0xdb46f58963163e 0x221c03080731142 0xd4c40f87d90eb6)) (q (w 0x25343368db5131a 0x230407189910806 0x26544bb89a31a1e 0x375c4d340e38b62) (w 0x147436240e381c6 0x1abc36241dd8d9a 0x100e15d866e86a7 0x15e22d8c6ab0d95))) (q (q (w 0x4dc1d946af897e 0x22862a4857a910f 0x18424bbc3870791 0x2e1a57fc6151bce) (w 0x2fbc2b74b8782ce 0x343e37684750df2 0x17142da8a430e5d 0x265439d89ab0e22)) (q (w 0xcd43514a438e7e 0x115c6c98a4a9b6b 0x36fe1ec8d6e9b27 0x290e0718a43134e) (w 0x4dc1468a491201 0x7ec6924dd78bba 0x375c3154ddb902a 0x282454b85690ade))))) (q (q (q (q (w 0x38c23b84751bb6 0x26726ebc6490de2 0x1cfc4d38dd7175e 0xba26ebca431332) (w 0x38c6eb82e987b2 0xba617480e29baf 0xba439f8d45134d 0x1c12174cdd71322)) (q (w 0x308c4ca4dd78b2a 0x376e07183d905d2 0x269c52186531331 0xd741624de79bb6) (w 0x372e6ed8dca9beb 0x1524266c5c50999 0x162c2bd857f0966 0x1bac4c8899d02ce))) (q (q (w 0xba44ca80e30dda 0x13324cecddb134e 0x26ac2a48abb0a42 0x15fc17489951b96) (w 0x59c2bd80e302ce 0x32f426844cd81c6 0x269c239847500c2 0x372c4d5899d1bb6)) (q (w 0x20fc6ce4cbd9bce 0x6bc1ea894d1b9e 0x269c521899901c6 0x372c4d5899d1bb6) (w 0x263265eccbd1bce 0x90c47185c1127e 0xba44ca8473197a 0x26ac4ce8ddb134e)))) (q (q (q (w 0x343a471cde71b96 0x13344c888e3026e 0x13366ed89a71bce 0x16444378a4d1a49) (w 0x1be41748995099a 0x372c4d5899d0ca6 0x290c4cc8ddb134e 0x372c66989aa85d3)) (q (w 0xba44b189a31246 0xaa41e442e981c6 0x238e09483a0899b 0x7ea491c3d90e01) (w 0xd74237493f87b2 0x9f408b83a0933b 0x290e34f8b649347 0xe7a65ec4570799))) (q (q (w 0x9f45634d25879e 0x10c41d14d9d879e 0x270437889d89b97 0x376e0848a189b9f) (w 0x2bde271853515ed 0x4400580150fe5 0x11445f849b99372 0xbf457d8b2717e3)) (q (w 0x1fca6f3c36b06ca 0x345a6fcc117024a 0x345e2bf857b0972 0xecc21f80d90f9d) (w 0xe726ffc3af1a62 0x1342706c27d0702 0x384e5fd84a7057a 0xa1a70cc58f0df9)))))) (q (q (q (q (q (w 0x184418e8e1b8072 0x18ac19a829c9c3b 0x17e443f4e1f8c4a 0xf4c09783a09c43) (w 0x182c59f4e2386fe 0x2d243888c110e56 0x2ade1188ab68c17 0x389607e81110ea1)) (q (w 0x2c0088015101d 0x10040e748d191a2 0x38a640b8b649c4f 0x52437a8a230761) (w 0x36ba715ca09141a 0x21941c9420f841e 0x36be713820290cb 0x38b60b3858b0afd))) (q (q (w 0x9c2710c65f1c41 0x1d3c3ca815318de 0x15ba637c7b50f66 0x1f6450483b30092) (w 0x38be0a9887910da 0x23dc078823b034d 0xecc43e8557026e 0x210c44b87d9151a)) (q (w 0x180c0308075108a 0x199c4998487084a 0x93c12982510c8a 0x24ac49386ff04aa) (w 0x31d2718c58d0b26 0x15b263ac24f04a6 0x544719c7d715b2 0x1be271ac6f5144a)))) (q (q (q (w 0x24ba71bc189192e 0x29142b54e39974a 0x1f6a71dc4a717f6 0x2b0c598839f01c2) (w 0x2d0c61083c50542 0xf4c1bf893b049a 0x205c13a8cf89c7b 0x24ec22a8ac3073a)) (q (w 0x38fe1e9837f049a 0xe7471f8283102d 0x24ec12684551586 0x182a71fc3d306fe) (w 0x33e41e9893b049a 0x38fc71e893b049a 0x38f61e987008c17 0x367a71fc73d125d))) (q (q (w 0x1cf471c4e4187a6 0x1dc24384249c73 0x199432e89151266 0x2ef431544258c8a) (w 0x24dc37884a7177b 0x19144958927084a 0x9445a48ba51746 0x251471f83d304aa)) (q (w 0x3232212c1370c16 0x129c5024b4d969a 0x2d340c74e4380ee 0x1bfc3228b4d80ee) (w 0x8940788e41122a 0x93459388d9171a 0xdfc607860b1276 0x39062128b4307a6))))) (q (q (q (q (w 0x2d3632280f11699 0x29c43ed831f183d 0x225c226811b05fa 0x89411788f711b2) (w 0x24ec126820d0432 0xb345a68914863f 0xe741e4831f0dfe 0xdfc720839f1662)) (q (w 0x10945a183d3181e 0x1c042ca8e3e859b 0x22dc305894507a6 0x36542aa42cd859a) (w 0x1bc4253862a863f 0x15f2212c25504a2 0x4c44cb460b82ce 0x29860ba8a60932f))) (q (q (w 0x180a598c73b1281 0x9541278b4d890e 0x390639f89409b2b 0x391608b81250fb5) (w 0xb7a64bcc97031d 0x2f22723c27b0056 0x1a7c55d4bc9855e 0x14fc12380d49c93)) (q (w 0x3936038818e9c97 0x2512727c00b0fb5 0x24ec126873b19a6 0x42166c2cd1282) (w 0x3774290842919ea 0x24ec2bf89931576 0x35144a04e51859a 0x5946798e509ca7)))) (q (q (q (w 0x393a728c93b049a 0x15fc2bd85210a96 0x14740054e4f9276 0x56c0cc87db0be2) (w 0x2aec2e285b51c9e 0x24523edce511276 0x1a2c6b64e4f8cb2 0x1934499893704fa)) (q (w 0x393c728c6450ca6 0x1bbc68e8d989cab 0x395c5068dc49caf 0xb3448e86ef1caa) (w 0x1f6e3ed8e531b8b 0x4dc0a88a3511ed 0x1be46d083b2946b 0x32326d0c25304a2))) (q (q (w 0x21e451a87ad00c2 0x1bd448a86f91b42 0xb3448e87db1256 0x6aa729c7011282) (w 0x23dc03e823d1c8a 0x247409b8151146a 0x1bd46d04a35859a 0x1c044a082cd123a)) (q (w 0x1f6c4958e53146a 0x1c047288940946b 0x250451a8e4f146a 0x21d437c4a358e02) (w 0x17c243ac6f50f52 0x394e1238e4f8a7e 0x21d462d835d112e 0xf6c4a089150cb2)))))))) (q (q (q (q (q (q (q (w 0x1f6c4958a3507be 0x30ba3edc2cd123a 0x1f643dd8d990e0e 0x21d637c887910de) (w 0x94c1ed89150cb2 0xb3448e86ef04aa 0x28d63ed85951282 0x225c72280b11c95)) (q (w 0x18403a8351034e 0x1eb411e8c8d18b6 0x4dc0a8887911ee 0x1bbc32c8da10df2) (w 0x21d244bc2cd123a 0x3944377825504a6 0xb3448e8897122a 0x162c49585951282))) (q (q (w 0x126a3edca350fb6 0x184c30885c5050a 0x24cc2fc868b1c32 0x24543288657126e) (w 0x250432286ff07ba 0x89456048759b8a 0x172470c88d9124e 0x94416087ab0efa)) (q (w 0xf7448a8875049e 0x25043ed88b70dfe 0xf7448a80771b8a 0x25043ed88b70dfe) (w 0x1a6463848979b8a 0x2b0c61c8a510d02 0x93469d88f71b72 0x1e9441f82551276)))) (q (q (q (w 0x1dc16087a3141a 0x22dc127825110ea 0x21d6166891d0fb6 0x381a51ac1490765) (w 0x24ac3798bfb094e 0x19945d28933126e 0x21d448a83dd0cd6 0x22dc6e28941112e)) (q (w 0xb3448e82510fb6 0x189c21e8a428fb7 0x283454b88759b32 0x194403b82c10f46) (w 0x93c12889370de6 0x1bfc1ef88b704aa 0xb3448e8deb122a 0x290e1418b44912f))) (q (q (w 0x12c447b86b31872 0x15742fc82c900ee 0x8c449d824d04a2 0x245437f83df116e) (w 0x24743ed892f1bd6 0x31ca126c897059a 0x5241d987d70efa 0x22dc118824d0dea)) (q (w 0x94c12886ff07be 0x1f6c49782cd123a 0x3292126cdeb122a 0x5241d987d50f52) (w 0x2454127825304a2 0x1bd412686451bd6 0x24da44bc2cd123a 0x1c0249dc661084a))))) (q (q (q (q (w 0x1bd46f589151c62 0x22dc1ef82cd123a 0x1bcc43a4897912e 0x1e8c49b8a0d152e) (w 0x1dc2ae8c8d0cba 0x9541288d45116e 0x1f6c49782cd123a 0x9343228deb122a)) (q (w 0x157243ac8971256 0x21d41ef88b70cce 0x37ac48a824d112e 0xf9a126c7db125e) (w 0x1a945b247db8576 0x9346e2894090eb 0x225e1ef8d44849b 0x2b06126873d1289))) (q (q (w 0x24bc638c5891bc1 0x1bcc49589371582 0x3686166891d0dea 0x2a5c1d98ce30c55) (w 0x9541298251141a 0x37143d18ca49b8b 0x31c449b86fd0c8a 0x247412782510b12)) (q (w 0xf7448a8da1059a 0x1cd2638c3df116e 0x31c471f4ca58d3e 0x126a638c24d128a) (w 0x38e44a24dc58a0a 0x22da638cc71049a 0x94c1288c23146a 0x24ac6d082cd123a)))) (q (q (q (w 0x191449d4e0798e2 0x1f5442586ff1277 0x381e638892b1c0e 0x38c612a82530f75) (w 0x129c39786a5126d 0x1f4c7188d9b0e0e 0x5241d987d715b2 0x31c449583df116e)) (q (w 0xb3448e8da11c0e 0x3232166c25304a2 0x32363228c7180ee 0x7ea435c86b0f49) (w 0x94451a4da187be 0x2b044974e0784a6 0x18bc49b42cd859a 0x18ba560c69f0d4a))) (q (q (w 0x1ccc34f86df13ca 0x279612a82510e6a 0x9344a282cd1661 0xb36111818e849b) (w 0x38c631e85210979 0x38e60b1807d034d 0x93448c8a7318e9 0x24cc6dd89369c7f)) (q (w 0x323470c4dbb8ca2 0xf5c48a873d125e 0x1e94493873b1282 0x28d448e4c8d9c7e) (w 0x1f4c1298251191a 0x1af439a4a359c7e 0x25042c88a9d0dfa 0x323639e873b125e)))))) (q (q (q (q (q (w 0x249a49dc93b0df9 0x10f451a88b7191a 0xecc0a888f71b32 0x94471f87d3123a) (w 0xf6459848f784a6 0x23de51a88b711ee 0x21242128baf126d 0x1cec4a088f71c7e)) (q (w 0x250447b86fe946b 0x23de51a86450e76 0x1bf251ac6a50c69 0x1cf44978c8d8b2a) (w 0x2fec54c8d949c7f 0x199c3308933126e 0x38fc722c64504a2 0x1bfa71fcb3111ee))) (q (q (w 0x291c7034e459c8a 0x93448c824f163e 0x39561eb86fe9ca3 0x2a342aa4e578cda) (w 0x42459b8e598f9a 0x22dc12689191cb7 0x24ba47bc8f71c7e 0x236271fc73f0b92)) (q (w 0x155472ec10f0b92 0x23dc4a2873f125e 0x6aa72fc24d1232 0x397c4a04e618b2e) (w 0x2fdc32989329cbf 0x94c1c886f90812 0x1c1c1268919049e 0x29343ad886310de)))) (q (q (q (w 0x250472f881f102a 0x23dc4a2825504a6 0x398e6ca89329cbf 0x366462d845d0721) (w 0x39963ec87ad0eb6 0x94c3288425109e 0x10961268919049e 0xe52733c3d91845)) (q (w 0x246412782531cba 0x30bc5654e5d849a 0x1c4472e87c5141a 0x2514126891904a2) (w 0x391472f4e6991ee 0x195c41f8d949cd7 0xb246cc89330fa6 0x24dc43a86a5087a))) (q (q (w 0x39ac1f08915084a 0x394445b8e69125e 0xb2647b89451cbe 0x24641ec8e5b116d) (w 0xb2448e8e45049a 0x386449342c99cbe 0x173c46c44258592 0x36c4722c1011b33)) (q (w 0x381c0a487d70efa 0xb24493824d1232 0x63a728c8f7128a 0x93448c877d1c8a) (w 0x251403b82c9124e 0x2dd46dd4e5b91ee 0x94472d87ab18e2 0x245403b824d1232))))) (q (q (q (q (w 0x8c4728891d07ae 0x249c37f843b116e 0x1096212892f0592 0x249a6ddc75b109d) (w 0x1092728c2c9127e 0x2ca45fd4e5b8cce 0x24cc330893718e2 0x109432282511cb6)) (q (w 0xe5272dce51116e 0x213c3ad8e459c8a 0x1994499893717f6 0x93c12982510cd6) (w 0xb24493824d1232 0x397e21288f7128a 0x22dc72f8e5b1229 0xf840fd4e519ca2))) (q (q (w 0xb244938e5f116e 0x93c1298e649cb7 0x2474322824d1232 0x396c48a84251ca2) (w 0x249c2c9893a884b 0x1096212884f0592 0x381c3e98a731c89 0x93c1298425116e)) (q (w 0xb24493824d1232 0x23dc4a28e51123a 0x1cfc2e0892e884b 0xb2449388f7128a) (w 0x1cba164c4251282 0x1a9431a84258dba 0x1bc449b88f78cc2 0xb2616486ed1282)))) (q (q (q (w 0x365249dc6611469 0x10f44f24a358cae 0x341449b86f31596 0x2a5c3be8189026e) (w 0x24743e287cd141a 0xf5c0848b370462 0x24bc63586ff116e 0x2464128866d1722)) (q (w 0x2796164892b049a 0x24bc45b81091615 0xb2449585890b1a 0x398a585c24d1232) (w 0x2c2c37e86450cce 0x1f2c3e688410efa 0x316a585c9e5122a 0x1f643d68acb08ba))) (q (q (w 0x24dc51a86f3108a 0x199c330891d1266 0x351437e83d90c8a 0xe4459b88b70b1a) (w 0x93c12982511616 0x279448a82c91256 0x247222ec24d1232 0x130c1ec862b0de6)) (q (w 0xb046388603116e 0x1f2c54b87a91082 0x95412782510f8a 0x251420a8d9893cb) (w 0x24dc4f28c750722 0x191433386611266 0x93c1298c4915e6 0x1174493824d1232))))))) (q (q (q (q (q (q (w 0x2bca499c2c91256 0x249c49989150cda 0x1176164892b08ba 0xeca48ac0f11249) (w 0x4dc0b3891d0dde 0xb24495825304a2 0x249a48ec45d1282 0x24da492c5c11cba)) (q (w 0x11744a086eb1902 0x1cbc54b8ac0924f 0x24942bf87c50942 0x249c39f892f0e22) (w 0xb24495825504a2 0x3902493c45d1282 0x2494497493388ba 0x24743e98a731266))) (q (q (w 0x24cc497491d924e 0xb24495891d0b16 0x247601c849a8593 0x249622e8e3f1281) (w 0x1bac31784c50c4d 0x8940c786a5126e 0x954128872f0d3e 0x1f343be87c5152e)) (q (w 0x249446c8101072a 0x11744a082c9116e 0x93c126891904a6 0x2cc2126c9450e22) (w 0x2302126c24d08ba 0x11dc2fb424f85d2 0x94e23b87b884a3 0x37da12ac3d31841)))) (q (q (q (w 0x4a46fc42c98a86 0x11761e7899a85d3 0x1be22fbc6471835 0xf6c4d147b98dda) (w 0x23061ea8e38916f 0x1dd243ec6f510f9 0x1c4445147758426 0x236637a8d9a9147)) (q (w 0x31b2275c4eb15ed 0x1bc46c649198cae 0x249e37a8e2e924b 0x22da495c64b19bd) (w 0x192c66b48b78706 0x24ce2a38cec925f 0x24de327865513b1 0x4d6002800d0269))) (q (q (w 0x3ca4a0c5f515a1 0x3572079c24d01fe 0x1dc55f40ff8cb2 0x36464887ce928b) (w 0xe541c8832d07da 0x1d6c56583b3057e 0x1bcc1b987d90f5a 0xe42196c24d052a)) (q (w 0x1d6c19682bf0606 0xcb614a83730f5a 0xcbc19c8337057d 0x24bc14a86f30c96) (w 0x324406c874e866f 0xe5430183b30046 0x1e8c539883f141a 0xe9c07183730f4a))))) (q (q (q (q (w 0x192c13386f30bea 0xe521f6c24d052a 0xdcc3ad832d003a 0x1f0a00ec3a701c6) (w 0x253c27b8c7f0e12 0x7442286030c02 0x21441f682c1057e 0xe9c07187b50eb2)) (q (w 0x1bcc14a864b0a2e 0x99c1b983370bea 0xcb6126892f0ce6 0x1f0a19bc70d0f85) (w 0xcdc27b8c7d0e16 0x180c3008307065a 0xe9c071801d108a 0xafc49786730a2e))) (q (q (w 0x1bcc14a864b0582 0x9b41ca401d8bea 0xfb65648552866f 0x29ec1cc44f7890e) (w 0x145e39584090aaa 0x2fea3e1c5fb0dd1 0x384c30147cf9782 0x206c54b87ff1082)) (q (w 0x253e2fa8b07102a 0x247630985031239 0x1bc4253813d0add 0xe545f186029337) (w 0x279650f81889347 0x3ac01c860d0939 0x1bb437889e68c1b 0x28d62538624943f)))) (q (q (q (w 0x5240c54abf8bea 0x27764ee8cb29583 0x2b2666085b50b8a 0xa72568c58b1ca5) (w 0xa9c16f40418082 0x20ac2f14af780fa 0x129c2b747af8f5e 0x342c1d94b0b8de2)) (q (w 0x3272598c6f517f6 0x15242c04b378262 0x5341bd83b29783 0x1d0c3b981129837) (w 0x14442694113849a 0x9ca3b9c4a315da 0x4946ac4c218602 0x56c08b81aa98b7))) (q (q (w 0x267c5f787b898db 0x1bb4377897c933f 0x262437a89c897df 0x8ac46b4bef97de) (w 0x87c449422b912a 0x349210ac22b042a 0x2394499421f86fe 0x14c2bf422b823a)) (q (w 0x8640c648e5809e 0x2a263ac14318e3 0x9345d540a9849a 0x312e1268c4a9757) (w 0xa3a1c24d0e85 0x9343a34003849a 0x1d4612687508e8f 0x1d3a3a4c24d0e91)))))) (q (q (q (q (q (w 0x9343da474f849a 0x2ae12680aa8f6b 0x1eca3dbc24d0f6d 0x9343ac47b3849a) (w 0xbbe12682ee8eb3 0x333252ec24d14b9 0x9346534c9d849a 0x313e1268c4e994f)) (q (w 0x37fa62cc24d18b1 0x9344324cb3849a 0x33361268e2490cb 0x1b32126c24d18dd) (w 0x2722637c3510a52 0x231a66bc8d30b0e 0x335e66b85850b26 0x337e03e82a705c1))) (q (q (w 0x33b64d7858d1189 0x349608a811f1351 0x356646a83d51315 0x33b26aec74f0f69) (w 0xf22676c6f719ae 0x99c4a94d95942e 0x33342704d999382 0xf2415082fc9b37)) (q (w 0x1e5a38ac6e10e2a 0xa726fbc2710e9e 0x6ba14ec7b30f3a 0x2acc43d89a900fa) (w 0x37e62fa8d889567 0x37fe37a814913c9 0x5400580111059 0x1d4427049d393a6)))) (q (q (q (w 0x17442de88d09c0f 0x389621f8c9c9c27 0x2a5c1d986d90c4d 0x15ea71cc7d91c5f) (w 0x174a71fc54b02da 0xe52389c72b0e26 0xb416d4e4184ce 0x4044734e4585c2)) (q (w 0x96458e4e518212 0x2f165e285fe963b 0x6a272dc3d1181d 0x37da72ec16511ca) (w 0x37de1c883930042 0x129c2548ccd04a5 0x5563a381549cbf 0x279610c814313c9))) (q (q (w 0x398e17882f90869 0x44a732c3cf162d 0x1764404411381b2 0xa8456f4e698bb6) (w 0x21ca56fc3cb1242 0x1cda735c12507a2 0x10546f24e6d902e 0x39c62418e069cdf)) (q (w 0x15542a9810d01f6 0x265a739c4a90946 0xa345f24e75879e 0x1bd40a483b09cef) (w 0x1d144374e7986e6 0x39f602984bc9cf7 0xb1273fc65b0c79 0x5441db4e8184ce))))) (q (q (q (q (w 0x6bc07081b09d07 0x1f463e882c29d0b 0x62a743c2951595 0x1dfc0c54e898212) (w 0x37f42a186ae9d17 0x3a3e36c8a349d1b 0xf1a748c2950585 0x253a6bec3c51afa)) (q (w 0x1df41074e93890e 0x3a5609381b0841f 0xdcc1628ab10721 0xdc24d4e9784ce) (w 0x184c70d86109d33 0x3a6e08f81a69c37 0x23625e6c0591799 0x15ea74ec86d1412))) (q (q (w 0x57c1e54e9f9536 0xdfc1e24ea187aa 0xc2418786009d47 0xe840908438861f) (w 0xddc6254ea5873a 0x121c4a04ea786ea 0x12bc0a9856e9d53 0x322e64583ae9d57)) (q (w 0x1602756c7d9152e 0x15fa757c1731536 0x282460e4eb182c2 0x3ad602e84be9d67) (w 0x253a75bc25f0721 0x28245854eb98ca2 0x3af63a7879e9d77 0x4246234ebf9c3e)))) (q (q (q (w 0x17fc3e384ca9d83 0x3b0e52383908f8f 0x12fa762c2670721 0x99c761405780ae) (w 0x185a763c3731d87 0x34e42ff4ec984be 0xdd41c845ff8c06 0x3b2e1bc83ae9a73)) (q (w 0x424766c487188d 0x21463ac88509d9f 0x3272768cc4b0c55 0xd5c1624ed38e9e) (w 0x123c3014ed584c6 0x1dc26a4ed784d2 0x1ecc14987489db3 0x4f40a387509db7))) (q (q (w 0x3b7e1e789fa9dbb 0x1d42770c4850995 0x20c74d4ee38092 0x544511887c9d37) (w 0x198c15c4ee58bba 0x1d22773c2e305b2 0x165c0d74ee982a6 0xcc419c86269dd7)) (q (w 0x3bb65268ae48663 0xb0a777c1110e91 0x11c0894ef18092 0x2824376899f0ad2) (w 0x3bce12787b910da 0x3b743a884af0add 0x1541a282b69deb 0x32f422b8ef78412)))))))))) (q (q (q (q (w 0x17244f44ef98472 0x154a77dc9cf11de 0x32f446b4efd891a 0xdf44314eff91c2) (w 0x21ba176c67705da 0x194778437d9d9a 0x3b3676e87510ade 0x21bc778ca4d160d)) (q (w 0x115c39a4f018f72 0xbb2782c6a51e07 0x118c16142ed8cea 0x2d841498065075a) (w 0xb14195829e88c7 0x1241604b618582 0x51c032856f1e0f 0x26045ab88e09e13))) (q (q (w 0x244c1bf8cbc9e17 0x39ec3dc4f0d9316 0xb0c172829e9e1f 0xa7e5b08c2104e6) (w 0xb94184844b08dd 0xb9e610827305ce 0x3bfc65e85c91211 0x3c32225cf0b06fe)) (q (w 0xb04146844b0e76 0x1f8c3cb873f05ce 0x6040c187470e9e 0xe347878103020e) (w 0x21e43d687f11e02 0x51c09e8149026e 0x15a423a899f0286 0x1ee44368a090dda)))) (q (q (q (w 0x32ac28884e08897 0x11cc76e800305da 0x3c362b3813d0292 0xb9c162835d0a65) (w 0x3c3473484db1956 0x1f8c3a485670286 0x1e5c00182ed1022 0x5240a387470e9e)) (q (w 0x50c2f14003871a 0x1cfc0a387471056 0x154c00184d709b2 0x1fc44368f010dda) (w 0x21bc52688790f5a 0x112c3dc88771002 0x60c0c080f7020e 0x21bc5268c791e1e))) (q (w 0x308478440038f72 0x6063cc8ecd0ea2 0x1d3c3cd8797053d 0x129c25481838e8e) (w 0x3dc687856f00ee 0x1eb44368a09020e 0xb9e37687b910f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,448170868064665629277181648919),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(14,7261835529744121302002566739337252),(19,130868728892618215167950853),(20,7674638256168252850309),(24,125355601207437),(26,846777897163571333),(32,10846928735012546469897),(37,128450951049373550557331463),(43,126457663250575),(73,15385147562957692182545),(79,7563957791726800871560),(84,389300641935207681905832873525591345864708),(85,3189150858733424164177580376726053472253952017),(87,370272078236985594391291418254612587675654),(96,534853269249033403731272712340),(99,1603340298196131908),(101,136903694655641),(105,7010591510958326538409),(110,10404368998033204142103),(111,15237235799160585879571),(113,1491011),(117,972894631594926228),(121,14942159953224739758086),(127,126455112474729),(137,163423802254450953630540414980),(145,689132662241525788),(154,954851641890349191),(170,163424406791147737239764647940),(190,963870386419851397),(192,37363449434614085240086077478098055104255454494724),(193,3300651863796856685990537217635618789364121604),(194,15827450544176243048456),(195,3136090621464071536648),(217,1040450275608510671),(223,1270082716897075218),(225,1387141674270367764),(229,968389382498336903),(238,129757943029936),(253,136903493353625),(263,15827545123067422515222),(266,711654512695975969),(271,846777347407683732),(277,7969952807730374058131),(294,231980319633811849511895247523618401842687926962634756),(295,548888),(296,222108194734179),(297,224307217989731),(298,1121500773102297223),(311,10773132750418941878276),(312,10773348923201055662084),(313,10773348927599370608644),(323,810742502202318980),(324,1026915284316102788),(325,1026919682362613892),(334,262460819745340580137078677510),(335,3300910509964962717898521519793856967237222404),(345,819750800968704134),(346,1035927981531660455),(347,1035923583082487942),(348,1035927981531652230),(356,136903627808918),(358,10330307299411780313096),(371,164713947582135807846289907431869918658581),(372,815235655193903188),(375,1769972931565568044),(379,8781695134059420057773),(391,13134550210374361653293),(393,126034501461787381667758092),(396,138003206561927),(397,8449626707038779580580),(399,12544614731971680378965),(406,886396201694690895436865437737),(407,108203214755541699464142895),(408,108203214755541699262930991),(409,11437512780695877312527),(411,11363649242107861958661),(413,130870278536229392593764366),(423,71937838568131166416920721),(425,1062977069301235887),(446,207264720527380),(452,1139534964633067667),(453,837769598330101906),(470,1396149973036613654),(474,1396220891536605206),(475,257522661221262928768196198422),(502,468421095859978248),(506,1535796200598241340),(507,130870721258093759498174490),(513,1117020816129425449),(514,574473698252265855907775185030),(530,1949923),(539,138551150149788),(541,136904768659609),(549,448170868064697155577037791257),(558,824258248953725061),(561,6288279922263919320058283168022535),(568,80273342496835),(572,887298196832829572),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(584,11953940565911115702276),(588,125358554316997),(589,116561924366468),(590,125358017388676),(591,125358554259588),(600,2029313002488157380616),(605,126458200178887),(606,117661570228358),(607,126457663250566),(608,126458200121478),(612,206716307046455),(614,8523224525002509721750),(622,31133566412661804285370376),(624,15053020595190753755202),(626,923326993851793540),(627,932334193106534532),(629,1135034664748851407),(630,986377388634980484),(631,119860593524899),(635,468429892288643080),(637,122407650373614628820762655),(640,76171108339870595208839340),(651,76473782525558394936655892),(679,981902380739747986),(686,8412530502476195242009),(696,139103590383803),(723,2793757),(728,127557309161648),(763,13208413748962578186278),(765,15436906723),(767,7221260807318735326679160785797124),(771,16711876713),(773,7969961829224420925593),(774,70427898945374174525563028),(788,1337586683192983560),(794,1121527164670107874),(795,2531609),(796,131404995559591),(828,1135037413527748780),(829,235),(830,7969952822025031950483),(831,1130504673687797908),(835,1639370194458083372),(836,1639378441399271468),(843,9335097462319832735908),(845,1391629878721413128),(846,1035932930072174726),(848,201218077802574),(849,201218077605934),(855,8486475169637500305542),(877,1927607718643515442),(897,1616849445528829960),(903,1837536825943212090),(905,76473265962750964663812252),(906,5132071146352543551684886922543254),(909,1017933926403367090),(914,138004615635100),(929,1751936540138848260),(930,27985092628),(931,1769950938648330244),(932,1787965337157812228),(933,130857723297873),(934,124824173590529663033212935),(935,1823994134176776196),(936,1842008532686258180),(937,7748447747163028619411),(938,1535741218305245192),(939,3514653),(940,1751958533056086060),(941,3547445),(942,124826092160020613624643610),(943,15237542059880044871702),(944,126035017979635242799349786),(945,2150158270771006118234128973406212),(946,3219725),(950,3481873),(951,3547409),(952,14352044320389790793794),(953,103375259109585343207628808),(954,3209981195945246973981),(958,3514649),(959,3547417),(961,3318043),(962,3416349),(963,309516142871316449359024087069),(964,9297848145814540156980),(965,3547421),(966,3514655),(967,3547423),(969,3219749),(970,3252517),(974,3252519),(976,3350823),(979,3449129),(980,3481897),(982,3547433),(983,262472306053458110236139733022),(984,14942340130748496445506),(985,1783483730447679532),(986,1819512527466643500),(987,1842030525603495980),(988,206716307046487),(989,1878068122742439986),(993,1126026365982359730),(995,32644834507279763107266628),(996,18740564052032768300023828),(999,1535784104560877606),(1000,11474343214599618478088),(1004,3547447),(1005,1116994424628510761),(1006,80273342496875),(1007,756685010740740136),(1008,257506036793998641153001570312),(1010,1026900988382969956),(1016,3547457),(1017,954843394345042004),(1019,137452846637246),(1022,3449161),(1023,3481929),(1024,3514697),(1026,1134987379439861884),(1027,963850593599782998),(1028,14610298737421724516418),(1029,819735405523927094),(1030,1035908187637710950),(1031,684627416702812184),(1035,1053947328447479970),(1036,1135011021691650204),(1038,486445941139349540),(1040,3800484190580992409622),(1043,37782916805580179890470932),(1046,1008886589873487968),(1050,810728206269186100),(1052,657604719426961424),(1053,1013428677307007121),(1055,3416421),(1056,3481957),(1059,954848893111279751),(1061,3481959),(1064,1643872141999194156),(1069,126034354072493372836585513),(1072,138548934582325),(1073,1860053724232958002),(1074,51177427936563469212387987540404125700),(1075,68915560935102388437680265),(1076,1117012568181407864),(1077,10957852425724613115940),(1080,3449209),(1081,8449437547608159715461),(1082,16980435134),(1085,9150409303414520447096),(1086,1396163716932059167),(1087,8560329705973257527465),(1089,3416445),(1090,12654997893409333985302),(1091,11437661434118532382758),(1093,76170776073269245562290324),(1099,136903627546777),(1100,1071984270032773325),(1104,120411020517526),(1105,1130504673687732372),(1115,1031423831812808851),(1120,6752269527285920596103),(1121,828761848245551251),(1128,981897982155882520),(1132,1540278906014588953),(1137,7859141737249454194841),(1138,118761685328007),(1147,2040039),(1153,711649014467035166),(1162,972894631593811989),(1164,12101519022650443505689),(1166,8707908163813708038341),(1168,70728949673531531723030678),(1169,136903694672025),(1170,1860043276791889942),(1171,1697904891965882375),(1173,31133566403654604560826376),(1175,13208364209366676987945),(1177,1026939476591943827),(1179,1035953266741813289),(1181,16711999714),(1183,136903493345433),(1184,107598235332395619655786537),(1186,83572547723273),(1191,31435871794170939535032361),(1202,1035926876180766772),(1211,828762947891413139),(1212,129757943226544),(1219,103366442524835),(1223,129757875667113),(1225,139100704653470),(1227,7859141737249454235781),(1229,1540287703248216083),(1230,11806195463339110563857),(1231,544992735825420310),(1233,257522057164172478927826354196),(1234,98966516506685),(1236,1116972980930379896),(1238,1135032458745421929),(1244,981901280825409620),(1251,8523224525002509770911),(1257,1008926177124515936),(1262,1026940575633997924),(1266,4353854987591263395860),(1270,579420320474669516182225436829),(1272,8634103167071704154309),(1274,1540295950659731543),(1275,1540287703919812687),(1276,828761848849604741),(1277,855785096552554646),(1278,6936804533563372576901),(1279,6383316631413488566420),(1280,1265563178176659478),(1281,28412966809682178847457288),(1282,3579060201952221798408),(1283,11363577188362450542617),(1284,3383639),(1285,1013428677374107793),(1286,3383607),(1287,18740379517029239962648584),(1288,292172589650934328110566522900),(1289,292179541232660548004851425302),(1290,131401304367238),(1291,1071984270166614182),(1292,10330568524683647590420),(1293,1949907),(1294,2810137),(1295,136354877857879),(1296,35666780058348179494715409),(1297,1540282755446104086),(1298,11437373172956055117855),(1299,972895731106177177),(1300,56826191963905616159858828),(1301,689133764974657566),(1302,1071986467646464175),(1303,1540278906014588959),(1304,11363464594523139842073),(1305,8634116659177344802952),(1306,108203214782563847118798935),(1307,108203214782563847118823494),(1308,2810197),(1309,148568824826192081376132628492),(1310,1391646373744869408),(1311,188571948974100),(1312,833250051756556328),(1313,9335097462319832539309),(1314,2941271),(1315,2548021),(1316,828762947891486870),(1317,828762948696793238),(1318,3416405),(1319,1139538264443338948),(1320,16980476092),(1321,621503028255454755554388623508),(1322,833250047327371304),(1323,1387138925356941332),(1324,9150274193224595308596),(1325,972895730904801415),(1326,262470492037476332793191841836),(1327,131404123177122),(1328,7932928714643804070023),(1329,959370087072440467),(1330,138549740183592),(1331,6936804533563641110676),(1332,1139538264442929327),(1333,7010591510957722353799),(1334,127005606879398),(1335,6198817625339981004823),(1336,1053947328648847525),(1337,3416373),(1338,833250050884157480),(1339,833258850064728118),(1340,1265544484197122068),(1341,2793781),(1342,1535756613347213332),(1343,3136252766445698842644),(1344,3136252767545411797012),(1345,2924885),(1346,32644834507279763442794516),(1347,31435797993682745161973780),(1348,9334881264245931221140),(1349,16778772591),(1350,3514709),(1351,136904768397481),(1352,725165861937872926),(1353,1044936279962443912),(1354,3210003715043230998548),(1355,3383655),(1356,2941285),(1357,950360688727212182),(1358,1013428677374107801),(1359,8080394567646874615950),(1360,8560118007651766665352),(1361,1062977069368320169),(1362,1139538263033618601),(1363,101166009729078),(1364,138552827191382),(1365,9187433413538822389784),(1366,1121498015665127448),(1367,138552692973652),(1368,2531625),(1369,41210449325424029869817061098728341624),(1370,1337603178216423456),(1371,86871619936289),(1372,10921215642752396894246),(1373,2072814),(1374,169880251301908),(1375,108203214782563847118823511),(1376,10330568524683177787400),(1377,9335106447525834768546),(1378,1387141674270367780),(1379,828762948898160788),(1380,139103523577956),(1381,11437512784544503603238),(1382,62871706505693199774892168),(1383,9335106447525364908189),(1384,123709487784081),(1385,27985092676),(1386,579411555725583813176189960340),(1387,1126024165750956215),(1388,3514711),(1389,2810167),(1390,89464348029142593159110694),(1391,579413369151215735964855189654),(1392,75262642718388286111776792),(1393,1139534965237235890),(1394,186922681409565),(1395,13134536697924198768681),(1396,138548666441752),(1397,11363757346091440709657),(1398,1540282755446259767),(1399,8412562077158187901096),(1400,130857454665901),(1401,136904768676053),(1402,1400671166997774358),(1403,70124486763719268796407943),(1404,1044961022799618212),(1405,138000387637410),(1406,12654997889560707645462),(1407,70126147164355531113824388),(1408,118211593429015),(1409,31435023104310517017395208),(1410,1950076232515354632),(1411,22817841237),(1412,810733700538114069),(1413,188023401275414),(1414,12101519014403300991001),(1415,7010605009111549714582),(1416,1017933926738911410),(1417,1026919676791791668),(1418,1026920776303419446),(1419,846777897297813668),(1420,15975348768584749072392),(1421,8560320698775009263749),(1422,8634116660276118233255),(1423,11363577185613537116185),(1424,8449437548707872874653),(1425,1121496924677243028),(1426,12101532525202183102489),(1427,8633927506343123763357),(1428,2941225),(1429,1949915),(1430,1932101420115869764),(1431,959366236432547868),(1432,31133566489222998084861974),(1433,756695457309204614),(1434,828761849185280148),(1435,7859209291242790887558),(1436,1481701871268839432),(1437,100617461948569),(1438,180875367579668),(1439,1121499673590669476),(1440,92368640614409),(1441,1121500773102297238),(1442,9335097462319832473764),(1443,2793753),(1444,136904768413877),(1445,2810165),(1446,13134550210374361849892),(1447,9187523506980572004504),(1448,1265576372316192790),(1449,3210048751038095368212),(1450,3210048751039303434262),(1451,139103590326429),(1452,15975263202941212065817),(1453,382823562190438420),(1454,18858287124),(1455,22818627669),(1456,6004321182859828938078344638955526),(1457,1396163716931960863),(1458,16980492478),(1459,6715326459403781218327),(1460,1265540635704983572),(1461,1261025489527668741),(1462,968391031027835033),(1463,11437512780696078565398),(1464,138550679707702),(1465,10330415389651463372805),(1466,10920927384338228887560),(1467,62870636653085369849487502),(1468,7674624745369370738828),(1469,10920927384338228887577),(1470,1126024165952250003),(1471,71939720388246405597356177),(1472,1134986279256465449),(1473,136904566972569),(1474,11437512780696078565407),(1475,972895731307700377),(1476,53199193175658590463164552),(1477,15973441695),(1478,76169374120719644240347284),(1479,15973343399),(1480,136904768757975),(1481,972895731307806868),(1482,1400652473018236948),(1483,22818234453),(1484,113260906135695),(1485,10920940892388331929625),(1486,963859941059395735),(1487,6715317451105014849557),(1488,186922681212953),(1489,136904298897592),(1490,136904298913976),(1491,1062975419295621284),(1492,62870636662092569238446216),(1493,2150128559605231334346751075393563),(1494,25692182568133827909287944),(1495,16711999672),(1496,963857191877664901),(1497,120411020517574),(1498,186923755413524),(1499,9150553435095270719608),(1500,23019036692),(1501,4353854987594887249940),(1502,292185285143130405015839358998),(1503,170432557146134),(1504,120410953269398),(1505,896317493198864519),(1506,32644834507279762436161544),(1507,1544791851490902024),(1508,8781695141208258961583),(1509,102265051635858),(1510,7969822193993922060423),(1511,463918596079403028),(1512,65288783476258500376731781),(1513,1607802660835196936),(1514,12581165904211053658180),(1515,85837090770293658451419156),(1516,139104999022653),(1517,123709555335328),(1518,569509848836932697064733999257),(1519,127008761110697),(1520,27649548356),(1521,2924853),(1522,1071983720075149383),(1523,828762948695810071),(1524,7969822190145161576581),(1525,136904701575352),(1526,8523251547150365376687),(1527,136353804632183),(1528,9224218816401206665373),(1529,123709488275606),(1530,13134969046789176180772),(1531,139105000005820),(1532,68010010282024888819695752),(1533,1612345298226176038),(1534,1022420481855627428),(1535,1022418282630906004),(1536,8523224525002509566087),(1537,31435871731106798842986518),(1538,7010550965916021211281),(1539,619027450408347908060094939270),(1540,4353886516640704274454),(1541,1076461478293684399),(1542,1139511873076871343),(1543,828762948898250902),(1544,76473192018133288295506082),(1545,5132071146352543551689834926194838),(1546,108202698242201285109932073),(1547,1017928977191755954),(1548,70728949673533180990472342),(1549,11437512798288398827539),(1550,188023401332823),(1551,6494006103054195196039),(1552,10773348927599706152964),(1553,136904298659993),(1554,1071984270167023814),(1555,7969952822021810364549),(1556,1135007172124975158),(1557,12752093346),(1558,1135033560404377661),(1559,2048063),(1560,127008962437289),(1561,3732416506929978754610264835981447),(1562,1053969317941756063),(1563,1130533264211607716),(1564,1053937981860364447),(1565,8486322015906839584791),(1566,1135032458745126981),(1567,1044962122512498852),(1568,3136252754899148914708),(1569,3136252754899148898312),(1570,3579051193653321211912),(1571,229253879201812),(1572,136903627808952),(1573,2150190453584585897409895756611588),(1574,2072766),(1575,14647012062339038109700),(1576,64079746868077093224218708),(1577,10330320812410021150725),(1578,107598235323386769858469924),(1579,257510268735388608101024530440),(1580,3456776136663793465658928048318557219538911236),(1581,65288783476248604302254213),(1582,968373436358566035),(1583,4624854909797813294788254985568404),(1584,11437512784544503349267),(1585,11437512784544503373843),(1586,10330559504839942021139),(1587,3136194208104395776020),(1588,10330424401798923231249),(1589,136903627448473),(1590,65289927187903518518485139),(1591,129757941997617),(1592,1261024939771871240),(1593,1261030437799796758),(1594,1261055726500126728),(1595,9150553421901131186296),(1597,74960337607122626161082516),(1598,37480722203628425615786028),(1599,1639378441399271473),(1600,2072807),(1601,579424855201029313284707827860),(1602,16980041887),(1603,118761685926023),(1604,1603340298196131876),(1605,7261870196598804012851694345314342),(1606,136904768757913),(1607,229254953082957),(1608,108203214755541699262603271),(1609,7674633752568625479820),(1610,108203214755541699263193167),(1611,1697874653382606856),(1612,36574359943335883099521032),(1613,16778715295),(1614,1819512527466668073),(1615,11437841578103627202598),(1616,127558852673712),(1617,13134568226422474448964),(1618,1556591),(1619,37480722140567033904218156),(1620,1135012121739755550),(1621,12101532530699875459097),(1622,12101532540046328512520),(1623,108312969494662),(1624,1261030437799796756),(1625,3456776136663793465656812243666798028146130948),(1626,16779108542),(1627,89464348029139843910148101),(1628,10367538570177045381128),(1629,257506036793989633953746812936),(1630,824256599485046934),(1631,127558852591782),(1632,2072783),(1633,16980082861),(1634,16980025517),(1635,1139547058992291960),(1636,7637744768021773295756),(1637,127558852821158),(1638,15089819494550180372486),(1639,1044962122311065775),(1640,981902380337037398),(1641,1139539360867590306),(1642,1139547057448984696),(1643,977398225181523992),(1644,2072751),(1645,108207678930658481849253958),(1646,13171443665532405186568),(1647,70124486763723117422649479),(1648,89464348038150891455676424),(1649,118761684787223),(1650,138553766740065),(1651,968375087236817055),(1652,15302434948),(1653,8412688192243149996164),(1654,1121515609998917656),(1655,1261023840260243476),(1656,1139539360129237151),(1657,1139539360733216927),(1658,16980222140),(1659,139103389237426),(1660,626472924144776577593654968482),(1661,10367538578423382589448),(1662,76473782516606729610182818),(1663,65289927304997658451706002),(1664,1396198901773951014),(1665,1130534363924848806),(1666,16711999585),(1667,18858287172),(1668,130857454854342),(1669,2941239),(1670,13245293703768039637030),(1671,544992735355494422),(1672,96218811482271),(1673,8633927506342318432413),(1674,18858418261),(1675,8523368657781697724548),(1676,1139530566855131222),(1677,16778649759),(1678,2072639),(1679,1126028561247125663),(1680,7895918079571503816727),(1681,13134644787616005505101),(1682,9150292209824074612856),(1683,11437512780695877181465),(1684,7424248315671788772765056908181550),(1685,23958560836),(1686,4706088535477877643381044008779910),(1687,4706088538198292787914485678538886),(1688,1396172513025081391),(1689,93696104915636158038458375),(1690,1477290086164463684),(1691,828761849185075237),(1692,1387141674538803236),(1693,1396146123605008409),(1694,1531279404347629573),(1695,131407076188294),(1696,131407277514886),(1697,981886983952621719),(1698,136903627571353),(1699,138549740380200),(1700,76171108312835801694470316),(1701,75566202636138020875944082),(1702,309517654655852341340257353748),(1703,137454591467654),(1704,12101532542245754421256),(1705,1013428127752511641),(1706,1044961021591658672),(1707,972895731106373785),(1708,9297992271997732044824),(1709,118761685434515),(1710,262463237744553761983627837444),(1711,123156577591336),(1712,70126147029240945290018964),(1713,855782345155928198),(1714,68915560935102388437680260),(1715,62870636653085369849487496),(1716,124825944802264998270779430),(1717,1044961022799421613),(1718,1062977070912282788),(1719,16711983288),(1720,1121526065091354820),(1721,52896666541324006669254792),(1722,1540287703718486038),(1723,1612380482732597335),(1724,886422498893990047433943195735),(1725,1531279404347662361),(1726,69520245219352135872135336),(1727,37480722203628425615786021),(1728,103669742959008987713650758),(1729,2393596711475411674350242536931350),(1730,103669742931986839857840166),(1731,8633904989444767056034),(1732,3837377684775725465620),(1733,463926292660912148),(1734,1860051523129098262),(1735,12752134319),(1736,1035925232349929606),(1737,101167351980182),(1738,71939646596753318401589398),(1739,8449437547608159789189),(1740,8412679160296561352741),(1741,2150158272886700134584118252052486),(1742,1031424932129874068),(1743,16711614633),(1744,136903493329049),(1745,1391629878721429524),(1746,18135842874288826065534996),(1747,3579051193653321211926),(1748,1544767661094092820),(1749,7268863942938726662278),(1750,14027448510),(1751,539799589239986660098893299854),(1752,1261061223655587860),(1753,28454854724),(1754,201218077605927),(1755,136904768299161),(1756,16979976351),(1757,2941237),(1758,136903694680233),(1759,136904567087257),(1760,1556655),(1761,855780147206545558),(1762,130306356584580),(1763,16711983320),(1764,1695934),(1765,9334867750697129189524),(1766,16711491737),(1767,1035953272983052388),(1768,8449455562006065258644),(1769,2048231),(1770,118211795476633),(1771,1121523865665077401),(1772,35666521727369953895694356),(1773,84628017489329076144701465),(1774,120411020517511),(1775,16980418748),(1776,16711999704),(1777,68010047279112320812572822),(1778,11363577188362316300317),(1779,70728838966036694736019601),(1780,1040455772629680294),(1781,16711590057),(1782,3210116312180875042841),(1783,136904567431383),(1784,3136252770294190981140),(1785,55616823417926319323906193),(1786,10920940888539705516040),(1787,51177306242105847302383458256748167174),(1788,3837386693624247648276),(1789,9187325324955051303060),(1790,136903627808903),(1791,3468379729263694389268),(1792,1139527267179012228),(1793,13245217146973293191193),(1794,1139538264443338916),(1795,262470492037476332790507159556),(1796,127558852821190),(1797,127558852845766),(1798,8449455565305607004329),(1799,70126147164364328817426564),(1800,136904567095465),(1801,1139523965959733272),(1802,16711876777),(1803,1261025489527685137),(1804,136904768757973),(1805,71335183677961894102401192),(1806,584377824689863841435209760933),(1807,59488916131983744046680402108340305926),(1808,1040457421293019305),(1809,9187437916045448609949),(1810,14905446627756126642217),(1811,981889732597473426),(1812,9335124486663490076834),(1813,15237433991081979469849),(1814,1013428126947401881),(1815,8377402724799867251619418779992086),(1816,70126220951341722831732870),(1817,1400684361607208982),(1818,3468379733113528819743),(1819,36574359943335883099521044),(1820,8783305932520993448434993025302550),(1821,3800484194429417340950),(1822,136903694672053),(1823,118761685704851),(1824,11363649242107862130708),(1825,3800466176179530096665),(1826,8560118009301034123397),(1827,70124486754712069675851909),(1828,2072687),(1829,8301827550826086908040),(1830,10330361346455935025169),(1831,123709554950289),(1832,954848886466486293),(1833,123709554892945),(1834,136904768413865),(1835,16711606441),(1836,20737335316),(1837,824258249356419222),(1838,7969961801733610045575),(1839,247617931981227830882779701269),(1840,5030592243528567713122289458528404),(1841,103915929854108),(1842,846777347407683748),(1843,136904298651801),(1844,119687567288493311217205314),(1845,8449433044008532385925),(1846,9224444022221232767138),(1847,1387155418031472669),(1848,2150158272886700103058918511525892),(1849,841831266569084167773844160541),(1850,7859137233649826865285),(1851,1071983720074371111),(1852,11437373172956055117849),(1853,25300738068),(1854,117661570228361),(1855,1071983720276967590),(1856,89464348029142593159110664),(1857,257522661221262928768196198431),(1858,7969822190145161552008),(1859,93696104915640006664953897),(1860,10330559516384411435016),(1861,1950072384023330824),(1862,9187514495383337869518),(1863,108203214782563847118708787),(1864,89464348038150891925479432),(1865,3837386693624382267433),(1866,65289853400915678338285701),(1867,257522055762161382530610438152),(1868,116561924366485),(1869,55616823422432118175875205),(1870,1697904892972556313),(1871,7969961814929762992278),(1872,7010586999661312336025),(1873,855785096552554662),(1874,623978001639660807331530440857),(1875,2150190453584401461496005454520324),(1876,107598235332395620796637225),(1877,12618104427804050776071),(1878,8783305932520772082984367411355686),(1879,7932991765588678590623),(1880,972895730300870809),(1881,227056064118871),(1882,126457663250599),(1883,1387199398966370354),(1884,3800484190580992671785),(1885,227056064061462),(1886,1328598175166021636),(1887,3991994021096221501340137090413146846458331140),(1888,1878047778421514265),(1889,11474329710398611537961),(1890,11363649245956354228265),(1891,11474329710398745780265),(1892,1062975421309026341),(1893,11437512784544772055078),(1895,1878056575655387161),(1896,32702415023542671729326757736682564768141433520132),(1897,262463237744567271133242507268),(1898,10920940921525658525704),(1899,107598235323386772274356229),(1900,12101532530699741241369),(1901,17613609726801645310645872814238875652),(1902,15089828501747556081668),(1903,855784546662424726),(1904,12101532542245418934342),(1905,15089756444154457636868),(1906,12618969115633971027999),(1907,455616947075850039990990995590),(1908,119989097627488584571437060),(1909,5030592243528567713122289458528392),(1910,229253879078941),(1911,119989023840511190087385094),(1912,27985223765),(1913,2454429081982990209009982887862276),(1914,8296352314547516503262654741233668),(1915,69520245147285744533102742),(1916,569520426900938313425690534038),(1917,1035896090862026780),(1918,186923755413581),(1919,53803323994527478711566364),(1920,544992736295182421),(1921,15973408927),(1922,15503646879),(1923,89464347894028006462652423),(1925,9334872255941728190492),(1927,544992735355641876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753262,get4 s2753262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde464e8d370589 0x94c3a7886306e2 0x168c03b84a70952 0xe9c1f385e309be) (w 0x3c40bf86f705ce 0x20bc225856f0a2a 0x3dc0018d0f0302 0x21b45048f0f020e)) (q (w 0xe3478088790f5a 0xe39f87b90dda 0x19ec6698b5711b5 0xb9e03b8c748303) (w 0x1ee443c877f0006 0xb0461082c28007 0x15bc261818a85db 0x32146a3444b8aae))) (q (q (w 0x13642f147999296 0x1e6447d44d789ae 0x1f8e00181490286 0xdc41cf84311a8d) (w 0x94427085a310c6 0x129c254874f0ea2 0x1bdc3cc83a707ce 0x14544ad894d0dda)) (q (w 0x15b40bf88fb0906 0x1e663768a090ade 0x3c043cc84c318e9 0x41c07888790efe) (w 0x3c3c08188dd01ee 0x21b450487e30ade 0x154c00186ed0f72 0xe3dc886f149a)))) (q (q (q (w 0x258447e8c8512e9 0x20d23f1c73b0f33 0x8940c74c79802a 0x34de2e489749a1f) (w 0x1cec084896b1612 0x31e2001cf0f0006 0xa63cc00b0022 0x9ac1cc40038e7e)) (q (w 0x172446a4d478826 0x3c2646488b31d9b 0x2422786c73b11a9 0x1ed2788c97f1676) (w 0xf445444f1386f2 0xf441e44a898242 0x12242518e069e2b 0x3c6639d89ee9e2f))) (q (q (w 0x18fa609c67b1825 0xf444c54f1b8562 0x17244704f1d91aa 0x3c52790c97f1e3f) (w 0x3c964c58f2386fe 0x19d44314f278e76 0x1e6c5b046778cee 0x98420983989e53)) (q (w 0x8c24381829e57 0x185c2fc89648307 0x130c2538b609e5b 0x17e058805e96c3) (w 0x242a797c65b1c15 0x32fa798c981190a 0x2784799c9e90cb6 0x17244764f358e76))))) (q (q (q (q (w 0x2b3c4774f37939a 0x2fdc30b825d0bf2 0x3cdc79cc67b0d16 0xca41468f350902) (w 0x1c3464e87b30586 0x120c40488630e0e 0x128c25384c31cbe 0x1eb4436810f0dda)) (q (w 0x97c25087b910f2 0x1d3c3a4838f04c2 0x93c023811101fa 0x1ee44378a4d0aa6) (w 0x1e6c43c87ad16c2 0x3f408880470e8e 0x21bc5268553049e 0x17244f748098f72))) (q (q (w 0x43c40489d111e2 0x15a42a984870e76 0x267c376886d1412 0x20263dc886f149a) (w 0x202269cc40f1a71 0x75a404cf0f0006 0x1064185846f03da 0x2d8410982731842)) (q (w 0x1d1c3a7879b0f2e 0x154c011811302aa 0x3644048003049e 0x1e2c3d687f11e1e) (w 0x11c4378a4d10f2 0x1ee44368a090ad2 0x2934583899f0dda 0x60a089c7b910de)))) (q (q (q (w 0x1c8a0c1c4a70986 0x1eca208c70b0822 0x102c20cc2bf051e 0xdcc1c884690826) (w 0xa3c199833a9013 0x1c341268c9d0886 0x154c43184831e2e 0x129c35085551cbe)) (q (w 0x21bc52687d90946 0x1d3c376886d0cee 0x1ee443c875110be 0xcce130826706e6) (w 0x202219dc2951965 0x21e43ad87ad0666 0x1ee443683730cee 0x185a199c7490dda))) (q (q (w 0x172446b46a18e52 0xc12783328e1b 0x295a199c153029a 0x1062404c11104ca) (w 0xe44209840b193a 0xaf4565441986e6 0x1d6c4048332857b 0x242a199c7b910f2)) (q (w 0x19ec49a89d9186a 0x2b0c6dc890c9e6b 0x3cb4350825d0bf2 0x3cb633d8bf70d16) (w 0x1c1c79a84a11e66 0xb0c14683a910c6 0xbfc2a984810986 0x1bb412f82731842)))))) (q (q (q (q (q (w 0x21e43d6815110da 0x1e5c3dc886f149a 0x54c0a6874f04a2 0x130c2a94c21894e) (w 0x6fc4314f33858a 0xb0404a83a903ae 0x11b42a984c30906 0x1e2c0a8846906ba)) (q (w 0x9443a487810ece 0x308479984a70e9e 0x15a41998f0f1de6 0x1eb44378a4d1412) (w 0x21b40a6815310f2 0x93c089899f0f72 0x3ccc1ab86ed0006 0x293443c87ad1842))) (q (q (w 0xc127833310de 0x21b45048569133e 0x6fe37681130f72 0x19dc43187091ce5) (w 0x154c26182ed0752 0x21e43d68251037e 0x3c3c779886f149a 0x5343a787970666)) (q (w 0x267c0a98003049e 0x21b45048569094e 0x2c1c37681130f72 0x44e3dc886f149a) (w 0x3c3c08980230aa5 0x1cfc3dc886f149a 0x6fe02a82b68227 0x1b8435686a5079a)))) (q (q (q (w 0x23c20ebc7330e6a 0x39c2199c9d10b92 0xccc07e8111029e 0x11a62ef85e1021e) (w 0x11b624184a91e2d 0x3f42ef84690ade 0x3ce2234c10f0666 0x17cc34f86ad0c4a)) (q (w 0x97c29486170d92 0xb0c16084d306a2 0x159c0aa8045007e 0x30863458711049e) (w 0x218c3cd838f16c1 0x397c25485a30e8e 0x11a4610856f08da 0x44454b8a09049e))) (q (q (w 0x43c199848101fa 0x278a199c10f1e6e 0x2c2c250846d1e5e 0x12041278c210ade) (w 0xccc2ee85d91e62 0x43c54b8a090aa6 0x3332199c0fd0222 0x11b4270856f029e)) (q (w 0x177c234c0fd0906 0x75c104479b8bc2 0x154a0ebc15f08ae 0x90c0eb89130f36) (w 0x75e08788f513de 0x75c5b0c73f13ad 0x1bb419988d51316 0x293443c87ad049e))))) (q (q (q (q (w 0x20044368a0910de 0x44c78787b910ee 0x321448441d78006 0x8f446b433392fe) (w 0x397e0218f069843 0x15bc022803f0581 0x3c040eb4e5f9cbe 0x39ce3a4885283af)) (q (w 0x3bce12d82590789 0x107e130841f0731 0x144421f82bd09a5 0x20bc2f1870f0a2a) (w 0xcec12988630b46 0x1f6443e841904c2 0x19dc43b88010f5a 0x1d3c66686ed10da))) (q (q (w 0x249c78780fd0e92 0x1d6c404824f06e6 0x75c08987b910f2 0x273a15ec73f0006) (w 0x106219dc8ef0b92 0x295c07e874f0e92 0x19dc49382bd04ce 0x1bb40eb83731012)) (q (w 0x1eb44368003049e 0x75e3dc88790eb6 0xaf62fc86a51cfd 0x13420ebc73b03ad) (w 0x18b220cc4a900d2 0x130c14f470f852a 0x20b214fc56f1616 0xfbc0ea480982c6)))) (q (q (q (w 0x24f466943ef87e6 0x27bc1f9c9850cf6 0x15bc01f84d29cff 0x15ba288c5150a22) (w 0x12a403482ed008a 0x428887b10f2e 0x1160b188048003 0x2cd412b8c1902b2)) (q (w 0x3c741bf8ac710e6 0x25d446a89e11316 0x330463c47b18cf6 0x19ec4b585b50b8a) (w 0x17840008e0698f3 0x1e7c14f4f078bbe 0x13ec00080d90f2e 0x62ef80231e0e))) (q (q (w 0x60678581811e6d 0x93c1f984830001 0x1bb463c80f10f62 0x21b450488790f5a) (w 0x1ec42a988771002 0x1ee44378a4d01e2 0x1aac2778cd28003 0x15ba14fc67b1576)) (q (w 0x8c12781550306 0x1a8412e8cf08307 0x2fdc0c18e5f04be 0x171414f88ff198a) (w 0x3cc424087110666 0x1ec43cc818101f6 0xcca0c0c67b01e2 0x3c43d881810b6a))))))) (q (q (q (q (q (q (w 0x60e78888c88303 0x1bb42a980010301 0x21bc52688790f5a 0xc3dc886d1412) (w 0x1cfc78781d70226 0x278c15e89da8003 0xa7e32d86108303 0x154a199c14d18c1)) (q (w 0xa3414a818108da 0x93c2228b630666 0x21bc52688790fb2 0x21b450481510ade) (w 0x6062ef86ed0f72 0xa3414a82bd13d1 0x15bc02182ec87e7 0x1e4c3a381530526))) (q (q (w 0x1e4e0eb8c7889f7 0xbfc79a825f1e59 0xa3c64e87b5058a 0x1e4443182ed06f2) (w 0x1d443a1874f04a6 0x8c240824f0dda 0x30bc19947998e22 0x1f6437687110f32)) (q (w 0x2c2c25488790f5a 0x130c3dc886d1412 0x1ec66628c348f33 0x168c26f85670f31) (w 0x1b6464f87348f33 0xa54387862b0d3e 0x97468f899298c3 0x10a43948f350c2e)))) (q (q (q (w 0x97c13983a305fe 0xde41d48c9d057e 0x3184129886306e2 0x12040788a97074e) (w 0x1d0c3c8874f0ea2 0x1c44011824f01b2 0x21e43d687d90cf6 0x28242b7815303ae)) (q (w 0xc37687b910da 0xc26f85a30f32 0x1eba26fc1d70226 0x13ec06d86770906) (w 0x1bb426f85e31056 0x75c0898003049e 0x21b450488790f5a 0x240a06dc0230f72))) (q (q (w 0x54277880d0f62 0x17142da80110016 0x8ec0d444df8cf6 0x232448485971152) (w 0x1dcc030807509be 0x14642b7870f026e 0x1bdc06d850d0a2a 0x282437685650aa2)) (q (w 0x21dc400886d152e 0x60478780f10f72 0x1e4c00181130002 0x1ee44378a4d0aa6) (w 0x137e14682bc81b7 0x130c3a1879105da 0x1ee443c87ad0952 0x137c60d44c393c2))))) (q (q (q (q (w 0x21e43ec86ed0986 0x27a2261c9e10f72 0x28242b384c31616 0x1852261c7b910da) (w 0x327415f825f0cb6 0x17e443183790752 0x27844f789e904a6 0x178c2d18c6104a7)) (q (w 0x13ec3a8874f1056 0x130c2b780d902a6 0x1eb43ec824f0dda 0x21b454b8a0910f2) (w 0x120406d81810f72 0x75c0008f0f0046 0x1cba0c0c0030226 0x1d3c35282530e0e))) (q (q (w 0x1c3c06c89e90ea2 0x145428c85110ade 0x1bb424080230302 0x282443c87ad049e) (w 0x21dc400886d152e 0x406d8f0f0f72 0x29342a980030226 0xa7a000c7b910de)) (q (w 0x19ec17e40d98bf2 0x44e33d8ad481b7 0x2b3a0c0c67b0a01 0x19ec59341d78cf6) (w 0xa7e33d8c3484a7 0x205a17ec67b14e1 0x19ec56144c38cf6 0x13ee33d8c3889bf)))) (q (q (q (w 0x3062280c67b1821 0x19ec49045118cf6 0x19de33d8a328bc7 0x42005c67b0015) (w 0x19ec00a40118cf6 0x1dce33d8cd2802b 0x33f23c9c67b19e5 0x19ec64147998cf6)) (q (w 0x205e33d8d128f63 0x27b2415c67b13e1 0x19ec5bf49218cf6 0x27c633d8cf893db) (w 0x38a2519c67b1b0d 0x19ec6f34a718cf6 0x2b3e33d8e6c9587 0x2b7a56ac67b1639))) (q (q (w 0x19ec38a4adf8cf6 0x1c561bc88628cf7 0x1a8c36c8339075d 0xce614a870f0c56) (w 0x24e2404c1591011 0x2c7612c8935057a 0x1c52593c1571009 0x60c4b547158e16)) (q (w 0x2dfe00588348307 0x30464708b3b11ad 0x260cc4430f69 0x3c0415d873b0e7e) (w 0x2c00a880a8003 0xe8412b8a32986b 0x24c43b94c39966a 0x320e00a880498c3)))))) (q (q (q (q (q (w 0x2aea669ccc5053d 0x444064cf18d62 0x13ea679c00b002a 0xc45d4cf988b2) (w 0x198c65f40038002 0x249a689c2a919fb 0x3422493cccd06e6 0x2c2a68fc6a50cc6)) (q (w 0x19a46b04a399472 0x445bf4d6184fa 0x1a3c30c4b7f802a 0x28926c3c66904f2) (w 0x2b7a6f3c8790fb2 0x364a714c15f08ae 0x32543d74d9382be 0xb8a64ac6d50b46))) (q (q (w 0x822736c49b0106 0x115c5258df31ac6 0x1f7a460c8c102be 0x13ea6b1c00b002a) (w 0x11646e04df39a36 0x87a785c4df1e0f 0xe044c94f118a02 0x2ec6d782089e2f)) (q (w 0x297c39b4f2d82ba 0x22fa52fc6e10702 0x23f2798c9610212 0x387a799c8b50212) (w 0x26401d4e1f9922 0x1d44021856e9e6b 0xf441e780028087 0x50c0218c749e73)))) (q (q (q (w 0x15ba021c6ed01ee 0x5445b183331dc6 0x3b8e3d784e1088a 0x320a61fc65f187d) (w 0x17c2641c00b0022 0x171c64185350b36 0x16842ef89130472 0x236447a85151dc6)) (q (w 0x15942a888d50206 0x14564eb86ed0dee 0x12041ed8d611879 0x3cec24185149e77) (w 0x15542a980f10046 0x21b43ec8a4d1412 0x262c3dc887910de 0x1cfc000873b12be))) (q (q (w 0x104c3da451581c6 0x16dc6414f3b8816 0x275c3768ee30a1a 0x11444a380da9e7b) (w 0x320c355873508b2 0x30f46c38f3d0b42 0x21f448984d70b8e 0x249c1b988f5105e)) (q (w 0x262c4ba89d7021e 0x1204011873b12be 0x293450485550aa6 0x21e4437886d0fb2) (w 0x1bb407185150df2 0x138228ac73f0002 0x2372021c7af0086 0x4244b547af883a))))) (q (q (q (q (w 0x94c4fe49279192 0x5bc0b482a1100a 0x115c5258ef3078a 0x177c0214f3d86fe) (w 0x23d479e89130bc2 0x154c69e8103091a 0x1dfc5268a090aaa 0x1ee443c886f10da)) (q (w 0x26ac000895f0e7e 0x10e28a8f390e76 0x12842538d1313d1 0xa342fb89e89a27) (w 0x15bc09b8f27099a 0x344c1bf83a70dda 0x154c40a8a09152e 0x17f402188d5187a))) (q (q (w 0x3ce439d800112be 0x3c478740438a2a 0x10c4f08d9d1a7b 0x439d895f0a2a) (w 0x23043cd89128087 0x23546ac88f50486 0x154c0788109021e 0x21b45268a090aaa)) (q (w 0x10c37c897510de 0x1cec4af89ab13ae 0x1bb439f8515074e 0x171446840438002) (w 0x1cca28acabb0d62 0x37cc48448c1876a 0x356666287111262 0x1862449c22f1125)))) (q (q (q (w 0x3c9e3348f0f8d16 0x21bc52685530902 0x10c465827d0f72 0x1eea79ecf010006) (w 0xe8c3a7825106e2 0x9f421884a9094e 0x23ba128c9cd11d6 0x23b413e84a7187e)) (q (w 0x1bb42d182510b92 0x3c8446c846d11b2 0x282439f80e30086 0x40c01180f110da) (w 0x154c240855501ee 0x3cf43dc886f149a 0x30e2011c0031e02 0x21bc526855501e2))) (q (q (w 0x8c1bf8f390f72 0x946254856e8047 0x168e2f085df1dc5 0x30e612d82570741) (w 0x17d43014ee38f26 0x137c6dc8f169e7b 0x9f461c8dd10742 0x137c15182de9e7f)) (q (w 0x3c03e8bf70cd2 0x22dc79f81251016 0x29544c0871104fa 0x3d061c680011296) (w 0x1cd26e1c4591b85 0xf6c79f4f4388b2 0x2c2c22c8a6e9e7f 0x320435689590e6a)))))))) (q (q (q (q (q (q (q (w 0x255c3888bf709be 0x2b244e64a6f922e 0x3c45378f3f1e8b 0x21b45268a090aaa) (w 0x3c047a087b910de 0x8c02180010e7e 0x28cc526831e94df 0x448b87b910de)) (q (w 0x3c4218fcf3906fe 0x9743b94f3f9872 0x31842da854f19ee 0x15942a88f3f022e) (w 0xc7e18f8f3906fe 0x10c0118a6f0e7e 0x22cc08788bc8047 0x31862e48a6f9612))) (q (q (w 0x11640eb4f41924e 0x3d1e388825d0e6e 0x25844bf810f1e3d 0x1ee44378a4d0aaa) (w 0x3c7e39f80430046 0x10c0e98f011e6d 0x2c1c4764f018e7e 0x154c7808b13021e)) (q (w 0x1ee44378a4d0aaa 0x54c1284f018046 0x8c63c80429e93 0x30844754f4b8e7e) (w 0x172446e4a919522 0x3d3600089551843 0x2fdc79384091d6d 0x3d2c1b9810f1e9a)))) (q (q (q (w 0x1c4439f8f1f1e02 0x120443c875b0086 0x21bc52685550aa6 0x3d042aa4eb78f72) (w 0x3c063dc886f149a 0x1aac2e885bd13a5 0x1e6c3864f1f91d6 0x15542a9810f1e3e)) (q (w 0x21bc4368a4d1412 0x321455d8c790f72 0x3c040bf824f0dda 0x10c0118eb70e7e) (w 0x10e03988b08047 0x30fa386c73b13ad 0x2024288479b84fa 0x2026498827504f6))) (q (q (w 0x10b412984c301a5 0xf22069c37f043e 0x299a10fc259173a 0x299e22a84c304a6) (w 0x29aa5cec2a71e29 0x47c4164a6b82c6 0xda406d4eb7822a 0x53c1284f0186c6)) (q (w 0x252c64288fa829f 0x9f4732425192be 0x114c22680da9e2b 0x3d361a8846e9e97) (w 0x267a7a7c37310f9 0x14843974f518292 0x2b7e2618ade9ea7 0x137c78086ad0d91))))) (q (q (q (q (w 0x1a4439584ff0852 0x9d47324f558e22 0x5400880169eaf 0x2e7c45f4f598016) (w 0x50c3c988fe973f 0x4dc55388bf1316 0x244c0a188d49eb7 0x3d6c1bf8a4b1e22)) (q (w 0x267c69e8137154e 0xe01180030e76 0x22cc08d812b101d 0x1f8e0a187e29a7b) (w 0x8c00188bd133e 0x262c5d08f208007 0x293479c873b117e 0x22f2790c7b910de))) (q (q (w 0xc4cf8f210fc6 0x2352001c73f0046 0x22f445c873b0f26 0x3d444cf8151116a) (w 0x2e72001c0230006 0x10bc1ce47e386fe 0x24c41bf85111012 0x5446ac480987b6)) (q (w 0x267c09b880912fe 0x2026000895513ae 0x35662408d611629 0x35646ce8f3f1879) (w 0x252c18f895e9ab3 0x197c30a431f8002 0x260a790cbff1b3b 0x262c38884a71ba6)))) (q (q (q (w 0x3ce47888d129e73 0x154c40a8a090ad2 0x295455386ed1ab2 0x2012689c1370002) (w 0x14441e482a7198a 0x28242b48f3906fe 0x45c0928555102a 0x2a9c18f8d1301e2)) (q (w 0x4dc00086ed14aa 0x1a2c4ab431f933e 0x370c26f8a51160e 0x245c4af88fb047a) (w 0x344e583890a94ab 0x129c5ff8d9d13d1 0x35662408c3d04fa 0x129c13e8f211875))) (q (q (w 0x356461c87931a26 0x3c42408a5507b6 0x28242aa85530ad2 0x1ee4437886d149a) (w 0x4dc18f83a702a2 0x43768809133e 0x8c39f80030e76 0xc7e63c89748007)) (q (w 0x202626682a914d9 0x1cfc39d8003063d 0x116022898a8007 0x121c4e78e211399) (w 0x15a42508a55894e 0x25fc5268a090aae 0x1be47a8886f10da 0x8c37688c9124e)))))) (q (q (q (q (q (w 0x44aa8003071a 0x2c1c4e64d138e7e 0x43c475843317ee 0x1c443dc886f149a) (w 0xf5409b893115be 0x3566000895512fe 0x25fc6ac8a550aad 0x21bc526800112aa)) (q (w 0x15a439d89d70942 0x1bb43dc886d1412 0xc6898023133e 0x1f47754a558e7e) (w 0x15942a88e611d6e 0x9ac1c84d598dee 0x102c3da426b8826 0xb4465f89ce9b3b))) (q (q (w 0x165c0d484a705ae 0x1bdc2b2855101e2 0x2a44250800112aa 0x21e43ad83731cde) (w 0x2a446ac85550f72 0xdcc0a88e6f11d6 0x2934504856914aa 0x21bc43681370eb6)) (q (w 0x344c3dc899f10f2 0x8c00086ed12aa 0x3132168c0030e7e 0x1cec76642d78986) (w 0x2956610895e933f 0x198c35283690d89 0x129c68f89e89a27 0x374c49c4d1f8942)))) (q (q (q (w 0x29542e48d1e9ab3 0x28242b480010e76 0xb4437687b910da 0x6001810f0046) (w 0x1c442538dd311dd 0x1cec087800111ea 0x1ee44368a090ad2 0x600180230dda)) (q (w 0x30d2001c0111ac5 0x42aa40238022 0x63dc886f149a 0x21fa168c37f0999) (w 0x185243fc4cd0dca 0x12247384a5584be 0x5a40b7882c986b 0x3dc08387509a3f))) (q (q (w 0x38867a58ea09ac7 0x197e155865f05bd 0x3c40878a91034d 0x3d2c58780da9ce3) (w 0x129c5e385689d43 0x21fe331887e8ad3 0x2bdc66f844d05f9 0xc8406d444d94d6)) (q (w 0x9c6184827095ef 0x278a184c3950726 0x21b46e98a97146a 0x19d433986ed0f72) (w 0x439d89ef0e22 0x1ee609b8cbc8003 0xfd6572842307e9 0x3ade0af823d0355))))) (q (q (q (q (w 0x95c48d8b231285 0x2c2c5228bfa9d9b 0x18fe718863e9dd7 0x1fec2684e318cca) (w 0x23cc08188d29e23 0xb6418b84c29e43 0x40c4644f39878a 0x21ec2884f3f91d6)) (q (w 0x10675e80409ea3 0x22d275ecbaf12dd 0x3d5a7adc8d70206 0x9ec7a84f5784a6) (w 0x26a27aec94304ea 0x49408b887b173a 0x3d7e2fa8bc4973b 0xb82051c0a303cd))) (q (q (w 0xdfc5ce4e7d9cfa 0x3d8633286fe973b 0x26a27b1c2791689 0x18f27b2c15702ba) (w 0x16dc4344f678d52 0x17c42e385351ed3 0x1d563aa85569ed7 0xb643ff806109a1)) (q (w 0x2c2c12f828d104a 0x279c25388211dd6 0x1ab41b181810cc6 0x3db624385fd0002) (w 0x60635683630301 0x2fc606d8afb17e1 0x28242ab81070b45 0x1ddc5268c8f141a)))) (q (q (q (w 0x1cc5108c750ef2 0x168e10c8149090e 0x2862510c2451ed5 0x3dc62ab8f6f968e) (w 0x23627b9caf115f5 0x8945ad4f759b0a 0x15541128f6e9eef 0x23cc79088d31edf)) (q (w 0x49479689a89ef3 0x3c847bb4f7b822e 0x3dfe4698f7d91e6 0x39b251cca39160d) (w 0x94c309850506c6 0x4841d28bff1ac2 0x2e3a6b0c66904fa 0x94c1b182db068e))) (q (q (w 0x1444d44b8f9286 0x3c0408d82e305b6 0x2e3c70683a513fa 0x2e3e13e89430cd2) (w 0x1df4736cad90895 0x3e063e987d7149a 0x197c2b784a713cd 0x26a440a807d1412)) (q (w 0x35844458125172e 0x1c7413e89430aa2 0x19a4309465f916e 0x3dec4344f838d16) (w 0x2d7e5268b5e9ef7 0x38345fe8b4501b5 0xb7c171833d09be 0x3e160a68c34968b))))))) (q (q (q (q (q (q (w 0x27dc2708eab0ea1 0x1f44024eab8dea 0x37143094f878106 0x48412983a49f13) (w 0x3e363a48e689f17 0x2c2c26585d91f09 0x3d242538c1d13ee 0x2a345834f498dea)) (q (w 0x180c7c7c8431f0b 0x9f45498b449f23 0x29165228abe9527 0x2afc265869f0e95) (w 0x3a2c414474b894e 0x184c01b8dc4968b 0xa6c1db40378c2a 0x9d406d4dc5895e))) (q (q (w 0x94c1cf83a50702 0x16dc2e380149d17 0x2f565ea85529f27 0x3e5660e8ef11045) (w 0x168c48882391ed5 0x15442cd8a21115e 0x234c7bc89d50aca 0x2f1c46c45a38002)) (q (w 0x1a7c6c08b0a978f 0x17e4397896f12ca 0x13ea6c0c6dd0be6 0x3d741d04d119a22) (w 0xf3c1bf8001173a 0x2e76000898911a6 0x2e726dec5951b79 0x3d5c2614b9d9bd6)))) (q (q (q (w 0x26a415383c508aa 0x34e069811b0256 0x4dc0a18a4b1221 0xdfc4a180d29eaf) (w 0x279a069c001079e 0x18433b8f5d979e 0x23cc7908225030e 0x40bf8f5701a6)) (q (w 0x1dda069c3cf06fe 0x34c4c44ebb9d76 0x28da069cdeb0002 0x19ac5474f97952e) (w 0x34e0698b9c9f33 0x1b840a88d1b1221 0x3e2c1d082f11eda 0x2e7600089430242))) (q (q (w 0x2a5c36d83a917f5 0x2f5440a8a8d0e3e 0x121c2fa8b071472 0x19a433189df13ce) (w 0xea606980010dea 0x2e7474582750301 0x44ef89430242 0x1d2c3408bd48303)) (q (w 0x205454b84870bea 0x1b6e583881b0ffe 0x34d238fc8a31ba5 0xaac3618cbf0a52) (w 0x45c6a689a90d02 0x1a9438f80f1024a 0x206c3ff86db13ce 0x604479841d160e))))) (q (q (q (q (w 0x1bd400089df090e 0x3c0417141818e3a 0x244403e873308a2 0x54409286dd08fe) (w 0x358432f888b006e 0xea40c0827d116e 0x1c744a186f50aa2 0x277a0c0c00101a6)) (q (w 0x6047bc85a3171e 0x34c1d380e30dea 0x1f423f41818002 0x19a45498f830106) (w 0x279a155c27d116e 0x197e51c83a99ba6 0x1b6e38882ab13be 0x8f477185b51ef5))) (q (q (w 0x172436d81511222 0x44f989431eaa 0x1c7e2e488f28db7 0x2e3e00084871bda) (w 0x3c9c01785c50935 0x277c13e86691526 0x154436d88d3171e 0x44ea800113e6)) (q (w 0x279a0c0c0d30302 0x2c2c14684a1197e 0x11145048a0f11b2 0x8e40c689110eee) (w 0x22bc7b5822f00e6 0x166c4ef8a210cd2 0x1bd42b285510b46 0x5244ea83a701c6)))) (q (q (q (w 0x168e00088d31ef2 0x2fda36dc5c71ed1 0x29042d14a9389be 0x406982bb0302) (w 0x3e542f38f488303 0x544488829f13ce 0x206c50487ff0cbe 0xe9c0718b07102a)) (q (w 0xaac4ef80011286 0x27cc3888cc507b6 0x406981810e7a 0x2e3e66088688bcf) (w 0x234c0a48f7f0b7a 0x27cc4a18f550bce 0x406981810e7a 0x121c5ea40d39bd6))) (q (q (w 0x46cf89728303 0x2e7639e896a8bcf 0x25ba69ac0d30bcd 0x25cc4b68a3911ee) (w 0x452088bd0292 0x371420d8c589ac3 0x30ac340843d0e46 0x12042448d870c22)) (q (w 0x293448d89630aa6 0x1bd46c088231106 0x2c2c41487d9177e 0x5244ba866d1ac2) (w 0x22f44b983d712c2 0xaec0008d351482 0x3166069896f01a6 0x31646c0c5f91275)))))) (q (q (q (q (q (w 0x34d41eb89611ac2 0x406989730576 0x36c56a8f6698b3 0x212c74783b095ab) (w 0x2c2c41488250fb2 0x179463c4d358dea 0x31660698c591ac3 0x246c2ee8df311f9)) (q (w 0x290462c8b4e9b8b 0xaec2b285510bce 0x34c00089730cda 0x10f434f8d3481a7) (w 0x2dfa2f3cc4d1576 0x180a62cc5b50b8a 0x20fc3dd8557071e 0x39144d4438f949a))) (q (q (w 0x13341b4838719be 0xaa44a1815f1c42 0x14847808e7c9a6b 0x133443f8385142e) (w 0x9b4540487f8552 0x37b6033818a9503 0x2c9a710c0610315 0x8bc4574b2782ba)) (q (w 0x39f610987869c8b 0x28243be8a8d0895 0x281c225c7c50f9a 0x279a747c1491d17) (w 0x3b8e14682a917f6 0x11ea522ca451839 0x29ec7374f279786 0xdcc7b4cae51eab)))) (q (q (q (w 0x121c51f8c1c9edb 0x3dee19e82b89ef3 0x17747cac4451c69 0x28243ff8f489f37) (w 0xb627a4c8151036 0x1f6473c4f9d84fe 0x214642886869f3f 0xda43168afb1515)) (q (w 0xb8c14682a10786 0x277c334827f05be 0x2c2c412884b1472 0x19dc50f89e7094e) (w 0x20c09b80011286 0x446983d510f6 0x97c6fc89de9517 0xa9c66f82d90cd2))) (q (q (w 0x69c07881151352 0x39f447982431d36 0x2b7c1b4867713ce 0x337e1ea80011286) (w 0x424387031dc5 0x1b3429d849a8e07 0x1c0c4ef868f1b0e 0xf244f382d5094e)) (q (w 0x1f44d48387099a 0xda466f80610106 0x24444a18adf0aa2 0x34c00083d51b26) (w 0x2a2c00089d513e6 0x18ea381c00111a6 0x1a9427586dd097a 0x28e44f386631ba6))))) (q (q (q (q (w 0x2a2e00085650bfa 0x10141718369053d 0x2a2c4ef866904fe 0x250c7b2815d0106) (w 0x154a202c1370002 0x177c5268ad908d2 0x38d43e987d70bc2 0x105c54a8445144a)) (q (w 0x11a4202891088d3 0x27544f989a701a6 0x15945f780011312 0x10140ce8f6a880b) (w 0x26247b688f30486 0x1c0c00089d501a6 0x2c3a202c00111a6 0x14d44344a8b88a2))) (q (q (w 0x210465189e6961f 0x2c1c275881b0cc6 0x277a66fc5fd090e 0x1b243408cdf0d1e) (w 0x3c0436d85eb0d56 0x370c54580db1ed6 0x250c48889d50486 0x2fbc4d384690002)) (q (w 0x26247b688f30aca 0x234c06989f30e06 0x27cc39e84050002 0x114c1e644058002) (w 0x2c2c61889e688a7 0x1ddc7678a0913be 0x22bc11781890ef2 0x4247bb88f31442)))) (q (q (q (w 0x15440bf85650b36 0x14ec34a86cc8e07 0x3d5c65e886905a6 0xda437087170d56) (w 0x115c61587330e6a 0x1c0c09b81431222 0x5fc4a185a31312 0x101400089d501a6)) (q (w 0xb4e00089f30e7a 0xf846de44059cae 0x13ac2db88d08b47 0x128470547038b8e) (w 0x2c2c2b788cd1443 0x110c186824c99bf 0x2efc1c88723087e 0x1f643ad88830762))) (q (q (w 0x1bd466f88291046 0x3f42fe841706e6 0xbc6964bbf8222 0x1a3c24d8d13000a) (w 0x13ec7808d8704f2 0x36a2696cdc31516 0x34b409b8cdf177e 0x38c33685510e06)) (q (w 0x105c1b986f51172 0x22fc7b688b30b8e 0xb4c2d180d31cae 0x260c689829e8e07) (w 0x1b6454286810e96 0x37c43fd88490da6 0x4244c08b151d9e 0x28844c1474b923e))))))))) (q (q (q (q (q (q (q (q (w 0x2ee4510cb0b0ade 0x17cc4248a34977f 0x184c4c1869f1d82 0x1a3c68986c50902) (w 0x13ec1b48d8704f2 0x4245df81371b86 0x260a5dfc74b123e 0x1d2c5df86f11b02)) (q (w 0x3a3a3a5ce570cda 0x424169874b0dea 0x3964503474b81a6 0x34c20b874a977f) (w 0x1bd40848e8a8e97 0x1d2c3814cdf8292 0x22fc37a84688e07 0x34c12788b5080a))) (q (q (w 0x1d2e38182d30b46 0x2882696c2190311 0x28241c98b150da6 0x1de43bb8a731d82) (w 0x23fc0a182190312 0x288620b810919be 0x28826d4c5f31275 0x1c0c3a58a21880a)) (q (w 0x1c0e169866d01a6 0x22cc11c84691169 0x101445f86f51eda 0xb4c2d180d3049e) (w 0x2c1440f474b8e06 0x227c57280731b7b 0x105c0848cdf11c2 0x83472b8239047e)))) (q (q (q (w 0x19b451080d29c6b 0x1c0c3a58e3505a6 0x1f4a381c2d301a6 0x117c3a5ce790e8a) (w 0x42466f8b5b0212 0x395c4c58a218292 0x1c0c2d188d51c6b 0x3952381c2d301a6)) (q (w 0x1bd44c14e7d8cd6 0x2b6c43e4e8b8de2 0x4247474a2f945e 0x3a3e1eb8f6095b7) (w 0x3dc440f845f1f3d 0x4242438cdf0aae 0x8642228a1288bf 0x337e39e89ce9427))) (q (q (w 0x32527abc73d1399 0x1fe426b838f152e 0x18426885690ff6 0x37c46668e71105e) (w 0x11a42fa813702a6 0x121c51c84a706e6 0x23244bf89cf07c2 0x3a2c069841701c6)) (q (w 0x23221c7c2d30e7a 0xf845d744698e7a 0xe3c39e88c909af 0x2e0c464438f85a6) (w 0x19ac37e482f939a 0x325646585991707 0xe3c169873d105d 0x1cf45df897e871f))))) (q (q (q (q (w 0x34c20b838f0212 0x23521c7c4050e06 0x10161c782d31b9a 0xb4c22f8e571315) (w 0x20be0698405071e 0x2d6a4f2c5dd13c9 0x278473e898b0292 0x10140848231105e)) (q (w 0x34c381838f13ae 0x1e7473442d385a6 0x12bc2568e06871f 0x45422689a8880b) (w 0x57c11a8e611d36 0x1774719887c889b 0x2dc06a44ad82a2 0x1e762478a808e07))) (q (q (w 0x15b2417cccd0ea2 0x20c33b4885910a 0x198c43f8a8190f6 0x20545048b0b13ce) (w 0x250c2b284870aae 0x1b641cb487f87aa 0x34741d84bbf950e 0x121c2ab881f0fb2)) (q (w 0x43c38f4e0786e6 0x275416980d31c67 0x17144344e718002 0x21fc4694e9b8b6a) (w 0x381a43fce710002 0x39c443f898917de 0x416980d30aca 0x381e0008e3290ff)))) (q (q (q (w 0x1b0433d83f90e55 0xb6416f83691e02 0x23cc20a8bbf04be 0x13441e580610b92) (w 0x1d6c54b87ff1dc6 0x155c40f88151036 0x4dc4a183d5090e 0x234c4ea8e070ace)) (q (w 0x105438f467b8002 0x121c360c9d51be2 0x381c33d898906e6 0xb4c06989d510fe) (w 0x12bc5aa467b8002 0x1c4432f471f8536 0x1a8a43fc00105a6 0x374c4f38a371a62))) (q (q (w 0x207c40a87d9152e 0x217c270848d0aa6 0x5344178373134e 0x2fbc43f856702a6) (w 0x24443888c851312 0x19ec2ee85db0bb2 0x269c16980d30aca 0x1724169467b8002)) (q (w 0x16d42e28b8e905f 0x44ea82d310ff 0x2ace2cb8ab2971f 0x15942a88e6102b2) (w 0x23cc07883d50bca 0x2efe00080d3021e 0x65c6048677143d 0x13325dfcbbf07aa)))))) (q (q (q (q (q (w 0x202450f44cd94da 0x20261ea8bbf1812 0x2aca536c3d51501 0x287c5368e61022a) (w 0x42b285511776 0x19da08ac3d50bca 0xaa426683d5032e 0xf5408a8bbb143e)) (q (w 0x128467e41159012 0x282450f856b0552 0x23cc57288151776 0x34c0008809022a) (w 0x1c7c43a89e6822b 0x269c07e81110e9e 0x9ac3da8bbb06e6 0x10f421f84430eb6))) (q (q (w 0xdcc2b688851052 0x159408a898917de 0x234c16980d30002 0x4565c7867b0002) (w 0x2d92266c43f1831 0xea233bc6b308b2 0x121c0d480610ad2 0xf545f780010b2e)) (q (w 0x17942b285511cc2 0x3c41698711026e 0x2b7c2198cc28ad3 0x24440a8898914ee) (w 0x43c4798569046a 0x44a182d301a6 0x3de44f34569826e 0x29dc56f86931a26)))) (q (q (q (w 0x202600089431312 0x1d6c1c98d471b39 0x1f4c6988555103e 0x1d3c64089e70e8a) (w 0xdcc0a9814d0f3a 0x269c16980d31012 0x4542b481370002 0x4469867b171e)) (q (w 0x21a435889e6822b 0x2aec2da85c5179e 0x275473882d30002 0x149410445698002) (w 0x14d455286c31e96 0x155233dc6690d16 0x84c0f781d50b4e 0x364c4798911082a))) (q (q (w 0x262453b8e330b92 0x396418445a78002 0x1b04244874f0f2e 0xdcc0a9814d1ce2) (w 0x34c15d85690b4e 0xb4c08a88d3134e 0xb5a184c00113aa 0x27d44f345698d32)) (q (w 0x282455d86b1143e 0x17142aa8869102a 0x1724479810f0b6a 0x37c22d3c00113aa) (w 0x3da447946c18902 0xc242d3479d8b92 0x75a184c2d301a6 0x3d1c7c145a79a36))))) (q (q (q (q (w 0x9fc38886ab17ee 0x1a6452848099eca 0x2a2c0eb80db13eb 0x16f443488091b86) (w 0x3db447982350ba2 0x17744888c851312 0x234c4a182d301a6 0xc24000811513be)) (q (w 0x9e43728f829013 0x29b60af8e291496 0x21ec1a080831f39 0x75c56f8a710542) (w 0x29421a0c9430866 0xd064a183410ad2 0x2a942b6813715bd 0x19a46188529143e))) (q (q (w 0x293450488330bd2 0xd044798ae5102a 0x29dc53689110442 0x250c16980d31312) (w 0x408a89df11a6 0xd4a184c8090612 0xd0621581d71e02 0xd042b88f0103b9)) (q (w 0x16f443486690d16 0x3db447981dd8ba2 0x250c16980d30612 0x456000811513be) (w 0x2752184cc8505a5 0x3dfa1a0c001105e 0xd0418489110286 0xd0608a817f0002)))) (q (q (q (w 0xc2600083091311 0xc24488814316b5 0x45408483410462 0xc26000898901a6) (w 0x27521a0cc851221 0x18dc6ed43538b92 0x15a61b982251cde 0x20262b4835311e5)) (q (w 0x2024417c23116b5 0x416983090292 0x45606981150212 0x17c2184c5dd0681) (w 0xf842cc43418b2a 0x29de1eb870094db 0x2a062da85c50045 0x1d3c424879f1c3d))) (q (q (w 0x9b4569813d028e 0x37e424385f51472 0x1e7e25386f10212 0x25fc540ccc11501) (w 0x2a9616981151cae 0x260a559c1431a59 0x135e72b88bf09ae 0x1bf41eb86651305)) (q (w 0x135c0bf85990e02 0x135e2f285650aa2 0x2b7e72b8dcd117d 0x38c3cf8b831301) (w 0x2b7c0bf859914ee 0x154455285e509ae 0x45406982bb0aca 0x308c7b089ce89af))))))) (q (q (q (q (q (q (w 0x16d428a479f87c2 0x14563cf88cd1192 0x2b4c4248e49157d 0x27323cfc6f5090e) (w 0x2a961f08c231c22 0x2e0e1c6879f1e82 0x22cc30c84150d81 0x1724335869904f2)) (q (w 0x23244658db909f6 0x28bc55288b51172 0x1454253879f1706 0x1a4c27d46c186e6) (w 0x2a9668d81d70e56 0x2e3e45c8b838e22 0x12b46e688b3116a 0x45416986c11eda))) (q (q (w 0x34c26b83730dea 0x524084882e8d83 0x313421e874a9777 0x135c36081090e97) (w 0xe3a169c2d301a6 0x132c60e8e1f0a5a 0x3bc43fd88231092 0x135e12b8f82871f)) (q (w 0x38c4360c0050935 0x97c1468c3f0d2e 0x7234bcb1f0766 0x2bf42b64bbf952e) (w 0x1c7e0a9871e95fb 0x3026133848714fd 0x2d5253eca7d0aa9 0x2762149c2930952)))) (q (q (q (w 0x260260cc6610cce 0x1eb45df4c3f8cce 0x99c3008845107a 0x352a5dfc3730bea) (w 0x1ba2689c01304b6 0x2c4c4a74d2d87fe 0x1b64543494f92da 0x2a1e13384871812)) (q (w 0x30d25a2cb451615 0x27d427d4c0988e6 0x30d6626845909be 0x276c542c4871509) (w 0x28d63788a349a97 0x15447c0844b0d2d 0xdcc08485f90aca 0x381449a444b8dea))) (q (q (w 0x95c12e89170caa 0x212c00e46978c8a 0xdcc13387d50f52 0x1c4c27f86cc9b3b) (w 0x29a44ab47138d16 0x376e13389de94d3 0x155440f8e391029 0x2c7c1388a069be3)) (q (w 0x18dc1cc42718f22 0x381e32b8a869bf3 0x29c2718c6910d99 0x114406d4e338d4a) (w 0x294443a86770d26 0x1a4c18b86c49c73 0x2ea61b28ba89cc3 0xb5a5dfc64b177d))))) (q (q (q (q (w 0x29bc45c8e718866 0x3d066dc81d69dc7 0x1b22538c6b714e1 0x24746b84f479e9a) (w 0x23aa6b8c6670bf2 0x10fc1264f4d844a 0x1f647438d311836 0x29f440f826104ca)) (q (w 0x29f614a83730aaa 0x1a2c38885a714a1 0x386c18a86128b4f 0x1bf41ec85989837) (w 0x1a4c5384f718dfe 0xddc1ba8ed094e3 0xe4c7bfc6d91eef 0x207c40a875b152e))) (q (q (w 0x102413082650aaa 0x1c445388a510a2e 0x266460c8dcf094e 0x159470389db126a) (w 0x2aea6e7c6610c8a 0x3dc47c0ca510d6e 0x3e0e2a885650bca 0x3a4e4778e9311d9)) (q (w 0x3a4c73885bd1a25 0x373c08787111f06 0x3dc433085fb0c8a 0x344e2a885650bca) (w 0x25ba40ec2671039 0x1984689894f929e 0x15942a88f710c8a 0x29f44ec4d138bca)))) (q (q (q (w 0x242c68d81d71c72 0x1bd47b68f9b11da 0x276c49a89810e22 0x20726e7c0e31c0e) (w 0x33e44854e938cae 0x24d44c08f9b189a 0x294434086931d26 0x75c6dc890a9f07)) (q (w 0x24d44c088ed1f36 0x3e4436c83909f3b 0x121c583881f0eb6 0x10247ce865704ce) (w 0x373e7c18dcf021e 0x30745ea8da912dd 0x1a0434988231b8a 0x25b43888a5115a6))) (q (q (w 0x12843e34da99626 0x32fc3e3c5290d02 0xcfc1a186cb0d8a 0x17cc73083f901b6) (w 0x198449d86a510ea 0x25b432b894e9b8b 0x2c4c32b8da91b8a 0x344c6e7891b12da)) (q (w 0x31867338c60929f 0x3dc4538ca7114a1 0x381c5644d139262 0x15942a88d1318c2) (w 0x24c473888ea9593 0x4240878ee31cce 0x2b247a28657150e 0x29443408e929593)))))) (q (q (q (q (q (w 0x223c38e874098c3 0x216c3fd8419199a 0x38c2438c610812 0x195c543894f1592) (w 0xf8a447c94f1e8a 0x19845d786fd0b2a 0x253c4478c78950f 0x1b7448e8610911f)) (q (w 0x2476333868b17ee 0x3e6c47785a71219 0x253e49c89831eda 0xdcc2ee841902a9) (w 0xe4c60e848106ee 0x1d6c50487ff0c32 0x205440d825f04ca 0x155428b8bcf103e))) (q (q (w 0x10ac4c941558ca2 0x247c47085a70833 0x18ac6dd83908857 0x184430c85f304be) (w 0x2a5c4fb83389593 0x207c40a87d91412 0x217c56484810aa6 0xdcc14a871f199a)) (q (w 0x1024333868b0856 0x129c0aa810f01c6 0x3a2c0bf894f0ca2 0x17947b8859901c6) (w 0x199c37e868b0aca 0x154448e87270812 0x2c29280ce82ab 0x186424d8033005e)))) (q (q (q (w 0x145c18b836f04be 0x29bc73186c30d9a 0x16d42e485eb0bda 0x15947b883d90b8a) (w 0x199c37f86fd0d16 0xce62a8891d0e4e 0x43c48485a711d5 0x129c1b98a7d145e)) (q (w 0x24c44e889cf12fe 0x38c1f18e8b0b2a 0x35c42fe81550672 0x199c37f86fd0d16) (w 0x35847b841558aa2 0x2132215c5650aa2 0x1c3c2948481165a 0xc7434f86cd0c32))) (q (q (w 0x169c21a8e61062e 0xfe41db815111fa 0x258414a8c4d087a 0x259437886510856) (w 0x24740aa891b12de 0x223c34586671ae2 0x17d41c741558aa2 0x256437884a71472)) (q (w 0x17947b886450cc2 0x25344ad85650aa2 0x9421c7c3a7090e 0x1c7440f877f1566) (w 0x121c0848557074e 0xe3c4aa8e671176 0x23ec48b8e3884a3 0x3d04128894b1f36))))) (q (q (q (q (w 0x23ec7b688dd122e 0xe3e128894b1f36 0x2562215c6490f3d 0x9444a5842b071e) (w 0x8f42948340871f 0x28bc3fd88fb0996 0x256432484a71de2 0x22ec1c78955150e)) (q (w 0x9444a5837308be 0x80a128c949090e 0x16f40eb8003017a 0x23ec46e81df0ba2) (w 0xdcc2538a2f1eda 0x25641f181a3033a 0x35c46b786fd1296 0x1a2c333891d0672))) (q (q (w 0x252448b825112ae 0x132a0aac55102aa 0x2b74296828d17ca 0x1d3c42b8c9d0d12) (w 0x1ffc3538e5f199a 0x205440d88691412 0x1c742e88b070b7a 0x43c47980fd0222)) (q (w 0x17cc36887ab1c0e 0x195c3028ea913ce 0x1b641c8840b04d6 0x1f34243884315ce) (w 0x99c4f589a71f0a 0x381c08788f306a6 0xe4700871284a3 0x18443098c1b063a)))) (q (q (q (w 0x1a2c32d85f91c36 0x9446ef89de8073 0x2b9473888f284d7 0xc2460e8823149a) (w 0x9ac4f389d51286 0x154412889df0072 0xc260aa897312ba 0x4dc11a81e50355)) (q (w 0x2d54469891111e6 0x2b6c7cd82951eda 0xc244c483e506e6 0x287c253826b0812) (w 0x9444ef803913ce 0x165c4ea897312ba 0xe62b281550aa2 0x196c6b641e58b92))) (q (q (w 0x19442538ed0846b 0x99454b823513ce 0x145c40a825f04c2 0x155436c837706ea) (w 0x269c4f5879d0e4e 0x9ac12889df0d16 0x9464b988f3021e 0x79412886d30f39)) (q (w 0x5544b9895d0072 0x1c41178cba8073 0x7961188dfe82ab 0x10d2128c0650319) (w 0xabc229426b87f2 0xce61b98e6e8613 0x2f220dec5a50379 0x9841c843538d66)))))))) (q (q (q (q (q (q (w 0x3b42d7854e871f 0x3b61c28ad7080e 0xa4a215c0791351 0xdfc73a429382a6) (w 0x117e2c38b8688a7 0x29aa28bc37f1cd5 0xf3c168455787aa 0x165e325894085a3)) (q (w 0x135a199c6f50665 0xc1c65344d784ba 0x169e3788abe8b4b 0x3a322d7c64f1d21) (w 0x195c75445ed8b0a 0x1a263798e868c0b 0x87a368c6f30e1d 0xf54714421f84b6))) (q (q (w 0x1c4e1298bf08e1f 0x44a155c3db0555 0x11d423641139872 0x1c9e1bf8f1688db) (w 0x299a3cec00d1e59 0x11d420247ab879e 0x11d60a08a12880b 0x2bf242bc6f11b05)) (q (w 0x1bd4442488f8dea 0x76133801c910b 0x2aa4a0c6f11de9 0x1bcc65940ab8422) (w 0x93637a824c929f 0x3ae22d3c6490b4d 0x96c52f49f7890e 0x1e76274879c9427)))) (q (q (q (w 0x2d22256c6f50959 0xf7c6114a5f8cba 0x29ae03b8ac094cf 0x3b345538195043d) (w 0x27d4261421f874e 0x115c10f89f10a02 0xe343808c0d1afa 0x159410fc37f07a6)) (q (w 0x2d124facc810072 0x273a53ec0770292 0xed2417c149105e 0x36c43bb8c4d141a) (w 0x39246f843b58292 0x2a1e32582950292 0x1c4455d86ad1525 0x2a4e14a83b51262))) (q (q (w 0x273255fcc351325 0xa541da8a871526 0x264a417ce8b105e 0x39244974a879b72) (w 0x155440a8a971527 0xccc2478eaa9583 0x10f44ab85531dfa 0x30d45268a0d1412)) (q (w 0x23ec3bc8777189a 0x7944f28db10bb2 0x7960a4891712b6 0x2602199c4510f31) (w 0x50c47f8c3513ee 0x279648f8077168a 0x2ab437f89f7187d 0x27961c6898313ca))))) (q (q (q (q (w 0x179477d8225030d 0x1dc0a48a7d105e 0x1e620c3c9e50e3a 0x20be68d84df15de) (w 0x1f645048ee5121a 0x27645da881f102a 0x273c6b789390e22 0x29f646683df1846)) (q (w 0x22e445a8c351195 0x11641994ac19582 0xcce38889351216 0xcca3e7c7cf1769) (w 0x54456083df1ade 0x129c626843d076e 0x29f414a87cf0ca2 0x232c53389cc876f))) (q (q (w 0x2b062228e8294fb 0x61e4f28187076d 0x2d4c4aa82251841 0x14b463e41e583ca) (w 0x2a1418685db0bb2 0x17d46c58f791e92 0x35bc4ab43b7976a 0x1bfc4aa8645076e)) (q (w 0x79445d83df1846 0x256c4ac894b094e 0x27d40718e8b030e 0x61e01c871d1902) (w 0x7961e985990e01 0x34a1dbc51b0c75 0x25c44b783b50c3a 0xed61188b531776)))) (q (q (q (w 0xed61da874b12d5 0x166230ec49b0c31 0xb4c32286fd1502 0x5fc2b28551130a) (w 0x19c433a8d4a8e97 0x39f432289e585a6 0x1d2e3a583d70dfe 0x16641da86650df9)) (q (w 0x5fc2b285510bca 0x199606382d2876b 0x282442088d9098a 0x2ed43aa88151036) (w 0x3cda262c149090e 0xcea3aac96d0ad2 0x5242b4844b179e 0x1d5438e831f0cd6))) (q (q (w 0xc7e3a584c5076a 0xcee1f083d7117d 0x1bfc1dac6450cc9 0x121c5da881b1082) (w 0x13164ed82d28897 0x112c37f8e110c8a 0x179428a433b8676 0xb4c37e86490b32)) (q (w 0x112e2b28551119e 0x112a2b4c64905a5 0xed40c3831f1b6e 0x121c5da881b1082) (w 0x17ac55143b5830e 0x28bc45a868b1be6 0x32542f28515094e 0x232c38883730dfa)))))) (q (q (q (q (q (w 0x15441f088bd1172 0xcec28ac6ff0aca 0xc7e1da8187063e 0xc7c322866b0989) (w 0x63a18fc187076a 0x279219dc22f00e6 0xc7c54786450cd6 0x291c3444187830e)) (q (w 0x2a5c3d4801c863f 0xed61f08700803b 0xf32262c4c31855 0x2eec40446658dc2) (w 0x8645ad474b830e 0x262464289110286 0x61c4b988d30e96 0x97c0418aa08e97))) (q (q (w 0xdc41c383971352 0x1c3c525875b0aae 0x2b9420a881f08ae 0x15942a8844d11e6) (w 0x45432289731286 0xe41ea818713d6 0x279a226c74b02be 0xf5432286491a6a)) (q (w 0x171433d88688aaf 0x8f42ab89df0b6a 0x1d2c4a1815f089a 0x61c4f58039022a) (w 0x320432489e682bf 0x61c4f58039022a 0x7764a181dc889b 0x23cc22689df0072)))) (q (q (q (w 0x25cc0af89891eda 0x19241d4415f830e 0x279c5dc8c1c8753 0x277c4c480391862) (w 0x27542ee8f95089a 0x61c4b9815f1222 0x3a820afc18710fe 0x126a226cf4b180a)) (q (w 0x8d430882850a06 0x155e345865b0bf2 0x19ee40f8ead1029 0x277c4888f0b17ed) (w 0x194414a87cf1582 0x250c6e989e7094e 0x57c66a89890e22 0x19244ef470f830e))) (q (q (w 0x234c66982ab13ce 0x250c0a881491222 0x3d723a5ccd51312 0x257408a874b1ba6) (w 0x57c0c389eb0e1e 0x2bbc57b415f8e22 0x3034280839d14a2 0x1d7c3bb418787a2)) (q (w 0x1d560e282048e1f 0x1d7e1ae8e53115d 0x22ca0c3c37f030d 0x2d523e7c22d0462) (w 0x52437a8f750db2 0x21fe14a8eea9013 0x260a4f2c85b0f49 0x38f46f08c3f13ee))))) (w 0x15442b285990dfa 0x13eb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,981897982156013608),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,1052373858783932617113202999337),(17,981897982156128310),(19,130868728892618215167950853),(20,7674638256168252850309),(24,125355601207437),(26,846777897163571333),(27,8560320698774942154901),(28,9334863241596990316629),(32,1338772745269375909794621639671812),(33,1134986279256268809),(34,76167972019532010070442038),(37,128450951049373550557331463),(43,126457663250575),(47,59847953106111429574983815),(73,15385147562957692182545),(79,7563957791726800871560),(81,56825896815999337094086789),(84,389300641935207681905832873525591345864708),(85,389300641935232441916208542080267184160785),(87,370272078236985594391291418254612587675654),(96,534853269249033403731272712340),(99,1603340298196131908),(101,136903694655641),(105,6235476935654773530676),(108,129757876101316),(109,102266259734690),(110,10404368998033204142103),(111,15237235799160585879571),(113,1491011),(117,972894631594926228),(118,619038331847659695132846284983),(121,14942159953224739758086),(127,126455112474729),(137,6789226077373397647508),(138,9150346227178059522133),(145,689132662241525788),(154,954851641890349191),(167,1540295949585473543),(170,31433842382078812268691473),(175,1139476682261569556),(190,963870386419851397),(192,486445941139456085),(193,8264573720276410548248),(194,15827450544176243048456),(195,76472970630181155742433433),(217,1040450275608510671),(222,10404391531424638009371),(223,1035923583082487951),(225,1387141674270367764),(229,968389382498336903),(235,1139514621251829917),(238,9335169519910045065336),(242,75263897376242568776818840),(253,136903493353625),(263,15827545123067422515222),(266,711654512695975969),(271,626472923997139574609195368568),(277,7969952807730374058131),(282,129757876101284),(294,28317776298909169624835092882556359134184931999748),(295,548888),(296,10330361346455935041543),(297,851279847053607069),(298,1121500773102297223),(309,860291444757594268),(311,10773132750418941878276),(312,7870337527507329603326250598998020),(313,10773348927599370608644),(323,810742502202318980),(324,1026915284316102788),(325,1026919682362613892),(329,391843407506776071),(334,262460819745340580137078677510),(335,127005137059999),(341,1139536611954204825),(345,819750800968704134),(346,1035927981531660455),(347,1035923583082487942),(348,1035927981531652230),(350,15504023718),(356,136903627808918),(358,10330307299411780313096),(360,1040432131384615062),(361,761166618121920597),(363,139100503244962),(371,1261055727171264537),(372,815235655193903188),(374,6004316231099598000573751083728900),(375,1769972931565568044),(379,8781695134059420057773),(382,105015844151461),(388,8523220018653901873302),(391,13134550210374361653293),(393,126034501461787381667758092),(396,138003206561927),(397,8449626707038779580580),(399,11400551742402673942569),(406,886396201694690895436865437737),(407,108203214755541699464142895),(408,108203214755541699262930991),(409,9335079427027581567006),(411,11363649242107861958661),(412,1387155418165714973),(413,153933305774097),(416,1121520016233332889),(423,71937838568131166416920721),(425,1044962122512392367),(446,207264720527380),(452,1139534964633067667),(453,837769598330101906),(455,11363464594523139973161),(468,1126036254338392165),(470,1396149973036613654),(474,136903694557337),(475,8781695141208057848015),(502,468421095859978248),(503,10478016374284734406676),(505,9298190405637694103591),(506,4612235516961259692061),(507,130870721258093759498174490),(513,1117020816129425449),(514,262474421489161483201370275844),(520,1711436585125765149),(524,1139514621788668061),(527,11363433064927097757716),(530,1949923),(533,74959046177398833338679416),(539,138551150149788),(541,136904768659609),(549,5132066193987369958383634837315608),(550,453138044166158352911577563281),(553,959367338091946117),(558,824258248953725061),(559,118211795673241),(561,6288279922263919320058283168022535),(564,123155503882264),(566,32039855025580842439712786),(568,80273342496835),(570,4353814437603907461145),(572,887298196832829572),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(584,11953940565911115702276),(588,125358554316997),(589,116561924366468),(590,125358017388676),(591,125358554259588),(598,436896996302143519),(600,2029313002488157380616),(605,126458200178887),(606,117661570228358),(607,126457663250566),(608,126458200121478),(609,105015642783906),(610,12282331298),(612,206716307046455),(614,1819512527802261548),(619,139103590228131),(622,31133566412661804285370376),(623,1139514621721690274),(624,15053020595190753755202),(626,923326993851793540),(627,932334193106534532),(629,1135034664748851407),(630,986377388634980484),(631,119860593524899),(635,468429892288643080),(637,95669055668383),(640,9334903782793958301858),(648,6789226077374270161046),(650,42041886261147859872267471724017541144),(651,1031424932129742981),(679,981902380739747986),(683,1139537714687410357),(686,8412530502476195242009),(692,6235476935105957257301),(696,139103590383803),(715,13134545706772720951337),(721,136904298537113),(722,4575283464424686755886),(723,1612349146651205719),(727,89464975227449398050234376),(728,127557309161648),(753,6789226075725002719382),(755,9334520932288967401494),(758,1121522765482598606),(763,13208413748962578186278),(765,15436906723),(767,7221260807318735326679160785797124),(770,13134545706773861802025),(771,16711876713),(773,7969961829224420925593),(774,70427898945374174525563028),(782,71335183677954199131553924),(788,1337586683192983560),(794,1121527164670107874),(795,2531609),(796,131404995559591),(799,8560329705974331129990),(815,75567013851462369817567254),(818,1130507972356915350),(827,139103724495007),(828,1135037413527748780),(829,844310773941694655622130622502),(830,7969952822025031950483),(831,1130504673687797908),(835,1639370194458083372),(836,11437445230550093045801),(843,1139503075641204841),(845,1391629878721413128),(846,1035932930072174726),(848,9335083949869669785764),(849,201218077605934),(855,8486475169637500305542),(864,116561924366471),(872,108202919607636518030991401),(877,1117016416471720056),(897,62871780364728738858016904),(902,138553498476640),(903,10367601624420723245078),(905,6678505075586893078685),(906,15237573619715274137655),(909,1017933926403367090),(911,463918594066366471),(914,138004615635100),(915,139100369084574),(929,1751936540138848260),(930,27985092628),(931,1769950938648330244),(932,1787965337157812228),(933,626472619957701055105416749079),(934,124824173590529663033212935),(935,1823994134176776196),(936,1842008532686258180),(937,7748447747163028619411),(938,8080529676185585819798),(939,3514653),(940,1751958533056086060),(941,3547445),(942,124826092160020613624643610),(943,74961702823801818335027241),(944,126035017979635242799349786),(945,2150158270771006118234128973406212),(946,3219725),(950,3481873),(951,3547409),(952,14352044320389790793794),(953,139100503318690),(954,3209981195945246973981),(958,3514649),(959,3547417),(961,3318043),(962,3416349),(963,309516142871316449359024087069),(964,9297848145814540156980),(965,3547421),(966,3514655),(967,3547423),(969,139100368945311),(970,3252517),(972,9335178503470605254818),(973,1040457421158785193),(974,7637672709877778292871),(975,76468395477318919682433079),(976,3350823),(979,3449129),(980,3481897),(981,57732960210173972947640468),(982,3547433),(983,756690507694317608),(984,68916815471344631917691028),(985,1783483730447679532),(986,1819512527466643500),(987,1842030525603495980),(988,824256599485046807),(989,1878068122742439986),(993,1126026365982359730),(995,71636566447463096424087620),(996,18740564052032768300023828),(999,85772108308513),(1000,11474343214599618478088),(1004,3547447),(1005,1116994424628510761),(1006,80273342496875),(1007,756685010740740136),(1008,257506036793998641153001570312),(1009,6752323575429251383431),(1010,1026900988382969956),(1016,3547457),(1017,954843394345042004),(1019,137452846637246),(1022,3449161),(1023,3481929),(1024,3514697),(1026,1134987379439861884),(1027,963850593599782998),(1028,31435871731111196889497625),(1029,819735405523927094),(1030,1035908187637710950),(1031,684627416702812184),(1035,851279846248276125),(1036,1135011021691650204),(1038,3984965149813551570985),(1040,3800484190580992409622),(1043,37782916805580179890470932),(1045,1026940575633998021),(1046,1008886589873487968),(1047,626473226154672392882445631647),(1050,810728206269186100),(1052,657604719426961424),(1053,1013428677307007121),(1055,3416421),(1056,3481957),(1059,954848893111279751),(1061,3481959),(1064,32947139744644019507281964),(1067,272378244514564324466885181462),(1069,126034354072493372836585513),(1072,138548934582325),(1073,1860053724232958002),(1074,51177427936563469212387987540404125700),(1075,68915560935102388437680265),(1076,1117012568181407864),(1077,10957852425724613115940),(1080,3449209),(1081,8449437547608159715461),(1082,16980435134),(1085,9150409303414520447096),(1086,1396163716932059167),(1087,3800484190578979184662),(1089,3416445),(1090,3468379733113528795158),(1091,11437661434118532382758),(1093,76170776073269245562290324),(1095,3468379729264902455318),(1097,702640708921819161),(1099,136903627546777),(1100,1071984270032773325),(1104,120411020517526),(1105,1130504673687732372),(1115,1031423831812808851),(1120,1396253327129624598),(1121,828761848245551251),(1128,981897982155882520),(1132,1540278906014588953),(1137,7859141737249454194841),(1138,118761685328007),(1147,2040039),(1153,711649014467035166),(1162,972894631593811989),(1164,12101519022650443505689),(1166,1139547610292060348),(1168,64382089111547529435299997),(1169,136903694672025),(1170,1860043276791889942),(1171,8264952076524132671509),(1173,31133566403654604560826376),(1175,13208364209366676987945),(1177,1026939476591943827),(1179,1035953266741813289),(1181,16711999714),(1183,136903493345433),(1184,1012738319093439244299231444996),(1186,83572547723273),(1191,421967749342159458715783104809592705564676),(1202,1035926876180766772),(1211,828762947891413139),(1212,129757943226544),(1219,103366442524835),(1223,129757875667113),(1225,139100704653470),(1227,7859141737249454235781),(1229,1540287703248216083),(1230,11806195463339110563857),(1231,1013396238022680600),(1233,257522057164172478927826354196),(1234,98966516506685),(1236,1116972980930379896),(1238,1135032458745421929),(1244,981901280825409620),(1251,8523224525002509770911),(1257,1008926177124515936),(1262,1026940575633997924),(1266,89766579484054497595400233),(1270,8781695128559378751633),(1272,76473745596095335159365794),(1274,616561846088423745794225913897),(1275,463926292795531305),(1276,828761848849604741),(1277,855785096552554646),(1278,6936804533563372576901),(1279,6383316631413488566420),(1280,1265563178176659478),(1281,28412966809682178847457288),(1282,3579060201952221798408),(1283,11363577188362450542617),(1284,3383639),(1285,1013428677374107793),(1286,3383607),(1287,18740379517029239962648584),(1288,292172589650934328110566522900),(1289,104465752809644),(1290,131401304367238),(1291,1071984270166614182),(1292,10330568524683647590420),(1293,1949907),(1294,2810137),(1295,136354877857879),(1296,391859900516835353),(1297,1540282755446104086),(1298,11437373172956055117855),(1299,972895731106177177),(1300,56826191963905616159858828),(1301,689133764974657566),(1302,1071986467646464175),(1303,391851654179602463),(1304,11363464594523139842073),(1305,828762948696899746),(1306,13208364209916567371863),(1307,108203214782563847118823494),(1308,463926292795531286),(1309,148568824826192081376132628492),(1310,1391646373744869408),(1311,188571948974100),(1312,833250051756556328),(1313,9335097462319832539309),(1314,35667370430758769629315159),(1316,828762947891486870),(1317,828762948696793238),(1318,3416405),(1319,1139538264443338948),(1320,16980476092),(1321,621503028255454755554388623508),(1322,1044961022799544357),(1323,1387138925356941332),(1324,9150274193224595308596),(1325,972895730904801415),(1326,262470492037476332793191841836),(1327,1121523316177690805),(1328,7932928714643804070023),(1329,959370087072440467),(1330,138549740183592),(1331,136904298635417),(1332,76473118172605249491861544),(1333,10330568524684251570196),(1334,75263897389754469116747945),(1335,810733705034899477),(1336,1139538811447337122),(1337,3416373),(1338,833250050884157480),(1339,136903694672041),(1340,1265544484197122068),(1341,2793781),(1342,9187505468934911164440),(1343,3136252766445698842644),(1345,2924885),(1347,139100704653487),(1348,1139511323186667673),(1349,842261101920100502),(1350,3514709),(1351,136904768397481),(1352,725163659088871452),(1353,13209008224113390968873),(1354,3210003715043230998548),(1355,3383655),(1356,2941285),(1357,950360688727212182),(1358,1013428677374107801),(1359,8080394567646874615950),(1362,1139548155551146141),(1363,101166009729078),(1364,138552827191382),(1365,9187433413538822389784),(1366,1121498015665127448),(1367,138552692973652),(1368,2531625),(1369,1261055726500126740),(1370,1337603178216423456),(1371,86871619936289),(1372,10921215642752396894246),(1373,2072814),(1374,169880251301908),(1375,9335083927878497640610),(1376,31435871731111196889497631),(1377,6678518580888015708305),(1378,1387141674270367780),(1379,828762948898160788),(1381,11437512784544503603238),(1382,62871706505693199774892168),(1383,1126030761008660642),(1384,123709487784081),(1385,27985092676),(1386,70126220951326327857029282),(1388,3514711),(1390,89464348029142593159110694),(1391,136900539498520),(1392,75262642718388286111776792),(1393,1139534965237235890),(1394,186922681409565),(1395,13134536697924198768681),(1396,138548666441752),(1397,11363757346091440709657),(1398,1540282755446259767),(1399,8412562077158187901096),(1400,130857454665901),(1401,136904768676053),(1402,1400671166997774358),(1404,1044961022799618212),(1405,138000387637410),(1407,70126147164355531113824388),(1408,118211593429015),(1409,31435023104310517017395208),(1410,1950076232515354632),(1411,22817841237),(1412,810733700538114069),(1413,188023401275414),(1414,12101519014403300991001),(1415,9150598490336890814584),(1416,1017933926738911410),(1417,1026919676791791668),(1418,1026920776303419446),(1419,846777897297813668),(1420,15975348768584749072392),(1421,8560320698775009263749),(1422,10939580516),(1423,11363577185613537116185),(1424,8449437548707872874653),(1425,1121496924677243028),(1426,12101532525202183102489),(1427,9297875169613139968124),(1428,2941225),(1429,1949915),(1431,959366236432547868),(1432,31133566489222998084861974),(1433,756695457309204614),(1434,828761849185280148),(1435,7859209291242790887558),(1436,1481701871268839432),(1437,100617461948569),(1438,180875367579668),(1439,1121499673590669476),(1440,92368640614409),(1441,1121500773102297238),(1443,2793753),(1444,136904768413877),(1445,2810165),(1446,13134550210374361849892),(1447,9187523506980572004504),(1448,1265576372316192790),(1450,3210048751039303434262),(1451,139103590326429),(1452,15975263202941212065817),(1453,382823562190438420),(1454,18858287124),(1455,27986010197),(1456,138553498501241),(1457,1396163716931960863),(1458,16980492478),(1459,6715326459403781218327),(1460,1265540635704983572),(1461,1261025489527668741),(1462,968391031027835033),(1463,11437512780696078565398),(1464,138550679707702),(1465,10330415389651463372805),(1466,10920927384338228887560),(1467,62870636653085369849487502),(1468,7674624745369370738828),(1469,10920927384338228887577),(1470,1126024165952250003),(1471,981897982156111924),(1472,1134986279256465449),(1473,139099093852317),(1474,11437512780696078565407),(1476,53199193175658590463164552),(1477,15973441695),(1478,76169374120719644240347284),(1479,1139498127436480536),(1480,136904768757975),(1481,972895731307806868),(1482,1400652473018236948),(1483,22818234453),(1484,113260906135695),(1485,10920940892388331929625),(1486,123157382930484),(1487,6715317487940734992405),(1488,186922681212953),(1489,136904298897592),(1490,136904298913976),(1491,1062975419295621284),(1492,7674633752569565028488),(1493,2150128559605231334346751075393563),(1494,25692182568133827909287944),(1495,16711999672),(1496,963857191877664901),(1497,120411020517574),(1498,186923755413524),(1499,9150553435095270719608),(1502,292185285143130405015839358998),(1503,3984960646211910934569),(1504,120410953269398),(1505,896317493198864519),(1506,32644834507279762436161544),(1507,31435281358738545006813192),(1508,8781695141208258961583),(1509,102265051635858),(1510,7969822193993922060423),(1511,463918596079403028),(1512,65288783476258500376731781),(1513,1607802660835196936),(1514,3984965149814424248388),(1515,85837090770293658451419156),(1516,139104999022653),(1517,123709555335328),(1518,569509848836932697064733999257),(1519,127008761110697),(1520,27649548356),(1521,2924853),(1522,1071983720075149383),(1523,828762948695810071),(1524,7969822190145161576581),(1525,136904701575352),(1526,8523251547150365376687),(1527,136353804632183),(1529,123709488275606),(1530,13134969046789176180772),(1531,139105000005820),(1532,68010010282024888819695752),(1533,1612345298226176038),(1534,1022420481855627428),(1535,1022418282630906004),(1536,8523224525002509566087),(1537,31435871731106798842986518),(1539,619027450408347908060094939270),(1540,32039855016569794759639046),(1541,1076461478293684399),(1543,828762948898250902),(1544,6678424000340991131676),(1545,626473526762809314453939830934),(1546,108202698242201285109932073),(1547,1017928977191755954),(1548,136904834859108),(1549,71335183677961894102442152),(1550,188023401332823),(1551,6494006103054195196039),(1553,136904298659993),(1554,1071984270167023814),(1555,7969952822021810364549),(1556,1135007172124975158),(1557,12752093346),(1558,1135033560404377661),(1559,2048063),(1561,3732416506929978754610264835981447),(1562,1139536611954147487),(1563,1130533264211607716),(1564,101167217795220),(1565,8486322015906839584791),(1566,1135032458745126981),(1568,3136252754899148914708),(1569,3136252754899148898312),(1570,3579051193653321211912),(1571,229253879201812),(1572,136903627808952),(1573,2150190453584585897409895756611588),(1574,2072766),(1575,14647012062339038109700),(1576,64079746868077093224218708),(1577,10330320812410021150725),(1578,107598235323386769858469924),(1579,257510268735388608101024530440),(1580,1139534414608760884),(1581,65288783476248604302254213),(1582,968373436358566035),(1583,4624854909797813294788254985568404),(1585,11437512784544503373843),(1586,10330559504839942021139),(1587,3136194208104395776020),(1588,10330424401798923231249),(1589,136903627448473),(1590,65289927187903518518485139),(1591,129757941997617),(1592,1261024939771871240),(1593,1261030437799796758),(1594,1261055726500126728),(1595,9150553421901131186296),(1597,74960337607122626161082516),(1598,37480722203628425615786028),(1599,1639378441399271473),(1600,2072807),(1601,1135026966690889852),(1602,16980041887),(1603,118761685926023),(1604,1603340298196131876),(1605,7261870196598804012851694345314342),(1606,136904768757913),(1607,229254953082957),(1608,108203214755541699262603271),(1609,7674633752568625479820),(1611,1697874653382606856),(1612,36574359943335883099521032),(1613,16778715295),(1614,1819512527466668073),(1615,11437841578103627202598),(1616,127558852673712),(1617,13134568226422474448964),(1618,1556591),(1620,1135012121739755550),(1621,12101532530699875459097),(1622,12101532540046328512520),(1623,108312969494662),(1624,1261030437799796756),(1626,16779108542),(1627,89464348029139843910148101),(1628,10367538570177045381128),(1629,257506036793989633953746812936),(1630,824256599485046934),(1631,127558852591782),(1632,2072783),(1633,16980082861),(1634,16980025517),(1635,1139547058992291960),(1636,7637744768021773295756),(1637,127558852821158),(1639,1044962122311065775),(1640,981902380337037398),(1641,1139537711465775263),(1642,1139547057448984696),(1643,977398225181523992),(1644,2072751),(1645,108207678930658481849253958),(1646,13171443665532405186568),(1647,126458870603878),(1648,89464348038150891455676424),(1649,118761684787223),(1650,138553766740065),(1651,968375087236817055),(1652,15302434948),(1653,8412688192243149996164),(1654,1121515609998917656),(1655,1261023840260243476),(1656,16980435151),(1657,1035947774888738918),(1658,16980222140),(1659,139103389237426),(1660,105014904504479),(1661,10367538578423382589448),(1662,127006881947814),(1663,65289927304997658451706002),(1664,1396198901773951014),(1665,1130534363924848806),(1666,16711999585),(1667,18858287172),(1668,130857454854342),(1669,2941239),(1670,13245293703768039637030),(1671,1261023840260227080),(1672,11544051871),(1674,18858418261),(1675,8523368657781697724548),(1676,1139530566855131222),(1678,2072639),(1679,8264965591174996852832),(1680,7895918079571503816727),(1681,13134644787616005505101),(1682,9150292209824074612856),(1683,11437512780695877181465),(1684,7424248315671788772765056908181550),(1685,23958560836),(1686,1126024165750988987),(1687,4706088538198292787914485678538886),(1688,1396172513025081391),(1689,93696104915636158038458375),(1691,1013408882741968948),(1692,1387177408666705956),(1693,1396146123605008409),(1694,6678405983748827086872),(1695,131407076188294),(1696,131407277514886),(1697,981886983952621719),(1698,136903627571353),(1699,1387164214124453908),(1700,76171108312835801694470316),(1702,309517654655852341340257353748),(1703,137454591467654),(1704,12101532542245754421256),(1705,1013428127752511641),(1706,1044961021591658672),(1707,972895731106373785),(1708,16778551398),(1709,118761685434515),(1710,262463237744553761983627837444),(1711,123156577591336),(1713,15089819494548301324294),(1714,68915560935102388437680260),(1715,62870636653085369849487496),(1716,124825944802264998270779430),(1717,1044961022799421613),(1719,16711983288),(1721,52896666541324006669254792),(1722,1540287703718486038),(1723,1612380482732597335),(1724,886422498893990047433943195735),(1725,1531279404347662361),(1726,69520245219352135872135336),(1727,37480722203628425615786021),(1728,16711999717),(1730,103669742931986839857840166),(1731,125907236135081),(1732,3837377684775725465620),(1733,463926292660912148),(1734,1860051523129098262),(1735,12752134319),(1736,1035925232349929606),(1737,101167351980185),(1738,71939646596753318401589398),(1739,8449437547608159789189),(1740,8412679160296561352741),(1741,2150158272886700134584118252052486),(1742,11474338740137988890665),(1743,16711614633),(1744,136903493329049),(1745,1391629878721429524),(1746,18135842874288826065534996),(1747,3579051193653321211926),(1749,7268863942938726662278),(1750,14027448510),(1751,539799589239986660098893299854),(1752,1261061223655587860),(1753,28454854724),(1754,201218077605927),(1756,16979976351),(1757,2941237),(1758,1535745066797269000),(1759,136904567087257),(1760,1556655),(1761,96218006151318),(1763,16711983320),(1764,1695934),(1765,9334867750697129189524),(1766,16711491737),(1768,8449455562006065258644),(1769,2048231),(1770,118211795476633),(1771,1121523865665077401),(1772,35666521727369953895694356),(1773,9150611947249232846885),(1774,120411020517511),(1775,16980418748),(1776,16711999704),(1777,68010047279112320812572822),(1778,11363577188362316300317),(1779,13909236878833135034399),(1780,1040455772629680294),(1781,16711590057),(1782,1261021641035644935),(1783,136904567431383),(1785,137450497523871),(1786,10920940888539705516040),(1787,51177306242105847302383458256748167174),(1788,1265544484197007380),(1789,9187325324955051303060),(1790,136903627808903),(1793,13245217146973293191193),(1794,1139538264443338916),(1795,454910295165706260),(1796,127558852821190),(1797,127558852845766),(1798,8449455565305607004329),(1799,70126147164364328817426564),(1800,136904567095465),(1801,1139523965959733272),(1802,16711876777),(1803,1261025489527685137),(1804,136904768757973),(1806,584377824689863841435209760933),(1807,59488916131983744046680402108340305943),(1808,1261083213888143380),(1809,9187437916045448609949),(1810,14905446627756126642217),(1811,981889732597473426),(1813,15237433991081979469849),(1814,1013428126947401881),(1815,8377402724799867251619418779992086),(1816,1139538263033880752),(1817,1139537711600074914),(1818,623997041667660660317366951961),(1819,36574359943335883099521044),(1820,1139537711935537311),(1821,3800484194429417340950),(1822,136903694672053),(1823,118761685704851),(1824,11363649242107862130708),(1825,3800466176179530096665),(1826,1116971880478416921),(1827,70124486754712069675851909),(1829,8301827550826086908040),(1830,10330361346455935025169),(1831,123709554950289),(1832,954848886466486293),(1833,123709554892945),(1834,136904768413865),(1835,16711606441),(1836,20737335316),(1837,824258249356419222),(1838,7969961801733610045575),(1840,1139541563179245741),(1841,103915929854108),(1842,846777347407683748),(1843,136904298651801),(1844,119687567288493311217205314),(1846,8701995603822441866945638393102356),(1847,1387155418031472669),(1848,1139514621855809693),(1849,1643850149081956356),(1851,1071983720074371111),(1852,11437373172956055117849),(1853,25300738068),(1854,136904567087273),(1855,99514124689462),(1856,89464348029142593159110664),(1858,7969822190145161552008),(1860,10330559516384411435016),(1861,126456051982423),(1863,136904701305001),(1866,65289853400915678338285701),(1867,257522055762161382530610438152),(1868,116561924366485),(1869,1139547060267761784),(1870,1697904892972556313),(1871,7969961814929762992278),(1873,855785096552554662),(1874,623978001639660807331530440857),(1875,2150190453584401461496005454520324),(1879,7932991765588678590623),(1880,972895730300870809),(1881,227056064118871),(1882,126457663250599),(1883,68010047175525681025196180),(1885,154488296628246),(1886,1121497474365440052),(1887,3991994021096221501340137090413146846458331140),(1888,1878047778421514265),(1889,11474329710398611537961),(1890,11363649245956354228265),(1891,11474329710398745780265),(1892,1062975421309026341),(1893,11437512784544772055078),(1895,1878056575655387161),(1897,262463237744567271133242507268),(1898,10920940921525658525704),(1899,107598235323386772274356229),(1900,12101532530699741241369),(1901,17613609726801645310645872814238875652),(1902,15089828501747556081668),(1903,855784546662424726),(1904,12101532542245418934342),(1906,12618969115633971027999),(1907,455616947075850039990990995590),(1908,119989097627488584571437060),(1909,463926292795146262),(1910,229253879078941),(1911,119989023840511190087385094),(1912,27985223765),(1913,104465954168995),(1915,69520245147285744533102742),(1916,569520426900938313425690534038),(1917,1035896090862026780),(1918,186923755413581),(1919,53803323994527478711566364),(1920,102266461036706),(1921,15973408927),(1922,15503646879),(1923,1433759),(1924,684615319523917848),(1926,138548666638360),(1927,1139538264443093156),(1928,1873554624288948232),(1929,14905446623357811671084),(1930,1031427681043259561),(1932,16912425067),(1933,8560329705973257527431),(1934,9297992278594801811480),(1935,1139542112397426716),(1936,9150287705672744869909),(1937,824258248752439446),(1938,76169005104757981714546742),(1939,60150848751903525773131908),(1940,7951437456570546440298380358909958),(1941,1387137825308483604),(1943,15504023750),(1944,6715425574331791884309),(1945,6641539518845151330325),(1946,59243416400319521383055493),(1948,3833831032339546779526326211854472),(1949,1819512527668027438),(1950,13134550211474074664996),(1951,8264843990133075779605),(1953,15973343391),(1955,96722847282313285153030176),(1957,860288145685758111),(1958,1008892084880678937),(1959,1396163716932083743),(1960,5030493198955106028512255415451768),(1961,16778911943),(1962,1535774205734699037),(1963,125359358976100),(1964,981897982155915292),(1965,5829873772402676318229),(1967,32644834516288610958344200),(1968,136904701313193),(1969,9335097462319832473769),(1970,9150301217023463555192),(1971,1044962122311000230),(1972,46732801359901),(1973,9150598489234090467448),(1974,46732935602205),(1975,3210116305032304599060),(1976,9187523506980572004535),(1977,9261337509270817980578),(1979,32702415023542671729326757736682542253991788879876),(1981,1035927981732978822),(1982,74959156884871125974327318),(1983,3991994021428548795075370103158827757202644996),(1984,16980451516),(1987,9297920205609078169724),(1988,70126147164364328347664516),(1989,55617266207344130883035289),(1990,2150175607069896720337864199553028),(1991,23958691925),(1993,123708883837075),(1994,423386197420056607),(1995,124825944802264998271033414),(1996,136904567070889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5400884fb1205 0x1aac35684ef0016 0x33140f48a479576 0x291a540c5d10b7a) (w 0x1c2a74a858bba 0xdc41d186e90512 0x313421e8a85110a 0x159421885bd0ba2)) (q (w 0x221666287110aa2 0x2a8645c810311b5 0x30ec0a889f70665 0xe9c5408885189a) (w 0x15442cc8de10bf6 0x27dc46643338aca 0x23ba551c8cb1503 0x40c0a488ed10fe))) (q (q (w 0x16646f083331546 0x3c42a8856513ea 0x21fe3338b4e8667 0x159419989f58aa2) (w 0x2bba199c03902be 0x2a1c3cc4aa38852 0x3c461c81870e22 0xe92564c3df1546)) (q (w 0x137c06d8a510642 0x35bc5644ad79872 0xe40af833307be 0x2b2664085fa8667) (w 0x23744fa894b110a 0x22ec4a581030292 0x3c42a8856503ca 0x796199803902be)))) (q (q (q (w 0x28247728db911f5 0x2c1c40f88150fb2 0x255c551894b15ae 0xf7c6b78917030e) (w 0x57c078833303ca 0x12b448841e58072 0x31341b88ad708b2 0x26241f380351546)) (q (w 0x31ec6628cd50512 0x3c401c8f210862 0x3c845ab81e502be 0xcce0f2803902be) (w 0xf9e4a181870071 0x22164a18f430e25 0x2b5e48881510cbd 0x331466386ab110a))) (q (q (w 0xe44c489df0e22 0x22160f2833307ce 0x10145608df31221 0x192c2fa8bd5091a) (w 0x16846e989e7052a 0x294434085090ba6 0x250c4f587110aa2 0x23cc0af80fb021a)) (q (w 0x144c5d540fb998a 0x154c2f48357091a 0x20c423781f703f2 0x28243f8878f149a) (w 0x54451188291046 0x244425685dd088a 0x102426f83291e0e 0x250c4d389eb01f6))))) (q (q (q (q (w 0x262444288f3045a 0x257401c89df07ce 0xaf207dc33303ca 0x7e643a81f78686) (w 0x1b14194c33f0e69 0x2442199c6ad0c8a 0xccc2538ac11b72 0x137c0fc89e7052a)) (q (w 0x33543458bf71312 0x3d420fcc9430e22 0xf441bf8517166a 0x7e407d43339286) (w 0x3ee0f2803912ba 0x17440f2ccc113a5 0x24220fccf3f0b7a 0x129c6dc82951582))) (q (q (w 0x2ebc3228799139e 0x7e41ef86ff1546 0x27c44bf89550e22 0x3ec4ea815f1262) (w 0x297c10f41f98072 0x35bc1ef89f487cf 0x19743588634880b 0x1594202448d8bf2)) (q (w 0x3ec4ea803903f2 0x22ec08188dc81f7 0xa543288c0283f3 0x1f544258a92880b) (w 0x23b447782951182 0x12b638881030292 0x32042568a8114f9 0x2a840fc89f1173e)))) (q (q (q (w 0x12b62e485e514ce 0x16d437480150a9d 0x137c06d8cf50702 0x123431a8a430d66) (w 0x144e38885f90cba 0x144c77d81031199 0x3d6c2228151080a 0x2a840fc8b9f186a)) (q (w 0x17942a8871d0aca 0xf9c53384ad0b92 0x57c2b28039095a 0x43c47743e781f6) (w 0x144e1fc845a895b 0x279a2d0c5c901f5 0x25744a18cd313ee 0x2b5c01c83e713be))) (q (q (w 0x61c4c4871113be 0x168479089430072 0x322a0c3c3e702be 0x20a441287d91096) (w 0x1aac19486c88b43 0x294474d84df0a6a 0x61c07d868b1286 0x2a9201cc03907ce)) (q (w 0x29bc5c781091236 0x3cc207dc71102be 0xb4c7ca86451caa 0x177401c88cf117a) (w 0x57c49380fb1e66 0x34c3228b4e81f7 0x159407d810912e2 0x3ee01c815f0aa2)))))) (q (q (q (q (q (w 0x3ec537871d1a6d 0x2a1a07dc15f0212 0x1914225418785f2 0x3ec01c88cf05a6) (w 0x395428a8f308653 0xe446782d30c8a 0x3ee19480fb02be 0x276a194c17f15bd)) (q (w 0x191416989e30f3e 0xca47b086ff1c22 0x2a3c01c80fb07c2 0x3ee01c866d0072) (w 0x1c440ee83a913bd 0x4540af810f11e6 0xca607d89eb0072 0x277c15581dd1e41))) (q (q (w 0x25cc388874b0cbe 0xe408a815f0652 0x242a01cc0fb13d6 0x256207dc8fb0caa) (w 0x45649b89570c8e 0x57e4aa864f139d 0x255a0eeccc51c65 0xe2155c6590ca6)) (q (w 0x320408a43298e7e 0x25e208ac0390002 0xe400086451836 0x155c08a85f90d16) (w 0xe4000855101fe 0x387411a4115822a 0xbdc56a43a98bf2 0x194c00043e79e02)))) (q (q (q (w 0x19344ec444b8072 0x4640844b0a2b 0xb1c4c7444b8072 0x112c3458235057a) (w 0x19344e74115822a 0x4540008329058f 0x1cfc4b543298072 0x17146608cf28897)) (q (w 0xe4000864d0b6a 0x25ba01cc329022a 0x334c47f41158c9a 0x191c49c4329923e) (w 0x194c28a4557926a 0x18d600a89028a2b 0x197612c825d1995 0x4400a800b08fd))) (q (q (w 0x252432b896c8cbf 0x4f46d183948e97 0x28040c4478f86ee 0xe6413688648f3f) (w 0x102c64e48319a8e 0x9641e4440b8e9e 0x2dc104486584b6 0x16d42e289b8910b)) (q (w 0x16e42e588689183 0x25e619f80da926f 0x263e2dc85cb1eb1 0x172447349f58b9e) (w 0x3cec4184a018b82 0x290e3ad8e409063 0x13bc008801508f1 0x280a52fc4970926))))) (q (q (q (q (w 0x3ca2501c0670952 0x51c1284a678e8e 0x99c130824c84a3 0x29f61178e16849b) (w 0x932540c5bd1371 0x9361d380e306e6 0x2a02543c14916cd 0x19dc67881d719ea)) (q (w 0xbc06746779252 0x2ac41cc4a818066 0x2a961b98ec49527 0xe8a558cec31449) (w 0x330449b4ac18512 0x40475d8cee926f 0x1a5c26b855695ab 0x2824511839289af))) (q (q (w 0x6243bc877714e6 0xcbe19785a48aaf 0xea6345865b0751 0x1f5a34bcde70991) (w 0x83e0a88e79041e 0x21f2511c52d1dc1 0x2b5e1b9815115ea 0x3b9256dc73f126d)) (q (w 0x22ba56fca0d1412 0x15143744aef80e6 0x96c12e84ef15eb 0x264c23e8d2c95ef) (w 0x2bdc00a800b0022 0x330457ecc4d0e22 0x248c33385b90bf6 0x172c2c9843b1bc2)))) (q (q (q (w 0x17ec2dc8afc965b 0x172c1f18baf1ade 0x50c2ee855695fb 0x234411689030202) (w 0x263c00a800b0022 0x2cb457e8e710b72 0x102438885cb15ee 0x398c2898c4c95fb)) (q (w 0x106657e8e570832 0x130c523820f1015 0x2c00888d1087a 0x16e44c78c4d002a) (w 0x106452886930b9e 0x2cb42e5871115ee 0x1a4c18b86c8841f 0x144e20a88e08833))) (q (q (w 0x83e56d8cc1041d 0x16e44c7ccc116fd 0x22d2107c20f0b96 0x116a523c1510292) (w 0xe2a57bc2f105ea 0x1ba4626845108ae 0x4423f84ef08fa 0x330400a87110016)) (q (w 0x83e10785cb0b72 0x23fa228c1010aad 0x2f647624afd9c86 0x3b12596c373177e) (w 0x1f643ad868908c2 0x2ca45ba446186e6 0x37e40c74b4597f6 0x2d5e20a810116a7))))))) (q (q (q (q (q (q (w 0x36c259ccb3909a5 0xdcc20a810114f2 0x179e32885e694f3 0x172c66085b911a1) (w 0x15840028ac096cf 0x15861a184df0566 0xa560cda116cd 0xec4286837115ea)) (q (w 0x2d9442e843d0d46 0x1a7c19a80f30fb2 0x215c3cf8e3b1052 0x1bd43888a030ad6) (w 0x129c1d380e30292 0x17d4324861b0bf6 0x37cc47d456b92ae 0x29a23cfc9170bba))) (q (q (w 0x2fdc26f8c4d067e 0x1e7c2b585fd0cce 0x1c442f3891711ba 0x173c1188cc50b96) (w 0x25622b5cac10292 0x15143e1479f9a0a 0xec454283711a0a 0x2834626843d1c56)) (q (w 0x1e7c03b818d0eee 0x8c466285cb0e22 0x18622a2c1490dea 0x2fdc37e839b0abe) (w 0x1e7e388868b0cce 0x215e12e893b1271 0x15123cfc79f1add 0x15163cf8ac10ad6)))) (q (q (q (w 0x252c48f8df315f9 0x1bdc2b2861b043e 0x32fa10fccc50e22 0x281437284a10ac2) (w 0x24ec6f088750652 0x252c4c180770cc2 0x151410f885713e2 0x87e5608cc50f3e)) (q (w 0xca60c68cfb141d 0x87e56d821f041d 0x83a2a2cd0b125d 0x83e56d821f1bd6) (w 0x79210fcbe30731 0x170410785cb0b72 0x83e14a8bfa83cb 0x1586134848b0c05))) (q (q (w 0x172c4e9456b8cae 0x50c2ab479f8b72 0x2176080833a8aaf 0x20224f8c2951011) (w 0x3292501c295094e 0x3840994a69887a 0x2b065ca8e78950b 0x2b6e715877718e9)) (q (w 0x2bd6230884f041d 0x29aa57ec295139d 0x99c5ab4b6796d2 0x199c70c4b69844a) (w 0x2e1e277847c96eb 0x24144b38aab105d 0x179c427815108c2 0x195c494820f13e2))))) (q (q (q (q (w 0x1cfc4dd871112a2 0x129c01c81e51366 0x2aec34f8a4488c3 0xe44d889050bba) (w 0x25ec64286f10cae 0x25444d989b508c2 0x11860f280391362 0x1f1433b8adf1209)) (q (w 0x10247308ec504d6 0xe443a86a50cc2 0x20f22f3c37303ca 0x1a04482860115be) (w 0x99c2f38a511c72 0x25ec0bf83df1556 0x24ec7b885990be6 0x11845d786611bc2))) (q (q (w 0x24a42b289510cae 0x26cc4d8873f1376 0x1bf2230c03903ca 0x19b46cf85e794da) (w 0x26c439f89bb0aca 0x1186230803903ca 0x2ac233bc1511615 0x3304460482f86e6)) (q (w 0x230601c81e510eb 0x1944501446188c2 0x1b44685868893e3 0x2aec626869f087a) (w 0xea44da84a70ca2 0x16640bf83df1556 0x35bc7b8897b0dfa 0x11842b28667123a)))) (q (q (q (w 0x26c44a8873f1376 0x35ba1d4c03903ca 0x1cfc4dd866b0bce 0xe42b289b10752) (w 0x796460846103ca 0x2cb21d4c445105d 0x2bc4261431f863e 0x179e67c8dc888c3)) (q (w 0x1b22417c0751be9 0x36a460c52906a2 0x11fc350436586ca 0x440058a5f002a) (w 0x81a350c5cb0b72 0x261c48d4a03816e 0x291634f85a6930f 0x20c2536c06b18a5))) (q (q (w 0x3ba2418c74f1a62 0x129c74e4ab1829a 0x243c642898495bf 0x2c962538b24971f) (w 0x6342488edd0fe9 0xf325cac22514da 0x40471b4bb982de 0x129c4cd8ebe9777)) (q (w 0x24941d5862c97ab 0x2dac3a743ab952e 0x9a40134b6b81e6 0x2ee61588bb8804f) (w 0x2f6615483cf1d45 0x2f565048a9717a9 0x3e2c1b08b8905b1 0x904004809904f6)))))) (q (q (q (q (q (w 0x27ba120c3db010a 0xd864f1873b1902 0x15725f1c73f13a1 0x256c46787dd10e6) (w 0x9545ec816702da 0x24f459a84c30a22 0xf4c5d289d106fe 0xf4c5d74bf1938a)) (q (w 0x26da602c9711807 0x20aa606c1090592 0x3ac24b85bb0366 0x23c42a185850ac6) (w 0x1f740848101136e 0x59c0b68175119e 0x1634491482b81e2 0x20ac60688cf1837))) (q (q (w 0x27140788bf112e2 0x195c6c4482b930a 0x36044ed4bf184ce 0x37842c289b717e2) (w 0x261433a8e8f12b6 0x27144c2882b180a 0x20ac1b089ea9057 0xefc380436193c6)) (q (w 0x27aa415c6df0e66 0x2aec78c4c058e7e 0x15e464384bf0a42 0x193437c4c218c36) (w 0xa343178a9710da 0x19cc25085771d3e 0x2a2bbc6eb0cea 0x1cbc4f786ab0b8a)))) (q (q (q (w 0x15fc0ba87dd0e76 0x308436f85490aee 0x2a6a317c9851c7e 0x1dc02045738ae6) (w 0x4dc71b818d020e 0x86463285730b02 0x12ac1468eaf121e 0x2a5c31286270942)) (q (w 0x1be443c886d0efe 0x268433a867305d6 0x26dc32686eb130a 0xd845f1862f0b06) (w 0x4c44394573938a 0x2a6e39e89ee8c5f 0x276a610ce571309 0x30844ad8bf11ade))) (q (q (w 0x19d462489b70212 0x2d242808a709843 0x30844b88a9b1863 0x15cc4f58ba513a2) (w 0x15ce4e28985127a 0xb5c34c843314a1 0x1de45268ae511e2 0x2fc403b89db031e)) (q (w 0x4241188675127a 0x290a16bc73d13de 0xdc41dd8845181a 0x17ec1338cf71912) (w 0x25c41eb895b13b6 0x19143338a9b07a6 0xb5c4db854315e6 0xf5c1e9895b12e2))))) (q (q (q (q (w 0x186c4c289c5180a 0xb5e467857306c2 0x1bdc39d8e7f07d1 0x4400587dc8777) (w 0x199c5f889da87d3 0x303416489b71722 0x34fc2bc44338cea 0xefc4158735108b)) (q (w 0x16244b8843302ea 0xaec1dd89eb07a6 0xfa21ddc8cf130a 0xfa671f88a10b8a) (w 0x63c313806d0081 0x4fc09c877f152e 0x1be471b887910da 0x2fcc4db81090c9a))) (q (q (w 0x2e3c6268219077e 0x25c4375873b13de 0x256c1eb83cf13d6 0x19d433982eb0776) (w 0x2614467861b1342 0x2aec29083e88083 0x160c2bc42eb8afe 0x1044e843bb8a86)) (q (w 0x2714467857305ae 0x38b45f1404186c2 0x21b454b86250942 0x27ac32786eb0df2) (w 0x19d433983d914ea 0x351460242d7930a 0x162c17543e985ae 0x26140b383e913a2)))) (q (q (q (w 0x27ac2bb857a85d7 0x59c5d2858b1c5a 0xfa454d89d087d3 0xd8402082d705d6) (w 0x1be2020c9c5130a 0x121c06342d7992e 0xbae3538c24818f 0x99c51b8a991911)) (q (w 0x6221b0c6730c96 0xa3c76d43e98212 0x1d6c12683908867 0x2522b9c3730fb2) (w 0xdac06d409589f2 0x2dc1018e4b0802 0x91c29a8ba9110a 0x10cc62783b28803))) (q (q (w 0x15de1b980f5020a 0x19ce3be8a8d1cd9 0x19d6132848914fd 0x20040c68b0109a5) (w 0x20ae43c88770efe 0x268612d825d0dd1 0x290e11782191129 0x29d64b3803912d1)) (q (w 0x17ea54dc1e51259 0x121c65146318c62 0x2e3e29086c89603 0x2f8e66880391371) (w 0x301628d8011097d 0x1302606c00502ed 0x12cc31d45758aea 0x12bc4044c218d62)))))))) (q (q (q (q (q (q (q (w 0x17415e4c258536 0x10841c74c359e5e 0x16b42e18e26871f 0x77c1fd84389877) (w 0x314e3738578987f 0x318623d847d0af1 0x162437e8d410af1 0x2fae2ca8bea98cb)) (q (w 0xb12538ce7114e1 0x2ad61ae8075156a 0x1c040bf81e519d9 0x26c439e89bd07b2) (w 0x15847534c799cce 0x1f1441e8ed51d8a 0x158632485f50f46 0x254403b8b45124a))) (q (q (w 0x26dc4c684171cae 0x26f42538c79118a 0x63263dc9b310ea 0x3c1c6be4c899d76) (w 0x322410c890508ae 0xf4c72b895100ee 0x231463d896706fe 0x2d1263dc61b18f2)) (q (w 0xf1c1eb895100ee 0x2d0c370828d12ce 0x241422b87330cca 0x231463d81370286) (w 0x24ea1e3c9b318f2 0x1b2a63dccb50dba 0x1984352853f06d6 0x105c10c8ab5114a)))) (q (q (q (w 0x2314494843d0986 0x2414133865718f2 0x7944de8c7b1e0a 0x31ec601896698f7) (w 0xf1c4da8e8f12a2 0x19847b843c79366 0x2542601c9b50aca 0x31e42b2859914ee)) (q (w 0x2a5c522873098f7 0x105c09b85610cca 0x8c40f289bd1912 0x2d14482828d08ae) (w 0x259c63d8077140a 0x166460184a71c7a 0x26dc4c683c71362 0x15944d98c79118a))) (q (q (w 0x15861b98ac0878f 0x2bfa502c1e512d1 0x16dc2774ac18cce 0x96c1798ea495ff) (w 0x15fa601c2fb04ae 0x58455d8c7b9a82 0x24d2645c58d0dfa 0x111418f8c958cce)) (q (w 0x1c4437e8c8b1206 0x20d41f087df0b1a 0x35141ec880b07be 0x215c009800f0012) (w 0x29cc7628c949917 0x105c1b98b850fa6 0x1b7c63d872e992b 0x325447c8a2b144e))))) (q (q (q (q (w 0xf843ef858d0aca 0xf6440583df106a 0x1bf4009800f0012 0xa543798c8b128e) (w 0xf643ef880b10ae 0x240098d4507c2 0x83a515c58d001e 0xba263dc6891a16)) (q (w 0xf7c1d08c030072 0x24b412b800f04b6 0x27dc3ef4c039456 0x7ec494864905a6) (w 0x4c004800f127a 0x1bc20b85729917 0x110c21f884f029a 0x83c5988b45128e))) (q (q (w 0xdcc14a81e518f6 0xf841ec87df1016 0x28ac496893d1916 0x240078c03106a) (w 0x110e4a188570026 0x1414004843b0935 0x95c33386150c26 0x250c221893504ba)) (q (w 0x2682282c8b90887 0x171c57f45738a86 0x964007863e8fbf 0x1cec4a3463f84ba) (w 0x15ce388857290af 0x24e43528abb10ad 0x24e625284ca926b 0x1cec49ec573128d)))) (q (q (q (w 0x95c34586169343 0x17144984a2b84ba 0x141439d873f128e 0x16d466084ee95ff) (w 0x1cec39f89471262 0x31ee07e8eee9807 0x14162828aff1805 0x160257fc64f0df1)) (q (w 0x1b7c3558c03897e 0x12fa645c7330e6a 0x95c57c4c958a36 0x4245da4af984ba) (w 0x2a846e5891a992f 0x95c12d80f10212 0x743e54aa182fe 0x236200ec3730f8a))) (q (q (w 0x29ec58f4b4b9696 0x10e258fc267192e 0xbcc4c383a1025e 0x246c17d825704b6) (w 0x329e1178e4c930f 0x15e2659c1730899 0xdfc67b4ccd8b12 0x3dc083874e99a7)) (q (w 0x33de2c2856299e3 0x2ed267dc0771d11 0x346e5358d13968e 0x1e7218dc3150635) (w 0xf9c31d479d847a 0x198c36e87170e32 0x15ba1f3cdd30d4a 0x7944f9456f8d9e)))))) (q (q (q (q (q (w 0xf3c15382d88d9f 0x60636a81809a5b 0xe7a3f1c1630fc5 0x3d43a34d358252) (w 0x2d2e5a58a069a6f 0x2f522abc1090aad 0x2f5603680670de2 0xbaa314c6290589)) (q (w 0x18342b142eb8966 0x2d5e1128b568c1b 0x2d9a5b7c29516dd 0x105c5a94b6786e6) (w 0x1a343084d3f8462 0x129c5aa4d478cce 0x1c3c0c64d4b852a 0x33da387c0670536))) (q (q (w 0x16fc6024cf78a86 0x15fa6b0c5f10b66 0x1dc6704d6d8a42 0x17342dd800a99c3) (w 0x360e03b82d69ae3 0x362607080e703cd 0x1a8a6d1c5ad03a1 0x151c33e45198a32)) (q (w 0x124627984908cfb 0x3b126d4c6670e09 0x2bca00ec373003a 0x1b5c1fa4db18cce) (w 0x20ce776883287eb 0x17940fd8c231361 0xf5c5d241fb8aa2 0xefc319857e9b6f)))) (q (q (q (w 0x1cd2319c7330e5e 0x33346a08db9877e 0x18cc36f83190af6 0x1cd2319cba50b12) (w 0xc642bd83bf18ca 0x31965d285890dbe 0x171c03b8a6f1885 0x2dfc33389671626)) (q (w 0x35b410c82c91142 0x1ccc39788fd077e 0xf645568c651936 0x25242c483a7174a) (w 0x1b32632cb911b6e 0x25d26dbc68d0cd2 0x13a42ea4dc58e76 0x16cc5bf4dcb89c6))) (q (q (w 0x8f42df83410a6a 0x25b43a584f69b9f 0x16546e789671b52 0x14fc44e80750a52) (w 0x1f9a27bc5a31292 0x129c32882951ad2 0x25bc745846f0d3e 0x374c617872f12d2)) (q (w 0x8a41ae89a5144e 0x237c27b83d9155a 0x25d42d585a90b6e 0x14fc62c8b7f113a) (w 0x25240bf853b0a6a 0x165454e85950b46 0x16a63338c8c89ef 0x15e2061c34d0185))))) (q (q (q (q (w 0x146c28e834d9436 0x137473389608e97 0x19844b7896500ea 0x168c4a485a912da) (w 0x269644e835d0dfa 0x289e33089f712dd 0x25a44fb81fb12cd 0x25b45f5896f1a8a)) (q (w 0x2fae2d189490b52 0x25242ca8e531349 0x283468049a58b46 0x30be25087a30afe) (w 0xa5403a84dd0586 0x378437e896f0c8a 0xd7422289a512d2 0x23f444e8beb155a))) (q (q (w 0x168c27b8e531292 0x16a44b6859502fe 0x2696212864289ef 0x173c57b826b1f01) (w 0x312457983d91baa 0x19b41f14beb92ea 0x2fac6248af3191b 0x1ba4318857c97d7)) (q (w 0x1c445f583b9077e 0x16144ba8c4915e6 0x25d46268db10a86 0x31121dcc975140a) (w 0x2ab4240863180ee 0x259c3338d6f0c32 0x28164b08e7d1292 0x1bf437f858d07c5)))) (q (q (q (w 0x340615d866717d7 0x126c03080051a5d 0x17e42408503188a 0x38447b18619117a) (w 0x34044a4866b18d6 0x74c4b3826b062e 0x29d45288a05074e 0x25d462689750772)) (q (w 0x2dfc35a8aba940b 0x237c2e881d70b7a 0x25d448d8a51140a 0x34063458974940b) (w 0xfe4697c34b01b5 0x281418e8c4d1576 0x34044ba891b14a2 0x319433583e2940b))) (q (q (w 0x16242d487011722 0xee453a8a0512d6 0x31946464a0592ea 0x162427b87011722) (w 0x25d41dc8a7514a3 0x61e0c3897498cb 0x263e2e885bd131d 0x25bc2fa86491699)) (q (w 0x1e5c68282ff04de 0x23f4420874f09f6 0x206c01f813b00da 0x35ec6d38c4518ce) (w 0x61c4c788df14de 0x25b44b1891b12c2 0x28144b38b130576 0x29d463588bd0462))))))) (q (q (q (q (q (q (w 0x31944b589750772 0x3bc4424403f9cae 0x2aec4b7869f125e 0x259c4b08beb0cc2) (w 0xfc4a48a0512da 0x61e1dc897514ea 0x18c445e8aad1a89 0x2c4c46f8187074e)) (q (w 0xee453a8967131e 0x31944b58a0512ea 0x38c201fc03f1292 0x2a1467541878a7a) (w 0x1944701862a8773 0x14ec5bf498f8bea 0x19b45c84a058a6a 0xc646a08ccc94eb))) (q (q (w 0x34ba542c5890dbe 0xfe436686cb064a 0x31960b98bf29627 0x32da680c3790865) (w 0x29aa435c26910d6 0x377425f4cb796ba 0x5cc2c04d2f9766 0x30e29280c29ad3)) (q (w 0x373e03680670e91 0x379e2a185870af1 0x112a6f8c51d1575 0x12f26f8cdf118b2) (w 0x37126facf2f186a 0x2acc47e4df19be2 0x22f446c896108ae 0x207c3bf896b09ee)))) (q (q (q (w 0x37e62aa88151412 0x29bc6fc8de112c9 0x16cc2db873312ce 0x25ac2f584f70b56) (w 0x25822d5cdf112e6 0x50c0a488fd08ae 0x25ac2d58a049bf3 0x2ecc6f08c948b57)) (q (w 0x25a43a58b7f1bba 0x13fc4b585eb0b56 0x22822d5cdf112e6 0x15e24b5c58d02c2) (w 0x16aa6ffc5850a86 0x37c44b9803f0e7a 0x32466488d328b57 0x2d345808c8f1afd))) (q (q (w 0x120c2a94c8f907e 0xbae32d82ea9a67 0x17c2659c2371965 0x5b41e445ab8b56) (w 0x49c6134d7f870e 0x37c61ae84dc984f 0x37f416480e108f5 0x16fc5bf4e019bfe)) (q (w 0x384604e8cc89c07 0x380a225c44b12e5 0x21d44d84e038b66 0x21d639d873f137a) (w 0xce01985070935 0x141e4af83e111a9 0x3c0269bc1051a6d 0x385e365872f0e32))))) (q (q (q (q (w 0x386e0b181590fe5 0x25e61fc831712f1 0x3876463810111d1 0x1d223fbc7f70979) (w 0x1c6a09cc139027e 0x130c076454d8a9a 0xdfc2fc83cd07f2 0x151c36f82f50026)) (q (w 0xe7a38dc0e90a96 0xef61bf83f9077a 0x27ec1cd8f890c29 0x1b7c00385f901da) (w 0x3a6074854b0a8e 0x39407483bd0e35 0x3a457d86e881d3 0xbe400985f906fe))) (q (q (w 0x47401b40e985ea 0xa0c30983250746 0xdfc2fc82af01b6 0x1ba2076c0e90026) (w 0x38407283cd0e5a 0x17e4076863d06fe 0x184c19283a281cb 0xd4c06d40ed8506)) (q (w 0x4c07480e501da 0x305a072c37f0bf2 0x13a41d180db0a9e 0x184c25e80370d1e) (w 0x26fa074c005050a 0x3a423d42af8e7a 0x18ec5e482590562 0x3941bf85f90c7a)))) (q (q (q (w 0xdc07640e98d4a 0x3b61bf85f90506 0xd4e30a8b1b08f1 0x18ec158847b050a) (w 0x18fc07285f90c7a 0x3822074c6a501d2 0x3941a9828508f6 0x186c2fe8b1d0bf2)) (q (w 0xef625c8f1a86a7 0x2c5888ccf01b5 0x11ec1428615092a 0xd4c072837f01da) (w 0x382c25985f9077a 0x2be470740e581d2 0xd4c072800904ae 0x3962fc80e9077a))) (q (q (w 0x185a074c54915c5 0x235a076c285092a 0x58c60043538432 0x39632d80e4877b) (w 0x12561bf8b350bc5 0x12e64628039118d 0x153e4a8803912a5 0x242231fc8610721)) (q (w 0x85610a88a9043a 0x272238dca5f0c21 0x37a2396c9bb0072 0x139a158c2b1096e) (w 0xa571c119024e 0xbf25e4c5b30b7e 0x1cf44ea42fd870a 0xb3608082cc9803)))))) (q (q (q (q (q (w 0x94653682510e91 0x222c31e82a504a5 0x17e413e80371ba2 0x1552536c66307b6) (w 0x1bac6ac4aa19542 0x197426b4c178df2 0x29344378c170c8a 0x201c2b989291542)) (q (w 0x24009871103ca 0x193458e44d7801e 0x36d451b49298ca6 0x215a2fbc6eb0bee) (w 0x21a242bc50509ae 0x110a550c5b30b7e 0x17043cf4443926a 0x25618880948f3f))) (q (q (w 0x3542188c05b0ae9 0x1bac57f45758ca6 0x2bfe3288b24926b 0x1682589c9791625) (w 0x1bcc33d45a18de6 0x113611b844c8cf7 0x125258ec65119c1 0xd740aa44959872)) (q (w 0x1e3e07a878e82ab 0x32421d5c6f30755 0x44433a4b258de6 0x1c3e0a2870e8ceb) (w 0x2e525eac07717a9 0x19344f44b9588e6 0x30e63268982982f 0x324646a810912e9)))) (q (q (q (w 0x333e53782391e65 0x44005847b1e5d 0x1c5c6e94ce1802a 0xfd61fa8f689aa3) (w 0x19564f0865512bd 0x1b7457d833d0c79 0x338432989dc867b 0x354457885350a76)) (q (w 0x18f617986450d4a 0xb74171869d0e65 0x14005802f0e2e 0x1b3429a853b0936) (w 0xda43478d8704f2 0x191431e80ff0a2a 0x18f449484c48c7b 0x2bea670c5510002))) (q (q (w 0x374c39a82ab03ee 0x7de49486a507ce 0x235a155c5350a4d 0x2a345128555021e) (w 0x18fc3e287cd141a 0x18fe1b980390b6e 0x14d429d8b2b0021 0x295e72c8a569ab3)) (q (w 0x3fc3228d591c2d 0x431e892903ee 0x19346794d598aa2 0xd241b680be9b0f) (w 0x2fe29a85270d96 0x97c13e863f0229 0x361c61c851501fe 0x2cac6c343498002))))) (q (q (q (q (w 0x35642608899017e 0x19142b2873519f2 0x7dc28a80ff1252 0x2fe00085510c7a) (w 0x244a260c64d11dd 0xe4430873b152a 0x149e00084c1021e 0x17c41068a191e19)) (q (w 0x1dfc74c86190d72 0x3c42cd8555103e 0x45470683a307b6 0xe42b285b70a4e) (w 0x145407f86450dee 0x1aac6c38ce11872 0xffc1fc8cf903ee 0x18f405f86ad01b6))) (q (q (w 0xd2400089290aa2 0x24a4670843d19f2 0x18f40fb80bf0d56 0x24a461580010aa2) (w 0x2fe00085510c7a 0x9f408a810f14ad 0x140c260861904be 0x30e405f868d0b8e)) (q (w 0x33840fb80ff0a2a 0x432285510c7a 0x1e6c13e8f88817f 0x19644af40ff8bf2) (w 0xbc35d82e2822b 0x9f407f8a6d0c26 0x3fe1ed85f90f36 0x202a0fbc2f11031)))) (q (q (q (w 0xd2623d847d0c16 0x130629d853513b9 0x14564e080391365 0x300a293c3010c01) (w 0x22a305c00d02da 0x28c231ec007001a 0x1d6c737463f8846 0x1ae629f8c928c9b)) (q (w 0x33323cdc1e51385 0x3b043bc4819897e 0x23d24eec4871253 0x12442684a1983ca) (w 0x2fc4e5449189a6 0x16442c58a31937a 0x1c5c27f8c8294af 0x10f46f18a9d0e66))) (q (q (w 0x27a2536c23d0b2a 0x147428d86890c86 0x1c5c6118c830a0e 0xe4a601c17f0dba) (w 0x21844de80f11cb2 0x16b42db85b30182 0x300c397851d1906 0x16541b98a9d09fe)) (q (w 0x29b4565828d047a 0x32c01f40c18dea 0x30ec003808894db 0x1e7457182030352) (w 0x320c28f85371bc6 0x251c11e85b309fe 0x147e0fd83e10b2a 0x16cc3cec5351905))))))))) (q (q (q (q (q (q (q (q (w 0x32345d24ae389fe 0x5fc1c683a71722 0x2b8e57183409807 0xb246248c398332) (w 0x6d418284329877 0x75451d87c9075a 0x84c1f58a0d0eae 0x116c3e287cd10c2)) (q (w 0x27bc2838e6f04ce 0x244c1b983a71356 0xfae21e88f5021e 0x641f58d410e09) (w 0x371c276834b13c2 0x4dc0ad872f0e66 0x22845d98ddd0e2e 0x1d2c641896b0b6e))) (q (q (w 0x16244a3834109fe 0xfae46a8c3b137a 0xd743e4c5a312bd 0x39bc53987e908de) (w 0x244c4588861088a 0x90c11e824711ea 0x30ec4de83eb041a 0x1f321f5c37311aa)) (q (w 0x2bdc21c4185830a 0x1c642f883a303fa 0x1cd4306874b0dc2 0x350459b8c830e5e) (w 0x37f42e185bf0b66 0x251c2a18dff0592 0x25ae5c8803f0b12 0x1dc6218dc71879)))) (q (q (q (w 0xf744af8a3b8b12 0x25ac4de803f174a 0x40c1068c3b874e 0xe9c4b589bd11ea) (w 0xa2409a83a2991b 0x141fc803f07ba 0x5dc57b845b1806 0xd2c0fe83bf1316)) (q (w 0x6643998dc711aa 0x2e9436f854b1436 0x37fc2bf8ccd18a6 0x40c47a41358b12) (w 0x19b44af85c71476 0x2e446a08dfd137a 0x28ee09a820d0e5e 0x262c629c3d91749))) (q (q (w 0x162446a8a6d07d6 0x323251dca3b07d7 0x5dc7c983eb1806 0x18cc39a898b03fa) (w 0x2e442bd84bf1a82 0x4d451d86df0632 0xfac0bf858909c6 0x27a437381b2826b)) (q (w 0x283c12f82950746 0x257c038835d0c52 0x2e445d2864507ba 0x5046018445007e) (w 0x17c410683eb1316 0x244c2c48c830e96 0x32445ae833a8c53 0x162471e83eb02fe))))) (q (q (q (q (w 0x7840f188b10c52 0x1d2c2f882450472 0x170c2db89bd1906 0x22842eb41e18b12) (w 0x1cd20f1c5890592 0xefc314c733150a 0x25aa319cb91174a 0x262c1f585d71806)) (q (w 0x25ae0f081e30c66 0x40c1128c031875 0x262c4b585b3137a 0x78447a81e30c66) (w 0x13fc2f841e187d6 0x16240f0813503c7 0x78651f8b0a826b 0x23540a48e551315))) (q (q (w 0xfae4e5895f0f92 0x18ce4af89ef05a5 0x23540a48a771315 0x18cc4de858f03f6) (w 0x272c1f5864512be 0x784263818a83f7 0x19244f08f991922 0x2c2c414877f11aa)) (q (w 0x27a416983eb937a 0x27bc4de87c9175e 0x2e8c0fd89cb12be 0x38644de41fb974a) (w 0x27a2263c95f0cda 0x154416983eb07ce 0x4d44e58149098e 0x141c1f083d71316)))) (q (q (q (w 0x251c4f7895f03f6 0x111403b8ada83f7 0x91c5c0877487d7 0x195c74044c791ea) (w 0x129c2d08c1c8c67 0x2d322d0c2950ca2 0x3b5413187a5107e 0xeb436c83790866)) (q (w 0x1f4a3e4c6570762 0x10f46d6496b9de2 0x16dc2e383b11906 0x2a7406088f5026e) (w 0x3d3c53f8913021e 0x1654536837304ce 0x25ac24386f503f6 0xbfc3598afa8183))) (q (q (w 0x10f426687330e6a 0x27a43e484a90e9e 0x346c5e3810701ee 0x23540a489f100ee) (w 0x195c243896b0182 0x7ec4a389ab13de 0x12346fa40c18dea 0x15940fd89f113d2)) (q (w 0x2352246c0c113c2 0x3044f0848d0b52 0x2a742e1851e8183 0x30e45d1448d8b2a) (w 0x2fc436c8a7e8a3f 0xf64060898a8f93 0x25ae09a89cb1846 0x147e4b5851f1379)))))) (q (q (q (q (q (w 0x244c5718243098d 0x7ec49f848d1316 0x4d44e5859514da 0x25ac4de448d8a3e) (w 0x14ec641448d891a 0x37844f889e8898f 0x23540fd81351396 0x272a28fc58f091a)) (q (w 0x147c4de80c1026a 0x4d66ce83b28183 0x5e441089c713d1 0x141298495026e) (w 0xe7c47a825f000e 0x3c40818b231aca 0xf4c4e588d5128e 0x147e4f0803f06fe))) (q (q (w 0x1ffc57f8baf13d1 0x30f428f8bb51036 0x23540fd82bb13c2 0x26f42c489cb091a) (w 0x262c01f83d30b1e 0x2c84423451f8182 0x244c15b81131e96 0x50c4fd8c0f0792)) (q (w 0xdfc46a8947026e 0xd3c489411381ca 0xd741468c751162 0xb141608c0b06a2) (w 0xe7c47a825f04a6 0x62c07881031646 0x2c2c50487770f46 0x3944f486510226)))) (q (q (q (w 0xfc1e9837f0a3e 0x3044c582bb128e 0x123446a81fb00ee 0x163c4de85891396) (w 0x2c2c50e8cfa8227 0x211e59e8afe8a3f 0x25ae64d86e11df1 0x2d740c7822511ea)) (q (w 0x147c09b81431226 0x3044c582bb13d2 0x16244e581fb00ee 0x26f424688d50212) (w 0x28760898d810b1e 0x278461e82670f91 0x26f40898109143a 0x123446a81fb0b1e))) (q (q (w 0x207c36c8b588227 0x4241338c9717e2 0x1f2471e803e8f93 0x23540fd80c11316) (w 0x28764f08113091a 0x25d45b485c311e9 0x123446a80771c7a 0x28744de81fb13c2)) (q (w 0x371c060898b0226 0xfc43dd40c18226 0x1d643a1837918c6 0x8418685ff0f22) (w 0x20fc2fa8f3d1946 0x2fc0b289ca8043 0x3a140d88789100a 0x12142d2411394ae))))) (q (q (q (q (w 0x11bc30186010656 0x222c204825f13c2 0xde44de8d3511c6 0xeb400083710db2) (w 0x1bbc22289cb0762 0x1fc4402804502ca 0x21bc41f88790fb2 0x97c5fa41fb826e)) (q (w 0x1b644de88e30cfa 0x27844e5887d0002 0xe0c45b815b1316 0x64448981fb02b2) (w 0x44c106823d0486 0x21bc41f88790fb2 0x28c2089ca5712ea 0x65c7c3822b18da))) (q (q (w 0xe041d041fb94ae 0xe9416c83170872 0xb8a115c12504f6 0x1f9c23783510cc6) (w 0x7dc1d682b9141a 0x8ac1d2828d0812 0x1114092800504f6 0x195437c422b9316)) (q (w 0x21c41d8837110e6 0x11bc3f387eb141a 0x111437783a50812 0x24bc59482be861b) (w 0x1cbc4f4869f052a 0x278432a88a31ba6 0xd74186825f050a 0x59c4c5822b12be)))) (q (q (q (w 0x83409b80bf1396 0x8f448982471162 0x295c09281b10486 0x295c11e81b08457) (w 0xcae370872e861b 0xfc606080bf13e5 0x2012242c9f316c2 0x12363f18125022e)) (q (w 0x275a2d2c73f13e5 0x195624283f11a0a 0x257c32a865113d1 0x27bc26686888f13) (w 0x26ac132874f04c2 0x34cc7348c1c8f77 0x1f4c3eb8a4d15b2 0x352c0a68ab10f76))) (q (q (w 0xdcc38f89ab13de 0x257c13283f113ae 0x44420547bb92ea 0x1ea41c88395057e) (w 0x27bc3e987d514e6 0x257c14a87891356 0x1eec4ba83730e3e 0x27bc20984cc8817)) (q (w 0x1ea471282be8827 0x1d3c2098ac50f96 0x104e4d589ef0222 0x12242418f8d1d65) (w 0x104c53f83950f8a 0x26ac4f7840b0d12 0x1c7c4af82950f12 0xfc44eb897506e6))))))) (q (q (q (q (q (q (w 0x5346a543958f76 0x25d41b9895f072a 0x102e32a89e8872b 0x27c44af4395872a) (w 0x31fc15f44138816 0xcc43da82630c02 0x1f64425874f075a 0x20a4412837b06f2)) (q (w 0x26ac4f78d75111e 0x3bf43d182950dea 0x257c41e8ed7102a 0xcc620585f50f12) (w 0x27bc266826318a9 0xafc13184cc8cab 0xa543c489ef0caa 0x102c4f085f512be))) (q (q (w 0x1d3c2d0883d0f46 0x20f476b89ab029a 0x102c2fa878912be 0xdec73945a193c2) (w 0x26ac2d0888f0662 0x257c41e8ed7052a 0x102c4f085f50f12 0x12bc0a98bbc8663)) (q (w 0x3acc19844af8dea 0xa544f085f5095e 0xcc63c4840b12be 0x23541ef8d6f0909) (w 0xcc41ca84850826 0x2fec64788488663 0x26ac6b789e10bea 0x257c20582950f12)))) (q (q (q (w 0x121420988d507be 0xcc42ec85db072a 0x27a2198c3f113ae 0x1cca1cac9e113ee) (w 0xf6437f440b8e2e 0x2d3c24283311316 0x12141f885510aca 0x198433383948663)) (q (w 0xcc64af84850662 0xa5c0a380650fc1 0x27842b489e880cb 0x141c4f78d6f175e) (w 0x51e24283310576 0x51c1988e350909 0x11740ac8044828f 0x51c6f5803e808b))) (q (q (w 0x367a198c4850662 0x1144c5439587b6 0x26b408986f8808b 0x222c39f89d703f6) (w 0x27cc37683db071a 0x1141d3817d072a 0x3c0477341138aca 0x265c1d2838103ee)) (q (w 0x2c9c0ae808304f6 0x251c02283a70226 0x1161ed8331137a 0x2cd41fd81f701b5) (w 0x151c1c1875314c6 0x6b452b8b608227 0x27cc4a381131f0e 0x26f41ed8045072a))))) (q (q (q (q (w 0x1b9c5e840458662 0x5f65938113984e 0x1e603f80791009 0x7ee0b2815b1009) (w 0x16fc2d9879d1539 0xe561ef89f314ae 0x19e21b7c33f06dd 0xdbc36486cb0c12)) (q (w 0x1cd450d8af70ac6 0x14d42c886ab1ca6 0xf441ed839506df 0x16cc2df8c830252) (w 0xe9c1b7439593ae 0x16cc2df8c830252 0x2e34603436f83d2 0x262c24a837f02c6))) (q (q (w 0x4a4451894706de 0xdbe1ca89d70b86 0x8f4186817d0355 0x3044f985910252) (w 0x244a0bec39513ae 0x15e20bec17d06de 0x251c0fb8a531ea6 0x296c6d580451396)) (q (w 0x1144e58b6d0a86 0x320c2e1839502fa 0x275c2c885b30b7e 0x36844f940458252) (w 0x3c9a022c0450e7e 0x5f61bf8125022e 0x19144d680ff182d 0x2d8207fc045128e)))) (q (q (q (w 0x230c7c3430d8456 0xc321b7c3db035a 0x272c1b781fb032e 0xf6c02289bd0662) (w 0x6c46368f86861b 0x26f419889cb061a 0x2d82186c3db008a 0x272c186836f8b16)) (q (w 0xc3602289bd0662 0x1cfc4eb858b0af5 0x9ec0fd88050a96 0x26f419889cb061a) (w 0xdbc0d6430d808a 0x272c186816500fa 0xf6c02289bd0662 0xdbe44b89f2861b))) (q (q (w 0x26f419889cb061a 0x225c4e5430d808a 0xe5602289bd0662 0x39ec37c43f18b4a) (w 0x12344c586ef0827 0x27cc07f830d01e2 0x3fe02289bd072a 0x356a186c37f0791)) (q (w 0x131a1cac58b02b6 0x27a42f88bdb1aa2 0x257c22283ad052a 0x1f6419889cb0b16) (w 0x262c37786f910f2 0x4dc0b081671226 0x272c5b080ff022a 0x121602289bd0662)))))) (q (q (q (q (q (w 0x123643c87ad0b5d 0x15ec36f8d6d0e5d 0x272c5b0858b090a 0x12be02289bd0662) (w 0x2242ba80ed13c1 0x6a472e806100f2 0x15ec371839501fe 0x320c284857f0942)) (q (w 0x162c24288a1095e 0x1144de83311396 0x29344008b9716c2 0x1144de886f10ee) (w 0x24d46e989e880f3 0x12142bd86df00f2 0xcc44e58b610b16 0x3fc4af8045137a))) (q (q (w 0x26f419889cb06de 0xdbc4e54079808a 0x22602289bd0662 0x272c0fd81970455) (w 0x1e402289bd0662 0x123437c40ed8112 0x1bbc68b89e900ea 0x18e45c68f25024a)) (q (w 0x1b7c3738a1b0e66 0x22c42bd857f06ba 0x251c123824301da 0x3fc08a807912be) (w 0x26f419889cb0112 0x8ae0448b61008a 0x213c1d187ad1571 0x116c14a86d107f2)))) (q (q (q (w 0x1ccc4f4869f0d5a 0x12841ae8dd31436 0x15fc45886df0dce 0x1e408a82470af6) (w 0xcc44e580ff12be 0x2260448045137a 0x3b603c819901d9 0xe9c044819f0455)) (q (w 0xcc44e5858b01da 0x1e41f889d7047a 0x125203cc045137a 0x1e44c58f1d02fa) (w 0x275c2c580ed0afe 0x272c0bf894707e2 0x11602289bd0662 0x40c03cc2251885))) (q (q (w 0x3b624380770113 0x3fe16188c109a9 0x24bc34f8abb1551 0x3c45da8815152e) (w 0x67e33f872e822b 0x180c4b4825f022a 0x17d432b88410c0a 0x24ac12f819e822b)) (q (w 0x4520cfc48700ee 0x16544df8db3090e 0x4566b789c1090e 0x8ae4218a8d1769) (w 0x206c3d687ff01fd 0x2c043408bb5103e 0x25a40cf80f10456 0x4544638b1f00ee))))) (q (q (q (q (w 0x35bc4e08295090e 0x29340788bb481ff 0x24bc1298849074a 0x3b434f86ad11d2) (w 0x97c328892d01fe 0x19bc37d826712d2 0x3fe15d85fd0c36 0x46c22a8255100d)) (q (w 0x1e447482530256 0x25f45918b3f01e2 0x97c243892d01fe 0x186c337826712d2) (w 0x1bfc15d80770bfa 0x5fc2cd86571e7a 0x270c11584870aa2 0x15440bf859b175e))) (q (q (w 0x3fe689818e80f3 0x23a208ac077044a 0x272c08a819f8b92 0x4562a8817f0b32) (w 0x348c27a846b104d 0x25c013436f890e 0x14cc40887650e8e 0xf4c4be813b06de)) (q (w 0x894023850f00f2 0x329c76a8919161a 0x1eb43ff818f0316 0x195c40f881b0efe) (w 0x25a42cd8077090e 0x179408a822b0f92 0x26442a8817f0b32 0x337479e4027976a)))) (q (q (q (w 0x271c1e289c3051a 0x97c1298bb11e96 0x12541cf8d65166a 0x24b41e9837f1646) (w 0x2e6a023c5fd0576 0xfb203ccc9d0866 0x25e26d84d90a66 0x121c32b82190376)) (q (w 0x358c409810300ee 0x41c07b87490f02 0x25c06e411586ba 0xd7408a818d0282) (w 0x204c081877f090e 0x3dc3a487811ac6 0x25e32b8077020e 0x1984561853f1941))) (q (q (w 0x270c4e488a7120e 0xa5439d822f0432 0xfdc04b8b9b08de 0x133403c870b06f2) (w 0x15744df89c5125a 0x1fc42fe87c912d2 0x195c03b87ad1daa 0x40c474810701ee)) (q (w 0x272204bc99119e2 0x3764be80470e76 0x5fc2438657012e 0x3c43e4896900ee) (w 0x37204bc10311d2 0x33c404b840d00f2 0x5fc24389c51322 0x1eb476a87c912d2)))))))) (q (q (q (q (q (q (w 0x3dc078865700ee 0x1e608188e9020e 0x11c4be814508c5 0x23a403c873b1392) (w 0x121c32b80f10206 0x1f244b4807702fe 0x11e3d6877f0fb2 0x329c1068e4f114d)) (q (w 0x1dc0238027031e 0x1f244b4855d137e 0x67a013c77f0bfa 0x26fc03b818f044a) (w 0x17f43e489690aba 0x11e01389cb0efe 0x272c0238103033d 0x25a42ae89bf004e))) (q (q (w 0x3fa013c5fd0f92 0x207c583404780ee 0x1cf41984027804e 0x25e39d897280f3) (w 0x1b7450284610e61 0x246c49d86a51aa2 0x4562518cac81bb 0x36320c5cdf90e69)) (q (w 0x302c6be419f8dea 0x8ae67885548377 0x38621b7c48115fd 0x246c1f343ed8cda) (w 0x10ce30d896487e3 0x246c21983e712dd 0x1aac2db8b7e87cf 0xdb429f86cb1b6e)))) (q (q (q (w 0x25b446f8a7d113a 0x34c33686491742 0x29343bf814912e2 0x20a41f8896f1046) (w 0xfb44b383e711b2 0xf9e4b084f7117a 0x25b4747864912dd 0x259c06983e71cfa)) (q (w 0xd921f3c97107da 0x198406e436586d6 0x23f40528a9e81bb 0x32409b8b09199e) (w 0x1dbc59c8ca718ea 0x200c117835d0efe 0x14fc5028cab113a 0x259445e80770a52))) (q (q (w 0x2ba052c96f0ca2 0xb0c13982910616 0x2be3d6876f058a 0x20a4355818b1615) (w 0x1d243cb8769015e 0x258c08380f719e2 0x1434328806500ee 0x2be5ae818e80cb)) (q (w 0x16dc5bf89f700ca 0x36f45d0406580ee 0x62e45e88df14de 0xd744b785c700c9) (w 0x22f403b822f0316 0x19627b83e71292 0xb160a18b5118e9 0x171c5bf836b1c21))))) (q (q (q (q (w 0x8fc48d85b7089a 0x237c112818a8617 0x2ccc30c418b917a 0x2a0415580cf0d76) (w 0x2dc4b680990052 0x5a45bf89f7106a 0xc2c2e3831102de 0x8fc0c585b70b56)) (q (w 0xb1447e8065113a 0x1dc70c8967014a 0xf9c4a484f7117a 0x3744b786f112ca) (w 0xf9c513894880cb 0x196032866712da 0x380c6448df91b91 0x259c2c785ab041a))) (q (q (w 0x1dc06e896f00ca 0xf9c4a484f7117a 0xf8c4f88ebc80cb 0x13dc45e806512c2) (w 0x25a2032c3e71292 0x1ed2032c06514a2 0x1c0bb40a599e2 0x378425f8bb281bb)) (q (w 0x3804675418b89d2 0x1945ce42c58a86 0x1964655403f807e 0xc2e04e8b7880cb) (w 0x25a188c6650e6d 0xcc1934097807e 0x1a7c146831087cf 0x112a188c6250c56)))) (q (q (q (w 0x31644ba43f1807e 0x25e04b83f10d56 0x25cc04b8abb1b89 0x5146f6403f807e) (w 0x1cc10b8c98812f 0x15e2918056842f 0x14d439a89790d91 0x16d42e28cd10d56)) (q (w 0x1c44496868b17ee 0xd64048831287e3 0x20fc342830f04c6 0x105451e83928123) (w 0x3342187c10f06e6 0x272c66085b50b8a 0xc4e39f89bf0e76 0x35aa1acc027135d))) (q (q (w 0x1252219c5f90cb6 0xff406d444b87a2 0x118612f8326889b 0x44a231c8a3007d) (w 0x3402089c19b032e 0xcc44de419786f6 0xa5409a446b9396 0x12166ce8688826b)) (q (w 0xb3631f86370599 0x12364a88af312a5 0x4d61b986f30269 0x17fa251c7d90041) (w 0x142433c44af8f2e 0x1bb437589c2898f 0x23a405f88e689ab 0x14402783ca89b3)))))) (q (q (q (q (q (w 0x270c05f89b489b7 0x13de3cc803e89eb 0x26fa283c04511a9 0x1cf44bf450983ca) (w 0x14ce2a680148a1f 0xd322a6c0c113ad 0xf8a1a6c6b10966 0x225c01f4569871a)) (q (w 0x239c01c88e88aeb 0x12e43e489ae8b43 0x2fb22d2c54f1382 0x79446a45ab88aa) (w 0x176e3e488ec8bb3 0x3902301c7c913c1 0x157401f46098d36 0x18e66d181e68abb))) (q (q (w 0x26ba32acb49007d 0x16dc00543c7878e 0x2af41cc46618b8e 0x19fe1338423021e) (w 0x1a6e2de85d11371 0x1aee473812b18a1 0xfa03cc03900f1 0xc9433c46fb951e)) (q (w 0xe0c08e83a28cf3 0x17842548d9a8e3f 0x3e545178a950bbe 0x1d1e1b983a701c6) (w 0xffe07483ff1899 0x38c1d881970759 0x13fc1a04765874e 0x1dbe35887348ed3)))) (q (q (q (w 0x1d1c3e9848315a5 0x32c01f47479e9e 0x1e2629c86ca8f03 0x25423cccdfb007d) (w 0x173c474479d890e 0x1f863d48adc8f77 0x81e05a8459040d 0x81c0f3809d0e25)) (q (w 0x20460a48d2088b3 0x11ea409c00b170d 0x1ebc4af465d8cba 0x209e20e88e88f5f) (w 0x286c370860d0745 0x2d1c0c648358e5e 0xd644e04843960e 0x21c60a08c7086b3))) (q (q (w 0x283a439c103196d 0x28343b2488b8432 0x204e00888128ecb 0x172c68c45338a66) (w 0x18dc19b488f8b72 0x182219bc06d16e6 0x41419b460980ee 0x225e39e846a866f)) (q (w 0x22764a88b4b12a5 0x18de0c486370385 0x15b406f81f10379 0x1e0c5b38265049a) (w 0x38c3d987b50aee 0xa3c73c8a09074e 0x52437a8a0d0766 0xdcc31f838f06e6))))) (q (q (q (w 0x6f61ee803e81bf 0x138c2f882430bad 0x89444941f189d2 0x1da429a8002849b) (w 0x16542db8243153a 0xf7451788fa87bb 0xdcc47b8959094e 0x15b6733894a87bb)) (q (w 0xf762ca878107ba 0xfc7b483730ad9 0x16541ee80cb11ba 0x115c303831087bb) (w 0x4dc0a18a9711f6 0x3da45e788150db2 0x256425386f11742 0x23ea2b6c10911ee))) (q (w 0x23dc09b814312d6 0x15b446e8577979e 0x15b608488f712b2 0x15de47b857712b1) (w 0xf4c1bf8b351465 0x15dc0788109007e 0x2bbc8bb122e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,981897982156013608),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,3800484175735572308009),(16,20942311772028407259450669245808007882034149163619482211622918),(17,981897982156128310),(19,7895661374394757095449),(20,7674638256168252850309),(24,125355601207437),(25,14228693133),(26,846777897163571333),(27,8560320698774942154901),(28,16979255381),(31,1474612),(32,7181353014),(33,1134986279256268809),(34,138550613057660),(35,3726625131399791976468),(37,128450951049373550557331463),(43,15436669071),(47,59847953106111429574983815),(50,12101609091893540757529),(60,6510272597),(68,382843353668198408),(72,8458074321168365905515481684746257),(73,15385147562957692182545),(74,1207024624592855044),(75,1261038133911388167),(79,7563957791726800871560),(81,56825896815999337094086789),(82,2150145887743171632728846970822662),(84,389300641935207681905832873525591345864708),(85,389300641935232441916208542080267184160785),(87,382823562190422024),(95,123703179010133),(96,138555177050236),(97,131402243891334),(99,1603340298196131925),(101,136903694655641),(105,6235476935654773530676),(108,129757876101316),(109,102266259734690),(110,6715326495144419573893),(111,68627642574071256218709179482255990809),(113,1491011),(114,127008962437301),(116,1139534965237276850),(117,972894631594926228),(118,454910294360301593),(121,14942159953224739758086),(125,8412471989218493407262),(127,3726625126451519848456),(137,64382089111533783996244101),(138,12101532540046865457160),(145,689132662241525788),(154,3800484172986658922518),(156,14647012049144898576388),(163,1134975281657454645),(167,1540295949585473543),(170,3837107434709196111889),(175,8486511172590022500448),(190,60150848751905175040630933),(192,554002134774620245),(193,8264573720276410548248),(194,11400231966485950660616),(195,1139538262832316561),(197,1121516718235771014),(203,262463237633895815541051154436),(207,1860034479557894166),(217,1040450275608510671),(221,72241804080033096134967464),(222,136901614182452),(223,1035923583082487951),(225,1387141674270367764),(229,968389382498336903),(235,1139514621251829917),(238,1139537711600148642),(240,3800421139085556629524),(241,123709555318944),(242,2072663),(248,76170628643448889009627289),(251,138551150108828),(252,6198808653876867432469),(253,9298127371192272715900),(259,788217906391629969),(263,13208332683068834242601),(266,1008893188419747873),(267,36574359943335333343707153),(271,1607818055877165076),(277,14943393970311716347910),(282,129757876101284),(288,6678482549341814923397),(294,85771570913305),(295,548888),(296,8052809885368284702762095335383058),(297,851279847053607069),(298,1121500773102297223),(309,860291444757594268),(311,10773132750418941878276),(312,7870337527507329603326250598998020),(313,10773348927599370608644),(323,810742502202318980),(324,1026915284316102788),(325,1026919682362613892),(329,391843407506776071),(334,262460819745340580137078677510),(335,127005137059999),(341,1071980420265459854),(343,123159664631894),(344,1040455772629557383),(345,819750800968704134),(346,1035927981531660455),(347,1035923583082487942),(348,1035927981531652230),(350,15504023718),(354,75264044959204008988524676),(355,1035951067718557792),(356,136903627808918),(358,37780887443024900887027720),(360,1040432131384615062),(361,761166618121920597),(363,36574359943335883099504648),(371,1261055727171264537),(372,815235655193903188),(373,127008962699471),(374,6004316231099598000573751083728900),(375,1769972931565568044),(379,8781695134059420057773),(382,860288146155643045),(388,8523220018653901873302),(389,7674624745370176069774),(390,828762948898177174),(391,25691961310803129731907613),(392,7261573110636117258350912783269958),(393,14362288214),(396,138003206561927),(397,1031448572636569773),(399,626473221542612510257459929129),(404,257508152414182966754057306120),(405,1949875),(406,886396201694690895436865437737),(407,59485468122352634456898872551552794673),(408,138546787311701),(409,74961850249151015686406264),(411,3726481021159518445573),(412,1387155418165714973),(413,153933305774097),(414,75868876875959185482023074),(416,1121520016233332889),(420,534855082711522775972787028022),(422,127008090284239),(423,71937838568131166416920721),(425,711654505246326809),(428,8412679184485817065497),(432,35667259745789626152296489),(434,102266460979345),(439,12101951378110745485337),(446,207264720527380),(452,1139534964633067667),(453,837769598330101906),(455,11363757328498919055401),(458,123709487784083),(468,30528586948984429892411423),(469,1022571721747150195295640870967),(470,1396149973036613654),(474,136903694557337),(475,8781695141208057848015),(476,4624924244112600478662396315099268),(477,123709488275654),(478,8523224525002509590663),(483,9187505487084369928276),(494,75263934062532691300622376),(499,71334445664062866655125668),(500,10330559516384881221654),(501,3468379729264298418201),(502,136904298897577),(503,10478016374284734406676),(504,1139536614907363414),(505,9298190405637694103591),(506,563009332753899549),(507,130870721258093759498174490),(511,1139534965237276859),(512,557135585567047417109750620296),(513,1117020816129425449),(514,3800421126440300650518),(517,1794238),(520,1711436585125765149),(521,545000433077886996),(524,1139541561568633005),(527,11363433064927097757716),(530,1949923),(533,74959046177398833338679416),(537,127008962420909),(539,138551150149788),(541,136904768659609),(545,10939998310),(549,824258247879999636),(550,1130507421997170850),(552,232759023736076107085114449942),(553,959367338091946117),(556,3813541188748134716016328107524241),(558,824258248953725061),(559,118211795673241),(560,8707709976289488240677),(561,1130504672009945140),(564,123155503882264),(565,138552828133500),(566,32039855025580842439712786),(568,80273342496835),(570,4353814437603907461145),(572,887298196832829572),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(578,3800484176835083935785),(582,9187523476185655443496),(584,812186592599971418775486529540),(586,828762948898046100),(588,125358554316997),(589,116561924366468),(590,125358017388676),(591,125358554259588),(593,21746436702249392997653027664506209515625839480855173211004934),(598,8486204891529061244949),(599,8194974924619044035703815935426564),(600,2029313002488157380616),(604,1139528367697231896),(605,126458200178887),(606,117661570228358),(607,126457663250566),(608,1026944424730042468),(609,105015642783906),(610,12282331298),(611,138554371768492),(612,206716307046455),(614,1819512527802261548),(618,126458199482487),(619,139099160649753),(620,8301998720048258031644),(621,855785096552194183),(622,31133566412661804285370376),(623,1139514621721690274),(624,15053020595190753755202),(626,923326993851793540),(627,932334193106534532),(629,1135034664748851407),(630,986377388634980484),(631,119860593524899),(634,8486515701484524347494),(635,9335178503470135394356),(637,95669055668383),(640,9334903782793958301858),(642,1335320),(643,138550612819992),(644,139103255052384),(647,123157517148214),(648,6789226077374270161046),(649,819740898182479925),(650,1139536064413335652),(651,1031424932129742981),(652,201218077745198),(655,31133049971380634846961686),(659,107598382910851810972803117),(665,68312352539015470499979442),(674,11474370266437979136041),(678,138555176222816),(679,1139528367697362984),(683,232759024658444847513057091609),(686,8412152194057900466201),(688,26296424243129542303227924),(692,833265997897203765),(693,1603336999258103813),(694,41376785445811739696005899590721404953),(695,1540298698364862486),(696,139103590383803),(697,139102651064483),(698,136903627317300),(699,5050877119641499417213331548315688),(715,13134545706772720951337),(720,1139528367697264668),(721,136904298537113),(722,626466576546281771999783731253),(723,1612349146651205719),(724,136904567431321),(725,1040432681274720431),(727,89464975227449398050234376),(728,127557309161648),(748,83571205922840),(749,68914527485019968474677273),(753,6789226075725002719382),(755,113810997526687),(758,1121522765482598606),(763,906280312082334367367880622150),(765,15436906723),(767,7221260807318735326679160785797124),(769,76170738909512336157253657),(770,13134545706773861802025),(772,30527332525343723378384916),(773,8486470663288825241747),(774,8597155632980245651604),(782,71335183677954199131553924),(788,1121524415421145278),(791,8449568153646822473861),(792,3579051193654126551065),(793,10920927384338698674184),(794,65894058146376852752597022),(795,18135916674775919785852948),(796,465521675725584822268471689356),(798,92369178484873),(806,1950105371452784669),(810,136904768413748),(814,8560329691126360490116),(815,124809201172684),(816,123708883837061),(818,1130507972356915350),(825,129661647977130272944734228),(826,382835108740407301),(827,1540287703248461855),(828,1135037413527748797),(829,103064763508823717417771046),(830,972894630655205523),(831,37782658488103406317936669),(835,1639370194458083372),(836,11437445230550093045801),(843,36573843357957120254713887),(845,1139527267782991956),(846,1035932930072174726),(848,9335083942723515293860),(849,201218077605934),(855,8486475169637500305542),(860,8301823051074750234764),(861,7822234720708013490204),(864,116561924366471),(871,136347764326487),(872,108202919607636518030991401),(877,1117016416471720056),(893,136904768299060),(897,62871780364728738858016904),(902,138553498476640),(903,35667111955636214265225223),(905,6678505075586893078685),(906,15237573619715274137655),(909,71335183677961896652873934),(911,959370086870974611),(914,138004615635100),(915,139100369084574),(918,1139547059529613432),(929,1751936540138848260),(930,27985092628),(931,32039744336095455958442015),(932,1787965337157812228),(933,118761685917903),(934,124824173590529663033212935),(935,1823994134176776196),(936,1842008532686258180),(937,7748447747163028619411),(938,8080529676185585819798),(939,3514653),(940,1751958533056086060),(941,3547445),(942,124826092160020613624643610),(943,74961702823801818335027241),(944,126035017979635242799349786),(945,2150158270771006118234128973406212),(946,8376927352196233098610075601387524),(948,1121520016032006297),(950,3481873),(951,15503843518),(952,14352044320389790793794),(953,139100503318690),(954,3209981195945246973981),(958,3514649),(959,3547417),(960,136903694426164),(962,3416349),(963,309516142871316449359024087069),(964,1071984268555976849),(965,3547421),(966,3514655),(967,3209972179399069605907),(969,139100368945311),(970,3252517),(972,9187325323304106098740),(973,139103657705574),(974,954855486757838888),(975,139102516789344),(976,3350823),(979,3449129),(980,3481897),(981,57732960210173972947640468),(982,3547433),(983,1134999475543580712),(984,68916815471344631917691028),(985,1783483730447679532),(987,1842030525603495980),(988,824256599485046807),(989,1139528367763800092),(993,1126026365982359730),(995,71636566447463096424087620),(996,454910295165706265),(999,85772108308513),(1000,11474343214599618478088),(1004,3547447),(1005,1116994424628510761),(1006,80273342496875),(1007,123708883886237),(1008,128452205711714384043384870),(1009,824258248953766023),(1010,1026900988382969956),(1016,3547457),(1017,954843394345042004),(1019,1126017567943016582),(1022,3449161),(1023,3481929),(1024,3514697),(1026,1134987379439861884),(1027,963850593599782998),(1028,31435871731111196889497625),(1029,819735405523927094),(1030,1035908187637710950),(1031,684627416702812184),(1032,963857185367072791),(1033,981900731069595794),(1035,851279846248276125),(1036,75264118786712700272099462),(1038,3984965149813551570985),(1040,3800484190580992409622),(1043,963856090553565245),(1045,933471777132081942893951131656),(1046,1008886589873487968),(1047,1333122667058069521),(1048,28320028682343657189770624113516424199377566875652),(1049,194069506990109),(1050,71939683422703414664405140),(1052,657604719426961424),(1053,1013428677307007121),(1055,3416421),(1056,3481957),(1057,3726625126451519864840),(1058,8818579613909146812550),(1059,31133049971388881184170004),(1061,3481959),(1064,32947139744644019507281964),(1067,1335417),(1069,126034354072493372836585513),(1070,1261037034668236817),(1072,138548934582325),(1073,1860053724232958002),(1074,101167352012950),(1075,68915560935102388437680265),(1076,1117012568181407864),(1077,267426484283635801780595662853),(1080,1261038134314082312),(1081,3210116305033109938201),(1082,14228070484),(1085,9150409303414520447096),(1086,1396163716932059167),(1087,9187509996181689893016),(1089,3416445),(1090,7637807818416556523665),(1091,11437661434118532382758),(1093,18740379517028690206834696),(1095,139102583955542),(1099,138552828133473),(1100,1071984270032773325),(1102,4340960592535581710192231447855129),(1104,120411020517526),(1128,981897982155882520),(1132,1540278906014588953),(1137,7859141737249454194841),(1138,118761685328007),(1147,2040039),(1153,711649014467035166),(1162,972894631593811989),(1166,1139547610292060348),(1168,64382089111547529435299997),(1169,136903694672025),(1170,1860043276791889942),(1171,8264952076524132671509),(1172,1265558229099126809),(1173,31133566403654604560826376),(1175,13208364209366676987945),(1177,1026939476591943827),(1178,206716307038249),(1179,139104865656952),(1180,12101532543344930578500),(1182,118211795509372),(1183,136903493345433),(1184,1012738319093439244299231444996),(1186,83572547723273),(1191,421967749342159458715783104809592705564676),(1211,828762947891413139),(1212,105016045478050),(1219,1135024216435089460),(1223,292184982837762413826834481177),(1225,139100704653470),(1229,1540287703248216083),(1230,11806195463339110563857),(1231,1013396238022680600),(1232,118211795509369),(1233,257522057164172478927826354196),(1234,130857387475110),(1236,1116972980930379896),(1238,1135032458745421929),(1257,1008926177124515936),(1262,1265567026332999705),(1266,89766579484054497595400233),(1270,8781695128559378751633),(1272,463918594066292761),(1274,139102516789276),(1275,463926292795531305),(1276,828761848849604741),(1277,855785096552554646),(1278,6936804533563372576901),(1279,6383316631413488566420),(1280,139103321096220),(1281,7637807818416556556433),(1283,11363577188362450542617),(1284,3383639),(1285,1013428677374107793),(1286,3383607),(1287,18740379517029239962648584),(1288,292172589650934328110566522900),(1289,104465752809644),(1290,131401304367238),(1291,1071984270166614182),(1292,85770229178396),(1293,1949907),(1295,136354877857879),(1296,391859900516835353),(1297,12101532542246559785030),(1298,11437373172956055117855),(1300,56826191963905616159858828),(1301,139103590449315),(1302,1071986467646464175),(1303,391851654179602463),(1305,828762948696899746),(1306,13208364209916567371863),(1307,108203214782563847118823494),(1308,463926292795531286),(1312,833250051756556328),(1313,86871082541081),(1314,1612420065151197271),(1315,711652309847171095),(1316,828762947891486870),(1317,828762948696793238),(1318,3416405),(1319,1139538264443338948),(1322,1044961022799544357),(1324,9150274193224595308596),(1326,262470492037476332793191841836),(1327,1031444175731146949),(1328,7932928714643804070023),(1329,959370087072440467),(1330,138549740183592),(1331,402911604467305548626650698080924291088388),(1332,909375),(1333,10330568524684251570196),(1335,810733705034899477),(1336,1139538811111620765),(1337,3416373),(1338,136904298913961),(1340,3578916077418162888726),(1341,2793781),(1342,153933305790481),(1345,2924885),(1347,819741999438700567),(1348,1139511323186667673),(1349,842261101920100502),(1350,3514709),(1352,725163659088871452),(1353,1337602078234935316),(1354,3210003715043230998548),(1355,3383655),(1356,2941285),(1357,16980295843),(1358,1013428677374107801),(1360,1117016416941883512),(1361,9335079424828760301736),(1362,11363649245956488470569),(1363,101166009729078),(1364,138552827191382),(1365,9187433413538822389784),(1366,1121498015665127448),(1367,138552692973652),(1368,14647106643980540108804),(1369,1261055726500126740),(1370,31434358976484018573541393),(1371,86871619936289),(1373,2072814),(1374,169880251301908),(1375,9335083927878497640610),(1376,75264081897717705106325636),(1377,6678518580888015708305),(1378,1387141674270367780),(1379,828762948898160788),(1380,16980410595),(1381,11437512784544503603238),(1382,62871706505693199774892168),(1383,1126030761008660642),(1384,123709487784081),(1385,27985092676),(1386,3800421121490753363990),(1387,3468379737511575330847),(1388,3514711),(1391,1697913690206429209),(1392,75262642718388286111776792),(1394,186922681409565),(1395,13134536697924198768681),(1396,138548666441752),(1397,11363757346091440709657),(1398,1540282755446259767),(1399,1116971880478351369),(1400,130857454665901),(1401,136904768676053),(1402,3800484190578979282985),(1403,105015575683230),(1404,127558718431395),(1405,138000387637410),(1406,8486511133003174191143),(1407,12101528030948404568089),(1408,13134568226422474448981),(1409,31435023104310517017395208),(1410,1950076232515354632),(1411,22817841237),(1413,188023401275414),(1414,12101519014403300991001),(1415,9150598490336890814584),(1416,1017933926738911410),(1417,1044949475578585250),(1418,1026920776303419446),(1419,846777897297813668),(1420,15975348768584749072392),(1421,8560320698775009263749),(1422,10920936392636995239961),(1425,1121496924677243028),(1426,886458763716739102561779728391),(1429,1949915),(1430,762647537981720837778584281129),(1431,959366236432547868),(1432,31133566489222998084861974),(1434,828761849185280148),(1435,7859209291242790887558),(1437,100617461948569),(1439,1121499673590669476),(1440,92368640614409),(1441,1121500773102297238),(1442,31133566489221897969254408),(1445,26297272838395678129823769),(1446,13134550210374361849892),(1447,9187523506980572004504),(1449,18135842811238431282331656),(1450,3210048751039303434262),(1451,238710573406298120),(1453,382823562190438420),(1455,27986010197),(1457,1396163716931960863),(1458,16980492478),(1460,3726481016211514793992),(1461,1002816059063645395572853194758),(1462,968391031027835033),(1463,93696104915636158239940630),(1464,138550679707702),(1466,136904567431381),(1467,62870636653085369849487502),(1468,7674624745369370738828),(1469,10920927384338228887577),(1470,1126024165952250003),(1473,139099093852317),(1474,11437512780696078565407),(1476,53199193175658590463164552),(1477,15973441695),(1478,76169374120719644240347284),(1479,1062963875161890992),(1480,136904768757975),(1481,972895731307806868),(1482,46525008308859377800759587000132247560),(1483,22818234453),(1484,113260906135695),(1485,10920940892388331929625),(1487,6715317487940734992405),(1488,186922681212953),(1489,136904298897592),(1490,136904298913976),(1491,1062975419295621284),(1492,7674633752569565028488),(1493,2150128559605231334346751075393563),(1494,25692182568133827909287944),(1498,186923755413524),(1499,9150553435095270719608),(1500,8523251546600273862791),(1501,299617156655902133792211673110),(1502,292185285143130405015839358998),(1503,3984960646211910934569),(1504,120410953269398),(1505,896317493198864519),(1506,32644834507279762436161544),(1507,31435281358738545006813192),(1508,1013427027972522024),(1509,102265051635858),(1510,7969822193993922060423),(1511,463918596079403028),(1513,1607802660835196936),(1514,8376892688969767052951997208797193),(1515,85837090770293658451419156),(1516,1040435979809628329),(1517,123709555335328),(1518,569509848836932697064733999257),(1519,127008761110697),(1520,27649548356),(1521,9335034403677772824780),(1522,1071983720075149383),(1523,828762948695810071),(1524,7969822190145161576581),(1525,9187523502030621933736),(1527,136353804632183),(1529,123709488275606),(1531,139105000005820),(1532,68010010282024888819695752),(1533,1612345298226176038),(1534,1022420481855627428),(1535,1022418282630906004),(1536,136354475253880),(1538,1035947775090065607),(1540,32039855016569794759639046),(1542,6715326495144419672197),(1543,828762948898250902),(1544,6678424000340991131676),(1545,626473526762809314453939830934),(1546,108202698242201285109932073),(1547,1135033558257049705),(1548,136904834859108),(1549,136903627563161),(1550,188023401332823),(1551,6494006103054195196039),(1552,1044962122311327951),(1553,136904298659993),(1554,3837386685925652897799),(1556,1135007172124975158),(1557,12752093346),(1558,1135033560404377661),(1559,89770712068139015456874534),(1560,9335173998771600531618),(1561,3732416506929978754610264835981447),(1562,15504023687),(1563,1130533264211607716),(1566,1135032458745126981),(1567,138551150084251),(1568,3136252754899148914708),(1569,3136252754899148898312),(1570,3579051193653321211912),(1571,229253879201812),(1572,136903627808952),(1573,2150190453584585897409895756611588),(1574,2072766),(1575,14647012062339038109700),(1577,1121520016703283353),(1579,257510268735388608101024530440),(1581,65288783476248604302254213),(1582,968373436358566035),(1583,4624854909797813294788254985568404),(1584,7969961802832651796612),(1585,11437512784544503373843),(1586,1013428127954034847),(1587,3136194208104395776020),(1588,10330424401798923231249),(1589,136903627448473),(1590,65289927187903518518485139),(1591,129757941997617),(1593,1261030437799796758),(1594,1261055726500126728),(1595,9150553421901131186296),(1596,1121512867729973332),(1597,14647097636781151133702),(1598,37480722203628425615786028),(1600,2072807),(1601,1135026966690889852),(1602,16980041887),(1603,118761685926023),(1604,3800421109945612812296),(1605,1035946124547113094),(1608,9297969744653746610197),(1610,126457864577158),(1613,16778715295),(1614,1819512527466668073),(1615,11437841578103627202598),(1616,127558852673712),(1617,13134568226422474448964),(1618,1556591),(1619,1261030437329993745),(1620,1135012121739755550),(1623,108312969494662),(1624,1261030437799796756),(1625,64986515087325502857519249),(1626,16779108542),(1628,10367538570177045381128),(1629,257506036793989633953746812936),(1630,824256599485046934),(1631,127558852591782),(1632,2072783),(1633,16980082861),(1634,16980025517),(1635,1139547058992291960),(1636,7637744768021773295756),(1637,127558852821158),(1638,1121520016703504582),(1641,1139534964633034933),(1642,1139547057448984696),(1643,977398225181523992),(1644,2072751),(1645,108207678930658481849253958),(1647,126458870603878),(1649,118761684787223),(1650,138553766740065),(1651,968375087236817055),(1652,15302434948),(1653,8412688192243149996164),(1654,1121515609998917656),(1655,1261023840260243476),(1657,1035947774888738918),(1658,16980222140),(1659,1121514519011033236),(1660,105014904504479),(1662,127006881947814),(1663,65289927304997658451706002),(1665,1130534363924848806),(1667,18858287172),(1668,130857454854342),(1669,2941239),(1670,13245293703768039637030),(1671,1261023840260227080),(1672,11544051871),(1674,18858418261),(1675,8523368657781697724548),(1677,30528587061574419771236372),(1678,2072639),(1679,8264965591174996852832),(1682,9150292209824074612856),(1683,11437512780695877181465),(1684,7424248315671788772765056908181550),(1685,23958560836),(1686,55315034761450421757214855),(1687,1035948325315731662),(1688,1396172513025081391),(1690,7859159753297432559769),(1691,14499438108649850052614),(1692,1387177408666705956),(1693,1396146123605008409),(1694,6678405983748827086872),(1695,37782510770018034500403208),(1696,131407277514886),(1697,981886983952621719),(1698,136903627571353),(1699,1121522216464916676),(1700,76171108312835801694470316),(1701,3800421122591674408982),(1702,309517654655852341340257353748),(1703,137454591467654),(1704,1892571),(1705,1013428127752511641),(1706,1044961021591658672),(1707,972895731106373785),(1710,262463237744553761983627837444),(1711,123156577591336),(1712,8486515702584103723168),(1715,62870636653085369849487496),(1716,968389381894627487),(1717,1044961022799421613),(1718,1076479072627450006),(1719,16711983288),(1720,117111814070405),(1721,52896666541324006669254792),(1723,1612380482732597335),(1724,886422498893990047433943195735),(1725,1531279404347662361),(1726,69520245219352135872135336),(1727,968375087236694163),(1729,36574359943340831371632660),(1730,103669742931986839857840166),(1732,6936696433976968110220),(1733,463926292660912148),(1735,12752134319),(1736,1035925232349929606),(1737,101167351980185),(1738,71939646596753318401589398),(1739,8449437547608159789189),(1740,8412679160296561352741),(1742,11474338740137988890665),(1743,16711614633),(1744,136903493329049),(1745,102265185853586),(1746,18135842874288826065534996),(1747,3579051193653321211926),(1748,136904567357624),(1751,539799589239986660098893299854),(1752,136904567349461),(1756,130854300344471),(1757,2941237),(1759,136904567087257),(1760,1556655),(1761,96218006151318),(1763,16711983320),(1764,1695934),(1765,138553499181212),(1766,16711491737),(1767,1787965337627672585),(1769,2048231),(1770,118211795476633),(1771,1121523865665077401),(1772,35666521727369953895694356),(1773,9150611947249232846885),(1775,16980418748),(1778,11363577188362316300317),(1779,118211795796121),(1783,136904567431383),(1784,31133566412661803815411720),(1785,137450497523871),(1786,127008962691278),(1787,51177306242105847302383458256748167174),(1791,136903627808966),(1792,9187446939736102576260),(1794,1139538264443338916),(1795,454910295165706260),(1801,1139523965959733272),(1802,16711876777),(1804,136904768757973),(1805,7822243730107432730708),(1806,7895909108658213396501),(1807,59488916131983744046680402108340305943),(1808,1261083213888143380),(1809,9187437916045448609949),(1814,1013428126947401881),(1815,8377402724799867251619418779992086),(1819,36574359943335883099521044),(1821,3800484194429417340950),(1822,136903694672053),(1823,118761685704851),(1825,3800466176179530096665),(1826,1116971880478416921),(1827,70124486754712069675851909),(1829,8301827550826086908040),(1831,123709554950289),(1832,954848886466486293),(1833,123709554892945),(1835,16711606441),(1836,20737335316),(1837,824258249356419222),(1841,103915929854108),(1842,846777347407683748),(1843,136904298651801),(1844,119687567288493311217205314),(1847,1387155418031472669),(1851,1071983720074371111),(1852,11437373172956055117849),(1858,7969822190145161552008),(1861,126456051982423),(1866,65289853400915678338285701),(1867,257522055762161382530610438152),(1868,116561924366485),(1869,1139547060267761784),(1871,7969961814929762992278),(1875,2150190453584401461496005454520324),(1880,972895730300870809),(1882,126457663250599),(1883,68010047175525681025196180),(1885,154488296628246),(1888,1878047778421514265),(1890,11363649245956354228265),(1891,11474329710398745780265),(1892,1062975421309026341),(1893,11437512784544772055078),(1895,1878056575655387161),(1897,262463237744567271133242507268),(1898,10920940921525658525704),(1899,107598235323386772274356229),(1900,12101532530699741241369),(1903,855784546662424726),(1909,463926292795146262),(1910,229253879078941),(1912,27985223765),(1913,104465954168995),(1915,69520245147285744533102742),(1916,569520426900938313425690534038),(1919,53803323994527478711566364),(1921,15973408927),(1922,15503646879),(1923,1433759),(1924,684615319523917848),(1927,1139538264443093156),(1928,1873554624288948232),(1929,14905446623357811671084),(1930,1031427681043259561),(1935,1139542112397426716),(1936,9150287705672744869909),(1937,824258248752439446),(1939,60150848751903525773131908),(1941,1387137825308483604),(1943,15504023750),(1946,59243416400319521383055493),(1948,3833831032339546779526326211854472),(1949,1819512527668027438),(1955,96722847282313285153030176),(1958,1008892084880678937),(1959,1396163716932083743),(1961,16778911943),(1962,1535774205734699037),(1963,125359358976100),(1964,981897982155915292),(1965,5829873772402676318229),(1967,32644834516288610958344200),(1970,9150301217023463555192),(1971,1044962122311000230),(1972,46732801359901),(1973,9150598489234090467448),(1974,46732935602205),(1975,3210116305032304599060),(1977,9261337509270817980578),(1979,32702415023542671729326757736682542253991788879876),(1981,1035927981732978822),(1982,74959156884871125974327318),(1983,3991994021428548795075370103158827757202644996),(1989,55617266207344130883035289),(1991,23958691925),(1995,124825944802264998271033414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753262 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ec2db85c70005 0x1d6413846078b12 0xa643ce84890f9a 0x10845aa81e10ce6) (w 0x22740a38109081e 0x1bcc4ad89510a9e 0x254c253814906e6 0x23dc6b08dfe828f)) (q (w 0x368401f42718b12 0x123c13689a2881f 0x1b24347866e84db 0x108628d84b305ee) (w 0xfa247c0c30199 0x1b7c2b14035806a 0x17c429a8bc88a9f 0x1bbc0a082168c7f))) (q (q (w 0xa6414d80a4842f 0x354014808a814b 0x3340298c948053 0x14e02b809d16ee) (w 0xa602b8c950051 0x15fc1a087691809 0x59445088f70486 0x4bc01f43418b1a)) (q (w 0x286c3228cda825f 0x15fc2bd86fd0942 0x255c1d885f5026e 0x1f146f78a0d152e) (w 0xdcc54a81c312a6 0x256406586f3007e 0x25544ae88f70b2a 0x19be222873d0e76)))) (q (q (q (w 0x2f6c0c587690005 0x25441ee895302ca 0x165461181990c7e 0xe342b683e28317) (w 0xa64251456d9176 0x2024414882303c2 0x252c46c8149184a 0x1bc42b6803f1c7a)) (q (w 0x25644ad894d094e 0x78624388bb11ee 0x82251c2450c0d 0x1ddc14c829b141a) (w 0x8bc53e8a0f0ef2 0x7e4251889b1682 0x121c45d895b129a 0x8647b89590de6))) (q (q (w 0x226c5a0822f1885 0x894633456d890e 0x14fc50588dd11f6 0x22ec010856d0946) (w 0x255401f8e3d1296 0x35ec46e40218e7a 0x17c44248239149a 0x286c34f86bd146e)) (q (w 0x15fc2bd88fb0942 0x1bcc01081370282 0x256401f8e3d1296 0x255c32288bb11ee) (w 0x2554314843d0cce 0x1b4c7b440218e7a 0x128c34f88dd146e 0x15ec44d84a11436))))) (q (q (q (q (w 0x21241df833b0afe 0x42476083e30ef2 0x254c3148021071a 0x199c4ab848703c2) (w 0x25644a886fd0c8a 0x1cf44aa88bb11ee 0xefc0fe80dc8043 0x2fcc64382c50c52)) (q (w 0x162448b8def0c7e 0x150c6248565091a 0x171400140dd92a2 0x2d6a162cbdb03c3) (w 0xc1128d6d026e 0x17242e288dd03f2 0x3742c488bb1576 0x8438043e38b6a))) (q (q (w 0x15441f1802192be 0x8206ec58901ba 0x149a010c95303ca 0x3cc3e0835f0d0a) (w 0x1ddc41e846f1566 0x23ec222819f0fce 0x91411f88dd0f5e 0x322414c80731682)) (q (w 0x25340a48c251012 0x17d44af820d094e 0x2f221f1c8f712b2 0x2d02246c4571b92) (w 0x2b5464488dd048a 0xfc24688fb0286 0x255c1f1894b1c7a 0x18fc3228667041a)))) (q (q (q (w 0x256445d80211c32 0x864a981e511ee 0x1d442ef85e109c1 0x24c3c6829b0156) (w 0x1f4c3eb8b3106b6 0x5443ba810b01f2 0x237454a8f4f088a 0x90c4ab88fb1136)) (q (w 0x18fc333823d048e 0x25644ad894d1c32 0x29041b9841711ee 0x308c1ec894b0dee) (w 0x2ac1ee89508157 0x254c0f2895f0042 0x11bc18387228043 0x1b5c1bc80a50836))) (q (q (w 0x28bc2228b631566 0x1dfc3ec87f10432 0x236441188831052 0x332400140a5894e) (w 0x2b0c2db85c7013a 0x29447d8f070e26 0x2e8444d88dd048a 0x208c3bf8a4d14fa)) (q (w 0x52446c803f1052 0x245c4ad894d028e 0x254447b8959094e 0x8fc06b40a592a6) (w 0x184046836b0a7e 0x76478384fb1136 0x1e2c47d833b031e 0x2f3c40f81430efe)))))) (q (q (q (q (q (w 0x7e43d782251742 0x2944a5857711ba 0x163c2ca89511176 0x254c0f2895f0042) (w 0x8647b8959122e 0x23ec46e810f0cdd 0x1af425f8a9d0682 0x286c290894b12a2)) (q (w 0x15fc1ec8bf30dfa 0x105c611818b0af6 0x374065803f11ee 0x1d72046c0210b12) (w 0x22343a040a5836e 0xec4592814b0e86 0x9b43e28a0d152e 0x2374222810f1cde))) (q (q (w 0x8f412185f511f6 0x25346f782c512ae 0x19142da86f70bca 0x23dc4ac86f30dfa) (w 0x257c733894b06e6 0x374065803f011a 0x2542010c0210b12 0x2344af80210b82)) (q (w 0x16d466081e08043 0x844ae873b12be 0x1cc2046cd5f0043 0x9aa055c6ad145a) (w 0x32e38887310832 0x2c0436983ef065d 0x2a5c420846f1cde 0x206c3f8875b0f16)))) (q (q (q (w 0x255c5da881f102a 0x10f458986450cce 0x13c438e88f712b2 0xfc087822d0812) (w 0x1c4427f80ab09be 0x172c4a88cf5122e 0x255434885d111ba 0x3134046895d0042)) (q (w 0x207c1b8864c81bb 0x255c2fd8bb501d2 0x33042f68951021e 0x254c2de88dd11ee) (w 0x51e046895d03ca 0x92c2c080050051 0x150464283bf0936 0x1b345f586190b1a))) (q (q (w 0x51c6b786671b8e 0x137c06d803f063a 0x152439483f912f2 0x31341a588f70bda) (w 0xc48b85bd1576 0x25740f289531982 0x36a014c021011a 0x247466185fb07fe)) (q (w 0x2aec2f6834b0052 0x23dc48b8003189a 0x254c046895d1982 0x255453280dd03ca) (w 0x48401f40038042 0xa65a1803e8043 0xfa046c4e91a5d 0x115c20540dd8706))))) (q (q (q (q (w 0x51e0a88d4a8243 0xfa0c5c42d007d 0x9d401f41e18502 0x9b61c6838a83f3) (w 0xfa13ac3df007d 0xe8401f4281873a 0xcbe4fc803e858b 0xfa1a0c9fb007d)) (q (w 0xf4c01f434b873e 0x4a6094803e8707 0xfa1c5c3a3007d 0x28a401f439d874a) (w 0xe864fe803e873f 0xfa099c38d0265 0x46c01f412b8256 0x45e08b803e8237))) (q (q (w 0xfa08ec11d007d 0x4c401f4125824a 0xe8e1ed803e8263 0xfa13dc27b007d) (w 0xf4401f43a5879e 0xdfe1bf803e879f 0xfa1e8c38d0869 0x109c01f43818702)) (q (w 0xf6e214803e87a7 0xfa13ec27d007d 0xa1401f42838506 0xf761c683e4850b) (w 0xa2a143c38d050d 0xe3421b428b871a 0xe6e1cd803e87bf 0xfa1f1c431007d)))) (q (q (q (w 0x2c5c01f43e5885e 0xffe59f803e87df 0xfa129c253007d 0x2cec01f44199646) (w 0x109e5b6803e8837 0xfa214cb35007d 0x137c01f442d971a 0x10c6280803e885f)) (q (w 0xfa21ac511007d 0x2ff401f4437981e 0x128e5ff803e891b 0xfa26fcc5d007d) (w 0x219c01f445d88ba 0x13c63b9803e89c3 0xfa280ccc5007d 0x24cc01f45118f26))) (q (q (w 0x15de40b803e8adb 0xfa303c921007d 0x95401f463f965e 0x193662f803e84ab) (w 0xfa337cce7007d 0xba401f46739b2e 0x1af6723803e85d3 0xfa36bc8e3007d)) (q (w 0x2b1c01f46ef8ea6 0x1d06711803e8e53 0xfa3a9cac3007d 0x316c01f476998da) (w 0x1e0e59b803e8ee7 0xfa229c453007d 0x396c01f47939cca 0x145e28b803e8f3b))))))) (q (q (q (q (q (q (w 0xfa3d7c38d1cc5 0x304c01f47b59dbe 0x20ee544803e902f 0x249a433cf23007d) (w 0x1c9c01f488d871a 0x224e509803e8e4f 0xfa44dc38d14dd 0xb4401f489d9a7a)) (q (w 0x1c4e389803e85a3 0xfa451cf15007d 0x304401f47ab8f56 0x22ee7c5803e916f) (w 0xfa45eccd5007d 0xccc01f48c1957e 0x230e551803e8667 0x9aa0eec1dd007d))) (q (q (w 0x2f6401f426b871a 0x906120803e91b3 0xfa46ecc31007d 0xe3456048df9c7a) (w 0x23ee69a803e91c7 0xfa3f1c7e3007d 0x19f401f48fd9a5a 0x245e531803e8cfb)) (q (w 0xfa1dcc38d0771 0xe34648491999a6 0x125624a803e9237 0xfa490cd6b007d) (w 0x39401f462f8c5e 0xc36186803e81cb 0xfa022c045007d 0x141c01f417d82fa)))) (q (q (q (w 0x112e225803e8a0f 0xfa38fc71f007d 0x1aec01f41138226 0x10ce219803e8d77) (w 0xfa22cc459007d 0xe34065403f906a 0xe3629e80d68197 0x20d64dd88f71369)) (q (w 0x3792493c58b0119 0x47c79a493386e6 0x24ee2e789ae823f 0x1a3436684fd0c31) (w 0x25265418d7a89fb 0x252e39586811602 0x18d6008800b0c69 0x1bcc14a8d0d125d))) (q (q (w 0x20d401c89c2929b 0x1c641c086e892a3 0x23663d588d892ab 0xf4e1c083d30715) (w 0x255e3c881b50e85 0x94a0e6c5ad0399 0x27ca22cc459040e 0x25660f285ad8e7a)) (q (w 0x30524adcdbb1659 0x257654b83af0db2 0x257e43c886d0fb2 0x258609283a30739) (w 0x38ea183c3070a4d 0xcc2293c1510bba 0x59c22543318072 0xa54379895e92c7))))) (q (q (q (q (w 0x10f465286d092bf 0x257e436895f152e 0x2b2a26cc4d911e5 0x7b61b983b303da) (w 0x272a1d9ce6712f9 0x105420b88e90b92 0x270c4a983b3003a 0x16541da89c111ee)) (q (w 0x1fc44ce43b39392 0x259613a8c22876b 0x27242d489c90766 0x259e2a38cea8767) (w 0x23a24b4cdcd1391 0x2704703810f14e2 0x25ae37f892d1ade 0x25b65b289790d89))) (q (q (w 0x25be3e68a8d15c9 0xdcc0eb8f6911d1 0x25b44be8ced0d5a 0x1a2c5fb83d90dfa) (w 0x5fc4968d6f0cce 0x1f2a4b8c7111392 0xc7c59684650fc2 0x25ac676431f852a)) (q (w 0xc7c4be83d91246 0x5fc38889711382 0x254c4e488f71386 0xecc4df8aa912d2) (w 0x272447b89c30ca2 0x13da18fc96912a6 0x35bc461871119b2 0x9d44b4892d1396)))) (q (q (q (w 0x26fc39e89c9063e 0x13de18984658766 0x275a3e5c0210361 0x1f8620b88610b86) (w 0x1c6a430c1e50625 0x17562ea865f0d16 0x25f232fc73f1351 0x175238dca871022)) (q (w 0x1c322eac5cf0b72 0x52431b470d8a12 0x1a3c14186189187 0xa5415e89e69247) (w 0x7944e4492d851a 0x23761c188dc92a7 0x62c4b5c1e10715 0x25ce141838a92e3))) (q (q (w 0x2b124bac1090675 0x162c6ab49918602 0x13a42c48d2e932f 0xa0c26244e991ee) (w 0x268e63d8554933b 0x14ca4dcc1031edd 0x17ec4aa8b110b8a 0x144439386a51326)) (q (w 0x14ce6608abb09e2 0x18b2003c0071819 0x23dc679462d99c6 0x170439649c590d2) (w 0x394444d88c4938f 0x31e06389da93f3 0x16821dbc51d076d 0x192438885c91296)))))) (q (q (q (q (q (w 0x2e8c4a881e5135e 0x147647b86f7037a 0x145428e85a30971 0x272228ec1bd1746) (w 0x14740f285a18626 0x252e0de8ba28a3b 0x4ec0368b6b095d 0x1dfc6778097031e)) (q (w 0xe9c0718d7b103e 0x270c2fa8649044a 0x2524081848711ee 0x168415d894b135e) (w 0x7944e088e9118e 0x25a204bc51d07c6 0x25e0f280970626 0xfb60f283ed1391))) (q (q (w 0x17242ad8f5511d1 0x7944d784870212 0x145439685a30972 0xc4c04b837307da) (w 0x27c44a8409783ca 0x1cb425c835911ee 0x25e04b80030b82 0x25e04b81e50765)) (q (w 0x112451243b390c2 0xdfc3d583c487db 0x12be45180028893 0xac364832503cd) (w 0x18f404580c303a2 0x2745bb80d7009a 0x232445985b70a7e 0x7a41068ab70426)))) (q (q (q (w 0x2c02026c8b906ca 0x5143a141d18c92 0x1b7439541458276 0x12e634586670c26) (w 0x25e1f886f7012d 0x1d1447487791a1d 0x26bc08480770b92 0x119446386551c32)) (q (w 0x25f472b80030dee 0x17041ac43f1812e 0x395c00183f10cce 0x1194463809712fa) (w 0x2da43dd40978dee 0x27042ae85a500ee 0xaec04b89bf0cce 0xfc637b8465118e))) (q (q (w 0x119446385cf06b1 0x105447485fd0dee 0x14562048ddf1382 0x1ae082806b16a5) (w 0x231c084893b1c39 0x2d4a28ec6f708ca 0x25c4df823100ee 0x145437b8465118e)) (q (w 0x157c2cc45158a3a 0x366434586190a3b 0x25c37e851504be 0xfc437b84650576) (w 0x186428e86fc8a2b 0x1194463855d0d16 0x145404b89bf0dee 0xe6c6b7451d87e2))))) (q (q (q (q (w 0x33042ea439b923a 0x157428e839b0b96 0x119446383f10a2a 0xfc604b89bf0dee) (w 0xc28ac66d0df5 0x157e70a80028a3b 0x2d3a2d1cd9f0005 0x19b404b86f708ca)) (q (w 0x25e44783f10006 0xfc650384811579 0x13422d2c1091b49 0x25c2d040498092) (w 0x18f611d88848bab 0xa395c2e30005 0x374162427d84fa 0x342c60a47bb822e))) (q (q (w 0x223e3b988ae90c3 0x56e0ad81651351 0x1c4a0b2c381080d 0x101e5d487531ace) (w 0x207a45cc6e10695 0x24ee2aa80751632 0x2c0a03ec07d0005 0x74476494b852a)) (q (w 0x743f2495191c2 0x2a4c31949699016 0x1a3c36449fb84ce 0xb7e16f800293fb) (w 0x28160b383cf0869 0x2fbc503c8f71385 0x3ce2507c3a70de6 0xd4015842f0542)))) (q (q (q (w 0x9ec1d2837f08ba 0xf1415082529427 0x28761d2837f1de6 0x2896466841b1219) (w 0x240c04c807f0199 0xf140b18159068a 0x94c2618a1d17ba 0x24443cc8429092a)) (q (w 0x20ec01085070e72 0x106c1e788b7112a 0x1e66282837f074e 0x1c4c04c802d1ae5) (w 0x5a420c8429101e 0x95401483c5113a 0x20ee22b837f0706 0x82417880b1056d))) (q (q (w 0x35c2058c4571966 0x234a1a7c34f0d6a 0x22443e7883b0e7e 0x8841198799156e) (w 0x1ad6282820d045a 0x6ea3ccc73b11a5 0x1bfc39a864505a6 0xdfc05f88d30706)) (q (w 0x2e8a0ddc457119e 0x23143cc82d38706 0x141c0b988c70376 0x6ee35a88c9190a) (w 0x6ec3da8ef70799 0x6ee106837f08ae 0x1e661d38ae10f31 0xadc46983830791)))))))) (q (q (q (q (q (q (q (w 0xdfc3cc84550e76 0xe0c18a8c328f33 0x62c04e88d307fe 0xc561bf84c30e76) (w 0xffe04e836b183d 0x372429f8acd0021 0x2bec06d8165038e 0x154156825307fe)) (q (w 0x1e6418a83cd00a2 0x71e459850506fe 0x954261844f0099 0x170c46280bf11a6) (w 0x22cc2828175118e 0x3c2410e8891038e 0x23240dd88b50426 0x18e2026c20d0d6a))) (q (q (w 0xbd40c5809d1b12 0xdfc1c18a32862b 0x33e29f80ce8c73 0x234c05f85c31189) (w 0x203c0b688c70c72 0x33e28280cf0132 0xb41c586b904a5 0xdfc067808b0132)) (q (w 0xb628283151192 0x1c5c57d80b911a1 0xb406185c7159e 0x71c026889d062a) (w 0x3c244648505041a 0x224410988b30d6a 0xb60dd88b5043a 0x36c40780e702c9)))) (q (q (q (w 0xa8418a83a11172 0x1eac2248341143a 0x1361d288b3113a 0x130c1b381f911f9) (w 0x134153807b078a 0x874448802d074a 0xdfc0dd88b50426 0x2fe2016c505041a)) (q (w 0x34c474804d82ce 0xf3c47388f111d6 0x34c026890680f7 0x84c484890f120a) (w 0x1b5c45d864500f6 0xbc41b381f905c6 0x2141e7820d06fe 0x242c51c8904809b))) (q (q (w 0x241c481851708a6 0x28143f18213144a 0x13421a8159026e 0x14141e786b50836) (w 0x106426c407b805a 0x2e6120827b11d6 0x139c1b68b991c95 0x2e2061c085105a)) (q (w 0x1ec061812508a6 0x281421a83c502b2 0x14141bf804d0986 0x1f8c1e7841b0d6a) (w 0x136410a404d805a 0x3ce40b383c3143a 0x20c4b081a70832 0xdfc092827b08a6))))) (q (q (q (q (w 0x1ee1e7841b041a 0x2e641c821d1205 0x2e40ac81170895 0x1ee3f1841b00f6) (w 0x1ec11482131129 0xb420d8505009a 0x241405f8910809b 0x38b42c88595120e)) (q (w 0x219c15b805d179a 0x1ee1e7841b0f3a 0x192c48280011221 0x1dcc48585910b2a) (w 0x56448389030a2e 0x225403d816702c6 0x8a41098909144a 0xf3c20d86b5041a))) (q (q (w 0x2e60268003005a 0x130c1e2828d1dd5 0x240c28b832f1216 0x59c0b18159120e) (w 0x289446b807b026e 0x106c282837f1212 0x223c4d4407b879e 0x5c2e18e1a8187)) (q (w 0x2292067c15902c6 0x6c406787730226 0x201a069c3cf0246 0x34c05f88a70ee6) (w 0x59c1e788df0186 0x13da061c15902c6 0x35e2069c02d02ce 0xcbc54b89b30986)))) (q (q (q (w 0x24d4067886d0a2e 0xf3c1bf84f5017e 0x59c2ca859109b2 0x126412f811e819f) (w 0xccc4ef85c71042 0x26a445789bb13ce 0x165426c80d3019e 0x30c2c881950336)) (q (w 0x1ec10e80030a0a 0x83435a804d0172 0x5640b18167026e 0x2e246be40cf805a) (w 0x1fc2618bdd078a 0x20b40108099062a 0x56406788eb1152 0x106c282837f02c6))) (q (q (w 0x2e403d821d079e 0x83435a802d009a 0x38b42ca84d880f7 0x69c010812911d6) (w 0xadc028805d179a 0x2e403d879d10ce 0x1ad401683cf009a 0x2d40df402d841a)) (q (w 0x3bfc22b82090f6a 0xdfc1d3824d11ae 0xb41128219041a 0x11541a38734809b) (w 0x286c2c0405d856e 0x241c18585250a46 0x18d44828537017e 0x24442db85c70b86)))))) (q (q (q (q (q (w 0xf241e683830986 0x23e4521820d00ba 0x8641bf804d1df2 0x2cc5bc405d805a) (w 0x16dc2e380110a6e 0x3be447c84c3013a 0x2bec399407b86fe 0x1ec1e682ad07fe)) (q (w 0x3be452188f900ba 0xb410c820d06fe 0x46c481405d809a 0x10d43d582a7065e) (w 0x1ed452588650792 0xdfc026805d074a 0x26c2026c02d0432 0x26fc0af80010b9a))) (q (q (w 0x1ed405889d513a6 0x32f43aa8029110a 0x24c4454890908ae 0x8341bf804d11d6) (w 0x89410c8231045e 0x13840664029805a 0x364415b8673016a 0x4ac0b7837f0782)) (q (w 0xd3a026cd1f0132 0x25aa02ec4571b1e 0x26c402e871304a6 0xe0c4ea815f0002) (w 0x24c41bf804d078a 0x26fc68f812b08ae 0x28741d0404d82e6 0x347c22b804d074a)))) (q (q (q (w 0x13647588a91212 0xa8438981f90f25 0xe9450e8ef3078a 0x101a02ec45706fe) (w 0x372429f87df0116 0x17602e84571072 0x37242e3840b0015 0x5bc0b4805d00f7)) (q (w 0x8641128029009a 0xb40bf822f0462 0x2f3a02ec457041a 0xe0c519831501e2) (w 0x170c48280bf1222 0x241c47c813706fe 0x130c03d408b921a 0x5d4481812b062a))) (q (q (w 0x290c47c808b02da 0x894014804d00ba 0xb411782310432 0x236c27d405d841a) (w 0x3d640e78a0280f7 0x106426c85bf0b66 0x81a045c2f503c2 0x1aea058c2f91796)) (q (w 0x22c078863f179e 0x115c47780b100f6 0x5bc0b4801711d2 0x17412688d702e6) (w 0x8940148137009a 0xb411782310432 0xb67828029841a 0x22e46a182f5159d))))) (q (q (q (q (w 0x22ec129803103ce 0xf3c22180210b56 0x136072861b06fe 0x5e402c805b1349) (w 0x8343528d51009a 0x1172026c02d0052 0x198c12e8f270d7a 0xe941bf8bdf19fa)) (q (w 0x136014804d0552 0x130c12989ff0739 0x1cd202dc3bf08aa 0x193402ec2530d66) (w 0x38407388d900b6 0x8341bf804d0026 0x22d2026c02901ca 0x22ca02dc2250426))) (q (q (w 0x30a03dc05b06a6 0x84c10e84d90b22 0x1ec01488f7041a 0x1dca045c02d009a) (w 0x2fc44a89050b22 0x244448389030452 0x22c03d820d116e 0x1ec1e783bd02b2)) (q (w 0x23dc1bf83a7009a 0x1cda026c02d0052 0x19846d186b10e32 0x17602e809903ce) (w 0x864469873b1e11 0x16c2f2802911ee 0x16e016804d02ce 0x4ac18a84c300b9)))) (q (q (q (w 0x22d447c89031486 0x5b40ba807b00b6 0x834016804d02ce 0x864464402d8052) (w 0x5cc026cab71212 0x1c344ea405b82ce 0x16c47b823100bb 0x60a02dc029005a)) (q (w 0x7a402d88d30e7e 0xa447b83a7009a 0x113c6d1405b805a 0x22e401881e7196a) (w 0x16ac46c82531176 0xf3c22181590042 0x8341bf805b0836 0xc601480e50c36))) (q (q (w 0x16e116822111ad 0x16c0c1821311d5 0xb41d3817f0836 0x3d34464405b8062) (w 0xc402d808b8f9e 0x3c1403d402d805a 0x108431a40318052 0x286c2e3836b0b02)) (q (w 0x1a9447c88f7098a 0x170c482405b9aa2 0x244402d8907017e 0xb4447b82191486) (w 0x16e014802d1e0a 0x16c47b899f11a5 0x203a02dc0310052 0x224404e839f12d6))))))) (q (q (q (q (q (q (w 0x74c464889d0466 0x94c0268713041a 0x20b4095896a80f7 0x8c4454809d073e) (w 0x1c4c129807b045e 0x2ee41848cbd04b2 0xc402d804d08ae 0xa4016820d06fe)) (q (w 0xf3c01084948063 0x5c109890280b7 0x16c24a8125022e 0xc420d83cf077a) (w 0xa61bf8029005a 0x229c45780bf1149 0x22a2018c229005b 0x232202dc8910462))) (q (q (w 0x234a03dc22f0466 0x234a04cc9110432 0x2432058c8f3044a 0xc32780fb01ca) (w 0x241c5d289088167 0x35bc00181e50aba 0x241205cc3831cae 0x2422061cf5b0b82)) (q (w 0x172406140cf8e7e 0x2e4488817f019e 0x1bac0ee890c8187 0x30c6c140cf91f2) (w 0x33c01480030166 0x2ce48980b91222 0x7e42fd838901b5 0xb4421783ef1146)))) (q (q (q (w 0x240c0b6854b086e 0x2cc1d28a611426 0x244c47c81e5120e 0x16f401140b386fe) (w 0x173c34d40238ba2 0x30e3348a4e8173 0x12742a184e31031 0x33e47b8def093e)) (q (w 0x11e2069c73b1009 0x37bc070c9a910ae 0x33c4d089a881cf 0x33e073849f08f2) (w 0x34a073c8571351 0x33a45ba89a903ca 0x126a069c0cf100e 0x2fc4a1866715f2))) (q (q (w 0x33c40380d30fe6 0x33e069849f08f2 0x33c069c73d1059 0x127c23c893d01f7) (w 0x141423c4113900e 0x165c1c18986823f 0x27c43fd891f107e 0x120447b880d15fe)) (q (w 0x44c24f87e508f2 0x1ce44d44123823e 0x20b40f288050246 0x2012091c113019e) (w 0x33c41681e50e72 0x1cc41c415f8226 0x32bc03082dd06da 0xc336811f04b2))))) (q (q (q (q (w 0x11e40af89430246 0x202c0a48c8882cb 0xc08f81131cae 0x250c47b880d0246) (w 0x8c40b2847902be 0x33e08f80cf105a 0x2012089c7391059 0x33c3338e0501f6)) (q (w 0x33e070847f195e 0x15cc070c1e5100d 0x47e2e4801681f7 0x1f242ae882d01da) (w 0x14140678a2b0fca 0xc07d87f30662 0x135c40240ed900a 0x17441e840fb8a0a))) (q (q (w 0x1bec66084ef19ea 0x3ec4a1866d01d2 0xbec12d82f308fe 0x201454d80ed100a) (w 0x35140c9857c81db 0x161c4168b930cbe 0x11f423d80cf0b82 0x2014070880501da)) (q (w 0x3ee0f2880481c3 0x48e2b185cf0265 0x19b4091855d0005 0x197c57985850cce) (w 0x3b423e80e1101e 0x201406785c1105a 0x1f92070c0fb100e 0x196432980030186)))) (q (q (q (w 0x47a07dc0cf08fe 0x203c0848e37044a 0x4dc406858b0dd6 0x1c442c08dd318c2) (w 0x13b45f1847d08f6 0x1fcc07684e709ca 0x1cfc41680fb01c2 0x1bcc44340fb900a)) (q (w 0xa543f283731b3a 0xc47183490afa 0x33c23f8c6b0b1a 0x21a44e2847d08f6) (w 0x13b40708be301f6 0x3b427384e5100a 0x121c49483e8823f 0x4dc2c041238462))) (q (q (w 0xc53a882d0246 0x21a423e847b0f92 0x20142768be301f6 0x1fcc07684e709ca) (w 0x47e08f880f01c2 0x1f92061c0c311c5 0x3ec43480c3023e 0x201427680cf08fe)) (q (w 0x30e07684e709ca 0x3ee5d2855d1059 0xc2ae8ccd1059 0x11ec2ba880f0a2a) (w 0x20142768be308fa 0xcc407684e709ca 0x47e06180e10fe6 0x204a0afc6f5141d)))))) (q (q (q (q (q (w 0x79404b4165802a 0x3b600980ec82f3 0x17b202dc07b00b5 0x152c305407b91ee) (w 0x5f61e7817c8307 0xcc20c9c67110a1 0x2e5c52c41958f0e 0x6fe46e88c08377)) (q (w 0x17da0e3c6f30e1d 0x8dc22c41cf8c8e 0xe9c55385e283bb 0x113445c41e186fe) (w 0xa0f3c6e10852 0x856382820787c2 0xa110c66d0005 0x9dc001423386d2))) (q (q (w 0x7e60fc80028483 0xa126c66b0005 0x198c00142598cd2 0x9761eb800284b7) (w 0xa13bc36d0005 0xb3c00142ad86c6 0x2160428002859f 0xa041c0830005)) (q (w 0x9ec00140818102 0xb461ea800284f7 0xa171c3a50005 0xa8400142d585aa) (w 0xa8e15180028543 0xa152c2a50005 0x9e400142a98552 0x9fe13f800284f3)))) (q (q (q (w 0xa165c2cb0005 0xe8c00142a7854e 0x6f60de800285e7 0xa16dc2db0005) (w 0xb8400142d985b2 0xe16e800285c3 0xaca15ac2bb0569 0xaec15b42b38576)) (q (w 0xa2615d8288856f 0xa2a143c2bb050d 0xaec2b4428b8576 0xaee15d83dc85bb) (w 0x139c276853317c5 0x30c07080ed09ca 0x1cfc4e940e1900a 0x139427384ed01c2))) (q (q (w 0x38608f89a901da 0x3b4a08fc9191015 0xeb41d7814b06f2 0x1444481414b888a) (w 0xb0403780690296 0x11c43ee8295057e 0x1f6430b825f01da 0x96437c88790f5a)) (q (w 0x26a406c880d0dd6 0x1a2c30886450cce 0x30c402847f019e 0x30c23f811f01c2) (w 0x30e40280ed08fa 0x3864e980d98e7a 0x26a408fc73b0185 0xbe613e86148297))))) (q (q (q (q (w 0x139c2768def01c1 0xa1a070c9a909ca 0xa1e30886150642 0x38217dc58d0429) (w 0x2a645a640e1823e 0x3dfa184c5f517f6 0xd0c159430b84ca 0xdfc1e788fa8567)) (q (w 0xbe612c82f8862b 0xd0610382211bad 0x47c4d480c301a6 0x199c143827481a7) (w 0x1fcc4fb87e51ade 0x33c2c68593100e 0x26a447b880d08fe 0x1a221a3c0d3023e))) (q (q (w 0x283454b832d087e 0x2a945df87c50d0a 0x202c14384170fca 0x33c06183d904ea) (w 0x26a447b880d08fe 0x26a438280d3023e 0x1e02196c347023e 0xd3e08f89a9068e)) (q (w 0x25a449f89f70fe5 0x30c20b88f7101a 0x199c3f280d3069e 0xd4e08f89a9065a) (w 0xd4c18f801d0691 0x199c3f2834f082e 0x20340698347065a 0x47c4d488f70a0a)))) (q (q (q (w 0x20b2069c0c302fe 0x1f24407431f9722 0x199c143432d81a6 0x1f9407080e7050f) (w 0x39e23f80cf065a 0x38412bc2570c29 0x39c23f80cf04b2 0xd1e32987e4865b)) (q (w 0x2034154825b1995 0x1be426486eb1016 0x39c196834708fe 0x34c407810906fa) (w 0xc7a196c32d0fca 0x39c18fc22101b2 0x2bca073c32d1352 0xcb607387f30442))) (q (q (w 0x1f9413380771a7d 0x170c416832d050e 0x30c67b80f10266 0x34c407847f019e) (w 0x39e0a580e70fe6 0x1f94133807716ad 0x26a437e86670442 0x203c06180170e76)) (q (w 0x52a00bc5c301a6 0x20b200bc0170b1e 0x5e00b80d981b2 0x23dc40684a71695) (w 0x1fcc20b80e7100e 0x30c069880f002e 0x20545ea8f108267 0x17d42438ecf094e))))))))) (q (q (q (q (q (q (q (q (w 0x35bc3f28649176a 0x2034099880b04ba 0x1fcc084847111ee 0x203c0738807002e) (w 0x2fc089413381a6 0x1fcc07388070186 0x1f243f240c3802e 0x30c4d48133050e)) (q (w 0x11fc06780170fe6 0x263a00bc0d3101e 0x1f942438a3917ce 0x202c1bf83831ade) (w 0x203c378801713e2 0x23dc40684a701a6 0x202c0a48a388187 0x88417c86550fca))) (q (q (w 0x203c23f80cf0186 0x23dc406801701a6 0x27c400b851c8187 0x23dc40680d3101e) (w 0xe0c5d180d881cf 0x39c40580c30fe6 0x201a061c9a9002e 0x3664d480c3063e)) (q (w 0x33c070866704ad 0x30c40389a908fe 0x203c1c180fa819f 0x201c00b89a901a6) (w 0x38606780d90186 0x18a413881fd02ed 0x2e442c485430af6 0x364070855d105a)))) (q (q (q (w 0x201c069880f019e 0x39e00b89a90186 0x8341178e4f1071 0x3642ae882d0b12) (w 0x201c069880f019e 0x3ee00b89a90186 0x12842c481370afd 0x39c3f98487131e)) (q (w 0x201c2ae882d0de6 0x33c3f280170186 0x2034070880b052a 0x34c40789a911ee) (w 0x1dc07d832901b2 0x192c070880b052a 0x203406c80cf0fca 0x34c40789a911ee))) (q (q (w 0xa067c11f0187 0xa06cc2a904b6 0x1312070c23304f2 0x9dc1c640e7928e) (w 0x1b84095897081f7 0x7fc0c580a28227 0x28e09581fd19f2 0x47e4798f2117ad)) (q (w 0x6c1af8c4f0f7d 0x1a240c780c51a62 0x1f4c3bc830f06e6 0x262421e82ff13ce) (w 0x31346f98dd30e8a 0x269c2888711190a 0x6e48881031286 0x3164f588f713c5))))) (q (q (q (q (w 0x4ce11982ad01b5 0x1e9403480490581 0x105c0e140498ff6 0xb544bb80ce8297) (w 0x7fe168808300fa 0x3df212bc4871a99 0x2c061427182fe 0x2f6c27480150022)) (q (w 0xa1e2c486f703c6 0xb5634684930c31 0xc7e45782770d99 0x3a140d78163019d) (w 0xca603e80ce82c7 0xcb62d985bf11a1 0x55e0ae8157019d 0xc4217dc24d05f5))) (q (q (w 0xd1e310861f0c46 0x1c02096c12d1c01 0x17f467580071b72 0xd3e6e389cc8693) (w 0x150c03d85210692 0x4d42af43499bfe 0x31844bf8497139a 0x2e4c1a4816b02e6)) (q (w 0x273c4988c87025a 0xb2409b854311ee 0x1c0518dc8825b 0xb2449885fd19d6) (w 0x4b42e689d3025e 0xd3c47b808d0a86 0x1d02051c9d5074e 0x25fa09ac16d195e)))) (q (q (q (w 0x15e425a81350146 0x4bc2e68b9313a6 0x150c47b808d025a 0x2752051c9d50592) (w 0x121c33f412d8cce 0x1b6464f8736826b 0x2a5c3688c150d3e 0xd2614a86f3141a)) (q (w 0x2e4a1a9c2210429 0x21843444363892e 0xda624b842686cf 0x18120b1ce9502c5) (w 0xe7210fc267043e 0x6c21b6c12504f6 0x3dec16f43798106 0x93437f437d8e56))) (q (q (w 0x65610981948713 0xf2c1e482fd05c1 0xf2c15080da85fb 0xe162f184c3070a) (w 0x8841c6c2330e55 0xe1c15380c2873f 0x168a061ca4b1492 0x27dc4d843a1840e)) (q (w 0xe8457a897f127e 0x26c21d1c8f7139e 0x273c1d189f7081e 0x10ea1d1c3a111ee) (w 0xe8c4e686f7025a 0x184c3408722825b 0xd9c44186d50be6 0x253c266825f0fa6)))))) (q (q (q (q (q (w 0xa540a5838f158a 0xe3e198841706e6 0x34c457685190da1 0x1f145068a09152e) (w 0x199c1c743a586e6 0x53442c874f074a 0x19d46a582931562 0x19444e8899506e6)) (q (w 0xa4e47b89cf094e 0x26c414982751add 0xe8c4e683a1025a 0xa5c6c2814e825b) (w 0x53e25386510de2 0x27340968dbf12fd 0x9f4394412d8746 0xe3e13f82de8527))) (q (q (w 0xb86154825b05c1 0xd5c64e84cd1d95 0x1594096805c8743 0x4b617e82de80bb) (w 0xbf61e2897905b5 0xb1c39d8c8113ad 0xe8e28d8b8e858f 0x33d421784ff0155)) (q (w 0x17ea055c7110d22 0x2caa1d2c3f90ae2 0x33042e889d31e3e 0x1e7a1d7c9d711d6) (w 0x3bb41d743bd9982 0x1be443783bd1362 0x275c64089cf0dd6 0x264c1d286e8875f)))) (q (q (q (w 0x152462684f10e4e 0xebc28880ab13a6 0x14243888cc11902 0x24c4163873b13ae) (w 0xe963568b2a858f 0x3b6004800f01d9 0x59c1d7c4bf1781 0x36c0fc872a877b)) (q (w 0x1b2a151c2a300a2 0x15ea1e0c6ab0e96 0x3d9a0fdc58703f6 0xb1a1e8c25b054a) (w 0x5406742c78e7e 0x16d4005c00b0022 0xf5666085c5002b 0x5f44b143d7858e))) (q (q (w 0x1b143e386ca82fb 0xf4415686410be6 0xa9612d82a50d52 0x1b0c36484030265) (w 0xf861d1857887bb 0x96434782330d99 0x1cc117882a87ff 0x14fc64188b10a92)) (q (w 0x101e29a85290a76 0x320a20cceed11e9 0x106412185c717b6 0x11449386f910de) (w 0x1bac60b82c70b16 0x10661eb873b13d2 0x1cec1eb891b0825 0x22c413b80028827))))) (q (q (q (q (w 0x21c410b828d00c2 0x34444c589131a76 0x96413e83ff098a 0x85e39d80ed07ae) (w 0x16bc255822b0741 0x1eb43ec829512be 0x1be44378a4d10f2 0x23d2115c0770dd6)) (q (w 0x3c4081838b04a6 0xdfc4ce82f105ae 0x8ac4c580e70052 0x26ac076821700ee) (w 0x1f641eb873b13de 0x1bac37c88790efe 0x85e77889e081cf 0x104c10b840701cd))) (q (q (w 0x106446a86f910de 0x21d44f48c170dd6 0x39e1eb82c70e76 0x1aba0f8c53503e1) (w 0x1cec2354217990e 0xe8a073c3d701ce 0x2e4c19f8497098e 0x644115caf708b6)) (q (w 0x7f42a1845f03f6 0x7ee290872f0e32 0x1e0c30687250715 0xd945dd86cb0746) (w 0x1bac0fd824911aa 0x321c4f48c1711ea 0x215c106851b026e 0x2f6c5f98dc903fa)))) (q (q (q (w 0x1cbc38c86e10b86 0x150c10b83bb0a42 0xf5c16380e70b06 0x64411580ce83f7) (w 0x150c643839508be 0x2f6c5f98dc903fa 0x148439787190b06 0x1cec0fd422b8776)) (q (w 0xd444fe84c483f7 0x244c34b846f1316 0x1aac1148a9d087a 0x320c50c85351b92) (w 0x16cc2df85c30fc2 0x16442f28e531162 0x1fc40bf8505058e 0x11418986f910f2))) (q (q (w 0xf5c0fd84d50e76 0x15bc1fb42d781ce 0x19dc70f8375036e 0x244c1ad87a10f6e) (w 0x2a74201846f10be 0x14d42758229039e 0x1f846418a190a1a 0x10f42d985bf0b86)) (q (w 0x179472987351162 0x39c16385910dee 0x21e43f884a713de 0x2fec19a85f51412) (w 0xb5c4f085a70d3e 0x305c37c886d152e 0x7ec18984d5008a 0x73e1eb873b13d2))))))) (q (q (q (q (q (q (w 0x14a429f804309a5 0x13cc5ca8a188087 0x1dc0328aff0b86 0x262c262804307fe) (w 0x21dc56f877f1002 0x154416386f910f2 0x129c07684d501ce 0x1cec4f481fb0626)) (q (w 0x1be2021c5fd07ae 0x7ec18984d515be 0x1961eb873b13d2 0x326c61b8dc914bd) (w 0x244a073c12108ae 0x169c63a869f1e06 0x21b43bf8a9717aa 0x278437c85f510f2))) (q (q (w 0x7ec26a83130086 0x1944c589e91356 0x305c2ec873b07ae 0xc4c0e783d70e76) (w 0x1d743e2404383f6 0x108c1ba8d39036e 0x216c48a839880cb 0x99c42788490eb6)) (q (w 0xbac44c8c82839f 0xbdc57d41fb8cb6 0x96c15281330c76 0xa9638c86dd0d4a) (w 0x7c447a85c71905 0x26f448d810f0b16 0xb5e4de8e0708d6 0x1dc2e3808911e9)))) (q (q (q (w 0x26b415282d70a0e 0x1a940fd8c3d13c2 0x3b44de846b1ba6 0x10c1638d510e76) (w 0x80422d42a587ae 0xaac2c083430786 0xa9464184b30c86 0x286c39a86dd0e32)) (q (w 0xb1c6a8846b1ba6 0x1cec1eb80430d4a 0x146c1a18f728403 0x3cbc15e81fb097a) (w 0x3b46a8865b186a 0x7ee35287351ba6 0x8046a885bf1905 0xf5c16380430e76))) (q (q (w 0xb5e2c1834c854b 0x180436c87e11d89 0x22c41b286c90d02 0x3b42f28267105e) (w 0x27846e987190d4a 0x21e43ad87ad0a6a 0x1bb437c886f107e 0xc4c0fd84eb04b6)) (q (w 0x10c10082a505ae 0xcfe39d83d7058e 0x1f6c53580f10851 0x244c78285e71316) (w 0x141c022807718ea 0x1be443c877f067e 0x96c16b83130dda 0x80407682a509d6))))) (q (q (q (q (w 0x1cec0fd8dd30dc2 0xf5c16386f70086 0xf5c16381fb135a 0x2262021c73b0086) (w 0x2bc419e40ed8cb6 0x21a0fdc6a51942 0x180c46a402b8056 0x27c44c54087937a)) (q (w 0x148410b420193d2 0x150c2c183bb0e6a 0xb1e0a0890c854b 0x1aac36589fd0805) (w 0xa8c16d43138a6a 0x37e1f680de8547 0x1b2219fc5350015 0x2a1a1c53b0d2a))) (q (q (w 0xd365ed85b30b7e 0x1a3c11a435b8b06 0x1a6413c861286eb 0x1f40418016872b) (w 0xfba1ebc387002f 0x45c24a43ed83f2 0x5d4186411782b2 0xfb21fbc2e3054e)) (q (w 0x26fa1f2c2e307ca 0x7e445d43ed80ba 0x1b7c18c8844880f 0x344218cc7330e6a) (w 0x33a209c2591246 0xab4151872b0106 0x96401088bb07a6 0xa8e13e82f30f76)))) (q (q (q (w 0x2a156c3df064d 0x78c00544198b8e 0x162c49381f10486 0x3724205800a83c7) (w 0x2de05b800a8817 0x13f400585350b61 0x1b2220dc25904fa 0x3c06744218d56)) (q (w 0x1c4a004c0130012 0xeaa007c2f3080e 0x1872009c43d194a 0x16f400543ab8d1e) (w 0xe32203ccc10ba2 0x5f4716438d83f2 0x90c3e5417d8012 0xf0c4bc82d8884f))) (q (q (w 0x10de1f688c8886b 0x162c0b382d11d3d 0x5c09982e08877 0x36541e28159089e) (w 0x96c1548a1705a2 0x14ec00542e18d4a 0x374c36e81fb1842 0x2cac00544439aa2)) (q (w 0xb12224ccc10156 0xf4401b80db0702 0x242fc843304fa 0xaf420d82cf04b6) (w 0x4cc17b42cf9aa2 0x1a945c5829f1a12 0xd2214fcd5104b6 0x15ec2bf86df0942)))))) (q (q (q (q (q (w 0xada1a4cb6f026e 0x62c4b94345868a 0x11361c08b108897 0xd120e2c1c503b9) (w 0x32a44c541dd80aa 0x1a60348c08868b 0xace15e8c350565 0x377c22486ad085d)) (q (w 0x11262db8418857b 0x16dc2e383130015 0x3b4005445386d6 0x72a076c6a51aa2) (w 0x16e400541cb82e2 0x116e2e58cc108b3 0x16675a80590b01 0xe8c12c8af7098d))) (q (q (w 0x1cbc38c81330782 0x85c15286ab03fa 0x160c5f9845b0a86 0xf06004835b0776) (w 0x1176004825b0885 0xee404d808101a1 0x117c09983ff0492 0xf0422784c308ae)) (q (w 0x15c152835b17e6 0x170c1dd8c87192a 0x242c1854308ba 0xa9638b87b08103) (w 0x3aa069c12701a5 0x3ae2a185870252 0x352093c2591aa9 0x2de11b809f016e)))) (q (q (q (w 0x27c05b85390015 0x134a05bc277013f 0x2a034c4cb00d2 0x8dc05b40d58ba2) (w 0x63c44f8061016f 0x964787433b8676 0xe644ef848104be 0x29cc0848ecf188e)) (q (w 0xf0612e86fe8773 0x168a227c25d0711 0xf9c30c445f84ba 0xf9e119868f04f2) (w 0x322c36f80590cc9 0x115c0b98dc90e66 0x16346e3417391ee 0x93612686fc88e3))) (q (q (w 0x25ea23ac6f308e9 0x11e641a89b3090a 0x2f4a23dc9dd031d 0x56a23ec59700ee) (w 0x504508447f8106 0x49e09389de890b 0x1226244806d1889 0x124e2e685bb0015)) (q (w 0x32606481f50bd1 0x27ca0facc671221 0x76224ac73d126e 0x5043e687570036) (w 0x1cf4138833913e6 0x105411884951376 0x6e46988f30202 0x92c434850b01f5))))) (q (q (q (q (w 0x1846428cc11142 0xfa40c788af026e 0x1d144f9877910ba 0x12544dd859f0e7a) (w 0x23cc080801b1312 0x6e4ea88d30462 0x1cf44f98cc1198d 0x6c138c9d501f7)) (q (w 0x9940dc87628037 0x1e145a981d503b2 0x63c3bc8a73083e 0x1de465843e98202) (w 0x125e4dd841f8e8a 0x6c39e89f3126e 0x23cc08089d5044e 0x70a00dc27111a6))) (q (q (w 0x6162118101030a 0x35a437381dd0799 0x2406d41c380ae 0x75e00481d681b7) (w 0x130a0eec00904a5 0x2421742538012 0xf3600484fa84e3 0x10c2217c0091855)) (q (w 0x2428844318012 0x127600485768933 0x27b224fc0090c0d 0x2468b44ab8012) (w 0x12f60048752896b 0x205a261c0090f05 0x2438944c98012 0x134e00488ba8997)))) (q (q (q (w 0x23720dfc009037d 0x2420044d58012 0x135e0048b128803 0x25e2270c00919f1) (w 0x2426244e58012 0xcf6004833c898b 0x34421b2c00906c9 0x244b644e78012)) (q (w 0x79e00481e689db 0x179a277c0091705 0x2415144f18012 0xb8600482e08547) (w 0x3a055c0090155 0x2421a400f8012 0x4ce0048132886b 0x7ea209c0090825))) (q (q (w 0x241ee41fb8012 0x110e004844287bb 0xe1217ec00905f9 0x2414f43858012) (w 0x71600481c4853f 0xb0a004c0090579 0x25d418f42bd9d4e 0xee474d87790a6a)) (q (w 0x6c34585c11376 0x6a18fc25911a6 0x11d448843b98102 0x131427389e71312) (w 0xee44dd83e708ba 0x234c12c831f07be 0xc7e47984150036 0x279c04a86491945)))))))) (q (q (q (q (q (q (w 0x97c6e780d90ece 0x76413b898906ee 0x1cc19c8e6f0732 0x21040308aef00da) (w 0x206c621875b0f16 0x269c6bd8487103e 0x36620a88d30202 0x277c06c83b91375)) (q (w 0x36647980b1063e 0x1b6a18fc5c30035 0x14fc13b86cb0d56 0x1d143bc8975115e) (w 0x96418f89bb0212 0xee606c88d30036 0x1082279c5c90035 0x19246a686db0d02))) (q (q (w 0x22bc4f3853f04ee 0x3b3c3bc897508ba 0xc7c4dd8109090e 0x277c27989f3082e) (w 0x234c00d80d90772 0xee62e0801a81b3 0x94c124836b0625 0x102c16b898908ae)) (q (w 0x4dc2df8aa1030a 0xee44f98bf306b6 0x23cc0588101092e 0x234c06c80770036) (w 0x2c1758452830b 0x16dc78383cd115e 0x277c04c822f0b8e 0x26ec08487c9092e)))) (q (q (q (w 0x6c06c8185063e 0x70c104401b91a6 0x61608c801681b3 0x228411e8daf01b1) (w 0x15c2c58e3f02ce 0x25bc49940d99c5a 0x105424a89bb0387 0x121c093431f91e6)) (q (w 0x14ec187855906a2 0x22bc2eb843d0452 0xf5456889270632 0x43c19c87cd151a) (w 0x162c47980811376 0x20600d831f13aa 0x150c1ea822b042d 0x6c18f89d50b16))) (q (q (w 0x1f145068348824f 0x194409389bb0672 0xc7c4ea858b0102 0x279c479801b0de6) (w 0x49e24a89d48103 0x1cac27f80850a81 0x8cc12c83ff04f2 0xc7e29589388457)) (q (w 0x328c0dc84f918fa 0x1ffc42081d503b2 0x192440f881b0f16 0x8ac4ef8bb5090e) (w 0x1c746608c851222 0xe1417f89d5134e 0x10542d6816705a2 0x26ec087822d13ce))))) (q (q (q (q (w 0x2044c489d5024e 0x21a20dcc01b11e6 0x35c02b84ff1782 0x32423740cd819a) (w 0x3261ae853100ea 0x3360d181a50199 0x140c30b86e31aad 0x1a2c660808d0016)) (q (w 0x2f0c24d8ba68347 0x21a41de8bc1000a 0x16415b41a582ce 0x185c37286e30792) (w 0x68c06681a50a06 0xc8c18e80c9115e 0x24443d784c5062e 0x3304642868b1bbe))) (q (q (w 0x2044c48167045a 0x87c4ef88330036 0x1d143b587e913ce 0x43c20a89d50372) (w 0x16b447981271376 0x49e1ea80cd93aa 0x68e00d816717e5 0x38b421d81f11d69)) (q (w 0x2044c481270346 0x49e00d80cd0b16 0x27542d68c810199 0x33422e8126819b) (w 0x59c5f980cc824f 0xf5406641a38036 0x140c7648ab4834b 0x175c21e89110422)))) (q (q (q (w 0x1a3c18c80d9115e 0x15ec2628ad10dc6 0x43c10f89df034a 0x59c45081a31376) (w 0x279c04086511312 0x3342c588f3082a 0x2622040c1270036 0x1d41ae89df1d2e)) (q (w 0x22bc322865b132e 0x1a9456884431436 0x105406681270102 0xd7a040c8f30036) (w 0x1ecc3de8749011e 0xa6c237830505de 0x7b422281b7036a 0xdcc69886f3082a))) (q (q (w 0x275407d8080811f 0x90c2c58f6a819b 0x6e00d8081019a 0x2064ea8c810b59) (w 0x3364d8888d1769 0x36640f875b0671 0x3ee0848225015d 0x2732093cc7912f5)) (q (w 0x18620b3c98118a6 0x1a3c13c840907e2 0x26d20d1c10907ce 0x2dea0d2c9d90f92) (w 0xc0c3bd8ea70f52 0x32ec0c786090916 0x1dc133847d16a6 0x27343e489b08373)))))) (q (q (q (q (q (w 0x8463e4898083db 0x87e66085cb0015 0x25ea10dc21b0371 0x86c48242118422) (w 0x86e328898d1366 0x31246e483bf0591 0x8b63bc833a8457 0x25fa14dc50f1315)) (q (w 0x85a164c2dd1746 0x312411082dd0456 0x23dc2a1858515e6 0x29e427382c68457) (w 0x260c4da88ef0346 0x2f0400284be858f 0x28442e9849b026e 0x9e421e84fd0c32))) (q (q (w 0x33042738c4d0466 0x111424242ef8d16 0x25ec37982ef120a 0x1b8c02c869c85df) (w 0x139c626839501c2 0x2bdc13540599982 0x63c0308059189a 0xb1c17787450ef2)) (q (w 0x13b435681d713f2 0x179447b891d0d16 0x974110822b0462 0x1cf44f440599ade) (w 0x9ae0d18aae83af 0x2abc39e84751225 0xa6c0eb826b09ce 0x23dc6b7825d00b2)))) (q (q (q (w 0x166110822b0bca 0x243419c84ef11dd 0x310440f81410eb6 0x26d40848487176a) (w 0x9ae11889d91306 0x9b4006816b075d 0x1b3427f85d301d2 0x13bc17a82330d26)) (q (w 0x29e2006ccc109ce 0x241405c88e70282 0x1d6c418416b92f6 0x4ee40f813b0fb2) (w 0x71c5da83370246 0xdcc23a890b121e 0x762091c1090462 0x4e43c58767012a))) (q (q (w 0x369c40f807303a2 0x2ed407d84891292 0x8c4708b150a26 0x424091898111fe) (w 0x38c135800d02d6 0x17942d18cc104ba 0x23dc2fd82210462 0xcdc09d8c408047)) (q (w 0x27844f78c3d176a 0xdcc0e381090e7a 0x38c14d8aaf0462 0xe7c1c240958bca) (w 0x310412f8061026e 0x278461e8d8b1886 0x97455781090e7a 0x16401181d7012a))))) (q (q (q (w 0x8e115823111ee 0x3b6418f852d07d1 0x20dc30c80c90902 0x97c3b687ff0fde) (w 0x2d4c3bd877d0efe 0x239c03b8651031e 0x8c44da898d120a 0x101c20489f9083e)) (q (w 0x8c447b891d0d16 0x1040b986670456 0x8c6b782dd074e 0x42405740598aca) (w 0x8c402c8077155e 0x11e202cc0230456 0x1dc07d40959a3a 0x4ee27781398bb6))) (q (q (w 0x25409d81230421 0x8ac47b80e304d6 0x25600d80590046 0x27e409c821b1369) (w 0xe9c0b984070082 0x8ac47b8565012a 0x10600d80590046 0x164020873d010d)) (w 0x8e00d822b0046 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,8560081975006121230376),(3,819742003801809029),(4,16980418612),(5,14631420108),(6,344404307601381313030669455751935882076200),(7,6420183096313606733864),(8,119860593524871),(9,124825428261896388948254775),(10,139103322095820),(11,689131016530862120),(13,136353871233077),(14,3800484175735572308009),(16,86321931657268),(17,7932784564815675170841),(19,7895661374394757095449),(20,12281348129),(21,684629066641383558),(22,9150598488138068394000),(24,74961702814827056283787293),(25,14228693133),(26,846777896961876020),(27,8560320698774942154901),(28,16979255381),(31,71939683422703414664134708),(33,121),(34,138548733771828),(35,3726625131399791976468),(36,15348159481073740578823),(37,128450951049373550557331463),(38,123155906756641),(41,69520577224711166858862737),(43,15436669071),(45,123155504037921),(46,123155570753623),(47,59847953106111429574983815),(50,309521884346505321572083163165),(52,54500498020118270004728277602044026898),(53,18135842833758628912242693),(60,6510272597),(61,136903627808974),(62,84121834545192),(64,136354945826936),(65,84121834528808),(66,84122371432488),(68,382843353668198408),(69,123155772538913),(70,126458535805143),(71,29233489506420669334359497256067024318846178910221),(72,8458074321168365905515481684746257),(73,15385147562957692182545),(75,139104932773974),(76,1116979579208007713),(79,65892951143574597874622600),(81,554662427527168857867843207264),(82,1022575346974888866813080494109),(84,389300641935207681905832873525591345864708),(85,16980222004),(87,382823562190422024),(88,1116978479696379937),(89,6752219967892031258649),(91,8043496574799511093288),(92,139102046625876),(95,123703179010133),(96,138555177050236),(97,55617339926758732715720744),(98,8053940326),(99,1603406818850963541),(100,7140200544321065304988971203551249),(101,9335124472370241437749),(102,102766959763435192394186805),(103,9798992004),(105,959350843269857414),(106,139102852333725),(108,1535774205868941341),(109,12483674284),(110,12013690932),(111,562197983985518682105849910628963032752153),(112,8560320669634796781608),(113,1491011),(114,127008962437172),(115,8707894644215846830239),(116,1139534965237276850),(117,968391031631585332),(118,127008962781390),(121,14942159953224739758086),(125,382835107330990088),(127,3726625126451519848456),(137,1130498624762978356),(138,12101532540046865457160),(139,828762947018973236),(141,86321663205428),(142,117107988783156),(143,47192624274229454968162743225090834463),(144,14698340511),(146,84122639835188),(147,1121512865716142134),(148,117108257234996),(149,86321663090740),(150,70124486763717618589302824),(151,117108525670452),(152,117107988668468),(153,12483698728),(154,4612140928722553610269),(162,14351864157159685283844),(163,3800421122591674408991),(165,1387177408398270484),(167,3800470679779157467143),(170,3837107434709196111889),(171,87421443301508),(173,9150553418602596302968),(175,14362271799),(177,65289853400928323191906440),(178,119860929085644),(179,75264044954666316916850742),(185,136903627563167),(188,16980582614),(190,1013428125940523060),(192,554002134774620245),(193,1035946125621125267),(194,7859002108066067292200),(195,1139538262832316561),(197,103915459944500),(201,4021840609816753848364),(202,3800421139084550070301),(203,262463237633895815541051154436),(207,1860034479557894166),(209,4706086068664631638382724314890265),(210,69521647297957988753809433),(217,1040450275608510671),(220,17614380569795090994642071130776739860),(221,12544902946952722710580),(222,136901613223976),(223,1139547610291847220),(225,382838957366747165),(226,8080390062947131596852),(227,3800277004653611393031),(229,968389382498410631),(230,102265185861787),(231,7281919902190968961895671808827433),(232,1603340847884836949),(235,138553900974177),(238,103915527053364),(240,828762948294066228),(241,76170813151423672286945433),(242,2072663),(243,1130504673217904692),(246,68917036814194785955160089),(248,9298172441827256950937),(250,614066016483024808099702841364),(251,138551150108828),(252,95118829191208),(253,138004280434896),(255,8597006981203166830632),(256,76170812957718852141391897),(259,136901614051368),(263,13208332683068834242601),(264,68916593957205938360623129),(266,1121523865060843560),(267,1035946675981140174),(271,16980328661),(272,16712015912),(277,1121514519010672693),(278,69124277796767456348879344725391515668),(281,11879686184),(282,129757876101284),(288,95118829854760),(294,136904567357480),(295,548888),(296,8052809885368284702762095335383058),(297,12819292332),(298,1121500773101920308),(299,37782916828106975261196308),(300,15638241320),(301,15638257704),(302,136901614297128),(311,10773132750418941878276),(312,139100905914420),(313,10773348927599370608644),(314,136901614051380),(315,11879456808),(316,125905692565544),(317,90718635196456),(318,125905154768936),(319,125905155432488),(320,846777896962129972),(321,125905692565556),(322,125905155432500),(323,136904298913952),(324,1026915284114505769),(325,1026911433608568873),(329,8449437548705657290792),(334,262460819745340580137078677510),(335,15503450152),(336,100617059360808),(337,1031410636598706216),(338,75868507869010223863283860),(339,100616522227752),(340,127005875298344),(341,1071980420265459854),(342,623993112917222048522187145269),(343,123159664631894),(344,1040455772629557383),(345,1040457420823248937),(346,1035927981531652137),(347,1035923583015108649),(348,1035927981531652230),(349,1116994424627699753),(350,3300654586388159899672982579552849538878341124),(354,828760198978109492),(356,616558521579313298657136517161),(357,91820295004200),(358,37780887443024900887027720),(359,8523427210077766320168),(360,101717107744808),(361,1121520016569065524),(362,1044961021927202980),(363,1040455223410860239),(364,6789194543930004275240),(365,8560118009300832780328),(366,833265996822650921),(367,8560118003803140194344),(368,1040432129504616488),(369,101717106917416),(371,1261055727171264537),(372,689132665597231156),(373,127008962699471),(374,6004316231099598000573751083728900),(377,101715093651496),(379,8781695134059420057773),(380,1031448572635545640),(381,1121522215726293032),(382,574461306762619314506298589224),(387,13134550210374361554989),(388,31435871794170939534786596),(389,3991994021428548795075370103158827757202645029),(390,828762947891413044),(391,25691961310803129731907613),(392,7261573110636117258350912783269958),(393,74961887331804642649940009),(394,959370087005102132),(396,126458334470334),(397,1031448572636569773),(404,689131016531509288),(405,1949875),(406,1013427027972390936),(407,828757449729155124),(408,8322211925),(409,74961850249135622187843636),(414,9261337509272361509036),(415,123709689569484),(416,136904298405928),(417,1071980420131061933),(418,1135012117779759134),(419,886422498856947903665248460839),(421,846777896961998900),(422,123709555384480),(423,1121519467013898336),(425,136903694426152),(428,8412679184485817065497),(429,123709488275616),(432,35667259745789626152296489),(433,8449581681490282053765),(434,12483698833),(435,257522661627091298389806456873),(436,8449577176787116400692),(438,6936804518167793008680),(439,12101951378110745485337),(442,127008962355364),(444,65288783381669163501133864),(446,574473698252265853157117050920),(447,12282388532),(448,12550823988),(449,136901614297140),(450,828762948294066216),(452,136904567095336),(453,846774597487591476),(454,8560118007649551155240),(455,70126146975187851136770088),(461,9335174023512558182452),(462,846777896022474804),(464,1000349247847516409075345989670),(465,129756265242800),(466,1794223),(468,30528586948984429892411423),(469,70126147101309533907353732),(470,1396149973036613654),(473,1139536065151549495),(474,15975159623997469229073),(475,1044962122311278799),(477,123709488275654),(480,136904768413736),(483,9187505487084369928276),(486,11678351519),(487,101717107744820),(488,127008761045032),(489,842263300809064500),(490,2072801),(491,6752314559432829083688),(493,139100906020916),(494,74962182529262065777508538),(495,138551149953077),(496,8707836098522014933168),(497,139100905775156),(498,1139511322648936488),(499,8560320691076750221352),(501,3468379729264298418201),(502,123159664861280),(503,846777897297674292),(505,9298190405637694103591),(506,563009332753899549),(507,968374534258720808),(511,125908041441320),(512,68009715021525870290542728),(513,1117020816129425449),(514,3800421126440300650518),(515,2072733),(517,1671358),(519,136903493099572),(520,1711436585125765149),(521,1031432077478101032),(524,123709689544861),(525,8449622215533712015400),(527,382828510462550036),(530,1949923),(531,68010047175511386971242548),(532,828760199582089268),(533,74959046177398833338679416),(534,76169374120717993496444980),(535,1556652),(536,1139514621923090484),(537,127008962355252),(538,472950223541218124266982146088),(539,123159664394264),(548,15101182109),(549,8449410521610939695156),(550,1017933926738911284),(551,136904567087144),(552,232759023736076107085114449942),(553,74961887331785949676970025),(556,139102516789452),(557,2072789),(558,127008694263848),(559,16711606312),(560,8707709976289488240677),(561,1130504672009945140),(562,117658012811350),(564,123155503882264),(565,138552828133500),(566,32039855025580842439712786),(568,136904567349401),(570,3800412115392620912665),(573,30528513130470291399671816),(575,74961333605192469249458216),(582,1022420481855488052),(583,591788537418144567137638875270),(584,812186592599971418775486529540),(585,14295875741),(588,16979845172),(589,116561924366468),(590,103914520420404),(591,7859141735599918260276),(593,1022418281489924148),(597,1071984268622946449),(598,8486204891529061244949),(599,1031427681042202664),(600,2029313002488157380616),(602,1040450275608019076),(604,1139547610291863716),(605,126458200178887),(606,797224555756265524),(608,1026944424730042468),(609,959376132037197876),(610,1499308),(611,138554371768492),(612,76473819184913245789143092),(613,783720903834050612),(614,1819512527802261548),(617,6789185535630768283700),(618,139104932519988),(619,127557309030589),(620,9150598488138068492316),(621,855785096552194183),(622,31133566412661804285370376),(623,968361341596360756),(624,12819202207),(626,12819341489),(627,1409183),(628,136904298946775),(629,1135034664748851407),(630,1139541563448033469),(632,13892944031),(635,14362550358),(638,1044961021390094500),(640,16979959860),(643,138546787024920),(647,123157517148214),(651,1031424930250530868),(654,16710533160),(655,31133049971380634846961686),(659,31133566534276586880155679),(674,11474370266437979136041),(678,138555176222816),(679,1130522268021588116),(683,232759024658444847513057091609),(686,8412152194057900466201),(688,26296424243129542303227924),(693,1603336999258103813),(694,1026939476591665204),(696,139103590383803),(698,136903627317300),(720,16644751446),(721,16711614504),(722,25691887514817985297719318),(723,1612349146651205719),(724,136904567431321),(726,138555109081185),(746,16980295766),(749,68914527485019968474677273),(765,15436906723),(767,7221260807318735326679160785797124),(770,13134545706773861802025),(788,1121524415421145278),(790,7261637493188386027392726504620055),(791,8449568153646620778548),(792,3579051193654126551065),(793,10920927384338698674184),(795,18135916674775919785852948),(798,7637807817866398056593),(810,136904768413748),(814,8560329691126360490116),(818,1130507972356915350),(823,968375087236636724),(825,8449437545957482864692),(828,1135037413527748797),(829,103064763508823717417771046),(830,972894630654926900),(835,1639370194458083372),(836,11437445230550093045801),(848,9335083942723515293860),(849,201218077605934),(864,116561924366471),(871,136347764326487),(875,7859141735599247138868),(877,1117016416471720056),(887,7748326147773932134452),(897,62871780364728738858016904),(906,15237573619715274137655),(909,963870386418819095),(911,959370085729984564),(915,139100234694708),(917,8560118009300698333224),(918,1139547059529613432),(929,1751936540138848260),(930,27985092628),(931,32039744336095455958442015),(934,124824173590529663033212935),(935,1823994134176776196),(936,1842008532686258180),(939,3514653),(940,1751958533056086060),(941,3547445),(943,74961702823801818335027241),(944,126035017979635242799349786),(946,8376927352196233098610075601387524),(948,65289927187891973176582196),(951,15503843518),(952,14352044320389790793794),(954,3209981195945246973981),(958,3514649),(959,3547417),(960,136903694426164),(964,1071984268555976849),(965,3547421),(966,3514655),(967,3209972179399069605907),(970,3252517),(973,139103657705574),(979,3449129),(980,3481897),(982,3547433),(985,1783483730447679532),(987,1842030525603495980),(988,824256599485046807),(989,828752501658509364),(993,1126026365982359730),(999,85772108308513),(1000,11474343214599618478088),(1004,3547447),(1005,1116994424628510761),(1016,3547457),(1019,1126017567943016582),(1022,3449161),(1023,3481929),(1024,3514697),(1028,31435871731111196889497625),(1032,963857185367072791),(1038,3984965149813551570985),(1043,963856090553565245),(1047,1333122667058069521),(1049,194069506990109),(1050,116556286443604),(1055,3416421),(1056,3481957),(1057,3726625126451519864840),(1059,31133049971388881184170004),(1061,3481959),(1069,126034354072493372836585513),(1070,1261037034668236817),(1072,93997819861729392307134505),(1073,1860053724232958002),(1075,824250001542791220),(1076,1117012568181407864),(1077,267426484283635801780595662853),(1080,1261038134314082312),(1081,3210116305033109938201),(1085,9150409303414520447096),(1086,1396163716932059167),(1087,9187509996181689893016),(1089,3416445),(1093,18740379517028690206834696),(1094,8264825944947502260245),(1097,104465618534452),(1099,138552828133473),(1100,1071984270032773325),(1101,702645110458195989),(1104,120411020517526),(1118,1139547057448484916),(1121,26296350433634148407255060),(1135,136903694671924),(1138,118761685328007),(1147,2040039),(1149,7859159753297231028276),(1163,959370087072161844),(1166,1139547610292060348),(1168,1044961022799355956),(1169,1044961020786090036),(1170,1860043276791889942),(1171,1035951624051941529),(1173,31133566403654604560826376),(1174,9150616450848994435111),(1175,13208364209366676987945),(1179,139104865656952),(1181,31435207472668213818589201),(1183,136903493345433),(1184,1012738319093439244299231444996),(1186,83572547723273),(1188,1607840598012960793),(1189,257522660963008507887502041096),(1190,33249260523579137388331049),(1192,564555669794773925729354981404),(1193,139104865665144),(1194,124258908332084),(1195,88556251396616849887117316),(1196,136347495702615),(1197,888917421988829625818294951977),(1198,68627683121558699099494753616242483238),(1202,136904298405940),(1203,8412688192238989238404),(1210,1261054628464893969),(1224,11363464595622852960301),(1229,1540287703248216083),(1233,14648246065132363751430),(1236,1116972980930379896),(1244,391859900516638745),(1250,981897982155620454),(1251,1139547060267827320),(1266,89766579484054497595400233),(1272,463918594066292761),(1274,139102516789276),(1275,463926292795531305),(1276,954848893110493205),(1277,30527590793275403088855048),(1280,139103321096220),(1283,136903559790678),(1284,3383639),(1285,1013428677374107793),(1286,3383607),(1290,131401304367238),(1293,1949907),(1295,136354877857879),(1296,391859900516835353),(1297,12101532542246559785030),(1306,13208364209916567371863),(1308,463926292795531286),(1314,1612420065151197271),(1315,711652309847171095),(1317,828762948696793238),(1318,3416405),(1322,1044961022799544357),(1326,262470492037476332793191841836),(1327,1031444175731146949),(1331,402911604467305548626650698080924291088388),(1332,909375),(1337,3416373),(1341,2793781),(1342,153933305790481),(1349,842261101920100502),(1350,3514709),(1352,725163659088871452),(1355,3383655),(1358,1013428677374107801),(1360,1117016416941883512),(1365,9187433413538822389784),(1366,1121498015665127448),(1367,138552692973652),(1368,14647106643980540108804),(1369,1261055726500126740),(1370,31434358976484018573541393),(1371,86871619936289),(1378,1387141674270367780),(1380,16980410595),(1384,123709487784081),(1385,27985092676),(1386,3800421121490753363990),(1387,3468379737511575330847),(1388,3514711),(1395,13134536697924198768681),(1396,138548666441752),(1397,11363757346091440709657),(1399,1116971880478351369),(1400,130857454665901),(1401,136904768676053),(1402,3800484190578979282985),(1403,105015575683230),(1406,8486511133003174191143),(1407,12101528030948404568089),(1410,1950076232515354632),(1411,22817841237),(1413,188023401275414),(1414,12101519014403300991001),(1415,9150598490336890814584),(1418,1026920776303419446),(1421,8560320698775009263749),(1422,10920936392636995239961),(1432,31133566489222998084861974),(1442,31133566489221897969254408),(1446,13134550210374361849892),(1447,9187523506980572004504),(1449,18135842811238431282331656),(1451,238710573406298120),(1455,27986010197),(1457,1396163716931960863),(1460,3726481016211514793992),(1464,138550679707702),(1466,136904567431381),(1470,1126024165952250003),(1474,11437512780696078565407),(1480,136904768757975),(1485,10920940892388331929625),(1487,6715317487940734992405),(1488,186922681212953),(1489,136904298897592),(1490,136904298913976),(1493,2150128559605231334346751075393563),(1494,25692182568133827909287944),(1498,186923755413524),(1499,9150553435095270719608),(1502,292185285143130405015839358998),(1504,120410953269398),(1506,32644834507279762436161544),(1507,31435281358738545006813192),(1511,463918596079403028),(1514,8376892688969767052951997208797193),(1517,123709555335328),(1520,27649548356),(1522,1071983720075149383),(1524,7969822190145161576581),(1527,136353804632183),(1529,123709488275606),(1533,1612345298226176038),(1536,136354475253880),(1540,32039855016569794759639046),(1548,136904834859108),(1549,136903627563161),(1550,188023401332823),(1554,3837386685925652897799),(1556,1135007172124975158),(1558,1135033560404377661),(1559,89770712068139015456874534),(1562,15504023687),(1563,1130533264211607716),(1567,138551150084251),(1568,3136252754899148914708),(1569,3136252754899148898312),(1572,136903627808952),(1573,2150190453584585897409895756611588),(1579,257510268735388608101024530440),(1585,11437512784544503373843),(1586,1013428127954034847),(1587,3136194208104395776020),(1588,10330424401798923231249),(1591,129757941997617),(1593,1261030437799796758),(1594,1261055726500126728),(1595,9150553421901131186296),(1596,1121512867729973332),(1602,16980041887),(1603,118761685926023),(1604,3800421109945612812296),(1610,126457864577158),(1613,16778715295),(1614,1819512527466668073),(1619,1261030437329993745),(1628,10367538570177045381128),(1631,127558852591782),(1632,2072783),(1636,7637744768021773295756),(1643,977398225181523992),(1645,108207678930658481849253958),(1647,126458870603878),(1650,138553766740065),(1653,8412688192243149996164),(1654,1121515609998917656),(1658,16980222140),(1663,65289927304997658451706002),(1665,1130534363924848806),(1667,18858287172),(1674,18858418261),(1677,30528587061574419771236372),(1682,9150292209824074612856),(1683,11437512780695877181465),(1684,7424248315671788772765056908181550),(1685,23958560836),(1691,14499438108649850052614),(1693,1396146123605008409),(1696,131407277514886),(1699,1121522216464916676),(1700,76171108312835801694470316),(1701,3800421122591674408982),(1703,137454591467654),(1704,1892571),(1705,1013428127752511641),(1710,262463237744553761983627837444),(1719,16711983288),(1720,117111814070405),(1723,1612380482732597335),(1725,1531279404347662361),(1727,968375087236694163),(1733,463926292660912148),(1737,101167351980185),(1742,11474338740137988890665),(1746,18135842874288826065534996),(1748,136904567357624),(1752,136904567349461),(1760,1556655),(1761,96218006151318),(1763,16711983320),(1764,1695934),(1765,138553499181212),(1769,2048231),(1770,118211795476633),(1772,35666521727369953895694356),(1773,9150611947249232846885),(1779,118211795796121),(1783,136904567431383),(1784,31133566412661803815411720),(1786,127008962691278),(1787,51177306242105847302383458256748167174),(1795,454910295165706260),(1801,1139523965959733272),(1804,136904768757973),(1808,1261083213888143380),(1815,8377402724799867251619418779992086),(1825,3800466176179530096665),(1826,1116971880478416921),(1829,8301827550826086908040),(1833,123709554892945),(1836,20737335316),(1843,136904298651801),(1844,119687567288493311217205314),(1851,1071983720074371111),(1852,11437373172956055117849),(1861,126456051982423),(1867,257522055762161382530610438152),(1868,116561924366485),(1875,2150190453584401461496005454520324),(1880,972895730300870809),(1883,68010047175525681025196180),(1885,154488296628246),(1888,1878047778421514265),(1890,11363649245956354228265),(1891,11474329710398745780265),(1898,10920940921525658525704),(1899,107598235323386772274356229),(1912,27985223765),(1922,15503646879),(1923,1433759),(1929,14905446623357811671084),(1936,9150287705672744869909),(1941,1387137825308483604),(1943,15504023750),(1949,1819512527668027438),(1955,96722847282313285153030176),(1959,1396163716932083743),(1961,16778911943),(1963,125359358976100),(1967,32644834516288610958344200),(1970,9150301217023463555192),(1972,46732801359901),(1973,9150598489234090467448),(1974,46732935602205),(1979,32702415023542671729326757736682542253991788879876),(1991,23958691925),(1995,124825944802264998271033414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753262 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d40d184e71211 0x199c6b7825d12fe 0x23dc6f789cf1362 0x5cc02680ae8083) (w 0x223402082dd00ee 0x8ac6b78def1362 0x25fc23a89088083 0x97400689b1139e)) (q (w 0x88447b85a307aa 0x134030847a801b 0x9dc12e81730e56 0xe64454897f04be) (w 0x207c3ad897515d6 0x22343a280cd0ef2 0x105c5c889b1139a 0x8ac110800d0a9a))) (q (q (w 0x3647b80410bf6 0xa2c2e3850b0559 0x1aac35f80050022 0x1b7c50d8d4f0d6e) (w 0x13141df857b0afe 0xc6438083d505ba 0x7b42c484e91722 0x8ac0118041001a)) (q (w 0x139a006c01b11ee 0x120445a861904f2 0x7640ea855b011e 0x1f4c3e68757151a) (w 0x22cc3a283930fd2 0x384c20489f90f9e 0x93c660891d0d16 0x231447b88cd119e)))) (q (q (q (w 0x22fc1b982210456 0x465748d6f04ba 0x27e445980d91769 0x330412e8e13117e) (w 0x232c57488c50b46 0x123a008c22b0022 0x186424d8005005e 0xc5c18e8323030e)) (q (w 0x1dac0648891098a 0x92c3a288330fd2 0x102427689f91166 0x231448e868b080e) (w 0x22d4333822b0bca 0x35bc16e8173156e 0x1812011cae90022 0x4401188cb1f1e))) (q (q (w 0x8ac46288f7119a 0x22cc12288908023 0x99c20b8135156a 0x88446a843d041a) (w 0x18a414388cb0c8a 0x23246f78b9107aa 0x3411588c50022 0x2ba4464400d8036)) (q (w 0x2e8c0cc857a8023 0x8e2a1858d06b6 0x244c4f08d9d1709 0x10639e86f3052a) (w 0x87c11081d716e2 0x371c6ea8c1b15e6 0x16647b858d011a 0x12b40eb8cc101a9))))) (q (q (q (q (w 0x2344da89d91c0e 0xd4c6e3805911ee 0x70c47640878b1a 0x256c497408f9366) (w 0x1024065869f011e 0x2c27f85d119ea 0x2346e38cc10e22 0x10f41b3408f91ee)) (q (w 0x10475883190942 0x23c67285f50c96 0xd4c6e3805911ee 0x1812020c0870b1a) (w 0x371c4c08b151a56 0x49c043858d06a6 0x1a22020c0590082 0x25fc22284171d8e))) (q (q (w 0x24242a689cf069e 0x2346ea821f0046 0x306c2c6835311ee 0x153409a88ee8047) (w 0x26d44ec83d503c6 0x23dc6e38023139e 0x23aa02cc58d06a6 0x26c42e88e07021e)) (q (w 0x33041ea800b069e 0x16341a98023011a 0x10f4187408791ee 0xc64476822906ba) (w 0x59c56881e31156 0xd4c01189b3139a 0x21c47b858d1b8e 0x4d40f188e0811f)))) (q (q (q (w 0x23c00e812712fe 0x164043854d082e 0xd4c60d80410046 0x6c006858d11ee) (w 0x6e36789c8801b 0x1054228401d801a 0x3aec55940238462 0x10600689c90286)) (q (w 0x9941308a971eed 0xb345a987770db2 0x194403b822310ba 0x37a02cc4230202) (w 0x344a94087941a 0x6a04ac5ad011f 0x6e00689d50e7a 0x1a7c1ff85a713bd))) (q (q (w 0x279c20587350a76 0x2a5c14f84c508ae 0x230c4c4801b0eee 0x2c44e488f30202) (w 0x7420b88d3001a 0x115c050840a8193 0x14fc13b80d7098a 0x63c4578061047e)) (q (w 0x262400d80c910ba 0x272447981011186 0x105c469800d0162 0xaa468140a1803a) (w 0x279c3528dd304b6 0x262405089110082 0x23cc05881011186 0x105c469800d1392)))))) (q (q (q (q (q (w 0x170c4dd40a1803a 0xdcc0a485a50193 0x234c00689c91312 0x32e00e84170036) (w 0x115c066c5c70815 0x6c05080cb01ab 0x3662e1859a81af 0x22bc06fc53f1416)) (q (w 0x234c00680d7045e 0x32fa06bc0a10036 0xaa43528d5105ee 0x8cc64489e704b6) (w 0x28347a78989098a 0x234c0a18c750eee 0x17c2091c00d1392 0x2bbc29f824501b2))) (q (q (w 0x35c48880990246 0x6c469800d0142 0x279c1b78c368143 0x3c1464d87ff0d1e) (w 0x97c4c4877b098a 0x2d5c461818f13be 0x23cc058810116d2 0x7420b800d1392)) (q (w 0x35e46980a100ee 0x35406f8e450195 0x6c469800d01ae 0x97c1ba89e68197) (w 0x2da45ab8ad513be 0x2624262814300ee 0x1ddc3bc8a73010e 0x24444f580a105ce)))) (q (q (q (w 0x344e480cb11a6 0xdd44ef40d7803a 0x10412f826713ce 0x2624262807716a6) (w 0x1ddc3bc8a73010e 0x24444f580a105ce 0x105c065809911a6 0x7600e800d1392)) (q (w 0x322020c71710d1 0x35c479801d0212 0x4b200dc01b11a6 0x96c15483c907ae) (w 0x464069401d85a2 0x1fe03f842a810f 0x21a405a81c901b5 0x8ec31e8209040a))) (q (q (w 0x16fc2d98b0e8143 0x275405ac591153a 0x12a064c01b012a 0x29c031804b851a) (w 0x9646fb80030952 0x1c2c3b040038bfa 0x277c0498a5d1756 0xd542ef85e10006)) (q (w 0x6a412388af0152 0x275400d89eb134e 0x5442228373012a 0x1f5c3c683510faa) (w 0x52c08580f901e2 0x29cc562830104be 0x7944f98f4f0fa6 0x27244c48775082a))))) (q (q (q (q (w 0x29c0254063801a 0x9646fb82db0952 0x2f6c550404b8bfa 0x33ac02581a10127) (w 0x20c0428547115e 0xdcc4d38061002e 0x6c04a89d50b22 0x3c43ea835102a2)) (q (w 0xc0412f814b01f2 0x3d3c3e98a73158a 0x1dd420a81e513e6 0x27244c480c91222) (w 0x2cc44f3404b801a 0xc12d828d13be 0x664457872b05b2 0x275400d89a7048e))) (q (q (w 0x1f540a88373012a 0x1f4c5398ac504be 0x262400689c91e9e 0xc0402580630126) (w 0x29cc0a58ac501f2 0x7943e9835113e6 0x3244888f4f0eea 0x262400689c9082a)) (q (w 0x6c04a89d50b22 0x12e2e188f28007 0xe04a89d50006 0x1a3c15c86c10c31) (w 0x18e12c80e104f2 0xcc40a58a7b1769 0x1a040c088628127 0x2c1c35583dd102a)))) (q (q (q (w 0x17d432486db0bd6 0x2a2c06d806313be 0x3c1c14f89e71522 0x244400d8bef0b8e) (w 0x275420b89eb0e8e 0xdcc7b488f3012a 0xc4dd83311312 0xe3a053c00d1392)) (q (w 0x28e415c89df04b2 0x4dc7b2815d033a 0x3c1c14f89e7014e 0x27ac3a389110036) (w 0x344e48331082e 0x29e00189bb1312 0x1a0432284871ebd 0xffc1ee86cb13be))) (q (q (w 0x17ac09980db142a 0x66c0e08a8b0406 0x18400b807d010a 0x3da44798a91014e) (w 0x279c2538f0706e6 0x1d1c488801b053e 0x2624198841713d6 0x2544ea80031376)) (q (w 0x1b6a042c00d1392 0x23cc04280a783e2 0xc4dd872d1ed2 0x3404a89d50036) (w 0x58a001c98906e6 0xb4411e8eb7030a 0x1c2c05240858b22 0x28d43158335053a))))))) (q (q (q (q (q (q (w 0x17d41cb87c5152e 0x96416c89df04be 0xbfc11983710c8a 0x10f41c283c9025a) (w 0xf415384a70796 0x3c404389e7143e 0x27244f581ad003a 0x21448883a7001a)) (q (w 0x58c12188f3082a 0x2754001859105a2 0x1cca043c01b012a 0xb641e18dc90082) (w 0x16fc26282330482 0x23c4f9808710f6 0x2544ea800305a2 0xbd40e640418036))) (q (q (w 0x3bc0d58243070a 0x4642a38159070e 0x16440428041002e 0xc168809513aa) (w 0x362c4ef40418036 0x4b416c825904be 0x69c0788d25054e 0x8cc0ca88f30486)) (q (w 0x279c6c983851222 0xb4404a89d5003a 0x1044dd801b0006 0x1312042c00d1392) (w 0x96413f872b0466 0xb844f38a3913be 0xb44042813710f6 0x1044dd801b0006)))) (q (q (q (w 0xeaa042c00d1392 0x13ac36d408789fa 0xb2c0ca88f3010e 0x7fc1e489110466) (w 0x744f38d93070a 0x5c0418159070e 0x1044dd872d010a 0x2544ea800d1392)) (q (w 0xe00d800305a2 0x5e0ed80bb0405 0x1dd200ec4a71295 0xc00689c90ebe) (w 0x275405a89110b22 0x2754025801b012a 0x277a020c989012a 0x1a04322865b103a))) (q (q (w 0xc35386c90d96 0x76328801c8097 0x277a00bc0171a49 0x279c3e982b31de2) (w 0x2fbc0018d4b0762 0x344e4898906e6 0x1f443444085887a 0x277c15989e7052a)) (q (w 0x10f44c480031d2e 0x12e0258312811f 0x69c030808f06a2 0x36c5788645002e) (w 0x17ac78382bb1516 0x1aac6e4872d014e 0x105c3a389110db6 0x23cc00d824313d6))))) (q (q (q (q (w 0x26241b980031ed2 0x272402089bb0662 0x5e04a89d5001a 0x372400b81370109) (w 0x26ec7b488f30db6 0x27544c483730082 0xa343dc4017812a 0x24ec5e783711222)) (q (w 0x1d82020cf69032a 0xa4475381931756 0x1c8c26782c30a5e 0x120444187fd0f4e) (w 0x1fa43f5826704ca 0x1b7438384030636 0xbfc189846f156a 0x131421e872f15e2))) (q (q (w 0x143429a8dc90d56 0x269c05a8aa11222 0x105400b801b13d6 0x1d432889c9094e) (w 0x23cc114800306ba 0x27544f389c713e6 0x102042c00d012a 0xd7404289bb021e)) (q (w 0x23cc00b800d1392 0x10600189e70ca2 0xc42042c5911ca5 0x2444424813708ae) (w 0x6543a28bcf0db2 0x2144dd810f1ed2 0x129c3288041115e 0x6c4e489e7143e)))) (q (q (q (w 0x23cc04a89d50006 0x2ad2020c00d002e 0x7ec322865b1bb6 0x14d46e48dd3087a) (w 0x244410984150006 0x275400b80411e0a 0x26ea047c8f3012a 0x3b44ef81351542)) (q (w 0x2544ea8003011e 0x344a989f311e6 0x196c361408f8082 0x4d41fa89df0d02) (w 0x22bc29f80851376 0x27cc02086a5011e 0x6c00688f312a6 0x6e04a89d50006))) (q (q (w 0x195c319848713c9 0x1a3c5af8c368083 0x2ad44ef87e904be 0xd7410e804108de) (w 0x27cc20b800300ea 0x26ec06a8911138e 0x372421e800d0b86 0x1aac57886450e5e)) (q (w 0x1b6c29a8017098a 0x10604a89d50036 0x104457836b0095 0x1b6c4dd8535098a) (w 0x275400b801b0b86 0x5e2001c003012a 0x31e200bc003001a 0x994035401b927e)))))) (q (q (q (q (q (w 0x12e23288c68083 0x51a035c0971395 0x1cf421b408f86e6 0x30c0b480ce812b) (w 0x2312052c0c302de 0x399c47f40a7824e 0x2f5426840a9916a 0x88470c82ae8187)) (q (w 0xc00689af00d6 0xc39e806a8193 0x2d5c47440cb801a 0x270413380770b86) (w 0x32c4df8e190cce 0x3240068003135e 0x42472c8aea8193 0xc00680c900d6))) (q (q (w 0x32c22f897c8197 0xe4a065c003001a 0x98453987a9057a 0x55402087790ef6) (w 0x424117835d12ea 0x351a069c0770ca2 0x35436e85d70a06 0x2ba06bcc9b0242)) (q (w 0xb7406b89070432 0x5fc1ac80771ade 0xabc0658109012e 0xc03580c90aa2) (w 0x1e6c4f44097801a 0x2be00188f7001a 0x18403980b71161 0x6340cf87768193)))) (q (q (q (w 0x129c0a485bb0192 0x244c2ee8ad68193 0x153447a82310192 0x2bc56a84a7002e) (w 0x2d3c04b81490006 0xc110817f001a 0x2e666080b88193 0x1df42dd8e21016d)) (q (w 0x1f34045804d00b6 0x5240bf814b1186 0xa641af408b882e 0x11bc53e8df717f6) (w 0x1f9c3bb87c51096 0x133473c819f0faa 0xdcc0e384a70292 0xe44180846e816f))) (q (q (w 0x1f4c5068a730fce 0x139c4848d27088a 0x1d3c3de80b705fe 0x4141b981c71a6e) (w 0x1e22065c9d101ea 0x9dc2e6800b0d56 0x23ac065805b0b76 0x22c080873d139e)) (q (w 0x3a2c071822102fe 0x105c00188f7012e 0x16c55789b080b7 0x262a02dc0c90e3a) (w 0xc006808b82f2 0x16c4bf873d00b6 0x1e6c56a8a0080b7 0x52400188f7001a))))) (q (q (q (q (w 0x88470c40c9812e 0x11ba06cc0030197 0x67c3f387c51322 0x37c21e842e81bf) (w 0x1d3c3de80b705fe 0x18dc08280f51a6e 0x105c0a48373038e 0x2a05bc4a7136e)) (q (w 0x16dc36580df8d56 0x22942e3853f04ee 0x2b5447380b7045e 0x3242a680d9136a) (w 0xc47b80e30442 0x25c0a4805b0bca 0x2dc06c897a816f 0xc11083c100b6))) (q (q (w 0x158423388c280b7 0x105c39e810912fe 0x260205bc0970662 0x20541f38bd50c92) (w 0x2e841ef80fb0db2 0xe42a881d31ed2 0x1d1411640c981c6 0xf3406488e10b6e)) (q (w 0x376438d81091e0e 0x424110800d094e 0x3a2c5108983016e 0xc04b805b11ee) (w 0x12ac2e380de8193 0x23fc44f853f0b6e 0x89410c822f11c2 0x25c05b8a210192)))) (q (q (q (w 0xf0402d80030442 0xd3202dc0030442 0x32610680b78b1e 0x3660058a5f1a8d) (w 0x802057c73d015d 0x238405c80df8e7a 0x8444c0855116d2 0x23dc05789f11ade)) (q (w 0xb7403b80970006 0x69205cc17f00b6 0x23dc4e78d6f1746 0x842070c05b0006) (w 0x3844f88d6f0592 0x5fc00182dd0172 0x2a05cc05b012e 0x2dc4e640e18a7a))) (q (q (w 0x20fc573899881df 0x2bfc70c87fb0cce 0x25c2398477132a 0x1fd207ac00300b6) (w 0x1ffc4cd84911282 0x63c3bb877b1412 0x40411381b90082 0x406253865100ee)) (q (w 0x48400585cb03ad 0x23dc05c84571b92 0x173c0eb410f8006 0x50c2ee802311de) (w 0x23dc04b810f121a 0xc47b89b50006 0x40620a81008047 0x276c25c8cc10d41)))))))) (q (q (q (q (q (q (q (w 0x2d5c08089ef04be 0x16c01180770e7a 0x27d2080c003012e 0x124a087c8f51982) (w 0x43c2e783451b92 0x390c08080b9074e 0x25c02d80230e7a 0x40443f83c68203)) (q (w 0x2e40bf8003001a 0x3a9c76241018bca 0x43e3d6875b1daa 0x200c42781151a51) (w 0x1d3c42f8f3b021e 0xa4414b81050ea2 0x2d141b081b90f1e 0x1dc08082670bea))) (q (q (w 0x16c32886f10462 0x40604b8023094e 0x18943158137068d 0x1fe43bf8a9718e6) (w 0x240457f84571006 0x390c080847308ee 0x8c3788651094e 0x2e402d80970462)) (q (w 0x2da42e188ee8047 0x26d44e78b7513b2 0x16c03b800311ee 0x1b7439941018046) (w 0x115c0908dc901b2 0x22aa06ccb751212 0x35411f88ed00b2 0x276c4e6890b01de)))) (q (q (q (w 0x116c2a686f101b2 0x16c05c8101094e 0x1660018023012e 0x50c17389250eed) (w 0x129c02d805901b3 0x35a02cc0970202 0x2e400683c7190a 0x8c02c89b10006)) (q (w 0x35c06c890481af 0x404253805b00b2 0x336c3984059812e 0x4dc0878665109e) (w 0x17d43288c890082 0xa3437884a706c2 0x10620b8077168a 0x83405b849311d5))) (q (q (w 0x2c2e5854d0082 0xf1c22b81211b92 0x2da405c800d0bfa 0x1dc011810100b2) (w 0x106001809700b6 0x35e48485c311ad 0x35c0a182191911 0x17f45b483c70082)) (q (w 0x2e4001800d00b2 0x40402d802300ee 0x3d44c64041812e 0x8e01181010082) (w 0xddc760846d1bb1 0x36943bc85df0da6 0x50c10c82e70aae 0x273c47780d5121a))))) (q (q (q (q (w 0x2e400188f713c6 0x3ec39e84170212 0x1dc01180970662 0x1b7464d404180b6) (w 0x115c6e4800b1a8e 0x3542ed40598242 0x16c001805903da 0xcc439e85510172)) (q (w 0x2bc41294059812e 0x106406bcdc90d56 0x199c44a853f0b6e 0x235c487890b01a6) (w 0x120423980591212 0x10428f88470286 0x381c20b873d01f6 0x1dc01183310212))) (q (q (w 0x2e402d80970006 0x1062c982148047 0x2ba202cc3c1117d 0xc110804108b6) (w 0x81c37f40418046 0x8c0208221118a 0x259c06740418006 0xb746b788ca80b7)) (q (w 0x12c00183a715ea 0x2ba204bc00d0046 0x339200bc023002e 0x5c2c98dc708b6) (w 0x1cf404540b98006 0x5c00d80b915ea 0xc00680230096 0x225a00bc0af0082)))) (q (q (q (w 0x34001801702f2 0x8c0658436802f 0x2da020c003001a 0xea4486408b847a) (w 0x12c00188f713b2 0x242a057c00d0046 0x22c057808f15ea 0xecc2a6841705ba)) (q (w 0x10dc0258003074e 0x2e6020800d0046 0x562e58cc10029 0x1b7c39a81cf1489) (w 0x8c0258c9b08ae 0x163c37e8645001a 0x286c2b140cb8006 0x120419680f10d56))) (q (q (w 0x1914539885b0732 0x371c46582670dfa 0x34e01180030b1e 0xbfc42f80650f6d) (w 0x1314351843d0e0e 0xcb42868dc90e5e 0x1a7c19a82451166 0x20bc2d38bfb1122)) (q (w 0x12c06987a51092 0x233c37e8645001a 0x232c06588b504ce 0x23dc466858f1b8e) (w 0x19601184170006 0x22fc0328bdb0659 0x19600180230b1e 0x3e408580911ab9)))))) (q (q (q (q (q (w 0x1e942238441052e 0x20bc55a8b4513f6 0x254444f807506ba 0x93c1068243048e) (w 0x8c0258985082e 0x26042fa8267001a 0xd3400188f71306 0x19400d808b11fe)) (q (w 0x191405c80150a9a 0x1046e386fd0e02 0x8c00b84370b1e 0x26ca00dc003001a) (w 0x26d40538af51b8e 0x1654006804b11ee 0xc01188c50682 0x8c00b84370036))) (q (q (w 0x1e40254017801a 0x6e00b800d0046 0x18c043802f0c31 0xf3411982790d1e) (w 0x22cc45a85c71e0e 0x15441d38f6d0e8e 0x10dc1a088cf0442 0x105c00188f70036)) (q (w 0x8c02580170662 0x113c45f4041801a 0x6c21b83410082 0x106001800d0046) (w 0x1122032c5b70015 0xe4049889b09d6 0x12c02088cb0442 0x3400d84370682)))) (q (q (q (w 0x16400b80230006 0x6c21b83410442 0xe6001800d0046 0xc47b80971199) (w 0x371c4ec40418046 0x10202cc00311ee 0x10dc01c80030b52 0x1e6011800d0036)) (q (w 0x254454e85b70981 0x16404780791216 0xcc47b683a7082e 0xe402085950096) (w 0x6c21b8003002e 0x112202cc00d0046 0x12b411e807997b6 0x17f47038af5015e))) (q (q (w 0x23dc020859500b2 0x6c21b80390006 0x12c00b8331082e 0xc2a020c00d0046) (w 0x1d6c1c983991e56 0x15543a2881f1092 0x5c1988417049e 0x12c25386f1119e)) (q (w 0x23dc4668651001a 0x16601c80230006 0xb9442585f31a51 0x1a0434388250c22) (w 0x1c242ef8723183a 0x268c604885310b2 0x233c1988417049e 0x233432884a70de2))))) (q (q (q (q (w 0x232c333803911ee 0x35445a80fd0006 0x10445f80591136 0x1204441801b086e) (w 0x12c52685530906 0x22e00b8023001a 0x1b642f98a550721 0x1a7c44c8064811f)) (q (w 0x3074412884b0c4a 0x53c045850d0bc2 0x29342a98481011e 0x1bc4198841714e6) (w 0x2334328804b094e 0x232c333803911ee 0x226c06a88b50006 0x10445f801700b2))) (q (q (w 0x8c006801b086e 0x11bc3478c6e80cb 0x7cc0f584c500d2 0x307458585e10bbe) (w 0x1943f487fb1046 0x3f444d80d5116a 0x10dc465866700b2 0x5c19884170036)) (q (w 0x129c02088bf119e 0x2334328800d0096 0xe4011800311ee 0xc47b88cd13ee) (w 0x34011804b002e 0x18453340598072 0x12412187a50362 0x3f408884ad10b6)))) (q (q (q (w 0x381c243826701e2 0xf6438286451832 0xe412788f71306 0x12c00b8331082e) (w 0xc02c85950082 0x34011801b086e 0x19612180788093 0x364c054819511da)) (q (w 0x12c6e3898107b2 0x1642ca8041002e 0x8c00d84370006 0x1244fb8049001a) (w 0x8c02580170072 0x1cf402e4003801a 0xe0218002801b 0x272a00bc2a10789))) (q (q (w 0x14ec19f401b8baa 0x2c33c83e08047 0x1062e584588073 0x14d43b780d70565) (w 0x374a024cdf50cb6 0x3b429a805983f6 0x39a42b38a2280bb 0x164411e834c80d3)) (q (w 0x22e1488bfa80f3 0x22047c0030ae9 0x11600180450006 0x1132048c003081d) (w 0x297c06d80938006 0x10cc17583d105f2 0x27ca04bc0030bf2 0xd8a054c0431b62))))))) (q (q (q (q (q (q (w 0x2405440af8262 0x27cc4a980a98006 0x6f46b740b98086 0x34e05c80cb8006) (w 0x23dc33386550401 0x235405480b900d6 0x11600180d3008a 0x34e00183db0ae1)) (q (w 0x2a405c81790089 0x2a627b88c6808b 0x96415189210871 0x10c46940b98006) (w 0x1b5c1c080b881af 0x128c1ce80450e3a 0xc179812904fa 0x67c73b83ac8173))) (q (q (w 0xda40ad857a81db 0xc0258cd70a86 0xa543288c5681df 0x279c20e807506ba) (w 0x12447988af041a 0x21a42e18e5317b6 0x342c885b30b7e 0x362b28045088a)) (q (w 0x7603a835d0039 0x2c6a07aca0d12b9 0x11207cc003050a 0x15941f680fb8e7a) (w 0x3bc0068911016a 0x3c4a006c0b90086 0x2d61d683b1051e 0xb12006c00d01ad)))) (q (q (q (w 0x2ba05cc0dd023a 0x3ec4ea40af8006 0x1c7a07ec04301df 0xeec4d48c9509ae) (w 0xb5404b840b190e 0x2bc2a1827d04b2 0x10c4e480fd0b06 0xc05c40978006)) (q (w 0x4063558aa08173 0x22bc13b853f0d96 0x129c0cf877714fa 0x96400680970292) (w 0x279a04bc04301fa 0x10c12c809700ba 0x1f6c05c409781fa 0x1f543d48b1d04be))) (q (q (w 0xe9c6e4843d075a 0x31dc0bb829502fe 0x2fcc6438217026e 0x340bf83a70c36) (w 0x160c0578543012e 0x10c4e480fb13aa 0x279c0d98aa081fb 0x3ec4ea858301fa)) (q (w 0x3f602189c90a86 0x19f419e860f0d8d 0xedc32e87f70172 0x30d479782b30fb6) (w 0x10cc32d86a701f2 0x27c44f385f9074e 0x17342dd800b012e 0x3f42b285e50b3a))))) (q (q (q (q (w 0xc021800d02fe 0x27542b2804881f3 0x3f44f889e701f2 0x3e60218097001a) (w 0x1f6c26184630fed 0xe9c61a8f2f0566 0x27c44f3856502fe 0x10c04b800d01fa)) (q (w 0x136a006c00301f2 0xb8c16d82df09ca 0x33a04bc003054e 0x2fcc057816d02ea) (w 0x4a419940af8b06 0x10c006898911a6 0x96404b40f98006 0x2e431789a901fb))) (q (q (w 0xdfc13e82e3095e 0xc021800d1312 0x272405780ee8173 0x2be021800d1312) (w 0x244206cc4a701b1 0xa0c34780d901ce 0x2bc07c80b9098a 0x344c480e513ce)) (q (w 0x36c4006c0030086 0x2e66e3800c815f 0x2e42c780fb137d 0x32057c0af001a) (w 0x2ef2073c0030a3a 0x129c14a8d4b0db2 0x2e42c7809481df 0x340578565008a)))) (q (q (q (w 0x337c05780e713e2 0x3447b804516ea 0x2e65068e2e815f 0x2bc0228b750a1d) (w 0x942684045801a 0x1fe43d1806f0582 0x341c18d6e804b 0xdf2006c003008a)) (q (w 0x112a022c0cf0106 0x1be00189210dca 0x1cf4057c00913e5 0x2ba073c0430006) (w 0x2428340af8006 0x3ee39e80f98006 0x344de80d3037d 0x120462140d38006))) (q (q (w 0x3c4582884e820b 0x23d434f806f0c4e 0x1b742f986310e5e 0x139c49189210902) (w 0x1bcc32884b11226 0x1dc00489e907e6 0x199c47b82310196 0x412004c00301a6)) (q (w 0x18645cf823100ee 0x1a2c1cd83e3037a 0x25ec4c5891d1ade 0x3ec0bf800d0012) (w 0x2600180e70cce 0x22069c6ab0e5d 0xcc403540098e7a 0x2aac2ca8da880d7)))))) (q (q (q (q (q (w 0x39e001800d118a 0x39c082c0431375 0x39e004800d1362 0xa02084c0030315) (w 0xc162410b8006 0x446001832e821f 0xe2a08ac0030695 0xc1ce41198006)) (q (w 0x48e001812e8243 0x49208ec0030239 0xc09841258006 0x37600180dc824f) (w 0xdfa096c00304dd 0xc1c0412f8006 0x4d600182728263 0xa1209cc0030505))) (q (q (w 0xc1f7413b8006 0x52e0018aac828f 0x19520a7c00303b9 0xc21441558006) (w 0x576001842c82b3 0x6ea0b1c00304e1 0xc21841678006 0x5ae001848c82d3)) (q (w 0x118a0b7c00309bd 0xc28041738006 0x5de001849882eb 0x12720bcc0030ad9) (w 0xc2ae41818006 0x61e001849e830b 0xd20c5c00304a9 0xc33740358006)))) (q (q (q (w 0x64e0018672831f 0x12f20cac0030ddd 0xc3b441998006 0x67600185168337) (w 0xbb20d0c0030991 0xc43341a38006 0x69e0018726834b 0x132a0d4c0031125)) (q (w 0xc26941ad8006 0x6e600188bc8367 0x13520ddc0030665 0xc46f41bf8006) (w 0x71e00188fa8387 0x17fa0e4c003122d 0xc49041cd8006 0x39600180e4839f))) (q (q (w 0x141a0e9c0030619 0xc21941d78006 0x46e001811a83b3 0xfa0edc00305d1) (w 0xc1e7403f8006 0x7ae001838283bb 0x9d20f6c00312c9 0xc01041f38006)) (q (w 0x4a600181288043 0x1e02095c0030255 0xc1e941fb8006 0x806001895483ff) (w 0x6f2101c0031245 0xc13e41bd8006 0x82600182f2840f 0x79a059c0030165))))) (q (q (q (q (w 0xc13d41e78006 0xa600180288423 0x78210ac00305a5 0xc17141e18006) (w 0x7e600181f88437 0x2aa10ec0030f75 0xc20d40ab8006 0x88600184ae843f)) (q (w 0xc52111c0030525 0xc1b642258006 0x8ae0018426844f 0x45a007c003001d) (w 0xc1f241178006 0x8ee001838c845b 0xfda120c0030825 0xc08942478006))) (q (q (w 0x92e001844a8227 0x3aa0e2c0030389 0xc0be40eb8006 0xe00182ce82fb) (w 0x35a127c04313a9 0xff439942559bde 0x4cc098810b07f2 0x874022807d0e56)) (q (w 0x964103861b0412 0x23245c880d6808b 0x1f602282590012 0x231c05f80cb11a5) (w 0x2402288c900fa 0x11c44ea404581ce 0x1f600484370086 0x8a403a841d18ad)))) (q (q (q (w 0x22bc479843d06ba 0x194456881e30632 0x34047858b0086 0x42e14a871d0c36) (w 0x3dac098c1f31b51 0x1aac19541e38486 0x3c1c0d686db0496 0x194407781511222)) (q (w 0x1bcc01081e30b2a 0x14a400e802c83c7 0x5444888a9d1ca6 0x34098865101de) (w 0x1384050401d8de6 0x4ec01d850b0136 0x100425d805f019e 0x1bcc07a403b80fe))) (q (q (w 0x1a1c208405f852a 0x1fe42a8357193a 0xbfc61f84e10409 0xafc12f81350232) (w 0x22bc01d80dd00fe 0x22043d181a300ea 0x120c3a7879700be 0x154c0b3810d0902)) (q (w 0x186c2fe867b0aaa 0x129c4f582950e3a 0x8f40a68153026e 0x194407781511222) (w 0xfec08c403b8de6 0xafc06d81a904be 0x1d3c2668c9d05fe 0x1e8c40a802502ce))))))))) (q (q (q (q (q (q (q (q (w 0x10f421f8013040a 0x8f478382b50076 0x54c0a8814d1222 0x194425380ef026e) (w 0x742ca89eb09b2 0xa54379861b03c6 0x3407180430096 0x3e4022807d0216)) (q (w 0x954464401381ce 0x154a00ec0090026 0x1b74399843d0cf6 0xf3410181cf0902) (w 0x129c33382951e0e 0x19440778a470ca2 0x7446380bf11a6 0x2402280131192))) (q (q (w 0x93a009c6f301ce 0x4c00489cf11ee 0x2ec25b82aa803b 0x196c02e403b8d4e) (w 0x742d4801313ce 0x23dc06b401d8086 0x4e009801d119a 0x762738425039d)) (q (w 0x5fc484804d0961 0xc9c1a88b9a808b 0x23ac42781090f5a 0xcc2f980890c4e) (w 0x80c0e7869f0902 0x139c00e81390d1e 0xa5403b8651008a 0x344d880130196)))) (q (q (q (w 0x23dc4e786f30cce 0x76004804313aa 0xf9a019c1bd0b45 0x96400684e70302) (w 0x36c1d2821e809b 0x81c03781ff0266 0x3c4633405d84b2 0x134488809900ba)) (q (w 0x37bc00689bb02fe 0x13f40178062809b 0x9047838233010e 0x964103800d09ce) (w 0x13479080b103ea 0x3430d80431376 0x746f7801302fe 0x1a3404989c4805f))) (q (q (w 0xbac1e8823501b6 0x81c4f385f903b2 0x746f7802f0086 0x13609580ce805f) (w 0x185a02ec043015d 0x1a3c088849b02d6 0x139c0c085c70272 0x264258405f801a)) (q (w 0x107a031c17f1222 0x18c02f8f210162 0x10c4dd892d00ee 0x346f7802f0fb6) (w 0xbe009801d02fe 0x6b202fc9f1135d 0x16dc10f40639e0e 0x1dfc53e88af04ee))))) (q (q (q (q (w 0x279c26c8b0b1052 0x27240a480031372 0xe00680cb1376 0x27244f8804913cd) (w 0x204444589068093 0x80c74c806e80fb 0x1be00685c700c6 0x1fe10184810111)) (q (w 0x3c1c03783cd11d2 0x1f2049c00d135e 0xa540498907088a 0x199c47b89c300ee) (w 0x318c236855280fb 0x177c5268a0d033e 0x11141f587790eee 0x23bc037890d05ce))) (q (q (w 0x27c4062883510e6 0x23dc333807d0292 0x57c02180030092 0x74009800d005e) (w 0x4e2c4824c8007 0x23fc38d8ebb05cd 0x1fc470401d92fa 0x74783806f079a)) (q (w 0x32c4c188bf00ee 0x23dc3338def0b52 0x25ec4bf80431312 0xe004800d0006) (w 0x2e2004c54d13e5 0x1cb200eca970c5a 0x2722017c46b00d6 0x11fc0d54049940e)))) (q (q (q (w 0x162c01082430456 0xbec464406f8412 0x3f40ed40138026 0x884103800d118a) (w 0x1f6001821b0446 0x9640b182a105f9 0x86c103812f13e6 0x10c22780030442)) (q (w 0x874067407f8006 0xc10d8207033a 0x91c04dc0d70127 0x1cf400940a18006) (w 0x26a009c07f0142 0x1bdc0008645012e 0x2a40018221040e 0x234c07e80928003))) (q (q (w 0x35bc0018221040e 0x86c03e80130002 0x5544dd40018006 0xc00682590086) (w 0x10c600807e8027 0x1f6001825902aa 0xffc11d853f0055 0x91c03e8259098a)) (q (w 0x5fc001821b0446 0x46c067402b8002 0x86c111812f0326 0x326c488407f8006) (w 0x2f3c60e86dd03de 0x1e2c50481d5006e 0x13645d0881f102a 0x279c12c809700fe)))))) (q (q (q (q (q (w 0x81c072800d1392 0x88c07882210812 0x1f400180290436 0x400980430056) (w 0x6001821b0712 0x35ba009c00d0209 0xc009802b83d6 0x1c465c8ca6806f)) (q (w 0x34429c80e080e3 0x10c600805c80fb 0x1fe790841e80bb 0x4bc078824b1e41) (w 0xa420f40938006 0x131404988d30002 0x10c001805d02fa 0xac0014037806e))) (q (q (w 0x10da01bc0370127 0x24ea04bc03701f6 0x21c016864506ba 0x15402883171c96) (w 0xa3409c80cf028e 0x6940f0811701e2 0x6740ee887b0376 0x3400980bf11a6)) (q (w 0x25c00180370152 0xc015800d8002 0x10c06c89e6805b 0xdc00180e50b42) (w 0xb60498001005a 0x244402e80d500fd 0x340bf80130086 0xb400180290002)))) (q (q (q (w 0xada000c0030056 0xd4067400383ee 0x49c067400d8392 0x8440874013823a) (w 0x46c026402b824e 0x44c0e580ce805b 0x136183835e806f 0xeb2028cdcb00f5)) (q (w 0x15e409b84a110c2 0xa2202ac2950af6 0x1b9c675405d82b2 0x1fe02189de80f7) (w 0x6ac0d8808302ad 0x6bc5f483288107 0x24e61784dc810f 0x42a1817919fd))) (q (q (w 0x68415487c2812f 0x33c2a5816d1afe 0x86c123822d006a 0x2e6a01ac001025e) (w 0x8fc452835d0126 0x1624143829500ee 0x65a049c9bb106a 0x3c8407f409b9daa)) (q (w 0x12d2050c17f1376 0x121c5d640a982b6 0x2be0bf89bb1e42 0x8f42c881290105) (w 0x402e810e8107 0xf14001800c80bb 0x7ac09788f70316 0x56c09283788007))))) (q (q (q (q (w 0x4b2006c19b010e 0x234a043c7590f22 0x1fa05cc1bd0412 0x10c05c407f8002) (w 0x71c113807a8177 0x3a205fc0010412 0x3304055800b034e 0x32e30d85fb0157)) (q (w 0x1060ba84f10081 0x44e480cb13e5 0x32e02189f302ee 0x32a055c1770155) (w 0x32e02189f303ca 0x3d4c00540d18e7a 0x4a40758de702e6 0x20542508f9681b7))) (q (q (w 0x3c40c885590afe 0x1b9c50d815d0d3e 0x121c0f88319042e 0x249c32480db020a) (w 0x93c037858b001a 0x234c4e486f301a2 0x186c05d80431312 0x3603f80cb0e3a)) (q (w 0xfa037c73d049d 0x138c09984eb0072 0x321c00983bb0a42 0x23400085830a86) (w 0x150c2c18201042e 0x32c38e861b0bf6 0x10c4e480d1049e 0x341c53e40398002)))) (q (q (q (w 0x352201fc141090e 0x1b6c20586ab15ee 0x22bc29f82770b8e 0x1c7403f81e9007e) (w 0x41400680cb1312 0x34412780430072 0x286c01b403f8002 0x18c00586ab01a6)) (q (w 0x24440b785b70b8e 0x2724068824f007e 0x5143c840378086 0x25240368c41039a) (w 0x23cc05880a11e42 0xe40828487006e 0x5fc02189890c92 0x1fc2fa80e3001a))) (q (q (w 0x419284c6801b 0x24446e1800e806f 0x41451c813702a2 0x34412785c30486) (w 0x234c4c4800d00fe 0x4047a3400f8086 0x84c0cf87e70046 0x244401b8151088a)) (q (w 0x16442d98083017e 0x2e44c4871d0252 0x93c20e84a711a6 0x10c00788f30e7a) (w 0x21a007c0cb001a 0x74414c801f0d0a 0x21045fd84d1169a 0x206c54b87150ffe))))))) (q (q (q (q (q (q (w 0x4142438553102a 0x17d432484a7001e 0x3450f807f0196 0x10c4c489eb0c36) (w 0x11bc3e0804c801f 0x170c479841d01e6 0x1ddc41e8a7d0312 0x1cf40cf89d50fce)) (q (w 0x17d40718219088a 0x28e40828c250196 0x129c40482990292 0x1fc324800d001e) (w 0x322200fc0431312 0x275201bc22f00e6 0x5fc11880b10b86 0x2a8403087028073))) (q (q (w 0x14fc13b8c89047e 0x22bc01c895913aa 0x41400f8911006e 0x262400781491472) (w 0x3603f800d0086 0x3e067817316f9 0x86c0978455002d 0x3e009800e802f)) (q (w 0x94c0fc8435028d 0xa9c1e483c5009e 0x4bc0158187001e 0xd2007c0170436) (w 0x5f4037401f82c6 0x5c00f89f311a6 0xe12015c043001a 0x86c0fc8211176e)))) (q (q (q (w 0xb40a78120806b 0x8cc1d18182806f 0x192412b86810b02 0x2edc06781e10a96) (w 0xac0bf8f2113be 0xd401b88f3083a 0x7c4f9821b048e 0x3c08280170b42)) (q (w 0x186c2fd800d0086 0x19c3a640398002 0x1d0c05684a5027e 0x1e443ca87b30ee2) (w 0x7540e681b5036e 0x1a0c3c58841023e 0x95c40f88151036 0xbfc32484871af6))) (q (q (w 0xa40e981e1051a 0x277c2fa89a713d6 0x5fc790818f1222 0xdc479841d0056) (w 0x27cc10d8247006a 0x41400b85a1003e 0x17ec0068043001e 0x401c80190c36)) (q (w 0x7544ab81cc807f 0x206c033878b1082 0x121c6bd80af103e 0x6401f81370c92) (w 0x23cc790841d0072 0xac0bf8035006e 0x91c488801f13e6 0xa410d85a1031e))))) (q (q (q (q (w 0x41400b85f5134e 0x186c2fd800d001e 0x66000804313be 0x20540d28a971aed) (w 0x234c51c8b07026e 0x3c082801913be 0x186c2fd800d0086 0x50c51c401f8002)) (q (w 0x277c10d80a51222 0x10c0078105003e 0x6430d85fb001a 0x121c061402b8002) (w 0x206c3ff8649094e 0xdc4798ba1102a 0x7c01580050422 0x5c00781050032))) (q (q (w 0x10c4d389df0bea 0x17ec00683a70436 0x202006c0010c36 0x272400689e708ba) (w 0x3e02189590086 0x96c6a8802300b1 0x3400789d513ce 0x242a006c0330086)) (q (w 0x2f3c09b81431496 0x276447689c10206 0x612007c001025e 0x5e000800d03ca) (w 0x6611b8199013d 0x4bc0c384551b81 0x1bc0eb401f83d6 0xce39e81d68057)))) (q (q (q (w 0xd6048824f126e 0x149c02580ab0065 0x23dc2fd88cd052a 0x232445f88b511a6) (w 0x400680351196 0x75c048806e806b 0x1040eb84690082 0xaa01ac043006a)) (q (w 0x774112809102d2 0x234c0df80328057 0xd4021802b1192 0x403d805c8057) (w 0x77c1054033801a 0x6a40d68115017a 0x35c4088817b09c2 0x5e40918033000a))) (q (q (w 0x25640c240058002 0x37a019c001001a 0x614019803591ee 0x2bf201bc00d0002) (w 0x25fc4ea804511ee 0x3403b80370073 0x16743ed8004807f 0x6142b28035001a)) (q (w 0x400685cf02fe 0x26fc2c280a2800b 0x275447b89cf13e2 0x173c01f800512fe) (w 0x34015804302fe 0xfc00b8038800b 0x34015804300ee 0x273c4f889be802f)))))) (q (q (q (q (q (w 0x25fc4ea88f700a2 0x1400b8041006e 0x16006802b0086 0x1cf40598e4313d1) (w 0x340c2803311ee 0x6fc0dc40178002 0x26fc0a18c88806b 0x23dc0f589cf1892)) (q (w 0x1dc00b89d51212 0x5e00680350052 0xcc001c01f0005 0x3400b8457006a) (w 0x7c00189d4803f 0x10c01a801708ae 0xe006802b000a 0x9455880691839))) (q (q (w 0x213454b880115b2 0x33b4077820f094e 0x26dc08288c503f6 0xa544d98649131a) (w 0x3402188350de6 0x27c40c240058002 0x20d40028001001a 0x15940c240058086)) (q (w 0x144bd80a7078e 0x400181051362 0x7ec2014003801a 0x7f416b84eb000e) (w 0x4c02d840b0016 0xd6c64385bf0b66 0x335c2a18bf307aa 0x400680430096)))) (q (q (q (w 0x4140f688c4800b 0x98c1348764800f 0x10742378ab50fce 0xd740a8844511e6) (w 0x244410682430cae 0x26245f789f3115e 0x17041a689eb13be 0x16440f6808500f2)) (q (w 0x5e000800d0aca 0x8fc44889451be1 0x1f645b188b5016e 0xa5410784a7109e) (w 0x22fc46988f7119a 0x1402180171196 0x40068003000e 0x7740ac84c4800b))) (q (q (w 0x85406b812f0252 0x160018005000e 0x1cd436e843d01d9 0x102a003c6a51ba6) (w 0xd6c04b85bf03fa 0x12c200bcbf30b06 0x3414a80770432 0x96534846e803f)) (q (w 0x1ea454b87ed125e 0x229c1ae8b9b0f46 0x2dc413820d047e 0xa5400f89070b86) (w 0x1244e0801b0c92 0x5fc00b89c912fa 0x1a00dc001001a 0x1e0c68777141a))))) (q (q (q (q (w 0x1dc0bf89e70132 0x7e00689f10292 0x1b642b586450135 0x20fc50687a910fa) (w 0x31d43bc87770ef6 0x24344ec82190962 0x7c47b858f0dfa 0x344f880c500ee)) (q (w 0x2834076402b8002 0x279c05880068067 0x102a003c14902fe 0x1fbc237843d0b7e) (w 0x634456877d06ba 0x2dc616820d047e 0xac2e1800711ee 0x1dc0a489f10766))) (q (q (w 0xa92003c001001a 0x1a8c3978a1b0a1a 0x42d3808b0d3e 0x153c399402b801a) (w 0x11bc57f843d0902 0x213c42687f11002 0x94407888590056 0xae006835d194e)) (q (w 0x2a5c3f780250b4d 0xd7401587770efa 0x30a4470823f113e 0x1c6c09e85c3016e) (w 0x163c06489831912 0x26044c488f7002a 0x10c00b801b000e 0x34071807702fe)))) (q (q (q (w 0x1a7c2a240078002 0x1544828a1b1a76 0x162418c843d0126 0x23dc32485f5052a) (w 0x20d44d9897b00be 0x1400381050086 0x1e000800d0006 0x2a841b582d70625)) (q (w 0x1314632835b0492 0x5600682150b86 0x170420184eb1541 0x5e000800d042a) (w 0x46200dc6a50e69 0xc8419282b10026 0xd441a186c90016 0x170c479841d08de))) (q (q (w 0xa40978dd30dba 0x17942e08009042a 0x94c6a880230d4a 0x1df43f7801b087a) (w 0x5c782891118ea 0x85402180151392 0xc002807702fe 0x2e92002c00d000e)) (q (w 0x1408283c703d6 0xe0008003000e 0x340008185049d 0x1e2a88002800b) (w 0x1cf40eb8ac90155 0x10c4ea89c9000a 0x10c4ea89590002 0x262c58064800b)))))))) (q (q (q (q (w 0x4e02183d513e5 0x6944f3828d0611 0x6cc43d8dd304be 0x1314178811103ce) (w 0x77402189df0cae 0x3400080030042 0x2bdc21c8118802b 0x1cd43708719024a)) (q (w 0x279c3528dd30152 0x97c3d382c3052a 0x11142378ab50fd6 0x1c744ef865703d2) (w 0xd7403a858b1312 0x107456888af0452 0x4c021800911e6 0x26000800d000a))) (q (q (w 0x2a74450853b02c9 0x2448881611aa6 0x1c74021858b03e2 0x2600380050026) (w 0x374c58686dd17c9 0x1dec4f387ff0d4a 0x12c4438828d052a 0x10c4ef84870432)) (q (w 0x4001800d00ee 0x1aac50d81ca802f 0x5bc08886db019e 0x23cc00b891109ce) (w 0x234c3ed80770112 0x277c24389890012 0x3400180050086 0x312c5cd40098002)))) (q (q (q (w 0x2b4c43580f70f4a 0x121c20687211886 0x342fa80770cae 0x3bc43f440178006) (w 0x22bc1ae801708de 0x269c4f589e708a6 0x277c03b80a105fe 0x3400180130086)) (q (w 0x1b6a009c001000e 0x44c5db85810966 0x4c3528dd31436 0x1dc05080cd087a) (w 0xa40be84c511a6 0x10c00289df0012 0x260068001000e 0x374c36e803317c1))) (w 0x54420289e70d4a 0x10c4ef8487088a 0x4e000800d0006 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,229),(1,84),(2,2031840),(3,213),(4,2031831),(5,14631420108),(6,40),(7,569517102391850372739986268185),(8,138553498730520),(9,136345280765983),(10,1116993323439169623),(12,981872140478455944),(14,8377170021389227900709825325490214),(15,9150296695277598728217),(16,10537345173),(17,15101280465),(19,7895661374394757095449),(20,1499169),(22,10537312390),(23,963886876812312661),(24,74961702814827056283787293),(29,1040455222873546887),(33,121),(34,67705675501922329349529608),(35,3726625131399791976468),(37,117655797940248),(41,69520577224711166858862737),(42,4381532852078096441550818010128425),(43,15436669071),(49,11544027293),(53,136903559970901),(56,31433842382079911780319249),(62,8043573129395905331336),(68,382843353668198408),(71,16711868569),(74,123159664631832),(80,614082338309912830176374497288),(85,16980394199),(90,8194861038366854454673730475204630),(96,138555177050236),(98,8053940326),(99,1603406818850963541),(103,9798992004),(106,123707340349597),(108,463918593126686745),(113,1491011),(137,138000320405637),(151,1499315),(165,136901613240344),(172,101167016550548),(175,14362271799),(178,119860929085644),(192,12684877981),(194,1026874047126118425),(202,945840594210685075),(204,97317450653841),(225,16711876791),(226,986375740105851025),(243,138001058742420),(245,16711622839),(246,16711950489),(323,136904298913952),(371,1261055727171264537),(396,126458334470334),(434,12483698833),(464,1000349247847516409075345989670),(470,1396149973036613654),(474,15975159623997469229073),(560,8707709976289488240677),(600,2029313002488157380616),(610,1499308),(614,1819512527802261548),(620,9150598488138068492316),(627,1409183),(628,136904298946775),(720,16644751446),(765,15436906723),(877,1117016416471720056),(935,1823994134176776196),(959,3547417),(1004,3547447),(1005,1116994424628510761),(1016,3547457),(1057,3726625126451519864840),(1138,118761685328007),(1147,2040039),(1173,31133566403654604560826376),(1175,13208364209366676987945),(1186,83572547723273),(1190,33249260523579137388331049),(1272,463918594066292761),(1275,463926292795531305),(1285,1013428677374107793),(1293,1949907),(1350,3514709),(1385,27985092676),(1414,12101519014403300991001),(1418,1026920776303419446),(1480,136904768757975),(1485,10920940892388331929625),(1490,136904298913976),(1504,120410953269398),(1506,32644834507279762436161544),(1507,31435281358738545006813192),(1548,136904834859108),(1588,10330424401798923231249),(1636,7637744768021773295756),(1647,126458870603878),(1674,18858418261),(1677,30528587061574419771236372),(1696,131407277514886),(1704,1892571),(1769,2048231),(1843,136904298651801),(1898,10920940921525658525704),(1899,107598235323386772274356229),(1923,1433759),(1963,125359358976100),(1970,9150301217023463555192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753262 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x33c7b281c10329 0x286c6e9803b0226 0x1b6c4fb86ab13ce 0x277c009891100c6) (w 0x3400180210086 0xc423740138002 0x1a04364835106ca 0x1c1c38c843d0e46)) (q (w 0x1fc444480230e6a 0x2a346a886a51ba6 0x27dc2a989e7103e 0x277c243802f083a) (w 0xc00385a10086 0x374a00bc001001a 0x279c0788f0703ce 0x1f6c4f88d1b003e))) (q (q (w 0x5c26c801311a6 0x168400289df1312 0xc00680430012 0x1362009c001000e) (w 0x1c2d08015002e 0x5e68a82e6802b 0x1dc05080d51222 0x4c014801511a6)) (q (w 0x277c00280090b42 0x3400380010086 0x4dc42140058006 0x1624143857f041a) (w 0x26006800300ee 0x18434a84611255 0x27466480190016 0x2e00682370332)))) (q (q (q (w 0x7145e081710059 0x8dc0cc80530016 0x1e92005c4e70302 0x22a41ae8b9b15a6) (w 0x22402288eb0016 0x25fc2438657052a 0x61403b89cd139e 0x159404788f70022)) (q (w 0x2e000800d0006 0x440c280471399 0x7ac0ac80f10052 0x40068003025e) (w 0x2ac047800b098a 0x159400288f70bf6 0x10f402a400b8002 0x4600687351436))) (q (q (w 0x23b41ae810300e1 0x242c50582391156 0x306414a80770962 0x19140f689811196) (w 0x40068003041a 0xe844a282c28027 0xf4472874f00fa 0x4dc2bf80571a82)) (q (w 0x1f640638ed7075a 0x1e8c41e837b0a16 0x744a68165109e 0x1a7c35586bf125e) (w 0x1bcc14a801100aa 0xc6421e86450bea 0x460008003001a 0x22b4486877f18d1))))) (q (q (q (q (w 0x2c3412282391006 0x2404484a111de 0x44466848700ee 0x13a407181ed11ee) (w 0x7ac14385ef0026 0x342c48b91174a 0xed444f40118006 0x2f1412288030e42)) (q (w 0x22425088e1161a 0x2c542fa80770012 0x4c00889830296 0x30410685ef087a) (w 0x17ec05582870632 0x2e940f5858911ee 0x140058b910c8a 0x260008003001a))) (q (q (w 0x140048f5700d5 0x1aa005c0010006 0xc0028009012a 0x2c4f880268023) (w 0xc00680090022 0x2403588f719be 0x25f2005c003000a 0x16640e1898113ee)) (q (w 0x14004801102fe 0x1c00680030016 0x1ac47b8cdf0002 0x1e00180050012) (w 0x1bdc02580271381 0xc00680050012 0x27c4465400b8002 0x1447b89d903da)))) (q (q (q (w 0x34000800b000e 0x344fb80028023 0x2d2009c00b0022 0x1f4c3d28ed5099a) (w 0x41c254874f15a6 0x1dc68d8bc701ee 0x240af84870cae 0x31400883a701c6)) (q (w 0x7b446681490dee 0x1447b8013000e 0x46001800d0016 0x3c06a80d91215) (w 0x26040f58e671196 0x1c002800911ee 0x400680110016 0xc00589f70006))) (q (q (w 0x5c4864009801a 0x1dc04488ef01aa 0x260c0f688cd090e 0x2c008800913b2) (w 0xc003800511ee 0x1001a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h36 h41 h44 h58 h64 h100 h110 h111 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R u1 Z3 1),(R u1 Z3 1)⟩,Z767,(R u85 Z1487 85),(R Z2563 u58 58)⟩,⟨⟨Z179,Z3873,Z179,Z179⟩,Z926,Z1712,Z2753⟩,⟨⟨Z471,Z3967,Z471,Z471⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z566,Z4057,Z566,Z566⟩,(R u121 Z1268 121),(R (R Z2222 u111 111) u123 123),Z3445⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z787 32),Z1518,Z2612⟩,⟨⟨Z289,Z3904,Z289,Z289⟩,Z967,Z1765,(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z497,Z3990,Z497,Z497⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u64 Z3173 64)⟩,⟨⟨Z608,Z4091,Z608,Z608⟩,(R Z1338 u122 122),Z2276,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3780,(R u1 Z91 1),(R u1 Z91 1)⟩,Z814,(R u32 Z1556 32),(R Z2645 u123 123)⟩,⟨⟨(R Z349 u69 69),Z3926,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1013 u28 28),(R Z1815 u100 100),(R u120 Z2898 120)⟩,⟨⟨Z518,Z4011,Z518,Z518⟩,(R u85 Z1159 85),(R Z2059 u100 100),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨Z645,Z4125,Z645,Z645⟩,Z1375,(R u110 Z2367 110),Z3550⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,Z894,(R u64 (R u32 Z1610 32) 64),(R u120 Z2678 120)⟩,⟨⟨(R u65 Z434 65),Z3945,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1040,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121)⟩,⟨⟨Z545,Z4034,Z545,Z545⟩,Z1214,(R u110 Z2156 110),Z3345⟩,⟨⟨(R u110 Z710 110),Z4146,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1440,Z2400,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z775 u111 111),Z1500,Z2579⟩,⟨⟨(R Z190 u100 100),Z3878,(R Z190 u100 100),(R Z190 u100 100)⟩,Z932,(R u36 Z1727 36),(R Z2777 u56 56)⟩,⟨⟨Z475,Z3972,Z475,Z475⟩,(R u21 Z1081 21),(R u110 (R u101 Z1939 101) 110),(R u57 Z3111 57)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4062,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u121 Z1280 121),Z2255,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z791 32),Z1533,Z2617⟩,⟨⟨Z308,Z3909,Z308,Z308⟩,Z971,(R u36 Z1774 36),(R u120 Z2839 120)⟩,⟨⟨Z501,Z3996,Z501,Z501⟩,Z1129,Z2011,(R u110 Z3204 110)⟩,⟨⟨Z613,Z4098,Z613,Z613⟩,Z1355,(R u110 (R u101 Z2307 101) 110),Z3512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3786,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z824 u96 96),Z1565,(R u36 Z2650 36)⟩,⟨⟨Z378,Z3931,Z378,Z378⟩,Z1017,(R u36 Z1837 36),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z522,Z4017,Z522,Z522⟩,(R u85 Z1169 85),(R u121 Z2102 121),Z3321⟩,⟨⟨Z660,Z4130,Z660,Z660⟩,(R Z1391 u123 123),(R u110 Z2371 110),Z3566⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3841,(R u36 Z151 36),(R u36 Z151 36)⟩,Z899,(R u64 (R u32 Z1621 32) 64),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z447 65),Z3951,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1050 21),(R u101 Z1895 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z550,Z4040,Z550,Z550⟩,(R u120 Z1221 120),(R (R Z2191 u41 41) u44 44),Z3385⟩,⟨⟨Z724,Z4152,Z724,Z724⟩,(R Z1446 u96 96),(R (R Z2457 u44 44) u46 46),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,Z779,Z1510,(R Z2588 u122 122)⟩,⟨⟨Z261,Z3895,Z261,Z261⟩,Z943,Z1737,(R u120 Z2793 120)⟩,⟨⟨Z479,Z3978,Z479,Z479⟩,(R u21 Z1086 21),(R u37 Z1960 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z592,Z4083,Z592,Z592⟩,(R (R Z1310 u28 28) u58 58),Z2262,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z796 32),Z1545,Z2623⟩,⟨⟨Z331,Z3916,Z331,Z331⟩,Z982,Z1791,(R u127 Z2849 127)⟩,⟨⟨Z505,Z4000,Z505,Z505⟩,(R u21 Z1140 21),(R u36 Z2029 36),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z617,Z4115,Z617,Z617⟩,(R Z1364 u28 28),(R u101 Z2322 101),Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R u1 Z842 1) 21),(R u127 Z1595 127),(R u36 Z2657 36)⟩,⟨⟨Z402,Z3935,Z402,Z402⟩,Z1023,(R (R u36 Z1842 36) u44 44),(R u57 Z2920 57)⟩,⟨⟨Z531,Z4023,Z531,Z531⟩,Z1182,Z2117,Z3327⟩,⟨⟨(R Z670 u69 69),Z4135,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1423,(R u110 Z2375 110),Z3572⟩⟩,⟨⟨⟨Z158,Z3860,Z158,Z158⟩,Z906,Z1659,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z459,Z3955,Z459,Z459⟩,(R u85 Z1060 85),Z1905,(R u57 Z3013 57)⟩,⟨⟨Z556,Z4044,Z556,Z556⟩,Z1235,(R Z2196 u41 41),Z3401⟩,⟨⟨Z740,Z4159,Z740,Z740⟩,(R u21 Z1462 21),(R (R Z2486 u111 111) u128 128),Z3619⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,(R u32 Z783 32),(R u32 Z1514 32),(R Z2593 u122 122)⟩,⟨⟨Z284,Z3899,Z284,Z284⟩,Z954,(R Z1759 u100 100),Z2797⟩,⟨⟨Z489,Z3983,Z489,Z489⟩,(R u85 Z1105 85),(R u37 Z1972 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z597,Z4087,Z597,Z597⟩,(R (R Z1314 u28 28) u58 58),(R Z2271 u100 100),Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,Z807,(R Z1550 u96 96),Z2639⟩,⟨⟨Z336,Z3921,Z336,Z336⟩,Z988,Z1811,(R u120 Z2888 120)⟩,⟨⟨Z513,Z4004,Z513,Z513⟩,(R u21 Z1144 21),(R u120 Z2047 120),(R u64 Z3276 64)⟩,⟨⟨Z622,Z4119,Z622,Z622⟩,Z1368,(R u110 Z2361 110),Z3528⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R u65 Z868 65) 85),(R u127 Z1599 127),(R u36 Z2667 36)⟩,⟨⟨(R u1 Z408 1),Z3941,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1036,(R u37 Z1875 37),(R u57 Z2927 57)⟩,⟨⟨Z541,Z4027,Z541,Z541⟩,Z1194,(R (R (R Z2142 u41 41) u46 46) u58 58),Z3338⟩,⟨⟨(R Z697 u46 46),Z4141,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1430,Z2383,Z3579⟩⟩,⟨⟨⟨Z172,Z3864,Z172,Z172⟩,Z922,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z465,Z3962,Z465,Z465⟩,(R u85 Z1066 85),(R u37 Z1915 37),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨Z560,Z4052,Z560,Z560⟩,(R u57 Z1248 57),(R (R Z2217 u111 111) u123 123),Z3433⟩,⟨Z749,(R u85 Z1475 85),(R u121 Z2516 121),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3660,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z772 u111 111),(R u85 Z1490 85),(R Z2565 u58 58)⟩,⟨⟨Z181,Z3874,Z181,Z181⟩,Z927,(R u36 Z1723 36),Z2770⟩,⟨⟨Z472,Z3968,Z472,Z472⟩,(R u21 Z1078 21),(R u110 (R u101 Z1936 101) 110),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z567,Z4058,Z567,Z567⟩,(R u121 Z1271 121),Z2250,Z3447⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,Z788,Z1519,Z2613⟩,⟨⟨Z290,Z3905,Z290,Z290⟩,Z968,(R u36 Z1770 36),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z498,Z3991,Z498,Z498⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z610,Z4092,Z610,Z610⟩,(R Z1339 u122 122),(R u37 Z2290 37),Z3508⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3782,(R u1 Z92 1),(R u1 Z92 1)⟩,Z816,(R u32 Z1558 32),(R Z2646 u123 123)⟩,⟨⟨(R Z352 u69 69),Z3927,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1014 u28 28),(R u36 Z1822 36),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z519,Z4012,Z519,Z519⟩,(R u85 Z1166 85),(R u121 Z2093 121),Z3317⟩,⟨⟨Z647,Z4126,Z647,Z647⟩,Z1384,(R u110 Z2368 110),Z3559⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3833,(R u36 Z148 36),(R u36 Z148 36)⟩,Z896,(R u32 Z1614 32),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z437 65),Z3947,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1041,(R u101 Z1889 101),(R u121 Z2942 121)⟩,⟨⟨Z546,Z4036,Z546,Z546⟩,(R u120 Z1215 120),(R Z2167 u122 122),Z3372⟩,⟨⟨(R u110 Z713 110),Z4148,(R u110 Z713 110),(R u110 Z713 110)⟩,(R Z1441 u96 96),(R Z2406 u63 63),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z776 u111 111),(R u32 Z1501 32),Z2580⟩,⟨⟨(R Z191 u100 100),Z3881,(R Z191 u100 100),(R Z191 u100 100)⟩,Z933,(R u36 Z1728 36),(R u120 Z2790 120)⟩,⟨⟨Z476,Z3973,Z476,Z476⟩,(R u21 Z1082 21),(R u110 (R u101 Z1940 101) 110),(R u57 Z3112 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4063,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1282,Z2256,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,Z792,Z1536,Z2618⟩,⟨⟨Z309,Z3910,Z309,Z309⟩,Z972,(R u36 Z1775 36),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z502,Z3997,Z502,Z502⟩,(R u21 Z1130 21),(R u36 Z2016 36),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z614,Z4099,Z614,Z614⟩,Z1358,(R u110 (R u101 Z2310 101) 110),Z3514⟩⟩,⟨⟨⟨Z113,Z3789,Z113,Z113⟩,(R Z826 u96 96),(R Z1579 u63 63),Z2651⟩,⟨⟨Z386,Z3932,Z386,Z386⟩,Z1018,(R (R u36 Z1839 36) u44 44),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z524,Z4018,Z524,Z524⟩,(R u85 Z1170 85),(R u121 Z2106 121),Z3322⟩,⟨⟨(R Z666 u69 69),Z4131,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1392 u123 123),(R u110 Z2372 110),Z3568⟩⟩,⟨⟨⟨Z155,Z3854,Z155,Z155⟩,Z901,(R u64 (R u32 Z1622 32) 64),Z2688⟩,⟨⟨(R u65 Z449 65),Z3952,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1052 21),(R u101 Z1896 101),(R u57 Z3001 57)⟩,⟨⟨Z551,Z4041,Z551,Z551⟩,(R u120 Z1224 120),(R (R Z2192 u41 41) u44 44),Z3393⟩,⟨⟨Z731,Z4156,Z731,Z731⟩,Z1447,(R u110 Z2472 110),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z780 32),(R u32 Z1511 32),(R Z2589 u122 122)⟩,⟨⟨Z262,Z3896,Z262,Z262⟩,Z944,Z1755,(R u120 Z2794 120)⟩,⟨⟨Z480,Z3979,Z480,Z480⟩,Z1102,(R u37 Z1962 37),(R u121 Z3137 121)⟩,⟨⟨Z594,Z4084,Z594,Z594⟩,(R (R Z1311 u28 28) u58 58),Z2265,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z797 32),Z1546,Z2626⟩,⟨⟨Z333,Z3918,Z333,Z333⟩,Z983,Z1808,(R u127 Z2850 127)⟩,⟨⟨Z506,Z4001,Z506,Z506⟩,(R u21 Z1141 21),(R Z2035 u56 56),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,(R Z1365 u28 28),(R u110 Z2356 110),Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R u1 Z847 1) 21),Z1596,(R u36 Z2661 36)⟩,⟨⟨Z403,Z3937,Z403,Z403⟩,Z1024,(R (R u36 Z1843 36) u44 44),(R u57 Z2922 57)⟩,⟨⟨Z532,Z4024,Z532,Z532⟩,(R u32 Z1187 32),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3328⟩,⟨⟨Z671,Z4136,Z671,Z671⟩,Z1424,(R u110 Z2377 110),Z3574⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3861,(R u36 Z159 36),(R u36 Z159 36)⟩,Z908,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z460,Z3958,Z460,Z460⟩,(R u85 Z1061 85),(R u37 Z1906 37),(R u57 Z3014 57)⟩,⟨⟨Z557,Z4047,Z557,Z557⟩,(R u57 Z1239 57),Z2200,Z3412⟩,⟨⟨Z743,Z4165,Z743,Z743⟩,(R u21 Z1464 21),Z2488,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,Z784,(R u32 Z1515 32),Z2594⟩,⟨⟨Z285,Z3900,Z285,Z285⟩,Z956,(R Z1760 u100 100),Z2798⟩,⟨⟨Z491,Z3984,Z491,Z491⟩,(R u85 Z1106 85),(R u101 Z1985 101),(R u121 Z3150 121)⟩,⟨⟨Z600,Z4088,Z600,Z600⟩,Z1325,(R Z2273 u100 100),Z3500⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,Z808,(R Z1552 u96 96),(R Z2641 u123 123)⟩,⟨⟨Z344,Z3922,Z344,Z344⟩,Z989,(R Z1812 u100 100),(R u120 Z2889 120)⟩,⟨⟨Z515,Z4006,Z515,Z515⟩,Z1154,(R u120 Z2051 120),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R Z640 u5 5),Z4121,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1370,(R u110 Z2362 110),Z3543⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R u65 Z873 65) 85),(R Z1600 u96 96),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z414 1),Z3942,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1037,(R u37 Z1879 37),(R (R u57 (R Z2929 u41 41) 57) u58 58)⟩,⟨⟨Z542,Z4028,Z542,Z542⟩,(R u32 Z1196 32),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3339⟩,⟨⟨(R u110 Z704 110),Z4142,(R u110 Z704 110),(R u110 Z704 110)⟩,Z1434,Z2387,Z3589⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,Z923,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z466,Z3963,Z466,Z466⟩,(R u85 Z1069 85),(R Z1931 u46 46),Z3098⟩,⟨⟨Z562,Z4054,Z562,Z562⟩,(R u57 Z1251 57),(R (R Z2219 u111 111) u123 123),Z3436⟩,⟨Z753,(R u85 Z1481 85),Z2537,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z773 u111 111),(R u85 Z1493 85),(R Z2567 u58 58)⟩,⟨⟨Z184,Z3875,Z184,Z184⟩,Z929,(R u36 Z1724 36),Z2771⟩,⟨⟨Z473,Z3970,Z473,Z473⟩,(R u21 Z1079 21),(R u101 Z1937 101),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R Z586 u28 28),Z4059,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u121 Z1274 121),Z2252,Z3452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z789 32),Z1525,Z2615⟩,⟨⟨Z300,Z3907,Z300,Z300⟩,Z969,(R u36 Z1771 36),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z499,Z3992,Z499,Z499⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z3193⟩,⟨⟨Z611,Z4093,Z611,Z611⟩,(R Z1340 u122 122),(R u37 Z2291 37),Z3509⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3783,(R u1 Z102 1),(R u1 Z102 1)⟩,Z818,(R u32 Z1559 32),Z2647⟩,⟨⟨Z365,Z3929,Z365,Z365⟩,(R Z1015 u28 28),(R u36 Z1828 36),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z520,Z4013,Z520,Z520⟩,(R u85 Z1167 85),(R u121 Z2096 121),Z3318⟩,⟨⟨Z648,Z4127,Z648,Z648⟩,(R Z1389 u123 123),(R u110 Z2369 110),Z3563⟩⟩,⟨⟨⟨Z149,Z3835,Z149,Z149⟩,Z897,(R u64 (R u32 Z1615 32) 64),Z2682⟩,⟨⟨(R u65 Z441 65),Z3948,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1044 21),(R u101 Z1890 101),(R u121 Z2943 121)⟩,⟨⟨Z547,Z4037,Z547,Z547⟩,(R u120 Z1218 120),Z2170,Z3373⟩,⟨⟨(R u110 Z716 110),Z4149,(R u110 Z716 110),(R u110 Z716 110)⟩,(R Z1442 u96 96),Z2435,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,Z777,(R u32 Z1504 32),Z2583⟩,⟨⟨Z247,Z3887,Z247,Z247⟩,Z936,Z1729,(R u120 Z2791 120)⟩,⟨⟨Z477,Z3974,Z477,Z477⟩,(R u21 Z1083 21),Z1958,(R u57 Z3124 57)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4081,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1288,Z2259,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z793 32),Z1543,Z2619⟩,⟨⟨Z320,Z3911,Z320,Z320⟩,Z979,Z1782,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z503,Z3998,Z503,Z503⟩,(R u21 Z1131 21),(R u36 Z2022 36),(R u127 Z3252 127)⟩,⟨⟨Z615,Z4100,Z615,Z615⟩,(R Z1362 u28 28),(R u110 (R u101 Z2311 101) 110),Z3515⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3791,(R u65 Z115 65),(R u65 Z115 65)⟩,Z830,Z1591,(R u36 Z2655 36)⟩,⟨⟨Z400,Z3933,Z400,Z400⟩,Z1019,(R (R u36 Z1840 36) u44 44),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z528,Z4020,Z528,Z528⟩,(R u85 Z1171 85),(R u121 Z2109 121),Z3323⟩,⟨⟨(R Z668 u69 69),Z4133,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1393 u123 123),(R u110 Z2373 110),Z3569⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3858,(R u36 Z156 36),(R u36 Z156 36)⟩,Z903,(R u64 (R u32 Z1626 32) 64),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z450 65),Z3953,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1057 21),(R u101 Z1898 101),(R u57 Z3002 57)⟩,⟨⟨Z554,Z4042,Z554,Z554⟩,(R u120 Z1227 120),(R (R Z2193 u41 41) u44 44),Z3395⟩,⟨⟨Z736,Z4157,Z736,Z736⟩,(R u21 Z1449 21),(R u110 Z2474 110),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,Z781,(R u32 Z1512 32),(R Z2591 u122 122)⟩,⟨⟨(R Z270 u5 5),Z3897,(R Z270 u5 5),(R Z270 u5 5)⟩,Z945,Z1757,(R u120 Z2795 120)⟩,⟨⟨Z486,Z3981,Z486,Z486⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R u121 Z3138 121)⟩,⟨⟨Z595,Z4085,Z595,Z595⟩,(R (R Z1312 u28 28) u58 58),Z2268,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,Z804,(R Z1547 u96 96),Z2630⟩,⟨⟨Z334,Z3919,Z334,Z334⟩,Z984,Z1809,(R u127 Z2852 127)⟩,⟨⟨Z507,Z4002,Z507,Z507⟩,(R u21 Z1142 21),(R u120 Z2045 120),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z619,Z4117,Z619,Z619⟩,(R Z1366 u28 28),(R u110 Z2358 110),Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R u1 Z849 1) 21),(R u127 Z1597 127),Z2662⟩,⟨⟨Z404,Z3938,Z404,Z404⟩,Z1025,(R (R u36 Z1844 36) u44 44),(R u57 Z2923 57)⟩,⟨⟨Z533,Z4025,Z533,Z533⟩,(R u32 Z1190 32),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3331⟩,⟨⟨(R Z694 u46 46),Z4138,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1428,(R u110 Z2379 110),Z3577⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3862,(R u36 Z160 36),(R u36 Z160 36)⟩,Z920,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z462,Z3959,Z462,Z462⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R u57 Z3015 57)⟩,⟨⟨Z558,Z4048,Z558,Z558⟩,(R u57 Z1242 57),Z2205,Z3424⟩,⟨Z744,(R u21 Z1467 21),(R u57 Z2490 57),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z785 32),(R u32 Z1516 32),Z2604⟩,⟨⟨Z287,Z3901,Z287,Z287⟩,Z957,(R Z1761 u100 100),Z2804⟩,⟨⟨Z495,Z3985,Z495,Z495⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z3158⟩,⟨⟨Z601,Z4089,Z601,Z601⟩,(R Z1336 u122 122),(R Z2274 u100 100),Z3501⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,Z810,Z1553,(R Z2642 u123 123)⟩,⟨⟨Z346,Z3923,Z346,Z346⟩,Z992,(R Z1813 u100 100),(R u120 Z2891 120)⟩,⟨⟨Z516,Z4007,Z516,Z516⟩,(R u85 Z1156 85),(R u120 Z2053 120),(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R Z642 u5 5),Z4122,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1372,(R u110 Z2365 110),Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R u65 Z875 65) 85),(R u32 Z1608 32),Z2675⟩,⟨⟨(R u1 Z417 1),Z3943,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1038,(R u37 Z1880 37),(R u121 Z2939 121)⟩,⟨⟨Z543,Z4031,Z543,Z543⟩,(R u32 Z1199 32),(R u110 Z2144 110),Z3340⟩,⟨⟨(R u110 Z706 110),Z4143,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1435,Z2389,Z3591⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,Z924,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z469,Z3964,Z469,Z469⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z564,Z4055,Z564,Z564⟩,Z1256,(R Z2220 u123 123),Z3437⟩,⟨Z756,(R u85 Z1482 85),Z2541,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z774 u111 111),Z1496,Z2570⟩,⟨⟨(R Z189 u100 100),Z3876,(R Z189 u100 100),(R Z189 u100 100)⟩,Z930,(R u36 Z1726 36),(R Z2776 u56 56)⟩,⟨⟨Z474,Z3971,Z474,Z474⟩,(R u21 Z1080 21),(R u101 Z1938 101),Z3105⟩,⟨⟨(R Z587 u44 44),Z4060,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u121 Z1277 121),Z2253,Z3454⟩⟩,⟨⟨⟨Z61,Z3722,Z61,Z61⟩,Z790,Z1532,Z2616⟩,⟨⟨Z305,Z3908,Z305,Z305⟩,Z970,(R u36 Z1773 36),(R u120 Z2838 120)⟩,⟨⟨Z500,Z3995,Z500,Z500⟩,Z1128,(R Z2009 u111 111),(R u110 Z3194 110)⟩,⟨⟨Z612,Z4097,Z612,Z612⟩,Z1341,(R u37 Z2296 37),Z3510⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3784,(R u1 Z103 1),(R u1 Z103 1)⟩,Z821,(R u32 Z1561 32),Z2649⟩,⟨⟨Z374,Z3930,Z374,Z374⟩,Z1016,(R u36 Z1834 36),(R u120 Z2908 120)⟩,⟨⟨Z521,Z4014,Z521,Z521⟩,(R u85 Z1168 85),(R u121 Z2100 121),Z3319⟩,⟨⟨Z654,Z4128,Z654,Z654⟩,(R Z1390 u123 123),(R u110 Z2370 110),Z3564⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3840,(R u36 Z150 36),(R u36 Z150 36)⟩,Z898,(R u64 (R u32 Z1616 32) 64),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z443 65),Z3950,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1046 21),(R u101 Z1894 101),(R u121 Z2944 121)⟩,⟨⟨Z548,Z4039,Z548,Z548⟩,Z1220,Z2188,Z3375⟩,⟨⟨Z718,Z4151,Z718,Z718⟩,(R Z1445 u96 96),(R u64 Z2443 64),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,Z778,Z1507,Z2586⟩,⟨⟨Z258,Z3892,Z258,Z258⟩,Z941,Z1732,(R u120 Z2792 120)⟩,⟨⟨Z478,Z3975,Z478,Z478⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R Z3129 u63 63)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4082,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1296,Z2261,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z794 32),Z1544,Z2620⟩,⟨⟨(R Z326 u5 5),Z3915,(R Z326 u5 5),(R Z326 u5 5)⟩,Z980,Z1785,(R u120 Z2842 120)⟩,⟨⟨Z504,Z3999,Z504,Z504⟩,(R u21 Z1133 21),(R u36 Z2024 36),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z616,Z4114,Z616,Z616⟩,(R Z1363 u28 28),(R u101 Z2320 101),Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R u1 Z836 1) 21),(R u127 Z1592 127),Z2656⟩,⟨⟨Z401,Z3934,Z401,Z401⟩,Z1020,(R u36 Z1841 36),(R u57 Z2919 57)⟩,⟨⟨Z530,Z4021,Z530,Z530⟩,Z1180,Z2112,Z3325⟩,⟨⟨(R Z669 u69 69),Z4134,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1422,(R u110 Z2374 110),Z3570⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3859,(R u36 Z157 36),(R u36 Z157 36)⟩,Z904,(R u32 (R Z1627 u28 28) 32),(R Z2697 u100 100)⟩,⟨⟨Z455,Z3954,Z455,Z455⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3003 57)⟩,⟨⟨Z555,Z4043,Z555,Z555⟩,(R Z1229 u96 96),(R (R Z2194 u41 41) u44 44),Z3399⟩,⟨⟨Z737,Z4158,Z737,Z737⟩,(R u21 Z1452 21),(R u110 Z2476 110),Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z782,(R u32 Z1513 32),(R Z2592 u122 122)⟩,⟨⟨(R Z271 u5 5),Z3898,(R Z271 u5 5),(R Z271 u5 5)⟩,Z946,Z1758,Z2796⟩,⟨⟨Z488,Z3982,Z488,Z488⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z596,Z4086,Z596,Z596⟩,(R Z1313 u58 58),(R Z2270 u100 100),Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,Z805,(R Z1549 u96 96),Z2636⟩,⟨⟨Z335,Z3920,Z335,Z335⟩,Z985,Z1810,(R u120 Z2886 120)⟩,⟨⟨Z512,Z4003,Z512,Z512⟩,(R u21 Z1143 21),Z2046,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z621,Z4118,Z621,Z621⟩,Z1367,(R u110 Z2359 110),Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R u65 Z862 65) 85),(R u127 Z1598 127),(R u36 Z2663 36)⟩,⟨⟨Z405,Z3940,Z405,Z405⟩,Z1035,(R u37 Z1873 37),(R u57 Z2925 57)⟩,⟨⟨Z539,Z4026,Z539,Z539⟩,(R u32 Z1193 32),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3337⟩,⟨⟨(R Z695 u46 46),Z4139,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1429,(R u110 Z2380 110),Z3578⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3863,(R u36 Z161 36),(R u36 Z161 36)⟩,Z921,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z463,Z3961,Z463,Z463⟩,(R u85 Z1064 85),(R u37 Z1911 37),Z3052⟩,⟨⟨Z559,Z4051,Z559,Z559⟩,(R u57 Z1245 57),Z2211,Z3432⟩,⟨Z747,Z1470,Z2511,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,Z786,Z1517,Z2607⟩,⟨⟨Z288,Z3902,Z288,Z288⟩,Z962,(R Z1762 u100 100),Z2806⟩,⟨⟨Z496,Z3986,Z496,Z496⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R u64 Z3160 64)⟩,⟨⟨Z603,Z4090,Z603,Z603⟩,(R Z1337 u122 122),(R Z2275 u100 100),Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3776,(R u1 Z90 1),(R u1 Z90 1)⟩,Z812,(R u32 Z1554 32),(R Z2644 u123 123)⟩,⟨⟨(R Z347 u69 69),Z3924,(R Z347 u69 69),(R Z347 u69 69)⟩,(R Z1011 u28 28),(R Z1814 u100 100),(R u120 Z2892 120)⟩,⟨⟨Z517,Z4008,Z517,Z517⟩,(R u85 Z1157 85),(R u120 Z2057 120),(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R Z644 u5 5),Z4124,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1373,(R u110 Z2366 110),Z3547⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,Z883,(R u32 Z1609 32),Z2677⟩,⟨⟨(R Z429 u41 41),Z3944,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1039,(R u37 Z1885 37),(R u121 Z2940 121)⟩,⟨⟨Z544,Z4032,Z544,Z544⟩,(R Z1205 u56 56),(R u110 Z2154 110),Z3341⟩,⟨⟨(R u110 Z707 110),Z4145,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1436,Z2395,Z3596⟩⟩,⟨⟨⟨Z178,Z3872,Z178,Z178⟩,Z925,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z470,Z3965,Z470,Z470⟩,Z1076,(R u110 (R u101 Z1933 101) 110),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z565,Z4056,Z565,Z565⟩,(R u121 Z1265 121),(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨Z762,(R u85 Z1484 85),(R Z2562 u58 58),Z3656⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
