import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2503713 : Store4 := (node (node (node (node (node (lf 2113542) (lf 56630687883271) (lf 3195163) (lf 2113542)) (node (lf 18925436955) (lf 101553310987325458780586000) (lf 100066832859176) (lf 18925436955)) (node (lf 11879686309) (lf 140202833862871) (lf 11879686309) (lf 11879686309)) (node (lf 4228358203) (lf 140203773452495) (lf 4228358203) (lf 4228358203))) (node (node (lf 1188972292932182022) (lf 8560262138234951729288) (lf 3277117) (lf 1188972292932182022)) (node (lf 12953329809) (lf 761925) (lf 139650862661696) (lf 12953329809)) (node (lf 16040452263) (lf 9445746397716005191840) (lf 16040452263) (lf 16040452263)) (node (lf 12953559213) (lf 811091) (lf 12953559213) (lf 12953559213))) (node (node (lf 147339658756109) (lf 14832771277) (lf 3342685) (lf 147339658756109)) (node (lf 127005875314855) (lf 15101272265) (lf 127005875314855) (lf 127005875314855)) (node (lf 91882494649641645491191824) (lf 60480052543526) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 140200686117047) (lf 141304358756543) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1237015) (lf 14966972615) (lf 1179664) (lf 1237015)) (node (lf 483373) (lf 1843421) (lf 483373) (lf 483373)) (node (lf 4026941476) (lf 16175177901) (lf 4026941476) (lf 4026941476)) (node (lf 9445602264933595545760) (lf 3162371) (lf 9445602264933595545760) (lf 9445602264933595545760)))) (node (node (node (lf 1543577607) (lf 127008023060679) (lf 3309863) (lf 1543577607)) (node (lf 120957017735308) (lf 132506252353743) (lf 139649252048936) (lf 120957017735308)) (node (lf 3288719399) (lf 1843297) (lf 3288719399) (lf 3288719399)) (node (lf 4501284810151336230938) (lf 62129722499121) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 11342520455) (lf 745551) (lf 3350935) (lf 11342520455)) (node (lf 335909) (lf 51682885648454) (lf 131954818023496) (lf 335909)) (node (lf 35737416622121) (lf 843875) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738356244535) (lf 8523833403) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 13758505101) (lf 5436465223) (lf 3342687) (lf 13758505101)) (node (lf 1384489) (lf 8255168603) (lf 1384489) (lf 1384489)) (node (lf 106114751766697) (lf 1071984270166769830) (lf 106114751766697) (lf 106114751766697)) (node (lf 864796144299327662) (lf 140754602934462) (lf 864796144299327662) (lf 864796144299327662))) (node (node (lf 14429642899) (lf 1712209) (lf 126453501706256) (lf 14429642899)) (node (lf 1532077) (lf 69825498701915) (lf 1532077) (lf 1532077)) (node (lf 34088551858198) (lf 1957999) (lf 34088551858198) (lf 34088551858198)) (node (lf 1613893) (lf 3252619) (lf 1613893) (lf 1613893)))) (node (node (node (lf 4764917767) (lf 1035941177416278150) (lf 3244331) (lf 4764917767)) (node (lf 53330676293649) (lf 132505178579145) (lf 123157516910646) (lf 53330676293649)) (node (lf 3154436111) (lf 53332555735073) (lf 3154436111) (lf 3154436111)) (node (lf 1548349) (lf 62129655382064) (lf 1548349) (lf 1548349))) (node (node (lf 110510650499205) (lf 14631420108) (lf 3162443) (lf 110510650499205)) (node (lf 56628003282983) (lf 122060287959238) (lf 131955757547606) (lf 56628003282983)) (node (lf 35737416605737) (lf 7248560196) (lf 35737416605737) (lf 35737416605737)) (node (lf 69823350956079) (lf 2089087) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 26940249612297) (lf 7449731143) (lf 3211631) (lf 26940249612297)) (node (lf 22542538801160) (lf 1810525) (lf 22542538801160) (lf 22542538801160)) (node (lf 106114751733905) (lf 132506789404841) (lf 106114751733905) (lf 106114751733905)) (node (lf 35738221944865) (lf 17249067201) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 118209782145159) (lf 53331750412305) (lf 1490998) (lf 118209782145159)) (node (lf 4094042157) (lf 69825364451415) (lf 4094042157) (lf 4094042157)) (node (lf 104465954168982) (lf 69826572574799) (lf 104465954168982) (lf 104465954168982)) (node (lf 1630279) (lf 3350935) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13356032135) (lf 40136872591368) (lf 3178801) (lf 13356032135)) (node (lf 1319057) (lf 8855378520966094717072) (lf 109964048269376) (lf 1319057)) (node (lf 4058562945784431820814) (lf 53332622835744) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 12953559227) (lf 9445818464106941382832) (lf 12953559227) (lf 12953559227))) (node (node (lf 13490069641) (lf 6241755205) (lf 3293515) (lf 13490069641)) (node (lf 56628540203047) (lf 122060220711062) (lf 139653010145376) (lf 56628540203047)) (node (lf 62126769446953) (lf 1892455) (lf 62126769446953) (lf 62126769446953)) (node (lf 11732696719070832541742) (lf 69827176546366) (lf 11732696719070832541742) (lf 11732696719070832541742))) (node (node (lf 6493974569610265067656) (lf 7449731087) (lf 3252619) (lf 6493974569610265067656)) (node (lf 6789194545579406164104) (lf 15101305051) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 450611) (lf 7584194637) (lf 450611) (lf 450611)) (node (lf 35738154827808) (lf 17248952545) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 118759605141654) (lf 62128917192777) (lf 1835104) (lf 118759605141654)) (node (lf 7315234853) (lf 12913288357382577635406) (lf 7315234853) (lf 7315234853)) (node (lf 12953526455) (lf 140203907735783) (lf 12953526455) (lf 12953526455)) (node (lf 56630687899719) (lf 3244301) (lf 56630687899719) (lf 56630687899719))))) (node (node (node (node (lf 1106053) (lf 12027736546106405347334) (lf 3178785) (lf 1106053)) (node (lf 12550627475) (lf 101553901283135817486237712) (lf 105564391079976) (lf 12550627475)) (node (lf 12685025453) (lf 140202699612375) (lf 12685025453) (lf 12685025453)) (node (lf 4094124083) (lf 140203773452463) (lf 4094124083) (lf 4094124083))) (node (node (lf 1188989885118226438) (lf 8560262142083443769480) (lf 3211583) (lf 1188989885118226438)) (node (lf 15101075617) (lf 6174687300) (lf 117661166649416) (lf 15101075617)) (node (lf 16040583343) (lf 9445746397716005126304) (lf 16040583343) (lf 16040583343)) (node (lf 1581245) (lf 811059) (lf 1581245) (lf 1581245))) (node (node (lf 9731940485) (lf 15906513101) (lf 3211615) (lf 9731940485)) (node (lf 127005875364007) (lf 123159866687688) (lf 127005875364007) (lf 127005875364007)) (node (lf 106114751783081) (lf 56631426072614) (lf 106114751783081) (lf 106114751783081)) (node (lf 140200686117039) (lf 140203773386943) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 47832446984199) (lf 16040714439) (lf 105562780467216) (lf 47832446984199)) (node (lf 483375) (lf 1810637) (lf 483375) (lf 483375)) (node (lf 1499191) (lf 132507057627309) (lf 1499191) (lf 1499191)) (node (lf 9445602264933595480224) (lf 3187075) (lf 9445602264933595480224) (lf 9445602264933595480224)))) (node (node (node (lf 2617319431) (lf 118210990497927) (lf 3326247) (lf 2617319431)) (node (lf 120958896832666) (lf 123709085573265) (lf 105565330604086) (lf 120958896832666)) (node (lf 4228259887) (lf 53332690051153) (lf 4228259887) (lf 4228259887)) (node (lf 12819341499) (lf 62129789829200) (lf 12819341499) (lf 12819341499))) (node (node (lf 13490004103) (lf 181425459019852) (lf 3211591) (lf 13490004103)) (node (lf 368677) (lf 51682885648406) (lf 139651399532616) (lf 368677)) (node (lf 26941189333009) (lf 7315677253) (lf 26941189333009) (lf 26941189333009)) (node (lf 69823350956091) (lf 8255135803) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1216014783430647814) (lf 6376005711) (lf 3178861) (lf 1216014783430647814)) (node (lf 26940786663461) (lf 6376087579) (lf 26940786663461) (lf 26940786663461)) (node (lf 97318390276241) (lf 127558852591782) (lf 97318390276241) (lf 97318390276241)) (node (lf 1581121) (lf 140203706269886) (lf 1581121) (lf 1581121))) (node (node (lf 14429642887) (lf 53331750412361) (lf 131951059927056) (lf 14429642887)) (node (lf 12483674284) (lf 53332690001999) (lf 12483674284) (lf 12483674284)) (node (lf 30239925518358) (lf 69826572574823) (lf 30239925518358) (lf 30239925518358)) (node (lf 5167980613) (lf 3260675) (lf 5167980613) (lf 5167980613)))) (node (node (node (lf 4765048839) (lf 44535120453701) (lf 3260715) (lf 4765048839)) (node (lf 158333969637392) (lf 132505178579089) (lf 126456051843126) (lf 158333969637392)) (node (lf 7449468967) (lf 53332622934096) (lf 7449468967) (lf 7449468967)) (node (lf 4362575931) (lf 132507192107217) (lf 4362575931) (lf 4362575931))) (node (node (lf 11342520453) (lf 5436448837) (lf 3195211) (lf 11342520453)) (node (lf 30239321546759) (lf 999917878962077846) (lf 139652339056726) (lf 30239321546759)) (node (lf 26941055115281) (lf 7248560164) (lf 26941055115281) (lf 26941055115281)) (node (lf 69823216705591) (lf 69827243532351) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 2951623176328392572936) (lf 5302181903) (lf 3285391) (lf 2951623176328392572936)) (node (lf 26391030841352) (lf 6510321755) (lf 26391030841352) (lf 26391030841352)) (node (lf 132504104607913) (lf 128108608430249) (lf 132504104607913) (lf 132504104607913)) (node (lf 35738289143856) (lf 141304358904033) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 12416458903) (lf 53331750395977) (lf 1572928) (lf 12416458903)) (node (lf 7315267629) (lf 69825364418639) (lf 7315267629) (lf 7315267629)) (node (lf 101167352037526) (lf 69826572574767) (lf 101167352037526) (lf 101167352037526)) (node (lf 47834058006599) (lf 3178761) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 1122313) (lf 43985364631560) (lf 3244337) (lf 1122313)) (node (lf 1581217) (lf 712787) (lf 117660629778496) (lf 1581217)) (node (lf 12819243183) (lf 53332488618016) (lf 12819243183) (lf 12819243183)) (node (lf 12953559227) (lf 1007715) (lf 12953559227) (lf 12953559227))) (node (node (lf 13490266249) (lf 7315628109) (lf 3342667) (lf 13490266249)) (node (lf 56628540137479) (lf 123709622509769) (lf 131956831289446) (lf 56628540137479)) (node (lf 62125695639569) (lf 56631493189671) (lf 62125695639569) (lf 62125695639569)) (node (lf 106115691405495) (lf 69827176415294) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 7674566190327676371080) (lf 14027448519) (lf 3187075) (lf 7674566190327676371080)) (node (lf 8560118005452542083208) (lf 1810651) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 483379) (lf 7584194605) (lf 483379) (lf 483379)) (node (lf 106115691421873) (lf 17248952513) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 118759605059720) (lf 53331750363153) (lf 1884262) (lf 118759605059720)) (node (lf 4094009357) (lf 123710025195735) (lf 4094009357) (lf 4094009357)) (node (lf 12416639145) (lf 132507192058031) (lf 12416639145) (lf 12416639145)) (node (lf 47833655336967) (lf 3211535) (lf 47833655336967) (lf 47833655336967))))) (node (node (node (node (lf 9798992004) (lf 12027736550504854511622) (lf 3244321) (lf 9798992004)) (node (lf 14698373275) (lf 123709085573321) (lf 109962437656616) (lf 14698373275)) (node (lf 15906218125) (lf 140202699579599) (lf 15906218125) (lf 15906218125)) (node (lf 8254890043) (lf 1080995317645164718) (lf 8254890043) (lf 8254890043))) (node (node (lf 1188989886728839174) (lf 647245) (lf 3309887) (lf 1188989886728839174)) (node (lf 1351717) (lf 1761367) (lf 123158724870216) (lf 1351717)) (node (lf 16040452239) (lf 9445746397715736690848) (lf 16040452239) (lf 16040452239)) (node (lf 1548461) (lf 67076786634802) (lf 1548461) (lf 1548461))) (node (node (lf 95117487743109) (lf 15906480269) (lf 3293535) (lf 95117487743109)) (node (lf 127005875298439) (lf 1794139) (lf 127005875298439) (lf 127005875298439)) (node (lf 106114751783057) (lf 130857454854342) (lf 106114751783057) (lf 106114751783057)) (node (lf 140200551866551) (lf 140754603065566) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 152835740327942) (lf 16040845519) (lf 109960827043856) (lf 152835740327942)) (node (lf 163831125229612) (lf 1826911) (lf 163831125229612) (lf 163831125229612)) (node (lf 34638307581975) (lf 15906480301) (lf 34638307581975) (lf 34638307581975)) (node (lf 9445602264933327044768) (lf 3195139) (lf 9445602264933327044768) (lf 9445602264933327044768)))) (node (node (node (lf 4764803079) (lf 127008023044231) (lf 3162411) (lf 4764803079)) (node (lf 120958896832652) (lf 132505178595473) (lf 109963377180726) (lf 120958896832652)) (node (lf 7449485359) (lf 53332690051105) (lf 7449485359) (lf 7449485359)) (node (lf 12685107355) (lf 62129789829168) (lf 12685107355) (lf 12685107355))) (node (node (lf 9731907717) (lf 1794253) (lf 3293511) (lf 9731907717)) (node (lf 1368103) (lf 47834259308566) (lf 123159664394326) (lf 1368103)) (node (lf 62125695688745) (lf 7315677221) (lf 62125695688745) (lf 62125695688745)) (node (lf 35738356211759) (lf 1702429936633724986) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 113261375774854) (lf 7449747535) (lf 3244397) (lf 113261375774854)) (node (lf 26940786663433) (lf 14967070875) (lf 26940786663433) (lf 26940786663433)) (node (lf 106114751766673) (lf 1071984270166769830) (lf 106114751766673) (lf 106114751766673)) (node (lf 35738356260897) (lf 17249067249) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 14429905047) (lf 62127843434569) (lf 139647641436176) (lf 14429905047)) (node (lf 1417261) (lf 69825498701911) (lf 1417261) (lf 1417261)) (node (lf 855785096552431766) (lf 62129856897103) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 598085) (lf 3293443) (lf 598085) (lf 598085)))) (node (node (node (lf 13355786375) (lf 44535120453641) (lf 3309867) (lf 13355786375)) (node (lf 158336117121040) (lf 132506252353737) (lf 131953610063926) (lf 158336117121040)) (node (lf 4228243471) (lf 436900847076114464) (lf 4228243471) (lf 4228243471)) (node (lf 4362575917) (lf 9445818464107210014896) (lf 4362575917) (lf 4362575917))) (node (node (lf 13490004101) (lf 6241787981) (lf 3244363) (lf 13490004101)) (node (lf 56628540153895) (lf 122060287959190) (lf 126458870415456) (lf 56628540153895)) (node (lf 62126769446957) (lf 6577225764) (lf 62126769446957) (lf 62126769446957)) (node (lf 69823216672815) (lf 69826438225983) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 2951695233922430500872) (lf 7449862223) (lf 3309935) (lf 2951695233922430500872)) (node (lf 26391030824968) (lf 6510321741) (lf 26391030824968) (lf 26391030824968)) (node (lf 132503030800529) (lf 131957033337000) (lf 132503030800529) (lf 132503030800529)) (node (lf 35738289143840) (lf 141304358904001) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 101165808402568) (lf 62127843418185) (lf 1638472) (lf 101165808402568)) (node (lf 4094009381) (lf 12913153249393756520526) (lf 4094009381) (lf 4094009381)) (node (lf 104465886920854) (lf 13503521126143398363182) (lf 104465886920854) (lf 104465886920854)) (node (lf 56630151028807) (lf 3211529) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 40134925950983) (lf 43985364615176) (lf 3178813) (lf 40134925950983)) (node (lf 1843361) (lf 745555) (lf 123158187999296) (lf 1843361)) (node (lf 11879702671) (lf 9445746397716005191888) (lf 11879702671) (lf 11879702671)) (node (lf 1548475) (lf 1007699) (lf 1548475) (lf 1548475))) (node (node (lf 7379454313395251101828) (lf 6241755149) (lf 3342673) (lf 7379454313395251101828)) (node (lf 10847144907794660253702) (lf 15101272279) (lf 139653412798566) (lf 10847144907794660253702)) (node (lf 62126769446929) (lf 61029808136231) (lf 62126769446929) (lf 62126769446929)) (node (lf 140200686117051) (lf 69826371108926) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 7674638256168252833928) (lf 14966989007) (lf 3219847) (lf 7674638256168252833928)) (node (lf 8560118009301034123400) (lf 15101305037) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 3959873587) (lf 1639371844329504812) (lf 3959873587) (lf 3959873587)) (node (lf 141300197728433) (lf 17248821441) (lf 141300197728433) (lf 141300197728433))) (node (node (lf 972878685320429704) (lf 62128917192721) (lf 1966192) (lf 972878685320429704)) (node (lf 7315365933) (lf 140202833862875) (lf 7315365933) (lf 7315365933)) (node (lf 12953526441) (lf 140203907735759) (lf 12953526441) (lf 12953526441)) (node (lf 56629748359175) (lf 3244303) (lf 56629748359175) (lf 56629748359175))))) (node (node (node (node (lf 9463472261) (lf 118211393167559) (lf 3211559) (lf 9463472261)) (node (lf 119859250946194) (lf 114912858284177) (lf 123156577386536) (lf 119859250946194)) (node (lf 1433647) (lf 1144037465621479630) (lf 1433647) (lf 1433647)) (node (lf 8254906427) (lf 1974385) (lf 8254906427) (lf 8254906427))) (node (node (lf 9731907719) (lf 745549) (lf 3326271) (lf 9731907719)) (node (lf 3020234789) (lf 52232641372183) (lf 126457259802696) (lf 3020234789)) (node (lf 1450033) (lf 9445746396616225063072) (lf 1450033) (lf 1450033)) (node (lf 1564735) (lf 8523833435) (lf 1564735) (lf 1564735))) (node (node (lf 11611021453) (lf 1695823) (lf 3318163) (lf 11611021453)) (node (lf 1035923583082487942) (lf 6376104027) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132504104607919) (lf 130857454854310) (lf 132504104607919) (lf 132504104607919)) (node (lf 140200551833775) (lf 140754603065534) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 152837887811590) (lf 16040714383) (lf 117657408552976) (lf 152837887811590)) (node (lf 1433773) (lf 53332690034775) (lf 1433773) (lf 1433773)) (node (lf 34088551858214) (lf 131957301805228) (lf 34088551858214) (lf 34088551858214)) (node (lf 9445602263833815416992) (lf 3227907) (lf 9445602263833815416992) (lf 9445602263833815416992)))) (node (node (node (lf 2617434119) (lf 963883583378350214) (lf 3195179) (lf 2617434119)) (node (lf 1318945) (lf 123709085556937) (lf 117659958689846) (lf 1318945)) (node (lf 4228243495) (lf 53332689952801) (lf 4228243495) (lf 4228243495)) (node (lf 12819325083) (lf 62129789599792) (lf 12819325083) (lf 12819325083))) (node (node (lf 92918464454789) (lf 1794255) (lf 3342663) (lf 92918464454789)) (node (lf 30239724216359) (lf 122609976533143) (lf 126458199326806) (lf 30239724216359)) (node (lf 62126769446959) (lf 6644342821) (lf 62126769446959) (lf 62126769446959)) (node (lf 69823350956087) (lf 140753327849660) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1187857) (lf 6375989319) (lf 3342701) (lf 1187857)) (node (lf 26391030841380) (lf 122060556427418) (lf 26391030841380) (lf 26391030841380)) (node (lf 132504104607917) (lf 132506789404873) (lf 132504104607917) (lf 132504104607917)) (node (lf 35738356162593) (lf 17249067233) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 118209782145171) (lf 62128917192783) (lf 1376296) (lf 118209782145171)) (node (lf 3288703013) (lf 69825498701903) (lf 3288703013) (lf 3288703013)) (node (lf 104465954168998) (lf 62129856897071) (lf 104465954168998) (lf 104465954168998)) (node (lf 630853) (lf 3326211) (lf 630853) (lf 630853)))) (node (node (node (lf 13355901063) (lf 43985364631620) (lf 3326251) (lf 13355901063)) (node (lf 158336117375009) (lf 132506252353681) (lf 139650191573046) (lf 158336117375009)) (node (lf 7449600047) (lf 53332622934048) (lf 7449600047) (lf 7449600047)) (node (lf 1423172670715281452) (lf 9445818464107209818288) (lf 1423172670715281452) (lf 1423172670715281452))) (node (node (lf 11342585993) (lf 7315529805) (lf 3260747) (lf 11342585993)) (node (lf 56627600613383) (lf 118761685827734) (lf 131956428636256) (lf 56627600613383)) (node (lf 35737416572945) (lf 7248314404) (lf 35737416572945) (lf 35737416572945)) (node (lf 11732696719620923932718) (lf 69827176546398) (lf 11732696719620923932718) (lf 11732696719620923932718))) (node (node (lf 2951695242168969052172) (lf 6375989263) (lf 3342703) (lf 2951695242168969052172)) (node (lf 128105521225897) (lf 1567305453124927564) (lf 128105521225897) (lf 128105521225897)) (node (lf 132504104607889) (lf 1941613) (lf 132504104607889) (lf 132504104607889)) (node (lf 35738289045536) (lf 141304358772929) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 118757994446984) (lf 62128917192781) (lf 1753174) (lf 118757994446984)) (node (lf 3020201997) (lf 12913288357932669026382) (lf 3020201997) (lf 3020201997)) (node (lf 106115288719529) (lf 13503584176538181550126) (lf 106115288719529) (lf 106115288719529)) (node (lf 43435608825863) (lf 3178765) (lf 43435608825863) (lf 43435608825863)))) (node (node (node (lf 40134926016521) (lf 7969930299079227113608) (lf 3244349) (lf 40134926016521)) (node (lf 15101075617) (lf 761939) (lf 131954281152576) (lf 15101075617)) (node (lf 16040468655) (lf 8302034753247350751392) (lf 16040468655) (lf 16040468655)) (node (lf 12953559213) (lf 1007667) (lf 12953559213) (lf 12953559213))) (node (node (lf 147339658526733) (lf 14027432133) (lf 3277149) (lf 147339658526733)) (node (lf 127005338443943) (lf 14564384969) (lf 139654083887216) (lf 127005338443943)) (node (lf 91880723694654925561987088) (lf 60480052543558) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 106115691372719) (lf 572024230268092478) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 10335994003) (lf 14027448463) (lf 3309947) (lf 10335994003)) (node (lf 385069) (lf 15101305037) (lf 385069) (lf 385069)) (node (lf 499749) (lf 16175177933) (lf 499749) (lf 499749)) (node (lf 7121298999747529801888) (lf 1157564758318907584) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 118759605141640) (lf 101553901350691461298487368) (lf 2080894) (lf 118759605141640)) (node (lf 3984766962290204639244) (lf 123710025162959) (lf 3984766962290204639244) (lf 3984766962290204639244)) (node (lf 105565532897448) (lf 140203907735727) (lf 105565532897448) (lf 105565532897448)) (node (lf 56630687948871) (lf 3277079) (lf 56630687948871) (lf 56630687948871))))))
set_option maxRecDepth 65536 in
private def p2503713 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fe0ff82eb0551 0x3aa155c29b0555 0xac20dec1bd0386 0x4840ba44c1860a) (w 0x69407581c7078e 0x21a261c3af033a 0x21e044808d031a 0xaca044c15902d1)) (q (w 0xcfa0c6c2ff040e 0x117421944c58652 0x13261eb8320898f 0x122a265c3a10669) (w 0x1202241c48302f6 0x1206241817902fa 0xada241c1c102e1 0xe741db44cd8412))) (q (q (w 0xb0424e439d8552 0x117420044998932 0x133e04d84728803 0x11ba268c14901d5) (w 0x4440b344d382fa 0xa541934111822a 0x13560d381d6852b 0x8ac20a84470871)) (q (w 0x9641ce44d781ca 0xfc420b425984a6 0xe8c19a439d81ca 0x88411f8222882f) (w 0x40608080ea8443 0xb8c11fc35f075d 0x136e0e280ea89b3 0x127226ec3290669)))) (q (q (q (w 0x11e226fc09d0136 0xd5c1d744e1813a 0x105620a80e486af 0x12271c09b00fd) (w 0x11dc272c06b00d2 0x26c0d181e689cf 0x13ae01c807689d3 0xf9a276c1af02cd)) (q (w 0x4208845988b2 0x422c843489df 0x5640b044598456 0x13ce0ac816689e3) (w 0x6760ce81a501d5 0xfba27ac0a90669 0xe8419843ef87e2 0x2a406743a18546))) (q (q (w 0x13de14d82a887e3 0xa8a27cc1af09e5 0xf9c00044fb83da 0xe7422b43e787d2) (w 0xfa60f6848c873b 0x39227ec2790435 0x104407244ef89de 0x13fe1d181668823)) (q (w 0xfc221ac4350455 0x9f423245018272 0xe7c1dd450384f2 0xf8c1f080008a0b) (w 0xf8e0ac816a87c3 0x1d2283c2e50569 0x131c22145098036 0xec03f44c78456))))) (q (q (q (q (w 0x143609b81d88a17 0x143e1cc82430729 0x3aa288c36b076d 0xac20ddc1bb037e) (w 0x1bc15b41bf85f6 0x6640cf80ea8a27 0x67e19483408333 0xe3a28ac39b067d)) (q (w 0x7040b74215842a 0x14660fc82ac8a2f 0xf1a080c11b0201 0x90c193411f823e) (w 0xfbe1f780008a37 0xe3226dc1c709b5 0xda41e5451d86d6 0x148626d81708a3f))) (q (q (w 0x662291c3290685 0xaec0c6411f823e 0x9661798258831b 0x208fc1dd023d) (w 0xf9400041dd87da 0x61f5800087cb 0x3921f5c40d01c9 0x104c07243ed881e)) (q (w 0x1036218822a81cb 0x8aa207c4330455 0x10e41154413886e 0x8ae21d822a8863) (w 0xfaa1d6c45f0759 0x116c20643eb88b6 0xf9622e83e4881b 0x103a1f6c45d07d9)))) (q (q (q (w 0x114c000440f88ba 0x39622980e48003 0x10b2209c4530825 0x111c222442d888e) (w 0x77622381dc8867 0x109a218c4470861 0x10a420544278852 0x47e0ed811e8817)) (q (w 0x5820edc0a9066d 0x72220bc0a9082e 0x7261e283c90246 0x75a214c1ed0955) (w 0xa2418e4437827a 0x5bc0e281008873 0x71605481608203 0x47c0e1c1c303c9))) (q (q (w 0x87208fc1e10332 0x2dc277443b84f2 0x51407540b18162 0x9dc1154145829a) (w 0x108c0dc426f84de 0x4e40ec427787da 0x111600083fe8847 0xa8a223c0af0821)) (q (w 0xba418b445385a6 0xb441ab445b85a6 0x11c40e0847e86af 0x396072842088bb) (w 0xf22210c39f02cd 0xa1c02e445f87a2 0xc602180310462 0x1496085810d0771)))))) (q (q (q (q (q (w 0x149e085810d0779 0xd72294c3610379 0x1492206c40d0896 0x108608581090842) (w 0xac21f5c3eb0831 0x3cc1ae444b8412 0x14ae10382308a4b 0xde4296c3cd0789)) (q (w 0x14c61bc83c48a5f 0x11f4297c52f08f5 0x1c403780048a67 0x14d6008834280e3) (w 0x4360868109033d 0x14d2199c3290665 0x8dc2924535801e 0x14961bc8398846f))) (q (q (w 0xcda29bc3290661 0xeea11cc2390476 0x14ee0d585398752 0x14f61e683d1093d) (w 0x14f425083db097d 0x14fe11d83308a7b 0x2022a0c3290a69 0xde41a640818802)) (q (w 0x51e0a380ea869b 0xd1a200c3a90771 0x10522a1c34f06f2 0x75a098c1290262) (w 0x136c1e445458362 0x152629d84d68a8f 0xf1a2a5c1bd0791 0x15361ea814f037a)))) (q (q (q (w 0x10c22a7c2090445 0xbe22a8c2ef05d2 0xa7422942f9858e 0x114e1b483bc853b) (w 0xc620a3c14f028d 0x824159414f84f6 0xf1409183848567 0x12404641238792)) (q (w 0x85c12783188aa7 0x4340eb455584d6 0x6b405c8166821b 0x155e05d816a8173) (w 0x9361268249067d 0x19219fc3030561 0x122acc00107fe 0x70408f455b8056))) (q (q (w 0x15760368078823f 0x8422afc3790a99 0xadc17f8561802a 0x1b415a4563856a) (w 0x47e1e8811e8acb 0xc622b3c3d1078d 0x6f40f0456984f2 0x15b607c840c8ad7)) (q (w 0xeba2b7c2890461 0x1c03b45718346 0x98415b4007811a 0x4dc0eb4261856a) (w 0xac400b82b48ae7 0x146e28d83ae802f 0xe5a2bac28f063d 0xbec16745778236))))) (q (q (q (q (w 0x15ee0d781d28af3 0x5a22bec035043d 0x1722bfc159035e 0x5d2024c2930092) (w 0x24421b4293834e 0x160e06080da8b03 0x13ba2c2c18b075d 0x161e0b380b90352)) (q (w 0xab20a1c14309a1 0xb1c11544d18536 0x6d426b45898476 0x244230458b8366) (w 0x15e616c85788b1b 0xa16142828f0461 0xab2147c4db078d 0x163e031816b0026))) (q (q (w 0xf1a2c8c2490405 0xb0414a459386f2 0x9140828366852b 0xd9e160850a820b) (w 0x1e403a803b0585 0x165601d80768a17 0xe9212ec25d064d 0x9a418c4597874e)) (q (w 0x166e0e085668b33 0x13321abc19106ad 0xafc266459d80d2 0x146e16e851a899b) (w 0x164a11bc389046d 0xafc2ce4389879a 0xb4c16a822a8b27 0x167e19484f48b3b)))) (q (q (q (w 0x105c27d835703b5 0x416082808c8b43 0x14d427745a3875e 0x33c0b0810b0302) (w 0x2d40ac84f302d6 0x33c07881608217 0xca405a81590216 0xf122d2c0a90217)) (q (w 0x2d40b545a7879e 0x16ae1f7859c8b53 0x60e0c0818302cd 0x8c227fc4ff0681) (w 0xbda2d6c2d905ba 0xdda221c40f0886 0xbb423f45af8226 0x9f413d84a88b63))) (q (q (w 0x97612e83208b67 0x16d60848113071d 0x5a40b3800f00cd 0x6fe10481be80cf) (w 0x16de1d382f1076d 0xc5a2dcc42f0405 0x2f22ddc319046a 0x10fa2dec1dd0812)) (q (w 0xf841f944138826 0x16fe13c838e887f 0xb8c2e0c2db0461 0x51402280588b87) (w 0x57c19b4145805a 0x7cc15445c583da 0x2ac0b045c785e6 0x13ae15f84ea8b93))))))) (q (q (q (q (q (q (w 0x172e17582e70869 0x11622e6c4db0795 0x2a406a45cf83d6 0x174e03681728ba3) (w 0x34a2eac0b502cd 0x5642ea45d7816a 0x16e61f785b88bab 0x1f22aec1790ab9)) (q (w 0x14140b3407d80da 0x17660ca85c88a0b 0x88a2edc03b00e9 0x56c05842238072) (w 0x88e15f82228bbb 0x8a2efc1ed0b3d 0x1b40b64023887e 0xadc2b0807682db))) (q (q (w 0x9e41768312887f 0x2dc10085228ac3 0x178e179822a8bc3 0x179620880b307cd) (w 0x74a2f3c13903a5 0x3cc1c545e9826a 0xb5418d45eb871e 0x64c09784d68bdb)) (q (w 0x17c61f684068bdf 0x85a2f9c2350721 0x2f22fac24b049e 0x6ac20a45f18be2) (w 0x150426841ab8362 0xf74170857089a3 0x15c607781608a83 0xd022fbc1ed082d)))) (q (q (q (w 0x5821a0c10f022e 0x5640e984f30196 0x19e22280668197 0x132a222c0fd0721) (w 0x2442b944cb83da 0x17e615f85948ae7 0x17ee0d380ad09e5 0x17f612a824b071d)) (q (w 0xa8a2ffc3cf0791 0xb5a29fc1ef0a7e 0x80426844138826 0x8a611482d689a3) (w 0xc5c12482d30869 0xa6c18c82a90b76 0x180e0f782a28c03 0x18161f7859d0456))) (q (q (w 0x78a009c01301a1 0x3940cb4607824e 0xa5604e829481cb 0xa02229c4530691) (w 0x5e424146098276 0x182e0dd81708907 0x15621a6c34f0699 0x4ac208460d8022)) (q (w 0x4c40ca857a8257 0x183e1f381dd0822 0xeec12883a70455 0x3f40cb4611877a) (w 0xaa2309c337082e 0xaac30ac29b0c1a 0x186611b80d48c2f 0x7b410e80a9066e))))) (q (q (q (q (w 0x1e403a84990036 0x12661f7844f09be 0x14ec27c80af0c1d 0x1840b1817f0932) (w 0xaac14d82a90022 0xa6c15480110ab2 0xd5c20b44998556 0x8a1abc2a303b6)) (q (w 0x3ec307c0d500ae 0xea41df461b81e2 0x94c30d81970366 0x107c2c885b904a2) (w 0x7b42d043bf87ce 0x42c0b083bf0b43 0x14e21dfc1590152 0x25c1df45398366))) (q (q (w 0xf9c21784050c2e 0xaa400883dd07de 0x12640e582ab0536 0x3c406743bf88f2) (w 0x5960d78165032e 0xdd416a85610b71 0xef430880af04a2 0x5840b285d509e6)) (q (w 0x115c20f85390152 0x185c0ac83ef07ce 0xaac14d82a90022 0x4cc0954165877e) (w 0x4ce17084a48257 0x4ac084802301a1 0x8a2084c3e70822 0x14c0a04229844a)))) (q (q (q (w 0xe2a0a0c27f00a7 0x33a0a0c1410c12 0x16e21dfc0b10212 0x1104150859f0452) (w 0x111c067449987de 0x5840ca81930262 0xf9c054813182b2 0x352223c06303ba)) (q (w 0x8dc10e40d5842a 0x60c1bb80d5019a 0x3f4309835d01c6 0x13ec2fb81db0472) (w 0x7e422380a903da 0x115c227829b03e6 0x18c1f3841f07de 0x506020814081ab))) (q (q (w 0x42208ac1150095 0x14a084c0f10306 0xcac1c5860f019a 0x60c029c185074a) (w 0x186c020819701c6 0x25c0f7825104a6 0x4c415185b90b22 0x2a424c810b02c2)) (q (w 0x10bc0ee829b02b2 0x106c20283f907de 0x18c06a83e7083e 0x59c0c383a480c7) (w 0xaac03182a881ab 0x18e0b2829b0c2e 0x15620c2c1f30b55 0x440ee83e70262)))))) (q (q (q (q (q (w 0x61e155829b0552 0xc641c7813b0125 0x92412880fd06ba 0xa842ce81db082e) (w 0x10141f7844f05aa 0xaac008818707ce 0x7ce054829b0552 0x168a10ac34d08f5)) (q (w 0x60c09542378b86 0x85423a412b819e 0x4ac056823708fe 0x91c18a808f0126) (w 0x5842dc85910322 0x14f430681590216 0xfbc21781f102ca 0x440c383e7080a))) (q (q (w 0x13ec05482a90556 0x4ae14d806303e6 0x164401186190665 0x13ec095831304fa) (w 0x113c21780a903e6 0xaa4008806307de 0x12da011c2ab0536 0xa52031c3cf079a)) (q (w 0x11d423c812b85c2 0x4e006801282cb 0xd5c23e81ed02c9 0x14ba0b2c29b00c6) (w 0x7bc2e583e70bc2 0xb9414d83cd06ae 0x3420b2c16508fa 0x59401140d18012)))) (q (q (q (w 0xd5c095842882cb 0x3c068418387b2 0x1814009c013055a 0x60c25c82eb05ce) (w 0xa6c0548165097e 0x8e430140d18046 0x34417882f30456 0xa6c054801307de)) (q (w 0x8ec2f940d18046 0x5962fe82c70826 0x12e20c1c1c108bd 0x61e23983d107ba) (w 0xefa0e0c2e10641 0xb241d2835b02b6 0x16e411583290666 0x7bc2ac82ad049e))) (q (q (w 0x2a400983ef03da 0x172c16b415b8536 0x56c1518239058e 0x4c1f783e70882) (w 0x8c14d80d10152 0x183c06681408027 0xfdc13f861b0082 0xe32066c3e10832)) (q (w 0x3341c582810276 0x42c05785af0096 0x7bc1f283fb0152 0xf84201809703da) (w 0x2a408483f08097 0xe94195804a819b 0x115c21e822b0592 0x5640f680cd03de))))) (q (q (q (q (w 0x14c0cb404b8536 0x95c12a861b0082 0x334057804b0496 0x5640f681ef012e) (w 0xfdc1f780a90536 0xf8420e84190806 0x8e416382d68083 0x10417885e28097)) (q (w 0xa6c02582a303de 0x1061f784410152 0xbac2e5859d0c05 0x7741f381310082) (w 0x163c054816107de 0x8c14d801302b2 0x93c03282ac8027 0xfbc000822b07fe))) (q (q (w 0xe0c2d340018536 0x1060ae80d48047 0x1052025c12703bd 0x3240094053835a) (w 0x19616081c08027 0x163a066c01308dd 0x3561f780d182b2 0x7840f381490379)) (q (w 0x89411382f68213 0x6f40a181e48217 0x42608481a10336 0x3340be809b07a2) (w 0x22c0c781428263 0x68c17084e903c2 0x12e4051818702fa 0x4c09884890b62)))) (q (q (q (w 0xe4c2d1414188e6 0x50e19183af0b4e 0x165206ac29b01a9 0xcec05e415b8582) (w 0x5a40b581ad030f 0x65420a4197854e 0x354115419b8326 0xa8c0f782e705d6)) (q (w 0x1920e0c4710536 0x121c24283cf013a 0x12dc29884b480cb 0x13140efc06102b6) (w 0xb941278255055a 0x77c15641e180c6 0xb241d281970652 0xb9403181e10886))) (q (q (w 0x2f40208410832f 0x131409781350656 0x92c12a85fd0716 0x44c1c641df849e) (w 0x10440d6812f09e6 0xcbc0b08193032a 0x110c16483a50656 0x2f20efc15903be)) (q (w 0x1041278255098a 0xb241d6844301c6 0x50a020c409074a 0x18c0cb84a50266) (w 0xcbc0b0819103be 0x4c27d80650082 0x112408583e705ca 0x3440ee840901aa)))))))) (q (q (q (q (q (q (q (w 0x564270829b0546 0x11fc0e0814108e2 0x18e04c84608083 0xd4c2c1810101b9) (w 0x11d423d803b0182 0x5ec14d84fb09a2 0x11bc17381630002 0xa6c15181ef0026)) (q (w 0x3760ce814280cb 0xf240e384e105c2 0xb940328479079e 0x422020c47f0082) (w 0xf3c06e406587ae 0xf3c1e481c701bb 0x133c08f847281c7 0x134429941018902))) (q (q (w 0x60408b81b88213 0x4f421b81d9071e 0x42e04c84610212 0x75c0ea80ed0bdd) (w 0x3040b781a709b6 0x1842ed847481db 0x11ec10082ad042e 0x11bc084817b01da)) (q (w 0x4c14d81010216 0xa84213830d0616 0xb5406a83ef08e2 0x10416382eb0b3a) (w 0x1122076c47905ca 0x40616382f707de 0x40411480d50881 0x124a080c29b01a2)))) (q (q (q (w 0x85c0fc80dd0046 0xb04134848d07d2 0xb941e783210646 0x104076809d05a2) (w 0x27416882e501c6 0x152011c04101da 0xe9206ec0f701de 0x40402040e3830e)) (q (w 0x11fc01180ed0612 0x10613183c48047 0x118a076c3610985 0x23c04c831904fa) (w 0x406098847281ef 0xd6c055813501fd 0xe941d58411032a 0xa0c05c8329007e))) (q (q (w 0x16e4115815907f2 0x84c30b83e7087a 0x2441f782330492 0x4418b83130546) (w 0xfe155829b0552 0x13ca076c3cd01d9 0xe3c09781cf017a 0xd342fd838881ff)) (q (w 0x1da084c47d08f6 0x4241618465006e 0x18040ff808f0122 0x18541f783e70b3a) (w 0x7c40308309054a 0xaa41558011030a 0x8c080803f0536 0x8c30b40cd819a))))) (q (q (q (q (w 0x7fc12880fe8213 0x16741378601080e 0x4241f783e707ca 0x441698013019a) (w 0xfc14d82a90556 0x135201fc0230202 0x13ec23a40cd824e 0x40601f847881ff)) (q (w 0x274239817d00c9 0x196080801308de 0xe2204ac0550129 0x3ac04585a3031e) (w 0x6a4279408b833a 0x168a084c0bd082a 0x67404583af06c2 0x11ec2ec8109020e))) (q (q (w 0x7e417083cf02b2 0xf9420381dd08ea 0x4c237815b0022 0xaa430684e100c2) (w 0x19415581010536 0x8e23f803f0046 0x38a01fc36f071d 0x5a40b583b3036a)) (q (w 0x22e08980bc80cb 0x141419e81130b79 0x4400981af077a 0x8c155829b0552) (w 0x38e1b983b88023 0x862080c36708e9 0x41e0fd82ad0012 0x11f2084c3290a7d)))) (q (q (q (w 0x3641a8812702ca 0x30411c80a501b6 0x146410e801b08f6 0x41c0008559046a) (w 0x8c17882ed0536 0xa6c151847102f6 0x13840bd81008003 0x6011800105da)) (q (w 0x11e2052c4e100e9 0x11c401182ed0002 0xf6414483228003 0x4c000846e81b3) (w 0xd9c07f40018542 0xbb414d800109c2 0xbb423c817b0046 0x4c23784710046))) (q (q (w 0x3e41c840018c2e 0x16242e285c881b7 0x102c08781b307da 0x1940b58169080e) (w 0xbcc0ac829b054e 0x8ac11a821681f3 0x4c07c83ef0b9e 0xbc4000829b01a2)) (q (w 0x80a07cc02305e6 0xecc21683a50676 0x1940b581690812 0x75a032c2f3054e) (w 0x6bc2108111012a 0x25408480bc812b 0x10141f98407004a 0xf841f28235047a)))))) (q (q (q (q (q (w 0x56427c841307ce 0x34407c82f305e2 0x414d80130046 0x3fe0ad8474812b) (w 0x184080c30909c2 0x4c07c8065055a 0x8c14d80d102b2 0x2ac19b41078002)) (q (w 0x6cc1ba841106b6 0x104c30885b7036a 0x22c1de40ab88ae 0x3c42b8408b89e6) (w 0x6cc08a841100ae 0x874010808b036a 0x25c0558235047a 0xff420283f3080e))) (q (q (w 0x3541f383e107ca 0x171c00881590026 0x34427b802303f2 0x15e0f680010536) (w 0x41c15580610202 0x5f4052408b8612 0x254030849d0076 0x3e42528065055a)) (q (w 0x3440ac801305da 0x22c00080230536 0x15c06a859c80cb 0x4011829b0b8e) (w 0x13840be850a80af 0x3c402a4095893a 0x3740b0405581f6 0xc64208809300aa)))) (q (q (q (w 0x92412c81b50366 0x56416a859d0c22 0x9404a840509ee 0x3541f383e107e6) (w 0x44155806100ae 0x4c152808b00ca 0x4011829b01a2 0xbcc0f7822a804b)) (q (w 0x354151802305e2 0x156000829b004a 0x15e27080ff0129 0x164411583290b2d) (w 0x15c18982490466 0x4415581ed00c2 0x354217805509ee 0x56415280250546))) (q (q (w 0x4011829b01a2 0x147a000c01308de 0xdec1a3401185ca 0xf6414b83268027) (w 0x961b585148047 0xd0a02ac5b50b79 0xe3a005c2190016 0x6640f34057824e)) (q (w 0x2ec27740658136 0x14e0d480528117 0x13f2049c1910119 0x9941e44095803e) (w 0x14a41ca4097878e 0x2962af83790712 0x6840de83830acd 0x21416740ab8332))))) (q (q (q (q (w 0x6941bf828e8177 0x2b41a440d1833a 0xe141e340d586d2 0x3e6138831881bb) (w 0xeba06ec09701b9 0x3ee0ce80eb06ca 0x34a07fc12f0335 0xaec0df401d803a)) (q (w 0x41e1ec812a8203 0x342052c3d50149 0x3dc26f40d1879a 0x426050814481ef) (w 0xdda07bc09b01ed 0xb403b410b873a 0x47e0948544822b 0x3fe0ea80ff03ad))) (q (q (w 0x136208dc11b01d5 0x2bc279412981a2 0x5640e2412b836a 0x4c60c881c4825f) (w 0x14c2099c1590b51 0x4d4029413d85fa 0xdd209ac1d903aa 0x87a0a0c3b7022e)) (q (w 0x66c09a41438ab6 0x68c02541358862 0xd1c00c820e8097 0x2440a74019868a) (w 0x53e03684cc828b 0x56e18082bb0561 0x17920b2c0910a19 0x27419040af815e)))) (q (q (q (w 0x423b416f85b2 0x5e00b821082fb 0x6161b081a1075d 0x51c1b081bb03c5) (w 0x68c2a08085020a 0x27c16c83dd0af2 0x362042c00108ee 0x414122823105fe)) (q (w 0x68c2a0809f011a 0x7b429b409f85c2 0x5f4042809e81b3 0x68c28d8230810b) (w 0xc8417d83dd04ba 0xb841ee80a3057a 0x41617d816e813f 0x51e17783710779))) (q (q (w 0x17a0c3c3010bfd 0x424d405f80de 0x65e15e8324831f 0x85a0ccc4c705e9) (w 0x15d20d0c24d03ea 0x56403341b985be 0x1e42fc817e80cf 0xf5c18081968377)) (q (w 0x4fe1f5813e832f 0x66613a826d0331 0x5ba0dfc0a30991 0xd04086416f879e) (w 0x132c151410d8652 0x17412f80588383 0x77e17d82b4838b 0xcca092c1250099))))))) (q (q (q (q (q (q (w 0x7861ad851d01de 0x19604d81c300c9 0x1302092c2670249 0x14d42ab41c384b6) (w 0x5760ae818883c7 0x6261be83050a59 0x85a0a0c1410775 0xbbc13583b704a2)) (q (w 0x874006820483cb 0x9ac18941e7842e 0x83415b41ef85de 0x5ce037817283e7) (w 0x55e050815700b9 0x75a07ac0f5066d 0x15ca0d5c1ab0a4e 0x40c08d41f5835e))) (q (q (w 0x7b41d041038316 0x5be17e816e8237 0x65a084c0e90211 0xb8c07d40a38146) (w 0x62e0f681c081f7 0x6ea0cbc261087d 0x47402641bb857e 0x4f202dc05d00b6)) (q (w 0x9cc2f6411d87a6 0xa2c17f831e827b 0x24e16880928383 0x1da00bc0170561) (w 0xafc15941f9806a 0x7fe1ea852483f7 0x461898011071d 0xad203fc2bf00fd)))) (q (q (q (w 0x6cc0ae420189ca 0x8bc091415d8752 0xe3c079813e8247 0xdc0bf40f38716) (w 0x1209fc07700f2 0x9428841f383e6 0x48e1818122804b 0x50a08cc4210231)) (q (w 0x50e15f85930412 0x2240b5810f0115 0x4259408b82b2 0x5ae0ef8230821f) (w 0xe5a101c20b056d 0x1c40f942058b32 0x19e007806680e3 0x7ce0d7857f09f2))) (q (q (w 0x5640b4806702cd 0x15fc03082b880cf 0x21e171808682cf 0x5a61c083050789) (w 0x5a105c5b308d5 0x16200bc2b10082 0x11440a04041824a 0x166135830b081e)) (q (w 0x4961bf8577078d 0x612106c08f0c0d 0x70c051418587b6 0x83e15d854e8387) (w 0x50e104857d0285 0x84616c82dd0a55 0x11ca109c3030789 0x6d423c8471010a))))) (q (q (q (q (w 0x9040df40858362 0xc6a0d8c3010146 0x11cc23c827d0b1a 0xafc0358076837f) (w 0x40c1ca406b8056 0x45c2794103878e 0x4b401f41178226 0x1260248230807f)) (q (w 0xc72096c00d07dd 0x3bc2784215850a 0x87e15e85648433 0x222037c06f0571) (w 0x672007c4f3001e 0xa441af84d9024a 0x51401041258462 0xf9421a83f50bea))) (q (q (w 0xd6414e802187ce 0x89613c8217001a 0xb5410b800d0041 0x3613c829d0876) (w 0x62a010c0fd01e9 0xe6c0f240f582be 0x89e19b8335081a 0x10ac1cd805903cd)) (q (w 0x103420780d90662 0xf9c226405985aa 0x85c19881f706ba 0x1640f2826b0736) (w 0x5bc10a405985aa 0x5be15d8301079e 0x2ba0f3c2dd047d 0x4b410b41f78326)))) (q (q (q (w 0x4233412d843a 0x82e281820a842b 0x1b424682790929 0x85e10580a100ea) (w 0x11ba114c4e500e9 0x97c02640298052 0x39c0a6810900ba 0x143a016c02d0142)) (q (w 0x5b2026c3c7019a 0x60420040a182f2 0xa7c07a8416819b 0x8c207ac5a103da) (w 0xaf40e141098442 0x21604280e2829b 0x11e2041c0830009 0x136411840e38b1a))) (q (q (w 0x70e1ec81e682db 0x752043c22d010d 0x1034029833702be 0xa7409e85550862) (w 0x7560ac85d903da 0x112a08ac0990229 0xaf40d841e7860a 0x50e15f81428363)) (q (w 0x40a016c0030059 0x5242374103879a 0x52e0a5846e8293 0x11ba0a8c15108dd) (w 0xd44237415382a6 0x8b61a9846e8443 0x11ba0bbc17708dd 0x35c237415582aa)))))) (q (q (q (q (q (w 0xde01b846e81af 0x11ba01dc03b08dd 0xbc23740338066 0x5ee0bd846e805f) (w 0x11ba05fc0bf08dd 0x32406340c18182 0x8be0648354818f 0x5fa01ec0c90079)) (q (w 0x134c03240c98192 0x5fe0bd85d280cb 0x7b40c58093082d 0xf3409440938152) (w 0x3040bb85168253 0x31404180ea82ef 0x26c2ae40838186 0x3ae0ca85e8818b))) (q (q (w 0x5cc0b881c7018d 0xec01580050b26 0x31e036807b006a 0x1b404784eb01c5) (w 0x68c04b8236838f 0xcfc0844097834e 0xcc03d410983ce 0x8ce0aa80e283cf)) (q (w 0xb200ac015056d 0x134c274402d808a 0x2ec0e4404582a6 0xeba05dc30305b6) (w 0x84c118835f0206 0x40e0c483790442 0x36426e81a10ad9 0x4c408140d98652)))) (q (q (q (w 0x122c0ac82e309b2 0x84c11841038252 0x88405f80128263 0x2fe05a84fe8027) (w 0x10e20d0c1370bad 0x90c2c2423585fe 0x41418e82310392 0x61c15e809f043e)) (q (w 0x5a618081690b5a 0xe001802f0081 0xbe0b7821102b5 0x80414c802d0a95) (w 0x53415e80a30362 0x143c2b7402d8602 0x474110815303fe 0xc04298404186f2))) (q (q (w 0xa401980048147 0xae40f885228053 0x5fc0b880ad0782 0x11c423d817b00da) (w 0x91c17c403382fa 0x3ec18d84330462 0x11f413c856901fe 0x3a409182a50762)) (q (w 0x11d407380dd034e 0x11c0e2823081ff 0x38c07d80370296 0x3fc07480e7011e) (w 0x5ec036852108e6 0x11e4019812308e2 0xa842aa403382fa 0x15a418d82c7026a))))) (q (q (q (q (w 0x56405c813d04f2 0x11d423d847d0173 0x3a60e6806681cf 0x73c00882a10019) (w 0x11d413c8067034e 0x39e15280e708fa 0x111207dc2a10259 0x39c23940f181e2)) (q (w 0x22a073c4790066 0x1840d481cf01b6 0x854278813f00ce 0x9e4047809101d2) (w 0x12bc25884a30172 0x11e40c781630002 0xce01980e70586 0x8ec26b824f0989))) (q (q (w 0xf2c1b4838b0bd6 0xb940d381a9035a 0x1704076408b858e 0x5ec03685210252) (w 0x423b818908e2 0xe1c0ea40b98066 0xdc02440db88ea 0x36c01940e782aa)) (q (w 0x55402440db8172 0x874234801b0176 0xe1c16a831101b2 0x7b40c483cd011e) (w 0x7740f1847a8093 0x62c033832d00a6 0x176414e80490236 0x564048816303da)))) (q (q (q (w 0x401984770002 0x39a024c0b901b6 0x128c23281890176 0x58c0198049079a) (w 0x24404780010172 0xce23c847301b6 0xaf418083cf002d 0x1f200bc03302fa)) (q (w 0x5242b5403382f6 0x134c03281a30136 0x49200bc01707a2 0x1261e681890176) (w 0x5c15f817b018d 0x22c18c405388e2 0x18c032c1bf04fa 0xafc03d80610112))) (q (q (w 0x11f403f8099011e 0x118203ec47308f6 0x15c001406580ca 0x16c1e5826906d2) (w 0x88a001c207055e 0x8c4018828701ae 0x10c0438003067e 0x1a403582bf0076)) (q (w 0xc07180648007 0x1842738089034e 0x1f40b182a50376 0x11f400b80530076) (w 0x1942c0400388e6 0xc623e808f00c6 0xc424f850701ed 0xafc00180730132))))))))) (q (q (q (q (q (q (q (w 0x5c01d805300fa 0x122001c47908f6 0xc029801702c6 0xc0c1b085468007) (w 0x6242e18231075e 0xc609480d1079a 0x5f400b802f0005 0xbe01d84e28007)) (q (w 0x5c00182bf09a6 0x46a001c00108ee 0x7b410e8225001a 0x11f4239847504f2) (w 0xf3c0b4400d88f2 0x5f40068003002f 0xec15f8108801b 0x34024c209045a))) (q (q (w 0x132006c17d0006 0x84c118850f0466 0x8841bc8189079a 0x4c2026c00d0006) (w 0xec429e81890206 0x11ca029c379070e 0xa3400c404d809a 0x51423381550732)) (q (w 0x128c1e683c505ca 0x8841bc8001095a 0x66026800d0006 0x123a02bc0c10a85) (w 0xe240d3805700ce 0x3400c80030002 0x66026818f009a 0x5f4026c3d30145)))) (q (q (q (w 0x36001800d0032 0x34001817708e1 0x3c13c80548033 0x15a202ac1a709e6) (w 0xda417285bf041a 0x1541e8856708be 0x3400183390156 0x11e423a847d0032)) (q (w 0x660be80030092 0xc00c82210149 0x1240164019801a 0x640be83d70082) (w 0x72001c003001a 0xfc277400d816e 0x64c09c8279001a 0x69c2f380eb08f6))) (q (q (w 0x4e42df83690796 0x341b684588033 0xc4c23d82d305aa 0x9e42df801905ca) (w 0x11e423e84750272 0x43413b40198006 0x108c0eb81950326 0x11c41d881c70272)) (q (w 0x11f423d80190006 0x441b685aa8033 0x4e413c85bf001a 0x400c8476801b) (w 0x17540d3800c8023 0x1f2006c47b08ea 0x32423d85d70036 0x4e400881cb02c6))))) (q (q (q (q (w 0xc008800d0006 0x3623c847d02fa 0x166c06e81210141 0x11cc23883d108ba) (w 0x11ea006c00d0762 0x11dc00680118b4a 0x11c2006c0030002 0x660068301043e)) (q (w 0x4cc03082bd0569 0xc00683010032 0x42a006c17d08f6 0x16fc2fe80cf0226) (w 0xda42df84788033 0x4e42f381a70796 0xc4c0af8018803b 0x18c023808d05a2))) (q (q (w 0x17340d3858108c2 0x9e42df83690796 0x4e400683390762 0x64c0ca81910006) (w 0xc238801d08f2 0x11c40c1847308ea 0x34238806d03f6 0x7604c85528033)) (q (w 0x69c0ba80c3033a 0xb621185e70b1a 0x15a404785530b19 0x53c23a403f88f2) (w 0x170c0168191007e 0x1b4001800d08f2 0xc0c11882e508e2 0x11ca00cc019060a)))) (q (q (q (w 0x11c403680190906 0x14042ec81f68033 0x640018159025e 0x19c04d8096805b) (w 0x64152847307a2 0x24a00cc47d005a 0x5c006402d808e 0x3600084770032)) (q (w 0x11c200bc1e90285 0x3423b80198062 0x6400640318002 0x33c05385868033) (w 0x175c09980b50012 0xe2423d400982b2 0x69c00680030012 0x60405740098062))) (q (q (w 0xc018812f07e2 0x77421281b6807f 0x37c05380cf0166 0xc4001803f01c2) (w 0x11ea004c0090762 0x3401fc3890baa 0x10600c80030012 0xfe006803f0005)) (q (w 0x14c41b480bf08f5 0xf34023c0030a5a 0xc0c0b64049801a 0x341e681890092) (w 0x6400481d30322 0xec429e80468093 0x612023c00d070e 0x15341b183970482)))))) (q (q (q (q (q (w 0x175423d8053037a 0xe1c1d8853d0006 0xc0c1e18231001a 0x24023c047060a) (w 0x11dc02480190082 0x11c01f40098002 0xa00cc00108ee 0x812008c0310022)) (q (w 0x8c4065835f03a2 0x14b410981a705ca 0x49c1e681890712 0x44004800d06f2) (w 0x423b80030062 0x640d383888007 0xc400680110006 0x134008400388f2))) (q (q (w 0xe0be800d0006 0x1c2004c02909c5 0x1b406081e702e6 0x3ec2ce400d82f6) (w 0x9e418d847f05de 0x4623e80030ad2 0x1ba00cc00308fd 0x6c014821b03e2)) (q (w 0x4600884748053 0x4f422d80fb0455 0xf6c02240318636 0xbbc018403f88e6) (w 0x5ec03680748063 0x11603184710083 0x114023c03708c1 0xc413d82a503e6)))) (q (q (q (w 0x13940218156808b 0x11c031807508c2 0x9a4022847309a6 0x64008803104f6) (w 0x10c40d585488063 0x5040fe800a808b 0x3bc0b0839f0746 0x6540ec83ef0542)) (q (w 0x11541158317008a 0x116c18c826b0862 0x10c114400b827a 0xc4005803e8087) (w 0x11d400c8011070e 0x11c401b80408017 0x23c15281f308c2 0x4600580190122))) (q (q (w 0xdc40d3804b071d 0x11cc269847d028e 0xc4407d859d011e 0x6d408b83bc8063) (w 0x640088030808b 0x4401f40318016 0xa402040318062 0x23c172830f08e2)) (q (w 0x127c01b82168053 0xc4c13c803f0416 0x10ea014c4810052 0x3cc2c5805103d6) (w 0x6cc0da85eb071e 0xba403383b508fa 0x1060f782a5061e 0x544269804300b9))))) (q (q (q (q (w 0x9e4105849f006e 0x23c020831304d2 0xc401f80190052 0x2e23a80110016) (w 0x4625585df0979 0xa624983e90b3d 0x1b40bc809b0a11 0x3d40f683df0876)) (q (w 0x12ea018c0030612 0x2c2018c0310bbe 0x67c2ee8161019a 0x129c1b580a903c2) (w 0x4401480310952 0x1672008c0030016 0x62c07d839b03ca 0xa61f480a909ea))) (q (q (w 0xc2400183df01e9 0x26c01684608063 0x7c406a80d2805b 0x4ec04a801f0b7e) (w 0x5e4016860a803f 0x9e4014803100da 0x44117801f0032 0x3f411340118016)) (q (w 0x8e419b829d082e 0x4405481ed0316 0x4623a80190016 0x105a00fc0a90315) (w 0xb4c0f680590042 0xe1c152800b0053 0x2c00f80190022 0x7942c5401188ea)))) (q (q (q (w 0x76c033839b06b6 0x640f6802909ea 0xb4c008800b054a 0x11d4005801f05aa) (w 0x4442da81188023 0x6340b5401f836a 0x9a400b40298576 0xb607880e4802f)) (q (w 0x7e0ac8117003d 0x7c02283a70331 0xb2c040401f810a 0x64c0ae853b080e) (w 0x3c00f85f1017a 0x56427681af01d6 0x7e0018496801f 0x12e2018c0030941))) (q (q (w 0x8642bd40378006 0xa14107403f832a 0x135c2a880f88083 0xb9422940438336) (w 0x6bc27c8167015a 0x8d40e18230808b 0xf6408282e1033a 0x1e40348008808f)) (q (w 0x4c023400989a6 0x8b40204013857a 0x4c23e40418076 0x4e23c847b08ee) (w 0x102006c2bd0019 0x3423840418202 0x11d2006c47708f6 0x11ec020800d001e))))))) (q (q (q (q (q (w 0x11ca006c4770026 0x3415e809d0012 0x423c801908ee 0x2604d8008801b) (w 0x3e0d7800100cd 0x4e001818f021e 0x8b4104804508e5 0xce400680130016)) (q (w 0xafc01740138032 0xbe269817d0016 0x4e19c800d0026 0x5f4005814f08e1) (w 0x3619c800d0026 0x11cc00c800f08e1 0x26004817c801f 0x11e2009c02f001d))) (q (q (w 0xaf423c402f813e 0x4c0be80090083 0xec03d4009801e 0x24036817b057e) (w 0x2c0be400f82fa 0x1b400685628017 0x11e2006c17d0012 0xca009c00f0016)) (q (w 0x24009800d09c2 0x104007800b02fa 0x260be800f0016 0x2e00480c900f5) (w 0x11cc006c57f08e1 0x2e00580610032 0x2423881f508c1 0xe403481bb099e)))) (q (q (q (w 0x2c01a802b000a 0xc40d0846c801f 0x164c00784bd003e 0xe401a802b000a) (w 0x24001800b0036 0x13ba005c01108f2 0x6bc05980cb0326 0x127401f84f90256)) (q (w 0x3e0048491006e 0x2c009c2bf0021 0x1b4101400b801e 0x16ec0ca8042801f) (w 0x2408f846102ca 0x7c0278062803f 0x1401a8077011e 0x14ec16282cd00be))) (q (q (w 0x159413082e5060e 0x2c007806d0006 0x6423c801108e6 0x62001c4790026) (w 0x32403c8061001a 0xc04e82bd0012 0x70400e82308017 0xf2006c09d057a)) (q (w 0xb84003800d002a 0x11ec012847c800f 0x144c2c981f1020e 0x7e40dc800505ca) (w 0xaf403b80290056 0xc005806d013a 0x240c88006801f 0xaf4036807703be))))) (q (q (q (w 0x4dc2e84007813a 0xa4c2f340138012 0x69423e805f0106 0x9c0068023000a) (w 0x4c2308115032e 0x77c007800705c2 0x2c03680770036 0x24001809d057a)) (q (w 0x22001c4730032 0x1623d84710b4a 0x1841f180ad0695 0xafc104834f056e) (w 0xb400b8020800f 0x4bc03381b301ca 0x11f409581cb054a 0x11c400380090006))) (w 0x312002c019000a 0x440028003057e 0x423b8003005e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2503713 : (runProg 5 (evenMask 217) (s2503713,get4 s2503713 0) p2503713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h62 h64 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u50 := (R (R (R Z3973 u15 15) u79 79) u114 114)
  have u9 := (R u42 (R u26 (R u10 Z469 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z475 10) 26) 42)
  have u2 := (R u42 (R u26 (R u10 Z479 10) 26) 42)
  have u76 := (R (R (R Z3919 u12 12) u15 15) u79 79)
  have good : Claims4 f s2503713 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z1785,Z3443,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),Z2033,Z4018,(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15)⟩,⟨(R u85 Z1103 85),Z2414,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u21 Z1449 21),Z2849,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),Z1868,Z3602,(R (R Z162 u2 2) u12 12)⟩,⟨(R u76 Z820 76),(R u42 (R u10 Z2135 10) 42),Z4078,(R u76 Z820 76)⟩,⟨(R u85 Z1168 85),Z2484,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u126 Z1541 126),(R u57 Z2926 57),(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u14 14),(R u101 Z1933 101),Z3749,(R (R (R Z272 u2 2) u5 5) u14 14)⟩,⟨Z971,(R u76 Z2267 76),Z971,Z971⟩,⟨Z1206,(R (R (R Z2616 u52 52) u59 59) u179 179),Z1206,Z1206⟩,⟨Z1586,Z3247,Z1586,Z1586⟩⟩,⟨⟨Z512,(R u101 Z1995 101),(R (R Z3897 u15 15) u79 79),Z512⟩,⟨(R u21 Z1046 21),(R u126 (R u78 Z2371 78) 126),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u126 Z2794 126),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩,⟨Z1655,Z3317,Z1655,Z1655⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1799,Z3505,(R u1 Z90 1)⟩,⟨(R u78 (R Z719 u74 74) 78),Z2045,Z4033,(R u78 (R Z719 u74 74) 78)⟩,⟨(R u21 Z1130 21),Z2435,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R Z1470 u157 157),Z2875,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u76 Z175 76),(R u37 Z1879 37),Z3613,(R u76 Z175 76)⟩,⟨(R u50 (R u26 Z898 26) 50),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4110,(R u50 (R u26 Z898 26) 50)⟩,⟨Z1187,(R u57 (R u50 Z2490 50) 57),Z1187,Z1187⟩,⟨Z1554,(R u57 Z3118 57),Z1554,Z1554⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1959 37),Z3757,(R u78 Z288 78)⟩,⟨Z989,(R u37 Z2290 37),Z989,Z989⟩,⟨Z1219,(R Z2643 u113 113),Z1219,Z1219⟩,⟨(R Z1600 u79 79),(R (R Z3260 u123 123) u125 125),(R Z1600 u79 79),(R Z1600 u79 79)⟩⟩,⟨⟨(R u76 Z542 76),Z2011,Z3911,(R u76 Z542 76)⟩,⟨(R u85 Z1062 85),Z2385,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2806,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z1712,Z3322,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1814 u97 97),Z3521,(R u1 Z103 1)⟩,⟨Z797,Z2049,Z4056,Z797⟩,⟨(R u21 Z1141 21),Z2450,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1500,(R (R (R Z2885 u52 52) u64 64) u184 184),Z1500,Z1500⟩⟩,⟨⟨Z180,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3661,Z180⟩,⟨Z943,(R (R Z2217 u105 105) u123 123),Z4129,Z943⟩,⟨Z1193,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z1193,Z1193⟩,⟨Z1562,Z3211,Z1562,Z1562⟩⟩,⟨⟨Z370,(R u37 Z1970 37),Z3820,Z370⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2329,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1225,Z2680,Z1225,Z1225⟩,⟨Z1620,(R u126 Z3294 126),Z1620,Z1620⟩⟩,⟨⟨Z558,Z2020,(R (R Z3965 u15 15) u79 79),Z558⟩,⟨(R u21 Z1078 21),Z2394,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R Z1390 u89 89) u123 123),Z2814,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z1765,Z3328,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3545,(R u65 Z130 65)⟩,⟨(R u78 (R u76 Z814 76) 78),Z2060,Z4067,(R u78 (R u76 Z814 76) 78)⟩,⟨(R Z1154 u151 151),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u78 Z1529 78),Z2910,(R u78 Z1529 78),(R u78 Z1529 78)⟩⟩,⟨⟨(R u76 Z185 76),(R u37 Z1910 37),Z3668,(R u76 Z185 76)⟩,⟨Z954,(R (R Z2222 u105 105) u123 123),Z4140,Z954⟩,⟨Z1200,Z2594,Z1200,Z1200⟩,⟨(R Z1579 u15 15),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1579 u15 15),(R Z1579 u15 15)⟩⟩,⟨⟨Z400,(R u37 Z1974 37),Z3854,Z400⟩,⟨Z1036,(R u126 Z2358 126),Z1036,Z1036⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u50 Z2765 50),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R u126 Z3304 126),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z2028,(R (R Z3972 u15 15) u79 79),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u21 Z1083 21),(R Z2408 u15 15),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u76 Z1426 76),Z2837,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z1773,Z3375,Z1773,Z1773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1788 u33 33),Z3469,(R u65 Z19 65)⟩,⟨(R u78 Z650 78),Z2034,Z4019,(R u78 Z650 78)⟩,⟨(R u85 Z1104 85),Z2420,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u21 Z1452 21),Z2850,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),Z1869,Z3608,(R (R Z163 u2 2) u12 12)⟩,⟨(R u76 Z822 76),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z4104,(R u76 Z822 76)⟩,⟨(R u85 Z1170 85),Z2485,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R u57 Z2927 57),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩⟩,⟨⟨(R u78 Z284 78),(R u101 Z1934 101),Z3752,(R u78 Z284 78)⟩,⟨Z980,(R (R Z2270 u106 106) u124 124),Z980,Z980⟩,⟨Z1213,(R (R (R Z2618 u52 52) u59 59) u179 179),Z1213,Z1213⟩,⟨Z1588,Z3257,Z1588,Z1588⟩⟩,⟨⟨Z532,(R u101 Z1996 101),Z3903,Z532⟩,⟨(R u21 Z1050 21),(R u126 (R u78 Z2375 78) 126),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1341,Z2795,Z1341,Z1341⟩,⟨Z1656,Z3318,Z1656,Z1656⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1800,Z3506,(R u1 Z91 1)⟩,⟨(R u78 (R Z720 u74 74) 78),Z2046,Z4050,(R u78 (R Z720 u74 74) 78)⟩,⟨(R u21 Z1131 21),Z2437,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u85 Z1475 85),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u76 Z176 76),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3644,(R u76 Z176 76)⟩,⟨(R u50 (R u26 Z901 26) 50),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4113,(R u50 (R u26 Z901 26) 50)⟩,⟨Z1188,(R u50 Z2547 50),Z1188,Z1188⟩,⟨Z1557,(R u57 Z3124 57),Z1557,Z1557⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u37 Z1960 37),Z3810,(R (R Z326 u5 5) u15 15)⟩,⟨Z990,(R u37 Z2291 37),Z990,Z990⟩,⟨Z1220,(R (R Z2644 u113 113) u123 123),Z1220,Z1220⟩,⟨Z1606,(R (R Z3263 u123 123) u125 125),Z1606,Z1606⟩⟩,⟨⟨(R u76 Z547 76),Z2016,Z3914,(R u76 Z547 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2387,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2811,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u42 Z1723 42),Z3323,(R u42 Z1723 42),(R u42 Z1723 42)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1819,Z3522,(R u1 Z104 1)⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z2053,Z4058,(R (R (R Z798 u12 12) u14 14) u15 15)⟩,⟨(R u21 Z1142 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u26 Z1501 26),Z2888,(R u26 Z1501 26),(R u26 Z1501 26)⟩⟩,⟨⟨(R u76 Z181 76),(R u37 Z1906 37),Z3663,(R u76 Z181 76)⟩,⟨Z944,(R Z2218 u105 105),Z4132,Z944⟩,⟨Z1194,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z1194,Z1194⟩,⟨Z1566,Z3227,Z1566,Z1566⟩⟩,⟨⟨(R Z375 u136 136),(R u37 Z1971 37),Z3823,(R Z375 u136 136)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u42 Z2330 42),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1226,Z2683,Z1226,Z1226⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3298,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u76 Z597 76),Z2022,(R (R Z3966 u15 15) u79 79),(R u76 Z597 76)⟩,⟨(R u21 Z1080 21),Z2399,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R Z1391 u89 89) u123 123),Z2815,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z1770,Z3351,Z1770,Z1770⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3547,Z141⟩,⟨(R u78 (R u76 Z815 76) 78),(R u57 (R u42 Z2067 42) 57),Z4069,(R u78 (R u76 Z815 76) 78)⟩,⟨(R u85 Z1157 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u126 Z1530 126),(R u57 Z2923 57),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨(R u76 Z187 76),(R u37 Z1913 37),Z3670,(R u76 Z187 76)⟩,⟨Z956,Z2254,Z4150,Z956⟩,⟨Z1201,Z2610,Z1201,Z1201⟩,⟨Z1580,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1580,Z1580⟩⟩,⟨⟨Z401,(R u101 Z1985 101),Z3866,Z401⟩,⟨Z1039,(R u126 (R u78 Z2365 78) 126),Z1039,Z1039⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u50 Z2766 50),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1634,(R u126 Z3305 126),Z1634,Z1634⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z2029,(R (R Z3974 u15 15) u79 79),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u21 Z1084 21),Z2409,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R u76 Z1428 76),Z2839,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z1774,Z3384,Z1774,Z1774⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1791 u33 33),Z3471,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u78 Z654 78),Z2042,Z4022,(R u78 Z654 78)⟩,⟨(R u85 Z1112 85),Z2425,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u21 Z1456 21),(R Z2855 u117 117),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),(R u37 Z1873 37),Z3611,(R (R Z165 u2 2) u12 12)⟩,⟨Z883,Z2170,Z4105,Z883⟩,⟨(R u85 Z1171 85),Z2486,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩⟩,⟨⟨Z285,(R u101 Z1941 101),Z3755,Z285⟩,⟨Z982,Z2276,Z982,Z982⟩,⟨Z1216,(R (R Z2641 u113 113) u123 123),Z1216,Z1216⟩,⟨Z1592,(R (R Z3258 u123 123) u125 125),Z1592,Z1592⟩⟩,⟨⟨(R (R (R Z533 u9 9) u12 12) u15 15),(R u101 Z1998 101),Z3906,(R (R (R Z533 u9 9) u12 12) u15 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2382,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1358,(R u126 Z2799 126),Z1358,Z1358⟩,⟨Z1657,Z3319,Z1657,Z1657⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1811,Z3517,(R u1 Z92 1)⟩,⟨(R u78 (R Z723 u74 74) 78),Z2047,Z4053,(R u78 (R Z723 u74 74) 78)⟩,⟨(R u21 Z1133 21),Z2439,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u85 Z1481 85),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u101 Z1891 101),Z3649,(R u76 Z178 76)⟩,⟨Z936,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4124,Z936⟩,⟨Z1189,(R u50 Z2548 50),Z1189,Z1189⟩,⟨Z1558,(R (R Z3129 u53 53) u62 62),Z1558,Z1558⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u37 Z1961 37),Z3813,(R (R Z352 u69 69) u79 79)⟩,⟨Z995,(R u101 Z2317 101),Z995,Z995⟩,⟨Z1222,(R Z2645 u123 123),Z1222,Z1222⟩,⟨Z1609,(R u126 Z3292 126),Z1609,Z1609⟩⟩,⟨⟨(R u76 Z548 76),Z2017,Z3917,(R u76 Z548 76)⟩,⟨Z1076,Z2388,Z1076,Z1076⟩,⟨(R Z1388 u89 89),Z2812,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u50 (R u42 Z1726 42) 50),Z3325,(R u50 (R u42 Z1726 42) 50),(R u50 (R u42 Z1726 42) 50)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1825,Z3524,(R u65 Z118 65)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z2054,Z4061,(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨(R u21 Z1143 21),(R (R Z2457 u44 44) u176 176),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u26 Z1511 26),Z2907,(R u26 Z1511 26),(R u26 Z1511 26)⟩⟩,⟨⟨(R u76 Z182 76),(R u37 Z1907 37),Z3665,(R u76 Z182 76)⟩,⟨Z945,(R (R Z2219 u105 105) u123 123),Z4134,Z945⟩,⟨Z1197,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z1197,Z1197⟩,⟨Z1571,Z3231,Z1571,Z1571⟩⟩,⟨⟨(R Z376 u136 136),(R u37 Z1972 37),Z3824,(R Z376 u136 136)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u42 Z2340 42),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1227,(R (R Z2699 u114 114) u124 124),Z1227,Z1227⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3299,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z2023,(R (R Z3969 u15 15) u79 79),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u21 Z1081 21),(R Z2404 u15 15),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z2829 u53 53),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z1771,Z3352,Z1771,Z1771⟩⟩⟩,⟨⟨⟨Z151,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3598,Z151⟩,⟨(R u78 (R u76 Z816 76) 78),(R u57 (R u42 Z2070 42) 57),Z4070,(R u78 (R u76 Z816 76) 78)⟩,⟨(R u85 Z1158 85),Z2482,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R u57 Z2924 57),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩⟩,⟨⟨Z190,(R u37 Z1914 37),Z3696,Z190⟩,⟨(R Z959 u17 17),(R u76 Z2256 76),Z4153,(R Z959 u17 17)⟩,⟨Z1202,Z2613,Z1202,Z1202⟩,⟨Z1583,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1583,Z1583⟩⟩,⟨⟨Z405,(R u101 Z1986 101),Z3868,Z405⟩,⟨Z1040,(R u126 Z2369 126),Z1040,Z1040⟩,⟨(R u57 Z1248 57),(R (R Z2777 u53 53) u62 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1647,(R u126 Z3306 126),Z1647,Z1647⟩⟩,⟨⟨(R u76 Z616 76),Z2031,(R (R Z3977 u15 15) u79 79),(R u76 Z616 76)⟩,⟨(R u21 Z1085 21),Z2411,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u76 Z1437 76),Z2840,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z1775,Z3385,Z1775,Z1775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z1796,Z3500,(R u65 Z62 65)⟩,⟨(R (R Z670 u69 69) u79 79),Z2044,Z4025,(R (R Z670 u69 69) u79 79)⟩,⟨Z1129,(R Z2432 u79 79),Z1129,Z1129⟩,⟨(R u21 Z1462 21),Z2859,(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u37 Z1875 37),Z3612,(R u76 Z172 76)⟩,⟨(R u26 Z894 26),Z2188,Z4107,(R u26 Z894 26)⟩,⟨Z1182,Z2487,Z1182,Z1182⟩,⟨Z1553,(R u57 Z3117 57),Z1553,Z1553⟩⟩,⟨⟨(R u78 Z287 78),Z1958,Z3756,(R u78 Z287 78)⟩,⟨(R Z985 u81 81),(R u37 Z2278 37),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1217,(R (R Z2642 u113 113) u123 123),Z1217,Z1217⟩,⟨Z1597,(R (R Z3259 u123 123) u125 125),Z1597,Z1597⟩⟩,⟨⟨(R (R (R Z534 u9 9) u12 12) u15 15),(R u101 Z2000 101),Z3908,(R (R (R Z534 u9 9) u12 12) u15 15)⟩,⟨(R u85 Z1060 85),Z2383,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2802 u114 114) u117 117),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1658,Z3321,Z1658,Z1658⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1813 u97 97),Z3519,(R u1 Z102 1)⟩,⟨Z777,Z2048,Z4055,Z777⟩,⟨(R u21 Z1140 21),Z2444,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u85 Z1487 85),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z179,(R u101 Z1895 101),Z3651,Z179⟩,⟨Z941,Z2214,Z4126,Z941⟩,⟨Z1191,(R u50 Z2551 50),Z1191,Z1191⟩,⟨Z1560,(R u126 (R Z3208 u125 125) 126),Z1560,Z1560⟩⟩,⟨⟨Z353,(R u37 Z1969 37),Z3817,Z353⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2325 u105 105) u125 125),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1223,Z2679,Z1223,Z1223⟩,⟨Z1614,(R u126 Z3293 126),Z1614,Z1614⟩⟩,⟨⟨Z554,Z2019,(R (R Z3963 u15 15) u79 79),Z554⟩,⟨(R u21 Z1077 21),Z2390,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R Z1389 u89 89) u123 123),Z2813,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R u50 (R u42 Z1729 42) 50),Z3327,(R u50 (R u42 Z1729 42) 50),(R u50 (R u42 Z1729 42) 50)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3525,(R u65 Z129 65)⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z2057,Z4064,(R (R (R Z800 u12 12) u14 14) u15 15)⟩,⟨(R u21 Z1144 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R Z1524 u14 14) u62 62),Z2909,(R (R Z1524 u14 14) u62 62),(R (R Z1524 u14 14) u62 62)⟩⟩,⟨⟨(R u76 Z184 76),(R u37 Z1908 37),Z3666,(R u76 Z184 76)⟩,⟨Z946,(R (R Z2220 u105 105) u123 123),Z4137,Z946⟩,⟨Z1199,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z1199,Z1199⟩,⟨(R Z1577 u15 15),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1577 u15 15),(R Z1577 u15 15)⟩⟩,⟨⟨(R Z377 u136 136),(R u37 Z1973 37),Z3825,(R Z377 u136 136)⟩,⟨Z1033,(R (R Z2353 u14 14) u62 62),Z1033,Z1033⟩,⟨Z1228,Z2753,Z1228,Z1228⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3300,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z2025,(R (R Z3971 u15 15) u79 79),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u21 Z1082 21),(R Z2406 u15 15),(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨Z1425,(R Z2832 u53 53),Z1425,Z1425⟩,⟨Z1772,Z3372,Z1772,Z1772⟩⟩⟩,⟨⟨⟨Z160,Z1866,Z3601,Z160⟩,⟨(R u78 Z819 78),(R u42 (R u10 Z2124 10) 42),Z4075,(R u78 Z819 78)⟩,⟨(R u85 Z1159 85),Z2483,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u78 Z1540 78),(R u57 Z2925 57),(R u78 Z1540 78),(R u78 Z1540 78)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),(R u101 Z1932 101),Z3746,(R (R (R Z269 u2 2) u5 5) u14 14)⟩,⟨Z969,(R u76 Z2258 76),Z4164,Z969⟩,⟨Z1203,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1203,Z1203⟩,⟨Z1584,(R (R Z3237 u59 59) u191 191),Z1584,Z1584⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R u101 Z1988 101),Z3871,(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u21 Z1044 21),(R u78 Z2370 78),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u26 (R u10 Z1305 10) 26),(R u126 Z2793 126),(R u26 (R u10 Z1305 10) 26),(R u26 (R u10 Z1305 10) 26)⟩,⟨Z1653,(R Z3315 u124 124),Z1653,Z1653⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z2032,(R (R Z3980 u15 15) u79 79),(R u76 (R Z617 u74 74) 76)⟩,⟨(R Z1102 u150 150),Z2413,(R Z1102 u150 150),(R Z1102 u150 150)⟩,⟨(R (R Z1442 u90 90) u124 124),Z2841,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z1782,Z3427,Z1782,Z1782⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2503713 ok2503713)
