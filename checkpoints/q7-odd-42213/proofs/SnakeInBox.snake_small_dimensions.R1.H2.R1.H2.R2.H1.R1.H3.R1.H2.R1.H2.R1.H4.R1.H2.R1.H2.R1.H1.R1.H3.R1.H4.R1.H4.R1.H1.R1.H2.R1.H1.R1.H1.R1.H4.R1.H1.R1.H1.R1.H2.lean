import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686285) (lf 8255135771) (lf 139104127525053)) (node (lf 1187857) (lf 3557064724) (lf 53332622934048) (lf 3244331)) (node (lf 14429642899) (lf 1459221259950268420) (lf 1941613) (lf 126453501706256)) (node (lf 10773132750418941878276) (lf 62128917192721) (lf 811091) (lf 125358553464916))) (node (node (lf 11074084997) (lf 16040452263) (lf 68725987057741) (lf 141304359002353)) (node (lf 12013723795) (lf 8254873627) (lf 1876069) (lf 3227975)) (node (lf 720660063086346376) (lf 117661570228358) (lf 139104127590605) (lf 98967321215016)) (node (lf 30239321546759) (lf 5839151123) (lf 1859795) (lf 126459138850916))) (node (node (lf 10134560903) (lf 91882494649641645491191824) (lf 53332690034775) (lf 3252619)) (node (lf 5704687637) (lf 1135012671898730668) (lf 1892455) (lf 3318163)) (node (lf 1826971) (lf 5167947789) (lf 132507192058031) (lf 131953475846196)) (node (lf 819750800968704134) (lf 9003002018649834406084) (lf 8523800631) (lf 819750800968704134))) (node (node (lf 92918464454791) (lf 3691421747) (lf 140202833862863) (lf 3293463)) (node (lf 47832447000599) (lf 2089135) (lf 62129454243941) (lf 3252619)) (node (lf 15100813465) (lf 7449731143) (lf 508967238012370992) (lf 123158187999296)) (node (lf 1044931881915941000) (lf 9076798002144061571222) (lf 13946306041455445753914) (lf 1044931881915941000)))) (node (node (node (lf 1106053) (lf 15906218149) (lf 16846119067) (lf 9445872513899808129212)) (node (lf 2951695242168969052172) (lf 1098977826827436180) (lf 141302345490593) (lf 3211569)) (node (lf 14429905047) (lf 125908377182341) (lf 68727060930637) (lf 98966247473176)) (node (lf 125905692598437) (lf 123709085573265) (lf 2023669) (lf 139652204838996))) (node (node (lf 13221601413) (lf 35737416622121) (lf 6241820749) (lf 141304358904001)) (node (lf 1677893651) (lf 16845873339) (lf 59930162274341) (lf 3162443)) (node (lf 972865490711134344) (lf 745551) (lf 1957999) (lf 123156577386536)) (node (lf 56628540137479) (lf 14698602707) (lf 16980549861) (lf 131956831289446))) (node (node (lf 13355835527) (lf 132504104607919) (lf 69825498701903) (lf 3326211)) (node (lf 117110136283283) (lf 12953510063) (lf 61029808136231) (lf 3309923)) (node (lf 4362346521) (lf 15906513101) (lf 140203773452495) (lf 1490998)) (node (lf 26940786663461) (lf 9003002017000365523092) (lf 17114783975) (lf 26940786663461))) (node (node (lf 92919001391241) (lf 3691405331) (lf 14967070935) (lf 3178789)) (node (lf 10256777027746147745798) (lf 532512) (lf 62129454243881) (lf 3309947)) (node (lf 106113677861009) (lf 14966989007) (lf 9445818464107210014896) (lf 138551351017536)) (node (lf 163831125229612) (lf 123709622509781) (lf 17114816731) (lf 163831125229612)))) (node (node (node (lf 1089541) (lf 1433647) (lf 68725987057755) (lf 69827243663455)) (node (lf 7674638256168252850312) (lf 30239992635415) (lf 9445746397716005126304) (lf 3350935)) (node (lf 17593863946260) (lf 56630687948871) (lf 13429788193594314162220) (lf 116558433779736)) (node (lf 99517413499013) (lf 132506252353681) (lf 2007219) (lf 131955757547606))) (node (node (lf 1105927) (lf 35737416605737) (lf 139103322218715) (lf 141304224555201)) (node (lf 46732801122323) (lf 106115557187765) (lf 486445941139210276) (lf 3342667)) (node (lf 2214813717) (lf 1794255) (lf 69826572574767) (lf 138549740404776)) (node (lf 96218610196615) (lf 50583239802948) (lf 16443547829) (lf 139654083887216))) (node (node (lf 7305658333200028598407) (lf 106114751766673) (lf 12913288357932669026382) (lf 3227913)) (node (lf 117110136283269) (lf 17114341551) (lf 4353927054535982366758) (lf 3244397)) (node (lf 6510092321) (lf 15906611405) (lf 1144046262788145326) (lf 125356540198966)) (node (lf 468400752277372964) (lf 52232641372183) (lf 16577781943) (lf 468400752277372964))) (node (node (lf 1216014783430647814) (lf 12148170899) (lf 17114587351) (lf 3326245)) (node (lf 118207768879251) (lf 17248559265) (lf 7584161833) (lf 98965710602256)) (node (lf 1351717) (lf 13893165199) (lf 9445818463007429755056) (lf 1835104)) (node (lf 12483674284) (lf 123159866687700) (lf 2072701) (lf 12483674284)))) (node (node (node (lf 4630683653) (lf 11879702695) (lf 8389369947) (lf 69827176611934)) (node (lf 3422724115) (lf 531454995955236886) (lf 6913040483) (lf 3293509)) (node (lf 88520954929289) (lf 127008023109831) (lf 132507057823917) (lf 126454038577176)) (node (lf 1026915284316102788) (lf 5839167571) (lf 2023603) (lf 126458870415456))) (node (node (lf 1543626759) (lf 35737416572945) (lf 139103322218701) (lf 3162371)) (node (lf 46730922074117) (lf 139101174472885) (lf 8707908163813707907236) (lf 3293521)) (node (lf 50579682574348) (lf 6241787981) (lf 13503584177088541343790) (lf 1474612)) (node (lf 127004935774343) (lf 117112149942421) (lf 974935) (lf 127004935774343))) (node (node (lf 22541666230281) (lf 132504104607913) (lf 15101321435) (lf 3162391)) (node (lf 30238247673875) (lf 2089147) (lf 9076843046387410583718) (lf 3244399)) (node (lf 53330676293649) (lf 5436465223) (lf 62129856716849) (lf 139650191573046)) (node (lf 792726454291169416) (lf 531472590289027094) (lf 8389615707) (lf 792726454291169416))) (node (node (lf 11745222791) (lf 1482805) (lf 53332690051105) (lf 3309863)) (node (lf 100615582834823) (lf 55531042086981) (lf 132506789388457) (lf 116557896908816)) (node (lf 55528894308389) (lf 62128917192783) (lf 974899) (lf 2064508)) (node (lf 7315234853) (lf 6376104027) (lf 68727664902236) (lf 7315234853))))) (node (node (node (node (lf 155653) (lf 15906250925) (lf 14967087323) (lf 9445872513900345131228)) (node (lf 44532435656713) (lf 846776247694688404) (lf 53332622835744) (lf 3309867)) (node (lf 118209782145171) (lf 125908377247941) (lf 68727060930661) (lf 131951059927056)) (node (lf 10773348923201055662084) (lf 12396644407632502292496) (lf 811059) (lf 126458065109076))) (node (node (lf 13221568645) (lf 1433743) (lf 6510321741) (lf 141304359002337)) (node (lf 12013756563) (lf 67074169126938) (lf 59930162520133) (lf 3260743)) (node (lf 7969714099905612644488) (lf 126457663250566) (lf 139104127590573) (lf 100066832859176)) (node (lf 56628540153895) (lf 14430150867) (lf 1859763) (lf 131956697071716))) (node (node (lf 11208302727) (lf 106114751783081) (lf 69825498701915) (lf 3260675)) (node (lf 46732801122309) (lf 12953542839) (lf 61029942616135) (lf 3342687)) (node (lf 999887088542466190) (lf 7315628109) (lf 140203907735759) (lf 138550545711156)) (node (lf 1035923583082487942) (lf 8117540287063797563540) (lf 7986798679) (lf 1035923583082487942))) (node (node (lf 92919001325703) (lf 3959857203) (lf 15101321423) (lf 3326231)) (node (lf 47832446984211) (lf 1581121) (lf 7047274597) (lf 3162491)) (node (lf 12953329809) (lf 5302181903) (lf 508966138500743216) (lf 125357211287616)) (node (lf 385069) (lf 9076770979996205891734) (lf 17114833147) (lf 385069)))) (node (node (node (lf 1204357) (lf 12684992653) (lf 9224371956933029675162) (lf 9335178535360133824700)) (node (lf 6493974569610265067656) (lf 9002857884217955877012) (lf 9445746397716005191888) (lf 3227955)) (node (lf 118209782145159) (lf 116561924366468) (lf 68726792429645) (lf 100065759117336)) (node (lf 99517145063557) (lf 132505178595473) (lf 2056437) (lf 123159664394326))) (node (node (lf 11074183301) (lf 26941189333009) (lf 8389369941) (lf 141304358772929)) (node (lf 46730922074131) (lf 1532059) (lf 486445941139456068) (lf 3195211)) (node (lf 972865490711117960) (lf 181425459019852) (lf 69826572574823) (lf 125355600674856)) (node (lf 10846928735012546469894) (lf 14430134419) (lf 16980549845) (lf 138553901154406))) (node (node (lf 11208417415) (lf 132503030849681) (lf 69825364451415) (lf 3350935)) (node (lf 99516071190661) (lf 1581239) (lf 4353927054535982596166) (lf 3342691)) (node (lf 6509830169) (lf 14027432077) (lf 140203773452463) (lf 116560447045686)) (node (lf 22542605918217) (lf 9003002018649834291348) (lf 17114783959) (lf 22542605918217))) (node (node (lf 684626317392527492) (lf 11289668611578937106450) (lf 17114587355) (lf 3195173)) (node (lf 10256777044238822162438) (lf 4362469408) (lf 7047274537) (lf 3342715)) (node (lf 123705863905425) (lf 16040730831) (lf 8892402629997261095088) (lf 139650862661696)) (node (lf 1433773) (lf 119311441764505) (lf 17114816699) (lf 1433773)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 6510321755) (lf 69826975227999)) (node (lf 7674638256168252833928) (lf 30239925518358) (lf 9445746397715736690848) (lf 3178821)) (node (lf 13745371906056) (lf 56630687883271) (lf 13429788191944442740780) (lf 117657945423896)) (node (lf 125906229502117) (lf 1080987069898670284) (lf 2056439) (lf 138552827412566))) (node (node (lf 1543577607) (lf 26941055115281) (lf 139103053766869) (lf 141303419248833)) (node (lf 1677893637) (lf 139101174472891) (lf 130307497435301) (lf 3178833)) (node (lf 6241345557) (lf 14631420108) (lf 69826438291535) (lf 139649252048936)) (node (lf 127005338443943) (lf 50583239802900) (lf 16443416757) (lf 139654889193596))) (node (node (lf 1122313) (lf 132504104607917) (lf 12913288357382577635406) (lf 3326217)) (node (lf 954846693886673028) (lf 2089153) (lf 9076870068535266394310) (lf 3309933)) (node (lf 35736342700049) (lf 14832738445) (lf 1974385) (lf 126456051843126)) (node (lf 468396903785332744) (lf 531476438915366982) (lf 16577650871) (lf 468396903785332744))) (node (node (lf 9731956871) (lf 12550856883) (lf 17114587343) (lf 3162407)) (node (lf 10268893319) (lf 106115557105825) (lf 132506789404901) (lf 100065222246416)) (node (lf 29140078370853) (lf 16040845519) (lf 1007735) (lf 1867876)) (node (lf 1417261) (lf 119311374647448) (lf 68727664902236) (lf 1417261)))) (node (node (node (lf 4630814725) (lf 1450159) (lf 53332555767885) (lf 69827176546398)) (node (lf 3422740499) (lf 64874877337622) (lf 194620404039779) (lf 3342661)) (node (lf 119307280507017) (lf 118211393151111) (lf 139104396091597) (lf 131951596797976)) (node (lf 1368103) (lf 6107603027) (lf 2056419) (lf 131956428636256))) (node (node (lf 2617434119) (lf 62126769446953) (lf 139103053717709) (lf 3187075)) (node (lf 46732801155093) (lf 139101174472877) (lf 9003056068993060733092) (lf 3342673)) (node (lf 1319067) (lf 7315529805) (lf 13503584176538181550126) (lf 123157382692916)) (node (lf 127005875364007) (lf 121510599237781) (lf 974903) (lf 127005875364007))) (node (node (lf 9739988966106397196292) (lf 132504104607889) (lf 123710025162959) (lf 3211543)) (node (lf 47830433718291) (lf 1499311) (lf 9076870068535266164902) (lf 3285391)) (node (lf 10625756967207516176400) (lf 6376005711) (lf 62129722499121) (lf 1572928)) (node (lf 1044931881915957412) (lf 531476438915268630) (lf 8389615675) (lf 1044931881915957412))) (node (node (lf 13892706439) (lf 3557179428) (lf 53332555735073) (lf 3326247)) (node (lf 118207768879239) (lf 46734412128261) (lf 128108541542568) (lf 117657408552976)) (node (lf 55528088969221) (lf 53331750412305) (lf 1007715) (lf 2080894)) (node (lf 486415151055273996) (lf 8255152219) (lf 8389492828) (lf 486415151055273996))))) (node (node (node (node (lf 155655) (lf 12684992677) (lf 16846135515) (lf 9445872513900345131196)) (node (lf 2951623176328392572936) (lf 1098981675319574692) (lf 53332488618016) (lf 3326251)) (node (lf 12282159239) (lf 117111747289221) (lf 62129722662989) (lf 138548129792016)) (node (lf 10773348927599370608644) (lf 12396716465226540220432) (lf 679987) (lf 131955623329876))) (node (node (lf 10000375941) (lf 1958063) (lf 8389402717) (lf 141304359002305)) (node (lf 7748434236364146507923) (lf 1548475) (lf 59930430971973) (lf 3293511)) (node (lf 972865490711134356) (lf 647245) (lf 1080994217999302828) (lf 105564391079976)) (node (lf 56627600613383) (lf 14698586323) (lf 1728691) (lf 138553766936676))) (node (node (lf 13355786375) (lf 132503030849705) (lf 53332690001999) (lf 3293443)) (node (lf 99516071190675) (lf 1581243) (lf 61029808365639) (lf 3162467)) (node (lf 1318945) (lf 14027432133) (lf 140203907735727) (lf 139650057355316)) (node (lf 1035927981531652230) (lf 9003002018649834406036) (lf 7986798647) (lf 1035927981531652230))) (node (node (lf 84122371432581) (lf 3557187603) (lf 17114603743) (lf 3277083)) (node (lf 47832446984199) (lf 4362469408) (lf 57731273498665) (lf 3187075)) (node (lf 15100813457) (lf 7449862223) (lf 141303419363537) (lf 126456722931776)) (node (lf 483373) (lf 9076798002144061472918) (lf 16980599003) (lf 483373)))) (node (node (node (lf 1204359) (lf 15906349229) (lf 1810525) (lf 9445872510601273245884)) (node (lf 7674566190327676371080) (lf 1098981675319459988) (lf 8302034753247350751392) (lf 3309875)) (node (lf 1253401) (lf 125358017388676) (lf 68726792429613) (lf 105563317338136)) (node (lf 125906229469349) (lf 132506252353741) (lf 2007267) (lf 125358687682646))) (node (node (lf 13221666949) (lf 62125695688745) (lf 8389369933) (lf 141304224686305)) (node (lf 3556941843) (lf 12550824091) (lf 486445941139456036) (lf 3244363)) (node (lf 1270064576834265106) (lf 1695949) (lf 62129856897103) (lf 126455112319016)) (node (lf 10847144907794660253702) (lf 1744981) (lf 16980549813) (lf 139653412798566))) (node (node (lf 13355901063) (lf 106114751766697) (lf 69825364418639) (lf 3178761)) (node (lf 117108257235077) (lf 17114341559) (lf 4353927054535982596134) (lf 3178861)) (node (lf 4362346513) (lf 14832738501) (lf 131407143362735) (lf 117659958689846)) (node (lf 26940786663433) (lf 1761367) (lf 17114783927) (lf 26940786663433))) (node (node (lf 756683911430455428) (lf 12282405043) (lf 140202699579599) (lf 3227941)) (node (lf 10268893331) (lf 4362469408) (lf 7584161893) (lf 83572547584016)) (node (lf 123708011454617) (lf 14966972615) (lf 9445818464107209818288) (lf 1736788)) (node (lf 1532077) (lf 123709622509721) (lf 16846119099) (lf 1532077)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 68725718605909) (lf 572024230805094494)) (node (lf 1204243) (lf 64874877435942) (lf 9445746396616225063072) (lf 3195205)) (node (lf 17593863946248) (lf 1468220762757849094) (lf 139104396091621) (lf 123155503644696)) (node (lf 125906229436549) (lf 1080978823360118928) (lf 2023651) (lf 139652339056726))) (node (node (lf 2617319431) (lf 62125695672361) (lf 123709890928845) (lf 1157564759124345024)) (node (lf 3556974613) (lf 139100906021045) (lf 9003074085041039229124) (lf 3211601)) (node (lf 6241394709) (lf 1679437) (lf 69826438291503) (lf 100067638165556)) (node (lf 100616656707719) (lf 46734747664404) (lf 1040503) (lf 100616656707719))) (node (node (lf 22541666164743) (lf 132503030833297) (lf 123710025195735) (lf 3211535)) (node (lf 954862087049461892) (lf 1532087) (lf 9076870068535266394278) (lf 3342701)) (node (lf 53328528744465) (lf 15906480269) (lf 62129856946257) (lf 131953610063926)) (node (lf 468400752277372936) (lf 423386199232135190) (lf 2056315) (lf 468400752277372936))) (node (node (lf 11745239183) (lf 12282388627) (lf 1843297) (lf 3211559)) (node (lf 12282175639) (lf 1153027620096835744) (lf 128108608659625) (lf 105562780467216)) (node (lf 55528357437477) (lf 8781650092566125265038) (lf 974947) (lf 1884262)) (node (lf 3288703013) (lf 123159866687640) (lf 8389607532) (lf 3288703013)))) (node (node (node (lf 9463472261) (lf 16040468655) (lf 68725987057749) (lf 69826908110942)) (node (lf 10134659219) (lf 12282290327) (lf 15504023779) (lf 3162439)) (node (lf 119307817394325) (lf 127007486173319) (lf 139104396091565) (lf 138548666662936)) (node (lf 30239724216359) (lf 5704933395) (lf 2056403) (lf 138553498501216))) (node (node (lf 4764917767) (lf 62125695639569) (lf 1135030266232520908) (lf 3195139)) (node (lf 3556941829) (lf 139100905971885) (lf 9003074083391570215076) (lf 3211615)) (node (lf 1319063) (lf 6241755205) (lf 140203907735783) (lf 125356405981236)) (node (lf 127005338427527) (lf 119311307415701) (lf 8523800679) (lf 127005338427527))) (node (node (lf 9740061023700435124228) (lf 8855234388183685070992) (lf 140202833862871) (lf 3227927)) (node (lf 30238247673863) (lf 17114259631) (lf 9076870067985174806694) (lf 3309935)) (node (lf 10805780625) (lf 7449747535) (lf 508967238281003088) (lf 116561118134336)) (node (lf 1044928033423917192) (lf 9076798002144061571270) (lf 8523833435) (lf 1044928033423917192))) (node (node (lf 13892968591) (lf 3557179412) (lf 53332622934096) (lf 3162411)) (node (lf 118209782161559) (lf 55531042021381) (lf 131957033582760) (lf 123154966773776)) (node (lf 55528894341157) (lf 62128917192781) (lf 1007699) (lf 117661971955796)) (node (lf 11879686309) (lf 6376087635) (lf 141304224653501) (lf 11879686309))))) (node (node (node (node (lf 141838207991812) (lf 11611185293) (lf 16846151899) (lf 9445872513900345000124)) (node (lf 2951695233922430500872) (lf 1098981675319574676) (lf 123710025212065) (lf 3178801)) (node (lf 14429642887) (lf 125907840311429) (lf 62129722662957) (lf 139647641436176)) (node (lf 99517413531813) (lf 132506252353743) (lf 549504032302579762) (lf 138552693194836))) (node (node (lf 11074117765) (lf 1450033) (lf 68725718556749) (lf 141304358904033)) (node (lf 1220629) (lf 12685107355) (lf 57731139018789) (lf 3342663)) (node (lf 972861642219094152) (lf 745549) (lf 1135039063399170220) (lf 1376296)) (node (lf 56628540203047) (lf 14295916691) (lf 9224480056518695862450) (lf 139653278580836))) (node (node (lf 11208351879) (lf 106114751783057) (lf 69825498701911) (lf 3318163)) (node (lf 117108257235091) (lf 17114341563) (lf 56631493189671) (lf 3195235)) (node (lf 2214797329) (lf 14832771277) (lf 132507191861423) (lf 105565330604086)) (node (lf 1384489) (lf 9002984002601856041108) (lf 7986667575) (lf 1384489))) (node (node (lf 92919001325701) (lf 3959873587) (lf 140202699612375) (lf 3211553)) (node (lf 10256632912558071889926) (lf 532528) (lf 7584161895) (lf 3219847)) (node (lf 15101075617) (lf 14027448519) (lf 9445818464107210014928) (lf 131954281152576)) (node (lf 483375) (lf 9076798001593970114710) (lf 16980598971) (lf 483375)))) (node (node (node (lf 9798992004) (lf 15906218125) (lf 53332555817045) (lf 2089087)) (node (lf 7674638256168252850316) (lf 1499191) (lf 9445746397716005191840) (lf 3326259)) (node (lf 18143619768341) (lf 1630279) (lf 13429734148748914294828) (lf 1245208)) (node (lf 125905424130181) (lf 123709085556881) (lf 2007251) (lf 126458199326806))) (node (node (lf 13221798021) (lf 35737416622097) (lf 123709890978005) (lf 141304224686273)) (node (lf 5704425491) (lf 16845856923) (lf 468429893160960036) (lf 3293515)) (node (lf 119859250946194) (lf 1794253) (lf 69826572574799) (lf 131952670539816)) (node (lf 10847144912193109417990) (lf 51132995510293) (lf 16443547861) (lf 138554572243056))) (node (node (lf 13356032135) (lf 132503030833321) (lf 12913153249393756520526) (lf 3211529)) (node (lf 117110136316053) (lf 1581231) (lf 4353900032388126785574) (lf 3195245)) (node (lf 6509830161) (lf 15906480325) (lf 1080995317645164718) (lf 123157516910646)) (node (lf 26940786647049) (lf 52232641470487) (lf 16577781975) (lf 26940786647049))) (node (node (lf 112161729912964) (lf 12550840499) (lf 14967038159) (lf 3309861)) (node (lf 100615582834835) (lf 17248559281) (lf 7047258153) (lf 92368640737296)) (node (lf 123708011454609) (lf 16040714439) (lf 9445818464106941382832) (lf 1753174)) (node (lf 1532079) (lf 123709622493337) (lf 1144052860663316666) (lf 1532079)))) (node (node (node (lf 2483200005) (lf 7449468967) (lf 6241869909) (lf 69827176611950)) (node (lf 1543675923) (lf 64874877435926) (lf 1859683) (lf 3227973)) (node (lf 17593863929864) (lf 1468229558850871302) (lf 132507057823949) (lf 125354526933016)) (node (lf 810742502202318980) (lf 1728595) (lf 2023635) (lf 125359358771296))) (node (node (lf 4764803079) (lf 62126769446957) (lf 139103322218709) (lf 1157564758318907584)) (node (lf 5704458261) (lf 106115557138605) (lf 9003074085041039229092) (lf 3244369)) (node (lf 6241296397) (lf 5436448837) (lf 13503521126143398363182) (lf 105565196386356)) (node (lf 127005875314855) (lf 50583239688212) (lf 974951) (lf 127005875314855))) (node (node (lf 22541666164741) (lf 106114751733905) (lf 140202833862875) (lf 3244303)) (node (lf 1237015) (lf 17114292407) (lf 8781695141208057757862) (lf 3211631)) (node (lf 53330676293657) (lf 1695823) (lf 62129856946225) (lf 138550679928886)) (node (lf 468400752277356552) (lf 531476438915366934) (lf 8523849851) (lf 468400752277356552))) (node (node (lf 13892722831) (lf 837769598330101906) (lf 53332690051153) (lf 3227943)) (node (lf 14429659287) (lf 1613893) (lf 132506789404841) (lf 1179664)) (node (lf 29139809902597) (lf 1712209) (lf 974931) (lf 1966192)) (node (lf 7315267629) (lf 1794139) (lf 8389607516) (lf 7315267629)))) (node (node (node (lf 10000343173) (lf 1433767) (lf 6510321749) (lf 9445881521099734106334)) (node (lf 12013707411) (lf 1107986125593821334) (lf 15436906723) (lf 3211591)) (node (lf 119307280490633) (lf 127008023044231) (lf 132507057627309) (lf 139648178307096)) (node (lf 56628003282983) (lf 6107619411) (lf 2056371) (lf 139653010145376))) (node (node (lf 4765048839) (lf 62126769446929) (lf 1826911) (lf 3227907)) (node (lf 5704425477) (lf 864795044787683500) (lf 9003074085041038983332) (lf 3277151)) (node (lf 1826977) (lf 7315497029) (lf 132507192058063) (lf 126455917625396)) (node (lf 127005875298439) (lf 121510330671253) (lf 8523800663) (lf 127005875298439))) (node (node (lf 84122371432583) (lf 1466419) (lf 15101321431) (lf 3277079)) (node (lf 47830433718279) (lf 2089143) (lf 1908841) (lf 3342703)) (node (lf 12953329817) (lf 6375989319) (lf 508967238281003056) (lf 117660629778496)) (node (lf 1044931881915957384) (lf 8191327264458147414166) (lf 8523833403) (lf 1044931881915957384))) (node (node (lf 927837190414786694) (lf 29140413874196) (lf 436900847076114464) (lf 3195179)) (node (lf 12282159251) (lf 1459212463857246212) (lf 131957033566376) (lf 125353990062096)) (node (lf 55528894275589) (lf 53331750395921) (lf 1007667) (lf 123159530176596)) (node (lf 12685025453) (lf 8255168603) (lf 141304224522429) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed63a984e70ea9 0xa0e14185910519 0xf5a2c8c5d70c31 0xb440f847b78732) (w 0x15f430c47b9858e 0x15dc1ea47bb8aee 0x162c30443d587b6 0x2ec13e43db8c1a)) (q (w 0x11b41ee460984c2 0x160c14c460d8b96 0x163425f47bd899e 0x67414a44b98972) (w 0x19a4340818303d2 0x18e431f863b0c82 0x135225fc5c1000e 0x4423dfc5990b46))) (q (q (w 0x14ac30b47c181c2 0x6340c385248f87 0x16941dc834f0516 0x165c2ce861e8773) (w 0x1454016830c8f8b 0x179430183c1078a 0xa5a3e3c3a50b56 0x16141eb47c98afe)) (q (w 0x163c1e147cb8af2 0x16741e243c38796 0xa5a1e5c5ab0c06 0x178c30147cd84c2) (w 0xe641d947cf8b56 0x1f4e2e583e08fa3 0x175c2fb47d581ee 0x1f66079800e8faf)))) (q (q (q (w 0x165c1f247db81da 0x2d413e43df87be 0x1d0c28a873c87cb 0x59c3b447dd8e82) (w 0x58409447df8f3a 0x1f8e16781f08fc3 0x57c09442c5858a 0x1f9e24c84ca8fcb)) (q (w 0x1fa62f186250c0d 0x1aaa3f5c0cf0789 0x178c30347ed8dce 0xae42d687e88fdf) (w 0x178c15e86068fe3 0xb840f847f38c46 0x1dc41f7876c8feb 0x1dc41f6876e8fef))) (q (q (w 0x5843f287608ff3 0xa8409647fb8252 0xb7c3a3412d8802 0x175c30a42a18ed6) (w 0x1ff6130827e8803 0x18523ffc45f07c1 0x107c1db48018afa 0x20162f186049007)) (q (w 0x1fba3f5c5b30fd5 0x16d430b48078c46 0x202e0c381f09013 0x7c2406c599050d) (w 0x96417a480f849a 0x204e06787389023 0x14541ed48158eda 0x191e3238660902f))))) (q (q (q (q (w 0x1e12330c5b50c31 0x186240cc741019e 0x1b04357481b8baa 0x20760f4832b0d06) (w 0x207e0648271050d 0x181a410c5450ad1 0x20962d688238572 0x1a160f4864b0d09)) (q (w 0xed2413c3a30789 0x61c3dc48298732 0x20b62c184ae9057 0x1f52417c5e703e1) (w 0x1b8432e47d588e2 0x198e32586628cbb 0x7c2418c1fd03e1 0x122430342d785ae))) (q (q (w 0x20ce22f83de8913 0xa7a41ac5dd0c31 0x102a41bc5970b4a 0x57c09048398bca) (w 0x20f621c848a9077 0x7a241fc5cd053d 0x14ac30e46838d06 0x126429584ca9083)) (q (w 0x147412785709087 0x211e3dd83d6908b 0x3a424c5d3053d 0x17da07cc0f901de) (w 0x514176484b884a 0x213e2e08294909b 0x169a428c23f05d9 0x161413e45ed8bda)))) (q (q (q (w 0xcac3f686d690a7 0x187a42bc53710ab 0x1b8431f48598bc6 0x2176003868110b7) (w 0x217e15a82bd03e1 0xcac003885b0d59 0x2186130827a90b7 0x12b2431c6e10d59)) (q (w 0x111c1e948658af6 0x98414a48678b7e 0x1922435c5c110d3 0x160425546498c96) (w 0x8140f8464b8762 0x9b4144828705aa 0xec417b84b490db 0x21c60bc81d090df))) (q (q (w 0xeca439c5d70be5 0x21de20f88758182 0x21e63a885030ea9 0x15a41b3851f0665) (w 0x80c2b3451f8ade 0x17ac0f8487b8ade 0x21fe11382ec90fb 0x155c2fa48818ade)) (q (w 0x190431f80069107 0x190602c81148c7f 0x1b7a2f6c3a90bd9 0xcfc2f948858d0a) (w 0x22261368284910f 0x1dca445c1b303e1 0x21740f4488d85fa 0x17dc2bf827c90bb)))))) (q (q (q (q (q (w 0x1a0634081e8911f 0x1d22448c5830529 0x12aa449c727036e 0x1ab419548958af6) (w 0x225e15881f08d5b 0xec444cc57d0bed 0x227610282869137 0x1bda051c0a304ed)) (q (w 0x148c25b489f8702 0x228e2bf86189143 0x18e631d8639000d 0x120231dc41f0765) (w 0x52c24048a5883e 0x22a606e8114914f 0xa4a455c0a70221 0xf12149c29b0af2))) (q (q (w 0xa6214dc0a7081a 0x12ea456c3d90b0a 0x15fc2fb48af8612 0xe9c13a85a69163) (w 0x22d620f87d09167 0x22d245bc0650119 0x170430c48b98182 0x22f6060827c9177)) (q (w 0xf8245fc0a70765 0xab42d348c18746 0x1fb435e42af855e 0x114e22987ed8656) (w 0xf4a461c23905d9 0xadc44b48c58afa 0x231e10282c0912f 0x1232464c2f70785)))) (q (q (q (w 0xe8c1e348cb86ce 0x233e0a482ec919b 0x17da468c14505d1 0x160c25648d38856) (w 0x235e21587d091ab 0xae430285230f71 0x9443dc48d98bc6 0x7f414248db85ea)) (q (w 0x237610186050b3e 0xeca46fc52b0c29 0x116c1ee48e18856 0x239602c86f691c7) (w 0x1a52473c4990999 0x23a635a86958dce 0xa12475c5d711a5 0x23b60f6826f0332))) (q (q (w 0x23be026804f053d 0x133a2a8c36f0aa1 0x127426a48f18b02 0x23d6021812891e7) (w 0x32c09580210511 0x23e62bd84ca91ef 0x23ee17a82530589 0x124a47ec3870925)) (q (w 0x116c24948ff88be 0x140c2fa4901870e 0x14a418784dc9207 0x241e28184b0920b) (w 0x24260cd80d7053d 0x242e094801f0249 0xa2414382a5118d 0x243615b82c4918f))))) (q (q (q (q (w 0x243e17a82510589 0x167c1434911921a 0xed420680a70c0e 0x94c0f849138762) (w 0x245617a82c30592 0x1f5a478c8f107b1 0xb0c0f84917881a 0x246e2da85909233)) (q (w 0xa0a48ec3e91181 0x1dd248fc01f0042 0x1454302492189d6 0x24962da88409247) (w 0x20c2493c8eb0f05 0x11426c48318436 0xa3413788309253 0x1eda146c2f5050e))) (q (q (w 0x33c1e3492b8b72 0x16342d18284925b 0x16342d18288925f 0x16cc1d1892c9263) (w 0xd561aa806e9267 0x225a324c649000d 0x13bc3d149358492 0xb2444b493789e2)) (q (w 0xb7416b493985ea 0x9b410f829e85af 0x164c2f381f11277 0x227644e8288927b) (w 0x157a3e9c45d0fa5 0x1264267493f8a56 0x14042ea860a9283 0x21b649d886c9287)))) (q (q (q (w 0x1bda16ec2dd10bd 0xf124a2c777047a 0xacc0f84947886e 0x30447049498576) (w 0x253624e84d29297 0x1a5a4a7c023078d 0xc04431c32b10c6 0x254e278877692a3)) (q (w 0x24523fac2d90fe9 0xbd249ac939126a 0x12f249cc2b704a6 0x255e30189558b36) (w 0x662146c2b90519 0x28a103c027040e 0xfac49940a3855a 0x1fce2d687f2855b))) (q (q (w 0x22ba450c5a91141 0x16cc49648af8b5e 0x24ce2de87c2925b 0x23724abc5a912ad) (w 0x38415048dd857a 0x243e0b1890e92b3 0x2362488c1631221 0x16b448948d98b52)) (q (w 0x191632280069227 0x1a31ec63d000d 0x19f40f440078c86 0x7a633f81e88c87) (w 0x9aa33ec68b04d5 0x1a3c135467f8d1a 0x1a2e354832a84d7 0xcaa346c6ab0655))))))) (q (q (q (q (q (q (w 0x1ac4195468f8d5e 0x1aa6365849a8657 0x126a355c6c70935 0x1b1424d46af8d92) (w 0x1ac637585e08937 0x1782362c6e90bc1 0x1b9432c45e18dc6 0x19ce37286728cb3)) (q (w 0x190a34ec6e50d39 0x1b9434546438dca 0x126e372849a8d17 0x19aa2f0c6e50bc1) (w 0x1b9c367466b8dce 0x18f6373863c8d8f 0x1a320f4c6e703d1 0x1b9c355468d8dce))) (q (q (w 0x194637086508d57 0x19da336c6e10cd9 0x1b8434b46778dc2 0x1a8637086a08d2f) (w 0x1a8a33ec6e10cf9 0x1b6c00346a38db6 0x1a663608698800f 0x1ae2352c6c10d49)) (q (w 0x1b0432246b98d82 0x1a3e360868e8c8b 0x19ea338c6910ce1 0x1a44329467b8d22) (w 0x9ae348826a8ca7 0x1f1a348c5ad11b9 0x163c1dc432f865e 0x1b0631288d88773)))) (q (q (q (w 0x16842fd85010979 0x16bc1e183c7081a 0x5e4416827a8d93 0x1b3e27787728d97) (w 0x5dc132826310b9 0x66236dc28104fa 0x1b86144889d0042 0x1b8e0db85d109b1)) (q (w 0x1b9628b838d0acd 0x1494373c20d0c0d 0xf0c1a7859d0dd3 0x10dc1e585ab078a) (w 0x227416082868dd7 0x9f22f5c59f0bd6 0x3041da47c784c2 0x31c066800e905b))) (q (q (w 0x7dc19f881c91b3 0xa2246ec4ad095e 0x13b43d8495b8316 0x13b43aa495d8f4e) (w 0x13b43b9495f8ea2 0x1e9427687ae92c3 0x17ae2c585ea92c7 0x259627184ed0f51)) (q (w 0x122a374c6e90c05 0x5e413d4967870e 0x91c128891892d3 0xb244a4491985ea) (w 0xf2248cc91912d7 0x14a430b496d85ee 0x86c111808a92df 0x25ce015828492e3))))) (q (q (q (q (w 0x7c4476c8ed04de 0xa3417a86910436 0x25de34982fe92eb 0x25e6256857b0be5) (w 0x25ee1ce839b10b5 0x25ea4bec2090a49 0xd444be497f80aa 0x181c101882e92fb)) (q (w 0x69442e420387b6 0x16b44ba482f833e 0x8240cc485d8572 0x167c14282870056) (w 0xa1a4bac3db0c0e 0x7c2476c26f11da 0x18fa123c251048e 0x68c266425181b2))) (q (q (w 0x20d24c0c4990a56 0xdf419548358886 0x16741f1498386f2 0x185c2ef8684930b) (w 0x261e41a85591306 0x18fc4c4c0b3022d 0xa5406e80d9039a 0x1ab43418267052e)) (q (w 0x239a4c5c4230d1e 0x197c075498d8346 0x36442d498f800e 0x14a421f861e9323) (w 0x1404206855f0902 0x172c2f188050c0e 0x26562ea86069327 0x25fa4cbc23b05d9)))) (q (q (q (w 0x2dc08b83b300ae 0xdf41bc897f883e 0x266e20f84849333 0x144a4ccc14b1332) (w 0x19224cec68f0da6 0x154324499f81ba 0xa5a4d1c0571343 0x1a14324826701b2)) (q (w 0x5ec0ba81a1033a 0xa5a4d2c1d703aa 0x26a606c89a784d2 0x268e4d489a31349) (w 0x1a024d2c4a30b0d 0x103c1d849ab833a 0x26be2218480935b 0x6bc0e849b1881e))) (q (q (w 0x74448481109367 0xb2c16987589213 0x26de2c28296936b 0x23a4dcc5e70c0d) (w 0x104c4d749bb80ee 0x260c4d18772935f 0x19224dec77b106a 0x7440eb81a100ae)) (q (w 0xcac4d1899d03f2 0x120c209842306ca 0x26f42b18561090a 0x268e2dd85f11352) (w 0x12ac256817b05fd 0x26f616587489353 0xa1c0b880a71211 0x24262e9826d1112)))))) (q (q (q (q (q (w 0x13c40a589a31379 0x268c31289929347 0x264e278814b0b5a 0x4424d1c02f0619) (w 0x268a4dfc0d90152 0x68c26749c1869e 0x1d6a4e2c4991387 0x52c4c989c785da)) (q (w 0x17044c049938ede 0xd461a886069303 0x271a4e4c0d10789 0x264e4c982b90296) (w 0x14bc2ae89430c29 0x272e2bf82949287 0xeca4e6c1a10531 0x14042ae49cf881a))) (q (q (w 0x94606e825093a3 0x16ec11a822d1315 0x120c224848507f2 0x16ec11a822d130e) (w 0x262e169877a930f 0x8ec3ad89bd130e 0x1d6a4c3c14b1326 0xae43ad49939316)) (q (w 0x454059899e93a7 0x12aa4cfc117137e 0x175c48149d58a06 0x276621285fa93af) (w 0x1e1c3c089db8a06 0x26a24ccc9871332 0x218e2bd85d910c6 0xdf443184250be5)))) (q (q (q (w 0x218e281856306f2 0x114a4eec0a70789 0x277e3eb85f70bb2 0x10942fd855b0909) (w 0x27864c387790296 0xf7a4f1c2670b0d 0x176c2fb49e588de 0x1de4431877293cf)) (q (w 0x261c4cc83ad13c2 0x85430b486389e2 0x266610a861c930f 0x25ba4f0c6251009) (w 0xec31c496f8baa 0x2ac254811503a6 0xecc1d880590172 0x1a2c35c839b070a))) (q (q (w 0xd6c28886cd0da6 0x2ae24284810676 0x2784369c51d0f71 0x27ae34686b493d3) (w 0x15408a803b03a5 0x27ae4f5838493db 0x90428886c70d11 0x14424f7c1f70676)) (q (w 0xcec4f8c68b0d9a 0x7dc05549f383ee 0xd6c17c897e8157 0x2ac32584850902) (w 0x74a055c8630296 0x1474162497f80ae 0x27de0fb89f093eb 0x272e10989cb130d))))) (q (q (q (q (w 0x15ec24c85370c29 0x7940fa88dd13f3 0x1a3434486d70482 0x904321868693f7) (w 0x1a1e00c84b08c87 0x1474302896f0ad9 0x25be3aa862f058a 0x160c4fec1c90529)) (q (w 0xcdc4ffc4ab0962 0x272c4f789eb1403 0xb8c1bb822712de 0xae42d682cb0b6a) (w 0x28160fb85109407 0x1a6a503c2670529 0x282600c82ff0c92 0x2824258817b10b5))) (q (q (w 0x282e04b80dd13e2 0x282a506c26d050d 0x188442c4a0b8886 0x4540e68298941f) (w 0x284e00c81169423 0x18f40bd80570962 0x160c50880d901ba 0x1a543638a051352)) (q (w 0x28562dd83850d6a 0x25be15c85ad12dd 0x280e221835b1405 0x45c08a8a0b0e91) (w 0x280c02c823306fe 0x1d52501c35b0596 0xb2c505c75913d2 0x285250bc2b90b5a)))) (q (q (q (w 0xcec4ff4a1986b6 0x16ec50c89ff866e 0x27a43bd4a17942e 0x280c50b8081128a) (w 0x16b424084850572 0x179418c83328103 0x125c24c85a70eea 0x174c13684ab07ce)) (q (w 0xe8c0848335066e 0x1db44f5874913e6 0x198c19543358b5a 0xcd224bc9ed01d6) (w 0x110c1ad843f10c6 0x27ac4f98a00866b 0xd6c43183350b6a 0x8e43ad43358886))) (q (q (w 0x169c29e849e8cc7 0x172c310885904da 0x1dec3a483a30bc6 0x218c2d687770eda) (w 0xcd63318335087e 0x25162dd89ff1429 0x14a429e898d0ec9 0x1dac31085cb10b2)) (q (w 0x251419a49e98ece 0x2ac43180810cc6 0x52c242848106b6 0x2ae29b86168103) (w 0x160c26743358bbe 0x20604087788cc7 0x161a4a2c2130525 0xbe432549f38932)))))))) (q (q (q (q (q (q (q (w 0x1adc1c249ff8a16 0xd6c4ef46b78c7e 0x17ca500c48513bf 0x280e2858337112a) (w 0x28060a584851402 0x20250ac8e90709 0x11c43b540819402 0x20604088a69403)) (q (w 0x239a50bc03d099d 0xa2a50cc2150426 0x27a43b44a1b8572 0x15c05c811693d3) (w 0x287e24c84ac943b 0xecc1db82f912f5 0x25ee44b8282876f 0xd7c510c3650995))) (q (q (w 0x284e02b8a129447 0x45c08a80970c91 0x2832512c1cf02f6 0x285a513c5ad0572) (w 0x27bc2564a178076 0x28444a281cf0b06 0xcdc17f4a29822a 0x28ae19d8a0485ff)) (q (w 0x1b4434d82ff0962 0x15ba516c63f0c92 0x5ec3434a2f8a7a 0x18e4512897e8d0f) (w 0xa2a4bfc6cd0daa 0x25ec3b485ad10be 0xae4444497b84da 0x29c4bd4a318b5a)))) (q (q (q (w 0xb343d9497b822e 0xae45054a339462 0x28d63ab87470b5a 0x1d5c3a3862f0ea9) (w 0x1a24211868c946f 0x73c4bd82110482 0x27c251cc17103ea 0x237425681e50686)) (q (w 0xcf41a184b091bb 0x1ab4054863e93e3 0x1b744c380aa9477 0x287c256868f0af6) (w 0x16d451c89f113ee 0x2ae22483f908f2 0xe4042c1370109 0xe604b817b131e))) (q (q (w 0x25c01c89f1092d 0x2ac02c8115022e 0x11e423b83f90892 0x2ae2ef86188073) (w 0x125e4cc81f50c86 0x1b5c207869505fd 0x18541ae853713f6 0x12b4258857b1426)) (q (w 0x26644f78497143e 0x125e24183390b6a 0x35c2e9893b12f5 0x237234ac059022a) (w 0x5c441a86190af6 0x120c24b837b0d2a 0x28dc01c89990296 0x237643185b50102))))) (q (q (q (q (w 0x1a2406e80d90c79 0x73c0bd8241022a 0x2644508497b83ea 0x12b425885831426) (w 0x263e4f689f113ee 0x18f432a80710109 0x45408b80dd01b2 0x263c0e7817b12f6)) (q (w 0x11e423b83f90892 0x1b641ae8536810b 0x15ec509863f0c2a 0x12b425889ed01b2) (w 0x27bc4bd8a29143e 0x12aa23bc5b51396 0x28ac4fc89a9075e 0x28944bf869b0dbe))) (q (q (w 0x1b6619c85b50392 0x1b6636c8835131d 0x45408b80dd01b2 0x120c23b805906f6) (w 0x23744e580850296 0x11de2da808110c6 0x1d5415c89f507b5 0x103401c87570e8e)) (q (w 0xe44e580848073 0x167c30340398b6a 0x16b415c80858516 0x1a543ab874711bb) (w 0x1a5602c8117014e 0x1a1c25883af1459 0x1b3432c80ea8d0f 0x5c44f686871456)))) (q (q (q (w 0x45c04b840d0d2a 0x1b62075c059022a 0x45c04b80eb01ba 0x125c02c837b022a) (w 0x218c01c89990906 0x52c23b85b50102 0x3ae0ab82e88073 0x1a1436a40398072)) (q (w 0x11de2ef866086f7 0x125e31086250ecd 0x125c3b5862f0f61 0x19661d78a08892f) (w 0x1ebc3b486290f65 0xb2c1504497892e 0xb743034687946a 0x1da43b585ad0bc6))) (q (q (w 0x1a5624b8a351466 0x1a52366c3430955 0x16b40424695881a 0x1b6650089e8810b) (w 0x23744bdc2d30f65 0x16ec08b80a70db2 0x10340b881cf0d2a 0x16cc3c341cf892e)) (q (w 0x9a432c84ae8d2b 0x27b450881110b06 0x196425846d993e2 0x27b431f86d1140a) (w 0x45c36c80d913e2 0x19662dd81170166 0x25fc50288910959 0x1b6406c8659039a)))))) (q (q (q (q (q (w 0x1a1c2dd89ed13e2 0x20401c814b039e 0x126450b403990c6 0xb7c3d941cf8b6e) (w 0x1a1e1d183c88cb3 0x250201cc0eb0071 0x15c4c446d18b6e 0x250628086028db3)) (q (w 0x1124241835d0c29 0x225644a85f492ff 0xe24c4c02f001d 0x3a01cc081084a) (w 0x15445440818192 0xe601c87729153 0x17ea4c7c01703a5 0x15c0eb499183ee))) (q (q (w 0x16dc47349a982f6 0x27b601c82ec93d3 0x242234ac5ad0d29 0x1d6c34a82c9112e) (w 0x179c3f14909884a 0xae41ed86070a3a 0x1d1c3aa8a370eae 0x218c21286951212)) (q (w 0x1f8e4f6840d0072 0x18bc356899512fd 0xae43f487770ef6 0x1de2484c6950ef2) (w 0x18fc48449958572 0x104c21189bf0eb6 0x16ec45489a9084a 0x103401c88630fc6)))) (q (q (q (w 0x1f8e0a5841f13da 0x271a484c43f07bd 0x3643a449bf8072 0x5c425840d98c7a) (w 0x27b63178776938f 0x192e19b833b0c95 0xe7402a80590d6d 0x192c05b83b3022e)) (q (w 0x2874242848106b6 0xc3c484464b90c6 0x192e3f1864a8d6f 0x1ec2484c2550ad9) (w 0x28524f7c70704b6 0x12024fcc2ff066e 0x277e2428a0313be 0x28d44fdc5bb052d))) (q (q (w 0x36422181110132 0xe1435a863d0d1a 0x72c14a40d986b6 0x12ac25885830aea) (w 0x27e402a80d90676 0x12c64d4835b00b2 0x282c12d857512dd 0x1d5c3aa86f30956)) (q (w 0xddc06c84b10676 0x27e402a869505c6 0xb2c4d4835b00b2 0x177c30b40d9932a) (w 0x1b7c19a86808963 0x45c04b899f0c7e 0x68c0ce898b022a 0x26a416587490b76))))) (q (q (q (q (w 0x5d40ea81150076 0x277c1ad80d903ae 0x218c4df84850902 0x216201cc7e30072) (w 0x147440240d98a86 0xe219ac5ad057a 0x14a448440398c96 0xe60a580388aeb)) (q (w 0x192e2d686210fdd 0x1dca34ac6df0a6d 0x17da01cc6cf0072 0xe43b747e38bb2) (w 0x8a411886828073 0x218e2dd898c8fdf 0xec2484c6210669 0xb540f8496f8736))) (q (q (w 0x18742b9861a933f 0x187612987b88c37 0x13944c68361099d 0x26360d185c50932) (w 0xf141e3834d0619 0x26fe00580c91353 0x17ca4efc5e70c09 0x1812252c3b1094a)) (q (w 0x27e60f8885f0a3a 0x134a500c4250901 0x1ab2502c61f0b36 0x26b2221c4490886) (w 0x170430b44498736 0x11a42378332935b 0x270e2e289c29417 0x1212508c40d0901)))) (q (q (q (w 0x9240f84a1386fe 0xcd43dc425384a6 0x35c18783e6866b 0x285e48886f6942b) (w 0x136426982210381 0x25ce4b98286944b 0x153e42c82250a9d 0x28a61ef80d70525)) (q (w 0x1f3a515c3ab001d 0xa2a516c51b0876 0x251417543bf877e 0x93c12281f09467) (w 0x28e61a7830c946b 0xc52511ca230905 0x69c14a4a3d807e 0xd642654a3f8b8a))) (q (q (w 0x602511ca2306ba 0x10bc199418183f2 0x39a521c4351483 0x1ba522c0070cbe) (w 0x760478091003a 0x1fa523c1511149 0x1ba03fc1430446 0x244100802506a6)) (q (w 0x16b4146406f811a 0x1222111c6310403 0x18b4301428d890e 0x121e104880486a7) (w 0xf0a244c5bf0f6d 0x14543014a49886e 0x24564b589149497 0xc8a526c0fd0249))))))) (q (q (q (q (q (q (w 0xf8c22d8a4f808a 0x3dc3ff4a5187c2 0x10c49447ff87da 0x294e28b84b89253) (w 0x1cba52ac021115d 0x245252bc72b09da 0x20dc1f149158c5e 0xdb4191483781fa)) (q (w 0x4a252cc3e307c2 0x296e02f815d01e6 0x4aa52ec9390f71 0x129252fc1250082) (w 0x1a4c18044a58bae 0x22740cc4a618c72 0x29961b0831694c7 0x24fa533c1450901))) (q (q (w 0x177c40e493f89ce 0x186c30c83610a62 0x16cc1434a6987a6 0x14640c984b694d7) (w 0x29be20e87d694db 0x12da538c4250fad 0x16fc2c84a73893a 0x3fc082800e8b23)) (q (w 0x4161d183e281ff 0x2022e1c5c30f6d 0x2ec1d9408181a2 0x29de297861494eb) (w 0xf6a46fc5bd11bd 0x5bc48c4a79886e 0x29ee08581049233 0x29f620884410901)))) (q (q (q (w 0xeca404c5d71011 0xf621fec3f907fa 0x10ac1d84a7f81c2 0x27ee13089fa9503) (w 0xf12541c49d0b4d 0x2622542c3c1005a 0x2626141828704e2 0xf22543c0b50221)) (q (w 0x2dc4014a899312 0x220e44186169007 0x20a2523c447148d 0xfbc3f54a8b8182) (w 0x18b41c884908fd7 0x2a3e29e861e951b 0x5441744a918b92 0xe8c1f587d49527))) (q (q (w 0x2a561bb848c8fab 0x22f2465c45b1195 0x173c1f14a9784c2 0x2a6e0af81249533) (w 0xf2254ec4b30791 0xaec3024a9f8612 0x2a8629185a90bc6 0x251a551c26107c9)) (q (w 0xdb41f14aa58b56 0xd341e34aa787c2 0xc643064aa9878a 0x2ab62eb88ba9557) (w 0xf82557c4350785 0xf7a558c3dd009a 0x2ad60838ab38636 0x12da55bc10707cd))))) (q (q (q (q (w 0x111c5564ab98a2a 0x1f262dd87c8955b 0xf9a55dc19b0525 0x1024097431b8636) (w 0x10345334abd8bce 0xbae0a682ea94cf 0xba2525c5a91495 0x5344284abf829a)) (q (w 0x2b0e0a482e89583 0x15c2562c52b1011 0x16408b4ac784b2 0x2b2e0b084949593) (w 0x31413883ab0149 0x14544ef4acd81e2 0x2b3e10d856c93bf 0x12ea559c0fb1565))) (q (q (w 0x115441c4ad1893a 0x208e31888229073 0x102a491c5a91245 0x180a569c4570bd2) (w 0xd241e08ad58b3a 0x1f1a56bc5ab068a 0x5b42494ad9814e 0x2b76106852695b7)) (q (w 0x158256fc3a91561 0x151c2b44ae18476 0x2b9619183dc95c7 0x209a573c41d0761) (w 0xf82413c0cf07d6 0x11a41f04ae98752 0x18b440b44698752 0x1454310860295d7)))) (q (q (q (w 0xf02576c5a90bc6 0x1f3a577c4370b56 0xa7a578c4370c46 0x16cc1444af3836e) (w 0x11441b4af5819e 0x230241bc5d30086 0x16c414448c18ba6 0x3141444af784da)) (q (w 0x36257cc5b1031a 0x63457b40d988c2 0x314065800e95f7 0xf8418f8a2a95fb) (w 0xa12515c5cf07be 0x203a57fc18d04de 0x9140ef480f8486 0xe641ec4b018366))) (q (q (w 0x2c162e484d29607 0x2c1e29e85c909b5 0x1b8a584c02f032d 0x107444d4b0b893a) (w 0x10c41d48838961b 0xaae155812e9073 0x180c10682a503e1 0xaac0a14b0f8c0e)) (q (w 0x2c4e1f881249623 0x984132801b1489 0x2c561d7827d0502 0x17ea585c4f51615) (w 0xf6258bc27b03f2 0x2c660728299007e 0x1b1258dc359062d 0x3444ad46c58d1e)))))) (q (q (q (q (q (w 0x524088495b8b66 0x2c7e05b88d6963b 0xf5a0ddc1bb11e5 0x10dc41348019002) (w 0x169414448f38b5a 0x10e429286049643 0x2c960c988a09647 0x1212593c34f0615)) (q (w 0xac457f4b29884a 0x18c09042b18b62 0x232605388c89657 0x1202596c3690929) (w 0x15f44334b2f888e 0x6ea4bfc97f06b2 0x55c17641bb8ba2 0x1b4627186d082af))) (q (q (w 0x15c2598c5bb10d1 0x251a599c51b071a 0x251e1d185ab07d2 0x2a8259ac0a70ff9) (w 0x16cc4134aa18c4a 0x27a627189e8904f 0x2b5a0e7c4e3039d 0x16a44ef4ad7868e)) (q (w 0x29ee2e98a7a93bf 0x2722411c5ad1045 0x13dc58049c98b66 0x2bfe2d88afe9603) (w 0x2602197c433065d 0x1384421498189d2 0x17ae2f185ea89c3 0x26fa421c4e3143d)))) (q (q (q (w 0x171c53f49bf8b66 0x272e2e089ca94ff 0x25d22a7c5cb0a9d 0x18a452e49758b5a) (w 0xcd6314833494bb 0x2462544c5b31511 0x13b44ea49198c62 0x2c0e2dc8b0293ab)) (q (w 0x27e258cc5c71631 0x16fc40049f98b5a 0x135c2ca84da9003 0x136e1388af889af) (w 0x13822cac4e510c5 0xe9c4df44e18b7a 0x26fe21389fe90c7 0x1e824ffc3391405))) (q (q (w 0x1ff2501c4eb09de 0x61c5184af982f2 0x12640bc84ae966f 0x2142ce8a9c9673) (w 0x1c9a54ec60707b6 0x138c59c4b3b9242 0x2cf60bc88609673 0x21620bfc17f04fd)) (q (w 0x68c14c4b3f8c46 0x2d0e1a783da9683 0x2d161d080db07b1 0x3a5a3c3f3091d) (w 0x3840894b4980c6 0x147415e83da9697 0x10c421c8332969b 0x196632c8756969f))))) (q (q (q (q (w 0x2d46006800901a9 0xf4c06d831110b5 0x1af422845c38b86 0x10541d84b538d1a) (w 0x2d563248a610656 0x2d5e07182690531 0x221e21388870761 0x4925acc1f50309)) (q (w 0x2bd25adc0f1018a 0x298e06785b314c6 0x2d761f7816d0255 0xcca5afc14f0909) (w 0x1d62235c47308d6 0x1dda239c5b50b76 0x16ec3a64b6192c2 0x61c1624b638b72))) (q (q (w 0x33c4868b658506 0x2d9e0798120921b 0x1dda432c8651205 0x2cb424749038702) (w 0x84c10b8560965b 0x15f42bb8a7696d3 0x15840fb899c8aef 0xec0744b6b8aba)) (q (w 0xf7a5b6c297052a 0xf7a5b7c04b009e 0x18525b8c041008a 0x185a5b9c5dd0896) (w 0x1a9c18b47c98f92 0x112c226881c96eb 0xe3c1c4833296ef 0x120c19c8480871f)))) (q (q (q (w 0x15e62bc88a28673 0x228e32286790359 0x12740db84f509a9 0x2dee31c864c96f3) (w 0x2df60c186450cdd 0x1b125bfc44d0c35 0xede2c383b707f6 0x68c14c85830999)) (q (w 0x174c08183e08d8b 0xd345a14b818756 0x77c01081da9687 0x16d42db87ac9707) (w 0x2e1e44584d6970b 0x2e2607d8b710245 0xf7a460c0fd1181 0x2df25c5ca2b0646))) (q (q (w 0x2df613d827d002e 0x2e3622284410d59 0x14da41ac5bf1069 0x3044474b8f842a) (w 0x17445794b918856 0x171c070829695e7 0x111c2c84b9384c2 0x2e5602283208b23)) (q (w 0x24b25cbc4f309a9 0x297c14389890b4a 0x134a4c4c5b3019e 0x23825ccc4d5009e) (w 0x1a8418b4b9b814e 0xc7c55b4b9d8d5a 0x2e7e07e829e956f 0x7525d0c1a30529))))))))) (q (q (q (q (q (q (q (q (w 0x9845d04ba38346 0xe6443a4ba18b6e 0x2e9e072885a974b 0x2d724cdc14f1335) (w 0xc3c26b4b5d819a 0x2eae0a381149753 0x29fa5bac64916e9 0x12d25d6c2990b0a)) (q (w 0xf5a5d7c4b71612 0x12c47a4bb181c6 0x3c4063812691eb 0x2ed607e81289767) (w 0x216a531c26d14c5 0x10a43564bb786b6 0xa525dcc63f082e 0x26dc53f4bbb8af2))) (q (q (w 0xe8c54249b781c2 0xa4a5dec4370b56 0x2f063688bbf87a2 0x213a5e1c0f70241) (w 0x198e2de81a30cc6 0x75a5e2c6490d4d 0x2dec02d4bc782ee 0xc4c07288f096f7)) (q (w 0x2f2607b83de91e3 0x2f2e2c485990509 0xa4a5e6c43f1775 0x293c0914bcf8346) (w 0x2c45224a4f87c6 0x198c5df8bba8163 0x17d25dfc1a30b7a 0x5c41404bd18bae)))) (q (q (q (w 0x3dc4858a2a97a7 0x1241914bd582c2 0xc8e0a58b288093 0x12aa594c02b032d) (w 0x133a5ebc4af0302 0x8c40eb482f905e 0xbf42574bd982ea 0xc4c3684bdb82f6)) (q (w 0x11341954bdd834a 0xd642bb83d297bf 0x1a040d0863e97c3 0x2f9611d82e697c7) (w 0x1f425f3c0e10f6d 0x260a5f4c92b021e 0x2fae24084830822 0x2fb606d80df0c91))) (q (q (w 0x24aa5f7c2f71051 0x10944534bf181c2 0x37c00a8648914f 0x2fce088811701b6) (w 0x19445fac14700b9 0xd45d646518d5a 0x12125d6c0e1006e 0x2fe61be8bf78846)) (q (w 0x2472543c0e1150d 0x24ca5fdc5d30212 0x50a47cc52b11f2 0x73c581412f825e) (w 0x2c0e1cc8886839f 0x2ff614081730db5 0xcaa5ffc13505d1 0x15ec2664c0186c2))))) (q (q (q (q (w 0x301629588df1807 0x1212603c1350f8d 0x10845094c0982a2 0x6a60d488f09427) (w 0xb9c43481c904f5 0x1c32f4c0b84c2 0x161443b465f96da 0x16a425b4b6d917a)) (q (w 0x303e1b08560981b 0x304602a80df0225 0xc5c01b803f03a9 0x1a7c20b868c9827) (w 0x30561cc83d31826 0x1a7c5f68c1307b1 0x303a60bc68d0656 0xe641e98c1506b2))) (q (q (w 0xd941ad8560982b 0x30541fe8c170ac3 0xecc1da833d0476 0x52450e4c158732) (w 0x304c58d8c0e982f 0xf4c01e86490d4e 0x303e1cc85b91256 0x2c6a60cc35f07b1)) (q (w 0x38c6074bc5978a 0x3943244c0f9256 0xc041fc896e9837 0xec24b7c69b0656) (w 0x2882366c2f90d9a 0xcac510c5c30622 0x52420b811117da 0xcf42dc849917ba)))) (q (q (q (w 0xe641da82fd0766 0xf4c1b08400983b 0xc4c0e74c1f889a 0x30860a9805c839f) (w 0xe6431f8a210d59 0x308e0a481169443 0x23941c881650929 0x10343bc8c230c5a)) (q (w 0x235c3b883990766 0xeb408683cd07e6 0xfcc60a877687e7 0xed417e85b9183a) (w 0x2c6c1e943f38732 0x1c9c45a83f2982b 0x11345c784b087e7 0x30963408c1d8b72))) (q (q (w 0xfca3f1c4150fc5 0x2d5c42d43f3816e 0x2eb45ce8c278346 0x2d2c1fe833d05fa) (w 0x29fc1af83b3076a 0x16e407087b70732 0x30ae1af8b749853 0x2dc1cc84170765)) (q (w 0x12645ed86cd1442 0x37c06d83990b72 0xb7c3b54c2d9256 0x30c64da82a0985f) (w 0x30c2619c2cb0e9d 0x2dd41b083f30c36 0x36c06f83b505fa 0x16e41e98c2d1256)))))) (q (q (q (q (q (w 0xb2c3b44c2d8732 0x84c0d74c358eae 0x30b261bc1d303ae 0xac0694c2d816e) (w 0x1d6c3a48a271462 0x23843bc40d3875a 0xff4510809501a6 0x30b41f9810d0b72)) (q (w 0x12643668bdb17ba 0x44a069c0b70732 0x28865f6864900aa 0xc5a518c44d0541) (w 0x288434f83d9000a 0x2886195868d17da 0x288461cc44d1861 0xecc19e83fd0b72))) (q (q (w 0x28861cc83b505fa 0x288261dc03f03a5 0xfcc61680d3016e 0x34c05b8c2881a7) (w 0x2886165872481a7 0xfce069872307e6 0x30a615c863112e9 0xcf417e8bad0ca1)) (q (w 0xed43e08b4b07fa 0xe6453f835f0766 0x19462dc80e10f6e 0x34e06983f3016e) (w 0x29821f9c5b916e5 0xcf406f8c2d81b6 0x182c2ea8614987b 0x305e60b8c3c987f)))) (q (q (q (w 0x17d2620c26d107d 0x305c3ad4c438bb6 0x24ac1cc83b3076a 0x7540f181ae982f) (w 0x311661b8b59030a 0x305a172cb5905c9 0x26f260bc0d3016e 0x305e60b892b01c2)) (q (w 0x2daa623ca310d15 0x1acc3b383830a56 0x28c41508c47151a 0x51c3b087690dea) (w 0x103421f814911c2 0x287423c814501c2 0xff4608833d185a 0xe641d980d3076a))) (q (q (w 0x31043b54a31982e 0x1a3422681490e8e 0x35c5188c370cea 0x74c0cd8a1d01c2) (w 0xcf461680150036 0x305c1fe8c110766 0x26f41cc83b501a6 0x15c4a84a1d81c2)) (q (w 0x28741ec811306be 0xecc1da83fd067a 0x305c06983990b72 0x28c619b8484943b) (w 0x305e2ef84c90c2d 0x19bc5ac87ef03a6 0xd7c3228b7505ce 0xa4c0d08b749883))))) (q (q (q (q (w 0x16e41ec835f177e 0x2d640e94c478732 0x2dd433781a31746 0x2d640ea4c498c8a) (w 0x2dc50e4c4b83a6 0x313600a8a60943b 0x24ac06d80df1846 0xecc1da833d01a6)) (q (w 0x544a84c4f8732 0x31461ec811306be 0x1cca629c015022d 0x5416f8bed17be) (w 0x3843918149022e 0x16e462783fd18a2 0xecc1da833d01a6 0x31425efca1d0732))) (q (q (w 0xed419e87b707fa 0x1c8a3dbc3990766 0x1edc0708c4f8596 0x34c2dc8bdf0e4a) (w 0x1eb2069c0b7143a 0x287614f85d10b9a 0x11dc5efc7ef05d9 0x315e16f874498ab)) (q (w 0x5e41404c598e6a 0x30f462ec73918b7 0xe641d983b51256 0xa0439c4c3d816e) (w 0x31862648c3698bf 0x317a631c3111039 0x30f405c83b50036 0x314261ec0d30732)))) (q (q (q (w 0xcf41fe8c11185a 0x31741cc83b3076a 0x30b661e80d30b72 0x11342eb8b030655) (w 0x2dc6164c3d8896 0xa040698738985b 0x30b405c83b50036 0x19ec63040d38732)) (q (w 0x19ee0e9832b16d6 0x30020bec17d0501 0x2dae330861b07f6 0x300619e82fd17da) (w 0x3082616c0d30e4d 0xf640898111006e 0x30862dc865317da 0x44c088803717e9))) (q (q (w 0xcac3298bed07b2 0xecc19e85b9089a 0x2ec1da82fd07fa 0x6c14041138732) (w 0xb9a62ecbed17eb 0x11dc3478c5f8fde 0x2dfe1b08b7e98c3 0xf4c19e875b18c2)) (q (w 0xc5a630c3990b72 0x1924350809b13e6 0x175c1b0832b0d5a 0x31824f9c03d0802) (w 0xe641da83b3082e 0x319616f870a98c3 0x319e3a482df0ef5 0x14e442181c911cd))))))) (q (q (q (q (q (q (w 0x79c173823b13ee 0xc5c24c82a1076e 0x1a8436b80e30136 0xcac356868d0c92) (w 0xf41d9833d0b72 0xede1cc83b505fa 0x21624fbc62d0f61 0x1ddc2e4853d08ca)) (q (w 0x1574634c6230eea 0x188c2f186030a02 0x1de4635c5ad0ef6 0xc441b08359081a) (w 0x31841d98417076e 0xe642dc83d31256 0x6fc062800e98db 0x31be170885e837f))) (q (q (w 0x2b843cd864b8c96 0x31b43b0879f0f3a 0x24ac1db835906c2 0x105c20685b907a6) (w 0xede1cc83b318c2 0x1ce2630cae10e81 0xb7c3a443b7876e 0xede46b83b698db)) (q (w 0x6fa638cc290ef1 0x28342e8829f12e6 0xca453441bf84da 0x38c6078b75046a) (w 0x21043cc81bf0e9e 0x25d43cf862f0f36 0x1e742d682b90fe2 0xf4c01e80d718e2)))) (q (q (q (w 0x128449583990b72 0x30b4387873905fa 0x10341db88d71083 0xe641da83b3067a) (w 0xc5c2628586876f 0x25ce19483fb16e6 0x3154622814d00b5 0x194c4b989510622)) (q (w 0x1a64339869d0ce2 0xc0404d86930d36 0xf4c01e833d14c2 0x38c5304b738b72) (w 0xf4c01e833d16e6 0xe64495875b0b72 0x6bc4b98c6296e7 0x7a433a86810cfa))) (q (q (w 0x2efc532861a835f 0x8c43f786a5035e 0x74c109875b08ee 0xc00a801b03ae) (w 0xf4c01e833d16e6 0x6be49583990b72 0xcf4188841712a1 0xb940f389b28cfb)) (q (w 0x161c11c814d0bc2 0x3114357832900b6 0x26c1cc867d062e 0xf453080e30d32) (w 0x19c4349869d0ce6 0xcf4180869b0ca6 0xb9616f874e83cf 0x39a0f3c1e70eb5))))) (q (q (q (q (w 0x39a2f0c6ad0cba 0xc4461b86790c8e 0x178601e84170bc2 0xc5c2c386a50d5d) (w 0x31a2194c32907f6 0x1dc43bd87790476 0x74c3ad85e10346 0xc00a801b03ae)) (q (w 0xf4c19e892b03ce 0x6be0d783990b72 0x74a0f3c18503a1 0x31340d18a610036) (w 0xed446b81ae8bc3 0x30b41db83990766 0x19c42638c4a835f 0x26c1fd869b0b0e))) (q (q (w 0xcf453089510602 0xb243ab44c7807a 0x191e17a82b9112e 0x191c31886330f5d) (w 0x18bc40b464782da 0x1e5c3ce879b0572 0x8f41c146478c8e 0x1ce2329c1d70cf6)) (q (w 0x1acc32986478c8e 0x89c26483f30d16 0x131c00d81d703a6 0x24ac01e833d081a) (w 0xe642dc83d30622 0x161c26283f2898f 0x31344a8809b07f6 0xcf418884c7002a)))) (q (q (q (w 0xe642dc83d3007a 0x19c462243fb9256 0xc04349869b0ce6 0x8d4289855c898f) (w 0xc5c58d83610c8e 0x19d433c86c70d4a 0x6c0eb8c37044e 0xf419e840d098e)) (q (w 0x1d3c0df8798898f 0x30d441185ad0572 0x161c2ea873905c6 0xc0404d86930936) (w 0xfec2638015189a 0xf419e840d01ae 0x24ac1cc85b907a6 0xca45bf8b9c8137))) (q (q (w 0x298400d81d30522 0x38c2f08c4d0b72 0xf4c04d833d007a 0x26e49583990b72) (w 0x6fe33786990601 0xca615c863105e9 0x1e7a1fdc16d12f6 0x1ce41fd879d0fe2)) (q (w 0x298400d81d7044e 0x26c4da80e3189a 0xf4c01e833d081a 0x235c49583990b72) (w 0xed4616870f035e 0x26e1db83990766 0x20720d7c64916d5 0x12b20cfc311033e)))))) (q (q (q (q (q (w 0xa8c14a857b0392 0x144417387ef04ce 0xd844e843b797b2 0xd845ce44c786b2) (w 0xecc20f809a8a23 0x206c303409b8732 0xb0c16481f08a27 0x21428089c68bc3)) (q (w 0x2fc5dc408587b6 0x19ce009898e8c8f 0x19ee04b80bf1489 0xf4c616867d807a) (w 0x1a6649583990b72 0x1ace009801703ad 0xe642dc867d07a5 0x2ffc3ad467d9256))) (q (q (w 0xd842ae46c78136 0x131c323497386b2 0x18c4317860b0f36 0xae414389130b3e) (w 0xebc20680a70b5a 0x1de41cc85b907a6 0x25c1e9803d0856 0xe642dc892b0d8e)) (q (w 0x2912263c2790136 0x244e2dc83d3007a 0x19143ad847718bd 0x131c1d88019012e) (w 0x24ac1cc83d3007a 0x131e2dc82790136 0x244e49583991225 0x1c2c3a7816d0445)))) (q (q (q (w 0x30b4387498f944e 0x8ae11586809367 0x2c4a4e3c16d0651 0x1e624e8c9c702be) (w 0x68c26e812102da 0x74410e821900a6 0x7f4123825d03ae 0x9bc4e8822704a6)) (q (w 0xa1c0b885990b46 0xae44c789b30506 0x30b41e683ad0b5a 0x35c13c809b014e) (w 0x16e41e9830f1256 0x1de210ec4c70732 0xa0210ec21d1236 0x30c058425d82e6))) (q (q (w 0x131e00c8b748163 0x18641b085dd0655 0xb6c4cf49b38c36 0x244c13288bc933f) (w 0x29960bc8a609227 0xf4c01e80e30ffa 0xed419e892b0b72 0x244e48983990766)) (q (w 0x244e48981770501 0x1ce25b5c54109b9 0x99413e421d843a 0x30b4060891296e7) (w 0x1d4448a87a29227 0x14c6298861a96ff 0x75c044c08916f5 0x9840b984be9773))))) (q (q (q (q (w 0x876489821c897f 0x12fa5ecc5230979 0x1cc02844bf82f2 0x2c6c4c08384981f) (w 0x53c1ac833714c2 0x1a9c35d83b108fa 0xf4324841f114a 0x25c1cc85b907a6)) (q (w 0x2e3a1c2c67d1256 0x1a1434782350dba 0x18644d983610bbe 0x26640d1841b0c36) (w 0x1acc0e983b10892 0xe140098019002e 0xf4c616809b0cfa 0x21dc10e85b90732))) (q (q (w 0x2c1210ec21d0732 0xe16279853d093a 0x1d4420dc2df0f4d 0xcf40bb8a648893) (w 0xf41d983b50502 0x24ac1cc85b907a6 0x266635785868d77 0x1aee04d8b730d75)) (q (w 0x26ce11a822d0d01 0x109e21384150d59 0x74a115c2330455 0x1a04115821316f6) (w 0x176c2fc42338c7e 0x9b416e82868bf3 0x22604481d494cb 0x1aea5b9c0971489)))) (q (q (q (w 0x26ac0e846998d32 0xed419e8a608d77 0x5dc3fe49ab8766 0x2be44d540c38186) (w 0x17ea061c0c30732 0x2be61d887fd867e 0x311631f842716aa 0x39407180c10185)) (q (w 0x31563fa87a68187 0x2240a281210e1d 0x14c1d88a61066e 0x312403886470346) (w 0x16e41e980d716ea 0x18fc32b80a70732 0x195e49580e501c6 0x1e7262fc2d30e89))) (q (q (w 0x318e3cf873b0fe2 0x24ac06188410eb5 0x14e42ca48418d32 0x14e632486df16ea) (w 0x1de236fc26713f9 0x27443ce49fd969e 0x274638a87610e76 0x29c4e889fd1081)) (q (w 0x24ac06b80c30136 0xeb41e68c2d0d32 0x6742fc86809083 0x75c0ea81750952) (w 0x14c41d870e82eb 0x29c06b875b02ea 0x24ac07280e30c7e 0x5d61cc842b0762)))))))) (q (q (q (q (q (q (q (w 0x14e65ba8a190a71 0x79a2fcc15b0271 0x2dd432b81a303c6 0xf4c53083250682) (w 0x191433783990b72 0x78e49580e501c6 0x6142c381e50d61 0x2245dc86af0522)) (q (w 0x191c1ac83630622 0xec409b8417026a 0xe642dc83d303c6 0x38c322866f0c92) (w 0x2982044c92b01ca 0x1b1c62483b1064a 0x38c171823916f6 0x30c04d808901ca))) (q (q (w 0x24ac1cc85b907a6 0x4de616821d0d32 0x317a0f1ca070455 0x27443ad870f07f6) (w 0x224113813703cf 0x29c06b83cd075a 0x24ac061809b185a 0x3112044c699043a)) (q (w 0x10ac1d88a61064a 0x39407183990112 0x264a044c6991256 0x210a09bc21d05ce) (w 0x8d42ab86810dbe 0x2dd429c85951432 0x4c41db43638c7e 0x8e411d8b7b05d2)))) (q (q (q (w 0x210432486d50c8a 0x22417c836306ae 0xf4c10e80c30136 0x38c07283990b72) (w 0x89c61686991256 0xba40f34131826e 0x89c09883b1026a 0x35c1e683ad026e)) (q (w 0x874061809b014e 0x30b434c892b0732 0x4de17381748263 0x12a414a857f0be5) (w 0x1fbc3218233033a 0x4dc4c889b30456 0x4c421583b113ce 0x30b431f86450112))) (q (q (w 0x30c04d80e501c6 0x1a6449583990b72 0x24ac061809b017e 0x31345e340898d32) (w 0x2dfc3b140c394c2 0x4de20f80888263 0x5d601e801916e5 0x312423f814f16f5)) (q (w 0x5d45308325066e 0xec41e98019007a 0xe642dc892b012e 0x244c04d8089185a) (w 0xd8c5d14175826e 0x53c1ac8b1b16f6 0x1a9c33e848108fa 0x4dc1d882fd0c92))))) (q (q (q (q (w 0x5d4044821d185a 0xf4489809b012e 0x24ac1cc85b907a6 0x1d5429182d68113) (w 0x16a42f18a4b0c06 0x188c310879a8137 0x1034224809b026f 0x98c3f741758ef2)) (q (w 0xe640ba83b283cf 0x30c0f3827e82eb 0x2544001800102ee 0xe6443b81748187) (w 0x8765e9895682eb 0x8721b1c5150c5a 0x1a3c061421d8a2a 0x1ec41b1879f088a))) (q (q (w 0xbdc0ba87b30f4e 0xed41fe840d067a 0x22406083990766 0x5d601b8c3a8187) (w 0xf6401d803303a5 0x30462d417582ea 0xb9a061c0c306c7 0xcf434788bd03ce)) (q (w 0x3041d983b503cf 0x224226844b0732 0x5b43b140c38186 0x87438b81310f2e) (w 0xbdc24b87790263 0x1e8c04d87b0843b 0x21dc10e43b78f5e 0xecc1da840d076e)))) (q (q (q (w 0x87606084970732 0xfee316862f0ec1 0xb2c3aa41318262 0xbdc61a81310ece) (w 0x3041d983b5081a 0xd8c1cc821d088e 0x30e61680890186 0xecc1da83fd03cd)) (q (w 0x1c7a098c23b0ac2 0x30409841e798ca 0x30e06180890732 0x4c63d982d30ed1) (w 0x1d8210ec6310f3d 0x1daa1b1c6250c46 0x1d6a10ec363043a 0x2a5c061847f937a))) (q (q (w 0x127429e8b968187 0x252c06145398b92 0x68c26840c38732 0x165619e8b5289a3) (w 0x2d34525893d0eb1 0x1e7a04dc09b076e 0x2b8404d813713ee 0x316432c80d70892)) (q (w 0xd7c1ad836507b2 0x26e20685b90b2a 0x1fba1dbc23905d5 0x75c0e983d9182e) (w 0x6c00a80e7186e 0x2662224c6790006 0x25422cac6110a56 0x1a3c346865b0892)))))) (q (q (q (q (q (w 0x30c616809b089a 0xcf404483fd0b72 0x26e1cc83b3076a 0xcc01d81bf1895) (w 0x1126000835f07b2 0x1cda2f9c00112a2 0x2baa308c7350596 0x1d3c3aa87470572)) (q (w 0xcf44a846578ea2 0xe641da83fd0766 0x184416586568cdf 0x39c1ec86530eb6) (w 0x19bc001801b002a 0x17cc34686b50cb6 0xecc20685b9067a 0x30d41cc83b507fa))) (q (q (w 0xecc19e85f30136 0x22406183b507fa 0x30e42dc8399185a 0xff419e85f30136) (w 0xe642dc83b3076a 0xe45a80c30112 0x16c4136889d05ad 0x1d0c3d287570f66)) (q (w 0x1d242d68a648137 0x1dec053809b18b2 0x1cd416687368137 0x29943b546118e8a) (w 0x18442d6898f0e8e 0x195e00c89508ca7 0x310232dc59b0969 0x19341db83d900b6)))) (q (q (q (w 0x5c40ba8639148a 0x9b40538289015e 0x642d685b90732 0x2bc323405b8e92) (w 0xa240b881750c9b 0x9b42d680a70732 0x1d241cc83b10b72 0x1ce404d844d00b6)) (q (w 0x1ce44c7875a80b7 0x30b43bc805b014e 0x16e00180c30112 0x302204dc44718b1) (w 0x11042228657066e 0x107c1d8466f875e 0x19be1cc866f0d33 0x1d1a363ca27185d))) (q (q (w 0x26c33786c7136a 0x111c32c8447014e 0x30c044800300b6 0x17242a58b3e8007) (w 0x1ea404dc85f00b7 0x180c1068c551496 0x8362d685e30c0e 0x8343cb8a4b0f35)) (q (w 0x12d209bc5e3026e 0x127428a820d89e6 0x4dc3d387ad0f62 0x8ec2b0466f8b5a) (w 0xd7c1b284d10cde 0x269a2b0cb53087e 0x30743f746c781c6 0x6c00a81d70476))))) (q (q (q (q (w 0x1a3c19586dd0c92 0x1b1c22685b90be6 0xbdc2dc8561177e 0x201c04d87648ac3) (w 0xe5204dc5ad0fe2 0x12441ed890f0a42 0x1e9c3b581610572 0x1d8236ac09b0e3e)) (q (w 0x154c36a879f0fe2 0xd7c1b284d10cde 0x10fc10e8b5306ae 0x1d8c28a87668cdf) (w 0x1b562d688250c06 0x74c18b829107b1 0x161c324801b002a 0x11341cc86af0d8e))) (q (q (w 0x6c00a81d28d5f 0x1d9a0e9cb570c92 0xfec38d879b138e 0x75c11382350daa) (w 0x19245bb801b002a 0x1abc36385d50bbe 0x1a7c0e9819d0346 0x17cc347868d0656)) (q (w 0x1584337844d0732 0x10341fe85b90e72 0xecc1da833d05ee 0x8022b0c7790732) (w 0x1c7c3cf876b02da 0xdc625466f843a 0xf6236ac1a10d5f 0x18f407281a10d5e)))) (q (q (q (w 0x148c0cb46af8cd6 0x1ebe06187388dbf 0xc5a41dc23b0ac5 0x74c34e88418346) (w 0xc0433886930daa 0x16e434ec32712de 0x224426748b58032 0x39453044cf8346)) (q (w 0xc9c45a83d9012e 0x30c04483990b72 0x21041ec48918032 0x1a8c00280e316ae) (w 0x114435e86bf0d5e 0x2241cc85b91122 0x2982448c0190186 0xd7c22483d9012e))) (q (q (w 0x6444888b5864a 0xc2b083990b72 0x224661680890186 0xfe41af842916a5) (w 0x1af405f86ae921f 0xf6404b83f908a2 0xe642dc83b1121e 0x4dc3bd49138ac2)) (q (w 0xd6c1b284d115c2 0xec4206890f1226 0x10fc1cc85b91122 0x30b404480c30006) (w 0x1b1c62341378f5e 0x8c461244d18b72 0x2f9431f82e70452 0x1abc36b84d101ca))))))) (q (q (q (q (q (q (w 0x16e436383990032 0x2ffc1d84231977e 0x15841cc82310f5f 0x224634e84508463) (w 0xc02487c6af0d7a 0x1af434d8451064e 0x25c07286af0c92 0x4dc3bc469b87b2)) (q (w 0x22406180030462 0x15241994137985a 0x243e1cc890e8463 0x243a337c66f0e89) (w 0x2cfa487c019015e 0x1a6a118c5c90462 0x22d400c8399121e 0x83234dc0190732))) (q (q (w 0x1d042d4820d893a 0x1f7639e873f0fba 0x251411581f50c85 0x1b5460982670cda) (w 0x1a7c2638b1902ea 0x190e00c83990d5e 0x190a45ac6a5062d 0x243e1e8844d0d8e)) (q (w 0x304c133866d1365 0x244e34f8b190daa 0x641cc86af098e 0x243c22680af12af) (w 0x1a6e2dc85610d36 0x19bc487c2d30eb5 0x30c2b08137014e 0x17c400180d30112)))) (q (q (q (w 0x25c323466f838e 0x15842dc83d901ca 0x19bc22680d30186 0x17c400183b10112) (w 0x278a323c399038e 0x1a9434186ab0bbe 0xc5c4a282350d3e 0x2dd2355c0010d66)) (q (w 0x1aae35586af1226 0x1a9436e85370f91 0x43598317128a 0x25140fa86808a6f) (w 0x1b5460982670cda 0x2dd434f8b1902ea 0x16e435585370d5e 0xf441cc866f089a))) (q (q (w 0x17c400185610c8e 0x71c06980890186 0x34c0618561015e 0x71c04485f10006) (w 0x165413389b28a6f 0x78a323c55d0ac6 0x73631f8b7b039a 0x177c096822b0bf1)) (q (w 0x73462582910b0e 0x19a400386650c7e 0x7ec34141e38c72 0x177c14a819d0396) (w 0x1d6a0e5c6450b0e 0xa440e881711436 0x56a0fdc5ad04be 0x6740388139010e))))) (q (q (q (q (w 0x161c0e5812d03aa 0xcfc1a081e303f6 0xebc053832b066e 0x25c00386650c92) (w 0xcfc32340718032 0x1c43ee832b066e 0x191432a86670d52 0x39435786490c7e)) (q (w 0x6434d83d9012e 0x16e41cc853705ee 0x34c06180030ac2 0x113422585f1026e) (w 0x1c60e380890cde 0xae4145825f0529 0x7340e881710eb6 0x312c05381370b5a))) (q (q (w 0x2d5c47886390cd2 0x6403881a30b72 0x34c04480c30ac2 0x1ce40e385f10006) (w 0xec2043c1c70186 0x68c47880870c9a 0x1584337844d00e2 0x30c04485b90732)) (q (w 0x71c2f8800301a6 0x8ac0fd858680e3 0x312c5bd8a070d62 0x19a431f86490be2) (w 0x9040eb40878c72 0x61409c814f16f6 0x161c358812d03ca 0x17c4043819d0522)))) (q (q (q (w 0x19a400386650c92 0x85429d40078c72 0xd04003855d0ac6 0xcac1ec8337067e) (w 0x111432484c70d52 0x2240388441088e 0x1b5c34483af014e 0x17c400180190d5e)) (q (w 0xe640e380d30186 0x255c32140078b72 0xe6400380e507b2 0x17c400180c30b72) (w 0x71c0448071088a 0x21e62f8736800f 0x16e404386c7000d 0x111c2f880030186))) (q (q (w 0x1e0e3808900e2 0xcac19b8b5f16f5 0x2240388441088a 0x19a462581d3075e) (w 0x16e45ab88f10c72 0x640d180c301a6 0x1c0e385f10006 0x18ec03883990d32)) (q (w 0xcaa003c0710732 0x6432481511462 0x3940d08292825b 0x17c4001812d0273) (w 0x71c0448441088a 0x1b1c1d78071000e 0x71c2f880030b72 0x56e03883990d32)))))) (q (q (q (q (q (w 0x56c1d9847905d1 0x1c0e380890732 0x1b1c324400780e2 0xcac2f980718032) (w 0x1de20adc441088a 0xebc003833f0bf6 0x2242dc839902b6 0x195a0adc1c70186)) (q (w 0x11140ad80030ffa 0xebc0e380890882 0x195a0adc3990d32 0x30c22480030fc6) (w 0x16e41cc81c70112 0x1a4c24d8586830b 0xffc5aa83010132 0x2242dc83990cae))) (q (q (w 0x61400c81c70006 0x6845b98c188343 0x34c00c8089030a 0x6161cc85b9038e) (w 0xec0d0c0331895 0x5d45ac8c1307b2 0x73618b83d88397 0x19ac35181cb16e6)) (q (w 0x21cc22886bd0d7e 0x6141928327067e 0x22406985b90732 0xebc0e380030186) (w 0x21b20c2c15b0032 0x2a020e8c0f50ba2 0x71c1cc8003030a 0x17cc34e83d8830b)))) (q (q (q (w 0x2242dc839901ca 0x74e53081c70186 0x2bc0e9844914c1 0x22406185b90732) (w 0x74e00c8185038e 0x19ac35181cb00e1 0x114435e86bf0d86 0x21cc3bc40718032)) (q (w 0xc94193833f00e2 0x2242dc839903a6 0x56c00381c70186 0xe6454083af030a) (w 0x278a038c0070ef2 0x1ff44a8415b8bb6 0x71c0448441088a 0xe645738019083a))) (q (q (w 0x71c04484470262 0x1f8c5a94131800e 0x72e0e38089030b 0xc4c0d281a107b1) (w 0x72a0d0c66b0c7a 0x1af40448451064e 0x30c05780bf0342 0x6861cc85b9038e)) (q (w 0x6960af81670e29 0xd7c2248b7307b1 0x68403841cb864a 0x10ac1d881cb0262) (w 0x34c04480c3017e 0x6861cc85b9038e 0x11342eb8b030cad 0x10ac1d881a10896))))) (q (q (q (q (w 0x6860e380890732 0x4c4267835f1121 0x192461e86af0d7a 0x19cc21583b10112) (w 0x2d5c47881c70186 0x16e40d080710346 0x1e00387790732 0x18ec2b0407191ae)) (q (w 0x2241cc80710006 0x1c0e380d30186 0xcfc2f98a608007 0x10ac1d887e30bf6) (w 0x16e41cc80af017e 0x235c0e380c30112 0x2bc2f9812c800f 0x12141d983b1066e))) (q (q (w 0x16e41cc8151083e 0x22422084450186 0xc0e38007026e 0x1e28185fa8007) (w 0x30f4439826b1349 0xec44f38c310bae 0x30c04485b90732 0x1f440578003038e)) (q (w 0x8cc17340718856 0x2fc254850d02ea 0x235c1d885fb015e 0x16e41cc842b13ce) (w 0x71c038800301a6 0x4b62bf85f480e3 0x14340ad82330d75 0x5d44bc863f0946)))) (q (q (q (w 0x10ac2fd41318b72 0x2bc05f81310952 0xec40e380d311c2 0xc038842b0732) (w 0xe6405783b280e3 0x5c415c82828263 0x18fc30881750542 0x4de2238b8d0cb2)) (q (w 0x16e409b86530cb1 0x1ce44c78c3482b7 0x1d942d681d08343 0x1cdc38687690e8e) (w 0x1ab431f8bdd0342 0x4dc0ad844b089a 0x16e417e82f90262 0x71c06980c30112))) (w 0xecc05380710006 0x4c61cc83b10732 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,468429342667087913),(3,68727060865116),(14,62871669684270893737582734),(28,8412530502476195242009),(36,126457663250575),(45,9408979015306290380975),(55,66800826099900788803485832),(56,563007133865123881),(63,67102983767830900373586054),(64,117110136283270),(66,5192923322692562900758818080989252),(67,98964502741044),(68,6198574434810541547561),(77,631425892895669318738854592576),(81,100067639189659),(85,69826907979835),(88,25691666153874806527926278),(97,6198574430962116370473),(105,6198574430962116272153),(108,77380661434359820882550991),(117,6510092313),(124,100615582834820),(127,12282159236),(130,9076770979996407218326),(137,314467298860705093116236202009),(150,8389492787),(151,67103426606785558249357454),(152,31435465902749822220681257),(156,47832447131655),(171,53330676416537),(186,35667148993257142550298631),(190,55528894341140),(191,454892702778163205),(192,10773389459995748507652),(194,38085775436277043125928012),(207,2089311044680134223620899460161575),(210,106113677393944),(212,4353900032387388465159),(215,314465183166684243925510701060),(221,8781695141208258961583),(223,1319609671501783044),(230,807172572689274220084423999494),(231,463926292795531271),(243,83571339870232),(244,216057927548972),(256,9445872482560035258516),(257,77380587606836832189685934),(259,125355601207437),(262,9003096605238333579460),(270,1157564200911634496),(273,9335065917328211574932),(280,77078356093389130801299660),(291,106115355779217),(296,1787959290313760772),(297,132504104681649),(302,29140078370836),(321,103366241058964),(326,76473782561664169179316385),(329,3691298838),(333,9002984002601855197205),(336,105561572507702),(341,14631002258),(342,968391031027835033),(343,9076897086833086128283),(344,1031430430090764457),(354,1581228),(363,17114259628),(366,1148557005885464757),(370,140202765713462),(373,4362469393),(383,1459212464192790532),(397,74357129229057803783684231),(401,68725986951193),(404,9335065917328211706016),(405,224306412503116),(407,9445872508950864920789),(410,1148557009375207605),(412,53332622811168),(424,77380587633871627382005948),(425,76473782561672966145056988),(426,130303671771268),(433,1157565308946088000),(445,200664764760108),(450,1148550411634647238),(455,123709689569425),(475,4362412049),(476,594282855571058041966338416809),(479,604181540181999570305777287332),(481,990910679573102740),(485,77380587570808037050065044),(490,51682885550102),(493,1153060608667254972),(495,999917878962077846),(498,3557179417),(505,69826371084375),(509,1157564208629153856),(510,52232909922324),(512,572025880072536158),(525,125356607520868),(531,1783494178157273166),(545,1783495277937418316),(553,4649007398023202455628),(564,1108005919353659542),(565,17114587340),(569,17047142519),(571,8523595835),(575,524342),(579,77380661434358717813727397),(580,572008835561725974),(587,1157494381789184064),(594,38388006931716396070641746),(600,69826908110907),(604,1062977070777794724),(607,2576009637333004807194080471728132),(616,2576123539907131835090955940315140),(619,1071984270166769830),(621,1031423831812808851),(624,572019281996062790),(648,4095636601008636354566),(649,633901773675207329294551269470),(655,633898146676441616215547707565),(664,69826572435503),(668,1148550411634647206),(679,633902378470248625024578281678),(680,1144046262788087982),(698,77380144848943668064821359),(699,572019281391935567),(700,8523595827),(712,69827377766487),(714,8194407952312734480611273505128498),(737,160630392903898043794177731971886906130436),(752,12953510060),(757,1148555906575147156),(758,74357940935341591244529842),(772,46732935602201),(774,9408812373322977894598),(781,8523726942),(782,140203907358897),(797,53332018872340),(798,216055242866692),(799,218254266122244),(800,184665178586136593),(802,222652312633348),(804,224851335888900),(805,1148557009375428789),(806,418881499824300038),(808,30528587061574419704127508),(811,3689754181594427990037),(813,9261364533069216522436),(814,3252503),(815,292179843205838500688216244228),(816,8523825246),(817,4685941425713019543593),(822,3252517),(824,3350821),(827,3252519),(829,3136189700106184990726),(830,3468379745757845192725),(831,14905230450026009223186),(832,217707194990636),(833,222105241501740),(834,224854020571180),(835,9003002018100078477460),(837,213861052039244),(838,216060075294796),(839,222657145061452),(840,1153060604975915181),(842,15053047628335000698926),(843,3252549),(844,53332018872388),(848,3252551),(854,217709342736460),(857,468400752277233669),(859,972895727079120967),(860,3318097),(864,1148557008569901237),(866,35667370430758766541873174),(867,64877024960531),(868,69218973125751846554730621),(869,468429891147571241),(870,3837377684775725842509),(871,15301681193),(872,56631627399206),(873,1148557009375568065),(876,22542136057861),(877,1955562061588078952454),(879,76473302878739515617616004),(880,73752887527039391577047177),(881,8560329705973257527465),(882,77380144857964065217847501),(883,77380587633871627382128813),(884,633901773896676373164203933900),(885,633901773527669425848832401556),(983,382851052867166229),(986,1080990366620786742),(987,35667001419306201067470868),(988,17114341548),(989,8523595859),(990,35667149065308140458000406),(991,1071984270166614182),(992,391843406298685460),(993,572024230805119079),(994,1153061708313116883),(995,3691421716),(996,572022031244517398),(997,51682885394454),(998,64874877460502),(999,9445881522748330311893),(1000,50583374045204),(1001,9408852906269715611798),(1002,140202162692249),(1003,8523849820),(1004,84122774159492),(1005,10268893316),(1007,1134995625105686592),(1008,1013428673683046536),(1009,8389353557),(1010,972883632652992648),(1011,4353927054535982620742),(1012,9408979022452780179644),(1013,8302025742199402438809),(1014,192970331111500),(1015,1819489987478298665),(1016,1148557007965921461),(1017,9408979012007419617453),(1018,2089132),(1019,119307280056404),(1020,119307280056406),(1021,7969682573058013659200),(1023,1108009217821393049),(1024,572017632124526614),(1025,53332018757657),(1026,9445881522748867313852),(1027,9408979022453115945148),(1028,8523849838),(1029,837769048171552933),(1030,1112523260997050516),(1031,106115355779241),(1032,9445818439364976648352),(1033,117108257234996),(1034,84122639433780),(1035,9445872508951536042172),(1036,8855126288044705611828),(1037,137997233078366),(1038,3320765255823988736044),(1039,1098995419684708499),(1040,77380661380311127191584943),(1041,9335178524913699397813),(1042,9445872513898734166197),(1043,990910129817165977),(1044,47834460618772),(1045,1148524019999645861),(1046,46734747664437),(1047,19608222563471558257229542987000856580),(1048,12483698853),(1049,1013428677844189334),(1050,69825498669143),(1051,7969961814377993674887),(1052,1139534415481462938),(1053,4169450606598088564777),(1054,77380587521269540660576461),(1055,1148518522240155798),(1056,98530332310453589293457414),(1057,59380540940324),(1058,77380587593332631719485609),(1059,572022030171037718),(1060,968374537145335958),(1061,8389607521),(1062,10805059632),(1063,69822679760934),(1064,62126769307665),(1065,5570469908),(1066,201766424133708),(1067,33854018585810625662386222),(1068,9445881522749001547998),(1069,3320765255821304053764),(1070,77380587534764394274947232),(1071,139100905971886),(1072,3691421732),(1073,1026939476591943827),(1074,4612194984565888819236),(1075,572010484829143110),(1076,64874877460518),(1077,69822679785510),(1078,9076897063191639670932),(1079,604186074354943536038968729682),(1080,3837377660034230853670),(1081,69827377856604),(1082,50583239802933),(1083,53332018872373),(1084,8855464076159572877366),(1085,9445818464106941382829),(1086,140204578291884),(1087,11878801440),(1088,77380144857964063807250464),(1089,4686036011753776488497),(1090,201764276387884),(1091,563017029335531597),(1092,1098981675453816996),(1093,1040433780048076967),(1094,125350030385157),(1095,68725651185684),(1097,127004800630824),(1098,563009334029361220),(1099,106115557138606),(1100,8389361747),(1101,68725651447876),(1102,1098977826827509908),(1103,79172421296209),(1104,9335097462319832473764),(1105,30829305680793252013326340),(1106,53332622876704),(1107,68725987065881),(1108,247720521641435143),(1109,81915763957782),(1110,4353823453049633685526),(1111,8560320698775009263749),(1112,8389361715),(1113,75566940623001156706558099),(1114,1824013929413140486),(1115,62870046267194771252543621),(1116,53332153114677),(1117,69827176415287),(1118,5704687666),(1119,81919790981202),(1120,8191327264458348617881),(1121,35736879628305),(1122,554007631661555782),(1123,9298257997023956844692),(1124,990910679572062229),(1125,68010194893611054185111712),(1126,9002984003701568995476),(1127,4362469401),(1128,1318977),(1129,8389607509),(1130,486445941139071012),(1131,68725315903508),(1132,117108257235078),(1133,9445881489759759761553),(1134,77380587498735597255950484),(1135,572024230469492830),(1137,74357239914028594649227462),(1138,79167588868105),(1139,4353927054535982620710),(1140,2761029),(1141,8523849813),(1142,9003038032051945513128),(1143,1107994922022486151),(1145,9335065929424987136153),(1146,972869339471618183),(1147,73752444805181622010978437),(1148,4686004481607642964038),(1149,1153054008711544992),(1150,77380144799411771631329440),(1151,9445746394417134698656),(1152,77380144799408473029337248),(1153,131947905556497),(1154,9076838540034976899143),(1155,4612194982366663966756),(1156,1148557009375109293),(1157,972865490711134341),(1158,959372835650085017),(1159,2089024),(1160,140750441848977),(1162,1139543209829392544),(1163,14832099453),(1164,1139534413736370321),(1165,8523849822),(1166,9076811516241478590614),(1167,103366240837765),(1168,15435898921),(1169,9445872513900143747260),(1170,69826572509278),(1171,1035944471051608166),(1172,9076843046387410083975),(1173,51682885672982),(1174,7969952822025031950489),(1175,124807187701924),(1176,124806717800596),(1177,69827176570983),(1178,9445818439364641202336),(1179,131956697014313),(1180,9445818439364506919072),(1181,1107986125795221654),(1182,9335183005420965167254),(1183,572019282331623472),(1184,9445872513900345000045),(1185,344406301240456781604946178417855891636303),(1187,1139534415213011092),(1188,139101174472878),(1189,68725181661237),(1190,9076870068535266418886),(1191,73752444949314401467441285),(1192,3689754181594427990020),(1193,16106987561),(1194,9261364533069014925476),(1196,7084117225690567483415),(1197,959366238378991749),(1198,1144046262049292393),(1199,1080989267109158966),(1200,15301746793),(1201,1135039062794535017),(1202,131956831232101),(1203,77380144799411771899838671),(1204,55528894382121),(1205,139101174472887),(1206,9003002017000365129797),(1208,788217905451991176),(1209,508966138500735047),(1210,77380587534779238151790760),(1211,1747442840008957956),(1212,4612172464368527310884),(1213,138551418142844),(1214,1080994217999442085),(1215,38387748641262869798314016),(1216,4685981958111746252841),(1217,1837530776884428881),(1218,9261373529272213880982),(1219,572024230804594735),(1220,7969952809929397239961),(1221,1581182),(1222,463926292258414633),(1225,1032256),(1226,106115557138556),(1227,62126769381408),(1229,53332018855953),(1230,37480722248671019093557292),(1231,1499308),(1232,15089621313624238792708),(1233,125358017388709),(1236,73752887684684622807072900),(1237,30226281806164425760096260),(1238,69827176546359),(1239,69825498669088),(1240,572010485097603104),(1241,1783487578738401321),(1242,12953042998),(1243,531472589483597849),(1244,9445872510600199241915),(1245,7674777876553801015436),(1246,1581110),(1247,563007134804648013),(1248,130307430326437),(1249,3837386691973973729321),(1250,35667149065325183895003177),(1252,8117540287063797440645),(1253,69822679752751),(1254,4353679326865501896711),(1255,121501739794452),(1257,139100905971776),(1258,563012082607079492),(1259,69827377897573),(1260,8389492833),(1261,68727060865121),(1262,9003002018649834405909),(1263,9445872508951535780027),(1264,9408979022453853921468),(1266,972895730905170070),(1267,8389361723),(1268,60480052568102),(1269,4132476041012858945552),(1270,141304224292976),(1271,9371815281487770419216),(1272,468429892825489444),(1273,172884213976845304281818723615969382686724),(1274,139104396091585),(1276,77380587633869974691815598),(1277,3691421718),(1279,563007134804615245),(1280,68725987065888),(1281,126459138875433),(1282,633902378211985201893505482950),(1284,3099395315889445421062),(1285,14967038156),(1286,1098981675453816980),(1287,9408979023553701462238),(1288,121502545199136),(1289,563003284902903825),(1290,9076798001593969074199),(1291,140750441848848),(1294,6752310062980900307046),(1295,486445941273698340),(1296,100616588754984),(1297,35667149065323536439697440),(1298,609136625549358428175966994566),(1299,1139516820879220884),(1300,8191327264457340936230),(1301,8523395679932774531204),(1302,9445881522748665798861),(1303,77380661380308928101482672),(1305,292764215503224854),(1306,132503634845865),(1307,9482446177196128600118),(1308,130307430326404),(1309,27203708975691972105781252),(1310,1468220762757849127),(1311,56628540227631),(1312,1013431426489106636),(1313,123709890928846),(1314,1992356458997280194564),(1315,572010484829167681),(1316,9335065929974743072916),(1317,9445872513900143747292),(1318,7969961814378463568020),(1319,40878426359450087458638480498427609236),(1320,609136020865042665328319053961),(1321,8892375604549394137252),(1322,8560320698775009042565),(1323,1080989266169634856),(1324,74357424381469331744276614),(1325,118757524643975),(1326,1148550409084117152),(1327,972865490711117959),(1328,3689691126247949647876),(1329,68916630855267512113897604),(1331,121506840191070),(1332,2576158207668656290957109410496556),(1333,959370086871089300),(1334,73753367372096930460377261),(1335,69827377766485),(1336,8523849825),(1337,9003074085041173471396),(1338,414377900465627161),(1339,4686022498755535421519),(1340,9445872506202488479932),(1341,7969961830873688367239),(1342,563003285842878496),(1343,391858252256043033),(1344,68725181661252),(1345,75566940623003906559590578),(1346,9003002018649834406021),(1347,391843407708028953),(1348,66498779337639292866560134),(1349,47834460618805),(1350,76473450434700800018350225),(1351,77380661420849022000488670),(1352,9445881521099398504670),(1353,794689),(1354,8302034753247350358097),(1355,5704704053),(1356,8523368657784919343254),(1357,972883632652992660),(1358,5192923329947630627136762545610900),(1359,73752924596187168735658117),(1360,1148557008569901229),(1361,3691421721),(1362,9335065929974743187604),(1363,9076770979996205965462),(1364,9002984002601856114836),(1365,9408879927867479834831),(1366,572025878663061559),(1367,8302007727800557535380),(1368,9076798002144061571207),(1369,8191327264457945718919),(1370,999917878962151559),(1371,9076838537839242788999),(1372,76473561187228334476247204),(1373,11207630870),(1374,139105066508434),(1375,532497),(1376,7583834129),(1377,532505),(1378,69827377897575),(1379,77380144848956864553558185),(1380,184665178586120209),(1381,9445746396616225063065),(1382,968373436022988947),(1383,9445818464107209818287),(1384,9003056070092773687460),(1385,9408852908469007302810),(1386,9445872510601273245907),(1387,9445872495206566863053),(1388,9999671349),(1389,77379554490087314971697305),(1390,1135039063399170237),(1391,9076798003793396162695),(1392,4169459613797343305769),(1393,77380144848956864486310063),(1394,609136020754362200886062203014),(1396,9076798003793396162710),(1397,9335137994716412084412),(1398,1148557009375502556),(1399,9335065929974743187652),(1400,1148557009039925461),(1401,1040432131183288470),(1402,959366238378950809),(1403,1031424932129833108),(1404,563000536661114957),(1405,1031424932129874068),(1406,99516071190662),(1407,1031427681311695017),(1408,1085494515534733448),(1409,563017029469773901),(1410,9408911461862038323398),(1411,9408924972660920205478),(1412,887308094182588581),(1413,1040457421293019305),(1414,68725986992196),(1415,9445872513900345000110),(1416,8191336241416805433486),(1417,67707742059733873673289876),(1418,28110661563310171893194758),(1419,563000534513369133),(1420,391858251249369095),(1422,35735805804564),(1423,68725315903513),(1424,1098994319703179412),(1425,42540427933790804778689814218281549996),(1426,9335097462319832539309),(1427,130306356584580),(1428,810742502202318997),(1429,6235720156976914792583),(1430,9445746396616225054880),(1431,572010485164728352),(1432,3691421734),(1433,77380587593332632860598448),(1434,81917307691044),(1435,9334921796642577686697),(1436,463926291520200745),(1437,15436415081),(1438,55529028624425),(1439,9408979023553500029150),(1440,4353895502396998885398),(1441,1153060606586691772),(1442,531472589483352083),(1443,633893310382813301946463813784),(1444,761192459464155268),(1445,391843405828882440),(1446,9445872508950931742893),(1447,139103322218702),(1448,116560313360519),(1449,4649011904371877331020),(1451,531472588476825619),(1453,7969961813278951940243),(1454,8301994206003068993669),(1456,16107995241),(1457,14362787959),(1458,869298094323605652),(1459,720660062952030343),(1460,508963937866604583),(1461,74357830277398994273820838),(1462,6510256181),(1463,999917878961823879),(1464,999917878961578119),(1465,1992356458997481521156),(1467,38386900045993434027507756),(1468,9076870067985376010409),(1470,30225101070441715888963590),(1472,999917878961954963),(1473,1044931881915957381),(1474,17047535735),(1475,71939646596761015184359593),(1476,67103352950413652806238343),(1477,67103352950438941372235908),(1478,1783478785128718412),(1479,13503521126143398363185),(1480,8389304373),(1481,47832447229977),(1482,117661570228361),(1484,9076870068535266394247),(1485,81922005573714),(1486,3763541157889266212870),(1487,9076766458802244731033),(1488,56628540252201),(1490,50583374045237),(1491,222855504085979446974875844612),(1492,1071984270166507591),(1493,13745371881480),(1494,4353823444801282973703),(1495,604186074354943536044875022504),(1496,4353854987594686193683),(1497,7969961830870668173448),(1498,7969961814378463568008),(1499,28715308994614063085436932),(1501,572022030170775590),(1502,9335065929974877429893),(1503,4685941425714160394281),(1504,3800484194979173294118),(1505,968361891083747464),(1506,3763500621640436334596),(1508,999917878962077849),(1509,135802303979684),(1510,1004372543811280934),(1511,56628540153878),(1512,8523849836),(1513,11073396756),(1514,8523409194030259167385),(1515,722988418740655753939327975428),(1516,76473561133181838197891236),(1517,3837377684775725506565),(1518,463926292795170823),(1519,1819489987478233120),(1520,38387748713324312529608783),(1521,143617668984422448746939432964),(1522,7583834153),(1523,4353854987594887520281),(1524,3468402264857574121497),(1525,15053106176229332729888),(1526,1842020078028251140),(1527,108307734503444),(1528,423386199433338905),(1529,15089828503397293301780),(1530,37936708091909),(1531,53331683287072),(1532,62128917159968),(1533,1013431976379195575),(1534,238716071769702406),(1535,6241656853),(1536,21103543189216346422134601394759606295),(1537,4538430527368699109414),(1538,38387748713329811161595942),(1539,51130982113313),(1541,531460493849042985),(1542,9335115478367811158180),(1543,7305658333200229924999),(1544,391835709247488007),(1545,98531291680769657035685929),(1546,807172572689305748030863581190),(1549,15089828495700107870212),(1551,4686036009552672604239),(1552,1012661249297576467108089462788),(1553,35735805788168),(1555,19608202248872189333364267682101248004),(1556,76472970819353782246613160),(1557,3763563672035219521540),(1560,8456241206),(1561,123158255108150),(1566,15053115190025522962517),(1567,5132053815797784654234915712122974),(1569,8389492795),(1574,3689691126247949672454),(1575,106114146811944),(1576,160629894463682034054266355978298240188436),(1577,310765968152494085),(1579,100617394569268),(1581,55528894308372),(1582,123615875099842171600298004),(1584,594265624577617304826616905769),(1585,67707963335075671623598132),(1587,1032246),(1589,5132006769239149406055679816155216),(1590,2089014),(1591,140204712632501),(1592,68917073743765065298149500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140718c270399 0x4de09c863e800b 0x11045c686a1000a 0x2f0209cc5b9088a) (w 0x87442e415b8346 0x1d6c04381a512f6 0xbf409c84a1038e 0xc1cc83b105f2)) (q (w 0x22406180710262 0x1ab209cc1c701a6 0x4e4225844d026e 0xec417e82f9015e) (w 0x2241cc81310766 0x1d82098c003038e 0x31c43ce413798c6 0x4e46148c328273))) (q (q (w 0x107c250875b0e72 0x1c400181c70186 0x4c20d0c131081a 0x128463841cb883e) (w 0x10340e581370006 0x71c06180710262 0x7360e380c30e72 0x2f743668bdb184d)) (q (w 0x16e41cc8499131a 0x26c3b541d18006 0x4dc0e687370ed2 0x1034038843f0186) (w 0xfe40d081d10396 0x26e0e380890262 0x103403884a10271 0x71c0e580030262)))) (q (q (q (w 0x97c0b88284826f 0x18fa09ccb1902ea 0x19341da82fd000a 0x10a435686a10272) (w 0x4c41fc85b90732 0x26c22680030342 0x16b415c81c70112 0x71c0618739026e)) (q (w 0x26e54980058eb6 0xedc090815d0df9 0x1d3c13680f50dc2 0x18fa098c5ad038e) (w 0xa240b88175015e 0x16e42d6874904da 0xbe422686ad05fa 0x319c3bc844b0762))) (q (q (w 0xc1cc83b3014e 0x1ce40e3808900e2 0x1de209bc1c70186 0x2f9438d407180e2) (w 0xedc3768165151a 0x26c21f80d30e2a 0x71c0448137081a 0x18da09cc071000a)) (q (w 0x7c4303860b0a3a 0xb6c16a8abd10be 0x3c0ae80730286 0xedc06280cb0dfa) (w 0xb8c3a780f50262 0x4c62d6860f081a 0x2f943bb8a8d0ded 0x4e409883b702c2))))) (q (q (q (q (w 0x26c00184a1087e 0x71c0448137081a 0x4c6038800518ce 0x1d041db8a8d0de1) (w 0x1cec384816117ca 0x4dc20680710262 0x22421f80d30186 0x4c604d81c7000a)) (q (w 0x217c0f884870505 0x16b431182e105b2 0x34c38487150e3e 0x29c038809b0186) (w 0x4de0e383990766 0x1e6c09cc9090fe9 0xd6c1b28ae10343 0x2f940d041cb96a6))) (q (q (w 0x26c061873b0f3e 0x6860e3800500e2 0xd9409881d118d5 0xec417c8b5306b6) (w 0x22404d80030732 0x2d3c0d08071038e 0x2d4c1ab81a100e2 0xc1cc83b105f2)) (q (w 0x1ce40e380890136 0x1dd20e6c1c70186 0x12441a481d38462 0x78e2f186230c06) (w 0x5840f1843903a5 0x1ce42d6843f02b6 0x30c0e683f70ef6 0xc03881310112)))) (q (q (q (w 0x4de0e381a1026e 0x1e7c1fc84290395 0x1fcc3fa415b8e76 0x72e384871f0343) (w 0x26c0ad81a10ef5 0x140388137081a 0x7360e380c30112 0xddc294853d18c1)) (q (w 0x5842e48491167e 0x7343a2873f0c46 0xfe40e8815b0396 0x34c0388137081a) (w 0x14044843f0186 0x1c6098809b038e 0xbf417c8ba709a1 0x224226844b0006))) (q (q (w 0x4c40e380710d8e 0x2ffc1da40038b72 0x1400180718762 0xb4c38f40038732) (w 0xc4c31f40058e1a 0x1ab41ec80bf015e 0x16e41cc89bf0766 0x26e1308b188113)) (q (w 0x2be31989390589 0x1ee2061c2b70f71 0x2dc38e40d3849a 0x4de05b87148263) (w 0x56e05b80c10e11 0x3a069c0d305e9 0x30439c41cb80ce 0x62428c84b8839b)))))) (q (q (q (q (q (w 0x2dc38741d189f2 0xae4415828283a7 0x79615d87b883c7 0x2c8a069c62501a6) (w 0x203c10182b10bce 0xca440882430d22 0x203a0fdc5ad0572 0x8764b582f50586)) (q (w 0x1fd2115c0b70e19 0x2c42118c283030e 0x203203dc0f300f6 0x2ec38542338b12) (w 0x2a4c4c942418e6a 0x1de41cc8af884d7 0xb0e2bf827a8523 0x1f4416ac0b70e15))) (q (q (w 0xc9453f870e864b 0xe641358b5306be 0xc9e1ff85f6864b 0x4c63e88131064a) (w 0x1bda192c0030e4d 0xc940a2812100d2 0xf6406b82e9029a 0xe642dc80a706be)) (q (w 0x9ac4c981850fa2 0x4c614881310ef2 0xb9a0c2c4f515a1 0xa4613d8b7d03ea) (w 0x4c400182df0e65 0x17ac54787748683 0x1dc43bb86270112 0xb8c21f835f07a2)))) (q (q (q (w 0x1f44053800704d6 0x22609885cd1326 0x20fc0cd86d10ee9 0x2241ec80d715e6) (w 0x4c41cc834104da 0x2bec20d877b0b72 0x4c43e880a70682 0x2ec39d4089864e)) (q (w 0x2ec39c43278e2a 0x12a416185f68683 0x315a161c7390bf6 0x60a098c1310112) (w 0x15fc58b827b037e 0x4c42fd833f0bee 0xec400c80890586 0x1de400183990fa2))) (q (q (w 0x13e428a84b88113 0x60e29083328263 0x29c0dfcc6f0461 0x1f4419280890ef6) (w 0x8c616d885e8113 0xb0e38d80bb0e81 0xd5e39e80bb0e2d 0xe6404481cd0765)) (q (w 0x7360ad87d08113 0x182a1fbc41f0111 0x1e6c2ae850118de 0x1e7432585e30b5a) (w 0x1de21ffc36506b6 0x10a45a983ff0342 0x2241fc840d0856 0x6340c2408987ee))))) (q (q (q (q (w 0x22439c41858b62 0x194407087b68113 0xb4c3a343f78b72 0x8be11782ec87ff) (w 0x31b220dc2df0e45 0x2222044c089152e 0x1dea224c5b1031a 0xb344ac40898112)) (q (w 0xf45f48a4488a3 0xec41e984810032 0xe6449587d1012e 0x11e6044841f0b72) (w 0x11e4243cbf10e1d 0x51458944798112 0xeb43e880a70902 0x24ac06b8475079a))) (q (q (w 0x11e620f808908f2 0x1460d8807900a1 0x1e61e9803d0161 0xffc16684510e19) (w 0x121ffc0891256 0x1604483ff17e2 0xb7c3858be905d1 0x1d4a1ffc089121e)) (q (w 0x217c00a805b0b86 0x181c23283b5022e 0x10a420b80b70292 0x1d5c2f185ad0c46) (w 0xf4c01e840d0e16 0x10ac16f83990b72 0x2241ff82e51256 0x121c39c890f08f2)))) (q (q (q (w 0x43433d405b8112 0xa52172c3990766 0x1a0417282e70426 0xcfc2bf8a610a1a) (w 0x2fc31f85fb0bee 0xecc1d889e7012e 0xe642dc83d3007a 0x1de2172c42b1256)) (q (w 0xecc0538727037e 0x16c17280030732 0xffe39c8089121e 0x1420d0c1a10e61) (w 0x35c007885f00c6 0x201c0df80c50196 0xc3c0d087790b5a 0xe643b8892b07a6))) (q (q (w 0x16c17280030b72 0x10340448479121e 0x1e5a028c73907fe 0x256202dc7991616) (w 0xcfc18041a1936a 0xf405d80b0837f 0xe642dc80b187a6 0xb9602880891256)) (q (w 0x193c341822f00b9 0x313431e864502fa 0x98c14081170036 0x79c06d88bd0292) (w 0xb941d983b5067a 0x16e41e9803d0006 0x144002892b0732 0x2a5c02840058112))))))) (q (q (q (q (q (q (w 0x3040284005800a 0xf40868b1483cf 0xf4c1cc83b50766 0x14044892b0b72) (w 0x1dec028839903ce 0x1461368af2800b 0x22657985a30dc5 0xce45f683590655)) (q (w 0x43c05c84831362 0xae45b241e7888e 0x1c243868a6f0e3a 0x24ac19280a703ce) (w 0xe640028867088e 0x8be28084ac83cf 0x79e1cc81e70c75 0x88a172c8eb0009))) (q (q (w 0x2dc38a871d034a 0x1d3a115c22b014e 0x105e3e083ff82ce 0x1c740fdc63103f5) (w 0x2cdc16244518e2a 0x6943ef841708f3 0x7ec3ab41a5828a 0x8ac0d28c330596)) (q (w 0xfdc19281e705ca 0x8ac00181a508a2 0x69619281e705ca 0x8ae2d682311419) (w 0x1d6a20bc00307ed 0x87439a41a5834a 0x18c40b3815b082e 0x1cec39b87090e86)))) (q (q (q (w 0xb940f38325034a 0x79e48d8004834b 0x16b44448187133d 0x59c10e44178462) (w 0x1f6c58944518c62 0x126e0fd8778890f 0xeb4141818b090e 0x2654172815f079a)) (q (w 0x235c053848785ca 0x3cc1f887fa898f 0xf341d6800f00c6 0x32c0628005088e) (w 0x57c24d40f3890e 0x69419280f3098e 0x121e0318b6681e7 0x3ce39c80f30eb5))) (q (q (w 0x131e17a824d0589 0x131c267c2bb0589 0x14360af81a489a3 0xc94172899516c9) (w 0x35c1f881288a3b 0x18c1e683ad1256 0x32c0f3849b001e 0xc94286851d018a)) (q (w 0x1ce43ad80f3034a 0x6b445a867881e7 0x132410b803f034b 0xe641ec87c90526) (w 0x16e40018005089a 0x132410b81a483cf 0xc30d8bbb06c2 0x16e41cc83d3007a))))) (q (q (q (q (w 0x30820d2c0051256 0xc1cc83af05fa 0x19fa24dcc51042f 0x21cc25185870132) (w 0x641d7895113ce 0x2a0404cc68f0bae 0x113422585b90732 0x142eb8b0311ae)) (q (w 0x12ac00b81808947 0x1c5c38c8499095e 0xcf410b832a8303 0xb543e883b50f6e) (w 0x16e4002844d0896 0x267a10bc70b0732 0x9b438e85ad113a 0xcaa264c0b7095f))) (q (q (w 0xed43e8833d0936 0x16e4002844d0896 0x7d4176449b8732 0x12bc264849a8a1b) (w 0x85e07984a3042e 0xcac610814918a5 0x126e3e883b5067a 0xc1cc870b05aa)) (q (w 0x14226844b01e6 0x26433881808a3b 0x112c0018399187a 0x175c2dc8b03089a) (w 0x14457d8b1f000a 0xc9428e821701ae 0x2dc24d409991ae 0xe6428e8099095e)))) (q (q (q (w 0x113422580f30006 0x3843874099800a 0x112204cc09903ce 0x60617e87170462) (w 0xcac387814917e5 0x113422587d1067a 0x141cc80a7076a 0x48204cc0f30132)) (q (w 0x8ac3a441cb8396 0x8ae25182178ef2 0x8c60dc84f503b9 0x235c3a484170ef1) (w 0xc941158417814e 0x51424381ca8457 0xbe43b984db05d2 0x1924195864d0762))) (q (q (w 0x39406b8399017e 0x514243800e8397 0xbf43b984db05d2 0xcf419586490022) (w 0xe640e587d1076a 0x3942dc86c7064a 0x26411580f303ce 0x72e002844b089a)) (q (w 0x8c43bb88f90ee9 0x1de4446818d0262 0x10ac007806305ee 0xed419e832b0c92) (w 0x29c06280cb0fa2 0x1b1c1e880e50396 0x113404c822b03ce 0x16e400283990896)))))) (q (q (q (q (q (w 0x109c2fb4099864a 0xf42eb80e70cba 0x24ac2dc839907a6 0x43433e40e7800a) (w 0x2bec3a441cb8132 0x27ca115c77303cf 0x8ac17e8217082a 0xcf41cc85b907a6)) (q (w 0xe640e587d1076a 0xc9400280991256 0x2fb20e5c325082e 0x39c20a832b0172) (w 0x25c1d885d71606 0x144958399076a 0xe641e9840106c2 0x132205cc5b9000a))) (q (q (w 0xb541cc83b5014e 0x2e41cc83b50396 0xebc2fb40b98132 0x13142bc858681cf) (w 0x39c3e88415173a 0x175c2008b0306c2 0x16e41cc83d3007a 0x2dca073c0051256)) (q (w 0xf4c01e8019016e 0x2e42dc892b0732 0x60438e42178132 0x6ba0c0c0151846) (w 0xe642dc83d3007a 0x604611870a835f 0x6bc00a81cb064a 0x39c10b87d1067a)))) (q (q (q (w 0x1407980991256 0x36c38740b98172 0x2640e5892b0172 0x26639c8099034a) (w 0x1744585855116f1 0x39e54580988173 0xb9a079c15f1229 0x1c320c0c617171e)) (q (w 0x12420d2c71d08a2 0x1dd20d7c62d070e 0x2bcc4a8863f039e 0xa0412f82650036) (w 0x1ab41d78099117a 0x39c22680f5067a 0xb9a0e5c0050896 0x5f45bb81cf930e))) (q (q (w 0x72c5d2809882fb 0x5f418041cb8e92 0xa042bf82630036 0xebc04c85b9117a) (w 0x113419e868b0d26 0x1eda0bec0050896 0xc2dc811318ba 0xcf419583af0132)) (q (w 0x44e002844d0896 0x5f408981a50e29 0x72c0738005088e 0x26413c81cd05ca) (w 0x44c53a41a58396 0xe640e581a50e16 0x1c8a089c0e70132 0x5f443a41a59442))))) (q (q (q (q (w 0xe640738113034a 0x222001c0990006 0x2c41da408989ee 0x2642dc83991256) (w 0x18c43ad40b18006 0x14542d4865a81cf 0x26aa089ca4b09f2 0xe6460080db17ea)) (q (w 0xf458a803d075e 0x16e41e98099000a 0x5f6001892b0732 0x2c20d2c2cb0eb5) (w 0x21dc3b840b182fa 0x19dc356417d8732 0x1e449541ab8356 0xecc2dc8a750006))) (q (q (w 0xe04c80b10732 0x216a03cc3d1052d 0xed413f833d0036 0xf6407180c10163) (w 0x16e4225844d00f2 0x141cc809b04c2 0x20b20e5c0030132 0x4340e5892b162a)) (q (w 0xc04c83990136 0x38c0ad80b08397 0x112c226807907b2 0x98413c80050b72) (w 0x26400183990136 0x24ac58a8a8a800b 0x26c0e5800517e2 0x21d400180990732)))) (q (q (q (w 0x78a001c0990732 0x492002c40d117e 0x26607a807982c2 0x26e143885f118d) (w 0x2282058cb9503bd 0x150426a40e38312 0x73623181ae8397 0x9140f1c5470ad9)) (q (w 0x292a10bc85f0c02 0x13e425b422b8c5a 0x22840f842318a2a 0x86442f8aff125e) (w 0x2d2216ac1dd03c2 0x18fc5c642e580ce 0x180c1a48aca85f3 0x63416a42fd8dd2))) (q (q (w 0x12dc0168b2685ab 0x9bc405402d8976 0xf52180c2870506 0xbd2192c4450622) (w 0xd260b382c5040a 0xd762b1835d0abd 0xb5210bc387042d 0xb5626d84f905ca)) (q (w 0x1efc1b78a350161 0x6dc579808904e6 0x2c629484d68113 0x712172c8ef001d) (w 0xdec28743af8432 0x105660a847c86f7 0x2e520a9c15310a1 0xe3424a4417870e)))))))) (q (q (q (q (q (q (q (w 0x2c618780b0884f 0x9fc4d5801b0769 0x9fe0af84d08037 0x16a4115859b0461) (w 0x126e1c68332890f 0x59c26344a3870e 0x5de0bb84be895f 0x1ee2101c21b0405)) (q (w 0x1a4416244bf9542 0x55432043298652 0x131e0aa8ac8898b 0x2d0a264c9f50c09) (w 0xbc584830b0576 0x145427984b5096e 0x12ea268c49d0b52 0x135e2d484b50dbe))) (q (q (w 0x187429e86d30ad1 0x6545a1830a89b7 0x1c9c26886ce8a1f 0x1ca4277879689a3) (w 0x14de2d48ab88a3b 0x9e400183ad09a1 0x158649b8a568aa3 0x15442c3c9530e4d)) (q (w 0x2f4c25d45518006 0x15422e1c82905ee 0x77a2a8c70f04fe 0x15443ba45f3901e) (w 0x1ccc27887b08aa3 0x13442b084bf0bf3 0x1e6c27687968c23 0x152e2a584d48c3b)))) (q (q (q (w 0xacc4a482531041 0x13c43d485151246 0x18de2f184df1406 0x18e639e84ef0e41) (w 0x1034597816d0ee1 0x18e442e8975028a 0x12d428787388c83 0x16a424e8515096e)) (q (w 0x137c1d6870f0c82 0x1c82287c5510006 0xb12320c74109e2 0x137c321c49d164a) (w 0xc28786410ac2 0x15042b4450f8aa2 0x19044a4851504a6 0x143c15982b90c72))) (q (q (w 0x143e2a8800309be 0x143e287827f0e1d 0x38c407888b03b5 0xac624e82b1031a) (w 0x1dea287c50f0ee9 0x17e226dc4df09b6 0x184426d85610d82 0x1eb431b872c89b7)) (q (w 0x143c387827f09b6 0x2f1226dc003075a 0x11f404b80bf007a 0xe641d988671256) (w 0x1e6c04bc41f088e 0x18bc31285f90c62 0x25e04b8728817f 0x18c404b84f1017d))))) (q (q (q (q (w 0x25e31786250bf2 0x2fe39684f10f51 0x25e26d80970005 0x5f639c863102f9) (w 0x18bc0be82b116c1 0xc26f809709b6 0x5f645c8738812f 0x1c9a04bc0970ee9)) (q (w 0x139c4f6870f04fe 0x25e04b800309d6 0x248c206859b10dd 0x136e2d48515102e) (w 0xbec20785110c29 0x26ac1d9857f10ce 0x16e41cc88290036 0x1dd4268895285f7))) (q (q (w 0xeb413c84eb038e 0x206c412440f8006 0x190c36744d1881a 0x1ce427584df0eea) (w 0xcca207c003081e 0x2f9c627450f8a36 0x1aa288c40f0b72 0x2240ef8b830082)) (q (w 0x224c3a487711232 0x4341e68be70eea 0x96400184df0b72 0x17e61c383328aa3) (w 0x145440b85710862 0x138c3b88b330ee6 0x137c28882590aa2 0x1d52288c40f0006)))) (q (q (q (w 0x1cbc3cd845117e2 0x5f60be840f0a22 0x5142dc84d10901 0x2f9c3a444d19022) (w 0x134626887268a23 0x1cbc5f884790ea9 0x59c49a44d189a2 0x13443948bf10e46)) (q (w 0xffa2a8c40f02fa 0x11e449583ff81c2 0x5f426885511022 0x12bc3cd4551881e) (w 0x13442a886118e5e 0x29820bec40f02fa 0xcf406f80db0022 0xbdc1d9892b09ae))) (q (q (w 0x2fc05d849d1052 0x137c1cc87210e56 0xb2405c40118006 0x2ec1ab82410e7e) (w 0x314c53040bb821a 0x103428940bf9052 0x257c2d483b30483 0x2fc400185b90732)) (q (w 0x2fc21483b2867b 0x2fe06f80db0732 0xcf410e81450912 0x154c30780110176) (w 0x2fc400184ed09ce 0x1ed4158895e8177 0x1c9c23c833d89be 0xc2a980bb06af)))))) (q (q (q (q (q (w 0x2ee207817d17e2 0x16e43bd82cd0a21 0x10a6166877a82fb 0x137c4ae82b10f59) (w 0x2ee05d817c8563 0x10c416285f91089 0x9645998167168e 0xf341d687270ee2)) (q (w 0x103c00184df021a 0x184405d8447087e 0x5f605d8447081e 0x1e5a244c4af0e9d) (w 0x2fc08844af88a2 0x313c244821d028a 0x111c207834107ee 0x5f400184ed0176))) (q (q (w 0x16e405b87b6817f 0x1124257421d81c2 0x2fc10e8727067a 0xc0be855309da) (w 0x2ee05d8447081e 0x25c207834107ed 0x2fe04b80bb136a 0x1fc20bec3350ef5)) (q (w 0x139c1584005800a 0x1c9c0be80050f62 0x2ec05f80030732 0x1d22002c097081e) (w 0xaec05b83f70bc2 0x1604b8005081e 0x24ac60880db05f5 0x19043cd82c3088e)))) (q (q (q (w 0x71c27784f109d6 0x4205dc003021a 0x1ca425084e7088e 0x2ec00185610e5e) (w 0x2fe1658a368023 0x43427682c307ee 0x111c193417d8006 0x87608683f717e2)) (q (w 0x130c17d805b0e9d 0xc3c00d857f0c2a 0x24ac1e980df01b6 0x6e2dc80030732) (w 0x1ce400d84470ee1 0x2ec10e80110682 0x25c2f880bb02fa 0x4600286310c5e))) (q (q (w 0x1e6c2238bf1017d 0xfda00dc00309e2 0x4345f88447026e 0x1e8c27387a080b7) (w 0x6c02d83568177 0xc04b85f10022 0x4600286310c5e 0x1400dc6250ef5)) (q (w 0x8445fe40058022 0x16e4ef82528023 0x152a04bc53f0665 0x2fe2e481f11116) (w 0x2a42002c0050eb5 0x8642b440db88d6 0x5f62728a1e826f 0x4da108c5470acd))))) (q (q (q (q (w 0x7f425b41378442 0x66c05841fd975e 0x8762798a728163 0x2eba110c0f50251) (w 0x2672158c6030b36 0x15408a42c38676 0xc9e15282be85f7 0x9ea19ec2050979)) (q (w 0xc7426c417382e6 0xd5e136895a8683 0x2ef21fbc3eb1181 0x188c06c440f87d2) (w 0x11262e38b5681b3 0x1002235c3eb1765 0x171c36344018b6a 0x8c62d482308913))) (q (q (w 0x26da257c5c10f99 0x17045dd44c38b8e 0x6a62e381a889a3 0x1ea26bc45f17a9) (w 0x16f4602400d801a 0x13662e38bac80f7 0x2220d0c28f0341 0x18b410b408989ee)) (q (w 0x13962da87c8842f 0x2f82288c6130b29 0x16fc534435b86b6 0x135e1f684d68a27) (w 0x2ba006c3310019 0x183c0d040af82ce 0xcc62df835a8343 0xd6e17082d913f1)))) (q (q (q (w 0xd9c269454b8bc6 0x179421882fc8aa3 0xd461a8880485fb 0x159e42f81871111) (w 0x23b229dc8850a75 0x48a2b4c5ad056a 0x217c180459580ca 0x184636787268603)) (q (w 0x280c39584e30e59 0x1ca427587988c27 0x184630880028c6f 0x2c626880b10c35) (w 0xc2a31cc44710ce 0x3042e14641868a 0x72a2e1c00309be 0x4dc52586438b26))) (q (q (w 0x136c1d8885f081a 0x16a424e84b505ee 0x1a643b846478a2a 0xe6424e84b505ee) (w 0x14542d4800309be 0x192e0018b3b0c22 0x127410e8205175d 0x16a426f8b3b040b)) (q (w 0x191c59d464d8a2a 0x192c31684db0c9a 0xc26f83990c22 0x137c11281ba89b7) (w 0x136c2c341bb8006 0x129c14044db8006 0x1ce406080031052 0x138c3ba44a78ee6))))))) (q (q (q (q (q (q (w 0xa040b881308c23 0x136c1cc83b505ee 0x4c639c84a70182 0x4c2180c5ad0601) (w 0x1c6209cc77b0272 0x1dc21dac71709c6 0x4e60028139148e 0x16b442f89b903e1)) (q (w 0x18463088772894f 0x2c045c384170add 0x105e0f782450a82 0xf344e78b4d094e) (w 0x4e431684df0732 0x15be00184db0262 0x29c18081eb082d 0x137c1e686110ade))) (q (q (w 0x18b409884db0006 0x85c19943018272 0x10c421c859b1246 0xc040c684870462) (w 0x136c09881390c5a 0x2ee4b280ba8263 0x4e62cd858d0c0d 0x85e0988b610005)) (q (w 0x8c63a084e70e7d 0x38c0dd82d70171 0x4c400184df093a 0x1ce205cc4db042e) (w 0x85c2d4849d0b86 0xc0609887768377 0xc0420bc4e70ee9 0x2e600180b90603)))) (q (q (q (w 0x6ec1188a970f69 0x2e605c81310006 0x85c05c8bef0309 0x1ebc002413189b6) (w 0x4c40c282f70732 0xc0426d82170172 0x105c3bb40058006 0x4c61c4848c8173)) (q (w 0x6ee219843b0665 0xf0a10bc1e50fd1 0x1b9c3e7402b8056 0x2522118c5ab0bc6) (w 0x25fc24140118022 0x108c32484470656 0xc062dc84970826 0x11f420a839f1305))) (q (q (w 0x10fc50882308713 0x10562f18a9105ae 0x105e2808555187d 0x1e7a243c1751489) (w 0xf6226dc62d0c42 0x161413287cb1856 0x1556002876c89cf 0x16ac29083030979)) (q (w 0x7e40fa85628adf 0x80e10182f483eb 0x22ba10dc21b03e1 0x1d6a2c6c49d031e) (w 0x191e16585c39586 0x9f2325c70f0e92 0x2ea4261464d84c6 0x2aec07084e50a52))))) (q (q (q (q (w 0x1f1c39c465181c2 0x1434140464b8c96 0x111c3dd86388a1b 0xa6401f83d48c73) (w 0xe5201fc5c701ca 0xe561a28367071e 0x192a329c3030665 0xbea325c739016a)) (q (w 0xe7c4f540df81be 0x13141eb880106c2 0xbee22385bf07aa 0xafa262c5bf108d) (w 0x8c04642a7854e 0xf5a014c30d0052 0x1c3a15fc44b073e 0x7240d6439f8c96))) (q (q (w 0x19d4173827b1396 0x6b643582610c7a 0x20ea225c3a11761 0x180c24a850106ee) (w 0x97c07a8af28c97 0x24141e9465584fa 0x1ddc11d87268cb3 0xe7c053865505ce)) (q (w 0x8ec11f86ee8cab 0x196e0568644847f 0x1fdc32a8099073d 0x6943b8839f000a) (w 0x1eec32c861a8cab 0x195632a87388cb3 0x1d52046c0730119 0xbac37946658f8e)))) (q (q (q (w 0x1f84031823f0f8e 0x334332800f14b6 0x1e41f780a7018e 0x1e61cf83ef0caa) (w 0x1d1c00886310405 0x4a403187c70e46 0x16ac00781610062 0x1e41f784370caa)) (q (w 0xe7c06680c7014e 0x5841f781248023 0x4639c839f0022 0x1e606380cd0fb1) (w 0x58400780230255 0x1e455283a71492 0xcca11fc39f07de 0x1232175c34506d6))) (q (q (w 0xbac1eb843f02c2 0x8fc026804b09ba 0x165c1cb85a1074a 0x16e403c8aa51492) (w 0x35c1cf83ef086e 0x3944e640118022 0x18641e78510809b 0x19142ef84b1052e)) (q (w 0x1e6130804d02ee 0x1dc211fc0050fed 0xcbc24d40118022 0xfbc21b8495165a) (w 0xf3e0b082eb8c5a 0x25a2288c39f0022 0x25b230cc17911aa 0x16ac62d86cb014e)))))) (q (q (q (q (q (w 0x8fe11f839e8cab 0x5e436588c90501 0x1ca43cb851d0ccb 0xa042ce89dc8ccf) (w 0x87410281710c16 0x16ac333851509e6 0x5d452284e6840b 0xa042c282650032)) (q (w 0x14740bc89690d96 0x15aa273c7290f2e 0x145427981fd0aa2 0xccc29f84e7093a) (w 0x8fc10284330876 0x43426083cd0112 0x3d42e8828f0b56 0x1a1434a4089873e))) (q (q (w 0x9ec00b81ac83fb 0x122407282610f8e 0x2243a784c1095e 0x1e5c28a821c835b) (w 0x1ca413d896902e2 0x6b41fd876104fe 0xe7c044874f04c2 0x16e4288879f0b56)) (q (w 0xf3c1cf40898022 0x4600880890e76 0x872044c30d15dd 0x442aa41ad8b52) (w 0x8fe15d82b0840b 0x28220bfc0bd02fd 0x2d02273c28104ca 0x10cc199451d84c2)))) (q (q (q (w 0x16a654389b48aa3 0x1d62333c71f0296 0x16a438f80f31742 0x1f022d4c7330f5a) (w 0x38428e46698296 0x129c2c98b6a8cd7 0xae44128b4d0272 0x19be0c382848273)) (q (w 0xefe0c983bf0979 0x1324162859f0cdd 0x33c10044c98572 0x178c1708b0e8403) (w 0x19be51c83c085c3 0x194a338c59b1245 0x44e52581130bca 0x1f3c374834f0785))) (q (q (w 0xbaa339c5e30b56 0x8bc1a9467582da 0x19544b4859d0b06 0x8be0bc84370b56) (w 0x19e636786778ee6 0x16ac26781670405 0xdcc2b64203886e 0xf220d7c387035e)) (q (w 0x6ba1b9c4bd1652 0xbcc0e6467b82ce 0x94c0f142f38cf6 0x194a0f1c2b31292) (w 0x2a42159c37305e6 0x2bb43bd42f388ae 0xa1a33dc43708af 0x59c0e6467d819e))))) (q (q (q (q (w 0x19fe41285e50666 0x212342c1451155 0x167415c85ab12da 0x146c33f4085904a) (w 0x19fe21b82b914f2 0x298c524802f15e9 0x1a2606783ef04da 0x169428d89a30511)) (q (w 0x16ac55283cb1492 0xf9438a4693886e 0x2b8c0f8469584c2 0x166c2f380e3146a) (w 0x1c3a2f3c4f90a2a 0x98413e8699816a 0x1d2439c86750d37 0x143c1e5469d88a2))) (q (q (w 0x10dc1f780cf065e 0x201c1188326865f 0xc32287c4370b56 0x33c52485a512b6) (w 0x1a8e21b83ef0fd6 0x10dc2d58a850111 0x44e2f381128113 0x10dc1f780cf0ce5)) (q (w 0x2b4c3f582a68bcf 0x16ac21b8807074a 0xbf456b8332854f 0x16ac1f7816d092a) (w 0x5b459642fd886e 0x794403467387de 0xc9a0f2c5ab086e 0x122c1b587c50fd6)))) (q (q (q (w 0x13721b5c46107de 0x6f62a681bd063a 0x20940c6859f0509 0x19cc17e431d8572) (w 0x2b5457742fd886e 0x10dc2d586530306 0x122e5a684a68307 0x1c9a26ec4e712d1)) (q (w 0x1a963b98673967a 0x2ce4421833f09b9 0x1c9c002817917ba 0xcfc16f8750867f) (w 0x25a439642df8d4a 0xcfe51685e301b6 0x98419f80db0f41 0x191206dca2d0bc6))) (q (q (w 0x99400c87ef02ea 0x1b2c140858504c6 0x16e4277817912d2 0x36c173841b02eb) (w 0x1052131c90f05be 0x1e5c3d0875102a2 0x243c16f80db04c6 0x178c1ad873881b7)) (q (w 0x3cc33340db81b6 0xe7a131c76b0eb2 0x9e43a4875b01e6 0xbb2079c7730ce6) (w 0x3cc393815102ea 0x1daa079c7730ee2 0x2cc08841759316 0x214533885c85bf))))))))) (q (q (q (q (q (q (q (q (w 0x92c00e433f819e 0x344337424b83d6 0x209404283db0b3a 0x52c50882b90b56) (w 0x1d6c19f870f07ea 0xf3439384ef0e72 0x36c0798175088e 0x1a3c5ef40f38ee2)) (q (w 0x2cc5f6433f935e 0x120c4bf833e86b7 0x111c23b81510672 0x3cc06d87270ef6) (w 0x36e3b987710b72 0x27a2079c35b098d 0x25fa0bec17d0392 0x13cc2d441c98b72))) (q (q (w 0xccc0f1805b0ae2 0x10cc28a890f0ed6 0xddc04384570876 0xcfe22b840d090a) (w 0x98c04b8ba10f59 0x1c1c4f7838b0ada 0x243c3b58333029e 0x10ec21985150aa6)) (q (w 0x21e043833f08ae 0x21e043854b02e9 0x111c2dc881b1495 0xae439c4097810e) (w 0x134055817682eb 0x2ae130844b04f6 0x10ec21981e30665 0x14a402d856c83c7)))) (q (q (q (w 0x78c49185d50c2a 0x98e22381e38a2a 0x76047820b0039 0x9e400e8255064d) (w 0x7c42ba8614803b 0x7449189df0baa 0x53c37a80770496 0x14542dc82630666)) (q (w 0x51421d8433088e 0x167c1df81f0803b 0x217c49189df0b36 0x53c37a80770496) (w 0x740f187370666 0x120423e814506ee 0x25c20684330876 0x111c28a85b90b56))) (q (q (w 0x2a4c06d8727010e 0x2cc51d401d8ee2 0x21e07088a90222 0x25e49f852b02f9) (w 0x1f2c0878019090d 0x25a4140858504ca 0x36e05586cb02f2 0xbfa0bec14b0e1d)) (q (w 0x160425684ab02f6 0x1a5c3508c1310ce 0xce44d785590d5a 0x78e04b84470906) (w 0x82e176823b0eed 0x1dda120c2410901 0xf41e94255803a 0x8542c287cb0db6))))) (q (q (q (q (w 0x15742b1827d04ba 0x1d22131c47b026a 0x111c2dc80ab0592 0xae439387391292) (w 0x26742bf8a7684cb 0x98c209825d04fa 0x98e2238423026a 0x264a13dc5d51281)) (q (w 0x1c0a132c75b04ca 0x111c05543279206 0x16ac12040ab8b72 0x9944c984470b72) (w 0x1c9c05589bc8483 0x514100873884cb 0x68c03d420184ca 0x264c100817c80f7))) (q (q (w 0x1c9a0bec75b0482 0x54412a817d132e 0x16ac54e417d82fa 0x5f60be87708403) (w 0x90646f827b127d 0x24fc28084fd0561 0x250212ac5ab0982 0x16ac32a86190b3a)) (q (w 0x9ee29586c484cb 0x316c36580bd05fd 0xcfe317875a8563 0x27aa1adc47502fa) (w 0x72419582fb01e6 0x52c4d783390906 0x27041e440f3888e 0xa0c2cf85a50c16)))) (q (q (q (w 0x1d0440c82b90cfa 0xac417dc5ab000a 0x125c0e486ad0d2e 0x103400285f10f46) (w 0x24a4049438b8826 0x91c10387751512 0x8cc4c085a30b4a 0x1d2433e85690506)) (q (w 0x1ce451381690572 0x16ac27f88150dee 0x1a5c1588093800a 0x1584002877b0d5a) (w 0x1dcc3128377081a 0x5f41c583790702 0x104c19c872708ea 0xd6c2b084830902))) (q (q (w 0x16e406d42b18eb6 0x81c1bb89ba81b7 0xa0c23e8333048e 0x1034219843b0ad2) (w 0x1d0440c82fb0572 0x1d9c24b870301b6 0x5f400285f10f46 0xd6c2b0872708ea)) (q (w 0x36e158814f028a 0x1b2a17dc1350501 0xd40bc896909ce 0xdf42ad887103ae) (w 0x5e417d847d0c32 0x182c10482c482f3 0xae433e82830b3e 0x5e440a85ab0e72)))))) (q (q (q (q (q (w 0x1439382b101b6 0xd6c2b0847d081a 0x81c04742fb8eb6 0x1dc2b48283048e) (w 0x205437b87390666 0x24c219843b0bfe 0x1d6c00286250ef6 0x140bc82fb06ee)) (q (w 0x1584393847502fa 0xac40a7814506b6 0x13fc31c408f81b6 0xb2c3a8807b0f42) (w 0x23c3b186250f4e 0x1c9c23a817d01b6 0x6a047c35b0ac2 0x36e3ad8093888e))) (q (q (w 0x23e23a817d011e 0x3ce24b80f30e35 0xe7a0bcc05717d9 0x21c4da420784f2) (w 0x1204241841306f2 0xac6387814b0672 0x177c11682351039 0x105c0f186150abe)) (q (w 0x120c4d7840d0392 0x16e400283390902 0xbee2258c1a83c7 0x192417d87cb007d) (w 0x219a17dc5b90896 0xbec0008b9d0f76 0x186c297832b1302 0xdf4211847c8703)))) (q (q (q (w 0x1c2c41a838086fb 0xe7a1c0c37d0596 0xe040a581e30572 0x15842f880f30562) (w 0x45402a8a3a83c7 0x260c36c8bed0222 0x1204241841306f2 0xdf40f1870d0296)) (q (w 0x1d420f1c5f101e6 0x26bc0e480870596 0x18940a587a70906 0xdf40f187630e2e) (w 0x2682043c5f101e6 0x2fb408881150152 0x52c5fc832b0db2 0x1c320e4c71f01e7))) (q (q (w 0x125c0e4862501e6 0x111c22284410be2 0xc443f34087810e 0xde44a140f38a5a) (w 0xd6c04780868393 0x16ac23a817d0e4e 0x1d412540879526 0xf5c01e8b9c80eb)) (q (w 0x24943dd808f87a6 0xde43ad86250ef6 0x120424184130eee 0x5f41ad80db0b72) (w 0x2fe424b40db88ea 0x17c406d8339088e 0x98a06dc47502fa 0x27b43ad41e38b72))))) (q (q (q (q (w 0x722125c47502fa 0x104c39c808f0572 0xdf42dc85f103c6 0xde441a808e8393) (w 0x10340e441e388fa 0x16ac49287bb03c6 0x128400d837d0b72 0x5f404387270496)) (q (w 0x5f404980db08ea 0x161a043c75b08ea 0x24e23a817d0c5e 0x1c94278833f0ecd) (w 0x11d40be80870126 0x8a436d40879526 0x2a7a049c2ed0a1a 0x1eec28940db872e))) (q (q (w 0x18bc13f41c9906a 0x9fc04341e3810e 0x98e603847c8497 0x120c24084131305) (w 0x6e00d824a84ff 0xac63d1817f0601 0x9fc17d80bd0f8d 0xb8c24082b10603)) (q (w 0x98401f85b90896 0xe2429583f28563 0xc4623e86a71306 0xc4417d817f0ee5) (w 0x98401f85b9180e 0x78c2f882b10eee 0x243439c824b0036 0x1d6a00dc9bd010e)))) (q (q (q (w 0x1d6a01fc01b05d2 0xfc00d824b82a2 0x1d6c3178ac68037 0x1ce201fc4f90a2a) (w 0x1d6c48687770602 0x6c2418377007e 0x1cda158c2e9010e 0xfc0f1837704c6)) (q (w 0x54400d808705aa 0x7cc0e441e38562 0x34c1be877b058a 0x5140f1824b0eee) (w 0xf5a069c0870562 0x48406b80f901b6 0x7640c485e081b7 0x334063800f036a))) (q (q (w 0x1a40b4825701b6 0xfc3ad89030dee 0x1d2417483770b56 0x120c240840d01a6) (w 0x6e2dc80870036 0x11fa01fc0c7001d 0x6e069801b02a2 0x6e00d844704d5)) (q (w 0xf541ac84131475 0x34e24184810672 0x34c5c6837f17ed 0x18fc31e864f00ba) (w 0x1364009c0130152 0x3840e38111022a 0x6c043870f0296 0x34e31784c880bb))))))) (q (q (q (q (q (q (w 0xe7a06dc01b0e1d 0x1743a4401b8036 0xf5401b80128393 0xb5a009c1150222) (w 0x7242e6893b0ace 0x6c0e3801301ae 0x4e06d85ab010e 0x16ac3a380d30ea9)) (q (w 0x78e00d805d010e 0x21c00d84790eb5 0x24943ac41e383c6 0x92e00981e300ba) (w 0x98e04384790035 0x78c13189250ed5 0x4e174824b0026 0xb74444818705ad))) (q (q (w 0x111c0758c3083c7 0x4e06d805d0026 0x1d9202ec8470ed5 0x172125c0130596) (w 0x92c028847901ae 0x21c2dc85ab03c6 0x72406d80eb0036 0x1eb407f805080bb)) (q (w 0xd5c02e844703c6 0x6c04385ab0392 0x4e06d814b0026 0xad413783b90b4d) (w 0x6e2f185c9017e 0x4c1fd82030039 0x1d8c117873680a3 0xfec00e80510e4a)))) (q (q (q (w 0x1d6a028c6130026 0xfec00e80510cfe 0x2cf439d401d8026 0x146394874f0f2e) (w 0x17639c86770e4d 0x146309801300a2 0x2202043c0130ee1 0xbac1c38547028a)) (q (w 0x1c3a05fc62d065e 0x21c05f80db9586 0x10dc316848b00a2 0x14600e8051010e) (w 0x14205fcbbf09b5 0x2fc3a7405189f6 0x1e640be87290c6e 0x19d43ad40bf8026))) (q (q (w 0x1cda07fc70f017e 0x194a0bec7650a3a 0xaec0b38373039a 0x3fc070872702fa) (w 0x16742f2859b14f2 0x10dc2d5851506a6 0x2fc31680510b72 0x5f615d82b281ff)) (q (w 0x18b453c80ff0e8e 0xd4c2ce85e50b36 0x10dc02885ab0a2a 0x18b453c89d3017e) (w 0x3fe05f80510a2a 0x10fc0d7849b0921 0x51417388bb044e 0x17942ea862d05d2))))) (q (q (q (q (w 0x10dc2d5851506a6 0x2fc028867b0e92 0x19e439c405181fe 0x5f205fc0870e4e) (w 0x2bac28a862d0b56 0x8ac2f2859d0b36 0x21c05f875b086e 0x1a4c25983ca817f)) (q (w 0x33c1f78af51492 0x3fe136862d086e 0x2fc00e89d315d5 0x17200ec087086e) (w 0x1bda02ec0871676 0x5140b282ed0472 0x8ac2f28653039a 0xcf41b940bf886e))) (q (q (w 0x166c2ce8727017e 0x17428a8aeb0456 0x7404384370b56 0x17407f870e80bb) (w 0x74561808700a2 0xbf434c8c5a803b 0x743ad87390ee6 0x29e2028c727010e)) (q (w 0xddc2ae8501047e 0x59c492843f0922 0x7943bd87770a56 0x17621b85870b56) (w 0x2fe1b582a70665 0x2bc440382310a42 0x1d6a07fc4370b56 0x13f4028877500ba)))) (q (q (q (w 0x21c0738087003a 0x1ddc3e1877a80a3 0x208c2ea87f10b72 0x740438051086e) (w 0x59424840518eea 0x146028875a80bb 0x10dc39c82650ee5 0x21c00e85870e4e)) (q (w 0x33c1f786ea81cf 0x6be11d88ce82fb 0x5f438781c98eee 0x21c00e80e70e4e) (w 0x213432540e780a2 0xb0a0e6c23b0bc6 0x2b841f9844d03e6 0x9040f1c255127e))) (q (q (w 0xfbc0e6877b0a56 0x1c9c3bb870f0476 0x10dc2c385ab0be2 0x78c49241cd8942) (w 0x8ec3358c670a56 0x73439387770e72 0x742c385b90be2 0x12840288087086e)) (q (w 0x58459641cd81ce 0x1fac52483a50ca6 0x78e21b80cf07de 0x8ec0f188cf0e1d) (w 0x39c0e687270eee 0x39e0288087003a 0x13341f984b1033d 0x25c283850509c2)))))) (q (q (q (q (q (w 0x1dcc3bd84990a56 0x161c2dc87270eee 0x21c0738623003a 0xbb404181d6812f) (w 0x267435a81f90706 0x2b8419d83310d1a 0x14ac11d83f3127e 0x128439387770ef6)) (q (w 0x17c40738623012e 0x21c00e85870026 0x143a00ec77500a2 0xbf2028c6230bce) (w 0x3fc38640838c62 0xf3c387409783ca 0x20c3ad40e7810e 0x20e387808701ce))) (q (q (w 0x1ce207fc2790d39 0x7407f80af815e 0x1d2207fc75b010e 0x736551819f88a2) (w 0x1ce40fd86850109 0x216318843701c2 0x2143a484790e71 0x743b98087039a)) (q (w 0x21607f80bb0106 0x15745b485050355 0x216042875a81ff 0x138449283d109c9) (w 0x1443bd87770a56 0x21c04282e3079e 0x15ec1e884ca8357 0x139430b861b039b)))) (q (q (q (w 0x1443d187a70a56 0xb8c2dc81ab079e 0x6ae3878085010e 0x242c09480c71691) (w 0x5840f1c0f50132 0x1d640f9c3ef03cb 0x214171801d00a2 0x14607381ab010e)) (q (w 0x1c7c311823105ad 0x21c21b80510e16 0xfc09240518356 0x2a5407f42039216) (w 0x239c1f98313087e 0x138449280f302c2 0x7cc2dc87550a56 0x3ce21b83ef038e))) (q (q (w 0xfbc07981e50ea1 0x6ac07380510e1e 0xed2028c087003a 0x21c02880bb079e) (w 0x144561808480a3 0x10dc089822a80a3 0x16ac31182e0810b 0x188c05f40bb886e)) (q (w 0x148421b85ab100e 0x1dea05fcaf10a46 0x21205dc0870176 0x73449240858c5a) (w 0x12bc3bb852b1266 0x78c3a440e78b72 0x2ec1f780e702c2 0x740288087010a))))) (q (q (q (q (w 0x2143b840bb8e1e 0x2c843f540e78172 0x1439c8815031a 0x4c07380bb0b56) (w 0x740288087086e 0x39e318831c8177 0x1d6a05dc0bb0e1d 0x3ce0438b93033e)) (q (w 0x3cc3ad80e70e71 0x2ec04384370b56 0x1ce200ec01d00a2 0x2b0c00e405183ce) (w 0x144200ec7750176 0x2ee043801d0026 0x1fac2ce88230eb5 0x3ce04380bb086e))) (q (q (w 0x1dea07fc3cf010d 0x2ec07f817d0c46 0x23442464113810e 0x2894199839506da) (w 0x165c1f78009060a 0x13fc3f583a50b42 0x10fc05883d28013 0x16e41748145091a)) (q (w 0x44c004830d068a 0x33c5248689003a 0x10dc3f5839707de 0x13fc07980870176) (w 0x2ec344874901fe 0x5243874009810e 0x2600480da8163 0x16742928b430791)))) (q (q (q (w 0x237441183db0412 0x10dc2d586310572 0x10dc614875a81e7 0x2600480870176) (w 0xc14007816114bd 0x33c35188631492 0x7bc24540ff87de 0x2e0c022806a8227)) (q (w 0x9642f9813902de 0x44c445875b03f6 0x7427b862d169a 0x2405d8087086e) (w 0x22aa089c083021a 0x7ec079814507fe 0x21c009875b08f2 0x44c04180090176))) (q (q (w 0x21c07f870e8107 0x20a004c0090176 0xa2a004c0091586 0x6a041c60b0966) (w 0xd8c04b401b8b56 0x4c1cf8011021a 0x12f204bc009003a 0x6f425340f38612)) (q (w 0x1484291800f0666 0x164c2f280c901a2 0xae4411820107b6 0x127404b875b0c62) (w 0x21c21b801d0012 0xe7c05f8010812f 0x46004801d0026 0x20c00781bd10bd)))))))) (q (q (q (q (q (q (q (w 0xe9c1d283090ca6 0x29242cb859d0b4a 0x16ac1f780cf0fd6 0x190a009c437093a) (w 0x8ac2798515026e 0x3ca041c62d093a 0x20c0e440bf832a 0x82a041c72710be)) (q (w 0x1c3c0a4808315d6 0xb8c00880130e4e 0x10dc004801d012e 0x6e41a04011810e) (w 0xe9c1d2800f0ca6 0x12745528a490b2e 0xfbc06784f50b1a 0x1c3c32880508027))) (q (q (w 0x6c3bd82790026 0x2142d5818d096e 0x61427a80e3010e 0x2424e80110176) (w 0x21fc0ed401b803a 0x32400781b90292 0x4c387875b0036 0x163405d818d01ce)) (q (w 0x21c21b801109ea 0x2600e80090b56 0xa5c072817f1145 0x4613088690912) (w 0xf72009c41d0bed 0x230a00dc3a307d2 0xeac528401d82b2 0x20e29f894c80a3)))) (q (q (q (w 0x2f8a042c8530765 0x10bc2464087833a 0x118c098409788b2 0x134c02781c08177) (w 0x243b640e389aa 0x123a073c00501cb 0x1dba079c4310276 0x39e07380f31072)) (q (w 0x1dba079c36f0ad9 0x3fe2aa877d000a 0x2f24089c3670665 0x10c40b686310926) (w 0xcca098c3ed0872 0x10c421c813108b6 0x4c422f848e8263 0x4c631883ed02da))) (q (q (w 0x2612073c45501cd 0xc6458241378b26 0x5bc04841398a92 0xe1402785388277) (w 0x194c21a83c0809f 0x22ba0acc5af0666 0x17ea0bec1951262 0x40c052417f8a02)) (q (w 0x1d2a0cec3ab04ea 0x1dfa0cfc74d000a 0x6b20d5c0050012 0x1fb422741ad8a2a) (w 0xf0c20685fa837b 0x12f20e4c2f70952 0x188449141cd8a42 0x14cc0de41e38bc6))))) (q (q (q (q (w 0x1fc1b8814283cb 0x22641d9407f87be 0x133451e84ca8287 0x7be22e891c83cf) (w 0x50a0f9c347091d 0x123a0fdc42b016e 0x220c1734201885e 0x3dc419420b8bae)) (q (w 0x13a403d422787da 0x8ae1f483c080f7 0x8be20680b5111d 0x8c623181610019) (w 0xb0211cc4551561 0x7ae15281eb05a2 0x3a067c0cf14d5 0x25a211fc06500be))) (q (q (w 0x108424242419162 0x20e18c80828497 0x3a015c02f0055 0x44a017c101020e) (w 0x123c249842f086a 0x100c1b6865284ab 0x173c1d18a2b07c6 0x173c18c88e284c7)) (q (w 0xa5e21a842684cb 0x2ba2153c0a91411 0x3241e242b188aa 0x2b72159c5b3074e) (w 0x117c5c542bb8572 0xb563138a2e8587 0x2aba16ec0f107c5 0x177446f42e18606)))) (q (q (q (w 0x1a7c350868d0886 0xbb6080800e85d7 0x128a017c02f1455 0xbee247849508aa) (w 0x2902024c3710091 0xfa417d8901052e 0xbf6319816705f7 0x17ba180c31f14f5)) (q (w 0xabe15785a70812 0x16e124894900b5 0x27c1f084070b4d 0x2842d3409d813a) (w 0xf141e3840504c6 0x173c2d783a3013a 0x173c041409d893a 0x194c28b820c8107))) (q (q (w 0x2e005809c813f 0x2761c2804f0641 0x16a124c49913a9 0x195c1d9405b8c5e) (w 0x99c15142638762 0x11b42e58a0e8547 0x13cc04143058a86 0xc3618f8a988107)) (q (w 0x174c13a8103053d 0xc46066894e8207 0xcca189c3031415 0x1884516431d886a) (w 0x2c3c11288588643 0x16ac31082258bc6 0xc6e083831a865f 0x17142958c031359)))))) (q (q (q (q (q (w 0xa940ff821a8663 0xa962d88a6c8437 0x65419983070399 0xaf414541cd8b62) (w 0x222215ec5b10326 0x16c42f088970326 0xcee004876e8673 0xcf638880050e25)) (q (w 0xcfe2d8819317b1 0x215a1a0c8bd0ed9 0x8542ab836507f2 0x16d417386610c2e) (w 0x1f5c2eb85f50686 0xd161398830842b 0x171c01b80351159 0x59c3188328806b))) (q (q (w 0xca62bf884e806f 0x17d40c0834310a9 0xfe42eb85b50fae 0x246c1b285d70bee) (w 0x16bc54141819012 0x7be2e581ee8687 0x17d21a9c2b1071d 0x207a0fbc2e703ee)) (q (w 0x117c5fd43578b66 0x2fe2d880be86b7 0x8e20bec0d102f9 0xeac16e42398752) (w 0xb26164833885bb 0x23e2026c5c70099 0x2a9c52743398b7a 0x9ee274827a86c7)))) (q (q (q (w 0x42105c5b50415 0x170403c40118b8e 0xd961cc8a8080f3 0x15ac26a821901c5) (w 0x189c2f482f281c7 0x98e252826285e7 0x166c43e821909a9 0x128c43d42198b92)) (q (w 0x189c26f853d05e6 0xc2c01181e086d7 0x7440c48571071a 0x2cec308824f0a32) (w 0x1fd431384df06d6 0x1de20c4c003075a 0xe640c287391296 0x161c5b080b9000a))) (q (q (w 0x1de20c2c0030312 0x61417b800506ca 0x6260028778830b 0x2c0c3f1842b04c5) (w 0x6143bd8c1f0bae 0xe6400280030ef2 0xfe42fb41858b72 0x6143af41d18bb2)) (q (w 0x53c37b42638eba 0xd9607d800e829f 0x2ac21b5c0cb0505 0x38a1b6c5cb08ba) (w 0x173c0ca818d0c82 0x13cc106821d093a 0x7cc47f40e38b62 0x11416141f388be))))) (q (q (q (q (w 0xfb40b0890b0252 0x1e0a106c0f7044e 0x1d4a161c0050012 0xff40de43718ba6) (w 0xb0e161878e837b 0xd861af83610801 0x8021b9c1350fad 0x68c198420188b2)) (q (w 0x169447b433189d2 0xcc01a43118622 0x19245c6827e8067 0x10bc3f540358c7e) (w 0xc3c514427f874a 0xb921bfc66306fb 0xb9613680cb018a 0x2dc21c0c58f1641))) (q (q (w 0xe161f6812908be 0x1f4a1c4c26d1091 0xe2e1f680f10756 0x5e60888179022d) (w 0x110419589830495 0x25da125cbeb088a 0x16fc60f432b8d16 0xdce1b98114872b)) (q (w 0xd52151c5df0545 0x13ac1bf420f841e 0x10c0e243558346 0xdfe0708292838b) (w 0xd2c1c983690019 0x1cc02f80910116 0x16c4768252801b 0x1ce12c82b90b5a)))) (q (q (q (w 0x1ce2045c46111f9 0x225c39c409194ba 0xd2e1af84ca84a7 0x26b21b4c42f0bf1) (w 0x1de2194c1a30652 0x64c14143978012 0xb3e16782c5112e 0xa92195c0190655)) (q (w 0x20f2152c49d09e6 0xaa40f8439f8c5a 0xe9607d830c8553 0xc421d8c5eb0e71) (w 0x4662d9811b0232 0x23e2238c1f011d 0x1ce15c807305e9 0x2cd208dc2510885))) (q (q (w 0xd841ea425182e2 0x906206824085eb 0x2eda17cc0a905f1 0xe6c00a833701ba) (w 0x4442428117073a 0x2dc31d8803114a 0xa0a00ac14b083e 0xae44f087f112fa)) (q (w 0xf9421288b0816f 0xae65c8877c81bb 0xc463ca81850f11 0x1dc209dc25b0275) (w 0x1f5c3bd425b94e2 0xd86538877a866f 0x1a1a1cdc9f90e71 0x7e4140439d8b5e))))))) (q (q (q (q (q (w 0x6460c8836a8503 0xcca1d9c1ab0f15 0x4b413e4307860e 0x4241a9848c825b) (w 0x904332435388be 0x5e60bc824a8483 0x219201cc0390e71 0x324145424b8a06)) (q (w 0x84c00843b584e2 0xee62e08c0a8427 0x28aa1b2c3651455 0x27921b2c36501e2) (w 0x30c46d43bf81ee 0x22540e4824a8187 0x11b442c41c98a06 0x6ec10b424b8a92))) (q (q (w 0xf0e0b381f2842f 0x9f21e3c19b160d 0x98417487d7026a 0x1d540a986f2826b) (w 0xf0632983c082a7 0x11b4306836f10b1 0x142c35643c98b96 0x2f458c863f16fa)) (q (w 0x17ec2be85d9015a 0x98458b85f70f8e 0x17dc1ac88c48797 0x2a6a1acc5bb0796) (w 0xe341cf43cf81ee 0xf462a28ace873f 0x1ce20aec15d0b29 0x1044240427184e2)))) (q (q (q (w 0xf562c5895487a7 0x1e0204fc5af013d 0x262439c43db93ae 0x61e0c3873887bb) (w 0x1ce213bc27904ed 0xa2439c4285850a 0xa1e14387388513 0x1ce215bc2b70e71)) (q (w 0xa0c39c428b8516 0x35613c80d48507 0x1ce2062c0c50e71 0x32c39c40c98192) (w 0x34606887388197 0x1ce21f1c5ad0e71 0x16c439c43e58b66 0x62e0c5873887e7))) (q (q (w 0x1ce2136c26d0e71 0xad439c426f84de 0x6360c68738856b 0x1ce20c9c1930e71) (w 0x9e40cb4195832a 0xfd64448738832f 0x28a1fcc86d0e71 0x247c39c40a384f2)) (q (w 0xff6496873887f7 0x1ce2156c2ad0e71 0x227439c43ff8d22 0x101642f87388803) (w 0x1ce2203c93b0e71 0x218c39c4409925e 0xcd619a87388823 0x1ce2209c9110e71))))) (q (w 0x2b3439c4415942e 0x106e4e48738882f 0x1ce220ec8f30e71 0x2bdc39c442195fa) (w 0x109e41387388847 0x1ce2217c90d0e71 0x43196b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,16979255381),(3,68727060865116),(4,16980287575),(5,69823915677937673894011027),(6,72543814110944277977768071),(8,30831335034319340992577576),(9,68727664812117),(10,53332018651161),(13,9076811516241478590662),(14,53330676359185),(20,68916446482411162749247630),(21,990910679572848773),(22,73753035317191154599231637),(23,1040453574210543748),(25,47832446869511),(26,279803768539697356875224891396),(27,139103321989301),(28,8412152194057900466201),(31,959350843269759108),(36,15436669071),(38,391843407506776071),(39,1148550411634647175),(40,609136020865042665324292497545),(45,1139543212245393585),(46,9445746397716005126289),(55,66800826099900788803485832),(56,46734747664449),(57,9445872508949119803552),(58,8892267504412428337297),(60,21103786592985056144139077716493352964),(61,4685981958111276490793),(63,549710667369788644338594611334),(64,117110136283270),(65,1085494519158989007),(66,50583239565332),(67,17531453724441157293981700),(68,76472970819351584565772492),(69,77380661380305078804144288),(70,7674566190327542120583),(71,2576175540340658740231270814072908),(72,1148550409083945012),(73,2398315442904628363270),(75,8302021240249244057760),(76,1013428675696337044),(77,9002875898616465440916),(78,9408924972111030304974),(79,72846304058987637320040653),(81,100067571884085),(85,4685909891718528278569),(87,132506252222516),(88,10201079841),(91,631425893596726662731962687636),(92,16108011625),(93,8302025743848468381841),(95,8707894651364685815941),(97,9445881489759289999505),(98,84122639949876),(100,117107988783156),(101,84122639835188),(103,959370086871089305),(104,117107988668468),(105,9335151512110216159401),(106,954845044417790005),(108,9408979023553701355727),(109,1245249),(110,68725986730009),(111,391835709717291015),(113,4888650045273899197649841059971253),(114,16979255380),(115,9445872500154771898583),(117,6510092313),(121,77380144848943670346965168),(124,100615582834820),(127,16980295892),(129,118209782268051),(130,9076770979996407218326),(137,119860794851527),(140,7859128211055597133957),(141,314466089934835922396606816260),(150,68726724927508),(151,67103426606785558249357454),(152,1139534415212847257),(154,572025876515315765),(155,1130522268155822230),(156,9408884439714182652111),(157,72846082603469412171366536),(161,68725651447828),(167,9664471073),(169,8855256889681965924377),(171,53330676416537),(172,69219305189674169868632270),(173,98966247743509),(174,7969682573058819367045),(185,29140413947945),(186,139101174472756),(187,314454301432251563378183651334),(188,309519165554809368008336810004),(190,1044961021927006341),(191,15905824860),(192,572025879669817409),(193,633901773121827541580049457358),(194,15100207189),(195,95119098552372),(196,8322211925),(197,92919806599220),(198,125905424130100),(200,846776247359053957),(201,125905692565556),(202,125905155432500),(203,774711505958502453),(206,968374535534575763),(207,1139528367697477686),(208,9408663684156731105303),(210,1499200),(212,468430991934283783),(213,139103254085719),(214,1139543212379906212),(215,62126769381401),(221,139103053717710),(222,29017724939481407440912404),(223,1459226209363206148),(226,1035927981531652233),(228,65289853238766847614845029),(229,74357830281905344559308966),(230,76473007717344430653874309),(231,572024230804725807),(232,8389386331),(233,10201243669),(241,1148557009375502524),(242,314470321470442572765213671500),(243,807172572984498698003656917070),(244,216057927548972),(245,140204645523631),(247,1148541614467752086),(249,9445746394417134674080),(250,508963937866588197),(251,68727664549933),(253,8389304345),(254,33854018585804027250196524),(256,9445746396066469290144),(257,7969952794534355320966),(258,9372085527155850346583),(259,1245237),(261,69827377897537),(262,123709488218265),(263,15905955972),(264,77380144848956864553672879),(265,252570296601144041411396829223),(266,69827377807425),(267,9408979022452310524097),(268,77078282337941882249027756),(269,1548465),(270,9003096605238333579428),(272,972878135564640392),(273,9335065917328211574932),(274,77380661434359821083853020),(275,123709488152729),(277,73752777022235678772707524),(279,121504423911449),(280,123708950913159),(281,135802303979668),(284,9076811514592278274183),(287,84122438606985),(288,65289853135172510507507753),(291,106115355779217),(292,563012082741321796),(293,77380661434359820211380431),(296,90719708962869),(297,106115557081140),(298,77379554490087315307290784),(301,15033426045),(302,29140078370836),(305,1013427578131185728),(306,8523409190731657134287),(309,1032289),(310,12282388532),(311,12550823988),(312,12013690932),(315,837769598262722613),(317,38387748713329258184122390),(319,1013430326977274009),(320,59926940852244),(321,103365100077108),(322,1098981675118133300),(323,1098981675118002228),(324,1098976176620339252),(325,9002857882567748780084),(326,76473782561664169179316385),(328,30225543805813582335197190),(329,3691298838),(331,77380144799408472895103136),(333,9002984002601855197205),(336,105561572507702),(337,69822948237338),(338,1085494519158710445),(339,3099395315889713881094),(340,138001394286764),(341,14631002258),(342,968391031027605556),(343,628949711360505988119847649435),(344,9076811514592278274198),(345,990910679572979859),(346,139100906020916),(347,106115557072948),(348,963886876879142965),(349,8855504620655411175605),(350,9335083925129450070164),(351,572022029969711126),(353,139103657705574),(354,1581228),(356,125907034890421),(359,125907034874004),(362,77077913376038260135559344),(363,17114259628),(366,9076770979995400216723),(367,17593863946245),(368,8449622214436684669076),(370,9076694401208408023189),(373,98834371735454046510235724),(374,118207634522244),(377,1148550411634614491),(378,4686035996358533046294),(380,240189082819655376915776192516),(381,9445818456958974992544),(382,1085491219684565185),(383,1459212464192790532),(384,8523368657785120546951),(386,1148557009375387855),(387,1031444175261311109),(390,8523368657784918950023),(392,1144038014773264510),(393,1031446924644491461),(397,9076798001593970188423),(398,1013431426824708302),(400,1148557009375371469),(401,68725986951193),(402,463924093772226582),(403,1080943082923106385),(404,572017632728244265),(405,3320792278522472734741),(407,77078356160951921304895701),(408,572019281995685929),(410,1148557009375207476),(411,17046675548),(412,572019282063188038),(413,16980295893),(414,1139528367697231896),(415,9335083949869669720237),(416,14227513394),(417,75566940564456010818404530),(418,100617327878309),(420,1153045212618424485),(421,35667370430758769427996751),(424,77380661434362020106969276),(425,609134509523300706302943297681),(426,67103352950395507508174889),(427,117110606307475),(428,309513422972698779774437728296),(429,123709488275639),(430,508966138500735024),(432,17046675553),(433,4990042280206309504203040901742740),(434,8523395679932774555780),(436,8892344074954493010124),(437,846776246755074181),(438,9408852906269715611783),(440,1112515566226948150),(441,4686035958421019336712),(445,33853944789819433645621292),(446,8191327264448818110502),(447,47832447107097),(448,116010624778388),(450,8302003195060381991047),(452,968374537346662550),(453,1148541614467260563),(455,123709689569425),(458,572025877991931983),(459,14295203927),(461,77380587633869974691758132),(462,8449599695888791928980),(463,9335137992517187469517),(466,8523368657784918974599),(471,1035927981732978822),(472,1148555906574876724),(473,139103255052384),(474,9002970478057132163219),(475,4362412049),(476,571992890495377449),(479,972895730905170073),(480,604183958291987807583545737422),(481,9445746394417134674113),(483,9408924972660920205351),(484,77380661434343326463181007),(485,37782326455722776493203496),(487,972895729965277332),(488,9445881516151260446895),(489,563003286044237856),(490,1130533264211607716),(493,8412670130559935979604),(494,7969952809927987896372),(495,999917878962077846),(497,16980549684),(498,16443416628),(505,16443547700),(506,1098981675453677620),(507,999917329071923353),(508,9076897063189559279668),(509,103363288014900),(510,7969952822025031721012),(511,1153060604707446836),(512,1098976177224319028),(514,139100905914420),(515,1107986125392363572),(516,124807187562548),(519,1139534415213011077),(520,1026939476591665204),(521,140750441553972),(522,140750440792080),(523,968358592548855860),(525,8117540287063797047348),(526,9335065929424986906676),(528,84122639843380),(529,1031424930988851252),(531,990910129816936500),(532,12953510014),(535,959372834844647476),(536,7969961801733610037300),(548,47832447107091),(553,4649007398023202455628),(564,1108005919353659542),(565,968391028141875336),(569,17047142519),(575,524342),(580,5838921747),(589,1085491219885859022),(600,69826908110907),(604,1062977070777794724),(607,140204712960193),(609,47833453879321),(610,69825297309718),(611,436871705521192977),(615,16980123837),(616,69825297047590),(619,127008694263961),(620,391843405828792327),(621,1157564208629399648),(624,572019281996062790),(626,69826370789398),(655,633898146676441616215547707565),(664,69826572435503),(667,9335137996365948010660),(668,1148550411634647206),(669,38085258954455229361668140),(679,633902378470248625024578281678),(680,1139532216055480524),(692,1139536062601142440),(695,9335083949870810767524),(699,572019281391935567),(700,8523595827),(712,69827377766487),(737,1572889),(758,74357940935341591244529842),(772,46732935602201),(776,15436906601),(781,8523726942),(782,1080989269927731296),(798,216055242866692),(799,218254266122244),(803,1499161),(806,3959857172),(808,8560329651539981819929),(809,1031444175731146949),(812,609136323133165828766977212503),(813,1823986987552522244),(814,3252503),(815,292179843205838500688216244228),(817,4685941425713019543593),(820,436896996301938708),(822,3252517),(824,9445872508951536099516),(832,217707194990636),(833,222105241501740),(835,9003002018100078477460),(842,1008889885857603637),(843,3252549),(845,10200997941),(848,3252551),(854,217709342736460),(857,468400752277233669),(859,972895727079120967),(860,3318097),(868,69218973125751846554730621),(871,15301681193),(876,22542136057861),(877,1955562061588078952454),(882,77380144857964065217847501),(988,17114341548),(990,35667149065308140458000406),(992,391843406298685460),(995,3691421716),(998,64874877460502),(1002,140202162692249),(1003,8523849820),(1005,10268893316),(1008,1013428673683046536),(1009,8389353557),(1010,972883632652992648),(1018,2089132),(1019,119307280056404),(1020,119307280056406),(1021,7969682573058013659200),(1023,1108009217821393049),(1028,8523849838),(1033,117108257234996),(1034,84122639433780),(1035,9445872508951536042172),(1047,19608222563471558257229542987000856580),(1051,7969961814377993674887),(1056,98530332310453589293457414),(1061,8389607521),(1063,69822679760934),(1068,9445881522749001547998),(1072,3691421732),(1076,64874877460518),(1077,69822679785510),(1081,69827377856604),(1084,8855464076159572877366),(1085,9445818464106941382829),(1091,563017029335531597),(1095,68725651185684),(1098,563009334029361220),(1101,68725651447876),(1103,79172421296209),(1105,30829305680793252013326340),(1107,68725987065881),(1111,8560320698775009263749),(1113,75566940623001156706558099),(1115,62870046267194771252543621),(1125,68010194893611054185111712),(1126,9002984003701568995476),(1128,1318977),(1129,8389607509),(1132,117108257235078),(1138,79167588868105),(1140,2761029),(1141,8523849813),(1146,972869339471618183),(1149,1153054008711544992),(1151,9445746394417134698656),(1155,4612194982366663966756),(1157,972865490711134341),(1159,2089024),(1163,14832099453),(1165,8523849822),(1168,15435898921),(1170,69826572509278),(1171,1035944471051608166),(1172,9076843046387410083975),(1177,69827176570983),(1182,9335183005420965167254),(1187,1139534415213011092),(1193,16106987561),(1199,1080989267109158966),(1200,15301746793),(1201,1135039062794535017),(1203,77380144799411771899838671),(1208,788217905451991176),(1209,508966138500735047),(1212,4612172464368527310884),(1221,1581182),(1225,1032256),(1227,62126769381408),(1229,53332018855953),(1231,1499308),(1236,73752887684684622807072900),(1238,69827176546359),(1241,1783487578738401321),(1242,12953042998),(1246,1581110),(1249,3837386691973973729321),(1250,35667149065325183895003177),(1259,69827377897573),(1260,8389492833),(1261,68727060865121),(1263,9445872508951535780027),(1267,8389361723),(1272,468429892825489444),(1277,3691421718),(1279,563007134804615245),(1280,68725987065888),(1282,633902378211985201893505482950),(1289,563003284902903825),(1290,9076798001593969074199),(1294,6752310062980900307046),(1297,35667149065323536439697440),(1305,292764215503224854),(1311,56628540227631),(1312,1013431426489106636),(1313,123709890928846),(1317,9445872513900143747292),(1318,7969961814378463568020),(1321,8892375604549394137252),(1322,8560320698775009042565),(1324,74357424381469331744276614),(1325,118757524643975),(1327,972865490711117959),(1336,8523849825),(1342,563003285842878496),(1343,391858252256043033),(1346,9003002018649834406021),(1352,9445881521099398504670),(1353,794689),(1355,5704704053),(1361,3691421721),(1363,9076770979996205965462),(1364,9002984002601856114836),(1365,9408879927867479834831),(1366,572025878663061559),(1368,9076798002144061571207),(1369,8191327264457945718919),(1370,999917878962151559),(1371,9076838537839242788999),(1375,532497),(1376,7583834129),(1377,532505),(1378,69827377897575),(1388,9999671349),(1389,77379554490087314971697305),(1390,1135039063399170237),(1391,9076798003793396162695),(1394,609136020754362200886062203014),(1414,68725986992196),(1417,67707742059733873673289876),(1419,563000534513369133),(1422,35735805804564),(1429,6235720156976914792583),(1430,9445746396616225054880),(1432,3691421734),(1438,55529028624425),(1439,9408979023553500029150),(1442,531472589483352083),(1445,391843405828882440),(1447,139103322218702),(1448,116560313360519),(1454,8301994206003068993669),(1456,16107995241),(1457,14362787959),(1460,508963937866604583),(1462,6510256181),(1463,999917878961823879),(1464,999917878961578119),(1470,30225101070441715888963590),(1472,999917878961954963),(1474,17047535735),(1476,67103352950413652806238343),(1480,8389304373),(1484,9076870068535266394247),(1485,81922005573714),(1487,9076766458802244731033),(1488,56628540252201),(1493,13745371881480),(1498,7969961814378463568008),(1503,4685941425714160394281),(1505,968361891083747464),(1508,999917878962077849),(1509,135802303979684),(1510,1004372543811280934),(1511,56628540153878),(1512,8523849836),(1515,722988418740655753939327975428),(1522,7583834153),(1532,62128917159968),(1535,6241656853),(1537,4538430527368699109414),(1541,531460493849042985),(1542,9335115478367811158180),(1543,7305658333200229924999),(1569,8389492795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d42040c0810e71 0x2f2c39c443384f2 0x10ee49e87388873 0x1ce20adc27902b5) (w 0x88c39c409b8136 0x8ce11987388447 0x1ce2220c5690e71 0x9e410240cf819e)) (q (w 0x34e0698738840b 0x1ce205fc0bf0e71 0xacc39c417d82fa 0xace15d873884f3) (w 0x1ce215dc3570e71 0xdc39c42c98592 0x7360e68738806f 0x1ce215ec2bd0e71))) (q (q (w 0x9fc39c433f867e 0x38e071873884ff 0x1ce21abc3890e71 0xdac39c43818702) (w 0xb96172873886d7 0x1ce2039c0730e71 0xed439c42cf859e 0x6460c887388713)) (q (w 0x1ce208cc1190e71 0x2dc39c42a5854a 0x30e0618738816f 0x11f21dac4250795) (w 0x10941da844506b2 0xe8c2d783c086b3 0x15cc60143b587d2 0x110e2388bc88797)))) (q (q (q (w 0x202448d841903c9 0x10b43eb41e58fae 0x68c1bf41e583ca 0x1066216887286ff) (w 0xa5614a85831385 0x242178c2f10c3d 0x119c30f444582d2 0xa22225c5cb0bd2)) (q (w 0xa52227c5890b32 0x23fa14ac1a30b8a 0x68c435445186ce 0x18bc26788fa88af) (w 0x11b612f828888cf 0x3a223bc3a71351 0x213c149803d04d2 0x19740d184eb052a))) (q (q (w 0x12e201ec68103fa 0x84420240e982fe 0x2a401a417f8bfe 0x846175831483fb) (w 0x17211bc23705cd 0x1b94199405d8722 0x13cc29e82f30c4e 0x306060808484d3)) (q (w 0x7a42bd869f03cd 0x79e2de84b10c2e 0xee434803b0f99 0x2cb20f4c57f162d) (w 0x59e318843702ce 0x59e0b383e90675 0x59c07fc13101fd 0x18243b642eb8e1e))))) (q (q (q (q (w 0xf0a0b3c2eb02ce 0x56c38842eb8c62 0x2d607f87c7016a 0x39c0c182eb0111) (w 0x243b783a307d2 0xdc0b38631016a 0x2260c58282806f 0x24ca05ac0a704f9)) (q (w 0x17da07fc52b0796 0x15f4038415b8536 0x143ca4071935a 0x2e443a540058f12) (w 0x1d2c0c2874c82cf 0xc1c52941838e9e 0xb2c3a6429b8666 0xfac1e742eb806e))) (q (q (w 0x5d421e43079026 0x2dc408284030466 0x297c093816d008a 0xd341f5881301f6) (w 0xf3a119c427055a 0xcd405b43158196 0x78439340b787c6 0x1dbc3fc831483c3)) (q (w 0xf8c0ba8286862b 0x3c3fc8430866b 0xc560af876f062a 0xe120c6c18d0e4d) (w 0xc5407d877102da 0x640df43158ede 0x1c0a18b0d0bf6 0x26cc18386970eda)))) (q (q (q (w 0x24421289e70eee 0x1dbc393836102be 0x50c3c04007862a 0x7e404386b302f6) (w 0x10942fb85fb0bb6 0x9c4183828907e6 0x660b88095018a 0xfec0bdc2b70589)) (q (w 0xf9c2388336837f 0x7e607b844f0702 0x7e408f8443066d 0x6fc0368045084a) (w 0x17c00c800e823f 0x7540b881bf023e 0xc543b7800703ae 0xc2a003c72700a6))) (q (q (w 0x12ec28b8023060e 0x24841f9849d043a 0x13c43bb84df0d9e 0x31413882888033) (w 0x6600c8726823f 0x9c41d582af082d 0x24a4036800f088a 0x24841f9849d0b9e)) (q (w 0x1ddc00c80210d9e 0x1dbc00384df09e2 0x1e4de85f10e4e 0x50a00cc2b70321) (w 0x204c212876d014e 0xbbc006406d862a 0x64644f83268287 0x1b40dfc15f1785)))))) (q (q (q (q (q (w 0x1bda003c76f000e 0x57c23381911336 0x1b618a80070ef2 0x50a039c62f00e5) (w 0x9c419a414382d2 0x6541b541d5818a 0x3c23a814283af 0x1cc0ea817503ae)) (q (w 0x1de4036841302d2 0x320a1c315000e 0x25c40f841d782d2 0xfec00c836b004e) (w 0x110412381d7001e 0x5d418a84750286 0x1b40b4807303aa 0x6fa013c0070ef2))) (q (q (w 0x8cc3b6406d87f6 0x3a013c76f004e 0x1dbc013842100da 0x1c3bc81d502ea) (w 0x9e0c88484800f 0xcda036c169028a 0x1ce18a842505a6 0x1cc3bc83e301a5)) (q (w 0x3ec5954073800e 0x7540ba8089001e 0x10bc20f876c8113 0x32036c06d01a7) (w 0x53c013400d84ae 0x224065800f001a 0x34c23a81d500da 0x1de40698336801b)))) (q (q (q (w 0x1c1698073001a 0x101a003c3150ede 0xfc452f400d81fa 0x1fda013c3cd001e) (w 0xeb41ee877b0b22 0x640038271004e 0x243bc82c502be 0x1c0af8027019e)) (q (w 0xaec0768b12804f 0x1c1e6815f004e 0x9c00c82c4804f 0x162c2cf82868033) (w 0xc441ed8784804f 0x88c3bc83cd030a 0x1b60af82d3000e 0x1b2039c3ef07b9))) (q (q (w 0x640af8073059e 0xb4c00c406d85a6 0x1db200cc06d015e 0x5ec00c406d830a) (w 0x62039c8150033 0x1c1cc81891736 0x660318726800f 0x1f1a003c00700e5)) (q (w 0x774393406382b6 0x2260c8848280e7 0x130c149830f078d 0x84c43440cf81c2) (w 0x1bec0c286f881a7 0x162404d8813029a 0x17c02182db053e 0xb8c10680f504da))))) (q (q (q (q (w 0x6143fc40438462 0x4a440a805f88ea 0x3d40a280430242 0xfbc02f876c8087) (w 0x1dc402184210132 0x1dc2021c0b102a2 0xe8c558800f081e 0x26e2f1835080bf)) (q (w 0x2c63a68009033d 0xf4a076c3d50c15 0x1c387412183a2 0x5361f283888287) (w 0x4ea0a7c46f1569 0xcb404f413b8722 0x56e2e4824a813f 0xea05dc1650175))) (q (q (w 0x1f8c0c4403b8b76 0x5a62e287bc82bf 0x73a0bdc5bd04f5 0x174c1a941918bae) (w 0x5fe300817e833f 0x162c20082a9004d 0x93439340278b3e 0x73e1278726837f)) (q (w 0x1c9a0c3c1870e4d 0x96439341d18486 0x75e27c872683ab 0x1c9a0eec4f50e4d) (w 0x91439341f989ee 0x1a603487268427 0x1c9a033c0670e4d 0x62c393406180c2)))) (q (q (q (w 0x6c60d887268317 0x1c9a0d9c1b30e4d 0x6dc39341b98372 0x63e0c78726836f) (w 0x1c9a0dac1b50e4d 0x76439341db83b6 0x77e0ef872683b3 0x70a0e0c1c70381)) (q (w 0x71c0cc41c3838e 0x65e0e381968333 0xf2047c5bf011d 0x63425d403d84ce) (w 0x8240cb41c787e6 0x77a0cbc4bb096a 0x94425d420983aa 0x70610f81c0843b))) (q (q (w 0x12f210fc1d7038d 0x142c20c42238b5e 0x90e2e98b9e8467 0x7c2122c3e50515) (w 0x12e20e7c1cf0426 0x8aa123c5170606 0xc0c2d7876f0746 0x31c092422b886a)) (q (w 0x9360338b5c8497 0x1962125c0ef0495 0x131406b829f0b46 0x3a127c5d1036e) (w 0x95e11082518032 0xf12034c0690251 0x90201fca85007e 0x68c0b4425989de))))))) (q (q (q (q (q (q (w 0x70e5b781c282d3 0x2aac1d281bb007d 0x72201fc5ab0746 0x22ba133c7c7014e) (w 0x63e0ee849d031e 0x63c3cb861d04cd 0x3c3ce80fd0e9e 0x2364235803f024e)) (q (w 0xc24466403f8f36 0xa1e00c87fa84f7 0x90c0ef8273039d 0x249435b83388487) (w 0xa4e18482ac84e7 0x68c1aa843f09a1 0x32c0c582828553 0x1040228104855b))) (q (q (w 0xade1f283f8820b 0x1044138818d0511 0x6ac3ce42cf87ca 0x7841d780728357) (w 0xa7c1a281de85df 0xc0e0c6842283bf 0x2961d382af0149 0x122451f80d30521)) (q (w 0x984605803b05ce 0xd7c1eb40d38b72 0x10c4cb429187b2 0x77e0ef8072855f) (w 0x2cc2079c36701e5 0xd1c1e843078336 0x146c04d8603080a 0x270a04dc3e30bc6)))) (q (q (q (w 0x4140ec430b861e 0x181c1cd81b10776 0x3442cf826f001e 0x53421c8283050a) (w 0x4160ea85ab02ea 0x72e0fc81b30395 0xc561f181750c09 0x56e2d5815b042d)) (q (w 0x26f210bc45b12cd 0xb2c3a54327806e 0x14da19ac75d006e 0x75c0c6817f0ce2) (w 0x11741b68ae482ff 0x21ec10c43378b96 0x30a10cc53d05aa 0x9c17840c382de))) (q (q (w 0xdbc040825505a2 0xfa400d833706da 0x9e22e85cb0746 0xf1412acaa91481) (w 0x6c403542d18102 0xbc61f78ada85ab 0xbc414b8369091d 0x95a178c3ef02da)) (q (w 0xfbc0b6824b049a 0x80423183328497 0xfbc12bc2f1052e 0x19c00742f182da) (w 0xd1613a83398032 0x31607780c507f1 0x42e0da810b06ad 0xd1e3a580030e99))))) (q (q (q (q (w 0x1d6a1a6cb6d0ed9 0xd4e3b883519526 0x8344858ab3001d 0x1fe41c5816101ee) (w 0x36c3b7845d08ea 0x1db41a981850eb6 0x89406c8b4e81b7 0xd7e5a7822481b3)) (q (w 0x172c22e862701b1 0x36e16980da81b3 0x4b21b0c06d0edd 0x1d721b4c64d06f6) (w 0xbdc074436b9526 0x782074c42b1136 0x86c0ec42138426 0x16ec3a9421b853a))) (q (q (w 0x52c5fc429d8b6e 0x86409c849a86f7 0x189c22e8a910b36 0x112c199413985e6) (w 0x26e18286210136 0x10140f8826f0509 0xe262e48a04870b 0xb41a782b30505)) (q (w 0x6341f984b70976 0xd7a159c49d03ba 0x303a1afc45d0c46 0xc7c0dc8061020e) (w 0xe240e7851e80c3 0x14f423282d90fea 0x6e631382f303f2 0xb20e7c0070eb5)))) (q (q (q (w 0x9bc2f642d98812 0x57607b815c85e7 0x2d2a0abc23b02ad 0xe0a11dc0570d66) (w 0xb343ad431f93fe 0x4e609c89208713 0x13e29c804f0381 0x10120b9c26102e5)) (q (w 0x26e0f1809b0a8a 0x27ea0e0c1430eb5 0xe8c2e583e101ae 0x1f5406d41e381b6) (w 0xe2c075870e8717 0x1c3a1c8c75b0ee2 0xe9e06d839b87ee 0xc841828551065d))) (q (q (w 0xe2c38743058b96 0xcbe312854e8643 0x1d5a013c62b004d 0x8bc05d43af9546) (w 0x35c3e6874702a6 0x2cfc1d7829d03de 0xcdc2e5801b06de 0xc841c883e90746)) (q (w 0xe4406d835b01b6 0x1bfc0b280288177 0x2b04080800f0612 0x1dd43ad87790492) (w 0xf941f488cd05ee 0x2cfc05d80810eee 0xcb4024836706de 0xfa419b836d0036)))))) (q (q (q (q (q (w 0xe8c2e5839103de 0x3743bc402981b6 0xcbc19080498ee2 0x28413b40bb8052) (w 0xb1c1b785a707ce 0x16ac3128859093e 0xe8c2e585e3097e 0xa406d80bb0092)) (q (w 0x78c4da40498642 0x36c307804907d2 0xb3401440498052 0xeec1e440498092) (w 0x18941978225016e 0xf941d185cb097e 0xde409084528143 0x229c2128bf9090a))) (q (q (w 0x1dc43bc814b016f 0x12401380a10eee 0x183c1e683210052 0x2a4c386402781b6) (w 0x3ac3ad40298e2a 0x2861c580290093 0x1f1c174810f13f5 0xa405087610e9e)) (q (w 0x18940ad40298716 0x1d5c43c89d88143 0xf8406b80a113f6 0xd940c785cb0746) (w 0xfc06d83eb004e 0xfac1d2836500ce 0xa401380db0746 0x194c10e839c807f)))) (q (q (q (w 0x2843bc40bb83ba 0x1c3c06e802701b6 0x1d3a014c03f0052 0xa601f80290d2a) (w 0xd0a01fc3eb06c9 0x2ec2f4840b0146 0x36c2d783a30b96 0x16ac1af40a1893a)) (q (w 0x99c38b40a38b96 0x1c7438d8a430142 0xe8c1f482650146 0x1d2406d8029004e) (w 0x2863a48aa30716 0x63c199800b001d 0x9940508b610456 0xf3401483e906da))) (q (q (w 0xa606d80270746 0x1d6c56180db0736 0x28e02981d88143 0xa601482cd0141) (w 0x1dc2050c0a70259 0xb4c1a940bb9526 0xdb413282d08203 0x4041f283a307d2)) (q (w 0x9e06d80270052 0x1dc2014c2d30721 0x4f417d410181d6 0x9c014862703de) (w 0x16bc13d402781b6 0xe2c34d87488053 0xe9c0ab875a821f 0x43c1668027021e))))) (q (q (q (q (w 0x1de2087c7710eee 0x43e06d810f060a 0x33401482590ee5 0xf8455880f1001e) (w 0xe8c2e5870f07d6 0x374087802701b6 0x1c3a06ec771021e 0xc143bb87d502ae)) (q (w 0x9c06d87790eb6 0xe425f877881e3 0x3c40138143079a 0x183c05b40f181ba) (w 0x1c1e6870f0eee 0xd44003870f0296 0xa5205bc0f101ba 0x24843ba8bcf142a))) (q (q (w 0xe41a887b9054a 0x2dc3a4838b0e1e 0x36c1d185cb079a 0xe2205bc0dd004e) (w 0x2de3b880b71526 0x9c26f813912a5 0x5a43ba40dd816e 0x2041e28a4304ca)) (q (w 0xe2c3878aa307ca 0xe8c1b680270e92 0xc3c0f780d707d2 0x36c05b85cb0036) (w 0x2dc06d835b01ba 0x204c554401b88e2 0x9e1f283a307d6 0x1e2205bc2410ec5)))) (q (q (q (w 0x107c3c440dd96da 0x90c081833881e3 0xd02081c1f9036e 0x6c3bd410f84c2) (w 0x4e60ee84b68243 0xe7c07382170665 0x5ac034413d8c5a 0x54e2e78ab680d3)) (q (w 0x55e22a845b0769 0x4f20adc42b0e21 0x4f61f4843702ae 0x2a9c23481bb0781) (w 0x31c19c41658746 0x3dc3f283cf018f 0x78e066802882d3 0x98405680bd0cbd))) (q (q (w 0x116c18e815683df 0x3c07d8aa6842f 0x23fc0f98112843b 0xfda089c161044e) (w 0x7140f041f3842e 0x16bc09c41c583b6 0xd140ef4139893a 0x17440fc81b7053e)) (q (w 0x80e143820283bf 0x58404c80c70441 0x3bc19c409987de 0x12dc0df852681df) (w 0x166c29b41bf83c2 0x21ec16b42179496 0x11dc00742218a86 0x8ae2e78370844b)))))))) (q (q (q (q (q (q (q (w 0x1e1a117c2eb0ebd 0x8bc3c94243866a 0x9260a9800e845f 0x18e1d185af00c5) (w 0x9663d6801b0f1d 0x9de3a6801b0eb1 0xcca04fc09f0665 0x6c3c9427b88aa)) (q (w 0x6c3af42878f66 0x6c3cf42958ed6 0x2c43ab429d8f16 0x4b6140812c8163) (w 0x13a099c1330545 0x27427983870442 0x8bc3c5404f8c4e 0x1e9c00d878c813b))) (q (q (w 0x77424e8c0c8443 0xa06090876e845f 0xa8e3c8801b0f61 0x1db2163c18901c9) (w 0xbae3b782d18312 0xc163ad83270ee1 0x2740c280090485 0x15ec1a542438766)) (q (w 0x79e4d681e70c36 0x1e22072c0e50edd 0x7a42fb431d81b6 0x1d6c17e876c83d3) (w 0x1dec0dc877685fb 0x4b41b441b98eea 0x11342bb8394825b 0x140c05081c88643)))) (q (q (q (w 0x86610c8a908143 0x77a073c0e70225 0x18cc178411381ea 0x4340f7827c85e3) (w 0xee01d8261040e 0x1d1a0f7c4d7040d 0x1dba193c7570262 0x2afc380432d83de)) (q (w 0x81c1f680fd00d2 0x1a401d875280d3 0x249a034c01b170a 0x5b431987ab05f6) (w 0x1ea403487650262 0x1dbc103832d04b2 0xa742da803a865f 0x81c3cc81030e9e))) (q (q (w 0x40e3b7832f0f36 0xcbe3b781ef00d1 0x1eaa19ac9d70ec5 0x1d94103813113ae) (w 0x40c197832d0f42 0x40e3b882810ede 0x8661c384610431 0x2ed4485805101a9)) (q (w 0x8ac07e824b149a 0x81c1f6816d0ea6 0x2a5c03187828457 0x4c43d585d70456) (w 0x40c19680690eca 0x18e103876f07da 0x1dbc03181ef04b1 0x2643ab40638ee2))))) (q (q (q (q (w 0x81c3b8821500d3 0x60a081c0630012 0xf3408187850226 0x18c1038771030a) (w 0x1cc48b802a8207 0x92c07c876900ce 0xfbc00481b703be 0xae0fc82070ee2)) (q (w 0x1dc401582f10e8d 0x92c3b3402b840e 0x81c3b8802b0eaa 0x77c07782088057) (w 0x60c13181f9036e 0xf34081802b0f0a 0x18c1038771030a 0x1e9406980108057))) (q (q (w 0x34e0318009042a 0x1d6c0b6863304ad 0x34c10380ef87de 0x34e3bb802b0ee2) (w 0x85407cc2050ef1 0x76a081c60f00c6 0x7543198349060e 0x1e140fc810304c6)) (q (w 0x6141e6802b01a6 0x21e2015c0630ee2 0x81c3b88bd10132 0x1dc400480690aa6) (w 0x124a034c20700c6 0x14c41bb843f02c2 0x1e94008886b16d2 0x18d4034821512c6)))) (q (q (q (w 0x242a9860f05c6 0x81c031877107de 0x9343ed82028023 0x1a419a876880d3) (w 0x1dc41f7800902c2 0xac008820700c6 0x183c4eb80f88023 0xac008878100c6)) (q (w 0x460318771030a 0x282015c7710372 0xf34058875112be 0x26418e40698aa6) (w 0x1dca050c207030a 0x61418e83ef04ce 0x1de410380630ee2 0xac050806912c2))) (q (q (w 0x4418e800907de 0x18c1038771030a 0x189c10c82688023 0x49406381288057) (w 0x5841034069840e 0x31e3ed80688143 0x1dc40c783ef0142 0x6143b68011040e)) (q (w 0x463ba80630ee2 0x42031c24d018d 0x42050c4c11526 0x1304004877906b2) (w 0x34e2768266818f 0xa041ac83970501 0xa8407cc4c10022 0x3e607c89bd0142)))))) (q (q (q (q (q (w 0x3e2081c3590ef1 0x44e260801114e2 0x31c089824f0ead 0x13040088009088e) (w 0x5a2063c0f90b6a 0x3dc55340f987d6 0xe9446c83c50376 0x16ac1f583a30b9e)) (q (w 0x28410387690ebe 0x1dba050c113018e 0x81c05080f9018e 0x13041a680108143) (w 0x36c3bd40a18142 0x3e60048102818f 0x34c0fa80ad16f9 0x123c1bb86270eee))) (q (q (w 0x1f1c1f78261091a 0x34e232820702c2 0x7a44f3865b0d05 0x28fc0d480d3081a) (w 0x21843e3801704c2 0x22c521848e802f 0x119400b80b90c4e 0x44050877b02c2)) (q (w 0x243bc820707de 0xa5c04583328023 0x189c1f781610402 0x3e40088770802f) (w 0x5b41f780628023 0x4414040638ee2 0x81c04c87488023 0x4600883510ee2)))) (q (q (q (w 0x42045c0990ee1 0x4d43ad40119316 0x243bc80110e92 0x34e1ac87488133) (w 0x1de4103809900c6 0xd4404540638012 0x96a045c20700c6 0x18c008808b0496)) (q (w 0x1dbc0048779040e 0x18e03687708023 0x1b600882eb01a6 0xdaa045c011018d) (w 0x22c2eb80110026 0x44168801100c6 0xae2009c06d0596 0xbaa009c0130022))) (q (q (w 0xea008c0130022 0xf34050801b170a 0xfda009c7490022 0xd341f58069027e) (w 0x44103801301fa 0x284028833880c7 0x81c00980fd0ba6 0x23445da40518022)) (q (w 0x1a600882070026 0x20dc19c83ab14b1 0x174c050876100d2 0x44103801301fa) (w 0x1a43fd406d80c6 0x4c07e806d00a2 0x1fe40318011040e 0x441e6820700c6))))) (q (q (q (q (w 0x18e031877080d3 0x81c0b680511769 0xfb403480130022 0x46103801100c6) (w 0x11cc3a483cd0075 0xfac1a640138036 0xfdc09f836280a3 0x2d42e980fd0746)) (q (w 0x81c1fb843f0af2 0x1a6538870480c7 0x1a2036c1410339 0x74036800f02ba) (w 0x11a41998aa90b56 0x44031830111b2 0x3f41d18aa707ee 0x1d6c00985d3040e))) (q (q (w 0x8a4173401d869a 0x743b840638022 0x16ac5008286803b 0x1e24078808480d3) (w 0xccc0348aa880db 0xe8c1fb8aa7087e 0x81c07e85d3079a 0x6c3cf815101ba)) (q (w 0x741e6829508d2 0x4c2e9820701fa 0x236401880928027 0x1b405382070022) (w 0x1e7c00980a702a2 0x6c1e6801d052a 0x4c02882068027 0x97403186da803b)))) (q (q (q (w 0x743fc40518022 0x4e1e682070026 0x1234199838d0c69 0xfb400d88cb091e) (w 0x7622f8207044e 0x1d5a031c3b70021 0x11401d88d902ce 0xfb41e687e1024a)) (q (w 0x4c0b080f7044e 0x1e1a034c5b5040e 0x7420687d70182 0x1a42e9835b0562) (w 0x4c0b080f707da 0x160c417401d840e 0x9f43a980950002 0x3c028864d04ba))) (q (q (w 0x242c02280a70076 0xfb426b87e1024a 0x89c187816101ee 0x442da8013040e) (w 0xaac03f4001879a 0x48c5c4823f0077 0x174c1588b8102c2 0x81c22f83ed01ee)) (q (w 0xee5c0803a808b 0x1bc028c077169d 0x7c01d819f071e 0xac4022843301aa) (w 0x42e9835b1702 0x58407b83ed003a 0x6009845f040e 0x81c13b8ad90249))))))) (q (q (q (q (q (q (w 0x2d3c4478286803b 0xe3c037840d00ee 0x35401d801f033e 0x11415880a70866) (w 0x742e9835b1702 0x3dc0b0845f0002 0x81c00983ed079a 0x1d740f980b68003)) (q (w 0xac400080111722 0x4c1f680fd0ba6 0x2e843b2401d840e 0x44000874709ae) (w 0x22da00fc013040e 0x940cf838f00a2 0x10cc3b4800f0076 0x11400e8b810562))) (q (q (w 0x117c00f85d306b6 0xfb400080f702c2 0x2482000c2070026 0x3ec00883a3061a) (w 0x135c4904013840e 0x4400082070176 0x2e8400840018eb6 0x1d6200ec7490eea)) (q (w 0x16ac3bc401f94e2 0x11a455383331552 0xe9446c85cf01ee 0x81c1f5801d0746) (w 0xee18c83be804b 0x16bc5388b3d0441 0x11a455383331552 0x441e6802501ee)))) (q (q (q (w 0xe8c1d288d90b9e 0x9610383eb003a 0x2aa42d78b3d0f2d 0x11a43ff8aa70666) (w 0xe9446c802501ee 0x4410383eb0746 0xd34012c01d0b9e 0x1461828778808b)) (q (w 0x1a6022800105c6 0x173c234803b0665 0x1dfa036c20701ee 0x1a45c8820709ae) (w 0x9600e8025008a 0xe9446c8aa900d9 0xd341f583a30b56 0x81c19387570e9e))) (q (q (w 0x9400e800105c6 0xb8413d803e808b 0x9943a888d903c6 0x441d18241074a) (w 0x81c1f68045003a 0x9400f401d804a 0x59a00fc0450036 0x11400f874f003a)) (q (w 0xb2c000401d804a 0x2c329401d803a 0x78c2d7800f032e 0x137c10383eb0026) (w 0x254c3678083093a 0x43c008801d1242 0x600082e308fe 0x1de2005c0ab0021))))) (q (q (q (q (w 0x7600080138676 0x7200fc2430ef1 0x302c008402594e2 0x8c3648762807f) (w 0x4ac3ed82410042 0xfc56c8161024a 0xfbc00e801116c6 0x81c00083510ee2)) (q (w 0x4ac03287da8043 0x5ac52d88d9024a 0x843a380630de6 0x81c1a8877107de) (w 0x8e000876e8043 0x2f44f380871661 0x5cc3e38425015a 0xbc43bb403f8022))) (q (q (w 0x11601f8771040e 0x218405680bd00f1 0x4412080110f8e 0x114103877107de) (w 0x844c58023007e 0x1df2010c749003a 0x41a38001152e 0x1de4002800b0042)) (q (w 0x843b8834701b6 0x8415c80058002 0x29c43c4400b8002 0x1dc4002800b0006) (w 0x8a002c02101b6 0x1de422b82c3040a 0xc4423a83470022 0x401080db000a)))) (q (q (q (w 0x1f5c09981768017 0x1343e38861015a 0x441a3802304c2 0x1400580db0622) (w 0x1dea002c0210002 0x1400e8a710712 0x4b2005c7711526 0x1f5c0c8842d17fe)) (q (w 0x1dea010c0230b72 0xb2c3ad8021002e 0x7400583ef0482 0x1ddc00282070022) (w 0x140d2801117ca 0x2e00080e4800b 0x8c00180050ed9 0x2e1d6800a800b))) (q (q (w 0x3ba00ec02504d5 0x2484027877b0772 0x1dc4008800512a6 0x1b3c1038001003a) (w 0x292010c011000a 0x24a452a800f04ea 0x1fdc00584df0246 0x254c02785af075a)) (q (w 0x3d449085d1093a 0x140b080210e92 0x400e87710022 0x1594100400b840e) (w 0x8c45cc8653012e 0x2c06688d9032e 0x248424e85d102c2 0x1dc426f85af12a6)))))) (q (q (q (q (q (w 0x1d241d6801d0fee 0x4400282070042 0x2e00880050d9e 0x175c443808f0ee1) (w 0x1dec1cc818502be 0x13ac175876f0eda 0x2c06d8011000a 0x10fc1aa40018002)) (q (w 0x198c18783be800b 0x6ec1f587490eea 0x24840008779084e 0x872005c01b0ef6) (w 0x204c0c682cf089e 0x414983a307d6 0xc6416e800e8023 0x4200ec5cf074a))) (q (q (w 0x109c0dd801d0016 0xfac1d182930ef2 0x3f415b400b8002 0x4409800b0ba6) (w 0x4179400b8026 0x72c10f865303e2 0x173c24e82a50106 0x3a00ec00107e6)) (q (w 0x2b740df82bb1252 0x4e40c781c7069e 0xfcc2e7849d03ba 0x412010c001031a) (w 0x35c13940238c5e 0x1c3a012c52b09ca 0x204181400b8016 0x8c3ad403f8216)))) (q (q (q (w 0x63409e877101d6 0x11600087790016 0x1dd2026c0b90049 0x17c2e780b9004a) (w 0x10dc1f480c902ae 0xa040808475128e 0x13e00087770012 0x45c0e881b10145)) (q (w 0x5941de833f03e2 0x3440a5800f020e 0x10e4141826f014e 0x5d40a68409050a) (w 0x114027875b060a 0x2c0c6877907e6 0x401f40458002 0x1de419d80450e92))) (q (q (w 0xc6c17683e6807f 0x6ec05f80f308de 0xc5440b85930b36 0x1d6c317805b02ea) (w 0x4f428a877101d6 0x1ea022c0010746 0x922027c17b0236 0x16e1d183090626)) (q (w 0x1f42a6837706e9 0x7c4242831908de 0x9bc343840d0376 0xe4a031c001048a) (w 0x54c0b1808d08de 0x3c10786f700a6 0x29c06884c7022e 0x16c111833f00c6))))) (q (q (q (q (w 0x13c3ba849d0ade 0x5340a5837b0db2 0x5d423a83a307e6 0x13e00080090502) (w 0x1d6c02781930589 0x402280eb0eee 0x1dd42e7805e809f 0xfa401280c902ae)) (q (w 0x1ddc3b88947086e 0x1144a9804f0242 0x401f87790016 0x9b415e899e8017) (w 0xc4c55840458002 0x34400783a3077a 0x53a027c0010192 0x34400781bb0776))) (q (q (w 0x10ea02dc0010192 0x16c076860b0326 0x11416d8405009e 0x174c1f985150212) (w 0x43bc800b0e92 0x13e00082ae808b 0x1ddc02782c90eb5 0xfc0058749008a)) (q (w 0x8a005c0130002 0x34401440138002 0x18b40eb82168047 0x277a014c001031a) (w 0x2b7a01fc001056a 0x47c199800f0806 0xfac2138293089e 0x2a008c8130022)))) (q (q (q (w 0xfcc008404594e2 0x1c62008c001031a 0x75c123801103ca 0x1dbc0c6800b003a) (w 0x9c008404f8002 0x82c38d40118002 0x443868045009e 0xb52013c00b0ede)) (q (w 0x76c0e281e102de 0x75431982fb02fa 0x440c6801d03ae 0x2b1438c404f8002) (w 0x1c54027871b0042 0x1dbc0088027008a 0x46147800b0be2 0x460088aad0015))) (q (q (w 0x640ec804b024d 0xb0418481ff001e 0xa2408f83fd04de 0x204c1f782830702) (w 0x63400585f107e6 0x1dc438780278002 0x405740118022 0x40a180108097)) (q (w 0x2c48b84268023 0x60202dc76f0002 0x245c246405f977e 0xccc1c3816108c6) (w 0xfbc40982e104fe 0x17a031c0010016 0x1dc4031895317ca 0x16c3ad800b008a))))))))) (q (q (q (q (q (q (q (w 0x50a008c70f0022 0x116404f405b8002 0x16c008405f88c6 0x1c01383528023) (w 0x1c1a840278002 0x2f943bb40638002 0x1c3bd875b002e 0x4403187710002)) (q (w 0x1d2008c70f004e 0xc8c035837702c6 0x76c0e281e10362 0x43400581d502fa) (w 0x40c681d7048e 0x1dbc3b8801d0092 0x2a00ec777051e 0x843ad4027958a))) (q (q (w 0x17c43b8877501d6 0x154c013876f0016 0xa2200ec281003a 0x42013c2710192) (w 0x16443b8401d803a 0x7600e826b0016 0x2d2c14c80a708d9 0x7840ed80530336)) (q (w 0x6341f981d703aa 0x12600080e10b76 0xd200ec01d0ee1 0x2cc08a80a909b2) (w 0x3840a5837b0cd2 0x1dbc027875a806b 0x7414787771586 0x4011404f8022)))) (q (q (q (w 0x1ddc02485c28047 0x1dd2024c011009e 0x1d6c010804f958a 0x17c43b782811586) (w 0x1942010c5530016 0x2c562877503ba 0x7ac12940658042 0x51c3e080a70506)) (q (w 0x1d6c31580c30dee 0x194034c0010ef6 0x7402480211586 0x634008800b0be2) (w 0x4013401d8002 0xa0419887748043 0x1265618010804f 0x11245a282911081))) (q (q (w 0x384350863f0742 0xbf4425877080cb 0x2c3bb85d7075a 0x2c027876f0502) (w 0x8e4007404f8502 0x8c521815904f2 0x1143b883e904ca 0x402783a30b9e)) (q (w 0x8e14080490ede 0x384022c3731695 0x17403b8a42809f 0x18cc02988e50276) (w 0x16443b8805f008a 0x3843bb875b0eea 0x1062022c37f0016 0x19435680538a12))))) (q (q (q (q (w 0xafc027805500ae 0x11419085bb01c2 0x8c024801d0016 0x1244c9400b8022) (w 0x18ac061400b8016 0x2c3a440118002 0x1d6c02182e88017 0x2c3878001000e)) (q (w 0x37c17c8178803b 0x52c453837b0db2 0x74323800a8047 0x3c03382ee8017) (w 0xffc0d88384803b 0x400c81e100e6 0x1cc0d98404808b 0x3c00e8067055a))) (q (q (w 0x116000811f008a 0xd52002c0051235 0x1db2024c1a3179a 0x40e7405d8016) (w 0x1ae00081c080bf 0x1012031c0630e1d 0x7420480190426 0x47c0eb81ad0a6e)) (q (w 0x66000818d07e6 0x1d24031801500b9 0xfcc16c8282803b 0x5fa031c0010016) (w 0x18b40148b4f070e 0x400e80190e2a 0xa600082848033 0xa2a036c0010511)))) (q (q (q (w 0x4141406f8002 0x1d600080ca80e7 0xf8a03bc00101a1 0x41f240798002) (w 0x1f600083f280f7 0x65203fc00104d9 0x41fa40858002 0x22e00083f8810f)) (q (w 0xec2046c0010809 0x401c408f8002 0x24e00084148073 0x106a048c0010121) (w 0x421840958002 0x26600082ba812f 0x2f5a04fc0010399 0x404040a18002))) (q (q (w 0x28e00080e28103 0xb92052c00106ad 0x408c40a78002 0x2b600082a48157) (w 0x204a057c0010839 0x40e340b38002 0x2de000818c816b 0x62a003c001000d)) (q (w 0x402140bd8002 0x2fe00081868087 0x312006c0010019 0x415940c18002) (w 0x6000809a8187 0x663bc80190eed 0x1dbc3b883ed0551 0x6400e805d0312)))))) (q (q (q (q (q (w 0x26e1f680e68033 0x1e7a00cc0190e1d 0x6243b780010136 0x1c7a000c01d09b6) (w 0x438a833d01b2 0x1de400e800b00fa 0x64151801900ba 0x3a2000c05d0312)) (q (w 0x17400081d7016e 0x3160ad87d68033 0x743b840c78e3e 0x15ec18582268193) (w 0x32e275842b0bee 0x14cc42781f70079 0x98c2eb83290a6a 0x68c06d81850622))) (q (q (w 0x32c0058007007b 0x17400080190192 0x26a000c7770e1e 0x26e3bc80198c5a) (w 0x2b4051854103e1 0x26c38c40a38016 0x18b43b7803f0146 0xfe3bc81890a2a)) (q (w 0x11a401780850535 0x13cc1f680f708be 0xfa041c5cf0106 0x17400080c90302) (w 0x2140418258810b 0x32402e81850002 0x2140418764810b 0x20e06480070002)))) (q (q (q (w 0x36c18888eb007d 0x32402e80830016 0xac06340838002 0xfc041871909e6) (w 0x324000805d0016 0x1142fe80628057 0x1f405b822f03ba 0xac404f8364807f)) (q (w 0xfb424e80f708be 0xfb401dc03b0b9e 0x1c6c06481850f22 0xac00087a900ba) (w 0x1140c08778808b 0x1c3b381850546 0x4064802b0e36 0xd82000cac300ba))) (q (q (w 0x116064802b8016 0x3243ad80370ef1 0x234c02e40018002 0xf3414080010bae) (w 0x63a480c90056 0xfb42a9804d0f05 0xfc00580010192 0xae3bc800b0e22)) (q (w 0xf3438787f90049 0x7400085530172 0x97c03740258eea 0x66c0d9884f011a) (w 0x1c34038852909aa 0x2d4016803f05ee 0x9424e85cf03ba 0xdc05b800b00fa))))) (q (q (q (q (w 0x9601580c90ef2 0x89c0b084510419 0x183c00383ed0c6a 0x42a985f10192) (w 0x79a012c0250e1e 0x14ac07f8237034e 0x142015c5c10002 0x154c05c802b003a)) (q (w 0x172015c3cd0002 0x1dd4012802b03f6 0xac06185c28057 0x42a9800b004a) (w 0x41e68026804b 0x1fe401d4027804a 0x3241e6801d0e1e 0x2013c779004e))) (q (q (w 0x9e0128027035e 0xae11a822d0d05 0x9e00e802700a1 0x960008be50049) (w 0x202448d852f0379 0xf3400e81d300a6 0x1db4012875b000e 0x11400080270016)) (q (w 0x1e7a003c2810003 0x7400380db030a 0x60058001063a 0x1d22003c07502b9) (w 0x1c1b240018002 0x2e02182e8800f 0x4165875b0002 0x1dc05e806c8003)))) (q (q (q (w 0x43b9401d80f6 0x4741d4812e804b 0xf7c1f3804703da 0x29c043800f0332) (w 0x304045808d00ea 0x1e42e9800d014a 0x2fc16240278002 0x2f403940138026)) (q (w 0x842016c081001e 0x16d424c84e11446 0x18421f8088806f 0xc401b877502a6) (w 0x43b9877716c2 0x2643bb837b005a 0x52c3bc84cf0026 0x1db41a9805b0746))) (q (q (w 0x16a009c77114e2 0x4c00083530072 0x16c1a940138ee2 0x26f40098015005b) (w 0x4e3b7877106a6 0x1de200ac0fd0115 0xe5c0094031858e 0xee0048768806f)) (q (w 0x4a01bca71006d 0x4c2c8803705a2 0xa4418b40138ee2 0xfe00c8012806f) (w 0x1f6a021c47503c9 0x116092812b00ce 0xbea023c4eb177d 0x136316876f11a2))))))) (q (q (q (q (q (q (w 0x1343c880af0e35 0x6040218012809b 0x10e009804d0ef2 0x25c094890b04a1) (w 0x1361f6816101ee 0x17638780538026 0xedc381845f000d 0xfb402480190f52)) (q (w 0x17438785b50026 0x3a003c76f0ef2 0x23403a828d11ea 0x29c01380a5026e) (w 0x3f400680150182 0xfb401f87550ba6 0x17438780790026 0x1e3bc876f000e))) (q (q (w 0x60200ac0530edd 0x70a002c007000a 0x246c0c0843f0982 0x174c07e800d053e) (w 0x1d2400983ed00fe 0x1c00983ed000a 0xf40c04005802a 0x5400382e30026)) (q (w 0x3602180050efa 0x34005c00b0305 0x10c0098475000a 0x1c02180c4800b) (w 0x2b0c387805f000a 0x1e23a8050800b 0x4c006c04b0eb5 0x163bb8005002b)))) (q (q (q (w 0x99404082550129 0x1ec22f8153005e 0x11200cc3e90746 0x9e0b083ef0166) (w 0x1c3c00981850eda 0x11d400f402f800a 0x2b0c00a401f879a 0xc40024015805e)) (q (w 0x4940558224805f 0x2cc0b0812b14be 0xf6000807b07de 0x1c3a01fc0470429) (w 0x1201ec013007a 0x11d401e800b007e 0x540178013079a 0x4a005cac3000a))) (q (q (w 0xbe0058005003e 0xbd201ec00b00d5 0x15c03286ad089a 0xafc027823300aa) (w 0x142df802501c2 0x2c017803d08fe 0x2f94002c777002a 0x1c3c009876f009a)) (q (w 0x1e00980071586 0x1601289d70009 0x160028031000e 0x9c38740078502) (w 0xc18e8a930ee2 0x1401284e3000e 0x23c45940039586 0x1dea005c081001e))))) (q (q (q (q (w 0x1ec0054013800a 0x86c043400b8b9a 0xa7c02082d7017e 0x1ec00e800b036a) (w 0x36a005c5cd00fe 0x2a4c3b8870f004e 0x7e406740158026 0x161401b8a7e804f)) (q (w 0x18f4451869f0532 0x28cc16f80a90066 0x3840a48b1d022a 0x1c00d8b630006) (w 0x563a480150026 0x127c3d6800b01b5 0x202017c001000a 0xa4036821b0082))) (q (q (w 0x36c16b807b017e 0xbc0db8a1d0026 0x5403f800305c6 0x10410d4003800a) (w 0x1ec0108029001e 0x19b4050400f80fe 0x1f0416f86ad0656 0x3840aa8a13064a)) (q (w 0xc3ad40158932 0x184400a87748043 0x1d2453e80270126 0x1de40a2805b0ee6) (w 0x2401086290122 0xc74009801b0ede 0x2600280010eee 0xec00089db0ec5)))) (q (q (q (w 0x2418e80030ebe 0xb4c00280130036 0x343b840098026 0x3600180090eee) (w 0x27200ac0090ee1 0xcc153401f803e 0x4444bc890713e2 0x1a40a38171022a)) (q (w 0x17c402d80e10dee 0x1c012850309da 0x1d2400280030022 0xc0108015003e) (w 0x4c00d800d0012 0x2628188948007 0xa7c16b80bf001d 0x1fc00e85cd036e))) (q (q (w 0x127c166800a801b 0x4c18e8003001a 0x36a001c0050002 0xe0098003075a) (w 0x1dda005c0050639 0x1c3c009802d002e 0x4c4878ac30016 0x3e2788002801b)) (q (w 0x2cc1f781c90ef1 0x4843b9870f01ca 0x1405d800d001e 0xa72005c00b0002) (w 0xc00080158072 0x6bc0064017800a 0x882005c00b0006 0x157200dc0050002)))))) (q (q (q (q (w 0xac29d86b9063e 0x140c007822d047a 0x1aa00ec003000a 0x37c0fe401f8016) (w 0x52c33486d906f6 0xf34058800d0356 0x86001801f002e 0x40028015003d)) (q (w 0x10a401d40158006 0xc740058021002a 0x8c3cb4021800a 0x400f8017001a) (w 0x1645d540018006 0x25cc26140278006 0x140c0078235003a 0xbfa00ec003001a))) (q (q (w 0x8ec4ff838311d2 0x2400e835d0ac6 0xdfc6218009804e 0x3c0008503006a) (w 0x5c0708021001a 0x1d3a000c003003e 0x8400680010046 0x6001801f002e)) (q (w 0xc0068023003d 0x1e7c1668760802f 0x4010800b002e 0x142000c005002a) (w 0x5600084750016 0x1eb40d1837d1389 0x1e541f4845f0032 0x418e800d001e)))) (q (q (w 0xb4c00180050036 0x2c14a82770b76 0x2c3ad4017800a 0x3841bf80088033) (w 0x310c00084750eb2 0x140c00b800f003e 0xc00a800d004a 0xe00c82d3000a)) (q (w 0x440d080270ded 0x2c00380190026 0xeb40018001003e 0x406d80128003) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h30 h36 h44 h58 h60 h64 h79 h92 h95 h100 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1105 85),(R u37 Z2296 37),Z3204⟩,⟨Z353,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u79 Z551 79),(R (R Z1735 u33 33) u36 36),Z2753,Z3911⟩,⟨(R Z904 u17 17),Z2031,(R u57 Z2926 57),Z4116⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1168 85),Z2343,Z3292⟩,⟨(R u65 Z446 65),(R u21 Z1467 21),Z2541,Z3645⟩,⟨(R Z612 u92 92),(R (R Z1813 u97 97) u100 100),Z2796,Z4017⟩,⟨Z944,(R u57 Z2080 57),(R u121 Z2942 121),Z4141⟩⟩,⟨⟨(R u65 Z116 65),Z1206,Z2383,Z3322⟩,⟨(R u14 Z478 14),(R Z1550 u78 78),Z2594,Z3756⟩,⟨(R u95 (R u79 Z766 79) 95),(R u37 Z1912 37),Z2839,Z4046⟩,⟨(R Z983 u81 81),Z2164,(R u57 Z3012 57),(R Z983 u81 81)⟩⟩,⟨⟨Z173,(R u57 Z1239 57),Z2416,Z3428⟩,⟨Z522,(R u95 (R u79 Z1599 79) 95),Z2648,Z3854⟩,⟨(R u79 Z810 79),(R u37 Z1970 37),(R (R Z2884 u64 64) u184 184),Z4070⟩,⟨(R Z1041 u92 92),Z2219,(R Z3129 u53 53),(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),(R u101 Z2322 101),Z3208⟩,⟨(R Z377 u136 136),(R Z1338 u92 92),Z2471,Z3546⟩,⟨(R u79 Z557 79),Z1758,Z2767,Z3923⟩,⟨Z922,Z2046,(R u121 Z2930 121),Z4123⟩⟩,⟨⟨(R u65 Z68 65),Z1187,(R u14 Z2347 14),Z3299⟩,⟨(R u14 Z460 14),(R u85 Z1482 85),Z2560,Z3661⟩,⟨(R Z616 u92 92),(R u37 Z1879 37),Z2806,Z4025⟩,⟨Z956,(R u121 Z2102 121),(R u121 Z2977 121),Z4150⟩⟩,⟨⟨(R u65 Z127 65),Z1217,Z2390,Z3327⟩,⟨Z495,(R u95 Z1584 95),Z2613,Z3773⟩,⟨(R u14 Z789 14),(R u101 Z1934 101),Z2849,(R (R Z4053 u36 36) u100 100)⟩,⟨Z990,Z2168,(R u121 Z3036 121),Z990⟩⟩,⟨⟨Z184,(R u57 Z1251 57),(R u79 Z2421 79),Z3488⟩,⟨(R Z534 u15 15),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2654,Z3871⟩,⟨Z820,(R u101 Z1986 101),Z2907,Z4077⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2250,(R u121 Z3143 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨Z35,Z1129,Z2332,Z3225⟩,⟨Z404,Z1355,Z2485,Z3613⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1782,(R Z2777 u53 53),Z3929⟩,⟨Z926,Z2057,(R u121 Z2934 121),Z4129⟩⟩,⟨⟨Z88,Z1193,Z2358,Z3306⟩,⟨Z469,Z1527,(R (R Z2567 u58 58) u178 178),Z3670⟩,⟨(R u14 Z672 14),(R u101 Z1895 101),Z2815,Z4032⟩,⟨Z968,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2981 121),Z4164⟩⟩,⟨⟨Z139,Z1222,(R Z2406 u15 15),Z3353⟩,⟨Z505,(R u95 Z1588 95),(R Z2619 u179 179),Z3813⟩,⟨(R u14 Z793 14),(R u101 Z1939 101),(R Z2856 u117 117),Z4057⟩,⟨(R (R Z1011 u28 28) u148 148),Z2188,(R u121 Z3040 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u121 Z1271 121),(R u79 Z2427 79),Z3496⟩,⟨Z542,(R u95 Z1642 95),(R u60 Z2665 60),Z3901⟩,⟨Z883,(R u101 Z1997 101),Z2911,(R (R Z4105 u36 36) u100 100)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2270 u100 100) u124 124),Z3158,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1156 85),(R u14 Z2339 14),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨(R u1 Z414 1),(R (R Z1365 u28 28) u155 155),(R u57 Z2490 57),Z3639⟩,⟨Z596,Z1808,Z2792,Z3933⟩,⟨(R Z932 u81 81),(R u57 Z2067 57),(R u121 Z2938 121),Z4134⟩⟩,⟨⟨(R u1 Z99 1),Z1199,Z2369,Z3317⟩,⟨Z474,Z1539,Z2590,Z3694⟩,⟨(R (R (R u14 Z695 14) u30 30) u142 142),(R u37 Z1907 37),(R Z2830 u53 53),(R (R Z4038 u36 36) u100 100)⟩,⟨Z972,Z2152,(R u60 (R u57 Z3002 57) 60),Z972⟩⟩,⟨⟨Z158,Z1226,(R u79 Z2412 79),Z3422⟩,⟨Z515,(R u95 (R u79 Z1595 79) 95),Z2644,Z3821⟩,⟨Z797,(R u37 Z1959 37),Z2869,Z4064⟩,⟨(R Z1036 u92 92),(R (R Z2194 u44 44) u171 171),(R u57 Z3111 57),(R Z1036 u92 92)⟩⟩,⟨⟨(R u79 Z343 79),Z1288,Z2439,Z3505⟩,⟨Z546,Z1729,Z2686,Z3907⟩,⟨Z898,Z2019,(R u57 Z2922 57),(R (R Z4112 u36 36) u100 100)⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1106 85),(R u101 Z2304 101),Z3205⟩,⟨Z371,(R Z1335 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨Z554,Z1755,Z2764,Z3914⟩,⟨(R Z906 u17 17),(R Z2033 u36 36),(R u57 Z2927 57),Z4117⟩⟩,⟨⟨(R u65 Z65 65),(R u95 (R u85 Z1169 85) 95),(R u14 Z2344 14),Z3293⟩,⟨(R u65 Z449 65),(R (R (R Z1470 u30 30) u31 31) u157 157),Z2547,Z3647⟩,⟨Z613,(R (R Z1814 u97 97) u100 100),Z2797,Z4018⟩,⟨Z945,(R u121 Z2093 121),(R u121 Z2943 121),Z4144⟩⟩,⟨⟨(R u65 Z117 65),Z1213,Z2385,Z3323⟩,⟨Z479,(R u95 Z1580 95),Z2600,Z3757⟩,⟨(R u79 Z772 79),(R u37 Z1913 37),Z2840,Z4048⟩,⟨(R Z985 u81 81),Z2165,(R u57 Z3013 57),(R Z985 u81 81)⟩⟩,⟨⟨Z175,(R u57 Z1242 57),(R u79 Z2417 79),Z3430⟩,⟨Z528,Z1606,(R u60 Z2649 60),Z3865⟩,⟨(R u79 Z811 79),(R u37 Z1971 37),(R (R Z2885 u64 64) u184 184),Z4071⟩,⟨(R u21 Z1044 21),Z2220,(R u121 Z3132 121),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1110 85),Z2325,Z3209⟩,⟨Z400,Z1339,Z2482,Z3557⟩,⟨Z558,(R (R Z1760 u97 97) u100 100),Z2770,Z3924⟩,⟨Z923,Z2047,(R u121 Z2931 121),Z4124⟩⟩,⟨⟨(R u65 Z69 65),Z1188,(R u14 Z2348 14),Z3300⟩,⟨Z463,(R u95 (R u85 Z1487 85) 95),(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨(R Z617 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2811,Z4026⟩,⟨(R Z957 u17 17),(R u121 Z2106 121),(R u121 Z2978 121),Z4152⟩⟩,⟨⟨(R u65 Z128 65),Z1218,Z2394,Z3328⟩,⟨Z499,(R u95 (R u79 Z1585 79) 95),(R Z2615 u179 179),Z3774⟩,⟨(R u14 Z790 14),(R u101 Z1935 101),Z2850,Z4054⟩,⟨Z992,Z2169,(R u121 Z3037 121),Z992⟩⟩,⟨⟨(R Z189 u100 100),(R Z1256 u17 17),(R u79 Z2424 79),Z3489⟩,⟨(R Z538 u15 15),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u60 Z2656 60),Z3872⟩,⟨Z821,(R u101 Z1987 101),Z2908,Z4078⟩,⟨(R u85 Z1060 85),Z2253,(R u121 Z3144 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),(R u14 Z2333 14),Z3228⟩,⟨Z405,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2486,Z3632⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1785,(R Z2778 u53 53),Z3930⟩,⟨Z927,(R Z2058 u100 100),(R u121 Z2935 121),Z4131⟩⟩,⟨⟨(R u1 Z90 1),Z1194,Z2361,Z3310⟩,⟨(R u14 Z470 14),Z1530,Z2586,Z3689⟩,⟨(R u14 Z678 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2823,Z4033⟩,⟨Z969,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2982 121),Z4167⟩⟩,⟨⟨Z141,Z1223,(R Z2408 u15 15),Z3359⟩,⟨(R Z507 u78 78),(R u95 (R u79 Z1589 79) 95),Z2641,Z3816⟩,⟨Z794,(R u101 Z1940 101),Z2859,Z4058⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2191 u44 44) u171 171),(R u121 Z3041 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u79 Z331 79),(R u121 Z1274 121),(R u79 Z2428 79),Z3498⟩,⟨(R u79 Z543 79),Z1646,Z2674,Z3902⟩,⟨Z894,(R u101 Z1998 101),(R u57 Z2919 57),(R (R Z4106 u36 36) u100 100)⟩,⟨Z1076,(R (R Z2273 u100 100) u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u95 (R u85 Z1157 85) 95),Z2340,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨(R u1 Z420 1),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3641⟩,⟨Z600,Z1809,Z2793,Z3936⟩,⟨Z936,(R u57 Z2070 57),(R u121 Z2939 121),Z4137⟩⟩,⟨⟨(R u1 Z102 1),Z1200,Z2372,Z3318⟩,⟨Z475,Z1541,Z2591,Z3696⟩,⟨(R u95 (R u79 Z753 79) 95),(R u37 Z1908 37),(R Z2832 u53 53),Z4041⟩,⟨Z980,Z2156,(R u60 (R u57 Z3003 57) 60),Z980⟩⟩,⟨⟨(R Z163 u36 36),Z1228,Z2413,Z3424⟩,⟨Z516,(R u95 (R u79 Z1596 79) 95),Z2645,Z3823⟩,⟨(R Z802 u15 15),(R u37 Z1960 37),Z2875,(R (R Z4067 u36 36) u100 100)⟩,⟨(R Z1037 u92 92),(R (R Z2195 u44 44) u171 171),(R u57 Z3112 57),(R Z1037 u92 92)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2450,Z3506⟩,⟨Z547,Z1730,(R (R Z2697 u100 100) u124 124),Z3908⟩,⟨Z899,Z2020,(R u57 Z2923 57),(R (R Z4113 u36 36) u100 100)⟩,⟨(R (R Z1102 u30 30) u150 150),(R u37 Z2284 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R Z1102 u30 30) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1107 85),(R u101 Z2310 101),Z3206⟩,⟨(R Z375 u136 136),(R Z1336 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u79 Z555 79),Z1756,Z2765,Z3916⟩,⟨(R Z908 u17 17),(R Z2034 u36 36),(R u57 Z2928 57),Z4120⟩⟩,⟨⟨(R u65 Z66 65),(R u95 (R u85 Z1170 85) 95),(R u14 Z2345 14),Z3294⟩,⟨Z455,(R u95 (R u85 Z1475 85) 95),Z2553,Z3649⟩,⟨(R Z614 u92 92),(R u37 Z1873 37),(R Z2802 u117 117),Z4019⟩,⟨Z946,(R u121 Z2096 121),(R u121 Z2944 121),Z4146⟩⟩,⟨⟨(R u65 Z118 65),Z1215,Z2387,Z3325⟩,⟨Z488,(R u95 (R u79 Z1582 79) 95),Z2606,Z3765⟩,⟨Z777,(R u101 Z1932 101),Z2841,Z4049⟩,⟨(R Z988 u81 81),Z2166,(R u57 Z3014 57),(R Z988 u81 81)⟩⟩,⟨⟨Z178,(R u57 Z1245 57),(R u79 Z2418 79),Z3446⟩,⟨Z532,(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),Z2651,Z3866⟩,⟨(R u79 Z812 79),(R u37 Z1972 37),Z2893,Z4072⟩,⟨(R u21 Z1046 21),Z2221,(R u121 Z3137 121),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1111 85),Z2329,Z3210⟩,⟨Z401,(R Z1340 u92 92),Z2483,Z3560⟩,⟨Z565,(R (R Z1761 u97 97) u100 100),Z2771,Z3925⟩,⟨Z924,Z2051,(R u121 Z2932 121),Z4125⟩⟩,⟨⟨(R u65 Z70 65),Z1189,(R u14 Z2349 14),Z3304⟩,⟨(R u14 Z465 14),(R u85 Z1490 85),(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1889 101),Z2812,Z4027⟩,⟨(R Z959 u17 17),Z2117,(R u121 Z2979 121),Z4153⟩⟩,⟨⟨(R u65 Z129 65),Z1219,Z2399,Z3351⟩,⟨Z500,(R u95 Z1586 95),(R Z2616 u179 179),Z3810⟩,⟨(R u14 Z791 14),(R u101 Z1936 101),Z2851,Z4055⟩,⟨Z995,Z2170,(R u121 Z3038 121),Z995⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1265 121),Z2425,Z3491⟩,⟨(R u79 Z539 79),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2658 60),Z3895⟩,⟨Z822,(R u101 Z1995 101),Z2909,(R (R Z4103 u36 36) u100 100)⟩,⟨(R u85 Z1062 85),Z2256,(R u121 Z3150 121),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1133 21),Z2335,(R (R Z3232 u64 64) u191 191)⟩,⟨Z406,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2487,Z3633⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1787 u33 33) u36 36),Z2790,Z3931⟩,⟨Z929,(R Z2060 u100 100),(R u121 Z2936 121),Z4132⟩⟩,⟨⟨(R u1 Z91 1),Z1195,Z2366,(R Z3312 u124 124)⟩,⟨(R u14 Z471 14),Z1533,Z2588,Z3690⟩,⟨(R u14 Z684 14),Z1905,Z2824,Z4034⟩,⟨Z970,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60),Z970⟩⟩,⟨⟨Z149,Z1224,Z2409,Z3384⟩,⟨(R Z510 u78 78),(R u95 (R u79 Z1591 79) 95),Z2642,Z3817⟩,⟨Z795,(R u101 Z1941 101),Z2862,Z4061⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2192 u44 44) u171 171),Z3105,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u79 Z334 79),(R u121 Z1277 121),Z2435,Z3500⟩,⟨(R u79 Z544 79),(R Z1658 u92 92),Z2677,Z3903⟩,⟨Z896,Z2009,(R u57 Z2920 57),(R (R Z4107 u36 36) u100 100)⟩,⟨(R u21 Z1077 21),(R (R Z2274 u100 100) u124 124),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1159 85),Z2341,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨(R u65 Z434 65),(R u95 Z1384 95),(R u121 Z2516 121),Z3642⟩,⟨Z604,Z1810,Z2794,Z3938⟩,⟨Z941,(R u57 Z2074 57),(R u121 Z2940 121),Z4139⟩⟩,⟨⟨(R u1 Z103 1),Z1201,(R Z2379 u78 78),Z3319⟩,⟨(R u14 Z476 14),Z1544,Z2592,Z3752⟩,⟨(R u95 (R u79 Z756 79) 95),(R u37 Z1910 37),Z2837,Z4042⟩,⟨Z981,Z2158,(R u57 Z3010 57),Z981⟩⟩,⟨⟨(R Z164 u36 36),Z1231,Z2414,Z3425⟩,⟨Z520,(R u95 Z1597 95),Z2646,Z3824⟩,⟨(R u79 Z808 79),(R u37 Z1961 37),(R (R Z2880 u64 64) u184 184),Z4068⟩,⟨(R Z1039 u92 92),Z2217,(R u57 Z3117 57),(R Z1039 u92 92)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3517⟩,⟨Z548,Z1732,(R (R Z2698 u100 100) u124 124),Z3909⟩,⟨Z901,Z2025,(R u57 Z2924 57),Z4114⟩,⟨(R u85 Z1103 85),(R u37 Z2287 37),Z3199,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1108 85),(R u101 Z2316 101),Z3207⟩,⟨(R Z376 u136 136),(R Z1337 u92 92),Z2465,Z3545⟩,⟨(R u79 Z556 79),Z1757,Z2766,Z3917⟩,⟨Z920,Z2045,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4122⟩⟩,⟨⟨(R u65 Z67 65),Z1182,Z2346,Z3298⟩,⟨Z459,(R u85 Z1481 85),Z2557,Z3651⟩,⟨(R Z615 u92 92),(R u37 Z1875 37),(R Z2803 u117 117),(R (R Z4022 u36 36) u100 100)⟩,⟨Z954,(R u121 Z2100 121),(R u121 Z2945 121),Z4147⟩⟩,⟨⟨(R u65 Z126 65),Z1216,Z2388,Z3326⟩,⟨Z489,(R u95 Z1583 95),Z2610,Z3767⟩,⟨(R u14 Z788 14),(R u101 Z1933 101),Z2842,Z4050⟩,⟨Z989,Z2167,(R u57 Z3015 57),Z989⟩⟩,⟨⟨Z181,(R u57 Z1248 57),Z2420,Z3470⟩,⟨(R Z533 u15 15),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R u60 Z2652 60),Z3868⟩,⟨(R u79 Z813 79),(R u101 Z1985 101),Z2906,Z4075⟩,⟨(R u21 Z1050 21),Z2222,(R u121 Z3138 121),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1112 85),Z2330,Z3211⟩,⟨Z403,Z1341,Z2484,Z3561⟩,⟨Z566,Z1765,(R Z2776 u53 53),(R (R Z3928 u36 36) u100 100)⟩,⟨Z925,Z2052,(R u121 Z2933 121),Z4126⟩⟩,⟨⟨(R u65 Z71 65),Z1190,Z2356,Z3305⟩,⟨(R u14 Z466 14),(R u85 Z1493 85),(R (R Z2565 u58 58) u178 178),Z3668⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1891 101),Z2814,Z4030⟩,⟨(R Z962 u17 17),Z2135,(R u121 Z2980 121),Z4163⟩⟩,⟨⟨(R u65 Z130 65),Z1221,(R Z2404 u15 15),Z3352⟩,⟨Z501,(R u95 (R u79 Z1587 79) 95),(R Z2618 u179 179),Z3811⟩,⟨(R u14 Z792 14),(R u101 Z1937 101),(R Z2855 u117 117),Z4056⟩,⟨Z1001,Z2183,(R u121 Z3039 121),Z1001⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u121 Z1268 121),(R u79 Z2426 79),Z3495⟩,⟨Z541,(R u95 Z1641 95),(R u60 Z2662 60),Z3900⟩,⟨Z823,(R u101 Z1996 101),Z2910,(R (R Z4104 u36 36) u100 100)⟩,⟨(R u85 Z1066 85),Z2262,(R Z3155 u117 117),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1142 21),(R u14 Z2336 14),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨(R u1 Z408 1),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2488,Z3635⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1788 u33 33) u36 36),Z2791,Z3932⟩,⟨(R Z930 u81 81),Z2064,(R u121 Z2937 121),Z4133⟩⟩,⟨⟨(R u1 Z92 1),Z1197,Z2367,(R Z3315 u124 124)⟩,⟨(R u14 Z472 14),Z1537,Z2589,Z3691⟩,⟨(R u14 Z689 14),(R u37 Z1906 37),(R Z2829 u53 53),Z4035⟩,⟨Z971,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60),Z971⟩⟩,⟨⟨Z155,Z1225,Z2411,Z3385⟩,⟨Z512,(R u95 Z1592 95),Z2643,Z3820⟩,⟨Z796,Z1958,Z2863,Z4063⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2193 u44 44) u171 171),(R u57 Z3106 57),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1282 u81 81),Z2437,Z3501⟩,⟨(R u79 Z545 79),Z1712,Z2680,(R (R Z3906 u36 36) u100 100)⟩,⟨Z897,Z2011,(R u57 Z2921 57),(R (R Z4110 u36 36) u100 100)⟩,⟨(R u21 Z1080 21),Z2276,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u95 (R u85 Z1166 85) 95),(R u14 Z2342 14),Z3258⟩,⟨(R u65 Z440 65),(R Z1391 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3644⟩,⟨Z606,Z1811,Z2795,Z3939⟩,⟨Z943,(R u57 Z2076 57),(R u121 Z2941 121),Z4140⟩⟩,⟨⟨(R u1 Z104 1),Z1202,Z2382,Z3321⟩,⟨(R u14 Z477 14),(R Z1547 u78 78),Z2593,Z3754⟩,⟨(R u95 (R u79 Z760 79) 95),(R u37 Z1911 37),Z2838,Z4043⟩,⟨Z982,Z2161,(R u57 Z3011 57),Z982⟩⟩,⟨⟨Z172,Z1235,(R u79 Z2415 79),Z3427⟩,⟨Z521,(R u95 (R u79 Z1598 79) 95),Z2647,Z3825⟩,⟨(R u79 Z809 79),(R u37 Z1969 37),(R (R Z2881 u64 64) u184 184),Z4069⟩,⟨(R Z1040 u92 92),Z2218,(R u57 Z3118 57),(R Z1040 u92 92)⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2457 u44 44) u176 176),Z3519⟩,⟨(R u79 Z550 79),(R (R Z1734 u33 33) u36 36),(R (R Z2699 u100 100) u124 124),Z3910⟩,⟨Z903,Z2026,(R u57 Z2925 57),Z4115⟩,⟨(R u85 Z1104 85),(R u37 Z2290 37),Z3200,(R u85 Z1104 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
