import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981379) (lf 57349) (lf 57349)) (lf 876603) (lf 6510223439) (lf 17114800375)) (node (lf 112710479126669) (lf 3557187603) (lf 68725987057755) (lf 3260685)) (node (lf 10671546515) (lf 16980091053) (lf 59930162520133) (lf 3293509)) (node (lf 1351717) (lf 56630687948871) (lf 13429788191944845393964) (lf 139648446742556))) (node (node (node (lf 1409359877) (lf 125358687682646) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 14698586323) (lf 8523833403)) (node (lf 2951623176328392572936) (lf 270246767524872212) (lf 139103322218653) (lf 3162395)) (node (lf 1220745) (lf 1564847) (lf 61029808136231) (lf 3318163)) (node (lf 125905692565637) (lf 57179973910536) (lf 17114718439) (lf 11274616867))) (node (node (node (lf 2617319431) (lf 15772450916) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 51682885648454) (lf 68727664771132)) (node (lf 12013756563) (lf 66524279119913) (lf 69825364451359) (lf 3227943)) (node (lf 33537319477269) (lf 1556656) (lf 7047274597) (lf 3187075)) (node (lf 127004935774343) (lf 6241787981) (lf 129757943038128) (lf 123156577386536))) (node (node (node (lf 1140924423) (lf 139654889193596) (lf 1140924423) (lf 1140924423)) (lf 1369121227842879504) (lf 2040033) (lf 1148555360443678910)) (node (lf 117110136283283) (lf 68723570860085) (lf 9371954918371161129118) (lf 3162419)) (node (lf 3468267126628559306766) (lf 6778560517) (lf 136904835899561) (lf 138548129792016)) (node (lf 128104447402149) (lf 6375989319) (lf 2023603) (lf 136351522422836)))) (node (node (node (node (lf 548871) (lf 17046683715) (lf 548871) (lf 548871)) (lf 1925293) (lf 15101206735) (lf 17114783959)) (node (lf 1171471) (lf 12148170899) (lf 68725718605853) (lf 3293455)) (node (lf 1302679) (lf 139100905906333) (lf 486445941139456036) (lf 3162443)) (node (lf 55528894308389) (lf 127008023109831) (lf 16980484301) (lf 10603749406))) (node (node (node (lf 4630814725) (lf 136353804124246) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 8043744303020015894674) (lf 16980599003)) (node (lf 936828446616682632) (lf 1098977826827436180) (lf 9298167940976811278492) (lf 3178785)) (node (lf 10404369013426501156891) (lf 17114325167) (lf 495453140528185382) (lf 3342691)) (node (lf 1026919682631049348) (lf 12175328519692063703106) (lf 17114718383) (lf 14362001443))) (node (node (node (lf 4764917767) (lf 15435915366) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 14430134423) (lf 1139548161054703804)) (node (lf 46731190509587) (lf 8254890043) (lf 69825364353055) (lf 3162411)) (node (lf 846763051944411276) (lf 581699) (lf 7047274537) (lf 85771570872336)) (node (lf 1035923583082487942) (lf 7315628109) (lf 811091) (lf 15771959336))) (node (node (lf 9731907719) (lf 1450159) (lf 8255152219) (lf 9408965512754617893054)) (node (lf 12147925125) (lf 68723570810909) (lf 53332689952801) (lf 3244349)) (node (lf 999903581552427150) (lf 125908377247941) (lf 893035) (lf 92369446043676)) (node (lf 128104447385737) (lf 6375989263) (lf 1728691) (lf 14228676692)))) (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (lf 128655344124076) (lf 15101206673) (lf 2023639)) (node (lf 96217938927759) (lf 33538661834789) (lf 68725987057741) (lf 3277077)) (node (lf 1761431) (lf 69823216607263) (lf 9003074085041039229092) (lf 3293515)) (node (lf 88255274414894044026257412) (lf 1035945575395639430) (lf 9298226494919463764140) (lf 123155906297886))) (node (node (node (lf 10000375941) (lf 126458870415456) (lf 10000375941) (lf 10000375941)) (lf 15906349229) (lf 50583239802948) (lf 16846119099)) (node (lf 1543675923) (lf 16577454247) (lf 53332690034719) (lf 3293473)) (node (lf 102815008792731) (lf 12819226783) (lf 9076870068535266394310) (lf 3342701)) (node (lf 56627600613383) (lf 1925325) (lf 16040960209) (lf 16643981347))) (node (node (node (lf 13355786375) (lf 139653412798566) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 122609976533143) (lf 1139544861982818492)) (node (lf 46732801187861) (lf 4501284810151336230938) (lf 123710025162911) (lf 3309867)) (node (lf 990895282651824268) (lf 1630403) (lf 8121032745) (lf 13087408144)) (node (lf 26940786647049) (lf 14027432077) (lf 2023669) (lf 13087703092))) (node (node (lf 11342520453) (lf 11879686313) (lf 8255135771) (lf 3227907)) (node (lf 117110136348821) (lf 12685107381) (lf 53332622835744) (lf 3162431)) (node (lf 53328528777233) (lf 1026932878448541828) (lf 1941739) (lf 117658213859356)) (node (lf 1044931881915957384) (lf 14966989007) (lf 16712114389) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 136353669906516) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 6107603027) (lf 8523849851)) (node (lf 927837190414786694) (lf 270246767524986916) (lf 68725718556701) (lf 3211543)) (node (lf 14429708439) (lf 1432213954964602910) (lf 9003074085041038983332) (lf 3178845)) (node (lf 125906229469349) (lf 5436383241) (lf 69826438094895) (lf 15771877406))) (node (node (node (lf 13221666949) (lf 138553498501216) (lf 13221666949) (lf 13221666949)) (lf 3288719375) (lf 14295916693) (lf 68727731888189)) (node (lf 3025491222364862709779) (lf 135252682358934) (lf 69825498701903) (lf 3227941)) (node (lf 981886983818403986) (lf 12752224432) (lf 9076870068535266164902) (lf 3285391)) (node (lf 11745435815) (lf 1794243) (lf 130857723297968) (lf 11274838056))) (node (node (node (lf 11208417415) (lf 17046683755) (lf 11208417415) (lf 11208417415)) (lf 8781505959783715618958) (lf 2040023) (lf 69827176415294)) (node (lf 10537312403) (lf 12819325083) (lf 122609976598687) (lf 3244337)) (node (lf 34636831121431) (lf 5704884293) (lf 16712016103) (lf 125353990062096)) (node (lf 3837174995301750325256) (lf 1695823) (lf 2007219) (lf 125356405981236))) (node (node (lf 9887797121271134789636) (lf 1450153) (lf 14967070875) (lf 3318163)) (node (lf 47830836371475) (lf 12685058221) (lf 6913040483) (lf 3309887)) (node (lf 303139) (lf 5302181895) (lf 1941613) (lf 10469859356)) (node (lf 483373) (lf 13893165199) (lf 16980549813) (lf 15436636262))))) (node (node (node (node (node (lf 155653) (lf 16644595832) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 6510223437) (lf 16712130791)) (node (lf 95118293049477) (lf 11289668610479358230546) (lf 53332555816989) (lf 3293453)) (node (lf 1237139) (lf 16980091037) (lf 59930162520101) (lf 3342661)) (node (lf 29140078370853) (lf 47834057990151) (lf 16980484325) (lf 10603487262))) (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 12685025453) (lf 14295916691) (lf 8255135803)) (node (lf 2951695233922430500872) (lf 846776247694688404) (lf 139103053652125) (lf 3195163)) (node (lf 10067542152) (lf 1564831) (lf 495453140528414790) (lf 3162467)) (node (lf 125906229436549) (lf 745549) (lf 16040911055) (lf 12080021539))) (node (node (node (lf 4764803079) (lf 136354743648356) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 51682885648406) (lf 563017030879117372)) (node (lf 7748434236364146507923) (lf 4228358203) (lf 69825364418639) (lf 3260711)) (node (lf 3394471143134332141580) (lf 1540272) (lf 57731273498665) (lf 3219847)) (node (lf 11745419399) (lf 7315529805) (lf 1007715) (lf 125355600674856))) (node (node (lf 2751537159) (lf 11879702697) (lf 136354475983060) (lf 1148555360443547838)) (node (lf 10537312389) (lf 68723570860061) (lf 1843297) (lf 3277107)) (node (lf 855771350710796430) (lf 55531042086981) (lf 16712016041) (lf 139647641436176)) (node (lf 97318121824393) (lf 7449731143) (lf 2056419) (lf 138550545711156)))) (node (node (node (node (lf 286739) (lf 17047249022) (lf 286739) (lf 286739)) (lf 1532079) (lf 14027448465) (lf 2089207)) (node (lf 9961593105863934074886) (lf 1532083) (lf 53332555767885) (lf 3326223)) (node (lf 14429708439) (lf 9298010295745849426076) (lf 468429893160960036) (lf 3195211)) (node (lf 55528088969221) (lf 127008023044231) (lf 16980484269) (lf 13087522846))) (node (node (node (lf 9463472261) (lf 138552827412566) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 1744981) (lf 16980598971)) (node (lf 936845489248256140) (lf 9002857884217955877012) (lf 1826911) (lf 3211553)) (node (lf 10404369013426366930962) (lf 17114325151) (lf 131407277777063) (lf 3178861)) (node (lf 1368103) (lf 1695949) (lf 140203773452463) (lf 15033172003))) (node (node (node (lf 4765048839) (lf 15772467302) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 14967038151) (lf 1139548161054572732)) (node (lf 46732801122323) (lf 4228341811) (lf 105785658228184424664121374) (lf 3195179)) (node (lf 990878240020267148) (lf 680003) (lf 8121032805) (lf 86871082516496)) (node (lf 1384489) (lf 7315496973) (lf 811059) (lf 138549740404776))) (node (node (lf 11342520455) (lf 11879702673) (lf 6241869851) (lf 3162371)) (node (lf 14295408773) (lf 68723570745373) (lf 53332622934096) (lf 3277117)) (node (lf 8191210140077751713934) (lf 125907840311429) (lf 909419) (lf 98966515908636)) (node (lf 792726454291169416) (lf 7449731087) (lf 9224480056518695862450) (lf 14362001475)))) (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 1008921229322190992) (lf 2039929)) (node (lf 113810124972175) (lf 33538661834773) (lf 68725987057693) (lf 3293461)) (node (lf 10671546515) (lf 1432179320012783646) (lf 8707908163813707907236) (lf 3342667)) (node (lf 99517413531813) (lf 5436399685) (lf 1957999) (lf 125354929586206))) (node (node (node (lf 11074117765) (lf 15033262176) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 50583239802900) (lf 2072701)) (node (lf 1812111379) (lf 16577257623) (lf 53332690001999) (lf 3326241)) (node (lf 120407194837147) (lf 17114325167) (lf 9076870068535266394278) (lf 3211631)) (node (lf 56628003266567) (lf 1695939) (lf 16040960177) (lf 16912449571))) (node (node (node (lf 10134610055) (lf 16644923512) (lf 10134610055) (lf 10134610055)) (lf 12819226767) (lf 9076798001593970114710) (lf 2089087)) (node (lf 46732801122309) (lf 12819341499) (lf 140202833862863) (lf 3326251)) (node (lf 1302559) (lf 1728707) (lf 15638257893) (lf 116557896908816)) (node (lf 3837174995301750325284) (lf 14832738501) (lf 2056437) (lf 116560312827956))) (node (node (lf 11342585993) (lf 11879686289) (lf 4501428942933745877018) (lf 3252619)) (node (lf 117110136283269) (lf 12685107357) (lf 53332488618016) (lf 3211583)) (node (lf 1297054836638056464) (lf 1630279) (lf 1958123) (lf 123155772080156)) (node (lf 1044931881915941000) (lf 14027448463) (lf 16712114357) (lf 15301640259)))) (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 5704933395) (lf 8389615707)) (node (lf 927837191354310790) (lf 270246767524986900) (lf 105181121531399715726917660) (lf 3277079)) (node (lf 14429642887) (lf 1564859) (lf 1892455) (lf 3277149)) (node (lf 125905424130181) (lf 57179973926980) (lf 13503584176538450182222) (lf 136350046027806))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 9003002017000365523092) (lf 68726792364093)) (node (lf 10134659219) (lf 135251876954262) (lf 69825498701855) (lf 3260709)) (node (lf 981886983952621714) (lf 12752224432) (lf 9076870067985174806694) (lf 3309935)) (node (lf 127005338443943) (lf 1925339) (lf 1071986469257216176) (lf 13087604776))) (node (node (node (lf 13355901063) (lf 17047576702) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 16711950549) (lf 69826371108926)) (node (lf 12147925139) (lf 16845889723) (lf 140202699579551) (lf 3260721)) (node (lf 52229017165847) (lf 6778626117) (lf 15638257833) (lf 126453501706256)) (node (lf 3837174995301750308872) (lf 5436465223) (lf 2056439) (lf 126455917625396))) (node (node (lf 86321394720901) (lf 1450129) (lf 9224371956933029675162) (lf 3326211)) (node (lf 47830836371463) (lf 12685058205) (lf 106993846205060452603936802) (lf 3326271)) (node (lf 319523) (lf 6912925767) (lf 68726792429645) (lf 15771861020)) (node (lf 385059) (lf 14966972559) (lf 16443547861) (lf 1925187))))) (node (node (node (node (node (lf 286725) (lf 16912449603) (lf 286725) (lf 286725)) (lf 1433773) (lf 6510223377) (lf 2040055)) (node (lf 918828891648401540) (lf 1482931) (lf 68725718605909) (lf 3326221)) (node (lf 14429642899) (lf 139100905971885) (lf 59930162274341) (lf 3211591)) (node (lf 55528357437477) (lf 56630687883271) (lf 15906676941) (lf 92369580261406))) (node (node (node (lf 2483200005) (lf 14362173526) (lf 2483200005) (lf 2483200005)) (lf 11879686285) (lf 14698602707) (lf 114248139091603012690067514)) (node (lf 114910844559497) (lf 1098981675319574692) (lf 9298167940976811344076) (lf 3244315)) (node (lf 17044376608787) (lf 2089151) (lf 495453140528414758) (lf 3228003)) (node (lf 810742502202318980) (lf 647235) (lf 16040911023) (lf 1597475))) (node (node (node (lf 4764852231) (lf 138553766936676) (lf 4764852231) (lf 4764852231)) (lf 4058562945784431820814) (lf 47834259308566) (lf 68726725247036)) (node (lf 1220629) (lf 4094124083) (lf 52232641437727) (lf 3309863)) (node (lf 103914386186381) (lf 1597507) (lf 8121032807) (lf 3309947)) (node (lf 15503581351) (lf 6241755205) (lf 1007699) (lf 126455112319016))) (node (node (lf 2751537157) (lf 11879702697) (lf 1794139) (lf 1148555359906676926)) (node (lf 12147990677) (lf 33538661785629) (lf 53332690051153) (lf 3309875)) (node (lf 999886538786652302) (lf 55531042021381) (lf 1117020816129425576) (lf 86871887822876)) (node (lf 128104447402121) (lf 5302181903) (lf 2056371) (lf 139650057355316)))) (node (node (node (node (lf 548883) (lf 117661971955796) (lf 548883) (lf 548883)) (lf 1925295) (lf 15101206733) (lf 16577781975)) (node (lf 9961593105864873598982) (lf 1466515) (lf 68725987057749) (lf 3178773)) (node (lf 1237127) (lf 1564735) (lf 486445941139210276) (lf 3244363)) (node (lf 55528894341157) (lf 963883583311200390) (lf 15906480301) (lf 116558836432926))) (node (node (node (lf 11074084997) (lf 139652339056726) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 51132995625029) (lf 17114816731)) (node (lf 936845489248256136) (lf 1098981675319459988) (lf 53332690034775) (lf 3244321)) (node (lf 10404369013426501148690) (lf 12819325087) (lf 128108608413863) (lf 3244397)) (node (lf 25841275035655) (lf 1679555) (lf 9372022478413690945710) (lf 15435874339))) (node (node (node (lf 9597689991) (lf 136354877866086) (lf 9597689991) (lf 9597689991)) (lf 12819226791) (lf 16577650887) (lf 1139548160517701820)) (node (lf 29139004465157) (lf 8254906427) (lf 105785658223678075989245982) (lf 3244331)) (node (lf 990895282651873428) (lf 811075) (lf 66527500738601) (lf 92368640737296)) (node (lf 26940786663461) (lf 14832771277) (lf 679987) (lf 139649252048936))) (node (node (lf 9731907717) (lf 11879686313) (lf 6376087635) (lf 3187075)) (node (lf 14295670933) (lf 11658617006051033448476) (lf 436900847076114464) (lf 3309885)) (node (lf 53328528793629) (lf 125908377182341) (lf 876643) (lf 13087506460)) (node (lf 1044931881915957412) (lf 4058707078566841466894) (lf 16980582645) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 14227955796) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 1728595) (lf 136905708437736)) (node (lf 113810124955783) (lf 29140480991253) (lf 68725718556749) (lf 3326229)) (node (lf 14429642899) (lf 1432213954964701230) (lf 9003056068993060733092) (lf 3178833)) (node (lf 125905692598437) (lf 7047012421) (lf 69826438291535) (lf 126454441230366))) (node (node (node (lf 13221601413) (lf 15772418144) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 46734747664404) (lf 68727732019293)) (node (lf 3422724115) (lf 104465551376534) (lf 69825498701911) (lf 3178789)) (node (lf 120407060603027) (lf 17114325151) (lf 8781695141208057757862) (lf 3244399)) (node (lf 10846892702916925472774) (lf 1794255) (lf 16040927409) (lf 17046683683))) (node (node (node (lf 11208351879) (lf 16912449643) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 1761493) (lf 69827176546398)) (node (lf 10182836931262867980292) (lf 12685107379) (lf 140202833862815) (lf 3178801)) (node (lf 34636831121435) (lf 1859779) (lf 136904835916005) (lf 117657408552976)) (node (lf 3837138962656239321096) (lf 15906480325) (lf 2007267) (lf 117659824472116))) (node (node (lf 756683911430455428) (lf 1450157) (lf 14967087323) (lf 3260675)) (node (lf 7822230220957683957892) (lf 16980091067) (lf 123709958095056) (lf 3244351)) (node (lf 1297089471455674396) (lf 5839118407) (lf 1925347) (lf 125354795368476)) (node (lf 385069) (lf 14966972615) (lf 16980549861) (lf 15302418532)))) (node (node (node (node (lf 106662426886276) (lf 139652204838996) (lf 106662426886276) (lf 106662426886276)) (lf 7315234853) (lf 6107619411) (lf 8389615675)) (node (lf 44533509398543) (lf 252230719546621972) (lf 139103053766813) (lf 3293463)) (node (lf 1237141) (lf 12819325087) (lf 61029942616135) (lf 3342685)) (node (lf 99517413499013) (lf 57179302821896) (lf 13503516619794991923246) (lf 138549069316126))) (node (node (node (lf 1105927) (lf 126459138850916) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 1761367) (lf 68727664902236)) (node (lf 14161191059) (lf 135252682260630) (lf 69825364451415) (lf 3309861)) (node (lf 1286173) (lf 1556668) (lf 1908841) (lf 3342703)) (node (lf 11342766215) (lf 1053962173398220994) (lf 130857723101360) (lf 116559507521576))) (node (node (node (lf 13356032135) (lf 138555109113976) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 1843413) (lf 572024230268092478)) (node (lf 14295408787) (lf 1548349) (lf 9371954918371161194702) (lf 3309873)) (node (lf 34636696870935) (lf 6778691653) (lf 16712016101) (lf 15771762704)) (node (lf 97318121824421) (lf 6376005711) (lf 2023651) (lf 12080472116))) (node (node (lf 95117487743109) (lf 1466419) (lf 1810525) (lf 3350935)) (node (lf 1252017190627065862) (lf 16980091061) (lf 15504023779) (lf 3350935)) (node (lf 417827) (lf 5839052807) (lf 68726792429613) (lf 136349911810076)) (node (lf 483375) (lf 16040714383) (lf 16443547829) (lf 1597547))))) (node (node (node (node (node (lf 155655) (lf 16913031292) (lf 155655) (lf 155655)) (lf 1532077) (lf 12396644407632502292496) (lf 17114783975)) (node (lf 918828892453707908) (lf 12550840499) (lf 51133398294557) (lf 3244303)) (node (lf 10671546503) (lf 139100905971869) (lf 486445941139456068) (lf 3227975)) (node (lf 29139809902597) (lf 98531217821735768159698950) (lf 15906676909) (lf 98966650126366))) (node (node (node (lf 4630683653) (lf 15772336214) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 14430134419) (lf 17114833147)) (node (lf 792713258540826760) (lf 1098981675319574676) (lf 8265136760400524181660) (lf 3326235)) (node (lf 10404368998033204142098) (lf 12819226783) (lf 468430992672604198) (lf 3309923)) (node (lf 1026915284316102788) (lf 745551) (lf 17114718415) (lf 14227767331))) (node (node (node (lf 2617434119) (lf 139653278580836) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 51682885550102) (lf 1139548161054703836)) (node (lf 29139004465171) (lf 4094124059) (lf 69825364418591) (lf 3326247)) (node (lf 103914386137229) (lf 565315) (lf 66527500754985) (lf 3342715)) (node (lf 15503515783) (lf 7315497029) (lf 1007667) (lf 11275165736))) (node (node (lf 2751602697) (lf 11879702673) (lf 6376104027) (lf 1148553160883421374)) (node (lf 14295474325) (lf 68723570810925) (lf 53332690051105) (lf 3178813)) (node (lf 999903581552459926) (lf 97926681115943859833552900) (lf 1925227) (lf 10469269532)) (node (lf 97318121808009) (lf 7449862223) (lf 1859763) (lf 14227767363)))) (node (node (node (node (lf 9518817198302440767492) (lf 123159530176596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925307) (lf 14027432081) (lf 2023655)) (node (lf 87420906365063) (lf 1482805) (lf 53332555767837) (lf 3227925)) (node (lf 14429642887) (lf 69823216705567) (lf 9003074085041039229124) (lf 3260747)) (node (lf 88255274378863047984037892) (lf 1035941177349128326) (lf 139104127590573) (lf 117658348077086))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 51132995510293) (lf 17114816699)) (node (lf 936845489248239752) (lf 12013854871) (lf 69825498701915) (lf 3277089)) (node (lf 87421711769747) (lf 17114325179) (lf 131407143297191) (lf 3309933)) (node (lf 56628003282983) (lf 1794253) (lf 16040960233) (lf 1925155))) (node (node (node (lf 11208302727) (lf 138553901154406) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 14430036119) (lf 9335178535360133824700)) (node (lf 46731190509573) (lf 8254873627) (lf 140202833862875) (lf 3260715)) (node (lf 990895282651873420) (lf 1614019) (lf 7047258153) (lf 98965710602256)) (node (lf 22542605918217) (lf 15906513101) (lf 67076786634802) (lf 12080144436))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 8255168603) (lf 3195139)) (node (lf 99516339626117) (lf 11658900734477227884572) (lf 53332622934048) (lf 3326269)) (node (lf 53328528793617) (lf 954875284410613892) (lf 1007723) (lf 116558702215196)) (node (lf 1044928033423917192) (lf 14027448519) (lf 16712114405) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 15772319828) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 5839167571) (lf 2056315)) (node (lf 927828394321764486) (lf 33538661720085) (lf 51132995575837) (lf 3162391)) (node (lf 10671546503) (lf 1432213954964701214) (lf 9003074083391570215076) (lf 3211601)) (node (lf 99517145063557) (lf 4765294601) (lf 69826438291503) (lf 10604077086))) (node (node (node (lf 11074183301) (lf 136354475212896) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 50583239688212) (lf 68727732019261)) (node (lf 3422740499) (lf 135252682358950) (lf 53332690001951) (lf 3195173)) (node (lf 981886983952629915) (lf 12819341489) (lf 9076843046387410583718) (lf 3260783)) (node (lf 10847144907794593103878) (lf 1925327) (lf 130857723298000) (lf 98967321215016))) (node (node (node (lf 13355835527) (lf 16913358972) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 1843415) (lf 69827176546366)) (node (lf 10182981046450943836164) (lf 16845873339) (lf 122610245099679) (lf 3211569)) (node (lf 18144022421519) (lf 1613893) (lf 128108608659625) (lf 123154966773776)) (node (lf 3837174991453258285064) (lf 13758931085) (lf 2007251) (lf 123157382692916))) (node (node (lf 9887797121270329483268) (lf 11879653521) (lf 14832853147) (lf 3293443)) (node (lf 1237015) (lf 139100906021021) (lf 1859683) (lf 3277119)) (node (lf 1297089471455658000) (lf 6912860231) (lf 2056427) (lf 126454307012636)) (node (lf 368675) (lf 16040714439) (lf 16980549845) (lf 15435874371)))) (node (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 5839151123) (lf 8523833435)) (node (lf 44533509529617) (lf 270245118056103956) (lf 139103322218709) (lf 3326231)) (node (lf 1237129) (lf 17114325179) (lf 61029808365639) (lf 3211615)) (node (lf 125906229502117) (lf 57179973926920) (lf 13503584176538449985582) (lf 139648580960286))) (node (node (node (lf 1543577607) (lf 15301697636) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 52232641372183) (lf 68727664902204)) (node (lf 14161207443) (lf 1107989973884518550) (lf 52232909938719) (lf 3211559)) (node (lf 33537319477275) (lf 12752224432) (lf 66527500755045) (lf 3252619)) (node (lf 15503532199) (lf 5436448837) (lf 130857454665904) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 139654620758136) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 2040021) (lf 1148555360443678942)) (node (lf 117108525670547) (lf 33539064504349) (lf 8265145767599913156766) (lf 3326257)) (node (lf 2287540397372235497486) (lf 5704818693) (lf 15638241449) (lf 136349106503696)) (node (lf 92919941079177) (lf 7449747535) (lf 2023635) (lf 15772057652))) (node (node (lf 95118293082253) (lf 3959857203) (lf 53332555817045) (lf 3244301)) (node (lf 1252047977422446598) (lf 12684992669) (lf 1876069) (lf 3227973)) (node (lf 811043) (lf 6912794631) (lf 13429720636300764741676) (lf 138548935098396)) (node (lf 876591) (lf 1712209) (lf 16443416757) (lf 1925315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1102312c56f0c49 0x12cc220486386f6 0x178415e48658702 0x176415642b5856a) (w 0xa1415c42a38546 0x3bc0cb82a2857b 0x219e30c865881df 0x10c2434c4170885)) (q (w 0x842435c63d0b8a 0x1962436c31f0652 0xf5c042486f8b8a 0x19442e9864c90e3) (w 0x194617d82a68c9b 0xafa439c37b088d 0x844199866104a2 0x21d632682f70612))) (q (q (w 0x144e28985d50a31 0x14662f085e70a65 0x10ca43bc5cd0885 0x3a400e4879882e) (w 0x1864320487b81b6 0x404083801c90fb 0x22062e882a690ff 0x220e146828b0271)) (q (w 0x1f62361c7390d85 0x2042442c7e30b06 0x842443c81b0b06 0x148a18ec31d064e) (w 0x189c325488989f2 0x223620b84409117 0x1f02447c7430e15 0x222a448c7bd08ba)))) (q (q (q (w 0xad2449c2fd0bf2 0x17242854895866a 0x182c19a82b8912f 0x226e30882b89133) (w 0x110444ec5c50ca9 0x22863138648913f 0x64c0cc88410421 0x1a8e3a186a29147)) (q (w 0x1dba452c69901f9 0x842453c76b01da 0x9e41a148a984da 0x22b62c1864c9157) (w 0x207233cc6790d39 0x1c4234ec7e501da 0x80c1d486d10e42 0xf941f5889e915f))) (q (q (w 0xfae13c833a87cb 0x192a44fc30d0571 0xd02458c5f905fa 0x19f436948b38656) (w 0x182c15c46d38406 0xc8c0de82b4916b 0x22e614682b8916f 0x1f4a45dc5cb0a15)) (q (w 0x229e45380e501ce 0x1a7a45ec285054d 0x884108469f8cfa 0x200e401801c917f) (w 0x230625185890c99 0xad2183c307054d 0x9f414e48c38372 0x231e2bc864c918b))))) (q (q (q (q (w 0x1962464c4170869 0x17a415d48cb8c3e 0x173421a48cd8bbe 0x1b463688202919f) (w 0x21d4468c5d90c8d 0x234e13c834090eb 0x4143c5c78b0039 0x1e3a46ac10b021e)) (q (w 0x235e46a87ed10fe 0x21fe3f4887f0f19 0xc1a46cc6110575 0x72183c2850bf2) (w 0x202c46dc10d0206 0x237e181834291bb 0xce2470c4930c81 0x17aa471c24d048e))) (q (q (w 0x173414d46318c62 0x239e05d801c91cb 0x16741d4888f0e65 0x23ae313865e91d3) (w 0x1b34476c73f0ce1 0x11f421d48ef801e 0x3c476870c91e3 0x179433448ed8752)) (q (w 0x6760ce82a891e7 0x11ea47ac4b50881 0xa9a099c133093a 0xc24108447b85ba) (w 0x62428542f785ee 0x19ee33e867a893b 0x84233ec2890185 0xaa4153832d0452)))) (q (q (q (w 0x74a196c285057a 0xa2c10848f78312 0x23ee30c863c91f3 0x23f624780d10865) (w 0x23fe0c4854f0a15 0xcfa480c31b0679 0x16341de490385ba 0xd442df85b907de)) (q (w 0x16fc11385b68b1b 0x174c225865e920b 0x24142c849078c2a 0x18bc10849098b6e) (w 0xd0417f831c9217 0xd74218490d8686 0x24462f98614921f 0x3a489c5790c79))) (q (q (w 0x16da338c6730ce2 0x173421946738826 0xf3c2c84915853a 0x59a1e7c5b90b7e) (w 0x109431849178262 0x24661ae87d88c63 0xae248dc3c70c79 0xa9248ec1c511f2)) (q (w 0xb6c2f5491f850a 0x714108891d0516 0x248e0dd82109243 0x80a492c131029d) (w 0x67c48f48ef91de 0x24a61ab8514924f 0x18f2366c6cd0405 0x141a495c4330b8a)))))) (q (q (q (q (q (w 0x1c341d4492d8b86 0x24be17882108e1b 0x10c4498c5c50c81 0x24d6467829c9267) (w 0x54249bc229054d 0xd5c21a493980f6 0x24f62e386589277 0x3a49fc48b0861)) (q (w 0x10ca335c66d0cd6 0x13ba336c77f091e 0xc943304941891e 0x251607b84469287) (w 0x1982485c5771215 0x105c47a49478c4e 0x252e1b685149293 0x2aa4a6c12f0299))) (q (q (w 0x171c320494f80fe 0x1a824a9c29b12a3 0x9cc05546a18e82 0x1efc25a87cc92ab) (w 0x108c14685ea92af 0x37c09780c292b3 0x20ac4a4886092b7 0x174c2f6865f1036)) (q (w 0xdcc1c683f50c2a 0x14bc22c805d06a2 0x48a4aec6030a5a 0x117c4ae495f81ee) (w 0x2586097816292bb 0x48a4b1c16d09dd 0x223c38f496580be 0x262266c4cd0752)))) (q (q (q (w 0x3dc222488f849e 0xcd4479889892cf 0xbe449748f38212 0x10a24b5c2a712d3) (w 0x5c4277496d817e 0xfbc484496f8926 0x11641c683b70756 0xd4430186150bde)) (q (w 0x18cc297852d00ba 0x118441d43ef92ba 0x197c1fa838c9213 0xd4430a89070ba6) (w 0x14b4301805d1212 0xae2483c3ef0a5e 0x126432049098212 0x14224b8c2e912bb))) (q (q (w 0x21e24b9c29d0b96 0x25de06889758932 0x24ba4bcc24f0135 0xd0a0cec2a7033a) (w 0x25b42f5492f8442 0x15dc1dd85750ffe 0x11142e4852292db 0x179411082a492f7)) (q (w 0x2202113c2270c92 0x1744142891f006e 0x25fe24c843292fb 0x260630185590c29) (w 0xcf411182f30421 0x88415149838682 0x215c4b449858686 0xbfc108498785fa))))) (q (q (q (q (w 0x198c3f242f385e6 0x145a4c4c4ab098e 0x18644ae498b86ae 0xa1c0d382a492bb) (w 0x17415d498d840e 0x165c457498f80b6 0x172429349918b2a 0x265627e85329327)) (q (w 0x23fa4cbc2690681 0x266e27c899986ba 0xd041a1832105e5 0x8441798900933b) (w 0x24064ce827504d2 0xc724cfc4c71119 0x268619e834304ea 0x11124d1c4f90a4d))) (q (q (w 0x269e20b89a586f6 0x91c4d4c10d0391 0x21a24d5c2b70572 0x26be07b89ad898e) (w 0x26c62c983730a75 0xada4d9c30d10cd 0x14ae19286610a56 0x20ac43084c70f39)) (q (w 0x26de1238340936b 0xa9a12cc09104b1 0x11f4062864b0bca 0x8424dcc431086a) (w 0xd0c18d832104ea 0x126421849bb867a 0x26fe18d8210937b 0x27063058325056d)))) (q (q (q (w 0xad44be88e71101 0x216a473c285056e 0x1dec15e860b12ba 0x91c4b48987102e) (w 0x3b417d82dd0682 0x27164db89689387 0x270c02c887b0ffe 0x11744b6487b867a)) (q (w 0xacc08889b712d2 0x15440ea42b3850a 0x6040d5812300be 0x75614282a90566) (w 0x21ec0ea88531389 0x9d41a141d5867a 0x21ee2c186488567 0x15dc2b8864910ad))) (q (q (w 0x247c1a182210422 0x115c21449c3930e 0xeec2ba87ff0bd6 0x3b411082110aee) (w 0x22f448f834301b6 0x257440b49c5850a 0x1dec42d845d138f 0x271416e82fb12d2)) (q (w 0x131c43349c59386 0x204c20b88229393 0xc6c15889c49397 0x7560ea824d064a) (w 0x2074158c2851381 0x105c158882c938b 0x4740ce42b1938a 0xadc15d832111b6))))))) (q (q (q (q (q (q (w 0x24bc48f419d850a 0xc84497c21112d2 0x20aa4e2c8270636 0xb7417e877112ba) (w 0x43408e88e70ca2 0xa14473c9c5056a 0x115c158880d0fda 0x131c43949c588ba)) (q (w 0x3dc084878d139b 0x219c4e149cf856a 0xc6c190878d098e 0x272c4e7830d0646) (w 0x1fa440b819d0c1e 0x117415889c5082e 0xc6c4e1419d88ae 0x25fc3b242b18642))) (q (q (w 0x25a415380c501ca 0x219c263878d0f32 0xc34142845d0562 0x24ba158c3210646) (w 0xc6c19082b110b6 0x27044d288508563 0x2692497c0f7050a 0x271615a89c381ee)) (q (w 0x213c3bb895d1025 0xbf415a892f138a 0x474153865105ba 0x67422e82b1056a) (w 0x6760ea82851382 0xc8408e896d12d5 0x67430782b70576 0x115c22e81d5050a)))) (q (q (q (w 0x67612488be823b 0xa9c15682870686 0xac61348968855b 0xa144e088e71059) (w 0x115c08e880d0fda 0x236a08ec1d508ba 0x21f20eac1110fda 0x168432f48bf88fa)) (q (w 0xd04125866091b7 0x19ec00748e790da 0x24be03383a08cf7 0xada4b5c86d132d) (w 0x26ea4b6c321136e 0xc6c0ce49b792d2 0x174c2e88942938b 0x1e644d688268ba7))) (q (q (w 0x272e07b81090222 0xc8c43384c70f31 0x272c15e89cf861a 0x205c41385d310b6) (w 0xa144b689b70ae6 0x117422b811d0ba2 0x261c4dd45d388c2 0x17442fc896d10ae)) (q (w 0x11842e98285023a 0x26d4434882a823b 0x174e07b81090222 0xd0c1a0832112d1) (w 0x1dec4e38856936f 0xbf417d832510b6 0xd0c1a089b705ba 0x272e263878c938f))))) (q (q (q (q (w 0x47412d845d138d 0x271e43e885e823b 0x14a24e8c35d086d 0x2440b449d386f6) (w 0x16a42d081c893ab 0xb5c3058661056e 0x68c154432f865e 0x164c33049d78bfa)) (q (w 0x276e12882b693b3 0xa1415e824d0575 0x176c315821113bb 0x278627c852493bf) (w 0xaa24f1c60f0579 0xb5c2f54937926e 0xad4127816893cb 0x91c15a49e78662))) (q (q (w 0x27ae43682bc93d3 0x268a4f6c03302a1 0x182c4f549ef86f6 0xc9430582bc93d7) (w 0x27ce1bd839c93e3 0x29a4fac90b0cc1 0xd024fbc04f00aa 0xc844cb49f9863a)) (q (w 0x265e18082f50422 0x27ee08e82c10fbe 0x3dc08489ad0f0d 0xbcc1248247056a) (w 0x1f7c4ae876b133a 0x43415c49fd85ba 0x9a4108828b065e 0x242a197c223064a)))) (q (q (q (w 0x262433389ff8496 0x42443487870956 0x91c108498981ee 0x262415c82b50516) (w 0x1f9419283410446 0x27ec3f187df13fa 0x1f4a123c2c1023a 0xcbc1a0498988ba)) (q (w 0x4741238988865f 0x27f44c442478582 0x1f8c123860b0fca 0x91e08e82c113f6) (w 0x27ee18082f50421 0xb0412384570fa9 0x1f7c4dd4247823a 0x91e123811d0582))) (q (q (w 0xc2a4fec0d112fd 0x21a2500c2050416 0x26bc3cd4a0381ee 0x251a502c2470212) (w 0x1982503c9fb0496 0xcbc19e4a098bca 0x72c502885f064a 0x2062197c24710a6)) (q (w 0xcbe123832f08ba 0x27a619089e90681 0x1174502c9771031 0xbcc4fd877d10ba) (w 0x1f8419789e910a6 0x214c4dd8247023a 0x164c29d432f848e 0x183c4e1884c9417)))))) (q (q (q (q (q (w 0xc8c15a49c3882e 0x1df44bb885c941b 0x26ec42982f313f6 0x206442989c313d2) (w 0x4743f0832f08ba 0x115c414411d848e 0x4762308247023a 0x242a123c6190cad)) (q (w 0xcbe33386630b52 0x270e14281091131 0xac64db82b11375 0x145a159c2f90565) (w 0x28463238a0f8bc6 0xab42f285710c91 0xab617e833d054e 0x199633285db0ccd))) (q (q (w 0x69a333c35d1089 0x21c2509c0330456 0x1544bc4871806a 0x223e02a888e942b) (w 0xe3a2d6c5730b59 0xd441c6438f86a2 0x10a61a98428871b 0xdc21b7c34f06dd)) (q (w 0xd441c84371869e 0x16462b885908723 0x194250bc6051221 0x15a42c0465181ca) (w 0x15fe2b4857e8b03 0x6d2440c5e11101 0x5ec0db41b582f6 0xa0e0be8282836f)))) (q (q (q (w 0xe1a1b3c34706cd 0x15ac2cf43878692 0x166e2b5859a8b3f 0x13ea2cec56b0b39) (w 0x5e40c744fb8ada 0x6460bc8190831f 0x242208bc117116d 0x17ec4a548b78c0a)) (q (w 0x252e2a089ee9213 0x89a4f7c5f51421 0x183c48e4227860a 0x1636104858c923b) (w 0x258a1f2c4c307c9 0x182c2954a118926 0x26462b589908a57 0xcb2490c60f1241))) (q (q (w 0x189c43a432d93ba 0x26e62fc89b890eb 0x3a33bc677001d 0x19d4007466f8cde) (w 0x19d63648202801f 0x80a364c6cb0405 0x1b8c14142038d9e 0x1b3e37282828d97)) (q (w 0xea2141c6e10505 0x1c2c1d446e18e12 0x1b9638783a88dc7 0xea2384c7110751) (w 0x1c9427d43a98e26 0x1c3e39484fa8e17 0x13ea388c72709f5 0x1d1c31244fb8e46))))) (q (q (q (q (w 0x18963a286248e27 0x1a5a378c7410de1 0x1d0433a46978e82 0xa0e3a082828ceb) (w 0x13ea370c7410dc1 0x1d0c35b44fb8e82 0x19be3a1866e8d6f 0x1b8a364c7430d91)) (q (w 0x1cfc34746e38e86 0x1ae639f86b88d1f 0x1bfa360c73f0d81 0x1cfc38346ff8e7e) (w 0x1c2e39f870a8e0f 0x1cda35dc7390d75 0x1ce434047238e72 0x1b6e39c86da8d03))) (q (q (w 0x80a007c739001d 0x1ce437242038e72 0x1a0e39086828dcb 0x1a4a344c7210d11) (w 0x1c8435846938e42 0x1c0639087008d63 0x1c2233bc7210ced 0x1bf437d47098e42)) (q (w 0x1a2e37e868a8df7 0x1b1a353c6fd0d4d 0x1bf434a46c78dfa 0x1bbe37e86ee8d2b) (w 0x1aca342c6fd0d09 0x1bf436f46b38dfa 0x1bf63ff801c8dbf 0x721d9c3b30039)))) (q (q (q (w 0xd3c00e435386a6 0x1c863d2801c869f 0x72392c7fd0039 0xd4400e4345868a) (w 0xd561aa801c86a3 0x721d6c3ad0039 0x1eec00e43b98772 0x1ca63fa801c8e4f)) (q (w 0x7239bc7e90039 0x202c00e4739900e 0x1d063f6801c8e7f 0x723a1c7f90039) (w 0x1f4400e47458fe2 0x1d463a8801c8e8f 0xef200ec76d0039 0x541de401b8036))) (q (q (w 0x6600c83bc802b 0x1c421dec17f0e1d 0x5fc27d470f82fe 0x1c2e0bf870a89f7) (w 0xad2113c5f9044d 0xcdc5034711923a 0x1e9630588748edb 0x14323ddc18912e5)) (q (w 0x22ec14c47d18312 0x9fc47747e98312 0xb40d347ed8502 0x200a3f8c2a9126e) (w 0x214c00a80190036 0x43408188028feb 0x6fc30785368ff3 0x1ffe43688b48ffb)))))))) (q (q (q (q (q (q (q (w 0x19c2403c37b0fb5 0x110c223841f06fa 0x131425f87089017 0x22ee1ae884690eb) (w 0x211a48ec1970551 0x152c3c949738a96 0x20462a5881093bb 0x281e46681bd06a5)) (q (w 0x211250cc54b0fb1 0x40c3a34a1b8a96 0x88c4ff4a1d821a 0x1db4194834093ff) (w 0x9cc4df432993f6 0x1db61a1833d04ce 0x10ea4dfc3210681 0xca419e4a1f86ae))) (q (q (w 0x92412980a68653 0x288e01b82a49443 0x924108898d050e 0xab41a1833d044e) (w 0xa8c5098150844f 0x14242e1863c931b 0x106c20c88ec9427 0xa8c0c0850a91db)) (q (w 0x10dc21880c50b92 0x233e467829a944b 0x23be0d781b111dd 0x89a513c6270cc5) (w 0x69a113c2fd0bf2 0xa941538037045a 0x28a6326864b0bca 0x9ce13982670421)))) (q (q (q (w 0x232a515c30d0671 0x5e40e948cb895e 0x10940994a2d82f6 0x1d7a099c62909ae) (w 0xae2212c85304e6 0x11fc2184a2f8646 0x28ce25784ee9463 0x6dc0e94a3588fe)) (q (w 0x231e23e88c6946f 0xc5e18b81fd0631 0xc6619183250f3d 0x5a251cc5010b9d) (w 0x120c5194a3b811e 0x28ce1ae83a08907 0x216c00a80190e7d 0x28fe195833e947b))) (q (q (w 0x1962520c07f014d 0x3144784a43861e 0x15bc31f885491e3 0x1b9c1764a458ad2) (w 0x29261928668948f 0x1902525c56f0c79 0xb8e1718a4d8c3a 0x293e11b823b0cad)) (q (w 0x29461a583470861 0x294e11b823b0cb5 0x162c4504a5584c2 0x1b84395858094af) (w 0x6040eb4a598ad2 0x98433a86d494b7 0x2976013850c8dab 0x96252fc6e10e29))))) (q (q (q (q (w 0xcd451342598662 0x298e2b6850894c3 0xc9419d82f9065d 0x292e2b48a4a94cb) (w 0x299e0bd817903ad 0x149a534c2170c89 0x8d44f04a6b8092 0x13e428449e18476)) (q (w 0xbf417d877e94db 0xab62fc82ac94df 0x141a535c04714d5 0x62c52e4a7189f2) (w 0x29ce200870c94bb 0x29d62fc82fd123d 0x29de1e283c90a19 0x29e62b7856b0ca9))) (q (q (w 0x206a53dc5a10cc9 0x15a45314a7d8bfe 0x18d428185ce94c7 0x24b6496863e8a07) (w 0xd3a53fc401073d 0x13e42e74a818076 0x8dc11c815e9507 0x2a1e01281d6950b)) (q (w 0x5400d80190e51 0x29a610c8a689513 0x29f2545c4bb10cd 0x184415e4a7d8bf2) (w 0x2a3e1868658951b 0x1d8a548c4b90cb1 0x188432b4a9384f6 0x17e41828a56952b)))) (q (q (q (w 0x2a5e13a833e94af 0x15fa54cc32b065e 0x167254dc7090e5e 0x7142994a9d8e7a) (w 0x9d41974a9f8b4a 0x2996305832514ca 0x6c00a80190e81 0x21b43314aa1904e)) (q (w 0x10c252bc62714ae 0x21b41974aa38832 0x9a443689f4954b 0x3c445e49f584ea) (w 0xcfa078c5ff05f6 0x10542184aa784f6 0x1e7425d88609553 0x12e425787089557))) (q (q (w 0x12e4257870c955b 0x28c620c8a30955f 0x28f642d801b1479 0x2ac613a82690421) (w 0x15cc2bb865f10b5 0x289416e89328cbf 0x2ace13d875c944b 0xa9a55ac61b0c79)) (q (w 0x186432a4a239446 0x2ae60408150956f 0x2ae13580910155 0x21ae2bd836310d5) (w 0x2aee1ef83db0a45 0x14ca55ec7330b3d 0x18043298531120e 0xfd4228838c920f)))))) (q (q (q (q (q (w 0x1cac2bf445180b6 0x5941298098957f 0xbe44c24ac182ce 0x182c4a3498590da) (w 0x2b162c186469587 0xca6192860b0651 0x1f244cbc9971375 0xc944f48982958f)) (q (w 0x1edc4bb87689307 0x26ec15889e905e6 0x16844fa4ac98f92 0xb544d54acb8c0e) (w 0x2b2c558831f067a 0xd0218fc60b0f92 0xc7e18f8acd864a 0x3dc4d681090f09))) (q (q (w 0x115c44887bf1592 0x1f2c271831f0f9a 0xd7421a431f958e 0x26b61ae839c9123) (w 0x2b26174849310f9 0x2282567c47d09d9 0x16a44fd833b0b66 0x12ec50848a1928e)) (q (w 0x94429781c8928f 0x2440b1425180ba 0x2b4e071815095a3 0x2b1c3e540838106) (w 0xbfc47382f295ab 0x2b5e56487cc91cf 0x2b66159886d0679 0x72256dc5450f89)))) (q (q (q (w 0x193a56ec24f0c1e 0x9d4459458f8b1e 0x255c25b8aa50f0a 0x2b7e3df87c90956) (w 0x24043b4849309d5 0x2b8656387cb0f92 0x2b343db8ad70ed1 0x1d3413d82b11202)) (q (w 0x2b1c3e58ae1080a 0x1d3618f87c10f92 0x6ac4c9c99310c5 0x21cc18680f7056a) (w 0xdec2a28867158f 0x2ac4481887c95af 0x2b8616e887c9207 0x1f2c145848d1205))) (q (q (w 0xc8c3de89970572 0x1e1422a86110222 0x1f2432984bb12ae 0x179408888b48f7b) (w 0x182c192866315be 0x1d3425587bd0f9a 0x144218fc31f0f82 0xce23a6c587033e)) (q (w 0xfbc29947bd9366 0x13f428843ef8a62 0x240e2ae86148f83 0x255e071806d0245) (w 0x27024edc25513b5 0x7142d58a099412 0x180c2aa86148b57 0xf961f283ec8aab))))) (q (q (q (q (w 0xce21f6c35d0a15 0x224c3e54adf84e6 0x27164e2891e95c7 0x11b6233846d0865) (w 0xd0c19e82d90339 0x2b9e30c85ce95cb 0x258a528c48d14a1 0x104427a4ae9896e)) (q (w 0x2bb60cc82a295d7 0xe8246dc60711b5 0xc0c3264aef880a 0x2bce1ff84f495e3) (w 0x192a57ac27911bd 0xa8a57bc5f50606 0x11643f54ae595ca 0x2bee039812295f3))) (q (q (w 0xd0257ec5ef1205 0x16844834aff861a 0x156430a85d5120f 0x1ac0f84b018c06) (w 0x2c1618e83389607 0x48a583c2791605 0x1ac0914b0981da 0x2c3617e88aa9617)) (q (w 0x9940f6824d0681 0xd1c1a4839c961f 0x21ee2fa887a9623 0x2c4e2078081015d) (w 0x2c5603580710689 0x10c258bc0e50299 0x9ec0574b19891a 0x2c760d581d89637)))) (q (q (q (w 0xaec15a828b0339 0x1ee40df81ef03e2 0x1fec2a285510fee 0x2c5414682ba963f) (w 0x15443fb87b9037e 0x183c3fb4b158a8a 0x44422287ea9643 0x2c8e1a5834901ee)) (q (w 0x10d4592c0c50245 0xd1c1a58b1100be 0x2c5658a8b1e9623 0xafa58fcb110fcd) (w 0x15145884b278c22 0x17d43138ac49623 0x148c120859e958b 0x3f434d87230a4e))) (q (q (w 0xd242228441096e 0x34004834b074a 0x1fac47a8545069a 0x1f9c22e84550fde) (w 0x261a583491622 0xcd444c85e50cc5 0xe960d58526801b 0x20243c485a111e5)) (q (w 0x183c25584b5096e 0x1e22391c7f70882 0x12dc07b81ab112a 0x110422285271012) (w 0xd341a5834911ea 0x17b430a47898a82 0x226619282b4912b 0x1c8a479c1bf0575))))))) (q (q (q (q (q (q (w 0x11543f787eb0012 0x20041a5834908ba 0x2c8458a400988be 0x22391c53d0a8a) (w 0x1e243fb40099646 0x240c44a87f30ab2 0x1fbc52888050bda 0x181400487e708c2)) (q (w 0x1f9e2ac88948f13 0x2c7a3c4c78915f1 0x1e2440087230012 0x17f415440099646) (w 0x36c1544723850a 0x6923c4c5fd0332 0x4d406147eb8456 0x1fde0cc8722826b))) (q (q (w 0x6400a801b0e6d 0xa1c1524801902e 0x98c45449038332 0x6ec13281f09153) (w 0x294630782b684cb 0x14c257cc4170889 0x119c1d44b118c0e 0x9040da4b158792)) (q (w 0x1ff20dac5230a4e 0x34c33d4b1f89fa 0x12344994b218196 0x108c070867c9267) (w 0x19f64368ac281c3 0x25a561c2d30421 0x223c15a80530212 0x25e3f6829a80a7)))) (q (q (q (w 0x19023f6c2e911c1 0x5bc27848e185ce 0xfec2294b23880a 0x2c7a594c0990712) (w 0x8743224b1f8aae 0x25b2595c2e70532 0xcf417988e70bca 0x275a473c60b064a)) (q (w 0xdec293496d81d2 0x2cbe0bf817b165b 0xa9c16e88bf0875 0x2472598c5ff01da) (w 0xac2079c5ff01e6 0x1ebc4cb491d8f5e 0x40c39047b38f66 0x12ac3324b33821a))) (q (q (w 0x26560e28994966b 0x258a489c47d1225 0x12ec4b14b37891e 0x110a59cc48f12c7) (w 0xdec446489d913a 0x1ea259dc4b5111b 0xf1c1cd4b3d88b2 0x2d0623e84ea967f)) (q (w 0xdba59ac5931669 0x12d432a4b4387aa 0x123443c4b458c32 0xd742a58a24968f) (w 0x17f41788902944b 0x2d261c984ea9207 0x2b64159896b12d1 0xa7c174876692d7))))) (q (q (q (q (w 0x5e40be80c501ce 0x234a56cc91d0f46 0xfdc1c64b4b864a 0x4345854b4d8a66) (w 0x1c41468720969f 0x6fc5a781230576 0x156c0f847218c1e 0x21cc3d681bf04f2)) (q (w 0x4240388783096e 0x2cba3c1c0f71666 0x1e0c3d54b2f8a8a 0x1eb4390878388ba) (w 0x1e8c16087a1165e 0x1ec2599cad9123a 0x1e9c5998b5188be 0x1e842a881d69667))) (q (q (w 0x5ec091872100be 0x19c130417b82f2 0x7dc2a88a67145a 0x1e0c3d041f783f6) (w 0x2cbc3d6817b03ee 0x35c34886db16a2 0x2ccc14e829905d2 0x5e4005800515b2)) (q (w 0x5f448e87a30f4e 0x2e5a687fc800b 0x1ed20bdc37312cd 0x239c3b341f795ce) (w 0x1420b87af13fa 0x5f40fb891d0f46 0x16002841702fe 0x118a0bfc3030679)))) (q (q (q (w 0x7ee21581f7887a 0x173a002c0050f65 0x183c4ca47218c3e 0x111c4d8889c8f07) (w 0xad415b80f70bce 0x241a3d3c4b50c1e 0x1459e47ad8ab2 0x231e16e88c6920f)) (q (w 0x19f24b3c03b06dd 0x281a33ec58b0b42 0xc0c4604995884e 0x2b2422b87aa9183) (w 0x1e8413c899d0ece 0x143d487af0582 0x1ec43d9891d0f46 0x1ebc48047a1920e))) (q (q (w 0x1e8414c82e90ece 0x24743d1817902fa 0xa2c55841798f66 0xc9408883410572) (w 0x5e43da86090f5e 0x22d2002c0050f52 0x5f60888179864a 0x1c2a387c34d0e1d)) (q (w 0xd341de470b869a 0xd361a684fa877b 0xfba27dc53f1345 0x180433143ef8c06) (w 0x9962ad82648ecf 0x2c523d0c2fb162d 0x14fc53647a38ad2 0x1eae24a886a8f53)))))) (q (q (q (q (q (w 0x28a23d7c60b14ad 0x183c2d547b18bf2 0x1ece3068b288b57 0x14d629a85dd0a71) (w 0x1e2229cc60115f9 0xccc2d546018512 0x11fc24583a88667 0x127627c849c8b57)) (q (w 0x1f423c4c55115b5 0x1ed63f4890f118e 0x2252435c417121d 0xf5432648958ac6) (w 0x22d63058a6087ab 0xb43f8806b06a5 0xdec29148c78bd2 0x287a48ec4f9120f))) (q (q (w 0x281e220839b082a 0x10ca50fc8411511 0x270c3ce4a298b92 0x7ba4e1c7e310c2) (w 0x1cfa516c06b037a 0x1f3252bc10f020a 0x2d242934a618a9a 0x118c2298a290956)) (q (w 0x3d2533c4370c26 0x132a544c0170022 0x2b6e3718ad98e3e 0x2c5624a891b0861) (w 0x14335868d01a9 0x2ca610a8190962f 0x13ca597c25f080d 0x124c2028b3382e2)))) (q (q (q (w 0x3ce14280f2967b 0xee41a784a90875 0xdc421d4b4d875a 0x12ec25b882c96a3) (w 0x1e3c25a879e96a7 0x209c4b54b5596a6 0x1dda5a9cb53096e 0x1dc44b4887304ca)) (q (w 0x2d4c50882fb0ef6 0x25ac43e879e96af 0x2d5c3b287990926 0x2d325abc2fb05ba) (w 0xbf42ff810d0206 0x2d6607680f305f6 0x20ac4278b5310e5 0x2c0c2ad8b570f3a))) (q (q (w 0xd4c083805904f2 0x11540798b590846 0x16608f80f705fa 0x17a4581cb0b1699) (w 0x17fc30081990552 0xbec17e80f301da 0xa245814b0b80b2 0x3b42ff82a90bd2)) (q (w 0x2c0e17d82fd01e6 0x10ec21188c70245 0xec41dd83710952 0xbec17e80ed0bfe) (w 0xebc23b8b5086e3 0x4de21180e1026e 0x4da1d7c0591611 0x231c5a641378bfe))))) (q (q (q (q (w 0x4da254c0ed0bfe 0xebc03584a913f2 0x2c2c58183711152 0xbf417882fb00b2) (w 0x16607980ed05f2 0x22aa079cb5509dd 0x22a41a1405980b2 0x3b42ff82a7050e)) (q (w 0x26da09bc059106a 0x20d409b82f11152 0x268c417405980b2 0x5c43b2413786f6) (w 0x5bc3a442878e96 0x23ca143c28702da 0x1d421b8c5d90ba2 0x1d7400c80150036))) (q (q (w 0x94c1178ac2875f 0x59c0b2814b029a 0x187c25e86548953 0x13c41e084ee918f) (w 0x264600289909347 0x19aa477c00511dd 0x14007466b800a 0x19be002866e801f)) (q (w 0x19ea476c00511d9 0x14338467b800a 0x19de00286768ce3 0x1b4a368c0050da1) (w 0x1436646d3800a 0x19d600286748d9b 0x80a364c0050d91 0x144054203800a)))) (q (q (q (w 0x22be00288ae9017 0x25a36ac0050da9 0x145904097800a 0x26de20088ae800b) (w 0x2b0e22f84551051 0xd6e457835b0a0d 0x200a581c4591019 0x1b42584c0d901c6)) (q (w 0x22c0b04b0b8cee 0x184c5618b029643 0x2d3628c82ba9607 0x1efe41081890f7d) (w 0x1af25a8c4050ec1 0x1d120c7c18f0cee 0x20d400d80150032 0x2d5e33d83a896a7))) (q (q (w 0xf525acc2f30685 0x18a425343d387a6 0x23421eac6490c9a 0x248c29a44a78bca) (w 0x234608882b88c53 0x63a5adc5e90bbe 0x63e14c829b004a 0x171c30c829b0fc9)) (q (w 0x165c2944b5d8c82 0x14385837d0366 0x6ce45783a90e1a 0x2d7e26183750881) (w 0xdec1be80050779 0x229633788a496c3 0x23b25b1c0b1162d 0xd7c27984330802))))))))) (q (q (q (q (q (q (q (q (w 0x12b438648ed86b2 0x8ec2ce4b658966 0x1ffc0dc88f896cf 0x3444a947ff856a) (w 0x182432f48f98932 0x2d5a5b4c015147a 0x183c4794b6b86b2 0x15cc2ac83ee91e7)) (q (w 0x118441a4b6d8aea 0x10da5b6cb6d16df 0x12843bd8b7181a2 0xd742b8864d08fa) (w 0x76c0338ab296e7 0x624160854b04b6 0x2dd60df853a9567 0x19225bbc2790f91))) (q (q (w 0x2de62b885770bea 0x15d42b98b1d0a65 0x143c4b38510963b 0x2dee2ba85710762) (w 0x16dc2a98a33143d 0xebc209840500ce 0x15c42b987c904f6 0xeec1d883b716a6)) (q (w 0x28ce192885a8b6f 0x2dda2dbc2790b6d 0x214c2db8b7d8aa2 0x193442b45b796da) (w 0x2dfe2b8847d091a 0xc8c42d8b5510cd 0x2e0621e830d064a 0x19225c1c4b510cd)))) (q (q (q (w 0x2e162b885770bee 0x16da5c3c0510719 0x2de440b8a1f16e6 0xec42bb86490bee) (w 0xcdc2b883bb076e 0x19c2e88b1c8b6f 0x9ec2a983af16f6 0xeec1db83b104b6)) (q (w 0x2df42158ab31082 0x214c13c87c90582 0x2e045a94ab396da 0x115422e8b1d904e) (w 0x2db61dd83b70762 0x76a5b9c5530a65 0x2db440b4b898312 0x16de2db88571566))) (q (q (w 0x2ace2ff80ed1179 0x22f430784390bd5 0x17fc2ba8577050a 0x10e619b85b70fbe) (w 0x15cc0e3898f0a75 0x2f437e4b6d8aea 0x15dc51182a70bd6 0x3943bd4a238aea)) (q (w 0x115c5504b8b92ea 0x219c25d84c7106a 0xeec1db83b1171b 0xc94191885b0f32) (w 0x2db451185f910ae 0x16dc3ef8337061a 0x2db60628b8a9447 0x1924153882710ae))))) (q (q (q (q (w 0x15dc51185d10c1a 0x16dc3ef83370ae2 0x1f7c1428439102e 0x269c40b44398b6e) (w 0x44455045b788be 0x288e08882ba934f 0x15c42bb85f90c91 0x3b45b688168c93)) (q (w 0x197c19584de96db 0x40c08686fc8cbf 0x117458e88569717 0xedc1d88b8508aa) (w 0xc8c3cc4b1d8776 0xc9442d8441098e 0x2c7440b841706f6 0x15cc13d8672963b))) (q (q (w 0x19ce2b883b70762 0xec458e8aa108ae 0x212c19b83bb076e 0x151c5bb4b1d8872) (w 0x2de45c6885696ef 0xc8c42d87990aca 0xedc1d88613064a 0x21aa2b2c30d0776)) (q (w 0x2d4c4138a1f16fe 0x118422c855d102e 0x9e42b2885308be 0xcdc1dd83b70762) (w 0x2dea21ccb1d0872 0x17bc2ae867308b6 0x5c424784f288b7 0xec41db8b530ef6)))) (q (q (q (w 0x23ba2b2c8170776 0x171c30e81d91656 0x254c32080d30196 0x1f7c42b82c1091a) (w 0xcf416e82fb0606 0x1fec2b388170aca 0xedc5a9840500ce 0x262a2b2c3bb0762)) (q (w 0xb040ed83a10302 0x2cca339c5750ae2 0x3c44c3877b0926 0x19cc3ef820d1566) (w 0x15944298067080a 0xeec1db83b116a6 0xdec4d3456590a6 0x145c1ab82b5073a))) (q (q (w 0x76c0ec81810356 0x15c41dd83b70762 0x159408e80670aea 0xebc3e4843904b6) (w 0xec41dd83b704f6 0x159622d885316ee 0x19c0ec81ab056d 0x17642fe87df0582)) (q (w 0x214c5bb85650ba2 0x96c13d83af08b6 0x10e41dd83b70762 0x2a3222dc8410f92) (w 0x182c33045658222 0x19ce2bb85730872 0xd7447f8a8d0fbd 0x10e40888455102e)))))) (q (q (q (q (q (w 0x2a8422d87c909f2 0x23fe1d883b70776 0x254e15b89a90571 0x215a4c5c1110569) (w 0xa1453a82a916da 0x25745988816934f 0xec4be82dd130e 0x19443bd89a7034e)) (q (w 0xa144d585d10bbe 0x146c21c820d0412 0x19cc42d845b09fe 0x27343cc403b91fe) (w 0x6ac15a80f70212 0x150c21c825b03a6 0x62447f867310b6 0x1f7c3e482c108b6))) (q (q (w 0x3dc2db403b8076 0x23fc4a5845a834f 0x214c0d382b50356 0x9e447f84390076) (w 0x215c4c386488077 0x181c33041a7841a 0x16de3698a9c88b7 0x177e15f83731289)) (q (w 0x192623083ef16a5 0x15c42bb85ed0c8d 0x287c0338b888ce7 0xedc1d8853d0aa6) (w 0x174428848ff8776 0x6040c485331082 0x19c0ec81db0356 0xebc2b8825b16fa)))) (q (q (q (w 0x9e43e482c104f6 0xec425864910a6 0xec41db83bb0aea 0x107c2e746498ae6) (w 0x9ec47f83ae928b 0xeec1db83b104b6 0x216a47fc03b1096 0x111c25584c70cd2)) (q (w 0x269e071812292fb 0x22e637e8b8b1171 0x23fe42982c111fd 0x23fc01d85591095) (w 0x192613c86490f92 0x131c08e8b2316a5 0x116c033885b03b2 0x15dc12d827b075e))) (q (q (w 0xeec1db83b10ae6 0x1e6408888270356 0x1f2430782bd0212 0xa1452881bf0a7a) (w 0x212c21c86490fbe 0xdcc4be43af8076 0x209c3cc83af0a62 0xaf407b81110212)) (q (w 0x15d42b985770c1e 0x1f7c01d884b0872 0x3a437e403b8c92 0x47418f43af81b6) (w 0x192622a88168873 0x191a47fc35d1081 0x17de2b885770bee 0x15d42b9860f16e9))))) (q (q (q (q (w 0x26a608482b492fb 0x273610d821f0a11 0xad253ac10b0245 0x19cc42b4a9d8232) (w 0x2ace2ec82b68ce7 0x2c7613f828111dd 0x19ca4c9c37b1325 0x1bf2339c47d091a)) (q (w 0x121431e4b3381b2 0x78c0e44b6d8c36 0x1b4c39e41e3809e 0x2dde02e838e96eb) (w 0x2de622b837b104d 0x16e25bec6190c7d 0x2dfe2b885730076 0x21aa5c2c1810541))) (q (q (w 0x117c41388170ce6 0x2102339cb6f08b2 0x15765bf86730aba 0x1dea339c3231539) (w 0x12d42754a9d8926 0x2e260c4829896df 0x250a5c5c057071d 0x250e2b985770c16)) (q (w 0x2b5a5c6c48d1449 0x2a7443e4ad7896a 0xa6254ec2dd05f6 0x165432a4b8f84fe) (w 0x12145514b918972 0x19d43954aa386ba 0x297e52f84069727 0x108c146811312b5)))) (q (q (q (w 0x62c1b2850a8227 0x6c41c284fa92b7 0x1dec181864e972b 0x2e5e31088ae8c9f) (w 0x2e6630d84670c79 0x2e6e30e82e10c7d 0x145a24fc49f0bed 0x17de42088a30bfa)) (q (w 0x15cc2bb865f0cc1 0x216c30583bb076e 0x49e09382d08cbf 0x145a168c48b09e5) (w 0x2e762ba85710bea 0x17da4bec97d1095 0xc8c1a045f786ae 0x15dc3058a48973f))) (q (q (w 0x105c58a4a498ae6 0x2e8e01d83409743 0x115c41349cf939e 0x2bfa5d3c9cf174b) (w 0x2e9c0d34aff8076 0x19ec1f183a8974f 0xa41e284870cba 0xa8421984410b8e)) (q (w 0x233c07d80f90536 0x159c263841710d2 0x1e645d280d10ff6 0xc34191877b05ba) (w 0xec1a088df0686 0x127c40b8ba70fbe 0x127c4e78856893f 0x25f224fc835174a))))))) (q (q (q (q (q (q (w 0x1e6232ec37316f2 0x205c01d8b9f133e 0x2e9421c865d08ba 0x26f224fc835093e) (w 0x216a32ec35d082e 0x2dfa24fc49f1286 0x18cc0d348358a7a 0x250e1ae87e8834f)) (q (w 0x220a4bec5c30a49 0x183c15c88b912ae 0xad402980550392 0xc8c084816902ce) (w 0x220e1dd83b7041a 0x220a4cfc067073d 0xeec1db84e309ba 0x13c226ec49f087a))) (q (q (w 0x237c1ff877b02da 0x2e8c5c088570b7a 0x15c42b984dd0f32 0x127c42d84b50076) (w 0x212c2ad85b889bb 0x15cc57f886f10c6 0x216c25a803b0ae2 0x197a26ec4dd093e)) (q (w 0x194c24f843d09c6 0x90c29244dd89ba 0xbc1b745b9847a 0xbe1d8812308aa) (w 0x6040c488410a2e 0x15c414d8299018a 0x176426e88270aea 0x2a3415c87df04fa)))) (q (q (q (w 0x137441381110c22 0x5b43cc465f8f92 0x2504304866909b6 0x205c54e877b10b6) (w 0xce422a898705f6 0xec10685730aee 0x15ce26e8827093e 0x25863cc89610ef5)) (q (w 0x1f7a4dec30d0cbd 0x1f244de82c10aca 0x1374413855d10a6 0x17dc4994565861a) (w 0x205c19c8987171a 0x15c4107820d00b2 0x1574429803b0aea 0x1594186849f09c6))) (q (q (w 0x34459189608bef 0x205c3ae80990dfa 0x1154038807300d6 0x127c1db820d0246) (w 0x2bec3ae4099818a 0x123c327885692c3 0x205c533847d091a 0x15dc04c8b7708aa)) (q (w 0x127c2718571076e 0xae42ec81ab16b6 0xad40df884b0c22 0xc3426e88270222) (w 0x214c2b285f70fbe 0x219c42b45658aba 0x159419281a710b6 0x123432041a78ae6))))) (q (q (q (q (w 0x123c4e888a28ae7 0x394090877b03d6 0xec107820d018a 0x23fc1d0420d893e) (w 0x1d7437e84050c02 0x17c038807300d6 0xbc5ce4577893e 0x3140c081891082)) (q (w 0x215c49e829b0532 0x197c192885b10ce 0xb042b284dd104e 0x214c0d387df0f92) (w 0x137441381110aba 0x24f451982b88abb 0x2c8c4b045f784fa 0x264327c3230f32))) (q (q (w 0x274204cc49f018a 0x1dec40b8841091e 0xe407180eb0a2e 0xae40de85d91172) (w 0x127c2ba8571056a 0xc44ca465f8c22 0x28545bb80a708a6 0x1d7403981eb037e)) (q (w 0xc8c27087991646 0xeec1db865f064a 0x184424f84e30076 0x22e403881228cbf) (w 0x193c30882b5037a 0x26414f81810cbe 0x209c30885f7093e 0x69c3ef856509ba)))) (q (q (q (w 0x137441381110aba 0xb7401d83428133 0x12ec42d40998132 0x15761ae8896834f) (w 0x1e622b2c0e31665 0x292444181a7834e 0x17de04c84ab093e 0x69a2bbc5770245)) (q (w 0x12ac24f8a49022e 0x159604c8565034f 0x17445bd81e90a2d 0xdcc1ae84531082) (w 0x1014213839f0742 0x1cc035875d0dfa 0xbc091805f00e2 0x209c2ba85710aca))) (q (q (w 0x10ac04c84ab09ba 0xa1a017c5f7093e 0x23b402a89f702ca 0xec3fd8567041a) (w 0x10dc2fb80990956 0x127c3bd848f018a 0x3a404383af007a 0x36c09c82090762)) (q (w 0x15dc01783bb041e 0x6fc1c7403b8bee 0x105419189a908a6 0x216c25d88fd0f32) (w 0x209c1db86111492 0x127c04c84ab09ba 0x1f7c017877b0bee 0x17dc04c81a70076)))))) (q (q (q (q (q (w 0xbe26e88270c92 0x41437e84ab16d1 0xeec1d883b7021e 0x127c04c87990976) (w 0x1374413802f0216 0xee0698670805f 0x2d8a017c835005d 0x21a422080998092)) (q (w 0x76a0b2c009082e 0x22d20d3c0210316 0xf8422241e989aa 0x80436585ce8413) (w 0xf8c55b420d8ade 0xebe2618441041f 0xec6372871b0935 0x1902106c56d0419))) (q (q (w 0xea21dbc4850c36 0x127e33d83bb9546 0x1e021b1c3630861 0x278c42844d593e2) (w 0xbf418c888b09bb 0xb2c36745658bf2 0x13764f884dc8acf 0x75c0ed8235036d)) (q (w 0x111407b85648ae3 0x15961f084c3098a 0x1ec22bac04b03ad 0x7e4367457785fa) (w 0x187431f45f78322 0x7640fa81b68c3b 0x7d62b88b290322 0x1e72324c2fd0685)))) (q (q (q (w 0x1b1c2b8464f941a 0x15ac29083e30752 0x189631285ce8cbf 0x19dc35f86bd03e9) (w 0x2ca40ec46e58cde 0x182c42846fd83ae 0x1f9238dc2bb0c1e 0x1e1c3f187d703d2)) (q (w 0xbbc10186ea83d3 0x29e41f188ae8407 0x1b3a375c349156e 0xbfc197475d8cee) (w 0x2e841d4432f9532 0x1dee25e84c30c32 0xf9c35f85230ae1 0x76c11a88af0d92))) (q (q (w 0x90c375479983ae 0x199a375cab710ce 0x15dc41c47b18aee 0x39417d898c8f93) (w 0x22423fdc7730fbf 0x1b040fa4817882e 0x209e370870d0d6a 0x7d2183c0e5060d)) (q (w 0xd341de86b50d8e 0x173c2348826906b 0x209e37280b7106a 0x21061af837516ad) (w 0x212e41c82fd1159 0x105c1af8375104d 0x22341cb8049078a 0x209e43484170882))))) (q (q (q (q (w 0xaec43085db1161 0x1f92429c28513e2 0x209a429c8531132 0xbec57248278012) (w 0xbc26a80e50f42 0x1f944c1876a89ab 0x10d226ac02f09aa 0x205c20b8433104e)) (q (w 0xcf4315819c8f43 0xbf44588649054a 0x19443bc897f10aa 0x20fc2e785fd04fa) (w 0x1e842b7856d0fba 0x105c219847d102e 0x6bc45742a5805e 0xc1c3c0462b8702))) (q (q (w 0x192616485ce860f 0x1e023d0c3250571 0x205e3ef877f1126 0x1f643b5862715ed) (w 0x12643e448278fca 0x1f2623e87df0ee6 0x1dcc23e84991095 0x212e14285fd0ca2)) (q (w 0x1f943b5832502fd 0x21820bfc8170fc6 0xbc4ef485793e2 0x220e0e3853690b7) (w 0x222e215861303ed 0x222a448c10d0039 0xae2152c2a5023a 0x225e2ed8617151e)))) (q (q (q (w 0xae418d83210421 0x125c5ab48a3805e 0x2a1a45cc0cf090e 0x940ed48ed8042) (w 0x15b42e748ff8042 0xbf44dc49618ade 0x22f24c1c41712ff 0x29bc3bf87df0bfa)) (q (w 0x121432f8ab68fbf 0x31400487df092a 0x940eb804908fa 0xa3c15281650042) (w 0x260c43484170882 0x197e14782a5085e 0x25fe20b842f12fd 0x25fc42a83751171))) (q (q (w 0x1104024865f0932 0x2420b88690162 0x1f2232fc28f054a 0x197e32f811d1096) (w 0xab23e4c25d0d99 0x212e14782a5018a 0x7344bfc37b0ae1 0x141447d8666839b)) (q (w 0x7340eb86fd09fe 0x10c407b812300be 0x21a420b84410092 0x25743918666839b) (w 0x76c0c082a305ba 0x73407b812300be 0x19bc35f8431051e 0x110402486770d7a)))))))) (q (q (q (q (q (q (q (w 0x7360048869082e 0x14162b488fb10a9 0x1245b1884b0399 0x2c42188441004e) (w 0x314004841710d2 0x73632f828f054a 0x3dc45e85d10579 0x219c43482dd061a)) (q (w 0x474156883910fa 0xa94062865f039a 0x85c15041cd851e 0x1884521465f8306) (w 0x197c52986cc9097 0xf8c30f83a89307 0x76a4c6c65b0cb2 0xc443668183072e))) (q (q (w 0x260e4258983131a 0xbba4cac21903b5 0x26e628687e9043e 0xd644208b610e41) (w 0x1c86065841706ba 0x26f6013835d0dc9 0xa844e7c21f0b01 0x260a4efc1890f76)) (q (w 0x19c42198435078a 0x105c22080490cf6 0x12400488a510d2 0x260e43484170882) (w 0xb744ddc02f1375 0x265e01789969467 0x1afc521c39712fd 0x127c3724a498cde)))) (q (q (q (w 0x6ac0eb837b004a 0x1f7409182b500be 0x2c5418683e3018a 0x2c430c8867156e) (w 0x73400482a50fc6 0x105c220804901ee 0x1baa24fc99710d2 0x762372c48505c2)) (q (w 0xad412d81ab072e 0x1b943ce83230672 0xa0407c829b05ba 0xf14220886901ee) (w 0x1b9620b8433086a 0x1bae2b58ab710a9 0x18ac55b848705dd 0x1b0437385710a42))) (q (q (w 0x8d432f86cd0cea 0xa840eb81db04fe 0x1240c38023053a 0x10d41e288690882) (w 0x1b92529c4170866 0x260c140829d0306 0x1b96375800914a6 0x173c1e0861f0e19)) (q (w 0x1c845b084310742 0x105c091805f06ea 0x34c0658671018a 0x3dc0c482950012) (w 0x110437280490dd6 0x25fa375c41710d2 0x1afc375812300be 0x31406980cb0cde))))) (q (q (q (q (w 0x12407b80090dca 0x127c43484170882 0xb043eb449f932e 0x7360e6849f023a) (w 0x2504067816d1149 0x15c224fc0b10012 0x75c366862b0d82 0x188416186588c57)) (q (w 0x1bae3ef87e28dcb 0x184c0e684e308c5 0x1e920e6c43d0856 0x211c3ba883d0cfa) (w 0x160c4f7467d805e 0x2c4233ec3570cfa 0x1e962a985a109fa 0x2584305827d0f41))) (q (q (w 0x5e443047df90b2 0x12142e7827d0cfa 0x21043878469090e 0x61c0c4867706f6) (w 0x11f400484170302 0x292421a467d878a 0x21a420b84410092 0x1214177497f8582)) (q (w 0x19d431586e7090e 0x75c0ed865f046a 0xa8413f897f0046 0x3dc004867d053a) (w 0x1242198435078a 0xb0443484170882 0x1c641ba86e08cbf 0xd3233ec3c50936)))) (q (q (q (w 0x173c17786e706f6 0x1c6620b8469090a 0xdec4bfc7090e1d 0x29262e7898386ea) (w 0x19f61e2867d0c72 0x6dc050826103b1 0x1b1c03c808d02ea 0x1a0c34486b10db2)) (q (w 0xe4c387870b077a 0x173c0fe837b072e 0x19f41d384690e32 0x2361e28009082e) (w 0xdd44c187090c49 0x27f424382df0c4b 0xa6c0c48183011a 0xc14080f9053a))) (q (q (w 0x10d41e280090cbe 0x105c22080490866 0x3dc3ef82c110d2 0x73420b82a510d2) (w 0x197e30582be811b 0x1a0e24a84850e19 0x1de2344c25f0f91 0x1b66017885911ce)) (q (w 0x1c6641784a10ee9 0x145c27e82f70eed 0xbc2fa858310f6 0xbc47387748f93) (w 0x294e0bb8b208fbf 0x6da533c2e1171d 0xb260fe82c91506 0x26f61bd83971379)))))) (q (q (q (q (q (w 0x294a541c1ab10a5 0xb341e083a100ce 0x1c4c167849b03fa 0x582166c71d08d2) (w 0x582167c23d047e 0xb3c0e98239046e 0x11a418a8b2088d3 0xc54235812a862b)) (q (w 0xa542b8806702ee 0x1a0c16685cf04fe 0x11041ba837b16c2 0x1a1c37a8005082e) (w 0x1afc33886ad0d4a 0x1b6400480d30cde 0x582095c42f01a2 0x1a2411c823702ee))) (q (q (w 0x8de050826082c3 0xb3c0bb81570145 0x2294160812a8147 0x12400480b101a6) (w 0x4ae43484170882 0x1b340b080a303b1 0x1e42e784710c46 0x290c4208183052a)) (q (w 0xe5c1c98b6106b2 0x19fc45280d1082e 0x19bc35f86710d5a 0x24058804901a6) (w 0x1b64160812b0862 0x34443484170882 0x7f41618a528147 0x126c4dc806708d6)))) (q (q (q (w 0x250c341857114ee 0xdd41bd835d121e 0x1ab43438009082e 0x1b6405181890dd2) (w 0x19c4337871d0d7e 0x3440698005114a 0x2c40e680090582 0x105c2208049011a)) (q (w 0x22e421840a390d2 0x4ae20b8375137a 0x4aa0abc1d1046d 0x240b2800f041a) (w 0x105c22080490162 0x1b1c0db412b90d2 0x5861ba837b0752 0x9c218847d09a9))) (q (q (w 0x2340e6812b019e 0x28c434841701ee 0x20ec4f887d6811b 0x3dc051808d023a) (w 0x1d92046c1cd10d2 0x1912051c79d0942 0x224c41c412b878e 0x10c20b2c83b0fae)) (q (w 0x192414d420d9692 0x260c42082810c4a 0x181c3d04239882e 0x21644b0884904fa) (w 0x1411c8434859b 0x105c23f848b0b56 0x24166820d06ea 0x21a4220804901ee))))) (q (q (q (q (w 0xb3620b82c110c6 0x1104166848d0419 0x83604681cd082e 0x1f943ec8ac50fc5) (w 0xb3e4498306859b 0x123424786eb104e 0x31404681cd08fa 0x1102106c20d054a)) (q (w 0x23420b84311692 0x9c04c420d841a 0x105c43484310882 0xab43f240998012) (w 0x1104024849e860f 0x26604c841710d2 0x9fc33886e905dd 0x12341b2821f0502))) (q (q (w 0x10d43dd829d0542 0x23f416080090866 0x273c3f443158312 0x1cc4245842f0fa2) (w 0x12418a8009000a 0xb0420b844110d2 0xbc4808780862b 0x23418a890e8727)) (q (w 0x243a18ac20d082e 0x23420b8315091a 0x261c1514315841a 0x11f4247817e88d3) (w 0xc1e183886082ff 0x2340e6817f0131 0xc54152820d09fe 0x5fc246809882ff)))) (q (q (q (w 0x2360468315054a 0x13d43b083ff133d 0xdf411c409995d6 0x73645a879282ff) (w 0x1540e4420d958a 0x17942d485a10cbe 0x8e630586630cca 0x22b416e8b8513dd)) (q (w 0xbdc32642a58b06 0x23ac27a85a90b62 0x20bc3ba87190c16 0xdf44204315805e) (w 0x148c3e4446b86b2 0x16f427b85930b52 0x96c0c083ff0a2e 0xfc0ec81d7073e))) (q (q (w 0x2421f88a5008e 0x10fe2c185f50c4e 0xdcc23587a51091 0x105c21f8445134a) (w 0x1221fc3570012 0x11ac1d4844501f6 0x12fc065841706b2 0x8e40b44471898a)) (q (w 0x24ba11cc109066a 0x2bac27a876107fe 0x1e74238843108fa 0x215425584170472) (w 0x126e0218574866b 0xea400280fb088a 0x127e20b84c5097e 0xb0420b835d0f69))))))) (q (q (q (q (q (q (w 0x11c01f81d689ef 0xd8a24dc49b088a 0x2621b1c3a914ee 0x265c42a883902fe) (w 0x83442340998012 0x8e43ce417f854a 0x12dc0bf8861054b 0x11f41ab83c50132)) (q (w 0x105c219843508da 0x182c51340998956 0x2423883190726 0x5fe06886d90956) (w 0x21842bac3351071 0xc520bfc00902fe 0x10c423e8575158a 0x12ac004841702fe))) (q (q (w 0x10c20bfc0d10726 0x8340e6847d087e 0x12b415284ab082e 0x32c1c9817f096e) (w 0x12ac04c80d101a6 0x102402981688133 0x13d419181090822 0x11f44cb88390f3a)) (q (w 0x24043bf417f8866 0x131c0bf80d1132e 0x12ac20b8099096a 0x19c43964099805e) (w 0x29dc1b2828113be 0x6242198435053a 0x8e425b879c82ff 0xe4c27b83351072)))) (q (q (q (w 0x126c0bf80d10956 0xb0404680990312 0xd8a0e6c4170012 0x140e684bd0986) (w 0x624531849b02fe 0x23400484170132 0xcc3f540998582 0x7361928a2682ff)) (q (w 0x239c3bf420d8c16 0x211a152c02f10c2 0x18c1cf43158fbe 0x60c17282a0866b) (w 0x1e8c140867a85cb 0x10d43dd829d06ca 0x11121b1c1890866 0xf84208c4c5114a))) (q (q (w 0xa741b183650502 0x6240048417086a 0xd962d0845a86c7 0x1b642638313048d) (w 0xea20ffc1ff0ad6 0x1bdc0ff88410822 0xa0413f800f0cf6 0x14a2208c009082e)) (q (w 0x3e40d784cb1322 0x22bc33d870b0e3e 0x10fe1d4870d0dc6 0xef429481cf073d) (w 0x7440e7824489ef 0x1bec3698317073e 0xf9c26184c509ee 0x111421f83dd07d2))))) (q (q (q (q (w 0xb8431c867d0b9e 0x258414e829b0306 0x125424689fd0822 0xb0421a846d0866) (w 0x101a0e7c4170012 0x6b41cf81d904ba 0x22bc1be80630e2e 0x18cc52241ad8dc6)) (q (w 0x111401f839e83a3 0x10461f0840787ba 0x9fc14881d1035a 0xb0424d81830012) (w 0x19f420381ac83a3 0x7444b0829b05c2 0x27f40e7849b0306 0x11b42198495091a))) (q (q (w 0x105c00482c1086a 0x1b645158246835b 0x18ac3cc41cf8ad6 0xb9c12d8235039e) (w 0x76c2e5827f05ba 0x8c14e82a103ae 0x12540d68001030e 0x24219843508da)) (q (w 0x6b620b82c113fa 0x127c4528a430889 0x10bc3218569078e 0x19bc35f82930b8e) (w 0x34c20b82950936 0x8220e7c0090196 0x19c424f8683114a 0x32c06984170936)))) (q (q (q (w 0x7fc0e8c4950012 0x3c37b81cf0862 0x2413f82950936 0x34c20b82c113fa) (w 0x173a0e7c1ad0196 0x11142358b6108de 0x34c0048471114a 0x7fe20b89610196)) (q (w 0x181c27e85a116e5 0x182c19286628523 0x6b40e781fe880f 0x1b8c2388ad883ff) (w 0x105c4b080090822 0xa5c43e83b70256 0x73c21781ff0936 0xb0404c81ad082e))) (q (q (w 0xf1c54d443f811a 0x10fc25984ad0c8a 0x7fc24d8183052e 0x25840d68009085e) (w 0xb040468099039e 0x3f422241ff882e 0x1a6c1f084c5087f 0x105c002800f0752)) (q (w 0x3e06580d30012 0x127e1be80630739 0x3a093c317024d 0x10c42338495093e) (w 0x6b40e7896103fe 0x6b620b8099011a 0x126c1b181d1121d 0x105c0d6818914c6)))))) (q (q (q (q (q (w 0x26604c82c1011a 0x11144d2839703e9 0x73e33d80b7035b 0x74642989c111b9) (w 0x15c40eb85211529 0x10fc00487090d8a 0x1a6423e81d1098e 0x75c0d580090dc6)) (q (w 0xa401186cf0ace 0x1b140e7801f0006 0x2438483a90d7a 0x10d41e2846d04fa) (w 0x15c20e7c4170866 0x1a6c01480230d86 0x148c05b80fd114a 0xf841f384c5088a))) (q (q (w 0x10d42e58009039e 0x1af42fb41cf882e 0xf841ee833483ff 0x424d81ff0e12) (w 0x11b41e281cf000e 0x2420b8433086a 0x270c16782cc839f 0x23425b84b5091e)) (q (w 0x1d120ffc47d0132 0x25402942cd821a 0x1e441918169011e 0x20ec3a284c7021a) (w 0x1f5c156889301b6 0x12ac23e81ff1072 0x21e408e8099011a 0x26441787d712da)))) (q (q (q (w 0x7fc43c4095823a 0x2340e7809503ff 0x1e5a0e7c27d0132 0x191c263885b0212) (w 0x22b42c18859060a 0xbc2fc84ab0f5e 0x215420b843308fa 0x26404687dd107e)) (q (w 0x3e405c41cf839e 0x11c2224125824a 0xdf4167c0630dfa 0x420887090d7a) (w 0x22c40e687e4860b 0x1f8a0e6c5e50bc2 0x6ac0e881cd050a 0x7c014802303ae))) (q (q (w 0x2426581250cf6 0x176c15c41cd8956 0x191c1918109094e 0x1f6444287870bea) (w 0xcf44e2834283a3 0xcd601785f905fa 0x1c7c0e684c703a2 0xc141d483b10dc6)) (q (w 0x11f40048961078a 0x105c21a846d0866 0xd8e02a8adc83a3 0x4240b4864f057a) (w 0x1f8c24fc79d0646 0x1c7c0e684c703a2 0x12ac37183a90762 0x10cc1e2830508fa))))) (q (q (q (w 0x73c4b0843508da 0x105c004808d0132 0x15945418528839b 0x11140f489c301ee) (w 0xf841f384c3098a 0x105c219847d039a 0x1f5a0e6c099011a 0x73408e8095050a)) (q (w 0x1ce204ac1ff0132 0x27ac0e6c103021a 0x17f414289d7126e 0xbc3f1884510c2) (w 0x13141828b56839f 0x1b140d641d1897e 0xc140d6c0b10d7a 0x12fc01381d110ea))) (w 0x22944de844483a3 0x7fe0138009082e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,67),(5,609136625549358436971187585158),(6,1148553159809163414),(7,2150170653798582344836374688079878),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,235),(29,119989023840511190087385094),(41,113262449524879),(44,123159597981865),(65,990895283725639813),(70,50779349004306307181355049),(74,3407751859117066822048974517903380),(75,17613609731753707957505723450309787652),(76,50779349004302458756177961),(81,8302030215556687446044),(85,936844940431990924),(112,959366236768223379),(119,846776247090651269),(120,14295670941),(121,9371909846632638414880),(137,117108659953811),(139,11342700679),(142,15099961385),(146,26297162067843298661400595),(147,432886028566170838442673282414382491598866),(149,563000536124137532),(153,1139531116677685405),(154,66196437058138960729112723),(155,68917036327809877375901734),(171,50512286553927123424369565660654714892),(176,2150158273491089234897139394732038),(178,8265132206217455468596),(188,17114218646),(189,109411541114962),(190,17114521778),(191,98967322140813),(199,16616688734915021052845882554951286790),(200,10773348927599370608644),(206,1053947328648847525),(211,31435797804511218035236869),(214,36904076117483026063204388380642473724814234271748),(217,778587062877608577486785420080947178257873043168740868117),(218,88859885128367218314510342),(219,1324114368627269638),(230,138548599619708),(231,9297825615172019716148),(232,79328117737031995728697620821694695657904173685661717),(234,10134519894),(241,1035925232752582793),(244,6641395388264651063326),(250,400220582430492951235289228875759190327300),(251,136354475966551),(253,136354474942549),(255,141571921717740230723575154759401608462342),(257,37480611392548597035008028),(260,427889798859579414),(262,17114833118),(263,572025878461669447),(275,1139539363887489192),(283,6166050604727432058633913649692680),(284,140202632085663),(291,69827377872958),(296,131404995559591),(300,8781442908838572581009),(306,127005338443912),(313,128655344148625),(321,1751932144374407186),(323,711654512695975969),(328,140203236565158),(337,103366241058964),(338,138546921832476),(342,16980025492),(344,1917109),(345,1482925),(346,12752044182),(350,135252682383510),(356,727939271502289651131931222022),(358,1008889339457863776),(359,397467086556057715949134088035033096970244),(360,436895898468458528),(369,68725651234845),(370,2066274051777483743252),(377,128655545450653),(379,1139539361270186141),(386,9683608122196288601960393816705627192119196459015),(387,1143995677669294132),(394,125352782102556),(395,174830805049374),(396,12818825246),(398,128655679651999),(399,1376296),(404,17114833130),(406,74357940971349493784166548),(407,9408947485158747136157),(409,17114652847),(410,2072757),(418,80273342496835),(422,213861857525859),(423,108311694327940),(424,109411205955716),(425,116008275722372),(426,124804368744580),(429,147019596890410258641206522568857549652012),(433,135800961687695),(434,140204511649982),(435,11953940565911115702276),(439,116561924366468),(440,134705677934742),(451,12027736550504854511622),(454,117661570228358),(455,126457663250566),(456,126458200121478),(457,17046683676),(466,752158319288533062),(468,15053020595190753755202),(470,112709740839044),(471,572025877991931983),(473,113809252466820),(475,68725584339004),(476,120406322233476),(477,1010196854899897915402663592002),(478,224307217989731),(487,76171108339870595208839340),(489,139101979844796),(490,626471413061271037147977580700),(498,38387453479846891496267846),(501,12752224425),(502,468429893161099300),(503,9187550532977523703905),(515,17114808542),(520,3837350657130446315527),(530,1116994974048518160),(532,981902380739747986),(540,15100870713),(543,84023554566019207468826630),(552,14966907031),(557,1148555359906750654),(564,815247201072742524),(565,262470492369558261266127536146),(568,2150170652891814121086016372858901),(573,1098977826827305021),(577,572010485097168925),(589,31435281412775142526058503),(590,3837386693623106936873),(591,9298158911783967883294),(595,139104060407987),(596,579423041885830131666939723924),(614,2555846082063747991168796903096350),(618,990874389849735196),(622,855783445070069862),(637,544992186539229222),(641,37782953708079925550268453),(642,138546988802140),(649,1062977070777794724),(652,1071984270166614182),(661,1148555359571206322),(666,1071984270166769830),(668,17114800357),(682,136905574113509),(686,468429892288667684),(696,727940178934501597157513035782),(697,563017030140862524),(699,1139536064815734952),(703,1639370194458083372),(704,1639378441399271468),(710,8781695134059420057773),(711,76473782561666368001245357),(712,1135037413527748780),(717,1648386740300070990),(718,1648378493358686254),(719,1648386740299874350),(725,123314344747336099095494722),(726,1144045712428351662),(731,33551602663459632861003820),(732,468430992672546863),(745,1144052853951660117),(751,74356280566222827522080855),(768,125906229469331),(782,68726724984891),(788,589330189420618157237992784041),(792,74357940935341591244529842),(806,139104060407996),(808,134152566751389),(814,563005484597682205),(818,140203706269886),(819,1135032458745126981),(821,1751936540138848260),(822,76168082578372321199407124),(823,1769950938648330244),(824,1787965337157812228),(825,14429765791),(826,1751958533056086060),(827,1823994134176776196),(828,3318039),(829,1842008532686258180),(832,3285261),(833,119688268305299409180672066),(834,3350797),(837,3350799),(839,3252501),(841,3318037),(842,3350805),(843,3186967),(846,1143996227424780340),(847,3350807),(848,3186971),(849,3219739),(851,3350811),(856,3318049),(857,3350817),(859,3219749),(860,3252517),(861,3285285),(864,3252519),(867,3350823),(868,1769972931565568044),(869,1801471740275482642),(870,1783483730447679532),(872,1819512527466643500),(873,1842030525603495980),(874,3910970979345934680080),(876,8456593436),(877,3285297),(879,3350833),(880,14352044320389790793794),(881,14499618272979467206722),(882,69825297096763),(887,3350845),(888,3187007),(894,5922721126019670882801484392628228),(895,3252549),(896,3318085),(899,3252551),(900,14942340130748496445506),(902,14610298737421724516418),(903,222108194734179),(904,1053969319149797526),(909,801732003204415590),(912,172881056431560996360063363657586268348422),(913,125906229428372),(914,80273342496875),(915,756685010740740136),(916,1026900988382969956),(923,954843394345042004),(924,1134987379439861884),(927,1143994578694602878),(928,963850593599782998),(929,1035908187637710950),(930,1008886589873487968),(931,810728206269186100),(934,9003056068993060610221),(936,657604719426961424),(942,19949416080169151068422148),(947,1148555360644874430),(950,15705014417),(957,1010197460063806521014512951362),(961,1071984270167023791),(964,126455112474729),(965,711649014467035166),(978,140203236565190),(979,8523251537251001966679),(980,544994935452770340),(981,68726255427661),(982,140204444541154),(984,68916889100670195013951557),(985,571993285661066193087746924678),(990,846773495492747358),(991,8412679160296561352741),(992,9003074085041173471396),(1011,139104933036263),(1012,31435797858561011640344617),(1014,563017030140600349),(1016,73752887527039391577047177),(1018,1117012568181407864),(1019,125906229469332),(1020,136349576364152),(1021,68917036850270319936274460),(1022,1044962122311188649),(1023,9408893424369824768150),(1024,981901280825409620),(1025,1116972980930379896),(1027,1035926876180766772),(1029,14647138180723541983236),(1032,1026937271394050132),(1035,68916889100670195148488732),(1050,17282032998601409655513797431792812036),(1061,69825297080351),(1067,1135006621967040636),(1073,56631157776466),(1074,463924093772251215),(1075,69827377741886),(1076,51682885672982),(1077,55531511930965),(1078,140203437580460),(1079,69825297276990),(1080,108313439240333),(1081,56631157776406),(1082,122407650373614628820762655),(1083,51682885394454),(1084,50583374045204),(1085,139105000005820),(1086,69827377725500),(1087,954846142989500446),(1088,135802303979668),(1089,9076843046387410583687),(1091,1067469668241670228),(1092,495453140528439366),(1093,123153423196245),(1094,56631157776469),(1095,113260906021007),(1096,702644564796669980),(1098,139104933036201),(1099,1130501373072236638),(1100,17114120342),(1101,118210252128406),(1102,572017632124526614),(1103,135251876823103),(1104,9408979023553902756030),(1105,135251877003414),(1106,2435105338364073656324),(1107,81919253839900),(1108,128655344148649),(1109,1540265),(1110,139103590645948),(1111,262470492037476332793191841836),(1113,17114202271),(1114,140204712902815),(1115,136901949800607),(1116,2150165700526935801809428260470790),(1117,1144039658134085701),(1118,134153036538004),(1119,121504558719036),(1120,16980222109),(1121,104465350074518),(1122,806175123181961236),(1123,69826371084375),(1124,47834460618772),(1125,69825498669118),(1126,14161330326),(1127,3136252770294392332308),(1128,135254360178866),(1129,1556649),(1130,118207634505758),(1131,83021986971678),(1132,118209446723734),(1133,140204511650014),(1134,139648111247486),(1135,16979984541),(1136,563017029805056045),(1137,12617900199),(1138,373831758179115028),(1139,17114677405),(1140,274854729019115366590001463342),(1142,3837174991453258162181),(1143,2150190453584585897409895756611588),(1144,9002970490152766119957),(1145,127005539770518),(1146,572010484829143110),(1147,31435797804513967284232230),(1148,4612068857384821760029),(1149,69827377856604),(1150,436895898602479645),(1151,3837174995301750185989),(1152,1917085),(1153,125906632220841),(1154,130857454665901),(1155,495453140528414807),(1156,8560320698775009263749),(1157,140204578291884),(1158,128654672912541),(1159,55531511914578),(1160,136905708339381),(1161,130306959974522),(1162,3394583746320766631956),(1163,8191210155471250104470),(1164,1026919676791791668),(1165,563017029805252677),(1166,495453140528439383),(1167,134153036538020),(1168,604185469855126720987356520598),(1169,8634116660276118233255),(1170,8117414171977157157004),(1171,1099004215777730733),(1172,9003056068993060470853),(1173,563009333223923732),(1174,4612172464368527114300),(1175,468418346275381265),(1176,68725651431484),(1177,563003285440069692),(1178,3136252768095167610900),(1179,1098977826827509908),(1180,8117414155483744444549),(1181,108307600261140),(1182,69825297104947),(1183,436895898602676292),(1184,436900846605959197),(1186,549493036447842323),(1187,572025878662602781),(1188,572010484829167686),(1189,56631627538470),(1190,8117414156583860076691),(1191,7674638263315883761806),(1192,68725651243059),(1193,9076834016644946051240),(1194,936843839980814476),(1195,86321730297989),(1196,9224480056518695886995),(1197,3837377684775725506565),(1198,572025877857533981),(1199,9933226007),(1200,7181320242),(1201,572010485164269597),(1202,10067542025),(1203,116561924366501),(1204,128655545508014),(1205,17114677429),(1206,125906229543045),(1207,563003286043729937),(1208,563017029335293981),(1209,1144039658134380649),(1210,562997787881611284),(1211,562997787881807901),(1212,927833343063613574),(1213,4058752127208035762198),(1214,554003234286264358),(1215,262474119626695511910847709250),(1216,16712106215),(1217,262473515126851682402793218114),(1218,1148546560659202196),(1219,103915996954748),(1220,123707138408500),(1221,14429962406),(1222,1010197459362776192571587182654),(1223,135253286338695),(1224,314470321470415540720478142508),(1225,468430992404308006),(1226,32947065759492297493610504),(1227,253),(1228,454917444138868777),(1229,463926292661051433),(1230,15704916125),(1232,15705014431),(1233,53332622811168),(1234,56630687973398),(1235,86321730224261),(1236,12752044191),(1237,9076834016644946075816),(1238,468429892288561160),(1239,680113368560476191),(1240,9076838540034976899143),(1241,105011884302430),(1242,9372081014208897974367),(1243,2150175605558518084890695901233196),(1245,188),(1247,1441967),(1248,17114218662),(1249,1134976383651840030),(1250,9003065055299044286641),(1251,9372062950879570657340),(1252,572025877991768095),(1253,7822131125819338842196),(1254,468429893160902701),(1256,55531511914516),(1257,495453140528324646),(1258,8191210148874180280465),(1259,1031423832416747653),(1260,1148555360443285615),(1261,135255970693295),(1262,1026907584580100126),(1264,468430992873758767),(1265,127006345175190),(1266,74357940935336641697374386),(1267,122057536037014),(1268,1433750),(1270,8117414159882394960005),(1272,17114243222),(1273,468430991934390280),(1274,1148553160883519665),(1275,792725353370058887),(1276,128654673019039),(1277,139103925936302),(1278,562996688168853533),(1279,1148555909729329329),(1280,1135011022027219100),(1281,83019436843093),(1282,74961222798610191639552029),(1283,4949452701289053749914950640992326),(1284,1148553160883159206),(1285,9076838540037124833391),(1286,11141374102),(1287,9261364533069014925476),(1288,563003286043746333),(1289,4612172464368527310884),(1290,113260906135695),(1291,16712007861),(1292,1026919679208005684),(1293,1135032458745421929),(1294,98966181019700),(1295,1026940575633997924),(1296,860283745827127432),(1297,135254360080550),(1298,6678284371163511226453),(1300,54432000286740),(1301,12617908287),(1302,127554691563655),(1303,135251876896918),(1304,53332421550148),(1305,61),(1306,572010485097603104),(1307,5963285945831437115445043953696774),(1308,4501496501875354673202),(1309,8191210140077483237511),(1310,1144034165945630846),(1311,140200350449823),(1312,6494033123002691993736),(1314,16912310332),(1315,14314948152665208881180),(1316,20272877118753166036968185995280793650),(1317,8389484636),(1318,68725651243067),(1319,69827176046639),(1320,127006345150630),(1322,11216192405648418635792),(1323,1144032512986611838),(1324,37480722203628425615786028),(1325,6087893949474475917320),(1326,3984965149810598518789),(1327,262472305868950137102397882384),(1328,9371702663459204046949),(1329,58830852235300),(1330,17114579125),(1331,562982392772861988),(1332,68725651152941),(1333,468430992672219143),(1334,486445941273698340),(1335,103915996545052),(1336,486445941273698372),(1337,119687567288490562035482690),(1338,118208171507848),(1339,468429892825489444),(1340,8523702366),(1341,140203236507838),(1342,134702322122836),(1343,468427692862652424),(1344,108312969494662),(1346,1807992606000289103894),(1348,954862087519248519),(1349,572025878662856735),(1352,572024229395554366),(1353,139649856028688),(1354,69826370846779),(1355,12752224429),(1357,269902968788186869195566759980),(1359,1108013067185963183),(1360,981902380337037398),(1361,68726255476821),(1362,1148553160614985900),(1363,12752224401),(1364,116004651442244),(1365,9372080983420290474079),(1366,122408425186410819356295234),(1367,119688342092277903713206338),(1368,15704998065),(1369,135256373444774),(1370,68726725247067),(1371,69827377872990),(1372,8117490733720443977873),(1373,468430992672694351),(1374,1765480330611507246),(1375,1747456585514975276),(1376,67102983763327300746215558),(1377,14295171158),(1379,3837386689776091447359),(1380,572025878662783005),(1381,140203437908145),(1382,2089136),(1383,995348850271715360),(1384,7010550965365929853073),(1385,990895282651758725),(1386,11275305000),(1387,4686036011203013910615),(1389,2555846082366163931527589801771038),(1391,1053946779027325073),(1392,103912372674652),(1393,9408830369026970452008),(1395,572025878730129458),(1396,436899747228540957),(1397,123709958094993),(1398,1031427680908943508),(1399,468427692124020744),(1400,139104060407965),(1401,123709958094929),(1402,16979927197),(1404,47834460635158),(1405,92918800089233),(1406,16712122597),(1408,17114800359),(1409,16710811732),(1410,1053945678710276255),(1411,127554691580039),(1412,1116979029250982008),(1413,262463237744553761983627837444),(1414,16980025513),(1415,127555094257828),(1416,9408911461862038323398),(1417,923334691171475592),(1419,19949194611137382822494212),(1420,563003285440184388),(1421,114358941221000),(1422,2150190453584401461496005454520324),(1423,127008962560169),(1425,53332622434321),(1426,10067443733),(1427,968378385436033174),(1429,4612100380382988746797),(1430,468430992672743462),(1431,831924723608170158329017245737),(1432,64383048409795006278131837),(1434,140200484135007),(1435,436900846605951005),(1436,572010484694507549),(1437,572013784035156053),(1438,68725986533393),(1439,490949539357368390),(1440,121502545199184),(1441,130306356584580),(1442,572025879535558743),(1443,563003285574426644),(1445,2089129),(1446,9076870068535265902742),(1447,11342610567),(1448,1134986279256858705),(1449,1008926177124515936),(1450,1144031963700273247),(1451,262470492037476332790507159556),(1452,128654673035421),(1453,14430134462),(1454,76773430936396023015604244),(1455,69824827506767),(1457,19949194611138482535448580),(1458,119687567288493311217205314),(1459,1648378493358686257),(1461,2150158272886700103058918511525892),(1462,68726725238869),(1463,572010485164728400),(1464,414377899526103069),(1466,1652879341253935148),(1470,69827377856572),(1473,572025878663061566),(1475,117661570228361),(1476,3726512549656854413353),(1477,126457663250575),(1480,572024229798355023),(1481,1643872141999194156),(1482,4464575992130506661895),(1483,2576170584953281332432423753203756),(1484,68726725271643),(1485,68726724976693),(1488,563017029469773901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab41d8c20d0fc9 0x73e06284ab039e 0xc1438481ad03fd 0x2420b802706b2) (w 0x1c8c0c0849a835b 0x258441f80b50eba 0x80606280090402 0x6b2182c0c91171)) (q (w 0x11b606282ad0fba 0xd0405283f3111d 0x48c27a82b502d2 0x1f5c3c383230212) (w 0x11b4218847d055a 0x131c06284ab082e 0x2960e784c3097a 0x183c0d689f3109d))) (q (q (w 0x424091805f065a 0x1f8c422879d0bfa 0x12f426180a510aa 0xbc06281cf098e) (w 0x20e415687d6814b 0x26404680a5023a 0x1e1a04ac095018a 0x12dc25587e5116a)) (q (w 0xbf419e40a5896a 0x12d425b80a50632 0x25425b84b51386 0x143a04ac099011a) (w 0xc0c3b540a58aa6 0xbc4c2833c839f 0x29627e80a488db 0xbc43644f78bea)))) (q (q (q (w 0x84601782108a43 0x1c4218ec02f0639 0xbc4904565805e 0xcb6017832c8acf) (w 0xf3a2bac02f1219 0xbc17b43cf805e 0x16c6017896885ef 0x2672179c02f05e5)) (q (w 0xbc4d045db805e 0xac601782b08bef 0x27e20cec02f0339 0xbc4fd45f9805e) (w 0x5601780148c47 0x1db2113c02f044d 0xbc1394625805e 0x66017801884e7))) (q (q (w 0x27d200dc02f0035 0xbc5524627805e 0x18e601789848c57 0x2ac2323c02f1141) (w 0xbc4b54649805e 0x197e0178aca8c9f 0x2402194c02f0651 0xbc56f467d805e)) (q (w 0x1a1e01789c48cff 0x22a2344c02f11cd 0xbc2544699805e 0x1a6e0178b048953) (w 0x18a2352c02f16b1 0xbc4914629805e 0xbe01787fe8d7b 0x2152361c64f10c1))))) (q (q (q (q (w 0x42409146cf9496 0x642375cb550dd3 0x138c4454191843a 0xb3608182cc8def) (w 0x183c4b689371146 0x1f5c41882850bfa 0x1b2a37dc11d105e 0x1aec1a685cf058a)) (q (w 0x2e641db81910d6a 0x25452581ad08de 0x126c0038027085e 0x72c04680990822) (w 0xe5c41a4191882e 0x2c405a84450b9e 0x72c04c841703fe 0x2340d6846f004e))) (q (q (w 0xb160c881cb0132 0xd3600480b11149 0x822100c2010fb9 0x2340c882c5069a) (w 0x72c04c80270402 0xfc37e4191882e 0x7461ac81d08413 0x105c01382010322)) (q (w 0x1bdc37d808d0012 0x6460e58099018a 0x1b8435d83e1059d 0x354100868d0d22) (w 0x80600480070002 0xf844c18ae715b5 0xd3458b8445016a 0xf8421f42c58012)))) (q (q (q (w 0x1afc36286e30cf2 0xc01080250ae2 0xb161008009058a 0x17f4084860f0659) (w 0x1f7441f87971092 0xb1606286fb058a 0xa1453286510f01 0x1d3a167c3150bfa)) (q (w 0x19c16787d715d6 0x11f406286fb03ea 0x84012857083eb 0x1a0c35c86c103ea) (w 0xb1426384c50db2 0x126423384950402 0x25437d81910862 0x12ac0048099082e))) (q (q (w 0x1bdc06281cb011a 0x7d61be84448323 0x11b41a0824b0b61 0x17f423d42018cca) (w 0x258441f864304fa 0x92e2b4856f0fba 0x17f424c86510ef1 0xbac2bf42c584fa)) (q (w 0x29ac2e1863d0c82 0x1b8433d89a50e56 0x50432242eb8752 0xbac1df83c709e6) (w 0x12b425980090192 0x9c24681cb011a 0x1f920a0c4171632 0xb3c11cc7870472)))))) (q (q (q (q (q (w 0x254246824b0282 0x3142558099082e 0x23425a84b70322 0x96c0e941418396) (w 0xb3e15183390302 0x257441d82cd13e1 0x25b432882dd0ee6 0x1f5c2fe8285117a)) (q (w 0x72c04c811d105e 0xeda08ec141018a 0xb3618c82cf05ba 0x2b6c16681b103fd) (w 0x72c0048099011a 0x126421880c9018a 0x82422241ff882e 0x1adc33783850362))) (q (q (w 0x132c1d181fe8413 0x33c104871f011a 0x72c04c80090192 0xd3422241ff882e) (w 0x642104c3e10822 0x33c104814103fe 0x105c0e5808d023a 0x23425580990472)) (q (w 0x2404c81d10396 0x126421881cb011a 0x6b20a0c417023a 0x50426384bd0986) (w 0x23420b84990862 0x50608e81cb0132 0x7463c082fb1179 0x7440ffc6390401)))) (q (q (q (w 0x26aa100c3150bfa 0xc9420383410bca 0x82610087e50c16 0x48c02f88070739) (w 0x6b415887870212 0x82426384bd0986 0x23425580990282 0x64428d80c50396)) (q (w 0xb14125411d823a 0x4743ee8961107e 0x3140e58099082e 0x224208ec1cb012a) (w 0x135407280e901b6 0x1a243b541418402 0x25d423e81410fca 0x12ac04c84170866))) (q (q (w 0x50608e81cb011a 0x1d1a0c8c0e503fd 0x50404a41ad802a 0xd8c0b441418396) (w 0x42419182b50572 0x89456941ff850a 0xbcc10887470672 0x93c098812f00aa)) (q (w 0xc8c15a816702d2 0xac43b587870212 0x17f4328420188fa 0x21e44ba82008413) (w 0x131c08e84ab0132 0x2540e5808d0282 0x3ec5b140958396 0x1684588411d8012))))) (q (q (q (q (w 0x105c48780948283 0x8963fd87d68403 0x74c11f823d02bd 0x98451b4239950a) (w 0x19c0bb8239047f 0x173c28184f90ae2 0x35400380b50166 0x1a3c36086b30dbe)) (q (w 0x2b6c38683a9023a 0x89421c84670012 0x18d40e584ff08fa 0x7f411b411d8afa) (w 0x1ab4141807902ea 0x1a3c28186810db6 0x126c0ec868d0d22 0xd34023803f01aa))) (q (q (w 0xfa426284450162 0x10e408e83e107ba 0x72c27f847d044a 0x1bd4093411d8afa) (w 0x1b0435186c910ea 0x8d42b886bf0d8a 0x256c47685cb09f2 0x40108025034e)) (q (w 0x18d42be811d0006 0x119c0048417125a 0x89421c8495011a 0x13fc23e848d0932) (w 0x10bc0e58099012a 0x22c0af40038402 0x27c0af408b82ee 0x24bc03381d9013a)))) (q (q (q (w 0x7f416182c90116 0x1b1c37786b305da 0xf841dd8adb0d16 0x1c05880b3088a) (w 0x2342338009082e 0x61428385cb092a 0x10e4217863b0a1a 0x11f42468499044a)) (q (w 0x72c04c84ff0402 0xfc0ec408b812a 0x11140fe8157008e 0x131403c82ed02ea) (w 0x1ab41f083dd07d2 0x1b8434086db0dda 0x1a3434886930d1e 0x61404580d5162e))) (q (q (w 0xc31d8a5d0a1a 0x2342338009082e 0x12641128439092a 0x25427f847d091a) (w 0x80421781cb0132 0x90411e82468007 0x186452781d30117 0x140c2b88067047e)) (q (w 0x195a04ec92d0afa 0xbb40fe82c30b3a 0x27431d850d030a 0x1c05a85cf09f2) (w 0x1e384873b0c32 0x944ad84f90ae1 0x1c06a80010042 0x1b1c34a86ef0dbe))))))) (q (q (q (q (q (q (w 0x105c00184c30ef6 0x125404684670012 0x123424c82250872 0x26404a84ff08fa) (w 0xe100842f0396 0x291a003c6351471 0xd7404a40258cea 0xe20b8003086a)) (q (w 0xbec151818114c5 0x1264525409d81ca 0xc3ee809d0ef2 0xe04a81cb0132) (w 0x126c0c082fd0545 0x2d944e186710762 0x12ac00484b7096a 0x270c15681e8813b))) (q (q (w 0x11a4199884e813f 0xec43f140b1855a 0x60418380b10167 0x1c34338849b172a) (w 0x2404f84c5097e 0xec204ec09d0956 0x12d424789c3102e 0x27e23e84ab096e)) (q (w 0x31406480cf0139 0x205c3d88497086a 0x105c0b284390166 0x80404f847d0956) (w 0x26404a84ff0006 0x127a04ec1cb011a 0x188c19e409f8aee 0x42419189e90163)))) (q (q (q (w 0x27c3f187870167 0x12ac04c809d098e 0x25427f81cb011a 0x236100847d0006) (w 0x96204ec3050869 0x27e0e2826b0b4a 0x1d0a05ac1030e71 0x35600a801b0032)) (q (w 0x1f7404a84ff044d 0x23442a81cb0132 0xbec45540038006 0x9e415985f8811b) (w 0xd0c17c8520812b 0x148419e40998682 0x264131826d0b62 0xd0c17f85208133))) (q (q (w 0x49e13c811d8682 0x55e00d80190359 0xcf41a1826d0a41 0x6542c3851082bf) (w 0x16d428741658abe 0x16a41798a3f0b66 0xcbc33285d10bba 0x11c43c241758656)) (q (w 0xd5c00484ab02ea 0x193c3db80d10ed2 0x1f343e184330862 0x5d64358003082e) (w 0x161c28941779696 0x16c20d3c55f032a 0xe4a0d6c199161e 0xd0c0d687e501a2))))) (q (q (q (q (w 0x5dc42382790abe 0x5d643c817510d6 0x3630581090019 0x7ca0bbc60b0c55) (w 0xd020f4c36f00e2 0xc0417a85210d32 0x1a644df415f82be 0x80645582f50c46)) (q (w 0xa620daca6b0369 0x144a112c6410b8e 0x1da2113c55f0b06 0x126425580030322) (w 0x2b8a0c8c1750132 0x2640ba847d0006 0x49c3db41918322 0x5d424c876b0006))) (q (q (w 0x24405342378322 0x8dc0af87e28473 0x57e0c880030f6e 0x64606c80e30e89) (w 0x53403f81310421 0x22ba11bc2f702a2 0x1a243b4423f93c2 0x49e00181270497)) (q (w 0xd04500826d1215 0x96619288ab080e 0x57c1478633024e 0x49e001824b0956) (w 0x12ac093820d0549 0x7d607d81f4824f 0x962135c20d0f95 0x12ac001826b041a)))) (q (q (q (w 0x12640af813d051e 0x247a093c175024e 0x228a0afc5fd0332 0x237415188810326) (w 0x1f3417d80ef01ca 0x5d424c87810006 0x3be09387e5050a 0x14c09882f30cfd)) (q (w 0xf640b481670372 0x2b6c18c81091352 0x14e40484ab0f3e 0x26941b98b1f10a1) (w 0x22ec33880f9088a 0x105c0fa880906be 0x7d40078434841b 0x14c2628683041a))) (q (q (w 0xc3e68467082e 0x1e0424684951012 0x3bc09381750932 0xc10087cc80a7) (w 0x14e093805310c2 0x27c2077c0d30699 0xc3db886901ee 0x5d642b87e2824f)) (q (w 0x1f2a017c521005d 0x280c01741f58652 0xbe192834104da 0x4bc2544127824e) (w 0x49e02981268403 0x1e4a106c61b08e5 0x11ac04e4259921e 0x276243841706ea)))))) (q (q (q (q (q (w 0x9ae3338b1f109d 0xc5458f86890eed 0xdf43388683121e 0x105c1b9837b06ea) (w 0x105c12584410012 0x34c06580530006 0x23ca141c12701a2 0xca415242b3851a)) (q (w 0x49e09380d10506 0x25d4001802f0495 0x7d2093c12700a6 0x14c0938003005e) (w 0x49e18d8210805f 0x1ff20fac48f0f01 0x92e47985e70ab6 0x1f341b9837b10a2))) (q (q (w 0x3dc20b84410006 0xbe017805310d2 0x14e45589e90c45 0xa0e26381ff0f09) (w 0xa9600184ab005e 0x3dc1bd89e30f89 0x19644348441061a 0xab43e58619054a)) (q (w 0xbc0018417018a 0xa0e2558282854b 0x24f43c281250139 0x82418683230ed2) (w 0x10cc3dc828513c6 0x105c21a835d0f86 0x3dc024837b0f8a 0xa9414188690882)))) (q (q (q (w 0xbc00184170f6e 0x4960df8a50813b 0x1c2e7851f0e1d 0x1954372861d0596) (w 0x3e423540078c32 0x1c2437c82430626 0x110432a83e3068e 0xf8c3848007082e)) (q (w 0x10d42208655068e 0x21e44348495090a 0xbc20b861910ce 0x82634c81f0800f) (w 0x96424c808d0ec9 0xa0e20b8aed012a 0xbec4ae80950ec9 0xbc263828305ba))) (q (q (w 0x2c3404a89b48507 0x2560178653087a 0x1d92152c0c50506 0x36c074801d022e) (w 0x131c4ba828301ca 0x27404a82a5005e 0x8060808200812b 0x48c0dc81bf03c5)) (q (w 0xc8c08489a90672 0xbfc13185f883c7 0xb744ae876b05e6 0x274263878703c6) (w 0xc72141c095005e 0xa9619e834304da 0xc0417a86990bf1 0x45c3a342a5854a))))) (q (q (q (q (w 0x25d43b580e301b2 0xa943f18283018a 0xbc26380950f0e 0xc840934095813a) (w 0xa8c0f38338824f 0x12141bd88e883cf 0x90c0f382dd10fa 0x48c2208ab707c6)) (q (w 0x21a418680f71742 0xbc20b861910ce 0x79e04e80950012 0xa145a780b51145) (w 0x65c0c98881055a 0x174c46140b58546 0x2d417e89870642 0x274017865303ce))) (q (q (w 0xdcc1bd826a816b 0x2c3420b84350882 0x27405a80c5000e 0x12144744007812a) (w 0x2adc43e8ba10486 0x2d7c004861910ce 0x105c220837b005e 0x14c3f140b5812a)) (q (w 0x3dc45582dd016a 0x1c04e809510d2 0x2561af8b6a800f 0xdf4222803f0739) (w 0x27618e89a8807f 0x105c30c84851491 0x156c0f740b58692 0x2c7c3c98a770302)))) (q (q (q (w 0x48c0848795037e 0x26941d0837300be 0x3c07783c1088a 0x105c01f8435018a) (w 0xbc25e84c7000e 0x79e4cb88448327 0x64e20b81930861 0xe82141c21d0531)) (q (w 0xfc00783c112ca 0x42421a8431018a 0xc20b81930f0a 0xbc25e84c7000e) (w 0xc7448b8210801f 0x64e19188d2807f 0x26941b98b1f0f29 0x19f43b242a5888a))) (q (q (w 0xbc2638499055b 0xa9607b82a4858b 0x105c1ae879300a6 0xbc26382c50f3a) (w 0x78a162c00f0326 0x21f443c82dd018a 0xc740b341e3805e 0x199c39c81a7025e)) (q (w 0x4241ab84f50942 0x77c04e42c9969e 0x1dfc3ba81a7044e 0xffc03883570592) (w 0x2c94235805f073e 0x21e406280cb01a2 0xd740848347000e 0x3c16281e30956)))))))) (q (q (q (q (q (q (q (w 0xab204ec02f097a 0x1c017887d05d2 0x17c579839e83c7 0x344592846b0146) (w 0xd1c00388790196 0x2740f18259054a 0x131c2558417058a 0x222c007802f097a)) (q (w 0x11ac14080b4813b 0x842051c35d068e 0x4c409787270106 0xad40b4816700aa) (w 0x11f44f3832305e6 0x14040d940838212 0x238414982e10b9e 0x20c43e88fb0866))) (q (q (w 0x18645d089fd0ed2 0x12f42558007082e 0x1e1400783470986 0xc04e802f098e) (w 0x279c19180b0801f 0x1e1400787cb0212 0xc25584c7013a 0x19c4341400f805e)) (q (w 0x10d421880cb01a6 0x2e8424280a28107 0xf8c041c0830c32 0x242208049156e) (w 0x34c585409d882e 0x10cc47086e50196 0x124121809d10fa 0x244348441156e)))) (q (q (q (w 0xbc20b861910ce 0x213a04ec00f000e 0xdec0df877715ea 0xe82051c30d056a) (w 0x17c051898d0782 0x34c024867b0246 0x110406280cb01a2 0x105c43480f7086a)) (q (w 0x2740078007005e 0x14c13540a38012 0x11041b980f706f6 0x274007841710d2) (w 0x57423940538146 0x1c8404a898d0b8e 0x32c218835916be 0x10cc2208049000a))) (q (q (w 0x12404ec0ef082e 0x3c01788690882 0x14c20b84330012 0x2d7c0414053800e) (w 0x1c0178ad5082e 0x105c22080490f72 0x3c001805310d2 0x20c04e84328107)) (q (w 0x1243dc8007005e 0x14c43484170882 0xe6a003c00f0006 0x192419f400f8782) (w 0x21241868124805f 0x15ac2b789070cae 0x149442440538ada 0x15b42b581ab037e))))) (q (q (q (q (w 0x20fc1ae85068107 0x15a44838849163e 0x1c3e3856d0ad6 0x5ec38d409d8006) (w 0x15ac0298907013a 0x15bc2e7808304fa 0xc3e3856d082e 0x98c1794003800e)) (q (w 0xe72003c8ab0bb6 0x24dc45140539252 0x87c0124083850a 0x2e1c0f840258486) (w 0x28e00f8676813b 0x2d608081071005 0x7ca092c4b510d1 0x12ac431415d8abe))) (q (q (w 0x1c4035873882f7 0x1dfc247890e8367 0x144401c8b4283c7 0x178415480398a2a) (w 0x123443542278bba 0xa96114834284d7 0x15840cc82271221 0x1a6404e42278be6)) (q (w 0x92c145851907ee 0x14d204ec1bf11e6 0xa4467424b8b26 0xab64c783508053) (w 0xb1624a8485115d 0x15fa164c2dd1455 0x27f43be42cb9726 0xf3a166c4170cfa)))) (q (q (q (w 0x2d5a167c20504aa 0x92a175c3850702 0x1014497424b86e6 0xbd62da862685db) (w 0x254a04ac3470129 0x1df2182c2b711c6 0xb0418f4307891e 0xcb61458a50862b)) (q (w 0x1eda19fca61108d 0xd021a6c7d90a9a 0x4244f1436384aa 0xe8e062893a870b) (w 0x1e421d8c10913d1 0x168c51e43b78646 0x183c5a643bb8b42 0xf662a18a6c8783))) (q (q (w 0x5a21f4ca9f0421 0x154c3e043f7863a 0x10fe18e85648823 0xc74108828b116d) (w 0x11a60c1829888cf 0x4ea235c0e31271 0x18c0ec446d88f2 0x11c62a1849c88df)) (q (w 0x1a1a23cc60f153d 0xd241754337866e 0x11ee2f2889685d7 0x272197c32b065d) (w 0xdf40b0409d8ab6 0x121e2a0891c82c3 0x80224bc2e911f1 0xd240b0420181b2)))))) (q (q (q (q (q (w 0x127630187e682c3 0xfa24fc1ab1325 0x4a201fc31d13aa 0x152c3e142c7858e) (w 0x151c42844a18aa2 0x179c15c44a98f9a 0x14fc42844bf8bba 0xc3432d44c5908e)) (q (w 0x14d42f38593057e 0x110c1b980f70a6e 0x132e25a860f11ea 0x20f226ac51d0881) (w 0x18a227ac54b0a8a 0x82c2d28265170e 0x178c2ea864a8417 0x6de02081b684cb))) (q (q (w 0x5a2280c1870ae1 0x92410845038126 0x6fc307800a8493 0x14d428c85de8017) (w 0x21bc32a830d0b26 0x183c25a84cb0b8a 0xd541a887fc8997 0x147e140829a8a3b)) (q (w 0x12f420e861f08e5 0x150614582be8a4b 0x29422a1c27f0535 0x164c186853b0bce) (w 0x111c44e886f06e6 0x253229dc60f0886 0x3dc29d40df81be 0x6400d834e8ac3)))) (q (q (q (w 0x11021b4c36d06d2 0x110a1a4c3490696 0x1a3406b434b883a 0x202a2b6c0090cd6) (w 0x29ca2b7c67101f6 0x120e4d184f10906 0xaca2b8c9b10881 0x15c432d42b38206)) (q (w 0x3ac3a2457190de 0x23c054457781ba 0x169609385648153 0x2e222d4c5f50821) (w 0xc9432345b385ba 0xd0c12686228b6b 0xfd41c6424d8682 0x174e26788da87eb))) (q (q (w 0x153c0c583610a15 0x177613486228317 0x28320e7c2fd039d 0x3e42b742fd8212) (w 0x81c33f456f9016 0x17e603481228bbf 0x167230eca7910b1 0x1dda314c6550486)) (q (w 0x177c2b2463581ce 0x6d422345df8646 0x6d6431837b0b92 0x196a31cc86f10c5) (w 0x94c31146438622 0x191e05683430682 0x2122325c0dd0e7d 0x2af2337c56b090e))))) (q (q (q (q (w 0x121c4a586e30482 0x8c1b3466f8cde 0x2142011c39f0736 0x15143ed46778a8a) (w 0x82418d832c8cf3 0x10140b884f08413 0x27e04f8236865b 0x11e4298858d0421)) (q (w 0x116c2f1862d0c5e 0x8de19285a10cbe 0x2162224c4491199 0x17640bc445b8b6a) (w 0x44442c845b0b1b 0x1234367445b8c22 0x115c4198455102a 0x116e412845b10aa))) (q (q (w 0x141424684551029 0x115c419450590aa 0xfe40b445058a0a 0x14164cb85048b6b) (w 0x116a291c5470a45 0x10ca22dc8250a0a 0x12242b6450591ca 0x24338870d0d06)) (q (w 0x1de1e580768913 0x11021e5c3c70afd 0x178e55d83dd0b92 0x1932317c2f10c91) (w 0x2aca2c5c58b0602 0xd74538464d8ba2 0xe4622783908cff 0xfd63d283f50cc9)))) (q (q (q (w 0x92e55b824b0881 0xa42227c3231135 0x11a202ec7a500ba 0x12041d4446985ce) (w 0x1a0e580881c8d03 0x84448582d50a55 0xccc1a0833d0446 0x9541e042d5864a)) (q (w 0xcce10281c50aca 0x9d43528ac90edd 0xac43e983330b4a 0x1a0c24e881b0ab2) (w 0x1dba295c461101e 0x4243c689470cfa 0x206c230880f0a56 0x1922295c683093a))) (q (q (w 0x254c1a085658516 0xc944dd8a011696 0x265c40d4683903a 0x1a2613a83408d0f) (w 0xec61d8832308ce 0x19f43b789470d05 0x1a1c31982b10c0a 0x203c1d8878d0a56)) (q (w 0xbcc19e43b188c2 0x107425e886288cf 0x28b4038851c8a57 0xace15981bf03de) (w 0x3a28ec5830b51 0xf84457400f878a 0xee065803a8b53 0x1a0e065841b0865))))))) (q (q (q (q (q (q (w 0x10ca345c2dd1261 0x120455a468f9262 0x46419182be8d23 0x46401f46938c22) (w 0x1a5626d8452807f 0x235c22b84bb16a5 0xecc1a883b908a6 0x12ac21e8353075a)) (q (w 0xd044ff833c8d33 0x2e6422046a38cca 0x171422246b3883a 0x1ad624c8a24888b) (w 0x1ade03680690e81 0x2e2214fc951053d 0x101403b46b992a2 0x1a9c342812d0286))) (q (q (w 0x216427983c30752 0x190430d82e31012 0x3343228225043a 0xa3c1748b5d018e) (w 0x1de25981530926 0x724122851b0b35 0x5a457d81ab0112 0xc5c18c8109056a)) (q (w 0x1ccc1198671007a 0x1b8c4578b650de6 0x12ac0a9880910b2 0x23bc59640898966) (w 0x21643e6812d8952 0x5720a1c8511012 0x17ec208814300e6 0x2242bd88471526)))) (q (q (q (w 0x190430d85c305c6 0x15e4112821d0302 0x2d7406380cd0c8a 0x1d8c249828f05d2) (w 0x269203bc07702e2 0x13fc0c7867714d6 0x22642881cb1012 0x211c262857b047d)) (q (w 0x216442888650112 0x170c2e382e31012 0x874320861b0b8a 0x2d740638645044a) (w 0x50e249828f05d2 0x5762fd85790821 0x211c0ae812d10a1 0x202442c87cd0312))) (q (q (w 0x8740c086410b86 0x1dc5aa412d8c8a 0x211c2bd82eb0882 0x216442880890286) (w 0x17142e185c7087a 0x191410e86410c36 0x31406680c7025a 0x2074112828f16ba)) (q (w 0x124c17482e3092e 0x6042ad82b280ef 0x334063812d00ee 0xb8c40e822516ba) (w 0xa3c249849705d2 0x2262ae843080ef 0x13ca063c45f1039 0x217a066c4030922))))) (q (q (q (q (w 0xfcc05340c7818e 0x181457e412d815e 0x5762c2850e8287 0x8420c7c26705e5) (w 0x207211fc8a30516 0x11dc09d424588aa 0xcfc0cf85a4862f 0x15443e6433f8952)) (q (w 0x1d8c03980ae8883 0x8ac2758b2307fe 0x127a110c1a90442 0x169415a88510cee) (w 0x23741108195024e 0x2bc3b14221896e 0x13ac5918a9307fe 0x12dc110802d0066))) (q (q (w 0x124c00387808443 0x265c43080590442 0xdc32540079076 0x4244d481df0246) (w 0x1c3cf8319022e 0x20b4063881d08ba 0x117440e4007848a 0xb840b786d48443)) (q (w 0x11f411a822509de 0x11040a881db03ae 0x6943c082130452 0x2164147807702fe) (w 0x21843cf87cd0302 0x28443c0417f932e 0x1cfc07080c10ca2 0x17fc591876300d2)))) (q (q (q (w 0x265c430817f0fca 0x3ca060c05f0f3e 0x17fc0e8849302da 0x265c43083150fca) (w 0x1942b640e18f3e 0x384060812281e7 0x31c40e800716aa 0x1e02060c245105a)) (q (w 0x2cf436a40e18aea 0x38424982e314d2 0x76c0eb825b046a 0x1f340c088590aa2) (w 0x48c02f899710c2 0x12ac24f40e19076 0x7fc19f84dd056a 0x38418a87e50632))) (q (q (w 0x20ec00380c102a6 0x306122882d018e 0x306060802d0245 0x39c16080770f01) (w 0x20b44cb88610d3a 0x1f34063881d048a 0x107c2b640e1800e 0x111c221829d06fa)) (q (w 0x7c01686eb10ee 0x3840c0807711ba 0x20b44cb886101ee 0x110a03bc0c7048a) (w 0x1bac45e84930d16 0x2184016882d03a2 0x17fc07b883b132e 0x207403b87e511ba)))))) (q (q (q (q (q (w 0x20ec07080c1048a 0x5fe2498ae880ef 0x17fc08481d10f3e 0x30403b83150fca) (w 0x20744cb8861000e 0x384122882d018e 0xd9a003c2211076 0x9e40f64077877e)) (q (w 0x85c10a82a08183 0x16142af85c0818f 0x74612b809a81c3 0x1f8a0ffc2550421) (w 0x103c0554217932e 0x88622c87d48157 0x7fa115c4bb0f0d 0xb4c2e085bf0462))) (q (q (w 0x9161bf839c83ff 0x88212bc45f0fa5 0x117c3e9848d10d6 0x1f5c10b85390fb2) (w 0x2d143ea422188c2 0x1f942c9821708b2 0xb8e23087d70442 0x156430a85d507dd)) (q (w 0x223412b43158c06 0x1f5411087e5096a 0xb8c18a87db08b2 0xcba110c4610fae) (w 0x159419d425789b6 0x17dc13482f285c7 0x17bc2aa42698aea 0xcfe2c98ab6862b)))) (q (q (q (w 0x63e2ed818f0c49 0x15021dfc4570fad 0x1f8a18dc6110636 0x1844229447795c2) (w 0xff40e844a98232 0x1f5400187d283a3 0x59a1fec45708ba 0x16645c944c58232)) (q (w 0x142c10e8a590b02 0x13640ab44dd8a0e 0xabc229415789ae 0xd6449f42af8bd2) (w 0x150631486588a17 0x100432a83e30735 0x1a405445558972 0xe8402183868153))) (q (q (w 0x1004275455d8736 0x9455b45758972 0x219c43e82c30c7a 0x45415d40258c32) (w 0x14322cdc611051a 0x16d41c7421b8436 0x28341918117037e 0x16d61798338822f)) (q (w 0x99c13982f31249 0x112c22686688b7f 0xd41eb836e8897 0x19a42f282b6806b) (w 0xf6c2f142b78c16 0x434081873686df 0xb4c111824887af 0x14d422882be8493))))) (q (q (q (q (w 0x183c2ad81bf0a32 0x113628d866e87b7 0x1504372824316e9 0x186425e88c710ce) (w 0x146616988bc88a3 0x2f428c80bf13c5 0x2ec4f140bd8bfa 0x17ac16b82db117a)) (q (w 0xa1427e860f017a 0x1d3410840bd8bfa 0x2f42fe84fd038a 0xa1405d82ba817f) (w 0xaaa05dc60f017e 0x17f40cf85110462 0xb5c4ed821085af 0x2f405f85330176))) (q (q (w 0x2ee14284fd0c1e 0x17f40d1803913ad 0x84421489e4817b 0xe42c383b50556) (w 0x440d18511071a 0x26bc2b340bf8bfa 0xd4c39f878b033e 0x71c48f87370e82)) (q (w 0xab423c85370b62 0x2f405d85fd0c1e 0xe1205ec4fd050a 0xd4205ec0bd0646) (w 0x14c43c181c7017e 0xa1427e860f0a66 0xb5a05fc5a10176 0xa1427e819f0072)))) (q (q (q (w 0x2fc05e40398bfa 0x2fe2fe874c817b 0x10841b4815d0031 0x16c15f82db0bd6) (w 0x17f4142852f071a 0x13f423c80bf0422 0x5762d1860f017a 0xaae28a8909069d)) (q (w 0x2a042c18b310e71 0xd4c2d0842b000e 0x14dc0e382ab0346 0x17f414280bb02ba) (w 0x143c30780bd09fa 0x14dc0e382ab1502 0x2ec2fe84fd02ba 0xaaa0aec60f017a))) (q (q (w 0x14c40e383510346 0x2ec2fe84fd0a66 0x2f60ae860f017a 0xe2c441415d88aa) (w 0x168c00a42ab8c1e 0x1952156c34f06d6 0x17ac1dd86170d32 0x14540d183ad06a6)) (q (w 0xe41088631055a 0x14dc29881c50b26 0x2ec2fe82850c1e 0x13f405e82ab02ba) (w 0x5431883e8855b 0xd440d1851506d6 0x17f4142860f0072 0x13f4155815d0176))))))))) (q (q (q (q (q (q (q (q (w 0xe605e82ad0712 0xe205dc36b0a2d 0x3dc22240398aa6 0x49c2d88926817b) (w 0xc9419c415d8bfa 0xab61b4850e8347 0x1f5215fc3fd0fc1 0xb5e3e987e10006)) (q (w 0x832156c5fb0559 0x672106c419090a 0x41c2fc419d8516 0x13c424089b6820f) (w 0x2cfa16dc9a309de 0x3e00788fb0786 0x219c1b4c243156d 0x16e02d839086d7))) (q (q (w 0x5721c2c119089d 0x118415f415d8642 0xe2e2a589ac857f 0x7fa11bc60b046d) (w 0xc8c26241ff8492 0xe362b585b68493 0x2221c8c1090bbd 0xd24405408986ba)) (q (w 0x82e102820a8777 0xfd21a4c3490add 0x1514427405d80ba 0x84411482b287d3) (w 0x7fc16984090416 0x13d413c83410686 0x69a105c4390a7a 0x1034093819503d2)))) (q (q (q (w 0x9e41a0834303fe 0x10f410584390a7a 0x3020ffc0030856 0x2fc0cc89030d7a) (w 0xd443d240bf89fa 0x28f400d8019002a 0x82e31685d28183 0x144a159c67d0ed1)) (q (w 0xb4e0cc87f70746 0xb4c16e857916f9 0x135455b415f82be 0x3042a58a1e85a7) (w 0x82c4828409081a 0x306329853d0b42 0x6542e0840d03d1 0x13d41388587034e))) (q (q (w 0x30629e80c10f12 0x354206827901c1 0x128206ac78909ea 0x1762d083db00ba) (w 0x133c02e854501a9 0x10f40bb852109a6 0x17621580030182 0x173a060c5450eed)) (q (w 0x2c1a06ac96112fe 0x386001853d0382 0x2520bbc5510f95 0xe43db41a78f8e) (w 0x15440d341e98aa2 0xd1c24280d50502 0xf428d88c90866 0xebc30c8ba109fe))))) (q (q (q (q (w 0x7a420b899702ee 0x29141d441a78006 0x15042e784bd0526 0x24002873d077a) (w 0x2e841d781e9034e 0xf428d84170c32 0x265c070817709fe 0xc07084410006)) (q (w 0x64c25040e180ba 0x105c12584c713ba 0x7044cb8a1b0a7a 0xc02e89730942) (w 0x23842bf40e181c2 0x14244873111f6 0x64e30c80d30196 0x1904335821f157d))) (q (q (w 0x126406780c911f6 0x2343ba40c98c32 0x12840c98a190192 0x25cc1d786191742) (w 0x105c4cb8a1b00ba 0xc2a587f3107e 0x35405b8094811b 0x10cc1ca848515f2)) (q (w 0x152c5d084171192 0x20fc3f9808d0006 0x186420b83af0a96 0xc4b989971436) (w 0x272046c05d0a36 0x2341be8af901ee 0x236001843d0942 0xc29e843d0015)))) (q (q (q (w 0x27604684fd01c2 0x2740f489710565 0xc2a8808d0c32 0x27400587cc813b) (w 0xc29e843d0aa2 0x23427e80e100ba 0x10f40058176813b 0xc29e808d09fa)) (q (w 0x2e4cb809d01c2 0x125c046c67d0eed 0x13d43c4815f0cf2 0xfa40ff84170a7a) (w 0x151402e8677132e 0xb42005c00b0006 0xf7c1c6405d8806 0x2adc27589910486))) (q (q (w 0x283c43d409d90ce 0x83a05bc5f50b06 0xf7455b40c987c2 0x59410840cf87be) (w 0x14a2070c5e70516 0xe720afc23d0486 0x20aa03bc39f00ee 0x117422b881b0016)) (q (w 0x64e33383a082cb 0x69e230800b10b9 0x70607480db0e71 0x7fe081828d02f1) (w 0x19b20fdc1a703f5 0x1b0a105c0c501ca 0xc8c45b420f896a 0x105c33e81e28497)))))) (q (q (q (q (q (w 0x2bf442281a71072 0x1620d3c1fb0c0a 0x78e0d3881b08c2 0x206c02c816510b9) (w 0x1fc20f1c1e3034e 0x13c201cc039050a 0x1d845a88171041e 0x83e24f82b483f7)) (q (w 0xe40ae84b5109e 0x1fc40bb828f02ea 0x1b439c8a7d0512 0x69c09181fb00d2) (w 0x1dfc0f181651072 0x57622f885c8073 0xe60d3881b0072 0x5b443083bb0905))) (q (q (w 0x28543ce89c1096e 0x2bc05383f30122 0x3dc402885504e6 0xbc401981fb003e) (w 0xa1415382a9130e 0x47c3bf81a714fa 0x7340b288390072 0x69c40d815d0072)) (q (w 0x1b403487388067 0x43c08287388073 0x12d45638638820b 0x3c4019411f86f6) (w 0xce07684551056 0x14f450d80bf07d1 0x26604c8860817f 0x6cc5a886010325)))) (q (q (q (w 0x206c05f805f00e6 0x2cdc53740bf8066 0x48c085879d1556 0x20ac04c8653017e) (w 0x20e4019881b034e 0x69c41582a308ae 0x48a04cc0331036 0x69c4158105017e)) (q (w 0x2640cb80331036 0x2640b288388133 0x2fe22c885c8133 0x206c0d3882b0132) (w 0x106c04a40998066 0x10dc2ba80ed8832 0x123c32788610416 0x1ce401e84571072))) (q (q (w 0x39407480db0efe 0x20ac42a8099018a 0x266019881b034e 0x36e21b80ed0865) (w 0x5a4151819f0639 0x5c42558aab14de 0xbb427984eb0cce 0xe4026876116a2)) (q (w 0x15d406d80c50246 0x2640bb87cb10aa 0x43c01e801710c2 0xcc40d81a71056) (w 0x13422b8838809b 0xcc40d81a71056 0x1dfc2478838809b 0x20ac09180e508ae))))) (q (q (q (q (w 0x396019881b034e 0x394027828511b1 0x69c415810f009a 0x1372026c0331036) (w 0x196432d85c30c42 0xdcc20184530956 0x199c518838b0742 0x175c2fe8839108a)) (q (w 0x20c186845700be 0x44430882bd0246 0x2154430804d0382 0x206c0d3882b100a) (w 0x193c04c81770066 0x206c0d3882b017e 0x14fc53840338066 0x121424a8a5e809b))) (q (q (w 0x2660df82088107 0x9205fc2510895 0x92072c4ef02da 0x1494277887d027e) (w 0xdaa012c4b50902 0x124c45340e9896a 0x167a076c4eb140e 0x100c384873b15ae)) (q (w 0x241c12080ed06de 0x218c4c985c9083a 0xdec3e987cf0fba 0x3c61ba8a7e81db) (w 0x4fe1d583b50949 0x1cc41d4857f16d9 0x5962fd841082bb 0x26220bac07f12a9)))) (q (q (q (w 0x1f5c1df87d50016 0x15020bbc2210fc2 0x1d3c39983910456 0x2a8c2ba82ed0dc6) (w 0x146c3e787dd1232 0xb743ec87ab0c32 0x265c3f1848d10fa 0xd343f281770fa6)) (q (w 0x64e0e582210fc2 0x1f8c0e785f50b1d 0x13ac23e848d091e 0x8c4288419788f6) (w 0x1a6429683910342 0xa3425481c70f66 0x2d6c15a81690bb2 0x12ec3c38323070a))) (q (q (w 0x13f43f2860f0956 0x67e08885a5040a 0x265c2dd833f0fc5 0xffc2a9858704ea) (w 0x4442d2819f032e 0x1f4c0c981e905ae 0x8843f081770396 0x161c28b41938fca)) (q (w 0x71c3a3836d0342 0x11ec1868959056a 0x1f5425a860f10ce 0x265c3f187e502ee) (w 0x64c2fd84fd08aa 0x21f4372838c832f 0xd5c2aa419f8aea 0x11f4248843b11d2))))))) (q (q (q (q (q (q (w 0x71c3a380eb033e 0x3a42ec85e9051a 0xc3415c82b5168a 0x65c1a6802510ce) (w 0x1f3c3ee85a50426 0x12d40e5860f0a36 0x1f8c30c81770faa 0x1f840c98455132e)) (q (w 0xe32012c7e50442 0x19c42238b450706 0xc3c188841f0d9a 0x1f3c3ee88670886) (w 0x11f40724197896a 0x1f7422184150876 0x1f542fd836d096a 0x3ac22a89970fc6))) (q (q (w 0x67e2e4850881cb 0x65c221857d030a 0x1e1c07287d9069a 0x3dc50e8109003e) (w 0x12d40e5851b004a 0x1f8c3f281770faa 0x1f840c98455132e 0x26cc3d340258442)) (q (w 0x156c1e040e5896a 0xad418686570b26 0x186407287d50222 0x1f9401287b7037e) (w 0xafc3eb40e5842e 0x1c404c40e581ca 0x1edc072853d143a 0x38450c4099804a)))) (q (q (q (w 0x2641b888f30666 0x943db80e50a7a 0xb54012c2210fc2 0x8da012c025046e) (w 0x107c07e40998aa6 0x264c431869f008e 0x11e20184e90752 0x18f2070c36f0751)) (q (w 0x39624884eb0786 0x3b407b858d0fc9 0x123433c887315ae 0x1f8c01287db08fa) (w 0x3b611087e1132e 0x5b43a7818f0ed5 0x3b407ec4ef02de 0x2d2c3f24185896e))) (q (q (w 0x179405f41938976 0x2d6c0bc889908a6 0x64c19286110222 0x1f5425584bb0fca) (w 0x123407e40bf830a 0x6143ea84550fa6 0xba05fc217017e 0x4c424687e3039e)) (q (w 0xc8c22a82490fa6 0xbe3b580bf0f0e 0x12d43f2860b065d 0x1e1c3ea80ed0956) (w 0x23043f140fd817e 0x1f4c0ab848d030b 0x1dac07e8455005e 0x85a017c0bf0f0e))))) (q (q (q (q (w 0x1f92017c02f0926 0x3f625584b5001a 0x23c1c78b5b0951 0x1f5408c81690126) (w 0x12ac202874f01fa 0x9401784ef09e6 0xbe05f87870646 0x114c02a81170391)) (q (w 0x18445ad82b513ce 0x9408c832302d2 0x45e0c2876a811f 0x9ec4cb84770671) (w 0x13ac3f284050e9e 0xc8c04784ab09b6 0x11a0c2c0bf0f0e 0x218c439836f083a))) (q (q (w 0x2fc3e787dd09d6 0xbc01287db0a8a 0x8843f081850faa 0x1e1c0c287d501fa) (w 0x123408b4025817e 0x23c3e98157091e 0x3b43ea404788aa 0xbc01284e7008e)) (q (w 0x2822012c0bf0f0e 0x940bb402f864a 0x11e25d8b22804b 0x21a047c3f91715) (w 0x99c51080ad07a2 0x18bc1a04087840a 0xd8c1e740bf867a 0x11842b18059044e)))) (q (q (q (w 0x6b41e740ed84f2 0x16207ec2f904f2 0x208435a880d08ba 0xd0412a80fd0abe) (w 0xbe43b880ed1052 0xcc45582fb0b62 0x26aa019c279066a 0x9202cc3410aca)) (q (w 0xf1448d40ed8b62 0x45e35b812281fb 0x8e20abc48f1035 0xbca0bbc2f30b7e) (w 0xbca0c2c14515a2 0x12342794193864e 0x20ac0d3881a832f 0x6ce1708a4c835b))) (q (q (w 0x59e0b383fb02c5 0xc120e0c2811289 0x2c3b741cd85c6 0x2c40041cf8ee2) (w 0x2c40941e39542 0x106454d41e99046 0x624219843701fa 0x24ac3208915043e)) (q (w 0xba434741fb8c32 0x2740aa820c8413 0x219c37284ef01ca 0x23ec10f86190976) (w 0x2a5c21f409d891a 0x8da105c3230212 0xa3409a421785aa 0x12e42cc8ab6826b)))))) (q (q (q (q (q (w 0x2df410e82a08443 0xb2443e421d85ce 0x8ae13d822790ce 0x8de24684930edd) (w 0x8e636486f30625 0x10d2124c4611071 0x522128c9990b92 0x25dc40f4255862e)) (q (w 0x203c33e84590ee6 0x12744c082490be2 0x92450b80248493 0x1dc2124c4610ab2) (w 0x99e5a2878f128e 0x211c1c9865d1059 0xec4125867d04ce 0x164c3d685d9062a))) (q (q (w 0x156412485d507de 0x11642f685f1035a 0x92e1ae82508493 0x3ba124c2491301) (w 0x2d1c0d340498092 0x8c42c840ef932e 0x99e256834a84a3 0xd6a0cbc405032d)) (q (w 0xa0c31f4271939a 0x27443e427385ce 0x834457409d891a 0x87c1888155019e) (w 0x190427784eb01ca 0x123430c88fb10ce 0xcf2106c4bb1096 0x1502141c3410bba)))) (q (q (q (w 0x100427286e30e66 0x9ce2e68272850b 0x3d2144c99710a9 0x17cc01240f5851e) (w 0xa8e2fe80248527 0x92153c28f0615 0xa3c0d241998332 0x6a614781a8834b)) (q (w 0x92154c28f1401 0xa3c54442b3866e 0xac61588024851f 0x9205fc0bf0049) (w 0x34434740258066 0x26ec0e782dd0932 0x265c0d6880d0cfa 0x73e24c82088067))) (q (q (w 0xe7a019c0330561 0x119a104c0cf0192 0xa415042bd93d2 0x1174019402981a6) (w 0x118441440d3903e 0xb2640f80d3057f 0xf343fa42d189c6 0x89216bc47505ab)) (q (w 0x2df2171c2e90582 0x60c17381d30432 0x265c0d342198582 0x10ac00581f6834f) (w 0xac416681a683ef 0xb544a741f783ee 0x253a04dc2050136 0xe2422983f107f6))))) (q (q (q (q (w 0x4d403f81510136 0x444308812100ea 0x48a03ac803084e 0x1df417f80751612) (w 0x20dc0bc885f1672 0x166c0e4815308ae 0x200c14688a3040a 0x109203ac1110c22)) (q (w 0x228c10380751646 0x115c41b84bb0c22 0x200c146817910be 0x2c8c3af40758222) (w 0x2c2409180730137 0x12ec03a8b390efa 0x5e442f8457106e 0x1d60888803051a))) (q (q (w 0x123c20284bb09d9 0x1a444c875f10be 0x5b407a8123009e 0x4d600b842b027a) (w 0x5bc2368acf0299 0x1443af8453080a 0x5c0a9812100d2 0x14622b88370976)) (q (w 0x114c23682d7029d 0x29c057812d00ae 0x11c3af842500fe 0xad409382ff00a2) (w 0x54c308831b0892 0x115c41b80170222 0x1094520405180ea 0x217202bc2070ebe)))) (q (q (q (w 0x2c8c02b40a7932e 0x15402781c3047e 0x1df430884bb00a2 0x1d422b8837026a) (w 0xc9415e404f8222 0x4d43be804f10be 0x44403a8457106e 0xbfc12a8150809f)) (q (w 0x49c15e4051840e 0x2c24091802b00a2 0x46008801302a6 0xad447189970551) (w 0x217a009c127047e 0x21744a3802b959a 0x1092028c3010446 0xca40d1885d032e))) (q (q (w 0x217c4a380a680af 0x4c103805100ae 0x20dc008877d02da 0x13c088861108ae) (w 0x2652008c1f71052 0x3641d640138306 0xf242bf404f81c6 0x15e55682da80a3)) (q (w 0x10ac2468033103d 0x48657e882880eb 0x9e435282cf11a5 0x4b45b88770825b) (w 0x12341ae80250ac6 0x18cc15f881f1606 0x9609088291042 0x20a401288951055)))))))) (q (q (q (q (q (q (q (w 0xd0a012c8290c0a 0x20a4149833d0566 0x3b419080be8243 0x2c0c41440bf8242) (w 0xa7c0a187be81db 0x486068848f05d2 0x484096c9971055 0xafc40f80bf01da)) (q (w 0x1dc2012c829004a 0x142012c0250cfa 0x7e45338b9b0312 0x2fe1f581cc80a3) (w 0x182c10b8b4b00b1 0x14843304059864a 0x10e021867a81db 0x19d455683691195))) (q (q (w 0x15d4395872f1536 0x212a090c63b0afe 0x87c09041358976 0x123447d80e50586) (w 0x48630c88670ae6 0x1a6034810f0245 0x43e1ac84030735 0x50e26084c90751)) (q (w 0x536527823512f9 0x1844213811508a5 0x53e2e38b2a822b 0x86a0a9c03b01b5) (w 0x170c2aa4197843e 0x170c142855c839b 0x1b8c33f85070e0a 0x1cb20fbc48b14b2)))) (q (q (q (w 0x141c1bc85810076 0x155420085c30736 0x11ba0fbc48b03ee 0x21cc414421b8aa2) (w 0x297c37f8022843f 0x130c1f242238e1a 0x10a11ac0cf0b2a 0x861d0839b0042)) (q (w 0x10e11b81570efd 0x55e0b3888f02c5 0xc7a0b3c0591059 0x9e418f41f383e6) (w 0x6660cc831e846f 0x9563b18b3d0f01 0x48a115c22b0ea5 0x133427742798222))) (q (q (w 0x1534001428580ba 0x281a149c7290e6e 0xa067c4c3019e 0xc7a159c85f0cee) (w 0x25dc158406b80d6 0x14e4135883c857b 0x9ae12484611062 0x96215fc6a30ecd)) (q (w 0x123420b832b0a72 0x9640bd82be84b3 0x22320bdc26b082e 0x5ee135817b096e) (w 0x966230867d0ee5 0x1e020bdc17b057a 0x19f412487771676 0x5ee15e825902f6))))) (q (q (q (q (w 0x5ec012c4590049 0x69c012417b8c26 0x961d8861302f6 0x5ee17484930c89) (w 0xc7a012c45f0049 0x234c18f41a783de 0x19842f288d083df 0x92619285a10c0e)) (q (w 0xfc42de82510675 0x29ec4cb865f0756 0x26604c85a1064a 0x197c04c88b309bd) (w 0xc94330862d14f6 0x26612485a10c0e 0x2d4a124c2c31529 0xe32128c4d909ae))) (q (q (w 0x3f4026425987ce 0x11543a0404d8af6 0xaf64cb873884d7 0x42e304810b0d29) (w 0xaba128c4d104a1 0x182c07642af8bc2 0xafe2b482ca81db 0x2a6a161c56b11d1)) (q (w 0x94c04342cb8ad2 0x6160c98184810f 0x20a0a6c23b0299 0xe0411a4083891a) (w 0x8d61d384508327 0xc7a11dc26d063d 0x98c18f425384de 0x9b613b831e84c7)))) (q (q (q (w 0xc7a137c55f063d 0x156c18f42778aae 0x7760ee831e859b 0xc7a039c073063d) (w 0x1bc18f407180e2 0x7960f2831e80df 0xc7a0dcc1b9063d 0x6fc18f41bb8376)) (q (w 0x6560ca831e837f 0xc7a0cdc19b063d 0x78418f41df83be 0x6f60de831e83c3) (w 0xc7a0f6c1ed063d 0x7c418f41eb83d6 0x7260e581c883e3 0x9420d2c1cb0349))) (q (q (w 0x720e5c4ab0242 0x2cdc17a82cf823a 0xeb422b8b5309c2 0x18443c583b30772) (w 0xd440ea84530956 0x184439b843d06a6 0x136c0e5873e83ab 0xd441a287250952)) (q (w 0xaf427f83ad06a6 0x2df20eac1d50e6e 0x752009c2e70026 0x72c39b41d588aa) (w 0xd1439284550952 0x42c39f83ad057a 0x1e2c27f835306a2 0xa8c0cc85148397)))))) (q (q (q (q (q (w 0xa8e22b87448333 0x69216ac4591005 0x5f439f41a5845a 0x115c5a9817d841a) (w 0x1c942ec85fb0e6e 0xee41d682bd068a 0x143a116c1cb0766 0x8b40d2c515034a)) (q (w 0xd541a781d50562 0xb5e11b81f0845b 0x115439b8497059d 0x44415a81dd057a) (w 0x1cdc106873f0a42 0x72c1a2872508aa 0x14540ca82bd0332 0x7560ea8355069e))) (q (q (w 0x17642fd817d0e6d 0xaf41a2872503aa 0x6fc29b417d8396 0x42c4bc88988397) (w 0x1d4439f8073015a 0x13ac1ff8405044e 0x1cdc5a984ab091a 0x115422b823708a6)) (q (w 0xd4415e86110222 0xecc1dc83ad06a6 0x42c16082b08217 0x5f4151410b85aa) (w 0x2bba085c22d0216 0x115c39b8b5306ba 0xecc1dc83ad08aa 0x17c08587290a96)))) (q (q (q (w 0x165c2dc865682fb 0x9bc2fd851483ab 0xa8e09385b4845b 0xac2152c1dd0549) (w 0x654152c2a50352 0x164c48580ec859f 0x2df4294800705ab 0x15e4151801d05d2)) (q (w 0x1d04156819906f6 0x1d0c22a82a50a8a 0xaf416781bf0372 0x10ac1d983b906aa) (w 0xd3c0f081dd0356 0x66422f88028333 0x77619280be8333 0x23bc14c86370381))) (q (q (w 0x11543a0894b163a 0x62c3d48a670afa 0x1c941a282c10312 0x7720c5c4f9057a) (w 0xba0e0c60b05ba 0x252c2c981ab0c16 0xbe22a8741090e 0xad20eec4930ad9)) (q (w 0x15e4290863f017a 0x8b41568199032a 0xaf41aa834f04de 0x89447882a0817b) (w 0x18fc30b80ec83c3 0x145c2bc85af0b0e 0xb040d281e10302 0x17ec3a0837b017a))))) (q (q (q (q (w 0xbc0e0872908aa 0x146c15e8355069e 0x2f61d983b906a6 0x10ec2fd818b0e51) (w 0x3b60738353069e 0x9ec0ed80670ea1 0x232c186833904b6 0x1340c481d5115e)) (q (w 0x2e44392834509f2 0xaf430c85470582 0x42c08f8740809b 0xb74170804d0e52) (w 0x3b423e864111c2 0x18642a38ac9003a 0x13615e80bd0e7e 0x4ea05ec6450579))) (q (q (w 0x1a6c19c814905b2 0x10ec23e80bd05ba 0x1d140bd801d01ce 0x7c4039808508ba) (w 0x16141a983b9046e 0x143c0cc81950af2 0xd3c2fd826f045a 0x1d0a042c2bd06aa)) (q (w 0xd441aa802f0282 0x1d0423e8b6e817b 0xd3c2e8860d0876 0x195434c874081db) (w 0x3b42988593168a 0x18641a8835306aa 0x5f40f940ed857a 0x81413187410352)))) (q (q (q (w 0x1ca42c985ad090e 0x2df209dc7430766 0x15e43488b9b04e2 0x75409d82370b76) (w 0x3b43a184f91722 0x186459e801d01ce 0x1c941a280bd0e7e 0x214394854b057a)) (q (w 0xecc27183ad0826 0x9aa09dc751080a 0x1d0c017873f15ae 0xbe0428729057a) (w 0x2bc03f81a903e5 0x7407380ed07fe 0x1cfc13680731592 0xbc16680bd0276))) (q (q (w 0x7615e80850e52 0x74017c45d0e89 0x126c0ee8744803b 0x1734140845d004e) (w 0x2e243f486b90542 0x21621582bd0312 0x6942a9804d0e85 0x741aa834f0bf6)) (q (w 0x1343a2402f805e 0x68a026c01d08ba 0xb0a05ec73f0cbe 0x3b6509857b0aea) (w 0xe3431d819f16bd 0x3a45a2823501da 0xb9c0268743017a 0x1d140428a6705ba))))))) (w 0xaf4392834508ba 0x62413585510582 0xac400e802f0e52 0x3b))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,15089819494550180372486),(3,139649050722388),(4,67),(5,123703179010133),(6,17114579103),(7,572025879132741702),(8,1116958683990237215),(9,314474552747524545036884975624),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,959346993972412537),(16,123616502338688522714783762),(17,97926828761958442332684358),(18,249),(20,382838957433856005),(21,136351254036600),(25,1013427578130604118),(26,14228693133),(28,1134987380178100348),(29,14647097636781151133702),(31,8191322737215597158545),(33,1135023664799686749),(35,69825498177553),(36,3136266277243238670357),(39,112710479159430),(40,110016861689816886983172137),(41,604184865318429912084599324680),(43,551278538441917069414191843611657147613216),(44,255),(45,15436669079),(46,53332018831392),(52,118207433285767),(53,9195020328),(55,79723788017704),(56,9195003944),(57,9731907624),(58,7895769480027804713045),(59,97926828761958441661038596),(65,309517049787042104611669819408),(67,7047444451863477420164),(68,468429892758446116),(69,69827377356839),(70,15435874332),(71,15436669071),(74,32039855016569794759639046),(75,17613609731753707957505723450309787652),(76,17114652896),(77,9150233644883486949407),(78,4686035998007666163743),(79,76473081477266688846233745),(81,1824030971037630470),(82,1099008066954502340),(83,16644014200),(84,936836143399403655),(85,923334141549879436),(88,16980099246),(89,2072735),(90,1116980128896811128),(91,1139536612960993444),(93,73753182891143743805882501),(95,135255366811836),(96,1035913684323213340),(99,252230719479586836),(100,69827377619015),(102,68725986926624),(103,40545916528959929167993123976415666246),(105,117655865131094),(106,2474706541639984282934696663859250),(109,3911124121526621863942),(111,8117526762517597233299),(112,8275485593014081778220100504617026),(114,563017030140936269),(116,572025878663061551),(119,53332153114644),(120,468427693399597064),(121,25388954971033592498561030),(122,7822122130718134927413),(126,68727664648261),(130,1135025313731870844),(131,87421107708039),(133,1031442521966821508),(135,468427693265363014),(137,117108659953811),(138,122060220711059),(139,7895882084865453203542),(142,17114202269),(143,572014334193705047),(144,314474552821509703907871989826),(146,572010484829167638),(147,1564844),(149,563000536124137532),(150,14362312790),(153,1139531116677685405),(154,69825498406943),(155,68917036327809877375901734),(159,1135030266232471759),(161,123315119551120690450546719),(166,572014334193311791),(167,4612240011762847883309),(169,982956431121395484359301439494),(171,7010514936568910889104),(174,8275532635339926829490472726577196),(175,468430990793498671),(176,32039855025575894637199399),(178,1062976521022120100),(179,14362329174),(186,936843840786145422),(187,66497893664223128965972104),(188,17114218646),(189,563009333559205917),(191,563003285573984285),(194,6973585418524692717709),(199,1286289),(200,1008892638194090080),(201,572025879065714767),(203,468429891147636781),(205,125905155432488),(206,105015374389413),(211,1044926384022028328),(214,138552828133500),(217,68725651234869),(218,10847153946333620658216),(219,1324114368627269641),(220,11745419304),(221,127005338427432),(222,11208286248),(223,15503515688),(228,1035923583015108649),(229,9076843046387410583592),(230,4685941423515808424004),(231,562996686222499860),(232,131402243891334),(234,4686022491058282971183),(239,91820295004200),(241,68010121097625910757654649),(242,128104312938536),(243,15301836900),(244,8486515701484524347494),(245,792724804889280552),(246,1044931881714614312),(247,1556520),(248,1044931881714384936),(249,1044931881580167208),(250,9371648620262064889941),(251,778600532259430527968261642832768116630616537669873008661),(253,172884213733434103396765653624379148673044),(255,2089107),(256,999920074226901139),(257,37480611392548597035008028),(260,572025879132758024),(261,15503687839),(262,38388006936217796204838943),(263,7010438345135252815959),(264,12483674284),(267,2089191),(268,314474553374930016325123514406),(269,4464364293807875080199),(270,4686035975465530138644),(271,9150548896857805537302),(272,572025878662996015),(273,144297005566901784471458764106455837065232),(275,792703361794949212),(277,64077754475571705128058896),(283,1450024),(284,3910993502291873857566),(285,11879686184),(287,135251608567958),(290,468430990658830343),(291,69827377872958),(292,69826370838587),(293,454910295165706260),(294,16979984551),(296,1004420928095117408),(297,97318390079528),(298,9371648630159615959137),(299,1148553159339401373),(300,4095636603756207259692),(305,11879702568),(306,139103456428220),(307,53332421566486),(308,1302685),(310,11879456808),(311,15638241320),(313,4612235503215418187821),(315,128108608659496),(316,14429618312),(321,2072766),(322,171519927166718675446301482841312889929758),(323,711654512695975969),(324,1015915),(327,954848892909838389),(328,140203236565158),(329,564564736369625805149405110313),(335,4612100382582011887636),(339,9298010295745312423989),(340,1135011021691519029),(341,1044962122311327879),(343,999917328065257639),(344,52),(345,9372063008604333727829),(346,12752044182),(347,1148548761762906278),(350,80273342496892),(351,4021840609816753848364),(353,33551455035463848864268334),(354,2535563671855448907461402672087084),(355,10404369015075768598555),(356,14362083414),(357,32946918338680239438708780),(358,15638257704),(360,15101247574),(361,38388006931717495716503634),(362,140199410892911),(363,127554490007592),(365,2535563673064706714421764238442528),(369,37783396389383304949039133),(370,2066274051777483743252),(373,262474421489161483201370275844),(374,468427692124217361),(377,12685000861),(379,139100905914525),(382,1360031),(387,9150287688079015387221),(396,12818825246),(406,53332622417937),(420,1787980734951317508),(424,109411205955716),(426,124804368744580),(434,140204511649982),(435,11953940565911115702276),(437,69827377741871),(450,14429864095),(451,12027736550504854511622),(454,4095636594410358423596),(455,126457663250566),(456,127006210777233),(457,17046683676),(466,752158319288533062),(468,15053020595190753755202),(470,112709740839044),(473,113809252466820),(475,123158120890398),(476,120406322233476),(485,1639370194458026028),(489,139101979844796),(490,626471413061271037147977580700),(491,116558367064148),(492,486445391383175204),(500,1135033558257049705),(502,468429893161099300),(507,999893685947777166),(515,17114808542),(520,1099008066954502308),(543,127005137035414),(550,311992023466418580665611681858),(557,876630),(564,4611938249146934599721),(565,990895282651799685),(568,463926291520200745),(572,127558852821167),(573,137998776655966),(577,980486898419940586668159139869),(589,31435281412775142526058503),(595,139104060407987),(596,999917328870719647),(607,15235268758),(613,8560329672983143260247),(634,126459139006569),(635,1139540463600836804),(637,544992186539229222),(640,5963285945831437137960291096641541),(641,8191286718314182787217),(642,3394583748519991353364),(645,53332018872397),(654,139103724937380),(655,270246767524741139),(657,4464607518428148318249),(661,69825901322327),(669,8523143429417253658646),(672,13503588686185123004494),(673,270248416993779732),(682,4686022491057880162372),(686,98531291680774055686422596),(688,8523143442613607841879),(694,3099179116718851145732),(696,609136323133165828765366542398),(698,69825498677327),(699,1008923424519667808),(703,1639370194458083372),(709,16980345005),(717,14429765779),(718,1648378493358686254),(722,15503556758),(724,2150170653798176453410861072367660),(725,123314344747336099095494722),(729,6973324154214457688105),(730,104465417224349),(732,468430992672546863),(749,1441949),(782,17046528094),(785,16980091054),(787,140204243271857),(789,140204243140780),(794,1035945022283628572),(801,572017632124198943),(803,1139525066746372232),(804,1523889),(806,16443228326),(815,17114652849),(818,140203706269886),(821,1751936540138848260),(825,14429765791),(826,1751958533056086060),(827,1144040757646008425),(829,1842008532686258180),(830,157),(832,1010196854899879905402200621122),(833,50583239565331),(834,3350797),(835,14228095060),(836,1556653),(841,118209446723743),(843,3186967),(847,3350807),(848,3186971),(851,3350811),(856,3318049),(857,563009333156831302),(860,37782658519624205864443945),(864,3252519),(867,3350823),(868,1769972931565568044),(870,1783483730447679532),(871,16912310364),(872,1819512527466643500),(873,1842030525603495980),(877,3285297),(879,3350833),(880,14352044320389790793794),(881,14499618272979467206722),(882,69825297096763),(884,10671521928),(887,3350845),(888,3187007),(895,3252549),(896,3318085),(899,3252551),(900,14942340130748496445506),(902,14610298737421724516418),(916,1026900988382969956),(923,954843394345042004),(927,1143994578694602878),(928,963850593599782998),(929,1035908187637710950),(930,1008886589873487968),(990,846773495492747358),(1012,31435797858561011640344617),(1014,563017030140600349),(1020,136349576364152),(1025,1116972980930379896),(1032,1026937271394050132),(1061,69825297080351),(1073,56631157776466),(1075,69827377741886),(1076,51682885672982),(1079,69825297276990),(1080,108313439240333),(1081,56631157776406),(1083,51682885394454),(1086,69827377725500),(1087,954846142989500446),(1091,1067469668241670228),(1092,495453140528439366),(1100,17114120342),(1103,135251876823103),(1105,135251877003414),(1110,139103590645948),(1111,262470492037476332793191841836),(1113,17114202271),(1119,121504558719036),(1122,806175123181961236),(1125,69825498669118),(1130,118207634505758),(1135,16979984541),(1136,563017029805056045),(1146,572010484829143110),(1147,31435797804513967284232230),(1149,69827377856604),(1150,436895898602479645),(1151,3837174995301750185989),(1161,130306959974522),(1162,3394583746320766631956),(1176,68725651431484),(1177,563003285440069692),(1178,3136252768095167610900),(1182,69825297104947),(1184,436900846605959197),(1187,572025878662602781),(1188,572010484829167686),(1195,86321730297989),(1196,9224480056518695886995),(1199,9933226007),(1201,572010485164269597),(1202,10067542025),(1203,116561924366501),(1207,563003286043729937),(1209,1144039658134380649),(1213,4058752127208035762198),(1221,14429962406),(1224,314470321470415540720478142508),(1225,468430992404308006),(1227,253),(1229,463926292661051433),(1234,56630687973398),(1235,86321730224261),(1241,105011884302430),(1251,9372062950879570657340),(1252,572025877991768095),(1253,7822131125819338842196),(1256,55531511914516),(1257,495453140528324646),(1260,1148555360443285615),(1262,1026907584580100126),(1267,122057536037014),(1270,8117414159882394960005),(1275,792725353370058887),(1282,74961222798610191639552029),(1285,9076838540037124833391),(1297,135254360080550),(1300,54432000286740),(1303,135251876896918),(1305,61),(1306,572010485097603104),(1309,8191210140077483237511),(1314,16912310332),(1319,69827176046639),(1322,11216192405648418635792),(1323,1144032512986611838),(1325,6087893949474475917320),(1331,562982392772861988),(1338,118208171507848),(1341,140203236507838),(1349,572025878662856735),(1352,572024229395554366),(1363,12752224401),(1364,116004651442244),(1365,9372080983420290474079),(1366,122408425186410819356295234),(1367,119688342092277903713206338),(1371,69827377872990),(1372,8117490733720443977873),(1376,67102983763327300746215558),(1377,14295171158),(1380,572025878662783005),(1382,2089136),(1387,4686036011203013910615),(1400,139104060407965),(1417,923334691171475592),(1421,114358941221000),(1425,53332622434321),(1427,968378385436033174),(1431,831924723608170158329017245737),(1434,140200484135007),(1438,68725986533393),(1440,121502545199184),(1442,572025879535558743),(1448,1134986279256858705),(1450,1144031963700273247),(1455,69824827506767),(1459,1648378493358686257),(1470,69827377856572),(1473,572025878663061566),(1476,3726512549656854413353),(1480,572024229798355023),(1483,2576170584953281332432423753203756),(1485,68726724976693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1544001810b0e81 0xbe394801d0e6e 0x13fc14984570e81 0x222026c01d005e) (w 0x6240268745091a 0x1cdc15e802f0a9a 0x2742017c2b1003a 0x12340448933052e)) (q (w 0x1ca42a5804d86ba 0x72a042c2bd0216 0x14f42a287430c1e 0xd5404287410006) (w 0xd44158801d0e6e 0x115c0f1402f805e 0xee41d9802f0e8a 0x200a00ec01d075a))) (q (q (w 0xbca00ec01d004a 0xbe15a83390372 0x145a05ec1190646 0x166c00e40ed8bf6) (w 0x42a016c02d0217 0x1844511410b80e2 0x94c03780ae8277 0x98c108406f80fa)) (q (w 0x2df4416407d8476 0xa3400e41419056 0xc342f385708293 0x14ec07b82b50576) (w 0x14020bec60f037e 0x1b041a4800100ca 0x6f408d82b48003 0x62e13681f28237)))) (q (q (q (w 0x43608681bd1131 0x4ec0f8828b00f9 0x42e0df810a80fb 0xad415d819d03e1) (w 0x7940ef80528277 0x20bc09185fb00be 0x6ac0de84fb0aee 0xc8c08484bf056a)) (q (w 0x1b1c0da84c70f22 0xdec295800f0752 0xc40788330fde 0x20dc4cb88390326) (w 0x131c1a44053804a 0x6ac27d8076832b 0x42409182b500be 0xc0ca87910646))) (q (q (w 0x3c295870d0dfe 0x265c41c819306f6 0x20cc3f78025106e 0x6bc59788ae80ef) (w 0x299c0eb839f03b6 0x1b8438a818700ca 0x147a032c7ef1066 0xf43b9867b05d2)) (q (w 0x1dc062857701ce 0x14ac00783a900ca 0x203c41987ef06f6 0x265c41c81930006) (w 0x9441b80530582 0x66c00e40538562 0x48c0f981bd0206 0x1514029406585ae))))) (q (q (q (q (w 0x5f2029c025106e 0x42403bc791098e 0x1da0bec0531062 0x6fc0be82b50646) (w 0xeda03bc0531062 0x20e415a830d1392 0x15dc4b2417d932e 0x5f40d581c703ae)) (q (w 0x14c41887910212 0x203c15881890582 0x20dc03b854d0006 0x43664195804a) (w 0x299c41981ab0432 0x153415882c10312 0x1dc0ca84c706d6 0x20dc4cb883900a6))) (q (q (w 0x15840be4199804a 0x6542638199033b 0x20c20cac0531062 0xf8c1c64199833a) (w 0xb0443b844708d2 0x212c1b58ab70562 0x20e40298077098e 0x6760128837132e)) (q (w 0xa3436880a30e89 0x3e42d282b90426 0x71c0ce80f701f6 0xdac425830d0332) (w 0x20cc3f784c71392 0x20e402988310c1e 0x244c21d40a3932e 0x203c2bb836d01da)))) (q (q (q (w 0x1d140d085510006 0x18642ec85e9051a 0x20bc27e89971072 0x5f40e3843f032a) (w 0x1dc05187910212 0x14c4188025106e 0x28c3c88109145e 0x14e02988310c1e)) (q (w 0x7c203bc0730245 0x23da051c1bf059a 0x26441d40ed8a9a 0x15144e9409980a6) (w 0x3e64188025106e 0x150a07dc32503dd 0x27644e9417d85c2 0x5e444c85e50356))) (q (q (w 0x14c41d860b064a 0x20dc04c88310a8e 0xd020cac0f7004a 0x151c4e985930c4e) (w 0x14c41d83250c16 0x9441b80991062 0x12ac2c982b68333 0x6761bd844712f6)) (q (w 0x65419281990356 0x20ec01288370a8e 0x65604c883100a6 0xc9444c80f70339) (w 0x26441880531076 0x9441b85450356 0xb520ccc0991062 0x2fc0dc80f90452)))))) (q (q (q (q (q (w 0x7c40f9860b064a 0x20ec0ca80990332 0x9bc09b40bf80a6 0x26441885450332) (w 0x2660128837032a 0x1ac03881ff0039 0x14c41d8099017e 0x14e0ca8237032a)) (q (w 0x154c0d58a5b0a29 0x69a04cc29109fa 0x16e42d440bf8276 0x264432b8889156e) (w 0x142207cc61909f2 0x207a09bc57d031a 0x8dc46f413b80a6 0x6563048256831b))) (q (q (w 0x24520ccc2c10a09 0x62416080d1091e 0x28c035810a833b 0xf541e980b6833f) (w 0x66448a82dd0302 0x34442385830bea 0xb04215819d091e 0x6400d801c816f)) (q (w 0x1c400e4015802a 0x6e146801980d6 0x86065842f0041 0x44400e8019134d) (w 0x66606881ce8197 0x2fa0cec26d0671 0xaac0df81110216 0x7c20d0c27709fa)))) (q (q (q (w 0x68e16682630376 0x7220d2c1b10435 0xec04b41a7849e 0x107c07282ea812f) (w 0x110c223801f0b8a 0x205407b83d704ce 0x15602a81a6803f 0x1e3443f8a3b0039)) (q (w 0x76c11e81b6834f 0x13ca0d4c18911ee 0x6de1cc806702e6 0x7ca0ddc0630129) (w 0x5c09c419b8336 0x23c02d838f02d6 0x7e41658b9a802f 0x12a40ca801680b7))) (q (q (w 0x18b4304862b040e 0x19942d38a7b080e 0x3ac00e4017864a 0x23ec47082ca81d7) (w 0x5ae0fa881c8273 0x1cfa0cac1bf0ce5 0x4520e0c0d901c6 0x17c00c839f06e6)) (q (w 0x72e191811a822b 0x12340e7c18d10c1 0x620eec05909e6 0xb340df807d0b36) (w 0xf40e0812280fb 0x2164258870d02a6 0x24c23280148383 0x295c0e0879f050a))))) (q (q (q (q (w 0x2c4c05780ad00f6 0x13943b1807304da 0x7741ff84050802 0x17402c8859087a) (w 0x100404181ce8383 0x70427884ef080a 0x2402c8859103a 0x21607180848383)) (q (w 0x8dc0c680bd1555 0x13cc24680e380b2 0x171409c80e2839f 0x12e400489d10866) (w 0x235403d8b1a81c7 0x77653a81230e96 0x804097813f1581 0x1c400c874b11aa))) (q (q (w 0x38c06281dd00e6 0x2abc0a9803d031a 0x17451a800909c6 0x13941ff84b90956) (w 0x1c625d81cf080a 0x1394038818d0d9d 0xd0a038c1c1039e 0x1ec0828123028e)) (q (w 0x6343b080731636 0x20c27883ff046e 0x13c427784050802 0x2402c80710c3a) (w 0x1e3411b80bc80e3 0x51c091407b8976 0x219c1868111033a 0x9b4057818d1036)))) (q (q (q (w 0xffc202875300e6 0x704038807b09e2 0x1ee1818aa680e3 0x1e040cc899710c1) (w 0x265c02140bd80b2 0x1d92082c4f301c7 0x262a09fc79d1592 0xe14049838f055e)) (q (w 0x1cc05681950646 0x13409c40ad8ec2 0x13625784b90c32 0x265c09f82370159) (w 0xf402684bb0956 0xffc20284e502a6 0x1740048aaf020a 0x116c03880bd0972))) (q (q (w 0x9b4323403d887a 0x1d243bf805d80e6 0xffc20284010106 0x1874278894109de) (w 0x1c402c8009007a 0x12ec059878c807b 0x16440e8ac91036 0x1743a940ad8ede)) (q (w 0x2b427883ff080a 0x16440e8ac91036 0xf6038803d0ede 0x46c15c828d0195) (w 0x364042405d8c22 0x21608a827880e3 0x262c19c81b90c45 0x1d8c18c826d015b))))))) (q (q (q (q (q (q (w 0x6640b6817110c2 0x4fa05ec0590f02 0x140c1c740cb932e 0x149c0ca83230eb6) (w 0xdcc1cf80610082 0x10cc06d84150952 0x214062828f1452 0x12e425580cb0232)) (q (w 0x2f427384e90976 0x19f421e845b007a 0x21bc146889e8083 0x314018843301ea) (w 0x4440398279015e 0xffc143826d0c22 0x188c5a8403189d6 0x8ec03782270672))) (q (q (w 0xa2c0dc801d0422 0xe140e5898b051a 0x13ac01883ff0646 0x19f405e804101c6) (w 0xc8c0564031807a 0x2b24059881a8083 0x20743b7816d0f1a 0x16401e867d0062)) (q (w 0xf630681a08063 0x18602c867712e6 0xf64ee803d0f29 0x2fc13c81bd00e1) (w 0x151401e406f8c22 0x219c0c683e8807b 0x1ac01e810b0976 0x174037830d0646)))) (q (q (q (w 0x176018853d0222 0x182016c02d03d9 0x7ca02ec03100ba 0xf40c083850036) (w 0xfa44a382e9053e 0x30424780d1132e 0x8dc0cf82370a7a 0xf6018805d00c2)) (q (w 0xb5a02ec13102ad 0x6fc1558237005a 0x20442a2881309fa 0xb6018853d007a) (w 0x13640a280ab0029 0xcc4048803f02c6 0x4cc08c82f70612 0x5d426c83f68063))) (q (q (w 0xf608c840b0126 0xfe02c813d0725 0x1861cd81bb073d 0x13a035c0951551) (w 0x2042078ab90152 0xc409980150946 0x213c3ca875b007a 0xbdc02781508063)) (q (w 0x29423c82ab006a 0x16242fa84fd0aa6 0xd740e683ec806b 0x624044406f8312) (w 0xd5c2c184f680e3 0x1c14125855d0f26 0x11fc2d586e30042 0x259c05240858916))))) (q (q (q (q (w 0x14742c185f5006a 0x2140378792806b 0x20420780a880df 0x4cc04f8015009e) (w 0x10f401a806f007a 0x265c3b0401588fa 0xf60c182ee806b 0x16541bb85c30a45)) (q (w 0x190c457404f9722 0x2314451406f9322 0x75a040c5ab0042 0x76a042c0630362) (w 0x1406389350732 0x84c0c18081010a 0x11fc25d813500de 0xa6a040c5ab0916))) (q (q (w 0x3fc14080b9058e 0xd7c216837f0cf6 0x11fc03382ed073e 0x1014010869f0d4e) (w 0xa40d280968113 0x7e40fe86e504c2 0xe40bb40298582 0xe1419c828d030a)) (q (w 0x265c3ce827b0646 0x16ac0408089006a 0x116c004847d091a 0x444308813d087a) (w 0xb4160803f009e 0x54c0c180848103 0x11ca037c70d00de 0x106430f88cb02aa)))) (q (q (q (w 0x13ac277840300de 0x114a037c4bb026a 0x1ae1b9837f00d6 0x21410a814d04c1) (w 0x101436e8153034a 0x43c0308aad155e 0x13c25584af00d6 0xc4a042c2c10d06)) (q (w 0x232c014837f02be 0x1b8c37886db02a6 0x1aac35486af0d5a 0x13bc202840302e6) (w 0x204037808509d6 0xb41608009009e 0xfc09e843d08b6 0x1e2014c1110c22))) (q (q (w 0x1140eb80a10306 0x19c1cf83870096 0x1be179820a808b 0x13f42a9879d08f2) (w 0xd4018801500f3 0x92c1af81e7008a 0x139427380210aba 0x1a14246813d0976)) (q (w 0x122c37187050b56 0x5621e845b08fe 0xf614d803d0539 0x75c0ec818314a9) (w 0x18c1ce804b05da 0x188401e842f000a 0x1cec00a85410b8e 0x16ac38486ef0dbe)))))) (q (q (q (q (q (w 0x123409e843d08b6 0x542002c48b08fe 0x255c03f82bd01b2 0x154c2d282ab05fe) (w 0x4444cb884f09fa 0x7dc0cb87e8802b 0x11fc246835d0496 0x3fc09480b8808b)) (q (w 0x1b9c34b86a10cd6 0x19542e38621007a 0x10bc21683e306f2 0xbb40b7839f06be) (w 0x79c00a803500ce 0x12e420084f1008a 0x11f4246847f000a 0x116c01682c10012))) (q (q (w 0xa401f813d087a 0x9745cb80d4800b 0x75c0ec8183052a 0xe5c354804b02e6) (w 0x10c421986e1012a 0xdcc22984150a16 0x1c42ba84f300c2 0x5625d84af0956)) (q (w 0x79c018899700f1 0x542028403009a 0x10f422d80090976 0x444308803f027a) (w 0x1403886830052 0x16ea00ac02d0582 0x161c0ba839103a2 0x154c2d282ab05fe)))) (q (q (q (w 0x265c427827b09fa 0xffc202803503ce 0x1c400a812109d6 0x240888029000a) (w 0xfc21e845b005a 0x184408888a2800b 0x1dd42c1858b094e 0x5ac021848f008a)) (q (w 0xb04004805908fa 0x1421e845b005a 0x66405b8860802b 0x213a014c4e30f02) (w 0xb7c10588af03aa 0x10643ce835905ba 0x10dc2828a290b8a 0x34417288fd12c6))) (q (q (w 0xc616085750efe 0xb74042820b0eed 0x27443e81210eca 0x4444cb80311592) (w 0x1c4308843d08b6 0x140148009002a 0xafa002c059005a 0x92200ac4691712)) (q (w 0x97c1b982031416 0xe7c14c81ab04ba 0x204c2e581d703b6 0xf642848067080a) (w 0x99403d81890ea6 0xc0c0938579110e 0xb04319858b15e2 0x8a014c13d102a))))) (q (q (q (q (w 0x13c59182610352 0x1afc36b84010192 0x22bc11c8701155a 0x5f410e86d10d92) (w 0x11ac0d340318582 0x19c25587530402 0xbcc3c681d90caa 0xc4411e8a4f0486)) (q (w 0xb0418680310466 0x1ba018c619102a 0x264445788130466 0x2a2c1238a910f1a) (w 0xb0410e817d0062 0x124430c847d102a 0x1a40a440318902 0x1d4c08882b912ae))) (q (q (w 0xd630884bb1646 0xb2c38083670aa9 0x299c5c4872f030e 0x9fc5cd82e100a2) (w 0x1204248861903f2 0x9f40d58692807b 0xfe16084690432 0x74c16582970c7d)) (q (w 0x88411e8a4f01da 0xd43c6803f0472 0xb41608009061a 0x1440e8619102a) (w 0xd9a01ac0c500b2 0x9042ae80ed11fe 0x1bfc383899116ce 0x2abc01f873b0da2)))) (q (q (q (w 0x2a443c684e5155a 0xd45458867048e 0x12442408031007a 0x10f4014881b0c32) (w 0x205401682c10012 0x143088059103a 0x2b0c40c402988fa 0xc1c01ac43d0063)) (q (w 0x123c018403f831a 0x10f445683030efa 0xd74286404388fa 0x2bc42bc81890a9e) (w 0x210c01a848f0efa 0x11f442e803f0086 0x12340184035906e 0x115c21e8837006a))) (q (q (w 0x136c00b4031804a 0xe142f48ac910be 0x17a402a8b26802f 0x8fa01ac08f0952) (w 0x1e6c020823b04c6 0xfe30881110022 0x21a01ac03502d1 0x48c0f58623006e)) (q (w 0x1cc12682830686 0x10f45614037846e 0xfc00b885c8083 0x5e008879b0efa) (w 0x1d7c0e4822f13ed 0xce44b782a9054e 0xd4324885d0956 0x262c1458017132e)))))))) (q (q (q (q (q (q (q (w 0x443cd8323070a 0x4443be80411032 0x9f444f893c802f 0xfe564885e806b) (w 0x10444218189053d 0xb7411882290bb2 0x265c105838510ba 0x206406880110f36)) (q (w 0x5c03e85a50082 0x1df401888370222 0x200a00bc67d08ae 0x762018c10712ae) (w 0x5a020c1af029a 0xf1c4574017804a 0xcac13180b08087 0x12dc42f879b1166))) (q (q (w 0x87c4264045896a 0x20a425a821e8097 0xbcc4f6404d802e 0x213416681a303e6) (w 0x2d442f847d009a 0xfc3be80e70246 0x186432082371166 0x13611b88b310be)) (q (w 0x10ec0a582ff10e1 0x13e097842301be 0x30c20285d91682 0x108c080812f0ebe) (w 0x39c026801900e6 0x217c00b8829096a 0x8dc459803f0efa 0x136271801708c6)))) (q (q (q (w 0x8dc10f80a31099 0x146414879b096e 0x14202ac4b71645 0x1e6c02a875f00e6) (w 0x29c00b8829009a 0x146092885e809b 0x12ac25a800d10bd 0x1ba2030c0171052)) (q (w 0x1443be881901ce 0x1a600b8829007e 0x9ec3be896f0ebd 0x18403488b304d2) (w 0x1be33e877c80d3 0x9ec5664071807e 0x20a425b821e80f3 0x5fc3be407b802e))) (q (q (w 0x1ec426865f023a 0x20a4034879b00e2 0x5c10f4069802e 0x2062a4899280e3) (w 0x16d40e28085909a 0x6ac0ab81310c92 0xc8c08982b50062 0x1df440c80e70212)) (q (w 0x20a4030803f00a2 0x197c4264031802e 0x18401888b300e2 0x1fc45f81508063) (w 0x1fe402585a505fe 0x20643af80e700da 0xfc02880550efa 0x5c41484b710be))))) (q (q (q (q (w 0x1ec10b884c807f 0x1a4018879b007e 0x48a018c0a7009a 0xdc04d403f8032) (w 0x114059818d0f36 0x20a401880f710ba 0x17640274037802e 0x1cc211812f0186)) (q (w 0x1df407381230032 0x11f424684931032 0x8dc45989c6808b 0xc407b8037008a) (w 0x48c039809a808b 0x3dc4a3877d01ce 0x20a40088819096e 0x1e6c11b802b002e))) (q (q (w 0x460188037008a 0x12d44d98549041d 0x9d417f87bc8057 0x1df4015884d0b4a) (w 0x29c42f84b50926 0x20a401880f70022 0x29c30c8641002e 0x12ac042402b90be)) (q (w 0x17940d5866306ca 0x5e444c860b064a 0x3dc00b88290056 0x1922008c0110062) (w 0xad419c827b00ba 0x1ba015c3230212 0x4600880a705d2 0x6fc15d801b017d)))) (q (q (q (w 0x3aa00dc60f059a 0x44c01f403181ba 0x20da01bc0e70212 0x5c4148a0508ba) (w 0x444cb877d10ba 0x5e08180188023 0x46012867d0021 0x9625684b30899)) (q (w 0x1dfa01fc997109d 0x9641234045932e 0x219a025c23910ce 0x2032026c15902b6) (w 0x13e008880f005a 0x207441d80051059 0x206a028c01100b2 0x2df202ac011000a))) (q (q (w 0x76202ec2e70afa 0x18630c8a4f0116 0x1a62cb8311048d 0xe6a036c4f9026d) (w 0x1be20184910256 0x1c630c827311e9 0x18c34680610ce9 0xa04013856d01ae)) (q (w 0x299c14c82a10fd2 0x442a882c10312 0x293c04580ec804f 0x1ee30c80110582) (w 0x1544160803d0365 0x1340b9403d8022 0x3c4355844700ce 0xb6c1c686c90192)))))) (q (q (q (q (q (w 0x2b2425a8b45007a 0x1544001800901d2 0xf4368404d8022 0x442a8800301d2) (w 0x19c02088ae80ff 0x3c160822300b6 0x3e2020c0110aa2 0x1fc020818914ce)) (q (w 0x14ac0c9800f0e12 0x442a880030582 0x1acc070404186f6 0x4400182bf0046) (w 0x8e369870306f6 0x13ac17484b7036d 0x1244037839b073e 0x1b4435880230806))) (q (q (w 0xdec00885510012 0x274c59a80808047 0x1c4033822280ff 0x3c020806d0026) (w 0xc160852b0326 0x1061bd80110aa2 0x2382036c4910d01 0x232c0214081829e)) (q (w 0x8e45c8847107b2 0x1ec02e8a670096 0x42021c6190312 0x21622b804b81a6) (w 0x12c042807d1061 0x6c00b82d68097 0x7a200bc2cd037e 0x10f4029801708ba)))) (q (q (q (w 0x62a00dc0110096 0x124434404b80e6 0x12d4004820d01de 0x3dc03b87628093) (w 0x1e7c5aa88731646 0x117409d80e7006e 0x211a029c01710a2 0x24c41378863004a)) (q (w 0x124c174804b00de 0xdec004878104aa 0x1c029801710a2 0x117409d842b01f6) (w 0x164c1d282b6800f 0x26944bd84ab0b92 0x72012c37b10e6 0x4340ff80190336))) (q (q (w 0x14f427a8677046e 0x1e00b8011000e 0x94018801912bd 0x2184086832503fe) (w 0x5c00383e9007e 0x1e0b38011132e 0x6e41ba864d019d 0x11f424082f30586)) (q (w 0x1ddc11b82270672 0x90c56480e50c6a 0x245c18ab7061a 0x6600b84b50c32) (w 0x25bc01880770eb5 0xdc17e8777037a 0x1d6a012c0170212 0x12d400b80731646))))) (q (q (q (q (w 0x1e544a3863500ca 0x14f427a8237004a 0x12d400880170032 0x117409d801115ae) (w 0x47c09d4019800e 0x6401f83e908ba 0x1c0088017132e 0x2c8c0c787548033)) (q (w 0x1dc401b878f16aa 0xb2400386531592 0x1e00c812d0032 0xa00cc2b31039) (w 0x62012c41705a6 0x5c00380590c26 0x151408f40198022 0x204c0248948806f))) (q (q (w 0x1c00b88490036 0xbc3b740178032 0x2e0c1868ac9003e 0x6425a8237000e) (w 0x4425a8025002e 0x272a00dc0170032 0x1b141a081b50646 0x64c2958709046e)) (q (w 0x242a2837b001e 0x2c40a80170032 0x1c008801b0276 0x5e4cb81ac8017) (w 0xaa005c0070016 0x1e3c3b8801985ba 0x2404e819910fa 0x4403a813b105a)))) (q (q (q (w 0x4402c80330037 0x5c0058007101a 0x176c3b94007800e 0x8dc4cb88390332) (w 0x115422b804f005a 0x1e0088007087a 0x572005c0630489 0x19c03086d30412)) (q (w 0x4400382c10012 0x11544cb8054802f 0x7c4cb8838803f 0xa4115401f88ae) (w 0x1fb425d876f1646 0x14400286190f1a 0x4421e84e308aa 0x2c01d4025803e))) (q (q (w 0xb1436680fd03f6 0x266c30c8009002e 0xb0403380130412 0xb2a005c011000e) (w 0x6cc5cd84c1092a 0x824009800b1096 0xb04034800900ce 0x2e00380111336)) (q (w 0x89c2ca84690589 0x2455b80351096 0x4400382c100d2 0x50c010821c802f) (w 0x1254041805b115e 0x4400382c10012 0x22ba010c4c10992 0x2040d9806b001e))))))) (q (q (q (q (q (q (w 0x132426080210d06 0x1d5c13d80170956 0x24034899b0016 0x44430880070582) (w 0x20ec00f843d08b6 0x6ca005c01100b2 0x241c682c3092a 0x154c1558190801f)) (q (w 0x17c417812309fa 0x1304007806100f6 0xc3443382470992 0x84c13a82ff0672) (w 0xb0400588310b4a 0x6643b98111000e 0x4402c883b003e 0x9422a8791101e))) (q (q (w 0x6443e400b88ae 0x143f6876f0052 0x115402886190022 0x7c21e800b08ae) (w 0x20bc0c080ba800b 0xa64128801d0af2 0x279c0e18b7d1712 0x192401585b505ba)) (q (w 0x1440781990ee6 0xa2c22b845500a2 0x12fc13e85d9051a 0x2c17e8323070a) (w 0x1c1608111003e 0x1c2a88011087a 0x265c3ce40058022 0xd8424d856c8017)))) (q (q (q (w 0x1fa415085cd0502 0x1c16081891712 0xf0c1d0400f8022 0x1b447d857f0796) (w 0x15a00bc0090412 0x5c0338173019a 0x19d436986b10e56 0x1c004803d0da2)) (q (w 0x12040b040179592 0x134038821911c2 0x1c16080090082 0x39400880e90c32) (w 0x17345af4019896a 0x1cd4366859d08d2 0xdac00480410002 0xb04433830f156e))) (q (q (w 0x4b200ec011000e 0x11c00b401f800a 0x2094033801300c2 0xb040028167003e) (w 0x3ca00bc011000e 0x874009828100c6 0xb740a082bf002a 0x39418683110672)) (q (w 0x186431984bb1516 0xf400882c100b2 0x24003801f02ce 0x1400b875504f6) (w 0x42408981168027 0x5c3aa80130f1e 0x1dc4073842b09fe 0x2a9c3aa4013800a))))) (q (q (q (q (w 0x2a2c16e8b23061a 0x17402180270976 0x2421580131042 0x140b3801f104a) (w 0x4e00880070582 0x164009801b1019 0xb44002813b003e 0x2b240b34013800a)) (q (w 0x141648013003e 0x4c30c80188027 0x2641bd808c802b 0x10140338357073e) (w 0x4c00382c105da 0x1de400a87810022 0x9ec5668780802f 0x5c3a48779002a))) (q (q (w 0x1409d80450bf6 0x28cc00740158cfa 0xc33e80150eea 0x3e22e80110026) (w 0xdec01181af0a4d 0x2184006800a802b 0x265c25584b5096e 0x36002813b0026)) (q (w 0x240b680010905 0x4400980070582 0x48c4ac80388003 0x4005810908f6) (w 0x13f426581c70062 0xdc01f860f0aa6 0x3419687610512 0x265c002813b001e)))) (q (q (q (w 0x5e2fd80110026 0x16ca00cc07910c1 0x2c084820b006a 0xfc00088450c1e) (w 0x1d8400c8037002e 0x1c160800d065a 0x4c09d800f132e 0x600880050512)) (q (w 0x1d6c03f81af0045 0x1d8c2fd8411064a 0x291459e8ac90eb2 0x20417486b9132e) (w 0xb040bd85790366 0x4ec24982e30302 0x3c0038001000a 0x4a005c0110026))) (q (q (w 0x2142006c007002a 0x2c03c884702ca 0x6040bd85791592 0x1fb42e1800d05c6) (w 0x124c35c80810366 0xb0400782e9148a 0x40088997000e 0x622e80050276)) (q (w 0x1600984c70039 0x4400180010d0d 0x1a242d2400b8026 0x1e3440981090646) (w 0x1c00480050082 0x2c40a8059103a 0x4400980030002 0xac400380110aa2)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h44 h58 h59 h64 h76 h80 h81 h91 h92 h96 h108 h120 h128 h188
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4097,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1057 21),(R u36 Z2016 36),(R u121 Z3026 121)⟩,⟨Z288,(R u57 Z1245 57),Z2332,Z3376⟩,⟨(R u76 Z539 76),(R u96 Z1541 96),Z2547,Z3639⟩,⟨Z883,Z1782,(R Z2777 u56 56),Z3960⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4125,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨(R Z375 u136 136),(R (R Z1314 u58 58) u154 154),Z2371,Z3441⟩,⟨(R u108 (R u76 Z606 76) 108),(R u96 (R u91 Z1584 91) 96),Z2613,Z3756⟩,⟨Z928,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2837 120),Z3981⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4143,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),Z1409,Z2398,Z3501⟩,⟨Z683,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R u36 Z2650 36),Z3866⟩,⟨Z972,(R u37 Z1907 37),(R (R u120 Z2911 120) u128 128),Z4025⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4167,(R u36 Z148 36),(R u36 Z148 36)⟩,(R (R Z1206 u32 32) u56 56),(R u108 (R u76 Z2268 76) 108),(R Z3259 u128 128)⟩,⟨Z495,Z1507,Z2432,Z3553⟩,⟨(R Z748 u143 143),(R u36 Z1728 36),Z2688,Z3916⟩,⟨Z1019,(R u37 Z1969 37),(R u121 Z2938 121),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4101,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1064 85),(R u120 Z2045 120),(R u121 Z3037 121)⟩,⟨Z300,(R u121 Z1271 121),Z2339,Z3388⟩,⟨(R u91 (R u76 Z544 76) 91),Z1546,(R (R Z2563 u58 58) u178 178),Z3661⟩,⟨Z898,Z1808,(R u120 Z2793 120),Z3967⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4130,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),Z2112,(R u121 Z3137 121)⟩,⟨(R Z401 u80 80),(R Z1338 u92 92),Z2379,Z3469⟩,⟨(R Z642 u5 5),(R u96 Z1588 96),(R (R Z2619 u59 59) u179 179),Z3774⟩,⟨(R Z934 u81 81),(R u37 (R Z1888 u5 5) 37),(R u120 Z2841 120),Z3997⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4148,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R u108 Z2200 108),(R Z3206 u128 128)⟩,⟨Z466,(R u21 Z1456 21),Z2402,Z3517⟩,⟨(R Z718 u80 80),(R u37 (R u1 Z1672 1) 37),(R u36 Z2657 36),Z3896⟩,⟨(R Z985 u81 81),(R u37 Z1913 37),(R u57 Z2926 57),Z4029⟩⟩,⟨⟨(R u76 Z172 76),(R u120 (R u96 Z1217 96) 120),(R u37 Z2284 37),Z3263⟩,⟨(R u76 Z499 76),Z1519,Z2444,Z3601⟩,⟨(R Z775 u80 80),Z1755,(R u37 (R u21 Z2710 21) 37),Z3943⟩,⟨Z1031,(R u37 Z1973 37),(R u121 Z2944 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2057 120),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z334,Z1293,Z2343,Z3417⟩,⟨(R u91 (R u76 Z548 76) 91),Z1573,Z2589,Z3668⟩,⟨Z908,(R Z1815 u100 100),Z2804,Z3972⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4134,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1111 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R u1 Z408 1),(R u91 Z1385 91),Z2386,Z3473⟩,⟨Z647,(R u91 Z1596 91),Z2641,Z3817⟩,⟨Z946,(R u101 Z1892 101),(R u120 Z2888 120),Z4011⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),Z2214,(R Z3210 u128 128)⟩,⟨Z478,(R Z1470 u157 157),Z2415,Z3524⟩,⟨(R Z723 u80 80),(R u101 (R u65 Z1698 65) 101),(R u36 Z2667 36),Z3905⟩,⟨Z1001,(R u101 Z1935 101),(R u121 Z2930 121),Z4037⟩⟩,⟨⟨(R u76 Z181 76),(R u120 Z1221 120),(R u37 Z2296 37),Z3321⟩,⟨Z504,(R u96 Z1527 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3606⟩,⟨Z792,(R Z1761 u100 100),(R u101 (R u85 Z2736 85) 101),Z3951⟩,⟨(R Z1040 u92 92),(R u101 Z1986 101),(R u121 Z2975 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4121,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨(R Z349 u69 69),(R (R Z1310 u58 58) u154 154),Z2348,Z3424⟩,⟨(R u91 Z557 91),(R (R Z1578 u27 27) u32 32),Z2593,Z3742⟩,⟨Z924,(R u36 Z1831 36),Z2826,Z3976⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1132 21),(R u108 Z2147 108),Z3168⟩,⟨(R Z429 u137 137),(R (R u91 Z1390 91) u92 92),Z2390,Z3491⟩,⟨(R Z669 u69 69),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2645,Z3823⟩,⟨(R u91 Z967 91),(R u101 Z1898 101),(R (R u120 Z2907 120) u128 128),Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1180,(R u108 (R u76 Z2259 76) 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z486 76),(R u85 Z1487 85),Z2426,Z3547⟩,⟨Z730,(R u36 Z1723 36),(R u120 Z2678 120),Z3910⟩,⟨(R Z1014 u148 148),Z1958,(R u121 Z2934 121),Z4042⟩⟩,⟨⟨(R Z272 u5 5),(R u120 (R u96 Z1226 96) 120),(R u101 Z2317 101),Z3326⟩,⟨Z525,(R u96 Z1537 96),(R u57 Z2490 57),Z3611⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1772 36),Z2753,Z3955⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),(R u121 Z2979 121),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4098,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),(R u121 Z3027 121)⟩,⟨Z290,(R Z1256 u27 27),Z2333,Z3378⟩,⟨(R u91 (R u76 Z541 76) 91),(R u96 Z1542 96),Z2548,Z3641⟩,⟨Z894,Z1783,(R u120 Z2790 120),Z3961⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1104 85),(R u121 Z2100 121),(R u57 Z3124 57)⟩,⟨(R Z376 u136 136),(R Z1335 u92 92),Z2375,Z3443⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u96 (R u91 Z1585 91) 96),(R (R Z2615 u59 59) u179 179),Z3765⟩,⟨Z929,(R u37 Z1875 37),(R u120 Z2838 120),Z3983⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4145,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3183 u58 58) u190 190)⟩,⟨Z455,(R u21 Z1449 21),Z2399,Z3503⟩,⟨(R Z695 u142 142),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2651,Z3868⟩,⟨(R u91 Z979 91),(R u37 Z1908 37),(R u57 Z2923 57),Z4026⟩⟩,⟨⟨(R u36 Z151 36),(R u96 Z1213 96),(R u108 (R Z2270 u100 100) 108),(R Z3260 u128 128)⟩,⟨(R u76 Z496 76),Z1510,Z2435,Z3559⟩,⟨(R Z771 u80 80),Z1729,(R u120 Z2691 120),Z3917⟩,⟨Z1021,(R u37 Z1970 37),(R u121 Z2939 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1066 85),(R u120 Z2047 120),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R Z323 u5 5),(R u121 (R u91 Z1274 91) 121),Z2340,Z3390⟩,⟨(R u76 Z545 76),Z1551,(R (R Z2565 u58 58) u178 178),Z3663⟩,⟨Z899,Z1811,(R u120 Z2794 120),Z3968⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4131,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),Z2117,(R u121 Z3138 121)⟩,⟨(R Z403 u80 80),Z1339,Z2382,Z3470⟩,⟨(R Z643 u5 5),(R u96 Z1589 96),Z2627,Z3810⟩,⟨Z936,(R u101 Z1889 101),Z2850,Z3999⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4149,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),(R u108 Z2201 108),(R Z3207 u128 128)⟩,⟨Z469,(R u21 Z1458 21),Z2406,Z3519⟩,⟨(R Z719 u80 80),(R u37 (R u1 Z1677 1) 37),(R u36 Z2661 36),Z3897⟩,⟨Z989,(R u37 Z1915 37),(R u57 Z2927 57),Z4032⟩⟩,⟨⟨(R u76 Z175 76),(R u120 Z1218 120),(R u37 Z2285 37),Z3317⟩,⟨(R u76 Z500 76),Z1520,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3602⟩,⟨Z776,Z1757,(R u37 (R u21 Z2716 21) 37),Z3944⟩,⟨(R Z1036 u92 92),(R u37 Z1974 37),(R u121 Z2945 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4117,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R Z2059 u100 100),Z3052⟩,⟨Z335,Z1294,Z2345,Z3418⟩,⟨(R u91 Z550 91),(R (R Z1574 u27 27) u32 32),Z2590,Z3670⟩,⟨Z920,(R u36 Z1819 36),Z2806,Z3973⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4135,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3158⟩,⟨(R u1 Z411 1),(R u91 Z1387 91),Z2387,Z3475⟩,⟨Z648,(R u91 Z1597 91),Z2642,Z3820⟩,⟨Z955,(R u101 Z1894 101),(R u120 Z2889 120),Z4013⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4157,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1169 85),Z2222,Z3211⟩,⟨Z479,(R u85 Z1475 85),Z2416,Z3525⟩,⟨Z724,(R u101 (R u65 Z1703 65) 101),(R u120 Z2674 120),Z3907⟩,⟨(R Z1011 u148 148),(R u101 Z1936 101),(R u121 Z2931 121),Z4039⟩⟩,⟨⟨(R u76 Z184 76),(R u96 Z1222 96),(R Z2299 u173 173),Z3322⟩,⟨Z505,(R u96 Z1529 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨(R (R Z798 u12 12) u32 32),Z1765,(R u101 (R u85 Z2742 85) 101),Z3952⟩,⟨(R Z1041 u92 92),(R u101 Z1988 101),(R u121 Z2976 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨(R Z352 u69 69),(R (R Z1311 u58 58) u154 154),Z2353,Z3427⟩,⟨(R u91 Z558 91),(R u96 (R u91 Z1580 91) 96),Z2594,Z3746⟩,⟨Z925,(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2827 u56 56),Z3978⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),Z2168,Z3178⟩,⟨(R u65 Z434 65),(R (R u91 Z1391 91) u92 92),Z2392,Z3493⟩,⟨(R Z670 u69 69),(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2646,Z3824⟩,⟨Z969,(R u101 Z1901 101),(R u120 Z2908 120),Z4021⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4161,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R u108 Z2261 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z488 76),(R u85 Z1488 85),Z2427,Z3548⟩,⟨Z731,(R u36 Z1724 36),(R u120 Z2680 120),Z3911⟩,⟨(R Z1015 u148 148),(R u37 Z1959 37),(R u121 Z2935 121),Z4043⟩⟩,⟨⟨Z284,(R u120 (R u96 Z1228 96) 120),Z2325,Z3327⟩,⟨Z530,(R u96 Z1538 96),Z2511,Z3612⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1773 36),Z2770,Z3956⟩,⟨(R u21 Z1049 21),(R u101 Z1999 101),(R u121 Z2980 121),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4099,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1060 85),(R u36 Z2029 36),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R Z296 u69 69),(R u121 (R u91 Z1265 91) 121),Z2335,Z3380⟩,⟨(R u76 Z542 76),Z1544,Z2560,Z3644⟩,⟨Z896,Z1785,(R u120 Z2791 120),Z3963⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4127,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1105 85),(R u121 Z2102 121),Z3129⟩,⟨Z398,(R Z1336 u92 92),Z2376,Z3445⟩,⟨Z619,(R u96 (R u91 Z1586 91) 96),(R (R Z2616 u59 59) u179 179),Z3769⟩,⟨(R Z930 u81 81),(R u37 Z1878 37),(R u120 Z2839 120),Z3990⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4146,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1154 u151 151),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z459,(R u21 Z1452 21),Z2400,Z3505⟩,⟨Z705,Z1659,(R u36 Z2655 36),Z3871⟩,⟨(R u91 Z980 91),(R u37 Z1910 37),(R u57 Z2924 57),Z4027⟩⟩,⟨⟨(R u36 Z157 36),(R u120 Z1215 120),Z2276,(R Z3261 u128 128)⟩,⟨(R u76 Z497 76),Z1517,Z2437,Z3560⟩,⟨(R Z772 u80 80),Z1732,(R Z2697 u100 100),Z3940⟩,⟨Z1025,(R u37 Z1971 37),(R u121 Z2941 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1068 85),(R u120 Z2051 120),(R u121 Z3039 121)⟩,⟨(R Z326 u5 5),(R u121 (R u91 Z1277 91) 121),Z2341,Z3412⟩,⟨(R u91 (R u76 Z546 76) 91),Z1553,(R (R Z2567 u58 58) u178 178),Z3665⟩,⟨Z901,(R Z1813 u100 100),(R u120 Z2795 120),Z3970⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),Z2122,(R u121 Z3143 121)⟩,⟨(R Z404 u80 80),(R Z1340 u92 92),Z2383,Z3471⟩,⟨(R Z644 u5 5),(R u91 Z1591 91),Z2630,Z3813⟩,⟨Z942,(R u101 Z1890 101),Z2858,Z4003⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1166 85),(R u108 Z2204 108),(R Z3208 u128 128)⟩,⟨Z476,(R u21 Z1462 21),Z2408,Z3521⟩,⟨(R Z720 u80 80),(R u37 (R u1 Z1678 1) 37),Z2662,Z3900⟩,⟨Z990,(R u101 Z1933 101),(R u57 Z2928 57),Z4033⟩⟩,⟨⟨(R u76 Z178 76),(R u96 Z1219 96),(R u37 Z2287 37),Z3318⟩,⟨(R u76 Z501 76),(R Z1521 u32 32),(R (R Z2457 u44 44) u176 176),Z3603⟩,⟨Z781,Z1758,(R u37 (R u21 Z2719 21) 37),Z3948⟩,⟨(R Z1037 u92 92),(R Z1983 u167 167),(R u121 Z2973 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),Z2064,(R (R Z3100 u92 92) u128 128)⟩,⟨Z344,Z1296,Z2346,Z3420⟩,⟨(R u91 Z554 91),(R (R Z1575 u27 27) u32 32),Z2591,Z3689⟩,⟨Z922,(R u36 Z1821 36),Z2823,Z3974⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3166⟩,⟨(R u1 Z414 1),(R (R u91 Z1388 91) u92 92),Z2388,Z3488⟩,⟨Z651,(R u91 Z1598 91),Z2643,Z3821⟩,⟨(R Z957 u27 27),(R u101 Z1895 101),(R u120 Z2892 120),Z4015⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4158,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R u108 (R u76 Z2253 76) 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z480 u12 12),(R u85 Z1478 85),Z2418,Z3545⟩,⟨Z727,(R u101 (R u65 Z1704 65) 101),Z2675,Z3908⟩,⟨(R Z1012 u148 148),(R u101 Z1937 101),(R u121 Z2932 121),Z4040⟩⟩,⟨⟨(R Z190 u100 100),(R u120 (R u96 Z1223 96) 120),(R u101 Z2304 101),Z3323⟩,⟨Z510,(R u96 Z1530 96),(R (R Z2485 u80 80) u128 128),Z3609⟩,⟨(R (R Z800 u12 12) u32 32),(R u36 Z1770 36),(R u101 (R u85 Z2745 85) 101),Z3953⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),(R u121 Z2977 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4123,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1083 21),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨Z363,(R (R Z1312 u58 58) u154 154),Z2365,Z3428⟩,⟨(R u108 (R u76 Z595 76) 108),(R u96 Z1582 96),Z2600,Z3749⟩,⟨Z926,(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2829 u56 56),Z3979⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u21 Z1140 21),Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z441 65),(R (R u91 Z1392 91) u92 92),Z2394,Z3495⟩,⟨Z671,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2647,Z3825⟩,⟨(R u91 Z970 91),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2909 120) u128 128),Z4023⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,(R u108 (R u76 Z2262 76) 108),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u76 Z489 76),Z1500,Z2429,Z3550⟩,⟨Z736,(R u36 Z1726 36),(R u120 Z2684 120),Z3913⟩,⟨Z1016,(R u37 Z1960 37),(R u121 Z2936 121),Z4044⟩⟩,⟨⟨Z285,Z1235,Z2329,Z3328⟩,⟨(R (R Z533 u12 12) u27 27),(R u96 Z1539 96),(R u121 Z2516 121),Z3613⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1774 36),Z2771,Z3958⟩,⟨(R u21 Z1050 21),(R u101 Z2000 101),(R u121 Z2981 121),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4100,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R Z2035 u56 56),(R u121 Z3036 121)⟩,⟨(R Z298 u69 69),(R u121 Z1268 121),Z2336,Z3385⟩,⟨(R u76 Z543 76),Z1545,(R (R Z2562 u58 58) u178 178),Z3645⟩,⟨Z897,Z1791,(R u120 Z2792 120),Z3964⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4128,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨(R Z400 u80 80),(R Z1337 u92 92),Z2377,Z3449⟩,⟨(R Z640 u5 5),(R u96 Z1587 96),(R (R Z2618 u59 59) u179 179),Z3773⟩,⟨(R Z932 u81 81),(R u37 Z1879 37),(R u120 Z2840 120),Z3995⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4147,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3205 u128 128)⟩,⟨Z465,(R u21 Z1455 21),Z2401,Z3506⟩,⟨Z714,(R u37 (R u1 Z1666 1) 37),Z2656,Z3872⟩,⟨(R u91 Z982 91),(R u37 Z1911 37),(R u57 Z2925 57),Z4028⟩⟩,⟨⟨(R u36 Z160 36),(R u96 Z1216 96),(R u37 Z2278 37),(R Z3262 u128 128)⟩,⟨(R u76 Z498 76),Z1518,Z2439,Z3598⟩,⟨(R Z773 u80 80),Z1737,Z2700,Z3941⟩,⟨Z1027,(R u37 Z1972 37),(R u121 Z2943 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1073 85),(R u120 Z2053 120),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z331,Z1288,Z2342,Z3415⟩,⟨(R u76 Z547 76),Z1569,Z2588,Z3666⟩,⟨Z906,(R Z1814 u100 100),Z2797,Z3971⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),Z2135,(R u121 Z3144 121)⟩,⟨(R Z405 u80 80),(R u91 Z1381 91),Z2385,Z3472⟩,⟨Z645,(R u91 Z1592 91),Z2639,Z3816⟩,⟨Z943,(R u101 Z1891 101),(R u120 Z2886 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4152,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),(R u108 Z2205 108),Z3209⟩,⟨Z477,(R u21 Z1467 21),Z2411,Z3522⟩,⟨(R Z721 u80 80),(R u101 (R u65 Z1692 65) 101),(R u36 Z2663 36),Z3901⟩,⟨Z992,(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4036⟩⟩,⟨⟨Z179,Z1220,(R u37 Z2290 37),Z3319⟩,⟨Z502,(R Z1524 u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3604⟩,⟨Z786,(R Z1760 u100 100),(R u37 (R u21 Z2720 21) 37),Z3950⟩,⟨(R Z1039 u92 92),(R u101 Z1985 101),(R u121 Z2974 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u57 Z2067 57),Z3105⟩,⟨(R Z348 u69 69),Z1305,Z2347,Z3422⟩,⟨(R u91 Z555 91),(R (R Z1576 u27 27) u32 32),Z2592,Z3690⟩,⟨Z923,(R u36 Z1822 36),Z2824,Z3975⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3167⟩,⟨(R u1 Z420 1),(R (R u91 Z1389 91) u92 92),Z2389,Z3489⟩,⟨(R Z668 u69 69),(R u96 Z1634 96),Z2644,Z3822⟩,⟨(R Z962 u27 27),(R u101 Z1896 101),(R (R u120 Z2906 120) u128 128),Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4159,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R u108 (R u76 Z2256 76) 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z481 u12 12),(R u85 Z1482 85),Z2421,Z3546⟩,⟨Z729,Z1712,Z2677,Z3909⟩,⟨(R Z1013 u148 148),(R u101 Z1938 101),(R u121 Z2933 121),Z4041⟩⟩,⟨⟨(R Z270 u5 5),(R u96 Z1225 96),(R u101 Z2311 101),Z3325⟩,⟨Z512,Z1536,Z2488,Z3610⟩,⟨(R (R Z803 u12 12) u32 32),(R u36 Z1771 36),(R u101 (R u85 Z2746 85) 101),Z3954⟩,⟨(R u21 Z1045 21),(R u101 Z1996 101),(R u121 Z2978 121),Z4089⟩⟩⟩,⟨⟨⟨⟨Z35,Z4124,Z35,Z35⟩,(R u21 Z1085 21),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨Z373,(R (R Z1313 u58 58) u154 154),Z2367,Z3430⟩,⟨(R u108 (R u76 Z600 76) 108),(R u96 Z1583 96),Z2606,Z3752⟩,⟨Z927,(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z2830 u56 56),Z3980⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4142,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1141 21),Z2188,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),(R u91 Z1393 91),Z2395,Z3500⟩,⟨Z674,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2649,Z3854⟩,⟨(R u91 Z971 91),(R u37 Z1906 37),(R (R u120 Z2910 120) u128 128),Z4024⟩⟩,⟨⟨⟨Z141,Z4166,Z141,Z141⟩,Z1194,(R u108 (R u76 Z2265 76) 108),(R Z3258 u128 128)⟩,⟨Z492,Z1506,Z2430,Z3551⟩,⟨(R Z745 u143 143),(R u36 Z1727 36),(R u120 Z2686 120),Z3915⟩,⟨Z1018,(R u37 Z1961 37),(R u121 Z2937 121),Z4045⟩⟩,⟨⟨Z287,(R u57 Z1242 57),Z2330,Z3375⟩,⟨(R (R Z537 u12 12) u27 27),(R u96 Z1540 96),Z2541,Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1775 36),(R Z2776 u56 56),Z3959⟩,⟨(R u21 Z1052 21),Z2011,(R u121 Z2982 121),Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
