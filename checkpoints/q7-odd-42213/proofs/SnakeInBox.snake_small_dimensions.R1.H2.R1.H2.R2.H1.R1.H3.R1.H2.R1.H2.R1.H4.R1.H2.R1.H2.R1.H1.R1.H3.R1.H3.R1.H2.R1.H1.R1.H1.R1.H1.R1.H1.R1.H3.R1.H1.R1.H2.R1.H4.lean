import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2598599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350717116456) (lf 57349) (lf 57349)) (lf 12148121765) (lf 1035941177416278150) (lf 131407143297191)) (node (lf 110512261111943) (lf 3288719375) (lf 53331750412361) (lf 1007699)) (node (lf 83417800140907063963435012) (lf 32988906012692) (lf 122610110881991) (lf 139654621692128)) (node (lf 51129505521685) (lf 69823350956079) (lf 121510733455517) (lf 3277139))) (node (node (node (lf 9463472261) (lf 1966192) (lf 9463472261) (lf 9463472261)) (lf 126455515504774) (lf 972888033719779464) (lf 66527500509225)) (node (lf 95117487743109) (lf 8781505959783715618958) (lf 114912858284177) (lf 17114800375)) (node (lf 117108525670533) (lf 136901614280857) (lf 123709622509769) (lf 3244303)) (node (lf 4228128791) (lf 12953575601) (lf 8523620447) (lf 3244399))) (node (node (node (lf 2617434119) (lf 136352864600136) (lf 2617434119) (lf 2617434119)) (lf 828759099802173604) (lf 5167947789) (lf 62129856700463)) (node (lf 6493974569610265067656) (lf 91880723694654925561987088) (lf 5839167571) (lf 17114816731)) (node (lf 117657878806662) (lf 9224227824150620029082) (lf 6376104027) (lf 3309863)) (node (lf 6510092321) (lf 14295834821) (lf 1144037465621479630) (lf 139647641436176))) (node (node (node (lf 40133852209159) (lf 139653412798566) (lf 40133852209159) (lf 40133852209159)) (lf 4094009381) (lf 7449731143) (lf 1144046262788145326)) (node (lf 14161240211) (lf 132504104607889) (lf 50583239802948) (lf 17114816751)) (node (lf 6789122479188201341064) (lf 4094009373) (lf 53332555816989) (lf 3227973)) (node (lf 123705863938193) (lf 56630151012359) (lf 15906414757) (lf 105563585773596)))) (node (node (node (node (lf 1106053) (lf 109963242962996) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 57729259987013) (lf 1108012517094375590)) (node (lf 92919001325701) (lf 7449468967) (lf 53331750395977) (lf 679987)) (node (lf 99516071190675) (lf 101716973625493) (lf 118211661586583) (lf 3162371)) (node (lf 121508719763613) (lf 11732696719620923932718) (lf 121510330736797) (lf 3342685))) (node (node (node (lf 10000375941) (lf 116561118134336) (lf 10000375941) (lf 10000375941)) (lf 216195324652584968) (lf 745549) (lf 62129722466349)) (node (lf 918828891648401540) (lf 62125695688745) (lf 132505178579145) (lf 17114783959)) (node (lf 7822230220957683957892) (lf 136901614182553) (lf 119311441666201) (lf 3244315)) (node (lf 6375858199) (lf 12953559201) (lf 69825364418639) (lf 3252619))) (node (node (node (lf 10134560903) (lf 131955623329876) (lf 10134560903) (lf 10134560903)) (lf 828759099802157192) (lf 15906513101) (lf 13503584177088541343790)) (node (lf 7674638256168252850312) (lf 132503030849705) (lf 5839151123) (lf 8255152189)) (node (lf 18143619751945) (lf 4362575931) (lf 8255135771) (lf 3244331)) (node (lf 35736342732817) (lf 117111747289221) (lf 53332690051105) (lf 105563317338136))) (node (node (lf 40133852209157) (lf 11879686309) (lf 4058707078566841466894) (lf 62129856716849)) (node (lf 46730922074131) (lf 3557187603) (lf 119311307415701) (lf 17114587327)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 53332555767885) (lf 3227975)) (node (lf 1008911880453062800) (lf 12027736550504854511622) (lf 129757540286628) (lf 123155772080156)))) (node (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (lf 1324083581899038726) (lf 468418346611163204) (lf 62129454243913)) (node (lf 110511187435657) (lf 12819243183) (lf 62128917192777) (lf 2023603)) (node (lf 117110136283283) (lf 828761849185206420) (lf 9076798002144061571222) (lf 3252619)) (node (lf 8117288054694580748428) (lf 1581121) (lf 53332690034775) (lf 3309923))) (node (node (node (lf 13221666949) (lf 131954281152576) (lf 13221666949) (lf 13221666949)) (lf 468400752277356552) (lf 1794255) (lf 15906480301)) (node (lf 9961593105863934074886) (lf 26941055115281) (lf 132506252353737) (lf 136905708208312)) (node (lf 1677910023) (lf 4094124059) (lf 123709622493337) (lf 3178789)) (node (lf 2214830105) (lf 1613893) (lf 123710025195735) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 163831125229612) (lf 15906611405) (lf 132507192058031)) (node (lf 3422724115) (lf 97318390276241) (lf 14295916691) (lf 8188035132)) (node (lf 17593863929864) (lf 35738221977629) (lf 14832853147) (lf 3211569)) (node (lf 53328528744465) (lf 1630279) (lf 53332622934048) (lf 123155503644696))) (node (node (lf 40134926016521) (lf 12684992677) (lf 14027448463) (lf 508966138500743216)) (node (lf 46731190542357) (lf 12550824083) (lf 990909030104334484) (lf 17114800321)) (node (lf 120407060603027) (lf 103915996946589) (lf 6510321693) (lf 3195211)) (node (lf 1315075283132653572) (lf 127008023060679) (lf 61029808365639) (lf 139648446742556)))) (node (node (node (node (lf 2483200005) (lf 1736788) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 119310502109321) (lf 57731273269289)) (node (lf 7379454317793297612932) (lf 11745419407) (lf 101553901283135817486237712) (lf 1859795)) (node (lf 99516071190661) (lf 106115288703129) (lf 123709622509781) (lf 3350935)) (node (lf 2214813719) (lf 35738289143840) (lf 69825498701911) (lf 3244397))) (node (node (node (lf 1543577607) (lf 117661166649416) (lf 1543577607) (lf 1543577607)) (lf 101716705222821) (lf 6241787981) (lf 62129856897103)) (node (lf 26939175854089) (lf 35737416572945) (lf 8855446076609906966672) (lf 1007675)) (node (lf 5838659591) (lf 12685107355) (lf 123709622395033) (lf 3309861)) (node (lf 4362346521) (lf 1459212463857246212) (lf 140202833862863) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 12483674284) (lf 5436465223) (lf 131407143362735)) (node (lf 10403111059) (lf 132503030833297) (lf 981902380739747986) (lf 69827176546398)) (node (lf 101715094462601) (lf 4362575901) (lf 9224371956933029675162) (lf 3277117)) (node (lf 88521223381137) (lf 56630687899719) (lf 15101305041) (lf 139648178307096))) (node (node (lf 84122371432583) (lf 15906218125) (lf 16040845519) (lf 16175177905)) (node (lf 29139004465157) (lf 33538661834773) (lf 51682885648454) (lf 16712081633)) (node (lf 1286173) (lf 1564735) (lf 6241755165) (lf 3342667)) (node (lf 99517145063557) (lf 118211393151111) (lf 495453140528414758) (lf 109962437656616))))) (node (node (node (node (node (lf 155653) (lf 139649252048936) (lf 155653) (lf 155653)) (lf 11611185285) (lf 1035945575865442438) (lf 1108016365720846534)) (node (lf 84122371432581) (lf 7449485359) (lf 62127843434569) (lf 1007667)) (node (lf 83418980732527781374738436) (lf 29140413874196) (lf 122610110881943) (lf 139654621692096)) (node (lf 51129237020685) (lf 8523358271) (lf 123709890928845) (lf 3178845))) (node (node (node (lf 10000343173) (lf 2031736) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 972891882211819656) (lf 1941613)) (node (lf 95118293082253) (lf 1450033) (lf 123709085573265) (lf 16712130791)) (node (lf 117110136348821) (lf 106115288604825) (lf 136904298930391) (lf 3178773)) (node (lf 6375612439) (lf 12953575585) (lf 69825364451415) (lf 3285391))) (node (node (node (lf 4764917767) (lf 139651399532616) (lf 4764917767) (lf 4764917767)) (lf 792726454291169416) (lf 7315628109) (lf 69826438291535)) (node (lf 7674566190327676371080) (lf 91882494582086001678942224) (lf 6107603027) (lf 17114816699)) (node (lf 1253401) (lf 1548349) (lf 6241869907) (lf 3326247)) (node (lf 18143888220177) (lf 117111478853765) (lf 1144036915530088654) (lf 85772107743256))) (node (node (node (lf 40134925950983) (lf 136355548954736) (lf 40134925950983) (lf 40134925950983)) (lf 7315234853) (lf 5302181903) (lf 1974385)) (node (lf 7748434236364146507923) (lf 8855301943827497320616) (lf 50583239802900) (lf 17114783983)) (node (lf 7969714099905612644488) (lf 95507501207548606221221916) (lf 6241869909) (lf 3293509)) (node (lf 106113677861009) (lf 56630687883271) (lf 15839543492) (lf 109961632350236)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 25841275035655) (lf 40136939708425) (lf 1108016365720617126)) (node (lf 110511187370117) (lf 7449600047) (lf 62127843418185) (lf 67076786634802)) (node (lf 117108257235091) (lf 103915996881045) (lf 122609976533143) (lf 3187075)) (node (lf 103914386137229) (lf 140200686117051) (lf 1008927827197329612) (lf 3318163))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (lf 468400752277372964) (lf 181425459019852) (lf 1639371844329504812)) (node (lf 918828892453732493) (lf 35737416622097) (lf 114912724066449) (lf 16577781975)) (node (lf 1237015) (lf 864792845361676440) (lf 136903762043033) (lf 3326235)) (node (lf 279240770828025870) (lf 12953526449) (lf 6376054863) (lf 3187075))) (node (node (node (lf 11208302727) (lf 136353669906516) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 14832738501) (lf 13503584176538181550126)) (node (lf 7674638256168252833928) (lf 106114751783057) (lf 12470404365078758055954) (lf 7315628093)) (node (lf 17593863946260) (lf 4094124085) (lf 4501428942933745877018) (lf 3309867)) (node (lf 53328528777233) (lf 13758931077) (lf 53332555735073) (lf 109961363914776))) (node (node (lf 40134925950981) (lf 12685025453) (lf 14027448519) (lf 508967238281003088)) (node (lf 46732801122323) (lf 1378133375302656018) (lf 990910679573217476) (lf 9408965512754617893054)) (node (lf 7969822190145161560200) (lf 106115557138605) (lf 6510321749) (lf 3293511)) (node (lf 1351717) (lf 118211393167559) (lf 15839297700) (lf 126454307012636)))) (node (node (node (node (lf 1409359877) (lf 139650057355316) (lf 1409359877) (lf 1409359877)) (lf 1324114368627269638) (lf 468414498119122952) (lf 62129454243881)) (node (lf 110512261177481) (lf 11879702671) (lf 53331750363153) (lf 2056419)) (node (lf 86321931657349) (lf 846776247694688404) (lf 9076770979996205891734) (lf 3260675)) (node (lf 8117414157133615939732) (lf 35738221944865) (lf 69825498701915) (lf 3342691))) (node (node (node (lf 13221798021) (lf 136352327729216) (lf 13221798021) (lf 13221798021)) (lf 101716168335525) (lf 14631420108) (lf 131957301805228)) (node (lf 113809185431687) (lf 62125695672361) (lf 123709085524113) (lf 2056315)) (node (lf 5838675991) (lf 8254890043) (lf 136903762026697) (lf 3195173)) (node (lf 4362346525) (lf 46734412161093) (lf 140202833862875) (lf 92368640737296))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 14832738445) (lf 140203907735759)) (node (lf 3422740499) (lf 132503030833321) (lf 14698602707) (lf 67077457805372)) (node (lf 88520954929301) (lf 4362575925) (lf 16846151899) (lf 3244337)) (node (lf 53330676293657) (lf 47834058006599) (lf 436900847076114464) (lf 126454038577176))) (node (node (lf 40134926082057) (lf 11611185293) (lf 14966972615) (lf 16175194349)) (node (lf 29138736029701) (lf 102266662445202) (lf 990910679573102740) (lf 17114734817)) (node (lf 102265051635858) (lf 864795044787683500) (lf 6241820749) (lf 3244363)) (node (lf 1315079681447600132) (lf 118210990497927) (lf 56631493189671) (lf 98967321215016)))) (node (node (node (node (lf 4630683653) (lf 1753174) (lf 4630683653) (lf 4630683653)) (lf 127005338427527) (lf 972891882211819716) (lf 66528037642313)) (node (lf 1155085) (lf 16040452263) (lf 101553901350691461298487312) (lf 1859763)) (node (lf 117108257235077) (lf 136902151184565) (lf 119311441764553) (lf 3178761)) (node (lf 4228128795) (lf 35738289045536) (lf 6510338135) (lf 3309933))) (node (node (node (lf 2617319431) (lf 123158724870216) (lf 2617319431) (lf 2617319431)) (lf 97318121808009) (lf 7315529805) (lf 62129856897071)) (node (lf 26940249612297) (lf 62126769446953) (lf 8855446076609906933904) (lf 8523833435)) (node (lf 118207768879251) (lf 12819325083) (lf 136904298930329) (lf 3326245)) (node (lf 6509830169) (lf 117111747322053) (lf 140202699612375) (lf 116557896908816))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 6376005711) (lf 140203773255855)) (node (lf 12013723795) (lf 106114751733905) (lf 1744981) (lf 69827176546366)) (node (lf 119309428007063) (lf 33538661785629) (lf 1810525) (lf 3244351)) (node (lf 106113677893785) (lf 47833655336967) (lf 8302034753247350751392) (lf 92369446043676))) (node (node (lf 92918464454791) (lf 1433647) (lf 16040714383) (lf 132507057660081)) (node (lf 46731190509573) (lf 29140480991253) (lf 51682885648406) (lf 16712081601)) (node (lf 33537051025429) (lf 4362592315) (lf 105180088500219139439820828) (lf 3178833)) (node (lf 12148088997) (lf 127007486173319) (lf 468430992672604198) (lf 123156577386536))))) (node (node (node (node (node (lf 155655) (lf 1474612) (lf 155655) (lf 155655)) (lf 12148056197) (lf 1646665) (lf 1108016365720846502)) (node (lf 92918464454789) (lf 4228243495) (lf 62128917192783) (lf 811091)) (node (lf 83418980840616371454885892) (lf 32988905898004) (lf 135804250415303) (lf 139654084690112)) (node (lf 51131384569877) (lf 8523341883) (lf 123709890928797) (lf 3277149))) (node (node (node (lf 11074084997) (lf 2080894) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 972891882211803272) (lf 7584194637)) (node (lf 112710479126669) (lf 35737416622121) (lf 132505178595473) (lf 16712130775)) (node (lf 117110136283269) (lf 136902151184553) (lf 123709622509721) (lf 3277077)) (node (lf 6375858209) (lf 12953559225) (lf 6376087639) (lf 3309935))) (node (node (node (lf 4765048839) (lf 123159530176596) (lf 4765048839) (lf 4765048839)) (lf 828755251310133384) (lf 14027432133) (lf 69826438291503)) (node (lf 7674638247921714299016) (lf 91882494649641645491191824) (lf 5704933395) (lf 16846119099)) (node (lf 18143619768341) (lf 35738222026805) (lf 8255152219) (lf 3162411)) (node (lf 35736342732825) (lf 13490495621) (lf 1843297) (lf 92369177608216))) (node (node (node (lf 40133315338245) (lf 139654083887216) (lf 40133315338245) (lf 40133315338245)) (lf 7315365933) (lf 7449862223) (lf 62129856946257)) (node (lf 1220629) (lf 1466419) (lf 46734747664404) (lf 17114718431)) (node (lf 7969822190145161576596) (lf 106115557187765) (lf 51133398294557) (lf 3342661)) (node (lf 123705863905425) (lf 12027664488512367419398) (lf 15839543460) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 44535120453641) (lf 9076870067985174806694)) (node (lf 110512261111941) (lf 4058562945784431820814) (lf 62128917192781) (lf 2023651)) (node (lf 99516339626131) (lf 846777897163571364) (lf 9076798002144061571270) (lf 3195139)) (node (lf 121506572181645) (lf 140200686117039) (lf 1008927827197264028) (lf 3162467))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (lf 468396903785332744) (lf 1695949) (lf 16175177933)) (node (lf 918828892453707908) (lf 62126769446959) (lf 123709085556881) (lf 2039929)) (node (lf 1677910035) (lf 1116998273120764072) (lf 123709622493385) (lf 3244321)) (node (lf 423372451980984334) (lf 12953460897) (lf 8523604055) (lf 3219847))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 15906480325) (lf 140203907735783)) (node (lf 1204243) (lf 132504104607919) (lf 14430150867) (lf 8188166236)) (node (lf 13745371906056) (lf 4094124061) (lf 14967087323) (lf 3326251)) (node (lf 53330676293661) (lf 14295801989) (lf 53332622934096) (lf 116558433779736))) (node (node (lf 22541666230281) (lf 11879686285) (lf 14966989007) (lf 508967238281003056)) (node (lf 15944596496389) (lf 12550840499) (lf 990910679573217428) (lf 17114800369)) (node (lf 10404369013426366930962) (lf 106115557138589) (lf 53332555767837) (lf 3342663)) (node (lf 29140078370853) (lf 127007486189767) (lf 1892455) (lf 131951865233436)))) (node (node (node (node (lf 2483101701) (lf 1572928) (lf 2483101701) (lf 2483101701)) (lf 96218610196615) (lf 468418346611163144) (lf 66527500755017)) (node (lf 110512261243017) (lf 16040468655) (lf 62127843385361) (lf 2056403)) (node (lf 99516339658901) (lf 846777897163456660) (lf 9076798002144061472918) (lf 3293443)) (node (lf 8117414155484147122316) (lf 292768064666468384) (lf 6510338139) (lf 3178861))) (node (node (node (lf 7231862348606289805445) (lf 139650862661696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222823) (lf 1679437) (lf 1957999)) (node (lf 113811198713999) (lf 35737416605713) (lf 132505178546321) (lf 1040507)) (node (lf 47830433718279) (lf 4228341811) (lf 119311307448473) (lf 3227941)) (node (lf 6509830173) (lf 46734143692805) (lf 123710025162959) (lf 1179664))) (node (node (node (lf 11208417415) (lf 139652339056726) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 15906480269) (lf 140203773452495)) (node (lf 10134659219) (lf 106114751766673) (lf 14430134419) (lf 7248511036)) (node (lf 101715094462613) (lf 35738221912093) (lf 14967070875) (lf 3309875)) (node (lf 53330676293649) (lf 56630151028807) (lf 53332622835744) (lf 131951596797976))) (node (node (lf 79791760533807327459983364) (lf 15906218149) (lf 16040714439) (lf 132507192107185)) (node (lf 46730922074117) (lf 1482805) (lf 1761367) (lf 17114734785)) (node (lf 119859250954395) (lf 864795044787617948) (lf 51132995575837) (lf 3260747)) (node (lf 99517413531813) (lf 127007083520135) (lf 61029808136231) (lf 1376296)))) (node (node (node (node (lf 4630814725) (lf 1835104) (lf 4630814725) (lf 4630814725)) (lf 95668787273862) (lf 7969930299079227113608) (lf 66528037642281)) (node (lf 9887797121271134789636) (lf 12819226767) (lf 123709085573321) (lf 1728691)) (node (lf 117110136316053) (lf 101716973658265) (lf 136903762043093) (lf 3211529)) (node (lf 6375612443) (lf 35738154827808) (lf 69825498701903) (lf 3342701))) (node (node (node (lf 4764803079) (lf 126457259802696) (lf 4764803079) (lf 4764803079)) (lf 101716168319113) (lf 6241755205) (lf 69826572574799)) (node (lf 2951695233922430500872) (lf 62125695639569) (lf 8855446076609772716176) (lf 8523833403)) (node (lf 118207768879239) (lf 12550824091) (lf 136903761928345) (lf 3211559)) (node (lf 4362346513) (lf 13758963909) (lf 140202699579599) (lf 123154966773776))) (node (node (node (lf 13745036271623) (lf 139653010145376) (lf 13745036271623) (lf 13745036271623)) (lf 4094042157) (lf 7449747535) (lf 1144046262788341966)) (node (lf 14161207443) (lf 132504104607913) (lf 51132995624981) (lf 69827176415294)) (node (lf 101715631349909) (lf 4094074925) (lf 53332555817045) (lf 3350935)) (node (lf 123705863938201) (lf 56629748359175) (lf 23757373539) (lf 98966515908636))) (node (node (lf 92919001325703) (lf 3288719399) (lf 8781650092566125265038) (lf 1085498367919390896)) (node (lf 46732801187861) (lf 33538661720085) (lf 47834259308566) (lf 16711950529)) (node (lf 51129237069845) (lf 69823350956091) (lf 123709890978005) (lf 3211601)) (node (lf 11342749829) (lf 127008023044231) (lf 495453140528185382) (lf 126455112319016))))) (node (node (node (node (node (lf 141838207991812) (lf 105565196386356) (lf 141838207991812) (lf 141838207991812)) (lf 810742502202318980) (lf 44535120453701) (lf 1071983720075411622)) (node (lf 110510650499205) (lf 3154436111) (lf 53331750412305) (lf 811059)) (node (lf 86321931657363) (lf 101716973740181) (lf 122609976631495) (lf 136355549806784)) (node (lf 88521223348365) (lf 8523341871) (lf 123709890863261) (lf 3293533))) (node (node (node (lf 13221568645) (lf 109964048269376) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 647245) (lf 7584194605)) (node (lf 112710479093893) (lf 26941189333009) (lf 123709085556937) (lf 17114783975)) (node (lf 6641530511650192507012) (lf 136902151184537) (lf 136903762043081) (lf 3326229)) (node (lf 4228079639) (lf 12953559217) (lf 8523604059) (lf 3342703))) (node (node (node (lf 9597689991) (lf 126458065109076) (lf 9597689991) (lf 9597689991)) (lf 828759099802173576) (lf 14832771277) (lf 13503521126143398363182)) (node (lf 7674638256168252850316) (lf 106114751783081) (lf 6107619411) (lf 139654822838458)) (node (lf 13745439023113) (lf 35738222026781) (lf 6376087635) (lf 3195179)) (node (lf 53328528777241) (lf 14295867589) (lf 53332690051153) (lf 1245208))) (node (node (lf 22541666164741) (lf 3984766962290204639244) (lf 7449731087) (lf 62129856946225)) (node (lf 29138736029715) (lf 3959857203) (lf 50583239688212) (lf 17114718399)) (node (lf 7969822186296669536392) (lf 106115557187741) (lf 6241869853) (lf 3211591)) (node (lf 123708011454617) (lf 12027736546106405347334) (lf 15168209060) (lf 117658213859356)))) (node (node (node (node (lf 9798992004) (lf 131953475846196) (lf 9798992004) (lf 9798992004)) (lf 56627600613383) (lf 44535120437257) (lf 66528037642343)) (node (lf 92919001391241) (lf 11879702695) (lf 53331750395921) (lf 2023635)) (node (lf 117108525670547) (lf 846777897163571348) (lf 8191327264458147414166) (lf 3227907)) (node (lf 6936696433977169445004) (lf 105565935583406) (lf 1826911) (lf 3228003))) (node (node (node (lf 11074183301) (lf 126456722931776) (lf 11074183301) (lf 11074183301)) (lf 468400752277372936) (lf 1794253) (lf 16175177901)) (node (lf 3154255887) (lf 35737416605737) (lf 132505178579089) (lf 16711884985)) (node (lf 47830433718291) (lf 4228358203) (lf 136904298930389) (lf 3326241)) (node (lf 1318945) (lf 7121298999747529801888) (lf 8523604047) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 123159664394326) (lf 10134610055) (lf 10134610055)) (lf 483375) (lf 13758931085) (lf 132507192058063)) (node (lf 1543675923) (lf 106114751766697) (lf 14698586323) (lf 8188166204)) (node (lf 17593863946248) (lf 35738221977645) (lf 16846135515) (lf 3178801)) (node (lf 35736342700049) (lf 954875284611965060) (lf 436900847076114464) (lf 117657945423896))) (node (node (lf 40133852274697) (lf 15906250925) (lf 16040730831) (lf 508967238012370992)) (node (lf 29139004497941) (lf 12148170899) (lf 972894631594852500) (lf 17114800353)) (node (lf 102814874558611) (lf 106115557073053) (lf 6510321741) (lf 3162443)) (node (lf 29139809902597) (lf 113812943986823) (lf 61029942616135) (lf 136349911810076)))) (node (node (node (node (lf 4630585349) (lf 1638472) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 468418346611146760) (lf 66527500754985)) (node (lf 7379454313395251101828) (lf 12819226791) (lf 62128917192721) (lf 2056371)) (node (lf 117108525703317) (lf 106115288703145) (lf 9076798001593970114710) (lf 3326211)) (node (lf 8117414157133615890572) (lf 35738289143856) (lf 53332690001999) (lf 3195245))) (node (node (node (lf 1105927) (lf 116561655005256) (lf 1105927) (lf 1105927)) (lf 97318121824393) (lf 5436448837) (lf 69826572574823)) (node (lf 113261375774854) (lf 62126769446957) (lf 8855378520966094717072) (lf 1007707)) (node (lf 5838659603) (lf 4501284810151336230938) (lf 136903762026649) (lf 3260709)) (node (lf 2214797329) (lf 1459208065542299652) (lf 140202833862871) (lf 105562780467216))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 1695823) (lf 140203773452463)) (node (lf 12013707411) (lf 132504104607917) (lf 14698569875) (lf 2089087)) (node (lf 101715631349911) (lf 4362575917) (lf 14698569883) (lf 3178813)) (node (lf 87046201075363972785569808) (lf 43435608825863) (lf 53332488618016) (lf 136349643374616))) (node (node (lf 79791760605864921497911300) (lf 15906349229) (lf 13893165199) (lf 16175177937)) (node (lf 46732801155093) (lf 33538661834789) (lf 52232641372183) (lf 17114603713)) (node (lf 119859250946194) (lf 851282596235411612) (lf 6241820701) (lf 3293515)) (node (lf 11611218085) (lf 127008023109831) (lf 495453140528414790) (lf 105564391079976)))) (node (node (node (node (lf 2508919334607006007301) (lf 1884262) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1035923583082487942) (lf 936859236700815496) (lf 62129453998121)) (node (lf 86321394720901) (lf 16040452239) (lf 132505178595529) (lf 1126035161941164210)) (node (lf 99516339626117) (lf 136901614280873) (lf 119311441764505) (lf 3244301)) (node (lf 2214780943) (lf 12953575613) (lf 6510338127) (lf 3211631))) (node (node (node (lf 4764852231) (lf 131954818023496) (lf 4764852231) (lf 4764852231)) (lf 6789194545579406164104) (lf 7315497029) (lf 69826572574767)) (node (lf 2951695242168969052172) (lf 62126769446929) (lf 1728595) (lf 8255135803)) (node (lf 83573018345606) (lf 16845856923) (lf 9150593986187843240136) (lf 3227943)) (node (lf 6509830161) (lf 112713432342661) (lf 1008928926708973774) (lf 131951059927056))) (node (node (node (lf 22541666164743) (lf 131956831289446) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 6375989319) (lf 1080995317645164718)) (node (lf 12013756563) (lf 132503030800529) (lf 51132995510293) (lf 69826371108926)) (node (lf 101715094446217) (lf 4094074909) (lf 6510321755) (lf 3178821)) (node (lf 106113677893777) (lf 56630687948871) (lf 1892579) (lf 1277980))) (node (node (lf 110511187370119) (lf 4228259887) (lf 1712209) (lf 1007715)) (node (lf 46732801122309) (lf 32988906012708) (lf 51682885550102) (lf 16175079617)) (node (lf 33537319477269) (lf 4362592303) (lf 123709890977949) (lf 3293521)) (node (lf 99517413499013) (lf 963883583378350214) (lf 127008828350631) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13e2433c3d909f1 0x2082434c3df0b2e 0x1b72435c81f0c1e 0x130427d486d8d6a) (w 0x9c4139818e90df 0x1b3434084e090e3 0xe2c1c6825890e7 0x21d634086dc8717)) (q (w 0x21de03f808b001d 0x13fa43cc44f0151 0x3dc180487b8b36 0x21fe18c830e90fb) (w 0x16f4286488186da 0x1a6c30248838d52 0x18dc36d48858d22 0x65c19c8176910f))) (q (q (w 0x1a2427d48898322 0x2236087800e9117 0x223e27584ed0062 0x1442448c4c109c5) (w 0x46400748938d52 0x1aac20048958212 0x1b4244bc50f0a22 0x1a3c28a48998d6a)) (q (w 0x16d41f5850f8a1e 0x4941e184ee8a2b 0x227607783009137 0x1fda43dc13310f5) (w 0x20da44fc31d0632 0x212a450c5370a7a 0x228645088410a6a 0x1f5c3e585330f99)))) (q (q (q (w 0x47427647d79142 0x228e3d687709143 0x2054452c3230fe9 0x144a454c7c7114f) (w 0x1a0436c48ab87e2 0x1f22457c4f9115b 0x1f1644f87c5062e 0x1f92458c3f30a1d)) (q (w 0xc3a459c7dd023a 0xb3c12c48b58d22 0x22e61dd84f2916f 0x22ee3f185390fd1) (w 0x22f6402811d1031 0x2046408811d1095 0x227c40383230fe5 0x204c08e884c913f))) (q (q (w 0x1d2c3c58776917f 0xc3a460c2510856 0x231608888c385de 0x22ba463c111001d) (w 0x3a233c46308ce 0x1c643a648af87e6 0x1334276474d84a2 0x45408b880a9193)) (q (w 0x1624219480b9166 0xc743fa48b38b02 0x111421148cb900a 0x43c27948cd8842) (w 0x922467c3bb0b12 0x130427248d185ba 0x22c62d888b091a7 0x1b7246ac1dd02c5))))) (q (q (q (q (w 0x1a2427248d78d76 0x1d2e3a5825091b3 0x236e2a6844b0865 0x5c626b81710ab1) (w 0x4f426bc13b001d 0x76c08a816a91bb 0x23862d085d491bf 0xc6c10e825705e5)) (q (w 0xd7c36848e3864a 0x22cc44748e58ae2 0x231e09288c691cf 0x1b42474c3c70865) (w 0x48427948eb8ae2 0x10cc00785890776 0x23b647384cf09a2 0x13ca477c5891171))) (q (q (w 0x21dc1dd8425088e 0x23c626784d10866 0x23c4479c3c109dd 0x46c085800e91e3) (w 0x58a478c8f111eb 0x6bc1ce48f78122 0x23ee02d842491f3 0x2440b448fd88fe)) (q (w 0x24061e684ee91ff 0x236e27788db09d9 0x2012481c4490bc5 0x241e3e389058642) (w 0x24260898107001d 0x242e41486f11099 0x5aa44bc8db112d 0x1134319490d8226)))) (q (q (q (w 0x1641f688f0921f 0x24461e085e691e3 0x3a489c6c50d3d 0x1444018891581aa) (w 0x153c2a984eb09da 0x35c44b4917899a 0x133419588e301b6 0x1bc412b86c6912f)) (q (w 0x1742471c32b043a 0x228c3cf49198382 0x246e32388a38856 0x1641ff84cd11cd) (w 0x247e1c1839a923b 0x1d24490c7a90e1d 0x88c10e4923800e 0x1c2c3af83b8924b))) (q (q (w 0x18ca493c42b0ede 0x24a62f185e704ea 0x18cc13782750491 0x1c49087729257) (w 0xd0c36749218856 0x24be2cc84f8925b 0x2da498c2010619 0x1c6438b49338532)) (q (w 0x9bc33c890e8e2f 0x7ec2f282490bce 0x3942734719863e 0x24de02c821c926b) (w 0xeda49cc1c10735 0x1dbc49dc70b0ebe 0x434461493d8856 0x24fe26084f89187)))))) (q (q (q (q (q (w 0x13924a0c6b50d99 0xec42f349438d0a 0x138c260881a928b 0x1a2418149478ad6) (w 0xd4c368494981ee 0x253624885d69297 0x8724a7c3530731 0x9624a8c28f046a)) (q (w 0xd4c1ce49538d86 0x255e30f841492ab 0x1b3a4acc49100e6 0x4cc0a7495b8c4e) (w 0x187c117495d8376 0x17524b0c2bb12bf 0x4ac0a749638922 0x259e24b85d492cb))) (q (q (w 0x17944b4c6230d99 0x25b634084e292d7 0x1c3e388870f000d 0xc1434181eb12d5) (w 0x1c462b583530602 0x17aa4b7c68909c5 0x25ce311897183d6 0x21ca4b7c96f0605)) (q (w 0x17942f386230762 0x25de2d085d092eb 0x178a4bcc3430da1 0x134c489497b92d2) (w 0x25f601982069227 0x20124bfc74d0f4d 0x10fc3664981863e 0x1c2c3ca862a9307)))) (q (q (q (w 0x20124c2c42b0ede 0xbbc007498781ee 0x262e10b82589313 0x25ea4abc49112ad) (w 0x139a4bdc56b0d6a 0x25ec1d8880501ee 0x248c128497b8ad6 0x1f1c2ff897a9247)) (q (w 0xc3c102898892f7 0x263622683ce9313 0x1c642f285e7004e 0x95c10e498f83f6) (w 0xbbc217869f0d8e 0xcc00783cf09aa 0x1b1e02c85e30bca 0x264635a856b12d1))) (q (q (w 0x26442f281fb0d8d 0x17fc35186d712f6 0x175a4bdc3f109b6 0x1edc248899183a2) (w 0x8a24c9c8271062 0x1cc4b087bf0572 0xaec0368228932b 0x8a64ca883f0f72)) (q (w 0x8a43fc894d0ffd 0xa3c062899303a6 0x1bc437682590532 0x113c34f86c70d86) (w 0x26426a82ef088a 0x7ec100800f079e 0x178c2f2803303d6 0x1b3204cc0590412))))) (q (q (q (q (w 0x1354177869f0d66 0x188c02c8205001e 0x1b1e24985d68453 0x210c06281d30f82) (w 0x1bec3768677106a 0x94c14c828f0c66 0xf3c013802d043a 0x263c11485e7089a)) (q (w 0x219204cc0590132 0x1c4441a86fb12ae 0x200c409807301ee 0x3dc4b742299086) (w 0x201c4b0880e8cef 0x7ac4a2471180e6 0x1c4407b867709ce 0x1a0c18047118ad6))) (q (q (w 0x200e4a5835301ee 0x209a3fbc7f70fe6 0x1fdc38888091006 0x15ac11486f10dda) (w 0x179c1d884e68453 0xbc6178869e8e23 0x3c12c84d50d86 0x1c1438881fd03ee)) (q (w 0x20d2388c0590b8a 0x3dc40187110dda 0x82411488050ad6 0x1bc4412471187a2) (w 0x8a410b87110fef 0x1a8c1e8897b0132 0x136c3e385ff0412 0x104204cc56b07e2)))) (q (q (q (w 0x1d2412842298922 0x138c34086cc8e23 0x201e03984128e93 0x9623b9c7730855) (w 0xda412c480986ca 0x124c3e0494586e2 0x252e34086d08f83 0x2364181496f89c2)) (q (w 0x263e07b830292f7 0x1ee206fc0df05e5 0x23824c9c491092e 0x1a0c36e48e18376) (w 0x1c2c3848006932b 0x1c49d87088e17 0x24ee1e8887a8e13 0x24fa4cbc56d0ba1))) (q (q (w 0x15ac2e849998b32 0x24ee49d881a9337 0x1f7a04cc7c70132 0x4cc0a5499d8ada) (w 0x268604c8818933f 0x20824d1c3830731 0x166c42a49a592c6 0x26a629986b0934f)) (q (w 0x3a4d5c4d1001d 0xf342f349ad840a 0x1a7c177813e935f 0x144422584330a9e) (w 0x133446d84ed09de 0x17fc35183f70a3a 0x3a46dc059118e 0x236c49d49b18066))))))) (q (q (q (q (q (q (w 0x26604c88190f8e 0x238a46dc0f302a1 0xc9444b869f122e 0x133428e8059102a) (w 0x239c47587de912f 0x16444b84cd06a6 0x147435886b50a3a 0x17fc35183f107ee)) (q (w 0x23b22ffc9a10132 0x225e02c83ff0a66 0x17fe2ff893b0f8d 0x1b42471c59b0ba9) (w 0x23ae18088e78d06 0xc02476c3f71275 0x15c447380ef06a6 0x147448e491786a6))) (q (q (w 0x245c3ef889707e2 0x2094378881511da 0x17fe2ff89a10f8e 0x31a44bc58f1125) (w 0xf3427942d985b2 0x24761e0842491db 0x201249dc3c109d5 0x241404cc0990bfe)) (q (w 0x26664cc88188bff 0x15b607e856d1121 0x25824d0c0830185 0x14dc35849b380e2) (w 0x25f64be85e2936b 0x17424dbc4d30865 0x25fc32349b9836a 0x26ee266851092ff)))) (q (q (q (w 0xcfe19f833d0d3d 0x1b724dec53d0d61 0xc9c40a89bf8706 0x206a4e0c5a10d6a) (w 0x1a8c4e089b51332 0x1b3a4ccc09907a2 0xe624e0c62706ba 0x27161c189c38382)) (q (w 0xc9c40a89c786a6 0x1a8c4cc852b0d62 0x24624ccc8250132 0x1bc440a89c98b36) (w 0x272e40d856b1332 0xdca4d0c09f1341 0x2540b543398672 0x273e15f87b4939b))) (q (q (w 0x20524e8c58d09d9 0x27564cc89d38de2 0x20624e8c15d13a1 0x275e04c86a3136a) (w 0x16c06481d913a1 0x11ac4d989610f6a 0x1b041ff8817085a 0xa5c37588f10d2a)) (q (w 0x208410e87f50532 0xca44a886af1032 0x164351820913ae 0x1bb404c85c50c02) (w 0xa5e4ea89cb1332 0x206214cc1c10739 0xffc29e89cb11e2 0x26402c829708e6))))) (q (q (q (q (w 0x1fd415d8298852f 0x14ac35883290533 0x1bb440a83531042 0x1a8c4cc82970de2) (w 0xc8435842978132 0x254648286b091e3 0xa5c04c86a30a56 0xa5e14b85fe92c3)) (q (w 0x17fe1e8859b127d 0x206a404c36b1011 0xc422ffc9610bfe 0x17fc40c493f840a) (w 0x2643518297136a 0xa5e31186d48133 0x209437780991039 0x25860dc814e8bff))) (q (q (w 0xe724ccc4cd09dd 0x26fa4d9c359038a 0x15dc44849bf8b5a 0x1ac24e8c0fd1397) (w 0x1cc4af49d58a3a 0xf642d684fe92bf 0x276634285f693af 0x3c43ef49db89fa)) (q (w 0x277e34d85e893bb 0x1b624f0c57709c5 0x177c30449e38c6e 0x28c0cb49e58d46) (w 0x27a62da850c93cf 0x27ae26985b10a19 0xd9e1b3836f04b1 0x65a4f6c4750cc1)))) (q (q (q (w 0x191446049ef84e6 0x19fc2fb49f18c86 0x27d62bb86d093e7 0x24324fbc6b50db1) (w 0xf4430649f98116 0x27f635186b093f7 0x22624ffc3d909fd 0x14644dd4a018aee)) (q (w 0x8c01283149377 0x188430b883c9407 0x281e31185e8940b 0x1822504c5ad10d9) (w 0x4742774a0b809a 0x283e31b89f6941b 0x1822508c69b0619 0xec420b4a138d4e))) (q (q (w 0x285e24a8416942b 0x283250cc69b0621 0x1c5c0034a1b899a 0x28762db850e8e2f) (w 0x17f250fc071082d 0x95c1ba4a2187b2 0x28961fa84229447 0x1baa449c5b71125)) (q (w 0x1ad44df4a278c6a 0x28a607e89e0937f 0xdde129825706ed 0x13ba515c5df0c05) (w 0x1ad436d4a2d804e 0x28c61ac87de945f 0x20fa519c6251279 0x50251ac6210c3a)))))) (q (q (q (q (q (w 0xb443c4a3785de 0x146028893290f3 0x37a28ac5210a29 0x1a944ea40df867a) (w 0x24ce28f8a1a867b 0x237a440c1151101 0x7644d048df8632 0x275609989d69343)) (q (w 0x26e2233c5a908cd 0x1c5400349b98ae2 0x1c3638680068e2b 0x942003c713000d) (w 0x1d1c12847138e8a 0xbae3aa82ea84a3 0x10aa3a2c76f0855 0x1dd421547478ee2))) (q (q (w 0x1dbe3bb842a8eab 0x132a215c7790855 0x1e3c2ee44cb8f02 0x1dd63c985dc8ee3) (w 0x17723bbc7910bb9 0x1eac38945dd8f1a 0x1d163d587448e27 0x1cca2eec7ab0bb9)) (q (w 0x1eb43cb47338f5a 0x1c363d6870c8ef3 0x1d1a128c7ad04a1 0x1ea439a47478f5a) (w 0x1cfe3d4873e8e6b 0x1da23b0c7a90ec1 0x1ea43b847698f52 0x1cde3d187368ee3)))) (q (q (q (w 0x1d52003c7a3000d 0x1e2c3b147558f46 0x1dae3c5876a8ec7 0x1e1a3bfc78b0efd) (w 0x1e2c38a47818f16 0x1dbe3c5876e8e2b 0x1caa39dc75d0e75 0x1d743a1472b8eba)) (q (w 0x1c9e3ae87268e87 0x1b52397c75d0e5d 0x16e4219475d940e 0xba417389228b73) (w 0xc1418081ef0f0f 0x1e36258891c8f17 0x1e3e25883c50849 0xdd23c8c3510739))) (q (q (w 0xc442f282ed0c5e 0x1e4e0fd8a19062a 0xc422dcc5b30b71 0x3a3cbc1fb05de) (w 0xd444d147a38236 0x1eae1ed870e8f53 0x1eb627d84ff0992 0x24762d585a50edd)) (q (w 0x228250dc3831049 0xec42784a399356 0xa4414e80c09477 0x131426189208523) (w 0x28fe2c78516947b 0x248a46cc8d90601 0x962520c20d041e 0xeba16ac2d50596))))) (q (q (q (q (w 0x164c46b4a4386f2 0x1214246842a91af 0x3b60768150948b 0xe72523c5950ba1) (w 0x77c3ef4a498576 0x130c2714a4b8f6a 0x293e2c985d0949b 0x52a2aec55d148d)) (q (w 0x10ca528c0e9025a 0x1c3924a538b76 0x15862b08a4e94ab 0x32a527c3eb1105) (w 0x175a52bc09f010e 0xe1436e448d891a 0x17c098814e94b3 0x2976039814e94b7))) (q (q (w 0xd8a52fc56b0bad 0x1b42530c7130eae 0xd361a68a638d72 0x1b6a532c6a90dd5) (w 0x1b7a533c27f0506 0x1d3a534c27f0506 0x1dea535c2c50e26 0x29b624c877b8e8a)) (q (w 0x29be35583f10a19 0x29c6266851b0a21 0x298a539c25d0da9 0x29540824a758692) (w 0x295602185fa820b 0x29de03380f502a1 0x1d4a52ac04114a9 0x5b40d647538e1e)))) (q (q (q (w 0xdf435e86dc94f3 0x29f61f8860294f7 0x105253fc4cd09e1 0x117436c4a8180e6) (w 0xe62541c59d0baa 0x33c0824a8586fa 0xd241bd8398820b 0x29e61408a78950f)) (q (w 0x8b2544c493082d 0x97c5394a8b8032 0x1bac326870694e7 0x133409184f0951b) (w 0x2a461bf839a951f 0x1632549c6bd0db5 0x21ca54ac4ef0896 0x2a1254bc4370876))) (q (q (w 0xabc3a54a858692 0xd0c44c4a99854a 0x2a7634986ea9537 0x145a54fc11111e5) (w 0x29ec4604aa1899a 0x2a8e26184e094f7 0x29ba552c7a50c8d 0x2da537c51b099a)) (q (w 0xfc42114aa7801a 0x127c25484329553 0x294453b870e9557 0x14742764a5b94b6) (w 0x6a40a74aad899a 0x2ac623a86ea955f 0x1742247c48f0bad 0xb3412c4ab38ae2)))))))) (q (q (q (q (q (q (q (w 0x1a5c18842cd85ae 0x2ad63b383e885af 0x2ade09583d10a2d 0x226a55cc3eb0865) (w 0x12842114abb899a 0x180c14d821c957b 0x9c20d4abf8c12 0x4442774ac18846)) (q (w 0x2b16024841c9587 0x21c1df84ab0839 0xefe26a800e810f 0x1982563c0a5032d) (w 0x1bc5444ac988de 0x2b2e030814e9513 0xf92548c2ab1521 0x1d8c3cd43e5808a))) (q (q (w 0x6c566c62b076e 0x17da567c4e304ca 0xe72568c45d08b2 0x167c2ea4ad3856a) (w 0x2b5e2dd850c95ab 0x17fe30185ff0c09 0x1b3a56cc6a10dae 0x11d42004adb86a6)) (q (w 0x2b7e06c817695bb 0x2b2570c4910b99 0x8606380c90042 0x2b2571c1cd132d) (w 0x9b40148453031a 0x3a056c0c30192 0x4640b5418d80fe 0x188c2f5426d8116)))) (q (q (q (w 0x282e0258a0a95cb 0x87a573c5a11371 0x87e02c829b0c02 0x44c574c08302d5) (w 0x2bb61d88a0695d7 0x2bbe31c83d50bed 0x5aa578c6370dbd 0xc52579c1650092)) (q (w 0x9c019816b0752 0x2bd634685e68753 0x2bde31782010bc9 0x181257cc61b0ffd) (w 0x238a04cc6030132 0x177c2f24afb8382 0x2bfe2ef85e295fb 0x3a580c4cd0a25))) (q (q (w 0xf04279410d821a 0x1a8c2ef80989607 0x2c1e31e86d8960b 0x2c2609781350e2d) (w 0x2c2e3b9842b0f5a 0xf4c233c46708d1 0x1cd43b944698c7a 0x2c3e26684ea961b)) (q (w 0x24c2588c5270d61 0x14b449d493186d6 0x2c0e2968b029277 0x285a589c5191191) (w 0x47c0864b1580de 0x157c2c885d0821b 0x2c662b7894c962f 0x2c6e1ab8a730739))))) (q (q (q (q (w 0x2c762a0854709c5 0x13b258fc5df0d3d 0x175a590c4eb0062 0xbbc4d84b23838e) (w 0x52a592c315061e 0x6fc4b34b2781de 0x2ca629888a092cf 0x13ca4efc9df0625)) (q (w 0x180a595c1210786 0xfb6353865507da 0x2cb618e81fb0629 0x2222597c47f0bb5) (w 0x166c2e840a7814e 0x2cce35585129663 0x22aa59ac275040d 0xc5c18a48ab8d56))) (q (q (w 0xf042f54b3783f6 0x144423985129673 0x1a9428e85109677 0x2cfe0d78196967b) (w 0x13ba5a0c31b061d 0x13b25a1c4ed0896 0xfdc4414a95952a 0x2d160dd85d09107)) (q (w 0x17da5a3c2b90735 0x6e41cd4b498c6a 0x2d362c184f29697 0x2d3e28680570a21) (w 0x2d3a5a8c3f90a1d 0x2d4e35284cd0a3a 0x144c287846d136d 0x1a942938423119a)))) (q (q (q (w 0x81a4dbc04b00aa 0x1bc0a74b558c62 0x2d5e24f842480df 0x2c0a5acc3f50841) (w 0x129c2ed4b5b8b0a 0x129c1de841c96bb 0x2d8631b8a2e96bf 0x38a5b1c1b90731)) (q (w 0x4ec08482ef09aa 0x1454458843281c7 0x2d9626884ec9163 0x1e3a5a8c13d16a1) (w 0x2d7c458478f8116 0x22c603f813d07e6 0x23ca5afc2790c65 0x177c2f34b6789a2))) (q (q (w 0x16cc360855896d3 0x2dae045841c8b67 0x19ba4adc35712b5 0x18ca5b6c2bf092a) (w 0x134c5a74b6f84ee 0x2dce15d866e96e3 0x26de4f289b7157d 0x26da455c4d51155)) (q (w 0x26de2ef83f10d4a 0x24025bac0a50195 0x4540c949018236 0x864122419383b6) (w 0x47428f88c896ef 0x2c3e1e08b0e96f3 0x14425bdc1bd123d 0x2cd42f14b7d89a6)))))) (q (q (q (q (q (w 0x109259ac6990bce 0x42c5b34b7f8962 0x2e0e03f81689703 0xc425c2c0950849) (w 0x6cc3d44b87823a 0x7ec08483108f53 0x14e404a81689713 0x2e3639f82129717)) (q (w 0x1d025c7c273040d 0x179a5c8c49b0efe 0xff41df44e989d2 0xefe355850f0a22) (w 0x2e4e0fd82ed0619 0x26f245bc2c7116d 0x130427e4b958d46 0x2e663538602972f))) (q (q (w 0x2e6e32686a70c15 0x17dc2fd82890421 0x1b3421e8410973b 0x2bba5cfc6250916) (w 0x3fc38b4aef8c22 0x15ac4b74ba181d6 0x127425384329747 0x185430d885e974b)) (q (w 0x35c18382f2974f 0x2c9e0d88b26860f 0x2b5a3c3c7870601 0x239256bc6a909a6) (w 0xd743684ba98d6a 0x124c0df85d49757 0x2ebe09984fa975b 0x98c36a4bb18982)))) (q (q (q (w 0xdca5d9c35d05fe 0xf9a12bc25304ae 0x21d427d437388b2 0x257243ac5ad0706) (w 0x61c062495d80e6 0x156c44c41878192 0x2ede0d98398976b 0x146c55d4bb986b2)) (q (w 0x2eee09988749577 0xc42456c8ad09f5 0x146c4794bbd8d3a 0x47459b4bbf899a) (w 0x29f62ef8a7c9783 0x2e1a5e1c43f0821 0x1b624dac9b50d22 0x2f1e35a8bc58b32))) (q (q (w 0x1b3a5e4c56b1121 0x134454f4bcb8c56 0xc5c1b28b92953f 0x70e0e181509727) (w 0x23ca5e6c4070b99 0x193456c4bcf8a6a 0x273629c89cc97a3 0x5940b080950a7d)) (q (w 0x2f562b4848c97a7 0x10825ebc09502c5 0x2240b54bd987a2 0x4ec4554bdb8646) (w 0x2f762c288c89157 0x295a5efc58509d9 0x2d7a52bc1e10966 0x133459e4b5f88aa))))) (q (q (q (q (w 0x2c3e28d8b0e967b 0x22aa5c0c5351701 0x14b43c648ab8a52 0x26635180988f1b) (w 0x64a3c7c5390f1d 0xc745c4419386da 0x26d619089b49713 0x22c2548c1bd1521)) (q (w 0xc41d448b18a52 0x11a62d484688753 0x12ea546c6a71519 0x182a25dc4bd085a) (w 0x2e2225ec6070d1a 0xc641d4460785de 0x182e2b98a968753 0x8b2234c48308d1))) (q (q (w 0x1e5a107c20f00be 0x4bc27e4a978222 0xb0a5c4c3d90992 0xf642fb47538ea6) (w 0x104425f8a3a97c3 0x1a142714a3b89f2 0x2f9609784fa97c7 0x4a600680090251)) (q (w 0x13f25f3c3df1241 0x158c2704be987b2 0x1c5c3848beb8856 0x15cc4c184e097db) (w 0x1c2c391810097df 0x2fce12d81f297e3 0x592574c11915d1 0x5aa5fac13b0212)))) (q (q (q (w 0x8fa5fbc53103ce 0x28644d74bf98536 0xc6408e81f917f7 0x269e2d089a697fb) (w 0x1a7a5ffc6570979 0x8fa371c6e30dc2 0x181c0074c0183f6 0x3002602c07d1807)) (q (w 0x8546014c018632 0x20245fe8c051802 0x2f065e08365116e 0x2ff60da81bf0f61) (w 0x300624b8493107d 0x19ba601c56b0b99 0x2c1a603c27d0512 0x151c2654b078d02))) (q (q (w 0x151e1ab86d08997 0x143a569c1cf15a5 0x143a604c05500b2 0x27aa605c049009a) (w 0x22b24f5c6ab07e2 0x13ea606c1330b5a 0xf9a607c1330b4a 0xb9c43e4c118eda)) (q (w 0x12b4251843290fb 0x305634c84f09827 0x17424b0c13312c1 0x230260bc5d50872) (w 0xe0c5b14c198902 0x17062a685c096c7 0x17ea60dc7410421 0xad44604c1d87ba))))))) (q (q (q (q (q (q (w 0x2c40d64c1f94da 0x308e5d0842a9843 0x1dc612c70b0e35 0x7c438a8738984f) (w 0x1d2c3948a789853 0x84253cc7150e1e 0x19ba108c7110e7e 0x1a8c4304c2b8922)) (q (w 0x73455948618d42 0x281e34d8a06985b 0x30be13c8277032d 0x30c609e8c0b02c5) (w 0x30ce3a287830af5 0xbfc18080191851 0xb5405080c09853 0xc6413640a18106))) (q (q (w 0x1ad41808812986b 0x1dd261bc6d10d06 0x30e61ec83db1742 0x1c3a4cfc1b9133d) (w 0xff43044c3b8262 0x30fe29488f6987b 0x1dca620c0cf17e1 0x191a621c5970b22)) (q (w 0x3f44754c458506 0x11242ed4c478aee 0x9e40554c4988a2 0x31361d989209897) (w 0x27ea48cc56b1231 0x16b45d749fb8412 0x314602683fe989f 0x180a629c69d1419)))) (q (q (q (w 0xf9a62ac60500b2 0x1dca62bc7730ed2 0x3540b54c598ee2 0x6dc0a84c5b82d2) (w 0x21b42d389f098bb 0x72c2eb4c5f8db6 0x318e07b814c98c3 0x2302588c6a51621)) (q (w 0x46c5fb4c658c4e 0x31a61ec841098cf 0x1792608c7171821 0x1324345497d92fa) (w 0x31b63b8868a98d7 0x31be09d810b02cd 0x58a638c3430739 0x247a639c1d91212))) (q (q (w 0xd3c3a6491f8372 0xba45204c75868a 0x15ac4014c7785ce 0x31ee1ab88c098f3) (w 0xe72612cc2500e9 0x74c1cd4c7d84c2 0x320639a871098ff 0x320e35b85630d99)) (q (w 0xc32642c07312c1 0x1cc1184c878d22 0x322e02c84009913 0x1b3a646c63b1181) (w 0x1c543a04c8f8d6a 0x157c4f84c91973a 0x325607b88d89927 0x19c264bc11702c9))))) (q (q (q (q (w 0x1e40b44c998916 0x327602984009937 0x248264fc38316c1 0xb9c17f4ca181ce) (w 0x167432186d89947 0x329e2b18aa2994b 0x8b2654c7130f29 0x1dec24d4cab8bea)) (q (w 0x32b61be8a928ef7 0x1dca657ca5b0e21 0x1cc20b4cb194b6 0x32d625985da9967) (w 0x29f265bc285045d 0x15043664a7d8d56 0x157c5224cb98d6e 0x8b265dc5d10baa))) (q (q (w 0xd2c3674cbd83de 0x18fc3884cbf8d72 0x330e31b8c0c9983 0x253a662c3b111a5) (w 0xb9c19b494f83a6 0x15a62b485d6998f 0x189436684390cd5 0xe041be874a9993)) (q (w 0x27ce4f9888686fb 0x23b2665c4c117dd 0x19fc2fc48ed8242 0x333e22e88c0999b) (w 0x265a247c56f091d 0x121c4604cd1836a 0x76c64b44879522 0x334e1f9841c992f)))) (q (q (q (w 0x19ba66ac0ff0e1d 0x4d40a64cd788c2 0x1141174cd980be 0x33761f3803d19b7) (w 0x337e232845b0cdd 0x13e4670c0431881 0x335a671c4c110de 0x1c5c3b68cdd06e6)) (q (w 0x130443784f90086 0x52463e81f286e7 0x2faa63ec22f0456 0x1a2a5f5c765076e) (w 0x11844fb4cd78a8a 0x339e2d484f919cb 0x1c5c27e805f19b5 0x1adc3684cdb9612))) (q (q (w 0xcd41754ce98ac6 0x8c413e821285d7 0x161c2194335845a 0x1141164ceb8afe) (w 0x4d402f84fd19db 0x33c635c8bca99df 0x158c3a288c10f2a 0x33d635c86ce99e7)) (q (w 0x7cc117824b0425 0xcd267bc33517e6 0x11842158cf98e86 0x1bdc40e4cfb8bea) (w 0x2a0422d842a99fb 0x13dc0978b090e12 0x1cc033893c825f 0x4cc27e814d08be)))))) (q (q (q (q (q (w 0x138c2728b1d087a 0x33c227bcbb10982 0x2fcc6774cf18692 0x336e39d8cdb0e2e) (w 0xdec1cc83310355 0x2c61528a990162 0x3a466d85730855 0x150426082f501ea)) (q (w 0x4cc5d884fd08be 0x33da67fc4c109ee 0x1c3438a873d0e72 0x98412e82309a03) (w 0x2fbc36a86b906c6 0x33bc5f98cdc86c7 0x1d64385873707c6 0x1d5e66d876d0eae))) (q (q (w 0x1304270843f06c5 0x1edc259841e86c7 0x1d5c1b1805b00da 0x20b421583b3104e) (w 0xbd466d84fd07a2 0x130460784e10762 0xcbc58d8a4086c7 0x2c41ce839b18fa)) (q (w 0x6e452d872100da 0x17c60887150e72 0x3a407a84c109fa 0xd8c4b0807305ea) (w 0x3d40788cff0b36 0x13f422f84f701d2 0x2c65d884c10266 0xd8e1168bf3045d)))) (q (q (q (w 0x207427bc6f71049 0x2c42cd85ad0eaf 0x102c38440b19762 0x102c49e4759802e) (w 0x13f40a6845f002e 0x10f44378b1d17e7 0x4cc26084e309ca 0x336e15f867098fb)) (q (w 0x1fd266ec03d12c1 0x118446040b18162 0x4bc5f94cef93ee 0x139421e8b1d19b2) (w 0x261c5d884c109c6 0x17dc19a412f8162 0x230412884650e7a 0x2fce116823104fa))) (q (q (w 0x19c53b81a30299 0x4be5d8812f01ea 0x33ba53bc1d30bad 0x33be4fb886d0516) (w 0x4bc3f980f718f9 0x12c420d40b18162 0x31f62f8868a8fe7 0x1dcc398873f19ed)) (q (w 0x4dc3844cff8e8a 0x34163a18cf69a07 0x24f420583d919ed 0x341e21587430e76) (w 0x17743ba87311a09 0x10c21e8d029a0b 0x1a2c2a28cfe9a07 0xf6468080d31a0a))))) (q (q (q (q (w 0x151668183d30816 0x8b42f98cf90ee9 0x215c5cd885899f3 0xd246794b9b90ba) (w 0x33d267fc5631182 0x33c41284d038692 0xf7c19a873d0ef2 0x9f415782bb19fe)) (q (w 0x5c00e8231045a 0x130440a8545087a 0x24822a2c043087a 0x13923bcc3b507a6) (w 0x130427c84e30a8a 0x32ac1f3454590de 0x341c3b483b5003a 0x10c4fb84610ee6))) (q (q (w 0x32ae43784c109f2 0x1d5a509c5df1425 0x32ae2b1843d1956 0x24f423089f70ead) (w 0x158c65580170816 0x138c272843d0a8a 0x23022a2c4c109f2 0x1c42655c3df041a)) (q (w 0x284c42f4b8d971a 0x138c2b585449427 0x15d449045458982 0x2a2a2b2c0fb0aca) (w 0x6411845758026 0x1bcc4104a8b8026 0xaec412881d19e3 0x1d2682cce31516)))) (q (q (q (w 0x84c54c822f017e 0xf7c0d6837f06f6 0x159422c846307a6 0x1c3438a871d0e7a) (w 0x3ec0c0818302fa 0x13e402180cf1a0a 0x27da0bec86f0982 0x10c2b9856319f6)) (q (w 0x338c0098019045a 0x130427c82f50a8a 0x60e2bb80b110de 0x1c5c3b28779076d) (w 0xd84145871088c7 0x28044fb886d069a 0x33ee15387108e3b 0x13e4021870f0e39))) (q (q (w 0x10c620886f0982 0x33c27084f90036 0x151405884c110de 0xc120c1c18305ea) (w 0xc1238ec1ed069e 0x2962682c1ed04ba 0x29a43884a598d7a 0x1aec2154d079a0a)) (q (w 0x342636f86dd08c2 0x1c440f687590461 0x29646838d09070e 0x342612f82309a0f) (w 0x138c272843d1a0d 0x13e402187170e1e 0x3402683c86f0982 0x14e43f94d018036))))))))) (q (q (q (q (q (q (q (q (w 0x60e0c188049a17 0xcd2686c0b10f8d 0x33ba687c40b07b2 0xba418085630696) (w 0x13e40f781ed1a0e 0x130427184e5087a 0x158c1ae8cee9a0f 0x341c181830505ce)) (q (w 0x138c272843d09f2 0x158c2a54cef8982 0x2fbc0d384610ee6 0x1c3c35a886d13ee) (w 0x10c67780ff01d6 0x60c43784c109f2 0xbac230876e8307 0xbae34189950db2))) (q (q (w 0x1c44655873f0669 0xcbc36e4cab845a 0x15ac2714cef8d7a 0x19342ef8b989a0f) (w 0x344e68787089a23 0x2a446878c250461 0x1c54388873d1532 0x3456021870f0e1a)) (q (w 0x7bc38485630ef1 0x1cf46894d17887a 0x138c272843d0e1a 0x21bc26084f90086) (w 0x9f42b18caa9a27 0x5c11682311a0a 0x345c18182e71a26 0x10c27184e5087a)))) (q (q (q (w 0x341643784c109f2 0x344e1e983d918b1 0x24f43af83df0bb9 0x1b243458d13076e) (w 0x4dc6824d17887a 0xe52682c54510de 0x8bc1bf8c25037a 0x1c543878a990e22)) (q (w 0xaa43884d199482 0x158c3b94d1b8566 0xac467d4d1d8ae6 0x2a641338d188563) (w 0x33ee38a82e705f2 0xac413e8c250459 0x328a68fc70f0e22 0xdfc3884ca38696))) (q (q (w 0x30941174d2186f6 0x1c440d680af050e 0x6cc1ca834702f6 0x209a0bdc70f1a42) (w 0x20b43e488311a16 0x205c6858820872b 0xf642058d009a17 0xe5c1bf82129a03)) (q (w 0xb9c17c8a990456 0x192466683369a47 0xe5c67a8a989a4b 0xbfa67acd210c56) (w 0x2dcc67a81ed1a46 0x10ac22c846107be 0x1c3c1a98ce90ae6 0x1cf45d0879d0e2a))))) (q (q (q (q (w 0x33c02180ff0e1a 0x1afc54c839699eb 0xbf434587791a42 0xecc68781ed05f6) (w 0x1c5438784c11872 0x348e07f870d0e7a 0x89415d81991a49 0x34641cb8399049e)) (q (w 0x7b417d82fd1a42 0x3452112c0cf0e1e 0x33ec17f834f068a 0x10fc2208c11044a) (w 0x3fc6918709084e 0x10c5d087a7019e 0x8962608cf509c2 0x93e14282870359))) (q (q (w 0x8ac140827f0359 0xe246104cf5849e 0xf4c68e438999ea 0x3fc38784c109f2) (w 0x9fc0eb81ac9843 0x2fa140c2b10502 0x3094057828d0342 0x67c05e40af845e)) (q (w 0x347c11540bd83ae 0x75c1c4419f9482 0x5b40cf82670562 0x1c843ad82e705f2) (w 0x99e387872d0e52 0x8ac05d80b90359 0x1a2c67c85f3184a 0x2e6199832f0662)))) (q (q (q (w 0x89c05dc0bd049d 0x2be387872d015e 0xac413f81d714f1 0x1ae40b68711015e) (w 0x7b417d809d0d16 0x1c3c39687290e3e 0x1bcc50940af819e 0x8ac1b982091736)) (q (w 0x209438783d10562 0x1c3439e8335184a 0x21bc26084f90086 0xf7c3bb80af1946) (w 0x158c68e845908c2 0x1c543878c210ae6 0x89402180cf01fe 0x3f443784c109f2))) (q (q (w 0xa0405d822e815f 0x1a2c2a486bf0e22 0x1de40f682fb013a 0x101c61c83b31a1e) (w 0x1c7c07e84c10816 0x1c3439e870f0e5a 0x276067804301fe 0x67a05dc2fd0da9)) (q (w 0x99c17f80b906ba 0x10fc2208c110176 0x27438484270852 0x10c07f80af09c2) (w 0x130427c8225019e 0x60c05880fd10de 0x10e45c8409d9a0a 0x105c19a82b90576)))))) (q (q (q (q (q (w 0x338c00980191516 0xf6468084e10aca 0xe62057c4c107a6 0x5ec6908a99068e) (w 0x2e60d987150e1e 0x2e415783550739 0x10c0678ce30366 0x2e643784c109f2)) (q (w 0x2e400d817d09c1 0x33c0c180b1015e 0x130427c80431a0a 0x84a04ec09d10de) (w 0xf4c1ec842b0e86 0x2e63ab8814815f 0x1c2204ec09d0306 0x2f627184e5087a))) (q (q (w 0x13820bdc43f0da9 0x130427c856b179a 0x116421b8bea82fb 0x13842e680ff1742) (w 0x10c0be856b09c6 0x274260886f09f2 0x60e2b5809c82fb 0x1c240da84370b9d)) (q (w 0x10c00d80cf1a02 0x138427c801b19c6 0x27405884c110de 0x2760c1817d0a8a) (w 0x138427c801b19c1 0xc520bec4c110de 0x10541db41838632 0xecc1ed8778835b)))) (q (q (q (w 0x13f409c8ba08413 0x13041d982090856 0x84e2d585a501d6 0x4e427e803d19d9) (w 0x16942158ba1044b 0x2e3a127c4c10b56 0x4e427e42678056 0x7b41ad83048503)) (q (w 0xac62d5842a851b 0x1c5a198c2e90e2e 0x13f42d5842b026e 0x15cc19883011a2e) (w 0x13042728b1d09c6 0xaa4153849a8663 0x1df41058415045e 0x1d1c46083db00c6))) (q (q (w 0x346c5e5420b927a 0xedc3b187610f36 0xe40208415045e 0x82c22f845b09fa) (w 0x7b434182e705ee 0x1d8c3bb4333844a 0x10420a85fd076e 0x13f422d84650072)) (q (w 0x1b2468b820b0d16 0x7b419983010696 0x15cc2b58331044a 0x13042728b1d09c6) (w 0x9f46558bf28417 0x8c434382e706ba 0x5c1818305045a 0x15cc105800103de))))) (q (q (q (q (w 0x130427184e5163a 0x1b4c21f824e8417 0xbec17c868309be 0x93e2b9824e8663) (w 0x130417d833109c2 0x193430243318416 0x2fa199c6a70bbe 0x1d427e82870346)) (q (w 0x347c19a83e70456 0xd2c1ae874b033e 0x1c6c38a80bb05fe 0x1104386873d0e16) (w 0xedc2138437087e 0x2e843b2876d0426 0x130419880eb01fe 0x24f203ac20b09be))) (q (q (w 0x1b5205dc0ff0426 0x1a2c35c8d1b0c56 0x1d8c3b085dd0f36 0x8bc2fe83b70ebe) (w 0x13f401c8041082a 0x2ec22f845b08ca 0xbf40f684df01fe 0x33a40bd84c1044a)) (q (w 0x137c03a822505fa 0x27410584c10662 0x2e8415840758162 0xa9415d8cf28177) (w 0x6941ce40bf8ae6 0x2fe05f819f872e 0x75c0d542258b56 0x23040b682a704fe)))) (q (q (q (w 0x8bc3b8868b0d72 0xf402283e3007e 0x1cbc395813909fa 0x15ac2608d1d0856) (w 0x8942d585730a82 0x93c0f682fd0176 0x1d427085410ae6 0x2c410580eb0662)) (q (w 0xfe2608a29013a 0x13f45f4840b19ed 0xedc38b80d300eb 0x5b61ed82808163) (w 0x1ce20d5c001127a 0x10541b183b70ec6 0x116c27e80390082 0x13f20ebc00108be))) (q (q (w 0xf6c03183630082 0x75c3b7893d0e72 0x16ac49081d78002 0x1d0403a420b8b4a) (w 0x75c49e80cf0e72 0x16ac00d820b123a 0xaec33840758b4a 0x6140c08398844b)) (q (w 0x93e13181f2830b 0xa06111859b0139 0x13f4020803906c5 0x1c943a2873708be) (w 0x1400081010e46 0x192c1548670800b 0xa0405c41018cd6 0xa1e111809d0b5a))))))) (q (q (q (q (q (q (w 0xa9e0ed81e70fd1 0x1d2158c1150fbd 0xd6427086d5087e 0xfc04e84c10aee) (w 0x3102198c2870446 0x342c40e43478272 0xf4411283b10f8e 0xecc21f834709fa)) (q (w 0xfc04e8075086e 0x6c1988281025e 0x1304111828709c2 0x2fc157819e80eb) (w 0x8ac2f98776817f 0x1b2454c81f30d16 0x1cd405f834906ae 0x13f422f8d1d0ede))) (q (q (w 0x13045f88c4101a2 0x1504143812f007e 0x3462b98223013a 0xabc15d85ab19fd) (w 0x344545819f854a 0x1d42a08573000a 0x4bc01f809d0982 0x1619882870446)) (q (w 0x1d840588d1709f9 0x10ac39c8741026e 0x16ac48e820b0ee6 0x16ac05f407583ae) (w 0x2c74272803f00ea 0x142718573013a 0xfe11182870982 0x7400b819f0461)))) (q (q (q (w 0x14271857309ca 0x1304111809d050e 0x281c36a4005807e 0x7ec01fc3430622) (w 0xec418b8075966e 0x39468684c109c2 0x261c3e3409d9122 0x179204ec09d0163)) (q (w 0x224205fc1f70c5e 0x143fa409d813a 0x4be2cd8cfc81a3 0x210c03a82131025) (w 0x166c42e81e7139a 0x39409784e10762 0x27406883230982 0xfc18a40759122))) (q (q (w 0x1d603a8814807f 0x1f1a01fc1fb007d 0x29545ce409d81ee 0x67e04f8034825f) (w 0x20140ebc3530da9 0x1c5c01e84fc83e7 0x84e34182fe8417 0x3a4099820b12c1)) (q (w 0x10ac3e3820b8982 0x1401f87f48503 0x13841d8889101ca 0x1d940d6403f8982) (w 0x116c27e8b09028e 0x6c03a828108be 0x22443e384c109c2 0xd0c0fd89de835b))))) (q (q (q (q (w 0x6b465c8ce90c46 0x13841d8889101ca 0x144658d0d0982 0x179a01fc03f05ea) (w 0x7ec1a183130d36 0xfc21f86d50fea 0xec444880e5000a 0xbfa01fc4c109c2)) (q (w 0x188c368868312e2 0x20140f98353035b 0x1d401f84e10762 0x14e45eb403f8982) (w 0xd141a7874a80eb 0x82e105842a83e7 0x1b42140c1dd1399 0x2f6427e42878426))) (q (q (w 0x1eba0adc12b02b6 0x82a198c5d7092e 0xfc2a0899f01ea 0x1bdc40a420b8b56) (w 0x1f1c40e820b068f 0x82e2cd803f0ae6 0x20721aac31d1399 0x262c5ff435b8b36)) (q (w 0x2cb41b48371128a 0x2fa440f83d1022a 0x205c260812b09fa 0x143fa8115139a) (w 0x224602436383ba 0x4540ee836302c2 0x143fa88cb0fbe 0xdce0fd8b6886c7)))) (q (q (q (w 0x82c01f857706c5 0x14e40b3436386b6 0x1740a74389812a 0xd8e1b188048817) (w 0xd6a213c133164d 0x7743ef4441868e 0x3742d984328937 0x504466849d01b2)) (q (w 0x25429c80750846 0x13f41e883db102e 0x39405d80370272 0x1c5a05dc4c109ea) (w 0xc14174801d0356 0x10ac05d84e50602 0x13042b983530b56 0x110424d85410ab6))) (q (q (w 0xfc1b1835b0416 0xfc2bb80050fea 0x2ec43e3403f904a 0x2f4a06ec03f0177) (w 0x224407285d1035e 0x171435684f509b6 0x1c220d5c86f0256 0x33c00d8437080e)) (q (w 0x10c44885cd09c2 0x15ac43784c109f2 0x27743e3420b807e 0x82c1a3881c86c7) (w 0x126e224841e8883 0x118a2a2c6b70a95 0x1b54368843f0d6e 0x33c0be80fb06b2)))))) (q (q (q (q (q (w 0x10c0a184e309c2 0x3ee43784c109f2 0x251435386570c05 0x7ec596881f1432) (w 0xe2440b87df07b2 0xac400287f507a2 0x15dc09580051196 0x21bc26084f9103a)) (q (w 0x82c220880501f6 0x2f207dc0dd007e 0x1394174801d0412 0x33a42608301060a) (w 0x82e105881c82fb 0xf4c1048d1d09c1 0xad469042b18982 0xad60de839d0732))) (q (q (w 0x1ecc0ee853911ed 0x1ec2231c7db0ff2 0x205a2a4c1dd03ca 0xad4231854900ea) (w 0x1c3c15880e50256 0x33a40be80eb01fe 0x142608a2906a6 0x21bc26084f90086)) (q (w 0x82c06e8441007e 0x19ba01fc82501f6 0x16b401f40dd8c76 0x158c689868a81f7) (w 0x82e09987ca82fb 0x82434585f118ad 0x1184021813705d6 0x139426084f90db2)))) (q (q (q (w 0x224443785730ac6 0xac601f84c10d6a 0x92205dc0fb0175 0xad60fd8b93116e) (w 0x20740ed899d0355 0x1444f80d103ce 0xad20d5c0fb0176 0x42408c800f00fa)) (q (w 0x21bc0958bd305d7 0x1ab427a84db0b8a 0xc5411d83ae8883 0x1dbc50b8aa488c7) (w 0x1ec42b184df07b2 0xdb450088991176 0x118414584630686 0x13e44fb805b011e))) (q (q (w 0x4ac665816102ca 0x21b4158886f06f2 0x110401f84c10d6a 0x1444f80fb0356) (w 0x8fa0d5c0d10176 0x6aa158c21500fa 0x2ec44f80d105d6 0x2ee4028815000a)) (q (w 0x1c5a068c3b51899 0x1b6a0d5c0e901ea 0x26fc01f42eb8c7e 0x110621c8416876b) (w 0x5f205dc3b50175 0x205a0bec4c10d6a 0x98c17f43b59716 0x1b6c622839688c7))))) (q (q (q (q (w 0x16ce53383968acb 0x5f610482e902f9 0xc14131801d03e1 0x3472104c3530d9e) (w 0x138407580ff0e1e 0xed440e45cf89ca 0x22a41ca87c7054e 0xf9c1048a0f0266)) (q (w 0x15ac0be87350ed2 0x4ac26f85631a3a 0xf4451486b51996 0x27dc23085cf0762) (w 0x5f626084f90086 0x33bc07580ff1245 0x5f444c84e31756 0x13e44fb80430516))) (q (q (w 0x130435a886d10de 0x3ec05d803f000a 0x7c2002c0050fea 0x104201fc30104c2) (w 0x45414040bb8872 0x17ac5af803481f7 0x1fa407887d082fb 0x9860da89768413)) (q (w 0xa2c140c26514c1 0xe562c78a26854f 0x1b1a1dac6510c09 0xec44b741d583aa) (w 0x17760ef83ae8b9f 0xc522f8c98d0bc9 0x2f1a325c115128a 0xc44c646bf8c6e)))) (q (q (q (w 0xc44018c5e70bca 0x1c62369c68d0d22 0x189463247098832 0x27e462d800e8e33) (w 0x19c422e866c8e3f 0x1c961e789288e43 0x1ca612c898b0769 0x16ca395c3ef0865)) (q (w 0x11ac20145b38702 0x2b6a396c421084a 0xf142f5472f8e32 0x26fc412473783fa) (w 0x1d0e00e88d88e83 0x8823a0c6ef0e81 0x271c4124757851e 0x1da637e88148eb7))) (q (q (w 0x23023b6cb5f032d 0x290a3bbc5730ac6 0x32a431547798686 0x74424b85d68efb) (w 0x1ece3878d2083a3 0x73c409c2bf0739 0x227e4df88149123 0x2f9a45dc6ed1049)) (q (w 0xd3c0f848d987c6 0x52a47bc3010606 0x11bc219492383a6 0x261e1c18af092e3) (w 0x207247bc68711ed 0x1a1c2fb498d8dfa 0x27760388956933b 0x52a45ac8b51009)))))))) (q (q (q (q (q (q (q (w 0xc6c40249df8376 0x281e14d865e93f3 0x284e1e282050bcd 0x1fe2513c0550c11) (w 0x18743fa47f9946a 0x195c3024a439042 0x1ff430e885e94f3 0x2f617480bc8ffb)) (q (w 0x29e2545c1bb12c5 0x29e635382591316 0x63a552c1c50fd1 0x17c0a7427984f2) (w 0x2e2e0398150963b 0x187c582863516e5 0x18c4ab4b058922 0x2e461c186de971f))) (q (q (w 0x32325cdc2ad03e5 0x7b417f4b9d8c72 0x15562aa81769763 0x386070855709b1) (w 0x27aa22ac4551895 0x147c63744d98a42 0x3ee18e80fa8aaf 0xad24f5c4c7181d)) (q (w 0xf6c05742b5862e 0x5660ac815a815f 0x1d620adca3d17d9 0x78c05043db807a) (w 0x1d661af8c468143 0x2486245806b1241 0x108a5e5c3290f8d 0x24842094bcd80fe)))) (q (q (q (w 0xc0a490c61f0822 0x74c3e14bd383de 0x20c0b14bd7839a 0x177c32a8ad897b3) (w 0x3f607e87de97cf 0x1d32443cccd110d 0x1ffa5f5c2b7055a 0x1fe23ffc60f0c2e)) (q (w 0x1fd23fcca3515f2 0x17bc27c4a358c42 0x203c307880c8bdf 0x20fc307883c901b) (w 0x20fe20685d4901f 0x238a57cc2e90605 0x13ca5f6c4910376 0x2fce1e689af005e))) (q (q (w 0x2e6e1cc8b9b0735 0x244219ac1ef0669 0x1aec2a54bff8bbe 0xc022a5c5a3098e) (w 0x96c1ce4c0585ce 0x2052607c34f060a 0x23a42794bbb9776 0x30960a484169843)) (q (w 0x2c7261cc4370825 0x4d45654b1d826a 0x1be0e7806e9597 0x16fa0e7c1710865) (w 0x30a2dfc42d085e 0x13ea620c02d004e 0x40a622c5a3098e 0x3302391c70b0e46))))) (q (q (q (q (w 0x122c338866f0c52 0x1eb2314c7731a36 0x1f7a09cc70f0272 0x11144b847a98f52) (w 0x311e34284f892e3 0x312e18b81f50619 0xe3a626c68910cd 0x21fa632c25304aa)) (q (w 0x127c211487f823a 0x86c1fd860c98df 0x2e9c407421b8cb2 0xe04152839a8c1b) (w 0x203e0da87e08cb3 0x2e9e3e181cb0f5d 0x219a646c1b50fbd 0x314a654c9e30d02))) (q (q (w 0x13aa629c87f0a6a 0x1072655c3c10a6a 0x474278472b8e56 0x1e460d9879089e3) (w 0x4de3d681370271 0x3b209cc0671611 0x19c46d40ed80ce 0x1b6414586468f5b)) (q (w 0x13ec0218c568c8f 0x12444104c5789f2 0x25ce1d889729983 0x1c450f86710462) (w 0x1c2c3af4a1f857a 0x12ac25084328ebf 0x33860dd87c68943 0x205a671c18d0839)))) (q (q (q (w 0xe1c36f4cf38c42 0xf0429a842499eb 0xf0429a8b8499ef 0x104400b83b8970b) (w 0x1d846214cf9882a 0x640f84c4399f2 0x33fe073871699f7 0xf0420f4d0181e6)) (q (w 0x341604082b4883f 0x342e410861b102d 0x34363e9860f0fa9 0x343e3f5860f0fd9) (w 0x344e418860f105d 0x32a2403c3d9100d 0x345e4128d158b5a 0x1d92661ccc31041))) (q (q (w 0x45c2764b099612 0x1094026841a9a33 0x22fe45f87d89a37 0x104a1a8c351176d) (w 0xf8c27f4bb78036 0x13245f24d1f826a 0xf645c48c9097cb 0x32d60f08cb49923)) (q (w 0x348e09a83e313b5 0x349609981b1029d 0x1c8a693c381072d 0x6c45c54d29819e) (w 0x34960398d249a57 0x34b62db85210a19 0x34be26685190a19 0x52a515c64f1455)))))) (q (q (q (q (q (w 0x34c607b81a50352 0x3a699c8e909d5 0x3dc0a54d359582 0x34e63118ada9a6f) (w 0x1dcc68e85670e45 0xaec3c847238e1e 0x1f7c40e86f91042 0x347648283290fea)) (q (w 0x209437682991041 0x30aa14cc353138a 0xca414c49c58c3e 0x18aa14ccd1d120a) (w 0x116c6234905887e 0x24dc3014ad195a2 0x1a3449449378c0a 0x53c55b8414988f))) (q (q (w 0x4b40988716956f 0x1b40e14d3b8856 0x6e40db87b69a7b 0x14841f5850c9a7f) (w 0xe1c1754d418b6a 0x351623584329a87 0x4fa696c6a91a59 0x18446344d478012)) (q (w 0x19541fb8b9898d3 0x53c009814a9733 0x344402c83329a93 0x2ec61ae8bb08667) (w 0x10aa5fdc20517f5 0x5c51e4d118abe 0x54427384e30072 0xab45364a3d8296)))) (q (q (q (w 0x48c58942ab8556 0x1a4434e850c9627 0x3536002882a9a97 0x32a250fc495143d) (w 0x1adc38c4d4f8b32 0x15c41a686d11aa3 0x1ae635c8d50869b 0x219a6a8c353072d)) (q (w 0x24aa6a9c4c70b46 0x34e42f54d55804e 0xc1418081eb0d06 0xd4c17f4d5786a6) (w 0x294e2de8a529ab3 0x30ca05dc43d0175 0x7044b14d5b8886 0x2d762c38b5c9abb))) (q (q (w 0x138a66ac0eb19a9 0x35860758d5f898a 0x358e2e681a50bad 0x17326b2c94b09c5) (w 0x285453f4d678b3e 0x21ca0a4c0e50292 0x145a439c3b30c4a 0xf942fb4a15827e)) (q (w 0x1b2418043e58bf2 0x161427946c98d06 0x35ae2db89ba9ad3 0x279430286ef13d9) (w 0x252c4f04d6d8d46 0x161458949e18aee 0x21ce2b988729627 0x35be07480f50e29))))) (q (q (q (q (w 0x19826b8c51909dd 0x35ce30486030536 0x318a6bac51d09dd 0x14642754d7780e6) (w 0x35ee2d08a8a9af3 0x27ba6bec53309d5 0x30bc2f489ef84e2 0x131c65c84f89aff)) (q (w 0x36062c885cc9973 0x166c2e64d838922 0x35a62988d689b0b 0x13f26c3c5b1169d) (w 0x187c4314d898d02 0x362e26084e090c7 0x27da481c9031251 0x1b3a66fccdf0c7a))) (q (q (w 0x36363a6871906c2 0x3a6c7c11b09dd 0x14445a7813b1202 0x1e400749018a3e) (w 0x364e073870c9b23 0x365615c81bd0739 0x324603480611921 0x12246cbc56f0bad)) (q (w 0x366e1fb8a2a9b33 0x3026cec3c11669 0x77c6cfc0cb08e2 0x36766ce88f29b43) (w 0x35424e2c2bb1389 0x166c4ff4da38576 0x369e2cb84fe9b4b 0x1334019802f1ae9)))) (q (q (q (w 0x153423988e88067 0x1aac26683bf0a26 0x180c23c850c9aeb 0x1cc55b44798d56) (w 0x289e5138abe9b53 0x27a635583f713d1 0x13346d5c57d09d9 0x99412f839c9b5b)) (q (w 0x35406c818e9b5f 0x3bc1af83049b63 0x36d62a881769b67 0x13445614db7832e) (w 0x4d420582c29587 0x1d2c12887150ea2 0x4d61ce839904fe 0x1262205c6211911))) (q (q (w 0x12662eb85d108b6 0x1b1a6dcc52d0bb5 0xce40cb46c78ae2 0x72c36341918322) (w 0xce621b83b88397 0x7261ac81c90739 0x355a363c5b116f9 0x36f64698dbb8762)) (q (w 0x902478c52b11e1 0x1fca6dfc31705ba 0xf0c6c747f387e2 0x363e2c084ec8787) (w 0x36e26b4c1171ad1 0x129c4954db98b0a 0x1cde1e28737084a 0x17fe2ef88610bfd))))))) (q (q (q (q (q (q (w 0x5ac27680271355 0x7742c28d6915e6 0x24ae0de8b4690c3 0x1adc36685470c55) (w 0x122424884810ee6 0x15ac2eb87990ad6 0x175a2a3c1d314b6 0x16323ccc56b0c16)) (q (w 0x17424d5c42d0862 0x111c2194b478b32 0x370e06a8bbe9b83 0x156c2b8880b09d9) (w 0xf1c5a64dc589b6 0x10bc2c380a6969b 0x371e0898162814f 0x1dda6e4c29f016d))) (q (q (w 0x11dc4d04dcb8c7a 0x373e00481269b9b 0x363438c857b0d99 0x1d543c28387070a) (w 0x16bc2d386b50856 0x179c2268d548eab 0x19c23c2c1fd0bca 0x175a159c61f0566)) (q (w 0x6a44fb4d55837e 0x154c34f4dd1945e 0x35606a80d70a22 0x153c6ba80db0d3d) (w 0x133406a84ed09de 0x366a06ac5df0d56 0x18b457f40d78d56 0x153e00580d481b7)))) (q (q (q (w 0x10022a9c5a112c5 0x37226bacad716e2 0x184387447b88f6 0x14326e4c0691b37) (w 0x175a6e9c4cd0a3e 0x7342eb4dd5836a 0x37660e085d69baf 0x14326edc3a5031d)) (q (w 0x3776352851d099a 0x111c218846b0b16 0x2b9657286d48b17 0x29226efc76119f1) (w 0x18dc4f94de18366 0x2e462d08b9093e7 0x1a7a6f1c5a1132d 0xa6c30440df81be))) (q (q (w 0x198435583f10bbe 0x191c36e429b8cba 0x1b6423084108c8f 0x27da230c59d0902) (w 0x226419786cd054e 0x2cca153c6b510da 0xfbc20f459d87fa 0x46c516441f8102)) (q (w 0x28b62c785d48cbb 0x16544604b338a22 0x235608b88d49bcb 0x22326f3c6ab0a21) (w 0x245459e4de98242 0x160c219491596a6 0xa9e0e382a6967b 0xa9a5a2c5a11689))))) (q (q (q (q (w 0x373a153c5d103a6 0x16d42194b53801a 0x366c3b94dcf8b62 0x37ae12e839a9b37) (w 0xce620a83390825 0x31ea6f6cdc9029d 0x2a1c63f839d06fe 0x24545564c7b83a6)) (q (w 0x2456266851d1642 0x2b5263fc1e10bb5 0xa7405b4def8902 0x140428286ea853b) (w 0x2c08980a68a03 0x113c1e740a783ba 0x3cc6c94505805a 0x2b4622c8ad09b27))) (q (q (w 0x248626384c91241 0x256e4ad86831761 0x37c63e780ef0fcd 0x13fc27c8685025d) (w 0xffc2398ab0825f 0x4b409887b288e7 0xe740a782af0f67 0x30ea558c1b90732)) (q (w 0xdec3894c3b825a 0x26bc0074df386fe 0x188420949ad935a 0xf2c2f44df580e6) (w 0x6f43de4df7840a 0x26e62cd89b89bf3 0x21026fdc8e90bc5 0x1fe63fc880110c6)))) (q (q (q (w 0x13bc275858116a5 0x2d545b44801899e 0x21062ef88e91bf6 0xfd41de849b15fd) (w 0x126e2ef86a31416 0x151626185630a89 0x199c23285411235 0xe5c36e86db0506)) (q (w 0x226435a8adb0886 0xae40e4486386a6 0x2d5625484248393 0x1b5413f843b1181) (w 0x2c6c53a839d0732 0xa0619782809bfb 0x25120e1c0ef0385 0x2cb43c98605042e))) (q (q (w 0x177c0fd80310da6 0x110c451432f863a 0x1ad444c86cf0aca 0x119435a86d10a82) (w 0x29e22b2ca2f10da 0xc52349c6930d86 0x1aa46b546d39312 0x17542af8c188f27)) (q (w 0x1baa451cc170ba2 0x2626359867f1692 0xd5c1cb825f0d9d 0x250421d8bc2965b) (w 0xa2c4fb4b498176 0x1ffc3fe4bc390da 0x1ffe35288f08ffb 0x2822ffc5ed0bfd)))))) (q (q (q (q (q (w 0xdac62540a184aa 0x2fee0928bfa91e3 0x1fca60cc4d31b0d 0x13346b847f38a42) (w 0x35ae28c8dac9897 0x11e246ac53111a9 0x1864403447987ee 0x35c609e800e900f)) (q (w 0x35b2236c46d0b15 0xf4c6d3458b8bbe 0x1cde04687369adb 0x307a648c0731921) (w 0x1cc55842ab8556 0x18a630f86289563 0x2da45cc10f1171 0x30e06580c30526))) (q (q (w 0xa4e04a85390845 0x307e40b8615103d 0x3c02b8cc50841 0x316c0b5873701ca) (w 0x14e404a832302d2 0x290c002473783ce 0x1439b8a42998b 0x290e04a82b48e6f)) (q (w 0x21aa682cd05001d 0x22dc12c8241042e 0xbbc0fd8b9311e2 0x23c618b80051a0a) (w 0xad6478808d0569 0x10f40a683db172d 0xf6e46984c109c6 0x21bc001845f1279)))) (q (q (q (w 0xe0998b9707b6 0x158c272843d080a 0x1cdc3e384c109c6 0x331415a87370162) (w 0x137c0d681d6856b 0x65a0d6c3530762 0x75e133819104e2 0x9c65af8c2f0321)) (q (w 0x121edc8790321 0x7dc57e473790d6 0x12cc13883db0e6e 0xf4427082930ab6) (w 0x4ac0ac8b970762 0xad426089cd00ea 0x2032149ccc501f6 0x10841fa8d131b7a))) (q (q (w 0x44c469800f0762 0x3ec14980e5020e 0x25429c82b5000a 0x3941aa40fb998a) (w 0x343c51489cb101a 0x3ec66284c1000a 0x1d41d881588527 0x15dc07284e1139a)) (q (w 0x1d666284c11396 0x181c5098b77001d 0x2543ee831d03f6 0x331403a81598bbe) (w 0x1f7a03ac29301f6 0x3ec03a82938eb2 0x4ac465838880eb 0xec421083d109fa))))) (q (q (q (q (w 0x272c2bb80e509c2 0x14e411184c10eb2 0x204a07dccc5012a 0x1fb40ac854906a6) (w 0x7740d787e11a1e 0xad4002807501f6 0xc3e44075998a 0x138c6de843d0ac6)) (q (w 0x101404e84c111a6 0x56a001c2b500ea 0x3d4074857319ba 0x117c26088d309c2) (w 0x201207dcb9710de 0x205407d83b106e6 0xad40018cc5080a 0x1f1a001c1330e6e))) (q (q (w 0x36fa001c00300ea 0x2bdc0fd8b931316 0xef406d40758bbe 0x3ee2d68c5681b7) (w 0x33a46418acf1545 0x56626084290ac6 0x227a15ac6f31049 0x1bcc41280030dfe)) (q (w 0x17bc4fb40038006 0xd561ab8ad2863b 0xc00286f31a15 0xf6e68580048713) (w 0x17c21facc590d15 0x10a62ef837303f6 0x18aa2a4ca35102d 0x1c8c3ce89411756)))) (q (q (q (w 0x1ad407f80eb1742 0xfd406980d081d7 0x138c2048563172e 0x1466584c111a6) (w 0x10ac2d186468813 0x13040b645ef8f4e 0x339c66580fa82db 0x3ee42181590d6a)) (q (w 0xf6c33184c102da 0x5b62f680030712 0xf6c33184c101f5 0x17c600185ed0712) (w 0x130467386b50811 0x10240d585ee8813 0x332c2608ce70bda 0x5b41ed86630d6a))) (q (q (w 0xe2441285f10006 0x9c33a82488bdf 0x7ec214832f0bca 0x2092197c5df06e6) (w 0x232c19745f18712 0x3ac2a487c7100a 0x17b433184db0812 0x130467380050c42)) (q (w 0x2012197c6b51996 0x1024075854900ea 0x339c00285ed0cc6 0xcbc35a8ccb0982) (w 0xf6c2f7816d0be2 0x198c26080fb0006 0x17b4001838907b6 0xe0018005183e)))))))))) (q (q (q (q (q (q (w 0x1c646c6857b1281 0x1d143c1842b0d6a 0x13641de843280eb 0x288a075c7f301ae) (w 0x150436840fb84a6 0x12242b4416d8d6e 0x20a4001882a865f 0x11744bf43899066)) (q (w 0x17344f8828b0cca 0x2272204c86d13ee 0x4640c1454986be 0x24a41fd8a2a8ad3) (w 0x1144267800f0866 0x177c27984ef1586 0x1aa42db8b4e87f7 0x17c60878b648bdf))) (q (q (w 0x181e25185b50bb5 0x226222fc45f19c9 0x27da0bfc17f0302 0x17f20c0c45d08b6) (w 0x371a142c2850516 0x1a642f2445d8116 0x1c8e15d891e8ceb 0x312a39bc75f0671)) (q (w 0x2d7455c475f879a 0x133c2be893a8f07 0x10b400487248fbb 0x1fce2ef8d73157e) (w 0x2ca2406c6a10e09 0x24aa409c4cf0afa 0x945de48338706 0x1dba437c11d0cba)))) (q (q (q (w 0x12446ea489d8b3e 0x130c26280d0913f 0x2e0a469c4e709c6 0x3a478c13d0a52) (w 0x224a495c8f117ea 0x224e292813b09aa 0x262e2b185730ef5 0x10ac2718b1d0355)) (q (w 0x16442cb84c103a6 0x52c09c8150939b 0x288e5228d968273 0x32ec2cb85910856) (w 0x28a62cc8bc28b23 0x19ba515c4971aa9 0x1c7a1cac5cd072a 0x105238fc52911e2))) (q (q (w 0x1e843a38dc91872 0x23fa324c6490f3e 0x74c52f479f83c6 0x18ec10685f88f43) (w 0xf261e484f291ff 0x32ba4bbc1c112ed 0x114c0c746598cb2 0xfcc0488c7288a7)) (q (w 0x944884a358a1e 0x175a551c699166a 0x362a567c1cd0ae2 0x11cc55f4ad38ad6) (w 0x37e07080de88e7 0x1baa070c4810ba9 0x320a32fc65f12a6 0x2d763ce842b0c56))))) (q (q (q (q (w 0x1b425b2c5991335 0xa0635a89410502 0xb625bbc6211501 0xaa43bb42d98146) (w 0x2c8e2b88b229707 0x1baa318c6311bf5 0x6aa300c5170c02 0x37240a8814f0262)) (q (w 0x2e5e528842b0ee6 0x9f41418ccd0d99 0x23041bf839b0c56 0x1dbc3cd8a871636) (w 0x28d62948a349743 0x15741978def172d 0x2e5e0898bd8865f 0x175a5eccad10855))) (q (q (w 0xa0c2fe4c2f9bfa 0xde44c44c3984fa 0x315e09984fe9313 0x1b3246ccd4911b1) (w 0x31662b785cd0876 0x21ec0998be511b1 0xcba46cc59b0376 0x171c621432f8376)) (q (w 0x310e29688f28b8f 0x169c0d285af1961 0x32be31382b298e7 0x882014c029001d) (w 0x2fc39442218096 0x2c7a05fc5df0d8a 0x97433646c58d4e 0x14843c147298d9e)))) (q (q (q (w 0x327623b8c9c8f07 0x32ee17781091681 0x305c2ea825d199d 0x2e4453488d714b2) (w 0xe0c0e0839b1346 0x10842248d4491af 0x20244024a698bc6 0x2e465c988049013)) (q (w 0x2d124c1c43d1305 0x177c57b4b938ab6 0x28442748314998b 0x594047832c89d3) (w 0x74c1ce4ccb82c6 0x23041758984999f 0x337643686db08ca 0x339646082ad1309))) (q (q (w 0x1672673c5830791 0x1bec4104d05827a 0x17fe32685fe9a1f 0x22ba6a2c5770fbd) (w 0x5c636085bb02e2 0x2b32531c34b14c5 0xfc46714acd887e 0x58a671c5291156)) (q (w 0x2df222ec45d031a 0x24aa5bec6a90b76 0x2bcc007426d84da 0x35561f7841a9257) (w 0x26626b9c58f0ba1 0x15c44734d87964a 0x3042473c54906be 0x305c22c803d11b2)))))) (q (q (q (q (w 0x166c58b887b0baa 0x11660dd8d49029e 0x266c3cc859f1479 0x23660dd80f70ad6) (w 0x31aa58bc7fd0009 0xd7c6474c1185d2 0x1f64631884c98d7 0x2144001884698c7)) (q (w 0x10240cd8544908f 0x21b467785d118b2 0x250413286b50b42 0x36dc0c7419b8ad6) (w 0xc121b7c36f0813 0xd746478cef84c6 0xe141c388c09b17 0x7fe0ff85689b1b))) (q (q (w 0x15a643687791131 0x1de62b585710fc9 0x324a6cbc023001d 0x18d45e24c938ade) (w 0x22ec40e86b50132 0xc125e2c5df0df2 0x1bc43304da786a6 0x124c6014dad8df6)) (q (w 0x1b9433086f9103a 0x32c1df87b50b1e 0xcac0ae815f02aa 0xf3c21684451b5a) (w 0x9a413a89370bc6 0xbc133820704a6 0x1a8c4db88170062 0x2b6a0aec8190bbe)))) (q (q (q (w 0x179431188250d6a 0xc7c40285df03ee 0x57e4fe8325102a 0xc1c276855b0da9) (w 0x31e440c84cf163e 0x2b64370881d0866 0xd4c0af86ef17ce 0x2da42f28623089a)) (q (w 0x177c351825503ee 0x205418f88051796 0x18ca0afc9fd064a 0x177c5b485e5078e) (w 0x14c0c387b484cf 0x24541ff889116a6 0x1124228842509e6 0xd4c41085e10c66))) (q (q (w 0x61e4028c791032 0xcfc4a6855b0ab1 0x37ec1e084cf102e 0x8e44f281870bc6) (w 0x20641338233047a 0x1b9440e81d318f2 0x2f9c3498a7915b2 0xca42ef86a30dde)) (w 0x205418f88051796 0x20840af89fd064a 0x30f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123703179010133),(2,66527433515093),(3,220453289377796),(16,515044718053547161499015979150),(20,81923415318662),(24,1017930077441392789),(25,1121514519010779269),(31,88253540411941717050294276),(40,13825794191),(55,328798508603850769),(58,2576145823130181102813050780991534),(67,7969916788280344584325),(76,1121527164602957921),(78,83568588398613),(80,7121222419309793493125),(83,1013422626637553797),(86,66800826099900788803485832),(87,27204041017111690512547879),(88,98966247743509),(92,8456503360),(93,468425493705203782),(94,210474592314386612064247398404),(95,9261373543017183142057),(97,62871743399174749788635270),(104,27203967239142594794635270),(106,69823546729544850930294916),(107,132506655056079),(109,132506654974153),(110,4169432591649823129647),(111,75566940541929766276989083),(112,436900846203641888),(113,968373436022988947),(117,1085494518890553545),(118,184665178854596613),(125,105565801275548),(126,85767611654165),(128,7423673909982550660257605707481129),(130,25389360799404313821626372),(134,99516339626118),(148,954862087519248519),(151,88859885128365020432351272),(154,152460957053539787164830354272960368492548),(155,1787980734951661572),(156,15089828488004130512916),(164,4462662491399397384361041625030677),(172,504453191883726920),(173,25692551701199523959324676),(174,5050891984897343095256377416024213),(175,1121523315305193641),(182,6376087612),(184,631415919036265033522105000068),(189,50582702825532),(190,8855319951077436096645),(191,69821203193877),(192,8523489359),(193,7121289988698641997972),(194,418870503634346005),(195,9408961005855985828009),(198,905307647540011140),(200,544751652366511396798814388364),(201,8117436686676624883865),(205,69825498619965),(207,59243416400319521383055493),(213,1842018978516606982),(214,382843905840160789),(225,238706724847099912),(228,35736879603729),(229,53331213131793),(231,75566055071188231870718099),(232,508960090381033489),(234,436899746289295377),(235,544751652366493385149285376148),(249,1819489987679658030),(255,7121289988699245977733),(260,8264843990133075779605),(261,900803494196871191),(263,3837386660635610390535),(264,2140029502325107515398),(265,67623992074276),(269,9076838540037728886919),(271,131404995559591),(272,126455515504777),(274,4169450606598088564777),(276,4169432588350818664516),(295,1315111018065862660),(296,216057927548972),(299,105565801316527),(304,69825498677277),(307,1080990918457524388),(310,65289927264466362860568729),(312,594282855829226881257624019092),(316,71635791567149200395419796),(320,38386789261939053112442908),(322,468430990793498671),(323,50581561843748),(326,238715522013962260),(328,7047444454062500708488),(329,10469679157),(331,15905554492),(332,1121498022511059009),(333,9372026984761090752713),(334,113262516625542),(339,4685909895569301995545),(341,2271852729299684337516471925555249),(344,55617081744409742328144007),(345,4169450593403479105577),(346,16175079550),(358,132504104681649),(362,106115355779217),(363,1130504673687797908),(364,72845455256526777952116878),(373,572024230469156911),(376,9224480046622017282195),(398,4685945929314257789010),(407,53332018798617),(408,45944494316609227370790936),(409,140203907670151),(410,727940178934488086356751859717),(412,97926828689894800309157892),(414,136903627808952),(419,17114603584),(422,34156176231213391703031837),(424,35738289086493),(426,35737148006417),(429,15033163863),(433,85772108210197),(435,106115557081245),(439,477901076598062978133166014604),(441,127006747828393),(443,103915929854108),(446,1819524072808636460),(452,9150598488138068787264),(453,140200686117036),(458,42374213577169033840686215347518963760),(468,7969880755084138324101),(474,9076883578784056729766),(479,8523395679932774531204),(481,7969952822025367265413),(484,8117540287063461625989),(493,1080973869852581973),(498,807170154911494033511581073480),(502,1148544913740783817),(506,36876001039406278252265522),(509,4990059615900368230100488284176516),(516,56826376431345253139759244),(517,4464440855001540362265),(527,7859249837935705792647),(531,47832312815641),(532,8523350635138126258308),(533,224306412503116),(544,3837341644433029365768),(553,66800715545543184231907476),(554,130302598054029),(556,3579060203051330748434),(558,534850851397385166723711402130),(559,8523472967),(560,38387896246746154290192452),(561,490925348289396781),(563,38387453479846891496267846),(564,572019280922140745),(566,9187487476534352683215),(569,42374213577181429499796878545355341958),(572,8523413694331284504783),(573,16040190086),(579,240187571441019951737509085201),(582,508960090381459488),(583,53331481591825),(588,831929559901807477600748306448),(589,1121523314567225479),(592,119860794826897),(605,1080987069898621072),(606,130857387475110),(613,14757823148216879308818),(619,968358042658717828),(620,1040455223679312073),(628,8006846298077017841828),(632,8117526774614708363417),(635,15101075582),(640,77078245444445487419154622),(642,116561655931021),(647,999917878962077846),(650,1013428127551529110),(674,51683154108442),(675,3579051196404516331545),(676,29140413816857),(677,572007736318550042),(679,8523382169133892935827),(681,572019281593180192),(682,122608030015634),(683,7933059319581075726472),(686,53332421550112),(688,572010485097168925),(690,4685977453959947206716),(692,58337459990946486665592924),(694,436896998315434013),(698,468396903785209861),(709,9187559539626619551910),(712,1837530776884404256),(718,8523368657784918950023),(729,572024227247915055),(732,140202833862860),(735,123160269340877),(736,1144037465621504206),(739,2109610787862814789968349610188870),(743,108308070047804),(750,58337681405931764137042065),(759,9408852906269715611783),(760,990910679572783251),(767,1148554810352263294),(768,42374213577181429352227435052864430230),(771,68010194893611054184792209),(773,5704917069),(774,1080990367828877417),(788,980486898678163469707078221865),(792,8338910223147298562221),(803,110621398517234025747955790),(804,171520924371698959144977193805692927156242),(805,6789217066326187810969),(812,314462462050491363246976794649),(814,7969952822022145908869),(815,5172623587974540044265836049186988),(826,15839420580),(827,414377898519330841),(860,554004883889045550),(863,572019281996030039),(866,1148555359436816562),(867,9076811514592278274198),(868,67626206666772),(873,846777897163325574),(881,1148549311787319474),(900,75263971176723616122708137),(901,213856219611140),(902,216055242866692),(903,218254266122244),(904,217707194990636),(905,213858904293420),(906,222652312633348),(907,224851335888900),(908,4169455102501000265774),(910,292763115857453076),(911,64987179224154252283945096),(912,508966138500735024),(913,572019279445434393),(914,8855455085458294898820),(915,3350805),(916,4501514521223411597357),(917,539807146797449369332682391687),(918,69521204585161854402232454),(919,302091525060802150126246600750),(921,3219749),(922,3252517),(923,257516918307110901023338708996),(925,3350821),(927,3252519),(928,136904297865281),(929,3136216737647807332357),(930,213861052039244),(931,216060075294796),(932,59379802611732),(933,222105241501740),(934,224854020571180),(937,2271751207637107473949635981131780),(938,38387564169322931323240511),(939,126455716831366),(940,5704687645),(941,139644486819893),(942,1017921278931861564),(943,1013428127953748101),(944,3252549),(945,3318085),(948,16711950400),(949,3318087),(950,72544293924463971663061140),(951,222657145061452),(952,26643054691),(953,217709342736460),(954,27381252195),(955,3431477246563149266988),(956,116558702321757),(957,33853465129440271045066768),(958,4132561606655657492524),(959,3318097),(960,3318109),(961,557140121105158536195325821085),(962,1080988167732273285),(963,18135842856281024290144260),(965,18135842856281025699545094),(966,1085491219550249096),(967,1085491218744549509),(968,35737685065757),(969,1148541614467752086),(971,828761848581095571),(972,53332018831392),(975,65289410719603500095029393),(976,436895898468360217),(977,959350843269857414),(980,85770430324789),(981,14647106647829904506884),(982,238713322386694149),(985,2398360480549699772420),(992,9371594577066536345673),(994,833265441161150488),(1003,977347095474798616),(1006,123709756711113),(1017,628947897750357082799162835112),(1019,16711688318),(1020,1117024662406365289),(1022,1080990365681393769),(1023,136903627546777),(1024,66196658576715274691739783),(1025,414377899324776473),(1027,3800421132488487018521),(1028,106115557081140),(1029,689132662241525788),(1030,1121532113009246400),(1031,864776896872185889),(1032,9150274193224595308596),(1033,1013430326977274009),(1049,69823350775825),(1055,3579091728801565245449),(1056,571994192466255513928947007620),(1059,8486515701484524347494),(1072,68010047306130619840536724),(1073,572013232131653685),(1075,463922444504809545),(1076,463924093772251215),(1077,131956831363177),(1078,8523595838),(1079,65289853400927223210385541),(1080,6383316631413488566420),(1081,62128111853641),(1082,69824827367446),(1083,110511187443849),(1084,108313439240333),(1085,53332152991769),(1086,382838957635182617),(1087,7859182273494592667801),(1088,869294245831483545),(1089,9408879927867479834831),(1090,130857387319462),(1091,38387564232378275183706150),(1092,66498963579883003948712076),(1093,51682885394454),(1094,959353042293014660),(1095,8117540287063797244038),(1096,508942496047505425),(1097,1148541614467260563),(1098,99516071190662),(1099,9408812373322977427551),(1100,8523579452),(1101,7969952822025367494789),(1102,1824011181775077452),(1103,508960090381426717),(1104,8117540287063797440665),(1105,29319919442335276604948512),(1106,106115288473640),(1107,101715093749800),(1108,101709120864280),(1109,1040449724912705683),(1110,572017632124526614),(1111,968384434159108228),(1112,1013428127148482695),(1113,121510330744989),(1114,1112492474402766900),(1115,106115355779241),(1116,66498890031623881197068435),(1117,16712081534),(1118,84122639433780),(1119,9371617095063800545304),(1120,3320765255823988736044),(1121,846777897163399315),(1122,959370087072440467),(1123,117110136283270),(1124,990910679707459732),(1125,101715093651496),(1126,972890232944377992),(1127,7969952819276588228755),(1128,8892199939422498881672),(1129,3394583758416736583686),(1130,8301994186211859808392),(1131,69825498693697),(1132,53332018634777),(1133,238708374114467845),(1134,118207768879236),(1135,7969862734086948462728),(1136,69825498578969),(1137,53332153073696),(1138,67076719288349),(1139,53329870954521),(1140,119861063303365),(1141,50581561843732),(1142,990910679572783237),(1143,7969952819276588228756),(1144,7933005276386017091719),(1145,972894631594893460),(1146,117108257235078),(1147,88255237579957639766507524),(1148,88515048603696),(1149,972891882211803145),(1150,972888033584619529),(1151,4169432591651031081001),(1152,9076798001594171539609),(1153,131956563648708),(1154,1639371844329447468),(1155,136901613223960),(1156,86321931657350),(1157,1121512863904202816),(1158,65288783381671362859958405),(1159,131957301747884),(1160,124259109773476),(1161,9076816018191838306482),(1162,1121518367771648213),(1163,436884901539848217),(1164,53332622876737),(1165,33854018585810625662386222),(1166,222657480679500),(1167,69823350833177),(1168,2292127711867563191954186176897030),(1169,436884899660742676),(1170,95668719894569),(1171,3320792278522472734724),(1172,131956563607748),(1173,65288783381669163501240452),(1174,12684574828),(1175,572010484829143110),(1176,869295895300423853),(1177,968391031027835033),(1178,81919790981188),(1179,9076870067985174610088),(1180,53330676531248),(1181,1013430876733325513),(1182,3320765255824928448516),(1183,828761849185075333),(1184,8523710556),(1185,54431530385428),(1186,103915996954781),(1187,117654254428180),(1188,382851601616109593),(1189,6174695484),(1190,508960090381426720),(1191,436884902144024601),(1192,1121531561642238004),(1193,140204578291884),(1194,35737685065760),(1195,4169401049959085973512),(1196,4169401049959085973529),(1197,508942495577907241),(1198,436896997510029337),(1199,4169292949822187552793),(1200,47833118089224),(1201,508960090515644448),(1202,83015275585544),(1203,62128917299217),(1204,15905800284),(1205,124255820791900),(1206,67626139820052),(1207,50583239688252),(1208,131406270963909),(1209,7315431461),(1210,124255820546133),(1211,69825498677313),(1212,12684574812),(1213,382843355278901268),(1214,1062973768954380456),(1215,33854018585804027250196524),(1216,136901614182452),(1217,8187912261),(1218,4132561614353581309996),(1219,572019281996005441),(1220,631423777164358608555522703423),(1221,33853465142953269151776784),(1222,16711688288),(1223,382835108740366361),(1224,436899746758729745),(1225,900799097895395409),(1226,69825297104947),(1227,436900846605959197),(1228,972895731307806868),(1229,53332622876704),(1230,495453140528185395),(1231,47833118089236),(1232,7674552683927042113669),(1233,69823350931488),(1234,1080917243191697440),(1235,139652338819167),(1236,1121531561441304760),(1237,123160135065756),(1238,1017930625921990790),(1239,124259109470341),(1240,108312969494662),(1241,35737349365785),(1242,1121513417351659673),(1243,1121523315238314152),(1244,6510272541),(1245,9076811516241478590614),(1246,1121531560635859097),(1247,8523538497),(1248,67077793030189),(1249,53330676531260),(1250,4169459609948582846505),(1251,69825498456117),(1252,53332488675393),(1253,47834460299284),(1254,1967628967970180220828164819329049),(1255,79172421034033),(1256,47834460495901),(1257,17114800192),(1258,572013783363952665),(1259,572013783363952662),(1260,495453140528291910),(1261,4058752127208035762198),(1262,4169401049959085973521),(1263,53327991848980),(1264,46733270949908),(1265,572024230469492830),(1266,136904701427878),(1267,66497856833787026402869393),(1268,8523409190731657134287),(1269,6107619353),(1270,1144046262788087982),(1271,8117346605888185802900),(1272,38387490413869084560539692),(1273,4685981958661636407358),(1274,67075914039325),(1275,8523726942),(1276,136902151184436),(1277,9076870067985173766183),(1278,136904701575352),(1279,463922444504735766),(1280,69824693108765),(1281,846777897163235461),(1282,1035937873579024425),(1283,1080995317645164711),(1284,8523538494),(1285,1108012517093875847),(1286,7969952822025031950489),(1287,69826572509278),(1288,1022420481855627428),(1289,124258304303237),(1290,609133602644441523648273203334),(1291,4169432575156343152648),(1292,1022418282630906004),(1293,17046183999),(1294,9408852906269715513494),(1295,508963937396793361),(1296,4058752127208035786790),(1297,15053052124237241360416),(1298,8523368653936024158343),(1299,9076838540037124849815),(1300,69825498636335),(1301,62128917282833),(1302,122602056712224),(1303,8523726910),(1304,10469515325),(1305,34156176199688195116933124),(1306,67103315993873461336522897),(1307,963869838073323654),(1308,66498890031610683836121220),(1309,4462657519994195737160312458649670),(1310,27808430148951556166459412),(1311,9076766473646993752159),(1312,31131979875570177766735876),(1313,905329640121639065),(1314,1837530776884428881),(1315,53332488708128),(1316,508942496047636512),(1317,106113676836880),(1318,50583642480660),(1319,9408812373322977894601),(1320,46731391868947),(1321,140202699579596),(1322,468430992672219143),(1323,8301940153461960220805),(1324,8523595835),(1325,1787975784061992985),(1326,328785314934104086),(1327,53332018855968),(1328,19345063877848428137775132),(1329,6174498869),(1330,9408965508355497582782),(1331,69827176046639),(1332,68312352561535117703020680),(1333,33852284393686771224117264),(1334,33853243727977340482420752),(1335,1040453574143418569),(1336,9076798001594171465878),(1337,6174416941),(1338,6174548027),(1339,436899746759057433),(1341,314465183056012789434441646124),(1342,130857387614409),(1343,990910129817288852),(1344,3837283095438648746009),(1345,572024229395554336),(1346,69823350923296),(1347,4362559520),(1348,3837359656632179695633),(1349,508960090515644441),(1350,631424987049895369756034728126),(1351,8117535783463230546077),(1352,4362461201),(1353,69826370846779),(1354,67707889651730002742575252),(1355,959367887847760019),(1356,1819489987478298665),(1357,12684615772),(1358,9408947493957323702462),(1359,972894630990749843),(1360,9076798001594171441302),(1361,64383085325809398305849481),(1362,8264843959344669401113),(1363,113261375807631),(1364,8523368657784785150088),(1365,132505782591689),(1366,1121517267924459668),(1367,427876601364160520),(1368,2693517401725474119684),(1369,53332622442525),(1370,14462706768234515324934),(1371,40878264097695863098152565067800059912),(1372,981902929958609095),(1373,968391031363379333),(1374,7969925795479599325320),(1375,9076838540037124849798),(1376,972891882211819653),(1377,972894630655205523),(1378,65289669010057028514799751),(1379,66498484090639526938181777),(1380,1144046262788169902),(1381,391853301903335431),(1382,4132561604457372418052),(1383,53331683188765),(1384,468430991934496847),(1385,53332153114692),(1386,53331683303456),(1387,1148538315999994054),(1388,1148554810150936802),(1389,67077457584181),(1390,1076486768202145926),(1391,119859250946199),(1392,508960090515800137),(1393,436900846606229533),(1394,107763146129468),(1395,8523620381),(1396,65288783476248604302254213),(1397,65288783381671362860032133),(1398,124255820685381),(1399,508963389319012425),(1400,572019281996005438),(1401,7969822190145161560199),(1402,16577495204),(1403,132506319233197),(1404,29139474219027),(1405,53332153073729),(1406,15839584420),(1407,15839584452),(1408,9076770979996407218326),(1409,1013430876733251732),(1410,75264155175732809044598825),(1411,572019281391935567),(1412,1463717709329129476),(1413,232759931426677612220204130308),(1414,161084493905996),(1415,120960709206217),(1416,136903627710648),(1417,1013428127954018461),(1418,4169432575156343218193),(1419,8855473075661977608277),(1420,508960089374793760),(1421,50581897322528),(1422,391835709717291015),(1423,1126035162276708530),(1424,990910679573217413),(1425,53331682893849),(1426,7268863942938726662278),(1427,29139004497942),(1428,8302025742199402438809),(1429,8117540287063193264261),(1430,67074571878445),(1431,8302034753247350358097),(1432,53332488675360),(1433,609131789255712075312540549152),(1434,950367285595668612),(1435,869298094323605652),(1436,129756667912356),(1437,9076770979996205965462),(1438,1013431426824708302),(1439,8117414155483744403489),(1440,9187347846801680384148),(1441,972894631594926228),(1442,69825498677273),(1443,572010485164728352),(1444,572014332448677958),(1445,35738289045529),(1446,1013428677710028948),(1447,9076798002144061571207),(1448,8191327264457945718919),(1449,810733705035423879),(1450,8892303533760948240520),(1451,8892303534860459868296),(1452,8523368650087397916807),(1453,1013427027636887700),(1454,15053047614039738908716),(1455,16108069005),(1456,69826572509246),(1457,69823350931481),(1458,572010484829167648),(1459,972894630990479507),(1460,15503753380),(1461,65289669010057028514816133),(1462,4169459613796873543697),(1463,131957301805245),(1464,9076798003793396162695),(1465,4169459613797343305769),(1466,62871706577752443885592712),(1467,4464472393944773500953),(1468,990910129817165977),(1469,69823350833169),(1470,1148538315999994006),(1471,8892344072204908527752),(1472,117111478493331),(1473,279802559540099787446198566953),(1474,959381083329470617),(1475,7859141737249454194841),(1476,463918595274121235),(1477,328785314934104084),(1478,3763397025106856566790),(1479,4169401049959085973511),(1480,106115422822452),(1481,121504558489625),(1482,1121523314298650777),(1483,65287897924442826694860933),(1484,1148544913740849359),(1485,14905478154053499658272),(1486,34156250045217882449068076),(1487,4501514517922796085318),(1488,2271887398270392907932387485687840),(1489,53332018757692),(1490,123709689569481),(1491,5756068777312087449624),(1492,69825498357789),(1493,67076383744045),(1494,53332622778385),(1495,51682885648409),(1496,29140413947945),(1497,50581092057133),(1498,14832099388),(1499,3837251568588701106181),(1500,4362584093),(1501,105561639804953),(1502,950360688592978068),(1503,118211795820692),(1504,959372835650085017),(1505,8523595823),(1506,136905372786775),(1507,69826371133527),(1508,53332153114644),(1509,136901614182424),(1510,7969930299079226761351),(1511,959382182840967316),(1512,1148554810352263394),(1513,238718270792957957),(1514,508960089911697440),(1515,702645111263600673),(1516,123314270987379752888311884),(1517,65289115463598735545761925),(1518,8302007728900605714580),(1519,8302007727800892760212),(1520,4058752127208774099017),(1521,54432000286740),(1522,51682885181459),(1523,140204444541135),(1524,463918595878494230),(1525,1842034374364053553),(1526,508960090045882393),(1527,67075914219597),(1528,15717068780756244143063044),(1529,1017934476562047109),(1530,65289927187903518518485139),(1531,68009936535594184767340680),(1532,72240106916522971331068040),(1533,117110337872005),(1534,85771571437601),(1535,127007888842916),(1536,1080973868241920017),(1537,53332622876752),(1538,32989308690452),(1539,508963937866604583),(1540,999917878961823879),(1541,999917878961578119),(1542,69826371051545),(1543,292763115857379348),(1544,549493036447866899),(1545,123709689569425),(1546,1022438075987951764),(1547,53332622811168),(1548,9076811514592278274183),(1549,1819479540909793286),(1550,3837386691974174916615),(1551,126457259958377),(1552,8117549295912521154708),(1553,27203967239144242988359686),(1554,31435023117832310478807061),(1555,21762140573662811898560516),(1556,18135842874295424141901830),(1557,4169459613798484222000),(1558,53332622712861),(1559,29319845731931171823517728),(1560,67103352950413652806238343),(1561,29017651170518961356374044),(1562,65289410719601851297374341),(1563,1144013267573112852),(1564,468430990793383983),(1565,218254736023556),(1566,9076838540038265684103),(1567,64987179116064012466552977),(1568,7674732831760427630725),(1569,1013427028241227924),(1570,69825095983126),(1571,135805793829060),(1572,8744770122914773704864),(1573,1013428127954141332),(1574,463922444504735795),(1575,69824827506713),(1576,963883583378350217),(1577,64382716368408277247500441),(1578,1108016365720846471),(1579,51682885550105),(1580,67076719624269),(1581,7969822190145161552008),(1582,13745237663752),(1583,38387896242231008649756716),(1584,436899746758762513),(1585,76774611649632621593542664),(1586,12886466733),(1587,68009936535594184767242373),(1588,4169428079254102941764),(1589,69826236555293),(1590,1787996129121157170),(1591,8892303534860459884680),(1592,103908211294240),(1593,38386900036986235108270105),(1594,1842007985816510510),(1595,31131795439656287464644612),(1596,436895897461628953),(1597,29319771890910581945139225),(1598,4501505510174121058354),(1599,68010268698602297355378833),(1600,161082346160172),(1601,7248502869),(1602,391853304118059033),(1603,1112492474403037348),(1604,3837251556495415607321),(1605,1035941177416278183),(1606,10469777441),(1607,8523710524),(1608,31435871780660139847262217),(1609,38387490413872933992087596),(1610,382843355748802585),(1611,65289853441461269392728214),(1612,4169450606597887303728),(1613,65288783381669163635449991),(1614,126457260597391),(1615,69826572509249),(1616,222852783928994738480156295172),(1617,3959857188),(1618,572024229798355023),(1619,6107603012),(1620,4685981958111276752969),(1621,990909030104375449),(1622,69826370871355),(1623,508950743257292841),(1624,27203967239144242183143449),(1625,3837283095438514528281),(1626,68010268698602296885616785),(1627,3837206520499544596488),(1628,59379735519302),(1629,9187347846801680179347),(1630,3837161480654375944197),(1631,7248240693),(1632,131947905556553),(1633,1080933736470208537),(1634,132506654777517),(1635,4501284810151336255514),(1636,549501284328996941),(1637,5030572429837666439446473651421329),(1638,554003234286264358),(1639,436884902009765913),(1640,53332622876701),(1641,65289927296000907107434631),(1642,1787975784867209222),(1643,441403896880578610),(1644,391835709247488007),(1645,4169450606598088564753),(1646,314473646237780409834954768428),(1647,572019282062991408),(1648,10201341985),(1649,69823399119555766512722052),(1650,269898132273188613892830797868),(1651,8302007727800557142149),(1652,6107603004),(1653,123709890871453),(1654,3837242545447534395399),(1655,490925348289355796),(1656,17114603632),(1657,109959283810345),(1658,69826371108911),(1659,959381083329339528),(1660,97926828689898649003040838),(1661,1315075283132653589),(1662,17114341472),(1663,15089675356819968540676),(1664,1842001386330562566),(1665,7248289851),(1666,8523368657784918974599),(1667,53332018872340),(1668,4021858607171692167176),(1669,131954818097257),(1670,8855473066865884733464),(1671,16711688304),(1672,1837521980522872908),(1673,8855473088856117289024),(1674,572019281995948105),(1675,1143976434672001097),(1676,8117540287063797244057),(1677,972891882211803271),(1678,9187311800410595655745),(1679,463922444504342535),(1680,217707664891948),(1681,4058752127208035393543),(1682,391853302507347993),(1683,571992890830880815),(1684,25388475337674377253666820),(1685,328785314732777492),(1686,9408852905719624179910),(1687,9076811516241478590662),(1688,427888698072670233),(1689,8117549295912521187534),(1690,7969930299079226704006),(1691,382835107532316694),(1692,130300315705397),(1693,3320765255821773955076),(1694,184663529318678545),(1695,105562780213273),(1696,9076811512392852299977),(1697,69827176570927),(1698,10469744725),(1699,83573018345605),(1700,17593863946245),(1701,999917878962077875),(1702,7896071221203576725568),(1703,4685981958111478079561),(1704,35738289086512),(1705,572013783632502857),(1706,7969930302377963323527),(1707,107756502032404),(1708,35737685082148),(1709,32946770778245046251143196),(1710,508960090515644481),(1711,50583239294995),(1712,50583239565331),(1713,53332488618047),(1714,50583239622676),(1715,53332488618063),(1716,1013427027301343385),(1717,1013430327111753876),(1718,436896997912944662),(1719,1824004580007124998),(1720,968358042658816132),(1721,122602056810528),(1722,5172623584951930333818784113606856),(1723,3136275284443231625238),(1724,8302025743299115630788),(1725,572019281593180185),(1726,9187469457737461080260),(1727,68312426258419626032734356),(1728,436899747497435216),(1729,4169401060405856100425),(1730,53332488675408),(1731,534855084593248318371994435718),(1732,67625804152854),(1733,69822545502228),(1734,4685878361574743728172),(1735,8080646798916378140820),(1736,689131017068421252),(1737,1769943792292634630),(1738,35738154770449),(1739,81923415285894),(1740,53331481927712),(1741,222852783929084810472502403076),(1742,65289853477487868126593156),(1743,7637744768020833730696),(1744,62569032400989367489888392),(1745,508942496181952553),(1746,463924093772177430),(1747,35737684967444),(1748,40878264097695863098152565068404097049),(1749,8302021240249244074132),(1750,1121527712680779950),(1751,59927746158624),(1752,6936696433976968110220),(1753,29139474292761),(1754,121508518387858),(1756,68010268667072701447536797),(1757,37937513668628),(1760,121510666313934),(1761,968391031363133587),(1762,65289853518005416600772660),(1764,1787969185918369801),(1765,314470926228486768960565788716),(1766,62871780468309880617443461),(1767,123710025162956),(1768,8523726871),(1769,9076798001594171441305),(1770,53332488618013),(1771,436899746759057437),(1772,53332488618049),(1773,58337496812375392591708300),(1774,1121518367436087494),(1775,119989724897865631441428550),(1776,508942496047636509),(1777,572010484694515741),(1778,29319956358351318570876972),(1779,8523395679932775022742),(1780,117108525670534),(1781,292768064733552672),(1782,14647043574892045975570),(1783,53331616145440),(1784,7895909108658213396501),(1785,213859374194732),(1786,4464440867097980248089),(1787,1062973770632175749),(1788,1008885487811174433),(1789,1062973771504853198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598599,get4 s2598599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c27680e50609 0xd4c38281eb0afa 0xc9440a831f100a 0x37ea11ec18713fa) (w 0x201435a823d1a72 0x20941928815063e 0x18144f28475030e 0x177c35189fd0466)) (q (w 0x17920c3c15f04ce 0x57c2ef8b69121e 0x57c0f58da682bf 0xca40c388190162) (w 0xc9440a831f100a 0xb9417f415f93fa 0x7ac05f84cf0d3e 0x193c40c85e51bf6))) (q (q (w 0xd4c04c8c790ce6 0x20540af86f9103a 0xc7c1928bcb100a 0x2fe4fe85df0d46) (w 0x20920afc20704cd 0x8ce3788187978e 0x2fc4fe81430656 0x8f62ef80990c6a)) (q (w 0x20141a9829712f9 0x179413b827884cf 0x39413388f910e2 0x15ac3ac88eb0fbe) (w 0x20141a9881901be 0x1fd440a88210576 0x99e318843281bf 0xf04179800d08e5)))) (q (q (q (w 0x10bc26789290dc6 0x1b842ef825504ce 0x11445f9400d8dce 0x344be815f0c66) (w 0x1c145f386e101be 0x177c04c80bf0d46 0x207411e87c7064e 0x1d6a006c9fd1036)) (q (w 0xc9c40a800d0dda 0x27f440e823d0f8e 0x1792006c8051036 0x161408b827103ae) (w 0x2f343f940df83ba 0x162c4f68ac9043a 0x1be42ef86a3126e 0x170c624415f8dde))) (q (q (w 0x25f4319842d085e 0x77406f815f04a6 0x1bbc19588151a3a 0x342e286f90dfa) (w 0x3605f89fd0bbe 0xc6c06fc7411029 0x57e40d89fd001a 0x3a0ebca311491)) (q (w 0x126c0ca825902de 0x24a45af820108a2 0x3941d88aff16d2 0x15ac2608bc909c2) (w 0x75c4a285df1426 0x74c5828657102e 0x57c40e87050132 0x2fc3fa85df1032))))) (q (q (q (q (w 0x205417a89071036 0x20844fe800d0636 0xc241fd8afe82bf 0x1a8c5ff83c11426) (w 0x20920b7c9fd0bbe 0x2c1440e86ef123e 0x205415d82f5120e 0x2fc3fa89fd0636)) (q (w 0x20840af816f102e 0x133c6fd415f801a 0x156c40c830909da 0x193c2e8899b0bca) (w 0x166404c81d30ce6 0x1bb437c8825103a 0xc6c483881502be 0x177c40d800d05ea))) (q (q (w 0x289c2ce400d93fa 0x2b0c420415f87fa 0x3c06a843311d2 0x2fc266815f08f2) (w 0x26ba06ac6a30bbe 0xce2ef80d50066 0x94c40e821d0b15 0x1fd44108633160a)) (q (w 0x177c2f28b69089a 0x205c4fe831b102a 0x35605f800d136e 0x1be433980991039) (w 0xbcc371415f8bbe 0x94c12a89370cc2 0x134c0af863301aa 0x2da42f2844d0866)))) (q (q (q (w 0x2455f83f70016 0x3405f86a30bbe 0x207415d8c2a81ab 0xfdc6d6858b102a) (w 0x25f40af88210c3e 0x1fd406a82050406 0x18d400689b7102e 0x177c0048abf043e)) (q (w 0x19b20b7c0bf0d46 0xa7c06287b5057a 0x9431a816f052a 0x208430f86230056) (w 0x344db88170fea 0x25f40af86330892 0x8142ef80bf0406 0x2cfc68e416f81aa))) (q (q (w 0xcac12b82bb12aa 0x24dc40e86fd102a 0x18cc228816f0132 0x20144be815f1042) (w 0x814101802f0056 0x27f42ef86a301aa 0x241a06ac0bf0fea 0xaec50d8b4b1aa2)) (q (w 0x1be437e8821102a 0x177c04c8ad9103a 0x57e05f87f513fa 0x25f40ee8ceb04e1) (w 0x27b42e282531a3a 0x1a8c3f9870507ee 0x5740af89b70bbe 0x2fc195800d0066)))))) (q (q (q (q (q (w 0x20720aec9fd0722 0x18d4377816f9856 0x205c3fa861f02be 0x65605f800d136e) (w 0x57417a891f120d 0x198c4fe8195104a 0x205437e816e82bb 0x187c0af863502ba)) (q (w 0x344db88170fea 0x94c103415d817e 0x15ac35a89ed12d6 0xc6c40e88250fe6) (w 0xaec40a86fd0de2 0x177c351866302ba 0x2fc4db87f513fa 0x35400680331032))) (q (q (w 0x151c3fa40d582be 0x271c483415d902a 0x2054412881d02ba 0x208437d86ed0df2) (w 0x205c019881901aa 0x2fc4fe800d136e 0xce44887b4801b 0x2fe40a8b051041)) (q (w 0x35640d86fd01bd 0x37e006881d0a46 0x7ec40283531745 0x20542f185e50762) (w 0x37c04c86fb0ce6 0xec45d1415d8bbe 0x57c14b8afe82bf 0x2e54214880506a6)))) (q (q (q (w 0x1abc3c280df0ad6 0x20640ae85df001a 0x1c24214415f902a 0x251a0b7c5df06e6) (w 0x2c629e85270162 0x20540af8c790f8d 0x1e140b7880501be 0x20642ef815d0d5e)) (q (w 0x16842e6415f801a 0x12440af86f1104a 0x20840b780b1102e 0x15ac357815d0f0a) (w 0x177c06f800d1032 0x5760798ca08163 0x61a0afcbed1041 0x205c40d815f17a2))) (q (q (w 0x14dc299851d0f8e 0x26431a800d0162 0x175a058c5df01be 0x1bec41084910376) (w 0x1f1c293881701be 0x20520afc00d0a56 0x205c40c815f0a8e 0x14ac293851d0f8e)) (q (w 0x2c43fa80df001a 0x2f144e2882082bf 0x37c04c8635102e 0x206c05887f50bbe) (w 0xec4270416f82be 0x27342e841958982 0x177c0ca8929086a 0x20640af881b0fea))))) (q (q (q (q (w 0x14f43e381d30162 0x65606f800d02de 0x6545e88b651049 0x5bc29e87c703a6) (w 0x177c06f800d1032 0x20920b7c15f1036 0x2fc5e88195968e 0x14cc3e3881703a6)) (q (w 0x3440a816f0a6e 0x2c43fa85df01be 0x206c119815f1036 0x177c04c863502be) (w 0x17fc05f415f81be 0x1fd406f86d70de2 0x3429988170162 0x206428e881b030e))) (q (q (w 0x18d4006815f0ad6 0x362ef80df0132 0x25ba04cc34510f9 0xf2c21940b1835a) (w 0x37e3418ada817f 0x1d320afc1b91491 0x37c180416f86ae 0xabc15288a2830f)) (q (w 0x166c0e08a87073a 0x75e38b8590835b 0x1244599812b14b9 0x8764a281968407) (w 0x230210fc8b31641 0x44418942338c16 0x2e5c6c8423d85de 0xea4402425782c6)))) (q (q (q (w 0x133428e84ea84cf 0x10cc45983c884d3 0x12f44b8842284ef 0x2c447542798842) (w 0x2ad2058c56b06a6 0x4ec28842978e1a 0xbce6b883be853f 0xefa183cd871009)) (q (w 0x363a179c2f30276 0x282c512431b899e 0x454574892a863f 0x2014295832117ea) (w 0x2e94560432183b2 0x12402a8278867f 0xdce2568c7e84f3 0x1c621d4cc010f7d))) (q (q (w 0x2b5c21943bf8c7a 0xf2e68788268793 0xfde1ae84630d9d 0x19b433884391739) (w 0xffe377882487f7 0x17c2214c00d103d 0xd4c5b144398b0a 0xce0198820888b)) (q (w 0x2012224c4c31181 0x1684507436d86da 0x11ce1e6899888c7 0x11e624285970b99) (w 0x308224dcc2311a5 0x22e2256c51f022e 0x13b22a3c5890a36 0x2f3a2c5c1170b12))))))) (q (q (q (q (q (q (w 0x4cc22c459d822e 0x1a54277445997ca 0x1a4079814c89df 0x12743ee84328b87) (w 0x66c44c449d894e 0x1f14402419b8ad6 0x17862d088d6894f 0x201222cc59b08b1)) (q (w 0x48c40245ff9626 0x3862cb80e08c63 0x45c2c483c709e5 0x45608a88048c9f) (w 0x35d2330c6250da9 0x2012339c4310b76 0x157c2e842ef85de 0x1a7e34483f68d27))) (q (q (w 0x339a091c1230439 0x19ba10ec5310236 0x2012351c63f14ce 0x96c10943198632) (w 0xd3c6d7839d15b6 0x1d42488cae8427 0x122c20b425b9182 0x34c27e46af9306)) (q (w 0x1c3c142892107ea 0x18a4664840d081e 0x188431f82eb0d46 0x1ac03184690d6a) (w 0x1d343ba8c10881f 0x18dc159822514c2 0x1c3c664848b0af2 0x323c4a0862904b6)))) (q (q (q (w 0x1ad4310840f0e32 0x896035806308d2 0x1c4438a80d318d9 0x13ec2068caf0e96) (w 0x168c27c8ca91786 0x18c35a8225098e 0xc2412340d380d6 0xdc440242258486)) (q (w 0x7d60fa880484b7 0x2012159c30d1009 0xc3c40243098622 0xc3e1b28804861b) (w 0x2012188c36b1009 0xc4c402411d823a 0xc5618a88048627 0x2012093c2f5024d))) (q (q (w 0x424402411f823e 0x44608888048213 0x201208cc1191009 0xc5c4024125824a) (w 0x7e60fc8804862f 0x2012176c2ed1009 0x7ec402436586d2 0x806100880483f7)) (q (w 0xcaa102c2051009 0xbd4196432b85ea 0x81e17a8206865b 0x2012185c30b1009) (w 0x237c40243699142 0xdc64a2880486d7 0x2012207ca031009 0x24cc40244fd941a))))) (q (q (q (q (w 0x1a8e49f88048b47 0x2012370ca111009 0xbd41bb46e39432 0x1b9e51c880486ef) (w 0x2012384ca371009 0x2a3c402470d8f2e 0x1dd654f88048eb7 0x20123c2c89b1009)) (q (w 0x4344024797918e 0x1efe59b8804821b 0x20123e2cb411009 0x2ca440247f3964a) (w 0x38e07188049083 0x201243ec8951009 0x64c4024895970e 0x226e17a8b348327))) (q (q (w 0x2012450cabb1009 0x26d440248b996f2 0x235e5e08804918f 0x201246fcbf51009) (w 0xbd409448f9952e 0x243e61a88048253 0x2012490c2f5186d 0x2204402492b990e)) (q (w 0x192e32588049103 0x2012461c8c31009 0x21fc40249339426 0x24de629880490ff) (w 0x201249fcbfb1009 0x1ffc40241838306 0x64617a81908fff 0x2012278c4f11009)))) (q (q (q (w 0x231440249459586 0x251e6fb8804918b 0x20124b8c9ad1009 0xbd4400497d95ee) (w 0x26b617a8b529003 0x9c2369c6d31009 0x204c402427185ea 0xb5e16b88049027)) (q (w 0x20124dac2f51545 0x21bc40249b7977a 0x9b6136880490df 0x20124e2c2f51995) (w 0x8f440244e989d2 0x7fe0ff8804847b 0x36724e6ccbb1009 0x290c40242f585ea))) (q (q (w 0x27b6662880493cb 0x2012498c9311009 0x89440241238246 0x544a484e4844b) (w 0x149433944e5802e 0x187415e8230900b 0x4a60948af29293 0x27f62d785a71b19)) (q (w 0x280e1d78b91116d 0x1052506c4dd07e9 0xc12508c18108be 0x21b23a1c0ff0e86) (w 0x287a509c1a10346 0x27ec20a4a198c36 0x44c0cf49fb845e 0x28960f68304833f)))))) (q (q (q (q (q (w 0x2f4a513c17f029d 0x33243aa4a3781e6 0xbb41b283128eab 0x5d62a881749473) (w 0x290e28c84cd1a65 0x1e5c4b8869911e5 0x251420d8425009a 0x29e637185e694c3)) (q (w 0x2a82430c53110c1 0xd240b74a8f8d52 0xfc45b58ce282df 0x143434c83ec952f) (w 0x93a1f6c3f10d56 0x1982127c6271902 0x79c48746278ade 0x133428d8a4e8cc3))) (q (q (w 0x2a865628b00953f 0x1452551c6b518bd 0x160c2be84331b86 0x302c6cb4515961e) (w 0x13341e088f3083a 0x10cc5d28ab90b6a 0x2c3c2c1857d0a42 0xe8c37545158a2a)) (q (w 0x11544a380aa8747 0x1b8c0ed81e30622 0x22c1e28183006a 0xd618c8205121e) (w 0xd74115825f191d 0x305c3b940ab83da 0x51607981450e1e 0xc2222ac29b14f9)))) (q (q (q (w 0xd7c4fa457d8d22 0x2ae46378432921f 0xdbe12a836e928f 0x178a4fac1ed1a11) (w 0x2a255ac3bd0c5a 0x110c3154abb8056 0xd4c3688adb0c57 0x2b060fd85ea957f)) (q (w 0xb2e16581e3075d 0xc32555caab0849 0x18ac65f4ac385de 0x1a0c367462b849a) (w 0x2b261af87de958b 0x2b665c0887719ed 0x174a574c4470b19 0x23fa2e9c1b50b36))) (q (q (w 0xa34180878b0d0e 0x215c42c87e906be 0x23fc3c3428d8ff6 0xc040f681ef0d0e) (w 0xaa406e48ff860a 0x1b2c6c0871881bb 0xd7c2b888ea95ef 0x14d41e08a6895ff)) (q (w 0x2e0443b84cf0d32 0x2bfc3f3487795b2 0x2bdc3384a69909e 0x11e424b82bd01ba) (w 0x1fac3ed87ed0f62 0x1f6e4758aff0696 0xa3256cc49718c1 0xdc2ad8a690fb6))))) (q (q (q (q (w 0x160c5d2872a8fb7 0x1fc65583c10fba 0x21dc1e18b81001e 0x6bc598472b8a6a) (w 0x107402980ac95ef 0x14c23f8d8480a7 0x1f6c534828d15ee 0xdc2ad80e50a6a)) (q (w 0x1534574405380fe 0x4f41f9850f083a 0x14a056c07f0a6a 0x1e7a029c0ad0ffa) (w 0x15c25c87070646 0x2e1421089ab088e 0x23cc27e86ad00a6 0x3c395807f16b2))) (q (q (w 0x32ac29a83c31702 0x14e1e088770b3a 0xa3642d85d30fdd 0xa3419382991029) (w 0x1e7c383428d9036 0x12e4623828d0d62 0x2b42ad846b00ae 0xf0c5c0800f0e56)) (q (w 0x14c1e0859d0a6a 0x21dc655844708fe 0x2e04007807f0842 0xf0443b85350786) (w 0x2e04007807f084a 0x21dc29a83c30782 0x15e0c6842480a7 0x2074056cbfd0bad)))) (q (q (q (w 0x12c423f855b0b3a 0x2e041e18057096a 0x14d402988771956 0x26443d840538782) (w 0x70c3e840578f86 0x175a0c6c7e90f7a 0x14c47381c3974e 0x12c425a818d00ae)) (q (w 0x108420d805b08fe 0x15e2ad80530782 0x23cc0728aff0fbd 0x100c06d858d099e) (w 0x171402b84f51356 0x14c5c987c281b7 0x175c47e8150831b 0x63437a87f0851b))) (q (q (w 0x3941e08d570fc2 0x39457f418d977e 0xa360e3828c8533 0x6365df82990319) (w 0x37c43f3828d0f9d 0x14c1e080db031a 0x7ac6d940db8ab6 0x1f444d5840317fe)) (q (w 0x36c02b80530fd2 0x1f7c0e2881480af 0x2d9c072805b02a2 0x15c3c686ff001e) (w 0x8c4da88f2831b 0x1f22146c3c1011a 0x2d9c07286ff1aae 0x1e34146800f031a)))))))) (q (q (q (q (q (q (q (w 0x15e02983c100ae 0x36c02b85151039 0x2ad43c6858c80af 0x23cc17a86990102) (w 0x15c00489ad1002 0x49a02bc0530782 0x13cc34c84d117e6 0x14c1e0805709d6)) (q (w 0x2045ab843280af 0x133c44d800f156a 0x13ac47685f10d32 0x107a06dc0570782) (w 0x10cc44d800f093e 0x3552093c3c109a2 0x23ca0c6c433093e 0x16040c68127111a))) (q (q (w 0xf0402b80db0b12 0x49c1468aaa824f 0xf0402b80db0b02 0x634499800e80af) (w 0x23bc479831b0d32 0xf0402b89450c62 0x15c4a2800e81b7 0x12a468d41278782)) (q (w 0x1a643c2418d831a 0x634093428d9266 0x49e02b828d0782 0x1fea0c6c1c30fa1) (w 0x2b43f487bd1a7a 0x206a056c47f031a 0x14c05641c38266 0x23cc07287dd01b6)))) (q (q (q (w 0x3c68d84b50ab6 0x15c2758945051a 0x2b609384cf0782 0x2b4560867b0449) (w 0x3c68d804d00b2 0x133c4798945051a 0x2b61e08057024e 0x5440db8bfd0f79)) (q (w 0x108402d847f031a 0x1f7406d8053015a 0x13ac2ad88f301ca 0x3c68d84b5099e) (w 0x15c4a2828d024e 0x15c43ef40578782 0x36e0368c5c815b 0x49e02b852d1039))) (q (q (w 0x2a720c6c40508b1 0x6343e342258d1a 0x15c28d881b00a6 0x43c5b34057824e) (w 0x49e1a98a48821f 0x2efc4508111001d 0x4e458e8d00831b 0x276427c41398b22)) (q (w 0xa362cb863907be 0x75e68f8d4903ad 0xc0a14ccb0d03e1 0x283a113c22718ee) (w 0x80418942f58eaa 0x100e2d08a58864f 0x2b1a20dc55b09d9 0x16f4474441f8b12))))) (q (q (q (q (w 0x11ae0228210888f 0xd4c07b8dbb1929 0x27c08f8196893f 0x12a62488c02823f) (w 0xe6225cc4830cd5 0x119465644cf9bd6 0x10aa27cc9850efa 0xf922c8c5a70b5e)) (q (w 0x1b6c128867f0ece 0x9f466643e59526 0x183c2fd459d94ce 0xf402e803b14da) (w 0x30ec270814f0d0a 0x28f407a81ab127a 0x2e820d5c42b0ee6 0xecc58645d38382))) (q (q (w 0x139c00e81f10986 0x17c607b867709c6 0x174a33dc6831765 0x234a395c5950b3e) (w 0x3d449e475599aa 0x1e1627084e3086e 0x1e3627384371479 0x351a3d8c9350625)) (q (w 0x7e418a400b8016 0x18d423e47cf862e 0x8405a82588fb7 0x10bc25b4021885a) (w 0x1dec6ef44b78862 0x16a423347e78ee6 0x221a233c1810c86 0x8c4cc45a98c6e)))) (q (q (q (w 0x1fbe2908cb48047 0x7c41f0899d05fd 0x3fe39a80ff19aa 0xf864518def1bc9) (w 0x7bc47f8a411839 0xc1434382e705d2 0x2fc230cc6190602 0x105c2088013007a)) (q (w 0xe564a983948ff7 0x20623fec56b0e91 0xc8c46848018ad6 0x4d610981348647) (w 0x206a42dc9411049 0x221e40c88778006 0xfc4696488d903a 0x23460fd87f49137))) (q (q (w 0x38a24ac49519b5 0x3c1b6830f02ea 0xc642d188b90fe6 0x15342c640e3823a) (w 0x59c64b81e71816 0x47418c813d15e6 0x22e42d1844b0a3e 0x5d41e680e282eb)) (q (w 0x1fd23f9c81b0b46 0x8140c142498492 0x1b8c3ae48ef8232 0xd0c0138d450ebb) (w 0x2064012840f06da 0x20740f3852502d6 0x1fcc40d83190232 0x79c46f800e881f)))))) (q (q (q (q (q (w 0xc5247ec5250632 0x42456148ff86da 0x20724c8c00f126b 0x103e207881b11fa) (w 0x234a47ec69b0619 0x1ed441282bd19be 0x20642bb88171042 0x1fd437f87f90fbe)) (q (w 0x45403c807d0b6e 0x2bcc0b48c0b01ca 0x1bf40f3852511e2 0x103c01b813d103a) (w 0xaf640d83190fe6 0xf4409d84d5147d 0x12444ab800f0b9a 0x1fce100838a881f))) (q (q (w 0x1fe608a836d0305 0x23c608482ef0611 0x209444c83430619 0x200437a810905de) (w 0x267618c80e3001e 0x1fe43da81cb0fbd 0x103a4d5c0250106 0xd0c44c88250d52)) (q (w 0x200408488210da6 0x26ac071800f133a 0x1fd402d8319102e 0x22d434e8a3e881f) (w 0x1f7c08a88810b9a 0x267624983190396 0x26740e5836d0fbd 0x13440b88010f6a)))) (q (q (q (w 0x103c09e817500f2 0x265c44b8824881f 0x6bc0ed87df0336 0x206409d84d511be) (w 0x38c2948319001e 0x206c207807f0116 0xc440ff407f857a 0x14a408c803483ff)) (q (w 0x4f409d800f1036 0x35cc28740359036 0x4740848779115e 0x1e7c0b38bfd0232) (w 0xc64294836b006a 0xd603f82bd1036 0x1f7c46984811ba9 0x4743bc80e5006e))) (q (q (w 0x21f440b82bd022a 0x1bd413088be86d7 0x4743bc880b0286 0x227c4244261822a) (w 0x4543bc8261106e 0xaf41b5811d1016 0x5d440c4261806a 0x5d413380e282eb)) (q (w 0x38e40c851f0b46 0xea20bac2050ff1 0x330440b42059326 0x6d40ba87de84cf) (w 0x58409d813d001e 0x1bd413385d7035e 0x5d6071856b0632 0x5d41b5c19b1049))))) (q (q (q (q (w 0x1fc01a826101c6 0x35c201ac2bd1036 0x1b0c1a0816101b2 0xebc45b823b05da) (w 0x1fe43e781f50716 0xc6408a836d03b6 0xe9c5fc86ea80ff 0xe2c16b85031012)) (q (w 0x7e40448bdb0f9e 0x4ec09e800f03fe 0x3a06cc6a90632 0x58403e80890e1a) (w 0x24c206cc31901b2 0x8fc02c85170d3a 0xe2c37483a103ea 0xe9c15840598d52))) (q (q (w 0x16450188090616 0x424007813d00fa 0x16618c80d90232 0x27940d782050bad) (w 0x1fc3bc805903c6 0xd415e86f511ae 0xc8c01a40599036 0x1c3203fc03503f6)) (q (w 0x1f418c800f0212 0xd601a807f0112 0xd435685c50e01 0xd641182bd00b2) (w 0xd202cc8af0a25 0x1baa01ac81b0ffe 0x78c64d407f95ba 0x38e2cc886c81b3)))) (q (q (q (w 0xc320bac6970619 0x1bc441141e38632 0x21644dc87ec83f7 0x20ec1e0893683ff) (w 0x144a4884500e2 0x81601a81eb0c3a 0x21143bc8bfd0ba1 0x14c4b387b88477)) (q (w 0x1411d8bfd12c6 0x8143de423b8c3a 0xe2c12c82cb0476 0xbb401a86f70402) (w 0xc640c181fb03c6 0x7fc102c7bf0fea 0x8041c586eb0b1e 0xc640ba88b5006a))) (q (q (w 0x8ee37a81830dee 0x63c43882d51575 0x1ba42df8555075e 0xe2c139836e84c3) (w 0x13d40ed82610dd6 0xc640ba88b5006a 0xbbc17681830dee 0x13c211dc23b03c6)) (q (w 0x9862f1892908a2 0xac640e8a2b0f69 0x98447485590ab6 0x9842cd884484c3) (w 0x1efc58b81ff040a 0x1b941d781db02e6 0xb2c32b82950cb6 0xc640ba88fd04b2))))))) (q (q (q (q (q (q (w 0xbb434e80350dee 0x1bd40fd81e305de 0x1fcc0c182010476 0x10a441141738306) (w 0x2d1a0bac0351a9e 0x26f43f181b50ae2 0x208c01a8319116a 0x2084412881d02ea)) (q (w 0x1ab4380417582e6 0x64a0bac17302ea 0x1c94217817708a6 0x3c579853d0a6e) (w 0x1f144e682ed11de 0x5cc18c88fd0e02 0x22320bac17503b6 0x208c0bbc5c509ea))) (q (q (w 0xc320f1c0350327 0xc6457981650e12 0x5d40f3803509ea 0x14c429d81e283f7) (w 0x20720bac17503f6 0xb341d7837901c6 0x14fc43f882505da 0xc640b984f503f7)) (q (w 0x2642100c03502ea 0x9418c820115e6 0xde407140258306 0x7ec0b540e3875e) (w 0xd427a86fb004a 0x960ba81730632 0x20744d380ad0ba1 0x940ed81af09ea)))) (q (q (q (w 0x266a012c03502e6 0x22045fe40ad835e 0x60e16682e105da 0x60c1d783790db9) (w 0xc6401a80ad16ca 0x14c40c40ad8d6a 0x9440e89a7015a 0xd427a817302ea)) (q (w 0x5d437f8173104a 0x3c3ba81e2804b 0xc640f38af30cc2 0x208a056c6fd0a72) (w 0x5d601a81738006 0xd437e81771095 0x21bc57980968307 0x79c18c8bf70a62))) (q (q (w 0x1bf40b98182812f 0x25e0568097006a 0x2d342ec80210865 0x204c04180790dce) (w 0x5cc40c8bf70a62 0xd437e83a7012e 0xc3c188836d0632 0x64a010c1e7004a)) (q (w 0x13d418c814111f2 0xc645798165006a 0x8601086fd03ce 0xd401085310325) (w 0x11e41a640218dfa 0x1204bc5710daa 0x8440e40ad8c3a 0x1ae42d584fa8283))))) (q (q (q (q (w 0x5ce36886d51296 0xd0c0ff80970fbd 0xd40a0802106da 0x9437a880904f6) (w 0x25e57387de8043 0x8404b89b90fe1 0x941b680350282 0x8408e81768043)) (q (w 0x5d44084025806a 0x9637e80250042 0x1fa204bc8bd0041 0x4540728bc91396) (w 0x840128035012e 0x9603e87f48043 0xa7405b8377075d 0xd606080cb08e2))) (q (q (w 0x342d08a0f103d 0x263403ecd0f0fee 0x2de0298816812f 0x205a0a0c11710c1) (w 0x20743ef87b50396 0x4f43548b01115e 0x2eb440b4175801e 0x20743da85a100a6)) (q (w 0x3640f38175104a 0x3c09e8c9702d2 0x9143fa40d98aae 0x5de466843282eb) (w 0x368406585511b81 0xe941d58197031e 0x11944bf4183813e 0x3c607889e08327)))) (q (q (q (w 0x102200cc0191a51 0x95412d80a31b62 0x72e08681968147 0x78e0d981b90f85) (w 0x7ee0e081b90fa1 0x7fe5eb8aa50fa1 0x2b52100c1c11bf1 0xd3c63a88c1148a)) (q (w 0xcbc40c42058382 0x91653b87c68477 0x2c2a130c16d0d25 0x4cc2cd89eb1a92) (w 0x843e342958376 0xaf60ec8b96853b 0x19ca090c12104ed 0x161c1b942778d52))) (q (q (w 0xb362de83ec8597 0x67a16ac5350785 0x14a4136419f8106 0xb86354880484db) (w 0x372185c529152d 0x3454640dd8c26 0xc3e15f8b7a861b 0xefa141c2830b39)) (q (w 0xd4c0c343198c7e 0xc8e3538600830f 0x16ca197c56b1315 0x76412b43418d6a) (w 0xd361ef846684af 0x139212fc25f19c9 0xca43fa436f81ea 0xb3e16787f48653)))))) (q (q (q (q (q (w 0x1fd2168c2d10fe9 0x7d43fa42d385a6 0xb1e16387f483eb 0x1fd216dc2db0fe9) (w 0xc943fa42dd85ba 0xc5e18b87f4864b 0x1fd216fc2df0fe9 0x8d43fa42c98592)) (q (w 0x8de11b87f4846b 0x1fd2047c08f0fe9 0x2543fa40938126 0x22604487f4812b) (w 0x1fd2042c0850fe9 0x2043fa407b80f6 0x7e60fc87f48103 0x1fd210ac2150fe9))) (q (q (w 0x8643fa4217842e 0x7de0fb87f48433 0x1fd20fec1fd0fe9 0x8e43fa408d811a) (w 0xdce4c087f48473 0x1fd2120c2410fe9 0x91c3fa423f847e 0x90e12187f4848f)) (q (w 0xb8a103c223040d 0x88c19542e38446 0x88e111832c8657 0xcb61ae89f5191d) (w 0x179a1bbc55f148d 0x9d410343a191a2 0x37221d2c5e70bc6 0xca435843a7825a)))) (q (q (q (w 0xeae352852b0753 0x30ba06fc0df1ab1 0x5b62eb845b02da 0x3cc0a680150605) (w 0x2f634480bc802b 0xefe6b78d5f0e29 0xf0e0068097105d 0xb4e16982c904b1)) (q (w 0xf7e0fe83c502f9 0x35e21f6c0950845 0x160c1e3881b099a 0x103e48e874a8813) (w 0x33e2228c6390971 0x1c5c3b987650906 0x114e03480611b92 0x11e0658047018d))) (q (q (w 0x208a063c63111fd 0x119e37e85c5111a 0x15ec16086251931 0x1d3438987890e9e) (w 0x32cc58a825d08e3 0x15e4245843d0ce2 0x1c6403a8941191e 0x11a431f8385188a)) (q (w 0x342c2d688ad10da 0xe4427b88171042 0x206c26d86ff0b8a 0x31a21ec4670386) (w 0x10f4411446791a2 0x1bf4411443d8dfa 0x1c4425f8c6c88f3 0x235225cc34b09da))))) (q (q (q (q (w 0x26c095801f00b6 0x65c44582f905ee 0x161429883430972 0x7e6b483b1022e) (w 0x105c0a080d31149 0xec400f8c8f0cca 0x32a40f380031ad2 0x205c68589c113ee)) (q (w 0x208437b88250d6a 0x1c6200fc0210dfe 0x2b2464786d10ace 0x1c4409b801f0fbe) (w 0xe1c1c2863d1382 0x842d6886d13ee 0x1f1c44688210d6a 0x11e440d8817104a))) (q (q (w 0x1bdc37f85c5087a 0x26e0448c66803f 0x1c42069c4830ee5 0x4dc40b41979382) (w 0x1c44099888b002a 0x296435a89c11786 0x11c217bc7c70b5a 0x1ac19a406580ca)) (q (w 0x1ae39f81370002 0x1ac31486bb032d 0x14c464b41978b5a 0x258c2b3881d0fbe) (w 0x4ac0d381a10a96 0x1aba0d3c5ad188a 0x1b346358c5900ca 0x4dc0d387190ede)))) (q (q (q (w 0x1d2c45388150e22 0x65c35a89bf1382 0x296440c8a091786 0xbdc30d84690b5a) (w 0x19640b866307b6 0x19603285ad141d 0xb9c6518cfb0601 0x65e39982510696)) (q (w 0x46c10e8dab0865 0x2d3421941a7899a 0xbcc00785b10216 0x218a0d3c9e9034e) (w 0xbd45b0421d8706 0x362128c6b50c6e 0x39462542f5804a 0x11bc18f8d3485ef))) (q (q (w 0x1aac53e85df0536 0x39c57c429b87e2 0xf4021814c863f 0xf6e4598b2a866b) (w 0xf6c56b858102e1 0x1bd44164171953e 0xb3456b8176882f 0x10f61958b1082ef)) (q (w 0x11be27682710ce9 0x168a1d4c6a10751 0x113c0624471879a 0xb7c123842500a2) (w 0x7a4062c4ab085a 0x113e16f8248885b 0x4640a9869d00b1 0x16649a83150566))))))))) (q (q (q (q (q (q (q (q (w 0x54e2ef81fd135d 0xe8c1d68a07047d 0x141c0b38169005e 0x229428483eb115e) (w 0xbe26a86950d52 0xeb61f980491601 0x240a1f5c3251621 0xf043588a610d1a)) (q (w 0xc9619286b088f3 0x13b225cc8ab0535 0x229417a44e58b82 0xef45aa42f58012) (w 0x140e08c86a289e3 0xc22283c8d1118d 0x1a641d2450991a2 0x8e0138022874b))) (q (q (w 0x232c284c2ef0a11 0x5a401289088a27 0x1d5c0ba452b82ca 0x10dc3bd45358492) (w 0x14ee1a58c048a73 0x219c0d481a30731 0x21422741a997d2 0xe043228a2e889f)) (q (w 0x14f65c48dc88703 0xe961e083a51af9 0x12c12c81f50491 0x15c4214215842a) (w 0xed610b83b48a7f 0x3a2a5c8d10bd5 0x152a2a8c78f1162 0x9022aac8e90c5a)))) (q (q (q (w 0x85412045598432 0x7dc3178afc842b 0x160602b882083ef 0x942c3c089001d) (w 0x9bc13a82488b3b 0x367c02880c084eb 0xb44124824704e6 0x1ab43834273811e)) (q (w 0x205c11d87c685a3 0xf4405d45b3903a 0x3fc39a88f68b7f 0x2e74460871115de) (w 0x17066a6882881ff 0x206a2ecc4911bb1 0x10aa2f1c819000a 0x18b663d860197d6))) (q (q (w 0x92231cc8d1047d 0x1ed446882df011e 0x15ac0b685d08cb7 0x232c32d466186a6) (w 0x20f232dc56b03aa 0x1e642e8865b0e56 0xb4433186610ad6 0x152a32dcc1f0382)) (q (w 0x19822a5c6230762 0x320a330c65b03f6 0x207c2e98ca70a96 0x174422d87990cc6) (w 0x1f1a2a5c56b0bae 0x152e2a5867383a6 0x329c64180f51599 0xb44330854a8ceb))))) (q (q (q (q (w 0x335a2a5cc1f0cb6 0x161c12445438a86 0x192c51c82c9042a 0x234446588f1022a) (w 0x152e2a588188c97 0x205232dc4811acd 0x25cc273454b8a96 0x2072330c6770ffa)) (q (w 0x2a1c07f454b8a96 0x1d0c4aa8213055a 0x2084439835319d2 0x173c0cf40ff8c1a) (w 0x181c007855b03fa 0x1494165843316a2 0x6f43da419f83ba 0x16dc1a9819f01fe))) (q (q (w 0x1f7c40f889305c2 0x152c30685e30eb2 0x2bbc55f40ff902a 0x1cc439d87450f3a) (w 0x15cc131868703e2 0x61c3648301060a 0x1d0c3e380f71006 0x19ba0cfc35319d2)) (q (w 0x1c4c24182ad0c82 0x98c0f887310e8a 0x3dc04c8187060a 0x33a442f87d310e6) (w 0xd4c3a1819f06a6 0xa620cfc60d01fe 0x1a0c34389c115de 0x1d0c6748301060a)))) (q (q (q (w 0x1b2c5f1426390e6 0x17e214ccaef08a2 0x9f461c84071286 0x1ddc5ce83fb0cd6) (w 0xa642f885630d96 0x21cc29d826306ba 0x20bc41887c901ee 0x205c30680ff033e)) (q (w 0x30c42c3816a81ff 0x232c292811503ba 0x23441d8875c833f 0x15dc4f0896f01ca) (w 0x232c0cf8a310fbe 0x152c2db80ff1126 0x294059843281ff 0x11e60980470192))) (q (q (w 0x134c20081cf1429 0x1aa4218842f0d82 0xadc03487b28167 0xe641ce81510296) (w 0x37b438840c98372 0xdfc15b81cf8f66 0xe641ce8a8701ea 0x20840dc8a510192)) (q (w 0x4c46b742638f8e 0x29446e48151029e 0xdfc690874b04fb 0x9f438844078372) (w 0x101c1cd82ad0e96 0x20841a483570372 0x21dc07f87c704c6 0xa6446940ff8a96)))))) (q (q (q (q (q (w 0x205c07f881484c7 0x39c07981ce81ff 0x3241bd837f0426 0x3fc40c40c98372) (w 0x2b6c577871881ff 0xdec3408685098e 0x73e1ec82850352 0x354456d866717c1)) (q (w 0x6a40e786810d0a 0x3fc379854a839f 0x1f7c51889e081ff 0x101e144821084fb) (w 0x1b445d9834b0e99 0x17f4343867f0c76 0xf7420a803b0bf6 0x16543b9842b0eaa))) (q (q (w 0x124425488730cb6 0x8440e88210ad6 0xee3068817103e 0xa8c16782c70729) (w 0xec07f4395875e 0x15740d5403b8b66 0x3fc37a803a8357 0x10be46c87c68077)) (q (w 0xea218c7770be1 0xee40c80ff0dee 0x205207fc1db1219 0x2b52228c81d0162) (w 0x18041ce454b890a 0x2e6c1bf837b040a 0x15745ea854b0ede 0x309c548874a840b)))) (q (q (q (w 0x303c098836f0e2a 0x26469b8a5102a2 0xf7a04cc1b901ee 0x1f7c458800f0226) (w 0x1bcc4498759012a 0x2622c3c03b08a2 0xec2c387c7080a 0x138c25f8d408133)) (q (w 0x20522c3c55b19d6 0x61a04cc8190132 0x37a2e7c53b0efa 0x34843be873503e2) (w 0x173c0798213150e 0x65c3a882c3091e 0x84c667839904fe 0x81206fc35303a6))) (q (q (w 0x2c440e42058382 0x183c37988528163 0x2c442380030bc6 0x182c6c240b18132) (w 0x2f24434801b127a 0x1304202815915a6 0x20ac416860f0ad6 0x2c441783890b82)) (q (w 0x26604c803b0d5a 0x2062058c74f0585 0x6c51940998132 0x2e8c67489e10daa) (w 0x1ed40ec8a310fbe 0x17442eb845b092e 0x9b40d7881d1002 0x3a161c4051196))))) (q (q (q (q (w 0xdc1ef831305de 0x3a407a815b11a2 0x1e341a1809301ca 0x74422d816d0f6a) (w 0x74c52f899b17aa 0x10143e3881d1002 0x26401d82c30cc6 0x14d40fc800e81eb)) (q (w 0x56e465813d0276 0x39408a8a311ac9 0x14a4465815b02ce 0x19d42e942c3812a) (w 0x116c3058b1b0f1a 0x1f1c12281d31336 0x101440e88010586 0x207c07a80990076))) (q (q (w 0x56c0b440f5902a 0x91604a85291196 0x2df408a842d128d 0x14a4122815b02ce) (w 0xe263e484a7012a 0xb0a07ac0f50bc5 0x224c0cf87df0aee 0x1e0a0cfc5b70f8e)) (q (w 0x32d40f084230afe 0xb0e29084b30126 0x26407a819f0075 0x158c36583fa833f) (w 0x1c84119867087bf 0x1a6c3d842339906 0xfee2f585e50762 0x188c336863b0465)))) (q (q (q (w 0xd2415f83df07f6 0xcc3da834306ae 0xce46886630586 0x207c019836304f9) (w 0xfea019c1430b6e 0xcc0cf427d8c46 0x205404c80f50076 0x18ca019c0f519e2)) (q (w 0x17941de841904ea 0x178a07ac8d10742 0xa8c63840338066 0x9b412481af00b2) (w 0xec04a85291196 0xcc4688d130d52 0x1660198d0d0132 0x232c08a815b02cd))) (q (q (w 0xec3e380950a52 0x2ae41f6419f8132 0x2df40f484b5018a 0x14a4465824502b6) (w 0x5b457140c5812a 0x7fc3e1856b06b2 0x1640cf80c50fa2 0x1641c480990076)) (q (w 0x6aa02cc0990076 0x1e643d0899b08b6 0x207440f880103a6 0x16602c803b080a) (w 0x3162b5894b1a0d 0x21aa02cc0591029 0x16602c80330de6 0x56e4b783b115c9))))))) (q (q (q (q (q (q (w 0x1f1a019c86b0065 0x116c3c2419f8c96 0x1e8426081591336 0x207440d856b03a6) (w 0x198c202819f02b3 0xcc02c80990076 0xacc1a1815a833f 0x9243bc82d305da)) (q (w 0x234404a881d1196 0x56c0ac87c682b7 0xcc0cf8663080a 0x205402c80990076) (w 0xce40c8059110e 0x76c07f88dd0a55 0x16629488a5012a 0xf14017829f115d))) (q (q (w 0x11fc2c784250846 0x14a43bc85d70ba2 0xcc01d80950d52 0xb6c0148034805f) (w 0x2ff4094816b18b6 0x16440e802f035e 0xcc45280950a52 0x208430785e30076)) (q (w 0xa601986f7103e 0x2743e388010cc1 0xa640e8029005f 0xa201ac86b0bc5) (w 0x1772014c0330dee 0x293c1e4409985b6 0x3d434e83bd115e 0x230c15983a11266)))) (q (q (q (w 0x234418b836d0dc2 0xb6c0498248813b 0x4a65d3833081eb 0x1de409481d10f69) (w 0x1d241a1827c8253 0x1f44104857701e2 0x27407a81290fd2 0x8401d882111a2)) (q (w 0x1bdc0198029062e 0x1bd440c80350066 0x81440e40298066 0x11ea019c8151042) (w 0x144302860907fa 0x14668585e28077 0x2765be80bf0bcd 0x11fc3118c410bd5))) (q (q (w 0x2db4337866d0f6a 0x90c31a81570546 0x7f42ef860502ea 0x8d428280c08253) (w 0x5ac0be8433096e 0x33ac08980a70bb6 0x4a43ac87df03ba 0x27401d88930b3a)) (q (w 0x14942db82f303fa 0xa435385df1732 0x342c01987c7102e 0x14440a849f1042) (w 0x25429481768077 0x9e4007409d87e2 0x226c50e833f09aa 0x30629084d907e2))))) (q (q (q (q (w 0xa401d8033110e 0xec37984508077 0x140428581688077 0xb3c11b89530dd6) (w 0xac2094c8a5075e 0x22942b5838b04e6 0xd9c094415783b6 0x1a9c3028603042e)) (q (w 0xd9c1ca412983b6 0x177c0ab81290cae 0x1d6445287df03b6 0x205c68585b30922) (w 0xec01486a71042 0xba094c81d0ad6 0x20740948029013a 0x4a60df85d0813b))) (q (q (w 0x166c12382db0f6a 0x4a62cd812882af 0x1ed404c82730715 0x55c10b83670252) (w 0x4a604a81db114a 0x31207ac0f50f69 0x15ac09480fd1592 0xa440e881b00a2)) (q (w 0x2072028c09d0076 0xec37a8051005e 0xc52017c03b0dee 0x179c018844d16de) (w 0xee2ef88d10bca 0x1462ef88d112e9 0x3a04ec2ed0565 0x142046c081011a)))) (q (q (q (w 0x85c12340518ad6 0xa2094c2c901fb 0x14640e802f00a2 0xc8a0abc3170075) (w 0x90c465838f0016 0x9bc13a86c109a6 0x9c05f825304aa 0x2e642268633079e)) (q (w 0x177c46885e50bce 0xbc02880c10b6e 0x221c028400b8052 0x1bdc02886f30016) (w 0x1802005c81900a2 0xdec2a0859f0ade 0x270c4b185d7073a 0xe62013c1c10922))) (q (q (w 0xbe1a981b90192 0x2e3a028c44d16dd 0x165424d40bf87ba 0x12a443980bf0cb6) (w 0x32640b800b0ad6 0x4f40aa8183001d 0x24451a871f0276 0x200414982b103be)) (q (w 0x334a0aac0c90066 0x29425580c3077a 0xa4c3da8a4b0122 0x259c2198cd10a52) (w 0x5542c785bd0b76 0xd421780c90066 0xf7a019c821103e 0x270430c82991706)))))) (q (q (q (q (q (w 0x24629d86170d92 0x4c4048826311d5 0x2072048c6171aee 0x1fbc17040338066) (w 0x1c6422b843319d6 0xdfc3da82330596 0x368c6ca8ce906f6 0x1f7c15d835312b6)) (q (w 0x1d6429285b7102a 0x1bdc00580330c2e 0x1fbc3e540c98066 0x115c5b98ceb0906) (w 0x1ebc3128719173a 0xdfc0dc81e30466 0x292415d8d9506f6 0xd4c4ad8da319d2))) (q (q (w 0x161c65a41558b6e 0x2443db88270a42 0x3dc3ac87e101b6 0x16dc35481550f92) (w 0x324019800b0c2e 0xce41080330dee 0x207a048c35302bd 0x331a019c0350066)) (q (w 0xaa438c86b90696 0x18c4ab8045045e 0x1dcc3d287550202 0x358c2ca819d0ede) (w 0x175c25488730cb6 0x1b5c40b861d0922 0xcc40e88010bda 0x21c15840358016)))) (q (q (q (w 0x2b5c16682f30866 0x200401a83f10a52 0xc2a01ac033103a 0x10cc40b847f077a) (w 0x16f42dd84a90b9a 0x207440080350b1e 0x33543c340358066 0x18c1eb8414810f)) (q (w 0x298c38840638906 0x36e6b080c98e1e 0x208440e8035085d 0x1f7c57587b4806b) (w 0x36540d781018446 0x149435687591492 0x30440b415586a6 0x20540aa800a8183))) (q (q (w 0xcc29282f30dee 0x1f2a019c0350b6e 0x115c67587ef00c6 0x1ebc11980870e32) (w 0xdec69081b903c6 0x29246ca8ce906fe 0x18744ad87431aa2 0xd42db83530576)) (q (w 0xd2019c0330016 0x206c4108033068e 0xce410800b015a 0x32c201ac0211029) (w 0x21e5ea854b0aba 0xe4438341558376 0xcc01a41598d5a 0x21c3e3403582b2))))) (q (q (q (q (w 0xd6005803519c2 0x21e6538aed1905 0xb8a01ac0351039 0x32c0518159816a) (w 0x20c15e89a1013e 0x10cc50c87b50946 0x29c01082e1102e 0x149408a8c31001e)) (q (w 0x29020adc8930b6e 0xedc11584e1098a 0x8cc3b28625049e 0x2a1c1ab83df02de) (w 0xaec0de8a911b2a 0x28c0ac80c282bf 0x12cc4d0809f14ae 0x1174045815f0f6a))) (q (q (w 0x3c008815b080a 0x16dc30e81151862 0x207c01088151126 0x37843ef40118a4a) (w 0x2054008808b9462 0xcc00580350042 0x8440a808b03ba 0x4601980350016)) (q (w 0x1954361833b14c9 0x72c0c78ceb1b6a 0x2604f80090b6e 0x1b04051c9e90865) (w 0xa4453240c38d2a 0x27c00483710cae 0x46444985b70106 0x2629280a70186)))) (q (q (q (w 0x2c30e8a1f0181 0x243da80350022 0x16dc00882f30066 0x22c0ee80350a4a) (w 0xd40058021102a 0xd5c69040098066 0x6e452d8a490736 0xc9a008c7c70576)) (q (w 0x4440a403384b6 0xd437b800b0012 0x1f7c1b18d2a8013 0xd608686d28023) (w 0x2082045c2ed1225 0xdb401a40098012 0x2b4004881a806b 0xf82004c8210016))) (q (q (w 0x288c3b940a79b32 0x17c073870f0e2e 0x152c3d6814f0296 0x15bc24640ad86ee) (w 0xddc69d80ac8183 0x6ec06087ad0a96 0x260048818815b 0x1e6448c83771139)) (q (w 0x7041ce83570e96 0x30e40e837b06fe 0x45600486f51029 0x45208cc29d1029) (w 0x241436a40c38186 0x30a0acc56b1746 0x22061c0090de6 0x24e440e415b8de6)))))))) (q (q (q (q (q (q (q (w 0x1bd400440c38186 0x57c061881482bf 0x1b4413286cc8187 0x30e0ad80c282bf) (w 0x2d720adc8011391 0x1e642eb84990902 0x1dfc3ca81590726 0x29d43a587130e9a)) (q (w 0xae415282af0ad6 0x198c00580c3022a 0x24379881d0012 0xdec1f0400b9032) (w 0x37bc6cc8d3a8187 0x4560dd837714ba 0x5660dd807311b6 0x1aa46e98b4f00fd))) (q (q (w 0x1dca03fc51f099a 0x4ac61d85170b7e 0x10344b28a8e82ef 0x214007417d87a2) (w 0x23a43ad408580f6 0x1c540f987868307 0x544098812d00d2 0x1f0a096cc0f0296)) (q (w 0x3664061418f95fe 0x84c1cc881704fe 0x30e0e0835312aa 0x3c0c4802302d5) (w 0x144c225858d060e 0x4744658277169e 0x1aa428f85a31172 0x15c40b64023899a)))) (q (q (q (w 0x1f1a0b6c359185a 0x207400580c30046 0x198c06f4023902a 0x30e01182d1103a) (w 0x37e64580550a2d 0x1ec06f88d10485 0x133435488e90166 0xf444c440b38eb6)) (q (w 0x5bc23e84cf0d9e 0x96413d80b507c2 0x194c252867d0c5e 0x97c4688a390166) (w 0x1d6c1d88a890f6a 0x31ec5d082a30ab6 0xddc54386310856 0x205c3ef8d991bde))) (q (q (w 0x198c354881f183e 0x74c0b6800b0286 0x4140be8bb68167 0x136c0a78151156e) (w 0x2d600584cd0d52 0x30c01180b305a1 0x1d7c0074023903a 0x17bc3e3889311ea)) (q (w 0xb440058519099a 0x374c17a84008167 0x1aa400587c70a3e 0x13bc1d140c38166) (w 0x8a42ce83b102d6 0xf4423a88f50276 0x147c6e982f50a22 0x207440b87c71152))))) (q (q (q (q (w 0xe4426686a91042 0x1834059800b0186 0x197a059c0b30dee 0x30e16782c70716) (w 0x1004645804d0c71 0x37c0248638809b 0x1f6a06fc04d0a2e 0xa8c16d8c2b0976)) (q (w 0x15402780490c72 0x133435483f90a2e 0x13e18b860d0016 0x2cc017c02f1029) (w 0x25e2082c8171042 0x234422983130d6e 0x122c09f80cd05de 0x50c26d84110826))) (q (q (w 0x13b42ad89990762 0x205c30684cd0a32 0xf4408287971042 0x1e4c28c85ef1a5e) (w 0x2c26686a905a2 0x33fc4ef40cd8166 0x3041bb81770856 0x152c20a8017129a)) (q (w 0x207424882290376 0x41600584cd0d52 0x100401b83d10c1a 0x207447387de82fb) (w 0x3040738d9a8313 0x277c1bb854b029e 0x20740cfc5c30376 0x5f428b81ab8256)))) (q (q (q (w 0x2cc354800b099a 0x5da0bec821102e 0xddc4a68ab700d2 0x133435481bb033e) (w 0x115c40e84910016 0x208430680b302fa 0x5de06686f7102e 0x28520bec1110a11)) (q (w 0x1aa4061804d01be 0x13618b800b099a 0x11d4188838b14c9 0x7e428b831505ae) (w 0x13c007813f024a 0x1334354817d009a 0xc5c37b80b30286 0x207400580cd02ee))) (q (q (w 0x205c41080cd0dee 0x2c02987c6809b 0x4fc4678432809f 0x2a7c28d805902e2) (w 0x62402740598016 0x133428d8b4f00b2 0x1aa4538851505a2 0x2d3c0c6804d0016)) (q (w 0x1334354804d0a36 0x54c179404d8016 0x13e005804d0a3e 0x41202cc1cd02d9) (w 0x145c1e8841500c2 0x205c3e384910356 0x29bc26686a91042 0x2074027800b009a)))))) (q (q (q (q (q (w 0x2ce28f82f2809f 0x1345378d0b009d 0x153c007404f8016 0x27a420481530866) (w 0x13d402785190bde 0x13e005804d099a 0x29a061cdc90825 0xc5c23340a78426)) (q (w 0x3c10c8c3c819b 0x23a43608b1f05de 0x23442ef8b990bce 0x1aa4026804f02a6) (w 0x2052026c00b099a 0x233c55c40238046 0x146c1ed8171115e 0x15c011404f953e))) (q (q (w 0x52a011c00b009a 0x1bd402640df81ce 0x4fe0c487c6820b 0x29a011c1050045) (w 0x7044e1837b06fe 0x205c40a8353014f 0x29bc02686f5020b 0x5b6011881d0016)) (q (w 0x22422781e902d5 0x10cc00789b10636 0x232c4418b430a26 0x147c68285a3023a) (w 0x254a0b8c6f5099a 0x19341868225076a 0x9641768b1e82ef 0xe640b7827b12a6)))) (q (q (q (w 0x1334354817706f2 0x1a5c18641778dea 0x7d4632825b0626 0x3664318842b02ee) (w 0x1643ef8def06ee 0x1bd440b88150ce6 0x29bc026816d02e2 0x8e40e800b0046)) (q (w 0x5b61268985197d 0x8e02686f30045 0xb407f81db1bb5 0x13bc32e8a9515be) (w 0x3c08d807f0d86 0x2d3c13b85110276 0xb635484cd0a3e 0x208440b89dd0f69))) (q (q (w 0x414016838b0142 0x144409d800f07a2 0x8c266851f169e 0x1aa40058dd3193a) (w 0xb60058053103a 0x524073855b0191 0x145c09585c3029a 0xf446578da901ba)) (q (w 0x256405f849100e6 0x208440b87c7103e 0x2814354800b099a 0x136016881d0046) (w 0x146c286804f027d 0x1334354802d009a 0x46c239402d8016 0x2c28f82f3009b))))) (q (q (q (q (w 0x2b43e3402d805a 0x2074011802d1042 0x39c0988736805b 0x1cc5c587ad029e) (w 0x1334354890080ff 0x8a050c7c70016 0x15c050881702b2 0xb640e800b005a)) (q (w 0x2fe28d8b4f0319 0x1ed410f847f1b99 0x1f7c09d800f0822 0x2d3c1e883b103aa) (w 0x168c6e280590a22 0x1f1c08c851f1ba6 0xb400586a9099a 0x1d92064c0230c42))) (q (q (w 0x3b405a40dd8e4e 0x1cc0dd81150002 0xb406480230c42 0x1aa405f40b5902e) (w 0xdfc0b740bf899a 0x1dbc54c839d0736 0xddc5438def0856 0x2fc05a40c99b32)) (q (w 0xb640e802d0016 0x1cc1d882f70299 0x4ac01180a11bea 0xb469783d10f26) (w 0x145440b800b0d52 0x5aa011c00b005a 0x2692016c5570f46 0x35743ea40a18376)))) (q (q (q (w 0x29fa05ac7d10f92 0x41440e40bf91d2 0x3b620280230b6e 0x8c2db8a2d1039) (w 0x23c09080d8820b 0x6fc0da87b50fbe 0x22a4248851f020a 0x2c40e88210f8e)) (q (w 0x8c2dd85bd0b6e 0xb2082c0ed0722 0x147c0d78bfd011e 0x163c050881c805b) (w 0x414050c0230b6e 0xf82076c0ed0dea 0x270c1bf837b0426 0x2acc3f0410586a6))) (q (q (w 0x4c40a24105820a 0x6ec0a8814f01ce 0x147c08e8b428237 0x28405a413f899a) (w 0x3b409f85b70b1e 0x8c2de85bb0866 0x16ec21985550016 0x2c07680230b7a)) (q (w 0x6d406687c28143 0x4fc2c787d512c6 0x8c2de85bb0866 0x286050800b01da) (w 0x6ec011858f1349 0x10cc2aa80a1016b 0x2c01185bd0b76 0x8c2db881d01da))))))) (q (q (w 0x156c25687ec8143 0x258c2e88ab30faa 0x16f42dd858f0016 0x22cc68c40cd8046) (w 0x147c01185bd099a 0x156c69940ed8016 0x3b43f684910b9a 0x16f400584cd0a3e)) (w 0x163c06681b50b76 0x66c7c70046 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123703179010133),(2,66527433515093),(3,220453289377796),(4,140203840405625),(5,17114497145),(6,2040039),(8,5756068744874883883033),(10,238718269719232517),(12,25388807397082652425232390),(15,123709421060289),(16,12953264180),(17,140202632470649),(18,84121834545192),(19,508960089106292796),(20,1148544363044741160),(22,4361245482858188488694122246635553),(23,864753255761485849),(24,1017930077441392789),(25,801735851965055028),(26,869295893689450548),(29,72544072527512888808996904),(31,88253540411941717050294276),(35,557138910629564697202163515527),(38,972895731307454597),(39,9408807868623234850973),(40,131957301747901),(41,14295834777),(43,16174981321),(44,6510092317),(49,4169432578455213776903),(50,7379269653164534194229),(53,982955827027461095863823540265),(55,328798508603850769),(58,2576145823130181102813050780991534),(61,79723788034088),(62,16711688289),(63,257516918307110920267007000601),(64,110510113611816),(66,80274080735272),(67,124255820537941),(68,84121834528808),(69,9076816018191838306356),(70,110510717607976),(71,84122371432488),(72,508942495577874457),(73,110510650499112),(74,110511187370024),(75,2040001),(76,58337681405931762861875240),(77,68009936535594184767217704),(78,846779546632224820),(80,1148536110600233000),(81,69823768099481484590203084),(83,436889300391919669),(85,4685941398223551012902),(86,508960087763918873),(87,27204041017111690512547879),(88,117269936793993214347771920),(89,8523395679382884524164),(90,77077876405928437320589337),(91,14295441480),(92,8456503360),(93,468425493705203782),(94,25692330236676303277309956),(95,8117549295362765340820),(96,62128917159968),(97,119989724848320537444950034),(98,53332018692116),(99,7859182271294428389428),(100,436889300391764000),(102,77077876405928437320589336),(104,27203967239142594794635270),(105,14610330262619317436489),(106,16711950550),(107,132506655056079),(108,534855084593270836368252141700),(109,27808430036345073612931076),(110,2662677),(111,238708374114582547),(112,436896997912944672),(113,477901681466873214311259185239),(117,1085494518890553545),(120,46733270949913),(122,7416460413525398192144),(125,105565801275548),(126,8523224521154017427496),(127,65289115531151080688779397),(128,41210449345224118584502896648593309712),(130,475416126771642726550044319776),(132,84122639949876),(134,86321663098932),(135,972894630990553235),(136,117107988783156),(138,436889298781020164),(140,4295393304),(141,29319919518907465856131080),(142,117108257234996),(143,66497856775238581174181940),(144,8043753310768690602117),(145,66498779175494311507755060),(146,117107988668468),(147,508942495577874464),(148,8892371076208741384232),(150,22065294523412635845861396),(151,88859885128365020432351272),(154,152460957053539787165162395666287140421636),(155,1787980734951661572),(156,34155733464305881229557785),(159,968391031631585332),(160,1013427026496037017),(169,127007888285736),(170,508960089911402521),(171,72544072527512889412976680),(172,436889299586457625),(173,116554742816833),(174,27203708975707365537128454),(175,8188035117),(182,4132476039363457146933),(183,224854490456110),(185,4169378539656859467798),(186,828753601908244520),(189,50582702825532),(191,69821203193877),(192,8523489359),(193,66498963827611773672071220),(194,418870503634346005),(195,59377990410260),(198,968391031362994228),(199,5756068751470611333140),(200,544751652071309446774061629493),(201,33854018585813373099032620),(202,1143967637840781344),(203,1769943793702109224),(205,8523620437),(207,4169401049957944991766),(211,571996308197160840768966041734),(212,3800421137436625084476),(214,3579060203603771228201),(225,14361501719),(228,35736879603729),(231,279805884750227054974030282805),(235,2292167330180651051614044942417938),(251,132506654711848),(253,123155503390753),(256,123154966519841),(257,40878142403238241520247975905333608473),(259,774709854475821097),(261,900803494196871191),(263,3837386660635610390535),(264,2140029502325107515398),(265,35737685041184),(266,56221839806623085169639464),(267,127005338427432),(268,127004801294376),(269,9076838540037728886919),(270,69825834000437),(272,126455515504777),(273,1116998273119723561),(275,255031667983396377978766172164),(276,4169432588350818664516),(284,101716705189928),(285,116554742702105),(286,959370085729984564),(287,6789194543930004275240),(288,828759099600830504),(289,792724804889280552),(292,828759099466383400),(296,4685981958661636620372),(299,65287787225962336526418065),(304,53332421345312),(307,131954817900625),(308,1121517267924459716),(312,594282855829226870262306340917),(314,1067454278367510568),(315,9408875425917187055816),(320,38386789261939053112442908),(321,572014334193311791),(322,468430990793498671),(323,50581561843748),(326,4169432591650964299855),(330,3579060206353288601625),(331,30830781591473526803578884),(333,76775645023134608787054738),(339,4685909895569301995545),(341,2271852729299684337516471925555249),(345,846777896962129972),(346,16175079550),(353,68010268676076049458667560),(355,106114751782952),(356,132503030849576),(359,106114751766568),(362,959382182840967301),(364,72845455256526777952116878),(365,106114751537192),(366,132504104607784),(367,132503030603816),(373,572024230469156911),(374,12550823988),(375,12013690932),(376,9224480046622017282195),(378,65289927318514504312086568),(388,828760198978109492),(391,69826572197905),(393,846774597487591476),(394,846777896022474804),(395,106115287646248),(396,4685981962510329921594),(397,986407079945412756),(398,4685945929314257789010),(399,29139474259987),(400,9187446908949172985908),(402,1121531561642565672),(404,136901614051368),(405,864792843481686057),(406,4685941398223551012872),(407,4132489554010965655568),(409,140203907670151),(410,39034340671495),(412,97926828689894800309157892),(414,136903627808952),(416,69823350931503),(419,17114603584),(422,69825901289551),(424,35738289086493),(426,35737148006417),(429,15033163863),(433,85772108210197),(434,103916399468596),(435,106115557081245),(436,8117540287063797211188),(437,17046446165),(438,106115556941876),(439,382835107062423557),(440,103915527053364),(441,136901613223976),(443,6510305312),(446,1819524072808636460),(448,69825901109295),(453,140200686117036),(464,124257967702056),(466,75263749797780328735481897),(467,1787969185918410761),(468,1148554808673902632),(469,136903627317288),(470,74356907868130568133746823),(474,9076883578784056729640),(479,14942277077601376845828),(481,16710942784),(485,1121506265894813760),(498,21103725755664602350500046195415957548),(501,1121514518205702184),(506,36876001039406278252265522),(507,67073766473773),(509,8707709969686982205492),(511,16711950462),(513,8523620411),(515,4095438417333848432646),(517,4464440855001540362265),(519,3505273228957730586668),(523,1148550411163795520),(525,972894631594459229),(527,64382863906313925882445969),(531,47832312815641),(532,2039910),(533,224306412503116),(536,1724197957021556774354005340258329),(540,1013428677709635731),(542,75263565276291449651372073),(544,3837341644433029365768),(546,69823350874137),(547,9408843900169972523205),(548,25692736177649662017519660),(553,18777455033915313796304622396339535881),(554,9372026980363044241609),(556,53332153008153),(559,8523472967),(560,38387896246746154290192452),(561,69826572509281),(564,572019280922140745),(565,2619698892536864374823),(566,9187487476534352683215),(567,39881302538514758910074640578492137525),(568,968391028141760564),(569,972895731307413637),(572,75264487681060677701009460),(579,240187571441019951737509085201),(586,4169450606597618802705),(590,123709354025161),(592,119860794826897),(598,66498963827611773672071321),(604,76775645023134608787054745),(606,130857387475110),(613,14757823148216879308818),(619,968358042658717828),(620,1040455223679312073),(626,628941248031092350388593606804),(628,8006846298077017702452),(632,1085486271211053192),(635,15101075582),(636,2576143351179295940261280410353708),(638,7969952822025031721012),(641,828760198239789108),(643,1121513415471693864),(647,999917878962077846),(649,689132116713570344),(650,123709488275657),(661,65288783381671362860073000),(666,8486331026406911295528),(668,33853465129440271045009424),(669,3959857172),(670,14647178713120658104329),(671,1144046810798473288),(673,53882311630898),(674,51683154108442),(675,7933059331129169125523),(676,29140413816857),(677,62128917176352),(680,8892344071655152361618),(681,572019281593180192),(684,8523224521153279221800),(688,572010485097168925),(690,4685977453959947206716),(692,58337459990946486665592924),(694,436896998315434013),(698,468396903785209861),(702,1112490274037334068),(704,14295834736),(709,7969952822025635733657),(712,224308895670348),(718,84122438541352),(724,4685981958661636341798),(732,140202833862860),(737,328791911534084101),(739,2109610787862814789968349610188870),(748,508960090381426753),(752,8523620417),(753,117661972242536),(767,1013428127953821748),(768,34155475169369098644045873),(773,5704917069),(787,62128917159996),(788,980486898678163469707078221865),(789,1639371843255623733),(790,279803768650386852709147295769),(792,117108525670452),(803,110621398517234025747955790),(804,171520924371698959144977193805692927156242),(805,1085453832127152168),(807,972894631258988697),(812,314462462050491363246976794649),(825,83569393803297),(827,414377898519330841),(829,67626139557933),(841,53332622925856),(847,67075779764269),(855,4501514517922796085256),(863,572019281996030039),(866,1148555359436816562),(867,9076811514592278274198),(880,1022420481855488052),(881,1022418281489924148),(883,66498890031595289398247476),(901,213856219611140),(903,218254266122244),(904,217707194990636),(906,222652312633348),(908,4169455102501000265774),(910,292763115857453076),(913,572019279445434393),(916,4501514521223411597357),(918,69521204585161854402232454),(919,302091525060802150126246600750),(922,3252517),(928,136904297865281),(930,213861052039244),(931,216060075294796),(933,222105241501740),(934,224854020571180),(937,2271751207637107473949635981131780),(940,5704687645),(944,3252549),(945,3318085),(948,16711950400),(949,3318087),(950,72544293924463971663061140),(951,222657145061452),(952,26643054691),(953,217709342736460),(955,3431477246563149266988),(958,4132561606655657492524),(960,3318109),(965,18135842856281025699545094),(968,35737685065757),(971,117107988676660),(976,436895898468360217),(980,85770430324789),(981,14647106647829904506884),(982,238713322386694149),(992,9371594577066536345673),(1003,977347095474798616),(1006,123709756711113),(1011,18611301549299293467516058235602255888),(1019,16711688318),(1021,2109568691251464584298080327868434),(1024,14227873885),(1027,3800421132488487018521),(1028,106115557081140),(1030,1121532113009246400),(1031,864776896872185889),(1033,1013430326977044532),(1049,69823350775825),(1055,3579091728801565245449),(1056,8302025742199402209332),(1069,17046536284),(1077,131956831363177),(1078,8523595838),(1081,62128111853641),(1082,69824827367446),(1084,108313439240333),(1085,53332152991769),(1090,130857387319462),(1092,66498963579883003948712076),(1093,51682885394454),(1094,117661972242528),(1095,8117540287063797244038),(1096,508942496047505425),(1098,7859141735599247138868),(1100,8523579452),(1103,508960090381426717),(1104,968391031362986036),(1105,29319919442335276604948512),(1106,106115288473640),(1108,101709120864280),(1111,968384434159108228),(1112,1013428127148482695),(1113,121510330744989),(1116,990910129816936500),(1117,16712081534),(1120,3320765255823988736044),(1122,959370087072161844),(1124,990910679707459732),(1125,101715093651496),(1128,11073388584),(1134,118207768879236),(1136,69825498578969),(1137,53332153073696),(1138,67076719288349),(1140,119861063303365),(1141,50581561843732),(1142,990910679572783237),(1144,828752501658509364),(1145,972894631594893460),(1146,117108257235078),(1149,972891882211803145),(1153,131956563648708),(1155,136901613223960),(1157,1121512863904202816),(1159,67075913981981),(1160,124259109773476),(1162,1121518367771648213),(1163,436884901539848217),(1164,53332622876737),(1165,33854018585810625662386222),(1166,222657480679500),(1167,69823350833177),(1168,1143964886913949716),(1169,436884899660742676),(1170,95668719894569),(1171,3320792278522472734724),(1172,131956563607748),(1173,1112492474402897972),(1174,12684574828),(1175,572010484829143110),(1181,1013430876733325513),(1182,3320765255824928448516),(1183,117110337478708),(1184,8523710556),(1186,972894630654926900),(1189,6174695484),(1190,508960090381426720),(1191,436884902144024601),(1192,1121531561642238004),(1193,140204578291884),(1194,35737685065760),(1198,436896997510029337),(1199,4169292949822187552793),(1200,47833118089224),(1201,508960090515644448),(1204,15905800284),(1205,124255820791900),(1206,67626139820052),(1208,1017930623573082164),(1211,69825498677313),(1213,382843355278901268),(1214,132506319167540),(1215,33854018585804027250196524),(1217,8187912261),(1218,4132561614353581309996),(1219,572019281996005441),(1222,16711688288),(1223,382835108740366361),(1226,69825297104947),(1227,436900846605959197),(1229,53332622876704),(1231,47833118089236),(1233,69823350931488),(1236,1121531561441304760),(1241,35737349365785),(1243,950360687451996212),(1244,6510272541),(1245,9076811516241478590614),(1246,1121531560635859097),(1247,8523538497),(1248,67077793030189),(1250,5030572429836928538156678476079157),(1251,69825498456117),(1255,79172421034033),(1256,47834460495901),(1257,17114800192),(1258,572013783363952665),(1259,572013783363952662),(1261,4058752127208035762198),(1265,572024230469492830),(1267,66497856833787026402869393),(1269,6107619353),(1270,132506654711860),(1271,8117346605888185802900),(1272,38387490413869084560539692),(1273,4685981958661636407358),(1274,4021858611570007154696),(1275,8523726942),(1276,136902151184436),(1277,40878588655868438485289975538365308936),(1278,572009384579162156),(1279,463922444504735766),(1280,69824693108765),(1284,8523538494),(1285,1108012517093875847),(1286,2474706539524364112119894490103829),(1287,69826572509278),(1288,572014332582895624),(1289,8523096087),(1291,4169432575156343152648),(1293,17046183999),(1296,4058752127208035786790),(1298,270245117720600596),(1299,4685603612856791769096),(1300,69825498636335),(1303,8523726910),(1304,10469515325),(1305,34156176199688195116933124),(1307,238718270792998917),(1308,842263300809064500),(1309,4462657519994195737160312458649670),(1312,31131979875570177766735876),(1313,8302025744948517314766),(1316,508942496047636512),(1318,50583642480660),(1320,46731391868947),(1321,140202699579596),(1322,468430992672219143),(1324,8523595835),(1326,328785314934104086),(1327,53332018855968),(1328,7969952820925855989812),(1329,6174498869),(1331,69827176046639),(1333,33852284393686771224117264),(1334,33853243727977340482420752),(1337,6174416941),(1340,882806693041438772),(1341,314465183056012789434441646124),(1342,130857387614409),(1343,990910129817288852),(1344,3837283095438648746009),(1345,572024229395554336),(1346,69823350923296),(1347,4362559520),(1349,508960090515644441),(1353,69826370846779),(1356,1819489987478298665),(1357,12684615772),(1359,1148536116775346377),(1360,4990007617582904262690735348285575),(1361,4685936907269448351788),(1363,113261375807631),(1364,8523368657784785150088),(1366,1121517267924459668),(1367,427876601364160520),(1368,2693517401725474119684),(1369,53332622442525),(1372,981902929958609095),(1374,7969925795479599325320),(1378,7248248883),(1381,391853301903335431),(1382,4132561604457372418052),(1383,53331683188765),(1384,468430991934496847),(1388,508960090381066257),(1389,67077457584181),(1392,508960090515800137),(1395,8523620381),(1396,1008927827197304988),(1400,572019281996005438),(1401,7969822190145161560199),(1402,16577495204),(1405,53332153073729),(1406,15839584420),(1407,53329870954516),(1408,9076770979996407218326),(1409,1013430876733251732),(1411,572019281391935567),(1412,1463717709329129476),(1415,120960709206217),(1416,136903627710648),(1418,4169432575156343218193),(1420,508960089374793760),(1425,53331682893849),(1427,29139004497942),(1429,8117540287063193264261),(1430,67074571878445),(1431,8302034753247350358097),(1436,129756667912356),(1437,9076770979996205965462),(1438,1013431426824708302),(1441,972894631594926228),(1442,69825498677273),(1444,572014332448677958),(1446,1013428677710028948),(1447,9076798002144061571207),(1453,1013427027636887700),(1454,15053047614039738908716),(1456,69826572509246),(1457,69823350931481),(1463,131957301805245),(1464,9076798003793396162695),(1466,62871706577752443885592712),(1467,4464472393944773500953),(1471,8892344072204908527752),(1476,463918595274121235),(1477,328785314934104084),(1478,3763397025106856566790),(1481,121504558489625),(1487,4501514517922796085318),(1490,123709689569481),(1492,69825498357789),(1493,67076383744045),(1494,53332622778385),(1495,51682885648409),(1496,29140413947945),(1498,14832099388),(1500,4362584093),(1501,105561639804953),(1503,118211795820692),(1507,69826371133527),(1516,123314270987379752888311884),(1518,8302007728900605714580),(1519,8302007727800892760212),(1520,4058752127208774099017),(1524,463918595878494230),(1527,67075914219597),(1539,508963937866604583),(1540,999917878961823879),(1541,999917878961578119),(1542,69826371051545),(1545,123709689569425),(1546,1022438075987951764),(1547,53332622811168),(1548,9076811514592278274183),(1549,1819479540909793286),(1551,126457259958377),(1554,31435023117832310478807061),(1556,18135842874295424141901830),(1558,53332622712861),(1561,29017651170518961356374044),(1564,468430990793383983),(1565,218254736023556),(1567,64987179116064012466552977),(1569,1013427028241227924),(1574,463922444504735795),(1575,69824827506713),(1576,963883583378350217),(1578,1108016365720846471),(1579,51682885550105),(1580,67076719624269),(1585,76774611649632621593542664),(1588,4169428079254102941764),(1593,38386900036986235108270105),(1596,436895897461628953),(1598,4501505510174121058354),(1601,7248502869),(1602,391853304118059033),(1604,3837251556495415607321),(1606,10469777441),(1607,8523710524),(1608,31435871780660139847262217),(1609,38387490413872933992087596),(1615,69826572509249),(1617,3959857188),(1618,572024229798355023),(1622,69826370871355),(1625,3837283095438514528281),(1627,3837206520499544596488),(1628,59379735519302),(1630,3837161480654375944197),(1631,7248240693),(1633,1080933736470208537),(1636,549501284328996941),(1642,1787975784867209222),(1644,391835709247488007),(1646,314473646237780409834954768428),(1647,572019282062991408),(1652,6107603004),(1654,3837242545447534395399),(1655,490925348289355796),(1656,17114603632),(1657,109959283810345),(1658,69826371108911),(1660,97926828689898649003040838),(1662,17114341472),(1664,1842001386330562566),(1665,7248289851),(1666,8523368657784918974599),(1669,131954818097257),(1672,1837521980522872908),(1674,572019281995948105),(1675,1143976434672001097),(1677,972891882211803271),(1680,217707664891948),(1681,4058752127208035393543),(1682,391853302507347993),(1683,571992890830880815),(1685,328785314732777492),(1688,427888698072670233),(1695,105562780213273),(1696,9076811512392852299977),(1697,69827176570927),(1701,999917878962077875),(1703,4685981958111478079561),(1705,572013783632502857),(1709,32946770778245046251143196),(1710,508960090515644481),(1716,1013427027301343385),(1717,1013430327111753876),(1718,436896997912944662),(1723,3136275284443231625238),(1725,572019281593180185),(1726,9187469457737461080260),(1727,68312426258419626032734356),(1729,4169401060405856100425),(1732,67625804152854),(1733,69822545502228),(1737,1769943792292634630),(1740,53331481927712),(1746,463924093772177430),(1751,59927746158624),(1756,68010268667072701447536797),(1762,65289853518005416600772660),(1764,1787969185918369801),(1765,314470926228486768960565788716),(1767,123710025162956),(1768,8523726871),(1771,436899746759057437),(1774,1121518367436087494),(1777,572010484694515741),(1779,8523395679932775022742),(1780,117108525670534),(1785,213859374194732),(1786,4464440867097980248089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0c318836d083d 0x156c05f40ed8f5e 0x2fe5c585d101ca 0x41205ac0b50199) (w 0x17442ad8435095a 0x16f42dd84330b1e 0xe72066c00b0046 0x1f22082c3531532)) (q (w 0x1e543158105019a 0x198c21a87450ede 0x16f42dd8433016a 0x17442af85d50902) (w 0x1bd4011858f0142 0x2a9c16c40cd816a 0x45c0c8888904a6 0x1f8425780a50b12))) (q (q (w 0x2eb40da81c10f6e 0x2962c781af0866 0x29605281fb0f91 0x133428f858b1919) (w 0x16f42dd84330016 0x1bd405241058046 0x16ec05a85b7019a 0x29600580230b7a)) (q (w 0x156c2b881830f85 0x29409f858f0ba2 0x8c2de85bb0866 0x3b43e440b58016) (w 0x6bc0fd81bf036a 0x2c052813f016a 0x16f42dd84330b6e 0x6ec05f40a58046)))) (q (q (q (w 0x16f42c7800b014a 0x207405080230b76 0x205c050c0230b6e 0x193c55987e2814b) (w 0x16f42dd84330b1e 0x2c28f80a10046 0x63a05ac00b00a6 0x2c3c5df858901ca)) (q (w 0x8c2de85bb0866 0x2c05080b50f96 0x2fe0e0880e816b 0x2c0420e8049001d) (w 0x12ac02785470242 0x146c1dd87af0f86 0x4143e581bf036a 0x10cc354800b016a))) (q (q (w 0x28401185bd0b76 0x22bc5748aa08093 0x251427586310f2e 0x146c45083bb1686) (w 0x1aa4024813f0f96 0x10cc2db800b099a 0x28401185bd0b76 0x39447d81508093)) (q (w 0x17542ad847f09e6 0x146c024858f0ba2 0x16f42dd84330776 0x6ec052800b0046) (w 0x8c2db881d0092 0x2132024c8250047 0x12442a9802314be 0x21240cd88648143))))) (q (q (q (q (w 0x122050c0230142 0x168442140a58b42 0x28441b899b0046 0x2d60f8831e8143) (w 0x20dc4218de30fc5 0x124c240832e819b 0x198c05285d50ba2 0x62c0b040a58142)) (q (w 0x21b41bc88dd0132 0x27c2f08829114a 0x23c0ec82df0196 0x175423f84930f76) (w 0x12405287cd0b42 0x27e40b823b0142 0x1f940118ba91099 0x27c066809f014a))) (q (q (w 0x2860e0809f8046 0x99c40a82dd0ad1 0x6bc45485a10b9a 0x28404f856b0092) (w 0x27e40c809f0376 0x122050c5e10091 0x178440a40a58336 0x27c467a88c08197)) (q (w 0x1d8c1dc8460819b 0x328c3cd81ef130a 0x1ad41268cbf0c56 0x332076c55f0ade) (w 0x364c3b341058496 0x2af4219412187d2 0x9dc22341459572 0x210a0a4c51d001a)))) (q (q (q (w 0x163c0a4886512c6 0x7ec4e38269122a 0x1f7c55681170b8a 0xeec52987048293) (w 0x5842b8814882c3 0x17142ad891504d2 0xdec31641498722 0x5c64b1894f0b3e)) (q (w 0x22ec41181491001 0x30fa0a4c9c71046 0x52440e417783b2 0x5f664f87d48293) (w 0x60e40f8c9f1041 0x5241ff86f9001a 0x1bec40a41499046 0x62e54588268313))) (q (q (w 0x5720c7c35d1449 0x290a0aec3d507ba 0x372a0d5c5b10b6a 0x52440a41bf8c7e) (w 0x20520a4c823012e 0xd7438841cb812e 0x12142eb41d18696 0x130c51b86cd1466)) (q (w 0x138c27386890d02 0x8ba0eac1bb01ee 0xecc4c241d994d6 0x138c27386cd0986) (w 0x1a2451b8acc83bf 0x3dc27184e70d9a 0x22620f1c0f712da 0x42c2ce41e986a6)))))) (q (q (q (q (q (w 0x23742ce80fe8217 0x8ba07fc52b0276 0x11aa0f9c20d0506 0x3dc40c41f5995a) (w 0x16d459e81aa83f3 0x3c09e8b3a8357 0x7a60f4882483fb 0x7fe0a488230396)) (q (w 0x1bbc40e85d90395 0x208c0a481ff1042 0xfac40a4205902e 0x814411814903d2) (w 0x37740b084ea83d3 0x149c377804f1166 0x13e2668a9f0de2 0x206402789170fbd))) (q (q (w 0x1f1c377881d18f2 0x208c10281e913a6 0x37a42368d1a809f 0x1bf419541619166) (w 0x2d1441241e99622 0x2efc29381608413 0x1f1a0b0cb0f0782 0x7a440e42098412)) (q (w 0x81441181490412 0xe4421e41e9809e 0x39457f87e08413 0x1bc42e28bbf02c2) (w 0x5840ea890a82c3 0x58620288210dae 0x20b20eac6f10f91 0x7540b086ef0de2)))) (q (q (q (w 0x52402781e90412 0x2092027c823040a 0x72c2148821193e 0x49e0e081268293) (w 0x207441083ab0396 0x208c02781490dde 0x9041108248809f 0x13c37681fe8293)) (q (w 0x17c676404f9046 0xac0c8416187ce 0x9c41e685e91afe 0x52a015cde9001e) (w 0x2b2c6b6842b1a02 0x37244b041918266 0x16ac0a580e70ee6 0x34841cc41e98b4a))) (q (q (w 0x10546e4839d056e 0x22646ad86ce83ff 0x279c1c542058d6a 0x3f41b34209873e) (w 0x18ca07ec2db0132 0x83612485e5059e 0x206a10fc13313fd 0x375c40a4221809e)) (q (w 0x20842488571012e 0x209a112c7df1046 0x166c4118097185a 0x13c11288390fc6) (w 0x25c41a4225903a 0x8ce05b87c68457 0x274c0cac5710329 0x8de02981d4846b))))) (q (q (q (q (w 0x8de11b80971051 0x267a11ac2351045 0xca43e3423b81de 0xea43e642459352) (w 0x1a8420287d7048a 0x8d411d856d1046 0x20841af8a488477 0x89411a81950476)) (q (w 0x8dc41141958442 0x208435f822b13a2 0x6540e381cd0786 0x1f7c11082251046) (w 0x72c4114195903a 0x8961d4822a839b 0x208a115cc9f07fd 0x206c0e681950e82))) (q (q (w 0x353c40b4195809e 0x1a644814235903a 0x14cc1e084251afa 0x8ee59583a4846f) (w 0x3442b8d7b1079 0x8d611082351046 0xf046be85891251 0x14cc192868d0d1e)) (q (w 0x8d421486bf105a 0x8d61108823032a 0x2a2c122c59b0441 0x91c3788842848f) (w 0x9140c58823046a 0x1cb41f788b28317 0x43c04682370842 0x236299800d0782)))) (q (q (q (w 0x208c0ca804f0316 0x20b4378885c821f 0x43e4118235021e 0x20e458c859502e1) (w 0x62e08781d3009e 0x2c640c5869302e1 0x13c08781d31072 0x20f20c5c59b02e3)) (q (w 0x5c4411800d0322 0x74c0c586930c4e 0x75a0c8c10f06a6 0x258c105892301ce) (w 0x50c0b8818b0322 0x13c046810f03a6 0x7a20b8c1951046 0x43c027884f0266))) (q (q (w 0x37c0ff418b82e2 0xd4c0c5848b0266 0x13c42783d9021e 0x340b888570c22) (w 0x43c0a181fb1046 0x215a06fc1711076 0x213c411800d043e 0x5c441d80df009e)) (q (w 0x208c0ca804f011a 0x6ec09c40df9042 0x208440e80df0442 0x13c1ad881a81bf) (w 0x353c0ea87d8821f 0x357409cc00d0fa6 0x207440d810f0fae 0x208c29b84db009e))))))) (q (q (q (q (q (q (w 0x89409c417181be 0x209a09cc3c31a9e 0x205a04bc139012e 0x206c41180971aba) (w 0x43c02780df103a 0x654411808d02e2 0x49c0e6408d809e 0x236410881d011a)) (q (w 0xffa04bc8230ed2 0x23404b835316c6 0xca40a040979046 0x65441180970f8e) (w 0x34542144097811a 0x1bf4377883481bf 0x13c40d881701be 0x25c0488823011a))) (q (q (w 0x17944f7820681bf 0x1614276869911da 0x45c0ee82710a5e 0x5f437787d8821f) (w 0x161408741278396 0x72c1c88429024e 0x234411809701be 0x8ec04b40df832a)) (q (w 0x1614411852f01be 0x2364108195011a 0x206204bc59b1231 0x207440d8097011a) (w 0x882027c1cd009e 0x13a046c1cd137e 0x13e046882307fe 0x209204bc057102d)))) (q (q (q (w 0x13c41186ed011a 0x236376853e809f 0x17ea06fc3410f15 0x11419c410f8512) (w 0x20946bd8820824f 0x5c669882508273 0x4e63e381391039 0x18a2021c0430241)) (q (w 0x18f435d8a371876 0x1b7c36e899514b2 0x35dc0bec1a10346 0x6460778d2a8317) (w 0x1fc098863d0241 0x49c116407f9ba2 0x1d2c17e87630e2a 0x13c3108a630da2))) (q (q (w 0xaa465b82ea8243 0x8c0e1819e824f 0xa520cac04f0272 0x8c4298d9901c2) (w 0x6540dd804f0272 0x13c011881a81c3 0x386070881c8273 0x6561e9848316ed)) (q (w 0x360a070c0e10f8d 0x5c493419f8abe 0xa5a0d0c415002f 0x52c0a780e700c2) (w 0x1aac40f41c38b86 0x70c02181508397 0x114a021c483081a 0x15e42b38b0107a2))))) (q (q (q (q (w 0x24840e582e90256 0xd7c2a48b2702a2 0x136c027861b01de 0x52c1d387108387) (w 0x1f7a0e6c53b02a2 0x27040e680e517be 0x70c26686b51a86 0x11a0e1c8250a32)) (q (w 0xb6c4478c1900f6 0x161426685190f6a 0x6dc0d881cb0fbe 0x6e40e181af102a) (w 0x73203dc81b0386 0x38403d8d4303f2 0x6c641286b51382 0x1d441608cdf0861))) (q (q (w 0x186c07b853b032e 0x206402786b51382 0x6c403d81b71a86 0x6c40dc86b501c2) (w 0x28c3f5407b904a 0x35ac46485850b06 0x2132051c519099a 0x3dc07780a300fe)) (q (w 0x186c5c5814f01ca 0x48203fc073009e 0x53407280e70836 0x133426d80730b86) (w 0x1ad409389c102fa 0x38428c807f00e6 0x2094027861b00f6 0x8b417d85428147)))) (q (q (q (w 0x1e0419c80450af6 0x1d2c3b087710e1e 0x1cc027861b0e22 0x67419b404581ce) (w 0xd2c1738a59070a 0x11409041978d6a 0x186c03986af1382 0x65c022c0e7009e)) (q (w 0x62c0be85c3029a 0x1ad40c881270243 0x13c30d80e10b8a 0x32f461d417d80e6) (w 0x62e0988711171a 0x7bc6038c3b01a5 0x62c154840b12be 0x14ec0d181990a8a))) (q (q (w 0x318c07b8873031e 0x1fc051817d109a 0x1cc027861b01c2 0x10c659407f80f6) (w 0x188c2f483b11bea 0x177c6518cbf03d6 0x1eb45c580f7008a 0x484428804f0c36)) (q (w 0x215435a8191024e 0x171403d807300fe 0x10e027861b01c2 0x1c54022c3dd0671) (w 0x283c0b88b6080f7 0x2f7203fc04f0c36 0x1fc41240a38a32 0x4e402180e10b8a)))))) (q (q (q (q (q (w 0x101403288248087 0x1a14648407f809e 0x10e03f804281a7 0x249c3b987ab0825) (w 0x486584833880ff 0x4cc4b080d317d1 0x4e657e881e81a7 0x61c182862303d6)) (q (w 0xc020b8c81506a6 0x1bdc017417d958a 0x482017c04301c2 0xbc4104043828e) (w 0x544509814c805f 0x486141812c81c3 0x27c44608285145d 0xd346a98b491b16))) (q (q (w 0x13c29d83d90c2a 0x3cc29e807e825b 0x354c5a4812d0ee6 0x2e241ec8615069a) (w 0x2934460407f809e 0x16444fb863d037e 0xfd20a3c53b0e9a 0x21b466e85af05ce)) (q (w 0x6fc4fb41878d6a 0x13740c3838513fa 0x270444c8c8f19d2 0x112434541878d6a) (w 0xbe466a877100c6 0x51c0c3834b03a2 0x21cc35a89c11a86 0xbe01787c680c7)))) (q (q (q (w 0x246a024c0491035 0x21b42af81810516 0x2d144708c5913ee 0x198c0c3c6b50b42) (w 0x20620c5c02f103a 0x87440a40a5814a 0x62e0c5802f0dfe 0x20aa0c7c6ff1029)) (q (w 0x13a0c8c8350046 0x6760c581998092 0x166c0dd883f029d 0x105a0d1c13310f6) (w 0xbc41281a30de6 0x1d4a0c5c19d0316 0xe7410980e706fe 0x170c03780610732))) (q (q (w 0x4cc4b081b9133e 0xbc331818b06a6 0x32140c5406f833a 0x332037c19d00de) (w 0x6ec2d083771b32 0x14ec0c5c6b5194a 0x30920cec06f1b16 0x6c62448d991306)) (q (w 0x6fe531855f02d9 0x5743b989270185 0x3dc6528bab0abe 0x1ad40d880e701e6) (w 0x6fc0c5804f0c2a 0x185435a81b1194a 0x1bc0ce80c3809e 0x2d20aec02f0cc6))))) (q (q (q (q (w 0x1d2c38887150e6a 0x1a40308d8b0a76 0xe1c51740b581c2 0x2d605a818b8c8a) (w 0xbc37f815d1039 0x1f84051882c82bb 0x3dc07780c31052 0x57441580b501ca)) (q (w 0x664037802f0cc6 0x6e4090891e8147 0x1bc051804f0c2a 0x1c546e48044816b) (w 0x1ea022c7110ec6 0x1143a5407b8ec6 0xe1c1cd40458c2a 0x13c30a80450506))) (q (q (w 0x3dc0dc8b63068a 0x2d8a061c0e701e6 0x28c05a80c3069e 0xce2051c19900de) (w 0x1ce4385876300c2 0x10420340618e62 0x1a245f085fb17d2 0x18540f883030d0e)) (q (w 0x17ea020c04f07b2 0xd743438be1080e 0x104c00e83050606 0xf6430a800100d2) (w 0x5f200ec04f0a76 0x104034c35d19de 0xf6429d801d00c2 0x13c5c48615000a)))) (q (q (q (w 0x11940878648803b 0x2fa44ed8685098e 0x2e241ec861513fe 0x3cc0218041809e) (w 0xf6433189d5003a 0x28c0278615000a 0x38200ec06f005e 0x74027804900e6)) (q (w 0x7cc20180448087 0x186027861500e6 0x1a2a051ca4103b1 0x17d42f986d90996) (w 0x1c3a882c5045e 0xb9c07b83dd1b26 0x39c0f980a30d7a 0x13c30a807301e6))) (q (q (w 0x3cc07b80608147 0x132c63e406181ce 0x1c1c28a591526 0x1e35e82e707ba) (w 0x4c452c8d010b21 0x1c5bb8df5086e 0x3cc07b814f008a 0x185403981f301ce)) (q (w 0x1ec3a54007809e 0x3dc039804f0c2a 0x37d2022c0e701e6 0x169c2d78b770a72) (w 0x1c0db8a590146 0x7cc022866300c2 0x1e027861500e6 0x1b6c36c81a5155d)))))))) (q (q (q (q (q (q (q (w 0x1d9434183390bea 0x8b412e8d0105fe 0x1c0f68c89041e 0x185403980f301ee) (w 0xd145b14007809e 0x7b41578c8880c3 0x7cc0038061008a 0x1e039804f0c2a)) (q (w 0x8c37f815910b9 0x13c003881b0322 0x2904152822e800f 0x1cc0278615008a) (w 0x2ac2022c0e701e6 0x3cc0038045068a 0x97456282fe800f 0x1c0f689f51912))) (q (q (w 0x1bc30a802f0086 0x1e00e8073009e 0x13c30a800500fd 0x740998040803b) (w 0xbc03780070cc6 0x172454240078f8e 0x32942af8a7b1182 0x614102401d8d6a)) (q (w 0x4b43b7801d06fa 0x2d246a988990702 0x185400283d9069a 0x171a00ec353009e) (w 0x27fc5f4894b0176 0x13c30a800507b2 0x1062e38c4c805f 0x141ec88eb0602)))) (q (q (q (w 0xa1a021c04f0c2a 0xf6400c8c290082 0x33c0278615000a 0x1042022c02f0086) (w 0x186244856f02f6 0x1be35a869f125d 0x354c096817f0409 0x13c30a8005069a)) (q (w 0x3b4531407b86a6 0x13fa03fc04f0c42 0x228c4bf845f1426 0x28a42cc8bc700fe) (w 0x28e0278621000a 0x14514807f0e95 0x230203fc04f0c42 0x1f9c0b6807103e6))) (q (q (w 0x1fc02786211692 0x354c1a68b490ede 0xf640278621000a 0x33e465c8bd880ff) (w 0xf6402780050efa 0x1f9a05ac74d0eca 0x1fc196806f00e2 0x146a9834d1692)) (q (w 0x161ec804f0c42 0x1c60a5803902a1 0x208203fc1b90cb1 0xfc4c74097812e) (w 0x1c5439c80f7017a 0x544038836f14a2 0xddc460403f81ee 0x152c6a189c10182))))) (q (q (q (q (w 0x1ad40c381bb0806 0x2dd2038c04f0092 0x2ee16d80930942 0x116205ec00b1099) (w 0x3402038c071000e 0x10ac5368d8b00ba 0x15bc50780cd0236 0x1684470840306ee)) (q (w 0x1ad465281bb168a 0x13c024800700e2 0x1c62b78d1080bb 0x3062cb8ad10ba9) (w 0x2eaa00ac88b0029 0x116402e40c38cf6 0x145440c405d800e 0x2ec0a240cd9036))) (q (q (w 0x1f7c3da84d90126 0x205440d8521103e 0x1d6401f81af036e 0x17440e8817019a) (w 0x27f44f1403f800e 0x183c5b08cc91382 0x2ee35a804f0c6e 0x2dfc1d881f112f5)) (q (w 0x38407b805b06de 0x148429d87110e6a 0x3dc034881b0316 0x208440e8817019a) (w 0x174003803f0176 0x223201fc04f0092 0x394032881d1886 0x1c541f183350c8e)))) (q (q (q (w 0x1d343a5845f0f4e 0xe1c62b801507ee 0x1a2425f84c9070a 0x1ad46278a090b5a) (w 0x3b6027813309ea 0x2e2077c4f71029 0xfe02e803f01da 0x13fc6c485ab0e5d)) (q (w 0x37cc38d8077007a 0x25541098399055a 0x267c09989eb0026 0x22444b081b9150e) (w 0x2a1c09a401386a6 0x39c07983530372 0xfc0038013133e 0x664222803e8027))) (q (q (w 0x3ac41740138026 0x190c2fe403d8c2e 0x89c06d877708be 0x17c554882f0316) (w 0xf4070805b00ce 0x3dc29d80690a42 0x208437f84b1009e 0x17c2b983be807b)) (q (w 0x3843a5814700ce 0x1a429d803d1a86 0x111440d80cd01ee 0x1c40b86b50026) (w 0x29b4036811a807b 0x20740568580807f 0x27c453e885680bb 0x31cc4fb405f8c6a)))))) (q (q (q (q (q (w 0x15cc02f8067945e 0x16bc583405f8ac6 0x18940f784c3127a 0x19dc27184e703c6) (w 0x1a429d805f1282 0x174427884501ee 0x157c0c0803e80bb 0x168447080ad0ade)) (q (w 0x1c02e803f968a 0x20ea02ec03d0026 0x1c01e805d007e 0xd4c06f403d8026) (w 0x58417e8c8e807f 0x3364323861d0632 0x1dac38a87a707c6 0x2ec43a5874d08be))) (q (q (w 0x13241c2838718ae 0x27ac60680151116 0x4cc6278a090b5a 0x4c003804f0d6a) (w 0xf60cc8015807a 0x13c00185810179 0x5401e8007102e 0x1f8437b87f080bb)) (q (w 0x163c0d78db880bf 0x12fc07284fb0296 0x17c2c2893b1606 0x24421387dd174a) (w 0x13c00180bd0266 0x17400a803d0026 0x2072001c007102e 0xf4001800708b2)))) (q (q (q (w 0x13c46e740038f8e 0x1e29080930586 0x115414d84d51a81 0x6aa009c5210d56) (w 0x560a980b30b62 0x1f7a01ec8a501fd 0x20640f3875901fe 0x14940a188a9102a)) (q (w 0xf4001405d8006 0x5410e805c807b 0x12440f80031036 0x208200ac81d009e) (w 0x63c40e405d80ca 0x174027405f843a 0x54029805f00bb 0x273c1ce405f8006))) (q (q (w 0x19600181af03ca 0x16c034ca170f69 0x13c3568163138a 0x23c034406d8006) (w 0x6f44aa406980b6 0x15e42074077857e 0xdfc6908173026e 0x2ee407c8213150e)) (q (w 0x11a048c3530366 0xc6c237802b0472 0x2443ef85850872 0x1a40b580770f6a) (w 0xec4032806d0256 0x5c40728b4d1252 0x2dc685882106a6 0x13c1c885310bbe))))) (q (q (q (q (w 0x14c40e805f056a 0x5a2015c003002a 0x11e00181650216 0x207402f802b01dd) (w 0xac446804e8057 0xae40f801509ea 0xd4c40b80271041 0xbc2013c5ed0056)) (q (w 0x3c12c895309a2 0x9c19983b503ee 0x177c0a988250d4e 0x9e2f6802b0bc2) (w 0x121c13f8df30161 0x255413082130732 0x166c57d8a87182e 0x14c013405f8382))) (q (q (w 0x6418040278006 0x66001814305fe 0x19628f84cd1bcd 0x2092034c0271029) (w 0x82404c406d8dea 0x2eb457087b50ab6 0xc0ed88171042 0x20942f6802b0b36)) (q (w 0x9c454811700da 0x1de03480030286 0x2eb43da808f01f9 0x22a41c688170b36) (w 0x17b40158143004e 0x1dc1b388250006 0x227c410407780d2 0x17b40158571102e)))) (q (q (q (w 0x1a403b87df00da 0x13c024800300a6 0x17b401580e300ef 0xb740a180271152) (w 0x23e034800303b6 0x314423b839f0541 0x4a43288217097a 0x13d43ef808f06ce)) (q (w 0xc0a180271152 0x1dc02e806905ba 0x17b4015807715ce 0xf202ec00300a6) (w 0x17440d403d83b6 0x2b9c01e87de80bb 0x17b4015805d0a3e 0xc013881500ee))) (q (q (w 0x9c0058824804f 0x66c40c405d809e 0x9c2f6802b00d3 0x29c41e402780ba) (w 0x1761a980270056 0xe419c80dd0205 0x30a000c0cf0002 0x402280190082)) (q (w 0xf6401780610086 0xaaa000c0030286 0x1a4c4aa80c10c02 0x70457d8a87182e) (w 0xd4c26d80010b36 0x183c02f401980b2 0x1741a9804f0032 0x16e45974019902a))))))) (q (q (q (q (q (q (w 0x16141d883c70822 0xbe2988d6903ba 0x252c10985790169 0x6a40d98a8704fe) (w 0xd4c3c88351039e 0xc412802f0fbe 0x207460f881707b2 0x9c40a805d0032)) (q (w 0x660018053009e 0x30e42fd8a550421 0x19c4539867f1b12 0x10fc2b78b9f197e) (w 0x124414682290342 0xf6437a8821033e 0x205c67e8027103e 0x136c0138c1f104a))) (q (q (w 0x207200cc019009e 0x14c00c402f9372 0x205a00cc81b0006 0xd4c02e8c1f0002) (w 0x136c01388e5102a 0x600c86b5009e 0x323c00e807b1b5d 0xac40a8353102e)) (q (w 0x1d1a000c0190002 0x2d24097873d1aa6 0x205c4fb83d90c86 0x13c2cc881f183e) (w 0x275c40b401d804e 0x79c29880470256 0x6400e802b103a 0x14c0018001114a)))) (q (q (q (w 0x2092000c81b0006 0x13c01380010052 0x76013881e8033 0x20642f184c10639) (w 0x40278599003a 0x4027888d0032 0x65c596874c8003 0x1ad41c189a30b22)) (q (w 0x440d401986a6 0xe0c00c886c8003 0xd4c56d88990886 0x5435a83810033) (w 0x6200ac00109ea 0x28400040198d6a 0x205200ec815009e 0x13d4024801d002a))) (q (q (w 0xa00ac04f0002 0x36200ec001007a 0x265c40c84cd05aa 0x743ef81b50b42) (w 0x544528529012a 0x401188250006 0x16845594027809e 0xbd400e802d0fbe)) (q (w 0x2294013809f0a3e 0x8c4128003002a 0x11a013c04f0002 0x229417a809b09ae) (w 0x2074292801503ce 0xa60018001004e 0x1f7c014890f1031 0x2074292801d0d6a))))) (q (q (q (q (w 0xc00a8825004e 0x602780010046 0x13c27a80cb0091 0xa946934015903a) (w 0x20cc080401d8002 0x13c00086ad0006 0x2bcc09d800f0092 0x4356822302ca)) (q (w 0x5e4292804f09ea 0x56001801503ba 0x1c740078037007d 0xc08381130002) (w 0x13d4024801501ca 0x7400c4015809e 0x543d4401986a6 0x20540278023104a))) (q (q (w 0xc0298068802b 0x207402784f50092 0x207a00ec0150dfe 0x12400e88210176) (w 0x12e2013c04f09ea 0x8c0018529003a 0x13a00ec027009e 0x1df442d4027814a)) (q (w 0x100c05d832d1926 0x31644fb881f0316 0x209435a80010b42 0x2372014c04f0046) (w 0x16c0b1802b809a 0x1f7c0ed81170052 0x209400a80031752 0x2072014c04f0046)))) (q (q (q (w 0x54014802d8dfe 0x8c41280bb1042 0xb2014c81f009e 0xa2016c015004e) (w 0x2ec410802d0a3e 0x13c01188250006 0x13940324029903e 0x341447a86ab1676)) (q (w 0x6aa016c51f099a 0xac01640378d8e 0xc2e280270a3e 0x9e02780230052) (w 0x69a00ac6ff0029 0x149401484cd1a0a 0x18c40c402b8006 0x207400a88210056))) (q (q (w 0xa42f68001004e 0x205c0278023104a 0x400e8cf3003a 0x2dc0014015809e) (w 0x206c40a8353035a 0x33c200ec001002a 0x8e0d988251492 0x1f7c1a980010032)) (q (w 0x7440e88150282 0x435680030446 0x157c0574019809e 0x28c03780ab1756) (w 0x28a435a8001000a 0x20742cc8c59016e 0x1ad400a881b0006 0x1b441080190dfe)))))) (q (q (q (q (q (w 0x1dca002c0191042 0x28ec1ec83d300d6 0x67c570855b0ade 0x1400080b70922) (w 0x1f7c08b881d0b36 0xc00a881b005e 0x14c00a801e800b 0x178c0018019000a)) (q (w 0x2da002c04f002a 0x13c00080050c42 0x209403480018006 0x223402780010016) (w 0x60278001002a 0x232c289857d03f9 0x133428f811d11a2 0x141a001c00108e2))) (q (q (w 0x404540058002 0xed41d088e904b2 0x1aac2ef89ed01ae 0x240c53040158002) (w 0x42ef83c10a5a 0x2314505800e8033 0xe842268b6f041a 0x1aac2ef8afd02a6)) (q (w 0x76000831711a2 0x146c1f980810841 0x7e00083c1031a 0x1ac2013c2c704b1) (w 0x1082014c00106e6 0xf040c683f3075a 0xae00086a50a3a 0xb628e86a50051)))) (q (q (q (w 0x26a2017c12508e5 0xdcc46883c115ea 0x15345b840398002 0x15f44788433001e) (w 0xc28f88b908e2 0x4468811d1196 0xdd2001c001027e 0xf6000864b12fa)) (q (w 0x9411f805502cd 0xdd41e6826b001e 0x50447884fd05da 0x14c418a89b70612) (w 0x4468811d1196 0xfe37085e4804b 0x1f742968ba514c1 0x179a020c0010782))) (q (q (w 0x44688afd00a2 0x8fc16388088087 0x2d3c6058c091256 0x44418440458002) (w 0xc5c063404785de 0x1624319404d8002 0x1a6c3188033182a 0x4017404f8002)) (q (w 0x2bf4021876c805f 0x431888d10bbe 0x21418b87b680a3 0x9bc10c8243042a) (w 0x18cc4b88b1504aa 0xe84226823d0762 0x23442ef8afd0086 0x11a029c0010cc6))))) (q (q (q (q (w 0x10ec4c240478002 0x2c8c2b0894102be 0x15635a8a830ae2 0xde28c80371375) (w 0xa0461989830881 0x10ec4c18cb280bb 0x1ad44a0815f130a 0x15e44a0405f8c42)) (q (w 0xc3e340638c4a 0x31a403080168007 0xa340cf83d9082a 0x2084685881f0922) (w 0xbb41a1803d0086 0x225418a86e3103a 0x47401088cb004a 0x420288d109b6))) (q (q (w 0xc40d82330f8e 0xda45188bb48007 0x43e381190092 0x1242f0881c802f) (w 0x5a010c0010232 0x133401085190bfe 0x32200bc0011036 0xc08c881d0382)) (q (w 0x207a010c0010466 0x104c09183d90436 0x58c12b805b10f2 0x1a6434783b1023a) (w 0x304c2ed40258002 0x13ec444858f0152 0x12fc01980250256 0xf3442086e70d3a)))) (q (q (q (w 0x7746b485850872 0x14c408e8b4d0866 0x207a012c0011026 0x1acc20983d90d8a) (w 0x226436883b1104a 0x156c26882ef128a 0x1e404186e7001e 0x8a019c00100b6)) (q (w 0xcc0b1812b10ea 0x28c40e487b503ca 0x8429880250fbe 0x8cc08c811d0c42) (w 0x400b80030f8e 0x43188b5a8007 0x207402680ca802f 0x86000804911a2))) (q (q (w 0x15c40e3894d00a9 0x7c40b80210fbe 0x207400180491036 0x2b6418b80f4803f) (w 0x1f7c02c8571102a 0x2ce44108911009e 0x446880570782 0x840d188168043)) (q (w 0x7e40e8003003e 0x206c0248b93161d 0x6c2fa8df48043 0x18846e881150aea) (w 0x17a00dca5d1716 0x1cc50882a70b26 0x191a011c0010c42 0x1dbc2d0801b0f4a))))))))) (q (q (q (q (q (q (q (w 0x1cc50886b51b32 0x205c011855f0c42 0x32ca00dc0490042 0x29fc1d8801b0b96) (w 0x12440d80230ab6 0x18c401088170c42 0x8440b8d7b0002 0xc40e801f0092)) (q (w 0x2c8c24880228037 0x205c00d87df0ae2 0x207400180490042 0x68c22c401b803e) (w 0x6e001881d0036 0x323c2bc8daf0ef9 0x28c400fca851132 0x207c40a8381038a))) (q (q (w 0x1f7c41080150dfe 0x4024881b0bfe 0x20545188b62802b 0x278c2c780448043) (w 0x74023881f001e 0x543318021062e 0x17fc26686b511a2 0x6c40d8519005e)) (q (w 0x5600080490006 0x19441a188850625 0x188c12c8c8f042e 0x28e440f813903ee) (w 0x7600088d10c62 0x4468804d1775 0x8e67888248043 0x188c0f084950f69)))) (q (q (q (w 0x34c40f813900a2 0x205401080230cc6 0x161400b804d102e 0x7a010c00111a2) (w 0x26cc0e28a3114ce 0x3a00fc6b50fbe 0x924120893f0096 0xc5c011c2dd008e)) (q (w 0x2344331801f102a 0x159c03a401f8002 0x28c41568a851132 0x1f7c03189b3038a) (w 0x348c60d8a20804b 0x2d8431b876f050a 0x14c40f8d5307b2 0x20842348063004a))) (q (q (w 0x7e3ef84db003e 0x10440b8021056a 0x24745d740258b8a 0x1b543a586810af2) (w 0x4e43118d030d9e 0x28c415b82ad01a6 0x20841a387df1366 0x8400f8825004a)) (q (w 0x10440b88d10b8a 0xb742ac401f8002 0x8f440a800f062e 0x323c00e83431462) (w 0x54c3798623104a 0x18546858c1f0272 0x540208817003e 0x400d800311a2))))) (q (q (q (q (w 0x323c2bc877c802b 0xabc1528a851132 0x1f7c4d981c51462 0x17fc0248663031e) (w 0x53200ec0011036 0x72c01b812b144e 0x1cc00e882104a2 0x17fc40b87df0c42)) (q (w 0x136c024881b019a 0x5400d85c50006 0x321440b401d8002 0x5200fc18f002e) (w 0x205c00e8003190a 0x172010c01b002e 0x49c0108a0913d6 0x5e42e284db0d6a))) (q (q (w 0x7c410819500e6 0x6c00b8817002a 0x5e000801d0006 0x5c4128021068d) (w 0x330c40f40178036 0x6640b80570032 0xd1c00fc2bb1365 0x15c4108019104a)) (q (w 0x5c3ef8d25102e 0x7400180150036 0x188430e80968007 0x8a001c0150006) (w 0x208a00ac00111a2 0x4140b740038006 0x15bc2af80710692 0x5e2d089771346)))) (q (q (q (w 0x6600089070679 0xa00dc0010231 0x5a00cc81b0032 0x207c40e8673194a) (w 0x1ad40018143001a 0x5c37c8182802f 0xa00bc003001a 0x8600b801d9176)) (q (w 0x207441086730405 0x14742668143102e 0x5c01083ff0d4a 0x5e001802b005a) (w 0x3ec5b786790291 0x2bd42f28631078e 0xa4495868d0afa 0xc00688d106e6))) (q (q (w 0x2dbc2f240238002 0x453c86e3078e 0x6400b881a804b 0x5c0c48002802f) (w 0x263423188248033 0x207c41088150de2 0x5c00c8003001a 0xc00287c6802f)) (q (w 0xd941648214800b 0x2b3a00cc00106e2 0x3ec0a482df0f82 0x23442e80190fe2) (w 0x14bc274800d0dda 0x11c00783910046 0xc1b9893f11a2 0x643ef402b8002)))))) (q (q (q (q (q (w 0x353c2cc8821185a 0x124459187de8033 0xac01288210c62 0x207c40b881d0032) (w 0x24fc297800f000a 0xe4011804709d2 0x3400b88d106e6 0x1600083910006)) (q (w 0x41e0849d14c1 0x1a3c6e289768033 0x7437c8951103a 0x400187c70a6e) (w 0x5940d788e2803b 0x8c0958da48047 0x241c006881f0922 0x1f1c29b811d0466))) (q (q (w 0x5c00e88210006 0x8ac40e40238002 0x207c00e88210046 0x8400ec003001a) (w 0x1f7c31888f28043 0x11fc4818acf0d32 0x8440b83c114c2 0x124420a40238002)) (q (w 0x96309807307b2 0x9440b85330045 0x3440f8005002e 0x84410801d0006) (w 0x13cc1d888068047 0x7c3ef86310b0a 0x20742978019102e 0x7401088210046)))) (q (q (q (w 0xc0068005103e 0x11e2002c001002e 0x7600080030a66 0x15c00a895d0795) (w 0xc40a89f90cc6 0x40028119002e 0x205c6a787f6802b 0x5c00a8821003a)) (q (w 0x20544fc800d103e 0x160008003000a 0x1bbc4108d17102d 0x207429786f90032) (w 0x3400b881f000a 0x22429a40038006 0x9d401f4005801e 0x4468824904d6))) (q (q (w 0x2064005836a802b 0x5401340178006 0xacc04082ed0492 0xc5c468836d006a) (w 0x25a41fd40198002 0x1b844b5401d8002 0x5c411401f8002 0x864bb8824802f)) (q (w 0x8e00083650139 0x8200fc343003d 0x1bec40a88010dda 0x864108003002e) (w 0x20420c810d14f1 0x26f2012c00111a2 0xc841004027901a 0x41c885c5017e))))) (q (q (q (q (w 0x198c2e280268057 0x1f1c00b89070042 0x9e00081190722 0x124400188010bad) (w 0xac0108027102e 0x43e38119002e 0x9c0ad881a804f 0x9e00080030232)) (q (w 0x540ba828f04b1 0x234401180250492 0x41b980290002 0xd8c51880c4802b) (w 0x1afc41286a1002a 0x50c1b98b111036 0x2064006881f0042 0x400b80270006))) (q (q (w 0x9c001881902aa 0x12443d040158042 0xc40c8015102e 0x205200ac0270042) (w 0x5600b801500fa 0x42200bc0010625 0x437040218002 0x9600082808047)) (q (w 0xc82013c00113d9 0x41b6402b8002 0xbe000811e805b 0xe82019c0011471) (w 0x446840358002 0xe600088ca806f 0x1fea01ec001062d 0x4478403f8002)))) (q (q (q (w 0x10e000864a8083 0xea022c0010a05 0x40ab403b8002 0x10445880048003) (w 0x13e2002c0370072 0x2d740b78c8f19d2 0xd241ab8192808f 0x12e2b2886d145e)) (q (w 0x3154025827b1249 0x12e51786350c0a 0xee00180390075 0x7e2bb801f0da1) (w 0x1362b983551545 0xc4311892d002d 0xc34686910bca 0x1ad454d801c809f))) (q (q (w 0x33a41a1801c80a3 0x148c014401d8ac6 0x28c450040298d4a 0x206402180538fbe) (w 0x10e3e388210006 0x840bb88330f69 0x10c3e385510276 0x14c00a881d1042)) (q (w 0xfa010c0031032 0x260c30581df098a 0x190c023857317de 0x1ad4517886d165a) (w 0x1b5c0bc83811436 0x206401088170c42 0x208437c88230006 0x14c0218015103a))))))) (q (q (q (q (q (w 0x12a010c0031032 0x207c0e585df0706 0x132010c0430042 0x34fc3da8383150e) (w 0x1f7c0758007103e 0xe4401080510aee 0x5440e8821006e 0x27c2003c0031032)) (q (w 0x6e45968a2f150e 0x1ad400e86b50706 0xdc01080510ae6 0x96200ec0031032) (w 0x9c1da80310066 0x13c00e881f0bbe 0x1442bb87df000e 0xc40c80370d6a))) (q (q (w 0x2a1c03f40079042 0x1ad41c181b9165a 0xc40c8021000e 0x5440e8821031e) (w 0x7637c8822800f 0x20840018007111a 0x72003c015103a 0x207400388250016)) (q (w 0x1e00a80031042 0x352c09e8045001d 0x19fc2fb83d10a1e 0x18dc57886db0b1e) (w 0x21c1a18022801f 0x1c64394401d99d2 0x137c19a40218eee 0x1b346598a8101a2)))) (q (q (q (w 0x18f433386691906 0x12011c61f0d6a 0x2c00386630026 0x5440e80291046) (w 0x198c01d40058006 0x286c0074027800e 0x146858027103e 0x104411800b0092)) (q (w 0x198c01b80290072 0x6c27a8003000e 0x5440e87c70a4a 0x198c1c88702800b) (w 0x28c401587b4801f 0xe0c0078397061e 0x209400d82bb0f8e 0x208a002c005000e))) (q (q (w 0x14004800f8dde 0x207400386630006 0xab41f24005802a 0x247c1c185af056e) (w 0x7a004c637130e 0xf400c87df0d6a 0x6601b80031032 0x21ac00c80091029)) (q (w 0x198c2028013103e 0x13d4024800b000e 0x5440e80291046 0x16a2004c003000a) (w 0x6631b89f303ea 0x216c0f0855b005d 0x188c22683cf1462 0x207c2ef80350bca))))) (q (q (q (q (w 0xab41a187b50032 0xe0c5b182bf056e 0xdc00a881d123e 0x2c00386631a16) (w 0x8401240198006 0x746a183850b5e 0x5e435a8b61141e 0x1c31b80031032)) (q (w 0x3c41b089fc8037 0x1ad45b08a0f1992 0x207c00d87df0c6e 0x6440a803d0002) (w 0x1c3318d0b006e 0x12400480031032 0x5440e80291046 0x3a000c00509ea))) (q (q (w 0x2074004c8250092 0x31ca007c4f5002a 0x1ad45b08a0f1992 0x207c00cc6370c26) (w 0x198c00786d70026 0x140018819000e 0x3e00a881d0002 0xc40c80190001)) (q (w 0x13d40048007000a 0x42004c015103a 0xb9450640118286 0x1994043801710b6) (w 0x8c11889fb03d6 0x2c2ef81cb0c6a 0x1c8c40a8011005a 0x3944398a110d6a)))) (q (q (w 0x187c03980e101d2 0x124003800f102e 0x207c006882309ea 0xc40c80010012) (w 0x1c4398067000a 0x13d4024800f102e 0x208c0018819000a 0x4004881f001a)) (w 0x223406a88228003 0x5440e80030002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h62 h64 h91 h114 h116 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4031,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u114 Z927 114),(R Z1814 u97 97),Z2639⟩,⟨Z177,(R u21 Z1132 21),Z2016,(R u57 Z2924 57)⟩,⟨Z480,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2201,(R u128 (R Z3311 u126 126) 128)⟩,⟨Z684,Z1562,Z2362,Z3703⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4061 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z988 u81 81) u91 91),(R Z1868 u116 116),Z2667⟩,⟨Z285,Z1180,Z2044,(R u121 Z3026 121)⟩,⟨Z503,Z1436,Z2254,Z3385⟩,⟨(R u15 Z730 15),(R u128 Z1641 128),(R u15 Z2392 15),Z3821⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4111,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1037 u116 116),(R u37 Z1912 37),Z2816⟩,⟨Z400,Z1203,(R u57 Z2067 57),(R u121 Z3143 121)⟩,⟨(R (R Z564 u79 79) u91 91),Z1496,(R u37 Z2278 37),Z3505⟩,⟨(R u15 Z787 15),(R u114 Z1752 114),(R Z2432 u79 79),Z3917⟩⟩,⟨⟨⟨Z150,Z4153,Z150,Z150⟩,(R u21 Z1081 21),(R u37 Z1970 37),(R Z2856 u117 117)⟩,⟨(R u65 Z450 65),Z1228,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3239 128)⟩,⟨Z612,(R u62 Z1520 62),Z2333,Z3635⟩,⟨Z818,Z1784,(R u114 Z2586 114),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,Z1821,(R Z2644 u116 116)⟩,⟨Z181,(R u21 Z1142 21),Z2022,(R u57 Z2928 57)⟩,⟨Z488,Z1328,Z2211,Z3317⟩,⟨Z713,(R Z1575 u27 27),Z2373,Z3749⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4068,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1875 37),Z2769⟩,⟨(R Z296 u69 69),Z1189,Z2049,(R u121 Z3037 121)⟩,⟨Z510,Z1440,Z2258,Z3445⟩,⟨(R u15 Z743 15),(R u128 Z1648 128),Z2399,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4120,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1041 u116 116),(R u101 Z1934 101),(R Z2830 u53 53)⟩,⟨Z404,Z1215,(R u57 Z2080 57),(R u62 Z3168 62)⟩,⟨Z576,(R u62 Z1504 62),(R u37 Z2296 37),Z3521⟩,⟨Z791,Z1756,Z2439,Z3925⟩⟩,⟨⟨Z156,(R u85 Z1103 85),(R Z1983 u167 167),Z2869⟩,⟨Z463,(R u57 Z1245 57),Z2158,(R u128 Z3247 128)⟩,⟨Z616,Z1532,Z2340,Z3645⟩,⟨(R Z827 u79 79),(R Z1791 u33 33),(R (R u114 Z2592 114) u122 122),Z3952⟩⟩⟩,⟨⟨⟨⟨Z35,Z4047,Z35,Z35⟩,(R (R Z957 u17 17) u27 27),(R (R Z1839 u44 44) u164 164),Z2653⟩,⟨Z185,(R u85 Z1157 85),Z2028,(R u121 Z2938 121)⟩,⟨Z495,(R Z1338 u122 122),Z2219,Z3322⟩,⟨Z719,Z1606,Z2383,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4075,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1895 101),(R u114 Z2798 114)⟩,⟨(R Z323 u5 5),Z1194,Z2054,(R (R Z3102 u116 116) u122 122)⟩,⟨(R u15 Z517 15),(R u21 Z1455 21),Z2262,Z3488⟩,⟨(R u15 Z778 15),Z1712,Z2409,Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1939 101),Z2839⟩,⟨(R u1 Z414 1),Z1220,(R u121 Z2100 121),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1512,(R u101 Z2311 101),Z3546⟩,⟨Z795,Z1765,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3931⟩⟩,⟨⟨Z160,(R u85 Z1107 85),(R u101 Z1988 101),(R (R Z2885 u64 64) u184 184)⟩,⟨Z472,(R u121 Z1280 121),(R Z2168 u122 122),(R u128 Z3297 128)⟩,⟨Z651,Z1543,(R u62 Z2345 62),Z3663⟩,⟨(R (R Z906 u17 17) u50 50),Z1799,Z2606,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4054 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,Z1859,Z2657⟩,⟨Z191,(R u85 Z1167 85),Z2034,(R u121 Z2942 121)⟩,⟨Z499,Z1432,Z2250,Z3328⟩,⟨(R u15 Z725 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2388,Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4104,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1026,(R u37 Z1907 37),Z2812⟩,⟨Z359,Z1199,Z2061,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u15 Z530 15),(R u85 Z1481 85),Z2267,Z3495⟩,⟨(R u15 Z783 15),(R (R Z1737 u33 33) u50 50),Z2416,Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1959 37),Z2851⟩,⟨(R u65 Z443 65),Z1224,(R Z2112 u97 97),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z599,(R u62 Z1516 62),Z2325,Z3602⟩,⟨Z814,Z1773,(R u128 Z2475 128),Z3939⟩⟩,⟨⟨Z172,(R u85 Z1112 85),(R u101 Z1998 101),(R u128 Z2900 128)⟩,⟨Z476,Z1294,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3307 128)⟩,⟨Z671,Z1553,(R u62 Z2349 62),Z3670⟩,⟨Z923,Z1809,(R (R Z2616 u59 59) u179 179),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4033,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u114 Z928 114),(R Z1817 u97 97),(R Z2641 u116 116)⟩,⟨Z178,(R u21 Z1133 21),Z2017,(R u57 Z2925 57)⟩,⟨Z481,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2203,(R u128 (R Z3312 u126 126) 128)⟩,⟨Z689,(R u15 Z1563 15),Z2366,Z3742⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4062 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,Z989,(R Z1869 u116 116),Z2753⟩,⟨Z287,Z1182,Z2046,(R u121 Z3027 121)⟩,⟨Z504,Z1437,Z2255,Z3412⟩,⟨(R u15 Z731 15),(R u128 Z1642 128),Z2394,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4113,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1038 u116 116),(R u37 Z1913 37),Z2823⟩,⟨Z401,Z1205,(R u57 Z2070 57),(R u121 Z3144 121)⟩,⟨Z565,Z1500,(R u37 Z2281 37),Z3506⟩,⟨Z788,Z1753,(R Z2434 u79 79),Z3918⟩⟩,⟨⟨⟨Z151,Z4162,Z151,Z151⟩,(R u21 Z1083 21),(R u37 Z1971 37),Z2859⟩,⟨Z455,Z1230,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 Z3242 128)⟩,⟨Z613,Z1521,(R u62 Z2335 62),Z3639⟩,⟨Z820,Z1785,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,Z942,Z1822,(R Z2645 u116 116)⟩,⟨Z182,(R u21 Z1144 21),Z2023,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z489,Z1331,Z2214,Z3318⟩,⟨Z714,Z1583,(R Z2376 u126 126),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1011 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2776 u50 50) u53 53)⟩,⟨(R Z297 u69 69),Z1190,Z2050,(R u121 Z3039 121)⟩,⟨Z512,(R Z1441 u91 91),Z2259,Z3449⟩,⟨(R (R u15 Z745 15) u143 143),(R u128 Z1650 128),(R u15 Z2400 15),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4121,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R Z2832 u53 53)⟩,⟨Z405,Z1216,(R Z2086 u33 33),(R u62 Z3178 62)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u62 Z1507 62),(R Z2299 u173 173),Z3524⟩,⟨Z792,(R u114 Z1757 114),Z2450,Z3928⟩⟩,⟨⟨Z157,(R u85 Z1104 85),(R u101 Z1985 101),(R (R Z2880 u64 64) u184 184)⟩,⟨Z469,(R (R Z1256 u17 17) u27 27),(R Z2164 u122 122),Z3263⟩,⟨Z617,Z1537,(R u62 Z2341 62),Z3649⟩,⟨Z883,Z1796,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4049,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z962 u17 17) u27 27),(R (R Z1842 u44 44) u164 164),Z2654⟩,⟨Z186,(R u85 Z1158 85),Z2029,(R u121 Z2939 121)⟩,⟨Z496,(R Z1339 u122 122),Z2220,Z3323⟩,⟨Z720,Z1620,Z2385,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4076,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2803 u117 117) u126 126)⟩,⟨Z333,Z1195,Z2055,Z3105⟩,⟨(R u15 Z519 15),(R u21 Z1456 21),Z2263,Z3489⟩,⟨(R u15 Z780 15),Z1723,Z2411,Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),(R u101 Z1940 101),Z2840⟩,⟨(R u1 Z420 1),Z1221,(R u121 Z2102 121),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z592,(R u62 Z1513 62),(R u101 Z2316 101),Z3547⟩,⟨Z796,Z1770,(R (R Z2459 u64 64) u176 176),Z3933⟩⟩,⟨⟨Z161,(R u85 Z1108 85),(R u101 Z1995 101),(R u128 Z2887 128)⟩,⟨Z473,(R (R Z1282 u81 81) u91 91),(R Z2169 u122 122),(R u128 Z3298 128)⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1548 u126 126),(R u62 Z2346 62),Z3665⟩,⟨(R (R Z908 u17 17) u50 50),Z1800,Z2610,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4055 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,Z981,(R Z1865 u116 116),Z2664⟩,⟨Z247,(R u85 Z1168 85),Z2035,(R u121 Z2943 121)⟩,⟨Z500,Z1433,Z2251,Z3351⟩,⟨(R u15 Z727 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2389 15),Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4105,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1027,(R u37 Z1908 37),Z2813⟩,⟨Z370,Z1200,Z2062,(R u57 Z3117 57)⟩,⟨Z542,(R u85 Z1487 85),Z2268,Z3496⟩,⟨(R u15 Z784 15),Z1749,Z2420,Z3907⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,(R u21 Z1077 21),(R u37 Z1960 37),Z2852⟩,⟨(R u65 Z446 65),Z1225,Z2117,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z601,Z1517,Z2329,Z3609⟩,⟨Z815,Z1774,Z2483,Z3943⟩⟩,⟨⟨Z173,Z1129,(R u101 Z2000 101),Z2901⟩,⟨Z477,Z1296,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3308 128)⟩,⟨Z677,(R u15 Z1556 15),Z2351,Z3689⟩,⟨(R u114 Z924 114),Z1810,(R (R Z2618 u59 59) u179 179),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4034 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u114 Z929 114),Z1818,(R Z2642 u116 116)⟩,⟨Z179,(R u21 Z1140 21),Z2019,(R u57 Z2926 57)⟩,⟨Z484,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2204,(R u128 (R Z3314 u126 126) 128)⟩,⟨Z690,(R u15 Z1569 15),Z2368,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4064 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,Z990,(R Z1870 u116 116),(R u62 Z2767 62)⟩,⟨Z288,Z1187,Z2047,(R u121 Z3028 121)⟩,⟨Z505,Z1438,Z2256,Z3417⟩,⟨(R u15 Z734 15),(R u128 Z1645 128),(R u15 Z2395 15),Z3824⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4115,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1039 u116 116),(R u101 Z1932 101),Z2824⟩,⟨Z402,Z1206,(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨Z566,Z1501,(R u37 Z2284 37),Z3517⟩,⟨Z789,(R u114 Z1754 114),Z2435,Z3922⟩⟩,⟨⟨⟨Z154,Z4164,Z154,Z154⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2862⟩,⟨Z459,Z1235,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 Z3245 128)⟩,⟨Z614,Z1527,Z2336,Z3641⟩,⟨Z821,(R Z1787 u33 33),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,Z1825,Z2646⟩,⟨Z183,(R Z1154 u151 151),Z2025,(R u121 Z2936 121)⟩,⟨Z491,(R Z1336 u122 122),Z2217,Z3319⟩,⟨Z715,Z1588,(R Z2379 u126 126),Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1889 101),(R u114 Z2791 114)⟩,⟨(R Z298 u69 69),Z1191,Z2052,Z3052⟩,⟨(R u15 Z513 15),(R Z1442 u91 91),Z2260,Z3471⟩,⟨(R (R u15 Z748 15) u143 143),(R u128 Z1652 128),(R u15 Z2401 15),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),(R u101 Z1937 101),Z2837⟩,⟨Z406,Z1217,(R u121 Z2093 121),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u62 Z1510 62),(R u101 Z2304 101),Z3525⟩,⟨Z793,(R u114 Z1758 114),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3929⟩⟩,⟨⟨Z158,(R u85 Z1105 85),(R u101 Z1986 101),(R (R Z2881 u64 64) u184 184)⟩,⟨Z470,(R u121 Z1268 121),(R Z2166 u122 122),(R u128 Z3295 128)⟩,⟨(R Z643 u5 5),Z1538,Z2342,Z3651⟩,⟨Z894,Z1797,Z2594,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4050 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R (R Z1843 u44 44) u164 164),Z2655⟩,⟨Z187,(R u85 Z1159 85),Z2030,(R u121 Z2940 121)⟩,⟨Z497,(R Z1340 u122 122),Z2221,Z3325⟩,⟨Z722,(R (R Z1627 u28 28) u160 160),(R u15 Z2386 15),Z3810⟩⟩,⟨⟨⟨Z87,Z4078,Z87,Z87⟩,Z1020,Z1905,Z2806⟩,⟨Z336,Z1196,Z2056,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z521,(R u21 Z1458 21),Z2264,Z3491⟩,⟨(R u15 Z781 15),Z1727,Z2413,(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u101 Z1941 101),Z2849⟩,⟨(R u65 Z434 65),Z1222,(R u121 Z2106 121),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z594,Z1514,(R u101 Z2317 101),Z3560⟩,⟨Z797,Z1771,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3936⟩⟩,⟨⟨Z163,(R u85 Z1109 85),(R u101 Z1996 101),Z2889⟩,⟨Z474,Z1288,Z2170,(R u128 Z3299 128)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1550 u126 126),Z2347,Z3666⟩,⟨Z920,Z1801,Z2613,(R (R Z4018 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4056 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z983 u81 81) u91 91),Z1866,Z2665⟩,⟨(R Z272 u5 5),(R u85 Z1169 85),Z2042,(R u121 Z2944 121)⟩,⟨Z501,Z1434,Z2252,Z3352⟩,⟨(R u15 Z728 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2390,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4107,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1029,(R u37 Z1910 37),Z2814⟩,⟨(R Z376 u136 136),Z1201,Z2063,(R u57 Z3118 57)⟩,⟨Z547,(R u85 Z1490 85),Z2269,Z3500⟩,⟨(R u15 Z785 15),(R u114 Z1750 114),Z2425,Z3909⟩⟩,⟨⟨⟨Z146,Z4140,Z146,Z146⟩,(R u21 Z1078 21),(R u37 Z1961 37),(R Z2853 u117 117)⟩,⟨(R u65 Z447 65),Z1226,Z2124,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z603,(R u62 Z1518 62),Z2330,Z3613⟩,⟨Z816,Z1775,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3944⟩⟩,⟨⟨Z175,(R u21 Z1130 21),Z2009,(R Z2908 u116 116)⟩,⟨Z478,Z1305,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3309 128)⟩,⟨Z678,Z1557,Z2356,Z3690⟩,⟨(R u114 Z925 114),Z1811,(R (R Z2619 u59 59) u179 179),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4035,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z930 u81 81),Z1819,(R Z2643 u116 116)⟩,⟨Z180,(R u21 Z1141 21),Z2020,(R u57 Z2927 57)⟩,⟨Z486,Z1317,Z2207,(R u128 (R Z3316 u126 126) 128)⟩,⟨Z708,(R u15 Z1573 15),Z2370,Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,(R u65 Z65 65),(R u65 Z65 65)⟩,Z992,(R u37 Z1873 37),(R u62 Z2768 62)⟩,⟨Z291,Z1188,Z2048,(R u121 Z3036 121)⟩,⟨Z506,Z1439,Z2257,Z3420⟩,⟨(R u15 Z736 15),(R u128 Z1647 128),(R u15 Z2398 15),Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4117,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1040 u116 116),(R u101 Z1933 101),(R Z2829 u53 53)⟩,⟨Z403,Z1213,(R u57 Z2076 57),(R (R Z3155 u117 117) u126 126)⟩,⟨Z567,Z1503,(R u37 Z2287 37),Z3519⟩,⟨Z790,(R u114 Z1755 114),Z2437,(R (R Z3924 u27 27) u91 91)⟩⟩,⟨⟨Z155,(R Z1102 u150 150),(R u37 Z1974 37),Z2863⟩,⟨Z462,(R u57 Z1242 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z3246 128)⟩,⟨Z615,Z1529,(R u62 Z2339 62),Z3644⟩,⟨Z822,(R Z1788 u33 33),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4046,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z946,Z1831,Z2652⟩,⟨Z184,(R u85 Z1156 85),Z2026,(R u121 Z2937 121)⟩,⟨Z492,(R Z1337 u122 122),Z2218,Z3321⟩,⟨Z718,(R (R Z1600 u79 79) u91 91),Z2382,Z3769⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1891 101),(R u114 Z2792 114)⟩,⟨(R u15 Z308 15),Z1193,Z2053,(R u128 Z3097 128)⟩,⟨Z516,(R u21 Z1449 21),Z2261,Z3475⟩,⟨Z777,Z1653,(R u15 Z2402 15),Z3895⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1050 21),(R u101 Z1938 101),Z2838⟩,⟨(R u1 Z408 1),Z1219,(R u121 Z2096 121),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1511,(R u101 Z2310 101),Z3545⟩,⟨Z794,(R Z1760 u97 97),(R (R Z2457 u44 44) u176 176),Z3930⟩⟩,⟨⟨Z159,(R u85 Z1106 85),(R u101 Z1987 101),(R (R Z2884 u64 64) u184 184)⟩,⟨Z471,(R u121 Z1271 121),(R Z2167 u122 122),(R u128 Z3296 128)⟩,⟨Z650,Z1540,(R u62 Z2343 62),Z3661⟩,⟨Z897,Z1798,Z2600,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4053 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R (R Z1844 u44 44) u164 164),Z2656⟩,⟨Z190,(R u85 Z1166 85),Z2031,(R u121 Z2941 121)⟩,⟨Z498,Z1431,Z2222,Z3327⟩,⟨Z723,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2387,Z3811⟩⟩,⟨⟨⟨Z88,Z4103,Z88,Z88⟩,Z1021,(R u37 Z1906 37),Z2811⟩,⟨(R (R Z352 u69 69) u79 79),Z1197,Z2060,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u15 Z525 15),(R Z1470 u157 157),Z2265,Z3493⟩,⟨(R u15 Z782 15),(R (R Z1735 u33 33) u50 50),Z2414,Z3903⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),Z1958,Z2850⟩,⟨(R u65 Z440 65),Z1223,(R u121 Z2109 121),Z3211⟩,⟨Z597,(R u62 Z1515 62),(R u101 Z2320 101),Z3598⟩,⟨Z803,Z1772,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3937⟩⟩,⟨⟨Z164,(R u85 Z1111 85),(R u101 Z1997 101),(R u128 Z2899 128)⟩,⟨Z475,Z1293,Z2188,(R u128 Z3300 128)⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1551 u126 126),(R u62 Z2348 62),Z3668⟩,⟨(R u114 Z922 114),Z1808,(R (R Z2615 u59 59) u179 179),Z4019⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R (R Z4058 u27 27) u91 91),(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z985 u81 81),(R Z1867 u116 116),Z2666⟩,⟨Z284,(R u85 Z1171 85),Z2043,(R (R u121 Z2945 121) u122 122)⟩,⟨Z502,Z1435,Z2253,Z3375⟩,⟨(R u15 Z729 15),(R u128 Z1636 128),(R u15 Z2391 15),Z3820⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4110,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1036,(R u37 Z1911 37),Z2815⟩,⟨(R Z377 u136 136),Z1202,Z2064,(R u57 Z3124 57)⟩,⟨(R (R Z559 u79 79) u91 91),(R u85 Z1493 85),Z2270,Z3501⟩,⟨(R u15 Z786 15),Z1751,(R Z2430 u79 79),Z3914⟩⟩,⟨⟨⟨Z149,Z4150,Z149,Z149⟩,(R u21 Z1080 21),(R u37 Z1969 37),(R Z2855 u117 117)⟩,⟨(R u65 Z449 65),Z1227,Z2135,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z605,(R u62 Z1519 62),(R u62 Z2332 62),Z3632⟩,⟨Z817,Z1782,(R u121 (R u114 Z2516 114) 121),(R (R Z3945 u27 27) u91 91)⟩⟩,⟨⟨Z176,(R u21 Z1131 21),Z2011,(R u57 Z2923 57)⟩,⟨Z479,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3310 128)⟩,⟨Z683,(R u15 Z1561 15),Z2359,Z3694⟩,⟨Z926,(R Z1813 u97 97),Z2636,Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
