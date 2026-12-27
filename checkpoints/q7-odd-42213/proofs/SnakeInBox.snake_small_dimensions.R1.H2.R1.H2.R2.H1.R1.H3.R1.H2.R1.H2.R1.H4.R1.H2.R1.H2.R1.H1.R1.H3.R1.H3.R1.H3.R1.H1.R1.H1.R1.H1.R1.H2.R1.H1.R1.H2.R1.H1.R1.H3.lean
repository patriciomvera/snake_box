import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2712257 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 8781650092566125265038) (lf 69826438291503)) (node (node (lf 92919001391241) (lf 548899) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 117108257235077) (lf 15436636262) (lf 117108257235077) (lf 117108257235077)) (lf 139650796044446) (lf 52232641437727) (lf 3490079)) (node (lf 1302559) (lf 12101532530700077023300) (lf 1062977070778040484) (lf 3440993))) (node (node (node (lf 2483101701) (lf 13423018056) (lf 2483101701) (lf 2483101701)) (lf 1417379) (lf 114912724066449) (lf 1657385142991847472)) (node (node (lf 918828892453707908) (lf 876579) (lf 918828892453707908) (lf 918828892453707908)) (lf 516119) (lf 53332555816989) (lf 9445881521099734106302)) (node (node (lf 118208171532435) (lf 15772221512) (lf 118208171532435) (lf 118208171532435)) (lf 1859779) (lf 140202699612319) (lf 3473719)) (node (lf 2214846481) (lf 1044949476249747592) (lf 9076843046387410583718) (lf 3408231))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 14295916691) (lf 1859795)) (node (node (lf 1187857) (lf 15033761888) (lf 1187857) (lf 1187857)) (lf 1548349) (lf 139103322218715) (lf 3252619)) (node (node (lf 50029859676187) (lf 14362173526) (lf 50029859676187) (lf 50029859676187)) (lf 125907840311429) (lf 141302345490653) (lf 3342663)) (node (lf 123705863938193) (lf 7315497029) (lf 128108474212521) (lf 3539313))) (node (node (node (lf 40133315338247) (lf 10603749406) (lf 40133315338247) (lf 40133315338247)) (lf 7449468943) (lf 1761367) (lf 8523849851)) (node (node (lf 10403111059) (lf 1474667) (lf 10403111059) (lf 10403111059)) (lf 1564735) (lf 8265136760400524181660) (lf 3244303)) (node (node (lf 51131384569883) (lf 138553766936676) (lf 51131384569883) (lf 51131384569883)) (lf 118211393167559) (lf 106993846205060452603936802) (lf 3490133)) (node (lf 99517413531813) (lf 6375989319) (lf 8389501005) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 128104447402149) (lf 6510223439) (lf 131407143362735)) (node (node (lf 6198790635083801870468) (lf 13422362659) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 483379) (lf 6376087579) (lf 139104127525053)) (node (node (lf 117110136283269) (lf 2031683) (lf 117110136283269) (lf 117110136283269)) (lf 499761) (lf 105785658223678075989245982) (lf 3309861)) (node (lf 105014166282391) (lf 12101532530700077006856) (lf 1892455) (lf 3539297))) (node (node (node (lf 9463472261) (lf 15302066276) (lf 9463472261) (lf 9463472261)) (lf 1532067) (lf 941365585509941392) (lf 1007667)) (node (node (lf 9961593105863934074886) (lf 2031651) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228177943) (lf 53332555767885) (lf 9408965512754617893054)) (node (node (lf 963857191877664902) (lf 117661971955796) (lf 963857191877664902) (lf 963857191877664902)) (lf 55531042054213) (lf 140202699514015) (lf 3522875)) (node (lf 53328528777233) (lf 1679555) (lf 7047274597) (lf 3539303))) (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 51132995510293) (lf 17114800375)) (node (node (lf 6493974569610265067656) (lf 1925288) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094009373) (lf 139103053766813) (lf 3416479)) (node (node (lf 87421711769747) (lf 139652339056726) (lf 87421711769747) (lf 87421711769747)) (lf 8412634141899923931268) (lf 141302345490593) (lf 3457353)) (node (lf 1335331) (lf 14832771277) (lf 893035) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 117658348077086) (lf 84122371432583) (lf 84122371432583)) (lf 16040468655) (lf 1540282755446358038) (lf 8523833403)) (node (node (lf 46731190509587) (lf 17047126142) (lf 46731190509587) (lf 46731190509587)) (lf 516143) (lf 69825498701915) (lf 3178773)) (node (node (lf 51131384569869) (lf 16644882534) (lf 51131384569869) (lf 51131384569869)) (lf 118210990497927) (lf 59930162520101) (lf 3424599)) (node (lf 125905424130181) (lf 7449731087) (lf 110016824868412175078228012) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 10470227996) (lf 1204359) (lf 1204359)) (lf 1044931881915957412) (lf 6510223433) (lf 1076488969238724782)) (node (node (lf 86321394720901) (lf 14362001443) (lf 86321394720901) (lf 86321394720901)) (lf 103915996881045) (lf 14832853203) (lf 1139548160517701820)) (node (node (lf 5838725143) (lf 17046683715) (lf 5838725143) (lf 5838725143)) (lf 1597507) (lf 123710025162959) (lf 3326247)) (node (lf 8191075032088930599054) (lf 114912455614601) (lf 13208337187768711561254) (lf 3342691))) (node (node (node (lf 10000375941) (lf 2031768) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 1728595) (lf 1666398938913718322)) (node (node (lf 113809185431687) (lf 17046683683) (lf 113809185431687) (lf 113809185431687)) (lf 8254873627) (lf 53332555702301) (lf 141304224751841)) (node (node (lf 720660063086346376) (lf 14227955796) (lf 720660063086346376) (lf 720660063086346376)) (lf 55531042021381) (lf 9371954918370892693662) (lf 3408193)) (node (lf 88521357631641) (lf 1794255) (lf 136904835916005) (lf 3285391))) (node (node (node (lf 13355786375) (lf 15771861020) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 12544200348022960848916) (lf 17114783959)) (node (node (lf 7674638256168252850312) (lf 1474627) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11658900734477227884572) (lf 139103322218701) (lf 3547567)) (node (node (lf 120407194820755) (lf 15772418144) (lf 120407194820755) (lf 120407194820755)) (lf 56630151028807) (lf 1153045214564942032) (lf 3260747)) (node (lf 811043) (lf 15906480325) (lf 1941739) (lf 3391869))) (node (node (node (lf 110511187370119) (lf 15771877406) (lf 110511187370119) (lf 110511187370119)) (lf 12819226767) (lf 122609976533143) (lf 17114816731)) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (lf 8523341883) (lf 53332690001951) (lf 3277083)) (node (node (lf 103914654638235) (lf 2031851) (lf 103914654638235) (lf 103914654638235)) (lf 127007486173319) (lf 13134568226422340206628) (lf 3391835)) (node (lf 125906229436549) (lf 16040730831) (lf 1135037413930401964) (lf 9663963152)))) (node (node (node (node (lf 1597587) (lf 1376408) (lf 1597587) (lf 1597587)) (lf 385069) (lf 123709085573321) (lf 7449747505)) (node (node (lf 95118293049477) (lf 15301640227) (lf 95118293049477) (lf 95118293049477)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 1720444884832075838)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 811075) (lf 123710025097375) (lf 3309867)) (node (lf 1318945) (lf 1044949476249747652) (lf 128108608413863) (lf 3457381))) (node (node (node (lf 13221666949) (lf 10940022812) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 6107619411) (lf 2023603)) (node (node (lf 96217938911367) (lf 1597608) (lf 96217938911367) (lf 96217938911367)) (lf 12819325083) (lf 68725718556701) (lf 3162371)) (node (node (lf 87971199090824) (lf 139652204838996) (lf 87971199090824) (lf 87971199090824)) (lf 125908377215173) (lf 1585320401457348640) (lf 3522881)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 136904835915945) (lf 3441009))) (node (node (node (lf 13355901063) (lf 10603487262) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 120960574963860) (lf 17181909238)) (node (node (lf 1812111379) (lf 14362771542) (lf 1812111379) (lf 1812111379)) (lf 139100905971885) (lf 121510330736797) (lf 3227913)) (node (node (lf 981886983952621714) (lf 126459138850916) (lf 981886983952621714) (lf 981886983952621714)) (lf 56630687948871) (lf 1153045214564843680) (lf 3375445)) (node (lf 1859747) (lf 1695823) (lf 1941613) (lf 3506557))) (node (node (node (lf 110510650499205) (lf 1376291) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 1108007568553951382) (lf 1711436586065690716)) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (lf 140200551866527) (lf 69825364451415) (lf 3522845)) (node (node (lf 6936696433977169445004) (lf 17047576702) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8486430125394151096454) (lf 130307766132901) (lf 3211615)) (node (lf 6912598055) (lf 13893165199) (lf 7449927727) (lf 9664225296))))) (node (node (node (node (node (lf 286727) (lf 123154966773776) (lf 286727) (lf 286727)) (lf 127004935774343) (lf 1712209) (lf 110621361574202983892762670)) (node (node (lf 110511187435657) (lf 1597475) (lf 110511187435657) (lf 110511187435657)) (lf 97318390276241) (lf 6376104027) (lf 141304224768189)) (node (node (lf 117110136316053) (lf 1925187) (lf 117110136316053) (lf 117110136316053)) (lf 139650795946142) (lf 69825364418591) (lf 3522847)) (node (lf 86441664369572614550798358) (lf 12101424440460528091144) (lf 1044961022799544484) (lf 3473761))) (node (node (node (lf 4630585349) (lf 14228324436) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 123709085556881) (lf 1657384043480219696)) (node (node (lf 1171471) (lf 1925155) (lf 1171471) (lf 1171471)) (lf 319511) (lf 68725718605909) (lf 9445881521099733975230)) (node (node (lf 118208171532423) (lf 16644636744) (lf 118208171532423) (lf 118208171532423)) (lf 1613893) (lf 140202699579599) (lf 3506487)) (node (lf 53328528793617) (lf 1044949476249731208) (lf 9076870068535266164902) (lf 3424615))) (node (node (node (lf 2617368583) (lf 109961632350236) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 14698602707) (lf 1859763)) (node (node (lf 82209907429036952849072140) (lf 15302197348) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094124061) (lf 123709890977949) (lf 3293443)) (node (node (lf 10404224882845128286226) (lf 15772336214) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 125908377182341) (lf 123710025212065) (lf 3375433)) (node (lf 123705863905425) (lf 7315628109) (lf 136904835670185) (lf 3359091))) (node (node (node (lf 40133315338245) (lf 13087522846) (lf 40133315338245) (lf 40133315338245)) (lf 11879702695) (lf 52232641470535) (lf 8389615707)) (node (node (lf 12013723795) (lf 1925300) (lf 12013723795) (lf 12013723795)) (lf 516155) (lf 9298167940976811278492) (lf 3326223)) (node (node (lf 33537319477269) (lf 139653278580836) (lf 33537319477269) (lf 33537319477269)) (lf 127007486189767) (lf 15504023779) (lf 3539285)) (node (lf 125905692598437) (lf 7449731143) (lf 8389500973) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 16644177936) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 53331750395977) (lf 140203773255855)) (node (node (lf 7379454313395251101828) (lf 13423108168) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 417811) (lf 8255135771) (lf 1153060609606910172)) (node (node (lf 7822230220957683957892) (lf 2031811) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 499745) (lf 123710025195735) (lf 3326245)) (node (lf 122606352326807) (lf 128106595147973) (lf 57731273482279) (lf 3195235))) (node (node (node (lf 10000343173) (lf 15436284006) (lf 10000343173) (lf 10000343173)) (lf 1925307) (lf 1008921229322190992) (lf 811091)) (node (node (lf 9961593105864873598982) (lf 2031779) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1396149972701069334) (lf 68725987057749) (lf 141304359002361)) (node (node (lf 963857191810515078) (lf 123159530176596) (lf 963857191810515078) (lf 963857191810515078)) (lf 46734143692805) (lf 9371954918371161194702) (lf 3277117)) (node (lf 6509830173) (lf 1794253) (lf 57731273498697) (lf 3309933))) (node (node (node (lf 9597689991) (lf 125354795368476) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 1531274456545771588) (lf 16712130791)) (node (node (lf 7674566190327676371080) (lf 2031784) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8389107757) (lf 123709890928845) (lf 3449251)) (node (node (lf 102815008792731) (lf 125359358771296) (lf 102815008792731) (lf 102815008792731)) (lf 8412670172895966150788) (lf 141302345474257) (lf 3490121)) (node (lf 303139) (lf 15906513101) (lf 909419) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 123155906297886) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 1540278906820018198) (lf 17114833147)) (node (node (lf 46731190509573) (lf 13422362691) (lf 46731190509573) (lf 46731190509573)) (lf 516127) (lf 53332690034719) (lf 3227925)) (node (node (lf 85837127663781805736280084) (lf 138553901154406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 127007083520135) (lf 59930430971973) (lf 3473751)) (node (lf 99517413499013) (lf 100949364644900102929432590) (lf 139104127590605) (lf 10201726992)))) (node (node (node (node (lf 1335431) (lf 10604445726) (lf 1335431) (lf 1335431)) (lf 1044928033423917192) (lf 53331750363153) (lf 1144045712696787118)) (node (node (lf 95117487743109) (lf 14362632278) (lf 95117487743109) (lf 95117487743109)) (lf 103366241173668) (lf 16846135515) (lf 1153060608667254972)) (node (node (lf 5838659591) (lf 17047249022) (lf 5838659591) (lf 5838659591)) (lf 565315) (lf 140202833862871) (lf 3195179)) (node (lf 8191210140627843104918) (lf 128106595147913) (lf 13208364209916567142438) (lf 3375461))) (node (node (node (lf 11074117765) (lf 16912679036) (lf 11074117765) (lf 11074117765)) (lf 3288702989) (lf 5839167571) (lf 2056439)) (node (node (lf 96217938927759) (lf 17046986878) (lf 96217938927759) (lf 96217938927759)) (lf 94905178124558541550665754) (lf 68725987057693) (lf 141304291885280)) (node (node (lf 87971199107220) (lf 15772319828) (lf 87971199107220) (lf 87971199107220)) (lf 117111747322053) (lf 9371950412022486253726) (lf 3440961)) (node (lf 88521357631633) (lf 1925327) (lf 128108608659657) (lf 3309935))) (node (node (node (lf 10134610055) (lf 16644276252) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 1531274456545656852) (lf 16577781975)) (node (node (lf 7674638256168252833928) (lf 1597620) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916399665309) (lf 123709890863261) (lf 3383707)) (node (node (lf 120409073901723) (lf 16644833376) (lf 120409073901723) (lf 120409073901723)) (lf 56630687899719) (lf 1013431976714698912) (lf 3293515)) (node (lf 1351843) (lf 15906611405) (lf 1958123) (lf 3416479))) (node (node (node (lf 110512261111943) (lf 16644292638) (lf 110512261111943) (lf 110512261111943)) (lf 16040583343) (lf 135804653068439) (lf 17114816699)) (node (node (lf 117108257235091) (lf 14362001475) (lf 117108257235091) (lf 117108257235091)) (lf 69823216705567) (lf 69825498701903) (lf 3293467)) (node (node (lf 103914654638221) (lf 16912449643) (lf 103914654638221) (lf 103914654638221)) (lf 127008023044231) (lf 13134550210374361710628) (lf 3440987)) (node (lf 8412490009117514285188) (lf 14027448463) (lf 1957999) (lf 10939924496)))) (node (node (node (node (lf 873787397950718084) (lf 1474712) (lf 873787397950718084) (lf 873787397950718084)) (lf 483373) (lf 114912858284177) (lf 1657385143260479568)) (node (node (lf 112710479093893) (lf 15302156388) (lf 112710479093893) (lf 112710479093893)) (lf 103366241058964) (lf 1810525) (lf 1720444884831944766)) (node (node (lf 87421443301511) (lf 125357748158536) (lf 87421443301511) (lf 87421443301511)) (lf 1614019) (lf 140202833862815) (lf 3326251)) (node (lf 18144022470673) (lf 936859236700815496) (lf 9076870068535266394310) (lf 3506533))) (node (node (node (lf 13221798021) (lf 11275567132) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 5839151123) (lf 2056419)) (node (node (lf 113810124955783) (lf 13423149128) (lf 113810124955783) (lf 113810124955783)) (lf 12550824091) (lf 68725718491165) (lf 3187075)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 117111478853765) (lf 12986944728738600452128) (lf 3547567)) (node (lf 123705863954577) (lf 1679437) (lf 128108608430249) (lf 3457393))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 117112082825364) (lf 16712122600)) (node (node (lf 82814444134824463330082835) (lf 15033860192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 139100905971869) (lf 139103053717661) (lf 3293449)) (node (node (lf 1286173) (lf 15301697636) (lf 1286173) (lf 1286173)) (lf 56630687883271) (lf 1153045214430625952) (lf 3391829)) (node (lf 1351717) (lf 5436465223) (lf 8389501029) (lf 3539325))) (node (node (node (lf 92919001325701) (lf 1376419) (lf 92919001325701) (lf 92919001325701)) (lf 401455) (lf 1108003719927611542) (lf 1711436586065690684)) (node (node (lf 99516339658901) (lf 15301640259) (lf 99516339658901) (lf 99516339658901)) (lf 140200551768223) (lf 52232909938719) (lf 3359007)) (node (node (lf 8117288054694580748428) (lf 16913465468) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8486466157489704943750) (lf 128108474179749) (lf 3318163)) (node (lf 6912532487) (lf 16040845519) (lf 8523735119) (lf 13087408144))))) (node (node (node (node (node (lf 286739) (lf 125353990062096) (lf 286739) (lf 286739)) (lf 783718705347707014) (lf 53331750412361) (lf 140203773452495)) (node (node (lf 110512261177481) (lf 1335363) (lf 110512261177481) (lf 110512261177481)) (lf 97318457409680) (lf 8255152219) (lf 141304224653501)) (node (node (lf 99516339626117) (lf 1597547) (lf 99516339626117) (lf 99516339626117)) (lf 4228358193) (lf 69825364353055) (lf 3326241)) (node (lf 86441664369572614550765582) (lf 12101532526851584983048) (lf 1062975421309026468) (lf 3490145))) (node (node (node (lf 2483200005) (lf 14362542166) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 123709085524113) (lf 1007715)) (node (node (lf 25840603766799) (lf 1335403) (lf 25840603766799) (lf 25840603766799)) (lf 4228276263) (lf 51133398294557) (lf 9445881521099197104318)) (node (node (lf 711652314142883974) (lf 138551887888456) (lf 711652314142883974) (lf 711652314142883974)) (lf 46734412161093) (lf 122609976598687) (lf 3522871)) (node (lf 6509830175) (lf 12175328519692063703106) (lf 9076870067985174806694) (lf 3457383))) (node (node (node (lf 2617434119) (lf 116558702215196) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 14430134419) (lf 1728691)) (node (node (lf 82209907429036952849072136) (lf 15436415078) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8389107771) (lf 139103053766869) (lf 3326211)) (node (node (lf 10404369013426501156891) (lf 16644751446) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8412670172896167502018) (lf 141302345490641) (lf 3408201)) (node (lf 725166411895472272) (lf 7315496973) (lf 1117020816129425608) (lf 3391859))) (node (node (node (lf 1188959098322862084) (lf 109961766567966) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12819243183) (lf 52232641372183) (lf 8389615675)) (node (node (lf 7748434236364146507923) (lf 2031796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228341791) (lf 1826911) (lf 3522833)) (node (node (lf 51129505521685) (lf 15435915366) (lf 51129505521685) (lf 51129505521685)) (lf 113812943986823) (lf 8634112179769926238370) (lf 3359063)) (node (lf 99517145063557) (lf 5302181903) (lf 68726792429645) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 138548129792016) (lf 1335429) (lf 1335429)) (lf 128104447385737) (lf 5436448841) (lf 1144045712696983758)) (node (node (lf 15944059559941) (lf 14227767331) (lf 15944059559941) (lf 15944059559941)) (lf 12550840499) (lf 104576584825608357357961242) (lf 1153060609606910140)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 401441) (lf 140202833862875) (lf 3211559)) (node (lf 105014032031895) (lf 110514274869385) (lf 13208364209916567371846) (lf 3228003))) (node (node (node (lf 11074084997) (lf 1245291) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 1008921229322158224) (lf 811059)) (node (node (lf 87420906365063) (lf 16912449571) (lf 87420906365063) (lf 87420906365063)) (lf 1531963) (lf 53332555767837) (lf 141304359002337)) (node (node (lf 88520954929289) (lf 125358553464916) (lf 88520954929289) (lf 88520954929289)) (lf 55530236715013) (lf 9371954918371161194654) (lf 3350935)) (node (lf 6509830161) (lf 1925325) (lf 7047274569) (lf 3342701))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 1531274456545771540) (lf 16712130775)) (node (node (lf 7674638247921714299016) (lf 16912810108) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8389107741) (lf 139103322218709) (lf 3482023)) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (lf 1630279) (lf 141302345474209) (lf 3195211)) (node (lf 319523) (lf 14027432077) (lf 876643) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 125354929586206) (lf 110510650499207) (lf 110510650499207)) (lf 11745419407) (lf 1540282755446259734) (lf 16980599003)) (node (node (lf 1243008891726479364) (lf 13423370312) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1040447) (lf 53332690001999) (lf 3211543)) (node (node (lf 85837127663781805736230924) (lf 139653412798566) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 127008023109831) (lf 59930162274341) (lf 3490135)) (node (lf 125906229502117) (lf 14027448519) (lf 139104127590573) (lf 85771570872336)))) (node (node (node (node (lf 1597575) (lf 1245219) (lf 1597575) (lf 1597575)) (lf 1044931881915957384) (lf 5436416017) (lf 7449976913)) (node (node (lf 95118293082253) (lf 15033172003) (lf 95118293082253) (lf 95118293082253)) (lf 103366241173652) (lf 14967070931) (lf 2089087)) (node (node (lf 10256777031044682629126) (lf 116561655005256) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 581699) (lf 123710025162911) (lf 3244331)) (node (lf 8191210140627843104910) (lf 128107132035269) (lf 13208364209366475784230) (lf 3391845))) (node (node (node (lf 13221601413) (lf 17046896766) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 6107603027) (lf 2023651)) (node (node (lf 113810124972175) (lf 1474728) (lf 113810124972175) (lf 113810124972175)) (lf 12819341499) (lf 68725718556749) (lf 141304291852512)) (node (node (lf 84122707067016) (lf 16644735060) (lf 84122707067016) (lf 84122707067016)) (lf 125907840344261) (lf 1843297) (lf 3473729)) (node (lf 123705863954589) (lf 1794243) (lf 128108608659625) (lf 3375473))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 121510330671253) (lf 140754200477928)) (node (node (lf 1204243) (lf 13423247432) (lf 1204243) (lf 1204243)) (lf 139100906021045) (lf 139103322218653) (lf 3178761)) (node (node (lf 837756402579759250) (lf 138553498501216) (lf 837756402579759250) (lf 837756402579759250)) (lf 47833655336967) (lf 1153045214564941984) (lf 3342667)) (node (lf 1368227) (lf 14832738445) (lf 1925347) (lf 3441021))) (node (node (node (lf 84122371432581) (lf 138549069316126) (lf 84122371432581) (lf 84122371432581)) (lf 16040452239) (lf 1108007568553951430) (lf 2072701)) (node (node (lf 99516339626131) (lf 14362894422) (lf 99516339626131) (lf 99516339626131)) (lf 8523341871) (lf 53332689936415) (lf 3391773)) (node (node (lf 121508719763613) (lf 16913358972) (lf 121508719763613) (lf 121508719763613)) (lf 8486466157489772093634) (lf 13134568226422339960868) (lf 3490139)) (node (lf 8412526040113556504708) (lf 14966972615) (lf 8523735143) (lf 11275468816)))) (node (node (node (node (lf 1089541) (lf 1245251) (lf 1089541) (lf 1089541)) (lf 10994736881380318609442) (lf 123709085573265) (lf 1657385143260479536)) (node (node (lf 918828891648401540) (lf 15435874339) (lf 918828891648401540) (lf 918828891648401540)) (lf 417831) (lf 53332555817045) (lf 1720444884026638398)) (node (node (lf 118208171548823) (lf 126457259802696) (lf 118208171548823) (lf 118208171548823)) (lf 1630403) (lf 140202699612375) (lf 3359031)) (node (lf 2214846493) (lf 8560226109437932765320) (lf 9076870068535266394278) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 12080873500) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234829) (lf 14430150867) (lf 2056403)) (node (node (lf 927837190414786694) (lf 14228455508) (lf 927837190414786694) (lf 927837190414786694)) (lf 16845856923) (lf 105181121531399715726917660) (lf 3195139)) (node (node (lf 17044376608787) (lf 125358687682646) (lf 17044376608787) (lf 17044376608787)) (lf 125907571875973) (lf 1585320401457250336) (lf 3211591)) (node (lf 88521223381137) (lf 5436448837) (lf 136904835899593) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 11275583518) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 990909030104334484) (lf 17181909224)) (node (node (lf 10134659219) (lf 15302295652) (lf 10134659219) (lf 10134659219)) (lf 851282596235411612) (lf 139103053652125) (lf 3326217)) (node (node (lf 33537051025429) (lf 15772450916) (lf 33537051025429) (lf 33537051025429)) (lf 98530627489893313900199942) (lf 1859683) (lf 3424597)) (node (lf 55528357404677) (lf 6376005711) (lf 7315693645) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 1474595) (lf 110511187370117) (lf 110511187370117)) (lf 401453) (lf 1108007568553853078) (lf 1711436586065559612)) (node (node (lf 117108525703317) (lf 15302418532) (lf 117108525703317) (lf 117108525703317)) (lf 105015844126878) (lf 69825364451359) (lf 3408159)) (node (node (lf 8117414157133615939732) (lf 17047683198) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1646665) (lf 130307497435301) (lf 3375457)) (node (lf 10847144907794593103878) (lf 14966972559) (lf 8523735087) (lf 109960827043856))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583015338118) (lf 5436465225) (lf 140203773452463)) (node (node (lf 110512261243017) (lf 1597603) (lf 110512261243017) (lf 110512261243017)) (lf 1466419) (lf 8255168603) (lf 141304224522429)) (node (node (lf 117110136348821) (lf 1925315) (lf 117110136348821) (lf 117110136348821)) (lf 4228358177) (lf 105785658228184424664121374) (lf 3227941)) (node (lf 88521357615255) (lf 12101532530700077023240) (lf 1062977070777794724) (lf 3514795))) (node (node (node (lf 4630683653) (lf 15033630816) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 1008921229322191048) (lf 1007699)) (node (node (lf 43432789811215) (lf 1925283) (lf 43432789811215) (lf 43432789811215)) (lf 4228276247) (lf 68725718605853) (lf 9445881518900173848766)) (node (node (lf 963857191877664914) (lf 139651399532616) (lf 963857191877664914) (lf 963857191877664914)) (lf 55530505183301) (lf 140202699579551) (lf 3391803)) (node (lf 2214830097) (lf 1695949) (lf 1908841) (lf 3506535))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 1744981) (lf 1126035161941164210)) (node (node (lf 114910844690577) (lf 1376363) (lf 114910844690577) (lf 114910844690577)) (lf 68723570860061) (lf 121510733455517) (lf 3350935)) (node (node (lf 10404369013426501148690) (lf 138552827412566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7822338331541218279556) (lf 123710025113761) (lf 3424585)) (node (lf 1008894837821505680) (lf 14027432133) (lf 1049465172316979368) (lf 3506547))) (node (node (node (lf 1188989884648439812) (lf 116558836432926) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 11879702671) (lf 1540282755446358086) (lf 8523833435)) (node (node (lf 1220629) (lf 16912908412) (lf 1220629) (lf 1220629)) (lf 8523341883) (lf 53332690034775) (lf 3522835)) (node (node (lf 51131384569877) (lf 15772467302) (lf 51131384569877) (lf 51131384569877)) (lf 127008023060679) (lf 1876069) (lf 3408215)) (node (lf 125906229469349) (lf 7449862223) (lf 68726792429613) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 139647641436176) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 6510223437) (lf 1144045712696983726)) (node (node (lf 42333143965709) (lf 14228414548) (lf 42333143965709) (lf 42333143965709)) (lf 12148170899) (lf 14967087323) (lf 1153060609606779068)) (node (node (lf 5838659603) (lf 16913031292) (lf 5838659603) (lf 5838659603)) (lf 1441185969645944864) (lf 123710025195679) (lf 3227943)) (node (lf 7010483411371519295630) (lf 128107132035271) (lf 13208364209916567371814) (lf 3309923))) (node (node (node (lf 13221568645) (lf 1925272) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 1008921229187940496) (lf 679987)) (node (node (lf 96216999387271) (lf 16912769148) (lf 96216999387271) (lf 96216999387271)) (lf 4228358203) (lf 68725987057741) (lf 141304358969569)) (node (node (lf 720660063086346376) (lf 126458065109076) (lf 720660063086346376) (lf 720660063086346376)) (lf 55531042086981) (lf 9371954918371161129118) (lf 3375425)) (node (lf 10625756950164884652048) (lf 1695939) (lf 7047258185) (lf 3211631))) (node (node (node (lf 11208302727) (lf 10469859356) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 1531270608053633044) (lf 17114783975)) (node (node (lf 7674638256168252850316) (lf 17047027838) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570745373) (lf 123709890928797) (lf 3514795)) (node (node (lf 120409073885339) (lf 15033262176) (lf 120409073885339) (lf 120409073885339)) (lf 47834058006599) (lf 141302345375905) (lf 3244363)) (node (lf 417827) (lf 14832738501) (lf 1007723) (lf 3375485))) (node (node (node (lf 92919001325703) (lf 126454441230366) (lf 92919001325703) (lf 92919001325703)) (lf 16040452263) (lf 12617996332616565440534) (lf 16980598971)) (node (node (lf 86321931657363) (lf 14227767363) (lf 86321931657363) (lf 86321931657363)) (lf 8523341855) (lf 69825498701911) (lf 3326231)) (node (node (lf 88521223397525) (lf 2031723) (lf 88521223397525) (lf 88521223397525)) (lf 118211393151111) (lf 13134568226422340206660) (lf 3539287)) (node (lf 125905692565637) (lf 14966989007) (lf 1067481769849749676) (lf 86871082516496)))) (node (node (node (node (lf 1335443) (lf 1335448) (lf 1335443) (lf 1335443)) (lf 1044931881915941000) (lf 6510223377) (lf 7449976881)) (node (node (lf 112710479126669) (lf 15033720928) (lf 112710479126669) (lf 112710479126669)) (lf 99517749035156) (lf 14967070875) (lf 1720444884832075870)) (node (node (lf 87421443301523) (lf 117661166649416) (lf 87421443301523) (lf 87421443301523)) (lf 680003) (lf 140202833862863) (lf 3260715)) (node (lf 8191210140627843072142) (lf 128106595131529) (lf 131407277777095) (lf 3424613))) (node (node (node (lf 11074183301) (lf 86871887822876) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 5704933395) (lf 2023635)) (node (node (lf 113811198713999) (lf 1376323) (lf 113811198713999) (lf 113811198713999)) (lf 12685107355) (lf 51132995575837) (lf 141304157634784)) (node (node (lf 87971199107208) (lf 138552693194836) (lf 87971199107208) (lf 87971199107208)) (lf 112713432342661) (lf 1585320401457348688) (lf 3506497)) (node (lf 88521357598865) (lf 1925339) (lf 136904835915977) (lf 3408241))) (node (node (node (lf 11208417415) (lf 139648446742556) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 120960574963908) (lf 140754200477928)) (node (node (lf 1543675923) (lf 14228553812) (lf 1543675923) (lf 1543675923)) (lf 103915996946589) (lf 139103053717709) (lf 3211529)) (node (node (lf 981886983818403986) (lf 139653010145376) (lf 981886983818403986) (lf 981886983818403986)) (lf 56629748359175) (lf 9445746397716005126304) (lf 3359055)) (node (lf 1466531) (lf 15906480269) (lf 2056427) (lf 3473789))) (node (node (node (lf 92918464454789) (lf 139648580960286) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 999917328870719638) (lf 68727731888189)) (node (node (lf 117110136283283) (lf 15033172035) (lf 117110136283283) (lf 117110136283283)) (lf 8523341855) (lf 69825498701855) (lf 3440925)) (node (node (lf 121506572181645) (lf 17046683755) (lf 121506572181645) (lf 121506572181645)) (lf 7896134315035445444742) (lf 130307766132933) (lf 3277149)) (node (lf 1368103) (lf 16040714439) (lf 7449927759) (lf 12080775184)))) (node (node (node (node (lf 1409359877) (lf 1597592) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 123709085556937) (lf 1657385143260282928)) (node (node (lf 918828892453732493) (lf 15436374118) (lf 918828892453732493) (lf 918828892453732493)) (lf 516135) (lf 68725987057755) (lf 9445881521099734106334)) (node (node (lf 118207768879239) (lf 13422649416) (lf 118207768879239) (lf 118207768879239)) (lf 1728707) (lf 122610245099679) (lf 3408183)) (node (lf 53328528793629) (lf 1044945627757707400) (lf 8781695141208057757862) (lf 3359079))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 14698586323) (lf 2056371)) (node (node (lf 927837191354310790) (lf 14362673238) (lf 927837191354310790) (lf 927837191354310790)) (lf 9224227824150620029082) (lf 123709890978005) (lf 3227907)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 125908377247941) (lf 1585320401323032608) (lf 3227975)) (node (lf 123705863938201) (lf 7315529805) (lf 136904835899561) (lf 3506545))) (node (node (node (lf 1122313) (lf 12080889886) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 120960574849172) (lf 2056315)) (node (node (lf 10403094675) (lf 15436513382) (lf 10403094675) (lf 10403094675)) (lf 1135011022429847708) (lf 9298167940976811344076) (lf 3211535)) (node (node (lf 51129237069845) (lf 16644866148) (lf 51129237069845) (lf 51129237069845)) (lf 98531217785703672605851654) (lf 6913040483) (lf 3473749)) (node (lf 1315075282931302404) (lf 7449747535) (lf 7315693613) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 1474723) (lf 110512261111941) (lf 110512261111941)) (lf 401425) (lf 9076798001593970114710) (lf 14020088513050138345532)) (node (node (lf 99516071190661) (lf 15435874371) (lf 99516071190661) (lf 99516071190661)) (lf 139650796044462) (lf 69825364418639) (lf 3440927)) (node (node (lf 8117414157133615890572) (lf 139654889193596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 44535120453701) (lf 1062977070778040516) (lf 3408225)) (node (lf 96218610196615) (lf 16040714383) (lf 69826438291535) (lf 116557896908816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x119a4c0c35308cd 0xa6a4c1c35909da 0x7ae08281eb05ae 0x261608281e50535) (w 0xbdc4c3c6610d35 0x262e21984689313 0x263633c86270895 0x1b2c36687d50ebe)) (q (w 0x16bc2ba87970f32 0x1a6a366c5db0652 0x16ec1ce498f8c4e 0x264e3e987949323) (w 0x148c23a49958f6e 0x1f7c3b249978ca2 0x26224cdc7431333 0x1f4c3e8499d89ee))) (q (q (w 0x19e44d0c77f133f 0x16724d2c5391347 0x1a624d3c6390c86 0x2c406649a98bea) (w 0x1a7a4d5c3b90142 0x5524d6c6370c7a 0x11a20b7c16f01be 0x18f422c49af8c5e)) (q (w 0x10cc22649b18d16 0x26d632884789367 0x1f7c3ee49b7823a 0x1a6c4ddc7cf1373) (w 0x26f633085030cfa 0x26fe08b811b0035 0x2706219811108d5 0x11de23b863708f9)))) (q (q (q (w 0x116a23ec51106c2 0x1eda4e1c1090676 0x186c33c89c5933e 0x27260dc8136938f) (w 0x1bd24e5c55f0b19 0x40c22c46f58fa6 0x273e2e1865c939b 0x22d447389d18d62)) (q (w 0x274e47288d511b6 0x27563b287df0eb1 0x1f0e36987c30c61 0x1d324ebc7d30e61) (w 0xe9436f89d98f9a 0x276e335868e8dbf 0x1f744eec7df0ef9 0x19724f0c53d13bf))) (q (q (w 0x1aac32a49e38d5e 0x10f429389b493cb 0x236442f88d711d2 0x1b3c3c2853c93cf) (w 0xda402e46cf8e6e 0x1e943de876a93d3 0x1bc43d8875093d7 0x18ac2b949ed874a)) (q (w 0x27c63e9875a93df 0x17042bf49f38efe 0x27de4ee876493eb 0x1b244fcc77f0a7d) (w 0x1d9423349fb8eb6 0x27dc23349fd8da6 0x28061b385a093ff 0xc3a3c2c7870f09))))) (q (q (q (q (w 0x1e1429d46cf8d9e 0xac40a34a038fce 0xd9c23d41478916 0x122e3e5875c8563) (w 0x1bde0b684510dee 0x119c3aec6270d2d 0x281e4f0869a940b 0x1a62504c33308ad)) (q (w 0x19ac3464a0b8cc2 0x79c4ae822c941b 0x11da507c1d303c2 0xbb434d4a1186d2) (w 0x1cba50ac6611427 0x1ab44ed4a178fbe 0x20f408188449433 0x6c407d885e9437))) (q (q (w 0x287e31c8294943b 0x117a510c1b1025d 0x6c40c84a238666 0x289e1eb8690944b) (w 0x28a624d85d90d21 0x28ae324864d1291 0x28b645e81031169 0x28be48a810311a9)) (q (w 0x11da518c7df0f69 0x40c49a4a338a4e 0x40c09a4a3591ca 0x24dc08188e6946f) (w 0x23a408189389473 0x1c643bd87529477 0x196251ec21d074a 0x248c48b8a3f8c9a)))) (q (q (q (w 0x290e14782949483 0xfa45024a4581ee 0x170c32d4a0587ca 0x29261b4801a948f) (w 0x1c6e10e86c70e35 0x84a525c43d08b1 0xb6c3474a4d80b6 0x26de29389b6949f)) (q (w 0x294629d89df1311 0x286c07d80fd11ad 0x294e2fa869c9437 0xe8252ac4db08b1) (w 0x1bba52bc39f078e 0x242c00d46ef8d8e 0x1ef43af490b9156 0x296e2278a598f32))) (q (q (w 0xb6c14a4a5d8ae6 0x285e50b87dc94bf 0x1d82530c9fb08a5 0x12ac4194a638f0e) (w 0x292618e8a4894cb 0x21aa533c5490d1d 0x84a534c1bf0362 0x2842535c1d303aa)) (q (w 0x145423b4a6d8a16 0x1e7e3ef879e94df 0x199c34d4a718f26 0x29d6336849894e7) (w 0x196238cc7190439 0x28c43ee4a778c92 0x85253cc6991463 0x293a53dc5bb0406)))))) (q (q (q (q (q (w 0x263c2344a7d89aa 0x1b4c3b287dd14ff 0x216c431801a9503 0x216e08e811f0232) (w 0x224c47a89bf10d1 0x12cc0b6485b90b6 0x223c4df886690c7 0x1f2c3ea49bf91e2)) (q (w 0x2a162ed86809507 0x288a543c64b0cb5 0x20c09b4a8989b2 0x2a364dd867a9517) (w 0x1f42547c4e51425 0x3e409c49d793ae 0x2a4e1e885f09523 0x63c1fa84970a55))) (q (q (w 0xce42c14497832e 0x16662cc8a86952b 0x1da254bc1a51025 0x2a6e3f18a998f96) (w 0x1f2c3a34a9d88ce 0xe1c550c781153f 0x1a7a552c53d1547 0x1f2435f4aa78cd6)) (q (w 0x2aae00387151553 0x15fc2c1824b0be1 0x9141258216955b 0xb641164aaf8be2) (w 0x2aa43a74ab185aa 0x14da554c3a5000e 0x1f4433e49a39346 0x268433e4ab38d92)))) (q (q (q (w 0x1c7255bc53f156b 0x13c4155853d13ba 0x15c238ec1a505d6 0x13bc23349dd8c4a) (w 0x1d6c3e987449573 0x2af62f5857e9577 0x160255fc2c1061d 0xb0414a4ac18bd6)) (q (w 0x2b164ef869a9587 0x281e17784f7140d 0x65c0c882b905fd 0x1b1636386c4958f) (w 0x85c2c182451525 0x15ba363c1e70b02 0x1e542258a938c56 0x14da3cac6c90eb6))) (q (q (w 0x13dc564c7e70f0a 0x1e1c3b6499d933a 0x290a391c7231597 0xc1c4c34acd81ea) (w 0x1f3c3f185390cfa 0x1da436986cb0efa 0x198421984670eca 0x192c32b43078956)) (q (w 0x2b3e330867c8d97 0x14e24d0c9a10a7d 0x10cc23349ff93fe 0x2b4e208853e95a3) (w 0x14e255acab50a71 0x19cc1164ad593ee 0x2b662f1867a95af 0x14f256dc7870e95))))) (q (q (q (q (w 0xca42254add882e 0x2b8624587d495bf 0x1764191867908a6 0x1a571c5810b06) (w 0x246a35fc6c10d7e 0xca446e46c18bb6 0x39c2294ae591aa 0x2ba620987f695cf)) (q (w 0x8b2368c6d10e49 0xcac48d47258402 0x2aac10e4aeb8662 0x2bb63a283809557) (w 0xe02577caa10a7d 0x1c5410e4af18822 0x2bce570844c8e2b 0x189c33c4af58cf2))) (q (q (w 0x2bde3ac87cf089a 0x18be314862f15e9 0xe9257cc6250add 0xb4c116474f8e9e) (w 0x275c3404afb85ae 0x112c313867c93af 0x1f46364875b0fa2 0x1e0c3ddc7bd0f75)) (q (w 0x2bfe29f862315fb 0x2c0629f8aa10701 0x2c0e20883290b5e 0x2c1619485af0701) (w 0x2c1e4b086ab12c5 0x19c4290814d0931 0x2c2e2088a609613 0xa52586c9930e89)))) (q (q (q (w 0x1ef43a44247848e 0x1b243ad84528e93 0x17b42c046c98646 0x2c46314869a961f) (w 0x1ae635d86b9000d 0x14e235dc4ad0899 0x13bc1834b13895a 0x2b5e2eb8ad6860f)) (q (w 0x11aa58ac3230895 0x11343ac86d30eca 0x13bc56a8ab88da7 0x2c5e33586a095ab) (w 0x160a58cc4331571 0x2540674b1b8686 0x11b44fb853c963b 0x22fc27788ce963f))) (q (q (w 0x2c8e0a480e49643 0x1a02592c2f90d51 0x2c7a593c5db059a 0x12b456a4b298822) (w 0x1e1c3cd85749657 0x2cbe03a80ca965b 0x4da598c1bd1001 0x11e445f4b33836e)) (q (w 0x2cde2ed8678966b 0xaee15e82bb0c8d 0x1de215ec9f70a6d 0x142628483a513b2) (w 0x4e2136c26d0191 0x24459749d98106 0x2c963398b24965f 0xc3a59cc0870271))))))) (q (q (q (q (q (q (w 0x1c8c2354b3b84fe 0x1d9456847238556 0x2cf629b877d0fbe 0x2cfe34b8a310c39) (w 0x126c2b7832308bd 0x2b842254b418c4a 0x176c5a1c3290d02 0x2d1e21e845a968b)) (q (w 0x1a6a5a4c7df0f25 0x18725a5c50305de 0x18ac2c64a7994f2 0xa4a5a7c46b169b) (w 0x18cc31c868d0af2 0xa4a2bcc65d0cb2 0x914346863f047e 0x2d4e2fa869696a3))) (q (q (w 0x28f25aac4b90899 0x1f725abc13f0282 0x28c431047dd9692 0x2d6e3e587e296b3) (w 0x192c2d885630b41 0x2d7e04a817e96bb 0xe225b0c6070459 0x2a0c3cb4b639576)) (q (w 0x2d962ba867b1507 0x11d25b3c51108e9 0x113a5b4c4430a16 0x11325b5c32913de) (w 0x1e9a5b6c98b13aa 0xc8c2c24b6f8f0e 0x12e4579867c96e3 0x2dce4f5846a95e7)))) (q (q (q (w 0x2dbc3a54b758b26 0x2dbe3e987a08e97 0xe125bbc1db0535 0x180451e4b79961a) (w 0x18ac2c846018bfe 0x2df64cd838496f7 0x1ee25bfc5b70cb5 0x13c09b4b818f96)) (q (w 0x10cc1a986d29707 0x4e401682968da7 0x140c4c44b8581fe 0x2e265388570970f) (w 0x16425c5c9950c39 0x1db431687870f4e 0x2e36312858c8edb 0x1c8e235876d0e45))) (q (q (w 0x1db6268841f0ab5 0x2e3e2288ae10cfd 0x15ba3cbc7cb0f2d 0x17643464b9194b2) (w 0x2d6e5ad87a29727 0x16125cac76b08cd 0x1ef43d24b978522 0x1d6e5b7875a8f4b)) (q (w 0xdf42198ae5089d 0x2e6603e8a9096df 0x19ea052c0a516ad 0x176c5b24b9b8bb6) (w 0x140c43a4b658652 0x1d825cec94712fe 0x1e623b0c5db165a 0xac09947998f7a))))) (q (q (q (q (w 0x16c432d47bd826e 0x3ec14d4b2d8c96 0x1d1e5c08746973f 0x39c347863f0529) (w 0x2e06225844f0936 0x76c31f8b930ae9 0x11aa5c9c29b052a 0x52c15f4b7b96f6)) (q (w 0xafe54d898a8297 0xa6a5d0c3230ae5 0x2dda5d1c02b005a 0x15c1024ba581ce) (w 0x2d243b2420584d6 0xca423585731693 0x2e1a5d3c55f06a6 0xafe0888503057e))) (q (q (w 0x39c07d8b5510a5 0x2eae02885a09753 0x188a5d6c10308b5 0x18ec3504baf938a) (w 0xa4a5d8c64f0b4a 0x2ed62c08bb38c86 0xa5a5dbc4150711 0x10f45d64bb98c86)) (q (w 0x1b1636280069777 0x11da5dec50b08ed 0xd4c2c94bbf8a26 0x2f0e17789bc9783) (w 0xb7a5e2c4b90cf9 0x7c414b4bc7844a 0x112c0af81829793 0x1f2c3ac86ff089e)))) (q (q (q (w 0x11a43b287690fbe 0x1a720afc4330652 0x1d962fa830f142e 0xe823b4c55f0b1d) (w 0x91c14b4a1786d6 0x2f2e28989b4848f 0x2f3600580090255 0x2f3e3f38acb08dd)) (q (w 0x15e412584d10bdd 0xa4c319868d0d1e 0x1d922bcc6590c72 0x2dda5e8c50305de) (w 0x17cc3544b778582 0xb3425c8bc297a7 0x2f5e2a6813897ab 0xc3c39cc73b0e71))) (q (q (w 0xc3a5edc7e917b3 0x10543114bdd85de 0xd4c2af859097bf 0x2f8e54d846897c3) (w 0x2f962fa835316e9 0xa5c22d833903e5 0x4a4008812697cf 0x4a65ad869c824f)) (q (w 0x1e8a3b0c761089d 0x133422c47a38f96 0x2fa6191803c8f97 0x116a5b6c43316d9) (w 0x275c1874beb805e 0x2f6c5a549d78bb6 0x2d925f6c2ef0cc2 0x1cec3814bef8cc2)))))) (q (q (q (q (q (w 0x2a3654689868e07 0x2fc64b582cd1099 0x2fce49282cd1085 0xa5c123857d0bdd) (w 0x117c4d8864507a2 0x2fd608184cd139a 0x13345fa85d11361 0x44443a4bf58206)) (q (w 0x8b417c86a297ef 0x18cc3534bf995ae 0x44443746a58d4a 0x249419489608d4f) (w 0x2ff6147812a97f7 0x7ca5ffc503130d 0x812124c0330492 0x74c124420583aa))) (q (q (w 0x18362e9860c8493 0x18421bdc31d06f5 0x174c30746118ba6 0xdd618e83748c1f) (w 0x15921bcc31d06f1 0xc741bb45658642 0xd1618d834486ef 0xd1a1a5c31b0695)) (q (w 0xc6c1a443478636 0x81e0ea82068693 0x17ba309c5d30c25 0x17442f845ef8ba2) (w 0x7ce0e981f28be3 0x196a0fac1d303e9 0x17242f44c018c9a 0x7f60e681fc8bd3)))) (q (q (q (w 0xd7a1aec31506b9 0x72c0ef435f862a 0x180e2e5860283bf 0x29ea2b0c5cd0ac1) (w 0x6f45974a7b80e6 0x2dfe3258b7e965f 0x2d425f0c5ab17c1 0x17445574b5185b2)) (q (w 0x2fbe2d78bee955f 0x2d92502c4ff1409 0x16b45f24b658b5e 0x18062e5860097cb) (w 0x1a4d5c0151355 0x1af400346c38d86 0x36e37380da800f 0x87235ec7130439))) (q (q (w 0x1c9c159421d8e2e 0xace39482b28dcf 0xe92389c74d0749 0x1d4c1d247178ea2) (w 0xe963aa83a48e4f 0x12321f5c75707d5 0x1dd424647298ee2 0x12363b9848c8e9b)) (q (w 0x15823a8c78d0ac1 0x1e2c2b047538f22 0x15863c785608eab 0x18c23abc7c50c61) (w 0x1f7c37d46318f8e 0xfae3ef83ea8df7 0x1ca2373c7d30dcd 0x1f4c3ab47298fa6))))) (q (q (q (q (w 0x1c063c387008eaf 0x1be23a6c7870e99 0x1cec37246f98e76 0x36e39d80da8dcb) (w 0x1a159c73b0565 0x1f3435e40078f9a 0x1c4e3e687128d7b 0x1b6239dc7cd0ea9)) (q (w 0x1f2437546d98f92 0x1c1e3e487068dd7 0x1cfa387c7c90e1d 0x1f243a8473f8f92) (w 0x8763d8821c8ea3 0x1b6a38bc7b10e2d 0x1dec37946db8ef6 0x1b0e3bd86c28de7))) (q (q (w 0x1b8a393c77b0e4d 0x1cb438546e38e5a 0x1c4639687108e17 0x1c1236ec72d0db9) (w 0x241c00d47058e5a 0xebe1d7801a8e5b 0x6a18fc31f0035 0x220c00d431b8636)) (q (w 0x1dc6482801a8eab 0x6a188c3110035 0xc8400d431d863a 0xea61d4801a8643) (w 0x6a1dac3b50035 0x23f400d47739172 0x1dee476801a8eeb 0x6a3c3c8f10035)))) (q (q (q (w 0x244c00d478b921e 0x1e3e47a801a8f1b 0x6a3c8c9010035 0x23e400d47b1903e) (w 0x1f1e469801a8f8b 0x6a3e4c7fb0035 0x641dc401b9082 0x1f3644383b88033)) (q (w 0xee2007c00f0771 0x229c3e64015802a 0x1cb6453872c8773 0x1d522b2c1d90ac9) (w 0x22943b841c98392 0xc4644283108eab 0x1d4a190c1d90641 0x7442b0475383a2))) (q (q (w 0x1cee0e8873a8ac3 0x1dca3a8c1d10ea1 0x226c3ba477190f6 0x1dd6445877a8ee7) (w 0x1e2a3bdc88f0f0d 0x22cc3c64787915e 0x1e36449878e8f17 0x1ec23c7c89f0f21)) (q (w 0x225c3e24791902e 0x1f1643f87c68f63 0x6a3e3c7f30f91 0x694503401b9072) (w 0x1b1e2df86c68f93 0x1c723e6c0091355 0x16ac5d3471d8222 0x1f7e2ec85848fa7)))))))) (q (q (q (q (q (q (q (w 0x117c220833b063d 0x7ca3f9c4cd08b2 0x1fee14b8247005a 0x3c00a80191215) (w 0x2f3409a481f92e2 0x145c00a4839805e 0x93c34748418a1a 0xf4431e88838bde)) (q (w 0x13344d8845908be 0x2e6c0b08678910b 0x1f84381899f0306 0x140c17b8b870fd2) (w 0x7d20b0c5db0cc2 0x29ec443c213047e 0xa52447c2030b76 0x18fc339824705be))) (q (q (w 0x229614782968ce7 0x176c5ef48a783ce 0xd4c46f48b984fe 0x9cc17e48d391aa) (w 0x23b63358aa70d46 0x11b421d83550d7d 0x13ec39348f188d2 0x17d446f48f58a02)) (q (w 0x258c194892691f3 0x24060f2829691fb 0x1a2a482c2cd1079 0x110418d48839106) (w 0x243e22f89cd120f 0x1bda489c2eb10c9 0x2e6a046c331011a 0x264c4cf86811682)))) (q (q (q (w 0x1bde45c85db0f6e 0x29c0c180a50309 0x1e642b840a5830a 0x16942f98698814f) (w 0x21ca4d5c63b0cbe 0x189433c4a078a4e 0x2d064c9899f0ae2 0x2aa621b84351551)) (q (w 0xe225d3c4110711 0x76c2b94aef95de 0x112c073862b0536 0x92c2f74bdf88a6) (w 0x27c44c98bde9807 0xa4c1e98c02980b 0x18cc31c868d0d1e 0x301e33586a29807))) (q (q (w 0xe92604c4e914e5 0x1a42605c409081e 0x177430d4c0d8c7e 0x304631e847a981f) (w 0x28a629f8a290c45 0x52a275c4eb0a71 0x139434f414b851a 0x172c30e4c138be6)) (q (w 0x4840724c158b92 0x3d40a4828f088a 0x1c9c3d585e881cb 0x305e4ef85388f57) (w 0x306624e84e91812 0x301a60dc0e7089d 0x12742754c1d8ca2 0x307e1e985ee89d7))))) (q (q (q (q (w 0x1caa610c51d103d 0xd2210ec2d1043a 0x13dc34e42d18076 0xd941cd472b85ee) (w 0x136c08384589847 0x309e1e9868e984b 0x2822614c361132d 0x1d1c1c44c2b89ae)) (q (w 0x30b608484588e8f 0x157c617c5f50b19 0xd341b389691863 0x30d62ec861a9867) (w 0x1a6a61bc40f0a7d 0x48c5084c3985e6 0x30f62ed856e9877 0xc4c18c88fb121a))) (q (q (w 0x31063308b9a987f 0x2d062ed84ab1681 0x11da621c5cf0cf1 0x199433e4c458a4a) (w 0x1aa2624c2c7188f 0x96434c4c4b8ca2 0xc4c225425784ae 0x17342b84259862e)) (q (w 0x174c1378ab0989b 0x17246214c4f83aa 0x311e1628c469887 0x2aa2628c0470b21) (w 0x9642268453065e 0x31561f3858c98a7 0x1146284c5787c2 0x31662af856e98a3)))) (q (q (q (w 0x316e2e785cb0d2d 0x166a1e1c3c30add 0x157c6284c5d86ce 0x31362e48c4c98a3) (w 0xc6a57ccaf90cf5 0x543b94c5f8076 0x1a8a630c00f0032 0x74c62f4c638d6e)) (q (w 0x3196272847698bf 0x3192633c1db0ae9 0x17342b74c69869a 0x19a434c4c6b8b92) (w 0x116c1e784e298db 0x31c600c831c98df 0xe82639c73f0e9d 0x543c64c758806))) (q (q (w 0x31de4a18019001e 0x2a8629e8aa10711 0x1aa2159c2890565 0x91c5f34c798c76) (w 0x31ee4e1828f01ee 0x112a551caa30a7d 0xdb42d24c7d886a 0x3206541856e98ff)) (q (w 0x1a5a641c2f50e31 0xd9c1d04c858be6 0x116c1e78348990f 0x2c07b8c8988b2) (w 0x305e60b89869917 0x116c1e7800f0691 0x18ec2ce4c8d88b2 0x1a7c31d859a991f)))))) (q (q (q (q (q (w 0x324e36887a89923 0x325627984e90e4d 0x325e27984e90e9d 0x283264cc99318d5) (w 0x126c3ca4c9b8d56 0x19ac64d868f0bb2 0x327e2ed8622993b 0x14e2650c3ed084d)) (q (w 0x12cc29c4ca38956 0x75c0e98292994b 0x32a631f8296994f 0x32ae60282c10fa1) (w 0x32b625585db0f29 0x31c61b0836918e1 0x32be3118afd0a75 0xe82658c43d1385))) (q (q (w 0xd2c1cf4cb380da 0xfbc1d04cb594ae 0x15962ea8564996f 0x32e61d0802f0731) (w 0x1132657c417195d 0x32f629c8cbb93e6 0x2a9c65fc2730c21 0x309c64d4c1d983a)) (q (w 0xcdc210839a984f 0x111418f433780f2 0x14e44ef86969983 0x33161a5839a9987) (w 0x184a663c9df130d 0x12ac3664cc987e2 0x31561a88c549997 0x333619385e50add)))) (q (q (q (w 0xb841758a070d51 0x333e1e88348940f 0xd7262bcc570a79 0x298c22540498092) (w 0xcbc4c64cd18f36 0x334e4cf89f10bca 0xf7e1ef83db0b19 0xd341c04c5798ae)) (q (w 0xc4c1c088ea99ab 0x147423a4cd7862a 0x8e611c81de99b3 0x16662cd85990b39) (w 0xfdc1bc4cdb8c92 0x11c41bb45978b2e 0x56266ec05907ea 0x2e143b8415981c2))) (q (q (w 0x6e408b811b19bf 0x338e208853699c3 0x13dc45f8651119d 0x44453f4ce589e2) (w 0x339e32488cf05ee 0x297e31c80fb14bd 0x22ea589c1ab1625 0x262c1a9810d1516)) (q (w 0x9fc3fa81c315a2 0xb043f187651532 0x22f42fa85790d3a 0x193445f88c917ea) (w 0x1ac4176864b118a 0x3ec14a4a8b9196 0xb3445a883b19d3 0x1562675c6390582))))) (q (q (q (q (w 0x271a676c5190832 0x22d2677c5f50cc2 0x1dc403e813901fe 0x2f2678c1170236) (w 0x2f60c9819104e2 0x22d2679c7570fc1 0x4dc038877101e2 0x33c667887bd0266)) (q (w 0x2cfe2fa8661167d 0x2e6a67ac6b10cb1 0x2e6a67bc7e1133e 0x2cfc3f0899f0612) (w 0x140c2ed866117fe 0x20ec0ce8a8a97ff 0xbdc5ff88cd14fa 0x22fc46188cf0a06))) (q (q (w 0x169c2de86330c92 0x217432e8659147e 0x22d45bf88c519e2 0x2e6c184861c94fb) (w 0x16f44618bff8bb6 0x28c0684cf98b4e 0x1fd40c284250106 0x1c0c13c827f061a)) (q (w 0x22fc28181110fd2 0x1eec67c865b0c9a 0x26a43f0899f0fca 0x2dfc46285f505de) (w 0x233c35888cd0cc2 0x33c442e8a7d0d5e 0x1fd407d89d8861b 0x1d940ce81a11076)))) (q (q (q (w 0x33ac45f8503061a 0x1eec67c865b0c9a 0x26a43f087e5133e 0x233c33085f505de) (w 0x29f435886af119a 0x217445a8b7f118a 0x894181430d99e2 0x1abc53b42258602)) (q (w 0x58608881608603 0xc41ea81770141 0x32e06580d10486 0x5de2ed866114f1) (w 0x4e2121c30d1195 0x2332181c07d01fe 0x28fc4d486b10cc2 0x2f4439788bf1372))) (q (q (w 0x1ac42bc430d861e 0xc3416082cd119a 0x9fc4628301119e 0xbac46588b516fe) (w 0x150c533430d9192 0x20ec18687f487ab 0x6e40df81c310ba 0x119a121c2430332)) (q (w 0x15dc441430d89ca 0x1dac3dd861a8a87 0x13942ec8ad10bea 0x156c2aa868b0806) (w 0x1f9c34e45778b4e 0x2174565850313b3 0x4cc0868ce108d6 0x17d434485850522))))))) (q (q (q (q (q (q (w 0x197446485c70af2 0x10cc18088cf0c6a 0x192c4628353117a 0xd1c45d8a3f117e) (w 0x33d431c8b8509a2 0xd4c2bb86b117ea 0x22fc46288bd05da 0x192c5fa8633119e)) (q (w 0x33d4180865d147e 0x22ec46588b50d62 0x140c54545778486 0xc0451f88cf117e) (w 0x232c45a86b119ea 0x15dc0cc81b910ba 0x233c13f8bec8aef 0x196451f8649117e))) (q (q (w 0x6e442e81991196 0x20ec16681c30fea 0x15e62bb88cd037e 0x2e6c4628b2d1185) (w 0x1cc44dc899f1352 0xbbc13f830f0e5e 0x232c35788cf0cc2 0x20ec3fa82cd0af2)) (q (w 0x6e40df81c310ba 0x15e62bb88cd0332 0x22d451687fb0271 0x14454784768b8f) (w 0x26cc45f811f026e 0x1f3c3ea89b90916 0x1dc416684b9159e 0x3ec07880ff1076)))) (q (q (q (w 0x198445a80e7145a 0x126c4de4689919e 0x2a644e088bd121e 0x2e1c46287e306a6) (w 0x21743fd88bf165a 0x1dc408b80e30232 0x230a487c04d10f6 0x26f62ec85db0b0a)) (q (w 0x9fc4de8baf0cf5 0xb0432d85a7082a 0xbc31c86430fea 0x2e1403a8ba3005a) (w 0x1a2409c88cf0cc2 0x2b0a516c8b50602 0x28b43b8890f01c6 0x4cc09c804d05da))) (q (q (w 0x22d418088cf0d12 0x10543a388b881c7 0x22ec07188ca8d13 0x15e42bb88cd0486) (w 0x18943158b8e81c7 0x1e6c53184508487 0x90c33f856f0c4e 0x13e0278baa88a3)) (q (w 0x16422bbc3231379 0x119c236862b0546 0x11a22bcc9990f3e 0x1d1e3be867f9332) (w 0x196c0db8ce710b9 0xe1420985a70fea 0x43409a805f0706 0x26e454f835308da))))) (q (q (q (q (w 0x1df43c088c51332 0xdf41a48539165a 0xf3c24d83230332 0x1a021c1c45b08b2) (w 0x14e24dec5db1902 0xd4c4ff47478e8e 0x299e1e885ee945b 0x29e63308ab30fc1)) (q (w 0x1d1a53ec0750271 0x2a2e45f8b210866 0x2a12559c9991301 0x2a1629c877f133e) (w 0xc7a561c4170c45 0x16f432d4b8f80e2 0xca403888ba9757 0x1dfc5d18c050ee2))) (q (q (w 0x12ac54285390582 0x13942788b34975f 0x22ec1948aa0966b 0x2e8c3b8841700e2) (w 0x2cd45d788cd05b6 0xa3c465865b0b4e 0x21743fa86390c8a 0x6c40de805f0ff6)) (q (w 0x230409981350332 0x230c45a80fb01c6 0x2e8c3b84baf917a 0x177c10e4ba3809a) (w 0xaac0c2857104b6 0x1dfc36887031326 0x19a4367853d0f12 0x13dc17687c90c4a)))) (q (q (q (w 0x1fd413f84170332 0x4e40d881bd10ba 0x169c35588cf1746 0xa1c147865b0cb2) (w 0xa6c14a81db0c72 0x231c43c88cd05b6 0x43445a80fb02b6 0x9fc20b8afe843b)) (q (w 0x12ac5d1c5db04b7 0xa3c3b84bf58b4e 0x4e402687fb00ea 0x2a12640c0fb037a) (w 0x2fd432d8ce519d6 0x337a542c4ab034a 0x6c408b811b0c72 0x2a145fa885d0cb6))) (q (q (w 0x22d445e821d035a 0x2a1625588cc843b 0x32043fa821d1195 0x38c46088c3175e) (w 0x1924545421d916a 0x17dc3934a8b8c9a 0x19f431087190cc6 0x17844cf87bb188e)) (q (w 0x2bfc3bf87830bc6 0x22ec208827f0a7e 0x2a2c32d85a70b7a 0x2bec46682530956) (w 0x21e446482c105b6 0x22f443d88c7116e 0xd4c58f4baf835a 0x1044640c4f117eb)))))) (q (q (q (q (q (w 0x22ec42e88bf19bf 0x1dc42de811b023e 0x7c431c828f0cb6 0x6b45d7829b052a) (w 0x3ec59688c5021a 0x22d407188c11196 0x4445d74ce1843a 0x18e43268295117e)) (q (w 0x2ebe59688c501f6 0xb040288c650d9d 0x31965e482950116 0x2cd423d834d1549) (w 0x22ec02f8c650c8a 0x22fc0888c8098cb 0x9fc45d82eb18ca 0x169c2de88bb0822))) (q (q (w 0x2cb44628baf0cb6 0x217409a81ad0182 0x232c07d81330362 0x87407188c119c2) (w 0x2a143a3421d916a 0x69421984f105b6 0xa3c42e88bf052a 0x1d43b881170232)) (q (w 0x4cc09c810d009a 0x3ec10e87f5037a 0x22f445a80e31182 0x7ec13e8aaa843b) (w 0xb04155830f03f2 0x7c45e4829b050e 0x46408f8771003a 0x60c45f813f027a)))) (q (q (q (w 0x231c45b88791316 0x15da00ec2eb021a 0xb343e886811772 0x1aac3b888cd03e2) (w 0x22fc4678119023e 0x266400e84f109ee 0x1ce43688703133e 0x14fc3c4877f0efa)) (q (w 0x19642de88bb0822 0x12b40868a8b0cb6 0x2cb446281ab117a 0x2cd422288be803b) (w 0xde209ec4f119ca 0x111423d847907ea 0x10cc51645778c9a 0x1dc409e8577117e))) (q (q (w 0x20c03480751176 0x22f4256801d026a 0x7659688c50356 0x45c08d80750ee1) (w 0x4f60db81330272 0x7600e8a2d90ba 0x6dc542c11b026d 0x4443a34aab80d2)) (q (w 0x2ebe2198b3589e2 0x31962fb83510b19 0x21e435d862b1552 0xcac19288c7116e) (w 0x27c43cf84ad08a6 0x104429f877f0efa 0x196c2d385bd1176 0x21745d788bf0c9a))))) (q (q (q (q (w 0x3c43b8803f1556 0x231400e80e701fe 0x6ac45e84ad165a 0x233c20887c8803b) (w 0x112c46686270d56 0x2b4c3bf89f11956 0x1aee45e88bb0652 0x2ebe17784f714a5)) (q (w 0x233c3558b271199 0x1df44cf89b9175e 0x19941594b278efe 0x9f43ed871b16ae) (w 0x176c4eb868104f6 0x1aac46682eb059a 0x13d42078c0b119e 0x14e429f84eb09ee))) (q (q (w 0x12b446388b710f2 0x2c9c07188c10356 0x169c35d85b7118a 0x12b43268a3f0cb6) (w 0x1fd400e88c30356 0x230445a821d1076 0x2312159c8bd01c6 0x196445d85b7164e)) (q (w 0x112c67383290cb6 0x1df44f889991372 0x10cc27885390efe 0x6ac25682b3117e) (w 0x20ec3fa801d1186 0x38c46088b5043a 0x3c43b8401d917a 0x2174555813d01fe)))) (q (q (q (w 0x7645a87f5003a 0xace3108afd0a7d 0x13ae13f84170bea 0x230c45d832914c1) (w 0x2c9e45e8b2d0b6e 0x233421889fb16a9 0x13ac46786ab136e 0x169c20b8b27118a)) (q (w 0x12b43268a3f0cb6 0x13ae07381ab117a 0x27c43bf84170a7d 0x13ac45f8433089a) (w 0x6ac45e84ad01ce 0x2c9e086813489d7 0xd341c98b031175 0x230c3fd864508f6))) (q (q (w 0x233c1a68a328727 0x231445d85f51546 0x17c1c98b2d0b7a 0xe4e2d3811d026a) (w 0x2a8c235805f164d 0x16f446288bb06a6 0x14fc3be8999165a 0x17d44624a338b4e)) (q (w 0x1aac2db8b27919e 0x2e8c19488cd1176 0x10cc2258a331186 0x27c432c8393117e) (w 0x1eec2d386210efe 0x105c13f853f0f06 0x192c3248b268727 0x9fc2d386210726))))))))) (q (q (q (q (q (q (q (q (w 0x105c29f87830f76 0x2c841508a528727 0x192454588c5119e 0xe4c32d864d0c96) (w 0x105c29f877d1372 0x6ac45e84ad09d6 0x87441d80e31182 0x22fa1c9c01d116a)) (q (w 0x13ae3268a8b0222 0x2cb42db86bb1185 0x169c45e84eb0cb2 0x19f43318a3c8d77) (w 0xb3462385e30bc2 0x17e446786ab119a 0x1eec31085f7175e 0x1df43c1899f1372))) (q (q (w 0x21e429f8aff0efe 0x23140d588c7116e 0x169c13f84170d76 0x2174275865b0cb2) (w 0x12b445a801d0726 0x38c46081ab117a 0x76465821d1076 0x232a10ec0f11485)) (q (w 0xec0f9857b0cba 0xa5414b82470d0e 0x18dc31c8bad139a 0xe4e45a801d0206) (w 0x13ae1c986591195 0x71c35dc41b0199 0x4d409c811b00a6 0x7cc1a4823f00e2)))) (q (q (q (w 0x232a41dc03b0492 0x20ec463c57b0cb6 0x317c26284d7002a 0xa3c5d689cd184a) (w 0x232414a829b0c8a 0x22d400e810301c6 0x231c0f9483b8726 0x117c32282970076)) (q (w 0x20ec34382d9139a 0x74081839309d6 0x15ec0f94393916a 0x16dc1bd44eb8076) (w 0x1fd437b88bb0736 0x138c09e83a70792 0x5d409a8009179a 0x230c2e387fb03e6))) (q (q (w 0xb042d388cd088e 0x13ac22f843d087e 0x40c3228297048e 0x46c42e41f3916a) (w 0x28cc0cc81a50266 0x2f2445d87710822 0x117c24d81f30b7a 0xa5c12388bf09d6)) (q (w 0x19142188441087a 0x7ce45a81031182 0x21740cc811b0265 0x15e43c184f10a7e) (w 0xd4c1c087430e92 0xc8c08180e31182 0x744e6849b175a 0x14409a45c7916a))))) (q (q (q (q (w 0x171c45f811f08f6 0x231414784110ee2 0x15ec59688bb052e 0x38c46083390686) (w 0x2eb432d85a70206 0x3322e3c01d116a 0x9041d880bf084e 0x71c16f84e3043e)) (q (w 0xa5c08e8175051a 0xec01a81350272 0xf3c1a48009005e 0x1dc408f81349077) (w 0x20ec4e18c7b072e 0x27345d6810310f6 0x231e54186809077 0x16dc462855f1379))) (q (q (w 0x1bdc3fa48c58b4e 0x22ec1a48839027a 0x171c461883b118a 0x2734191849b079e) (w 0x38c16081f3175a 0xe4c46688b50206 0x74465865b0b4e 0x13c465787f4827b)) (q (w 0x176c42e88bf019a 0xc2408d811f00a6 0xe5446281350616 0x9241a48071047e) (w 0x13ac24d83cf1186 0x171c191803b18be 0x19141478bad139a 0x169c09e82950536)))) (q (q (q (w 0x38c46088cb0cb6 0x233445a801d0206 0x13409c413d8726 0x28b404541f38266) (w 0x4e4487804d05ee 0x2c8446783830266 0xb043268649117e 0x91c5f388bb052a)) (q (w 0x21ec5d682970076 0x232c31b86390206 0x7407188c1027a 0x761c988cd116a) (w 0xd4c4c08c130b19 0x4f666e8bb08117 0x160a124c34d0b35 0x268434043839772))) (q (q (w 0x17f43348a3c8727 0x119c34e869b07c6 0x27622e3c9991372 0x26043fac5f51596) (w 0x694278853c9073 0x3e403a812e9077 0x16c42b1857e80eb 0x230621e847a90bb)) (q (w 0x1f243be86270cfd 0x2b1429c467f8a7a 0x16c42b185988f93 0x16c432b48c38c96) (w 0x28141f545b18c96 0x26e44cc85fb069e 0x23164f5858c87d7 0x186a487c55f1879)))))) (q (q (q (q (q (w 0x17d45a989a19462 0x276621e8456937b 0x13aa502c649180d 0xca452e4a2d848e) (w 0x28ce19c84569463 0x2a2e4cc879f169d 0x1882562c2690d49 0x2d6c34c4b218806)) (q (w 0x2d3e5c8844e964f 0x10cc5f24ba38652 0x2f9613f86209763 0x114a00ec01d1031) (w 0x16a42b84be78652 0x10e43a34c138abe 0x320624f84e7184b 0x1162657c2ed1221))) (q (q (w 0x2a4266ec4570072 0x16e41bc4a9180f6 0xa3c62f4ce18b86 0x32ba672c29b052a) (w 0x2bc2657c5550d5e 0x1d2418983150b4e 0x33ae2f988c299cf 0x33c625681ab15a9)) (q (w 0x2f3a67ccbd510c1 0xc540888b870a06 0x13bc5894bcf862e 0x96625c82589627) (w 0x33ee3528275032d 0x1d1a0d1c1a315b9 0x4440cfc4f1033e 0x18141b1859a99fb)))) (q (q (q (w 0x79c14d4cff8c9e 0x144420c85529a03 0x6400783109a07 0x341619e839a8623) (w 0x4d2683c65308f5 0x194c1584d09810e 0x342e19c845a8563 0xfd623c83f508f5)) (q (w 0x5fa686c64d08f1 0x2040974d0f8332 0x1aac5024d11836e 0x11641e7845a940b) (w 0x31be63784589a27 0x265a68ac5c3116d 0x148c6864d1786da 0x346e2d3865a9a33))) (q (q (w 0x4ca68ec5f30b19 0x2d6c2c64d1f837e 0xc6418a85f51352 0x348e2dc88b69a43) (w 0x348447f8b2d187d 0x23fa692c90d0cc2 0x34544754d279a46 0x30fc2df88b69a53)) (q (w 0x11d402c84789a57 0xc4c18a8af09a5b 0x48c1b784769a5f 0x34c61768a5286df) (w 0x34ce326843d1a59 0x17d417681290b19 0x348269ac6ab1222 0xc5469a4d3785da))))) (q (q (q (q (w 0xd1c2c14d358632 0x265430d4d399582 0x348c5434d3b8ade 0x23ac6738b949a47) (w 0x2e5618b83150b6e 0x16bc1c08b0d187d 0x339e189831511f6 0x243433085ad1a6d)) (q (w 0x34de35786b11222 0x1a8a69ec06f1391 0x192465fc69f197e 0x35062778a149a7f) (w 0x291a698c4ef1a61 0xa8c2ca4d438c92 0x1f8c54c87a308de 0xc5c18a85f51a62))) (q (q (w 0x852698c4ef0632 0x1a1c14a4d4580de 0x2eb422f86451a8f 0x295607e8a549a93) (w 0x18d454a4d4b887a 0x30ee28a8c3a9a9b 0x353e20f83350735 0x29b623e8a6d0029)) (q (w 0xc4648180150621 0x47c1b48d4f14d9 0x9442f8490380e2 0x29b62208d0a84a3) (w 0x29d26a7c5630b05 0x70c09c4a758a16 0x1934038837a9aa3 0x345432d83a30732)))) (q (q (q (w 0x2f3c4794d5396fe 0x6e432d88610c9a 0xf3c488890d0aa6 0x273c1d186af0d62) (w 0x38e07185c3010e 0x196c4c985a71a49 0x23cc187864d0e62 0xbb45e7827f059a)) (q (w 0x243443087f9107e 0x6e40e181bf1222 0x154c35786b10332 0x1e5c61f45538aa2) (w 0x2b3c32d87d50b4e 0x23fc166864b165a 0xc04488890d1a6e 0x6e467c88f2979f))) (q (q (w 0x24445e78559147e 0x24342a9849b0602 0x134426988ef107e 0x38c47585530996) (w 0x119c4ea825881c7 0x243441f8a3f11e6 0x1344269854111de 0x139418b83150996)) (q (w 0x6e4299425981c6 0xe9c2ad8a3f09a7 0x354a299c3010756 0x16a447588fb066a) (w 0x169c54388ff1a6e 0x28543f089931a4a 0xbb427283a7121a 0x244407182590a66))))))) (q (q (q (q (q (q (w 0x38c29986b10602 0x2b62071c81d04b2 0x38c48442598596 0x14ce32c890881c7) (w 0x192c4888c2f11fd 0xc542d385330c92 0x19743cf89090632 0x197448445539212)) (q (w 0x24241808910907f 0x9fc20a862091df 0x1fe60e187f915b3 0xc44088851910c1) (w 0x156c272848f08de 0x23ac40e87f90ab2 0x28fc47988b7139e 0x17d42c687a71596))) (q (q (w 0xc6418b831511de 0x154c3da80e31212 0x20fc693883f0b4e 0x93c2f843119212) (w 0x18e42c082930aa7 0x23ec0f3865b0c6a 0x34842d385a9116e 0x23fa3fcc90d0cc2)) (q (w 0xbb43fc881d9a46 0x1abc358891111a2 0x38e48480e30622 0x1962188c4431a59) (w 0x16e432d483f8a8a 0x23443fc88ff10c3 0x152c2a78911195e 0x20fc29986af0d62)))) (q (q (q (w 0x14ce45b80e31212 0x16343d38adb19ad 0xc541be883f8b5a 0x192448885f50632) (w 0x23aa477c64b11fe 0x100c47dc8ef139e 0x242429988b701c6 0x32bc3fc88d0979f)) (q (w 0x2f3c358854b0a9e 0x23fc324891101c6 0x1fe648485330c96 0x14cc3fc854511f5) (w 0x38c2018909116e 0x33d42df8ce68a67 0x100c48488ef0cba 0x38c299841f11d6))) (q (q (w 0x34dc40e47f9916e 0x14cc20f88eb0ff2 0x23da071c90901c6 0x1d242d380e31a5e) (w 0x19ac04545339a52 0x19244c9879f187e 0x335c48887450e86 0x23fc51f88f31572)) (q (w 0x104445b85b90b7e 0x14cc3b58d1511d6 0xc6418b83150b4e 0x22e32e80e311ee) (w 0x23dc3258d3111fd 0x23fa299c65b01c6 0x14cc2d38b951a6a 0x23dc34a84ef0d66))))) (q (q (q (q (w 0x196a299c08b01c6 0x291c45b47f98c92 0x207629989110c92 0x335c3a289931a55) (w 0x10443fc88ef8b4e 0x207407188f711d6 0x22c29989110d56 0x1934477865a8a67)) (q (w 0x207633a853311e6 0x34542998c0111e5 0x23aa40ec81d11df 0x23dc40e841111de) (w 0x1114158481d81c6 0xc542fa883e8563 0x218241fc8eb0632 0x23fc29988f30c9a))) (q (q (w 0x23bc4758411107e 0x207448686ab1222 0x22dc07188f70116 0x38e4f0869c8117) (w 0x34a299c0870ff5 0x7dc10847fb812e 0x20fe1b183a0903b 0x11dc03883ef0735)) (q (w 0xde423a48b7823e 0x22e045890891df 0x292a47dc2030425 0xce44ec48ff8206) (w 0x2e5622184789223 0x29b25e7c0f1114d 0x1c409b4a6d81e6 0x30fe3558658985f)))) (q (q (q (w 0x4d2657c103052d 0x14ba66bc02f0072 0x21c09b4ce78756 0x14ce299813499f3) (w 0xe6a68ac1bf025d 0xbe40a5407980f2 0x3c407f877a8297 0x11e41b98cc09a43)) (q (w 0x184a660c65308ee 0xa341494d2384d2 0x11541a54d2583ce 0x193c2cd44558072) (w 0xbc417a8a3c9a4f 0x12ac3308cc29a53 0x31962d68c649a57 0x34be0d681a50fdd))) (q (q (w 0x1e42698c4ab0fa1 0x20bc00780150032 0x13042218a749a6b 0x34de15c815694eb) (w 0x354e20c841f0029 0x190431e8b970d21 0x355615a822c972f 0x355e347868b049e)) (q (w 0xa60198029041d 0x3366328844319b1 0x6426acc11b1441 0x132c5044d5b9a6e) (w 0x9d41ff86109413 0x357e0db812e9abb 0x11b23e9c4330fa5 0x35861a98be113d6)))))) (q (q (q (q (q (w 0x2ad26b1c5c310f1 0x359e2598d65859a 0x16e44448d611139 0x21e26b4c1cd0b86) (w 0x2dcc2c84d6b8b72 0x35b61a9859096e7 0x163a6b7c1d1039a 0x2eb44464d718bea)) (q (w 0x72c2b983230652 0x4244804d7383a2 0x35d619485729203 0x72607880ff0391) (w 0x23fa3aec75d08d1 0x7346b84d77899a 0x22626b8c5a703a2 0x170c2df88891ae6))) (q (q (w 0x35c43d0899310f2 0x192c45885a7113a 0x33d4180865d0c6e 0x191414b4d738d62) (w 0x4444e488589af3 0x7240994d7b821a 0x35ec42c806f0372 0x22a20e4c10d0222)) (q (w 0x79c54a48599ae6 0x216642c88149ae7 0x22c444e84ef1ac1 0x35860e686490c96) (w 0x281436882e10555 0x13bc5f088b10f52 0x16e46b4889d09ca 0x73c0e68d610cae)))) (q (q (q (w 0x35a62df865c9ac3 0xe1c446805f146d 0x4343d38adb160a 0x35845f083530822) (w 0x16e44448899113a 0x7342d385c30b7e 0x28fc4488859112a 0x22a443c865d102a)) (q (w 0x79c2e08bb4946f 0x28dc35588a8976b 0x31762b18c5c9ac3 0xd3430d83c10701) (w 0x11dc3898c0b1112 0x193437686ef148e 0x13bc2798891022a 0x30245d7810d09ca))) (q (q (w 0x1ed43f282ab0d3a 0x1e7c3d286d115b6 0x17d42c787a90f4e 0x73417688791152) (w 0x7440028003039e 0x21e2001c8a11102 0x2274454864b10c2 0x22546b088b10006)) (q (w 0x3fc14d400390b2 0x4562d38a86800b 0x18e42c086850525 0x226452381e70c6a) (w 0x22742d685a91112 0x28dc4548879022a 0x2262001c0030b4e 0x45644688891ae6))))) (q (q (q (q (w 0x2232094c1290b1d 0x1bb624d84ab11fe 0x1a02377c3d1068d 0x104431183090dda) (w 0x17d44588301112a 0x1e7c3db87d70b1e 0x15c43c989930f32 0x16e444c889d0bb6)) (q (w 0x222432d85a70b7e 0x73440a8879148e 0xc45681d10396 0x72443c46ed8c9a) (w 0xc0445882ed0556 0x1bb444881cf039a 0xc0445841c9902a 0x7366b5889d1ae2))) (q (q (w 0x17d442cca871139 0x22c433082ed0d32 0x1e943f481cd13c6 0x22b40e487210da2) (w 0x10cc3ab41c98006 0x35ba0e6c1d1039e 0x226444e85db1712 0x222443c85bf0b72)) (q (w 0x7440e585a71ac6 0x1bb44488003115a 0x22446b78858839f 0x1e4c3cf81cf0dda) (w 0x72c0e885db0ae2 0x2d4a390c003115a 0x22c444e866109de 0x291c42cc6490c96)))) (q (q (q (w 0x1e4c4dc87211112 0x7440e585db0ae2 0xc45686ed1122 0xe0a0e5c1c9112a) (w 0x113422580e70646 0x1fc404086c683a3 0x14fc44e81ad0ac6 0x291c44484111ade)) (q (w 0x26e43bf8859102a 0x7443ac89f10f3e 0x224445184ab0866 0xc45681cf0dda) (w 0x22640f381c9112a 0x18e465741d18396 0x223440a87218cb6 0x22640e781e703a2))) (q (q (w 0x13bc34b41cb8396 0x72c43c41d18cc2 0x73c35986568397 0x1fc60e480030d2a) (w 0x16a40e6811510f1 0x216444e87e10b5a 0x19843f886350c96 0x1bb44488003115a)) (q (w 0x72c0e781c9112a 0xc3fc88b08007 0x12ac4d94003839e 0xe00188a8822b) (w 0x14fa0e4c4ab19c5 0x110463d41cb8826 0x16741fb8376839b 0x1bb61e5857e839f)))))))) (q (q (q (q (q (q (q (w 0x2e6a001c00310f9 0x1fc633087c30f9e 0x294a40ac4a9186d 0x46415848598fca) (w 0x21e601d83468563 0x158243ecb5b16a5 0xc643a845618632 0x1d4e18c87528ea3)) (q (w 0x94218cc3190e75 0xf3c22a425187ae 0x1cee21e8d0c88ab 0x30fa440c1031a41) (w 0x192c2cc48898c92 0x223621e8d188b33 0x22e2448c5a91861 0x19ac33948958b5e))) (q (q (w 0x73600b81cc8ce7 0x15da44cc4b519a5 0x19ac61345778022 0x223e004888e913b) (w 0x30723d5c5c90f55 0x3ac04648a18ca2 0x228e31989aa811b 0xfaa344c5af0d11)) (q (w 0x193c63143eb89fe 0x19fe277867e9153 0x10b2456c6ab1939 0x14c2216c42f074e) (w 0x168a217c52d0762 0x322a296c59f0c6a 0x1aac44e45318882 0x168e039888e8b3f)))) (q (q (q (w 0xfaa41cc4ef1071 0xe465a43eb880e 0x12a41d2488f873e 0x18043a8489d893a) (w 0x8ec12f82af0e2a 0x310c33c89870d2e 0x267c3ab87290fce 0x3644c587671596)) (q (w 0x10cc045828b021e 0xabc38a40d98006 0x261c34b823b04be 0x267c3f38c430cf2) (w 0x44c23587671596 0x1ba437586b906aa 0x320a12fc0030116 0x19e44c3823b055e))) (q (q (w 0x2b2c4cf87e71886 0x1c52145c0030ece 0x1f3c62d86790476 0xbd43ab87c30fc2) (w 0x180600182a7055e 0xe94076815d0e99 0x1f843f3899f1886 0xd4c3a986010d36)) (q (w 0x1b141458467069e 0x22c08986bf0d86 0x50a12fc00304be 0x17ec393848d02ba) (w 0x310c4c38697055e 0xa2c4cf87e70de6 0x262c3b38acb1532 0x10cc04580d904be))))) (q (q (q (q (w 0xc941958329057e 0x1b143a987c281b3 0xd541a9810f054e 0x26e42338469130e) (w 0x50e001808b1332 0x1d6433e80d90899 0xca419581430f9e 0x176c3a940d98866)) (q (w 0xbd411d86310e36 0x19f41a982a7055e 0x11a44c38c5b0cf2 0x26644dc87d908ce) (w 0x364225875914c6 0x112a06cc0030866 0x576219832916c6 0x32ba12fc6ad154d))) (q (q (w 0x18dc31c8bad145a 0xd22145c1030cb2 0xe4a157c03b0af6 0x1632246c4110bb6) (w 0x18c62af860186a6 0x1e2a379c95d18c1 0x141a3a6c11f0232 0x11aa283c7130ef2)) (q (w 0x17742b7475386a6 0x22c631583270ef3 0xc35c86e901d9 0x22e607f8a7c8dd3) (w 0x26ae08c80f10265 0x2522516c2510079 0x21da51bc4f709e2 0x28de51b886909de)))) (q (q (q (w 0x14b21bac37500b9 0x6a44054a7d8c0e 0x2a1e30386a88353 0x44428182f714fd) (w 0x2d8e0ff820e94ff 0x267c2ed89dd1735 0x45c3d849dd9326 0x231c6094b898236)) (q (w 0x16942e98b60918f 0x643e34b618c9e 0x30764048015001e 0x12ac29b89f71315) (w 0x43c08986e8984f 0x95412e86209863 0x188411a87aa84ab 0x27845a9425d8c36))) (q (q (w 0x278635986588f57 0x5f4138824d1aa9 0x5ee0c98a2502f6 0x289607b88a70a61) (w 0x30de02b805b08ed 0x30fe026805108ed 0x28f25accb590d39 0x15cc2b883c10bbe)) (q (w 0xd9c5b443c18006 0xcec03c4b698ca6 0x310e3a0835e80f3 0xc27c84ff1479) (w 0x220c2f6868a98b7 0x2d5e0018b5698c3 0x1a35cc0030d71 0xc55440078006)))))) (q (q (q (q (q (w 0x1b1600186c49553 0x1b0a35fc0030d7d 0xc38c46c38006 0x29600180a48e33) (w 0x1c5238dc0030e35 0xc35e47158006 0x23c600188f08d7b 0x28f2629c00318a5)) (q (w 0xc2e34a3d8006 0xe0018d288b8f 0x318e2dc85bf12b1 0x317263dc48f0a5d) (w 0x21c10b4c5d8b66 0x104c4064c838b86 0x10444914c8b924a 0x16a40944c9d8b82))) (q (q (w 0x1b52094c55f0bea 0x20409b4cd38d72 0x20c44058ce3837a 0x13fc34e4d0d90a6) (w 0x34862088b589a33 0x32f2694c4110c41 0x4da6aac4e7093a 0x157c5184d6180de)) (q (w 0x1924325896c9463 0x3c00a87b09ac7 0x1ba26b5c9510032 0x9c0b180d7008e) (w 0x112c33e84671316 0x27c44cf8a99089a 0x34ac0e887e10fc6 0x13bc219808b0cc2)))) (q (q (q (w 0x34ae36283a482c7 0xcbc06b804707b6 0x119c4c58537004e 0x2a643c2844d0896) (w 0x1f843f187e713e2 0x34d26b7c4ef0866 0xe02264c4dd0992 0x329226ec405069e)) (q (w 0x179451e4ca58356 0x35ce03f87909ae3 0x35ee2dd8a7b042a 0x16726bec63f0d15) (w 0x35fe32186390b76 0x15ba392c1d50e49 0x30fc4f44b7996f2 0x11da6c0c11f186e))) (q (q (w 0x161a6c1ccc106f2 0x35c37441ef83de 0x13b4273874e81af 0x361e1928d2a9b0b) (w 0x362619d810108bd 0xeb42bf88790b01 0xdda43cc5d50ba2 0x19145d6437780a2)) (q (w 0x40c0f9829519ca 0x1d3c39f835e9b17 0x198427780d89b1b 0x4dc06e813881b3) (w 0x364633089a89b1f 0x2eaa6c9c5f502ed 0x10f44774d958c9a 0x28f2477c64d1a66))))) (q (q (q (q (w 0x16f432e4d978bc6 0x366e1a983809b33 0x310a6cec1031671 0x3e40974c438d8a) (w 0x368608784689b3f 0x1d3a5c1c0571705 0x1afc37484a5096e 0x257450785809b47)) (q (w 0x17542e8822b044e 0x2e865d0845c941f 0x15c26d2c05906f5 0xa1211dc2370476) (w 0x19244f24da78386 0x364e2d48d9293cb 0x36a603d81e50425 0xa4c14b80fb05bd))) (q (q (w 0xd6c0898b7a9b57 0x36b607d885096f7 0x1aac4ae85db12e9 0x2a443964daf8b7e) (w 0x21446d8cd8f1556 0x6940d5882f10e2 0x128c33c4db38332 0x18543184db58cc6)) (q (w 0x10cc56f4db7960a 0x11da6dcc4cd1266 0x18e41494dbb823a 0x36fe02d837a9b7b) (w 0x28f2507ca0f1191 0x266c5824dc18bf2 0x10441a9898112ba 0x24cc219892110f2)))) (q (q (q (w 0x37c038872c90f3 0x64c09981370f7a 0x44442888710362 0x1e144c58b13021a) (w 0x1a743f187e71532 0x24cc43c82ff05da 0x259c2fa822b044e 0x14ac2ea85d30b32)) (q (w 0x250c27783b70766 0x254435589791802 0x273206fc65d0d62 0x18e447181031a8e) (w 0x197406f865b0c6e 0x18943cf860081bf 0x16b429e87ab0efa 0x89e27785f50822))) (q (q (w 0x1acc06fc0df105d 0x8ae3fc865d0a6a 0xa5217fcb9b141d 0x18e416082cd1b5a) (w 0xbfc06f897511c6 0x36443f0899f11c6 0x1984325896705da 0x8ac4a886af12f2)) (q (w 0x196c06f89750cba 0x8ae0ed821681bf 0x15ba06fc0df105d 0x18ac30042ff8f32) (w 0x1f8c54c87a31302 0x1a62295c4ef03a2 0x174e2fa866119ee 0x14da2eac29f1b21))))))) (q (q (q (q (q (q (w 0x2542396c41109de 0x27c43c2872d1b72 0x126c31887a10f4e 0x28fc4a147ab8bea) (w 0x22244bc87ab10f3 0x169c2e885d70d16 0x16fc4ae85b912ce 0x174606f85c31242)) (q (w 0x2e6c30e83051351 0x1e944cf87b50fca 0x17d42ed87a10f3e 0x18c443c43058cc2) (w 0x29dc4bc85f5060a 0x24842d385d112ea 0x259c2df895d0b86 0x2aca2e8c0df0b72))) (q (q (w 0x14dc4d1877d0c4e 0x21440d988088baf 0xb04166827f1b16 0x20223d5c39315fe) (w 0x6640d681390102 0x36ca3d5c1030f56 0x21e60d688090102 0x13c443887ab11c5)) (q (w 0xe022ebc4110bae 0x238e2b787ab961a 0x12cc22f80fd10a1 0xca449985d70936) (w 0xd4c41788e30646 0x10442af88c90b4e 0x28f22ebc95d1242 0x3f4271499b8cc6)))) (q (q (q (w 0x15bc191845708b6 0x139429e877f1326 0xecc1d6843d11de 0x157c06f85a7076e) (w 0x27e21d6c95112ce 0x24cc19484ab195a 0x25d406f85a7075a 0x21e449089510822)) (q (w 0x25d42eb8943105e 0x1abc4448daf12a2 0x16fc4ae85b912ce 0x37c46485d10b86) (w 0x21440408db0875b 0x6ac417880910e2 0xede0cc81ad034a 0x26e42ebc2ed0d39))) (q (q (w 0x2c12404c53d0efa 0x11dc1a688910e96 0x21c4499882f023a 0x202427284f711de) (w 0x17d42df895d0766 0xedc11389430822 0xeb44bc86b112a2 0x259c2e189210ba2)) (q (w 0xece06f88c90b72 0x1eec2b7837f0c35 0x36443f087e51326 0x176c182889105da) (w 0x25e42fa83b312ea 0x2574490855f075a 0x16e42df85c312ce 0x37e06f85a71192))))) (q (q (q (q (w 0x177c1d6c5dd1479 0xede5708ade8767 0x2a745a945d18cf2 0x18ac3d186008e97) (w 0x17d45a9874b0fc6 0x1541bc480986a6 0x20be194844e80ab 0x8e62b982390add)) (q (w 0x214627985ff0d2d 0xca4438c4a318f9 0xb9e1738c6c90f3 0x1afa464c5fb0c41) (w 0x19944cd48ef8876 0x24ce3308b529243 0xe024a1c27b1479 0x26a21eec3dd07c2))) (q (q (w 0x25762fa8951971a 0x35b2386c70d03f9 0x37c4b8496783ee 0x25c607d813281bf) (w 0x2d4c4bac6250b1d 0x1ec6cf49798bea 0x283e2738a3c9337 0x2dea54ec1130d7d)) (q (w 0x40409a4ab383f6 0x2dee0178346961b 0x2f124f7c32913dd 0x1ab46034bc5859a) (w 0x351e2f0862298fb 0xf0e19783c30895 0x12f638b87770979 0x1d041d2887906bd)))) (q (q (q (w 0x19ee332867a86bf 0x188a3a0c2ed0d31 0x1c43c3477784fe 0x35b6162867a90f3) (w 0x34aa633c5d918cd 0x34ae07584a5096e 0x362e0dc81c30fdd 0xf6e1ed83e30c35)) (q (w 0x30e26d6c3250749 0x199c1d24c398cd2 0xf8e34e869b07c6 0x1726d7c5ed0b09) (w 0x1c9c2b04db1815a 0x1d3a2b0c34f06a6 0x112a393c4b50946 0x6e441b4dad9b5a))) (q (q (w 0x36e6087846a9b67 0x34aa2bfc63b0afd 0x181c12f4dc381d2 0x37c1164dc58c9e) (w 0x1f3606f87cc845b 0x2bea363c0df0d8d 0x37c5564afb81be 0x2ac606f8ab0955b)) (q (w 0x3a5fcc0df17f1 0x37c00a400f81be 0x6606f8018802b 0x3232420c0df1081) (w 0x37c6384c8d81be 0x240e06f890298e3 0x354a6abc0df1aad 0x37c0bd4d5381be)))))) (q (q (q (q (q (w 0x37e06f872482f7 0x14fa392c2890f85 0x1b140d583a5077a 0xef6013808b0dd2) (w 0x4cc6e3c1170f0d 0x1c9633287249b93 0x1a026e5c00f0f89 0x27c456f4b7796ee)) (q (w 0x27564ea87529b9b 0x372e00c80151b95 0x373e0eb81d3052d 0x18942438c550a0d) (w 0x374617d822c98ab 0x374e31c828d11d9 0x46c05d8d5b032d 0x375607486c49ab7))) (q (q (w 0xe0e0f385c10705 0x375e13e85df0c45 0x353a6ecc0810ff9 0x6fc59c4d4f8b6a) (w 0x37761aa846a9bb7 0x301a6efc1b91671 0x18e46e98de185f6 0x373c68082971562)) (q (w 0x35740cb4de383ce 0x8b432782f90d4a 0xbec67d4de597f2 0x2ee4342858499f7) (w 0x379e0f38d011bc6 0x1a4404a80970bdd 0xbec543409582fe 0x2c946e84a878c9e)))) (q (q (q (w 0x33ec6f24b258d52 0x37760898ddc99f7 0x36ce5348db31091 0x1fb60d881b70fd9) (w 0x1fb441b81bd0fdd 0x1fbe04081388fdb 0x353a6f2c5db0ae9 0x2cc0644d4f83ce)) (q (w 0x18fc0f380949bd3 0x37ae16d82950536 0x25434883d70139 0x5fc14d863f03c2) (w 0x3ec4c28ce91a02 0xfdc34f409585b6 0x25c60d8897087af 0x37b60ff80b900b9))) (q (q (w 0xdea56ec1ad15b9 0xe6c1d180590b76 0x5ea2a3c5170a8e 0x4143c841498292) (w 0x1f1a0bdc81101ea 0x20403d8805179e 0x17b404f47c780de 0x289a04fc03d0bd6)) (q (w 0x37ac0f0809d0c7e 0x261414d817f052a 0x26e04d800e813b 0x5fe6e186c51b59) (w 0x289e037811b025d 0x5fa0a4c1170291 0x83a0bfc0eb01d2 0x361a6d6c1ff00de))))) (q (q (q (q (w 0x1c440fe4d878656 0x37be03d87749bd7 0x83a0a4c0170291 0x84a6f8cab104ca) (w 0x27226f9c2030b6a 0x157c1e14df5810e 0x18726fbc99313e2 0x2df42334df98bfa)) (q (w 0x1bc3ba4b7d86a6 0x376e07d8dda9bf7 0x37f63a989eb17c1 0x73e2dc81cf0b41) (w 0x23746ffc5bf0cb5 0x380e57e86209c03 0x38164b08bfb0ae5 0x1d1a4f5c9eb1121))) (q (q (w 0x2b8459b4e07834a 0x12b465d4ae195be 0x37c265dc4331626 0xb345794df18522) (w 0x17ec1e04af38cc2 0x382631286670bfa 0x652705c6af139d 0x2640bc41959aba)) (q (w 0x5e635589da8133 0x2b8a1bbc3770429 0x22424edc6250aba 0x16e43654ae38eb6) (w 0x1a5c67588de9c1b 0x27145cd469796a6 0x2716140880b112a 0x7dc1008dfd12d1)))) (q (q (q (w 0x2bec4e2820f19d7 0x7944c2807b0582 0x22ac08b811b1216 0x38464188e0f821a) (w 0xb3425c83b7159d 0x384c70888529c27 0x21cc33084331246 0x376c4184e11857e)) (q (w 0x20c270bce111c2b 0x214c57980e71bbe 0x21cc2198e111c2e 0x46c4854ddf857e) (w 0x12e45704e11822e 0x2b2c3f38a149c2f 0x386e2778e199316 0x43470d8ddf12a5))) (q (q (w 0x202c02f86889bbf 0x387607d8d11025e 0x21cc70fc9711061 0x248a710cddf057e) (w 0x384c07388311a12 0x10cc710885315e6 0x17146d44ddf9bbe 0x2a1c4b48dfd03ee)) (q (w 0x384432f898515f6 0x4342b388ab1c1e 0x108c40f4da99246 0x36a44184dfd883a) (w 0x25f4219851b1b53 0x2254040880a9c1f 0x1f5c0ed87bb041e 0x27165cd89c516ca)))))))))) (q (q (q (w 0x7f41f0871106bd 0x11ac4c58ddd0ea6 0x1b444cc8a630556 0x15bc3ce87930f36) (w 0xca421986290c4a 0xd7c67589c486bf 0x94c2ed8b43096a 0x22ac21982c115f6)) (q (w 0x187415c8bd28f3b 0x94c13d822d15ae 0xd7c3018bfe8573 0x139447a87b30572) (w 0x5f4235898b07c2 0x12d44cc87b70fae 0x1e4c4c987990936 0x1f4c2ed8de50d9a))) (q (q (w 0x287c14d81db03c2 0x3ec0df82eb0f3a 0x10cc707812710e6 0x25f423088ab0116) (w 0x49e4918329021a 0x52e1168ad70295 0x16ec5438607191d 0x49a0bec2010c9e)) (q (w 0x33a2093cddf1c2a 0x444175828f0f3a 0x1ec03788731216 0x3ec0df812f1c3a) (w 0x385449188310652 0x93c08b024e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,314468809833471633322033012780),(2,846776246755074181),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,168),(20,792726454290980997),(36,12027664488512367419431),(39,9076843046387410083975),(42,1035941177416278159),(58,5903665252851260727429),(60,7859249834636969386117),(69,67),(70,2048751176628746425861783922286597),(74,76472675473262179528188057),(76,56825896815999337094086789),(77,981897979001675909),(78,626464157735272239870382416020),(79,42041642864809811335573355605408153733),(82,3189150858733424164177580376726053472253952017),(83,15680218908594258329636),(94,549707643026093256057979797638),(101,66800826099900788803485832),(107,2435096331165020241924),(108,38388006895682650913808457),(109,130869245464505973024653331),(111,1040433780048076967),(113,38387453493361538668937248),(114,968373436358566035),(138,12544348973408069525524),(147,337597496194487015963774418744617216958549),(148,4685936921015491215398),(158,5192928279894472839715865408880791),(161,68623971457937831449418396643638190084),(163,1270082716897075218),(164,549711874266461908909560070291),(165,631406246227570903356657623197),(172,981886983952621719),(174,257522056942897136030431387656),(175,16783410208714565355257269412828520470),(176,38388006913694296952791069),(177,38388006954232195184255061),(183,837758051981418645),(187,38388006954236044078727216),(188,1148557009912299708),(189,815235105438089244),(190,77077544396104293640642719),(191,462801633109047799366691617327194348625926),(202,72241804224151581202047130),(207,29319845718422569682706454),(209,1585320401456848913),(212,1116971878934913053),(228,12987070831177568526409),(229,12986944727637813362705),(230,959377233696587923),(231,5050929127632399317604550258770054),(232,14093884498193632993367),(239,160531650748420),(245,99517413433477),(247,8707908163811694452869),(249,87971199090823),(250,1026919682631049348),(254,1324114368627269638),(258,105014636109975),(259,126455515504774),(270,103366240968851),(274,17047216286),(275,4685936918815998287904),(277,1044931881915711525),(278,102266259734690),(284,107605171312670936087953412),(285,13134550210374361653293),(289,309517654471344368206515503124),(291,99517749108884),(292,9076870068535266394183),(296,16913375373),(298,1657381842846081063),(299,1720444884831576111),(300,208915598884909),(301,3984965147614997905425),(302,61147003097275227364555517762478899266),(303,9408979023553500029150),(310,53199193175658590463164552),(325,77380439983340797851664537),(343,1049450876786745509),(344,1040449724912705683),(345,33249297399069380650074144),(349,1108009767241474203),(350,1544788004811014224),(351,572025877991956511),(360,1026932878649893029),(371,210015244632123),(383,15680218908594258329668),(384,17114800353),(385,905323041642455173),(386,13245334270802591015013),(387,4686035998007800537158),(390,1540353673946349638),(392,1108007568822427783),(396,216060880781411),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(411,923348437818286213),(418,1026937276964864197),(419,954875284611965060),(420,1026932878649892996),(421,1026937276964839556),(430,12027664488512367419398),(439,999917328669073543),(442,4665484109443757495728421985124487),(443,574468863360725217921069293734),(444,1035941177416278150),(445,1035945575865442438),(449,8449514117048363720852),(457,37782916796576829731733536),(466,15053020595190753755202),(468,923326993851793540),(470,2211045120615058287348242096439340),(471,932334193106534532),(473,269902968825080357342314709038),(474,986377388634980484),(475,14056873898312282554441),(476,119860593524899),(478,58488181990142461720812610835634601990),(480,484579704875981214396874133141171615416356),(481,881516070503235683983752314957),(490,9335178524913900683425),(491,77380661420849020725223623),(493,1657384043480211527),(494,12101532538946816909380),(495,13208337187768711651407),(497,8276168942867201469388755357417534),(501,1860056470931497033),(506,1108003719927685270),(534,123159329702032),(535,1144037465621446814),(552,63140865368410444705342629295335899156),(554,125359158239381),(571,122060220711062),(574,1013428127551529110),(581,3449173),(582,37782658542159797328248864),(587,5152286701149998147341654684778638),(606,2515281263158786803703400460992540),(612,1139532215585317016),(617,628941550262556261794629034137),(622,99135754568063921825587268),(629,1049447026616762533),(643,2555846082366163931527589801771038),(644,2555846082063747991168796903096350),(661,314474552969101674194794111049),(662,1071984270166769830),(664,1026937826452086931),(665,68916188124400893555818644),(673,633901773896644844117984641221),(675,42373706459990957543757139521574199432),(681,138554371571901),(688,2150183035919168982243682177048642),(690,15436906723),(699,9187514494832574906515),(700,15237479035876493942854),(703,1130533264413204676),(715,1076488417469587590),(716,1121527164670107874),(719,1148557009912176828),(721,8523422693281852891271),(728,140754200355045),(739,562167573797991605099480959979389916266540),(744,309521886043794948981476966473),(745,4686036001307274756156),(746,1720444885033345063),(747,210015244632158),(756,13429788191944442740780),(759,130307430383788),(760,138554371571884),(768,108202919607636519910301769),(769,13503584176538181550126),(774,139654017630414),(775,139654017630382),(776,131407076245678),(777,139654017433774),(791,4612172457770383466516),(792,108202919607636520111628361),(825,1148555905836744852),(829,1711436585125773371),(831,38386973832971926144016406),(836,4612140922126490279944),(843,115461603283169072779313246),(850,1153061708313116862),(851,1035914782559625239),(860,1751936540138848260),(861,62569327548887949571621000),(862,1769972931565568044),(863,1787965337157812228),(864,1026930674592751688),(865,1823994134176776196),(866,1842008532686258180),(867,76171514145718916993065096),(868,1878109352683544596),(869,140754200363239),(870,4612140932572992053284),(871,29319919473862673959354400),(872,3547447),(873,31133234447846165530722324),(876,3252489),(877,3318025),(878,3350793),(879,9998612718994336612418),(881,3350799),(882,3547409),(883,126035017979635242799349786),(884,2435096330065307287556),(885,3252501),(886,8560320698774741164228),(887,1067469673342738564),(889,1026940575633997924),(890,3416349),(891,527407191603052186705362124817),(892,3547421),(893,3383583),(896,3514655),(897,3547423),(898,3350817),(899,3252517),(901,3350821),(902,1765467132109578246),(903,3252519),(904,3350823),(905,14499618272979467206722),(906,1783483730447679532),(907,14794766178158820032578),(908,1819512527466643500),(909,1842030525603495980),(910,3579060207451055112223),(912,9187523500931043066009),(913,257522661221316976362240917526),(914,1860055372158091323),(915,119688268305299409180672066),(916,126035018123768025208995866),(917,1720444884026662943),(918,12987079838376689066057),(924,3547457),(925,1121518367436087446),(927,3252551),(928,210015244730478),(931,29319919527919614859411478),(932,3481929),(933,38387896242240905932324934),(934,9371914347487110922366),(935,14610298737421724516418),(936,218259904036963),(937,12618036865013211799574),(938,80273342496875),(939,1878068121400131634),(941,2941269),(942,115465033918161135642271766),(944,309516445619280203025519771668),(946,38387195225416114324766752),(948,13208364209916567396390),(950,9445872500153832251552),(952,92368775725188),(953,1026900988382969956),(954,900800198816596040),(955,1657384043480219665),(956,13134550210374361784388),(957,954843394345042004),(962,3514721),(963,1134987379439861884),(965,1143994578694602878),(966,963850593599782998),(967,1035908187637710950),(968,83572682702980),(970,126034501659974905484714052),(971,3449189),(972,3481957),(975,3383655),(977,3449191),(978,3481959),(981,13171443686975231017028),(984,1008886589873487968),(989,3481969),(990,87971199107205),(993,1860053722890649650),(994,98965845491844),(995,6678482547141717557264),(996,38387896215219308503482400),(997,1139534415078768788),(998,4422080338314117699579800034803847),(1000,15385147558010427047996),(1001,31133566489239492302766102),(1006,3137893),(1007,1031448572636463213),(1014,725163654659670032),(1015,761196308224704657),(1016,38388006913700347622424626),(1017,76472860084835697019748486),(1018,1544804498089427006),(1020,17114800360),(1021,62871706577752443885592712),(1028,38387896246749453831823433),(1034,1585320400853245984),(1038,1044931881915940903),(1039,136354073264332),(1047,12544240880419607224340),(1052,38387195238940658578825278),(1053,1585320400987488287),(1055,8560329696078257004680),(1056,1148541615004549255),(1064,14093884496543895789647),(1068,1909596067906437182),(1069,689133764974657566),(1070,1121526065091354820),(1072,136905708331177),(1073,703187724824897537175839735820),(1080,1531292598890307652),(1084,76169742915970285777748092),(1086,1616862093402497118),(1088,815235655193903188),(1089,9445872513899271258316),(1090,9445872501804441968788),(1091,574473093641759578005508784260),(1092,17114833145),(1094,9408960992110882447510),(1095,70126110207819738898407560),(1096,1612358492500041798),(1098,1657393389127671825),(1100,1878069770868924493),(1102,123314344747336099095494722),(1104,77380661434351023514378446),(1105,115461677079162465094197310),(1106,99516809379987),(1107,1031423831812767891),(1108,631425591586668718407550746814),(1110,8458396230616527526634116325482564),(1112,13134550210373355151433),(1115,64987400661665223802036359),(1116,815239503753126021),(1120,1108003720128938134),(1121,136905171460325),(1122,12654961887705280823366),(1123,37782916823603376103587876),(1124,13577375652582880043056),(1129,1035937877538299975),(1137,267426484283635819374929559620),(1142,77380661434359819607163038),(1143,14647106653327127003140),(1144,983027757818548728225922727940),(1146,122407650373614628820762655),(1148,126455917830255),(1149,8560329674634894049415),(1150,9371972920119111884869),(1151,990910129817165977),(1152,959366238378991749),(1153,8449622213886123122823),(1154,98966516506685),(1155,7859263343234412232836),(1157,136349240836228),(1159,13134644787616139747396),(1160,1031445275377049801),(1161,109961766567999),(1168,309522188201359284755134529580),(1177,1720444885033345118),(1185,262470492037476332793191866412),(1192,945894393560854487196821405758),(1198,115465624213968196416880702),(1203,108205022536460922799185993),(1208,815238954265813142),(1210,13208422760010325221414),(1212,115465624213968196417077286),(1216,12618036868861838114889),(1217,12618036870511105556559),(1218,846776247090651269),(1219,1720444885033271358),(1220,1720444885033271327),(1221,1540282755446382614),(1222,114860497212369227316109380),(1223,1720444882952806462),(1224,69823140833611887920095368),(1225,3416421),(1226,3023205),(1227,1148536116574019782),(1228,3383639),(1229,6235720159176139391109),(1230,4686035998008136040479),(1231,3416445),(1232,1724939137671037008),(1233,37783433354953239219109968),(1234,37783433354953239219109920),(1235,1071984270166614182),(1236,1720444884832018494),(1237,968373436425642131),(1238,1153061708313116883),(1239,1540282755446104086),(1240,9445872506202152935572),(1241,1531274456680013844),(1242,1148539965200285846),(1243,1148536116573626521),(1244,3383679),(1245,3137917),(1246,38387896264764402701156432),(1247,7822108621017824526366),(1248,1540278907021344799),(1249,959382182841196677),(1251,37783433363966486458892368),(1252,1013397337601654920),(1253,13208364209916567396422),(1254,990909030104211609),(1255,140754200109225),(1256,1139547610023534761),(1257,98964368785480),(1258,12581143376865792696342),(1259,37782658519625305644466208),(1260,120960709206212),(1261,574473395282684445635600097300),(1262,15385147564608570490916),(1263,3137889),(1264,1144052860529328352),(1265,140204444549345),(1266,140204713124072),(1267,6641503475754548756510),(1268,64987179143083960426365063),(1269,1544804498089484358),(1270,10441334576763365851202),(1271,107598235323379625314820132),(1272,3416405),(1273,2892117),(1274,8707894651363880632489),(1275,2892119),(1276,1873550777474744352),(1277,1535780805421957152),(1278,1860038328989663302),(1279,29319919527919614859722784),(1280,74357498236005668642955430),(1281,14130642861308592652320),(1282,1148557009912316094),(1283,77078245489497428155097151),(1284,1013427028241260745),(1285,1720444885033402430),(1286,1153061709319864508),(1287,17614238573116594006839822205619388460),(1288,999917328266346631),(1289,210015244730462),(1290,210015244755038),(1291,8560329696077853819015),(1292,1148557008301686972),(1293,84122639433756),(1294,725165861938307102),(1295,135802303979668),(1296,5866771764703841648776),(1297,990909029768831124),(1298,959376683940782227),(1299,6235720160275651002503),(1300,61151627840759840220136887035445510176),(1301,136905774579798),(1302,76171071275208273185276037),(1303,900804048113533000),(1304,257522661737839327822798422036),(1305,1031445275242807497),(1306,136349710721108),(1307,1144031963700273247),(1308,1134991228737126484),(1309,1143998427991883860),(1310,262470492037476332793191841836),(1311,17181909207),(1312,140750910832712),(1313,103366240927891),(1314,117110606307475),(1315,136905708085417),(1316,7933005284632488460420),(1317,120960709206164),(1318,8560185559446818193543),(1319,9445872513898734067869),(1320,314474552489441286233616810015),(1321,1720444883556876350),(1322,1139527817807241369),(1323,1044947826982305928),(1324,2924885),(1325,1607831801718931476),(1326,257522057164249056065618214932),(1327,1139546507558756505),(1328,29319845709414273399390228),(1329,3514709),(1330,1134990675491397717),(1331,130307430326444),(1332,725165861937872926),(1333,127554691555464),(1334,1031441426146336915),(1335,1013428126947205270),(1336,2941285),(1337,1720444882952871998),(1338,1139534415481462938),(1339,17181958393),(1340,1724948484660625468),(1341,1040442026653720711),(1342,9408884439712303276198),(1343,1720563082667417631),(1344,15237582613719651172374),(1345,3121509),(1346,720663361822457991),(1347,9408965504507206557855),(1348,959379434061930644),(1349,124825649627337670324174870),(1350,38388007008281438160666684),(1351,210021687222394),(1352,761196308493181061),(1353,13134568226422340083780),(1354,8560320698775009566884),(1355,86871619936289),(1356,3449175),(1357,3137879),(1358,14647106643978392584196),(1359,3449161),(1360,257520848090832965900827885576),(1361,257520848017045989606123896840),(1362,257520848090832965900962103304),(1363,9445881522749001547998),(1364,262468981064678267941168398340),(1365,87421443252359),(1366,9298203974172413624516),(1367,9298226493818341236872),(1368,1139514621721690274),(1369,13209409045030117236743),(1370,37783433305411993916112928),(1371,37783433305410893599178784),(1372,12618144956902162448454),(1373,2793801),(1374,9335097462319832735940),(1375,1441255788768526368),(1376,9335097462319832735908),(1377,13577290084191100600337),(1378,9445881505702812721327),(1379,76774980683611986398986382),(1380,1724931989905834064),(1381,3514711),(1382,103366241001619),(1383,1711437685778513980),(1384,1540282755446382662),(1385,1585320401322975264),(1386,38386973855493775927328800),(1387,1148555905367113890),(1388,1657385142991790097),(1389,3514697),(1390,193520556818449),(1391,12544240884268099321929),(1392,37783433323425292444385353),(1393,1535797298834743366),(1394,1026930678283542597),(1395,1531305793096949828),(1396,810727104274112585),(1397,1026930671908069381),(1398,15348159487672958107716),(1399,257520848017045989605989679112),(1400,12101532540045925859396),(1401,4686035991410394767380),(1402,37783433354950489835978772),(1403,15200680126069894455316),(1404,940942028867007175288410374204),(1405,851279847053607069),(1406,3023201),(1407,32644834489262066062721056),(1408,257520848017045989606124191776),(1409,30528956027997586176131104),(1410,12101519022650443767878),(1411,9482747975546707083364),(1412,9408830389920510238877),(1413,29319845709410425108693012),(1414,959350843336884357),(1415,9335097462319832473764),(1416,1720444882952634419),(1417,12987079838376353505309),(1418,1531332181376016466),(1419,9445881522749001547966),(1420,12618144956902162473030),(1421,8560320698775009263749),(1422,62870636653085369849487502),(1423,29319919505397767626555414),(1424,1657439569220272176),(1425,63475173286816934754680979),(1426,631424986976139917555720798367),(1427,1616862093402554430),(1428,29319919505393919335858198),(1429,314466089639728564460327272477),(1430,16711999717),(1431,7674552683927042113669),(1432,7895931629409625882640),(1433,716156463458951304),(1434,3579082729299630096415),(1435,1711436586065633372),(1436,905316444572688532),(1437,1441185969645813777),(1438,29319919527919615061131334),(1439,38388006945228844958466096),(1440,126035128849273411945013284),(1441,309517654545131344502293340220),(1442,37782658519637951504785468),(1443,118211795779732),(1444,2924887),(1445,1720444884831887391),(1446,13208364209916567248966),(1447,267426484283635822124312592404),(1448,1153060604975915181),(1449,1720444884832018526),(1450,12544348966810663755796),(1451,2150128559605231334346751075393563),(1452,38387453524886736060530736),(1453,3137895),(1454,1121523316177813670),(1455,66497856833787026402869393),(1456,631419243840446821342454792354),(1457,6494042136800291520647),(1458,37783433323421443348201508),(1459,9076811512392852299974),(1460,1040455223679312073),(1461,881516070503235676836121051156),(1462,3468402264857574031380),(1463,102767107193236858792910868),(1464,1062975421308764229),(1465,257522661627167870579594543126),(1466,272378244514514778272773226518),(1467,114854631251345926030852133),(1468,267426484283635815526437519368),(1469,954875284611965065),(1470,257522661479593917990119702536),(1471,16711999689),(1472,841876607301413200737071677508),(1473,91819959591047),(1474,815249399827603589),(1475,1720444885033213983),(1476,8264857501485405077600),(1477,1607845547359404080),(1478,13208422760010325221446),(1479,63778253305456582278062212),(1480,12581165904211053658180),(1481,7221171720671603667255883295662148),(1482,1108007568822427798),(1483,626468994951359375908892221589),(1484,905311496569036933),(1485,1711436586065633340),(1486,9372081014208897974367),(1487,846776246755106969),(1488,7221082576900328431826064871538724),(1489,267426484283635822124312633364),(1490,103366240018453),(1491,12101532540045925842952),(1492,841874186793285181288087199826),(1493,136905708314825),(1494,959382182505652377),(1495,1720444883556900895),(1496,38387195193903562189226006),(1497,124807187701924),(1498,8707894637619112747177),(1499,12101532526851450347528),(1500,124806717800596),(1501,968391031027835033),(1502,1013430327111630998),(1503,1148541614467629206),(1504,108202919607636519171989542),(1505,4686035995259021262879),(1506,1711436586065502237),(1507,1135011021691650204),(1508,1031423832416747653),(1509,1148541614467727510),(1510,117658348609669),(1511,1031423831812808851),(1512,38387195193889816616108063),(1514,4686035992510107738141),(1515,9482639885309171630216),(1516,1950092727538810912),(1517,1724912746170286112),(1518,11806488197315359408159),(1519,7221379674952900441184299689615428),(1520,13208332683068834390054),(1521,1724930340168548374),(1522,1657385142991847441),(1523,12544240884268099248148),(1524,6051198665896525602885),(1525,959382179284066437),(1526,38388006850629059836379167),(1527,38388006913693200192864292),(1528,1135033560404377661),(1529,1135017067729715261),(1530,255044968012293734397047472150),(1531,1134993975838171159),(1532,633902378211913112409670434975),(1533,9298185943824139460677),(1534,7896021713497137275014),(1536,16712007895),(1537,9445872512250003554485),(1538,1032498818955718821412696924228),(1539,9445881522749001416894),(1540,1720444883154198590),(1541,15053020599039849799746),(1542,1139540462862303411),(1543,13577299091390624038989),(1544,1130538760830238870),(1545,1603340847884836900),(1546,202317321011248),(1547,38388006895683750760792096),(1548,4685909893919564873760),(1549,1531305792627163204),(1550,981897982155816976),(1551,130307430523052),(1552,9408956492909435797708),(1553,7674777890300112208007),(1554,29319919527921814218211350),(1555,37782510954693660796125206),(1556,1148536116574019785),(1557,1139527817807634633),(1558,990909030104211589),(1559,905311496300576903),(1560,3210030721795574898692),(1561,886440029462153668466744033381),(1562,1657454962383061072),(1563,122060220457095),(1564,1720444882952609823),(1565,1013428127148531847),(1566,13134644787616005505092),(1567,122060220211335),(1568,1711437685778587708),(1569,252563344724350999821138575364),(1570,968387732626989206),(1571,208915598639163),(1572,1711436584052023325),(1573,9408965508355497582782),(1574,1603340298196131876),(1575,1139542110049312935),(1576,13208337187768912502791),(1577,6896281739058667973788143892611076),(1578,3992004913288940323454209287984094064637657118),(1579,886471457437845056170932953120),(1580,13134568226422474448964),(1581,2576128491667288936085707345477676),(1582,9076870067985376272585),(1583,108312969494662),(1584,9445872513898734256301),(1585,1121524411662123108),(1586,1612345298024783945),(1587,13135149224309576998980),(1588,118207567093831),(1589,1603340298196131908),(1590,1720444884026376251),(1591,76170591758968490734878868),(1592,65894390187793823386845316),(1593,12064648055249806393410),(1594,1044945627757215825),(1595,981902380337037398),(1596,9408947493957323702462),(1597,9371954918371362455710),(1598,9408979023552627589310),(1599,74357719596934553157623974),(1600,4612122917624860639254),(1601,9187383869000824160409),(1602,1720506457818873950),(1603,8560329699926614810760),(1604,8412674679794329354372),(1605,9298059812248247607377),(1606,68916815457832183499653268),(1608,633902378211985201893505482950),(1609,2941239),(1610,122408425186410819356295234),(1611,119688342092277903713206338),(1612,1878059875465732164),(1613,1148557009912430780),(1614,9150634525178538500177),(1615,13577366645385034596400),(1616,1008921229187940551),(1617,12987070831177568526368),(1618,1585335794821480477),(1619,12617949347),(1620,138000857333908),(1621,1032496701269499159556171407428),(1622,126035128849273411945013316),(1623,959366238378950809),(1624,968391031363379333),(1625,8560226109437932347527),(1626,70126110207819738898301060),(1627,8560293666731079549064),(1628,1044949476249747589),(1629,4685909891720541347860),(1630,29319919527918515347783700),(1631,77380661420849021262217422),(1632,8523395679379461947524),(1633,38387896273767753061204000),(1634,564564738657337360201624387716),(1635,1589840495839526974),(1636,139654017458350),(1637,4612140935321771122724),(1638,107599010100150317097787465),(1639,1067478469435760772),(1640,1607835650211070020),(1641,1193490186344906756),(1642,12101960385859286540356),(1643,108312164221061),(1644,140202431144134),(1645,9408961004756541432034),(1646,120960574963845),(1647,31133418915280302805082134),(1648,9187528000683587739782),(1649,761194658957279377),(1650,887312492832915590),(1651,9371954918370355814558),(1652,846776247694631065),(1654,9445746389468392456351),(1655,38388006945228844958449744),(1656,38386973832974678278848541),(1657,1724945734069534770),(1658,139104933036257),(1659,1724947384947744828),(1660,905316444572688534),(1661,633902377326244210292368334998),(1662,3579082729299630088221),(1663,9408884439714182586569),(1664,1031427680908943508),(1665,8302025743298712903840),(1666,8449545644995674964101),(1667,1040449725517054102),(1668,905316444102901908),(1669,1031441426750709908),(1670,1116985626386989072),(1671,8117414155483744403489),(1672,6235715653377287422097),(1673,117112082899092),(1674,8301741982433502462088),(1675,1148544913002610895),(1676,14093884489945752133694),(1677,16712122473),(1678,13208945174268498165830),(1679,1013396238090027156),(1680,314470019275885660304069607472),(1681,139654017433777),(1682,1031427681311695017),(1683,9408911461862038323398),(1684,13577299091390355546160),(1685,2150165700526935801809428260470790),(1686,1108007568553951367),(1687,86871083065377),(1688,15385147560759206117436),(1689,1121518367436087431),(1690,119860593524888),(1691,981889732597473426),(1692,626467786025566783427505848452),(1693,33249445004552116728627268),(1694,8301796028927767134343),(1695,77380661420850670529659086),(1696,1720444885033295959),(1697,140204444295337),(1698,8560081976655523029127),(1699,13577366645383625285680),(1700,77682818922115706425385108),(1701,1139528917520195737),(1702,9113736533434445668516),(1703,1040457421158785193),(1704,1013394038731186312),(1705,1013429776953188487),(1706,29319808824936074953621524),(1707,77380587633858430155210914),(1708,5866771764703707332743),(1709,4503234736435614099234905578946695),(1710,16040902799),(1711,5866753748655930482824),(1712,761196308224721031),(1713,136905774579814),(1714,37783433305411993915883549),(1715,4612235510914549547037),(1716,140754200338601),(1717,1008926177124515936),(1718,208915598770235),(1719,63639366426696328461942222926344003650),(1720,20771398479259925572409333558976823340),(1721,7416352309540948091014),(1722,107598235323386772274618404),(1723,9335065929424987136153),(1724,116010624778388),(1725,69822882466588920370102418),(1726,1153060608667254963),(1727,8781690621112601616550),(1728,8191322753158112985223),(1729,549710364806472495737670254724),(1730,119687567288493311217205314),(1731,2150158272886700121074969509773318),(1732,990909029500002437),(1733,1013398437112299536),(1734,2150187984958800258232302042628102),(1735,87971199082632),(1736,1720444885033345086),(1737,4686036001307274756144),(1738,136904567349449),(1739,2535571103424878000936832075251758),(1740,140754200338633),(1741,99135754595085519656919108),(1742,7859218298442515480729),(1743,5903665252851260653701),(1744,1540282755446358035),(1745,2150165700526935801805030012534788),(1746,1035945575865442455),(1747,8301832065972398465177),(1748,23295447939569859253363365957605908298803215786066),(1749,76169189639766458592690329),(1750,6494042136800291659911),(1751,9335083949869669654692),(1752,59847953106111429574983815),(1753,725163659088871452),(1754,1711436585126027349),(1755,59489605711627347496351491513511387206),(1756,1540278906820018195),(1757,999917328065093785),(1758,135802303979684),(1759,1035945575865442471),(1760,2251609940426824538008949281472556),(1761,262471398990104467994314973190),(1762,9408979015306290380975),(1763,76168193389470842753155196),(1764,623970142699369991271626080380),(1765,119860593524916),(1766,15385039471619370270793),(1767,12148039828),(1768,9408699767386824523935),(1769,77380661434346622716108958),(1770,123615801299341883471872004),(1771,1657381844255637549),(1772,7379458821942680289296),(1773,8301940156211544694937),(1774,1540278906820042759),(1775,614072969614457701112881012821),(1776,77380661434359819607072927),(1777,633902378470199081027878854804),(1778,13134644787616005259300),(1779,631425893043243258134392021140),(1780,53199193144132843315757192),(1781,1842028325774876678),(1782,59848285192545700758487175),(1783,60452526669359389095280712),(1784,5131922579947303091869184766943368),(1785,8523427179288220205191),(1786,8301940149613803806870),(1787,126034354081518715711144013),(1788,13577375654783513657391),(1789,60452526669359389095264328),(1790,1117016417277452433),(1791,136905708314793),(1792,1121531559226450020),(1793,1589831148581290032),(1794,7221161809595945476750652371279908),(1795,29319919527919614859403286),(1796,59153221983015221373239282585609650212),(1797,1148554809278275753),(1798,140754200354985),(1800,1116980129031184516),(1801,38388006913693200796950557),(1803,37783433323421443952287773),(1804,4686035996358533095446),(1805,4686035998007800537110),(1807,1116992224061792406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712257,get4 s2712257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13942788da910e5 0x1d9c219810d1316 0x12ac49183291956 0x72e0d681ca8573) (w 0x32ac3bf82b91a1a 0x12ac0ad89230652 0x9a401442b992a6 0xc8c352803d04de)) (q (w 0x122c4c5844b09ca 0x1a043e787d51332 0x2bec17d86b70bb6 0x38440f289850582) (w 0x22ac21980fb010e 0x4344a984ab0cea 0x13c4703435f9062 0x10cc1af88730f3b))) (q (q (w 0xae408689530956 0x4443ce42b99c3e 0x10cc15c887306bf 0x25f409389530956) (w 0x198c28341279bbe 0x11ac4c5867d07c2 0x298c2f287670fb2 0xca456f8b431956)) (q (w 0xc0c70842b98866 0xf8649188310372 0x14d425c810d0572 0x2b4215cc181059a) (w 0x10cc5a245e598aa 0x27146fa8922938b 0xae616684b90572 0x122c0e18ba91671)))) (q (q (q (w 0x1a0413f87d51016 0x271449185db13ae 0xae443982eb033a 0x12e421982cd1062) (w 0x49c6ef808b10a6 0x6ac25c848c8573 0xd6c4b449c5859a 0x3a419183bd1322)) (q (w 0x11ac5aa844b069a 0x100c4cc848b0f0a 0xe4c3e787d50fb2 0x13b464082cd0d02) (w 0x6ac25c84330e8e 0x271449180870bb6 0x20c442982b912a6 0x6dc09949c5824e))) (q (q (w 0x122c4058ba9168b 0x1a041c987d5082e 0x10cc4e2810d0bb6 0xae44a981ab0972) (w 0x49c4188853059a 0x271459a8872938b 0x214c25c84330356 0x49e15c8953024e)) (q (w 0x25ec15cc0951061 0x108c05049c58332 0x80406880c90052 0x2ac416c80b30502) (w 0xa4c0f080de8053 0x19be31f866f1146 0xaac34c85fd03f9 0x17642b7862d0c4a))))) (q (q (q (q (w 0x1c3c014866f0d22 0x25a4283874f05da 0x262c3a983dd069a 0x1d243cc8ddd08d6) (w 0x1d7c36889991372 0xca422787630eb2 0x254c0c088ab0866 0x2cd61f08df49147)) (q (w 0x2044518bd39246 0x12940d3880b1062 0x27144298165096e 0x126c4a9897b0332) (w 0x25ec0da82b8938b 0x113a15cc49b12a6 0xfac4f88ddd02fe 0x10cc39787311332))) (q (q (w 0x171411587d297ff 0x159c455802912d2 0x202c040822b9246 0x323e0dc827904fe) (w 0x2ffe1768bff061d 0x220c34583cb0aad 0x155e33586ad0a36 0x214c1608c8f17fd)) (q (w 0x2b62647c9230652 0x1eec0618a3d04c2 0x1d643af86e507d6 0xb0c0b4844f0ec6) (w 0x9fc5ff81670592 0x129425b8433082a 0xa6c0f28e108187 0x228a0b4cd1102cf)))) (q (q (q (w 0x202c0b4808101ce 0x248c1948c8f0186 0x25f442984a5096e 0x254c24d81b90aae) (w 0xdf459a48a38ace 0xae441889531146 0x272215cc97b138a 0x2d8c48548a38102)) (q (w 0x4bc07880ff0522 0x155c061897c938b 0xca4451880b034e 0x2546fa88531246) (w 0xae408688310372 0x25ec2b3808b0936 0xa0411542b992a6 0x3fc1be81691562))) (q (q (w 0x2044518e1107c2 0x8ae0dc80951156 0xb0c27c85fd0759 0x262c56c86230592) (w 0x26641f587bb061e 0x1d8c3ac875f0e72 0x69c2198adf082a 0x202c1d6c2ed04fe)) (q (w 0x155c115885312fa 0x6e42b3808b012a 0xbb44be422b97a6 0xb04558830f1b8a) (w 0x1ab450643e19156 0x17641f083ad12fa 0x69c13f84150c46 0x1d7c3dd87630e72)))))) (q (q (q (q (q (w 0x1d4c4b4898b09ca 0x10cc56f87591332 0x2d4065816887c3 0x202c0408029083a) (w 0x1344429881f07c2 0x25a411584d50982 0x6e4455808b0ea6 0x2f4c56f87591332)) (q (w 0x135404a422b8866 0x3fc6ad890a87c3 0x19bc3484b3581e2 0xb042ec834d12d2) (w 0xc3c31183810bea 0x69c13f841515b2 0x228c4be880b05da 0xf844298bd30aae))) (q (q (w 0x17c5db45578372 0x2cd4688812f1016 0x1304268881f0a32 0x8ac08683e10aae) (w 0x1ce44dc87490f76 0x2b7c3b187590ebe 0x10cc0dc8bd30652 0xae44a9897b0ace)) (q (w 0x2614708422b9062 0x27ea15cc2db12e2 0xc3a1f0cadf0822 0x177439c8a3d05c6) (w 0x14fc57f87890bbe 0x38422abc41704fe 0x202c05981971172 0x2ac412982fb0aae)))) (q (q (q (w 0x342337c8ab0582 0xbe4201822d0506 0x1dfc0cb853f05f6 0x242c70889f1015a) (w 0x39c07880ff089a 0x176412d880b02d2 0x19ac455866f0d22 0x5a61f08923010e)) (q (w 0xb0455882530aad 0x202c12d85d90d22 0x19ac4558169036e 0x6dc2ab880a82d3) (w 0xb04558866f04a6 0x59c09945579156 0x202c05680ca82cf 0x1dfc29f8403082e))) (q (q (w 0x3fc226890b13e2 0x10cc0b380e701e2 0x287c0f08b248197 0x188407385f30536) (w 0x1e0c4f887bb089a 0x105c13f853f0efe 0x155c06581b71016 0xf84491808702d2)) (q (w 0x139c276897d0cd6 0x10cc3a384e509de 0x214c0d584ad1156 0x37dc1f145578572) (w 0x13bc6b78ad50efe 0x10cc1768b131832 0x207a337c1ab095a 0xf0c1f148a38a42))))) (q (q (q (q (w 0x189436289f11326 0x2b5434d80eb0efe 0x2c4c60c84ef1ade 0x12b421982ed1976) (w 0x14840ab43e38356 0x3c41338197031e 0x55e17d8133138a 0x1c646c282e30d9d)) (q (w 0x177c2ee86c30d7e 0x105c13f825b011a 0x94c0ab81b71016 0x22ac1608ab105aa) (w 0x6ac1f08923010e 0x10cc15c8853095a 0x13942768168811b 0x35544f8877f0a72))) (q (q (w 0x59c06580e7089a 0x6ac1f08923010e 0x10cc15c8853095a 0x242c1a68dec8197) (w 0xa3414789ff045a 0xa546c281e103ca 0xcc407386bf0536 0x1dfc4f88c05089a)) (q (w 0x105c12d853f0bba 0x23406581b71016 0x25f41f08923010e 0x434087811307c6) (w 0x214c25681ab0aae 0x20c445584330572 0x2364bd808b0456 0x1a7413e83e916ad)))) (q (q (q (w 0x1f9c18781850306 0x1dbc56587390e06 0x32e0ce85031316 0x55e4a986ad0aa1) (w 0xc3c0e1827f1015 0x1dbc49187390eda 0x55c272898b02be 0x1ab434588830796)) (q (w 0x12dc065897d0cd6 0x4442b3808b0936 0x94c160895305d6 0x214c0ce88ab1562) (w 0x1d9a0b3c87305b6 0x262c19785dd0f2a 0x151a0b4c5030196 0x248c6848b39010e))) (q (q (w 0x13945b6815f01ce 0x220c1e883cb02ae 0x4442b384610d16 0x254c356866b10e6) (w 0x10cc4ea8ade831f 0x99e13f8bd88457 0x70c235880b0ede 0x10642008559069a)) (q (w 0x25a4138822b1246 0x182c28b8dc50d4a 0x63c26084d1103e 0x59c0b4897d0d5a) (w 0xb6c1298853033a 0x22c21982c11562 0x254c17581111156 0xb24065416790e6))))))) (q (q (q (q (q (q (w 0x17f41e18a3d097a 0x1a7431284850bf6 0x264c3f38b4b1872 0x262c3b38acb13e2) (w 0x126c50c897d0a06 0x63e4a9897b0866 0x30e434e81db1c11 0x264c3f3829b1696)) (q (w 0x2db43b38acb01ce 0x23b2138c5031316 0x207c2f785170446 0x283460184c109a2) (w 0x9c44be86ad1432 0x25ec2b3808b031e 0x254c43982eb0222 0x63c0b38830831f))) (q (q (w 0x2720b3c08d12f6 0x63e16d80fb037a 0x20ec20b880b1062 0x126c256877d10a6) (w 0x6944c587471332 0x21cc088816709e2 0x2364bd8433011a 0x17f41558deb1139)) (q (w 0x1a745888a530bf6 0x236093808c82cf 0x7f43ab871f0555 0x377423587530ac2) (w 0x1f9c6c88750824f 0x49c3b38acb0eae 0x3862093c6610e1e 0xbb4093872709fe)))) (q (q (q (w 0x49e25184b50866 0x1ec1378269041d 0x289c17d890b0d52 0x25a41008b6084e3) (w 0x10cc4e08753069a 0xa0410743e99156 0x257c0f3880b0f8e 0x12140d08b3a890b)) (q (w 0x1b4417582ab03ee 0xfa425ec76f0e72 0x21cc28d827087d3 0x49c1f4c97d07d2) (w 0x18e4143863f04a6 0xb0457d82d305ae 0x248c14d82971772 0x2f3c0df8ddb01f6))) (q (q (w 0x214c4af81e71156 0x254c04588310972 0x1d4c18c870c8a8f 0x26643e182ab1bba) (w 0x2b3c3ed87cf0da2 0xfa418cc66105da 0x94c31c82870c7e 0xb5c49182971772)) (q (w 0x376c07d8afb05a6 0x79c4558433037e 0xb4e160895f179e 0x37741f4c4f902fd) (w 0x26641f581430916 0x3ac3e787d517a6 0xafc5798acf10e6 0x81a0a1c4330cc2))))) (q (q (q (q (w 0x90410782170b6a 0x242c13882df00f6 0x19cc5138639051a 0x9c65e781e7052e) (w 0x242c4b4806f1be5 0x9c407380ff0da6 0x79c0dc8bd30a36 0x1d9c3a94271979e)) (q (w 0xc8c49189690fa2 0x16042c285c10b6a 0x2ee414682df049e 0x19d40f38433052e) (w 0xf145ab45578582 0x5ac340827d04f6 0x1be43ec830f02da 0x1d8c53185010e72))) (q (q (w 0x155c0738ba916da 0x9c443982eb033a 0xb4c429814312fa 0x19d404584330582) (w 0x2ed4491414392be 0x1a044b485d90da6 0xb3403787d91be6 0x2ea4429890b14c6)) (q (w 0x340407380fb01fe 0x79c2198bcf0286 0x254c2a3883112be 0x4bc03d890a8287) (w 0xefc1c04271944e 0x18041f38c551b0e 0x19f434086250cc6 0xd4c23382cd06a6)))) (q (q (q (w 0x1d243ec8df312d2 0x2bcc03789990f3e 0x1d643af8a630972 0x3fc5d488531216) (w 0x2f3c13880e701f6 0x21cc41881b917a6 0x434088810f0226 0x22c21989530286)) (q (w 0x38420a1c95f03ce 0xb4e4b881b11522 0xf9e0f385570535 0x85c1748279061d) (w 0xf1411e8c9d147a 0x218c29f8c490d02 0x1ce437c877f0fb2 0x1d8c4f88a6300de))) (q (q (w 0x39c07f8ba91216 0x32043a384ed07ce 0xb4c42982cd0356 0x1e7443981e7179e) (w 0x8f641884330956 0x16143bf83230fa1 0xb7c20b824f0a7e 0x2ee4688828d1016)) (q (w 0x19d40f3829b052e 0x13b44f642d38956 0x19f434083c5028e 0x1f64431816b194a) (w 0x27c453186f90efe 0x39c5d48d550ec6 0x214c16681ab05a6 0x43c439883112e2)))))) (q (q (q (q (q (w 0x12ac11e810d0222 0x257c04584330286 0x37740bf4143811a 0xa6c07d8830828f) (w 0x2ec44b4423d85b6 0x202c242802903ee 0x2f4c0dc88ab1562 0xc8c04f85848053)) (q (w 0xa406081a70186 0x2f4c1388e1100f6 0x2f3c11e88530372 0x257c0f38bb90536) (w 0x27c0658872813f 0xa6c1608ab104a6 0x214c25b82ed1156 0x27e4af81e7047a))) (q (q (w 0x2572060c5f51719 0x1dac56587a50fce 0x30e5e9875306a6 0x21cc28187f51315) (w 0x1bc6f989690186 0x10cc04f80ff1216 0x257c5e7897b03ce 0xfa4226409f85da)) (q (w 0xfac4f8898b1bba 0xc3c39787311332 0x1ec01481a704fe 0x6e45e982711c22) (w 0x2f3c11e88530866 0x79c14d82c105da 0x12f44c5402992be 0xa1c01488730a06)))) (q (q (q (w 0xa6c14b82c11562 0xa64af81e71156 0x37cc5e9875312d1 0x1d6403788731332) (w 0x2db4226890b0a06 0x27c01480e701fe 0x2f3c4bd81e70866 0x17ac6be402992be)) (q (w 0x145c286881f09a2 0x1ab40f382971bc6 0x83c6f88ac4813f 0x2ac42f581ff1082) (w 0x19ac0f38a190d16 0x17041d040c38d5a 0x207c491841906ca 0x126c26084d10da6))) (q (q (w 0x1bc6f989690186 0x27c07380ff1216 0x22ac045802912fa 0x257c5e7897b03ce) (w 0xb6c5cf40299062 0x112c64e89fa813f 0x379c34283230b02 0x12b414d8bb91bc6)) (q (w 0x30e0f3809f10a6 0x2ed469285ed0459 0xd4c6f689231562 0x37cc2358969069a) (w 0x38443ac806f1332 0x39c07f844d1216 0x2f3c0f388ab0866 0x13bc061897c8197))))) (q (q (q (q (w 0x32c0d5874709ca 0x214c256819f10e6 0x20c40f38433013e 0x25ec4af802912a6) (w 0x3fc69e890a8053 0x30e5e781b904e2 0x1dfc2c289f11629 0x105c12d853f0bb2)) (q (w 0x12b45dc8d111016 0x79c04f88530356 0x67e587822c8197 0x1644558855d1a4a) (w 0x327410981f703fe 0x14e429f896908ca 0x1bc3cf877f1be6 0x1134485875913e2))) (q (q (w 0x6ac06580e701fe 0x12b45e788ab0866 0x214c08680c312a6 0x21cc41881e7013e) (w 0x50c4bd80290222 0x275a014c08d12be 0x1ab458b408d84fe 0x9a44b48bd112fa)) (q (w 0x84c10785bb04ca 0x2ff4405805704fe 0xb0455881c30c72 0xa6c6848b39052e) (w 0x67404388ab08c2 0x30e4398ddb10a6 0x11ba065c5bb11f5 0x16ec4cc8cb5069a)))) (q (q (q (w 0x1d9418789690e5e 0xfc41d38cc48287 0x82c2dd82770c1a 0x15c02c8053196a) (w 0xa541468bfd045a 0x202c13f81430582 0x11846848b390386 0x214c0ce80871156)) (q (w 0x1a540f281e11bb6 0x67a0a1c8730a06 0x98c5588d251766 0x17040cfc213042e) (w 0x361a105c1e7010e 0x18e46f0423d821e 0x9c614d82971562 0x1b32169c3b70cf9))) (q (q (w 0xca434442e98972 0x1e1c3ba83b5183a 0x17c04083af0752 0xa5c09c81f3051e) (w 0x6fc07d8a911b9e 0xa3c03d801a876f 0xf1614b813903e6 0x1bc1f3c11b1391)) (q (w 0x3c407f801b07d3 0x14d441b8db3078a 0x10cc33082bf1c2e 0x1d7c31282fe878b) (w 0xbfe2ed8adf15c2 0xf1442b84858972 0xf1618084330652 0x7cc25bc28f1bdd)))))))) (q (q (q (q (q (q (q (w 0x39c0dc82970272 0xafc25c8af510ca 0x249c42186c10cc2 0xc042b38433078a) (w 0x29fc1f38874878b 0x1d6403789991372 0x3c407f844f0f0e 0x370a1f3c43301ce)) (q (w 0x2b7c2278ddd1a32 0x1e944f88acb0fca 0x17d444887a10f4e 0x25ac25ec2ed06a6) (w 0xa5c31c865b0b72 0x2fec4bf885507ce 0x10cc1db83c5124a 0x21921dbc3010ace))) (q (q (w 0xafc5f78775022e 0x249c344880e878b 0xf162b383c511fa 0xf1449287d312d5) (w 0x196c3258a1f0582 0x43402f8081041a 0x3ec099813903e6 0x7940ed8301037e)) (q (w 0x7cc08b801a878b 0x151e6d988370266 0x151c6f280e714b5 0x151e29a832905d2) (w 0x4cc0f981170ee9 0x12e457a81b901ce 0x151c42186c110ca 0x159c2198661057e)))) (q (q (q (w 0x249c17488568a8f 0x289c6e442e98a8e 0x6740af45478372 0x21d45fb8b9d05ee) (w 0x25fc42a83e70a8e 0xf14174892517f6 0xc041db81db03ca 0x159c014808b08c2)) (q (w 0x19942f38d7082bf 0xb4c5a182530cc6 0x3ec14d82c115f6 0x26643a9894c85d3) (w 0x2e6c32b87cf0b72 0x1ec097810d0d66 0x29a44358a270f62 0xb0421982d30956))) (q (q (w 0xa5c14786390536 0x26ec50a43b781f6 0x246425584ef0cfa 0x3ec14d82c1076e) (w 0xede15f86610d2a 0x2d9206cc4ab01b1 0x289c3d88acd0582 0x3ec06c8a6910d6)) (q (w 0x7940ed82bf0cc2 0x1ff40d68ab4878b 0x1dd45668d110582 0x13bc70d8a27021a) (w 0x219448c81b10956 0xafc1db81e5078a 0xa407d815f0cc2 0x16e43038cda876f))))) (q (q (q (q (w 0x1f0c4e085e4878b 0xf9e3c989990f3e 0x25342af83530ade 0x176c5a184b5078a) (w 0x151e194843312ae 0x34c4174874509b9 0x10cc19485470956 0xa6c57d82c11772)) (q (w 0x3ec14b82871b9e 0x17cc17d86a885d3 0x187443284e50aaf 0x30c413e879d1316) (w 0xf0c2b88025147a 0x1eec4c18663089a 0x1f0c392848b0f2e 0x1f3c3ea87d71332))) (q (q (w 0x1b0448e86810abe 0x249c48c83c50956 0xa1c31f825305d2 0xa5c1608afb0c72) (w 0x22c219829b1772 0x3ec6e7815b0ace 0xf144a642e98052 0xa343e1822d0abe)) (q (w 0xb0414a82870c86 0x8522b0cdcf16ca 0x16e410080810502 0x151c44a85651006) (w 0x3ec6e7856715f6 0xa342a3822c8bcb 0x19dc2f282950c86 0x264c3db85610c52)))) (q (q (q (w 0x255c3668de50f26 0xca407d8dcf0866 0x13c443245479996 0xf144c58afb0296) (w 0xcc448e855d1862 0x1e5c2258c130ae2 0x2cdc57a87d50916 0x1d9c255815b0866)) (q (w 0x6c451345619682 0xa3c278877510ca 0xb0461882951316 0x113422586810662) (w 0x1e6c3cc8a630fae 0x1d9c2b086250ae2 0x246425586c11682 0x7840f28547124e))) (q (q (w 0x373c1db82e903b6 0x22c219815b01f6 0xba60af85670052 0x10cc06c8e171091) (w 0x12dc09743b78cc2 0xf8a25bc297144e 0x386c08785478226 0x22c1db88431232)) (q (w 0xca42428848876f 0x12ac21982fe890b 0xbfe21984850652 0x90420b8dd9042d) (w 0xf142f9822d138e 0x157c48e85b90b32 0xb0434087cf0f86 0xe9455986c4890b)))))) (q (q (q (q (q (w 0x10244a145619306 0x8b430d861d045e 0x16e42cc83c50be6 0x198c3328561123a) (w 0x3ac074832f090a 0x122c3dd8b550896 0x1f543eb89990f3e 0xa1c14686810f9e)) (q (w 0xa6c5dc82970582 0x1b0425684331b9e 0x2fcc340422f8ace 0x2d5453187d9090b) (w 0x283a2f2c84301ce 0x3294204827d04f6 0x271c30e85e7855a 0x16641e285f3045a))) (q (q (w 0xcbc48e855d0b72 0x1e5c2258c130ae2 0x10cc59b87d50916 0x2d043db877f095a) (w 0x1e643eb84848bdb 0x7842f686250ae2 0x17946e7822f03b6 0x210c48c84ad0d82)) (q (w 0xba41db82ff124e 0x159c014808b0866 0x1bc3c3422f82be 0x16e44b542e980f6) (w 0xbb435986571072 0x3ec4aa82970c72 0x7c61842ff8d2a 0x10cc3e98a3116fa)))) (q (q (q (w 0x16e435986ca876f 0xbfc0ed83b712d6 0x22c219869509de 0x25542b38bfb124a) (w 0x9461842ff82b6 0x266422785730ea6 0x1d143a189f11326 0x10cc2af83530702)) (q (w 0x2ee41e28afa876f 0xa3467444858536 0x1eaa2f2cafb045a 0x157453e8e05069a) (w 0x7842f283c50402 0x25ac2dc848503b6 0xbfc4bf8411076e 0x22bc045815b01f6))) (q (q (w 0x25542b38bfb124a 0x17b6256872c85ff 0xf8625681ab07c1 0x24944aa82ff10aa) (w 0xa4219815f045e 0x94c093831882bf 0xa5c1608afb050e 0x49e6e784330536)) (q (w 0x8be3b9811710d9 0x79c5e781270ee9 0x43407d82bf045e 0x258c5e7878a824f) (w 0x347c0f98a91024e 0x49e07d8301037e 0x2ee43d8807b0d8d 0x21ac0f38bcf144e))))) (q (q (q (q (w 0xbfe07d894b14d2 0x4340f381b1096d 0x36470d891b10ca 0xbfe07d82bf05fe) (w 0x160418cc3d10be1 0x18a62df84b78b06 0x34c457646779296 0x13940d689fe8d13)) (q (w 0x99414086a9100a 0x5cc09c426584d2 0x36b43b9807b007a 0xd4c344832304ca) (w 0x258c242841112b2 0x12ac31f82c10866 0x2bec14b8639051e 0x18a407d8dcf0536))) (q (q (w 0xa6c5dc82d70cee 0x6b4551448581f6 0x854314c05f0f8e 0x29f431d834d04ca) (w 0x318c4ac83c50402 0x8ba132c6490822 0x21b233bc10d0f3a 0x6640d889ff09e2)) (q (w 0x1b2e513886c8d13 0x19de08686770f3a 0x1a2433b8629025d 0x104407d826506a6) (w 0x17944b1894b0956 0x12140f081e703ca 0x99607d8dcf0866 0x34045dc82d7096d)))) (q (q (q (w 0x99448d85bf03ce 0x22c07d812705fe 0xc62093c15f0052 0x160c2c0824f849e) (w 0x79c2df8d011772 0x1f3c4dc8d9084cb 0x198433e82ff85da 0xc0432d896318c6)) (q (w 0x26640a38b548633 0x1df427384ed13e2 0x10cc29f89ff0efe 0x198c0bf41478972) (w 0x27c44cf8b550cfa 0x51c3bf834f06aa 0x252c20881ab0a7e 0x246c42584b90632))) (q (q (w 0xa5c13282c10c72 0x258a18cc4330536 0x10cc242c84b15e6 0x18a63778580896f) (w 0x16fc32d86350b06 0x19de2238301096e 0x27c43bf81ab15a5 0x212c4a584b916aa)) (q (w 0x2122344c4331236 0x2bcc421470d95e6 0x1c36219870d01b2 0x1b1c1a9855d0b21) (w 0x84c3cf894d03ee 0x2d5403787591be6 0x10cc48c88490f62 0x259c4b645918b7e))))))) (q (q (q (q (q (q (w 0x1e2c0378df30426 0x1eae2df87f88ea3 0x276c3d58751124d 0x12ac22687590f3e) (w 0x1a242df870d0b22 0x39c07880ff0cee 0x49c04584330632 0x4ca18cc02902be)) (q (w 0x16464368a27045e 0x6e42c880e7096d 0xc044b182bf10da 0x139c3318d64896f) (w 0xd3c1aa89f102fe 0x104429f81470efe 0x12dc344894b0356 0x79448d884b0972))) (q (q (w 0x10cc093831903ce 0x49e0af80290116 0x51e07d8afb0535 0x16fc32d86350d8d) (w 0x49c4b08bcf05d2 0xe8a093c02902be 0x376c359415f8696 0x223c02d82068633)) (q (w 0x320c109829704c6 0x192c31c80870b86 0xfb40af44b7948e 0x21ba0afccb5074e) (w 0x29742af8d63057e 0x6e42a783a30646 0x1924359864b0866 0x12163248433090a)))) (q (q (q (w 0x29742a783230745 0x25ac65d855f12aa 0x121442a896112fe 0x164299813701ce) (w 0x79465a815f06f6 0x1b1c18c84b703b6 0x18e4324864b0cba 0x170c52380870c6a)) (q (w 0x10cc2308447024e 0xca425e41278052 0x10cc48c8849129a 0x12161f0884c8633) (w 0x12141a989eb1301 0x294a25ec4ef0866 0x6ac1768c191ade 0x12f4421891d095a))) (q (q (w 0xc66045831909de 0x15bc27289fd0f25 0x1a2c1d385d91a7e 0x9c225ec6ab1106) (w 0x26644358ad109ca 0x2b7c11587590222 0xd4c35584bd0936 0x25344ab83290abe)) (q (w 0x18fc6e784331232 0x12f442b422b852e 0x12f6219849b095a 0x18c41c086150add) (w 0x1e7c3a487990b23 0x12f456f87590ebe 0xca4242855f06a6 0x9c447644bd8866))))) (q (q (q (q (w 0x18e414d82d51b9e 0x105c5f24271852e 0x2c5c3fe85f30cef 0x21943dd82fb1a22) (w 0x14e408681110f06 0x1aac13884e50e8e 0x210c49384ad0356 0x16e418c822b097a)) (q (w 0x373c558809f0866 0x18e467a863f0536 0x1bc0e74689852e 0x249a386c2010426) (w 0x1c3418c822b097a 0x33d434486570d56 0xa5c55886390c7e 0x11846e7829b1772))) (q (q (w 0x2b8c227422b813e 0x134c2a8468986a6 0xe9c1d583cb0ab6 0x21ba269c8830d16) (w 0x22422adc78f07d2 0xfa4432475186a6 0x29fc2ad87510eea 0x157c1a985908ab7)) (q (w 0x358c49388fd0b23 0x26e43a487990ab6 0x1d643af89990f3e 0x192c269849b089a) (w 0x1ac41808cf50c66 0xc622adc43308c2 0xc623d5c09f10c2 0x1eae04f87ab0c96)))) (q (q (q (w 0x1644242c4851299 0x1d7c3cf87490f32 0x10cc194844f0eb2 0x164444489268b23) (w 0x164604f886101ce 0x192c49384bd12ad 0x1eac2c886330c92 0x39c07880ff0ab6)) (q (w 0x8f2115c09f0456 0x260c3a9838109ce 0x10cc6ee83531302 0x318c3868958847b) (w 0x1e044cc8a9f047a 0x6ac208853f0efa 0x18e467a894b095a 0xa6c5dc82971562))) (q (q (w 0x212c44d891b08c2 0x1ce43e044bd813e 0x69c56c830f0b23 0x36b413c8281100a) (w 0x2ac463182ed0bea 0x300c32e89630582 0x226c358830119ea 0x2562386c09f1096)) (q (w 0x8f23d5cc6311f6 0x1df43c08999153e 0x12b420881ab0a7e 0x27c425870d1296) (w 0x3fc3b9806f0f56 0x8ac48d84bd01e2 0x9a46a2422b8116 0x190c2ce81cf097b)))))) (q (q (q (q (q (w 0xb6c2f28ce90402 0x1a9c0cc867e8e1b 0x19fe6ac81f310de 0x1a9e5c98a591701) (w 0x19fe03784110cfd 0x1a9c33f86ab12d9 0xb6c674828f0f1e 0x794219894d090a)) (q (w 0x7c6d144858652 0x2b441c28adf07ba 0x1e6c4cc8adb14c6 0x15cc08781130f26) (w 0x157c1a98a310fa6 0x12141eec3290866 0x76c09380290116 0x199c4c183c0890b))) (q (q (w 0x1d5c4c98a990cd2 0x94c14387e10fc6 0xb6c2f28ce90d3a 0xc6427785f505da) (w 0x76c0e9808b0866 0x326a18cc55f03c2 0x15ca2cfc59f0bde 0x9fc06245e599a2)) (q (w 0x1ff40558067082e 0x1b9468886e10dae 0x43408786bf000e 0x14e41ad83590f12) (w 0x281427289ff0e8e 0xcc467e886505f6 0x94c25681ab0bca 0x167c16d8ab11086)))) (q (q (q (w 0x22c2198319124e 0x8ac0e981db03c2 0x24742af8cf51232 0x49c1158cf5090a) (w 0x74c38640ab8052 0x34aa18cc5b903c2 0x1e4c4cc83eb1bba 0x157406a8a5d0ae6)) (q (w 0x10cc23081cf0f62 0x69c40141cf8652 0x85413c828117fe 0x16e425281cf00de) (w 0x17cc2ce41cf8652 0x15744dc84858d32 0x2b7c2f287590c4a 0xb5455880df039e))) (q (q (w 0x76c0e984330582 0x212419481e503c2 0x255c17684610632 0x33d42dc86570d56) (w 0x1ec425e89a6839f 0xa34147822d01be 0x7840e981cf052a 0x73e2dc8cf503ca)) (q (w 0x12b458989f315bd 0x171c3db8dd6897b 0x33522f7c7931326 0x15742e385a10e86) (w 0x17bc2ba85730bbe 0x10cc254849d05da 0x15d620884ef0652 0x19fe56f89f30e59))))) (q (q (q (q (w 0x215a2bac4330aea 0x37c2ba46a787c2 0x15d60f081db05aa 0x9a430483770b41) (w 0xa342cc822d01be 0x1a9c2ba82950c86 0x7840e98433039e 0xc642dc86570d56)) (q (w 0x3a42a341cf88c2 0x6ac65d84ef0e8e 0x210c48c8927095a 0x195c3558319039e) (w 0x118467a80ab0b72 0x49c115808b0866 0xeb440340ab8052 0x4d409c810d0386))) (q (q (w 0x1974269820d0936 0x25320e7c4610d62 0x358c42681cf097a 0x76c045843307ba) (w 0xa432586490c66 0x73e0938a1f05b6 0x4340dc816910c9 0x83424d81350272)) (q (w 0x2464358865d09a6 0x1b120b4c92708c2 0x27fc07580e906b6 0x12b40d58cbb0cde) (w 0x210c176816909de 0x94c0e7891d124e 0x287c16082db1562 0x2ac31986490c96)))) (q (q (q (w 0x8ac0e9808b0866 0x2532055c029024e 0x5a64b6884d0bda 0x1ec417682030909) (w 0x13bc64241cf92ae 0x16e40e786a70b32 0x27c44dc877f02d2 0x113c312855d0eb2)) (q (w 0x10cc1948a3114ba 0x210c65d891882d3 0x167c0b481cf924e 0x32ec4a641698ab6) (w 0x28c46b18377909a 0x19240e7864b0866 0x3c4148855b02d2 0x76c05580e701f6))) (q (q (w 0x49c11581e503c2 0x66436540ab8052 0x1dcc41c822705ee 0x167c147895912c6) (w 0x118416d8ce90632 0x252c48d81e503c2 0x27dc55c416999ea 0xbec50241cf8e5a)) (q (w 0x167c4ff8ab109ca 0xeb60e789630356 0x27c46c3817f08a5 0x1d1c3bf8c19021e) (w 0x13bc39682ed0356 0xd546318657160e 0x21b41d6834f06a6 0x19d421984ad19fa))))))))) (q (q (q (q (q (q (q (q (w 0x212c07d816882ff 0x10cc67a894b02fe 0x5a648d81e103a6 0x20140bfc7b515b1) (w 0x4e408681c31516 0x197410685f5026a 0x252a1d6c3530d62 0xb6c42583ad19e2)) (q (w 0x19244b18433143e 0xeb6325895906a6 0x73a242c6b11805 0x212c242894b095a) (w 0xd4c1d680fb0522 0x1924325896312b2 0x8ac055891b02d2 0x49c014808b0866))) (q (q (w 0x5a634285808157 0x67e0f38a6b033d 0x34e2115cac1068d 0x67c03d806f0642) (w 0x2ac2df81e7179e 0x2ae0938029088e 0xc8c3da8b210745 0x22442fa8a5d0f3e)) (q (w 0xd1e4a689570abe 0x12b43d288911099 0x10cc55c8ad50ed6 0x1dfc2018a28875b) (w 0x1d7c4f883a30f76 0x12b452e844d0646 0xeb44b688570abe 0xd1e3588433068e)))) (q (q (q (w 0x258c4a58b2b1095 0x3ec1488199068e 0x14cc09b827901ce 0xdec02d8059042a) (w 0x79465a815f069a 0x197425b86b103b6 0x18cc31c8649033e 0x170c523808716fe)) (q (w 0x118422381270156 0x37ea055c0290866 0x1984419412780f6 0x157c44887a10eae) (w 0xd4c3f88924868f 0xa1c415855f068e 0xd1e14d82970582 0xeb621983290d11))) (q (q (w 0xd1a242c82b1042 0x39c24243478866 0x2ac41480ab068e 0xbb40fe82aa868f) (w 0x940ef8c310432 0xe94227870b0e22 0x26641f5848b1bba 0x12e425a84a30da2)) (q (w 0xb4c3ed87cf0faa 0x10cc3308bef1736 0xa1c41088330652 0xb4e14d82970582) (w 0x842f982490709 0x157400181df0d32 0x12d42518707046e 0x2cdc3938b9b0ade))))) (q (q (q (q (w 0xca433085db1bca 0x1e643ec83eb1066 0x1d7c53189b90e92 0x10cc194844f0eb2) (w 0xa42dc80ab0116 0x22c16980e71042 0x20a41a385890156 0x12d41f340038156)) (q (w 0xd4c2ed8b430ade 0xb04143882b0abe 0x14d4219829b052e 0x243c41542378652) (w 0x39c227875f0f32 0x20cc1948433046e 0x20d211bc08b1042 0x8dc124c5b913c6))) (q (q (w 0x2ac01480031052 0x10442ed88e28007 0x209c2af8353046f 0xb4e41983291056) (w 0x196c2dc88291042 0xe05580290006 0x1d7c3cc85db15f1 0xca42278a630fb2)) (q (w 0xeb44b543478866 0x249a1a3c34712fe 0x19240558347090a 0x39c6de82c10c96) (w 0xa40018639052e 0x20aa001c0ab1052 0x95c6fc434787ba 0x171c62d89b90f6e)))) (q (q (q (w 0x1e4c4c984b50946 0x1b3417682c50596 0x10cc2ed8bef1bca 0x95e04586610652) (w 0x22c12b8249068d 0x2ac41980ab0052 0x1a62124c00303b6 0x26e43e1858f054a)) (q (w 0x17d460987930f3e 0x92441042578abe 0x2a6c4d442498156 0x92441442a58ea6) (w 0x22c1a342498156 0xb4a1a3c64b03b6 0xa41a3865b0b72 0x208405582490006))) (q (q (w 0xe05588290156 0x1d7c3cf87491b6d 0x9265a7844f0eb2 0xb4e3588e0d1055) (w 0x39c14b863919e9 0x10cc1ee81db0492 0xb4c1a9855f0652 0x92604580290156)) (q (w 0xeda169c64b10c1 0x89c0e7841102ca 0x10cc4138835075a 0xb4c41583530652) (w 0xa404582491112 0x1872001c0030156 0xc41041658462 0xe05588290156)))))) (q (q (q (q (q (w 0x160c2c080390ddd 0x18d431c8297039f 0x9260f3865b0463 0xa422380030b7e) (w 0x9e40ed881c8007 0x5dc12b858f068f 0x157c2ed830505da 0x20d441586610bea)) (q (w 0x1c8a0bbc8291066 0x31b212bc35b03f6 0xeb6334828919e6 0x2dfc4e786b102ed) (w 0x170c05584331c16 0x261a0bbc0290006 0x1f3c4dc87c3054e 0x20ac2cc855d166e))) (q (q (w 0x17cc33084ef0866 0x58c2fa84ab02c6 0xa400185c31c36 0x209c41984ab1052) (w 0x20420b1c1770156 0x8b44e3861d0bce 0x16641e285f315f6 0x15c419786250aba)) (q (w 0x1f5424587970896 0x2d04340877f0f6e 0xa5412381db0582 0x12ac40b8433052e) (w 0x35cc10b42a78bb6 0x78414d824114f6 0xa3414783c5045a 0x205c2e182a70c86)))) (q (q (q (w 0x5ec03980ca854f 0x15c434081db059a 0x1d7c53187990fb2 0x39c57a844d0c4a) (w 0x176c2558433054e 0x2bec2ab861c8197 0x204413e881309ca 0x3a40ef879d1316)) (q (w 0xef41988707021e 0x112c1e18c130e9e 0x1e144c18ab30cc6 0x1f0c24587970f76) (w 0x1f5c3ec89990f3e 0xb0434087cf0faa 0xa5c14d82870c7e 0x176c25588170866))) (q (q (w 0x8b20efc0e70abe 0xa5451e828d04a6 0x1a0433182c10596 0x260c39287d7166e) (w 0x1d9c3c98799065e 0x7845a08c130bca 0x10cc07381df03b6 0x19242ed84ab102e)) (q (w 0xc065882b0abe 0x77e055808b0052 0x1e7416686f10289 0x43c06d86810e2e) (w 0xcc42b087d91306 0x298c4cc879f065e 0x2d3c33186650ec6 0x2bd42268af70c5e))))) (q (q (q (q (w 0x32c415855f03be 0x12ac0b188350bb6 0xc04584331066 0x20a40bb88270052) (w 0x9a410840cb8156 0xa6c2cc8ab1189e 0x44c3a340db9772 0x12b407481ab07c6)) (q (w 0x35ea0a2c4ef0866 0x166411680df04d2 0xa54321828d051e 0x7840a2881105b6) (w 0x205c2e180e701b6 0xe9c1a5899082c7 0x14b41348d231992 0x1cc1018a7b06d6))) (q (q (w 0x1e440bd8a4283bf 0x204416d898503be 0x111c0b18cbb054f 0x58e34a88290b86) (w 0x15cc33384491add 0x294c3f089930eae 0xa6c14a81db050e 0x39c0a2881105b6)) (q (w 0xbb42af84ef0866 0xcc40878560828b 0x1134227898b093a 0x27c46fb8a990f46) (w 0x51452987e10fc6 0x13bc414843305da 0x20d20a2c1631056 0x32c0a2816393ca)))) (q (q (q (w 0x170c055808b104e 0x32e0bb80290006 0xa6c14681e10459 0x5de57d8145852a) (w 0x154a1a5c5c303bd 0x160c1dec581066a 0x170c52386351b7a 0x7e42c743c383ce)) (q (w 0x17846cb43c58bf2 0xa41e1800287bb 0x32ec41343e38196 0x1e4445380e702f6) (w 0x1fc4e8817b906a 0xf8c0cf89e500e6 0xa400185c30196 0x70c3fb40038156))) (q (q (w 0x17c07384150272 0x157c5bc8b4f11c6 0x235421988df11a6 0x1f12014cae511ba) (w 0x347c51380ab822e 0x1bc47d43e39522 0x3bc3b087c503b6 0x36cc54883e301ce)) (q (w 0xafc709885f107a 0x16e432e86af11d2 0x10cc46d85db0052 0x2b9446e88d511ca) (w 0x237c208823c8053 0x34a21f1c8e50b72 0x98c10385990be6 0xf9e109821704f2))))))) (q (q (q (q (q (q (w 0x7dc1018be111bd 0x5721f3c21307ce 0x57602f808115d2 0x239466581db07cd) (w 0x1d241f187bb0f3e 0x2b7c3ac89990ebe 0x12ac0ae808b0866 0x30f20aec0031036)) (q (w 0x1d7c3cc815d0aba 0x206c01484ab15be 0x2b9446e88d50866 0xa600188e70006) (w 0x361c4f88c1b0265 0x6e4086810f0226 0xa9427f84f90fc2 0xbb43a58d9110be))) (q (q (w 0x237c4698661057e 0x10cc1808b2d11d2 0x9ec1ee415d91aa 0x230c2f98d290c36) (w 0x14dc62388df09ce 0x1dfc3ec84dd047a 0x298c4cc87490f76 0x112c3ac875f13e2)) (q (w 0x104425588e50866 0x3b40008064847b 0xe1c29f81ab035a 0x1d243be86d90dd6) (w 0x1b4c3b589991b0a 0x12ac2198753184e 0x1afc6c28b3c8003 0x234c000810f0226)))) (q (q (q (w 0x625588d511be 0x39c1608d0f1209 0x1e144d986810a7e 0x1edc3df89f1133e) (w 0x176412883d30c36 0x158c42e85f3155a 0xc9419580011186 0x12ac208823d0646)) (q (w 0x22c40d815d11b6 0xa42df88d511ce 0x20f2000c00311ca 0x39c3e28af301f2) (w 0x37d459c8d8f0236 0x23a415f885f0372 0xa604384331c16 0x66450e89051569))) (q (q (w 0xafc0868137026a 0x12ac2778e1b0cc2 0x3e65c8844a81db 0x23a20aec8870429) (w 0xa446d80ed1a86 0xc47388e5010e 0x6001881b0002 0x224424d875b0895)) (q (w 0x16fc26988dd15ca 0xc0432e863311d2 0x237c219846119ea 0x27443588e0d11a6) (w 0x2394000881b0053 0xd540b340ed8006 0x2b7c20882ed160a 0x1b444f887490fce))))) (q (q (q (q (w 0x1dbc3b3876b1596 0x237404584331316 0x3b446d84ef11aa 0x6b43fb41678006) (w 0x39c00f8d111542 0x94631283c0847b 0x284c10d821903ba 0x2dbc3ac89b90b8e)) (q (w 0x2b9444e86c5047a 0x217c089810f021a 0x12742f781670222 0xbb427788d50822) (w 0x237407688db0952 0x59e219808b0006 0x7761f5874309b9 0x10cc0ee81670cfd))) (q (q (w 0x237440d80ed11b6 0x59e0018ae511aa 0xedc3a284ad1b99 0x237c4698411160a) (w 0x59c47486ab1c1a 0x22c21988d515ca 0x3b446d88e50002 0x4d20b3c00311ba)) (q (w 0x262c1a6810d111e 0x294c3f18a991632 0x237c47484ef05da 0x170c0438b7f1112) (w 0x4472844702ce 0xc40d80ed11b6 0x230c2f9825c82cf 0x1cb446984a9093a)))) (q (q (q (w 0x1d243dd877d0702 0x159c472876b1332 0x77646a81dd0822 0x34840db827f0fed) (w 0xfec1ff82ed158e 0x217c10085f30c26 0x4340888b5d1186 0x2c644c5834d11a6)) (q (w 0x23a427788e511aa 0x237c47c86008433 0x21742f98c348437 0x1a5c312821b1186) (w 0x1e943dd87e70646 0x8643b58acb03ba 0x19d404588e909de 0x77646a88e50822))) (q (q (w 0x20f409b81b110bd 0x262c589810d0222 0x1f8c3f38a990f0a 0x2dfc46f82ed14a6) (w 0x23a40ee84ef010e 0x206c0b385bf13ca 0x3b446d800111ca 0x363c3e240018006)) (q (w 0x1aa2001c1bf1732 0x8c432b40ed8c16 0x55a0b3c5bf03ce 0x19ac34588830796) (w 0x77629488a282af 0x37e207cc32901f1 0x46c6e3421984f6 0xe8c1f6837a8437)))))) (q (q (q (q (q (w 0x3574354423d873e 0x18d42c142a5832e 0xede0f4833d06ab 0xf4e08d81170f15) (w 0x96a1f1c7451609 0x2c9c3b4425b835a 0xfae0d8899a87cf 0x84c224c263040d)) (q (w 0x128c51e444f842e 0xaf44c04485896a 0x185457a42bd8822 0x12ac219866103a2) (w 0x27c44dc877f0a6e 0x12ac219844d0eb2 0x260431288c4893b 0x13bc254c80906a6))) (q (q (w 0x13bc24e44bd8bea 0x134e3ee8932893b 0x137656789bb1a81 0x195a2a3c2bf10e5) (w 0x273c48d45578b7e 0x15865ad8a528ab7 0x8b21c2c0210709 0x207a2bac2830502)) (q (w 0x1db42aa8ced0982 0x1db449145999246 0x143c40f459f92a6 0x9fc56145c799da) (w 0x179e3028aa68bcb 0x254c41881b90b31 0x17b61778a528b33 0x171a2f7c27f0ec9)))) (q (q (q (w 0x6e449185990b3e 0xeda2ccc9531062 0x15fc34543b78b82 0x20aa2bfc5eb066a) (w 0x167e41084bd05a6 0x105c13f8e0315b9 0x12a62fa84a88b8f 0x1caa2fcc9cf1239)) (q (w 0x18be277811117c6 0x18241fd83ff158d 0x9d424b8b5c8cdf 0x19bc309826f04e6) (w 0xc4e1898d86892f 0x2592337c5bd0ca9 0x2e8c4ad44bd897a 0x155e2ab801c8cff))) (q (q (w 0x942344c4ad10a5 0x1a7434d85fd0bf6 0x16bc4af42519872 0xcf40f885828d2f) (w 0x77e0ef890a8d4f 0x29aa365c0ff01e2 0x1672366c88b010e 0x1b3440b46d98c0e)) (q (w 0x1b863bf85368d9b 0x25e2375c34d1969 0x21ca377c79f1372 0x543ba45998b32) (w 0x1b62378c019001e 0x37e327822d01be 0x374236cc3351579 0x2e2c60942f985f2))))) (q (q (q (q (w 0x125e24b88c28e0f 0x1c2e34583cb1105 0x33d2386c5f71b81 0x194c62e47118c9a) (w 0x1cae2d788b08e2f 0x1ba2396c3171551 0x16a418246e98116 0x35e04580d6860b)) (q (w 0x52a3adc3151885 0x6fc04a414b95f6 0xf0e4e883c2812b 0x68a0bbcdcf02ed) (w 0x329c0a2476189ee 0x1d8e18a8d8c828b 0xf723b2c0111ab5 0x17241d943dd8b92))) (q (q (w 0x95e08982568767 0x3552386c5cb0e19 0x16b4404476d8872 0x27616d809c8f37) (w 0xeb2254c5ad0951 0x16a438343ad85e2 0x2960cd80a48e0f 0x2b320cdcc4d0781)) (q (w 0x92c53343c185b6 0x1a44322845d0afa 0xa6c26d82950c7e 0x197226dc2db020e) (w 0x18dc22b83d10a86 0x196431984cd0d16 0x16ac318457d8d62 0x25626a80948c63)))) (q (q (q (w 0x52226ac3b10ec9 0x16e406d40ef81de 0x52665d884281b7 0x249a3b2c91f0001) (w 0x192c2dc89e5148e 0x169c2e187648f57 0x1f0e4f288e88ecb 0x2c623e3c01d0eca)) (q (w 0x1f4e1a687e31532 0x2b7408687ed19f1 0x2a643c284691626 0x1a7431787e30fce) (w 0x274c5bf84ef11f2 0x1f1c176881b11aa 0x1f1e00e84330cea 0x197410585a9160d))) (q (q (w 0x43d5883512da 0x19d44598977124e 0x743e3876513ca 0x1cc03f817a8f57) (w 0x32ec153882a82f7 0x20b441480010b52 0x1f4c52942a7888e 0x297c0f28377196a)) (q (w 0x2dfc5238087096e 0x14d44f28447054e 0x21c0bd42a789de 0x1d944f282a7033e) (w 0x16a448e417b8a6a 0x246c04f8a5f0632 0x247c00084610292 0x67c5e781268293)))))))) (q (q (q (w 0x1d940bd88210292 0x82c2d4894a824f 0x225c413894d0002 0x19743588919129e) (w 0x1eac176812705a6 0x49e00e87650f8e 0x42e485cd0cfd 0x5ee63580008293)) (q (w 0x25dc153c5af0001 0x27942d3817a86ef 0x20bc3af879906ee 0x233fc4330652) (w 0x19fc09347ab92b6 0x16fc3d5467f803a 0x7433f87c30b4e 0x169c2df81488cff))) (w 0x1498866 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,761166618121920597),(1,68009493755174777175212166),(2,846776246755074181),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,168),(20,626472923812519003786308149333),(36,12027664488512367419431),(39,9076843046387410083975),(42,1035941177416278159),(58,5903665252851260727429),(60,7859249834636969386117),(69,67),(70,37782658519625305644335121),(74,9335065910730336477337),(76,56825896815999337094086789),(77,981897979001675909),(78,76472675473262179528188052),(79,1139510222534189209),(82,389300641935232441916208542080267184160785),(83,15680218908594258329636),(85,6641544022998964551812),(94,549707643026093256057979797638),(96,13208440781555660283974),(97,344406965955898924844542764734553668091991),(101,68915450200555163937857621),(107,126113435359428612),(108,4686035998007800537161),(109,626472924033884436271188951188),(111,631419546256495266526410383522),(113,38387453493361538668937248),(114,968373436358566035),(118,77078245480477032680243375),(119,67103500276667713489936531),(124,267426484283635825972804730953),(138,12544348973408069525524),(147,9335173945438709022740),(148,4685936921015491215398),(158,5192928279894472839715865408880791),(161,102032733366884762294576880003174745585693617192287759488560644118),(162,846776247426293908),(163,6678505071188846551193),(164,75264229214905186262786068),(165,77075699505508196780597405),(171,633902378470284652722085658720),(172,981886983952621719),(174,70126110063686956488917124),(175,70126110207823037634510980),(176,38388006913694296952791069),(177,1139547610492895358),(178,13577299093589848334373),(179,77380439965325850861543593),(180,77682819007702244307476644),(183,837758051981418645),(187,815247201408360596),(188,1148557009912299708),(189,107600633413628802800197700),(190,77077544396104293640642719),(191,1855543526596091921),(199,76472675473262179326828689),(202,72241804224151581202047130),(205,59152755433121046056936128967443071012),(207,9335097462316812542088),(209,1585320401456848913),(212,1116971878934913053),(228,12987070831177568526409),(229,1585320401322975249),(230,959377233696587923),(231,70126147164364328548991125),(232,14093884498193632993367),(238,1148554259388268703),(239,42208019478226786686130376715072061572),(245,99517413433477),(247,8707908163811694452869),(249,87971199090823),(250,1026919682631049348),(254,1324114368627269638),(258,105014636109975),(259,126455515504774),(261,76473007604734096521314457),(268,1657394489109315631),(269,9297875169613139968124),(270,103366240968851),(274,17047216286),(275,4685936918815998287904),(277,5132024103121443089838130125373572),(278,102266259734690),(279,68914417101837637952241694),(280,74659729681894429093699748),(283,309516445619338758067348619332),(284,107605171312670936087953412),(285,13134550210374361653293),(286,70126184003803232857030790),(289,309517654471344368206515503124),(291,99517749108884),(292,75264192591701743681052841),(295,138554371514557),(296,4259926916113489062430877611627308053745139743),(298,1657381842846081063),(299,3837386685927465140231),(300,208915598884909),(301,486445940870971409),(302,61147003097275227364555517762478899266),(303,9408979023553500029150),(306,9298280535363058737300),(307,1950092727538679825),(310,53199193175658590463164552),(312,77380661434346622715986068),(325,77380439983340797851664537),(338,5172633493308243056721180897829014),(339,6235476934005506089033),(343,1049450876786745509),(344,1040449724912705683),(345,33249297399069380650074144),(348,76473708490930307195969689),(349,1108009767241474203),(350,31133418946815949248544841),(351,572025877991956511),(360,1026932878649893029),(361,16711999657),(371,210015244632123),(372,9297920205609078169724),(380,1148522919883980959),(383,209465488941159),(384,17114800353),(385,905323041642455173),(386,1616862093603823717),(387,4686035998007800537158),(390,1540353673946349638),(392,1108007568822427783),(393,262470492295739760873408970758),(396,344407132535403286012850865950324895752345),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(411,923348437818286213),(418,1026937276964864197),(419,1044928025571156005),(420,1026932878649892996),(421,5152348603290967159975581248970884),(426,1112516666678870180),(430,12027664488512367419398),(431,436899747228958751),(439,999917328669073543),(442,4665484109443757495728421985124487),(443,76773025112534950647341129),(444,1035941177416278150),(445,1035945575865442438),(449,8449514117048363720852),(450,99135754459968184181366789),(457,37782916796576829731733536),(466,15053020595190753755202),(468,923326993851793540),(470,572017632392921147),(471,932334193106534532),(473,32946955232168386186657838),(474,986377388634980484),(475,1112515015532159109),(476,119860593524899),(478,623991905946996016830192525476),(480,139100368904339),(481,9187509996730573037737),(482,1612345848116297775),(489,9371662145907978174590),(490,9335178524913900683425),(491,77380661420849020725223623),(493,1657384043480211527),(494,37782953658532082238308398),(495,13208337187768711651407),(496,3726679198787932069917),(497,15348145979623324852294),(499,314473646274736963223181312038),(500,1013402835562471559),(501,6235715655576512020613),(506,1108003719927685270),(534,123159329702032),(535,1144037465621446814),(548,126455716831366),(551,8560325171035266678918),(552,63140865368410444705342629295335899156),(554,125359158239381),(571,122060220711062),(574,1013428127551529110),(578,2535563671855448907461402672087084),(581,3449173),(582,37782658542159797328248864),(587,5152348603291004107514070418317462),(590,4686035998007800537108),(596,4685936917166730920009),(603,616563056158162221057818525849),(606,569490805414119350397137731657),(612,1139532215585317016),(617,1607854894349082718),(618,67103020661321796974485639),(621,139102516584605),(622,4686035998008136097852),(629,1049447026616762533),(643,2555846082366163931527589801771038),(644,2555846082063747991168796903096350),(661,314474552969101674194794111049),(662,1071984270166769830),(664,1026937826452086931),(665,68916188124400893555818644),(673,633901773896644844117984641221),(675,9150296699128439824469),(681,138554371571901),(683,140754200477925),(685,9445854487402173464648),(688,1616862092127354942),(690,15436906723),(698,837766848812695697),(699,9187514494832574906515),(700,15237479035876493942854),(702,139104932864213),(703,77380587552798586611278025),(712,3023169),(715,1076488417469587590),(716,9445872512790900047902),(719,5050815218407704348603649345904722),(721,8523422693281852891271),(728,140754200355045),(739,495453140125728785),(744,309521886043794948981476966473),(745,4686036001307274756156),(746,1720444885033345063),(747,210015244632158),(754,1657384043480358929),(755,77380661434359820211437775),(756,13429788191944442740780),(758,1720444883556876319),(759,38387195225416114324635665),(760,138554371571884),(764,9445854488501685108808),(768,108202919607636519910301769),(769,13503584176538181550126),(774,139654017630414),(775,139654017630382),(776,131407076245678),(777,139654017433774),(788,574473397570472579475550011524),(791,4685968444013389955103),(792,13208364209366677250121),(823,1153058410315161801),(825,1148555905836744852),(827,1657385142991986705),(829,1711436585125773371),(831,76473745379891210655277076),(836,1116978476005171285),(843,136354743525449),(850,1153061708313116862),(851,8560320698774204096645),(860,1751936540138848260),(861,62569327548887949571621000),(862,1769972931565568044),(863,1787965337157812228),(864,1026930674592751688),(865,1823994134176776196),(866,1842008532686258180),(867,76171514145718916993065096),(868,1878109352683544596),(869,345768095565633836532780046056468941840533),(870,127554691555400),(871,29319919473862673959354400),(872,3547447),(873,31133234447846165530722324),(876,9335097462319832735945),(877,3318025),(878,3350793),(879,9998612718994336612418),(880,1873550777609060432),(881,3350799),(882,3547409),(883,126035017979635242799349786),(884,126112335646474244),(885,70126110207819734737518663),(886,8560320698774741164228),(887,15237582619218283315238),(888,981897982156275784),(889,1026940575633997924),(890,3416349),(891,527407191603052186705362124817),(892,3547421),(893,3383583),(896,3514655),(897,3547423),(898,3350817),(899,4058770141607484588068),(901,9445872513899271258321),(902,33551491928950896100589612),(903,3252519),(904,139104932864215),(905,14499618272979467206722),(906,1783483730447679532),(907,1071983720276877513),(908,1819512527466643500),(909,1842030525603495980),(910,3579060207451055112223),(912,9187523500931043066009),(913,257522661221316976362240917526),(914,1860055372158091323),(915,119688268305299409180672066),(916,126035018123768025208995866),(917,1603336998251765833),(918,32039670540121858879045636),(924,3547457),(925,1121518367436087446),(927,3252551),(928,210015244730478),(931,29319919527919614859411478),(932,3481929),(933,38387896242240905932324934),(934,9371914347487110922366),(935,14610298737421724516418),(936,13208440770560342548553),(937,12618036865013211799574),(938,80273342496875),(939,1878068121400131634),(941,30830486416546749686530052),(942,115465033918161135642271766),(944,1585336894332592145),(945,262474119257666047147497807878),(946,9187527980335105744968),(948,13208364209916567396390),(950,3579078225700204052500),(952,92368775725188),(953,1026900988382969956),(954,900800198816596040),(955,1657384043480219665),(956,13134550210374361784388),(957,954843394345042004),(962,3514721),(963,1134987379439861884),(965,1143994578694602878),(966,963850593599782998),(967,1035908187637710950),(968,83572682702980),(970,126034501659974905484714052),(971,3449189),(972,3481957),(973,4686022490507923087433),(974,3579082729299630088214),(975,3383655),(977,3449191),(978,3481959),(984,1008886589873487968),(989,3481969),(990,87971199107205),(994,98965845491844),(996,38387896215219308503482400),(997,1139534415078768788),(998,4422080338314117699579800034803847),(1000,15385147558010427047996),(1006,3137893),(1007,1031448572636463213),(1014,725163654659670032),(1015,761196308224704657),(1017,76472860084835697019748486),(1018,1544804498089427006),(1020,17114800360),(1021,62871706577752443885592712),(1034,1585320400853245984),(1039,136354073264332),(1047,12544240880419607224340),(1052,38387195238940658578825278),(1053,1585320400987488287),(1055,8560329696078257004680),(1064,14093884496543895789647),(1068,1909596067906437182),(1069,689133764974657566),(1080,1531292598890307652),(1084,76169742915970285777748092),(1086,1616862093402497118),(1088,815235655193903188),(1089,9445872513899271258316),(1090,9445872501804441968788),(1092,17114833145),(1094,9408960992110882447510),(1095,70126110207819738898407560),(1096,1612358492500041798),(1098,1657393389127671825),(1100,1878069770868924493),(1104,77380661434351023514378446),(1106,99516809379987),(1107,1031423831812767891),(1108,631425591586668718407550746814),(1110,8458396230616527526634116325482564),(1115,64987400661665223802036359),(1116,815239503753126021),(1120,1108003720128938134),(1121,136905171460325),(1123,37782916823603376103587876),(1124,13577375652582880043056),(1129,1035937877538299975),(1137,267426484283635819374929559620),(1143,14647106653327127003140),(1144,983027757818548728225922727940),(1146,122407650373614628820762655),(1148,126455917830255),(1150,9371972920119111884869),(1151,990910129817165977),(1152,959366238378991749),(1153,8449622213886123122823),(1154,98966516506685),(1155,7859263343234412232836),(1157,136349240836228),(1160,1031445275377049801),(1161,109961766567999),(1168,309522188201359284755134529580),(1177,1720444885033345118),(1185,262470492037476332793191866412),(1192,945894393560854487196821405758),(1210,13208422760010325221414),(1216,12618036868861838114889),(1217,12618036870511105556559),(1218,846776247090651269),(1219,1720444885033271358),(1220,1720444885033271327),(1221,1540282755446382614),(1222,114860497212369227316109380),(1223,1720444882952806462),(1225,3416421),(1226,3023205),(1227,1148536116574019782),(1228,3383639),(1230,4686035998008136040479),(1231,3416445),(1232,1724939137671037008),(1233,37783433354953239219109968),(1234,37783433354953239219109920),(1235,1071984270166614182),(1236,1720444884832018494),(1237,968373436425642131),(1238,1153061708313116883),(1239,1540282755446104086),(1240,9445872506202152935572),(1242,1148539965200285846),(1243,1148536116573626521),(1244,3383679),(1245,3137917),(1246,38387896264764402701156432),(1247,7822108621017824526366),(1248,1540278907021344799),(1249,959382182841196677),(1252,1013397337601654920),(1253,13208364209916567396422),(1254,990909030104211609),(1255,140754200109225),(1256,1139547610023534761),(1259,37782658519625305644466208),(1260,120960709206212),(1262,15385147564608570490916),(1263,3137889),(1264,1144052860529328352),(1265,140204444549345),(1266,140204713124072),(1267,6641503475754548756510),(1268,64987179143083960426365063),(1271,107598235323379625314820132),(1272,3416405),(1274,8707894651363880632489),(1275,2892119),(1276,1873550777474744352),(1279,29319919527919614859722784),(1280,74357498236005668642955430),(1281,14130642861308592652320),(1283,77078245489497428155097151),(1284,1013427028241260745),(1285,1720444885033402430),(1288,999917328266346631),(1289,210015244730462),(1290,210015244755038),(1291,8560329696077853819015),(1293,84122639433756),(1295,135802303979668),(1296,5866771764703841648776),(1297,990909029768831124),(1298,959376683940782227),(1301,136905774579798),(1302,76171071275208273185276037),(1303,900804048113533000),(1305,1031445275242807497),(1306,136349710721108),(1307,1144031963700273247),(1308,1134991228737126484),(1309,1143998427991883860),(1310,262470492037476332793191841836),(1311,17181909207),(1312,140750910832712),(1314,117110606307475),(1315,136905708085417),(1316,7933005284632488460420),(1317,120960709206164),(1318,8560185559446818193543),(1319,9445872513898734067869),(1320,314474552489441286233616810015),(1321,1720444883556876350),(1322,1139527817807241369),(1323,1044947826982305928),(1327,1139546507558756505),(1328,29319845709414273399390228),(1329,3514709),(1330,1134990675491397717),(1331,130307430326444),(1334,1031441426146336915),(1335,1013428126947205270),(1336,2941285),(1337,1720444882952871998),(1338,1139534415481462938),(1339,17181958393),(1340,1724948484660625468),(1343,1720563082667417631),(1344,15237582613719651172374),(1345,3121509),(1346,720663361822457991),(1347,9408965504507206557855),(1348,959379434061930644),(1350,38388007008281438160666684),(1351,210021687222394),(1353,13134568226422340083780),(1354,8560320698775009566884),(1355,86871619936289),(1356,3449175),(1358,14647106643978392584196),(1359,3449161),(1360,257520848090832965900827885576),(1361,257520848017045989606123896840),(1362,257520848090832965900962103304),(1363,9445881522749001547998),(1365,87421443252359),(1366,9298203974172413624516),(1367,9298226493818341236872),(1368,1139514621721690274),(1369,13209409045030117236743),(1370,37783433305411993916112928),(1371,37783433305410893599178784),(1373,2793801),(1375,1441255788768526368),(1376,9335097462319832735908),(1380,1724931989905834064),(1381,3514711),(1382,103366241001619),(1386,38386973855493775927328800),(1387,1148555905367113890),(1388,1657385142991790097),(1389,3514697),(1390,193520556818449),(1391,12544240884268099321929),(1395,1531305793096949828),(1396,810727104274112585),(1397,1026930671908069381),(1399,257520848017045989605989679112),(1400,12101532540045925859396),(1401,4686035991410394767380),(1402,37783433354950489835978772),(1403,15200680126069894455316),(1404,940942028867007175288410374204),(1405,851279847053607069),(1406,3023201),(1407,32644834489262066062721056),(1408,257520848017045989606124191776),(1409,30528956027997586176131104),(1412,9408830389920510238877),(1413,29319845709410425108693012),(1414,959350843336884357),(1417,12987079838376353505309),(1420,12618144956902162473030),(1421,8560320698775009263749),(1422,62870636653085369849487502),(1423,29319919505397767626555414),(1425,63475173286816934754680979),(1428,29319919505393919335858198),(1430,16711999717),(1431,7674552683927042113669),(1432,7895931629409625882640),(1433,716156463458951304),(1435,1711436586065633372),(1436,905316444572688532),(1437,1441185969645813777),(1439,38388006945228844958466096),(1440,126035128849273411945013284),(1442,716156463458975889),(1443,118211795779732),(1444,2924887),(1446,13208364209916567248966),(1448,1153060604975915181),(1449,1720444884832018526),(1450,12544348966810663755796),(1451,2150128559605231334346751075393563),(1452,38387453524886736060530736),(1453,3137895),(1455,66497856833787026402869393),(1456,631419243840446821342454792354),(1458,37783433323421443348201508),(1459,9076811512392852299974),(1460,1040455223679312073),(1461,881516070503235676836121051156),(1462,3468402264857574031380),(1464,1062975421308764229),(1465,257522661627167870579594543126),(1466,272378244514514778272773226518),(1467,114854631251345926030852133),(1468,267426484283635815526437519368),(1469,954875284611965065),(1471,16711999689),(1473,91819959591047),(1474,815249399827603589),(1475,1720444885033213983),(1476,8264857501485405077600),(1478,13208422760010325221446),(1479,63778253305456582278062212),(1482,1108007568822427798),(1483,626468994951359375908892221589),(1484,905311496569036933),(1485,1711436586065633340),(1488,7221082576900328431826064871538724),(1490,103366240018453),(1491,12101532540045925842952),(1492,841874186793285181288087199826),(1493,136905708314825),(1494,959382182505652377),(1495,1720444883556900895),(1497,124807187701924),(1499,12101532526851450347528),(1500,124806717800596),(1501,968391031027835033),(1502,1013430327111630998),(1503,1148541614467629206),(1504,108202919607636519171989542),(1505,4686035995259021262879),(1506,1711436586065502237),(1507,1135011021691650204),(1508,1031423832416747653),(1509,1148541614467727510),(1510,117658348609669),(1511,1031423831812808851),(1513,74961702666184630088179784),(1514,4686035992510107738141),(1515,9482639885309171630216),(1517,1724912746170286112),(1518,11806488197315359408159),(1519,7221379674952900441184299689615428),(1520,13208332683068834390054),(1523,12544240884268099248148),(1524,6051198665896525602885),(1525,959382179284066437),(1526,38388006850629059836379167),(1528,1135033560404377661),(1529,1135017067729715261),(1530,255044968012293734397047472150),(1532,633902378211913112409670434975),(1533,9298185943824139460677),(1534,7896021713497137275014),(1536,16712007895),(1537,9445872512250003554485),(1538,1032498818955718821412696924228),(1539,9445881522749001416894),(1540,1720444883154198590),(1541,15053020599039849799746),(1542,1139540462862303411),(1543,13577299091390624038989),(1544,1130538760830238870),(1545,1603340847884836900),(1546,202317321011248),(1547,38388006895683750760792096),(1548,4685909893919564873760),(1551,130307430523052),(1552,9408956492909435797708),(1553,7674777890300112208007),(1554,29319919527921814218211350),(1556,1148536116574019785),(1557,1139527817807634633),(1558,990909030104211589),(1559,905311496300576903),(1560,3210030721795574898692),(1561,886440029462153668466744033381),(1563,122060220457095),(1565,1013428127148531847),(1567,122060220211335),(1568,1711437685778587708),(1570,968387732626989206),(1571,208915598639163),(1572,1711436584052023325),(1573,9408965508355497582782),(1574,1603340298196131876),(1575,1139542110049312935),(1576,13208337187768912502791),(1577,6896281739058667973788143892611076),(1579,886471457437845056170932953120),(1580,13134568226422474448964),(1581,2576128491667288936085707345477676),(1583,108312969494662),(1584,9445872513898734256301),(1586,1612345298024783945),(1587,13135149224309576998980),(1588,118207567093831),(1589,1603340298196131908),(1590,1720444884026376251),(1591,76170591758968490734878868),(1592,65894390187793823386845316),(1593,12064648055249806393410),(1594,1044945627757215825),(1595,981902380337037398),(1596,9408947493957323702462),(1597,9371954918371362455710),(1598,9408979023552627589310),(1599,74357719596934553157623974),(1601,9187383869000824160409),(1603,8560329699926614810760),(1604,8412674679794329354372),(1605,9298059812248247607377),(1606,68916815457832183499653268),(1608,633902378211985201893505482950),(1609,2941239),(1610,122408425186410819356295234),(1611,119688342092277903713206338),(1612,1878059875465732164),(1615,13577366645385034596400),(1616,1008921229187940551),(1617,12987070831177568526368),(1618,1585335794821480477),(1620,138000857333908),(1622,126035128849273411945013316),(1623,959366238378950809),(1624,968391031363379333),(1625,8560226109437932347527),(1626,70126110207819738898301060),(1627,8560293666731079549064),(1628,1044949476249747589),(1629,4685909891720541347860),(1630,29319919527918515347783700),(1631,77380661420849021262217422),(1632,8523395679379461947524),(1633,38387896273767753061204000),(1635,1589840495839526974),(1638,107599010100150317097787465),(1639,1067478469435760772),(1641,1193490186344906756),(1643,108312164221061),(1644,140202431144134),(1646,120960574963845),(1647,31133418915280302805082134),(1648,9187528000683587739782),(1649,761194658957279377),(1650,887312492832915590),(1651,9371954918370355814558),(1652,846776247694631065),(1655,38388006945228844958449744),(1658,139104933036257),(1659,1724947384947744828),(1660,905316444572688534),(1661,633902377326244210292368334998),(1662,3579082729299630088221),(1663,9408884439714182586569),(1665,8302025743298712903840),(1666,8449545644995674964101),(1667,1040449725517054102),(1668,905316444102901908),(1669,1031441426750709908),(1672,6235715653377287422097),(1673,117112082899092),(1674,8301741982433502462088),(1675,1148544913002610895),(1677,16712122473),(1678,13208945174268498165830),(1679,1013396238090027156),(1680,314470019275885660304069607472),(1683,9408911461862038323398),(1684,13577299091390355546160),(1686,1108007568553951367),(1687,86871083065377),(1688,15385147560759206117436),(1689,1121518367436087431),(1690,119860593524888),(1691,981889732597473426),(1693,33249445004552116728627268),(1696,1720444885033295959),(1697,140204444295337),(1699,13577366645383625285680),(1700,77682818922115706425385108),(1701,1139528917520195737),(1702,9113736533434445668516),(1703,1040457421158785193),(1704,1013394038731186312),(1705,1013429776953188487),(1707,77380587633858430155210914),(1711,5866753748655930482824),(1712,761196308224721031),(1715,4612235510914549547037),(1716,140754200338601),(1717,1008926177124515936),(1718,208915598770235),(1722,107598235323386772274618404),(1723,9335065929424987136153),(1724,116010624778388),(1727,8781690621112601616550),(1728,8191322753158112985223),(1729,549710364806472495737670254724),(1730,119687567288493311217205314),(1732,990909029500002437),(1733,1013398437112299536),(1735,87971199082632),(1736,1720444885033345086),(1737,4686036001307274756144),(1738,136904567349449),(1740,140754200338633),(1741,99135754595085519656919108),(1742,7859218298442515480729),(1743,5903665252851260653701),(1744,1540282755446358035),(1746,1035945575865442455),(1747,8301832065972398465177),(1749,76169189639766458592690329),(1750,6494042136800291659911),(1751,9335083949869669654692),(1752,59847953106111429574983815),(1754,1711436585126027349),(1756,1540278906820018195),(1757,999917328065093785),(1758,135802303979684),(1759,1035945575865442471),(1765,119860593524916),(1766,15385039471619370270793),(1767,12148039828),(1769,77380661434346622716108958),(1770,123615801299341883471872004),(1773,8301940156211544694937),(1774,1540278906820042759),(1778,13134644787616005259300),(1780,53199193144132843315757192),(1790,1117016417277452433),(1791,136905708314793),(1792,1121531559226450020),(1793,1589831148581290032),(1798,140754200354985),(1800,1116980129031184516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7c3cc85af02f5 0x5ee2198329105e 0x1eae16985ad1055 0x2c4c08687ed092d) (w 0x2a643c2898b15ba 0x1a7442f87e30fce 0x237c46185f30c5e 0x1184277849791ba)) (q (w 0x236c17686950866 0x19fc0bd87ab0b5a 0x2317c01d024e 0x18be00e862f11c2) (w 0x18bc33fc6b10cb9 0x18be00e81270292 0x25621bbc37712c5 0x42d687ab85a6))) (q (q (w 0xdf4124817b12b6 0x49c3178149088e 0x140c2f64127803a 0x5ee09388e48293) (w 0x1d6a317c1271195 0x20c23e1c5fb0bea 0x106400747c7824e 0x2b340ef47d3883e)) (q (w 0x50a0efc2db130a 0x342411280c3021a 0x214c65d895317a6 0x16a44b486cb03be) (w 0x159c31780010b4e 0x5ec4b78433088e 0xdf4093897d05da 0x82c46541438f8e)))) (q (q (q (w 0x22ac3e3814312be 0x2dea0a1c12702f6 0x79c6a7819f1582 0x1ec11546cb8ac6) (w 0x79c0cf85631a9e 0x16bc2d6895f12d2 0x7441880010b4e 0x25bc22381431246)) (q (w 0x16620a1c17b024e 0x8ae4a986ad0222 0x36c22ccc64f0bcd 0x242c405820306d6) (w 0x14fc07880ff082e 0x5f43bf8ab1028a 0x32f422684e513e2 0x16a40d584ad12d2))) (q (q (w 0x82c15c895f10a6 0x8ac4398831010e 0x22ac219810d0222 0x50c4b780011246) (w 0x1d8a0bec12702f6 0x11ac40a890b007e 0x26643bf80f101fe 0x1d644f88ab1028a)) (q (w 0x166440f422b950e 0x16a426084d112d2 0x22ac105895f02ae 0x18ba0abc9530d5a) (w 0xa3406f417d82fa 0x27c67481e10c86 0x13b411540df85b6 0x1d1c226887309ca))))) (q (q (q (q (w 0x6ac256876d06be 0x37c429866b0866 0x82c4af85a912d2 0x169c0be88311246) (w 0x50c317896f0002 0x37e09388ab02f6 0x107c34583d10745 0x14345b6881f0936)) (q (w 0x1ab40ab84e50a2e 0x20c404380df12a6 0x19ac0bd892302fa 0x18bc00085a70286) (w 0x25a206fc12712de 0x16bc2d6895f0d96 0x37c0a1c37d0b4e 0x111c0bd862f0002))) (q (q (w 0x64a06fc12712de 0x199c51e4127829a 0x5ee0d5881082af 0x3b629482fb01d9) (w 0x11a20bec2b505f9 0x23a427782ed0fea 0x4d408688db11be 0x273c0438b7f0d56)) (q (w 0x206c06f80e70866 0x2794493422b803a 0x1d9432e42b98eca 0x16b42d784968a2f) (w 0x279447484ef05da 0x238400088d50b4e 0x10cc230822b11b6 0x206c014801d1036)))) (q (q (q (w 0x1f0c34e4029803a 0x1d1c56a89b90226 0x2c4c0d584ad0efa 0xf0440880eb0457) (w 0x13bc176843301aa 0x79c1a5879081ab 0x20ac06d81e501aa 0x37c0738dcf088e)) (q (w 0x74014876513ca 0x743b28163104e 0xcf4039831a81ab 0x58e1c188a7033e) (w 0x20a42d4882d0195 0x39c6e780d502c6 0x74014876501be 0x167c41340d59042))) (q (q (w 0x9241bb88290b5e 0x3541be88890866 0x67e00e8029088e 0x32c1bb84bd129d) (w 0xb4c0cf85a70b7e 0xa421980d51112 0x369465a40d5803a 0x12dc0f2819f82be)) (q (w 0x2dfc043820b026a 0x3a4115434b9b9e 0x36c18c884301d6 0xbb42d4891d0c96) (w 0x92400084ef1236 0xd2c48c891f0572 0x10cc22384610eca 0x37c073801d1b9e)))))) (q (q (q (q (q (w 0x36a115c0d50052 0x2594427864b0632 0x1eac2d783e10196 0x37c0738dcf0866) (w 0x111c230837d0492 0x7401480d50456 0xddc17684331072 0x8ac223837d0492)) (q (w 0x32e00e802913ca 0x32c4a782a71295 0x7401484470492 0x238a065c22b06fa) (w 0x256c20883530652 0x17242e6894f12ca 0x169c2dc85bf0002 0x32e00e822b0196))) (q (q (w 0x7406586b10a2d 0x36e33f80ca81ab 0x18c41948c990f41 0x42e5896512b6) (w 0x383406a80db0b4e 0x32c35889cf02ce 0xa600e8029088e 0x9ec38d40cb91ca)) (q (w 0x35fc14a40d584fa 0xb6c0ef82010c0e 0x36e455816302ee 0x11c4dc87c30bad) (w 0x2c4c56a87470efa 0x6ac219897d09de 0x19c0624177895a 0x1b5420483e504fe)))) (q (q (q (w 0x1ae43ad86e51016 0x43402387891a22 0x24243a3853913fe 0x516558814480cf) (w 0x21cc03384e5150e 0x12b40bb866b19fa 0x20c407580e90356 0x16a44b480db10a6)) (q (w 0x248c065816312be 0x37c0738433088e 0x7400085a71156 0x19e014895312de) (w 0x111c03381430195 0xa44b7801d0002 0xa5439c8abe80cf 0xbac2358bfd0ede))) (q (q (w 0x32d413f834d00b2 0x70c08681e51016 0x82c43980c30332 0x2f4c59c8d09010e) (w 0x32c41881431246 0x118400085a700ce 0x37c0738433088e 0xa4455896f003a)) (q (w 0x19e1b5831c8053 0x2c8a055c11b0155 0x1ac432a40c38882 0x36e33688828197) (w 0x117a06fce030a79 0x2d40cb4143806e 0x158c2d98a9482c7 0x17ac19f858482ef))))) (q (q (q (q (w 0x131426b881e83bf 0x92620f83a28457 0xa9e2b181e91635 0xae616182c90e31) (w 0x23c421c872b0e9d 0x6418d42c988d2 0xd0c19f83b9002a 0xc5418b84668633)) (q (w 0xc5e21d8da0862b 0xdc42d283ff00b9 0x3cc08087b08697 0xf1c1f8801486ef) (w 0xf962ec8b708707 0x115a145c28b0cb9 0x2e8224bc4c5087e 0xbf225bc4310c56))) (q (q (w 0x1d4a25ec21f0446 0x19244ab45178862 0x167e1dc831e8b33 0x28f22e6c27901a1) (w 0x20c1d145d7855a 0x1e6c31384a88bcf 0x18be081845c8953 0x272a345c069025d)) (q (w 0x1d8a365c5f706b2 0x1d6e2338469008e 0x14f429c84a11815 0xb261a782c88ec7) (w 0xce404385c10745 0x1db60878a9c8ecb 0x172e2e485cb0c35 0x1b5c003843b1b71)))) (q (q (q (w 0xe041c3802300ca 0x1e04583531566 0x1b62011c41b107d 0x118c2c646d78c82) (w 0x19c1cf44638c56 0xa9c0438a6d0672 0x30aa033c17703a6 0xfb41bd80150dae)) (q (w 0x21c3b28497073e 0x10fc58441778672 0x125e51d8834854f 0x1e4236bc619000d) (w 0xb2423646d98212 0x1e6e2be88308593 0x18dc50f868708b1 0x9423d5c1030cb6))) (q (q (w 0x344c168425194e6 0xa6c14a8645175a 0x13ac65742d18206 0x1a1c4e6845f0c8a) (w 0x1eac08182d105b2 0x19a4178869a8f8f 0x16bc1948cac8d37 0xa04136820e8fdb)) (q (w 0x3404881e5028e 0x11d2136c081037a 0x16ec2d047f18a26 0x10f423a47f586ce) (w 0x20761948c6a9013 0x123227ac4f50a75 0x7e41f3448d8966 0x151c4bd42f585ea))))))) (q (q (q (q (q (q (w 0x1ab445043e78052 0xadc0b881548a8f 0x1a3c070c18701c2 0x1c2c353890a830f) (w 0x10a2353cc3b071e 0x1c2a41cc3ab0762 0x130433688391466 0x318435382dc9083)) (q (w 0x2e5423b86350d1e 0x29d40c3815102a6 0x15540da866d0756 0x21020a8c4c10aa2) (w 0x6d649a8153887e 0xa44a281510851 0x15441d583b1036a 0x54626085550376))) (q (q (w 0x20e416ecd990e15 0x15440a8866d0982 0x54626085550376 0x4d20ddc22902a9) (w 0xe4434782b702de 0x19b453a818708ee 0x13042aa855102a2 0x1a9e0b8868e8723)) (q (w 0x55423b801106f1 0x4634782b701c2 0x19b42aa86a714e9 0x61c5ca46a78982) (w 0x19b41d880110ca6 0x29d40a884c10aaa 0xa441280118d4e 0x1a3c0b881c4830f)))) (q (q (q (w 0x109416e894514ea 0x15442aa866d030e 0x61e01481510982 0x19b416e83911289) (w 0x13040c380290aa2 0xec40c381c30852 0x13042a885550756 0x5be15b816e830f)) (q (w 0x19b421f87cb0932 0x16fc45e42dd8982 0xe462a886550e16 0x2a643f3898f08dd) (w 0xd4c0c186ff0e02 0x4ec17b85030222 0x192c24c8939125e 0x24d41c886370c92))) (q (q (w 0xb744338929122a 0x66433680110d1e 0x61c0a884c10aaa 0x71468488bc8023) (w 0x1264070817102de 0x10940a981510aaa 0x1a3c2a88011030e 0x6d2070c66d0982)) (q (w 0x1c2c07086370cde 0x154400884250cda 0x191a008c1870982 0x6ea070c1d703b2) (w 0xa446c413b802e 0xd8423a415191ae 0x5be4c98c5882a7 0x54a0b8c32918b1))))) (q (q (q (q (w 0x19042d241538a22 0x97a0c3c65308ea 0x19443f841b58ca2 0x97e2e0801c8377) (w 0x304216ec20f0039 0x2409243918c66 0x11ec24a852e8853 0x17ec34e449588ee)) (q (w 0x131c153466d89e6 0x19be2d68d9a854f 0x1a9e328851318f9 0x1a4c348866b0d69) (w 0x5c45a489808d27 0x20c46a46ff8866 0x191468940838fee 0x1c2e0838a4a8e03))) (q (q (w 0x1f2e31c864508e9 0x1fc618e831f08e9 0x17a638d87ad0bd1 0xa523d6c40f181d) (w 0x20e616082cd1436 0xf72420c4ef0951 0x2ca242ec6650cc6 0xbc557486186a6)) (q (w 0x148c28e8dca90c7 0x22762dc88b4910f 0x36aa38ac73f0e29 0x8a40e981d70442) (w 0x21c3fa844e8443 0x7540e9887b0b86 0x756326801303b2 0x76633a822110fd)))) (q (q (q (w 0x226c3bf86c9172d 0x104421883e10a7e 0x225c07084ad0356 0x1a1c07388810036) (w 0x27c38886830d0a 0x5c51f8293052e 0x74c009800d03ae 0x4c3ba87c50c9a)) (q (w 0x7644578017001a 0xa4440401b83aa 0x4c0eb82970442 0x1f1400d889303a6) (w 0x340098017102e 0xc641a4400d9156 0x5e28981b48027 0x1a0200dc5bb0039))) (q (q (w 0xc8c2b6845f0936 0xf7c1a8838081c3 0x74e6898348836b 0x6420eac5eb0b09) (w 0x2f623b80bd07f2 0x31920c8c0e70271 0x1fb437041d78f3e 0x9720ecc4110956)) (q (w 0x17844c642218f76 0x1242c64229864a 0x189405340498b1e 0x976267845e814f) (w 0x29ba1efc4cf0e15 0x193448545eb823a 0x1944176878a8d93 0x1c2e251867c8dc3)))))) (q (q (q (q (q (w 0x194400685130fe1 0x205e444890a8feb 0x1dd427281d90ee5 0x291c23a85bf0ef6) (w 0x34d43b8865b1776 0x205c3c3881f0f8a 0x194418f831d0636 0xea41d787f51ad6)) (q (w 0x15ba3fac00d076a 0x22442af89bd06fe 0x16fc3ba87730bb6 0xdfe33085a70b86) (w 0x17cc3c785b90b35 0xc74190869d14a6 0x12d41144321801a 0xb4c1bf878e8453))) (q (q (w 0x1f8c32d89930f46 0x33d419087870fc2 0x474297881f003a 0x1e2c18f831d08f6) (w 0xebc1d48d350fea 0x1b24272800d076a 0xc7436484748643 0xc86190800d063e)) (q (w 0x1b84177885b08f5 0x1fd43c58d350642 0xea41d7831d076a 0xc86230800d063e) (w 0x2ab21bfc9cf0039 0x29c3af459b8b7a 0x10aa053c44d15ea 0x1a761cc839f010a)))) (q (q (q (w 0x1dec364c5a90001 0x1e3c1e184570ee6 0xb4c1cc869d0a96 0xc7418d8755139e) (w 0x170c1908c77063e 0xea41d783b50de2 0x1dc448587c5001a 0x1bcc6a787708d3b)) (q (w 0xed42d685af0f1e 0x341d483af0636 0x2eb43c8469d8d3a 0xc8463b80010ef6) (w 0x1d541da83a9075e 0x3418d831f0d3a 0x1fb41f143a98ee2 0xea43e243b58822))) (q (q (w 0x1a762fa860087c7 0x146628c81b909a9 0x34b2370c5111a59 0x189c23546f18a16) (w 0x112c55d866e8de7 0x1ab400847558866 0xe76210839c8023 0xe661cc86ed1559)) (q (w 0x3e6313862501f1 0x19e2376c10108b5 0x3fc3c6467981f2 0x40c14a477181e2) (w 0x1dd607d8d148ee7 0x1dee037807b0f19 0x116a3c7c3570e59 0xa6c157cd13055e))))) (q (q (q (q (w 0x1fd6255897e8f23 0x18f41e885430ca9 0x116422f89b10c6e 0x18fc34182948a87) (w 0x264c4f7844a8d07 0x83409a481793e2 0x25f443dca2b0cb6 0x79401489490e9a)) (q (w 0xf4c51b8860912f 0x25b44938135021a 0xb4c2e1820d0356 0x25f42be87ab12ae) (w 0x225c49c88ff1292 0x79416d88570d0e 0x273c2e187aa912f 0x135c1a48bac9137))) (q (q (w 0x225c32c85430c6e 0x79c0f2889b05a2 0x14c217840085a3 0x183c09a874d07a6) (w 0xe2c1cb84c5002a 0x33943808b7f072a 0x92c12387c70d22 0xec2bd821f05b2)) (q (w 0x1a0c3d58d4909d6 0xa2e2be82d10516 0xd2459c854d0d65 0x18dc4e68bad1a26) (w 0x2eb2168c65d0cb6 0x70c40741d383a6 0x18dc32c86b3112a 0x15c44c987b703a6)))) (q (q (q (w 0x83449381390bb6 0x157c16885a70b86 0x794169896312da 0xa2c4bf88cf03ce) (w 0x23a449c81db1476 0x129c25d8a3c8517 0x20d2163c2c7059e 0x50a145c97d0516)) (q (w 0xfcc06441438076 0x147c5ca42d181a6 0x1d4c4fb853e8717 0x13b42028b1e872f) (w 0xfce313875287a7 0xfee1fb83fb08ed 0xdb6329836d16cd 0xb3e16785e30d01))) (q (q (w 0x2e52077c1b101dd 0xcec376442f8a16 0x147e263845889d7 0x116212ec0fd04b9) (w 0x360a2a1c44101ee 0xc0449c457b8a2a 0xc044aa46839256 0x15f44bf46ed9112)) (q (w 0x1a0e34186ed12ae 0x1e8c132875112c1 0x5243f188e71472 0xb4c4664149919a) (w 0x15f4492814912d6 0xba409c41498d06 0x116401789068d07 0x133c12e81f30272)))))))) (q (q (q (q (q (q (q (w 0x5244a3402f837e 0x6e42a688751496 0x291c51282e90272 0x28e447385350cb2) (w 0x273a0a4c4470afa 0x24041a48b390a9a 0x18e46898459175a 0x239c13281490c6e)) (q (w 0x2334223857d1472 0xec427141498afa 0xfbc215425d874e 0x31c41b0800e899f) (w 0xfbc1e48dca8f57 0x2cb446f47c7891e 0x12cc50d8458912f 0x2852450c4470936))) (q (q (w 0x22d2451c90514f2 0x19742d388e10002 0x2cda453ca3f11b2 0xbfe33088dd05fe) (w 0x237c17f85bf1169 0xc040a4864b11d2 0x197445388d70cb2 0x28fc0a4815085ff)) (q (w 0x35a445a48a791ce 0x282419c859a9163 0x316a2cdc6370c6a 0x1874156846f077e) (w 0x9e42ba810d0c42 0x20412c8215026e 0x18ac0fb81f90386 0x2b6434e85930fee)))) (q (q (q (w 0x235c2cd88d511a6 0x2384468887f0002 0x267c2fa85890cc2 0x1f943dd8a990fc2) (w 0x16fc32d864d11b2 0x36443f187a3116a 0x23a435888e705da 0x1d5a156c8b10d5e)) (q (w 0x1f84330858b053a 0x1ac447382ed1b22 0x217a14ec6af11d2 0xefe08681111392) (w 0x187c116825307b9 0x42c13f814f03c6 0x1fdc24084990b02 0x372c5578b391b1e))) (q (q (w 0x153c2a58419084a 0xe8452b84030a8a 0xa242ca834d06b2 0x234443f82ab0c5a) (w 0xefc3f287bb0bea 0x1f8c3d188b5010e 0xbb46c887e90da2 0x235c219829d11ce)) (q (w 0x16b446a83b70b36 0x18dc32688d9055a 0x16fc32d86330c6a 0x1ac435788e9116a) (w 0xb4c45a410b9162 0x42e0858896829f 0x85c3fb80371aa1 0x78e03d827904fe))))) (q (q (q (q (w 0x1c1a13ac275017d 0x1ec0f1821303b6 0xc143b481f7116a 0x23a447c85db0b52) (w 0x237c08588dd13c6 0x133466e41e3829e 0x195431b864d02a2 0x78e0f188e70d62)) (q (w 0xa7647386b1114d 0xc609c803101a5 0xab63ea879702e1 0x4e41dbc07b0039) (w 0x3e607c85d0877f 0x19844c489bb166d 0x78c2e188b488df 0x5c43ee8d908903))) (q (q (w 0x193440488d705da 0x22443a8834d11b2 0x120446a85a7060a 0xa7408588dd0bb6) (w 0x23a40f185b911be 0xc22a5c8b50602 0x105413c87f70386 0x13944de8b3f0806)) (q (w 0xc0447486610a96 0x22d42dc807b11be 0x169c08588dd0bb6 0x120446a829d03c6) (w 0x1ee18088e88063 0x2a3a0f1c89511a9 0x198459b87cf1372 0x120608588dd00f6)))) (q (q (q (w 0x198450a890519ed 0x1ec272810b11ba 0x162e07e802e8a97 0x12122c9c54b10fe) (w 0x20c3fd45958bf6 0x9fc20184070fee 0x17ec30e861b04f2 0x96410c82c5090a)) (q (w 0x1f944cf87bb1736 0x217c6e589890fc2 0x236428885150a16 0x139447088d10002) (w 0x20e0df85db0cc2 0x237c04385a30005 0x20c2d785a911aa 0x152c2c988d7116a))) (q (q (w 0x120403d810b11ba 0x19d44534003853a 0x19742d3862280f7 0x12e434087d70f76) (w 0x1ec47385db120a 0x100c3fb883d04fe 0x15542a881c3037e 0x235c001810b11ba)) (q (w 0x1eec4e781e28107 0x241434087d7003a 0x176c0e181bf0fee 0x237a0f1c10b11ba) (w 0xc044748cef113a 0x169c0f185590806 0x20c24d80030cba 0x42c46e88e70bb6)))))) (q (q (q (q (q (w 0xe541a4407b80f6 0x126c2a88457078e 0x197432c863705fe 0xc018810b00f6) (w 0x47c08c87c480f7 0x78e18288908107 0x11dc660834d11be 0x22d210cc87f0106)) (q (w 0x23e44e588d3010e 0x236446f83050b52 0x23a435888e70432 0xc4001807b0d5e) (w 0x85214ec10b11ba 0x364c45a82790b86 0x234c0fb829d05da 0x16a418289cb0ed2))) (q (q (w 0x86446c88df11f2 0xc400186b111ce 0x1abc474810b11ba 0xe8a001c14f00f6) (w 0x291c45a40318792 0x84c14181f480f7 0x2ac0fb81c7042a 0x2954176833b0252)) (q (w 0x2ce42e1863708b6 0x237c0018087148e 0x22244748567029e 0x13bc45a8d0911ce) (w 0x236c473888911d2 0x12a446a410b8006 0x222447484ef0216 0x42e473800311b6)))) (q (q (q (w 0x237a0fac2ed0251 0x239a085c10b029e 0x47442f42199112 0xbfe03d88d4853b) (w 0x111c0a883c78c9a 0x199c5a9448191ce 0x1cf439f8713192e 0x15562e18c008a97)) (q (w 0x18dc6158a331105 0x1ac426686550c66 0x170c24088d711ce 0x5722c9c8d5116a) (w 0x7d408581f70202 0x206c043817711ba 0x237c2c988db09de 0x170c1e388d905a6))) (q (q (w 0x235424088d7116a 0x42e10c88e911ce 0x23a4169884111bd 0x57645a810b0432) (w 0x139427b829d0e75 0x11ec66e8082853b 0x224429d834d0936 0x1f8c3f387a30f0a)) (q (w 0x23740d5829d14a6 0x196c6a585bf107a 0x864474843d1036 0x2364326810b0822) (w 0x23a417688e702ba 0xbb4474429d8432 0x35843f843c78432 0x4740d883eb01de))))) (q (q (q (q (w 0x193443f849b1036 0x217c272815d11b2 0x17d41e380e309ee 0x864474810b0822) (w 0x28f4192844a81df 0x26e44d48c6d0c4e 0x9ec3bf877d13e2 0x16b4159853f04fa)) (q (w 0x17d407184f31832 0x3bc41e44818822 0x23844688481095a 0xa7446b821911d2) (w 0x338a077c3c70216 0x206c42f87f7023a 0x6ac0d281ad107a 0x3be0ae88d901de))) (q (q (w 0x22d407782d311bd 0x236c38888e681df 0x15f40a8410b81de 0x3bc46d88e70216) (w 0x160c1e8886281df 0x3162085c1e90b02 0x5762ed81518b52 0x12210cca470039)) (q (w 0xab433c429d8a96 0xf1e5ed8986855b 0xde22a5c8871369 0x9d22c9ccd90622) (w 0x20445a427587fe 0x9c02380d68b47 0x113422584671316 0x1dfc3be89f11332)))) (q (q (q (w 0x35e21984ef0a6e 0x29422dac5b50039 0x65435445b989ee 0x17464d68996832b) (w 0x239430fc0031035 0xfb42e8462d91b6 0x16dc65f45d187e2 0x192432b8649084e)) (q (w 0x18b429a83c90f8e 0x124e24983b111ca 0x1df44dc8d4101dd 0x4744ce885e8b6f) (w 0x16dc46c864d172a 0x195640d80ef0a7e 0x195e326811d1729 0x235c32b80d711b1))) (q (q (w 0x69441e885f098e 0x23a440d86550356 0x1f1c24d84030926 0x23a206bc8e50c5a) (w 0x239431685b714ee 0x126c20181ad0a7e 0x168c09c44938c5a 0x124c3fb81bd0b47)) (q (w 0x137c40d84e301fa 0xf24316853501ae 0x124e47280ef0cea 0x23642dbc64d1011) (w 0x14d426f87c70926 0x239407786750c5a 0xf2406b8dcb07da 0x19246a088e881af))))))) (q (q (q (q (q (q (w 0x2b246a0449381de 0x109a32ac49b09de 0x1954474864900f6 0x18b429a83c90806) (w 0x1ea32ac8e501de 0x18b429a86b30c92 0x239406b80ef0cea 0x6f407e85a280f7)) (q (w 0x97403d842d1036 0x14d432a83b109be 0x3bc33a83c90c5a 0x16dc26f407b91ca) (w 0x109c65083b101af 0xfb406b442d8792 0x10b206bc3c90762 0x3bc33a862d0a6a))) (q (q (w 0x1ec46c88e50f8e 0x11d41c78c00885b 0x35c6e58491085a 0x14d403d88d90c9a) (w 0x239407786750c5a 0x254203dc7c70792 0x35e2fa879f1372 0x721c7ccd300c9)) (q (w 0x21400e442d8eca 0x12463d58476810b 0x158c2d9826f0b41 0x1834309865306ce) (w 0x151e289854689bf 0x339a2d0c07d171d 0x101429b45a3874e 0xbdc071453789e6)))) (q (q (q (w 0xdce1b98d0685ef 0x17fc4c088ef0e9d 0x1934472461389de 0xda440d811f08f6) (w 0x2faa316c8d5087a 0xedc04146558202 0x19e6040801c8caf 0x344c247838d0025)) (q (w 0x1f140798a4b168e 0x195423d83f500a2 0x10f4472864d0e76 0x5bc3db40138cae) (w 0x16ac44a85db02df 0xfe459787f7071b 0x19d408f837904ba 0x1ec0a788df0646))) (q (q (w 0xc077843d19ba 0xcec46a834311ba 0x20c08088e5168e 0x16e45978ae8829f) (w 0x14bc27188e907fa 0x53c23a848f110e 0x126c03d81a511aa 0x19d468988db0676)) (q (w 0x19340018b4719ba 0x40421e88e501de 0x1ee08e885f0106 0x8ec24d8921166d) (w 0x267c4c980e108be 0x286c51040838646 0x37fc45a414f907a 0x267c34085db11ba))))) (q (q (q (q (w 0x18b4208853b0efe 0x286c079831d059a 0x152c0d28d130202 0x118443f88e913ce) (w 0x1394326847b088e 0x10f4450807b0e76 0x2394077800311b6 0x53c63d84588477)) (q (w 0x3ba0a7c4471436 0x1a540a7815b1146 0x139446d88a10476 0x193439d800307ea) (w 0x4c03d88e501de 0x37418e4003887a 0x4e2db8d330e76 0x206a03dc671197d))) (q (q (w 0x9cc55340038006 0x37633586a31aae 0x10f466e80131495 0x3440de80a0829f) (w 0x267c57c415b819a 0x5bc30e423b9326 0x2b620b7c5f50b52 0x3ec410431d8b5e)) (q (w 0x20ba1bcc8d51086 0x27c419485db1526 0x2d6c44843fd9326 0x6ac6b3452f8bda) (w 0x10e462886128a97 0x15cc4c0846d065a 0x264c54c87a3199a 0x157c27787e10fc6)))) (q (q (q (w 0x14ae2d5852b06a6 0x10e4309832d0709 0x18c42368ccd008a 0x14ac2d58be11302) (w 0x1f844c984ef06a6 0x1f8c3d18a9f1532 0xb3442240458abe 0x3c1a081d4870b)) (q (w 0x41401e41d583e2 0x3d408283e283e3 0x208c014882481eb 0x7b60f68dae8683) (w 0x10e640181a110d5 0x11b649a80291289 0x14ae0798101075d 0x242a07bc0f70db1))) (q (q (w 0x1a2a2b9c0f30202 0x347435445b98236 0x42309c65f0c4a 0x40c07b40118a1a) (w 0x82e006820a81ef 0x1bc2033c5c100cd 0x148c2e844438886 0x17462e485e88a1b)) (q (w 0x33ea2f4c5ad0d39 0x19c0bb462d801a 0x5de08181d280cf 0x205a0e9c34f07a5) (w 0xc5416443d38652 0x94662682508593 0x167218ac0870741 0x193c31d8ad704c6)))))) (q (q (q (q (q (w 0x195e00783e28b3b 0x158c6a781e70c51 0x1a2e10f8bc68c53 0x24b217bc4f705ed) (w 0x30c234ec93d0052 0x1dfc4f8844b004e 0x10cc6518cbd0e8e 0x40c46f46af8956)) (q (w 0x13744b546d19672 0x273444d82c10936 0x24fc31c86370ee6 0x1b6646f8a470c9a) (w 0x2134437816112b1 0x6fc0dc81491466 0x66436c894d0a9a 0x291c326893f0c6e))) (q (q (w 0x247441585f90da2 0x1b463308b368bf3 0x1b662d9833d0b05 0x1bc608c811f0f61) (w 0x194c2b185b31401 0x245448081768e7f 0x290448f80011ad2 0x169c32c86390c6e)) (q (w 0x12123a3c8d50cba 0x310459b83db058a 0x1f9413e899f0f76 0x1d0417a8d930fc2) (w 0x78c1a685eb1226 0x30042df891b0d82 0x23ac48f8001122e 0x17d435889250cc2)))) (q (q (q (w 0xc0449382d3123a 0x246c0f38230890b 0x12142d385a90cb6 0x2354169891d122a) (w 0x1f3c4dc8740890b 0x9945f9891b1882 0x17d42428103005e 0x198444582d3123a)) (q (w 0xc0449386b1124a 0x22ea132c8bb11aa 0x248c132c2650e8e 0x1442bd44859042) (w 0x17ac0dc87bd026e 0x14342ac457b823a 0x1d3e25e82de8e8f 0x20ba112c1890449))) (q (q (w 0x16b400047518866 0x9e4108475792e6 0xecc0cd861d03b6 0x24dc3ab896a8423) (w 0x2494419814905a6 0x239a3abc947119a 0x1b244b047b18786 0x25cc0a489370f62)) (q (w 0x1d5c5bf883312d6 0xeca364c8cd128e 0x70c3f74487890e 0x1d0424385ec8eaf) (w 0xd342f58875078a 0x26e44488c6505ce 0x9fc3da816f0f3e 0x157c2fa890d15b2))))) (q (q (q (q (w 0xc8445c88e6890f 0x20409b8d8f023e 0x2fec243880d0386 0x25844198149126e) (w 0x24942d385bf12d6 0x291c32d82d312fe 0x2334364864d0602 0x17ae61f8d82890f)) (q (w 0x2daa364c07d1b3d 0x12623d8c9f11326 0x28ca261c14d0986 0x25ea3dec43f097e) (w 0xcd41ce47c5890e 0x19c40a68194873b 0x1f603e8878829b 0x6561ad811316e5))) (q (q (w 0x16bc4b585b112c1 0x16c64e789250b5a 0x25842b1810b0c51 0x24942d685af12d6) (w 0x350c359410b8b4e 0x3bc223810b0f8a 0x25cc466800112f6 0x42d8897a8217)) (q (w 0x42e0858973119a 0x291c4e786490d65 0x273424d82b28b63 0x1aa4322827f0be6) (w 0x6dc0c48901101a 0x337c27288750436 0x1924339810d10c2 0xba44bf81350272)))) (q (q (q (w 0x289420885ad044e 0x25ac0d585b1124a 0x24dc243895505a6 0x270a10dc8550216) (w 0x25ea113c9010c8a 0x1e1a314c8cd0436 0x2732338c11f0232 0x25523c3c43f097e)) (q (w 0x289417447c58f8a 0x23340818b390272 0x34240e6807c8f8f 0x4d203ec103026a) (w 0x23340818a2505d2 0x328406641cd80fa 0x2fc24782410f96 0x1a2c12e8c6f05be))) (q (q (w 0xa5c0ba828d038e 0xf3c01d803519ca 0x10f408f86710676 0x14d408188ff1776) (w 0x1f1c0e6812d0f8a 0x24946458bf4806b 0x13c410d81bd0b62 0xb4c01a896b128e)) (q (w 0x73408688cd12f6 0x1f1429a810310ea 0x251a01ac7c70332 0x6c4081811d0c52) (w 0x18a205fc7c7006a 0x1f1c01a81b10206 0x1f466b85ea819b 0x2eec05f88af026a))))))))) (q (q (q (q (q (q (q (q (w 0x10f4637848f04ba 0x6c408187c50a6a 0x251c47f87c7006a 0x6dc2dc4035819a) (w 0x2fe0f2867080fb 0x42c4a3855512f5 0xba2066c035126e 0x83a0e6c135114a)) (q (w 0x71c3458575040e 0x13946708474841f 0x9fc1a286cf074e 0x9b40b9880d03e2) (w 0x4b443a82eb041e 0x26dc146811f0ce2 0x35e414b81cd0582 0xb4c32688af0536))) (q (q (w 0x255460084110b7e 0x25fc0668925090e 0xd449b810b128e 0x21ea096c19912f6) (w 0x24dc0858947017e 0x1a0a05fc97b006a 0x2fc14b812d051e 0x2fc34a86b2817f)) (q (w 0x251c4bd8487147e 0x2fe01a89370216 0x16fc2568bfb1615 0x251c2438c0112aa) (w 0x249401a89370216 0x3ec42a80e7019a 0x4dc0cc897b017e 0x3c417480ff0ce2)))) (q (q (q (w 0x24dc0858947017e 0x10dc1894035806a 0x2fe229844d086a 0x2f2a066c11f185d) (w 0x2332096c119088a 0xd941d04035806a 0xb040ed88c6839b 0x83e2ed8295052e)) (q (w 0x1df44c989b904a1 0x4e210dc7610efe 0xdac659425181fa 0xe00188d684db) (w 0x10c423c42e98956 0x69427b87c88627 0x20f408e83ea8677 0x6940d5881b10be))) (q (q (w 0x23721a2c61f11b6 0x3bc32d83b50b7e 0x38021b2c61f11b6 0x104429f877f0fda) (w 0xc30f88db01de 0xd142aa88d50c9a 0x236c17480ee868b 0xbbc19d42e98c3e)) (q (w 0xcee174834485df 0x236c27281d90005 0x3222001c0ef0c3e 0x235a009c43d0026) (w 0x176c0018013055a 0x169c2df88df11ba 0x3bc43f865b05a6 0x235419d82e90c9a))))) (q (q (q (q (w 0x22d2001c8b50aaa 0x187c33a80138b62 0x346c00042e981de 0x1924470833b916a) (w 0xc46c80d911d2 0x187c46d82e911aa 0xd7c42f434581de 0x117c21881b10936)) (q (w 0x20f450d845b0272 0x176c471832300be 0x234c2af80ef0822 0x196c2df88dd0b5a) (w 0x237c42088e90c92 0x236430f88db05a6 0x235c17488d50006 0xd1645a881b068a))) (q (q (w 0xdae0d582cd0919 0x196c2df88dd068a 0x237c42088e90c92 0x236407788b505a6) (w 0x235430f88db0006 0x4c46a42e985d2 0x4e077861f0cea 0x35021a2c64b13c1)) (q (w 0x1a541a288df008a 0x3bc33a88d111c2 0x236c00188d90026 0x95404140458c3e) (w 0x1efc2b88be10d96 0x2b6c19389930f3e 0xe1c5bc87450e86 0xb4c46f88d30abe)))) (q (q (q (w 0x169c20885db116a 0x11447486490cb6 0x234447088d71436 0x4c1be82e91036) (w 0x187c46d800311b2 0x124c19d404581de 0x10cc56f87591372 0x3bc47080450956)) (q (w 0x236c00188d90026 0x22d2022c8dd0c3e 0xc1c474864906ca 0x234c30f88db01de) (w 0xc46c8045165a 0x1952041c01306fa 0x43405587530862 0x217c0d881390266))) (q (q (w 0x1d244cc87831076 0x10442d683870e86 0x187c46d883d05d2 0x11459688d311be) (w 0x4c1be800311b2 0x206c0418a1b11ae 0x196c4dc84928027 0x2a8c29f85a70efa)) (q (w 0x4c25981ab05d2 0x236c00188d901de 0x13bc65240458c3e 0x19243f388e90f0a) (w 0x187c46d80ef0926 0x20e009800311b2 0x237459688d30089 0x3bc1be841106d6)))))) (q (q (q (q (q (w 0xc46c861f11b6 0xe04182ff0026 0x4e202834f1549 0x11620283511601) (w 0x18f4218830d0d51 0x2ae33586b68107 0x2392077c4050a79 0xec403d40038006)) (q (w 0x1561fc805480f7 0x1352174c3b90f55 0x3241e6842707de 0x1a6056806901a2) (w 0x32622186e10029 0x19a414482f10dcd 0xbfe2918c2085e3 0xdca060c0c116a5))) (q (q (w 0x19cc0014307823e 0xcee0388a84861b 0xcec1a2c11707c5 0x251c085893686cb) (w 0xe1e28e807a86e7 0x81a1e6c6611519 0x143c26143cf84d6 0x4c403883e287d7)) (q (w 0x14745ca43ef8d92 0x132c51143f98ca2 0x110e06683e2884f 0x2d1a226c3031356) (w 0x1444200445b99ca 0xd4419440186c2 0x12ac2598844891b 0x7a60f4801c8927)))) (q (q (q (w 0x2552093c521024d 0xa449d44c3890e 0x176c2d780f889ab 0x143e255843301f3) (w 0xd34272843108e9 0x12ac1da81d901f2 0x198c27389a483b3 0xb2e165871a876b)) (q (w 0x16c64228029108d 0x7444c580470f85 0x42a023c4ef1632 0x323208ac029022a) (w 0xd1409941d186da 0x14b41c183a08b73 0x9c0234383873e 0x26e424583170896))) (q (q (w 0x12ac3e787d51332 0x364277849d0866 0x12b40c785b0804f 0xe3a023c4470936) (w 0x298421b801f0082 0x1061f08b0315de 0x13bc26e830b0d5d 0xf8a06cc4ab0116)) (q (w 0xb4c00e418f823e 0xc2e26a892a85a7 0xc5e2ed83290475 0x3e20c7c18f1981) (w 0x1f543cb856f0c56 0x10de22d8002871f 0x63e0c781191981 0xa22dc11d1889))))) (q (q (q (q (w 0x9c368449d97be 0x10fc28f40278956 0x8ec07089dc89ab 0x285a070c99f0bb6) (w 0xa54001404f809e 0x2aac45c85b88477 0x2ddc5a044dd836e 0x147e25585db133e)) (q (w 0x3ec45c81f30641 0xc860de80031356 0x167a2dcc7d31971 0x15c1c1400f801e) (w 0x50c6bc4383809a 0x211a0a1cc2d0212 0x5432b459f859a 0xe3c36845eb8032))) (q (q (w 0xf6c1c0438f8bb6 0xf6e3db8745080e 0x2e922fdc5fb01c5 0xc5c1fe8de50582) (w 0xff62d783291326 0x187e3028523154d 0x19845cd82c70da1 0xca42d7838e858f)) (q (w 0x127c33189a2871f 0x54007462989ce 0x139c2508c24801f 0x131426b85ea8c97) (w 0x107e20f85ea8cab 0x16a436582f5058d 0x3692163c6610bea 0x273418a8cf902be)))) (q (q (q (w 0x170c16980870606 0x291c31b85550786 0x204416388248caf 0x267c045882d1052) (w 0x284c3f187a30fc2 0x31044ac42c78cc2 0x267c32b82c717e2 0x15042a48a130fc2)) (q (w 0x273c1e185550a8a 0x139416986610006 0xe82163c487090a 0x150c1d48073149a) (w 0x449c828b044e 0x15542a285411292 0x1ce4bb85c3139e 0xb4c4b685a90006))) (q (q (w 0xea61e18002844f 0xb1c113854192c6 0x992113c4850602 0x364a163c0031bb6) (w 0x176c0fa8c13068e 0x24cc3f0899305da 0x13942d48073068f 0xf0c414882b0b86)) (q (w 0xc041698003058e 0x2082039c227090e 0x1ce039822784ca 0x1c4448a8029122d) (w 0x1ac44e780730afa 0xc8c69d407380e6 0x21c18a839f0806 0x13e41d6821084cb))))))) (q (q (q (q (q (q (w 0x7dc2af834708c6 0x16a436582f50ed2 0x1eec3f08993060a 0x19842fa87410fca) (w 0x16dc1328211904a 0x176c2d481e3069a 0x17d404585c30abe 0x27342a68d9c860b)) (q (w 0x156c52380030c6e 0xb4c2fc83051052 0x2eaa182c073044e 0x89c33a83050b36) (w 0xc1433f84c2860b 0xc1611385c30a6a 0xf0c2aa82111051 0x20ac04585c30006))) (q (q (w 0x170c33f848705a6 0xd341324211844e 0x157c2ed85a903c6 0x2f1442542658bea) (w 0xf0c4cf8265125a 0x1d0400182c70fc2 0x198411385c30bea 0xc0c1b24265890e)) (q (w 0x2f5443789c90372 0xb1c2aa884d127e 0x89c04382d30006 0xd1e13f8bdc858f) (w 0x84413282c7125d 0xb4c182867f090e 0x1fc2108c2270b86 0x1934066844f006e)))) (q (q (q (w 0x363c59c85c305a6 0x153c18a4037810e 0x84c2278b8300b6 0x170c16984470516) (w 0x1502066c9cf010e 0x274424382eb011a 0x215c43b82cd0972 0x70c0df81b9101e)) (q (w 0x24e44e884870332 0xe411e4265819a 0x1641d4888e8073 0x33e406685c30f16) (w 0x99459c80871b1e 0x3340048038819b 0x21c1328b39006e 0xb4c3668211106a))) (q (q (w 0x89c2e180730602 0x11140908478806f 0x17ac6a981cc8073 0xe8c191815080e7) (w 0x26f43f084031326 0x176c33085a91266 0x19b43d6829c819b 0x57c6df8cb48243)) (q (w 0xb4c641821503ca 0x21620e6c0870b86 0x22442ee87a5192a 0x223c0ed834d0e0e) (w 0xc3c16082951b7a 0x16c40d581cd04f2 0x18e41a0808714be 0x159c2e180030cb6))))) (q (q (q (q (w 0xa44a085f50116 0x28da108c73905da 0x8fc14281f51556 0x36f412981f90ee2) (w 0xc3c16082b9052a 0x7342d882790356 0x196c31c834114be 0x25042b386950b86)) (q (w 0x1ce4108800305da 0x1fa409041cd8052 0xbb40e687a90f82 0x22c01485551282) (w 0x1a5401b89cf0d66 0x4862d4855f0bea 0x1ea0e6c24503dd 0x10f40a9407b8ca2))) (q (q (w 0xeac06d41ef8c9a 0x17d417b40db898a 0x89e3138cc28423 0x148c4cb83f7154d) (w 0x14a40b1423f8ca2 0x9961b0845a82c7 0x15c214ac361116d 0xa0b2c5df02ca)) (q (w 0x41c001429d87be 0x83e1078002820f 0xa077c4ed01dd 0x17841c940fb81f6) (w 0x14742c942c7881e 0xa3c00142f78762 0x198c24f8ab4851f 0xb5e16b8002860b)))) (q (q (q (w 0xa0f0c1e10005 0xa5c00142938526 0x7ae0f58002852f 0xa081c1030005) (w 0xa6c00142998532 0xc564c280028537 0xa082c1050005 0x3fc00140f181e2)) (q (w 0x426084800281ff 0xa0f2c1e50005 0xb54001428d851a 0x79e0f3800285ab) (w 0xa148c2910005 0xb6400142db85b6 0xd864e6800285b3 0xa1d1ca4f0005))) (q (q (w 0x2bec00143a98d8e 0xf0e5d680028757 0xa1efcbbb0005 0x91c00143f796a2) (w 0x113e5588002848f 0xa22dcba90005 0x2f240014463970a 0x130e5d9800288f3)) (q (w 0xa294cbb90005 0x300c00140e581ca 0x151660280028a83 0xa298c5310005) (w 0xc0c0014549989e 0x153e67280028607 0xa2adcd770005 0x240400145939102)))))) (q (q (q (q (q (w 0x14ce29980028b37 0xa2dbccb10005 0x2f3c00145f991fe 0x19a650f80028caf) (w 0xa336c7210005 0x22e400146719356 0x19fe51280028ce7 0xa341cdbd0005)) (q (w 0x52c00146af9ba6 0x1b1e56680028297 0xa04ac0950005 0x82c001409d813a) (w 0x51e0a380028417 0xa118c2310005 0x27c001427184e2 0x59e0b38002813f))) (q (q (w 0xa26dc4db0005 0x1dcc00143c18782 0x5160a280028d9b 0xa367c8390005) (w 0x5dc00146e18eea 0x150e2a1800282ef 0xa383c7910005 0x2914001462f8c5e)) (q (w 0x7c60f880028e43 0xa0eac1d50005 0x3d400140f781ee 0x7b60f6800281eb) (w 0xa3a1c7870005 0x32a40014035806a 0x1dce6bc80028ec3 0xa002c0050005)))) (q (q (q (w 0x1234001444d889a 0x1dc63b88002891b 0xa10ec21d0005 0x13740014047808e) (w 0x147e28f800289bb 0xa0a1c1430005 0xb4c497400387fa 0xf9c4be43fd926a)) (q (w 0x1b623bac94507cf 0x17d402446d98ac6 0x13642f547878abe 0x2ac35244c7898e) (w 0x2062055c64f0d52 0x13661be8831006e 0x1a96433802910d1 0x1b603680791215))) (q (q (w 0x107a03cc6450475 0x2d7c0a544198832 0x2da403d441f8756 0x1ee28985590832) (w 0xb2a2acc4ef0ddd 0x81435442c5858a 0x33fc30285bb030e 0x11d4320863d08ee)) (q (w 0xb1a0c3c3670ca6 0x2a0c2284205895e 0x10f461442c798b2 0x1146313854a8597) (w 0x142c44f814f12d1 0xdb44b4447596d2 0x17aa2ddc43d03de 0x10f450485bb08ea))))) (q (q (q (q (w 0x16ee21e8a0888eb 0x1394006814f1061 0x10bc174847a8ddf 0x3260a980c9024a) (w 0x4ec1dc850b0931 0x18cc092831b08fa 0x2ef400a41258192 0x25ea09dc36908fa)) (q (w 0xe544af897d019a 0x25ec2698de4819b 0xa4c0ed828b12be 0x1a4406683a10b4e) (w 0x55411182b714ce 0x712066c323088e 0x183c10f82690f9a 0x17ac20c8d030802))) (q (q (w 0x13402980cd0932 0x4941b4813b08e6 0x19343288cdd08ae 0x10f406486330c72) (w 0x16ec23a85891222 0x16dc1f1404d8dde 0x1362a1804d1876 0x115c18d811f0275)) (q (w 0x10f46c480f3001a 0xa7402640c98b76 0x13621e84590192 0x6423e811909b1) (w 0x6602684cb097e 0x1e1c17381650e29 0x1e7c4dc87970f76 0xbd43e787d50fae)))) (q (q (q (w 0x17d42af85a90da2 0x14ac04440c98cc2 0x170461f802b00da 0xce468583990736) (w 0x25f44bd80c912be 0x10f41be846112de 0x25a416583d9001a 0x14441b681530c6a)) (q (w 0x17ac20c87ab03de 0x133424d843d001a 0x6402684cb097e 0x130426887aa8033) (w 0x1366d685928057 0x1c5a036c0290215 0x70c339408989be 0x33631c82968193))) (q (q (w 0x562079c5130e8d 0x42e15d847f023a 0x496038811f0261 0x55a098c0cd0cb1) (w 0x10344dc89a918da 0x1e4c13d827d080e 0xca40b8816f1a76 0x4ee2fa85ab0abe)) (q (w 0x524081802f0b3d 0x150467a402f9126 0x176c4a386b102ab 0xb0401789290276) (w 0xb4c49f88f31282 0xdc1808949127a 0xc744ca8d74805f 0x1d5c098880103b6)))))))) (q (q (q (q (q (q (q (w 0x17d401b85ab0abe 0xc044a482d3127e 0xc742c8834682af 0x15d44348801033a) (w 0xa443b88dad07d2 0x55c423844f05aa 0x33d404a85411252 0x174c4a381490d62)) (q (w 0x25242fa82ed005e 0x224c00e80370602 0x24f44a282d3127e 0x195c3bd83a8805f) (w 0x197432d86b10c6a 0x251401788bf0b7e 0x19d434a86b3005f 0x4c431b82ae806f))) (q (q (w 0x25608186590cba 0xe3c49e4131939e 0x4c449481670956 0x251401b89cf122e) (w 0xab201bc02f1276 0x24f20a4c5ad0bb6 0x24fc25581491bfe 0x24ec523891705a6)) (q (w 0x20020abc945005e 0x2f3419184dd071a 0xb4c49f81770786 0x56649e8103122e) (w 0x1cc44238b3b1661 0x216c07084b305d6 0x19142cd86cf041e 0x4e409a819902b2)))) (q (q (q (w 0x19fc2df877b127a 0x55c49481030cb6 0x24fc52389170b5a 0xbc49d894505a6) (w 0xde4a280371456 0x1cb20abc2ed0901 0x31943958357004a 0xf8458183d317ce)) (q (w 0x27942df893d0abe 0x264c3cf81571292 0x14fc3bf877d13e2 0x104447989410356) (w 0x566169893f0b5a 0x3ec18a885b0265 0x211c0cc81a505b6 0x23cc4a0815902ae))) (q (q (w 0xbc49d82d3127e 0x55e4a288891292 0x245c090820b1279 0x24fc444894902ae) (w 0x2514017893b05a6 0x28dc10d4121888e 0x6c42d482ed10d2 0x5e404e893d1292)) (q (w 0xb6c07d81db03ce 0x11c4238801013e 0x23cc090849b095a 0xb4c49f802f1276) (w 0x11e01b8947128a 0x363c09c81010f19 0x20604081b71556 0xfc421f83a70f99))))) (q (q (q (q (w 0x79c13b8c890c1a 0x2f346d681ff015e 0x87c04082810256 0x40c33f877b026a) (w 0x50c34380048103 0x71c0c0885b03ca 0x4e409a82250102 0x4c433f81450ef6)) (q (w 0x224c1be84db0206 0x2224494802f05a6 0x251401b8947008e 0xd8434386cc805f) (w 0x291c4e786370c72 0x11c494802f122e 0xbe4a28037128e 0x22fa01bc4ab0291))) (q (q (w 0xa3c0614047805e 0x27607d81388103 0x138a061c0fd1a15 0xfb400741018792) (w 0x17044fa839f0796 0x168421f86410672 0x742168a6d001a 0x354c61185ea8243)) (q (w 0x28cc19c87bd0996 0x13ac53683e300e2 0x123c08041318242 0xa5423b839b0caa) (w 0x406038811f06d2 0x10ac09b80c70429 0x9741e4805900b6 0x17040338765073e)))) (q (q (q (w 0x4c40808071003a 0x28cc2758a6d07c6 0x19e19c81210186 0x3a038c1e70039) (w 0x31e2007c441087e 0x26e43ae40c38c6a 0x1fc00e41019332 0x19f430a8b8c80ff)) (q (w 0x2d3423341218d02 0x17dc1ac89990f3e 0x17d4080413189da 0x280c2f6410189de) (w 0x55e20880e2828b 0xe020acc4190aa1 0xe920b3c3250816 0x1220b7c4fd0a0a))) (q (q (w 0x1a6435e86250e7a 0x2f54036404998da 0x17605d805c82f3 0xa6205dc0d900d9) (w 0x193406540d995ce 0x126c4fc40cb8b7a 0x6ac58541c5915a 0x440ac41e7895a)) (q (w 0x10a2008c5130d5a 0x20744ad400b8016 0x5542364159923e 0x18f41b0883083df) (w 0x5540f784cd0d1e 0x554358846c82ab 0x1b34322836083df 0x1ac40f784cd1062)))))) (q (q (q (q (q (w 0x1e6c1a0415582aa 0x214c2be85b083df 0xbe01781ee8417 0x86e4058a350ead) (w 0x1ffc1f485930ead 0x69c10d857d0d4a 0x1ffa111c029033a 0xc7a10dc21b0afa)) (q (w 0x50c439854307d2 0x896266857d06c2 0x6e423189bf0265 0x33d41f486390b26) (w 0x896112846d0d4a 0x1a7214ac6ad1109 0x1b9a14cc95f0afa 0x2d5c301828907e6))) (q (q (w 0x23d428087b30e32 0x18842ef85dd014a 0x1eec2e5862314fe 0x105437d89991372) (w 0x86c39787310e6a 0x22c13c8575061e 0xa4112811105d6 0x18540a840a5801a)) (q (w 0xe94362832d0cde 0x1b2c27d843b0e56 0x15e43a98ab30c62 0x2664088808b06a6) (w 0xa544be41518f3e 0x5441fe857d0206 0x2a7c3dd8a7f182a 0x1cd44cc89b91326)))) (q (q (q (w 0xc3c39787310e66 0x1320a8c02905d6 0x9fc0a8404d8522 0x13411287570436) (w 0x88c14c85af014a 0xa416082d504a6 0x7bc006844f005e 0x55416d820b02aa)) (q (w 0x6dc034402f803a 0x1a63b9845c809b 0x72052c87d1121 0x16002815183ca) (w 0x55608f8a111245 0x7963468c1f0d1d 0x7be62089bb170d 0x1e7c4dc89751351))) (q (q (w 0x2eac410420b8bea 0x88e331870a8437 0xff20b8c5ab02e1 0x1624169897b0956) (w 0xb4c34483fc844b 0xa44a442998b12 0xd9c0dd429d9272 0xe9c1d884e08377)) (q (w 0x89e1138cbc855b 0x1a6215bc0471049 0x10543bb42bb9342 0x85e10b801c8597) (w 0x720f0c1e10039 0x16fc00e406f80de 0x80e101801c85ab 0xba61e883cb0735))))) (q (q (q (q (w 0x1c6217ac6430475 0x267c3618c49059e 0xa3c14b431581d2 0x12b4421431b81e2) (w 0x19346ff4341922a 0xdb664982aa86d3 0xe56194841314c1 0xe6608c811f1215)) (q (w 0xea624587970939 0x2172100c2010039 0xe4c312877d03ae 0x11ea0ebcab70a7e) (w 0x47c09a805100f2 0x1e6023865100a3 0x375200fc01f00c9 0xb3c38643b981d6))) (q (q (w 0xf2e31f823a8793 0x24d21f4cdff0039 0xb41f143ed8eea 0xff2016c1f30272) (w 0xc0c1b243f39082 0xda61b4801c86cb 0x100616981190aed 0xf8a205c5c30039)) (q (w 0x45e08b811b077e 0x52109c2130039 0xf8a00ac4d7098a 0x55c4be42b18562) (w 0x10362d6896882af 0x10a60d581a5106d 0x2bca215c17b104d 0x34bc21c442d8866)))) (q (q (q (w 0x24ec2168034885f 0x209a216c92b0616 0x155400e4439835a 0xdbe292836e8877) (w 0x1b221cc4390fd5 0x16a436542bf857e 0x1d60de8074887f 0x187a1c3c651070d)) (q (w 0x194417b44578c9e 0x61e291818685ef 0x1b222cc5ab0dfd 0x340c74027804e) (w 0x118e16988a8831f 0x4a0cac1fb0329 0x16bc18b401389da 0x2ae16980aa862f))) (q (q (w 0x28d21a3c1a1068d 0x14840a6445b88b6 0x8de2d78236829b 0xed2041c6370105) (w 0x6cc20f43b5893e 0x8d611a89428367 0x159c0ac80010039 0x1d4c3b3899306fa)) (q (w 0x72000c5ab0866 0xa0400e41598506 0x21e043801c8503 0x7203bc0770039) (w 0x7fc00e406b80d6 0x836106801c83ff 0x72104c2090039 0x21c1cf401d842a))))))) (q (q (w 0x2f845388d74842b 0x1dc06942838abe 0x2aa049c09302b2 0x262055c2fb0c0e) (w 0x62417c818d05ae 0x3b40a54099820a 0x41608281eb0ec2 0x6364b782d312c9)) (q (w 0x3063f387a70181 0xe9c45584911245 0x15408541eb8762 0x65c0c9863b0c7a) (w 0x19442938127054a 0x85c1b1023a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3800484190580992712726),(1,1878069770868924489),(2,12617719941),(3,7261949488229923806966666618282000),(5,86871620378757),(6,163),(7,117112150016204),(8,9408979012007419896009),(9,31435650370187261385113608),(10,1139532216055480455),(11,1148557009174143191),(12,123709488275657),(13,15638257865),(14,127555161342088),(15,1188961847571718150),(17,8560329695528098078856),(19,572012684523528277),(20,16979255381),(21,76472860120872193237770402),(22,743181909715222674),(23,1139536065151549513),(24,8560284658432313163912),(26,16912687228),(27,4612149944720854523977),(28,1108007568553533587),(32,1159776240518584103548725354594636124318310416),(34,257522661590296898781246423072),(35,14362550358),(36,34897343597547565584627032955580259486736526458924),(38,554657590384801166672232849543),(39,74357498236005668173193351),(40,9076766461549345931399),(42,126457260597391),(46,62569216823395208158838919),(51,125908377215129),(52,990909029164548244),(53,9731907719),(54,8322211925),(55,10268778631),(56,1876133),(57,70125999554378543873982599),(58,707149264204210309),(59,9731907717),(60,9408686238444389720150),(61,9445881507353758081184),(62,716156463324733575),(63,13490004101),(64,7859029134062751219859),(65,103372566488501108851007558),(66,13490069641),(67,13490135177),(68,9371986446866886279369),(69,67),(70,37782658519625305644335121),(73,936843840987472005),(74,1153058408100331673),(76,77076068386339328281993349),(77,981897979001675909),(78,87971467567240),(79,139099228053657),(82,4686022490508392906822),(83,2535568626940742411793932958859284),(85,9408879932265995821215),(93,572010484829167644),(94,549710363109187388973622886534),(95,841831266642862133021270769670),(96,15790984941429569863750),(97,1148548762098712766),(100,123705326968965),(101,9335174023513431007433),(102,16577233044),(106,224857241894961),(107,15237582619218283118654),(108,102765631444746094441570372),(109,1153060608130375893),(110,77380661434359819607441570),(111,33249297399070480161701920),(112,126038375674401963039825980),(113,38387453493361538668937248),(114,118208171581587),(118,9408965512752537133215),(119,12986944724889437282336),(120,10268876947),(121,9445881507353758130336),(122,10537312390),(123,14295408774),(124,4612140932572992127049),(125,10537345173),(127,10268876933),(128,15237582618668124790806),(129,14295441557),(130,631423776611140965818554359941),(131,14295474325),(132,14295408773),(133,631418941203172557460956487833),(138,1531277205459083284),(139,720663361822580884),(144,7708202052238532343022621148364860),(146,7933005263191407755399),(148,4685936921015491215398),(150,1148541614467260563),(152,15237479035876695269455),(157,2576133446752582489957832929591358),(158,5192928279894472839715865408880791),(161,14765695109),(162,314467903397433405773155926047),(163,783716505988866201),(164,4612149944720518979657),(165,9408623198495906717853),(166,631423777459938906581929025693),(167,9187478468785342161058),(168,1351813),(169,9076811512392852299977),(170,9150584977884982599752),(171,628948497416509883719489142816),(172,11879686289),(173,4219246330294658315468693994274948),(174,1603350193733673028),(175,70126110207823037634510980),(176,38388006913694296952791069),(177,77076658808251026444042385),(178,111234309981779505667915821),(179,99135754568062822179741766),(180,77682819007702244307476644),(183,123315119551120690450546719),(184,13134568225872584286281),(187,8412674679794329395332),(188,572004987136368669),(189,85772108308513),(190,105016045453470),(191,1855543526596091921),(195,1148544913002586313),(198,876646),(199,1040453574142926980),(200,87971198992405),(202,3837386691975114801159),(205,59152755433121046056936128967443071012),(207,4706088549381926692653258597531780),(209,1585320401456848913),(212,1116971878934913053),(217,631415917375819353015431889041),(218,886464203882927368394676707396),(221,9408879932815282159817),(226,2843689419944682687095633147452236643613311008),(228,12987070831177568526409),(229,1585320401322975249),(230,8560320682279919001733),(231,70126147164364328548991125),(232,4685801187111571103467229456957588),(233,3579060206902842753046),(234,9335083949871146320005),(235,20771276762516662503198412539448115232),(236,74356870569256874620395593),(238,1148554259388268703),(239,9335083949870810767524),(240,1417381),(241,572025879065829446),(242,9445872513899270996140),(243,3579051196404717559828),(244,15369281669),(245,9150584977888606601288),(246,1139536614974324909),(247,4686036000206823587871),(248,7231862353554092130437),(249,87971199090823),(250,572013784303648806),(254,1324114368627269638),(255,11745419399),(256,15503581351),(257,15503515783),(258,563003284903133216),(259,126455515504774),(260,15637733541),(261,15237582619218283053094),(262,15637717129),(263,6567707491711840985180),(264,4685936918815528189983),(265,127554490237064),(266,1044945627757707417),(267,127555161325704),(268,16712122569),(269,1121531562514645064),(270,12617719955),(272,70617752567242752958995143066976354370),(273,1711436583985127484),(274,1135034113918247005),(275,314470019017617731374547206164),(276,14021056788617746817097),(277,1139547059999383758),(278,102266259734690),(279,68914417101837637952241694),(280,9113736533434378551460),(282,269902968419197943425664499761),(283,37782658546666145734770756),(284,107605171312670936087953412),(285,12617924756),(286,70126184003803232857030790),(287,9445881522746920943823),(289,309517654471344368206515503124),(291,11946795156),(292,8560302672830822645896),(295,138554371514557),(296,959354692097482888),(298,1657381842846081063),(299,3837386685927465140231),(300,208915598884909),(301,486445940870971409),(302,1135030266232430748),(303,15638241481),(306,968387732828315801),(307,1950092727538679825),(310,8560329696077853892743),(312,9445881522747390328980),(314,131402243891334),(320,11879702673),(321,257522661737848336671320621092),(325,139649050722388),(326,1532083),(327,1466515),(328,12684927125),(329,12617924772),(330,9408979013657022865556),(331,11946721428),(332,1040448072624906333),(333,12617810068),(334,1144053407936053374),(338,5172633493308243056721180897829014),(339,1148538315798208669),(342,1008927826794635420),(343,8597142120531425009812),(344,8523364146484884848772),(345,33249297399069380650074144),(347,1753174),(348,1819512527667970077),(349,38387896273773801046147134),(350,31133418946815949248544841),(351,69824827531295),(354,1842040974185308206),(355,20771378191899166632398626289141383188),(356,7221384601927126756510013545693188),(357,1657384043480162321),(359,1711436584051908637),(360,7637744768020833730696),(361,2040039),(362,16712016101),(364,16980091053),(365,16980091037),(366,96768164659336),(371,210015244632123),(372,1067465825119158408),(375,572024229395660831),(376,1878070867628875802),(378,15235252372),(379,1148544363515273416),(380,1148522919883980959),(383,1148554259388358860),(384,17114800353),(385,110511657263237),(386,4612122919274396745760),(387,1040449725516685447),(389,1139533865390080096),(390,140204578144404),(392,1108007568822427783),(393,1108007568553459795),(394,567611759361722721013837386300623142567940),(395,15385147562958229413948),(396,1031444175731146949),(397,11007107219),(398,1657385142790463505),(399,950348591616016516),(400,118208037331089),(411,923348437818286213),(413,905311496703254663),(416,7822320292946741272648),(418,716156463525970052),(419,1441221703773708305),(420,1026932878649892996),(421,609136323133350497794323972231),(426,1112516666678870180),(430,12027664488512367419398),(431,436899747228958751),(432,120960574963865),(434,905311496703254679),(436,16711983319),(437,563005485268672541),(438,1616826354442223638),(439,118211392823431),(441,138552828133500),(442,4665484109443757495728421985124487),(443,8265100695865148883040),(444,109961162588188),(445,1035945575865442438),(447,17181909193),(449,70126220915305778919956615),(450,954848891298807869),(451,1153061707776221399),(453,1108005919286091926),(454,4612149944719243771921),(455,4686036000207159337033),(456,138003139313814),(457,37782916796576829731733536),(458,250093207781356225952315768849),(459,2089328377352247371384348601483286),(460,1117010915356762244),(462,70126147069782688925884552),(465,1153060609606779037),(466,15053020595190753755202),(468,127246378958641328187678788),(469,103915527094429),(470,572017632392921147),(471,932334193106534532),(473,32946955232168386186657838),(474,4612172460519565484064),(475,10268778629),(476,15089819494548569759750),(478,623991905946996016830192525476),(479,87971199090821),(480,16979828883),(481,117112082825369),(482,1612345848116297775),(483,38388006882155357545037856),(484,63140865375837782377549601813473738781),(485,16845865108),(486,4686036004055584063548),(487,126456656355462),(489,126034354072506568654004260),(490,9335178524913900683425),(491,77380661420849020725223623),(493,15348177515266009800772),(494,37782953658532082238308398),(495,118211795779737),(496,3726679198787932069917),(497,9798992004),(498,1031448570488528965),(499,1144050655397863509),(500,16712122597),(501,9224385467181551575197),(502,1144050659156983966),(503,60754426100887967289737362),(505,7821991497737679044681),(506,1108003719927685270),(507,140754468348077),(508,140202431144086),(509,131406069620886),(510,14227914836),(512,1121514518138265747),(517,16712016073),(518,136354877743177),(524,123709689569481),(531,1013427027905683604),(532,86871888371745),(533,123155772538913),(534,554661822953308353636923056148),(535,123155906691105),(539,968391030490693766),(540,123155504037921),(541,16711868617),(543,1612345298226176079),(545,7933005263191407739012),(548,126455716831366),(550,118210990178457),(551,139100905914530),(552,563003286044172317),(554,125359158239381),(555,9445881522747994726607),(556,32644797613789417134792777),(557,12544902946952722751570),(561,77078319285472674971369662),(566,139104865665236),(567,4686036000207293612063),(571,122060220711062),(572,125906027970693),(578,15101132872),(579,138555177050236),(581,3449173),(582,2064508),(585,954848891298914397),(586,628947897159989211547749826710),(587,139647976980564),(596,572013783833829449),(603,881479806750249125659288428580),(606,12819210398),(609,15235252388),(611,121510330744989),(612,1139532215585317016),(615,1008928926104912016),(618,120410818715796),(621,16980287645),(622,87421443276945),(623,9372022475663905243337),(629,959382182840967301),(634,106389051208812818512216095),(643,2555846082366163931527589801771038),(644,2555846082063747991168796903096350),(646,1153061706769506511),(647,4612140935321905438793),(651,12618523262569396379670),(652,8301967165713808564359),(655,126035977494078044295143509),(660,15235055764),(662,1071984270166769830),(663,4685936921015491280927),(664,125358621393043),(665,8412620619003460763796),(667,12987079838376689000521),(672,1153060609405518012),(673,14765695123),(674,126037453139026699012972612),(675,9408979014756534509774),(676,139104261480615),(677,563017030140936221),(679,108314513014918),(681,138554371571901),(683,140754200477925),(684,124826276816636177120157734),(685,1139534415213011097),(688,1616862092127354942),(690,15436906723),(697,1117009815845118086),(701,68010010381126071458455705),(702,139104932864213),(703,77380587552798586611278025),(709,1013427025019642009),(713,84122639843412),(714,21104030009140724628202379155176013868),(715,1076488417469587590),(716,1121532111934701664),(718,631425288912419899384035377314),(720,7785431311701242953865),(721,1144037465621373086),(728,1139528367697264668),(730,15638257893),(731,118211795820677),(732,8560302679977648242821),(739,495453140125728785),(742,7674566190327676338225),(744,37480722248663321169739820),(745,4686036001307274756156),(746,1720444885033345063),(747,463021614547717266309927780396),(754,1657384043480358929),(755,8560226109437798195345),(756,13208440770560141221961),(757,14631420108),(759,38387195225416114324635665),(760,138554371571884),(764,120960709206169),(765,38386973864497126689980448),(768,108202919607636519910301769),(769,13503584176538181550126),(776,131407076245678),(777,7261734061884462672133291944763462),(788,4612172460519565484112),(790,77380661294707545067479190),(791,990909030104334489),(792,13208364209366677250121),(805,3579078225696647258134),(810,139103053717710),(820,16577429652),(822,1121523864859607193),(823,12101528030949210136644),(824,118208238657683),(825,87971199066245),(827,1657385142991986705),(828,10268844169),(829,1711436585125773371),(833,16577429668),(837,138551150108828),(841,9335169523762027266236),(843,136354743525449),(845,210015244501051),(851,1148557008301646014),(855,9445881522747390451870),(860,1751936540138848260),(861,62569327548887949571621000),(863,1787965337157812228),(864,1026930674592751688),(865,1823994134176776196),(866,1842008532686258180),(867,12617752723),(868,7416311779893550694533),(870,117110606282905),(871,801724854700769341),(872,1711437685778587740),(873,31133234447846165530722324),(875,59489890207581651483820808127769878544),(876,1040457421494190213),(877,3318025),(878,3350793),(879,9998612718994336612418),(880,1013396238090027144),(881,3350799),(882,3547409),(884,126112335646474244),(885,70126110207819734737518663),(886,140204443664480),(888,8265109703064537825376),(889,1540298698364862486),(890,3416349),(891,527407191603052186705362124817),(892,3547421),(896,117111747141780),(897,3547423),(898,3350817),(899,8597142120531425198228),(902,33551491928950896100589612),(903,3252519),(904,139104932864215),(905,14499618272979467206722),(907,1071983720276877513),(908,1819512527466643500),(909,1842030525603495980),(910,3579060207451055112223),(912,14295728275),(913,257522661221316976362240917526),(914,1860055372158091323),(915,119688268305299409180672066),(916,126035018123768025208995866),(917,1603336998251765833),(918,32039670540121858879045636),(924,3547457),(925,1121518367436087446),(927,1040457422434017446),(928,210015244730478),(929,123709756711065),(932,3481929),(933,38387896242240905932324934),(934,9371914347487110922366),(935,9298019304594774147228),(936,12544240881519320178708),(937,12618036865013211799574),(938,31133234447846166000902212),(941,56826647007791321735487001621160362056),(944,16845668500),(945,1010265461440143036156815343645),(948,13208364209916567396390),(950,1787976885251268612),(953,14161313940),(956,13134550210374361784388),(962,3514721),(967,2150190459327906030924700880265220),(970,126034501659974905484714052),(971,3449189),(972,3481957),(974,3579082729299630088214),(975,3383655),(977,3449191),(978,3481959),(982,13577299091390624178253),(984,126034354072502719557697556),(989,3481969),(994,16912449632),(996,38387896215219308503482400),(997,122060220711091),(1000,15385147558010427047996),(1007,1031448572636463213),(1014,15385147562959034818633),(1017,76472860084835697019748486),(1018,9372080965826292457557),(1020,17114800360),(1028,1108007568553976006),(1034,1585320400853245984),(1039,136354073264332),(1053,1585320400987488287),(1055,8560329696078257004680),(1056,572013784035156041),(1064,14093884496543895789647),(1072,31133418946813199529541654),(1080,1531292598890307652),(1092,17114833145),(1094,9408960992110882447510),(1096,1612358492500041798),(1098,1657393389127671825),(1100,1878069770868924493),(1120,1108003720128938134),(1124,13577375652582880043056),(1150,9371972920119111884869),(1153,8449622213886123122823),(1161,109961766567999),(1217,12618036870511105556559),(1221,1540282755446382614),(1225,3416421),(1228,3383639),(1231,3416445),(1235,1071984270166614182),(1236,1720444884832018494),(1239,1540282755446104086),(1244,3383679),(1245,3137917),(1247,7822108621017824526366),(1248,1540278907021344799),(1252,1013397337601654920),(1253,13208364209916567396422),(1259,37782658519625305644466208),(1260,120960709206212),(1262,15385147564608570490916),(1263,3137889),(1265,140204444549345),(1266,140204713124072),(1268,64987179143083960426365063),(1272,3416405),(1276,1873550777474744352),(1279,29319919527919614859722784),(1283,77078245489497428155097151),(1285,1720444885033402430),(1289,210015244730462),(1290,210015244755038),(1293,84122639433756),(1296,5866771764703841648776),(1301,136905774579798),(1302,76171071275208273185276037),(1303,900804048113533000),(1306,136349710721108),(1310,262470492037476332793191841836),(1311,17181909207),(1316,7933005284632488460420),(1317,120960709206164),(1321,1720444883556876350),(1323,1044947826982305928),(1328,29319845709414273399390228),(1329,3514709),(1330,1134990675491397717),(1344,15237582613719651172374),(1347,9408965504507206557855),(1348,959379434061930644),(1355,86871619936289),(1359,3449161),(1360,257520848090832965900827885576),(1361,257520848017045989606123896840),(1365,87421443252359),(1371,37783433305410893599178784),(1381,3514711),(1388,1657385142991790097),(1390,193520556818449),(1391,12544240884268099321929),(1397,1026930671908069381),(1399,257520848017045989605989679112),(1400,12101532540045925859396),(1402,37783433354950489835978772),(1403,15200680126069894455316),(1406,3023201),(1407,32644834489262066062721056),(1409,30528956027997586176131104),(1414,959350843336884357),(1422,62870636653085369849487502),(1423,29319919505397767626555414),(1433,716156463458951304),(1437,1441185969645813777),(1442,716156463458975889),(1450,12544348966810663755796),(1451,2150128559605231334346751075393563),(1452,38387453524886736060530736),(1456,631419243840446821342454792354),(1458,37783433323421443348201508),(1460,1040455223679312073),(1466,272378244514514778272773226518),(1473,91819959591047),(1476,8264857501485405077600),(1484,905311496569036933),(1491,12101532540045925842952),(1493,136905708314825),(1495,1720444883556900895),(1499,12101532526851450347528),(1503,1148541614467629206),(1504,108202919607636519171989542),(1505,4686035995259021262879),(1506,1711436586065502237),(1509,1148541614467727510),(1510,117658348609669),(1515,9482639885309171630216),(1520,13208332683068834390054),(1524,6051198665896525602885),(1526,38388006850629059836379167),(1528,1135033560404377661),(1529,1135017067729715261),(1532,633902378211913112409670434975),(1536,16712007895),(1539,9445881522749001416894),(1540,1720444883154198590),(1541,15053020599039849799746),(1542,1139540462862303411),(1547,38388006895683750760792096),(1548,4685909893919564873760),(1561,886440029462153668466744033381),(1563,122060220457095),(1568,1711437685778587708),(1571,208915598639163),(1573,9408965508355497582782),(1577,6896281739058667973788143892611076),(1579,886471457437845056170932953120),(1583,108312969494662),(1586,1612345298024783945),(1587,13135149224309576998980),(1588,118207567093831),(1590,1720444884026376251),(1591,76170591758968490734878868),(1593,12064648055249806393410),(1594,1044945627757215825),(1599,74357719596934553157623974),(1603,8560329699926614810760),(1604,8412674679794329354372),(1606,68916815457832183499653268),(1608,633902378211985201893505482950),(1615,13577366645385034596400),(1626,70126110207819738898301060),(1627,8560293666731079549064),(1628,1044949476249747589),(1631,77380661420849021262217422),(1635,1589840495839526974),(1638,107599010100150317097787465),(1639,1067478469435760772),(1643,108312164221061),(1644,140202431144134),(1646,120960574963845),(1647,31133418915280302805082134),(1655,38388006945228844958449744),(1662,3579082729299630088221),(1666,8449545644995674964101),(1673,117112082899092),(1675,1148544913002610895),(1679,1013396238090027156),(1680,314470019275885660304069607472),(1683,9408911461862038323398),(1684,13577299091390355546160),(1688,15385147560759206117436),(1691,981889732597473426),(1693,33249445004552116728627268),(1699,13577366645383625285680),(1702,9113736533434445668516),(1704,1013394038731186312),(1711,5866753748655930482824),(1718,208915598770235),(1728,8191322753158112985223),(1730,119687567288493311217205314),(1733,1013398437112299536),(1735,87971199082632),(1736,1720444885033345086),(1737,4686036001307274756144),(1738,136904567349449),(1740,140754200338633),(1747,8301832065972398465177),(1754,1711436585126027349),(1757,999917328065093785),(1766,15385039471619370270793),(1774,1540278906820042759),(1780,53199193144132843315757192),(1790,1117016417277452433),(1800,1116980129031184516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2712257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1a093c40909e9 0x2a20c9c4b90652 0x12c06740438086 0x16d42c0404b81a6) (w 0x342c540cf8ac6 0xec603783e285af 0xf8a20fc679026d 0x137c1f8804f1972)) (q (w 0x194c38b85b30ac6 0x46c1a2404f86ce 0x11ce5f4838c868b 0xb0436786450e0d) (w 0x6745ab816a88eb 0x24640b8894a88f7 0x1fe20b8c40b05aa 0x1edc165447d85aa))) (q (q (w 0x40c26e80e11006 0x102c3fc447f8bb6 0x40c637448192a6 0x2224169843d05ee) (w 0x4cc33c81c68923 0x6040818499826a 0x12ec13e85d6893b 0x10fc1e282df094e)) (q (w 0x8ec123820f061e 0x38432287310f42 0xbac5e6810302ee 0xb342af819d0302) (w 0x1bb4248893b093a 0x22244a685a71296 0x254c16987f905aa 0x1204424894f11ee)))) (q (q (q (w 0x12061db8b0c848f 0x15623b8055032d 0x26e45298c6901ad 0x12461a183de81af) (w 0xa5a24ec0ff08f1 0x1c433644a780e2 0xdb61b687688977 0xd3427285611121)) (q (w 0x12fe32688c10e76 0x129a262c6b30cb9 0x3222253c531051e 0x3845e687670a2e) (w 0x1bb432d847508fe 0x159c22384610c92 0x2464169894d0b56 0x1bcc3a04475821a))) (q (q (w 0x1e9c3d28acb0fca 0xd4c4ab85e90bea 0x46c123886a88ff 0x11fc23a837701fa) (w 0xb4c4a6855f1232 0x11041f140fd821a 0x120409a8c8900de 0x12ea07ec94b01fa)) (q (w 0x40c07e824785aa 0xdde118865a81fb 0x2122220c2d500e2 0x10b607380fb085a) (w 0x120c25a83db0a0d 0x176c07c800308b2 0x4194811103c6 0x23dc220894b0b56))))) (q (q (q (q (w 0xb4c4a68353129e 0x24ac219806d1232 0x112410940fd81fa 0xca41c641e3842e) (w 0x8f401d81e28893 0x21c16984610012 0x32d201dc0fd0816 0x8f620580870cda)) (q (w 0x11f419c830b0d65 0x78c02d839f047a 0x197404382d30426 0x3f401d80710816) (w 0x10b42cc423d88c2 0xdec02c81350432 0x21c1698cb502be 0x2f0c43540598816))) (q (q (w 0x126c3438b8912aa 0x1b341b081350582 0x18e432489570206 0x8f402c865b0c6e) (w 0xec205865d010e 0x254c01dc46101fa 0x83418d83e280b3 0x1a0207ec06f076e)) (q (w 0x164413415f8ad6 0x12f415a81e4841b 0x34141f1423d85fa 0xad62228d810b42) (w 0xce626884c10bd5 0x194422b80dd81ba 0x8f21bdc513001a 0x1434139866b056a)))) (q (q (q (w 0x5c19c83ff047e 0xac5df81890a26 0x1ec353800d0022 0x1bc1db83e28023) (w 0x91412582168057 0x16602c893a80f7 0x51a06ac0d50749 0x56416e423f83c2)) (q (w 0x3cc0dc823c848b 0x151c35380170c16 0x17aa079c6ad0cd6 0x12c06880970162) (w 0x108c20e85ea8097 0x3192025c04b0163 0x31941ee423d8c56 0x52e11f814a8497))) (q (q (w 0x110a11fc063176d 0xb72139cb991b1e 0x1ab400842b583ee 0xce619787788023) (w 0x1604191864301b1 0x27206cc5d90b0e 0xf76043809d837e 0xd960dc83651391)) (q (w 0x16e109805b03c5 0xdea1ffc059104d 0xac09b437b8d5a 0x85419e82b0883b) (w 0x1cfc10183670036 0xac60f486d8842b 0x33640c38a570bd5 0x61e1b3801b010e)))))) (q (q (q (q (q (w 0x16e42228383063d 0x2da41b381bb177e 0x1a1414d41bb8036 0xf442a9829a863f) (w 0x1c42c08583039e 0xa4a1c1c5630b6a 0x193c64843d1851a 0x144c35680dc8847)) (q (w 0x68e27881a281bb 0xbec059828104ed 0x63a059c6070402 0x11c419b42778192) (w 0x10b6332870c866f 0x27c443883e51b69 0x130c0e743e5933e 0x5c1fd80dc8887))) (q (q (w 0x14842f540178ca2 0x10da06ec1630c5a 0x17e4081868700a2 0xbe40ac8b1c82c7) (w 0x1a8c34f80b507e2 0xf8a05ac00d197e 0x85a035c06b00ee 0x1de03f825f03d2)) (q (w 0x1fe21e81031a25 0x2fe05f803f07c5 0x4da1f8c4f30bf5 0x86448f43fb823a) (w 0x10142ff80e2886f 0x2143f5440589e6 0x1f403a83e288af 0x202c3db85e480eb)))) (q (q (q (w 0x49436483e288b3 0x42e17d810a824b 0xf8a238c17f1005 0x21c13944759b1e) (w 0x12c04883e284e7 0x12e03581c105a2 0x12c06980970bd5 0x12e03581c11bfa)) (q (w 0x37a2035c1c3083d 0x17d415d40918502 0x34e5328822812f 0x16520e0c7f51271) (w 0xedc1cc42bb8bfa 0x4cc08c802a85a3 0xe2e1c585ea883f 0x1dc2c381cd0be1))) (q (q (w 0x34116407784be 0x8b600683aa839b 0x2fe21d5c00d089d 0x343f9444f801a) (w 0xebe00683ae88ff 0x51a240c00d16c1 0x3417c4147801a 0x120e00685a085f3)) (q (w 0x16720a7c00d029d 0x342bd44bb801a 0x6ce00681b2897b 0x52a260c00d1491) (w 0x34082414b801a 0x2660068098820b 0x5a0ddc00d0375 0xc42bf400d801a))))) (q (q (q (q (w 0x36ec4394017866a 0x5a018c4e509ee 0x148c0f5401784be 0x69427b814483d7) (w 0x21444ef8536828b 0x7ac1fc881e866b 0x72666381c883d7 0x1e0c27984e90441)) (q (w 0x29841138329064a 0x2d2110c4110a7e 0x10ac54b84390a4e 0x1934169866b0d56) (w 0xbb404b40b58332 0x25e2e485cf12ee 0x89e2d685af12b1 0xebe1d7811f07e9))) (q (q (w 0x47428a81b900a9 0x3234005888c80ab 0xb4c17b843d1912 0x189c56589828017) (w 0x13bc1ac80a50182 0xd6427f874a814b 0x9fc025880a8183 0x80c1f1404b84f2)) (q (w 0x9b46c7812a87f3 0x1342b9812e84db 0xac09744398cf2 0x19e40d48aa28057) (w 0x56417c41a980be 0x6dc056804d032e 0x12cc22889fe809b 0x6c4b440ad8356)))) (q (q (q (w 0x4cc1db8e1082b3 0x178c172870c832f 0x6841658ad91676 0x7a412480768343) (w 0x294a03bc25f067a 0x26e408085590552 0x7a602d839e8203 0x1e7c4dc85d51781)) (q (w 0x106c2f542498bea 0xb963da86228553 0xdfc16a802f1229 0xc1219ec6b10cba) (w 0x100c2e6430589ce 0x3521cfc61b0c3a 0x132e30d861d080e 0x321a268c5f31781))) (q (q (w 0x108415444d38832 0x245c03689148553 0xe946058d4689af 0x13c222815289b3) (w 0x134a027c6530112 0x2265b480870036 0x54e08e82650715 0x1c425380cd075d)) (q (w 0x124421e80670206 0xd42fc865504cb 0x28fc32681628717 0x11161f48922875f) (w 0x17cc2da8201134d 0x210417680e312d2 0xb72253c41109de 0x1524134858101fa))))))) (q (q (q (q (q (q (w 0x77460386a90d0a 0xeac16c807105f2 0xd34240896889a7 0x1c7458f886103ee) (w 0x134c439811109e2 0x6ac20884a712fa 0xeac16c828d050e 0x1206038809f10a6)) (q (w 0x12044a984cd06c1 0x1d840ef8445048e 0xa5c14d80cd0a52 0x19c08180710ee6) (w 0xd601a838b008e 0x77e01a83691061 0x210410d8d4d1041 0x15f44f283ff106a))) (q (q (w 0xb4c415807105aa 0x91e35585568437 0x20ca1c5c0351061 0x86c15b4445806a) (w 0x11141c5803503be 0xf8c2478310806b 0x1244066831b0bd6 0x1c408182650bf2)) (q (w 0x15c09a41df80fe 0x9041f1806f05ba 0xf0c14682df0686 0x1dcc14b82d70636) (w 0xd433a81030536 0x130c2c0405780e2 0x33c12785828437 0x1c401a86750b6a)))) (q (q (q (w 0x248c4208968849f 0xa6c0238059049e 0x1c40ef80570a52 0x996418810300ce) (w 0x3b418c84c70c5d 0x1dcc06682a7028e 0x337a153c1030ec2 0xc660888311834a)) (q (w 0x7dc34f879f09a1 0x14fc16e84e50efa 0x12cc0d480ad0482 0xa9c42982df0356) (w 0x10441a9831910e6 0x248c4be8969081a 0x16414686b7049e 0x1d8414d80cd0a52))) (q (q (w 0x77c02b8047052e 0x19d4081806700e2 0x11e4188265006a 0x154a02bc2ef10dd) (w 0x18d41aa8581067e 0x1c416a83e90d06 0xd602380350cea 0x11e1f183b703c5)) (q (w 0x11dc02cc0c7099d 0x16c10b811f0742 0x21c2268017008e 0x1c418d821504be) (w 0xeac1e881cc802f 0x85c10983f703fe 0x8041d5406780de 0x11c1db80050426))))) (q (q (q (q (w 0x19e18d806707c6 0x1df416e81f70415 0x6ac159853f04f2 0x17d41768411095a) (w 0x24d44be88531246 0x169c2da80fd12d2 0x123404f801700ce 0x1ad415b8071006a)) (q (w 0x295c02c40178a6a 0x84c02d8c370742 0x21c2268047042e 0x1c418d821504be) (w 0xb340d58ab680b3 0x25f442986610822 0x7fc0a384931246 0xc6c023806f0426))) (q (q (w 0xd433a838300e2 0x311c11a8d28818f 0x1f94274899f0f76 0x17d44d481c90fc2) (w 0x104467785e1066a 0x25a425582ed0cc2 0x24d44b7897d1246 0x19d41c180c70b4e)) (q (w 0x1640458035002e 0x10b200bc535056e 0x2adc15985e30cc6 0xb340d58393040a) (w 0x9e40ff814710a6 0x11c03782170426 0x75a063c9690116 0x42c1608873034a)))) (q (q (q (w 0x3ec0a3829b04a6 0x42e4b489230822 0x19943cf83c50495 0x2adc3be86250cc6) (w 0xb340d583930a7e 0x25a4206810b10a6 0x1c424683830956 0xd449a89230822)) (q (w 0x2bfc1d580d88217 0x85c109827903fe 0x1c418d804700de 0x36629f877f13e2) (w 0x148c28e852903a9 0xf3c1f186a901fe 0x17cc13c82dd03fe 0x1c418d861b0c46))) (q (q (w 0x7520d4c66b0ca2 0x1aa42ae85230a3a 0x9bc1e7858f07c6 0x185c16e81f703fe) (w 0x19ac328807104f2 0xc3c2f98a068393 0xeac0d481c90566 0x19ac328831b0582)) (q (w 0x1df43cf87890e72 0x25a429f87830f76 0x12b40d580d901fa 0x24d4038809f10a6) (w 0x17640d441c9806a 0xc8c0f68585039a 0xa6c14680e708a6 0x3f40e482930986)))))) (q (q (q (q (q (w 0x1dfc4f8840d01b2 0x6ac29f87830f76 0x1c404f8853095a 0x3662088035126a) (w 0x33c0e7831f00cd 0x42c06c85630b6a 0xd402c80171246 0xadc03885350116)) (q (w 0xdf40f540179062 0x6c407283ee80b3 0x2fa06cc11d01f6 0x2fe07380ff01e2) (w 0x305a085c1ff0425 0x13bc17680bb0356 0xfe205dc06d0956 0x1ec10d41a98562))) (q (q (w 0x1ee03882170482 0xa140db839d01b9 0x16c08d807b05f2 0x84c13181a9008e) (w 0xc6c12f8087042e 0x624351405b80e2 0x4d43b080cd0272 0x3f43b686d301ce)) (q (w 0xcac19284e51b0a 0x10343aa82bd018e 0x248c1c1841112d2 0x22c038831b00b6) (w 0x12ac219835f10e6 0x25bc05d897d00da 0x118423686b7126a 0x5c4188535006a)))) (q (q (q (w 0x13427280ac802f 0x7cc33983e2809b 0xa6a02dc0fb037a 0x5a434140c78886) (w 0x197432d863500e2 0xda449440dd8b7a 0x5a601a83fd1082 0x5a449c8649048d)) (q (w 0x123401a80dd122a 0x1acc6cc891481bb 0x14d401a869502d2 0xa14026884482d3) (w 0x84c43382630296 0xc644df821700f6 0xadc004806f06a6 0xb541b4831b008e))) (q (q (w 0xff4169853500e2 0x19245d5891501ba 0x24e401a80171046 0x37433a803502d2) (w 0xd40634009802e 0x1b41b482b6809b 0x1aca004c0170012 0x85a063cd9908fa)) (q (w 0x37613c827f08ae 0x5c33a8535018d 0xd422040098012 0x10ba004c009002e) (w 0x5e29a84290642 0x39c05f823d16a9 0x5a603682b6818f 0x11a0d4c2db0d65))))) (q (q (q (q (w 0x1c418d825f1206 0xeac037810a8393 0x1c418d804d008e 0x73e1b489528217) (w 0x75634183bd06a9 0xb5432d86350462 0x4ca0ebc071006a 0xc0c1a283e301e2)) (q (w 0x1a1402641df8676 0x1c406785b500ce 0x240e7404d809e 0xb5434a84c4819f) (w 0x33c004830b12a6 0x12741f140cf806a 0xd3423b87cb023e 0x1a6427286250b1a))) (q (q (w 0x20c20e7c5f514a6 0x73a065c1c90196 0x1aa0e7c79f1372 0x2b6440580c90732) (w 0x248c2d381cf0f6a 0x1c41b4810b0636 0x20c406589690bea 0x20c4176804d0e22)) (q (w 0x33c34a848d0e22 0x7246ca8830809b 0x16c40540cb819e 0x1ed45e28ad910a6) (w 0x17d420681cf0f9e 0x24d44b4892305da 0x1c401a83690636 0xda406588310cc2)))) (q (q (q (w 0x13c1c1405b809a 0xd4026867500b6 0xbc2026c0cf0d2a 0x16e161804f827e) (w 0x129421a81410e51 0x2322065c66709fa 0x1ac41de410b880e 0x197431a83550d06)) (q (w 0x245449a825f07d2 0xd920e7c071006a 0x7ae4188873010e 0x1c41f4863503a9) (w 0x5e442941d584be 0x248c41881eb07ba 0x12120f6c945039e 0x73c0b4867503aa))) (q (q (w 0x73e02680cf03da 0xfac160804b061d 0x1d8414d8853035e 0xbb45e28ad90ee6) (w 0x24418831b08b6 0x1a541f682bf00e2 0x1c143da872f0bea 0x1f3c3ac8229074a)) (q (w 0x12a427c840d0492 0x198421980c10116 0xe0c49a896f12d2 0x73c236837306fa) (w 0x33c0268945006a 0x12c16a83768097 0xd40e7837d00e2 0x20c40dd81c88097)))))))) (q (q (q (q (q (q (q (w 0x254c15b892312fa 0xb44099404d8012 0x30607d81bf013a 0x3413880ff0731) (w 0x1f7a006c5130d5a 0x31c34083230a52 0x1e7c4f8899f0fa2 0x31e25c872f0e62)) (q (w 0x88c56c808f0e19 0x1eec0b682cf188e 0x1cc439a86f5133e 0x202c3b98b3b01ce) (w 0xb3425c806b1796 0x312a047c0c110a6 0xa343e5859705fa 0x11e4023830d0d16))) (q (q (w 0xe6408f80ff000a 0x604175819d011e 0x4b428989350116 0x103424680c110a6) (w 0x20c4006838312d2 0x244a9894512fa 0x12c026837d00e2 0x146405e4047806a)) (q (w 0x6e425e8d3700d6 0x11c4398055023a 0x304006838305ee 0x134418837d025a) (w 0xd44be851300e2 0x240258953128a 0x98c6d38b82801b 0x85c03d821307c6)))) (q (q (q (w 0x248c12f808700ee 0x20c418d800912a6 0xa0416e404780e2 0x202c02ac679009b) (w 0xf943dd82290342 0x7dc39c89f1133e 0x1c8c3b787670ed6 0x22c08882eb1382)) (q (w 0xd4c206806d0866 0x11c1be838312d2 0xb0429481470052 0x3441880fb0536) (w 0x1de0388035126a 0x9a41a283b705b9 0xbec35482a504de 0x33403b88730a36))) (q (q (w 0x3ec0df81470ec2 0x20c44be895300e2 0x24023837d0706 0x12c49a800d0052) (w 0x7e418a4077806a 0x95c391876701d6 0x44417589c10da6 0x1b425c83530866)) (q (w 0x23e0d38b3a80f7 0x1d243ec8121000d 0x1d7c53189990f3e 0xd1205ec3530eb2) (w 0x4bc1918585145a 0x2f422d844b0a52 0x10cc038880b0cf2 0xe0c4b4840d00da))))) (q (q (q (q (w 0x6e401a802906fa 0xf941e440bd9062 0x17cc3b380c3133e 0xa841928b750ea6) (w 0x1d5417082e3053e 0x146c05e8415011e 0xb34063807b10e6 0xd4c03b88530972)) (q (w 0xdf41c1840d12d2 0x1c40458831008e 0x254c014806d0866 0x24d4006897d12de) (w 0x3602580350012 0xffc4f1829d03ad 0xb54004803506d2 0x2f12004c00d0096))) (q (q (w 0x27c44cf8b550c4e 0x1e7c4dc8048801b 0x11e1798c6c806b 0x32240a986390a65) (w 0xf7c03f811d19ae 0x126004843d0206 0x6c40a883b1025d 0x47404f80e501f6)) (q (w 0x1c602488308097 0x1de0848151052d 0x4cc1fa81750cd1 0xf8c0ba83be80f7) (w 0x1ec08f81190a9e 0x17e4081843d098e 0x182463f407b87be 0xeac32a85c50402)))) (q (q (q (w 0x123403380cd0a52 0x11bc62f854f0b6e 0x13dc08f81190732 0x1ec02488730932) (w 0x40c4af86950d6a 0x20c42fc849b07be 0x254c4a289350012 0x39407d8124817b)) (q (w 0x1c2411c40c7823a 0x214c0638872819f 0x31e0cc81ab034a 0xe4424a82ad0d1d) (w 0x8742a083990982 0x3732084c009000a 0x1f2429c877f0c4e 0x47407280748233))) (q (q (w 0x1d60d688731016 0x27c1e581e103c9 0x48600482db01f6 0x27c16083c70919) (w 0x202c0a8800504fe 0x21cc0de839909ee 0x21c06c8273026a 0x3ec1768923018e)) (q (w 0x69403a409f9062 0x1ad4090407581f6 0x20c434a84ab091a 0x6c401540d992a6) (w 0x13dc439811d01ca 0x27c03a80d90232 0xbb44af80bd01f6 0x27e004883112a6)))))) (q (q (q (q (q (w 0x6c0fb812912d1 0x21c4af806705ba 0xe6424c40d98012 0xa0406c829102a2) (w 0x71c24681090756 0x1ad44af818108de 0x24418844d0d2a 0x32d42fa815881b3)) (q (w 0x9fc20b84c116b2 0x4d440580f101fe 0x364439811d036e 0x1134043895305da) (w 0x19da072c0091062 0x25a440587b50bea 0x30cc1b381b70f3e 0x39427b803110e6))) (q (q (w 0x20c4226895312be 0x21ca072c0091246 0xc452b80d902a6 0x16a44b4865306ce) (w 0x248c04380e50b4e 0x20c4176895f088e 0x254c04f8853095a 0x33a018c009017a)) (q (w 0xf4c3ca86c30ad2 0x3ac07480611326 0x72c1ca8aef0efe 0xca40d584ad0826) (w 0x33e6af880a80c3 0x18407380d980be 0x10442d781e715de 0x46427b8873023a)))) (q (q (q (w 0x12b40d580310652 0x22c418809f10a6 0x254c05e895f05da 0x277c34d40318012) (w 0x3fc1f1409f8a7a 0xc60188944817b 0x3961f181510535 0x392074c72101ee)) (q (w 0x17743ca40e581ea 0x28fc15b40f5865e 0x42601886950d66 0x19341d782191041) (w 0x48c2d14119856e 0x27640a780f70692 0x2421e8a4b19ba 0x3a41b788128243))) (q (q (w 0x126c3438655028a 0x20ac25f84110242 0xebc51f82d30d2a 0x486176864d0432) (w 0x462091c0091051 0x48c01882b70242 0xc408482b7075e 0x193407d80508233)) (q (w 0xb6c07288290243 0x7a091c0090782 0x1b6c1c4845306ae 0x174438c832502ce) (w 0x2a7c3dd82e70c36 0x1e043c189f11372 0x9ec13e877f0efa 0x12b4159853f04fe))))) (q (q (q (q (w 0x1044091884b0356 0x256448d85f50b5a 0x19d4169895b125a 0x1f82091c0090876) (w 0x26a407381db0f62 0x303432f83cb0526 0x352092c5af0d22 0x1f8c69482e71812)) (q (w 0x13241d483d90f72 0x17642ee81250936 0x10442fa82ed1a76 0x20b441085af0652) (w 0x157c04582db1046 0xf0407281210246 0x42415b843b05b6 0xb4c41581190062))) (q (q (w 0xb6c1e080e50242 0x4b60188109056e 0x31ca0a3c11d1665 0x14bc3f0835d0196) (w 0x219427b8127175e 0xce433b87fd028e 0x35c3be87930f6a 0x16a42af803f023e)) (q (w 0x1320a7c1ab0bea 0xa1c1b681c703ee 0xa5c1d5810d023a 0x5440028139026a) (w 0xbb40a783e301fe 0x24542fa81230b52 0x4b442181190682 0x300407e843b0802)))) (q (q (q (w 0x10dc0188109056e 0x1934045843b1042 0x219a026c031056e 0x31940a38a3d00b6) (w 0x9fc13e87a30ffe 0x34840fc87e10fc6 0x16a42af81f514a6 0x12c425082ed0bea)) (q (w 0x35c0bf87fe829f 0x54e2fa811d028e 0x219c27b814f0289 0x10442d4884502a6) (w 0xc4c1d6414585da 0x20dc51e84e5023a 0x157c108840501c6 0x5a0a7c4110bea))) (q (q (w 0xeaa00bc19907f6 0x12b4092814f04a6 0x177c2ee85d90936 0x53e1768c190276) (w 0x8841ab827f003d 0x53c58182b315de 0x101460c83a50dba 0x514194813b0bba)) (q (w 0x16a4045867505da 0x3f400b84110bea 0x1e3a00bc64d1802 0x2c0c02280eb0bba) (w 0xf8425681e71a76 0x5ec41188110652 0x1342088097002e 0x1a542af85a90bea))))))) (q (q (q (q (q (q (w 0x42415b81190246 0x15a00bc12d0062 0x3f44038627028e 0x16bc03083e1095a) (w 0x2474426892f1802 0xb4c04580171056 0xadc08c81230876 0x5e09680310212)) (q (w 0x100416d812101c9 0x13c51e401f8876 0x294c29787e106a2 0x1f84023404d85da) (w 0x1340b7871b009e 0x35c23840478bea 0x252c2d7811d028e 0x11a026c0090bea))) (q (q (w 0x49416083ab04a6 0x17742ec849b094a 0x13e176813b0bbe 0x35c0da8759017d) (w 0x1bc43a287a100a2 0x253c002854507c6 0x252c194855f0b5e 0x1f844d440518012)) (q (w 0x94c02386670196 0x13c02882c10756 0x17742ef804d10d6 0x23dc4a582ed0276) (w 0x7c4248009129e 0x3004200892b01fa 0x253421d8919075e 0x5c413864d05a6)))) (q (q (q (w 0x5e0188109056e 0xd8200fc00912bd 0x197431b86690d0e 0x612018c2190816) (w 0x208a021c6e30086 0x5440bb40478176 0x2432d866d0c6e 0x13e3228c88809b)) (q (w 0x60c05481410dbd 0x202c26e8873030a 0x1eec21f87ad0cee 0x1f8c3f287030f46) (w 0x294c0fd81f90fd2 0x13bc2d485f50252 0x6ac4b782ed0116 0x179c19985ea80a3))) (q (q (w 0x38440e382a90046 0x25a400d806702a2 0x4e409a810d00a2 0x40c00f8923010e) (w 0x1a5435a80db1062 0x5c24684db10a6 0xc9c06a40518012 0x18941d986230ade)) (q (w 0x26e43dd8a131812 0x1dfc3be87831326 0xfc429e809f0bfa 0x14420885af02ae) (w 0x136c4b788530356 0x13bc34a848d003e 0x24d400b82ed0116 0x942028c01700da))))) (q (q (q (q (w 0x3a4405806f037a 0x214c3c282c115ba 0xbb42a587e7079a 0x20c400f85db142a) (w 0x14400b866109de 0x24d4013801e80a3 0xc2013c01700a2 0x20a448d80318206)) (q (w 0xc448e40518012 0x14202bc2d31056 0x2416989591082 0x2194086804280a3) (w 0x6ac26e81350ec6 0x247c42187fd01fa 0x136c0818031009a 0x38c0428c748087))) (q (q (w 0x208421587eb0816 0x1e8c448834d0086 0x1fa43f1877d0e06 0x29408085c703f2) (w 0x16a42fa81f514a6 0x22c00b84ef1082 0x2a02021c2ed09b6 0x14f409a877d021a)) (q (w 0x15c026841101fa 0x213408180310356 0x13bc17680431056 0x14426d82d3002e) (w 0xc60138017091a 0x197420580951041 0x210404a882a8087 0x5c02182d306fa)))) (q (q (q (w 0xc433a86b3004e 0x1bac44840318d2a 0x1f8c10987a302a2 0x7d4529808703ee) (w 0x24b427782ed008e 0xff442084d70816 0x5c230802702d2 0x72021c0090062)) (q (w 0x2ec48a40478502 0x5c1bf80bb07e6 0x19d43598031004e 0x5a013c6950086) (w 0x74200bc027041a 0x10f400c81030e86 0x107c04e40278012 0x4ca018c1bf01f6))) (q (q (w 0x19c420e4043822e 0x4d2026c1b9023a 0x3ec68f40518732 0x19e07b847e80af) (w 0x17e204ac0c11061 0x10a04bc10317ae 0xec2021c1b90206 0x1470886e10d8e)) (q (w 0x20c40ef8922813f 0x219c000886e814b 0x2960dc80a48153 0x4ea05dc1970271) (w 0xb341c28bf1109e 0xe441ea40bf8bb6 0xf8c260811f08ee 0xd206dc21d000a)))))) (q (q (q (q (q (w 0x14144c987bb02ca 0x94c39787310e6a 0x16a42af8b3b0bde 0x202c16083ab0bea) (w 0x2240e180db12d2 0x21cc4b7837d089a 0x244af8017009a 0x35c3da831c806b)) (q (w 0x18f41ea40898bea 0x2244b4818f060e 0x1ac037880b026e 0x874002839907c6) (w 0x2434b895f002e 0xe6407f83be8113 0xeca06bc671083a 0x16c3dd82cb0216))) (q (q (w 0x2cec39887350196 0x35c0e1880b04fe 0x22416083ab04a6 0x67401a84850d2e) (w 0x214c439893505da 0x22c246855b12be 0x2400b804d012a 0x202c13387da806b)) (q (w 0xb340ce81c31882 0x257c429887301ae 0x254026803505da 0xadc4188009002e) (w 0x36444dd8bc4806b 0x212c4ac892d05da 0x64202dc0090cc2 0x15bc40382430386)))) (q (q (q (w 0x1e5c25c8329011e 0x1f54497884d0e72 0x2fc62085d30fb6 0x16c17685db002e) (w 0xb4c01880fd012e 0x169c38884870cb2 0xc600b864d0cb6 0xbb46c983090ba5)) (q (w 0x20a404ac82b0113 0xb4c24384850062 0xadc01a87110876 0xc600480170116) (w 0x9643688d6d0575 0x1cc44dc899f1416 0xd62ed86610e5e 0x7ba02ac1db00a9))) (q (q (w 0x19e406840bf8582 0x201405181c30162 0x2fb41a3818504f2 0xb34281819d0222) (w 0x1d0c021884b10da 0x1c0c39c803105ae 0x15f42438d910fd2 0x257c1698959002e)) (q (w 0x24414800905da 0x202c2f789688147 0x1cc16081c30036 0x140c0ce86cd005a) (w 0x19143b9848300ce 0x248c213854310e6 0x28d43a1804306c2 0x20c442982ed005e))))) (q (q (q (q (w 0xc4230857d09b6 0x2400b84cd088e 0x1f1404480a2805b 0x19e00b8535005a) (w 0x10c5f881ef10dd 0xc4169882b05ae 0x1ce00b85350f8a 0x21cc429819d02c1)) (q (w 0xc4418804305ae 0x14d401687c50146 0x19c03940b1802e 0xb601680a30162) (w 0x1b43e2833d1269 0xc423080170a6a 0x80402a880a80cf 0xb04116889516ca))) (q (q (w 0xc04f89690f6e 0xf7449183e70276 0x22c01880170d2a 0x24d4418896f0cc2) (w 0x19c4af85db05da 0x248a02ac009005a 0x5e425c81eb071e 0x257c49a805510a6)) (q (w 0xb40338031002e 0xafc11740558012 0x27402b81f3076e 0x24b441480fb037e) (w 0x1ce0048031002e 0xd1410e80bf0151 0x12141db810d07c6 0xf7404e805703e6)))) (q (q (q (w 0xc400b80fb037e 0x1cc04a82d300ce 0x15401682d300ce 0x324555847480af) (w 0x201c4158d8b0cf2 0xd40bc808f10de 0x634497884d17e2 0xc400b82ed0112)) (q (w 0x16c16980670cea 0x19c02a82d300ae 0x1aba00bc02d0116 0x19ac17f864702c6) (w 0x20c421e807f0ca2 0x16242b282b712fa 0x1aea016c009002e 0x73405086550502))) (q (q (w 0xa3438081e106c2 0x1b3414d80530c8a 0xc604384db01d2 0xd8422f8333001d) (w 0x3e2238a350456 0xe9c20d80b702b5 0xeac16c8281001e 0x12640e38bcd0062)) (q (w 0xc6449180870272 0x111c51a846112a6 0xa5426d802d10e6 0x12344188a3512fa) (w 0xb600b8009088e 0xc60a8877309d5 0x384201ac071056d 0x28d404381350062))))))))) (q (q (q (q (q (q (q (q (w 0x140274031888e 0xdd2027c0090d9a 0x73405c81ff01da 0x46c037828d03c2) (w 0x3a436686690536 0x85c0198e1080ab 0x6dc33c84390122 0x10c13c827f1016)) (q (w 0x1172019c03109b6 0x17cc191849b0106 0x1e14318866f0a7e 0x1cdc4cc879f153e) (w 0xd4c208872f0e66 0x1e7c1d982e480af 0xb8c5f081d30c96 0x15c187829f0542))) (q (q (w 0xeac12982fb0066 0x171420880550582 0x6ac2d480311246 0x136c186895310a6) (w 0x20c451a804312fa 0x111c016803508c2 0x123400f808b0b12 0xbfa016c0170012)) (q (w 0x152413586a9066e 0xb6c0e3828105ba 0xe6400281510756 0x21c4be866b0ca2) (w 0x2bc4f44033802e 0x115434983ab03fe 0xf8c210839b05d2 0x3c407f81c70982)))) (q (q (q (w 0xcc02c813501f6 0x25f42268011010e 0x392008c0170012 0x25f416d83c100f2) (w 0x3d43964033802e 0x14fc07583570efe 0xf840f38b03008a 0x104419485a9095a)) (q (w 0xce07d8032806b 0x67401a80f312a5 0x44491803310a6 0x25bc00f858910e6) (w 0x4600b800912fa 0x21c09a80390179 0x6ac01a892302aa 0x474025895310a6))) (q (q (w 0x1944008804d0a4e 0x5a4036896f12fa 0x123401689351062 0x142008c017003e) (w 0x1162016c1030b6e 0x176c07d81bd0a3e 0x275c30c89ca8073 0x21cc1cd82eb069a)) (q (w 0x202c0db82a90726 0x1eec0ae85e50646 0x1f543eb879f0f2e 0x214c16686810f9e) (w 0x176c25580870072 0xe1c2d4801f0022 0x35c01689350d6e 0x7c2c48087018e))))) (q (q (q (q (w 0x20c44be80110cea 0xb600b8535128a 0x1ec2fc82f709c5 0xdc49a403980fe) (w 0x14d401689230072 0x7c00886750b12 0x5c4a2883112fa 0x24d425c808c805b)) (q (w 0x67417582cd0032 0x304429804d10e6 0x17ac2a683d68033 0x1fc2fc8809061a) (w 0x11628986510206 0xbdc02284491269 0x70c40580191246 0xb44a980c101ae))) (q (q (w 0x16244be8831128a 0x6600b801f0022 0xb641881b103bd 0x11627683590159) (w 0xaa025c093089d 0xae0d880fb0102 0x20c407d81b10175 0x14ec2078b5680a3)) (q (w 0x1bf43bf8183024e 0x3843988b3a80ab 0x14c09540578b52 0x109403580d11b1e) (w 0x275c40582790386 0x21cc175819d011a 0x12e41668831010e 0x179202cc0a5126a)))) (q (q (q (w 0x16a42ed81a315fa 0x6400f81bd1016 0x21cc04381030272 0x16e00888310062) (w 0x214c259845119f9 0x6400884f100b6 0x16e418803110e6 0x214c40582cd00ad)) (q (w 0x16c4a983dd0386 0x4e4439819905d6 0x4400f81030062 0x34c202bc831010e) (w 0x11ac3b3899f02be 0x157c089835b032a 0x45202dc4ab0866 0xe943ea848b0772))) (q (q (w 0x16c2ed82050d02 0xb3402281ab060a 0xd7c439802d10a6 0x7c008808b0956) (w 0x15c49a843312de 0x164429402d8032 0x15c016895307ba 0x1184008801f06fa)) (q (w 0x248a016c8310032 0xdac42940458632 0x44022887300a2 0x640168923003e) (w 0xc3c36b8600808b 0x1d143b387a11676 0xbac0ce80e10e62 0x10c4298873059a)))))) (q (q (q (q (q (w 0x40c022895305ae 0x20c400c80110abe 0x7c01689230b56 0x9425c86e88087) (w 0x1e844f8875115be 0x43c1518be10506 0x24d42198001032a 0xb449185ab0086)) (q (w 0x64008801f0abe 0x17ac20c883e8023 0x80409e80aa8033 0x52c01582fb0c0e) (w 0x9605981b2803f 0x8ac231828d0e9d 0x345c17f830d00ee 0x17e4081804f1912))) (q (q (w 0x12403d843d00fe 0x24418894512fa 0x1fb44fc402b802e 0xcc03a897b044a) (w 0x248c1fe841112be 0x25140088969030e 0x2400b883112fa 0x6ac0308040805b)) (q (w 0xca401688530532 0x14d4208802b07fa 0x248c34b895f0116 0x25140088969030e) (w 0x5c004883112fa 0x674166808c8057 0x25ec25c880b05d6 0xff4429827710e6)))) (q (q (q (w 0x304289804d06f6 0x20c40158953004e 0x444b4897d12be 0x9e0048017128a) (w 0xae40a88990efd 0x18141b18cb70845 0x2a2426a86b70bd6 0x9ec02a402d89b6)) (q (w 0x1a044eb899f04fa 0x25ec2ed82cd0966 0x214c0e38023001e 0xbac27881a5005a) (w 0x21c43981390222 0x25bc04580310036 0x444b4897d12be 0x20c408180270a6a))) (q (q (w 0x352007c009002e 0x35b42348c9f0e56 0x264c4cf89990f76 0x74c3bf877d0f06) (w 0x44427881a51076 0x8e20885db0c52 0x1adc011801f10e5 0x25bc04584db12f6)) (q (w 0x444b4897d12be 0x1a5c01385351062 0x5c004800f1246 0x954010819a803f) (w 0xcb438e862b174e 0xb244d78469027e 0x266454f87bb0306 0x1e043c187031326))))) (q (q (q (q (w 0x192c3c4877f0efa 0xbac278883b03a6 0x860d584110222 0x3a2016c23f01b1) (w 0x2a1c40583ab00fa 0x12c42ee81dd04b6 0x25a44be895f0776 0x5c41881030022)) (q (w 0x264c63340318012 0xeac3a2829b0d22 0x13942328a870702 0x17c03180ce8067) (w 0x257c19680331542 0x2400b810d12fa 0xb2c2b684b68067 0x2a7c3dd846715e2))) (q (q (w 0x1e0c03289931332 0x4c3bf877d0f02 0xe946c280ef069e 0x1ae436286bf0daa) (w 0x25a424d84a10066 0xc40d584110022 0x22c4b7802110e6 0xc344af836b12f6)) (q (w 0x214c4be88310206 0x3c4918697003e 0x24013810f0226 0xb45774013802e) (w 0x1e0454f895f065a 0xb600484110a7e 0x1a4c101805d0029 0x96c16085d901d2)))) (q (q (q (w 0x14d402f8065011e 0x31413082b88067 0x10613f808f063a 0x52021c1031689) (w 0xcc074869306e2 0x96c02082c10bb2 0x1b54021880b011e 0x1eec01686b90d86)) (q (w 0x1e243c187390dca 0x43c15080130a7e 0x444b4810d0226 0x6ac20888310206) (w 0x84439836b12f6 0x14d434b801f10a6 0x257c013800f1246 0x4e004808b12de))) (q (q (w 0x1a443228ccf0c5d 0xb600480050d9a 0x202c272827f01bd 0x94c05980ab0c06) (w 0x14d4008896912fa 0xd2c00a4033802e 0xb4708820300de 0xeac00280e905ea)) (q (w 0x192c38987af0066 0x21cc018801303a6 0x6ac1b5897b0042 0x104400f8853061a) (w 0x40c00789230d2e 0x193c4af896f0116 0x9c4be801112d2 0x3e00b80091062))))))) (q (q (q (q (q (q (w 0x6dc3398e11026d 0x1dfc0e5880b0cf2 0x257c4918adf13e2 0x12ac1af88731062) (w 0xff4219846102d2 0x240138011001e 0x7425d86a08027 0x87c303820105f6)) (q (w 0x12c70840158c9e 0x116c0db813309ca 0x2664245880b0eb6 0x1f542018409082e) (w 0xed434083930f9e 0x214c0d582cd0056 0x1adc2ed80150296 0x4c1be801b010e))) (q (q (w 0x10cc255835f10e6 0x3c1fe816908da 0x193c4af896f1062 0x11844be801112d2) (w 0x2400b80270a6a 0x21c2138018801f 0x4e3a181030036 0x25ea00ac6791aa1)) (q (w 0x54017880b0dee 0x248c02786970582 0x257c41881030026 0x9c230801112d2) (w 0x4e004800f12a6 0x70c212826d00d5 0xb340ce808d1016 0xd9417588530972)))) (q (q (q (w 0x6c04381eb07ba 0x3c4a9896912be 0x4400983fd02d2 0x24418802708c2) (w 0xbd4100817c8033 0x6e693852d0186 0x17cc1cf805304e9 0xbd410485a4803b)) (q (w 0xa24265401f8536 0x94c0fe86030556 0x7400d801f045a 0x27044c5834d09ca) (w 0x1b84439810d05d6 0x6fc4058679004a 0x225438787af01f6 0x1c9c38988531bba))) (q (q (w 0x12e438f87670f6e 0xf6c24d84a3096a 0x25bc04580f90006 0x254c4be89690c9e) (w 0x176c4188433001e 0x1a5c013846102d2 0x257c00c89230652 0x5c008801307fa)) (q (w 0xa2c33640038012 0x2882007c017088e 0xb340c9401181f6 0x1c444bf85db0027) (w 0x125c42b803512ae 0x4d40cc80e701f6 0x25b42d48977083a 0x3f4200896305a6))))) (q (q (q (q (w 0x10ec49388351802 0x6600480170006 0x6e0b180970d65 0x203a00ec09d0351) (w 0x1c4400a897f071a 0x7442b803512ae 0x66400d893911fa 0x1d3407f80050272)) (q (w 0x10ec07e89270032 0xadc5158c01147e 0xc169896d12ee 0x2400b883512c6) (w 0x20d424b8134802b 0x7041af4019802e 0x1b84008895710ee 0x5c2198029088e))) (q (q (w 0x102c16981e88037 0x15c419188fd03b6 0x1a043ea87970ade 0x6c42b84b9059a) (w 0x20d400c81690bb6 0xb4c4b685a90abe 0x5423089630006 0x1aca00cc009002e)) (q (w 0x5dc66e854d0d0e 0x33414d86590816 0x125c00781390ee6 0x20d400189390516) (w 0x67a00dc0170012 0xdfc3598365179a 0xa400089270816 0x64086801b088e)))) (q (q (q (w 0x258c00182d312da 0x2400a8461106a 0x23f41c64001802e 0x249c007893902d2) (w 0x19e404380fd101e 0x20d400a84610002 0xc169896d12c6 0x1422000c009002e)) (q (w 0x14ec119848908f6 0xf146328ccd0c46 0x1eec3c2816d02d6 0x1f6437c879f0f2e) (w 0x1f6c3e787d50fae 0x124c2af85db0d02 0x24c449683850822 0x3ec50d892f1256))) (q (q (w 0xe4517819901ce 0x107409a85a7091a 0x3004444843b0802 0xc0404582d3056e) (w 0x2400b80030002 0x560818134801f 0x21141b5888906e5 0x245418c88670022)) (q (w 0x102c00a892f125a 0x3c230803b0ff2 0xc000830105a6 0xe415b400f8012) (w 0x192410c830105a6 0x97430840179112 0xc3434581430d52 0x6c41a281890033)))))) (q (q (q (q (q (w 0xc64430886d09ca 0x664081810d1236 0x1c9406a401b8012 0x127c3c9830f087e) (w 0x15c439887a1095e 0x1b0448980e1041e 0x242af808b123e 0x1d4c4ee8766803b)) (q (w 0x10c43b981db003a 0x4345e681770c8a 0x7600484610206 0xd140c4818b0031) (w 0x6a00cc1030362 0xb0432d85a7003a 0x222400c803b0332 0x6e16986490602))) (q (q (w 0x259448e802310dd 0xec00c801b12b2 0x4e42d3848d002e 0x196c10c804f1112) (w 0x192404582d30206 0x2400180010602 0x5cc23987fe802f 0x24b4169892f0642)) (q (w 0x81c12240198012 0x6434581c705be 0x54409c8297051a 0x24541f18593000a) (w 0x100408f811d091a 0xb4c15b88890876 0x400780170602 0x5c00a40198006)))) (q (q (q (w 0x12ac00689f8802b 0x246c4a5884b0822 0x315c629400d8012 0x1f643cf848b0f0a) (w 0x1a0419887cf0faa 0x1b0448c84b9058e 0x169c21b837917e6 0x3fc1f1803f1802)) (q (w 0x3ec006855f0802 0xadc444848d01ce 0x418086490432 0x212200bc0090006) (w 0x5c2ed81d90026 0x3ec0068c010b4e 0x2224246819901ce 0xc043248219056e))) (q (q (w 0x2472009c0030002 0x34009894d03b2 0x4d40cc80e701f6 0x2224200848d083a) (w 0x86418082d3056e 0x3c00180010c92 0x6ac3b68396801b 0x2bac192884b1b0a)) (q (w 0x104443687550022 0x256448d835f057a 0x12ac219808b12b6 0x452009c00900da) (w 0x1a0407387d50916 0x440db8bf3025e 0x16a412d88650ffa 0x10cc48e86c106be))))) (q (q (q (q (w 0x2403684ab0052 0xec03680130a1e 0xc04169800f001a 0xc00086490432) (w 0x6ac2728860801b 0xb6c2d886ab04e2 0x41404d400f88c2 0x7c404c81b1029a)) (q (w 0x8dc1b58323108a 0x140a8800f091a 0xc4443389bf01fe 0x24b448a855f06a6) (w 0xb4c00c892f1256 0x432482190602 0x3408680150006 0xad4155400f8012))) (q (q (w 0x12ac4eb871f04f2 0x246c48c89130a3e 0x460048297050e 0x1e7c1878c6501a9) (w 0x189433186650e72 0x14fc55b87890efa 0x12ac20882eb040a 0x256c4ac894b10da)) (q (w 0x352009c0090116 0x1f5c25184b50cf6 0x5241ed82eb061e 0x253c43587310f32) (w 0x176c18b894d02e2 0x44009832903b2 0x54409c82c10332 0x12341f180ff000a)))) (q (q (q (w 0x100408f811d0b4e 0x22c1698c011112 0x432482190602 0x3c006810d0006) (w 0x1ff407f84dc8023 0x21942d4825b068a 0x1e7448d891d0d82 0xb4c25586490432)) (q (w 0x242198003021a 0x19f417c86128027 0x267c3d282c1049a 0x13940028151007a) (w 0xc8c3b3876b01ce 0x1d4c36982bd068a 0x2564436875506a6 0x4c28782270822))) (q (q (w 0x5a421984ab0f3a 0x3c00882b707fe 0xc04169800d021a 0x2400180010c92) (w 0x1407e865a800b 0x1600180010c92 0x3232006c8890005 0xabc6448c6f020a)) (q (w 0x10f460082f70016 0x208c32482d3056e 0x3b4263400b8012 0xa340e6845d001f) (w 0xa6c11d81e10c8a 0x1a2008c6490796 0x1a007c761001e 0x1d9c3d087b7112a)))))))) (q (q (q (w 0x3c0ed89dd0e8a 0xc8c00882c1045a 0x204c1b582371022 0x157c005831906a6) (w 0x20a4169882b0b52 0x209c208800d091a 0x192441182191042 0x240018001000a)) (q (w 0x41c1b58810800f 0x8644108827000e 0x208c006848d0c92 0x1441480030002) (w 0x400183010012 0xb6c0e283a2800f 0x104405a80351022 0x1aac41088270652))) (q (q (w 0x123421d83010cd6 0x20ac2d4882d02d2 0x24414800305a6 0xf8c0ff80468017) (w 0xa3c0f08151039a 0x9040e6400d851a 0x78c109821703fe 0x83c146800d0536)) (w 0xd85a6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,254),(1,248),(2,153),(3,84),(4,229),(5,140197934104661),(6,5050894440223099846091349710119004),(27,4612149944720854523977),(66,13490069641),(69,67),(83,2535568626940742411793932958859284),(105,1135023664531251293),(110,1044945625475645489),(138,1531277205459083284),(152,15237479035876695269455),(301,486445940870971409),(347,1753174),(354,1842040974185308206),(361,2040039),(384,17114800353),(482,1612345848116297775),(517,16712016073),(541,16711868617),(620,67798092021281903525734695039381553200),(975,3383655),(989,3481969),(1329,3514709),(1402,37783433354950489835978772),(1403,15200680126069894455316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2712257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0xf1426c82c50d01 0x198c3dd87d901ba 0x298c0ed879f0262 0x29c57b8af50ebe) (w 0x21400680e7022a 0x34c219825b0fd6 0x10ec2058827056e 0x157c416808b0602)) (q (w 0x111c169882b0b52 0x1c00585db0cea 0x1441480030002 0xc04413400d8012) (w 0x2c0068821006e 0x144158829000e 0x2400182d30002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  intro h20 h27 h28 h32 h44 h56 h58 h59 h64 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u26 := (R u32 (R u28 (R u27 Z1395 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1400 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1401 27) 28) 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2712257 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3908,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,Z2009,Z2824⟩,⟨⟨Z184,Z3989,Z184,Z184⟩,Z1214,Z2276,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z500,Z4090,Z500,Z500⟩,(R (R Z1602 u91 91) u96 96),Z2400,Z3465⟩,⟨Z724,(R Z1839 u44 44),(R Z2589 u122 122),Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3928 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1061 85),Z2050,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4005,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 (R u27 Z1347 27) 28),Z2333,Z3259⟩,⟨⟨Z551,Z4109,Z551,Z551⟩,(R u101 (R u65 Z1704 65) 101),Z2424,Z3577⟩,⟨(R u32 Z785 32),(R Z1869 u108 108),Z2644,Z3786⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3948,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨⟨Z353,(R Z4025 u20 20),Z353,Z353⟩,Z1500,Z2358,Z3322⟩,⟨⟨Z622,Z4127,Z622,Z622⟩,Z1757,Z2464,Z3651⟩,⟨Z818,(R u37 Z1911 37),Z2689,Z3832⟩⟩,⟨⟨⟨Z148,Z3967,Z148,Z148⟩,(R u21 Z1145 21),Z2170,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z443 65),(R Z4044 u26 26),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1553,Z2377,Z3385⟩,⟨⟨Z681,Z4146,Z681,Z681⟩,Z1796,Z2511,Z3713⟩,⟨Z920,(R u37 Z1969 37),(R u56 Z2767 56),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1019,(R u56 Z2019 56),Z2851⟩,⟨⟨Z188,Z3993,Z188,Z188⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2291 37),Z3204⟩,⟨⟨Z505,(R Z4097 u60 60),Z505,Z505⟩,(R u32 (R u28 Z1617 28) 32),Z2408,Z3495⟩,⟨Z756,(R Z1844 u44 44),Z2594,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3932 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1069 85),(R Z2060 u120 120),(R u57 Z2925 57)⟩,⟨⟨(R Z323 u5 5),(R Z4011 u60 60),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u27 Z1358 27),Z2340,Z3263⟩,⟨⟨(R Z563 u91 91),Z4114,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1726,Z2428,Z3596⟩,⟨Z792,(R u101 Z1890 101),(R u56 Z2648 56),Z3792⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),Z2135,(R u121 Z3026 121)⟩,⟨⟨Z400,(R Z4029 u20 20),Z400,Z400⟩,(R u32 Z1514 32),Z2365,Z3331⟩,⟨⟨Z645,Z4132,Z645,Z645⟩,Z1761,Z2471,Z3656⟩,⟨Z830,(R u101 Z1933 101),(R u37 (R u21 Z2710 21) 37),Z3854⟩⟩,⟨⟨⟨Z172,Z3971,Z172,Z172⟩,(R u85 Z1159 85),(R (R Z2193 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨Z466,(R Z4049 u26 26),Z466,Z466⟩,(R u32 (R u27 Z1558 27) 32),Z2385,Z3412⟩,⟨⟨Z691,(R Z4151 u60 60),Z691,Z691⟩,Z1800,Z2548,Z3719⟩,⟨Z925,(R u37 Z1974 37),Z2778,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3918 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1037 u92 92),(R u56 Z2028 56),(R Z2855 u120 120)⟩,⟨⟨Z284,Z3997,Z284,Z284⟩,Z1331,(R u101 Z2307 101),(R Z3209 u122 122)⟩,⟨⟨(R u27 Z531 27),Z4101,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1659,Z2413,Z3506⟩,⟨Z772,Z1851,(R Z2618 u59 59),Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3937 u12 12) u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),Z2064,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z333,Z4015,Z333,Z333⟩,(R u21 Z1467 21),Z2344,Z3302⟩,⟨⟨(R Z613 u108 108),Z4118,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1732,Z2433,Z3615⟩,⟨Z804,(R u101 Z1895 101),Z2675,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R Z2142 u58 58),(R u121 Z3037 121)⟩,⟨⟨Z404,(R Z4036 u26 26),Z404,Z404⟩,(R Z1525 u26 26),Z2369,Z3339⟩,⟨⟨Z657,Z4136,Z657,Z657⟩,Z1771,(R Z2482 u108 108),Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1937 101),(R u101 (R u85 Z2736 85) 101),Z3874⟩⟩,⟨⟨⟨Z176,Z3976,Z176,Z176⟩,(R u85 Z1169 85),Z2214,(R u121 Z3143 121)⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,(R u27 Z1566 27),Z2389,Z3446⟩,⟨⟨Z700,(R Z4157 u60 60),Z700,Z700⟩,Z1810,(R Z2563 u58 58),Z3735⟩,⟨Z929,(R u101 Z1987 101),(R Z2803 u120 120),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3922 u12 12) u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1044 21),Z2042,(R u56 Z2869 56)⟩,⟨⟨Z290,Z4001,Z290,Z290⟩,(R Z1339 u122 122),Z2325,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z542,Z4105,Z542,Z542⟩,(R u37 (R u1 Z1678 1) 37),Z2417,Z3524⟩,⟨Z777,(R Z1865 u108 108),Z2630,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3942,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z343,(R Z4021 u20 20),Z343,Z343⟩,(R u85 Z1487 85),Z2348,Z3317⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4123,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1752,(R (R Z2458 u44 44) u64 64),Z3619⟩,⟨Z810,(R u101 (R Z1904 u69 69) 101),Z2682,Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3961,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R (R Z2166 u108 108) u122 122),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨(R u1 Z411 1),(R Z4040 u26 26),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1544,Z2373,Z3353⟩,⟨⟨(R Z670 u69 69),Z4141,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1782,(R Z2486 u108 108),Z3707⟩,⟨(R u85 (R u65 Z875 65) 85),Z1958,Z2753,Z3878⟩⟩,⟨⟨⟨Z180,(R Z3981 u20 20),Z180,Z180⟩,Z1182,(R Z2219 u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z496,Z4086,Z496,Z496⟩,Z1595,Z2394,Z3458⟩,⟨⟨Z718,Z4161,Z718,Z718⟩,Z1814,Z2580,Z3752⟩,⟨(R u27 Z954 27),(R u101 Z1997 101),(R u56 Z2813 56),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3909,(R u1 Z10 1),(R u1 Z10 1)⟩,Z972,Z2011,Z2832⟩,⟨⟨Z185,Z3990,Z185,Z185⟩,Z1220,(R u37 Z2278 37),Z3188⟩,⟨⟨Z501,Z4092,Z501,Z501⟩,(R (R Z1604 u91 91) u96 96),Z2401,Z3467⟩,⟨Z747,(R Z1840 u44 44),(R Z2591 u122 122),Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3929 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),Z2052,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z300,Z4006,Z300,Z300⟩,(R u28 (R u27 Z1349 27) 28),Z2335,Z3260⟩,⟨⟨Z556,(R Z4111 u60 60),Z556,Z556⟩,Z1712,Z2425,Z3578⟩,⟨Z786,(R Z1870 u108 108),Z2645,Z3787⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3949,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1105 85),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨Z377,(R Z4026 u20 20),Z377,Z377⟩,(R u32 Z1503 32),Z2359,Z3325⟩,⟨⟨(R Z639 u5 5),Z4128,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1758,Z2465,Z3652⟩,⟨Z821,(R u37 Z1913 37),Z2693,Z3833⟩⟩,⟨⟨⟨Z154,Z3968,Z154,Z154⟩,(R u85 Z1156 85),Z2181,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z446 65),(R Z4045 u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 (R u27 Z1554 27) 32),Z2379,Z3390⟩,⟨⟨Z683,Z4147,Z683,Z683⟩,Z1797,(R u121 Z2516 121),Z3715⟩,⟨Z922,(R u37 Z1970 37),(R u56 Z2768 56),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3915 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1028,Z2022,Z2852⟩,⟨⟨Z190,Z3994,Z190,Z190⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2296 37),(R Z3205 u122 122)⟩,⟨⟨Z510,(R Z4098 u60 60),Z510,Z510⟩,(R u32 (R u28 Z1618 28) 32),Z2409,Z3496⟩,⟨Z757,Z1847,Z2598,Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3933 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1073 85),(R Z2061 u120 120),(R u57 Z2926 57)⟩,⟨⟨(R Z326 u5 5),(R Z4012 u60 60),(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R u27 Z1367 27) u59 59),Z2341,Z3291⟩,⟨⟨(R Z564 u91 91),Z4115,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1727,Z2429,Z3602⟩,⟨(R u32 Z793 32),(R u101 Z1891 101),Z2650,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3953,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3027 121)⟩,⟨⟨Z401,(R (R Z4031 u20 20) u60 60),Z401,Z401⟩,(R u32 Z1515 32),Z2366,Z3333⟩,⟨⟨Z647,Z4133,Z647,Z647⟩,Z1763,Z2475,Z3658⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩,⟨⟨⟨Z173,Z3972,Z173,Z173⟩,(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨Z477,Z4079,Z477,Z477⟩,(R u32 (R u27 Z1559 27) 32),Z2386,Z3415⟩,⟨⟨Z694,Z4152,Z694,Z694⟩,Z1801,Z2553,Z3721⟩,⟨Z926,Z1983,Z2796,(R Z3895 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3919 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1039 u92 92),Z2029,(R Z2856 u120 120)⟩,⟨⟨Z285,Z3998,Z285,Z285⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2310 101),(R Z3210 u122 122)⟩,⟨⟨(R u27 Z532 27),Z4102,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u37 (R u1 Z1666 1) 37),Z2414,Z3519⟩,⟨Z773,Z1854,(R Z2619 u59 59),Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3938 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1079 21),(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,Z1470,Z2345,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4119,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1749,Z2434,Z3616⟩,⟨Z805,(R u101 Z1896 101),Z2676,Z3824⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3958 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R (R Z2143 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨Z405,(R Z4037 u26 26),Z405,Z405⟩,Z1532,Z2370,Z3341⟩,⟨⟨Z660,(R Z4138 u60 60),Z660,Z660⟩,Z1773,(R Z2483 u108 108),Z3668⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1939 101),(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩,⟨⟨⟨Z177,(R Z3978 u60 60),Z177,Z177⟩,(R u85 Z1170 85),Z2215,(R u121 Z3144 121)⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,Z1569,Z2390,Z3447⟩,⟨⟨Z711,Z4158,Z711,Z711⟩,Z1811,(R Z2565 u58 58),Z3737⟩,⟨Z932,(R u101 Z1988 101),Z2806,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3923 u12 12) u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1046 21),Z2044,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z291,Z4002,Z291,Z291⟩,(R (R Z1340 u92 92) u122 122),Z2329,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z543,Z4106,Z543,Z543⟩,(R u101 (R u65 Z1692 65) 101),Z2418,Z3525⟩,⟨Z779,(R Z1866 u108 108),Z2641,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3943 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨Z344,(R Z4022 u20 20),Z344,Z344⟩,(R u85 Z1490 85),Z2349,Z3318⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,Z1753,(R Z2459 u64 64),Z3620⟩,⟨Z812,Z1905,Z2683,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3962,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),(R (R Z2167 u108 108) u122 122),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z429,(R Z4041 u26 26),Z429,Z429⟩,Z1545,Z2374,Z3357⟩,⟨⟨Z671,Z4142,Z671,Z671⟩,Z1785,(R Z2487 u108 108),Z3708⟩,⟨Z883,(R u37 Z1959 37),(R u56 Z2764 56),Z3879⟩⟩,⟨⟨⟨Z181,(R Z3982 u20 20),Z181,Z181⟩,(R u56 (R u32 Z1191 32) 56),(R Z2220 u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z497,Z4087,Z497,Z497⟩,Z1599,Z2395,Z3460⟩,⟨⟨Z719,(R Z4165 u60 60),Z719,Z719⟩,Z1817,Z2583,Z3756⟩,⟨(R u27 Z956 27),(R u101 Z1998 101),(R u56 Z2814 56),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3910,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z983 u91 91),Z2016,Z2849⟩,⟨⟨Z186,Z3991,Z186,Z186⟩,(R (R Z1232 u96 96) u120 120),(R u37 Z2284 37),Z3199⟩,⟨⟨Z502,Z4093,Z502,Z502⟩,(R u32 Z1608 32),Z2402,Z3475⟩,⟨Z749,(R Z1842 u44 44),(R Z2592 u122 122),Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3930 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),Z2055,(R u57 Z2923 57)⟩,⟨⟨Z308,Z4007,Z308,Z308⟩,(R u27 Z1352 27),Z2336,Z3261⟩,⟨⟨(R Z559 u91 91),Z4112,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1723,Z2426,Z3579⟩,⟨(R u32 Z787 32),(R u37 (R Z1888 u5 5) 37),Z2646,Z3789⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨Z378,(R Z4027 u20 20),Z378,Z378⟩,(R u32 Z1504 32),Z2361,Z3327⟩,⟨⟨(R Z642 u5 5),(R Z4130 u60 60),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1759,Z2469,Z3653⟩,⟨(R Z824 u96 96),(R u37 Z1915 37),(R Z2694 u120 120),Z3835⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3969,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u85 Z1157 85),Z2188,(R u57 Z3112 57)⟩,⟨⟨Z455,(R (R Z4047 u26 26) u60 60),Z455,Z455⟩,(R u32 Z1556 32),Z2382,Z3399⟩,⟨⟨Z684,Z4148,Z684,Z684⟩,Z1798,Z2537,Z3716⟩,⟨Z923,(R u37 Z1971 37),Z2770,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1031,(R u56 Z2023 56),(R Z2853 u120 120)⟩,⟨⟨Z258,Z3995,Z258,Z258⟩,(R u121 Z1268 121),Z2299,(R Z3206 u122 122)⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R u32 (R u28 Z1623 28) 32),Z2411,Z3500⟩,⟨Z762,Z1848,(R Z2615 u59 59),Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3934 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2062 u120 120),(R u57 Z2927 57)⟩,⟨⟨Z331,Z4013,Z331,Z331⟩,Z1447,Z2342,Z3293⟩,⟨⟨Z596,Z4116,Z596,Z596⟩,Z1728,Z2431,Z3613⟩,⟨(R u32 Z797 32),(R u101 Z1892 101),(R u56 Z2653 56),Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1110 85),(R (R Z2140 u44 44) u58 58),(R u121 Z3028 121)⟩,⟨⟨Z402,(R Z4032 u20 20),Z402,Z402⟩,(R u32 Z1516 32),Z2367,Z3335⟩,⟨⟨Z648,Z4134,Z648,Z648⟩,Z1765,Z2477,Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1935 101),(R u37 (R u21 Z2719 21) 37),Z3868⟩⟩,⟨⟨⟨Z174,Z3973,Z174,Z174⟩,(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4080,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,(R u32 (R u27 Z1560 27) 32),Z2387,Z3424⟩,⟨⟨Z697,Z4153,Z697,Z697⟩,Z1808,Z2560,Z3722⟩,⟨Z927,(R u101 Z1985 101),Z2797,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3920 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1040 u92 92),(R u56 Z2030 56),(R u56 Z2862 56)⟩,⟨⟨Z287,Z3999,Z287,Z287⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2313 101),Z3211⟩,⟨⟨(R Z534 u12 12),Z4103,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u37 (R u1 Z1672 1) 37),Z2415,Z3521⟩,⟨Z774,Z1856,(R Z2620 u59 59),Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3939 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨Z335,(R (R Z4017 u20 20) u26 26),Z335,Z335⟩,(R u85 Z1475 85),Z2346,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4121 u60 60),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1750,Z2435,Z3617⟩,⟨Z807,(R u101 Z1898 101),Z2677,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),Z2161,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z406,(R Z4038 u26 26),Z406,Z406⟩,Z1533,Z2371,Z3351⟩,⟨⟨(R Z665 u69 69),Z4139,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1774,(R Z2484 u108 108),Z3670⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1940 101),(R u101 (R u85 Z2745 85) 101),Z3876⟩⟩,⟨⟨⟨Z178,Z3979,Z178,Z178⟩,(R u85 Z1171 85),(R Z2217 u108 108),Z3158⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,(R u27 Z1571 27),Z2391,Z3452⟩,⟨⟨Z713,Z4159,Z713,Z713⟩,Z1812,(R Z2567 u58 58),Z3739⟩,⟨Z934,(R u101 Z1995 101),(R u56 Z2811 56),(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3926 u12 12),Z35,Z35⟩,(R u21 (R Z1059 u5 5) 21),Z2046,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4003,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u28 (R u27 Z1343 27) 28),Z2330,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z545,Z4107,Z545,Z545⟩,(R u101 (R u65 Z1698 65) 101),Z2420,Z3572⟩,⟨(R u32 Z780 32),Z1867,Z2642,Z3783⟩⟩,⟨⟨⟨Z87,(R Z3944 u26 26),Z87,Z87⟩,(R u21 Z1086 21),(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨⟨(R Z349 u69 69),(R Z4023 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1493 85),Z2353,Z3319⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,Z1754,(R (R Z2460 u44 44) u64 64),Z3644⟩,⟨Z814,(R u37 Z1906 37),Z2687,Z3830⟩⟩,⟨⟨⟨Z139,(R Z3963 u20 20),Z139,Z139⟩,(R u21 Z1142 21),(R Z2168 u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R u65 Z434 65),(R Z4042 u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1547 u96 96),Z2375,Z3359⟩,⟨⟨Z677,Z4143,Z677,Z677⟩,Z1787,Z2488,Z3710⟩,⟨Z902,(R u37 Z1960 37),(R u56 Z2765 56),Z3880⟩⟩,⟨⟨⟨Z182,(R Z3983 u26 26),Z182,Z182⟩,(R u56 (R u32 Z1197 32) 56),(R Z2221 u108 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z498,Z4088,Z498,Z498⟩,(R (R Z1600 u91 91) u96 96),Z2398,Z3462⟩,⟨⟨Z720,(R Z4166 u60 60),Z720,Z720⟩,Z1818,Z2586,Z3758⟩,⟨(R Z959 u20 20),(R u101 Z1999 101),(R u56 Z2815 56),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z988 u91 91),(R u56 Z2017 56),Z2850⟩,⟨⟨Z187,Z3992,Z187,Z187⟩,Z1235,(R u37 Z2290 37),Z3200⟩,⟨⟨Z504,Z4094,Z504,Z504⟩,(R u32 Z1609 32),Z2406,Z3491⟩,⟨Z751,(R Z1843 u44 44),(R Z2593 u122 122),Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3931 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R Z2058 u120 120),(R u57 Z2924 57)⟩,⟨⟨Z309,Z4008,Z309,Z309⟩,(R u27 Z1353 27),Z2339,Z3262⟩,⟨⟨(R Z561 u91 91),Z4113,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1724,Z2427,Z3591⟩,⟨(R u32 Z791 32),(R u101 Z1889 101),Z2647,Z3791⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),Z2117,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z399,(R Z4028 u20 20),Z399,Z399⟩,Z1510,Z2362,Z3328⟩,⟨⟨(R Z644 u5 5),Z4131,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1760,Z2470,Z3654⟩,⟨(R Z827 u96 96),(R u101 Z1932 101),(R Z2696 u120 120),Z3840⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3970,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u85 Z1158 85),(R (R Z2191 u44 44) u59 59),(R u57 Z3117 57)⟩,⟨⟨Z459,(R Z4048 u26 26),Z459,Z459⟩,(R u32 Z1557 32),Z2383,Z3410⟩,⟨⟨Z690,Z4149,Z690,Z690⟩,Z1799,Z2541,Z3718⟩,⟨Z924,(R u37 Z1972 37),Z2771,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3917,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1036 u92 92),(R u56 Z2025 56),(R Z2854 u120 120)⟩,⟨⟨Z262,Z3996,Z262,Z262⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R Z3207 u122 122)⟩,⟨⟨(R u27 Z528 27),Z4100,(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R u32 Z1630 32) u64 64),Z2412,Z3501⟩,⟨Z771,Z1850,(R Z2616 u59 59),Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3935 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,(R Z2063 u120 120),(R u57 Z2928 57)⟩,⟨⟨Z332,Z4014,Z332,Z332⟩,(R u21 Z1449 21),Z2343,Z3296⟩,⟨⟨(R Z612 u92 92),Z4117,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1729,Z2432,Z3614⟩,⟨(R Z799 u12 12),(R u101 Z1894 101),(R u56 Z2659 56),Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R (R Z2141 u44 44) u58 58),(R u121 Z3036 121)⟩,⟨⟨Z403,(R Z4033 u20 20),Z403,Z403⟩,Z1520,Z2368,Z3337⟩,⟨⟨Z654,Z4135,Z654,Z654⟩,Z1770,Z2481,Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1936 101),(R u37 (R u21 Z2720 21) 37),Z3873⟩⟩,⟨⟨⟨Z175,Z3974,Z175,Z175⟩,(R u85 Z1168 85),(R Z2196 u59 59),(R u121 Z3138 121)⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,(R u32 Z1563 32),Z2388,Z3430⟩,⟨⟨Z698,(R Z4156 u60 60),Z698,Z698⟩,Z1809,(R Z2562 u58 58),Z3724⟩,⟨Z928,(R u101 Z1986 101),(R Z2802 u120 120),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3921 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1041 u92 92),(R u56 Z2031 56),(R u56 Z2863 56)⟩,⟨⟨Z288,Z4000,Z288,Z288⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2317 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z539,Z4104,Z539,Z539⟩,(R u37 (R u1 Z1677 1) 37),Z2416,Z3522⟩,⟨Z775,Z1860,Z2626,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3940,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨Z336,(R Z4020 u20 20),Z336,Z336⟩,(R u85 Z1481 85),Z2347,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4122,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1751,(R (R Z2456 u44 44) u64 64),Z3618⟩,⟨Z808,(R u101 Z1901 101),Z2681,Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),(R (R Z2164 u108 108) u122 122),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u1 Z408 1),(R Z4039 u26 26),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1543,Z2372,Z3352⟩,⟨⟨(R Z669 u69 69),Z4140,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1775,Z2485,Z3680⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1941 101),(R u101 (R u85 Z2746 85) 101),Z3877⟩⟩,⟨⟨⟨Z179,Z3980,Z179,Z179⟩,Z1180,(R Z2218 u108 108),Z3168⟩,⟨⟨Z495,Z4085,Z495,Z495⟩,(R u27 Z1572 27),Z2392,Z3454⟩,⟨⟨Z715,Z4160,Z715,Z715⟩,Z1813,Z2579,Z3746⟩,⟨Z936,(R u101 Z1996 101),(R u56 Z2812 56),(R Z3901 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3927 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),Z2048,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z297 u69 69),Z4004,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u28 (R u27 Z1346 27) 28),Z2332,Z3258⟩,⟨⟨Z547,Z4108,Z547,Z547⟩,(R u101 (R u65 Z1703 65) 101),Z2421,Z3574⟩,⟨Z781,(R Z1868 u108 108),Z2643,Z3784⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,(R u85 Z1103 85),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨⟨(R Z352 u69 69),(R Z4024 u20 20),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1496,Z2356,Z3321⟩,⟨⟨Z621,Z4126,Z621,Z621⟩,Z1755,(R (R Z2461 u44 44) u64 64),Z3645⟩,⟨Z816,(R u37 Z1908 37),Z2688,Z3831⟩⟩,⟨⟨⟨Z141,(R Z3964 u26 26),Z141,Z141⟩,(R u21 Z1144 21),(R (R Z2169 u108 108) u122 122),Z3105⟩,⟨⟨(R u65 Z437 65),(R Z4043 u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1550 u96 96),Z2376,Z3384⟩,⟨⟨Z678,(R Z4145 u60 60),Z678,Z678⟩,Z1788,(R u57 Z2490 57),Z3712⟩,⟨(R (R Z904 u20 20) u26 26),(R u37 Z1961 37),(R u56 Z2766 56),Z3881⟩⟩,⟨⟨⟨Z183,(R Z3984 u26 26),Z183,Z183⟩,(R u56 (R u32 Z1202 32) 56),Z2222,(R Z3183 u58 58)⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,(R (R Z1601 u91 91) u96 96),Z2399,Z3463⟩,⟨⟨Z723,Z4167,Z723,Z723⟩,Z1819,(R Z2588 u122 122),Z3759⟩,⟨Z968,(R u101 Z2000 101),Z2823,Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
