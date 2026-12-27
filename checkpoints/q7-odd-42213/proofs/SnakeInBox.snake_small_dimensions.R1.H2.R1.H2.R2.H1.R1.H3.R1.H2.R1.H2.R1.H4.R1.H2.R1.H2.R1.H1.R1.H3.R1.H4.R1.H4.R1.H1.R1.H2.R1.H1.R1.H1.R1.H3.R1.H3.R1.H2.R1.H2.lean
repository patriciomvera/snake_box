import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2755658 : Store4 := (node (node (node (node (node (lf 286725) (lf 4228243495) (lf 134705007239381) (lf 3309885)) (node (lf 6493974569610265067656) (lf 101717107859607) (lf 53332555735073) (lf 1597475)) (node (lf 119309428072601) (lf 12953575599) (lf 68726792429645) (lf 16107724912)) (node (lf 125906229502117) (lf 1794253) (lf 68726792364093) (lf 125906229502117))) (node (node (lf 13221601413) (lf 62125695672361) (lf 123709622493337) (lf 3178833)) (node (lf 29138736029715) (lf 106115288604825) (lf 57181383196708) (lf 116559507521576)) (node (lf 14832279693) (lf 106115691421873) (lf 1957999) (lf 14227955796)) (node (lf 127005875364007) (lf 13758931085) (lf 17249067247) (lf 127005875364007))) (node (node (lf 7305658333200028598407) (lf 106114751733905) (lf 68725718556749) (lf 12214992912)) (node (lf 99516071190661) (lf 1548349) (lf 128108608413863) (lf 131953475846196)) (node (lf 53330676293657) (lf 1728707) (lf 132507192074417) (lf 15772418144)) (node (lf 128105521225897) (lf 53331750412361) (lf 1157564759124345056) (lf 128105521225897))) (node (node (lf 92919001391241) (lf 33538661720085) (lf 17114603739) (lf 13087473688)) (node (lf 118207768879239) (lf 12953559213) (lf 62129453998121) (lf 13087801408)) (node (lf 106113677861009) (lf 127008023109831) (lf 1728691) (lf 2081003)) (node (lf 128655344124076) (lf 1080987069898653840) (lf 3277077) (lf 128655344124076)))) (node (node (node (lf 1204357) (lf 12819243183) (lf 8117540287063797563540) (lf 3277119)) (node (lf 7674638256168252850312) (lf 828762948696850582) (lf 53332488618016) (lf 15033172003)) (node (lf 7969822190145161576596) (lf 140200551866551) (lf 139104396091621) (lf 1753160)) (node (lf 1026919682631073957) (lf 1053962173398220994) (lf 68726725247036) (lf 1026919682631073957))) (node (node (lf 1105927) (lf 62126769446929) (lf 123159866671256) (lf 3293533)) (node (lf 46730922074117) (lf 864792845361676440) (lf 130307766132933) (lf 11275165736)) (node (lf 990895282853200012) (lf 141300197728441) (lf 140203907735727) (lf 17047388244)) (node (lf 1035923583082487942) (lf 8707854109071898083468) (lf 17114718399) (lf 1035923583082487942))) (node (node (lf 22541666164741) (lf 8855301943827497320616) (lf 14832853205) (lf 116557896908816)) (node (lf 14295408773) (lf 68723839311917) (lf 1044962122311188646) (lf 1597622)) (node (lf 1581217) (lf 46734143692805) (lf 9445818464107209818288) (lf 15301697636)) (node (lf 8560118005452542083208) (lf 62128917192777) (lf 3162371) (lf 8560118005452542083208))) (node (node (lf 11611021453) (lf 32988905898004) (lf 1843415) (lf 123155503644696)) (node (lf 118209782145171) (lf 139100905971885) (lf 132506789404841) (lf 123158187999296)) (node (lf 319523) (lf 1035941177349128326) (lf 16980549813) (lf 319523)) (node (lf 7315267629) (lf 14698602707) (lf 3309863) (lf 7315267629)))) (node (node (node (lf 1597587) (lf 16040452263) (lf 9003002018649834291348) (lf 3227973)) (node (lf 10134659219) (lf 101717107974313) (lf 17248821409) (lf 16107044899)) (node (lf 1269907) (lf 17114325175) (lf 139104396091565) (lf 876616)) (node (lf 1368103) (lf 7315497029) (lf 139105067180253) (lf 1368103))) (node (node (lf 4765048839) (lf 106114751783057) (lf 14698569883) (lf 3309933)) (node (lf 99516071190675) (lf 12685107379) (lf 9003074085041039229124) (lf 12215287860)) (node (lf 1319063) (lf 7121298999747529801888) (lf 131407143362735) (lf 1753195)) (node (lf 468400752277372964) (lf 16040730831) (lf 141304359002305) (lf 468400752277372964))) (node (node (lf 40134926082057) (lf 12282405043) (lf 15101305045) (lf 15436218384)) (node (lf 1237015) (lf 12953559227) (lf 7584161893) (lf 15033876576)) (node (lf 15100813465) (lf 125908377247941) (lf 2007267) (lf 17047519332)) (node (lf 368675) (lf 101553901283135817486237712) (lf 3252619) (lf 368675))) (node (node (lf 9731956871) (lf 6936804533563976614036) (lf 17114554583) (lf 15771828248)) (node (lf 118209782145159) (lf 1564735) (lf 893035) (lf 15772155968)) (node (lf 55528894308389) (lf 468418346611163144) (lf 17114833147) (lf 55528894308389)) (node (lf 15906250925) (lf 51132995510293) (lf 3244331) (lf 15906250925)))) (node (node (node (lf 10000343173) (lf 1450033) (lf 972895731106496662) (lf 3162443)) (node (lf 12013756563) (lf 101717107875993) (lf 1876069) (lf 12215189544)) (node (lf 14698111123) (lf 35738289143856) (lf 130307497500845) (lf 2080840)) (node (lf 100616656707719) (lf 15906513101) (lf 9445872513900345000124) (lf 100616656707719))) (node (node (lf 13355835527) (lf 97318390276241) (lf 68725987057755) (lf 3187075)) (node (lf 117110136283283) (lf 16845889723) (lf 9003074083391570215076) (lf 14362771508)) (node (lf 855771900466610318) (lf 9445602264933327044768) (lf 508967238281003056) (lf 2080982)) (node (lf 128104447402149) (lf 13893165199) (lf 141304224686305) (lf 128104447402149))) (node (node (lf 92919001325703) (lf 12282388627) (lf 14832804045) (lf 10200834072)) (node (lf 10268893319) (lf 16980091067) (lf 7047258153) (lf 1925302)) (node (lf 15100813465) (lf 954875284410613892) (lf 2056403) (lf 2080998)) (node (lf 1433773) (lf 123709085556881) (lf 3350935) (lf 1433773))) (node (node (lf 13892722831) (lf 9002857884217955877012) (lf 1761487) (lf 11274616867)) (node (lf 13745371906056) (lf 140200686117051) (lf 2056427) (lf 1597512)) (node (lf 99517145063557) (lf 876623) (lf 17114816699) (lf 99517145063557)) (node (lf 15906349229) (lf 50583239688212) (lf 3178801) (lf 15906349229))))) (node (node (node (node (lf 286727) (lf 7449468967) (lf 119311307415701) (lf 3326269)) (node (lf 7674566190327676371080) (lf 105015642742935) (lf 6510313552) (lf 589859)) (node (lf 119309428007049) (lf 140200686117039) (lf 68726792429613) (lf 16913031292)) (node (lf 125905692565637) (lf 1695939) (lf 8389492828) (lf 125905692565637))) (node (node (lf 11074183301) (lf 35737416572945) (lf 123159866687700) (lf 3211601)) (node (lf 46730922074131) (lf 864792845495992488) (lf 59380406452260) (lf 14362673192)) (node (lf 846764701211852940) (lf 106115691421857) (lf 140203907735783) (lf 15772319828)) (node (lf 127005875298439) (lf 15906611405) (lf 17249067199) (lf 127005875298439))) (node (node (lf 1122313) (lf 132504104607913) (lf 12839492372788973043788) (lf 105562780467216)) (node (lf 117108257235077) (lf 68723839311931) (lf 131407143297191) (lf 138550545711156)) (node (lf 53330676293649) (lf 1859779) (lf 9445818464107210014928) (lf 131956428636256)) (node (lf 6789194545579406164104) (lf 62128917192783) (lf 1157564759124213952) (lf 6789194545579406164104))) (node (node (lf 756683911430455428) (lf 4026966052) (lf 1843419) (lf 10201137176)) (node (lf 118209782161559) (lf 139101174472877) (lf 7047028777) (lf 12885491776)) (node (lf 123708011454617) (lf 127007486173319) (lf 1126034062429536434) (lf 138554572243056)) (node (lf 1417261) (lf 14430150867) (lf 3277079) (lf 1417261)))) (node (node (node (lf 1597573) (lf 11879702671) (lf 9003002018649834406036) (lf 3350935)) (node (lf 7674638256168252833928) (lf 855785096552431766) (lf 15101304993) (lf 15301640227)) (node (lf 7969822186296669536392) (lf 17114325179) (lf 132507057823949) (lf 15033172040)) (node (lf 1026915284316102788) (lf 1679437) (lf 68726725247036) (lf 1026915284316102788))) (node (node (lf 1543626759) (lf 91882494649641645491191824) (lf 1810651) (lf 3318163)) (node (lf 46732801155093) (lf 1531963) (lf 130307766132901) (lf 131952670539816)) (node (lf 990895282450497676) (lf 141300197728433) (lf 132507191861423) (lf 15034138720)) (node (lf 1384489) (lf 5436465223) (lf 1153061709118554302) (lf 1384489))) (node (node (lf 22541666230281) (lf 8855234388183685070992) (lf 16980353243) (lf 14362476560)) (node (lf 14295670933) (lf 68723570810925) (lf 1071984270166769830) (lf 1491016)) (node (lf 1843361) (lf 55530236715013) (lf 9445818464106941382832) (lf 15772450916)) (node (lf 8560118009301034123400) (lf 53331750363153) (lf 3187075) (lf 8560118009301034123400))) (node (node (lf 13758505101) (lf 103915996995749) (lf 17114603727) (lf 125354526933016)) (node (lf 12282159239) (lf 16980091061) (lf 132506789388457) (lf 125357211287616)) (node (lf 1351717) (lf 44535120437257) (lf 16443547861) (lf 1351717)) (node (lf 7315365933) (lf 14430134419) (lf 3326247) (lf 7315365933)))) (node (node (node (lf 106662426886276) (lf 12819226767) (lf 14564384967) (lf 3342661)) (node (lf 14161191059) (lf 101717107974297) (lf 141302345474265) (lf 16912449571)) (node (lf 1532059) (lf 9371810785588751548590) (lf 132507057627309) (lf 1925192)) (node (lf 1324083581831888902) (lf 7315628109) (lf 139105067180221) (lf 1324083581831888902))) (node (node (lf 10134560903) (lf 132504104607919) (lf 16846119067) (lf 3342701)) (node (lf 117108257235091) (lf 12685107355) (lf 9003074085041039229092) (lf 13087703092)) (node (lf 1564833) (lf 9445602264933595545776) (lf 9372026984762365821102) (lf 1925334)) (node (lf 468396903785332744) (lf 14027448463) (lf 141304358904033) (lf 468396903785332744))) (node (node (lf 79791760533807327459983364) (lf 12550840499) (lf 139103322218701) (lf 131951059927056)) (node (lf 152833659912198) (lf 139101174472891) (lf 62129454227529) (lf 15302312036)) (node (lf 12953329809) (lf 117111747289221) (lf 2007251) (lf 1884267)) (node (lf 876589) (lf 101553901350691461298487312) (lf 3260675) (lf 876589))) (node (node (lf 96216999387271) (lf 9002857885867424759972) (lf 1794263) (lf 131951596797976)) (node (lf 1253401) (lf 174826577149998) (lf 909419) (lf 131954281152576)) (node (lf 55528088969221) (lf 468418346611146760) (lf 16980599003) (lf 55528088969221)) (node (lf 12684992677) (lf 6174711876) (lf 3260715) (lf 12684992677)))) (node (node (node (lf 11074084997) (lf 35737416622121) (lf 123709622509781) (lf 3195211)) (node (lf 14161240211) (lf 106115288703145) (lf 59930162274341) (lf 105564391079976)) (node (lf 10403094669) (lf 35738289143840) (lf 8855504637150434525356) (lf 14363033684)) (node (lf 127005875314855) (lf 14027432077) (lf 9445872513899808129212) (lf 127005875314855))) (node (node (lf 11208417415) (lf 132503030833321) (lf 68725718605909) (lf 3219847)) (node (lf 10268876933) (lf 12550824091) (lf 9003074085041038983332) (lf 123157382692916)) (node (lf 1318945) (lf 9445602263833815416992) (lf 508967238012370992) (lf 125359358771296)) (node (lf 97318121824393) (lf 1958095) (lf 141304224686273) (lf 97318121824393))) (node (node (lf 84122371432581) (lf 12550824083) (lf 16980353237) (lf 92369177608216)) (node (lf 12282175639) (lf 106115557138605) (lf 57731139051561) (lf 16107618416)) (node (lf 12953329809) (lf 1026932878448541828) (lf 2056371) (lf 16107044971)) (node (lf 1532077) (lf 132505178579089) (lf 3211529) (lf 1532077))) (node (node (lf 11745222791) (lf 9002857885867424645268) (lf 2089175) (lf 12080021539)) (node (lf 17593863946248) (lf 106115691372719) (lf 1941613) (lf 14228676692)) (node (lf 125906229469349) (lf 1486246157188972620) (lf 16846119099) (lf 125906229469349)) (node (lf 15906218125) (lf 119311307530437) (lf 3260721) (lf 15906218125))))) (node (node (node (node (lf 1161947396767268868) (lf 7449600047) (lf 134705007206597) (lf 3162431)) (node (lf 7674638247921714299016) (lf 855785096552530086) (lf 6510313504) (lf 14227767331)) (node (lf 6789122479188201341064) (lf 17114341567) (lf 110016382146554406048989228) (lf 2080963)) (node (lf 125906229436549) (lf 1794255) (lf 8389492796) (lf 125906229436549))) (node (node (lf 13221666949) (lf 62126769446953) (lf 119311374647448) (lf 3260753)) (node (lf 46732801122323) (lf 833265998702641304) (lf 486445941139210276) (lf 125355600674856)) (node (lf 990879889287708812) (lf 106115557171377) (lf 132507192058063) (lf 131955623329876)) (node (lf 819750800968704134) (lf 14832738445) (lf 17114816751) (lf 819750800968704134))) (node (node (lf 22541666164743) (lf 132503030800529) (lf 139103322218715) (lf 13087408144)) (node (lf 117110136316053) (lf 68723570860085) (lf 1071984270166999238) (lf 17047126068)) (node (lf 1319065) (lf 1613893) (lf 9445818464107210014896) (lf 138553498501216)) (node (lf 8560118009301034123428) (lf 53331750412305) (lf 1157564758318907584) (lf 8560118009301034123428))) (node (node (lf 1207006484530044932) (lf 4026966036) (lf 15101255887) (lf 116558433779736)) (node (lf 12282159251) (lf 16980123837) (lf 132506789404901) (lf 116561118134336)) (node (lf 123708011454609) (lf 127008023044231) (lf 16980549861) (lf 17047617648)) (node (lf 3288703013) (lf 14698586323) (lf 3211559) (lf 3288703013)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 9002984002601856041108) (lf 3178821)) (node (lf 1204243) (lf 855784546461073558) (lf 17248821465) (lf 1884195)) (node (lf 7969822190145161576584) (lf 12819292335) (lf 132507057823917) (lf 15301640264)) (node (lf 1026919682362613892) (lf 6241787981) (lf 141304224768221) (lf 1026919682362613892))) (node (node (lf 2617434119) (lf 106114751783081) (lf 16846135515) (lf 3178861)) (node (lf 10182981059645083369476) (lf 4228358203) (lf 128108474179749) (lf 138549740404776)) (node (lf 990895282853150860) (lf 141300197695665) (lf 140203773452495) (lf 15302574180)) (node (lf 26940786663433) (lf 14027448519) (lf 141304359002353) (lf 26940786663433))) (node (node (lf 40133852274697) (lf 8855301943827497287824) (lf 123709890928845) (lf 123154966773776)) (node (lf 117110136283269) (lf 11658900734477227950124) (lf 1071983720075411622) (lf 14228570196)) (node (lf 10805780625) (lf 11953868503918762827780) (lf 9445818463007429755056) (lf 131956697071716)) (node (lf 8560118009301034107016) (lf 62127843385361) (lf 3195139) (lf 8560118009301034107016))) (node (node (lf 13758472325) (lf 103916265447589) (lf 1843407) (lf 15436283928)) (node (lf 14429642887) (lf 16980091053) (lf 128108541542568) (lf 15436611648)) (node (lf 29140078370853) (lf 468418346611163204) (lf 16443547829) (lf 29140078370853)) (node (lf 11879686309) (lf 8043744303020015894674) (lf 3162411) (lf 11879686309)))) (node (node (node (lf 4630683653) (lf 16040583343) (lf 14564384919) (lf 3211591)) (node (lf 12013723795) (lf 106115288719529) (lf 9445746396616225063072) (lf 2080803)) (node (lf 1794203) (lf 1581121) (lf 139104127590605) (lf 16107044936)) (node (lf 100617059377319) (lf 14027432133) (lf 9445872513900345131228) (lf 100617059377319))) (node (node (lf 11208302727) (lf 132503030849681) (lf 1810525) (lf 3285391)) (node (lf 12147925139) (lf 16845873339) (lf 8707908163813707907236) (lf 12080185396)) (node (lf 1269911) (lf 9445602264933595545760) (lf 1974385) (lf 16107880560)) (node (lf 468400752277372936) (lf 1695943) (lf 141304358904001) (lf 468400752277372936))) (node (node (lf 84122371432583) (lf 12148170899) (lf 16980386013) (lf 138548129792016)) (node (lf 100615582834835) (lf 12685107381) (lf 62129454227497) (lf 1884342)) (node (lf 10805780625) (lf 125907840311429) (lf 2007219) (lf 16108011632)) (node (lf 876591) (lf 132505178595473) (lf 3293443) (lf 876591))) (node (node (lf 113809185431687) (lf 9002857885867424759956) (lf 2089179) (lf 138548666662936)) (node (lf 18143619751945) (lf 106115691405495) (lf 1941739) (lf 138551351017536)) (node (lf 99517413531813) (lf 745549) (lf 16980598971) (lf 99517413531813)) (node (lf 11611185293) (lf 6174711828) (lf 3309867) (lf 11611185293)))) (node (node (node (lf 13221568645) (lf 62125695688745) (lf 119311441764505) (lf 3244363)) (node (lf 7748434236364146507923) (lf 106115288703129) (lf 59380608049220) (lf 13087604776)) (node (lf 12684845205) (lf 35738289045536) (lf 9298240007368015970476) (lf 123159530176596)) (node (lf 127004935774343) (lf 14832738501) (lf 9335178535360133824700) (lf 127004935774343))) (node (node (lf 13355901063) (lf 106114751766673) (lf 68725987057749) (lf 83572547584016)) (node (lf 12147957909) (lf 16845856923) (lf 131407277777095) (lf 125356405981236)) (node (lf 35736342700049) (lf 1614019) (lf 508966138500743216) (lf 15436873824)) (node (lf 101716168335497) (lf 16040714383) (lf 141304224555201) (lf 101716168335497))) (node (node (lf 92918464454789) (lf 837769598330101906) (lf 16980353229) (lf 12215058456)) (node (lf 14429659287) (lf 12953559221) (lf 7584161865) (lf 16912924796)) (node (lf 15100813457) (lf 1630279) (lf 1859795) (lf 16912449643)) (node (lf 1925293) (lf 1080987069898670284) (lf 3260685) (lf 1925293))) (node (node (lf 2951623176328392572936) (lf 105015777091751) (lf 2089167) (lf 1490979)) (node (lf 17593863929864) (lf 12953575607) (lf 68727060930661) (lf 1753283)) (node (lf 125905424130181) (lf 1695949) (lf 9372081034554964132026) (lf 125905424130181)) (node (lf 8707709976289488437388) (lf 117112149942421) (lf 3178813) (lf 8707709976289488437388))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 9003002018649834406084) (lf 3211583)) (node (lf 7674638256168252850316) (lf 855785096552530070) (lf 6510215200) (lf 1753123)) (node (lf 7969714099905612644488) (lf 12819325111) (lf 110016824881924623630434348) (lf 14227767368)) (node (lf 810742502202318980) (lf 1794243) (lf 8389361724) (lf 810742502202318980))) (node (node (lf 13221798021) (lf 62125695639569) (lf 123159866687640) (lf 3244381)) (node (lf 29138736029701) (lf 864792845495894168) (lf 125909316706469) (lf 15436415016)) (node (lf 990895282853200020) (lf 106115557171361) (lf 132507192058031) (lf 138552693194836)) (node (lf 1035927981531660455) (lf 15906480269) (lf 140204578824383) (lf 1035927981531660455))) (node (node (lf 40133852209159) (lf 132504104607889) (lf 139103053766869) (lf 9664266256)) (node (lf 12147925125) (lf 68723839311925) (lf 1071984270166999206) (lf 12886392896)) (node (lf 1319057) (lf 55531042054213) (lf 8892402629997261095088) (lf 17047486560)) (node (lf 8560081976655523119240) (lf 62128917192781) (lf 1157563658807279808) (lf 8560081976655523119240))) (node (node (lf 9731940485) (lf 3557064724) (lf 17114603735) (lf 14362542104)) (node (lf 14429642899) (lf 12685058221) (lf 128108608659625) (lf 14362869824)) (node (lf 303139) (lf 963883583311200390) (lf 16980549845) (lf 17047715964)) (node (lf 4094042157) (lf 14295916691) (lf 3227943) (lf 4094042157)))) (node (node (node (lf 1597575) (lf 12819226791) (lf 9003002017000365523092) (lf 3195205)) (node (lf 1543675923) (lf 106115288719541) (lf 17248821457) (lf 1925155)) (node (lf 7969822190145161560200) (lf 140200551833775) (lf 139104396091597) (lf 1884232)) (node (lf 1026919682631049348) (lf 6241755205) (lf 141304224768189) (lf 1026919682631049348))) (node (node (lf 4764917767) (lf 132503030849705) (lf 2056411) (lf 3195245)) (node (lf 10268876947) (lf 12819341499) (lf 130307497435301) (lf 17047027752)) (node (lf 1319067) (lf 141300197695649) (lf 140203773452463) (lf 1884374)) (node (lf 26940786647049) (lf 1712335) (lf 141304359002337) (lf 26940786647049))) (node (node (lf 40134926016521) (lf 8855301943827363070096) (lf 139103322218709) (lf 125353990062096)) (node (lf 7822230218758660702340) (lf 106115557187765) (lf 1908841) (lf 1753270)) (node (lf 12953329817) (lf 11953940561512800755716) (lf 2056437) (lf 138553766936676)) (node (lf 385069) (lf 62128917192721) (lf 3227907) (lf 385069))) (node (node (lf 918828891648401540) (lf 101716973625493) (lf 2089185) (lf 10201423896)) (node (lf 14429905047) (lf 9298023808194401697964) (lf 131957033582760) (lf 12885778496)) (node (lf 55528357437477) (lf 468414498119122952) (lf 16443416757) (lf 55528357437477)) (node (lf 12685025453) (lf 1744981) (lf 3195179) (lf 12685025453)))) (node (node (node (lf 9463472261) (lf 8781505959783715618958) (lf 14430036119) (lf 3227975)) (node (lf 14161207443) (lf 106115288719513) (lf 15504023779) (lf 98967321215016)) (node (lf 12550627475) (lf 35738221944865) (lf 139104127590573) (lf 16912449608)) (node (lf 127005338443943) (lf 14832771277) (lf 9445872513900345131196) (lf 127005338443943))) (node (node (lf 13355786375) (lf 106114751766697) (lf 53332555817045) (lf 3252619)) (node (lf 14295408787) (lf 12819325083) (lf 9003056068993060733092) (lf 116560312827956)) (node (lf 1269903) (lf 9445602264933595480224) (lf 508967238281003088) (lf 16913186940)) (node (lf 468400752277356552) (lf 16040714439) (lf 141304358772929) (lf 468400752277356552))) (node (node (lf 92918464454791) (lf 12550856883) (lf 139103053717709) (lf 17046831120)) (node (lf 118207768879251) (lf 139100906021045) (lf 7047258185) (lf 1491051)) (node (lf 12953329817) (lf 125908377182341) (lf 2056419) (lf 16913318012)) (node (lf 10994736881380318609442) (lf 132506252353741) (lf 3326211) (lf 10994736881380318609442))) (node (node (lf 11745239183) (lf 9002839869819446395028) (lf 17114521807) (lf 17046896664)) (node (lf 17593863946260) (lf 12953575611) (lf 1958123) (lf 17047224384)) (node (lf 125905692598437) (lf 745551) (lf 17114816731) (lf 125905692598437)) (node (lf 15906218149) (lf 5704810516) (lf 3326251) (lf 15906218149)))) (node (node (node (lf 11074117765) (lf 35737416605737) (lf 123709622509721) (lf 3342667)) (node (lf 1220629) (lf 101716973658265) (lf 59380608049188) (lf 11274879016)) (node (lf 12684845197) (lf 35738154827808) (lf 9298226494919463764140) (lf 125358553464916)) (node (lf 100617059360903) (lf 15906480325) (lf 9445872510601273245884) (lf 100617059360903))) (node (node (lf 13356032135) (lf 132504104607917) (lf 68725987057741) (lf 9663963152)) (node (lf 14295441557) (lf 9224227824150620029082) (lf 131407277777063) (lf 12080472116)) (node (lf 53328528744465) (lf 1630403) (lf 141303419363565) (lf 15033262176)) (node (lf 101716168319113) (lf 1712209) (lf 141303419248833) (lf 101716168319113))) (node (node (lf 92919001325701) (lf 1482805) (lf 15101288663) (lf 105563317338136)) (node (lf 100615582834823) (lf 139101174472885) (lf 7584161833) (lf 2080950)) (node (lf 15101075617) (lf 179225630400518) (lf 1859763) (lf 2080875)) (node (lf 1532079) (lf 1080987069898670224) (lf 3178773) (lf 1532079))) (node (node (lf 97316511015053) (lf 105015777091735) (lf 1843297) (lf 12885426211)) (node (lf 119309428007061) (lf 140200686117047) (lf 62129722662957) (lf 15033983072)) (node (lf 99517413499013) (lf 1679555) (lf 2072701) (lf 99517413499013)) (node (lf 3288719399) (lf 121510599237829) (lf 3277117) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9c6138855504f5 0x1da6063817f05ce 0x9c23b5c251050d 0x7823b6c0c702f2) (w 0x125217cc2f90606 0xe84037476f8b6e 0x167c2a7859a8ee3 0x167e05582648b37)) (q (w 0x1dce16e829d04e9 0x12d625a85510975 0x6ee0de81bb0661 0xd6a0dec55f098d) (w 0x101c2058509004a 0xf942b385730b2a 0x10442a984088977 0x10462ac840a8813))) (q (q (w 0x16523bac5670b2a 0xc4a3bbc5670ae2 0x48a189c25b04b2 0x7823bcc111016a) (w 0x4323bdc2f70602 0x16c42cc477d829e 0x314205477f8ae2 0x1e0e2b885988f03)) (q (w 0x1c223c2c151020d 0xa2a3c3c70b083e 0xc4414347898622 0x1a6c14c86c68f17) (w 0xa5c15086988f1b 0x197a3c6c78d0f1f 0x1e3432e865b052a 0x1e462b885968f1b)))) (q (q (q (w 0x1e0a3c0c56f0f01 0x8dc0f047938b5e 0x10d427d859c8f2b 0x1e66284859a8f2f) (w 0x1e6e2aa855b0b2d 0x1ca23cec5670d6d 0x1e723cfc6c5018a 0x664144479d8ad2)) (q (w 0x1e8e12a82748f43 0x9c23d2c2430665 0xb7c2cc47a782ea 0x17642fb47a98ad2) (w 0xf8c20545f783ae 0x1eb617f83348f57 0x41a3d7c57503c1 0x159c20547b1828a))) (q (q (w 0xa6435847b388b6 0xa4c34c46b18d2e 0x78214fc6b1053e 0x143c2cd469983da) (w 0x44404e46b188ba 0x9d23dbc2590f6b 0x32c2b387b985d6 0x1ef60ca828a8f77)) (q (w 0x159c06582510f71 0xc2618481e08f7f 0xa1a335c4fd0cd5 0x13ec2cd47c185fa) (w 0x1f162b082888f87 0x1e4a2fac5f503ad 0x16523e3c567089e 0x90c19c47c98aaa))))) (q (q (q (q (w 0x9442b487b88f97 0x55c172833a8f73 0x16362c685628f9b 0x6c22bdc57b0ac5) (w 0xd141b647cf82d6 0x1f46027863c86db 0x12c425b81f70a39 0x1f5617481e08fa7)) (q (w 0x1f523ebc435081d 0x13ec2c247d585ae 0x1f6e28a84b28fb3 0x7823eec06b0105) (w 0x175a16cc2d905da 0x95404e45d78bb2 0xc1c0f981e08bb3 0x9443b5827704ea))) (q (q (w 0x1f8612b85628fbf 0x7823d1c0b50f45 0x15cc2b147e384ae 0x1f9e0b582668fcb) (w 0x1fa60b884db0941 0x12223f5c2f50669 0x144c1c447ed8792 0xcfc2a58545075a)) (q (w 0x152c0f885428fdf 0x1fce2bc81e08fe3 0x1dea3fac4e10369 0x52419d833905c2) (w 0x1fe61e784868fef 0x123fdc34707e5 0xcca2e7c5d10b9e 0xcda2e8c20f040e)))) (q (q (q (w 0xdba3fec20f040e 0x12c07d47ff89b6 0x15ee1f4857a9003 0x1af23ffc0510ffd) (w 0x161a35ec6b5068e 0x34407b4803858e 0x1b4c1a386ca900b 0x6843f18286900f)) (q (w 0x202e12882729013 0x202412b82b90ac5 0x782406c1a103c2 0x13841b8480f832e) (w 0x204e02888118792 0x202a40ac1130251 0xf2c24448178302 0x17c62f881d69033))) (q (q (w 0x78230ec61d06f5 0xb540f0481b859e 0x156c13c481d85ce 0x20860f98274903f) (w 0x972411c0ab04cd 0x4dc04040998132 0xf241e78646826f 0x209628b84b284bb)) (q (w 0x12413c34507ed 0xcc22e4c5cb0b92 0x13e43f945cb85fa 0x208e0b388228fe7) (w 0x192a414c5710b55 0x51c096482b82a6 0x20be1ab84b6905b 0x3f2418c4fd0b05)))))) (q (q (q (q (q (w 0x136c0d94833814e 0x524198483582e2 0x20e60888126906f 0x102241dc069010d) (w 0x14441a483d86ae 0x210605b87b4907f 0x204044806b07b9 0x102a422c1551087)) (q (w 0x454093484788b6 0x212e04f83f49093 0xaf615e82bb0ac5 0xc7a159c2b305dd) (w 0xb6c40d42ef8446 0x21361a284089037 0x213e2a583990a89 0x6d23fac0510fe9))) (q (q (w 0x7b4139485180a2 0x214e0f885970ab6 0x78242ac0690259 0xfac20c48578a5e) (w 0x12fc2a6485981d2 0x12c323485b8a92 0xb840f0485d80a2 0x18ec30742d185a2)) (q (w 0x94c0c582728c1f 0xfc14441db83b6 0x5ac138485f807a 0x218e1db853290c3) (w 0xce2432c497098d 0xbec16848678466 0x1faa434c3390676 0x8fc11981e105a2)))) (q (q (q (w 0x8fc3bd47eb90d2 0x6a2434c3350676 0xa14143820701be 0x21b627e858490d7) (w 0xa12437c35d0999 0x21c617f85ab097e 0xa22439c4fd0949 0x9c243ac19101a2)) (q (w 0xf341b94877817a 0xbec11f81e090f3 0x21ee19a833b05ea 0xafa43ec2f503c1) (w 0xbfc142487f8226 0x6400d82709103 0x221604f88609107 0x1c3a443c113024d))) (q (q (w 0x82434c488989c6 0x9d413d82530d33 0x314206427b8676 0x223626684ee9117) (w 0x222a447c34506e5 0x1252445c56f07c6 0x175c00248918732 0x125c27284c88baf)) (q (w 0x22560f884b89127 0x14f244bc04f06e5 0x68c1444899879a 0xc2618783089137) (w 0x22762b6818504ed 0x16ac44fc2110509 0xa22450c571061e 0x83e128876b041e))))) (q (q (q (q (w 0x2182410c82104ed 0xad42b148618582 0x2296103828a9147 0x4b2453c3090ed5) (w 0x7b412448a9803e 0x1f7e10787de9157 0x1f52456c2ff0ed5 0x16aa450c2511142)) (q (w 0x89c39248af8fe6 0x113c20548b18c92 0xb8c16981e09167 0x22d41068828916b) (w 0x22de2ad85aa841b 0xce245cc4970989 0xa2a452c2fb114a 0x36c3c548bb85fa))) (q (q (w 0x8fc19d48bd84a2 0x13d42cb48bf85b6 0xcd413a827b0ab6 0xd1c3a7427b85be) (w 0x7d40c548c18e2e 0x843b848c3803e 0x13e627c857c8ee3 0xd9a1b4c33f06d1)) (q (w 0xd041f64367867e 0xd6619e835887db 0x14ca1adc33d06b5 0x13d428d453389ee) (w 0x147627a851c8a37 0x26227ac4f50a3d 0xa3c45640998576 0x147e14988bc8577)))) (q (q (q (w 0x218a2bec41d1115 0x2f43b9486389ee 0x141e27885068ee7 0x64a282c4f10a09) (w 0x15943ed419382d2 0x20962b288248fb7 0x214a417c56b105d 0x7743f7485385d2)) (q (w 0x12ee1c384ba83bb 0x12106c32b0419 0x1734002432b8baa 0x162e980048b9b) (w 0x75a2e9c5ed03ad 0x17cc0eb45d58bde 0x17b630c837a83af 0xdea2f7c61b06f5))) (q (q (w 0x18e4302437b8c3e 0x174e31c85d28be7 0x18ba2f6c6390bd9 0x18ec2e646058c76) (w 0x175631d85d48b9b 0x179a2f7c63b0bdd 0x18dc30845e78c6e 0x185e31b86168c23)) (q (w 0x17ea2eec6350bb9 0x18d431245fb8c6a 0x1631a80048c33 0x18a20ebc63503ad) (w 0x18ac195461b8c56 0x17ae30585ea8657 0x4a301c60b0c05 0xd0400943838706))))))) (q (q (q (q (q (q (w 0xcf619e80128683 0x4a305c6810025 0xd0c009433f867e 0xdfe1bf80128687) (w 0x4a1c3c3870025 0x1be4009461f8d3a 0x18a637d80128c4b 0x4a315c6e10025)) (q (w 0x1c14009462f8e06 0x18de38080128c6b 0x4a31cc6fd0025 0x1984009463b8d92) (w 0x1a0637f80128cc3 0x4a34ec6b30025 0x441c440138c8a 0x2e00583888023))) (q (q (w 0x214a007c00f0711 0x202414543898ad2 0x12ee1c084ba8c8b 0x99a106c3210419) (w 0x5c4252432182e2 0x1b260b882628d67 0x1b8627184d90e19 0x1be606f80d50679)) (q (w 0x166237dc19b0991 0x1bfe28d86fd83f2 0x102c204839f0ab2 0x1c0622787750ace) (w 0x1512381c309050d 0x1c62382c4e90a46 0x1d423bac751068e 0x1c923f7c71909ae)))) (q (q (q (w 0xd02404c71f09a2 0x1652429c7c50332 0xf9c19e46ff8dfe 0x1d3c26b87169117) (w 0x226626e8898915b 0x131c28681970fe5 0x125c29187050b56 0x66c263419789d6)) (q (w 0x22f627584970a46 0x2316113804b036d 0x22d410683030671 0x8c411e887c841b) (w 0xce2181c33b066a 0x22d4118887d85f6 0xd1420748c78606 0x83610683349193))) (q (q (w 0x2023f6c1410fd9 0x9ca109c2090426 0x76c12988cb8046 0xcd41c4820903c2) (w 0x4b20edc27b0676 0xdca1c4c2711186 0x233e02888cd8792 0x166c2cc81f10f5d)) (q (w 0x13ec29085388f5f 0x1ca4468c7911052 0xc7c17882c111a7 0x15a40a08225063a) (w 0x76a46ac5351012 0x19220edc2df0ad2 0x4ec24483cf02a6 0x8c0fb818a91af))))) (q (q (q (q (w 0x16642ad827304ea 0x235c21a88d98b36 0x235437282df03b6 0x235639185690356) (w 0xa140b581910361 0xb3246bc2511016 0x1b3246dc5d30bfa 0xc7c17882c111ae)) (q (w 0x15a40a08225063a 0x8f411881e091bb 0x6dc021808a91bf 0x23860d5816b1186) (w 0x237437285b10e51 0x235629a880911aa 0x23761e183c706f5 0x9e428d855b0b39))) (q (q (w 0x4b4461806900d6 0xa3c36648e38ad2 0x239e46a86e511cb 0x23a600285e301a5) (w 0x1e5e24487970a79 0x23ae2ea860705e5 0x13fe27f816f093d 0x239c18a847b0b89)) (q (w 0x239e38d853508fe 0x15d4476c25310fd 0x23c619b88df11df 0x234a46ac8e511a9) (w 0x504112831d05e2 0x15a447388d50dca 0xc7a404c5351012 0xbac40448d3844a)))) (q (q (q (w 0x13c427985389013 0x5a40b381b091ab 0xfac073809c91cb 0x239e05a811104aa) (w 0x23ce32086d911bd 0x23a2002c0050bc5 0x6d405480a3005a 0x178e47280fd01f6)) (q (w 0x9540f080730c69 0x3a47ac76104a6 0x167431a857300ea 0x23d413c8121016a) (w 0x19c03580690a36 0x15a4470808b0112 0xa3c46b41218ec2 0x3bc3e048d785fa))) (q (q (w 0x1b7a3e0c251051e 0x23862d8856911ae 0x23ca2e5c13b0b95 0xcd419b828f11de) (w 0x3da477c13b027e 0x195a43ac1b110ea 0x1212479c76111e2 0x23de46e88f5886e)) (q (w 0x122429e84350f85 0x15a446888f291f3 0xbf418286de91a3 0x195a477c8ef11e7) (w 0x23442cc857102b6 0x175c05183f5086a 0x23dc2f18049008a 0x23bc47c83cf0ad2)))))) (q (q (q (q (q (w 0xa3c40548d191e6 0x239446a88d091df 0x234626f88e11012 0x504470c47b0dcd) (w 0x17a4100819291ef 0x28c24d832b0362 0x167421a83f507e6 0x9e22f4c53909f6)) (q (w 0x23f604f88fb82d6 0xbcc30388f50bdd 0xc7c2f482ad040a 0x11ec39686e7063a) (w 0xf1c2f18049008a 0x15c447b87970786 0x235447288d10ad2 0x1bda2f4c4df1012))) (q (q (w 0x10d442545ef8282 0x15a445587af04f2 0x3bc103828c9157 0xbc409088ab0e72) (w 0x1b7c18e814704a2 0x10c37b87610cae 0x23e41df83cf0bc6 0x11fc2f485c50bde)) (q (w 0x202426f85350356 0x7ec3b8412191a2 0x1674096840f11c6 0x17a62b4845b0196) (w 0x4ec29a81ab0ab6 0x230c13c45ef87c6 0x15a422d80cb025a 0x4ec0d585ef1157)))) (q (q (q (w 0x116c06588e28bdf 0x17a42ad88aa91a3 0x22ae468864a8bd3 0x6ac09d813f0bde) (w 0x5cc1a645ef8a6a 0x17a2468c49d093e 0x17a60d5853507c6 0x27c43a48e38242)) (q (w 0xa3c405827502d6 0x54c46b864090eb 0x21d6128887491af 0x121c1e788d711c5) (w 0x137c2b481210bde 0x238e0a3864291af 0xe7c13c802706b5 0x16642cd840f0ab6))) (q (q (w 0xf8c2b4845b0196 0x14d423f85c511eb 0x167246bc8d70242 0x11ec46b48f788b6) (w 0x22ac0a3864a91af 0x2406028870891ff 0x202c0b58903836e 0x235c26f86cf0ad2)) (q (w 0x23fe1e788fe920b 0x6ac23f85c511f2 0x1b3c482828f0a6a 0x137c09085ef11ae) (w 0x15c447f879691f3 0x6ac2f788d711f2 0x4842b484df0a6a 0x17be1d185988243))))) (q (q (q (q (w 0x2c00780110c55 0x6dc24d853c8c57 0x126e02883c906e6 0xdca090c2eb0241) (w 0x18d23cbc051068e 0x235e3b0800b001e 0xcc247cc305066d 0x1f0436948ff851e)) (q (w 0x172a483c6eb120b 0x23fa2e5c6cf051e 0x201c46748ff85fa 0x201e10c88ff0d96) (w 0x233e37587970dc5 0x201c46783c90dc5 0x1902403c4df044a 0x89c467c1530f82))) (q (q (w 0x89411388e29213 0x201e40388e39212 0x242627884f30a6d 0x242e0b3849f0d15) (w 0x201e40488070241 0x1b9c10c88ff0d9d 0x1b9c3258153044a 0x4841128227100e)) (q (w 0x14407d480785d6 0x1f5e04f87d69013 0xdcc07e8489068a 0x1bda47fc0510792) (w 0x17a4455490d88f6 0x48411385350356 0x3c431a45e9900e 0x238c41586e6900f)))) (q (q (q (w 0x48411282270bd2 0x16143ae412185d6 0xbf419c45e989e2 0x238e21e85829157) (w 0x1b74369890f89fa 0xcc417f85c09223 0xa3c46789138676 0x89c29a847f1222)) (q (w 0x244a488c1210432 0x22c4366828f02b6 0x86429a847f1222 0x1b92458c2dd0242) (w 0x22c437a86eb121e 0x241a458c121044a 0x1f0436e4911921e 0x235446e8486922b))) (q (q (w 0x484488891491bb 0x126c3834911862a 0x137c45889110e3e 0x180c27f82cc9223) (w 0x97c242843711ba 0x50418f831d055a 0x1baa21bc74f0dea 0x10f42428141121e)) (q (w 0x10e446e4437886e 0xb2410285f70b06 0xc7c18e85390586 0x1c7c37284fd0282) (w 0x235448884370e4e 0x137c09088b111ca 0x89448a86f4840b 0x103c1a2849c886f)))))))) (q (q (q (q (q (q (q (w 0x13fe1f1856f0196 0x841ad45f789fa 0x32c096840f0742 0x10d42fb46038ade) (w 0x137c21b84fd0b06 0x17de1128906886f 0x17da458c8ff0e19 0x10de1028121086e)) (q (w 0x17de3a7849b0e2d 0x6dc25280490699 0x17b430688d091bb 0xf0c1e385830872) (w 0x235427e849b0a7a 0x22c40a089068787 0xf8c21b85f70786 0x48410283ef0ade))) (q (q (w 0x1584301420589be 0x56c09688c304f2 0x1c6c2b780cb05ba 0x1b9c2c18435087a) (w 0x6ac11382250c96 0xf0a1e3c72d09fa 0x1cb439b83c7121e 0x48609084df040a)) (q (w 0x8aa102c5b10f21 0xa9a0eac1d303aa 0xa9e138827904a2 0x11407d802d0365) (w 0xf1e0a488f88787 0x1240d944378b6a 0x14443bd83368937 0x22c62da88f88bef)))) (q (q (q (w 0x8ae11585d30bf1 0x141a2fcc5ed0c41 0xa3c13a41e983d2 0x177c056462184a2) (w 0x5407e48f98b92 0x243e0d087d491ff 0x1294069834b0009 0x3ec07e808f0786)) (q (w 0x243c3ac400580a2 0x8443ea40d38ec2 0x3a4317421189ee 0x22c436d434b81e2) (w 0xb74198828f0dbe 0x5cc0d9462f91e6 0x243e27885829163 0x24460b481670365))) (q (q (w 0x1a0a48ac2c30b0d 0x160a48bc91100a2 0x5ac15345018a02 0x4ec317890c9233) (w 0x484242891b8282 0x2a407e491d8432 0x12447f491f8092 0x3ec04785d691ff)) (q (w 0x24860d7817301fa 0x248e2b482df0c41 0x1d9a492c13b0c5d 0x1440d9492788f6) (w 0x1724490849a9253 0x202a24dc62d0c66 0x18ce147856905be 0xdd61bb837507a1))))) (q (q (q (q (w 0x2c00780110c75 0x1e4421583a308ee 0x1b642b482df0efe 0x1b6636e86c70dbe) (w 0x1b7436385bb0db5 0xe3c1c984a49243 0xe4e0518442871f 0x1272495c0ef0519)) (q (w 0x1dea468c8d107e2 0x17dc2cd492d8a22 0x24be2ad85988bef 0x16c4379493184f2) (w 0x16ec3b249338b5a 0x1d9a499c9330dee 0x24cc3b186f50b6a 0xa3c16e82709267))) (q (q (w 0x1b643e0890c926b 0x15a449846d99266 0x184431384429263 0x1b62308c3f1069a) (w 0x7a446846278242 0xf44311860f0c0a 0x1b7c2d686da8c1f 0xa3423d80d28c47)) (q (w 0xc6c178862304a2 0xc542b482a70582 0x1b661f1840e8c47 0x11ec36f48d18ade) (w 0x34c1088828926f 0xb0418d82f1051a 0x24dc49382511262 0x188c49340d381a2)))) (q (q (q (w 0x3cc069809f01a2 0x247421a81210356 0x3ec07e809f02d6 0x34e3138141035e) (w 0x121a1c6c38d090d 0x14407b838f0c1e 0x186c1c9460f81f6 0x12940f486310936)) (q (w 0x6b430783770c22 0x3ec07b80510092 0x64a0d6c38f0786 0x3f404785cd0bca) (w 0x16b438a41e98366 0x1c621bbc7170e32 0x844146439388f6 0xb0418d82f11052))) (q (q (w 0x15a438c85710b32 0x24dc1288377124e 0xf0c21a81e900a2 0x88c10d81ad01a2) (w 0x23fc25041ad8282 0x48406981ad03d3 0x34e3138141123a 0x16b42b884fb0b29)) (q (w 0x1a54348890b0ad2 0x10d409080d30d26 0x1441b840d3923a 0x23c0f488f8835b) (w 0x13c424f421181fa 0x140c0f3858486ef 0xf8c06588c883cf 0x1a14250849b8ade)))))) (q (q (q (q (q (w 0x86448d450382ce 0x1d7c15d86d68c1f 0xf141e585ed0dc6 0xaec365407d80fa) (w 0xdc21e2c6e30e32 0x7542f683c50782 0x17742fd806500fa 0x177c2f0802f0056)) (q (w 0x34404780ad11f2 0x97c30780fb01fa 0x10f42818439087e 0x5cc0d781e5086a) (w 0x1961e884868057 0x1d943ac85c310b5 0x9441df828d08f6 0x13ec03ec937090e))) (q (q (w 0xb0c18d858505e2 0x11fc03283790ba6 0x10f4281843f0afe 0x1c82032c315086a) (w 0xf041a285ed11a2 0x186403283710ffe 0x23e42ef85e1005e 0x34404f808f015a)) (q (w 0x88c10d80fb01fa 0x6bc0b9802b0282 0x10fc10c825f03ca 0x10d421e85030872) (w 0x19604788f88057 0x1292056c0270679 0xbcc1a6831b0b02 0x17542e986070c1a)))) (q (q (q (w 0x11fc03e41af86ee 0xc6c17883150afe 0x1f62c284fb0586 0x10fc09081af0586) (w 0x50421a843d0a06 0x14407e41d581a2 0x7a403281d503cb 0x10d421e850304be)) (q (w 0x1f20eac1410786 0x10fc0d782c301de 0x1b2c21a843d0a06 0x75407d80510092) (w 0x86c10f81410242 0x2474069802b0432 0x233c317407d8242 0x3f402881af8dc6))) (q (q (w 0x140c10c825f00ca 0x12c10841d583d2 0x756281825f03aa 0x3ec028804b035d) (w 0x86448d83c303aa 0x7561e58372835f 0x10f4015807d035d 0x48448e843501a6)) (q (w 0xbc30b835e8057 0x12041e080fb0c3a 0x1c34028837306de 0x15bc06586d9068a) (w 0x10f421f84390e3e 0x1f621a802b0e92 0x3ec069c0510e19 0xbac0a38602835f))))) (q (q (q (q (w 0x10d4111864f07c6 0xb7c2dd88f483d3 0x3f20f4c1e90dd6 0x84602283c311fa) (w 0x23a405180d301f9 0x8440d7891f0d16 0x9443a782eb0ad2 0x1d3c0f4871f0da6)) (q (w 0x166c49688f0835f 0x1bac32782eb0b76 0x6bc09d8141027e 0x1d2c21a807d0e9e) (w 0x1f6090802b0e9a 0x1f448381410909 0x2394475402b8056 0x1f618f831d055a))) (q (q (w 0x1ca42b780cb054d 0x8040d8816b08f6 0xc540d580f300fa 0xb2418e831f0582) (w 0x13fc390407d863e 0xc7c21a858100fa 0xab447288da80fb 0x184a0d7c31d063e)) (q (w 0x1446e81930bd6 0x7ac0d8838f0786 0x239418f81af02de 0x5cc02481b6800b) (w 0x27c0f2871082e7 0xddc2b4816b054e 0x6be0d580f30eba 0x110a0f4c375090d)))) (q (q (q (w 0x186430d81e9071a 0x12c16685ff0c02 0x73c10081b500a2 0xc7c18e82ad04be) (w 0x97c03e81af000a 0x1618f82c1062a 0x236c0b781eb093d 0x1f621e82ad11ca)) (q (w 0xb342fe85f305e5 0xab412f807d03a6 0x31c31b407d887a 0x16642d687550346) (w 0x1c5c2b48571054e 0x3dc068828d0e32 0x1724128808d0146 0x144022816b126e))) (q (q (w 0xb342f181b10bfa 0x3cc03e81cf0402 0xc5421a81ab04be 0xab417882c111ca) (w 0x10f40b9831f063a 0x16090802b000a 0x3ec07e802d00c9 0x6da022c8e5036a)) (q (w 0x56c301406582d6 0x1c1c16e83e30c8e 0x144371804b00fb 0xac12f8173008a) (w 0x1b8a022c005086a 0x27c48c408d80a2 0x2340b9c0fd036e 0x3cc37a856905d6))))))) (q (q (q (q (q (q (w 0x23621e802b0356 0x1b2c38b856910e9 0x1b720d7c2dd00a2 0xb7449a89211262) (w 0x6bc07e809f00ca 0xac090808d086a 0x16022843d000a 0x1b94028849b06e5)) (q (w 0x1f2022c1410dc6 0x32c207406580a2 0xb7447786cd07c6 0x5ac03e8373068a) (w 0x12040228065036e 0x2360158435027e 0x4d407c809f024d 0x10a416e841901a2))) (q (q (w 0xd7404685530ade 0x114032807d06e2 0x4ec21a847f01e6 0x1160028481027e) (w 0x17da032c1410dc5 0x1c4c32385bb048e 0x19416e87170e2a 0x1204022843d0f2e)) (q (w 0x10d4002813b027e 0x5ca002c4850242 0x18aa022c1ab01e6 0xb042c340658de2) (w 0x1b6c123864080fb 0x195c1238764811b 0x6be278849c82e7 0x73e00281411219)))) (q (q (q (w 0x4fc49287c10119 0x160e780050242 0x23603c83d5010d 0xa320e7c5ad0f05) (w 0x1b4c2aa80d10322 0xbc402280fb036a 0xc7418f82c101a6 0x14375802b0282)) (q (w 0x1212002c005120a 0x1b84002402b887a 0x64445885cc800b 0x148c1af84cd0c2a) (w 0xbc1d5872f06ba 0xd142ae836f06e6 0x1cd42b784090816 0x23c04f84d90d0e))) (q (q (w 0xdbc01788e8808b 0x3f4047891f068e 0x23e26c805101f6 0x23c38d80450e71) (w 0x109c02880fb01fa 0x48423f80f30e12 0x116002872d0d0e 0x23e10d821f0be9)) (q (w 0x34e29381a1098d 0x11602284350909 0x44005800f0c71 0x32c31041d38e66) (w 0xb7412385ca83d3 0x50409f86e70c96 0x4840028735008a 0x11630482f2800b))))) (q (q (q (q (w 0x22ba090c1910365 0x16d411f823305f2 0x8461b084cc83d7 0x7a62b782dd03d1) (w 0xcda166c16b0241 0xd6a179c24702a6 0xd36205840d073a 0x165a1afc5750b2d)) (q (w 0x3c05643758a22 0xe36005835a86f3 0xe3e205840d073a 0xf063b0801111ad) (w 0x14f21e1c47b0e51 0xeb41ee43c589fa 0x8fc11981e087a3 0x10e61e58486847f))) (q (q (w 0x1b7221fc1210511 0xd9420c4443887a 0x126e21e83f28903 0xc7a27fc0b9067d) (w 0x232c13a42c98592 0x172e21684f88a07 0x21a2eac06b0259 0x9d211ac23500ee)) (q (w 0x2022eec0cb103a 0x1340ea45df80e2 0x1786065827883ab 0x16122f1c39f06b5) (w 0x105c1b345eb858e 0xfb220bc03d076a 0x4fc21c45ed812e 0x9ee2b4827a8be7)))) (q (q (q (w 0x16522fac5b90b29 0x7c412545f78a12 0x83617f820c8bf7 0x17ee19d85fb0b35) (w 0xb4c45a823f10f9 0xd40d445fd90f6 0x180628682f88bff 0x21b2303c52303d5)) (q (w 0x13ec24e4609858e 0x8362d8820c8c1f 0x17f2308c5b11051 0xf2424345fd8b76) (w 0x18561e784888c27 0x185e45f82f90669 0x62a30cc13b0909 0x43a30dc027095a))) (q (q (w 0xd3a30ec1090066 0xfca1a7c5c90c1a 0x17261c48347086a 0x183628681810965) (w 0x12ca311c3c90905 0x16c0824627892e 0x85444f462b8176 0x18c61f184188c5f)) (q (w 0x220231bc0b50c3d 0x193e0d0852f116e 0xa2a378c03b0351 0xd1c25047138322) (w 0x1d36227859a8e97 0x205a0b2c165118d 0x3c4318474f85ce 0x18de06386368eab)))))) (q (q (q (q (q (w 0x4c609881350249 0x4d620380250815 0x16623c0c4210f01 0x138c1b7478385ca) (w 0x1ffe172859a86df 0x9c240bc14f0211 0x23da43ac17b0536 0xb8c2cb487b8ace)) (q (w 0x227e28b85650ae2 0x2ec0968017020d 0x22be1da8418802f 0x22c6205839d0819) (w 0x12ca18ec2230639 0x4fc3fc48b78a12 0x159c05f88468ff3 0x231e1df8482908f))) (q (q (w 0x166a2fbc5650bed 0x12c07e48919122 0x232e1f3840a9193 0x15221afc50906bd) (w 0x7ec28e48cf8412 0x235e24b84b691a3 0xe6420385590b29 0x14ea46dc567072a)) (q (w 0x147246ec229079a 0x89429d48eb83f2 0x23d6163826291e3 0x1eae062841d0f55) (w 0xa3247bc1590211 0x23f62b088f98622 0x15c428485ad0b29 0xbfc14548ff8aca)))) (q (q (q (w 0x113c2b38406920b 0x113c2d78776920f 0x24660cd8288921b 0x246e062856f04ed) (w 0x2476128856d04ed 0x64a48fc1590209 0x7d40c349218bce 0x46608c809c924b)) (q (w 0x249e148817b1239 0x3c00580110c51 0xc2c47646298e46 0x5ec12982728617) (w 0x1e5611687948e47 0x61a265c5230995 0x125c37d48ed804e 0x3c0088660925b))) (q (q (w 0x1762338c6710016 0x20a249ac3e70172 0xabc0f049398612 0x24ee2cc859503f2) (w 0x42206cc0d90f61 0x146425c47b18846 0x24b6273892c927b 0x23d633d816711e9)) (q (w 0x35430580c11139 0x182a49fc25101be 0x13f44854941818e 0x10624a2c68b1287) (w 0x5a4494494781c6 0x3c43d0494982ce 0x6e418482848f43 0x94434782771042))))) (q (q (q (q (w 0x3ac144494b8522 0x2e43058199129b 0x1a5412882911296 0xec3c5494f8ade) (w 0x161a3c5c251129a 0xb0430d840f086a 0xf9c13a82771042 0x9443c5860b0172)) (q (w 0x186e4a7856f0d2a 0x19623c5c4cf122d 0x186c149894d922e 0x1a14267894f0cf2) (w 0xa140d085dc8c37 0x208444e830909da 0x3344a582510d1e 0x1a54342856f0c36))) (q (q (w 0xa4c4a4865889db 0x252c33c868309da 0x1a142b7861b019a 0x19e2276c695099e) (w 0x133c1488293129a 0x252e11288e48c37 0x1a323a5c1670e95 0x133c3a5868b09ce)) (q (w 0x229a4a7c4ed0d06 0x1a2c2b6893f0e9e 0x19e44a486590e96 0x133c3478683129e) (w 0x13b630d84ed0d2a 0x1a1230dc74b0d05 0xa443df474f8f76 0x9ca3ddc4ed0d26)))) (q (q (q (w 0x1efe2b4817b05d6 0x9443df861b0d15 0xa442768693099e 0x1a3230dc7bb0d0a) (w 0x2394112869109ca 0x1eee30d8679099e 0x14c28386050bb5 0x242c250874b0722)) (q (w 0x89411187bb0d16 0x40b488e50366 0x13b40e881670006 0x6267861b0cf2) (w 0x94400087730cfd 0x196427686930ad2 0x13b434982510e9e 0x19e2000c6590526))) (q (q (w 0x6000861b0f16 0x9c2001c5211271 0xbf433f4053903a 0x66405a894083a3) (w 0x13b614882510512 0x660bc80190391 0xa0c00c80eb0c15 0x6604882910002)) (q (w 0x64142803b1281 0xa4412884ed0122 0x13b60bc80528033 0x82430581790389) (w 0x654107828501d2 0x94414887a10002 0x141e07786868003 0x400c868f09d9))))))))) (q (q (q (q (q (q (q (q (w 0x14a276c6870522 0x27415b81e102ea 0x1dac276860b07d6 0x1a1c3d080010a0e) (w 0x6414882510d1e 0x660d088648003 0x19e4029c4e30d05 0x88c0e842b78002)) (q (w 0x2f408281550c7e 0x6cc02188e50ed6 0x19e415b816702d2 0x253406d82930002) (w 0x615b80010cf2 0x182a0e8c4df1295 0x2c15bc00f0022 0x141e0c0882489db))) (q (q (w 0x20a22edc14f0669 0xb042ce46058a46 0x14f418f843509f6 0x8a41e781430912) (w 0x1d3e1cf83588c37 0x1a3c239847909d9 0x1a2c26889428ee7 0x15b416787228f17)) (q (w 0xbe443347238536 0x185e30b88bf1036 0x1f2a000c0010cf9 0xedc1b347a185fe) (w 0x37c02c81048f77 0x17c12c860a8f7f 0x66c3df81050512 0x19e427181b28c17)))) (q (q (q (w 0x5a4082860b0086 0x447a460b82ce 0x116422484ec8f7f 0x251434847cb8d1e) (w 0x131a432c4e909ce 0xd14292840d0aa2 0x1a2c4a284a10d22 0x14c48b486782ce)) (q (w 0x65c3008704917f 0x18063e5884c832f 0x65a382c09f04cd 0x1a2c33f86070b6a) (w 0x1efc34686790d22 0x1a3c27184dd09ae 0x21364118658832f 0x239600088230cf5))) (q (q (w 0x146a3a5c4d70e95 0x41247ac3a703f6 0x14c0d9490b81b6 0x19ec0b38266922f) (w 0x250604f893f8002 0x98a4a1c559081d 0x252e19b89458582 0x21fa4a6c3af0929)) (q (w 0x95c3ca494f84ae 0x254e21e858692a3 0x56422f8017056d 0x5e343868f08aa) (w 0x1a1a15bc68f09d9 0x224400b44ed81ba 0x1a1c22a815908ca 0x19ec0b382630582))))) (q (q (q (q (w 0x15c434a40178002 0x166421a84829123 0x5c34483c91122 0x59c27682630582) (w 0x19e200bc0010cf6 0x4240218299122e 0x24fc04f8169020e 0x245e33e814502ce)) (q (w 0x11dc49d8397056d 0x24e423887f1061e 0x1a342b885230c0a 0x1fc6343868f0d2a) (w 0x131248bc4ed122d 0x1fc429185510826 0x1a54346867d0d0e 0x145c00185368fe3))) (q (q (w 0x98c160879109f6 0xf243a5868b0aca 0x1a543f8869109ba 0x19ec0b3868f0cfa) (w 0x1a1420f86890002 0x1a1c48b8683083a 0x1fc601383588007 0x1a1248bc157066d)) (q (w 0x433d845b1046 0x19ec0b3894492ab 0x25142cc49578002 0x19ec0b385651122) (w 0xc32c89550002 0x103c1a284a29123 0x2ac34283e30ace 0x1a1c0b3893f013e)))) (q (q (q (w 0x166c27d80010cf6 0x2554448868b12ae 0x1532001c0030cb2 0x1a12251c50f07ae) (w 0x155400b841d0e96 0xa64341868b0512 0xc34384e70336 0x19fc10c87cc802f)) (q (w 0x59c0b481d10362 0x5c33c8003099e 0x74433f41698d22 0x5c33c8169052e) (w 0x5e276867d0d22 0x19e425084e70d15 0x1b641a286831292 0x2ac342845b0ace))) (q (q (w 0x24fc04f80170cb2 0x433d868702ce 0xe3468003099e 0xf8c2b3841b1165) (w 0x1a1c3588772802f 0x1a4c13182c10006 0xe000867b02ce 0xa0b4c2e50d61)) (q (w 0xa5c3f547738f7e 0x15e411f894a9123 0x433d81670d1e 0x1dcc33f867d05fe) (w 0x148c34648b38d2a 0x19f417f88b30b56 0x22ce34a87730cfe 0x22ca49fc4e31291)))))) (q (q (q (q (q (w 0x22ce3b9867f0292 0x19f434a82970f59 0x59c0ab82630582 0x1dcc33f80010cf6) (w 0x1dce000867b109a 0x66c19989510509 0xbfc45f8679052a 0x1efc131867f0582)) (q (w 0x1a3c33e86950d1a 0xc000867b02ce 0xf2426e836c8d1f 0xd843e586830db2) (w 0x15ac343892d06ba 0x41c021837286db 0x15ac2068157068a 0x1e2c1e484dd0cfe))) (q (q (w 0x13b434187bf017e 0xf8c00188b30d22 0x1a1c3478659083a 0x1a52001c7730d0a) (w 0x19fa347c68708ce 0x1a3c34447738f7e 0x16b434940038006 0x13743488003032e)) (q (w 0x45427c8562832f 0x1a4a04cc2bd0132 0x16d42d6867f0f7e 0x1a32347c0030d2a) (w 0x1a4c3c5867d06da 0x99c04f88230d0a 0x19ec0b3893f0cf2 0xdb634886890002)))) (q (q (q (w 0x16c433f8141090d 0x1a441e4800306da 0x106c34786950d12 0x19ec34388230d0a) (w 0x16c434a436d8002 0xa6433e468f8006 0x18fc0aa8061020a 0x7442b886790c36)) (q (w 0x1594347867f0b8a 0x99c3a5809f0d16 0x19ec0b3869109ba 0xc32c84ed0002) (w 0x16b434a41d18d12 0x1074342800303a2 0x1a1c1b68659083e 0x81c0dd85fe83a3))) (q (q (w 0x244c30581050516 0x98c160829705fe 0x433d8267013e 0x1efc33f85b502ce) (w 0x13b433e80030d26 0x6ee34a813b0cb2 0x1a4434a85b50ee5 0x10f40dd84890792)) (q (w 0x74400186930d12 0x196420e841f0d0a 0x6ee341868706da 0x135c43386010941) (w 0xf8c0dd81670932 0xd843e541d18d0e 0x1a2c2b5892d0816 0xf8c0dd819b03a2))))) (q (q (q (q (w 0x250408541d18d0e 0xa64429836d80be 0x1a1c1f581bb01c6 0x128447286588943) (w 0x128634383e30d0a 0x1a0a0cbc1970d05 0x1ecc349886503a2 0x59c133809f032e)) (q (w 0x19ec25086950376 0x1a3447286850002 0x6641b6837e832f 0xa1c14582b704b2) (w 0xa642d1847108ee 0x1a1c0cb865901c6 0x19f434a81bb0006 0x13b40aa81068007))) (q (q (w 0x24fc02786590c7e 0x27c48880430376 0x19ec001867904ce 0x14c34181670002) (w 0x2342000c0030cf2 0x16c444f4003874e 0x59e2d6860480a7 0x5a20cbc56f0f55)) (q (w 0xe5c46d41698b76 0x7462b2835e8377 0x140215bc4470975 0x136c3cb435f8882) (w 0x11062b785dc86db 0x185a250c56911b1 0x16f40b244bb8b6a 0x9340ec824e82cb)))) (q (q (q (w 0xf841be83de849b 0xf7e187864e849f 0x1a9a1bcc01106f1 0x1f4433143e19112) (w 0x3bc36344ed90ba 0x168e47a812c8a03 0x4b21a7c001069d 0x166a2eec8c30296)) (q (w 0xe743f845ff873e 0x9c256835a8c03 0x15c42b146059162 0x1b7428f87668c17) (w 0x18fe36186750c2f 0x193e02c81990391 0x196607080d70c69 0x13fa33cc4d90d5d))) (q (q (w 0x10ec1f944ff819a 0x35c05881088877 0x10840b1810e81af 0x133427b88568cf7) (w 0xf3c1e5871489ef 0x16062c083f48cfb 0xa2a33fc4550b39 0x241a341c2fd052a)) (q (w 0x157420746858836 0x42e6455d8aa2 0x175e00085d68b9b 0xcaa2e7c0010b9d) (w 0x42f8432b8002 0x174e00085d28be3 0x23a20ebc00103ad 0x404746878002))))))) (q (q (q (q (q (q (w 0x6000822a811f 0x131a115c1bd0511 0x1a2624b819b09ce 0x1a2e39681710d45) (w 0x1a02346c3c90a75 0x1d04008800b001e 0x4ac097812c8d1f 0x4be1ce85fe8257)) (q (w 0x4b22ffc55b0f91 0x83a348c1fb03f2 0x60c25a46938526 0x1160eb80448307) (w 0x75e0ce83650991 0xa2c38181950fc5 0x304149889c8d2b 0x1b0e0c8886e8d4f))) (q (q (w 0xfd2381c4550b35 0x2fc0844741887a 0x1dce27284c68e97 0x1e2e263803f0989) (w 0x18523cbc0e30511 0x2ac07c4615827e 0xa1437882868f57 0x19ee061867a8de3)) (q (w 0x1eb625988ed0961 0x1a123dfc0c7067d 0xf8c09a468587c6 0x1d823e4c44f0ace) (w 0x944142476188f6 0x1f4606e81048f97 0xa123f1c0ef0515 0x1440db48238aaa)))) (q (q (q (w 0x69c01f8754909b 0x98418f41a78352 0x214e21e88028353 0xda242bc2fd0fc5) (w 0x8c0c3485d8072 0x219e21e87fa90cb 0x10ea194c3290259 0x87c0db443b868e)) (q (w 0x17e41e9416f82de 0x964072884087a7 0x1441b945f987ce 0x1616162858486e7) (w 0x1ffa420c03d06cd 0x20f23ffc5bd08aa 0x1144204483d8192 0x1cce3b0873290df))) (q (q (w 0x1fa23b0c09f04c9 0x55c3a547e9868e 0xc760a1831c8e97 0x6cc0db81ff0325) (w 0xb7c2de84a08327 0x227e12888f89113 0x1bda459c6dd0ece 0x1d6a44fc6c7113e)) (q (w 0x86419b45378a6e 0x234611281b4917f 0x14f246cc1130271 0x1ff414642298452) (w 0x15942de83370f5e 0xa4c45347fd8e66 0x147c36548a78e66 0x2f416e838891b7))))) (q (q (q (q (w 0xa4c3dc4389853a 0x147c36848e5817a 0x23b614b890491d3 0x17c246ac22511a9) (w 0x147c36d49059242 0xe260ab83889223 0x244e14b82ff050d 0x102490c1a30991)) (q (w 0x64a49fc07100aa 0x159449745e58bca 0x1c402047fd8ffa 0x139429188b8925f) (w 0x24e639989389283 0x17c2184c7330611 0x98a10ec221043a 0x55c4484221858a))) (q (q (w 0x1ccc33b86df0eca 0x252614e82709123 0x12e4492c01f1249 0x125c29187729297) (w 0x23a647486688ee7 0x12c24a8c7730eb5 0x25443a9495589ca 0x14f24a8c7490ebe)) (q (w 0x6443b94957844a 0x255624b895492b3 0x78217cc73305f1 0x1ccc3bd41e18e66) (w 0x191639986448ef7 0x1f7a406c7331019 0x1ccc3fb47df8e66 0xb6639982d88fef)))) (q (q (q (w 0x1f4a40ec7331039 0x1ccc40d47d38e66 0xb4639982d09037 0x1a62434c73310d1) (w 0x1ccc45a46998e66 0x1f5639987d4916b 0x2a450c7331141 0x1ccc0ed400b8e66)) (q (w 0xc0e399830283b7 0x237a3d7c7330f5d 0x1ccc00748df8e66 0x463998010801f) (w 0xe3a0f5c73303d5 0x1ccc1c6438f8e66 0x11063998440871b 0x12ea11fc733047d))) (q (q (w 0x1ccc30344bb8e66 0x17f639985fc8c0f 0x1faa106c7330419 0x1ccc0b247eb8e66) (w 0x24ee399893a82cb 0xde23cac7330f29 0x1ccc40743798e66 0x1a563998694901f)) (q (w 0x6ca399c90f0eb9 0x23a43a347138e26 0x2c34e48e98d76 0x243e075828a8d3b) (w 0x13f424f88610b15 0x1aec1c486e88b17 0xd1c38846698cd2 0x256e188828490c3)))))) (q (q (q (q (q (w 0x1a76008800f0d39 0x206c3ca83010671 0x1a52180c72310ea 0x1c8e06d86958622) (w 0x21d63bd87950661 0x257600580110c3d 0xcec19a82f50f29 0x22d43ca887c92bf)) (q (w 0x235a169c95f05a6 0x44312479589ce 0x146a43ec00f0016 0x4b42ce806900d6) (w 0x258603b808091af 0x49c034811303c1 0x7824b1c2d9025a 0xb4a183c30d060e))) (q (q (w 0x1924b2c29502be 0x1522032c47508fa 0x31c33049678a52 0x96448c4969816a) (w 0x148c11d854492d7 0x3c4ae496d89d2 0xbd617a81e092bb 0x78248cc2511231)) (q (w 0x21d24b7c2d9110e 0x25c609388758226 0xcc41d2824100dd 0x21d43bd89710246) (w 0x21d615f81e08247 0xbd24b2c5bd12c9 0x2a42eb42f585f6 0x207413c45d78146)))) (q (q (q (w 0x17ee45a85fa92e3 0x257c455822d05a1 0x23de06d88f692bf 0x48a412c1771049) (w 0x48e16e876d0f4e 0xc2a3b6c527098d 0x2062185c1e10fe6 0xd141f947a78286)) (q (w 0x25ce2dc85f687e7 0x78243bc2eb10ed 0xe741ac49758a2e 0x25e62d7882892ef) (w 0x25ee25b874f0965 0x25f605e881d04e1 0x12dc25980250e9d 0x25fe17382788e9f))) (q (q (w 0xcfa4c0c52d06cd 0xc34146498390be 0x261e1eb8494930b 0x4924c4c0d50511) (w 0x1db40f0498b822a 0xc1c146855f04ae 0x263e16c8598931b 0x225a4c8c2090f5d)) (q (w 0x14c17c49938796 0x2656172877e80a7 0x20420f5c54103d5 0xeec2d54541809e) (w 0x4fc40048118ae2 0x265e09f88c89003 0x64c0db85e70439 0xa142e886f08327))))) (q (q (q (q (w 0x179e461881e843b 0xc22378c51105f1 0x61a40fc1670a22 0x1bc42a2499983e6) (w 0x1bc6303852302ce 0x1d4245bc565116d 0x14bc30846798cf2 0x266e29784c68c23)) (q (w 0x22960a780db1149 0x22d417182f90c21 0x7460e8823e85f3 0x266a308c51112d9) (w 0x16624b6c1e1101e 0x14941e0499b8896 0x14440f0499d8a46 0x253e4a781e0933f))) (q (q (w 0xb6417685291271 0x1eb40f684b29343 0x15d406981e09347 0x36c08349a58aae) (w 0x189e2728626934f 0x26a649c852f05b1 0x26a24d5c52f1271 0x82c12449a985da)) (q (w 0x1912105c08b0106 0x36c0864249860e 0x12c09e80fc821b 0x25d62ba8974935b) (w 0x167428b8307129d 0x145422e8594929f 0x11d423e887c935f 0x1bfe1cc86fe9363)))) (q (q (q (w 0xb642cc89750b35 0x1bfe37f859492eb 0x12e24c2c1a11309 0x14bc00c49b383e6) (w 0x26de03583a8936b 0x14ca0b6c16d04c5 0x10c41f649b988da 0x1f8415f809b8136)) (q (w 0x94435342bf84ae 0x1a9e20d87c88863 0x193a3e4c2911231 0x16e4251464f8532) (w 0x1f8626f88d48947 0x1c8a46ac565135d 0x207418547238532 0x1e862da87a08617))) (q (q (w 0xb4a48cc29512bd 0x16d437842d3852a 0x257e2d689a08de3 0x48a4bac56512e9) (w 0xa6c18041238536 0x253e2b2894e8603 0x1e8e2b482eb0f45 0x8323d0c2950f41)) (q (w 0x524091420d852e 0x253e16c894e8247 0xfda2c5c4d10b15 0x115425049a1868e) (w 0x15d44cf44a185d6 0xb644cfc5990b36 0x13602680fc935f 0x156c14649bb827a)))))))) (q (q (q (q (q (q (q (w 0x17be2f78790937b 0x41a4dfc2970bf9 0x177449849c180b6 0x19fa2eec2eb08aa) (w 0x15a42d1812d0bce 0x17742dc82eb08aa 0x179e370869e8bbb 0x1b842f384d70d49)) (q (w 0x19fe1ca83588bcf 0xc22143c55f050d 0x18462d681670c22 0x166234ac2990d29) (w 0x1eca498c5570aa2 0x20423d9c0b707ce 0x56c455481185fe 0x271601184089387))) (q (q (w 0x1ebe19b82310f5d 0x159c2b886fd0eed 0x26bc11983368dfb 0x6840f0477785ca) (w 0x19c064812c938f 0x111422986289393 0x14541a884b89397 0x264419d49cd8ace)) (q (w 0x8240f0433b866a 0x26462ab893a8413 0xd0e1a1833f0df5 0xa3237dc39506b5) (w 0x20e24e7c30904ae 0xf244ab4839816e 0x159c22d898e93a3 0x3c008833c931f)))) (q (q (q (w 0x103a4e9c35706a2 0x2c1c680110682 0x6844d7438d801e 0x27560a0831a935f) (w 0x179219dc15f0675 0xbd43d745cd8b9a 0xb9409686910ee2 0x57c3ff85991286)) (q (w 0x27c22d82e50b7a 0xb942de833a8bcb 0x6a40db433b889e 0x138627083728353) (w 0x116c37e89ab131d 0x257c35846918ae2 0x1bf60a389628d63 0x25aa3b8c01d134d))) (q (q (w 0x1024a1c29901aa 0xef61b184cd077a 0x103a4b1c0710105 0xcf448344a98952) (w 0x3c00580110682 0x12544a682b707ae 0x5442dc8421089e 0xade17a864482a3)) (q (w 0x189a4b5c35b120d 0x36c3c4498f8aca 0x26ae2958216934f 0x158a4ebc5610509) (w 0x7fc00049d987ca 0x159c22d878293b7 0x12e4432840e8f07 0x22d645a899e90cb))))) (q (q (q (q (w 0x113c2b3813512d5 0x25ae273896c826b 0x4d2444c28f1111 0x1d342cc850f0ab2) (w 0x267e227856705ca 0x1bfc193c3270929 0xc9c09746ff8b32 0x156409a84070376)) (q (w 0x113c2b3899f0dfe 0x6ee0078340826b 0x1ecc41e855911aa 0xc9e22789d3120e) (w 0x229237fc163137d 0xc1448b47b3852e 0x36c45d483d83e2 0x194e33e8652914b))) (q (q (w 0x20ca33ec1a30509 0x1f843ad40498092 0x20ce48886c08fc3 0x12e425a849709dd) (w 0x6dc1a284fb02d6 0x89c02788970a7a 0x225e014833c89df 0x1d4a45dc2930fbd)) (q (w 0x1ad246ac75f02ce 0x13cc29b48db91b6 0x137438c44f389e2 0x3ac1a045378eca) (w 0x21964d98864920f 0x19da464c13b1191 0x3ac146479f8f3e 0x131c01f83669223)))) (q (q (q (w 0x68c4884917898a 0x66c14887ca933f 0x6141ab84b88f97 0x10e60a184389367) (w 0x34c26281dd03c1 0x16ac2ab85770af2 0xbfc2da85230c0e 0x1d6c26e871083bb)) (q (w 0x26fe26781dd0c0f 0x27761e484670e7d 0x26fc3ad84f30e22 0x1b5c398875f0ea6) (w 0x144ac81b2937f 0x1c44337816b00a2 0x15bc06586a9054e 0x1afc39087cb032e))) (q (q (w 0x17ac1608435087a 0x23543ae85e90e66 0x1d4c3af873109e2 0x138c38845e98dde) (w 0x181e30388bd0d52 0xcca399c4670ebd 0xc442f447cb85a2 0x17a6399873f0fc2)) (q (w 0xaec3e486ef0d52 0x1cce398875f0ea6 0x1cc43af85e90ddd 0x1d240b883768bd3) (w 0x17a44df81dd09ca 0xdde36b875f0ea6 0x1cca2f4c14103c9 0x1d24303873381de)))))) (q (q (q (q (q (w 0x1f86398875f0ea6 0x254438889dd1211 0x1afc1bb86a90336 0x1d4c3a486070fc2) (w 0x181e36b87310ebe 0x1d7434288610e41 0x6bc1a284f10bd6 0x26fc27481dc835f)) (q (w 0x1c863a986d70ebe 0x1d6c27983c90e21 0x1cfc2f5875d0c22 0x1aa439086ef035e) (w 0x1cc43af84f106ee 0x6be3a986070dae 0xdde30384d70e21 0xddc0d787330d7d))) (q (q (w 0x24ea0d7c7310dae 0x50c17743778b5e 0x13c629288b885df 0x13ce0ca82430f95) (w 0x14122f5c0e30519 0x135429c43918722 0xfc0d244d589fa 0x1ef20d2c4c7098a)) (q (w 0x1af41fb4505852a 0x184601f828c8c0f 0xb8e28882e30b35 0x1f3419a81f105e9) (w 0x1a8a354c2e5052e 0x199c16980ab0642 0x1aa43d486b90e5a 0x111417285990aca)))) (q (q (q (w 0x117c3ff815f0ae6 0x117c3c1871b0b7a 0xa12354c5bd0ae6 0xccc0e8824b0ba2) (w 0xb7c2de818105ea 0xa3c0b2863304a2 0x16f414784a103a3 0x12c26c843e8497)) (q (w 0x1a840b886650c92 0x1e7438d80ef0e3e 0x10fe0b285550ace 0x156c191837505e9) (w 0x6442fe82890516 0x3bc46281b30e4a 0x1adc025817109b2 0x199432486a10e3e))) (q (q (w 0x59412585bd0e36 0xc8e21f833b087e 0x4d62de841b0269 0x1cb419085670bc9) (w 0x4d609a86b90d46 0x4b41d384650c51 0x27c17287ff02be 0x6da19dc71f0642)) (q (w 0x5c4028883503fe 0x1adc22a833a83ff 0xc8c09a871b0d42 0x1ffa09ac6a90496) (w 0x1aa423286290a2a 0xc9a191c1350e36 0x2192193c41b08ca 0x16543a685570ab2))))) (q (q (q (q (w 0x11b44e981d30a2a 0x1594191844f064e 0x1aa42de824b026a 0x248c35c413592ca) (w 0x192a125c09f0156 0x7440b281db1192 0x259435185bd051e 0x74609a86670496)) (q (w 0x76e25981f50f59 0x2594351890101f9 0xc8e09a86670496 0x192c068804b01f1) (w 0x115417287af0ffa 0x1cb42b2851705ea 0x4ec35c86a30642 0x92c0e887ff0646))) (q (q (w 0x16f409a89650cce 0xd74290888c8097 0x1a7c4d086a483a3 0x12c23387508497) (w 0xc8c19086068647 0x115444481350496 0x2ac34e424b92ca 0x4b41d384650ce2)) (q (w 0x1ffc0af824b013e 0x1aa422a888905ca 0x4d60258965026a 0x12c17a80ef0ff9) (w 0xb943ff851702be 0x271c266404b8b7a 0x13b407e424b892e 0x115402581348647)))) (q (q (q (w 0x5943d985fa8097 0xa5c2de86ff05a6 0x12e22a804b02c6 0xf741e883b10989) (w 0x3a419e4135872a 0x15c42e2416581e2 0x1dca169c59b0b3a 0x5b201fc941007e)) (q (w 0x3a404e416d8596 0x13ba04ec3eb04b2 0xac443842cb879a 0xcd40f781e10fe6) (w 0xac617f83df0672 0xd0a193c257047d 0x66c0e4864f00be 0xc6219dc9430532))) (q (q (w 0x14244c74343858e 0xe5628a84b886eb 0x1b621b4c3ad06d1 0xeb604f80f5111e) (w 0x12e21d8c5c70b55 0x3bc47c43d18fb2 0x10fe23d863487bf 0xcae05180a90655)) (q (w 0x1272236c0510f55 0x7b444a449d868e 0x13be210886e8943 0xdfc2dec43f03a5) (w 0x12a21c3c3870706 0x152c2a484f50ad6 0x158c21980108953 0x23aa27ac49706c2))))))) (q (q (q (q (q (q (w 0xa3c15384b709ca 0x22741ab81851366 0xa9e24b892704a2 0x174649a83e70579) (w 0x22022bbc57713b1 0x94414782bb0076 0x35406f86388077 0x17ee05e891e8bcb)) (q (w 0x16e02d80550c71 0x17f602c805f0c71 0x15a42ad858f04e9 0x50416e86f68c0f) (w 0x13c61b084f08c53 0x1032319c82d0cad 0x200c3b346058c0a 0x2712338c43508b6))) (q (q (w 0xecc040469d804e 0x1a960ad83b38116 0xb42354c50b0961 0x8941a146b78462) (w 0x39c07686348687 0x125c0eb86ae81cf 0x1c64267875909c6 0x1abc0be863483af)) (q (w 0x5f638c84e303ae 0x1ca20ebc0b70c69 0x99c36246bd8196 0x1af635e816b013e) (w 0x106421583b513a5 0x102c01386590d7f 0x15ac1f1841d081a 0x1afa36bc6bd0e52)))) (q (q (q (w 0x13c44e946bf87c6 0x1afc04a8563085a 0xf8c3ac853702fa 0x1d9204ac4a70ad6) (w 0x5cc2e146bf8c26 0x5ce29a85470a86 0xde22a1c65707aa 0x1d940b983bb0892)) (q (w 0x116c24183bf0792 0x19dc38c847f03aa 0x12bc1a288b10dae 0x102c3028095086a) (w 0x15ac35e83e3081a 0x11443a340958e52 0x15ac1f1840b012a 0x1b1204ac6bd0e52))) (q (q (w 0x5ce2b1826b04c6 0x8641df854d0b1e 0x50418f86bf090e 0x5ac16082e50dee) (w 0x15cc23c89d284d7 0x15ac1f1826b0b3a 0x1d1c36b86770e32 0xffc25784a70836)) (q (w 0x150a135c0950e52 0x11cc1bc45438776 0x246404c458f8a86 0x1bdc35781270602) (w 0xf2409d814106e6 0x163c3b285c10d7e 0xd140ea84af094e 0x9a436240998e8e))))) (q (q (q (q (w 0x1afc46680f50c52 0x5ca07ac2c10eca 0x3d42a18379085e 0x75413580990582) (w 0x1c642b583e302d6 0x1d1c36b86770d7a 0xd4425383450836 0x25439483ff095e)) (q (w 0x267412d857a8133 0x104c44984c5101e 0x5f427186af02ee 0xd4404c87590a6e) (w 0x25438c856b094e 0x160c3b340998e52 0x1b6421a84fb0a12 0x1ca404c86bd0ad6))) (q (q (w 0x11c01680fa81eb 0x3d44aa8758805b 0x11e39480990ad6 0x10d402386230ec9) (w 0x1af42b580990db2 0x25420d87470e32 0x11e41e040478e52 0x12b436c84590892)) (q (w 0x1af4394856b008e 0x2560748806808f 0x116422486a50015 0x1164224800a8133) (w 0x39c228869c81eb 0x1a9432b41738836 0x112433b83c11002 0x1b7c37b80e308b2)))) (q (q (q (w 0x10d40688587058e 0x96e22d876682fb 0x1b140c481ed02fa 0x5cc3a388c30d5e) (w 0x1433b417d8036 0x1a72180c57d04d7 0x9c180817d082a 0x5f60b987470d5e)) (q (w 0x5f432c826b0319 0x5ce35781730e8e 0x1e7c33b841d0699 0x63412f856f000a) (w 0x1ca402386af07c6 0x1d9442d81a682fb 0xa8c2e186090bd6 0xe5c099814f0dee))) (q (q (w 0x1d9c21583b50782 0x10342aa85670832 0x1074083810b0d3a 0x8c013801b07c6) (w 0x11641e041338d8a 0x1a7420c842b076a 0x1004095418d87c6 0x409f8818834f)) (q (w 0x21340ff84fd058a 0x1d7c338849f0b0e 0x69c36c825b086a 0x4cc33b818d0e32) (w 0x78c0f681f703e6 0xc04362818903b2 0x11fc0be80270046 0x230c357875102d6)))))) (q (q (q (q (q (w 0x1ca402381730cf2 0x8e23487468003 0x7cc09540018002 0x15bc20283a1031e) (w 0x9c1f1834d06b6 0x7cc0ea86328257 0xd143ac87c9031e 0xe8407386df004e)) (q (w 0x1c643f7835b0e8e 0x107420d83ff0cee 0x75a095c0270256 0xf8c3ac841906ca) (w 0x40958403004e 0x9c0738729008e 0x39e2268986808f 0x1d9c22d8567081d))) (q (q (w 0x99c131809f058e 0x1f2436286830dee 0x1d640cd83e302d6 0x11c36f80ef0dbe) (w 0x1322000c7290002 0x138c4264047892e 0x600087388257 0x4ce09282b30259)) (q (w 0x5ce33b80bf0e51 0x102a0bec47313a5 0x2fc27741898892 0x102c00e888a831b) (w 0x11440c6861d021e 0xf6c11a410f82b2 0x69e1e488f0831f 0x15120ebc3b910b9)))) (q (q (q (w 0xd943aa41e38c1e 0x96e168833683ff 0x524434823305a1 0x1adc181426b8fee) (w 0x11ec36242b39156 0xc0e22c84068603 0xd9a1adc41f0d71 0x166201fc941007e)) (q (w 0x13c21bcc59d0a7e 0x1544b143b989ca 0x96407482888783 0x584123808a87ff) (w 0x100e05f87848803 0x21a202c4491315 0xb4440a440d80e2 0x1b62118c23111be))) (q (q (w 0xea2209c56b06ae 0x8542994415849e 0x2c40c0891c8833 0x2092226c293114e) (w 0xd62253c49709ce 0x822256c0210742 0x70c104c2af03de 0x237c17b88d8895f)) (q (w 0x252c1d442f7828e 0x138c165867289df 0xed41b344f18cb6 0x9d414085d88a6f) (w 0x854146453f84a2 0x15f60d080190a87 0x3424b87bb0991 0x9f413a458f87d6))))) (q (q (q (q (w 0x25ea13ec251055e 0x125c15f876b04da 0xf9c2ac80090ada 0x131a04bc09707d6) (w 0x24c04b827d0b1e 0xd9a04bc56d092e 0x131c14683b701d2 0x158c15c800d0992)) (q (w 0x15b424b8251012e 0x1dac137874e84fb 0x9f429f80b90122 0x158c15e82b50572) (w 0x15b41288497012e 0x7e405a8278812f 0x6840f081810966 0x25c2b68251092e))) (q (q (w 0x12cc286841884fb 0x158c0f0826f0b4e 0x24c2be828d0512 0x25c2b682510122) (w 0x9f426384c9076e 0x7e413c4093892e 0x7e62b681810966 0x7e40f080e50af9)) (q (w 0x94424b80970126 0x7841f688a28127 0x1d3c286838504f2 0x1c0c284b306ce) (w 0x25dc25840978ada 0x1f5428489a506f2 0xf41b1857d0a66 0x9440d184c9098e)))) (q (q (q (w 0x18e424b85070ada 0xd9c264427d8126 0x1f540d080190a62 0x1c0c2874f04f2) (w 0x15b4128849704fa 0x147416b81e084fb 0x1d3c1aa81f904f2 0x61404b84b70966)) (q (w 0x131400c81a3067e 0x15b41288497098e 0x1f5443a40198126 0x15c429783090136) (w 0x125c283827d0c16 0x25e00c856d04a2 0x1f4c259818506b1 0x158c1f683810a3a))) (q (q (w 0x15b412884970fe6 0x6429180970126 0x6043a781f8812f 0x26e2b68251092e) (w 0x25e04d80970e71 0x14c42be88410991 0x94424b80970342 0x15b430640198032)) (q (w 0x274c354800e812f 0xa3415c856307ca 0x9442618367007a 0x34c04b81e10ada) (w 0x9f62928019092e 0x203414989290cc1 0x189430f834109c6 0x15b424b816b030a)))))))))) (q (q (q (q (w 0xcf2157c1a30322 0x110215fc4b7105e 0xafc49682af0502 0x24c13e84c90346) (w 0x34c04b856d04a2 0xafa04bc019092e 0x13140d1833f030a 0x24c2b68497098e)) (q (w 0x6141c340d38032 0xabe2b682bf04fb 0x6040fc83fd096d 0x218c2d383090ac6) (w 0x132401e857d051a 0x94424b82af0346 0x34c00c80930ada 0xaba00cc0d3012e))) (q (q (w 0xdba04bc4970126 0xd9449040d380a2 0xb5c292851c83f3 0xd5413c84b30016) (w 0x125c19e8025015a 0x61421f40ad8ada 0x7842bd80ad096e 0x132426281a10136)) (q (w 0x25c049856d04a2 0x2b624b801903f2 0x6843b685930a39 0x15ec1f481e10ac6) (w 0x1d3c1aa82790016 0xcfc0c284b70966 0x24c2b682510136 0xd8424b81f9012e)))) (w 0xcc019015a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17047003220),(1,138554573168781),(2,1026920227352682521),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,657604719426961424),(11,1139534415213011092),(12,1044962122512392373),(17,17047412832),(21,68725986992160),(22,328784215422476295),(29,1148524020133961863),(31,9408924972111030304974),(34,477416199010238508),(35,1044962122512515238),(36,238713322386694149),(37,139103321989303),(38,328780366661976081),(41,1148557008569901247),(45,963854442695893129),(50,140201424322624),(62,12684599388),(70,8892262985418631422092),(71,14905446628855839596585),(74,1144032515134251140),(76,547233879785268486219259510917),(78,968374535534575763),(105,328801260268757017),(107,65289927187903518518485139),(108,972861642084778119),(115,77380144799408472895103136),(122,121510330744965),(134,7969822202790015082632),(135,73752777004220178804973716),(140,8080619758073133826195),(144,752158315127275528),(145,106115020169364),(149,328789163828871193),(151,1153060606586691772),(152,120956413706380),(153,623988277804270929959900577932),(154,72544109506583725484941509),(155,6493974575108024533128),(168,1139543211977121945),(178,968382234062151812),(179,1148557009375518910),(180,139104395829441),(182,68723033874473),(183,3837377666631099293704),(185,139647976636440),(190,1031442526463705285),(193,8707908163811694452869),(196,9002997515050207035540),(198,123709353918617),(199,8892253977669620867212),(201,279806489249899728452710367238),(203,990910129817165977),(210,71939646596776408078729384),(211,34156213156237182746763305),(212,257511175171498902040569094152),(214,3837283095438648746009),(215,107),(221,8043730788922128744580),(222,1071984270166614182),(231,9408979022454189686972),(232,72544146377521985036869703),(233,119861130412236),(234,3837359656632179695633),(235,15436669071),(237,604186074354943536044874989709),(238,9408924972660920164535),(240,12483674284),(241,633898146676441593119427567684),(242,328785314934104084),(243,68726255132717),(244,117110941868213),(245,1148550411768570033),(252,8560329705974398378119),(255,8523368657785120546951),(258,9408979022453853921468),(260,12819341489),(261,4868293345967529398097962876371080),(262,9408978994412750373017),(263,828762948898250902),(264,8781690634858913194150),(265,7047444454062500708488),(270,5192866369290580309388714533339304),(272,68723436593188),(276,4169450606598088564753),(277,71939646596753318401589398),(280,8117436684477802881164),(282,8892267488468502978700),(287,132504104681649),(292,1040432681274671254),(293,71939609694265668510605484),(294,1080969475564830864),(295,131956429430928),(301,9445602264932790157472),(302,79172421296209),(309,140753663172792),(312,846777897163456660),(317,77380587377133459514589332),(318,1031423831544316038),(323,1022421581367271574),(335,101715093651496),(339,343045171995981070469560732823604616659077),(344,633902377732338309336034369696),(345,9445602261634724921489),(347,8523265057949247438998),(349,1148524020133961878),(350,1099002567986733211),(356,562985690770808864),(357,4949502223727066353885304951480337),(358,752191854459822088),(360,12953559214),(361,626471413208899039531325980860),(364,16980091054),(369,9445872508950931841197),(375,436884902009708561),(377,9445818439365111021713),(378,106115691372716),(379,869292044929081486),(380,1148557008704118973),(384,14429880372),(385,9002984002601856114884),(387,12819292332),(388,140200551833772),(389,140199880671404),(393,9371810785588281720979),(398,436884902143926289),(400,55528894308372),(401,5608458739296181100564),(403,1085473625350758577),(404,77681601346928800324288652),(405,1824004580007124998),(413,8560329682331811217561),(414,108311694327940),(415,109411205955716),(416,116008275722372),(417,4612194960923569856553),(421,9298127387684947132540),(422,73752887684684622807072900),(423,30225949719762040749342724),(428,116561924366468),(429,1013429225250824244),(431,68726255427661),(435,117661570228358),(436,126457864577158),(438,3726625152843020312601),(441,3837283095438514528281),(442,1139543212379906212),(443,631425893818105604367531368622),(445,1837526928123871308),(447,112709740839044),(449,113809252466820),(451,9798992004),(452,8412706195644597207193),(454,604183656060532902276514807956),(455,604183655986736918782690312340),(456,13429734148748914237484),(457,1761352),(458,76473561133181838802059428),(470,40545916533931333520950476380175540245),(472,631425591586632693458822234302),(473,7637744768020833730696),(476,1085494519158989007),(478,69823804943402543954854023),(480,7674566194725924208775),(481,14430142548),(482,4612194982366664065072),(483,1153061705292939440),(488,73752924623199417563848764),(489,277330608876325199904686833680),(495,1148536114761842854),(496,15436415081),(502,981902380739747986),(505,13221199957),(511,968375087236694163),(512,72845455346594921403482248),(513,8302007727797067497608),(514,986405427121127564),(516,990910679573102740),(518,7674638256168252833927),(520,9261364524272049627284),(521,8449599695888791535749),(522,594282553745472044725884289164),(523,1630359),(524,1144046262788145343),(536,1031424932129742981),(539,1148550409084174512),(540,53331213426705),(541,563005484866117705),(543,118207298977924),(544,959367887847833774),(545,1135007168165814357),(550,77077470433476616742158483),(566,3136275284443231625238),(576,8523368657784918950023),(589,68725986992196),(590,486445941139349577),(592,9003042556542897758381),(593,9335137996365679403184),(595,1139537714687090857),(596,2854838430085597199352003123322540433545199764),(598,14228693133),(599,57733181584613656612864136),(602,1062977070777794724),(605,9408924951217289207968),(613,9408924972660920205478),(618,4612194985665198686249),(624,4169324488765286457369),(630,83572547723273),(631,40546241087151246336802813209816236200),(632,604187283169807925965410730001),(633,633898145016045479704567029927),(634,40546139675099903163493854070885802131),(635,77077544414117043620905126),(636,1144052860663316666),(639,959376134184804486),(640,118210386124864),(641,9002857885867424759941),(642,7121298996998146695318),(653,1080994217999302828),(655,140200014946457),(665,1144046262788145326),(667,14362927238),(672,4169401049959085973521),(673,8818367923833254756502),(686,1022438075987951764),(699,9408938480160462250162),(704,563009882509778964),(706,68726724976693),(709,55617266090229096805867612),(710,77682819061743790233108658),(717,1153060608667254972),(719,46733271146521),(721,72544293960510362747142292),(734,8043708269820587851908),(740,37886811428492233440982372511692529737),(741,1144052860663341242),(742,31433584105133885452500996),(743,218254266122244),(744,73752813884183233489453203),(745,1751958533056086060),(746,8117490733720645304465),(747,1842018978516606982),(748,7748447747163028619411),(749,9445602264933595545753),(750,76472970819332340091977876),(751,6493974569610130817159),(752,9002970478057132277924),(753,130307430326404),(754,963870935840120964),(755,15302197353),(756,3578997148809330630676),(758,981902380739747991),(759,77380661434362020106969276),(760,1783483730447679532),(761,53331213099025),(762,76473782561672966145056988),(763,9445872513900143747292),(764,14295687315),(765,8301863595016805597320),(766,963863239258685577),(767,1153060608667254963),(768,121510263562405),(769,68916889244808477129744544),(771,9482766002593493065876),(772,563012082606809141),(773,9408979022453182972082),(776,7342659925882862485639),(777,62128917127200),(778,508960090381033489),(779,138550613057660),(780,10805321820),(781,626473226744648405331644784657),(784,9002880406064719110292),(785,62128917282889),(786,80273342496840),(787,9003096605238333579428),(789,6789122479188201316485),(791,1076461478293684399),(792,972895731307823254),(794,139647775719556),(795,815243901531111464),(796,117657543164036),(797,100065357119620),(799,138546787024920),(802,8523251547150365327510),(807,8560113501852780404871),(809,1080943082923106385),(812,1144032513120985220),(816,684627416702812184),(820,564568365877355874538238672920),(821,8412399913481976782872),(829,68009936535594184767242373),(830,8523251547150365376647),(831,116562259910788),(832,1008886589873487968),(834,1139534415213011140),(835,12645591728132),(836,1071983720276615337),(837,1026938374059368485),(838,4169459613798484222000),(839,1008926177124515936),(840,9445881522747994710199),(841,824258249356419222),(842,9408663730893022765206),(844,105015844151461),(846,990910679572848773),(851,1139534415213011077),(856,9445881522748665733303),(857,3984965149812410720297),(863,1144046253257596960),(865,1071983720074371111),(868,55529364168745),(876,9003002018100078477460),(880,15301681193),(888,9408979020804318355649),(892,887309742174822532),(893,125358352932996),(894,1139531663681945745),(896,633901773527669425848832401556),(897,1153060608667295932),(898,9999654948),(905,470472832268330705502861557768),(913,1148518521837527193),(928,68725986992148),(933,7969952812678377578646),(935,73753035317191154599231637),(944,9999712309),(948,101167217877125),(949,855785096552554646),(951,77077323026176458423279776),(952,65289263100601720005361797),(954,139653278244933),(955,633901773675301922483341869216),(956,846776246486589580),(957,12953575596),(958,7969862735735947444360),(959,9408979022452780179644),(960,8302025742199402438809),(963,119307280056392),(964,1148519072331514006),(965,1071984270166999175),(966,101709120864280),(967,106115288473640),(968,9445881522748867313852),(969,9408979022453115945148),(970,9003051565391419875492),(971,7932928714643804045465),(972,9445872508951536042172),(973,1153060608666992819),(976,9408924951217222000800),(977,139100570427539),(978,77380144655278989490192553),(979,436899746289295377),(984,554661822953447983371139596436),(986,945853788350218387),(987,945856537129287827),(988,1139511873076895892),(991,896315841649459334),(992,118210453495989),(993,1153060607593250925),(994,950360688727212182),(995,1148557008301629628),(996,1040432131384615062),(998,9445872482560236716185),(999,743151116342337574),(1000,7932928701997742456968),(1002,139100905971886),(1003,9002970490152766119957),(1004,15905824828),(1005,9335097462319832735908),(1006,7674768860557446594696),(1007,9002839870919159234708),(1009,968378385838825638),(1010,9335151503865624019122),(1011,11073396756),(1012,454910296507981865),(1013,9445818439364708327584),(1014,4169401060404647960601),(1015,17047519337),(1016,116561924366501),(1018,4169292949822187552793),(1020,62128916733969),(1021,55531511914569),(1025,68725651284021),(1026,83015275585556),(1028,328785314934104086),(1029,9002857885867559002276),(1032,9445881522746383933623),(1033,4169401049959085973529),(1035,7969862735735947444372),(1037,106115557138606),(1038,12685058222),(1039,9408979020804653899959),(1040,9002839869819446468756),(1041,1103486374659940518),(1043,13221142548),(1044,1153061709319880894),(1045,117660697501712),(1048,68727060865116),(1049,1148549856643383348),(1051,869299194305118384),(1052,990909028627644563),(1053,7674638263316085088398),(1054,77380661362273086229291161),(1055,3726571094801937383449),(1057,594278926303732231058777817224),(1058,594278926303732227210487120008),(1059,1139529467276443801),(1060,990912327162527892),(1061,9999974485),(1063,9445818464106941358256),(1064,3837251556495415623705),(1065,563003285440045109),(1066,8117414164280642797713),(1067,968380035106267302),(1068,972895730301067411),(1071,896317493198864519),(1075,563005485268770889),(1077,569509848836932697064733999257),(1078,68727060865084),(1081,4612194982366663966756),(1083,1139511872942538905),(1084,4169432575156343152648),(1085,1139548160517644476),(1086,119860593524808),(1087,1126004373065261234),(1088,9408708773487305965734),(1089,846777897163235461),(1090,846777897162416149),(1091,990895284665188500),(1096,1153061155536502808),(1097,1085494519158849702),(1099,108311694311431),(1100,508966136420106257),(1101,8523224525002509566087),(1102,8449437547608159715461),(1103,864790645398749248),(1104,77380661434328480975610037),(1106,869295895434543257),(1108,8117414159882596286597),(1110,138553766936681),(1111,972895731106570390),(1113,1135006623040979068),(1114,77380587606848379209392302),(1115,9335137996365948010660),(1117,9002835366218141188244),(1119,9445602264933595349041),(1120,1135032458745126981),(1123,14026547292),(1125,9003002018649833898131),(1126,4169432588350818648072),(1127,77380144857966262831538351),(1128,4169432570756484874248),(1129,508942496047636512),(1131,42041906573286160531337529889851080849),(1133,140198000787508),(1134,4169459613796873543697),(1135,106115355779217),(1136,17114333248),(1137,68726725288021),(1138,139100503318681),(1139,14429888659),(1140,123151745187864),(1141,1135039063399170237),(1142,9408708772936409096342),(1143,9002880406064719110308),(1144,4169459613797343305769),(1145,1581247),(1146,131957302001805),(1147,8302007711856162185364),(1148,1148518522240155798),(1149,9002857884217955745829),(1150,1148533915738488982),(1151,1148557009375502556),(1153,7895674864299965448217),(1154,3910970977696532979718),(1155,950360136823750788),(1157,6789226065828122886280),(1158,1148557009039925461),(1159,855785096552431751),(1160,855784546461073543),(1161,9408708772937214402710),(1162,68725651284027),(1163,8781695141208057888974),(1164,1153027619761234080),(1165,7859141737249454194841),(1166,8449437548707872800916),(1170,98967322140813),(1173,968378385771675814),(1174,1040457421293019305),(1175,7305658333200229924999),(1176,1153060608063275196),(1177,141295566585920),(1178,959366236768223379),(1179,1761462),(1180,9445881522748464226476),(1182,73752924623204367514050724),(1183,7305658334849832984711),(1184,1148550411634647238),(1186,12684009508),(1187,7969961829224420925593),(1188,7121289988698641997972),(1190,9445746396616225054880),(1191,9335178527112722571438),(1193,68725986992188),(1194,9003096605238333579460),(1195,4169450606598088564777),(1197,1148519072331612326),(1198,981897982156013608),(1199,1148557009375174839),(1200,6494042131851214160008),(1201,7674566190327542120583),(1203,77380661380311125580972207),(1204,815235105438089240),(1205,77077544427643235665805481),(1206,77077581330138582339649705),(1207,9335043388884110278804),(1208,9002826357371028406420),(1209,9335178533710396661980),(1210,1153060608197492910),(1212,1148557009174143166),(1214,828761848916770969),(1215,9002826357370961297556),(1216,9408915964910768808070),(1217,7342632904285098229892),(1218,1040432131183337622),(1220,6789226075724599992467),(1222,72846340961463739788607638),(1224,77380587606840682627981486),(1225,3837359656632179826705),(1226,1148557009576755393),(1227,436871705521192977),(1228,851279296895164548),(1229,9445872513900344991932),(1231,1040435979809603719),(1232,55531042054164),(1233,604186074354943536044875063464),(1235,1148519072331514009),(1236,9445881522747994513591),(1237,72845418439608621499465870),(1238,292756517445337105),(1239,633901773675301928532467703975),(1240,17114431560),(1241,73753182891143744342892677),(1242,9408884439714383716527),(1243,8707854109071898083473),(1244,1144046262788300974),(1245,328798508603834385),(1246,1130507972356915350),(1248,65287897906426778783719557),(1249,9445602261634725052561),(1252,8117526762517664243845),(1253,9335065932723455115348),(1254,9335083949870810767524),(1255,9408681751339047633046),(1256,34156139369260887908556841),(1257,1031444175731146949),(1258,436884902144081945),(1259,950363987329343654),(1261,277330607695589446404731625488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755658,get4 s2755658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146428a830909f1 0xc1a049c3810572 0x27204bc4b90302 0xfa43f2409b84de) (w 0x2c1aa8394815b 0x19da137c56d030a 0xd1438c86af01a6 0xa343058515012e)) (q (w 0x3a41f580110526 0x2b4137843f07fe 0x139c2b68251092e 0xd9400c84c106ba) (w 0x6044bf409786c2 0x45c27c8309055f 0x2d42ec828d0ac6 0x94424b80e907d6))) (q (q (w 0xc1c49541178ada 0x31c15fc27905ce 0x94408b833f030a 0xd9400c84c10ada) (w 0x18f208bc0970702 0x12e21aac66309e2 0x140c012836391d6 0xffc4c18185113a)) (q (w 0x13942b68251092e 0xc1a1b7c0190982 0x9415f437985ce 0x94424b81850972) (w 0xafe00c84c10ada 0xfac27a809b0971 0x125c15f843f06b2 0xdbc1b2856d04a2)))) (q (q (q (w 0x1efa04dc097022e 0x12ac4758279016a 0x15b412881170136 0x25c1b2801909ca) (w 0x26e1ff843e812f 0x10c414989891305 0x1ee427c411784a2 0xae412888210612)) (q (w 0xafc04887be857f 0xd9c1c285ed0ac6 0x125c142885f0512 0x64260856d04a2) (w 0xbac1b142bf812e 0x199a1b1c56d04da 0x8941b7c6a31206 0x139c26786a30dce))) (q (q (w 0x2d41b18278870b 0xd9c1be83590ada 0x212004c009001a 0xc1c1df81f103f6) (w 0x1c244dd864b035a 0xd7435186670dce 0xdc04f8417051a 0x24063833f0072)) (q (w 0x45c04b82bf051e 0x94426784e70982 0x2600c84e5092e 0x1a8c33380d30e11) (w 0x15b400484b9068a 0x130408b809706ba 0x2624b801909ce 0x15b4004837904f1))))) (q (q (q (q (w 0x642608417051a 0x5ac1c2400984a2 0x45c15f828f0012 0x1cd404b80190982) (w 0x2600c84e5012e 0xa3401e80e5067d 0x9440c28181060e 0xcfc1ab8362810b)) (q (w 0xf41b3837d01ca 0x125c1868285051a 0x1394260800904a2 0x178204bc81d0032) (w 0x13042b68251010a 0x25e04b80090032 0x2a042c0850971 0x104c4d9842d0746))) (q (q (w 0x24c04241178ada 0x24d414684f506a2 0x158c08b833f01d2 0xd941b083e309fe) (w 0x125c2608009012e 0x2600c856d04a2 0x103c22b847b09f1 0x21621983e306a2)) (q (w 0x10cc04284790021 0x158c07489350ba2 0x15b424b825107c6 0x16441d188ea810b) (w 0x104c0c289b304f2 0x169420c40938ada 0x68c266828d0776 0x334049409781e2)))) (q (q (q (w 0x10fc05c80848127 0xf8c2b180970126 0x13942b68251092e 0x9e2042c0090032) (w 0x24e2b6818105d2 0x78412581a10a85 0xabc04bc00904a2 0x15b405c82510ba2)) (q (w 0x18bc12540b9892e 0x2084167881b022f 0x15b4128828f0c42 0x45c0f041ad8012) (w 0x39405c41f1856a 0x7ee2bc84f68173 0xabe2b68251055d 0x103c15380eb0679))) (q (q (w 0x25c27c85cb0702 0x125c12885630172 0x3ac1c142bf8ada 0x14cc13c828d030a) (w 0xafc0ef82b50572 0x6427284cd03f6 0x9442b180b90012 0x9e20fdc56d092e)) (q (w 0x68c12582b504fa 0x6415781fb097e 0x9442b180b90012 0x7ee149856d092e) (w 0x274c0e98457081d 0x24c12581e10a62 0x240fd85730aea 0x125c1288563010a)))))) (q (q (q (q (q (w 0x7c413a40938ada 0x125c2b180931042 0x24e004856d04a2 0x23ac00184590261) (w 0x9bc4e681ba8007 0x15b413684b90006 0x1672001c3e513a6 0x614483413188ae)) (q (w 0x18bc298800304f2 0x125c125809703c2 0x64272856d04a2 0xe04980b90012) (w 0x6ee35188d10e69 0x7c62b681811279 0x7ee2998309133d 0x139412881a3099a))) (q (q (w 0x77c1be80090032 0x125c1a881f10006 0x61416a82788497 0x24c001824b0682) (w 0x7c405c856d04a2 0x7ea049c49706a2 0x25a0efc25103be 0x68c26681df01d6)) (q (w 0x139404980cd06fe 0xdf405c80090032 0x24e24b835103e2 0x23ba0efc3090831) (w 0x15b417a881b0302 0x3c2bb841883f7 0x92c29687388497 0x24c272856d04a2)))) (q (q (q (w 0x2424b81a3099a 0x9444cf8019010a 0x92e06f889a810b 0x9e428b82d70005) (w 0x10c40c289b3054e 0x24c0428387019a 0x2e42b68251092e 0x19f431781fa8007)) (q (w 0x68c2668251051e 0x7ea042c009092e 0x24e147876b041e 0xb3c40d82db022d) (w 0x24c04883870a06 0x94414781ad010a 0xe1a042c0090ada 0x3bc44d8091818e))) (q (q (w 0x3c444d409384a2 0x24c44e83870173 0x23e43b2409384a2 0x33600c84e504a2) (w 0x6840d9816b12e1 0x45e02882510322 0x45c495827f0199 0x133c39a856d04a2)) (q (w 0x139c35582930ce6 0x33600c84e50e2a 0x3f40a084690e85 0x19cc02880cd013e) (w 0x1bcc39a80930526 0x1c5427386ab010a 0x10a2049c01909ca 0x13e422680cd88ce))))) (q (q (q (q (w 0x10bc05a809d057a 0x3a41f588590ac6 0x94424b87350126 0x2400c84e50ada) (w 0x119c27c40938006 0x158c21482bd0866 0x2761f58859013a 0x133414682151039)) (q (w 0x1fd40b5819104f2 0x94404e866706de 0x1f7a08bc0e5044a 0x125c08b829301aa) (w 0x6427384cf0ada 0x45e04980030012 0x10c4149824b070d 0x3c41b741ad84a2))) (q (q (w 0x9dc44e816b070e 0x82a0fdc56d04a2 0x4ec077864b05ce 0xb04256801d11a6) (w 0xe1c0c282790972 0x14e41df84fb133e 0x9fc266852111e2 0x94424b81fb0502)) (q (w 0x89404280030012 0x1394267856d0596 0x6b400c84e70126 0x77c14641fb822e) (w 0x10c0c883bd099a 0x6040db81b1070e 0x94424b816b030a 0x2400c84e5099e)))) (q (q (q (w 0xb5417380968363 0x6c60d8827903bf 0x15b4128811703f6 0x6c208bc093044a) (w 0x894077856d04a2 0x22ec04e41b18e12 0x1c240d8809d81d2 0x15b41288497022e)) (q (w 0x45e04980030012 0x15b412884970139 0x171a04ec0030012 0xa3425f85ab08ce) (w 0x94404b83090af2 0x6c6042801909ca 0x77c13c81810d5e 0x139c351856d04a2))) (q (q (w 0x45c35180ef0032 0x1ca208bc01909ce 0x19943fa819111f2 0x22ca0fdc2250e0e) (w 0xbc429c83190b02 0x644266828d0a42 0x82e11282510fea 0xbc429c85810631)) (q (w 0x68c266828d0a42 0x944105867512d2 0x1c62105c225013e 0x31c1c381a311f2) (w 0x9440fd820b016a 0x82e05881ac83f7 0x14b44ae882703e1 0x133435784710362))))))) (q (q (q (q (q (q (w 0x1a8435186370346 0x24267849703f6 0x6427380930006 0x6c608b820b013e) (w 0x1c220fdc0ef0d45 0x34407c805101de 0x199c0788968841f 0x6c40fd809f041e)) (q (w 0x6427381170416 0x21407786e6822f 0xa415581928363 0x6140c08387012e) (w 0x9e400c84cf02d6 0x1bbc2b68251013a 0x1b8c0ef80510dce 0x6c400c84e70d36))) (q (q (w 0x24e08b80850126 0x68c048c0b50121 0x6c40428093113e 0x82c3ef4093822e) (w 0x24c32f809d8526 0x2142b681170362 0x4ac17588fa8127 0x27c39a8709044a)) (q (w 0x15b4128820f016b 0x45e37386a30cce 0x139c27281ad01de 0x4ae04980850032) (w 0x4ac07480d5022d 0x21400c84e709ca 0x26e426641178126 0x1cac0c8898511f2)))) (q (q (q (w 0x79411281410fea 0x199c05a87350e12 0x2d635186e704a2 0x27608b856d0139) (w 0x44174812f03e1 0x15d42468465012e 0xfac42c85630852 0x45c04e80b5015a)) (q (w 0x139c0048003010a 0x15b4049801909ca 0xa32001c49704a2 0xe1c0d184cd0832) (w 0x27405a80ad04de 0x139c0048085022e 0x15b4049801909ca 0x25e001849704a2))) (q (q (w 0x4ae2cb84930b39 0xe1c0c2809104f1 0x13340d081a30faa 0x24c00480970776) (w 0xc24b82510ada 0x13342d4828c812f 0x11dc13783870346 0x45c04e80b5015a)) (q (w 0x13942738009010a 0x9442b680930032 0xe04b8003092e 0xfb44e689990261) (w 0x129c2d484cd06ca 0x125c305828d0612 0x15c42b281a30006 0x4c421140098a2a))))) (q (q (q (q (w 0xe741bb40198256 0x26644e684b90846 0xc3c18484a70032 0x15c42b28003092e) (w 0x25e421140858a2a 0x125c25989cd097a 0x62049c5150aca 0x7cc4b540198ae2)) (q (w 0x21404980191332 0x1594001849706ca 0x16842cb40198a2a 0x133427b82ed0ae2) (w 0x125c00482570032 0x3c28a85650346 0x109448684268013 0x145400480df01e2))) (q (q (w 0x56c1274009801e 0xaa419b84590752 0x11bc2d485a10516 0x12e449281a3099a) (w 0x24b4001856b092e 0xa5c17f83308033 0x158c2d3828c810b 0x25e22c800e8127)) (q (w 0x25c1d4893f049d 0x61c25080190842 0x274c25c8999124a 0x24b400780030ad6) (w 0xe1c07581a3092e 0x25e06684248033 0x27617f828b052e 0x1a8c39b83430dcd)))) (q (q (q (w 0x16a414540ad8e6a 0x192a066c1a3016b 0x1cd437388dd125e 0x37e23f84670f0e) (w 0x200c21e892f0c99 0x2941a7411791ba 0x10f424d83f5002a 0x254c3a140158f0e)) (q (w 0xa41638015022e 0x69c3a240158716 0x2963b186ad0e2e 0x1ad434b81a70d75) (w 0x5605280150d82 0x1ba4052c43d0c45 0x5437986e30dea 0x1264066810301be))) (q (q (w 0x25c2668521099e 0x24b424b84c9013a 0x5600183870346 0x1b9446e893f0c91) (w 0x25c00a87070e4a 0x3c0758019013a 0x148426484cf0012 0xe1c0d18497099a)) (q (w 0xc2412b899e802b 0x14bc00a851903c2 0x3c0d18497099a 0x274c2584015870e) (w 0x14bc0f084250a32 0x16ac2aa8257097a 0xbfc2db89bd051a 0x273c0f04019892e)))))) (q (q (q (q (q (w 0x1e544da8177012f 0xaa43c4409d89ce 0x10942b589d3013a 0xd9401e80190006) (w 0xe1c00a81a3001e 0xe1c00a8365084e 0x116442284148033 0x24940c381ed0a32)) (q (w 0xe401b800f0006 0x10844e98387002a 0xa5c1d840cd8032 0x12f41848645137a) (w 0x33425c84b70a32 0x125c2b589d30842 0xf4004800f0346 0x33600c8387002a))) (q (q (w 0x68c263803d0169 0x266409640b5892e 0x12c425981db073a 0x155412b81e10a32) (w 0xd6a06fc003092e 0xa341788103815a 0xa5c08080ff01be 0x68c00189b5016a)) (q (w 0x108c01e8009001e 0x5400c8365019a 0x12342d540b5870e 0x40c21140df937a) (w 0x37c17882ff0006 0x33421180b5097a 0xf41b280090346 0x261c380150032)))) (q (q (q (w 0x139c34a81770c9d 0xf400c8009016b 0x2b2004c387002a 0x36200ac28d05e2) (w 0xd9435c80370e0a 0xe1c004800302d6 0x12cc2aa80148033 0x146435c80190fb6)) (q (w 0x2d41b2800f0006 0xe1c0d1803d11da 0x68c4da8097092e 0x1f7200ac387007a) (w 0x20a00cc491091e 0x53425c84ad0cfe 0x642e38515139a 0x95c0f08217049a))) (q (q (w 0x26f414685ab0aaa 0xc24b81870612 0x2d401c8037001e 0xe1c0d1803d11da) (w 0x253a00cc015097a 0x1672041c1d9073a 0x20c25c899908ba 0x146405a8003092e)) (q (w 0xa342aa800f0032 0xe1c01e81a3137a 0x6423785c68033 0xf447689bd0b56) (w 0xe1c00a84bd0346 0xc15440158622 0xe1c01e81a30f12 0xe6c0444019802a))))) (q (q (q (q (w 0x20e46f81530102 0xe9c1d0839b09dd 0xcb410b4097874a 0x16aa056c52f0b56) (w 0x125c19689a3097a 0x26640a48336816b 0x125c2d584bd0966 0xc4de828b016a)) (q (w 0x68c17f828d0aaa 0xca205ac387007a 0x25c06780b5065e 0x146424b80030aaa) (w 0x26f414580ad03c2 0xbfc14682570072 0x25e1c3803d0346 0x99c1aa80ab0e35))) (q (q (w 0xe7425c816b0d72 0x78428c8097092e 0x155412b8083015a 0xbfc4de828d0516) (w 0x3c0d180030032 0xe401e803706ca 0xc0a00cc015070e 0xbfc15440398ac2)) (q (w 0x274c01c828d1306 0x68c00180190ad6 0xe1c01e8009001e 0x274c04e4009802a) (w 0x5dc4b640158ad6 0x24c1cf82570966 0x1a242738497013a 0x642aa88f88033)))) (q (q (q (w 0xf4004801507da 0xe1c00781a306ca 0x5612b86988013 0x14244aa860106e9) (w 0x9d412a83868033 0x20e138856d030a 0x272a049c5b11021 0x38c2f24097889e)) (q (w 0x2b617d8504813b 0x100a05ac5511321 0x16ec45a40cd8842 0x3660ad8230819f) (w 0x1dda06fc0a104cd 0xa5427940ff8b76 0x9601287708203 0xb2a081c0ab07ed))) (q (q (w 0x81c0d241178356 0x1d8a095c547098e 0xe1a097c71709ba 0x4c608a81110016) (w 0xcfc1a089470c75 0x68606089488327 0x4aa0d2c0b71195 0x125c0c2817b0cfe)) (q (w 0x15b427289550c4e 0x69e16c887a8257 0x6b612182a10671 0x10920d8c2510511) (w 0x17220edc3ef01e6 0x1b3a0efc2dd0932 0x1cac0af81df051e 0x27c24c81ab000a)))))))) (q (q (q (q (q (q (q (w 0x77e37380ab0d72 0x26b407d802f0bad 0xeac1bd83d3027a 0x34c1af843b06da) (w 0x21b40f6c051068e 0x1fa435c80050e62 0x13540f641f18932 0x23c2f888510406)) (q (w 0xcac2e781f10586 0x1fa435c80050e62 0x136c028816f0932 0x6ea047c0a90146) (w 0x7b406985350062 0xd1c26d81ab0e62 0x1fa435c800500a2 0x23e4d0808f0932))) (q (q (w 0x268404f814b0bb9 0x1cac0d5808f0e6e 0x12643f486b9000a 0x1ce2051c1df011f) (w 0x57c1b683bf0ede 0x1cac1a383f9086a 0x1fa435c8499000a 0x28c04786e703b6)) (q (w 0x28e001872e811f 0xb22015c1410055 0xd4c20440a9843e 0x5be2b586268297) (w 0x27020ddc3010d71 0x15542ce41db8176 0x6b62da81ac83bf 0x12ea051c0a30d9d)))) (q (q (q (w 0x11ac0e941ed853a 0x25cc222845303e3 0x7b40dd41f38ae2 0xce4193886a83db) (w 0xb7c0dd41fb852e 0x7c623081f08417 0x22ea107c36509ed 0x18415142158aa6)) (q (w 0x2582084c1070212 0x2122118c2d101b2 0x231c043424b8892 0x9362408386810f) (w 0x246a127c0e10901 0xe1a133c2510526 0x87205bc0c9016e 0x6ea10ec2ff03ba))) (q (q (w 0xa3c0d8426d851e 0x3c4074838684df 0xd4019828a81d3 0x9fe237871884fb) (w 0xcea140c7c10375 0x16d438c42a189d2 0xa5c0ab87eb0547 0xac40ee42a78e2a)) (q (w 0x7a60f481ba8557 0x1c3a157c2e505e5 0xac617e871902ce 0x8fa15cc2950f49) (w 0x52419b81270226 0xaf617e8435013e 0xaf417989970c8d 0x198c17e82b90d3e))))) (q (q (q (q (w 0x201405642b98e16 0x4fc16883230d3e 0xaf6331870b0c8e 0x59400e80270385) (w 0x275c205840f084e 0xa5408080ad1046 0x1b24386401d8466 0x17e444b40278d3e)) (q (w 0x9c1ab80fb0d0e 0x15ac01340ad827e 0x1c1c21a80ad0db2 0x29c04f8647087a) (w 0x1a7c27686630142 0xaf404f801d0e12 0x10f4383843505fa 0x1c5c15c82d10582))) (q (q (w 0x26aa00ec70b0562 0x274c03ac19f00ea 0x102c0d283e50682 0x12a2053c3570ad6) (w 0x85a056c3d50a56 0x462039c19f00e6 0x149c387410184b2 0x40419e80730233)) (q (w 0xfec0b280ad13a6 0xd5c1a880a7084e 0x1c1c21a82fd004e 0x8cc17082c1087a) (w 0x56c48c82b905a2 0xa9c1588717003a 0x1ce13f870b0e2a 0x1cc20486d9084d)))) (q (q (q (w 0x2464013856b086a 0xae4160801d02b6 0x1c5c385843d0e0e 0x1c5413f82a70562) (w 0xa9c15c82c10ec2 0x1a7a00ec27f0e2a 0x91c1218647132e 0x2341ed887c804f)) (q (w 0x19c1688235080a 0x72039c2471392 0x1c6200ec7150546 0x46410b408d886e) (w 0x234168819f00f6 0xb44443407b85fa 0x2360a48233047e 0x10240058479084d))) (q (q (w 0x4b4125802100da 0x191c09f84848043 0x17e403d862500e6 0x1c2c33180ab0e0e) (w 0x21f2036c08d0292 0x1a403581e100ea 0x265c01086470c4a 0x45408887410e0e)) (q (w 0x1f409681270226 0xbf40a4808d00da 0x1c2c38a82b10e2e 0x74153866304fe) (w 0x46c04340218d3e 0x189403880eb0272 0x265c2fc80c90c8e 0x5243a08707004e)))))) (q (q (q (q (q (w 0xac438b82fd013e 0x198c13f870b0e2a 0x9e34f801d054e 0x1c1c036c0ab0e81) (w 0x1c5c38c89b108b2 0x9fc38587150562 0x9c01082a70cc6 0x1c6430c87a08043)) (q (w 0x1c2c38a801d0042 0x90c41b401d84fe 0xcca010c2dd051e 0x1c642da821d03d6) (w 0xa3c17e82dd0042 0x1c5400e81bb04a2 0x860bf81a0803b 0x9e4e48839070d))) (q (q (w 0x1252039c171093d 0x3a4126407587b2 0xe1c0d187c480f7 0x140dd407b80f6) (w 0x1f617e890e800b 0x21e39687e90e11 0x52a046c02d0b99 0x16f2053c00b01ea)) (q (w 0x2e005800f0022 0xf940c4400f88a6 0x2b60a683c08023 0x221203ac15d00e9) (w 0x21b44d088730582 0x2a080c4d3068e 0x2a088c44b08ba 0x2a089c44708ae)))) (q (q (q (w 0x11440d2411588c2 0x46e16e81ba8233 0x205a093c9d3080d 0x11ec351414b81ba) (w 0xdc1b441658d5e 0x75c034883b0102 0xd4c202838c8103 0x3d403386d90826)) (q (w 0x32c0dd40f5828e 0x14a446785aa8197 0x2f605e81ba82ff 0x6ea0c4c14d1381) (w 0x16ec17141a184aa 0x75e14e81ba834b 0x6ea0bac1750375 0x9dc0dd41eb84e6))) (q (q (w 0x8763b481ba842f 0x6ea11ac76b0375 0xb6c0dd424784ea 0x31606281ba8497) (w 0x6ea126c2790375 0x1de40dd425584e2 0x31e06381ba84e3 0x6ea058c0b10375)) (q (w 0x15a40dd40c18182 0x9d62b781ba84e7 0x6ea13bc56d0375 0x5e40dd42798536) (w 0x9fe14881ba82f3 0x6ea147c2930375 0x94c0dd425184a2 0x5ee0bd81ba84a7))))) (q (q (q (q (w 0x6ea0c0c1810375 0x97c1544185830a 0xa4e12f82a48523 0x6ea0c3c25f030d) (w 0xba40dd429b85d6 0xa8e40581ba853b 0x6ea152c7df0375 0xaec0dd42a7903a)) (q (w 0xac644181ba8553 0x6ea15cc51f0375 0x1f540dd42bb9042 0xafe45081ba857b) (w 0x6ea161c8e70375 0x180c0dd427b84f6 0xb2e22081ba8593 0x6ea167c7810375))) (q (q (w 0x65c0dd42d5923a 0x35e06b81ba832f 0x6ea16bc6930375 0xe240dd42db91ca) (w 0xb7e2c581ba85bb 0x6ea170c7c90375 0x48c0dd42e38616 0xb9e4be81ba8247)) (q (w 0x6ea174c8770375 0x25240dd42eb8f46 0xbee2fd81ba85db 0x6ea099c25f0265) (w 0xec0dd43018c0e 0x24604881ba8077 0x6ea041c0830375 0x4ac0dd40038006)))) (q (q (q (w 0x6c60d881ba8257 0x6ea181c6170375 0x28c0dd426784ce 0x85610a81ba8147) (w 0x6ea084c25f0211 0x9bc0dd40218042 0x40608081ba84bf 0x6ee26f8227036d)) (q (w 0x9be39684d70939 0x12d2185c46f0e71 0xdc42a8819103a2 0xd140b584fb0a76) (w 0x22641e68117036a 0x89c02788790376 0x6ee0d584dd0a6a 0x7460da86c306e1))) (q (q (w 0x39607580e50c71 0xc66168832512cd 0xc8e22484590015 0xb8a192c30b0e55) (w 0x49a193c2a710aa 0x49e20d83e30ad6 0x8d2087c421021d 0x64c3304235851e)) (q (w 0x7b60b081ec8327 0xca605d80af06fd 0xcae27181170e69 0x39607283070271) (w 0xaa2192c43d0649 0xf2c32542a9813a 0xcb609d81610912 0xb0416387030e6d))))))) (q (q (q (q (q (q (w 0xce61f3834c865f 0xcee41482090a89 0xcf614d80bd048d 0x1b3c14b82ab03f5) (w 0x16d40a78305035a 0x96a0d6c7350dce 0x7ee2da83050292 0xf6c1d7847503a5)) (q (w 0x15e4168887e84b7 0xbfc0fd823f04ae 0xb043ec831883f7 0x16d4179825b1386) (w 0x17cc00e423f85fe 0x199c395823f0c96 0x1cd418581fb0466 0x76429489390e6e))) (q (q (w 0x6b439a85b503f6 0x184200ec6cf0dce 0xc242d541ad807a 0x8ce0eb814a83f7) (w 0x184a11fc4590ba9 0x22fc29e425b8282 0x11ec2e285fe8557 0xb4e16982d9130a)) (q (w 0xbce02a80e10209 0xfd2007c445001d 0x5e412a4319886a 0x1be410a433f84f2) (w 0x314167869d0812 0x23d409442cf84ce 0x3d606480f48253 0x19da1a0c4af0509)))) (q (q (q (w 0x110c36643438622 0x131c4c084c8869f 0xd5602586ce86a7 0x253423180750015) (w 0x1094395864b00eb 0x4ec0798141027a 0x1d609d807486b3 0x1bf419481310251)) (q (w 0x1dc03882d912ea 0xebc0444129908a 0x864030812900f2 0xf244e8853d02ca) (w 0x13ec09d80750e56 0x14d41ac866709ba 0xf34114407587de 0x1d418584228113))) (q (q (w 0x13ec26e80890c96 0x1424137407587de 0x1d627d80750e6a 0x22639a85ad0e71) (w 0x1b3a094c49d0e59 0x274433381650e46 0x1ce42d7872b0282 0x22426e81290a2e)) (q (w 0xaaa03ac4fb00ea 0x14c38483c9065a 0x1cac18a801d0b62 0x10d410284fb06aa) (w 0x146a029c5670efe 0xe8c2d88053107a 0xb942b3877f040a 0xc5400e84df0a6a))))) (q (q (q (q (w 0x1854415833480a7 0x14c3338293060a 0x1dfc21a81130126 0x1cac2d881ab0ace) (w 0xb9418a801d06aa 0xc842b2872c80a7 0x14c38d8319132a 0x55c10686ce8113)) (q (w 0x1c6c04480ab0cce 0x7cc39c405380a6 0x24e16d86ce8113 0xd04144805f0139) (w 0x5ac3458299032a 0x166c2ff826305b2 0xa82089c455065e 0x1294397816502d6))) (q (q (w 0x24c08984fb0d66 0xd1c36784d70b72 0x1cb438481510e36 0x55c37340938112) (w 0xc940f4871a8227 0xaa439b80c105be 0x1cb400e86cf041a 0x44c37381d70146)) (q (w 0x44e18a80a38e72 0x3140eb841d0295 0x75c070874a8253 0x4a40894131883a) (w 0x7ce060823282a3 0x19a20e6c1cd02c9 0x61439d87fb086a 0xc5407982ed067e)))) (q (q (q (w 0x7cc3c3811b0182 0x5460a881130e3a 0x3040a8841f0295 0xe1a0a8c11303ae) (w 0x107c0eb816301ae 0x7ce2dd827a81af 0x91a102c11b04a9 0x1a02106c2730416)) (q (w 0x44c0a880d70586 0x15442af824681af 0x86605e810482a3 0x8620bdc17b02c9) (w 0x384368825f006a 0x44c06b814f03ae 0xac206bc11308d2 0x1b7a10cc1d70236))) (q (q (w 0x1b6a031c06303da 0x4a4031834f0c46 0xa042bf86cb0432 0x4a63fd86d280c7) (w 0xd3c32083cb0905 0x15401a81b10d96 0x75c03180e10262 0x18e06b81130afe)) (q (w 0x194a010c24b0041 0x53c3e840e184ba 0x44c0eb8063017a 0x4c623c811080c7) (w 0x18c181811305ba 0x4b428a806e829f 0x38424184350b3a 0x7cc18081850302)))))) (q (q (q (q (q (w 0x2f40ab82e904f6 0x53c105827303ae 0x1be06b80630606 0x75c05881a10419) (w 0xcc410981e08163 0x237c1588021003e 0xba41798253070e 0x1bc0b080bd067a)) (q (w 0x82c139811303ae 0x7e03183030162 0x7e00f80bd0245 0x592010c0e305ad) (w 0x2fc087405980b2 0x1be0e4816480c7 0x1cb2058c47b0e55 0x137426b87350112))) (q (q (w 0x10ac1d181d281af 0x43e15c866c81c3 0x43c0a0846f0161 0x23e0478708821f) (w 0x11bc07781410e55 0x44e15c80ef0cce 0x23a091c47b0ccd 0x31c11f871d08f6)) (q (w 0x1a434782710d02 0x504326873b08fa 0xb8c1538123027a 0xc444cf898508ea) (w 0xc09d825108de 0x43c08982e102ca 0xc1c389408f8572 0x9dc16a82bb02d6)))) (q (q (q (w 0xb34173410f84a2 0x9442f382d70512 0x44e0b28043051e 0x44c00183e1021d) (w 0xbec02180bd02ca 0xbec2fe828f01b6 0x1edc14788f7083e 0x43e06d80bd042a)) (q (w 0x44e12880350511 0x41400d82d705cd 0x36c147813b0182 0x44c3db86808247) (w 0xa3c05e8105042a 0x48c06d810f0276 0x1543da8634821f 0xa3c10a810504a2))) (q (q (w 0x44c3db801280ab 0x2f4082821500aa 0x23c09d810f0286 0x4e09180db051e) (w 0x156234808f0e71 0x4e009808f0ced 0x1d1a087c4690e71 0x4c0a08055011e)) (q (w 0x644428870a8027 0x23e2b885ee80ab 0x103a089c9370d9d 0x48e2b3809f08b6) (w 0x7c209ec36b090d 0x5540ed414f88ce 0x6060aa862a82c3 0xcf2053c0c9014d))))) (q (q (q (q (w 0x56c159418584e6 0x662b2801882b7 0x9a01cc5550071 0x19c04c4027828e) (w 0x1ee074807a8133 0x1ed2074c1530461 0x51c19341a18626 0x74e2d6833a8393)) (q (w 0x5920ebc23702c9 0x8ec0b241db8472 0x5d60ba816483db 0x5920f8c22d02c9) (w 0x90c0b241f38482 0x84e2758164841b 0x59210cc4e702c9 0xa540b2422989d2))) (q (q (w 0x8c613c8164845b 0x592119c24502c9 0x7040b2422f845e 0x18603081648383) (w 0x59202fc05f02c9 0x15c0b2405d80ba 0x5e60bc816480af 0x59211bc29902c9)) (q (w 0x6540b2423984fe 0x6760ce8164832b 0x5920cdc19b02c9 0x6fc0b2417782ee) (w 0x6e60dc8164837f 0x5920ccc19902c9 0x70c0b241c5838a 0x72e0e581648387)))) (q (q (q (w 0x62a0b2c1c702c9 0x6ac0c3418b8356 0x6ae0d58290830f 0x61a08bc535022d) (w 0x61e25b84b103ee 0x13220e3c20d0395 0x1f5c13441f78336 0x5ac1e8423b8b0e)) (q (w 0x276a11dc56b0476 0x79e0db81b303ce 0xa2c198819505a1 0x8fe11680ef05fa) (w 0x592120c56b0971 0x8cc121c19b0452 0x22b40238756848b 0x68e0d18756848f))) (q (q (w 0x26340f6817702c9 0x138c01e803702cb 0x1c5c4568757048e 0x5920bbc12f0346) (w 0x6fc04d416581de 0x17c04d401b8036 0xb040fe409b846e 0x12d439384ad0b3e)) (q (w 0x26340f6850d02de 0x3bc00d809b0cea 0x131c1db836702ca 0x91c2718003092e) (w 0x1c5c09788ad0eae 0x59611681c6825f 0x8fa0b7c2370f2d 0x9d412641a383e6))))))))) (q (q (q (q (q (q (q (q (w 0x4be0bb812e837f 0x5de0cd822d0f11 0x71e2b982e51335 0x782123c2310665) (w 0x1ac2125c1ed045e 0x8b4440425d8b5a 0x364206425f8336 0x816065820484c7)) (q (w 0xe1a134c05f0cf5 0x902086c10d04fa 0x13f403942418aba 0x664078828a80e7) (w 0x9c60cd816e84df 0x92a0e6c2330399 0x8dc0b781cb04ae 0x3040bc825482df))) (q (q (w 0xcc01b86308183 0x26e0cd809a84f3 0xa2c14480150395 0x35412c8912802b) (w 0x148c0cd822a81ab 0x15c2ef41cb8452 0x5600a806e8457 0x1be14282090389)) (q (w 0x1d1a0e6c05d0399 0x1e3c3e6427b88f6 0xe5c0bf427d841a 0x143c0478595057a) (w 0x1cda047c2730ae2 0xc142ed417f88f6 0x22dc25187f084ff 0xad42ab824b0962)))) (q (q (q (w 0x159428487990bee 0x8bc0f142138426 0x4320f1c2290a4e 0x10840b1826901aa) (w 0x1522086c22d05fe 0xe1a0b1c3d70a26 0x96402cc05900be 0x8be0ba82a280bf)) (q (w 0x6c2134c47b0e5d 0x3c611c819901e2 0x9cc11c829d045d 0x11d423e800a8363) (w 0x2a12ec25d045f 0x16b423b8471011e 0xa461a2849a811f 0x16c43c782e504fd))) (q (q (w 0xa0c10481c284ff 0x7f41cc83dc8387 0x22e034808b0766 0x38c11b809b0029) (w 0x86424b81f90336 0x38c11b87888507 0x199c11b89a68527 0x184c39a42958336)) (q (w 0x1cac14cc1410e12 0x44c23d86e7052a 0xa76233829584d2 0x118400442a18d9e) (w 0xd4c296800d000e 0x125c10c8047098e 0x272003c2690336 0x56414485a30176))))) (q (q (q (q (w 0x199c2cd8555046e 0x3c08189a90f26 0xd1c39b85af08d6 0x1cd4003872d0c12) (w 0x66c14e86e70e12 0x1e13482950542 0x1e42004c01911fd 0x148c2d6881f03a6)) (q (w 0x66c0de83de801b 0x38405a8916801f 0x8cc2a5854507aa 0x135c0f184390c96) (w 0x59c004872d068e 0x1cdc39587090b5a 0x214c13482290a46 0x1b9c23d80070e56))) (q (q (w 0x7b40b1400988f6 0x131c2ab81fb029e 0x16cc11485230336 0x2423386cf016b) (w 0x1f8a003c269000e 0x44c17f822d0336 0x4a2004c00704d2 0x7da070c6cb087a)) (q (w 0x192a081c25f0abe 0x199c1e387f903e6 0x1cd42d882f904fe 0x1c13487370e56) (w 0x20c439641298012 0xf41a9414f8432 0x66c17f828b0206 0x40e12f855f045a)))) (q (q (q (w 0x1b3c081814f0e69 0x1cac21e800704d2 0x2a004c1290012 0x1cda081c47108ee) (w 0x1bc427d810311c6 0x8a40588545109e 0x2410685b50a46 0xc2a003c00704d2)) (q (w 0xe1a003c00708ce 0x94c0ba81b9041e 0xbac17480c102a2 0xa7c14d80bd030a) (w 0x1e2a004c00704d2 0x5d41c381e10a5e 0xba4060815104a6 0xa6c05e818505d6))) (q (q (w 0x9a41818009053e 0x8741844009800e 0x66c1ff807b050a 0x44c21482510472) (w 0x1c134800900f7 0x30607086d08013 0x952081c25104e1 0x12dc3a7839f11d6)) (q (w 0x8640bd82770966 0xa7c08180c1092e 0x1c134807b0afe 0xfcc25b40098012) (w 0x1ee24b817b04ee 0x7540bc81cd0ca9 0x4bc460834b0e2e 0x8e40cd80030396)))))) (q (q (q (q (q (w 0x8a431f87450dba 0xd3c03d80e08183 0x1bc15140e18da2 0x131c1c3855102f2) (w 0x8e40cd83ff01e2 0x23c06080e104a2 0x9a400485230452 0x86403d4009800e)) (q (w 0x6c4184828480df 0x1b3c12882390336 0x2400382690e6e 0x1c243fd872c80f7) (w 0x256a037c43d00de 0x23e12882390336 0x1c134806f00f5 0x26004872b0012))) (q (q (w 0x9a4003808f0d9d 0x15c076892e800f 0x22037c365033a 0xa4a003c00708ce) (w 0x1992004c2690336 0x1c94383800904b6 0x1b9436680070e3a 0x26003871b000e)) (q (w 0x66c14580ef0e35 0x1c13482ff045a 0x2600480070d9a 0x241148523001d) (w 0x1c6c00386cd04d2 0x52003c46f000e 0x11c1a98037007a 0x260cd84970432)))) (q (q (q (w 0x11ec007c0530dcd 0x237c1608084806f 0x244c3d882570ec2 0x120a01ec157052e) (w 0x36c01e864b079e 0x14e416c87c2807b 0x11e290852f0b42 0x41a029c1550ba9)) (q (w 0x1dc02180e5023a 0x253c0e8859d03b2 0x1fa439684970aca 0x10e403a864b02c2) (w 0x1c2421183c90c26 0x36c26f8145044a 0x11f408880470e56 0x3c112857104d2))) (q (q (w 0x1b3c23d800709be 0x10f401e404788f6 0x1b3c39588530dce 0xf623d80470e6e) (w 0x199c3958299001d 0x11e003847b007a 0x199c023806d0e6d 0x11bc23d872b007a)) (q (w 0x93201ec47b0e6a 0x20a023c0c71152 0x6ec33540758122 0x62203dc2271132) (w 0xfc41b9408381ba 0x1c241e487ed0bd2 0x199c00384df0e56 0x1d2042c6cf0572))))) (q (q (q (q (w 0xec33380050236 0x1cac37380a304da 0x11ec01e86cf010a 0x1cd423d830b000e) (w 0x1c6c1e1803b88f6 0x97439b403b8076 0xf601d847b0d9e 0xf203ac47b0039)) (q (w 0x4aa042c0b110a6 0x219c2c186d309f6 0x197436a852311b6 0x1212047c43d0076) (w 0x10f4015808f0026 0x1cea015c03d010a 0x23e26c873d0006 0x1cac474805507bd))) (q (q (w 0xac3688251011e 0x8d2015c007010a 0x14d403a405581c6 0x1622015c02b0076) (w 0x21621e849b0722 0x72015c46f0055 0xc5c242408f88ce 0x24542e9862d010a)) (q (w 0xb142c34085887a 0x121400986ca8123 0x10f4042885310ce 0x1d410f821b035e) (w 0x14d4003802b007a 0x9ec39540078076 0x1e23780070057 0x2c0b182090b35)))) (q (q (q (w 0x59c40f8939012e 0x118429185b308d6 0x1c23d871a807b 0x15c02e8386800f) (w 0xe1c035822a80af 0x2160a380f50016 0x104a026c13f0099 0x6a40f240978192)) (q (w 0x2fc02940a380a2 0x30606183868163 0x18d2061c19b0995 0x1afa057c0af0176) (w 0x9ba05dc39308f6 0x11ec3b240c785fa 0x1bdc499827c8193 0x5bc1ff805881c3))) (q (q (w 0x39611b82290336 0x3b623d86df0eb2 0x3863b3853501c1 0x2ec23d80ed0ced) (w 0x8dc07181048177 0x2ac09e83f681db 0xaba078c0ab01fa 0x3c439440f58b76)) (q (w 0x11ec38c847b0176 0xc1c0ed80808177 0x1c413781990082 0x8dc07680af00de) (w 0x195c36f806101ba 0x11ec33b813b0286 0x7c4057896e8083 0x1e3c11f80c703ae))))))) (q (q (q (q (q (q (w 0x10d421e87670dbe 0x120c23d86f70276 0x1be23d87650792 0x100408280670cb1) (w 0xf2c32b884b00c2 0x38421e8483077e 0x10437b878f00de 0x2ec09d847b0cee)) (q (w 0x1b7a020c47b0e32 0x11ec37b86570346 0x2ec09f81410276 0x10623d87290082) (w 0x2a030c19b10ad 0x1be28a847308f2 0xb4a038c47b0eb1 0x1bdc4ab84fb0632))) (q (q (w 0x1c643b283c908fe 0x1f9c0fe408188f6 0xadc11e851700d2 0x38c04082e5052e) (w 0x1d942b281170cae 0xb4a040c47b0e32 0x1bdc4ab84fb0262 0x1c643b283c908fe)) (q (w 0x163205dc0e308f6 0x18d409683eb04b2 0x56c0c082f300d2 0x2ec1728297056e) (w 0x38c0aa8081013e 0x159408b8657092e 0x1a623d87190eca 0x12e4343816b01bd)))) (q (q (q (w 0xbc1a2834900de 0x19dc236881309c2 0xf2436f856500d2 0x125c23d87190eca) (w 0x1d940528766805f 0x1d42034c47b0e32 0x1a4017806f8fd2 0x1c4020847b0e32)) (q (w 0x47c0c7800a805f 0xc3403b813908f2 0x11cc0a380ef05b2 0x20605585e880d3) (w 0xf6c02980ad015d 0x1a4005845d00d6 0x1d9a029c47908e6 0x20433b805310a6))) (q (q (w 0x11ec36f84390cae 0xffc021812080a7 0x5ac0578635020a 0x14340c184b503f2) (w 0x1c415b849709ca 0x24cc43382910ea2 0x38c0ab82971122 0x1bdc36f853501e6)) (q (w 0x11ec020802f00a6 0x3d403687668103 0x2ac4cb88f30cae 0x14c37b80810cee) (w 0xe4c017804108f6 0x77a029c3c3005f 0x11e4042406d8ab6 0x5f2040c5f90466))))) (q (q (q (q (w 0xf6c4db408588f2 0x17407440a58a16 0x1760a489c900ce 0x49a033c22103cd) (w 0x182055c45f08ca 0x11cc0404061845a 0xc8c06c40818ace 0x1e617b807f00f2)) (q (w 0x16203fc44f0155 0x3743be814b0166 0x1c6403787288157 0x2b6457838e80df) (w 0x14da057c54f0821 0x73a05dc1bd035a 0x66c4c640c792be 0x16602c810481b3))) (q (q (w 0x52058c3230161 0x8a40cd828900be 0x2cc0604015846e 0x5142fc805880bf) (w 0x16605f823701b6 0x49409981ef026d 0x51405f84590162 0x116c06340b180d6)) (q (w 0xe1c0cc807c8167 0x15c04c407d8bf2 0x17e403e81f300ba 0x1f619c838680bb) (w 0x1b7c3ac80610e71 0x18412d86f680c3 0x18633b87470eca 0x99204cc561133d)))) (q (q (q (w 0xb444c28555075a 0x14c03c83370582 0x138c0778623086a 0x14e17e813b0792) (w 0x98a03cc02f0e51 0x267c035806d0732 0x11e422d80270016 0x195c03c82e508e6)) (q (w 0x4ec09f873911e6 0x1d6427187670c26 0x17cc0298656804f 0x1ce403083c9090e) (w 0x1b7c013857f0b82 0x9e03087590dee 0x6cc1ab82610475 0x1a1c014802d070e))) (q (q (w 0x12402884e307c6 0x1d92014c1e50142 0x8943b24027804e 0x138c01381410146) (w 0x9e33b874700c2 0x9c016c47b0d9d 0x158405b840a80a7 0x5dc12f80eb0aaa)) (q (w 0x1944116805c80c3 0x70409a405d8dda 0x258c3c4855f0072 0xe1c075899f0456) (w 0x19423e806b014e 0x11d4030864300ae 0x66c31184350bf2 0x109c01d831100ba)))))) (q (q (q (q (q (w 0x4ec029802708f6 0x1cd4309813f0282 0x1cda01cc02708f6 0x11ec3098141006e) (w 0x2da01bc039004e 0x14e20484070132 0x15ac029847d0645 0x1b3c397872d0622)) (q (w 0x23341a2803700e6 0x9c23d84270076 0x1cd401c84e300a2 0x11ec395802708f6) (w 0x9c23d8667004e 0xde39c8469004f 0x18c201cc3550dcd 0x3e406980d106ba))) (q (q (w 0x5c342809f068a 0xa1200bc0510836 0xe439b403b832a 0x12e02586de8073) (w 0x9e01b846f004d 0xde333847b0ced 0x14e38e80410e35 0x1ce202ec2690eb1)) (q (w 0xbc39c401d803a 0xbe00387290e8e 0x6c0fc855f0171 0x8341168165038a) (w 0x91200dc19b0452 0x13407e86570086 0x7540408656809b 0x5040268123068a)))) (q (q (q (w 0x1d9c3a380010dee 0xfbc23d801b07c6 0x1ce42b3800c809b 0xbc114804d0e6e) (w 0x2d4087400d80ba 0x9c089800d00ba 0x15342ba824a801b 0x1fc2f186fb0bea)) (q (w 0x16e4342844f0d4e 0x13626780d70ace 0x662dc80190425 0x1863f7800106e9) (w 0x1cb401f83b51281 0x186030847b007f 0x1d1a032c17f0ecd 0xfbc00387390082))) (q (q (w 0x18626b806500c2 0x13423d80190fdd 0x174030806501ae 0x224a006c027001a) (w 0x6cc069819106ba 0xdd44aa816b068a 0x14427185650a12 0x2c29382108033)) (q (w 0xb940678931135e 0x116c2dd81c702d2 0x232005c5670dd6 0x20fc02884e30092) (w 0xbd2024c17101be 0x159c22d80ff034a 0x1a4288806c809b 0x190c22d82490512))))) (q (q (q (q (w 0x4fc02681ab0a02 0x20fc0c880490276 0x50401380190016 0x1d1c3a886df0092) (w 0x174013847b0032 0x34271802f00ca 0x16b434886ce8017 0x9c017800b0e72)) (q (w 0x19402e800d09c6 0x6400b806e8017 0xf4367401788f6 0x5c0448739010e) (w 0x9c02e80650016 0x2140c3400b801a 0x13942b58323012e 0x9aa006c3b9092e))) (q (q (w 0x238437b40178b7e 0x77400d87388033 0x6e00c81130452 0x17cc3a8817100cd) (w 0x11ec3af8079001a 0x1442718535003a 0x7423d80230036 0x17400580270a6a)) (q (w 0x90c02b8656801b 0x3642fc81ed0be6 0x8a423d80ef0002 0x30c18880ba8037) (w 0x66c00d87390a46 0x8a442980530226 0x43a00dc02b00ba 0x6e00d802388de)))) (q (q (q (w 0x17e43a882870051 0x2754404804905e2 0xb1c01787470282 0x44c077847b09c6) (w 0xfa014c01b08d2 0x17401487390d92 0x6c18a82c70356 0xdc005800d004e)) (q (w 0x3601c872a8017 0x6e3a8847b0e59 0x1c22013c0c90e69 0x1c39c40298726) (w 0x2e0058028807b 0x90201fc0070e51 0x161421a816b09f6 0x32024c0910442))) (q (q (w 0x3639587370126 0x1cbc00580db0029 0x11a400ac6cf0e6a 0x1cf407286d0809b) (w 0x54026800b0e86 0x16bc05f8700802b 0x1cb429a86090e6e 0x1cac39c80070842)) (q (w 0x434367404d8016 0x1ce4003804d0dce 0x11a400a800b0e56 0x8dc00440158056) (w 0x2c39787390d9e 0x1b42004c469002a 0x2c395873d0506 0x2292004c009002a)))))))) (q (q (q (q (q (q (w 0x16436740158336 0x26c085404d8016 0x422029c23701c6 0x37421c8641029a) (w 0x93c02f80530d96 0x2c026841d07c6 0x17c029404d862a 0x22029c41d03fe)) (q (w 0x1074055404d809a 0x1b9c02986c680b3 0x1e3400a86ce80a7 0x2c026805301e6) (w 0x14c079878d00b2 0xf400ac00b009a 0x2600480150082 0x1ce200ac5670165))) (q (q (w 0x24038800904d2 0x17e405381928013 0x11cc1f18279115e 0x3cc0a28107005e) (w 0x10649b800b01c6 0x2c23d80bf00f1 0x10623d87470082 0x2c020841d005d)) (q (w 0x138c014402f88d2 0x1b3c017c02f0012 0x2c00687348083 0xbc384400d805e) (w 0x1cd400a8738809b 0xbc38d87370082 0x103c10388fc80a7 0x1dc02d83511086)))) (q (q (q (w 0x36c2fc822f08fa 0xf244ab84fb034e 0x116c05f85350e12 0x15c430d864b02aa) (w 0x1ce400780410ace 0xbc39580090e6e 0x5c44a240598016 0x55402c872d11ae)) (q (w 0x2fc22d861b0c96 0x14d4005872b0ace 0x1c6c39c800f0ae2 0x14c004802f0e6e) (w 0xc344a7872c801f 0xbc00481b702e2 0x10c01a828d0082 0x158404e8387019a))) (q (q (w 0x46442380af004a 0x1040ac80bf031a 0x113c00584210ace 0xe4112871b0e6e) (w 0x11fc0068009005e 0xfbc01e400d801e 0x22006c02f001a 0x3e00682c705de)) (q (w 0x8bc19189d30149 0x192c39c847d08ea 0x3e0178735001e 0x2400786c90e59) (w 0xf400682c7005e 0xbc395801d005e 0x11f4058822e801f 0x192c2fc873900b6))))) (q (q (q (q (w 0x1cb42b587090656 0x10400483150c12 0x2c017800d0afe 0x242a00ec00f0a6a) (w 0x56c2e080d500b6 0x2fc29a800d0afe 0xbc0208157052e 0x12448240258016)) (q (w 0xd1439682030062 0x15041e2868d036a 0x192c113804f1326 0x1c241e4816d004a) (w 0x2405f801d0dce 0xbc395800d0e62 0xbc01e800f0016 0x452005c02f0616))) (q (q (w 0x362d9846b01ce 0x2400584e30099 0x2414d887a8013 0x255c27d87390ae2) (w 0x1cd438484e30792 0x8c4102400b8dce 0xc02e400f8012 0x2442001c0090226)) (q (w 0x760048251033e 0x85a012c00903d5 0x24126402f8012 0xd600482548063) (w 0x9ca01cc0090195 0x2413a40418012 0x12600482508087 0xa92026c0090415)))) (q (q (q (w 0x2415c404f8012 0x16600482be80a7 0xb2202dc0090585 0x2408d405d8012) (w 0x16004800480bf 0x65a030c0090595 0x2441940678012 0x1ae004826680d3)) (q (w 0x852036c0090c7d 0x240f4406f8012 0x1ce004828080e3 0x2f203bc009051d) (w 0x2406240798012 0x206004810080ff 0x7a042c0090391 0x24118401f8012))) (q (q (w 0x2260048178810f 0xb3a009c0090025 0x2411c408d8012 0x24e00481748123) (w 0x91a010c0090041 0x240df40978012 0x11e00480468133 0xc2004c00900a9)) (q (w 0x21c00b405582d6 0xbcc0d08386802f 0x1e40aa818100de 0x8400480e300ee) (w 0x5243bd83308013 0x16ec04b402180be 0x92037c04d041a 0x1dec04985110f36)))))) (q (q (q (q (q (w 0x10404385bb00de 0x24c0454041809a 0x17c02d802100ae 0x18a010c15303e6) (w 0x62a026c0770086 0x4b4023809903ea 0x158400180390086 0x11440af804780ba)) (q (w 0x18202bc00300be 0x2441a18285032a 0x36c027405b8092 0x244021805b00fe) (w 0x124187803a809f 0x124030403b8122 0x1a01dc03b0122 0xd0a027c759009e))) (q (q (w 0x66c144828501b6 0x13e0488049009e 0x16e3ac803b000d 0x22404f82c10069) (w 0x1ce404a80f70636 0xbc406880130122 0x1240cd8289050a 0x44c027805b0122)) (q (w 0x70c01980b6806b 0x10c0498025005e 0xa1401a80070612 0x12402d819b0512) (w 0x3a012c1130122 0x9437b803f0002 0x219c0208064801f 0x1bdc3a887650e32)))) (q (q (q (w 0x195a017c003004a 0x1c643ba81d50042 0xbc29a84d1007a 0x1d4423f800f07de) (w 0x1bdc00f8677010e 0x1bda00fc003004a 0x1c6200bc025002e 0x3c00b87650102)) (q (w 0x7c3a3804b0ece 0x9437b80870ea2 0x1cc01e400f8006 0xec016800e802f) (w 0x1a00fc00f007e 0x3e007801f07de 0x11401882010f9d 0xc7417782ad0582))) (q (q (w 0x1f200fc00f0446 0xc8c0538085003a 0xe402180110622 0x20c32b40118006) (w 0x19c1a684350f4e 0xc02183e3083a 0x1ac0028676803b 0x1d1c36f8003001e)) (q (w 0xc02340218002 0x11f40084025801e 0x109c054801f0c7a 0xe403680530cde) (w 0x4c0248043002a 0x3c01586e108f6 0x4601081130006 0x160018005001d))))) (q (q (q (q (w 0x1d400880158056 0x19ca008c03f0042 0x1d0c002876500d2 0x11bc36f40058022) (w 0x1ac33b4011800a 0x32000c7290002 0xdc210808d0916 0x140088001007e)) (q (w 0x106c22f80ac801b 0x1ce4001804307c6 0x3f404f80fb01a2 0x1b7c007801300a2) (w 0x3400280290e52 0x3a006c00508de 0x1439486f700ae 0x34002808f001a))) (q (q (w 0x137c0074005804e 0x5cc00e800a801b 0xc5400285350cee 0x46007802b0052) (w 0x2a00dc0030035 0x1b418a800f08f6 0x1401580110a6a 0x6a005c01500da)) (q (w 0xf24112800d078a 0x14005800f0056 0x92005c03f0052 0x1dc333401188a2) (w 0x16bc23387c700b2 0x574008401b80da 0x13403d82c10c7a 0x3c0098225063e)))) (q (q (q (w 0xa400280010036 0x6089803f0016 0x6dc04f82c100a9 0x3c02881e5063e) (w 0x1240218225001a 0x44c000800f0026 0x60028029007e 0xfc00080710031)) (q (w 0x161f780018226 0x264c32b80090225 0xac33b87190eea 0x1d4426c803d002a) (w 0xc00780050002 0x600280070046 0x1400080170dbd 0x5000e))) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h44 h59 h60 h64 h78 h79 h81 h100 h111 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1140 21),Z2155,Z3603⟩,⟨Z400,Z1375,Z2450,Z3990⟩,⟨Z610,(R u79 Z1587 79),Z2770,Z4096⟩,⟨Z927,(R u101 Z1891 101),Z3178,Z927⟩⟩,⟨⟨(R u65 Z68 65),Z1195,Z2262,Z3689⟩,⟨Z462,Z1437,(R (R (R Z2565 u49 49) u58 58) u178 178),Z4023⟩,⟨(R u78 Z715 78),Z1634,Z2806,Z4118⟩,⟨Z980,(R u101 Z1938 101),(R u111 Z3245 111),Z980⟩⟩,⟨⟨Z139,Z1225,Z2346,(R Z3902 u27 27)⟩,⟨Z499,Z1500,Z2630,Z4046⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),Z2892,Z4136⟩,⟨Z1033,Z2016,(R Z3311 u124 124),Z1033⟩⟩,⟨⟨Z184,Z1305,(R u111 Z2411 111),Z3927⟩,⟨Z547,(R u78 Z1540 78),Z2666,Z4066⟩,⟨Z820,Z1808,(R u121 Z2944 121),(R Z4161 u63 63)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2063 u100 100),Z3417,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),Z2165,Z3610⟩,⟨Z404,(R Z1391 u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3999⟩,⟨Z614,Z1592,Z2790,(R (R Z4104 u43 43) u100 100)⟩,⟨(R Z931 u81 81),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3182 u61 61) u64 64) u190 190),(R Z931 u81 81)⟩⟩,⟨⟨Z88,Z1202,(R (R Z2275 u100 100) u124 124),Z3747⟩,⟨Z474,(R Z1446 u124 124),Z2579,Z4028⟩,⟨(R u78 Z721 78),Z1645,Z2841,(R Z4123 u63 63)⟩,⟨(R Z985 u81 81),Z1957,(R u111 Z3257 111),(R Z985 u81 81)⟩⟩,⟨⟨Z155,Z1230,(R u78 Z2362 78),Z3907⟩,⟨(R u78 Z503 78),Z1515,(R Z2644 u123 123),(R Z4052 u27 27)⟩,⟨(R u79 (R u78 Z806 78) 79),Z1727,Z2909,Z4142⟩,⟨Z1039,Z2028,Z3317,Z1039⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u111 (R u79 Z2415 79) 111),Z3931⟩,⟨Z554,Z1544,Z2680,Z4070⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1814 u100 100),(R u121 Z2979 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),Z3505,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1168 85),Z2169,Z3635⟩,⟨(R u65 Z434 65),Z1422,(R u111 Z2471 111),Z4009⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1598 79),Z2794,(R Z4108 u100 100)⟩,⟨Z936,(R u37 Z1911 37),Z3192,Z936⟩⟩,⟨⟨(R u1 Z104 1),Z1216,(R u101 Z2320 101),Z3816⟩,⟨Z488,(R u85 Z1478 85),Z2588,(R Z4034 u27 27)⟩,⟨(R u111 (R u79 Z757 79) 111),Z1653,Z2851,(R Z4127 u43 43)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1987 101),Z3294,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z161,(R u121 Z1265 121),(R u78 Z2368 78),(R Z3911 u51 51)⟩,⟨Z512,(R u78 Z1529 78),(R u60 Z2658 60),(R Z4056 u27 27)⟩,⟨(R u79 Z810 79),Z1755,(R u121 Z2932 121),(R Z4147 u63 63)⟩,⟨(R u21 Z1045 21),Z2034,Z3322,(R u21 Z1045 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1335,(R u111 Z2420 111),Z3935⟩,⟨Z558,Z1553,(R u37 (R u21 Z2710 21) 37),Z4074⟩,⟨Z898,(R (R Z1843 u44 44) u164 164),(R u121 Z3132 121),Z898⟩,⟨(R u85 Z1106 85),Z2135,Z3521,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1182,(R Z2220 u123 123),Z3661⟩,⟨(R u65 Z449 65),Z1428,Z2541,(R Z4018 u27 27)⟩,⟨(R u78 Z651 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2798,(R (R Z4113 u63 63) u100 100)⟩,⟨Z970,(R u101 Z1934 101),Z3207,Z970⟩⟩,⟨⟨(R u65 Z127 65),Z1220,Z2332,Z3866⟩,⟨Z495,(R u85 Z1488 85),Z2592,(R Z4040 u43 43)⟩,⟨(R u79 Z771 79),Z1657,(R (R Z2881 u64 64) u184 184),(R (R Z4132 u43 43) u63 63)⟩,⟨Z1019,(R u101 Z1997 101),Z3304,Z1019⟩⟩,⟨⟨Z175,(R u121 Z1277 121),(R u78 Z2373 78),Z3920⟩,⟨(R u79 Z543 79),(R u78 Z1536 78),(R u60 Z2662 60),(R Z4060 u27 27)⟩,⟨(R u78 Z816 78),(R Z1760 u100 100),(R u121 Z2940 121),(R (R Z4153 u51 51) u63 63)⟩,⟨(R u85 Z1060 85),Z2052,Z3328,(R u85 Z1060 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1339,(R u111 (R u79 Z2426 79) 111),Z3981⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1583,(R u101 (R u85 Z2746 85) 101),(R Z4080 u100 100)⟩,⟨Z923,(R u37 Z1880 37),(R u121 Z3144 121),Z923⟩,⟨(R u85 Z1111 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3545,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1142 21),Z2158,Z3604⟩,⟨Z401,Z1384,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),(R Z3993 u100 100)⟩,⟨Z611,Z1588,Z2771,Z4100⟩,⟨Z928,(R u101 Z1894 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z928⟩⟩,⟨⟨(R u65 Z69 65),Z1199,(R (R Z2270 u100 100) u124 124),Z3690⟩,⟨Z463,(R Z1442 u124 124),(R (R (R Z2566 u49 49) u58 58) u178 178),(R Z4024 u43 43)⟩,⟨(R u78 Z718 78),Z1635,Z2837,Z4119⟩,⟨Z982,(R u101 Z1939 101),(R u111 Z3247 111),Z982⟩⟩,⟨⟨Z141,Z1226,(R Z2354 u14 14),Z3903⟩,⟨Z500,Z1504,Z2639,Z4048⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),Z2906,Z4137⟩,⟨Z1036,Z2019,(R Z3313 u124 124),Z1036⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u111 (R u79 Z2412 79) 111),(R Z3928 u100 100)⟩,⟨Z548,Z1541,(R u60 Z2667 60),(R Z4067 u100 100)⟩,⟨Z822,Z1810,(R (R u121 Z2945 121) u123 123),Z4163⟩,⟨Z1076,(R u121 Z2093 121),Z3427,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1158 85),Z2166,Z3613⟩,⟨Z405,(R Z1392 u123 123),(R u111 Z2465 111),Z4001⟩,⟨Z615,(R u79 Z1595 79),Z2791,(R Z4105 u100 100)⟩,⟨(R Z932 u81 81),Z1905,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z99 1),Z1206,(R u111 (R u101 Z2304 101) 111),Z3756⟩,⟨Z475,Z1447,Z2580,Z4030⟩,⟨(R u78 Z722 78),Z1647,Z2842,(R Z4124 u43 43)⟩,⟨Z989,(R u37 Z1959 37),(R Z3259 u123 123),Z989⟩⟩,⟨⟨Z158,Z1231,(R u78 Z2365 78),(R Z3908 u43 43)⟩,⟨(R u78 Z504 78),Z1518,(R Z2645 u123 123),(R (R Z4053 u27 27) u100 100)⟩,⟨(R u79 (R u78 Z807 78) 79),Z1728,Z2910,Z4143⟩,⟨Z1040,Z2029,Z3318,Z1040⟩⟩,⟨⟨(R u78 Z288 78),Z1319,(R u111 Z2416 111),Z3932⟩,⟨(R u79 Z555 79),(R u78 Z1545 78),Z2686,Z4071⟩,⟨Z883,Z1831,(R u121 Z2980 121),Z883⟩,⟨(R u21 Z1085 21),(R u121 Z2106 121),Z3506,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1169 85),(R u111 Z2201 111),Z3641⟩,⟨(R u65 Z441 65),Z1423,Z2473,Z4013⟩,⟨(R u79 (R u78 Z647 78) 79),Z1601,Z2795,(R Z4109 u100 100)⟩,⟨(R (R Z962 u27 27) u51 51),(R u37 Z1913 37),Z3193,(R (R Z962 u27 27) u51 51)⟩⟩,⟨⟨(R u65 Z116 65),Z1217,(R u101 Z2322 101),Z3817⟩,⟨Z489,(R u85 Z1481 85),Z2589,Z4037⟩,⟨(R u111 (R u79 Z760 79) 111),Z1654,Z2856,(R Z4128 u43 43)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1988 101),Z3298,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z163,(R u121 Z1268 121),Z2369,Z3914⟩,⟨(R (R (R Z538 u15 15) u27 27) u43 43),Z1530,Z2659,(R Z4057 u27 27)⟩,⟨(R u79 Z811 79),Z1756,(R u121 Z2933 121),(R Z4148 u51 51)⟩,⟨(R u21 Z1048 21),Z2035,Z3323,(R u21 Z1048 21)⟩⟩,⟨⟨Z332,Z1336,(R u111 (R u79 Z2421 79) 111),Z3936⟩,⟨Z565,(R (R (R Z1579 u15 15) u27 27) u63 63),(R u37 (R u21 Z2716 21) 37),Z4075⟩,⟨Z899,(R (R Z1844 u44 44) u164 164),(R u121 Z3137 121),Z899⟩,⟨(R u85 Z1107 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3522,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1187,Z2250,Z3663⟩,⟨(R u65 Z450 65),Z1431,Z2560,Z4019⟩,⟨(R u78 Z702 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2802,(R Z4114 u43 43)⟩,⟨Z971,(R u101 Z1935 101),Z3208,Z971⟩⟩,⟨⟨(R u65 Z128 65),Z1221,Z2335,Z3868⟩,⟨(R u78 Z496 78),(R u85 Z1490 85),Z2593,Z4041⟩,⟨Z777,Z1658,(R (R Z2884 u64 64) u184 184),Z4133⟩,⟨Z1021,(R u111 (R u101 Z1998 101) 111),Z3305,Z1021⟩⟩,⟨⟨Z178,(R u121 Z1280 121),(R u78 Z2374 78),Z3922⟩,⟨(R u79 Z544 79),Z1537,Z2663,(R Z4061 u27 27)⟩,⟨(R u78 Z817 78),(R Z1761 u100 100),(R u121 Z2941 121),Z4154⟩,⟨(R u85 Z1062 85),Z2053,Z3352,(R u85 Z1062 85)⟩⟩,⟨⟨(R u79 Z343 79),Z1340,(R u111 (R u79 Z2427 79) 111),Z3983⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1584,Z2753,Z4082⟩,⟨Z924,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z3150 121),Z924⟩,⟨(R u85 Z1112 85),Z2145,Z3548,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1144 21),Z2160,Z3606⟩,⟨Z402,(R Z1389 u123 123),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3995⟩,⟨Z612,(R u79 Z1589 79),Z2776,(R Z4102 u63 63)⟩,⟨Z929,(R u101 Z1895 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z929⟩⟩,⟨⟨(R u65 Z70 65),Z1200,(R (R Z2273 u100 100) u124 124),Z3692⟩,⟨Z469,(R Z1444 u124 124),(R (R Z2567 u58 58) u178 178),Z4026⟩,⟨(R u78 Z719 78),Z1643,Z2838,Z4120⟩,⟨(R Z983 u81 81),(R u101 Z1940 101),(R u111 Z3251 111),(R Z983 u81 81)⟩⟩,⟨⟨Z149,Z1227,Z2358,Z3905⟩,⟨Z501,Z1507,(R Z2641 u123 123),(R Z4049 u63 63)⟩,⟨(R u79 (R u78 Z804 78) 79),Z1712,Z2907,Z4139⟩,⟨Z1037,Z2020,(R Z3315 u124 124),Z1037⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u111 Z2413 111),Z3929⟩,⟨(R u79 Z550 79),(R u78 Z1542 78),Z2674,Z4068⟩,⟨Z823,Z1811,(R u121 Z2977 121),(R Z4164 u63 63)⟩,⟨(R u21 Z1077 21),(R u121 Z2096 121),Z3500,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),Z2167,Z3632⟩,⟨Z406,(R Z1393 u123 123),(R u111 Z2467 111),(R Z4003 u51 51)⟩,⟨Z616,(R u79 Z1596 79),Z2792,(R Z4106 u100 100)⟩,⟨(R Z933 u81 81),(R u37 Z1907 37),Z3187,(R Z933 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),Z1213,(R u101 Z2310 101),Z3810⟩,⟨(R Z484 u14 14),(R u21 Z1449 21),Z2583,Z4032⟩,⟨(R u78 Z723 78),Z1650,Z2849,(R Z4125 u43 43)⟩,⟨Z995,(R u101 Z1985 101),Z3292,Z995⟩⟩,⟨⟨Z159,Z1233,Z2366,Z3909⟩,⟨Z505,(R Z1525 u14 14),(R Z2646 u123 123),(R Z4054 u27 27)⟩,⟨(R u79 Z808 79),(R Z1734 u33 33),Z2911,Z4144⟩,⟨Z1041,Z2030,Z3319,Z1041⟩⟩,⟨⟨(R u78 Z291 78),Z1325,(R u111 (R u79 Z2417 79) 111),(R Z3933 u51 51)⟩,⟨(R u79 Z556 79),(R u78 Z1546 78),(R (R Z2697 u100 100) u124 124),(R Z4072 u51 51)⟩,⟨Z894,(R (R Z1839 u44 44) u164 164),(R u121 Z2981 121),Z894⟩,⟨(R u85 Z1103 85),Z2112,Z3517,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1170 85),(R u111 Z2203 111),Z3644⟩,⟨(R u65 Z446 65),Z1425,Z2487,(R Z4015 u63 63)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1606,Z2796,(R Z4110 u100 100)⟩,⟨Z967,(R u101 Z1932 101),Z3205,Z967⟩⟩,⟨⟨(R u65 Z117 65),Z1218,Z2329,Z3823⟩,⟨(R u78 Z491 78),(R u85 Z1482 85),Z2590,(R Z4038 u100 100)⟩,⟨(R u111 (R u79 Z763 79) 111),Z1655,Z2859,(R Z4129 u43 43)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u111 (R u101 Z1995 101) 111),Z3299,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z172,(R u121 Z1271 121),(R u78 Z2371 78),Z3916⟩,⟨Z541,(R u78 Z1532 78),Z2660,(R (R Z4058 u27 27) u51 51)⟩,⟨(R u78 Z814 78),Z1757,(R u121 Z2934 121),(R Z4150 u51 51)⟩,⟨(R u21 Z1052 21),Z2047,Z3325,(R u21 Z1052 21)⟩⟩,⟨⟨Z333,Z1337,(R u111 (R u79 Z2424 79) 111),Z3938⟩,⟨Z576,Z1580,(R u101 (R u85 Z2736 85) 101),Z4077⟩,⟨Z920,(R u37 Z1875 37),(R u121 Z3138 121),Z920⟩,⟨(R u85 Z1108 85),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3524,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1189,Z2253,Z3665⟩,⟨Z455,Z1432,(R (R (R Z2562 u49 49) u58 58) u178 178),Z4021⟩,⟨(R u78 Z703 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2803,Z4115⟩,⟨Z972,(R u101 Z1936 101),Z3209,Z972⟩⟩,⟨⟨(R u65 Z129 65),Z1222,Z2341,Z3895⟩,⟨(R u78 Z497 78),(R u85 Z1493 85),Z2626,Z4042⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),(R (R Z2885 u64 64) u184 184),(R Z4134 u51 51)⟩,⟨Z1023,(R u101 Z2000 101),Z3306,Z1023⟩⟩,⟨⟨Z179,(R Z1282 u81 81),(R u78 Z2375 78),(R Z3924 u27 27)⟩,⟨(R u79 Z545 79),(R u78 Z1538 78),(R u60 Z2664 60),(R Z4063 u27 27)⟩,⟨(R u78 Z818 78),Z1765,(R u121 Z2942 121),Z4158⟩,⟨(R u85 Z1064 85),(R Z2058 u100 100),Z3376,(R u85 Z1064 85)⟩⟩,⟨⟨(R Z375 u136 136),Z1372,(R u111 (R u79 Z2428 79) 111),(R Z3985 u27 27)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1585 79),Z2764,(R Z4084 u43 43)⟩,⟨Z925,(R u101 Z1889 101),Z3155,Z925⟩,⟨Z1128,Z2152,Z3598,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),Z2164,Z3608⟩,⟨Z403,(R Z1390 u123 123),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),(R Z3997 u43 43)⟩,⟨Z613,(R u79 Z1591 79),Z2777,(R Z4103 u100 100)⟩,⟨(R Z930 u81 81),(R u101 Z1898 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),Z1201,(R (R Z2274 u100 100) u124 124),Z3745⟩,⟨Z473,(R Z1445 u124 124),Z2577,(R Z4027 u51 51)⟩,⟨(R u78 Z720 78),Z1644,Z2839,Z4122⟩,⟨(R Z984 u81 81),(R u101 Z1941 101),Z3252,(R Z984 u81 81)⟩⟩,⟨⟨Z150,Z1228,Z2361,(R Z3906 u100 100)⟩,⟨(R u78 Z502 78),Z1513,(R Z2642 u123 123),(R Z4050 u27 27)⟩,⟨(R u79 (R u78 Z805 78) 79),Z1726,Z2908,(R Z4140 u63 63)⟩,⟨Z1038,Z2025,(R Z3316 u124 124),Z1038⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u111 Z2414 111),(R Z3930 u43 43)⟩,⟨(R u79 Z551 79),(R u78 Z1543 78),Z2677,(R Z4069 u43 43)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1813 u100 100),(R u121 Z2978 121),(R Z4167 u63 63)⟩,⟨(R u21 Z1078 21),(R u121 Z2100 121),Z3501,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1166 85),Z2168,Z3633⟩,⟨(R u1 Z408 1),Z1421,(R u111 Z2469 111),Z4006⟩,⟨Z617,Z1597,Z2793,(R (R Z4107 u51 51) u100 100)⟩,⟨(R Z934 u81 81),(R u37 Z1910 37),Z3188,(R Z934 u81 81)⟩⟩,⟨⟨(R u1 Z103 1),Z1215,(R u111 (R u101 Z2316 101) 111),Z3811⟩,⟨(R u78 Z486 78),(R u85 Z1475 85),Z2586,(R Z4033 u63 63)⟩,⟨(R u111 (R u79 Z754 79) 111),Z1651,Z2850,(R (R Z4126 u43 43) u51 51)⟩,⟨Z1001,(R u111 (R u101 Z1986 101) 111),Z3293,Z1001⟩⟩,⟨⟨Z160,Z1234,Z2367,Z3910⟩,⟨Z509,Z1527,Z2647,(R (R Z4055 u27 27) u43 43)⟩,⟨(R u79 Z809 79),(R Z1735 u33 33),(R u121 Z2931 121),Z4146⟩,⟨(R u21 Z1044 21),Z2031,Z3321,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1328,(R u111 (R u79 Z2418 79) 111),Z3934⟩,⟨(R u79 Z557 79),Z1548,(R (R Z2698 u100 100) u124 124),Z4073⟩,⟨Z896,(R (R Z1842 u44 44) u164 164),(R u121 Z2982 121),Z896⟩,⟨(R u85 Z1104 85),Z2117,Z3519,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1180,(R u111 Z2214 111),Z3645⟩,⟨(R u65 Z447 65),Z1426,(R u121 Z2516 121),Z4017⟩,⟨(R u78 Z650 78),Z1620,Z2797,(R Z4112 u100 100)⟩,⟨Z969,(R u101 Z1933 101),Z3206,Z969⟩⟩,⟨⟨(R u65 Z118 65),Z1219,Z2330,Z3854⟩,⟨(R u78 Z492 78),(R u85 Z1487 85),Z2591,Z4039⟩,⟨(R u111 (R u79 Z765 79) 111),Z1656,(R (R Z2880 u64 64) u184 184),(R Z4131 u43 43)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1996 101),Z3300,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z173,(R u121 Z1274 121),Z2372,(R Z3917 u63 63)⟩,⟨Z542,Z1533,(R u60 Z2661 60),(R Z4059 u27 27)⟩,⟨(R u78 Z815 78),Z1758,(R u121 Z2939 121),(R Z4152 u51 51)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2051,Z3327,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1338,(R u111 Z2425 111),(R Z3939 u63 63)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1582 79),(R u101 (R u85 Z2742 85) 101),(R Z4078 u63 63)⟩,⟨Z922,(R u37 Z1879 37),(R u121 Z3143 121),Z922⟩,⟨(R u85 Z1109 85),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3525,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1193,Z2256,Z3670⟩,⟨Z459,Z1434,(R (R (R Z2563 u49 49) u58 58) u178 178),(R Z4022 u100 100)⟩,⟨(R u78 Z705 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2804,Z4116⟩,⟨Z979,(R u101 Z1937 101),Z3210,Z979⟩⟩,⟨⟨(R u65 Z130 65),Z1223,Z2343,Z3898⟩,⟨(R u78 Z498 78),Z1496,Z2627,Z4044⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),Z2887,Z4135⟩,⟨Z1029,Z2011,Z3310,Z1029⟩⟩,⟨⟨Z181,Z1288,(R u111 Z2409 111),Z3925⟩,⟨Z546,Z1539,(R u60 Z2665 60),(R (R Z4064 u27 27) u63 63)⟩,⟨(R u78 Z819 78),(R (R (R Z1791 u33 33) u43 43) u51 51),(R u121 Z2943 121),(R Z4160 u63 63)⟩,⟨(R u85 Z1066 85),(R Z2062 u100 100),Z3412,(R u85 Z1066 85)⟩⟩,⟨⟨Z382,Z1373,Z2435,Z3987⟩,⟨Z607,Z1586,Z2766,Z4086⟩,⟨Z926,(R u101 Z1890 101),Z3158,Z926⟩,⟨(R u21 Z1130 21),Z2154,Z3602,(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
