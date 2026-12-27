import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2506093 : Store4 := (node (node (node (node (node (lf 57349) (lf 499741) (lf 3195179) (lf 57349)) (node (lf 26940249612297) (lf 181425459019852) (lf 1753174) (lf 26940249612297)) (node (lf 1318945) (lf 4501428942933745877018) (lf 1318945) (lf 1318945)) (node (lf 7315365933) (lf 1941613) (lf 7315365933) (lf 7315365933))) (node (node (lf 13221666949) (lf 140200686117039) (lf 3211601) (lf 13221666949)) (node (lf 204821) (lf 8707854109071898083468) (lf 204821) (lf 204821)) (node (lf 106113677893785) (lf 69825498701915) (lf 106113677893785) (lf 106113677893785)) (node (lf 7449600047) (lf 811091) (lf 7449600047) (lf 7449600047))) (node (node (lf 40134925950983) (lf 1459208065542299652) (lf 109960827043856) (lf 40134925950983)) (node (lf 118207768879239) (lf 123709085556937) (lf 118207768879239) (lf 118207768879239)) (node (lf 1368103) (lf 140202833862871) (lf 1368103) (lf 1368103)) (node (lf 106114751766697) (lf 2089087) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 110512261243017) (lf 127008023109831) (lf 105564391079976) (lf 110512261243017)) (node (lf 102814874558611) (lf 47834259308566) (lf 102814874558611) (lf 102814874558611)) (node (lf 468400752277372936) (lf 495453140528414790) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 12752044182) (lf 3293443) (lf 12752044182) (lf 12752044182)))) (node (node (node (lf 1204357) (lf 1564735) (lf 3211569) (lf 1204357)) (node (lf 7674638256168252850316) (lf 14631420108) (lf 139653010145376) (lf 7674638256168252850316)) (node (lf 2214797329) (lf 761947) (lf 2214797329) (lf 2214797329)) (node (lf 15906250925) (lf 1957999) (lf 15906250925) (lf 15906250925))) (node (node (lf 4764852231) (lf 35738289143856) (lf 3309923) (lf 4764852231)) (node (lf 86321931657349) (lf 6375989319) (lf 86321931657349) (lf 86321931657349)) (node (lf 123708011454621) (lf 6510338135) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226791) (lf 1040507) (lf 12819226791) (lf 12819226791))) (node (node (lf 40134926082057) (lf 1630279) (lf 85772107743256) (lf 40134926082057)) (node (lf 1253401) (lf 712787) (lf 1253401) (lf 1253401)) (node (lf 1324114368627269638) (lf 53332622934048) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 417811) (lf 69826371108926) (lf 417811) (lf 417811))) (node (node (lf 95118293082253) (lf 1646665) (lf 139649252048936) (lf 95118293082253)) (node (lf 8117414157133615890572) (lf 999917878962077846) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1044928033423917192) (lf 130857454854342) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8254890043) (lf 3244301) (lf 8254890043) (lf 8254890043)))) (node (node (node (lf 1409359877) (lf 8523358271) (lf 3293509) (lf 1409359877)) (node (lf 84672462880915) (lf 7315529805) (lf 84672462880915) (lf 84672462880915)) (node (lf 6509830161) (lf 6510321741) (lf 6509830161) (lf 6509830161)) (node (lf 15906349229) (lf 1648378493358686254) (lf 15906349229) (lf 15906349229))) (node (node (lf 9597689991) (lf 106115691323553) (lf 3342701) (lf 9597689991)) (node (lf 47830433718291) (lf 14966972559) (lf 47830433718291) (lf 47830433718291)) (node (lf 1351717) (lf 6376087639) (lf 1351717) (lf 1351717)) (node (lf 26941189333009) (lf 8523833403) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 110511187370119) (lf 56630687948871) (lf 139648178307096) (lf 110511187370119)) (node (lf 17593863929864) (lf 6241689621) (lf 17593863929864) (lf 17593863929864)) (node (lf 15503581351) (lf 8302034753247350751392) (lf 15503581351) (lf 15503581351)) (node (lf 4093943829) (lf 141304358772929) (lf 4093943829) (lf 4093943829))) (node (node (lf 3154255887) (lf 114912455598217) (lf 126456722931776) (lf 3154255887)) (node (lf 2214780943) (lf 119311441666201) (lf 2214780943) (lf 2214780943)) (node (lf 163831125229612) (lf 1908841) (lf 163831125229612) (lf 163831125229612)) (node (lf 4362575931) (lf 3244321) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 4630814725) (lf 12953575611) (lf 3195211) (lf 4630814725)) (node (lf 172051) (lf 7315628109) (lf 172051) (lf 172051)) (node (lf 53328528744465) (lf 123709890977949) (lf 53328528744465) (lf 53328528744465)) (node (lf 3288719375) (lf 139654017433774) (lf 3288719375) (lf 3288719375))) (node (node (lf 13356032135) (lf 1153027620096835744) (lf 3187075) (lf 13356032135)) (node (lf 5838659591) (lf 53331750363153) (lf 5838659591) (lf 5838659591)) (node (lf 95119098552453) (lf 8523604047) (lf 95119098552453) (lf 95119098552453)) (node (lf 35737416605713) (lf 8188166204) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 110511187370117) (lf 127007486189767) (lf 123155772080156) (lf 110511187370117)) (node (lf 972861642219094152) (lf 6174572564) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 26940786663461) (lf 23757373539) (lf 26940786663461) (lf 26940786663461)) (node (lf 4026826772) (lf 3187075) (lf 4026826772) (lf 4026826772))) (node (node (lf 113261375783055) (lf 8560262142083443769480) (lf 126457259802696) (lf 113261375783055)) (node (lf 4228079639) (lf 1794139) (lf 4228079639) (lf 4228079639)) (node (lf 3288703013) (lf 15638257865) (lf 3288703013) (lf 3288703013)) (node (lf 4362575901) (lf 3211559) (lf 4362575901) (lf 4362575901))))) (node (node (node (node (lf 155653) (lf 106115557187741) (lf 3244331) (lf 155653)) (node (lf 2951695233922430500872) (lf 1695949) (lf 139652339056726) (lf 2951695233922430500872)) (node (lf 2214830105) (lf 1810525) (lf 2214830105) (lf 2214830105)) (node (lf 3984766962290204639244) (lf 200118431744044) (lf 3984766962290204639244) (lf 3984766962290204639244))) (node (node (lf 7231862348606289805445) (lf 17114325179) (lf 3318163) (lf 7231862348606289805445)) (node (lf 237589) (lf 5436465223) (lf 237589) (lf 237589)) (node (lf 123705863938201) (lf 6510338139) (lf 123705863938201) (lf 123705863938201)) (node (lf 4058562945784431820814) (lf 811059) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 40133852209157) (lf 13758963909) (lf 123154966773776) (lf 40133852209157)) (node (lf 14429659287) (lf 123709085556881) (lf 14429659287) (lf 14429659287)) (node (lf 25841275035655) (lf 140202699612375) (lf 25841275035655) (lf 25841275035655)) (node (lf 106114751766673) (lf 69827176546398) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 7379454313395251101828) (lf 127008023044231) (lf 109962437656616) (lf 7379454313395251101828)) (node (lf 119859250946194) (lf 51682885550102) (lf 119859250946194) (lf 119859250946194)) (node (lf 468400752277356552) (lf 495453140528414758) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 12752044182) (lf 3326211) (lf 12752044182) (lf 12752044182)))) (node (node (node (lf 1204359) (lf 4362592315) (lf 3244351) (lf 1204359)) (node (lf 7674638256168252850312) (lf 1679437) (lf 1884262) (lf 7674638256168252850312)) (node (lf 4362346521) (lf 6510321741) (lf 4362346521) (lf 4362346521)) (node (lf 12684992677) (lf 69826438291535) (lf 12684992677) (lf 12684992677))) (node (node (lf 2617434119) (lf 35738289143840) (lf 3342691) (lf 2617434119)) (node (lf 83572884127876) (lf 7449731143) (lf 83572884127876) (lf 83572884127876)) (node (lf 123705863905425) (lf 69825498701903) (lf 123705863905425) (lf 123705863905425)) (node (lf 11745419407) (lf 1007707) (lf 11745419407) (lf 11745419407))) (node (node (lf 79791760533807327459983364) (lf 47834058006599) (lf 105563317338136) (lf 79791760533807327459983364)) (node (lf 17593863946260) (lf 745555) (lf 17593863946260) (lf 17593863946260)) (node (lf 11342766215) (lf 53332622835744) (lf 11342766215) (lf 11342766215)) (node (lf 4094058533) (lf 141304358887615) (lf 4094058533) (lf 4094058533))) (node (node (lf 112710479126669) (lf 44535120453701) (lf 109964048269376) (lf 112710479126669)) (node (lf 2214813719) (lf 122060220711062) (lf 2214813719) (lf 2214813719)) (node (lf 1044931881915957384) (lf 130857454854310) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4501284810151336230938) (lf 3244303) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 2483101701) (lf 8523341883) (lf 3342661) (lf 2483101701)) (node (lf 1220629) (lf 6241755205) (lf 1220629) (lf 1220629)) (node (lf 6510092321) (lf 6510321693) (lf 6510092321) (lf 6510092321)) (node (lf 15906218125) (lf 1648386740299874350) (lf 15906218125) (lf 15906218125))) (node (node (lf 13355786375) (lf 869299194305052832) (lf 3211631) (lf 13355786375)) (node (lf 1677910023) (lf 1712209) (lf 1677910023) (lf 1677910023)) (node (lf 3020234789) (lf 8523604059) (lf 3020234789) (lf 3020234789)) (node (lf 35737416622097) (lf 8255135803) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 110512261111943) (lf 56630687883271) (lf 92369446043676) (lf 110512261111943)) (node (lf 720660063086346376) (lf 6174687300) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15503515783) (lf 9445746397716005191840) (lf 15503515783) (lf 15503515783)) (node (lf 4026941476) (lf 17249059040) (lf 4026941476) (lf 4026941476))) (node (node (lf 9961593105863934074886) (lf 8560262142083443769540) (lf 1572928) (lf 9961593105863934074886)) (node (lf 4228128791) (lf 123709622395033) (lf 4228128791) (lf 4228128791)) (node (lf 1433773) (lf 7047274569) (lf 1433773) (lf 1433773)) (node (lf 4362575931) (lf 3326241) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 10000343173) (lf 140200686117051) (lf 3244363) (lf 10000343173)) (node (lf 1946361877) (lf 14832738501) (lf 1946361877) (lf 1946361877)) (node (lf 53330676293657) (lf 123709890863261) (lf 53330676293657) (lf 53330676293657)) (node (lf 7449485359) (lf 1007715) (lf 7449485359) (lf 7449485359))) (node (node (lf 7305658333200028598407) (lf 1613893) (lf 3219847) (lf 7305658333200028598407)) (node (lf 10268893331) (lf 12396644407632502292496) (lf 10268893331) (lf 10268893331)) (node (lf 11611218085) (lf 123710025195735) (lf 11611218085) (lf 11611218085)) (node (lf 11215841098488869093392) (lf 8188035132) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 110512261111941) (lf 127008023060679) (lf 126454307012636) (lf 110512261111941)) (node (lf 972865490711134344) (lf 1761367) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 22542605918217) (lf 129757942939812) (lf 22542605918217) (lf 22542605918217)) (node (lf 1556646) (lf 3195139) (lf 1556646) (lf 1556646))) (node (node (lf 113261375774854) (lf 8560262142083443753096) (lf 1638472) (lf 113261375774854)) (node (lf 6375858199) (lf 6376104027) (lf 6375858199) (lf 6375858199)) (node (lf 4094042157) (lf 15638257833) (lf 4094042157) (lf 4094042157)) (node (lf 532541) (lf 3227943) (lf 532541) (lf 532541))))) (node (node (node (node (lf 141838207991812) (lf 106115557073053) (lf 3309867) (lf 141838207991812)) (node (lf 2951695242168969052172) (lf 1794253) (lf 126458870415456) (lf 2951695242168969052172)) (node (lf 4362346525) (lf 6510321755) (lf 4362346525) (lf 4362346525)) (node (lf 11879686309) (lf 15906480301) (lf 11879686309) (lf 11879686309))) (node (node (lf 1543577607) (lf 17114325167) (lf 3162467) (lf 1543577607)) (node (lf 172037) (lf 6376005711) (lf 172037) (lf 172037)) (node (lf 106113677893777) (lf 53332690001999) (lf 106113677893777) (lf 106113677893777)) (node (lf 11879702671) (lf 679987) (lf 11879702671) (lf 11879702671))) (node (node (lf 22541666230281) (lf 112713432342661) (lf 1179664) (lf 22541666230281)) (node (lf 14429642899) (lf 123709085524113) (lf 14429642899) (lf 14429642899)) (node (lf 56628003282983) (lf 1843297) (lf 56628003282983) (lf 56628003282983)) (node (lf 106114751733905) (lf 69827176546366) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 9887797121271134789636) (lf 963883583378350214) (lf 123156577386536) (lf 9887797121271134789636)) (node (lf 8117288054694580748428) (lf 122060287959190) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1044931881915957412) (lf 468430992672604198) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 4228358203) (lf 3350935) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 9798992004) (lf 4362592303) (lf 3350935) (lf 9798992004)) (node (lf 7674638256168252833928) (lf 5436448837) (lf 139653412798566) (lf 7674638256168252833928)) (node (lf 6509830169) (lf 794717) (lf 6509830169) (lf 6509830169)) (node (lf 11611185293) (lf 69826438291503) (lf 11611185293) (lf 11611185293))) (node (node (lf 4764917767) (lf 35738289045536) (lf 3178861) (lf 4764917767)) (node (lf 1237015) (lf 7449862223) (lf 1237015) (lf 1237015)) (node (lf 123708011454617) (lf 6510338127) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226767) (lf 1007675) (lf 12819226767) (lf 12819226767))) (node (node (lf 79791760605864921497911300) (lf 56630687899719) (lf 123155503644696) (lf 79791760605864921497911300)) (node (lf 13745371906056) (lf 679955) (lf 13745371906056) (lf 13745371906056)) (node (lf 15503532199) (lf 53332488618016) (lf 15503532199) (lf 15503532199)) (node (lf 4094058517) (lf 140754603065534) (lf 4094058517) (lf 4094058517))) (node (node (lf 112711552868493) (lf 40136939708425) (lf 117660629778496) (lf 112711552868493)) (node (lf 4228128795) (lf 123709622509769) (lf 4228128795) (lf 4228128795)) (node (lf 1044931881915941000) (lf 127558852591782) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12685107355) (lf 3244315) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 4630585349) (lf 8523341871) (lf 3342663) (lf 4630585349)) (node (lf 1677893651) (lf 7315497029) (lf 1677893651) (lf 1677893651)) (node (lf 35736342732817) (lf 761933) (lf 35736342732817) (lf 35736342732817)) (node (lf 3288719399) (lf 140203773452495) (lf 3288719399) (lf 3288719399))) (node (node (lf 11208351879) (lf 1153027620231151776) (lf 3342703) (lf 11208351879)) (node (lf 5838675991) (lf 53331750412361) (lf 5838675991) (lf 5838675991)) (node (lf 2751766533) (lf 6376054863) (lf 2751766533) (lf 2751766533)) (node (lf 35737416605737) (lf 8255152189) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 110510650499205) (lf 12027736546106405347334) (lf 105563585773596) (lf 110510650499205)) (node (lf 7969714099905612644488) (lf 6174687252) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1035923583082487942) (lf 9445746397716005126304) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4026941460) (lf 17249059008) (lf 4026941460) (lf 4026941460))) (node (node (lf 113809185431687) (lf 7969930299079227113608) (lf 139650862661696) (lf 113809185431687)) (node (lf 6375612439) (lf 123159866687688) (lf 6375612439) (lf 6375612439)) (node (lf 12483674284) (lf 7047274537) (lf 12483674284) (lf 12483674284)) (node (lf 499771) (lf 3309861) (lf 499771) (lf 499771)))) (node (node (node (lf 13221568645) (lf 12953575599) (lf 3293515) (lf 13221568645)) (node (lf 1677893637) (lf 13758931085) (lf 1677893637) (lf 1677893637)) (node (lf 87046201075363972785569808) (lf 1826911) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4228243495) (lf 1007699) (lf 4228243495) (lf 4228243495))) (node (node (lf 1122313) (lf 5167980613) (lf 85771570872336) (lf 1122313)) (node (lf 118207768879251) (lf 123709085573321) (lf 118207768879251) (lf 118207768879251)) (node (lf 11342749829) (lf 140202833862875) (lf 11342749829) (lf 11342749829)) (node (lf 106114751783081) (lf 67077457805372) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 92919001391241) (lf 118210990497927) (lf 1277980) (lf 92919001391241)) (node (lf 972865490711117960) (lf 51682885648454) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 468400752277372964) (lf 1892455) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 1556630) (lf 3227907) (lf 1556630) (lf 1556630))) (node (node (lf 1187857) (lf 647245) (lf 139651399532616) (lf 1187857)) (node (lf 279240770828025870) (lf 6376087635) (lf 279240770828025870) (lf 279240770828025870)) (node (lf 7315267629) (lf 128108608430249) (lf 7315267629) (lf 7315267629)) (node (lf 4362575917) (lf 3326247) (lf 4362575917) (lf 4362575917))))) (node (node (node (node (lf 1106053) (lf 105565801365676) (lf 3326251) (lf 1106053)) (node (lf 7674566190327676371080) (lf 1794255) (lf 1835104) (lf 7674566190327676371080)) (node (lf 6509830173) (lf 6510321755) (lf 6509830173) (lf 6509830173)) (node (lf 12685025453) (lf 15906472108) (lf 12685025453) (lf 12685025453))) (node (node (lf 4764803079) (lf 292768064666468384) (lf 3228003) (lf 4764803079)) (node (lf 86321931657363) (lf 7449747535) (lf 86321931657363) (lf 86321931657363)) (node (lf 123705863938193) (lf 69825498701911) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040468655) (lf 67076786634802) (lf 16040468655) (lf 16040468655))) (node (node (lf 40133852274697) (lf 13490495621) (lf 139647641436176) (lf 40133852274697)) (node (lf 14429642887) (lf 941365585509941392) (lf 14429642887) (lf 14429642887)) (node (lf 56627600613383) (lf 53332622934096) (lf 56627600613383) (lf 56627600613383)) (node (lf 483379) (lf 69827176415294) (lf 483379) (lf 483379))) (node (node (lf 86321394720901) (lf 1035941177416278150) (lf 1376296) (lf 86321394720901)) (node (lf 8117414155484147122316) (lf 118761685827734) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8560081976655523119240) (lf 495453140528185382) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4094124059) (lf 3178761) (lf 4094124059) (lf 4094124059)))) (node (node (node (lf 1089541) (lf 69823350956079) (lf 3178821) (lf 1089541)) (node (lf 1543675923) (lf 6241787981) (lf 2080894) (lf 1543675923)) (node (lf 4362346513) (lf 6510321693) (lf 4362346513) (lf 4362346513)) (node (lf 15906218149) (lf 61029808201775) (lf 15906218149) (lf 15906218149))) (node (node (lf 4765048839) (lf 35738154827808) (lf 3309933) (lf 4765048839)) (node (lf 1677910035) (lf 16040714439) (lf 1677910035) (lf 1677910035)) (node (lf 1008894837687255184) (lf 8523620447) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 35737416622121) (lf 8523833435) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 92919001325703) (lf 47833655336967) (lf 1245208) (lf 92919001325703)) (node (lf 17593863946248) (lf 5839151123) (lf 17593863946248) (lf 17593863946248)) (node (lf 127004935774343) (lf 9445746397716005191888) (lf 127004935774343) (lf 127004935774343)) (node (lf 3422855189) (lf 140754602934462) (lf 3422855189) (lf 3422855189))) (node (node (lf 112710479093893) (lf 468418346611163144) (lf 123158187999296) (lf 112710479093893)) (node (lf 6375612443) (lf 123709622509721) (lf 6375612443) (lf 6375612443)) (node (lf 483375) (lf 1071984270166769830) (lf 483375) (lf 483375)) (node (lf 1548349) (lf 3326235) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4630683653) (lf 11732696719620923932718) (lf 3162443) (lf 4630683653)) (node (lf 1677893651) (lf 5167947789) (lf 1677893651) (lf 1677893651)) (node (lf 53330676293661) (lf 761885) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228259887) (lf 131407143362735) (lf 4228259887) (lf 4228259887))) (node (node (lf 13355901063) (lf 1153027620231053472) (lf 3252619) (lf 13355901063)) (node (lf 5838659603) (lf 53331750395977) (lf 5838659603) (lf 5838659603)) (node (lf 1315075283132653572) (lf 8523604055) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 26941055115281) (lf 8188166236) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 92919001325701) (lf 118211393167559) (lf 109961632350236) (lf 92919001325701)) (node (lf 972865490711134356) (lf 5503483924) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1384489) (lf 9445746396616225063072) (lf 1384489) (lf 1384489)) (node (lf 3355738132) (lf 3162371) (lf 3355738132) (lf 3355738132))) (node (node (lf 113811198713999) (lf 8560262138234951729288) (lf 117661166649416) (lf 113811198713999)) (node (lf 6375858209) (lf 119311374549144) (lf 6375858209) (lf 6375858209)) (node (lf 1417261) (lf 7047028777) (lf 1417261) (lf 1417261)) (node (lf 4362575917) (lf 3326245) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 11074117765) (lf 17114341567) (lf 3342667) (lf 11074117765)) (node (lf 1677893637) (lf 15906480269) (lf 1677893637) (lf 1677893637)) (node (lf 88521223381137) (lf 53332690034775) (lf 88521223381137) (lf 88521223381137)) (node (lf 3154436111) (lf 1007667) (lf 3154436111) (lf 3154436111))) (node (node (lf 40133852209159) (lf 4899512325) (lf 92368640737296) (lf 40133852209159)) (node (lf 10268893319) (lf 123709085573265) (lf 10268893319) (lf 10268893319)) (node (lf 94569275629700) (lf 123710025162959) (lf 94569275629700) (lf 94569275629700)) (node (lf 106114751783057) (lf 7248511036) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 110511187435657) (lf 127007083520135) (lf 139648446742556) (lf 110511187435657)) (node (lf 10404369013426366930962) (lf 51682885648406) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 468396903785332744) (lf 56631493189671) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 1360022) (lf 3252619) (lf 1360022) (lf 1360022))) (node (node (lf 26939175854089) (lf 745549) (lf 126458199326806) (lf 26939175854089)) (node (lf 423372451980984334) (lf 8255135771) (lf 423372451980984334) (lf 423372451980984334)) (node (lf 7315234853) (lf 15638012073) (lf 7315234853) (lf 7315234853)) (node (lf 499757) (lf 3162411) (lf 499757) (lf 499757))))))
set_option maxRecDepth 65536 in
private def p2506093 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc96128832505b9 0xb7a248c3a9078d 0xe7416944938592 0x8840ba4495876e) (w 0xe741e3421b8436 0x125e1e883568443 0x75224cc32905c5 0xa6c073449b8142)) (q (w 0x7b407140e7853a 0xb5214dc0e501d2 0x95c174429d8592 0x26c0ea449d867e) (w 0x126605a8498893f 0xb9a250c43b0831 0xbcc23744a384b6 0xbcc24444a588d6))) (q (q (w 0x108c20e44a788fa 0x10760b88281080a 0x772254c25d0019 0xf9420344ab8412) (w 0x52c0f0440782e2 0x12be1118174895b 0x12c6091812108dd 0xf1a259c2c905ad)) (q (w 0xe9416b44b5875e 0x10162028170896f 0x3225cc14d03bd 0x12f605f84bb8176) (w 0x37202fc05f01a9 0x128421944bf8152 0xf72219c3910502 0x1420184a1886e)))) (q (q (q (w 0x6240c7816c8983 0x128420d4189870e 0x1ea0c7c281000a 0xf941f141ab8356) (w 0xf64207824087c7 0x1286140841707cb 0xb52261c3a9076d 0xeea262c30f0146)) (q (w 0xf7400244c78752 0x4c41ad43dd87be 0xe9416a43df8702 0x7ec1dd44c983ae) (w 0x133620384348997 0xe0a267c295076d 0xa0420b83d9085a 0x1306260817089a3))) (q (q (w 0x7ec050839f03a9 0x100c0b844cb8996 0xb541ce83b68807 0x106e20d828089a7) (w 0xe76169839d0775 0x1226ac0a103ad 0xf5a1ecc3d907ae 0xd221ebc00507ca)) (q (w 0x84411543e5861e 0x13660a6846689af 0x136e0ea839f0775 0xd2226ec0a303a9) (w 0x13341c844df820e 0x81a153c2a70342 0x18406e41ed83da 0xe460fd822e840f))))) (q (q (q (q (w 0xb52266c3170539 0x8740ba44e1862e 0x31417344e38432 0x139e062800c89cb) (w 0x13a610f8341079d 0x80e101820502e9 0xe601b803903bd 0x1072275c2af0731)) (q (w 0x552276c38b071a 0x77c0ee80390352 0x80a01cc0c305ce 0x87611b8239043a) (w 0x6e06d801b01ad 0x76a10cc21902e9 0xf4427444ef843e 0x8dc0d383cc89d3))) (q (q (w 0xf8c002421b8436 0xf8e11284ae879b 0x1382257c34105c9 0xddc23d44f18146) (w 0x1386270845c89e7 0x127201ac0350355 0xc4c26f41ab85da 0xf861f080048627)) (q (w 0x5c2002c3db0009 0x10040b843db87fe 0xffe20b828082e3 0xa02200c4190501) (w 0x109c1ac4281883e 0x10662158358882f 0xd6220fc42906b1 0x10e41ed4359884a)))) (q (q (q (w 0xffe21c83fe87b7 0x121acc43906b1 0x10ec0b840058876 0x100621d840082e3) (w 0x105a1fdc43707f5 0x108c2084417886e 0xf8621183e08823 0xfba1fbc40d07ed)) (q (w 0x10341fe43ef881a 0xfce20683f287fb 0x10360e481c70981 0x772211c14d06d9) (w 0x7e426b442587c6 0x6fc0e18218884f 0x63a10cc239046a 0x752166c2cd0596))) (q (q (w 0x51c2604429896e 0xc8425a4147828a 0xc1419183488643 0x25c05780ca860b) (w 0x10ae10983c68647 0x8e4119821f07a5 0x10de1d683ba8473 0xf2221cc0c709cd)) (q (w 0xefa21dc1970336 0x7cc21b449d82f6 0x66406f80fe83e7 0x12760be849c886f) (w 0x1252116c20d0459 0x101224ac28d0522 0xb9a0dac1af036a 0xb4a25ac25d018e)))))) (q (q (q (q (q (w 0xc341a444b78596 0x95e12b82888983 0x7613c801d04e5 0x9ce12e80c705d1) (w 0x8b213cc3a90785 0x1044217422d8366 0x5c1e1c3830482 0xd2a26fc2d50302)) (q (w 0x7ec1dc44e7865a 0xcfc019826689eb 0xb92133c2e505ce 0xcbc18944f78186) (w 0x13e606182e68627 0x86e102821b0405 0xc1e183831f0691 0xc7e0fe849d045d))) (q (q (w 0xb5224ec3a90789 0x12fa17ec2fb05fa 0x26c06544fb80ae 0xe5412c83688137) (w 0xa6e037829a84b3 0x8aa1b4c2c106a1 0x64c1c344fd8216 0x45e08b822a870f)) (q (w 0x13e227fc05101b5 0x41421345018066 0x109e03080da820b 0xe6209fc18d027d) (w 0xb24170418d834e 0x26405283cc8733 0xdce1b9848a8a07 0x75204dc1030135)))) (q (q (q (w 0x7fc1dd4103881a 0x30c17782e8881b 0x14161bd842285d3 0x7fc0e9817f077d) (w 0xf4410d82348a0f 0x8ec1ad421b843e 0x142e0a8836a8a13 0x36a286c04501a1)) (q (w 0xc3414e45018a02 0x14461c183b88a1f 0x992289c26b068d 0x34a28ac36b055e) (w 0x108a28bc0bf009e 0x4e40b644238a2a 0x5b617982068273 0x128a103c06101a9))) (q (q (w 0xbc42514515817a 0x146e02e80d28a33 0x145214fc29f070d 0x43c116438785e2) (w 0x1456090821a845b 0xb7a24ac3150929 0x52c0b440b18162 0x9440c742df809e)) (q (w 0x147e12682e08a3b 0x1486140830905a5 0x133e18a84cf05a5 0x10f2011c29f0045) (w 0x11ea291c1070222 0x53427742b98572 0x149e20a82548a4b 0xa2224dc1c70935))))) (q (q (q (q (w 0xd2215fc2c3057e 0x13f2147c34b051e 0xe2c24542c38422 0x29c054800c8717) (w 0x844197849089fb 0x1ce03980fe8a53 0x14ae0a6837b06d5 0x134296c3d907cd)) (q (w 0x10141f68436809b 0xb9221bc3e107ba 0x16c006452f818a 0x64c0c880e88a63) (w 0x93c28184188323 0x2cc1ee4193849a 0xc5c05184da8a67 0x13760fc84dc8a6b))) (q (q (w 0x106a29bc03304c9 0xccc2764539882e 0x33a29dc3c50922 0x284066453d8212) (w 0x128400c81d88a7f 0x142609885088a83 0x34a293c3cd0a4d 0x2fc13245438152)) (q (w 0x151e06180da8a8b 0x15260e381c9028d 0xeda296c52d0095 0xee22a5c3ab0612) (w 0x284214454d8752 0x15460e381d28a9f 0x10221edc3db0859 0x6ec021803f000a)))) (q (q (q (w 0x102616283508377 0x154e1d681f50771 0xd322aac23b0965 0xe6c1b145578616) (w 0x156617884268737 0x1374262c3a50989 0x104c120852089bb 0xc241d583ba8a43)) (q (w 0x58c0ca81488ab7 0xbc0af455d82be 0x10b41d685108abf 0xffe18483ff083a) (w 0x1572216c3ad0771 0x9b41eb43fd87fa 0x9b42504561802a 0xb8406682a9002a))) (q (q (w 0xb5c149849305fa 0x158e05a82c905aa 0x159613c82ab0839 0xab41fc83610ab9) (w 0x58c0ca841d02e2 0x6842b2417182be 0x158a0d0c2790922 0xcf414443618142)) (q (w 0xd7c1fe8418867b 0x92c0c743fd82be 0xde41b6418f847e 0x9440a2841c8833) (w 0x11ec20c848a828b 0x159610f81dc8833 0x7722b3c15306d9 0xd84227456989c6))))))) (q (q (q (q (q (q (w 0x15b60d884028ad7 0x15be09981f703b1 0x5ee099817b03b1 0x100a215c3b10855) (w 0xa0221dc17b0876 0xf241e382ab075e 0x4cc2b08162875f 0x10ec1d782150806)) (q (w 0xb5416b82930856 0xb7401683cd07ba 0x15721d7c4930592 0x68221dc26d049a) (w 0x7240ea830903ea 0xb7409a8133075e 0xb2416a82d70526 0xc240ff81a0875f))) (q (q (w 0xebc0eb81d9038e 0xb5416b829305ba 0xc2418041a18592 0x133c07c82ab0836) (w 0xf741d4849104f2 0x68401680a50132 0x3e6164849305ba 0x100c0a283fb0ab9)) (q (w 0x7941e3414582be 0x10ec1eb41a18762 0x10ec2968162875f 0x100c1fc81b5045a) (w 0xb41ee800507c2 0xf5c184818e8763 0xeba1fdc293026a 0xb5c149800507f2)))) (q (q (q (w 0xb2416e802d05aa 0xc240a243af8926 0x57c0b1817b032a 0x75c0e383af002a) (w 0xb5416b829307f6 0x124c16482dd005a 0x92c126853882f7 0x103c1288358875f)) (q (w 0xe9c1d782410942 0x5ea1acc293076a 0x89a0bdc493016e 0x584106852d021e) (w 0xf841ee81b50806 0xc2420d4227828e 0x6dc2b643af862a 0x6d40c18226836f))) (q (q (w 0xfee1f081c7039a 0x6dc0ca852d02bd 0x1542207c3dd0806 0x83420144cf83ea) (w 0x8340a445398416 0x7340da815d0452 0xe6c0f54149838e 0x10b40da420d8726)) (q (w 0xe4e29c83830452 0xe4c099814903a5 0x156c18a828104a2 0x10c41f083dd03f6) (w 0x29400283f90a06 0x8a20a4c08f005a 0x63c29c83b3036a 0x4cc0e781d1074e))))) (q (q (q (q (w 0xb240c9823d0876 0x141fc83e107ba 0x3ac10641b5814a 0x8a4115816f02b2) (w 0x73c0e88539044e 0x3ae04783dd0266 0x74c0fb81f10761 0xa5c29380eb07f6)) (q (w 0x6d41eb827d052a 0x140c21a808f014a 0xb240a482d3005a 0x6740cf80fe81d7) (w 0x6640cb80fe8293 0x1ca0acc14902ba 0xeba039c159042e 0xf7416482dd0496))) (q (q (w 0x47407f4159814a 0x5be0db8199032e 0x1c40d180f30109 0x20a038c1610a5a) (w 0x572041c11d01e2 0x1ca078c147081e 0x3c40c181b7023a 0x102c0e381cd01be)) (q (w 0xf741f883ed07d6 0x20403f80fe80e7 0xff41af852d02ba 0x7a40f281e7074e) (w 0x206041814880ff 0xf741f8807102b6 0x65c08e843680e3 0x37c2018071036e)))) (q (q (q (w 0x73c03283a7075a 0xfc41f683e90266 0x1062038c08f07ba 0x9240db815d0282) (w 0xfe42ae852d07ba 0xb2416e802d000a 0x107c03884cf0926 0xebc15182ab04a2)) (q (w 0xf740ac83150612 0xb404780a507c2 0x124c16482dd01d6 0x2040b040718146) (w 0xbfc1d9840302de 0x4cc0e78065074e 0x64c11e843b031e 0x28c164826d04d6))) (q (q (w 0xfe41ee83f107d2 0x23c01680a5000a 0x2060e883be80cb 0x74c03f81ff01e1) (w 0xa5c293808100e6 0xf5c13e827f052a 0x29403882d300ca 0xb74075808f005a)) (q (w 0xd8405184930592 0xf5a032c17b01f2 0x1c616a82d70526 0xb4a039c295077d) (w 0xb2416e830d0a26 0xa8c146852080ff 0xb4c1a380a50a06 0xb403f830d05aa)))))) (q (q (q (q (q (w 0x1fe164849305ba 0x9bc120406580ca 0x8f4127818e8107 0xb8405c8502811f) (w 0xb2411e808f0502 0x3ae19a83310132 0x2e417080270abd 0xcc4140850301f3)) (q (w 0x4fa07fc2c9066a 0x2e4170401f803e 0x51e0e483cc827f 0xf340a4c3350501) (w 0x2dc1e641598392 0xd6417083350502 0xb5418a815903aa 0x56616482d705fa))) (q (q (w 0x9bc0b081b10575 0x93c02084210286 0x1062508401083a 0x904208842f0a21) (w 0xa94170802504de 0x71c0e580410552 0x50e07c8133073e 0xd9c1208411083d)) (q (w 0xab4012802b04de 0x1041d382e1054a 0x7540fa83b506b2 0x56407c81330286) (w 0xbf416a8315061a 0x5c2015c2c905ae 0x71c0ff8195028a 0x7640af81630746)))) (q (q (q (w 0x409a801503ae 0xb5c17e83150056 0x3fa015c2c905aa 0xe7c16883bd052a) (w 0x3fa020c1cf039a 0x10416980ff862a 0x10601582c9039e 0x21209ac21f079d)) (q (w 0x12c170819f01ea 0x103c2ae825502ba 0x7d40ff840501e2 0xf9c1f0808103a6) (w 0xa5c00283f907b2 0x90413e828d052a 0x140c209841501d6 0xb240208099014a))) (q (q (w 0x1282002c02b05a2 0xefa025c0a501d6 0x904208842f0706 0xa94170802504de) (w 0xb44052804b0552 0xb2407c81d10266 0x3e40e8855b00e6 0xac16482d1000a)) (q (w 0x522002c36100ca 0x6bc1ff40738a06 0x3dc1174081862a 0x20619a80810452) (w 0x6c40cb811d01f9 0xe9c1d6841d01be 0x94c0148161082e 0x2e41708027005e))))) (q (q (q (q (w 0xebc14083f307de 0xc5417d830d0592 0x7440398081066a 0xbec18a80ff0266) (w 0x264020800505a6 0x13c403283610056 0x93c09f40058592 0x600084a10053)) (q (w 0x34c25280ad0a3d 0xf44243402b81ba 0x112c05082d4805f 0x8d40de82028083) (w 0x19610f83d1046e 0x1192040c0a1089d 0x28c22983290a2a 0x14164846905aa))) (q (q (w 0x3ac16940858ad6 0xca4243816d08f6 0xb24051845d0242 0xa742b580850126) (w 0x2141648040810b 0x5b4075846a8083 0x28c22a84b108de 0x118404982c905a6)) (q (w 0x1040428329000a 0x7ec1df4041853a 0x37e1cf81d2810b 0x1012075c2f3040d) (w 0x1132078c1f103ee 0x37c1dd40f78142 0x94208808281f3 0xa9409b82e107ea)))) (q (q (q (w 0x12c28381d30552 0xeec2ad8073073e 0x5c04281fb052a 0x14164829d05a6) (w 0x28c22440418082 0x48c22e404b8142 0x18417980d88107 0x113407b856281fb)) (q (w 0x107207bc041061a 0x8ac0d981b90416 0x110c07fc1fb045e 0x40408f84b1066a) (w 0x94c2928484823b 0x128209fc0b905c2 0x34c05d800d001e 0x119403082690a2e))) (q (q (w 0x50e05f84ac801f 0xbd427d84bb01ad 0x116423282db001e 0x140c16b814309fa) (w 0xb24140821f027e 0xbec18a80f7023a 0xc5c22c800508ca 0x3e19a8041061a)) (q (w 0x92412985050909 0xb2428180b905c2 0x3de002830d08ca 0x72400c800107b9) (w 0x3dc16b81d503b2 0xbec16483af0502 0x3c23781fb062a 0x619a8041061a)))))))) (q (q (q (q (q (q (q (w 0x3e229851508c1 0x3de096812308a9 0x2e4235824f05c1 0xb24049850302da) (w 0x4fe2828470823b 0xb2402b80a90056 0x93409f402b868a 0x1294213846a827f)) (q (w 0xac25e813f0287 0xf72015c3450492 0x2dc05c8143047e 0x12cc01582e1015a) (w 0xd141648065023a 0xae07b8005001e 0xac22a83d10269 0xbec18a841b0502))) (q (q (w 0x15ac18e83350082 0xc5407f402b8002 0x4ac21e833501ff 0x47617d81010246) (w 0x102207fc10f01fd 0x8fc0a3413f85e6 0xa403982d703aa 0x50e19a82810592)) (q (w 0x4fe21f813f08c5 0x924129850508f1 0x1cc0b680b905c2 0x50c09f82c90126) (w 0xcd407f831503f6 0x1418e830305f6 0x2e42a082d68173 0xc540fd83350286)))) (q (q (q (w 0xac08e82fb0592 0xc5c02080010ad6 0x12f406d40018082 0x129c23e84fb00c2) (w 0x924282848c8057 0xf7405b82e10a3e 0x2de1648029047e 0x2dc014807305ad)) (q (w 0x114419a83af0056 0xbec164812906c2 0x122418a800508d2 0x10418b845f061a) (w 0x50c01540298002 0x7ec1b084510246 0x11a417d802908ea 0xc342448315000a))) (q (q (w 0x4020831708be 0x124a014c07f0003 0xeac180402b815a 0x6404780708083) (w 0x7540ec82d70392 0x121a038c55b0592 0x19423540298052 0x145422d407388ae)) (q (w 0x924126850508e2 0x3c0b6807305ba 0x24c00080050592 0xa42b580a301ee) (w 0x3c032847280e7 0x70411b406581ee 0x115203fc3d1043e 0xac212807f00ca))))) (q (q (q (q (w 0x133400280f7001e 0x1cc2b580290002 0x23c1d782d2801f 0x14e2032c2c90496) (w 0x43c117822b0372 0x48c179805e80e7 0x17e2298463087e 0x1fe091812b0879)) (q (w 0x1fc075851b0881 0x24c056807300be 0x26405283dd00ca 0x13c40fd855b00e2) (w 0xb7401680050592 0x3c00084930592 0x624780290ad6 0xc3c22e4005866e))) (q (q (w 0x25c04f83cc801f 0x124c05684aa8053 0x600280010922 0x161b684eb06d5) (w 0x8ca011c02306b5 0xe241b7402d824a 0x1961ca826480bf 0xdfc09e824706b5)) (q (w 0x6600c842880e3 0x1ce18a83090839 0x14e203fc3db0705 0x94c28e408f87ba) (w 0x17e124805e812f 0x142a04cc1190a19 0x4cc0e940a3834e 0x2e60138560816f)))) (q (q (q (w 0x119a075c2010a69 0x13cc23340f786ea 0x43e124839881ff 0x108a08cc04901a1) (w 0x71c0ea411d829a 0x7640bc822e8267 0xdcc23d413f83ee 0x41e083845e8287)) (q (w 0x14c207bc0f70915 0xb3c058405380a6 0x51610782288163 0x32a0a3c0c30a31) (w 0xe0427a41498142 0x49e09382c682b3 0xb72022c0450a79 0x32a02fc27900be))) (q (q (w 0x1e2008c0cf0022 0x7fc05b40798562 0x9400a82cc816f 0x32c06882d905aa) (w 0x56e12180fe804b 0xd6a0a8c15103bd 0x754098839f02b2 0xda2098c1fb03b2)) (q (w 0xed40ea41598636 0x7ec161415d873e 0x586194834682bf 0x80a0b1c2b70aad) (w 0x5f4117416f837e 0x12f406a41718302 0x3940f680e881ab 0x5ee19d82e481cb)))))) (q (q (q (q (q (w 0xdc40c1c23b0261 0x6220c7c0010966 0x91c038827b0582 0xc3424a834c80e3) (w 0xa1418d829a8313 0x8740b782188327 0x127407d827882df 0x10c01f83dc81f7)) (q (w 0x66617884f6832b 0x1be122806f0541 0xd1a0cec42b09d9 0x77a0cfc32b056a) (w 0xad427341a3818a 0x240548192834f 0x2cc04740098246 0x2bc299408f815e))) (q (q (w 0x6c613185668327 0x76a0d9c0010901 0xb2427841b587c6 0x6ca0dbc45d0902) (w 0x6e612f826301fe 0xdec212813b05bd 0x3401b81b9037b 0x6e60dc800c837f)) (q (w 0x6da025c04b09c1 0x59c1ad818701ce 0x88c07183850276 0xdec05581e307c6) (w 0xcc01b81bf0372 0x34144815304c6 0xb2c18480408067 0xab417d84328083)))) (q (q (q (w 0x8a41e383c50336 0x131c1d484f50532 0xa4420e40ab83f6 0x8bc11583bf032e) (w 0xee2071c31f03e6 0x39e0fe822902fa 0x140203cc1ad00f1 0x16c03840bf817e)) (q (w 0x21c0d2807a80e3 0x43c13b407b811a 0x37400083710042 0xbcc09680db015a) (w 0x4b417980db097a 0x21e075845c8043 0x3405d80d7014e 0xbcc010805900a2))) (q (q (w 0x2e41cc4021825a 0xb2416a8293019a 0xbf425040b98966 0x2e424980030552) (w 0xb5414980b50732 0x9a422782c905ae 0x4c2001c0210102 0x41b880a10aaa)) (q (w 0x3e205cc4730043 0x8ec168808507be 0x62c074408583f6 0x39200fc01f01ca) (w 0x35206ec29f0322 0x96419e40d584e2 0x3541ab835107aa 0x3741ad815b048e))))) (q (q (q (q (w 0x2141698303003e 0x1174091818f0126 0x2e422782f309e2 0xdc416480f708e6) (w 0x5b400fc0030002 0x24c0c784728173 0x3f205cc0030172 0x9dc12482e1015a)) (q (w 0xc5c04982d30476 0x41b882c9099a 0x20c00f806105e6 0x84227401f8172) (w 0xe001801f08e6 0x156c2a584df096d 0x7e164827f0612 0x47400580070065))) (q (q (w 0x2e14282830a0a 0xd541a7812305ed 0xdc416d800a8043 0x4001814301fe) (w 0x141412482dc8017 0xc16480ff0286 0x49c01040338002 0xc640f183cb06a6)) (q (w 0xabc0de828905ee 0x534295811d006e 0xc74075845d0a0a 0x3fc0a1800b0066) (w 0xc000837105b6 0x3fc16d811c8017 0x86000814306e2 0x840a7833700bd)))) (q (q (q (w 0xb2407f8143091e 0xc005800106e2 0xeac17d83ba8007 0x86001846c8017) (w 0x9e41a384ed054d 0x80424f40338922 0x20e02d813880bf 0x2e606082f109fd)) (q (w 0x35617780bd095d 0x37618682c905a5 0x396130833f05d1 0x34406780b30051) (w 0xc8c140841b032a 0xa61828163034e 0x25a071c0e30699 0xa441db40978022))) (q (q (w 0x25a074c311068e 0x43424c80b50162 0x43401440978652 0x761bc801c8053) (w 0x12441e282ad09a1 0x3f60ff84ec81f3 0xf0a07fc3270981 0xd0c172410f852a)) (q (w 0x49e262805e823b 0x49422280a10131 0x113c233812708ba 0x4840434099890e) (w 0xc741f240998132 0x117424381010332 0xca426041278242 0x40424381270902))))))) (q (q (q (q (q (q (w 0xc2c0ce83c8824f 0x123c19783210692 0x122c0bb8209043e 0x31425c856903ba) (w 0x78403c82ea8273 0x340a5825d0076 0x8c41bf80828077 0x14c01d81dd09c6)) (q (w 0xee09281010272 0x40401d80ad0291 0x2cc009804c8077 0x132404d832301a2) (w 0x1174097830f00fa 0x55c08080a10076 0x11ec04c8127089e 0x25c293403b890e))) (q (q (w 0xd2c14782a3004e 0x33c00882e30162 0x120419480b5060e 0x404093844f0076) (w 0x92008c48708f6 0xc342608189065a 0x121c012c10d0142 0x341c38038804f)) (q (w 0xbc405c85590036 0x44407f40398186 0xc4c22e816f088a 0x120424383c107a6) (w 0xca4015403b8072 0x123c2b280390902 0x11ec013844f0076 0x3f2008c011090e)))) (q (q (q (w 0x9e42a685530a96 0xc6c037831d0702 0x3ac22e812902b2 0x125c24782c10516) (w 0xb0417681290636 0x12c1d2805e804f 0x324245802708ba 0x9c12d801c804f)) (q (w 0x111200ec2ed0582 0xf402a80cf0212 0xaf40d58275015a 0x91c176828904ae) (w 0xb14033807a804f 0x40401e845d088a 0x32c29f809b008a 0xa1c0bd80ad0102))) (q (q (w 0xbb4064801d004e 0x1cc16a4007800e 0xe2c1d183a1016e 0x504040827906ca) (w 0x824109821503c6 0x123c24580f70922 0x12bc251831d0492 0xbb40ab852f09ca)) (q (w 0x7425a800c803b 0x120417680070872 0x1242003c0c90006 0x14bc0ee831d0412) (w 0x123c173825d001a 0x7627482ed0872 0x74013c0030901 0xbb41bf8070803b))))) (q (q (q (q (w 0x1c233801d004e 0x4b401c8026800f 0x74003844e803b 0x1322003c47b0022) (w 0xc24140118142 0xae1c08508803b 0x10201cc00308fd 0xd24074803301da)) (q (w 0xea419784910342 0xce18684c30302 0x153401dc17f03b1 0x7c424d403d83fe) (w 0x116042839c8083 0x12e0ea839f09e9 0x136a029c1290435 0x11618681fb008a))) (q (q (w 0x15617280c10019 0x15602a80bd05c9 0x1a02fc2b90889 0xcc263406f84d2) (w 0x5e406f4033861a 0x7dc0b8822f09ea 0xb5c1d284d480e3 0x762009c0150026)) (q (w 0x124200ac0a50032 0x14ea00cc0f501e6 0x1c23940738752 0x13d414c838280f3) (w 0xee203dc1fb0776 0x85407c407d873e 0x2840c1854e8107 0xbbc27b408583f6)))) (q (q (q (w 0xccc19c8280812f 0x29629584668133 0xdb2056c30d09a5 0x34a032c36b00ca) (w 0x13c23340b18186 0x2d60b48466809f 0x4a025c1fb0095 0x7042334013813e)) (q (w 0x2de0e28466813f 0x119a05cc37b08cd 0xdf423340c186fe 0x17602e84668193) (w 0x119a030c06108cd 0x4f4233405780ae 0x16e02d846681a7 0x119a06fc14b08cd))) (q (q (w 0x5ac23340e982ca 0x3ce0ab815481db 0xdb2031c15700c5 0x2c07140f589b2) (w 0x3b2005c34d054a 0x18405a40f780c2 0x34c1238022816b 0x3e626c84ee8047)) (q (w 0x138c132803703b9 0xc404440fd81ea 0x34c0744031811a 0x2ae10880aa81a7) (w 0x31e06f80c703c1 0x3ca06fc05d01b5 0xe1c0d181dd044a 0x1640308051001a)))))) (q (q (q (q (q (w 0x242028c0c301b2 0x12a427c405981c2 0x7740d480f28123 0x4ca070c0c50346) (w 0x2ec2b240e983ea 0x136405c836c8177 0x31e10f80c681e7 0x13e02780570019)) (q (w 0x156c18681a701c5 0x11cc089847b03f6 0x2c1a440e3890e 0xb62005c1fb061a) (w 0x28400880ad0056 0xd0404b4011861a 0x117409185468057 0x35402782ef01d6))) (q (q (w 0x25e07180030902 0x4dc1fb843100f5 0x12c0ae81d902fe 0x5422780a10996) (w 0x1ee239809703f6 0x22c03580750511 0x13c2a140318062 0x31c05d80c3001a)) (q (w 0x1ec075845d0242 0x96012844e80eb 0x117203ac075090e 0x1ec03a80eb00a6) (w 0x14c0a181b280a7 0x29c054809080a7 0x1174178805100eb 0x11cc243805309ba)))) (q (q (q (w 0x134116840280a3 0x4c19180b30326 0x344065813f0027 0x113c02080a10236) (w 0x4fc0208012809b 0x28406880cb0142 0x10602684728027 0x11bc226810b0025)) (q (w 0x14402982690082 0x91c04981308027 0x34060805b0046 0xbb41a082730a5e) (w 0x4e23980530026 0x8e074807f0095 0xdc4020c045090d 0x4c01380130366))) (q (q (w 0x128424a8160809b 0x3742878325002e 0xc341648269003e 0x11c4010846d08de) (w 0x4e0098053009a 0x4a00bc0b70059 0x4e0298269000e 0x7e26c80c303bd)) (q (w 0xdc0ef402d889e 0x136405c836d00ca 0xb405c8084806f 0xb601384730026) (w 0x1ec00980c90081 0x3b40c281b48083 0x13640648061016a 0x10423780110896))))) (q (q (q (q (w 0xb4009807b0192 0x4407c80128023 0x121c089800a8023 0xb606185648017) (w 0x42408473004a 0x2c008848b06ea 0xe3c1b14041890e 0x13441d185490046)) (q (w 0x542ad81d5062a 0x15bc0fd84cb0096 0x8e040844f06ea 0xbe239802f0269) (w 0xac1a083450046 0x8e24580410022 0x8e01180270081 0x94005802d08e5))) (q (q (w 0x24043400b890e 0x394061811d0512 0x2c1a082ef00aa 0x46408740098046) (w 0x15bc08580150852 0x113c01781fb0096 0xd141a080090102 0x1e2004c0110016)) (q (w 0x121c1b88377008a 0x2424080030002 0xc5403f40098022 0x6ea005c3bb0772) (w 0x3c40814011808e 0x2cc057804307c2 0x8e09f80cb01a2 0x2540478011019d)))) (q (q (q (w 0x65c0118071013a 0x42c0fd83910456 0x130c20684d08023 0x123c18683a9033e) (w 0x8e17c800902c6 0x24247831308b9 0x24197848e804b 0x2f40538058804f)) (q (w 0x1a40ba8067001a 0xc4045808d00ee 0x47c2948473016e 0xd2c159805f00ba) (w 0x113c004848f004e 0xb6004848e8057 0x8c144802b0049 0x8e23d802908f6))) (q (q (w 0x23405b852908e5 0x17c02e806b023e 0x123c013834b0566 0xa40118009089e) (w 0x44c011c02508f6 0x27c1028238804b 0x7741a2847309c6 0x9401181010186)) (q (w 0x96011810d089e 0xcbc013c009020d 0x882014c023004a 0x2c404982d50956) (w 0x148c22780c300ba 0x9c014800f0202 0x8c0868023004a 0x8e019802c801f))))))))) (q (q (q (q (q (w 0x34a012c12b01bd 0xdac130800d031a 0x136407a81b10346 0x8f426840278172) (w 0xb5416c83b70596 0x35c053804e8053 0xe5c07e402b81b6 0x1364002836b02e6)) (q (w 0x9e13480270172 0x10ac10980ef03d5 0xbe1d481f5038e 0x9a018c07d03a9) (w 0x11ca013c48b0012 0x24247802702be 0x6600c80cc804f 0x124004848f0232))) (q (q (w 0x9e01380418142 0x3ea00cc01901a1 0x80404d8103071a 0x153418a8082808b) (w 0xea426d800b0ab6 0xce418a80288017 0x5c104849100e6 0x11422e800b03de)) (q (w 0xfc0218047088a 0xea4074803d0032 0x2e0508009091e 0x9c005801108e5) (w 0x11d2005c44f0082 0x2424440118012 0x7fc01d8030802f 0x9e06285688033)))) (q (q (q (w 0x117a005c00b00f1 0x23c11540298012 0x7ec0658019002a 0x113c00580a10216) (w 0x240c680ec8017 0x7c157847700c2 0x2c26c80a501e6 0x12f402b84be802b)) (q (w 0x2a00cc00b0056 0x15140a8401f803e 0x54002839704d2 0x2c26c80a501e6) (w 0x5623f83c10172 0x7c00a80090905 0x28c07640158916 0x3cc00282af0a6e))) (q (q (w 0xdc05c84d9014a 0x140c680f6800b 0x3cc26c80a5055e 0x1600480b90016) (w 0x121c01c801505b6 0x3a00ac01505b6 0xd7400a8005028e 0x4c24740058016)) (q (w 0x121a009c033000a 0x101a001c0130006 0x135c04c802f01ce 0x560fd83a90422) (w 0x1242001c0030901 0x131c14c8211002a 0x561d481fb09ea 0xbc4030807501b1))))) (q (q (q (q (w 0xc22e801f8186 0x414239402b8016 0x3c001402b8056 0x640918486805f) (w 0xc6015802f0016 0x2c01882ef090d 0xae001802b005e 0x2c061800504cd)) (q (w 0x41422e40058006 0x62015c02b08e6 0xbc00b82ef0246 0x66001800b003e) (w 0x5c22382ef0049 0x8241158117022a 0x6401481f903ba 0x30c004802b0022))) (q (q (w 0x121a008c0030016 0x18400240138026 0xc005812d0a8e 0x121a002c0130022) (w 0x1417782f1001e 0x512001c0030016 0x7ec00a8003035e 0x1bc002c473005a)) (q (w 0x460118486801f 0xd4144806d0111 0x9c0d182610386 0x3415f84e501c2) (w 0x6c06d80bf00c6 0x4409682ef02f6 0x30c002800f0006 0x424080058016)))) (w 0x24055801c8003 0x121c1bb80070042 0xc1ba80050046 0x2))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2506093 : (runProg 5 (evenMask 217) (s2506093,get4 s2506093 0) p2506093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h28 h44 h56 h58 h59 h64 h91 h92 h114 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u26 := (R (R (R Z4046 u56 56) u90 90) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u42 := (R (R (R Z4120 u56 56) u106 106) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u60 := (R (R (R Z4162 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506093 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 (R u26 Z1519 26) 62),Z3519,(R u1 Z3 1)⟩,⟨Z370,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z4129 u56 56) u120 120),Z370⟩,⟨Z777,(R Z2299 u173 173),Z777,Z777⟩,⟨(R u21 Z1085 21),Z2753,(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1588,Z3690,(R u65 Z70 65)⟩,⟨(R u42 (R u26 Z475 26) 42),Z1957,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z815,Z2385,Z815,Z815⟩,⟨(R u21 Z1144 21),(R u57 Z2926 57),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z151,(R (R Z1735 u33 33) u50 50),Z3906,Z151⟩,⟨Z547,Z2048,Z547,Z547⟩,⟨Z936,Z2414,Z936,Z936⟩,⟨Z1219,Z3211,Z1219,Z1219⟩⟩,⟨⟨Z187,Z1808,Z4019,Z187⟩,⟨Z650,(R (R (R Z2194 u44 44) u59 59) u171 171),Z650,Z650⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2615 u59 59) u179 179),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z3325,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1553,Z3546,(R u65 Z21 65)⟩,⟨Z403,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z4140,Z403⟩,⟨(R u15 Z782 15),(R u62 (R u42 Z2335 42) 62),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u85 Z1106 85),Z2806,(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3773,(R u1 Z101 1)⟩,⟨Z496,(R u37 Z1969 37),Z496,Z496⟩,⟨Z819,(R u15 Z2389 15),Z819,Z819⟩,⟨(R u85 Z1166 85),(R u62 (R u57 Z3106 57) 62),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z161,Z1765,Z3918,Z161⟩,⟨Z565,(R u57 (R u42 Z2067 42) 57),Z565,Z565⟩,⟨(R (R Z962 u17 17) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z287,Z1818,Z4033,Z287⟩,⟨Z723,(R Z2221 u123 123),Z723,Z723⟩,⟨(R Z1039 u92 92),(R (R Z2641 u113 113) u123 123),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u21 Z1456 21),Z3375,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u15 Z1563 15),Z3639,(R u1 Z37 1)⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 Z1908 37),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u15 Z786 15),(R u62 Z2343 62),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u85 Z1111 85),(R (R Z2829 u53 53) u56 56),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1640,Z3817,(R u65 Z115 65)⟩,⟨Z516,(R u101 Z1999 101),Z516,Z516⟩,⟨Z883,(R u15 Z2395 15),Z883,Z883⟩,⟨Z1188,(R u57 Z3118 57),Z1188,Z1188⟩⟩,⟨⟨Z176,Z1782,Z3939,Z176⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u42 Z2135 42),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z980 91),Z2483,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u26 Z1305 26),Z3300,(R u26 Z1305 26),(R u26 Z1305 26)⟩⟩,⟨⟨(R u15 Z308 15),Z1857,Z4072,(R u15 Z308 15)⟩,⟨(R u15 Z729 15),Z2258,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2647,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u26 Z1501 26),Z3471,(R u26 Z1501 26),(R u26 Z1501 26)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1580 91),Z3663,(R u1 Z45 1)⟩,⟨(R u42 (R u26 Z469 26) 42),(R u37 Z1913 37),(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,⟨Z795,Z2359,Z795,Z795⟩,⟨(R u21 Z1132 21),(R (R Z2856 u117 117) u120 120),(R u21 Z1132 21),(R u21 Z1132 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1658 u92 92),Z3866,(R u65 Z130 65)⟩,⟨(R u15 Z530 15),Z2029,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z921,(R u15 Z2402 15),Z921,Z921⟩,⟨Z1196,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1196,Z1196⟩⟩,⟨⟨Z182,Z1797,Z3952,Z182⟩,⟨(R Z615 u92 92),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z990,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z990,Z990⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z3318,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z1869,Z4107,(R (R Z350 u69 69) u79 79)⟩,⟨(R u15 Z736 15),Z2276,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u21 Z1077 21),(R u114 Z2676 114),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u26 Z1512 26),Z3500,(R u26 Z1512 26),(R u26 Z1512 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1529,Z3521,(R u1 Z5 1)⟩,⟨(R Z376 u136 136),(R u101 Z1889 101),Z4132,(R Z376 u136 136)⟩,⟨(R u15 Z778 15),Z2329,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R Z1102 u150 150),(R (R (R Z2776 u50 50) u53 53) u56 56),(R Z1102 u150 150),(R Z1102 u150 150)⟩⟩,⟨⟨Z87,(R u91 Z1592 91),Z3756,Z87⟩,⟨(R u42 (R u26 Z478 26) 42),(R u37 Z1959 37),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z816,(R u15 Z2386 15),Z816,Z816⟩,⟨(R Z1154 u151 151),(R u57 Z2927 57),(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨Z156,(R u114 Z1750 114),Z3909,Z156⟩,⟨(R u91 Z548 91),Z2052,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z942,Z2420,Z942,Z942⟩,⟨Z1222,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1222,Z1222⟩⟩,⟨⟨Z190,Z1811,Z4022,Z190⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2616 u59 59) u179 179),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3327,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u15 Z1556 15),Z3609,(R u65 Z25 65)⟩,⟨Z404,Z1905,(R (R Z4150 u56 56) u120 120),Z404⟩,⟨(R u15 Z783 15),(R u42 Z2340 42),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u85 Z1107 85),Z2823,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3774,(R u1 Z102 1)⟩,⟨(R (R Z509 u90 90) u106 106),(R u37 Z1970 37),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z821,Z2390,Z821,Z821⟩,⟨(R u85 Z1167 85),(R u62 (R u57 Z3111 57) 62),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z163,Z1770,Z3925,Z163⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u57 (R u42 Z2070 42) 57),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z970 91),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u26 Z1293 26),Z3246,(R u26 Z1293 26),(R u26 Z1293 26)⟩⟩,⟨⟨Z288,Z1819,Z4067,Z288⟩,⟨(R u15 Z725 15),(R (R Z2222 u105 105) u123 123),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1040 u92 92),(R (R Z2642 u113 113) u123 123),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1470 u157 157),Z3385,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u15 Z1569 15),Z3641,(R u1 Z38 1)⟩,⟨Z459,(R u37 Z1910 37),Z459,Z459⟩,⟨(R u15 Z787 15),(R u62 Z2345 62),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R u85 Z1112 85),(R (R Z2830 u53 53) u56 56),(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1653 u92 92),Z3820,(R u65 Z118 65)⟩,⟨(R u15 Z517 15),Z2011,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z894 26),(R u15 Z2398 15),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1190,(R u57 Z3124 57),Z1190,Z1190⟩⟩,⟨⟨Z177,Z1785,Z3943,Z177⟩,⟨(R Z612 u92 92),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u91 Z982 91),Z2484,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z323 u5 5),Z1865,(R (R Z4075 u56 56) u120 120),(R Z323 u5 5)⟩,⟨(R u15 Z730 15),Z2267,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u85 Z1060 85),(R u60 Z2655 60),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u62 Z1504 62),Z3475,(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1583,Z3665,(R u65 Z63 65)⟩,⟨(R u26 Z471 26),(R u101 Z1936 101),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z796,Z2370,Z796,Z796⟩,⟨(R u21 Z1133 21),(R u57 Z2923 57),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z139,Z1712,Z3868,Z139⟩,⟨(R u91 Z541 91),(R Z2035 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u114 Z922 114),Z2409,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R Z1205 u56 56),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨Z183,Z1799,Z3954,Z183⟩,⟨(R Z616 u92 92),Z2170,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z992,(R u114 (R Z2590 u113 113) 114),Z992,Z992⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z3319,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1870,(R (R Z4110 u56 56) u120 120),(R (R Z352 u69 69) u79 79)⟩,⟨(R u15 Z743 15),(R u37 Z2278 37),(R u15 Z743 15),(R u15 Z743 15)⟩,⟨(R u21 Z1078 21),(R u114 Z2677 114),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u62 (R u26 Z1513 26) 62),Z3501,(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1540,Z3524,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z377 u136 136),(R u101 Z1891 101),Z4134,(R Z377 u136 136)⟩,⟨(R u15 Z780 15),(R u42 Z2330 42),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u85 Z1103 85),(R u114 Z2798 114),(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1597 91),Z3765,(R u1 Z90 1)⟩,⟨(R u42 (R u26 Z479 26) 42),(R u37 Z1960 37),(R u42 (R u26 Z479 26) 42),(R u42 (R u26 Z479 26) 42)⟩,⟨Z817,Z2387,Z817,Z817⟩,⟨(R u85 Z1158 85),(R u57 Z2928 57),(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨Z158,Z1751,(R (R Z3914 u56 56) u120 120),Z158⟩,⟨(R u91 Z554 91),Z2055,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z943,Z2435,Z943,Z943⟩,⟨Z1225,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1225,Z1225⟩⟩,⟨⟨(R Z272 u5 5),(R Z1813 u97 97),Z4025,(R Z272 u5 5)⟩,⟨Z719,(R (R Z2219 u105 105) u123 123),Z719,Z719⟩,⟨(R Z1037 u92 92),(R (R Z2618 u59 59) u179 179),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u21 Z1449 21),Z3328,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u15 Z1561 15),Z3613,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z405,(R u37 Z1906 37),Z4153,Z405⟩,⟨(R u15 Z784 15),(R u62 (R u42 Z2341 42) 62),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u85 Z1108 85),Z2824,(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3810,(R u1 Z103 1)⟩,⟨Z512,(R u37 Z1972 37),Z512,Z512⟩,⟨Z822,(R u15 Z2391 15),Z822,Z822⟩,⟨(R u85 Z1169 85),(R u62 (R u57 Z3112 57) 62),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z164,Z1773,Z3931,Z164⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u57 (R u42 Z2074 42) 57),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z971 91),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u26 Z1294 26),(R (R Z3259 u123 123) u125 125),(R u26 Z1294 26),(R u26 Z1294 26)⟩⟩,⟨⟨Z289,Z1822,Z4069,Z289⟩,⟨(R u15 Z727 15),Z2254,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1041 u92 92),(R (R Z2644 u113 113) u123 123),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u85 Z1481 85),Z3445,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u15 Z1573 15),Z3651,(R u1 Z39 1)⟩,⟨(R u26 Z462 26),(R u37 Z1911 37),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z791,(R u62 (R u42 Z2346 42) 62),Z791,Z791⟩,⟨(R u21 Z1130 21),Z2849,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1655 u92 92),Z3825,(R u65 Z126 65)⟩,⟨(R u15 Z519 15),Z2016,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z897 26),(R u15 Z2400 15),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨Z1193,(R u62 Z3168 62),Z1193,Z1193⟩⟩,⟨⟨Z180,(R Z1788 u33 33),Z3946,Z180⟩,⟨Z613,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z613,Z613⟩,⟨(R Z985 u81 81),Z2485,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z333,Z1866,Z4078,Z333⟩,⟨(R u15 Z731 15),(R (R Z2270 u106 106) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u60 Z2656 60),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z3495,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u91 Z1584 91),Z3668,(R u65 Z65 65)⟩,⟨(R u26 Z473 26),(R u101 Z1938 101),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z803,Z2382,Z803,Z803⟩,⟨(R u21 Z1140 21),(R u57 Z2924 57),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z141,(R u42 Z1723 42),Z3896,Z141⟩,⟨Z542,Z2042,Z542,Z542⟩,⟨(R u114 Z925 114),Z2411,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨Z1213,(R (R u62 (R Z3183 u58 58) 62) u190 190),Z1213,Z1213⟩⟩,⟨⟨Z184,Z1800,(R (R Z3957 u56 56) u120 120),Z184⟩,⟨(R Z617 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2594,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z3321,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨Z353,(R u37 Z1873 37),Z4113,Z353⟩,⟨(R (R u15 Z745 15) u143 143),(R u37 Z2287 37),(R (R u15 Z745 15) u143 143),(R (R u15 Z745 15) u143 143)⟩,⟨(R u21 Z1080 21),Z2683,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u62 Z1515 62),Z3506,(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1548 u90 90) u126 126),Z3525,(R u65 Z19 65)⟩,⟨Z401,(R u101 Z1895 101),(R (R Z4137 u56 56) u120 120),Z401⟩,⟨(R u15 Z781 15),(R u62 Z2332 62),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u85 Z1104 85),(R (R (R Z2803 u117 117) u120 120) u126 126),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1627 u28 28) u160 160),Z3769,(R u1 Z92 1)⟩,⟨Z486,(R u37 Z1961 37),Z486,Z486⟩,⟨Z818,Z2388,Z818,Z818⟩,⟨(R u85 Z1159 85),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z159,(R u114 Z1754 114),Z3917,Z159⟩,⟨(R u91 Z558 91),(R Z2060 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z946,(R (R (R Z2456 u44 44) u64 64) u176 176),Z946,Z946⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z284,(R Z1814 u97 97),(R (R Z4030 u56 56) u120 120),Z284⟩,⟨Z722,(R (R Z2220 u105 105) u123 123),Z722,Z722⟩,⟨Z1038,(R (R Z2619 u59 59) u179 179),Z1038,Z1038⟩,⟨(R u21 Z1455 21),Z3351,(R u21 Z1455 21),(R u21 Z1455 21)⟩⟩⟩,⟨⟨⟨Z35,Z1562,Z3632,Z35⟩,⟨(R u1 Z408 1),(R u37 Z1907 37),(R (R Z4164 u56 56) u120 120),(R u1 Z408 1)⟩,⟨(R u15 Z785 15),(R u42 Z2342 42),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u85 Z1109 85),Z2825,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3816,(R u1 Z104 1)⟩,⟨(R u15 Z513 15),(R u101 Z1996 101),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z825 u79 79),(R u15 Z2392 15),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1187,(R u57 Z3117 57),Z1187,Z1187⟩⟩,⟨⟨Z175,Z1774,(R (R Z3936 u56 56) u120 120),Z175⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u57 Z2080 57),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z972,Z2482,Z972,Z972⟩,⟨(R u26 Z1296 26),(R (R Z3260 u123 123) u125 125),(R u26 Z1296 26),(R u26 Z1296 26)⟩⟩,⟨⟨Z291,(R (R Z1843 u44 44) u164 164),Z4070,Z291⟩,⟨(R u15 Z728 15),Z2256,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u21 Z1050 21),(R Z2645 u123 123),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1500,Z3449,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1575 u27 27),Z3661,(R u1 Z44 1)⟩,⟨(R u42 Z463 42),(R u37 Z1912 37),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z793,(R u62 (R u42 Z2348 42) 62),Z793,Z793⟩,⟨(R u21 Z1131 21),Z2851,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1657 u92 92),Z3854,(R u65 Z129 65)⟩,⟨(R u15 Z525 15),Z2022,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z906 u17 17) u50 50),(R u15 Z2401 15),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1194,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1194,Z1194⟩⟩,⟨⟨Z181,Z1796,Z3949,Z181⟩,⟨(R Z614 u92 92),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z989,Z2487,Z989,Z989⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z3317,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z336,Z1868,Z4104,Z336⟩,⟨(R u15 Z734 15),(R (R Z2273 u106 106) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1076,(R u60 Z2667 60),Z1076,Z1076⟩,⟨(R u26 Z1511 26),Z3496,(R u26 Z1511 26),(R u26 Z1511 26)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u91 Z1586 91),Z3670,(R u65 Z67 65)⟩,⟨(R u42 Z474 42),(R u101 Z1941 101),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z814,Z2383,Z814,Z814⟩,⟨(R u21 Z1141 21),(R u57 Z2925 57),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨Z150,(R u42 Z1727 42),Z3900,Z150⟩,⟨(R u91 Z546 91),Z2046,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z930 u81 81) u90 90),Z2413,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1216,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z1216,Z1216⟩⟩,⟨⟨Z185,Z1801,Z3960,Z185⟩,⟨(R Z643 u5 5),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2610,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z3322,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨Z359,(R u37 Z1875 37),Z4126,Z359⟩,⟨(R (R u15 Z748 15) u143 143),(R u37 Z2296 37),(R (R u15 Z748 15) u143 143),(R (R u15 Z748 15) u143 143)⟩,⟨(R u21 Z1083 21),(R u114 Z2689 114),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u62 (R u26 Z1518 26) 62),Z3517,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2506093 ok2506093)
