import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (lf 155655) (lf 35737416622121) (lf 1826911) (lf 3506497)) (node (lf 14161191059) (lf 101717107875993) (lf 66528037642341) (lf 125353990062096)) (node (lf 87421711769747) (lf 1441187619047702576) (lf 9445818464107210014928) (lf 136351656640566)) (node (lf 10847144912193109417990) (lf 12396644407632502292496) (lf 141304224751841) (lf 10847144912193109417990))) (node (node (lf 7231862348606289805445) (lf 106114751766697) (lf 140202699612319) (lf 3490135)) (node (lf 99516339658901) (lf 16845856923) (lf 1117020816129425576) (lf 139648178307096)) (node (lf 10551960982613777399830) (lf 15369543813) (lf 1024101) (lf 1966192)) (node (lf 10920940892388331929636) (lf 1810629) (lf 3293443) (lf 10920940892388331929636))) (node (node (lf 13745036271621) (lf 33538661720085) (lf 17248821409) (lf 3244399)) (node (lf 47830433718279) (lf 35738356211743) (lf 1957999) (lf 1294366)) (node (lf 106113677910161) (lf 1695949) (lf 2072701) (lf 131956697071716)) (node (lf 12483674284) (lf 1843415) (lf 3391773) (lf 12483674284))) (node (node (lf 918828892453707908) (lf 101717107957927) (lf 1612345848116068390) (lf 3187075)) (node (lf 118209782145159) (lf 140200686117039) (lf 131407143362735) (lf 136350717116456)) (node (lf 99517145063557) (lf 7449747535) (lf 140204578824415) (lf 99517145063557)) (node (lf 7449485359) (lf 53332555816989) (lf 3178801) (lf 7449485359)))) (node (node (node (lf 1204359) (lf 35737416605713) (lf 53332690001999) (lf 3293511)) (node (lf 15944596496403) (lf 106115288703129) (lf 132506789404901) (lf 92369177608216)) (node (lf 981871590655615122) (lf 141300197744817) (lf 9445818464106941382832) (lf 117660629778496)) (node (lf 100616656707719) (lf 1080987069898670284) (lf 141304224555201) (lf 100616656707719))) (node (node (lf 4765048839) (lf 132504104607917) (lf 140202699514015) (lf 3440993)) (node (lf 12147957909) (lf 68723839311931) (lf 68727060930605) (lf 105563585773596)) (node (lf 105014166282395) (lf 56630687883271) (lf 25233924200) (lf 125358687682646)) (node (lf 128104447385737) (lf 120960373522580) (lf 3482023) (lf 128104447385737))) (node (node (lf 92918464454791) (lf 101716973625493) (lf 130307766132901) (lf 3375473)) (node (lf 47832447049751) (lf 69823350956063) (lf 69826572574799) (lf 131951999451166)) (node (lf 106113677861009) (lf 1679437) (lf 140754468946156) (lf 139653412798566)) (node (lf 7315267629) (lf 1843353) (lf 3309863) (lf 7315267629))) (node (node (lf 113811198828687) (lf 855785096552530086) (lf 1071984270166999238) (lf 3359103)) (node (lf 7896026205551422750854) (lf 140200551866527) (lf 1974385) (lf 117659824472116)) (node (lf 125906229502117) (lf 16040730831) (lf 1153061709118423230) (lf 125906229502117)) (node (lf 7449600047) (lf 12839492372788972978204) (lf 3359031) (lf 7449600047)))) (node (node (node (lf 9463472261) (lf 62125695639569) (lf 69825498701855) (lf 3260747)) (node (lf 29138736029701) (lf 106115288604825) (lf 132506789404841) (lf 1245208)) (node (lf 33537051025429) (lf 869299194036617376) (lf 2056371) (lf 131954281152576)) (node (lf 127005338427527) (lf 1761491) (lf 9482770506746634698944) (lf 127005338427527))) (node (node (lf 11208351879) (lf 8855301943827497320592) (lf 53332690051153) (lf 3539297)) (node (lf 1237015) (lf 68723839311917) (lf 132507057823917) (lf 125354795368476)) (node (lf 7010483411371519295630) (lf 118211393151111) (lf 140754200363192) (lf 139652339056726)) (node (lf 8560118005452542083208) (lf 188022797295638) (lf 3178761) (lf 8560118005452542083208))) (node (node (lf 92919001325701) (lf 99517749035156) (lf 1062977070778040484) (lf 3539313)) (node (lf 100615985504407) (lf 96114251522628260181950494) (lf 140203907735783) (lf 100066832859176)) (node (lf 8265006124671490523280) (lf 14832738501) (lf 2089087) (lf 138555109113976)) (node (lf 15906250925) (lf 6376104027) (lf 3457321) (lf 15906250925))) (node (node (lf 6493974569610265067656) (lf 855784546461073558) (lf 1071983720075411622) (lf 3506559)) (node (lf 153933305790472) (lf 140200551768223) (lf 13577312605488510992464) (lf 138550545711156)) (node (lf 1368103) (lf 16040845519) (lf 141304359002353) (lf 1368103)) (node (lf 16040468655) (lf 15101305037) (lf 3522871) (lf 16040468655)))) (node (node (node (lf 11074117765) (lf 97318524493969) (lf 69825364418591) (lf 3244369)) (node (lf 10268876947) (lf 9150449853405299277976) (lf 136904835899561) (lf 126454038577176)) (node (lf 990879889489084564) (lf 1153027619828400288) (lf 137454121795762) (lf 1753174)) (node (lf 1384489) (lf 14430134419) (lf 3187075) (lf 1384489))) (node (node (lf 13356032135) (lf 12550856883) (lf 193520556802128) (lf 3539303)) (node (lf 17044108140551) (lf 35738356244535) (lf 139104127590573) (lf 92369580261406)) (node (lf 88521357631633) (lf 117661570228358) (lf 17114816731) (lf 136354475212896)) (node (lf 163831125229612) (lf 14967038151) (lf 3424537) (lf 163831125229612))) (node (node (lf 86321394720901) (lf 170428463505446) (lf 1892455) (lf 3449251)) (node (lf 118209782145171) (lf 106115691372719) (lf 140203907735727) (lf 123156577386536)) (node (lf 29139809902597) (lf 15906480269) (lf 210015244501054) (lf 29139809902597)) (node (lf 1062946280693858444) (lf 16846119067) (lf 3244331) (lf 1062946280693858444))) (node (node (lf 7674638256168252850312) (lf 136901614297269) (lf 57731273498665) (lf 86871082516496)) (node (lf 10805780617) (lf 1581121) (lf 132507192107241) (lf 123157516910646)) (node (lf 30239724199943) (lf 62128917192783) (lf 141304358969569) (lf 30239724199943)) (node (lf 12819226767) (lf 14832738461) (lf 3350935) (lf 12819226767))))) (node (node (node (node (lf 141838207991812) (lf 35737416622097) (lf 53332690034775) (lf 3522881)) (node (lf 10403111059) (lf 136901614297257) (lf 62129454227497) (lf 131951059927056)) (node (lf 102815008792731) (lf 175926223028272) (lf 9445818464107210014896) (lf 138550679928886)) (node (lf 100617059377319) (lf 12396716465226540220432) (lf 141304224751809) (lf 100617059377319))) (node (node (lf 2617319431) (lf 97318390276241) (lf 140202699579599) (lf 3277149)) (node (lf 10537345173) (lf 1126004372998078618) (lf 1117024664621449384) (lf 86871887822876)) (node (lf 10551960982613777367054) (lf 125358017388676) (lf 1024053) (lf 2031736)) (node (lf 10920940892388331929608) (lf 1810581) (lf 3326211) (lf 10920940892388331929608))) (node (node (lf 22541666164741) (lf 4094074901) (lf 15504023779) (lf 3285391)) (node (lf 47832447000599) (lf 69823350956087) (lf 69826572574823) (lf 117658348077086)) (node (lf 88521223381137) (lf 1794253) (lf 1711436585126035516) (lf 136354743648356)) (node (lf 1417261) (lf 2040023) (lf 3490079) (lf 1417261))) (node (node (lf 87420906365063) (lf 105015777091751) (lf 128108608413863) (lf 3219847)) (node (lf 7895918115861830975622) (lf 140200686117023) (lf 140203773255855) (lf 138549740404776)) (node (lf 125906229469349) (lf 6375989319) (lf 140204578824383) (lf 125906229469349)) (node (lf 4228243495) (lf 68725987057741) (lf 3391797) (lf 4228243495)))) (node (node (node (lf 9798992004) (lf 62126769446957) (lf 69825498701911) (lf 3342663)) (node (lf 29138736029715) (lf 136902151184565) (lf 136904835916005) (lf 98966247473176)) (node (lf 981886983952629915) (lf 141300197744801) (lf 9445818463007429755056) (lf 123158187999296)) (node (lf 127005875314855) (lf 1008921229322190992) (lf 141303956250817) (lf 127005875314855))) (node (node (lf 10134560903) (lf 106114751733905) (lf 9371954918371161194702) (lf 3473761)) (node (lf 10537312389) (lf 35738221977645) (lf 13429788191944442740780) (lf 1277980)) (node (lf 105014166282391) (lf 1468220762757849094) (lf 17249018089) (lf 131955757547606)) (node (lf 6789194545579406164104) (lf 1761367) (lf 3514795) (lf 6789194545579406164104))) (node (node (lf 92919001325703) (lf 101167217918116) (lf 128108474179749) (lf 3441009)) (node (lf 47832446984199) (lf 69823216705567) (lf 69826572574767) (lf 136350046027806)) (node (lf 123708011454609) (lf 6241787981) (lf 140754468946140) (lf 136355548954736)) (node (lf 4094009381) (lf 2039961) (lf 3326247) (lf 4094009381))) (node (node (lf 44533509398537) (lf 855785096552530070) (lf 1071984270166999206) (lf 3383707)) (node (lf 1253401) (lf 105015642808479) (lf 62129856946257) (lf 123157382692916)) (node (lf 125906229436549) (lf 14966972615) (lf 1153061708313116862) (lf 125906229436549)) (node (lf 11879702695) (lf 16980353243) (lf 3424567) (lf 11879702695)))) (node (node (node (lf 10000343173) (lf 62126769446929) (lf 69825364451415) (lf 3293515)) (node (lf 10182836931262867980292) (lf 136902151184553) (lf 136904835915945) (lf 117657945423896)) (node (lf 51131384569877) (lf 1153027620231119024) (lf 1859795) (lf 136352327729216)) (node (lf 127005875298439) (lf 1794259) (lf 9482770504547611443392) (lf 127005875298439))) (node (node (lf 13355835527) (lf 12282405043) (lf 1585320401457348688) (lf 3359079)) (node (lf 17044108140563) (lf 68723839311901) (lf 139104396091597) (lf 131951865233436)) (node (lf 8191210140627843072142) (lf 127007486173319) (lf 17114833147) (lf 125359358771296)) (node (lf 8560118009301034123400) (lf 188022327394326) (lf 3277077) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 101167217803412) (lf 1044961022799544484) (lf 3252619)) (node (lf 100615582834823) (lf 106115691405495) (lf 132507192058063) (lf 105564391079976)) (node (lf 1351717) (lf 15906480325) (lf 69826438225983) (lf 139654620758136)) (node (lf 11611185293) (lf 14967087323) (lf 3522857) (lf 11611185293))) (node (node (lf 7674566190327676371080) (lf 106115288719541) (lf 1908841) (lf 3539327)) (node (lf 153933305774088) (lf 7084410014100092207262) (lf 13577312605488510992432) (lf 105565330604086)) (node (lf 56628003282983) (lf 16040714383) (lf 141304359002337) (lf 56628003282983)) (node (lf 12819226791) (lf 16980386013) (lf 3277117) (lf 12819226791)))) (node (node (node (lf 13221601413) (lf 132503030849705) (lf 140202833862871) (lf 3359063)) (node (lf 99516339626131) (lf 4228358203) (lf 136905372803241) (lf 131951596797976)) (node (lf 990878240020267148) (lf 15369609413) (lf 1024121) (lf 1835104)) (node (lf 26940786663433) (lf 1810643) (lf 3227907) (lf 26940786663433))) (node (node (lf 7305658333200028598407) (lf 12282388627) (lf 15101305041) (lf 3178861)) (node (lf 30238650343447) (lf 35738356244511) (lf 130307497500845) (lf 98966650126366)) (node (lf 106113677910173) (lf 126457663250566) (lf 17114816699) (lf 138553498501216)) (node (lf 1433773) (lf 14430036119) (lf 3473689) (lf 1433773))) (node (node (lf 95117487743109) (lf 170428463505430) (lf 61029808136231) (lf 3473785)) (node (lf 100615985488007) (lf 106115691372703) (lf 132507191861423) (lf 125355600674856)) (node (lf 99517413531813) (lf 1695823) (lf 1720444884026638398) (lf 99517413531813)) (node (lf 1433647) (lf 9224371956933029675162) (lf 3260715) (lf 1433647))) (node (node (lf 7674638256168252833928) (lf 106115288719529) (lf 66528037642343) (lf 92368640737296)) (node (lf 6789122479188201341064) (lf 35738356260913) (lf 132507192107185) (lf 125356540198966)) (node (lf 56628540137479) (lf 62128917192781) (lf 141304358969537) (lf 56628540137479)) (node (lf 16040583343) (lf 16980353181) (lf 3375425) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 62126769446959) (lf 69825498701915) (lf 3547567)) (node (lf 7748434236364146507923) (lf 136901614297241) (lf 66527500738601) (lf 139647641436176)) (node (lf 120407194837147) (lf 175926223011888) (lf 8892402629997261095088) (lf 139650191573046)) (node (lf 96218610196615) (lf 132506252353743) (lf 141304224686305) (lf 96218610196615))) (node (node (lf 4764803079) (lf 132503030833321) (lf 122609976598687) (lf 3318163)) (node (lf 99516071190661) (lf 35738222026805) (lf 1941613) (lf 92369446043676)) (node (lf 88521357615255) (lf 1630279) (lf 827445) (lf 2064508)) (node (lf 10920940892388331913224) (lf 1613973) (lf 3350935) (lf 10920940892388331913224))) (node (node (lf 22541666230281) (lf 1387141674136010772) (lf 15436906723) (lf 3309935)) (node (lf 47830836371475) (lf 35738356146207) (lf 62129856897103) (lf 123155906297886)) (node (lf 106113677893785) (lf 1794255) (lf 141304224653533) (lf 138553766936676)) (node (lf 4094042157) (lf 1761433) (lf 3522847) (lf 4094042157))) (node (node (lf 96217938927759) (lf 105015777091735) (lf 127008828350631) (lf 3391869)) (node (lf 7896026205551489900690) (lf 105015911309471) (lf 1080995317645164718) (lf 139649252048936)) (node (lf 125905424130181) (lf 7449731143) (lf 1153061709118554334) (lf 125905424130181)) (node (lf 3154436111) (lf 53332555702301) (lf 3506485) (lf 3154436111)))) (node (node (node (lf 1409359877) (lf 35737416572945) (lf 53332690001951) (lf 3162443)) (node (lf 15944596496389) (lf 101716973658265) (lf 128108608659625) (lf 100065759117336)) (node (lf 981886983818403986) (lf 141300197695665) (lf 2056419) (lf 125357211287616)) (node (lf 127004935774343) (lf 1080987069898670224) (lf 141303956119745) (lf 127004935774343))) (node (node (lf 11208302727) (lf 132504104607913) (lf 8265145767599913156766) (lf 3490145)) (node (lf 12147990677) (lf 35738221977629) (lf 139104396091621) (lf 117658213859356)) (node (lf 105014032031895) (lf 1468229558850871302) (lf 17249018041) (lf 136353804124246)) (node (lf 8560118009301034123428) (lf 52232641372183) (lf 3547567) (lf 8560118009301034123428))) (node (node (lf 84122371432581) (lf 101167217918100) (lf 130307497435301) (lf 3457393)) (node (lf 100615582834835) (lf 69823216672815) (lf 13503521126143398363182) (lf 138549069316126)) (node (lf 8264866511433774596240) (lf 7315529805) (lf 139105000063196) (lf 138554572243056)) (node (lf 7315365933) (lf 136354475983000) (lf 3408169) (lf 7315365933))) (node (node (lf 97316510998665) (lf 828762948696850582) (lf 1044962122311188646) (lf 3408255)) (node (lf 13745439023113) (lf 140200551833775) (lf 62129856716849) (lf 125356405981236)) (node (lf 1026915284316102788) (lf 16040714439) (lf 1148555359906676926) (lf 1026915284316102788)) (node (lf 12819243183) (lf 14832853149) (lf 3473719) (lf 12819243183)))) (node (node (node (lf 11074084997) (lf 91882494582086001678942224) (lf 52232909938719) (lf 3342667)) (node (lf 86321931657363) (lf 7084382990303170461848) (lf 136905372803301) (lf 123155503644696)) (node (lf 10478164998020038557708) (lf 1153027620231119008) (lf 1859763) (lf 138551351017536)) (node (lf 819750800968704134) (lf 1728659) (lf 9482761497348356702400) (lf 819750800968704134))) (node (node (lf 11208417415) (lf 12550840499) (lf 193520556818524) (lf 3424615)) (node (lf 30238247673875) (lf 95509714816837451367415836) (lf 139104396091565) (lf 136349911810076)) (node (lf 8191210140077751713934) (lf 127008023044231) (lf 16980599003) (lf 126458870415456)) (node (lf 8560118009301034107016) (lf 1540282755446259734) (lf 3375385) (lf 8560118009301034107016))) (node (node (lf 684626317392527492) (lf 1499191) (lf 1062975421309026468) (lf 3375481)) (node (lf 100615985488019) (lf 106115691405471) (lf 132507192058031) (lf 1376296)) (node (lf 29140078370853) (lf 13758931085) (lf 210015244632158) (lf 139654889193596)) (node (lf 15906218149) (lf 16846135515) (lf 3162411) (lf 15906218149))) (node (node (lf 7674638247921714299016) (lf 101717107974313) (lf 62129454243941) (lf 83572547584016)) (node (lf 10805780631) (lf 9371810785588751483038) (lf 13577312605488242360368) (lf 1490998)) (node (lf 30239321546759) (lf 8781650092566125265038) (lf 141304359002305) (lf 30239321546759)) (node (lf 11745419407) (lf 15101304989) (lf 3211583) (lf 11745419407)))) (node (node (node (lf 11074183301) (lf 106114751783057) (lf 140202699612375) (lf 3424599)) (node (lf 10537312403) (lf 16845889723) (lf 1117024664621465828) (lf 136349643374616)) (node (lf 990879889489035404) (lf 13758931077) (lf 991333) (lf 1867876)) (node (lf 57727649128487) (lf 14832787605) (lf 3252619) (lf 57727649128487))) (node (node (lf 1122313) (lf 12550824083) (lf 15101304993) (lf 3309933)) (node (lf 47830836387863) (lf 69823350956091) (lf 1080994217999302828) (lf 100066161770526)) (node (lf 88521357598865) (lf 647245) (lf 16846119099) (lf 139653010145376)) (node (lf 1532077) (lf 122609976533143) (lf 3490073) (lf 1532077))) (node (node (lf 95118293082253) (lf 170427993604118) (lf 1612349146718330950) (lf 3506553)) (node (lf 118208171532423) (lf 140200686117047) (lf 140203773452495) (lf 126455112319016)) (node (lf 95119098552453) (lf 5436465223) (lf 1720444884026638398) (lf 95119098552453)) (node (lf 3288719399) (lf 1810525) (lf 3309867) (lf 3288719399))) (node (node (lf 1812111379) (lf 106115288719513) (lf 62129454243881) (lf 1179664)) (node (lf 1269787) (lf 1441187619047702576) (lf 141303419347177) (lf 126456051843126)) (node (lf 10846928735012546469894) (lf 53331750395921) (lf 141304358904001) (lf 10846928735012546469894)) (node (lf 16040452239) (lf 139103053652125) (lf 3408193) (lf 16040452239))))) (node (node (node (node (lf 1204357) (lf 35737416605737) (lf 53332690034719) (lf 3227975)) (node (lf 1220629) (lf 106115288703145) (lf 66528037642281) (lf 86871619387416)) (node (lf 102815008776339) (lf 106115691389089) (lf 9445818464107209818288) (lf 1572928)) (node (lf 127005338443943) (lf 132506252353741) (lf 141304224686273) (lf 127005338443943))) (node (node (lf 4764917767) (lf 106114751766673) (lf 140202699579551) (lf 3375457)) (node (lf 10268876933) (lf 35738222026781) (lf 68727060930637) (lf 100066027552796)) (node (lf 88521357615247) (lf 56630687948871) (lf 2039929) (lf 2080894)) (node (lf 101716705222823) (lf 14832672917) (lf 3449251) (lf 101716705222823))) (node (node (lf 9740061023700435124228) (lf 99517816152213) (lf 1876069) (lf 3342703)) (node (lf 47832446984211) (lf 69823350956079) (lf 62129856897071) (lf 125354929586206)) (node (lf 106113677893777) (lf 14631420108) (lf 1153060609606910172) (lf 139653278580836)) (node (lf 3288702989) (lf 2040033) (lf 3227943) (lf 3288702989))) (node (node (lf 113810124972175) (lf 101717107859607) (lf 131407143297191) (lf 3416479)) (node (lf 7896026205551489900678) (lf 140200551866551) (lf 1144046262788145326) (lf 1474612)) (node (lf 99517413499013) (lf 14027448519) (lf 1153061709118554302) (lf 99517413499013)) (node (lf 7449468967) (lf 68725987057693) (lf 3522869) (lf 7449468967)))) (node (node (node (lf 2483101701) (lf 62126769446953) (lf 69825498701903) (lf 3244363)) (node (lf 29139004497941) (lf 136901614280873) (lf 136905372803303) (lf 105563317338136)) (node (lf 1286173) (lf 141300197695649) (lf 2056403) (lf 126456722931776)) (node (lf 127005875364007) (lf 1080987069898653840) (lf 9482770506747171700960) (lf 127005875364007))) (node (node (lf 13355786375) (lf 8855301943827497320616) (lf 1843297) (lf 3514795)) (node (lf 12147925125) (lf 35738221912093) (lf 132507057823949) (lf 123155772080156)) (node (lf 105014031999119) (lf 127008023109831) (lf 16712016057) (lf 138552827412566)) (node (lf 8560081976655523119240) (lf 188022797295686) (lf 3383707) (lf 8560081976655523119240))) (node (node (lf 92918464454789) (lf 828761849185206420) (lf 1062977070778040516) (lf 3482023)) (node (lf 87421443301511) (lf 69823216672799) (lf 13503584176538181550126) (lf 139648580960286)) (node (lf 8265006124671624773784) (lf 7315628109) (lf 140754468831452) (lf 139654083887216)) (node (lf 11879686309) (lf 1794139) (lf 3424553) (lf 11879686309))) (node (node (lf 97317584773257) (lf 855785096552431766) (lf 1071984270166769830) (lf 3441023)) (node (lf 153933305790484) (lf 140200551833759) (lf 62129454063665) (lf 131953475846196)) (node (lf 1026919682631049348) (lf 13893165199) (lf 141304359002361) (lf 1026919682631049348)) (node (lf 11879702671) (lf 139103053766813) (lf 3506487) (lf 11879702671)))) (node (node (node (lf 13221568645) (lf 106114751783081) (lf 69825364418639) (lf 3178833)) (node (lf 99516071190675) (lf 9150449853405433495704) (lf 132506789388457) (lf 125354526933016)) (node (lf 720662262378037388) (lf 1153027620231053472) (lf 1728691) (lf 139650862661696)) (node (lf 1035923583082487942) (lf 14698602707) (lf 3162371) (lf 1035923583082487942))) (node (node (lf 13355901063) (lf 12148170899) (lf 193520556818512) (lf 3457383)) (node (lf 47830433718291) (lf 1564735) (lf 139104127590605) (lf 139648446742556)) (node (lf 88521357631641) (lf 126458200178887) (lf 16980598971) (lf 131956428636256)) (node (lf 385069) (lf 1540282755446259734) (lf 3408153) (lf 385069))) (node (node (lf 756688309476966532) (lf 1396149973036613654) (lf 1062977070777794724) (lf 3424633)) (node (lf 118208171532435) (lf 140200686117051) (lf 140203907735759) (lf 117659019165736)) (node (lf 55528357437477) (lf 15906611405) (lf 210015244632126) (lf 55528357437477)) (node (lf 15906218125) (lf 14967070875) (lf 3195179) (lf 15906218125))) (node (node (lf 7674638256168252850316) (lf 101717107974297) (lf 66527500755045) (lf 85771570872336)) (node (lf 10268893321) (lf 9371806279240076607646) (lf 13577312604388730732592) (lf 117659958689846)) (node (lf 56628540153895) (lf 1712209) (lf 141304358969585) (lf 56628540153895)) (node (lf 16040452263) (lf 16980353229) (lf 3277119) (lf 16040452263)))) (node (node (node (lf 13221798021) (lf 132504104607919) (lf 122610245099679) (lf 3473751)) (node (lf 12147925139) (lf 12550824091) (lf 1080992019110461608) (lf 138548666662936)) (node (lf 1302559) (lf 125907840311429) (lf 991285) (lf 1884262)) (node (lf 57727112241161) (lf 14161584277) (lf 3260675) (lf 57727112241161))) (node (node (lf 22541666164743) (lf 1482805) (lf 15101206689) (lf 3342701)) (node (lf 30238247673863) (lf 35738356211759) (lf 1135037413527748780) (lf 105563719991326)) (node (lf 106113677910169) (lf 181425459019852) (lf 1144052860663316666) (lf 126459138850916)) (node (lf 1532079) (lf 999917328870719638) (lf 3522841) (lf 1532079))) (node (node (lf 112710479126669) (lf 1396149973036613654) (lf 1612349146718330918) (lf 3539321)) (node (lf 118209782210711) (lf 106115691307167) (lf 140203773452463) (lf 131952670539816)) (node (lf 125905692598437) (lf 6376005711) (lf 141304358887615) (lf 125905692598437)) (node (lf 4228259887) (lf 68725987057755) (lf 3326251) (lf 4228259887))) (node (node (lf 10134659219) (lf 136902151184567) (lf 66527500754985) (lf 123154966773776)) (node (lf 32437673631771) (lf 175926223028284) (lf 132507057856721) (lf 131953610063926)) (node (lf 10847144907794660253702) (lf 62128917192721) (lf 141304224751857) (lf 10847144907794660253702)) (node (lf 1450033) (lf 9298167940976811278492) (lf 3440961) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5e2dc86590c51 0x94a3acc23304d5 0xb3c2ac475b82c2 0xb5c17081c08ebb) (w 0xb8620683b485af 0x186a3afc2890499 0x18dc23047618cd6 0x17a22d4c61f0b52)) (q (w 0x1d962da87638cd6 0x1da6077876784b6 0x19923b5c4110eb9 0x1454235476d8cce) (w 0x1dc626185568edf 0x9440b1815b0979 0x1dce28b839f06a6 0xec43bac7610b69))) (q (q (w 0x15623bcc0f10eef 0x169e30e85a70cde 0x151a3bdc0c904b5 0x19ac334477d8a66) (w 0x1e062d383b08eff 0x1df2170c0bd05c1 0x160438547838ade 0x163438a47858b06)) (q (w 0x1b4a2c6c7850e76 0x7023c2c28d0512 0x1c8a16ac2d505be 0x1e1e34882df8796) (w 0x152a2e0c6670b81 0x17f23c4c5330aea 0x14cc2a5478b8cce 0x1e3e33586268f1b)))) (q (q (q (w 0x1e4e21b87918cd2 0x187e31b864f0c3d 0x186a3cac2ef04d5 0x62c236478f8f1e) (w 0x18b6317862c8f2f 0x16ac33847998c02 0x1a24143868e8f37 0x14cc2a447858f0a)) (q (w 0x1e7e16185588f3b 0x1e323d0c66b0bf5 0x1d8c2fd47a38ae6 0x88611081c08f4b) (w 0x15323d3c22d0631 0x1b9a3d4c3dd094a 0x12b42a747ab8152 0x1ebe05486ee8f5b))) (q (q (w 0xcfc2ee86250c25 0x8dc12647b18372 0x2a3dac09f0f67 0x16942ef47b7813e) (w 0x62413745df8372 0x1eee29b81c08f73 0x7023dec2b70605 0x199c2f147bf839e)) (q (w 0xff4259854e8f83 0x1f0e0c5846e87fb 0x9323e2c18304dd 0xb9c0e047c78466) (w 0x19a63d0866885cf 0x15bc29847a18606 0x1f2e14785308f93 0x17fc32bc6590cad))))) (q (q (q (q (w 0x18ce33586328f9b 0xec22eec5dd0371 0x189c335c5af0c36 0x4561f381148f9f) (w 0xbfa3e8c32f0e31 0x148438e47d38f4a 0x16bc2f4825c8fab 0x1f5e292871c8bd3)) (q (w 0x14123ecc0af0f6d 0x1e9412b44bf897e 0x1416161825884af 0x1e960f981eb0621) (w 0x1732332c78b0cc9 0x17fa2e6c5e30cce 0x10aa3c5c5cf0cb2 0x4cc098836b07ae))) (q (q (w 0xf5e29e85188263 0x17bc2d58621075d 0x10ae161840b04b2 0x19bc29ec6590c39) (w 0x187616483028b57 0x16bc3edc61b075d 0x1f7e29985648fbb 0x17ae33786590bd5)) (q (w 0x1f6a3f0c55904b2 0xe9412947db8816 0x19642e747e388a6 0x1f96119824e8b9f) (w 0xf6a3f3c40b075d 0xc0a1f7c10507de 0x12dc22847e98586 0x1fb609c81328fd7)))) (q (q (q (w 0x168a3f7c7910ab1 0x8dc04245a38b4a 0x1fc611c85188b4b 0x17bc3f9c62f0c41) (w 0x1ece04d87b28feb 0x7023fbc2b70ab1 0xb3c3f047f98472 0x1e6417f47fb8822)) (q (w 0x74428047fd886a 0x1e3c21a45018a12 0xee61dc856a8fff 0x972400c53b0381) (w 0x30c1da88038fea 0xc9420586f5100b 0x102c40248078e4e 0x202e21586f49013))) (q (q (w 0x5c4192880d8e0e 0x201640286f2901f 0x3c22dfc5ad0b7d 0xdfc21b48118162) (w 0x16742cd80029027 0x7cc0f583128b37 0x205602280f08b3b 0x191a1ebc39707ad)) (q (w 0x1fe413548178bbe 0x92a40cc18f0ff3 0x16b42e9481b8466 0x17c62d685f08ba7) (w 0x70240ec2370015 0x16b42f3481f830e 0x17662ec81b88bcf 0x1b02307c60f067d)))))) (q (q (q (q (q (w 0x20723fdc6f50ff6 0x2076129824d02c2 0x18ac326c64f0c99 0x208e21c84f71043) (w 0x20962b785770e99 0x20943aa857f0e9d 0x65429b87f0904b 0x14040f581a70382)) (q (w 0x144412841a78a12 0x108408283da8a03 0x199c2db47f18a72 0x16b432845e38bc6) (w 0x9322d6c60309ee 0xa4c2984651803a 0xdfc33e46678b06 0x20a613c881a904f))) (q (q (w 0x1142415c2790eb1 0x1d94078482d8972 0x16642cb8002905f 0x16ec32785d08b2f) (w 0x18843cd85548b33 0x30c40183b28b77 0x188605f80f08ba3 0x17fc2dcc6590b71)) (q (w 0xc0c401c0ef0f37 0x20ce160825e9063 0x1ffe20587ff0fcd 0x1af241ac5330acd) (w 0xf0c19c4837817a 0x20ee01c87d11073 0x20ec407c80f0e4d 0x119c0f9818f106a)))) (q (q (q (w 0xe6e1cd854a9077 0x7a426682bd102d 0x1aaa40bc5550ab2 0xb2415686c10fda) (w 0x19f41078303060a 0x1fb61b7836b0daa 0x10dc1bf86e70672 0x99c13c85fb0c4e)) (q (w 0x14c401c819504c6 0xc9420587dd08c6 0x20d438387270756 0xe441d819504c6) (w 0x20ee23384630a62 0x1c840d3850f0735 0xe41d5833906ce 0x119c231853108ca))) (q (q (w 0x174438241a79076 0x102c40588048737 0xce41b587df0736 0x69c0c583ab064a) (w 0x1a44233803902e2 0xe6e1e18718834f 0x201c38c41a7834e 0x6540f988350786)) (q (w 0x14c40d3866704fe 0x119c231803902e2 0x102c38c41a78d22 0x16bc3ed44658786) (w 0xadc1bf87ec8ba3 0x17ec3138303086e 0x83c37383250ba2 0xc122e8c18b0daa))))) (q (q (q (q (w 0x16d42fd80ef0486 0x2c41da861b0b5e 0x1b9c36a820f0ba2 0xe419c818b064a) (w 0x16be2c187068487 0x1c642d782430e41 0x69c232857f0786 0x13b421b42438d22)) (q (w 0x1bd4215871888cb 0x2024384442b864a 0x90c1e1842b0de6 0x160c3488171064a) (w 0x69c2b78727034e 0x10ae147881c8487 0x6522e8c56f0e4d 0x63c406461b8f8e))) (q (q (w 0xcbc38c852d0c36 0x160c0b883251072 0x90c2e880390fb2 0x1b520d3c199034e) (w 0x90c3ec81a70856 0x1f6421541a78072 0x189c21a42438072 0x174619084528857)) (q (w 0x1c92333c7fb0e4d 0x203c3e847db8faa 0xdac233852d0ad6 0x12fa3e8c0390672) (w 0x15b4005859102d6 0x9341298511046e 0x119c23187d10a62 0x6ec21781a70fb2)))) (q (q (q (w 0xd040c781eb03e6 0xf0c19c836b06ce 0x4ec33344bf8072 0x2c00f83a907fe) (w 0x94c2bd8517046e 0xa2c188859d049a 0xce41a08345097e 0x7cc0f5818f0786)) (q (w 0x69c01c87d902e2 0x1e6c07844bf885e 0x1f1a3cdc3050ccf 0x90c25f819504f2) (w 0x3ca121c0390fb2 0x40408c44bf8122 0xed43c784368fa3 0x1fee05e86c08fdb))) (q (q (w 0x69c402c5230e49 0x201e2928744834f 0xf2c12181a70dcd 0x1360268072834f) (w 0x462121c57f0a11 0xa7c28c4105820a 0x2c41d9429f8542 0x202610683048543)) (q (w 0x20e2405c0450cfd 0x7cc2b5880d86d6 0x1baa407c039032a 0x1cea40ec3c70a46) (w 0x14cc40e883b878e 0x95e12b8302903b 0xe440e880d0ac9 0x119c0d3880f0f96))))))) (q (q (q (q (q (q (w 0xdac19c480d88c6 0x203413183b90ad6 0x118c29884670072 0xee61e3873c84c7) (w 0x14c2131c1a704c6 0x1294279480d84f2 0xee60d383b8901f 0x98c1dc85790e35)) (q (w 0x200c1824263834e 0x15e615983048773 0x200e20c82c90ab1 0x152428881cf0495) (w 0x19403c481d83a2 0x20fe2618554907b 0xbd2420c6590cdd 0x38a17ac1bb037a))) (q (q (w 0x472421c007000a 0x137c0e0484580ba 0x8cc3288828908f 0x2126022867c8ca3) (w 0x6f411a816d0495 0xdc01c826c837b 0x21361b684e69097 0x192a427c44308d5)) (q (w 0x117c31a84f30cb2 0x1d7620c875c8c97 0x18d432c866f0ab9 0x210431a455d88be) (w 0x18de32786368c6b 0x932327c32508e1 0xdc23846598152 0xc6411382d49083)))) (q (q (q (w 0x8a40e04851862a 0xc5418c82d305b2 0x1186192846090a7 0xa8a42ac2d30381) (w 0xfcc2a748578206 0x4c00a825290b3 0x217623f871e90b7 0x1efa42fc4ad0a91)) (q (w 0xbc23647bf83da 0x94c11a87be90c3 0x92a3dfc319049a 0x145412748638a2a) (w 0x219e0f8856690cb 0xa434c35900c1 0x12143a045a38b46 0x64c136486b890e))) (q (q (w 0xb9e17682e690db 0x9a2176c16b049d 0x7cc136486f83ee 0x156a3acc2330eb2) (w 0x1d640e046698cd2 0x130c27948718a6e 0x180e302860290e7 0xec2180c6730602)) (q (w 0x21d620c88030b56 0x1a6a43bc1d50a9d 0x19f233ac6750422 0x39243cc7210422) (w 0x9a2072c0e70012 0x110c23440e7806a 0x171630285c490f7 0x2002302c7cd0605))))) (q (q (q (q (w 0x21f62b5856909b2 0x21fe39282b30d55 0x1e52440c4870e41 0xc623cac23301a2) (w 0x143422a48838452 0x7041748568910b 0x1efc18a48879002 0x640e9816c8f7f)) (q (w 0x1e5613b87949113 0x20ca328c2790ca1 0x504428488b8192 0x16862d0800290a3) (w 0x6e2001c59f0005 0x175c0dc459f8baa 0x6e62ed81b88bab 0xcfa2ebc60d067d))) (q (q (w 0x184c19f45db8c22 0xcfe30a833e8c1b 0x170a2dec62f0b79 0x19842cf45c38c5e) (w 0x175e33085d68b3f 0x171a2eac6630ba9 0x194c30345c78ca6 0xe32180028c0f)) (q (w 0x176a0dcc6430371 0x189430445db8c86 0x168631285a08c13 0x172a306c6250c19) (w 0x206413745cb8bf2 0x1846242871c8bf3 0x96a309c2c10ef5 0x1d7430ac6730be2)))) (q (q (q (w 0x8c2312c0c9059e 0x1444126423183da 0x190e173826a8c5f 0xbca329c7cd05fd) (w 0x14cc3ef856903f6 0x19860b0824e85e7 0x1d12331c4810e39 0x1bd23aec51b0a3a)) (q (w 0x1bb23bdc6c10582 0x223628e88198a3e 0x2152447c3fb0a9d 0xc6418a821d044e) (w 0x224e00e824a9123 0x7040dec1bd046a 0xc6418a881d03da 0x222408e481d8f7e))) (q (q (w 0x225e0ea84bc912b 0x7443dd489986ae 0x15a23ddc54f0a96 0x1304279489b8a66) (w 0x7540b6489d894a 0x1444125824d003a 0x93200ec54f0a96 0x7020dec235037a)) (q (w 0x166a44fc227043a 0x5dc22f48a1816a 0x1562452c4c31147 0xdec19f48a7880a) (w 0x23407948a986f2 0x10e43d484f69157 0x22b611a88568f53 0xfba457c20f0609)))))) (q (q (q (q (q (w 0xe5e29a841f072e 0x2161cc80d70109 0x26e04d8101046e 0xe6636381410d01) (w 0xfbe306863d0955 0x96a31ec7910869 0x101421a48b1816a 0x22d60c081a09167)) (q (w 0x1af638282e30d79 0x1af416d82dd0d9d 0x22de139881a8d7b 0x22e62a483570979) (w 0x17ca45dc5370a95 0x226a15ac2b50372 0xc2d945f385c6 0x16ce1f088b28007))) (q (q (w 0x1d1a1aac35500c1 0x147438648b38a3a 0xd4c00f8322917b 0x23061ab854a917f) (w 0x1172461c0890b41 0x15d444d48c58986 0x23261398310918f 0x2322465c27304d5)) (q (w 0xb2c2ac48c985b6 0x228605f88a08597 0x22ca466c51d0e39 0x2ec12d48cf8f12) (w 0x234e3bf855891a3 0x156a46ac5210e85 0x1e7246bc1df03c2 0x8cc14b48d98aea)))) (q (q (q (w 0x185a46dc25304a2 0x9321c1c3830bae 0x1f7a2ebc23304e6 0xbbc44d46178ae2) (w 0x237e2b8889a91bb 0x238607080d90015 0x117a001c0030125 0x197a049c1e103ba)) (q (w 0x2241f441e18b7e 0x183c2ed859b0c46 0x944288854a91c7 0x239e15e855891cb) (w 0x23a62b885750e21 0x23a438b85870e9d 0x1c542be875491d3 0x14a23aac8e90e9a))) (q (q (w 0xe441d441e183c2 0x10dc1b0855491d3 0x8cc46548eb881e 0x7e00f800a9197) (w 0x3ba310c03f0c41 0x16640d248ed83c2 0x64c13848ef81e6 0xe4405683a891e3)) (q (w 0x225644a88da91e7 0x1f3618287cd0a51 0x1e7247ac0df04e1 0x146c38a48f7896a) (w 0x23ee2b8878c91f3 0x177247ec17104e1 0x11aa47fc201040e 0x23da480c4d5031e))))) (q (q (q (q (w 0x234c2fd49038ae2 0x17de2fb82d091a7 0x1e2e181878b0345 0x15c447b82e70ad1) (w 0xe441df49058a66 0x242646982fe920f 0x1c8a485c8e70f61 0x19a4181490d919a)) (q (w 0x243e3b1825a8cd3 0x24462be82d710f9 0xd1a489c0ad0bad 0x20bc12f491587ee) (w 0x245e2608554905f 0x11b423481f70381 0x152c25a850d0a6e 0x17ac3b541f78a9e))) (q (q (w 0x246629b85488bd7 0x221a31ec63d0ab1 0x23dc44d87df03f6 0x24361e1890c9237) (w 0x9e440d865102d9 0x70425a8548923b 0x2486161825a923f 0x13442b2850d08d5)) (q (w 0x11a2491c48f0aee 0x13440d385650a1a 0x248e2bb848f1246 0x97a31cc5f10c71) (w 0x101430747658eca 0x109c3604405881e 0x148439249258e4e 0x1e663cc8434924f)))) (q (q (q (w 0x3c2494c56f0f39 0x9b22ccc1a30b32 0x17fc0b885b91022 0x10d23c5c3030f16) (w 0xdf421c481187ba 0x24ae1f3843486fb 0x8a6114821f0381 0x10da47bc8f705ad)) (q (w 0x214433e492d8eae 0x243c2fd48518d82 0x1c562908714925f 0xc0a487c2c3121d) (w 0x24c6161890f0bf6 0x95a469c8d30605 0x224c126493382ee 0x13960fd84e49127))) (q (q (w 0x24a249ac89b0fbe 0x14843a349379182 0x10d43c885549273 0x17e02f811c8f23) (w 0x1df625983f70ef9 0x24ee26c82f10acd 0x1c6249ec0ad0499 0x754414490d921a)) (q (w 0x15bc299891d0a92 0x24fe1d38250923b 0x94a4a0c36909cd 0x24c18149438746) (w 0x2ec160825a8127 0x251e1a98322928b 0xc12195c0290655 0x2ec41949498412)))))))) (q (q (q (q (q (q (q (w 0x11a4131846a9067 0xef419c42638aa2 0x19721dec03706d6 0x11341d4494b8c5a) (w 0x1e40088060929b 0x2c4137407980ee 0x12b42a3494f82e2 0xb6016886092a3)) (q (w 0x1b7a430c7cf0869 0x23624a9c6db0902 0x13ee41a831309f6 0x214a4aac5751069) (w 0x130c2ad49578b0e 0x220c16b831492b3 0x257625c854c92b7 0x257e258816908a1))) (q (q (w 0x11aa4b0c48f0a61 0x14c20d3c469034e 0x25962bb8963892a 0x259e2458443089d) (w 0x20aa437c1fb10dd 0x258a073c23301ce 0x23dc27d49698afe 0x25ae1fd878889f7)) (q (w 0x25b62458443034d 0x11724b7c48b0a61 0x1d230fc3b50c3e 0x216e0fc816d10b6) (w 0x25c60a0889f0621 0x21822d5c5ab107d 0xeca4b9c3df0806 0xa1c3d349758186)))) (q (q (q (w 0x25de22185188f4f 0x19cc2e282cf0241 0x7a3b5c76b0822 0x7e129824d046e) (w 0xea24bcc08f01dd 0xb0c2d3401f803e 0x13642b545a78816 0x25ee206886089b3)) (q (w 0x94a4bec5330ad9 0x15924bfc28d02c6 0xa1c129498189a2 0x10a42b5498382c6) (w 0xfec2a6498589ae 0x19543b08974930f 0x262e25c879c9313 0x3ba4c6c5331275))) (q (q (w 0x9323bac3b30eea 0x15bc44d498f8516 0x24be49782fe9323 0x23421dbc0c3076d) (w 0xd4c25e48d1859e 0x4842e185ee9327 0x265605d89450582 0x11424cbc0dd077d)) (q (w 0x13942b44999895a 0xa440d944e58aca 0xcc41df42918096 0x266e16a83108663) (w 0x24624cec22d0a15 0x110c2294919895a 0x26862c4854a933f 0x13d24d1c0c31241))))) (q (q (q (q (w 0x2c412d49a5841e 0x26a63c9855a934f 0x26324d5c28b0a61 0x15c448d498d8ae2) (w 0x26b626d85029237 0x10d24d7c2ad0f99 0x62c0d849b1881a 0x26d63de82709367)) (q (w 0x151a4dbc5850f59 0x151e29984ad0ae2 0x9b24dcc57f0a61 0xadc47849bb8316) (w 0x26f624789b891e3 0x25e0b18097049d 0x206a0c0c5c70301 0x9324dfc27502c6))) (q (q (w 0x58c3f249c184ea 0xba445649c384ea 0x58c11a824a915b 0x88610b8220938b) (w 0x271e0c3821b0365 0x1e5a4e4c57f0f59 0x161c2a749cb8886 0xe5404f85a4939b)) (q (w 0x27461738834939f 0x1d8c4e9c0c304b5 0x275e25d845493ab 0xcb24e5c48d1395) (w 0x102c1d849d986ba 0x27760c5826893b7 0x19824efc4110869 0x2f443a4661815e)))) (q (q (q (w 0x9d4119866090eb 0x213e0c7884e8cc3 0x1962320c6070c81 0x3ba32cc2770466) (w 0x11407949e1810e 0x279605487be93c7 0x17b62f6863708bd 0x20b231bc4990a61)) (q (w 0xf742a549e782d2 0x27ae268883493d3 0x27b6109837f0f51 0x27be26084010ad5) (w 0x26aa4f8c5770a61 0x4fc4cd49f38af6 0x27d614389c49337 0x27de235836d0671))) (q (q (w 0x98a150c3250541 0x8e413449f989a2 0xd640eb84bc93f7 0x27fe1d0896693fb) (w 0x30c500c5a713b5 0x14c10c883c9407 0x281616482fe907b 0x215a503c34b07d1)) (q (w 0x2c41d84a098472 0x28362bb89609417 0x142a4fcc48f13f1 0x20fa1c3c4b3070e) (w 0x9e407346358c6a 0x283e2ba898a81cf 0xff24f5c57113d5 0x12444e343fd8b0e)))))) (q (q (q (q (q (w 0x25e1468096938f 0x2312452c47d1149 0x14cc49b48c588ea 0x214e1398852926f) (w 0x23da4adc57d12b5 0x15f427d48f78afa 0xe3c1a0838c89f7 0x25e11b8096871b)) (q (w 0x24da1c7c4791145 0x121439f48a38ade 0x56c45b448588fe 0x230e04688c2926f) (w 0x153c472850f1299 0x2b41fd894d8a96 0x22fe45f83a89423 0x152c472854f0a1e))) (q (q (w 0x1b52472c3fb015a 0x21243484a1390ba 0x27f64fe811c9093 0xa0c2984a158a9e) (w 0x286624d89b8942f 0x93250dc3530a9d 0x285a50ec01d0746 0x14cc28c4a1f8936)) (q (w 0x288e25a854e9443 0x6c2512c0b70761 0x972513c04b0312 0x4dc0864a298c72) (w 0x972086c133026a 0x1d743a84135818e 0xa24054875a9457 0xffe1ff83a88eb7)))) (q (q (q (w 0x1cc2516c3230751 0x1b3a398c411081a 0x1b3e39886c30816 0x28b2331c6630e41) (w 0x1cc6216834307a6 0x11ba1ffc32307fd 0xa440054a2f89be 0xa24054824d046e)) (q (w 0x6140054291842e 0x2a4144824d046e 0x28ce26f856c9463 0x218251ac4010d9e) (w 0x1bec39486c70192 0x3241d84a378a3a 0x1b2c380872d1473 0x10d43138761146e))) (q (q (w 0x1b3c16b8a349477 0x7ec4204a359476 0x3a607d831101d2 0x15343988a330b1d) (w 0xea419183530682 0x3a41858a3507ba 0xa440d4849d1336 0xf143ad82171462)) (q (w 0x14442eb89830796 0x93411b85170a2a 0xa24054825302b6 0x56c12682350382) (w 0x3a6054828904a6 0x1d420d4c2210631 0x152c3ae86b507ce 0xb5c3678a3b07ba))))) (q (q (q (q (w 0x51409f82210626 0x8d428889830352 0xa24129815b049a 0xf141e580a90bae) (w 0x146c51540e981d2 0xf2c054898305be 0xffa0d4c0e90b0e 0xec19b8341068a)) (q (w 0x1b3c51b42918016 0xffe3c783b4866f 0x152c1ee833705bd 0xb5c0fc89c70522) (w 0x16740a280f501f2 0x266c0d487a70626 0x56c074822d0382 0x144428b8237046a))) (q (q (w 0x260c12685d704a6 0xf143ad82890152 0x3e628e873281d3 0x3240a2c4190761) (w 0x260c07c87388353 0x3a61e580e90152 0x1c82148c84708e1 0x15bc3ef433786fe)) (q (w 0x163e3c9883e893b 0x155235ac2331381 0x2f40a244138826 0x2f420a83b0828b) (w 0x182e305832c882b 0x10d2398c5130751 0x1a4a39cc4370696 0x5ba3a8c3c30796)))) (q (q (q (w 0x176c311475b85ea 0x1ec2311ca070bb7 0x9b2104c3830412 0x1234235478f8ede) (w 0x15723c9c4430316 0x16c223ac4c308ea 0xcfa023c0470b2e 0xae447f455d8b46)) (q (w 0x1a522cbc2ff060a 0xdc41a345b187e6 0x24444aa87a787a6 0x23dc46c878906ae) (w 0x1e9c44d48419206 0x1e241ab857512aa 0xfac1a347a791b2 0xf742068a36908f))) (q (q (w 0x1e241d582d7141e 0x1e9c171868705ba 0xd1a2d8c7890b62 0x23de3ef83d30846) (w 0x1a744aac28b1285 0x15d447b86930b62 0xb5c0ea878906ae 0x1e222d8c8d90f4e)) (q (w 0x250c3c448f792aa 0x1e9c16b88d903aa 0x5dc33a864a9287 0xda41b9869900ee) (w 0xc1c1f5834709ba 0x1a7424089430f0a 0x1a5c2d884c111ee 0x283c0e881d503ae))))))) (q (q (q (q (q (q (w 0x1e9c16e82d70d1a 0xd5c25288410d36 0xb7617c878911b2 0x6b2183c3511435) (w 0x47200ac1b3002a 0x9dc3ac435183ae 0x63419a846c8903 0x1024201860e831b)) (q (w 0x29413b82ec8b63 0x192e173856c814b 0x193a33ac0af0751 0xbc19c464f82e2) (w 0x1a36244846a805f 0x1e1630786070659 0x1ec23d3c335132d 0x30c2f448418952))) (q (q (w 0x182e2d1860a91ef 0xec24a1c32108a9 0x30c4984955818e 0x102c2d383b49263) (w 0x265e30285289307 0x197c2f881770a09 0xe419d45058a52 0x270626387b09337)) (q (w 0x156a120c2410609 0x102c06182c30c2a 0x260c22d87e08c2b 0x30c16186150816) (w 0x1e663cc8304938f 0xcea180c3010ee1 0x102c1db40338066 0x1dc62d088fe876f)))) (q (q (q (w 0x55e0ab82070349 0xeba503c2bd0aad 0x10c2d04a1b86ba 0x1552518c0f31457) (w 0xf7c45444eb89d6 0x168a519c435086e 0x12aa51ac0b70182 0x22a421b4a37869a)) (q (w 0x13d40e484f09477 0x30c011825c8393 0x28fe15b82fe947b 0x290616382bd0bb9) (w 0x1954521c77f107d 0xd843d84a458a52 0xdf61f1837c948f 0x29260f181e908bd))) (q (q (w 0x68a329c6530a51 0xa619680250052 0xeca47ec8fd0341 0x292e51a85a30652) (w 0x29361d783650aa9 0x6924ecc9d9075d 0x83c0d14a4f808a 0x155c22d825e8347)) (q (w 0x1bd43ca86c094a3 0x294e13b87c68f2b 0xb7435040a18142 0x11b216ec68b0d3e) (w 0x1fdc18a4a558326 0x1fde3fb826a94af 0x5560aa82ab0489 0x21ea52cc4b908a9))))) (q (q (q (q (w 0x176252dc48909a2 0xbf215dc2bb058a 0x1e2439d41118222 0x14cc42f42fd8e7a) (w 0x16142c3870a94bb 0x110c268868c94bf 0x1c2c45b86ea8d1b 0x14342274a618df2)) (q (w 0x2996244844e94c7 0xbfa063c0c704b5 0x110c5324a678226 0x72e0e588b494cb) (w 0x1be245ac0db04dd 0x83c27b4a6994a6 0x29b615f85dc94d7 0x12f217ec2fd0e15))) (q (q (w 0x23ec2a6835906a2 0x221a537c533023a 0xbc426c4a719276 0x29ce17881c089b3) (w 0x221a179c23505e5 0x56c1ab84bd131a 0x94c3ce854b05e6 0x1ad4299897f049a)) (q (w 0x25fe246899e85e7 0x263615282ab0bb9 0x36c4cfc0d50015 0x29de2b88a5c94eb) (w 0x4de09b813d0ced 0x4dc35181430cf1 0x19de0b1897e826f 0x70233cc0d30f71)))) (q (q (q (w 0x702351c21b044a 0x47408c805d0206 0xbac17281c08f73 0xb7616e868e85cb) (w 0x226c41a83710859 0x20d611d89ba885b 0x1e5a4bfc2331375 0x5fa53cc9bb0a2a)) (q (w 0x5fe09a80c703c6 0x22d253dc5d70df1 0xb6442a48b58312 0x1f1617587c490ab) (w 0x29f64e5884d0f25 0x298a53cc49114f1 0x298e4a88497095a 0x11b2025c04b0015))) (q (q (w 0x13d24fbc49313ee 0x15bc3c648219042 0xbe01781b294ff 0x21341b681c1044a) (w 0x124c3b7879703f6 0x9b411c851504de 0x2a060e187b0844b 0x20b2541c4930a61)) (q (w 0x13542354a8582be 0x70440088ac950f 0x16a62d489749003 0xd1a456c0c301dd) (w 0x16144a84a898842 0x12b424b84509517 0x218c41681c0951b 0x6c40da81eb138a)))))) (q (q (q (q (q (w 0x124c26f8262836b 0x27162cd85b0905b 0x2a3e45184bd1251 0x1f2a0dac1630369) (w 0x56c0e047cb8ade 0x2a461268253046a 0x10241bc83270fd9 0x2a4e2c185308fdb)) (q (w 0xc0a420c4a71081 0x138c2b64a95840a 0x6d4028804a952f 0x2a3254cc097092e) (w 0x10a45444a8d8886 0xbce14682f29513 0x1dbc1b686a3005d 0x62c4dd8a790472))) (q (q (w 0x105c193861e94f3 0x187e0c589f6882f 0x26ec137855f0edd 0x212c0054a9b8316) (w 0x2a7e2498a9a953b 0x27ea550c37f0871 0xaea184c2210612 0xbac1384aa38b36)) (q (w 0x2a96066826c85d7 0x1572553c5c70b61 0x29b22aec329064e 0x2a1c0e04a6d8572) (w 0xb9413885150472 0x102c46e87529553 0x2aae20686cb0802 0x204a556c8550625)))) (q (q (q (w 0x2abe1bf82131042 0x69a558c0bd01dd 0x7b43dd4917922e 0x2ad650782d69567) (w 0x14cc2b383711135 0x14dc45c87ba956f 0xc5c44f821d044e 0x22460a088909173)) (q (w 0x226c178898b110d 0x262e1bc88e2910f 0xb5242bc8570381 0x2ae62a48313096a) (w 0x1e241ab83d3068d 0x2aee44d8ab70f3a 0x4c2507ca0f05ae 0x21ac4a9413183fa))) (q (q (w 0x21ae44086d483fb 0x10b24a9c2210365 0x2ad43c4889b07a6 0x226e26f846a87a7) (w 0x6b2546c1631519 0x58c5428221103e 0x9a2110c44313ea 0x63c42b49f590aa)) (q (w 0x4c4236485784e2 0x8e4130876f0382 0x98625e854c8263 0x21522f6c5ed04b9) (w 0x178c1224937926e 0x246648c82288bc7 0x226e0e0881f1135 0x14dc0d384d50381))))) (q (q (q (q (w 0x215a0d3c4b50a1a 0x12d40e0485785ca 0x14dc480854f157b 0x70255fc54b0a1a) (w 0x28240e04ac185d2 0x2b0e54488dc9413 0x13e625a84f913a1 0x7024e8c2e914e5)) (q (w 0x29ce28685371202 0x8ba48bc50d122d 0x7be03d807303de 0x4c22fcc2e50bf1) (w 0x4c62fc82e50a2a 0x153425c82e51411 0x28ee2ef8a3a9413 0xbaa562c03f01e1))) (q (q (w 0x50c07d42eb831e 0x2b26102898c958f 0xaea565c9d50b69 0x60616082c50302) (w 0xd5215dc4c51381 0x8cc05243558036 0x13161408678814b 0x289a33cc27512fd)) (q (w 0x16141c3497f8502 0x27061458a92870f 0x2a7a513c47b10e5 0xa3454c4a938506) (w 0x69e24781a69533 0xc2227cc4fd09f1 0x12341104309861a 0xc3628887f68443)))) (q (q (q (w 0x29e2000c00102fd 0xd7c50d417f8922 0x13f624881f686bf 0x113400f8005128d) (w 0x14442a685170752 0x2b412983fb049a 0x239650888e48fef 0x88204ac0950fa1)) (q (w 0x2f44bd4221850e 0xba6174891e928f 0x2af24bdc1f10381 0x28462a5854f0a6e) (w 0x143429b8a850381 0x14342a64a1b9412 0x1324261860a94f3 0x2af60e684f2953f))) (q (q (w 0x182a320c6410999 0x23043ce417582ea 0x23062998ac30c17 0x255a561c5e90b69) (w 0x228c544427d84fa 0x14cc3608a7112af 0x2a5a538c9030ade 0x98a54bc42905e2)) (q (w 0x98e221848b09ba 0x482265c4cb0cd1 0x1d8c2e185fb0222 0x7b42b541118bde) (w 0x2b364ea85fa83db 0x28f40784acf8606 0x17fc3b185b915a3 0x8142ef4ad38bf6))))))))) (q (q (q (q (q (q (q (q (w 0x11dc36e4ad58416 0x1cd2242c4850db6 0x1cda36ec6d908fe 0x9aa56bc6d9090e) (w 0x11dc3a4426b8a2a 0xadc2ad4ad98e8e 0x11bc28a84c104e2 0xec419280b108da)) (q (w 0x102c3b0877f0fce 0x1a5c23b869895b7 0x22ee45d81c095bb 0x11de38e84770e3d) (w 0x226a56fc50d0a95 0x7ec53e42398472 0x1c8423d871e94fb 0x2ac405e877688f7))) (q (q (w 0x1f5e3eb86e695c3 0x1c8c571c3c70e35 0x1dde3bb80ee95cb 0x132e52084cb0bb9) (w 0x132a573c0b70eed 0x2762152c2a50556 0x2b2415249d98c12 0x2ba606083b0854b)) (q (w 0x19a42fd8a9f0fb9 0x1aaa3eec40b0606 0xab454fc54b07f6 0x19cc2f3815495d7) (w 0x19a42d085551482 0xfc107840b15ce 0x104c51d45e78086 0x1f043bf863102aa)))) (q (q (q (w 0xb1c2db85b50b7e 0x179c33480f3057a 0x27fc4e445e78816 0x83c2f349c9895a) (w 0x2a240a987ea8bcf 0x1b043e088dd048a 0xee418280bd0bfa 0x1c9c299856f15d6)) (q (w 0x1c8410786f50bce 0x110c4b684c11392 0x1c8c3eb8ae50916 0x1fae1f589148bcf) (w 0x1a4437385e70da9 0x208641084368bcf 0xf1c37c827f0e15 0x16362a0858d0a62))) (q (q (w 0x1bd23abc75701dd 0x1c1c2c1853104fe 0x179e2f387d70916 0x1eea48ac3ab0799) (w 0x1c8a3ddc317043a 0x102c18645e78bce 0x7860f080f2861b 0x179c4ffc51f0dcd)) (q (w 0x28ee2068ae08bcf 0x702575c51f0ddd 0x147c3454aed831e 0x16142b8873c95df) (w 0xbfc564830295e3 0x2ac08e4ac99482 0x19c099405980b2 0x12dc18d845495e7))))) (q (q (q (q (w 0x2bde28f86ea95eb 0x2be62c483f30f75 0xc6618a8ab30631 0x892559c493142d) (w 0x8960c582831526 0x1e5a549cab31555 0x187e249861f006e 0x6b400a81d502dd)) (q (w 0x180418187069557 0x2aac0ff80ef0b7a 0x110c2a68269056e 0x2c430f850d0a2a) (w 0xeac2498283044a 0x6e42fb4aab8316 0xebc2dd87528373 0x1b2c19284c11182))) (q (q (w 0x1d0c57089cb0f26 0x21822ddca931566 0x259c3a385f78816 0xe8405883dd0a8a) (w 0xeac2b782251556 0x9c411c85928a8b 0x2f436582e51552 0xc943ba818b0162)) (q (w 0x110c24689cb150a 0x14942dd85450e86 0x8e63738ae50bce 0x1bd20d3c1a70a95) (w 0x160455942398472 0xf1c38045458e46 0x8e62f382390a8a 0x151639185831565)))) (q (q (q (w 0x160614985831505 0x179c11c85450e02 0x15161058a408473 0x16ee22181650ba1) (w 0x26ca11cc9ff0471 0x2c13282e502ba 0x1e4a132c0db01aa 0xabc2ee45e794fa)) (q (w 0x151418245dd854e 0x1d844ed454585fe 0x15140db898c8e03 0x1dd62d081b79592) (w 0x6de20589d9036d 0x8e43c3823915dd 0x1f4604e87d08473 0x29f620580c30cd5))) (q (q (w 0x2a4e2f886730ab1 0x16d2541c2931505 0x2642554c8ad14fa 0x255e39386c112ae) (w 0x255a555c7c90e4d 0x274c4908613056e 0x30c07785b50ec6 0x1c1c4ff82390e46)) (q (w 0x255e4ff87229243 0x2a4c4e94ab3878e 0x2b2638085b49527 0xadc2c18abb0e4d) (w 0x3bc2da876313a6 0x8e4061871b1552 0x8e6559892112ae 0x17642d085c70001)))))) (q (q (q (q (q (w 0x1a2c28f869c8b8f 0x8e611c86908d17 0xd1a490c3fb0a95 0xc6c236846b06da) (w 0x14dc29a83a9103e 0x2aa624684430a1e 0x692559c535068d 0xc6c1a342418482)) (q (w 0x2bbe28f872295c3 0x22c048803f0ee9 0x2bf60c58ada95f7 0x1dd257fc5250d61) (w 0x1dd604580910182 0x276a562c0c11589 0x243c32a4b018186 0x1a9c57e86ae9607))) (q (q (w 0x9a400b826495fb 0x36c4fb85150e62 0xa0c0c586c514ea 0x1be44018a17044a) (w 0x124c1e383ab0b1a 0x27de3b089db0efe 0x8962498225142d 0xeac4fb80b10dea)) (q (w 0x210c3ad49f7810e 0xf413482651366 0x187c07885150886 0xeac141818b044a) (w 0x255c2c084930aa2 0x16d437a82250162 0x255c11c83ab13ee 0x10ae205842a8eb7)))) (q (q (q (w 0xf741fd86af15fa 0xc8c002883893ef 0x12b4121873106ce 0x86e10d8a870966) (w 0x23c1e389f70eb5 0x90e4ab84930472 0x1c72259cae312ad 0x1cc639084838906)) (q (w 0x17fc0abc5cf02ad 0x1c743ba85a11482 0x244239848b0fba 0x83c07680c10116) (w 0x1cc40ab871c8b9f 0xfec5048a410bfe 0x1f7436087750b42 0x2b6c48b818f0d56))) (q (q (w 0x244047820f0b9e 0x2f4205877f0116 0x1c1c39080ed0182 0x1b520abc7010daa) (w 0x17ec078872115f6 0x173e0ab87070b6a 0xbac2fc852f0261 0x1a0c09c87b90376)) (q (w 0x1c1a098c6b30d92 0xf7419b81310eea 0x2c405e8435086e 0x55c2fd86270b9e) (w 0x23c2a880870756 0x8e437a840b085e 0x4c6259824312ae 0x23c3bf8917153d))))) (q (q (q (q (w 0xf7455f41578816 0xa540ab8627086a 0x4c44de857f091e 0x8e44ab84b30816) (w 0x1c0457141318486 0x9fc09d8a5682af 0x160c37a86ab0d82 0x102c3bf8157017a)) (q (w 0x19f20abc08f15c6 0xfec18c81471026 0x1bd439086ab04fe 0x2b8c20581570c4e) (w 0x27320abc583011e 0x1a9c0d3c3fb034e 0x26f4247827f0b1a 0x4c417c858302ae))) (q (q (w 0x4c611c808f12ae 0x30c50085810e0d 0x17a40ba83b682af 0x25b20bac0c30ec2) (w 0xd4416a82f703f6 0x19f40a387bb142a 0xd6c0ba85b5102a 0x14d41d48307068e)) (q (w 0x223c2a5850f0a6e 0x160c36a86ab07f6 0x12cc50081570e0e 0x255c2a8808708b2) (w 0x8e40458091011e 0x55e09880c304aa 0x153c27e81870435 0xfec50884d5091e)))) (q (q (q (w 0xd9c55941758afe 0x87c2a581f70a12 0x13540ba829507fa 0x26f435783fb1422) (w 0x6ee1e3848f0afe 0x5d62c081750d51 0x272457f857f034d 0x6ec5008175052a)) (q (w 0x255c0438157137a 0x30c12a8239011e 0xa9c26541318262 0x55e2a2820f055e) (w 0xc1417f82bd11fd 0x4c609886e682eb 0x11a0d3c1e9101d 0x20da0ddc6d1147a))) (q (q (w 0x944c541f78186 0x26c407884370e72 0x2f420682e1082a 0x14cc2b88920817b) (w 0x180c2e982408437 0x4c609887268483 0x4c4299856f153d 0x4c65778239011e)) (q (w 0x4e43dc42398dce 0xa5611c868a8487 0xa54170c5270f0d 0x83c4d742398472) (w 0x83c109867a852b 0xa0406688348427 0x1c9c40186c085ef 0x8c617a8230860f))))))) (q (q (q (q (q (q (w 0x1e02031c06300e5 0x9121a8c2cf0192 0x9421adc1a50b9a 0x2b0c07743b782da) (w 0x12ce047877687fb 0x42415144cb8186 0xfac16b842c8213 0x10bc46c84b50f12)) (q (w 0x147439f42a38756 0x13f628e86c6885b 0x163611682870625 0x1736299885f1179) (w 0x92a2e7c2e31575 0x11522fcc28702b6 0x14442fc468b927e 0xa1c2c68ab905aa))) (q (q (w 0xa2440e45f9845a 0x1d8c30946a7827e 0x4fc14489e48c27 0x1d6e1c98518827f) (w 0x3ba03ec07d1329 0x178c07947759592 0x298c29a8ae08bc7 0x14d44a8477792a2)) (q (w 0x259c26983a115c2 0x1a221d0c4ad12da 0x141db47818796 0x7cc45d81950746) (w 0xede14584fa83e7 0x23fa3eec2b704b5 0x230c088812101fe 0x17bc01f80ef0b86)))) (q (q (q (w 0x184c419882f0b6a 0x5dc538840d0582 0x1c1c47286d50d56 0x3fe17083b70186) (w 0xd1c00283eb1459 0x11bc043836b0672 0x144c2da81f301de 0x27ac26886130a2a)) (q (w 0x29c4491848f13f2 0x240c3be83ab0e3e 0x9541db80c30e0e 0x1652e82e101fe) (w 0x2974002891d0de9 0x97c31c838e800b 0x264424e82b70982 0x225c2a440ff82ee))) (q (q (w 0x13fc42d814c8223 0x152455c891f096a 0x263c12985111112 0x26ac11483a30626) (w 0x239440e81bd003a 0xa2c4b4828b0796 0x144408841218e0e 0xfdc1d1898f04a6)) (q (w 0x5b2088c28b003a 0x8cc45b82731126 0x8a6054875e83e7 0x1b6a1b5c42909b1) (w 0x26b40e0438f8a3a 0x143429b8a850d46 0xede3bb8497095a 0x2adc2a087eb05f9))))) (q (q (q (q (w 0xbf6385873d156a 0x1d02237c1770b51 0xccc238449d8a3a 0x92a0c8c4e10322) (w 0xa1c2a581630a22 0xb045658ab08667 0x1c8423e871e896b 0xa8e2e782a289a3)) (q (w 0x13664c2836b1581 0x165a13ec14904f9 0xf9421c44ff8bba 0x80610083028b2f) (w 0x28d227fc4ff057e 0xa8c2e645a9811a 0x16a62d489e28547 0x14cc4c2836b05d1))) (q (q (w 0xd94320832c85d3 0x9643f3845b03ce 0x276c16180cb0ab6 0xabc4a440cb8816) (w 0x23ac0f3c3830f62 0xd9631389b0865b 0x1d8c3b0877f0195 0x14a40ce87e086d7)) (q (w 0xb0c469836b0caa 0x16cc196419d8816 0x180c31684370e72 0x1dfc473865f0cba) (w 0x2b9c518432d8816 0xb1c10045c39186 0x12b43ce87268403 0xc942348a128b9b)))) (q (q (q (w 0x195c29484730ffe 0x10d43c886290982 0x173442f850d0816 0x1c6c46687ad07ba) (w 0x18e653a82708b9b 0x3bc320c08d11c5 0x1eea351c0c30c42 0x30c37a46db8292)) (q (w 0x231c17184fc8ebf 0x18b44088401081a 0x7f446785290cba 0x22b4046859a89fb) (w 0x1af42d880c70c42 0x50445c837b056e 0xb7455086850872 0x1d3c35b86cf0d4e))) (q (q (w 0xfec1ee83ab09fa 0x197c2df85f1047e 0x19743168811081a 0x233c44685410a52) (w 0xb7645e81fd071e 0x144444682290799 0x13f629383ab0a96 0x14a432e862d0869)) (q (w 0x102c0fe84fd07ba 0xb7645e85cd05ba 0x151427684130c19 0x1ce4475849d060a) (w 0x18b432f8603086e 0x19543bf840b0cba 0x22ca27ec1fd0a52 0xf742a2c54b0a66)))))) (q (q (q (q (q (w 0x14a432e862d086a 0x1a160f484f28c43 0x1474353c3ef0f62 0x196c3268541055e) (w 0x102414d820f0a52 0x15aa35ec37b0806 0x1af435b879d113a 0x15141ee83fb0872)) (q (w 0xc0c15b86210802 0x180c24e820f0f9a 0x193432e862d0cbe 0xe3c0fe85290cb6) (w 0x55c2d9860c8a8b 0x17240e541578e72 0x9c0db89d9056a 0x55c0dbc7e70762))) (q (q (w 0x1e7c17d849d107e 0x80421b88eb0ab2 0x174c301854109fa 0xe3c32e862d0cbe) (w 0x151420588e70ec2 0x7f429486550efe 0x1b920e5c5cd05ba 0x2ada16ec6d3141e)) (q (w 0x173c1e942fb956a 0x72c2e683ab0e22 0x17cc1d583d2893b 0x197431684350802) (w 0x14cc2a583dd0a52 0x72c16e849d090e 0x103444386be87a7 0x197431684350802)))) (q (q (q (w 0x152c1ee83d30a52 0xb7424e84870a66 0x2f216ec7270396 0x1a0a05eca3b011a) (w 0x149c1e643d3866e 0x13f62e68720893b 0xadc1e686db0cf9 0x10d440983dd0ab2)) (q (w 0x195432e877f0c5a 0x1b5427e84870a52 0xb7420585270756 0x5dc2f642dd8e0e) (w 0x16cc475860c89fb 0x19743bf862d0e72 0x14a41038a410caa 0x151620587cd0ca6))) (q (q (w 0x156610784870f99 0x10d43648401110d 0x14a432e862d1362 0x1d3c299854b07ba) (w 0x120457545c990d6 0x1bfc40186c901a2 0x14a432a877f0f3e 0xa6418644818816)) (q (w 0x276c35980b111ca 0x70437f8481065a 0x152c25c85370f3e 0x80421a83dd0a9e) (w 0x102c36f82f90a4e 0x180c2e681cb0b92 0x19543bf87610cbe 0xb74294865d0c5a))))) (q (q (q (q (w 0x7b214cc5cd10d6 0x6ea0f6c22f03e2 0x22b4078808d0112 0x1e409e86890186) (w 0x23741bb86d103da 0x1ae421480670872 0x1fac33d89b10d4a 0x12e425b83dd07f6)) (q (w 0x14cc3ce854b13da 0x16fc2f882f90dca 0x193432e862d0cbe 0x10d209ec5290cb6) (w 0x12941ee84f313de 0x1c9c299879d0a96 0x180c181820f056e 0x196c326820f0cbe))) (q (q (w 0x4f4294865d0c5a 0xa6416e81cb0b9a 0x6da09ec5cd10d6 0xde42758157144e) (w 0x80446984370586 0x180c10785410ab2 0x1974316865f0ba6 0x239c3b0865b0c9a)) (q (w 0x121c29486550efe 0xa6409e86d50816 0x3e607c813d85ba 0x6de35788e515ed) (w 0x13cc26087bd0acd 0x197c32d86030c9a 0xbf4294820f0a66 0x1cdc56b86d901f2)))) (q (q (q (w 0x1cf43ce84a50b9a 0x202c07841bb827a 0x193451341cb8282 0x64429487350cb6) (w 0x2bc45d83470016 0x12e425b8535013e 0x152c56f894d094a 0x189436241ed8a9e)) (q (w 0x4fe054813f14f6 0xed214cc4c309f9 0x110c061825d0c9e 0xb742a989d485bb) (w 0x17c425284f30982 0x193432a87610cbe 0xa6439a85290cb6 0x87433f42dd8186))) (q (q (w 0xb540e08045062e 0x1a2c0a98169034a 0xb742a485110a6e 0x72c14c87350886) (w 0x16fc06181a90d8a 0x19543b0865f0ba6 0x7b409f86950a52 0x21544a780ee843b)) (q (w 0x54c0b480870342 0x1be45308a7b04e6 0x197c2e985bf043a 0x1bac09f86950a52) (w 0x1f7418b421d8e16 0x30c0d486c50396 0x1d8432f85bf0be2 0x4fc34a85290caa)))))))) (q (q (q (q (q (q (q (w 0x9cc0b48aac827f 0x7fc09f86f914c2 0x3e428f86eb043a 0x173439b8ad70db2) (w 0x4fe09e870b0376 0x6a6161820f132d 0x170a0e5c0a914d1 0x13cc2ee855315d2)) (q (w 0x19341818201060a 0x196c30185bf0ec2 0x1a54294865f0caa 0x83c25281a90396) (w 0x14a41618604843b 0x29d42e988fc8533 0x14a4362865f05ca 0x1be40e5869510ea))) (q (q (w 0x54c0b4816b0532 0x152428685110d16 0x147c37581ed043a 0x4fc10781bb15ae) (w 0x4f436c85cd0e6e 0x3e609e81b701f2 0x4f60f982271191 0x27f44448501130d)) (q (w 0x1fdc056830f023a 0xbfc1058a6c823b 0x69c2a6413f860a 0x69e3e683030bba) (w 0x69c306837b0f51 0x6de1bd8596834f 0x6ee1fd80ad14dd 0xe0a0e5c5db07d1)))) (q (q (q (w 0x23ac19f89db0b52 0x102c2d98739086e 0x3e42c388bc83db 0x22fc2a641f3885e) (w 0x8a412985110a2e 0x149437787af0512 0x1ea10ec3dd0e82 0x222438f801f005a)) (q (w 0x229428a8517113e 0x1bd411481bd04a6 0x1b9c2eb81490512 0x149c25187ab0cfa) (w 0x7f429486550c66 0xddc1ee87270a4a 0x8741bf871d0aea 0x10d41c7842f01f2))) (q (q (w 0x14a432e862d086e 0x7e38381f303fa 0x102c0dec5750e4d 0x1c342ba8746843b) (w 0x7c113c40b0a3a 0x261a00fc42f01f2 0x1a6a114c3fb13fa 0x28d214cc75503da)) (q (w 0xf9421942dd8086 0x10c45542fd86f6 0xc3e02184be861b 0x1a8c37d813d1119) (w 0x1b1c47586810732 0x1d1c21a85b31026 0x1c3434b8575017a 0x150414c82fd0a3a))))) (q (q (q (q (w 0x1dfc3b0865f0b7e 0x14a432e862d0caa 0x23aa05ec22703fa 0x18b432a813d8efe) (w 0xfec08e42998cba 0x8e4521873e823b 0x1ac42ba811d0e8e 0x195428e87410e1a)) (q (w 0x7c05e81fd0a52 0x10bc07c838f03e6 0x7e21780f9044e 0x225205ec20d149d) (w 0x242a08ec3fb015a 0x1dfc31682010b66 0x197414c82af0c06 0x14a42a2865f0caa))) (q (q (w 0xe3c30881f38816 0x3e42b88747003e 0x2062113c51d085e 0x1ac40ce86fb0142) (w 0x13a400f838f044e 0x10bc07c85710e8e 0x16e40f642278a3a 0x17ec2ff87610efe)) (q (w 0x234c15e82c703ce 0x16cc21b8383041a 0x28d432341e78816 0xc342aa83b1099a) (w 0x16fc3b0877f0402 0x79c31886270c06 0x79e0f9847f0816 0xd74337853d0fcd)))) (q (q (q (w 0x7b6205843711d6 0x189c3b0877f1499 0x79e0f3840b03da 0x4e40a980bd0d01) (w 0x1bb4056811d11b6 0x14a432f85d30a3e 0x21d436382f90a4e 0x89c34b81e70d62)) (q (w 0x10bc07c85710e8e 0x14741c7801f09d2 0x64c0b3800a817b 0x40413882eb0382) (w 0x46c09481250206 0x1bec46d82331112 0x8e40ce80ad023a 0x1ac41fd80bd090a))) (q (q (w 0x1a5c43a86c703ce 0xbe41c78527044e 0x15c43a384e9003e 0x2f628e842f01f2) (w 0x40615782070609 0x195c294847f102e 0x189c31486030efe 0xcf420587390c62)) (q (w 0x8cc53988568237 0x1bec36381c30162 0x67440188170762 0x1bb4239848508fe) (w 0x1dfc32b851f0a52 0x1ce431386290ec2 0x2f419e811b0d62 0x13a42b887470816)))))) (q (q (q (q (q (w 0x7c1c7842f01f2 0xf840d340bd8a3a 0x18b432f860307ba 0x14a432d864d0cba) (w 0x10d420186a68237 0xa9c3d483790236 0x15042ac8303055e 0x149c17c85930a66)) (q (w 0x1d04107842f01f2 0x180c1c7801f0a3a 0x193432e862d0cbe 0x2f40fe85290cb6) (w 0x28c0a182288237 0x1bb415585d4823b 0x4e416881bb0bea 0x10541d886c70186))) (q (q (w 0x15442a084350396 0x1bb2092c29b0d62 0x1b1c4c681390376 0x494201840d0c1a) (w 0x13cc0f4811d0d2e 0x1ea44c38379094a 0x180c10785590606 0x1a0432a87610cbe)) (q (w 0x1d0432d864d13da 0x14cc294865d0c5a 0x164c1c7811b0d62 0x10bc07c852705f2) (w 0x147405e81fd003e 0x29ac1a784388237 0x18b4326811b06f6 0x1d04294865d0cb6)))) (q (q (q (w 0x7c28e80bd03fa 0x161c383401f871e 0x46e21780f9017b 0xebc1d880270f09) (w 0x1c1c2ba8727148a 0x10dc1f0872106f2 0x18b432a8761086a 0x1c1a08ec5290cba)) (q (w 0x47608e8125843a 0x1fda094c1bd0e0d 0x59e35589ff0512 0x8e406189130de9) (w 0x59c355871f0d22 0x164c1d88721107e 0x1d8429381290aa2 0x47429486550efe))) (q (q (w 0x49421780f90236 0x1ce208dc42f01f2 0x1974316811b024a 0x46e21780f90a52) (w 0x3e408d80bd10d5 0xeac24e40bd885e 0xf8421a411b885e 0xfbc342411d8806)) (q (w 0xc0c15782a70bbe 0x83c2ac88a906f2 0x196c326865f0c06 0x19743168739086e) (w 0x15c439341258a52 0x1ce4092872103e6 0x1974316811d0a82 0x13fc3ca41258a52))))) (q (q (q (q (w 0x6dc14a860d0dce 0x103439385710e42 0x1b54092840b0812 0x7c223842f01f2) (w 0x18b408e865f0c06 0x49605e85290cba 0x10bc07c85710e41 0x1bd405089fe8253)) (q (w 0x195439386ab06d6 0x2f409481250a52 0x116c0ac81a08253 0x1b9c4c689d90b42) (w 0x47c062877b0142 0x432013c1e9004e 0x1f440818a8900ce 0x13cc1a380270d82))) (q (q (w 0xebc25284b70162 0xadc4c381190762 0x28c0a18303079e 0x19f410785590c46) (w 0xf741bc86d50d56 0x150421a84370e72 0x197c2e98603003e 0x27b409286550ec2)) (q (w 0xbe427485930a66 0x4a421780f90a4e 0x196c326865d0c5a 0x2a00fc0bd0a52) (w 0x19402c8133019e 0x28c04a824305e2 0x1aac33e86c107f6 0x7c200840d026e)))) (q (q (q (w 0x13a42c9853313da 0x10bc07c85270252 0x197431680bd05f2 0x494294865b0c9a) (w 0x294c37a401f8236 0x147c0ce87ab0dce 0x15c427480bd0e4e 0x21ac36a842f01f2)) (q (w 0x284200fc11b003e 0xddc1ee850909aa 0x9e2c38437086a 0x10dc21a83e11151) (w 0x196261841280b3 0x19e051883d0f71 0x1ad204ac7950dcd 0x235c10440a18152))) (q (q (w 0xb2c164861d114e 0x19f403386aa817b 0x177415f8a9480cf 0xde4062c60d027e) (w 0x1ce421b811d0e42 0x3ee50580fa819f 0x1aac1408053158d 0xec405886f50cfa)) (q (w 0x4362c3899c8207 0x47624b84ad0e0e 0x1c1c21780e913fd 0x32c3934125803e) (w 0x33c065c4e90a8e 0x180c21a83dd024a 0x1dfc3b0865f0be2 0x14a432e862d0caa))))))) (q (q (q (q (q (q (w 0x32c08e40cf919a 0x28e436040cb803e 0xcdc33e814300ce 0xddc1ee86ab0196) (w 0x33c00f8437086a 0x1dfc3b0865f0be2 0x14a432e862d0caa 0x57c42a4067919a)) (q (w 0x2c0c484c50356 0x8ac07d80a70132 0xcdc33e80530292 0xa041bb811d0e0e) (w 0xab451f84c480a7 0x29c04c87ab0016 0x2644e189fe8133 0x1bd4029865f0c06))) (q (q (w 0x1974316843700ce 0x14a432a8761119a 0xa6405e4099803e 0x180c27485470e4e) (w 0x10dc32a877f0cbe 0x18b421a83dd0e72 0xcdc08140a78cba 0x286a051c6ab0146)) (q (w 0x29c36080d10f8a 0x26435580a3092e 0xf7437a828100a6 0x1d8400f8437086a) (w 0x14a432e862d0caa 0x1c1a029c067119a 0x1bd2033c6e701d2 0x8c2cd40999386)))) (q (q (q (w 0x28e2ee813e8047 0x252c29440a78c1a 0x1aec05482f2817b 0x32e17c891b0ae2) (w 0x1aac0ed81b7014d 0x1eac14687f71522 0x312053c7210dce 0x32c05340cf836e)) (q (w 0x100c2048401003e 0x197c3018053081a 0x494294865d0c5a 0x14c20587270a3e) (w 0x103428f8094814f 0x102c39380a700a6 0x30c4bc405380a6 0x24404585a2812b))) (q (q (w 0x23ec17488468117 0x46a053c5710efa 0x161c2fc405380a6 0x24dc2c3858c8197) (w 0x2c17288b481d3 0x1ad440d809f02b6 0x1b0207dc2750cc2 0x15c4151410386a2)) (q (w 0x11dc54c86908237 0x4760298459003e 0x1c9c065840b0205 0x1bd4081c01f0e0e) (w 0x11dc02941258236 0x4de22c8a770253 0x47409289c70e4d 0x47637a89ff026e))))) (q (q (q (q (w 0x7c21780670d21 0x9a033c9ff047e 0x8b420581f70f9e 0x1bcc38286fd0196) (w 0x7c08d80670206 0x4744ff805308e6 0x189c4f48434804f 0x1a6454c842c80cf)) (q (w 0x32c54688cc8197 0x32e08e89ff003e 0x1d22081ca770859 0x40e06181031402) (w 0xadc20089d500cd 0x14cc2b889eb1302 0x1474546874680cf 0x7c08180671406))) (q (q (w 0x147454686fa80cf 0x9c06580670dfa 0x9e4ff801f023a 0x1c1a033c66300a5) (w 0x7c033847b0442 0x32e01389ff00a6 0x6d2081c47b00a5 0x1a4414680970096)) (q (w 0x1dcc28c404b88e6 0x25e299889b046a 0x11440258a030e4e 0x19dc22185bb13ce) (w 0x7c03381630206 0x32c37a805308e6 0xe2a013c9ff004e 0x140c1b4877707ee)))) (q (q (q (w 0x8b42c3810d04fa 0x10bc0948707095a 0x9c0298473003e 0x12e21783ab093a) (w 0x2c00a822d0e0d 0x62c239817f01a6 0x1c1a065c28105ee 0xeac065823901d2)) (q (w 0x7c013804b00a6 0x7c050888c8097 0xe742a540a1804e 0x14cc2b88a210d6a) (w 0x1edc54840cb8466 0x198413a81830312 0x43453a826c821b 0x8cc33082750d8e))) (q (q (w 0x32c56c88750a3a 0x11140508add111a 0x12c0138053003e 0x12c4df89fe8097) (w 0x2a025c027003e 0x19e41e682f701a6 0x149c1d589ff0cc2 0x7c013804b085e)) (q (w 0x27ea050c1030097 0x19a065c95305a6 0xb9c2f340678096 0xdc33c8239098a) (w 0x110c1b68a850672 0x28403387931396 0x14c23980270096 0x2aca00fc3ab003e)))))) (q (q (q (q (q (w 0xe1c21f850909b6 0xe141a34027843e 0x9c18b81fb0a12 0x152c10f8535070e) (w 0xfcc508870707e6 0x9e00f8a5f0b9a 0x1be4025c50515e1 0x7c39a80f90db2)) (q (w 0x19e161865280a7 0x149c1e482970039 0x14c2c283f305f2 0x1284013888d090a) (w 0x12c52f40278a4e 0x3e436c86dd0df2 0x2162025c01f0e6a 0x9c256804b0b0a))) (q (q (w 0x12e00f8af6804f 0x149c1d586590799 0x2332013c0270096 0x9e01383f3136e) (w 0x1c1a00fc01f0e35 0x52c57c404b8b12 0x289c2ab8879056e 0x1c8436a87270986)) (q (w 0x1dfc42c84a50f12 0x14a432d864d0caa 0x9c435801f07e6 0x7c02587070e3e) (w 0xfbc0e683048097 0x1294513872680a7 0x196c32688590f46 0x1b54390820f0a52)))) (q (q (q (w 0x7c1f9802710d6 0xd7c02940a18096 0x104c51389a5069a 0x180c3b0877f0c9a) (w 0x14a432f86550cb6 0x1c8439384c3041e 0x15cc46684470daa 0x9c43585410142)) (q (w 0x9e38f804b003e 0x9c2025c3930fe1 0x29444c4405381b6 0x197c2f880c30586) (w 0xed2050c6550efe 0x28a07cc0c10652 0x1b22081c0ef1186 0x3ee37f86ef01f6))) (q (q (w 0x16141f983b71515 0x46e1e4801e821b 0x1a4208ec5890665 0x474373411b8236) (w 0x7c1f9851f0e0e 0x1c9a092c027119a 0x4a600f83f30f46 0x290a04cc0990dcd)) (q (w 0x2644f0845d075a 0x21d405080fb0986 0x16fc319851f0252 0x434294865f0caa) (w 0x49401388cd003e 0x7c086847b0236 0x40a013c027119a 0x9c38f409995a2))))) (q (q (q (q (w 0x2861088a4e804f 0x22ea07dc2c313a9 0x64c029411b90ee 0x1534226825080a7) (w 0xd1c0c888ba824b 0x2bc25b84b90016 0x25342a78535013e 0x27fc38385891342)) (q (w 0xfcc01388cd0886 0x5ac4a14129803e 0x1c840d48726826f 0xfcc4db87a310d6) (w 0x5c431c413f8daa 0x5a40b581a105ca 0x23c20a1c23302a6 0x3bc00583030162))) (q (q (w 0x236c043809f015e 0x180c2df85d30286 0x83c43a865f0d82 0x21ac39087270a52) (w 0x1bd411989b70f46 0xf2436a8691027e 0x149c09482f913fe 0x7c1f988cd004e)) (q (w 0x1dbc0f881ae8253 0x2c40f81c1005a 0x492016c237046a 0xfcc2dd802d1552) (w 0x1234542801f02c6 0x110c09489ff0cee 0x22b2016c027119a 0x26fc37a80fb0b6a)))) (q (q (q (w 0x25c393802d010e 0x11441e486910e0e 0x27fc0b18677023a 0x4a4246810d150a) (w 0x2334221801f07e6 0x16bc391401f804e 0xb63c086e0804f 0x284204bc0c31305)) (q (w 0x180406240fb8746 0x4762058778821b 0x3ee3ac80fb0f8d 0x1ce41c18361082d) (w 0x1143e785b3086e 0x9e407d80b1023a 0x1c9c20589c70dea 0x11e42748121000a))) (w 0x239435586d50e3a 0x7c39183cb0d22 0xfb8e36 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1918587496001439842308),(2,5192928284428608827111724813131863),(10,8560118009301034123397),(14,77380587534779237883355304),(15,16979533911),(17,1787950493750861828),(19,141304223694912),(20,807226369962101599172454383657),(22,92367030124568),(23,574468863360720706075104714918),(25,126457663250575),(35,1475820599486753849348),(37,1148538865956675741),(38,62870046267194771252543621),(41,8523251546600273862791),(44,15054128493344745832477),(47,8117490718327281189009),(49,62870046294216368882516103),(50,14093884491596093415511),(51,4686017987456105152567),(60,515044718053547161499015979150),(62,28412155085388391460806675),(66,7932901679850289528979),(69,1842001386330562566),(73,108210667240147475707183151),(74,10330568524685056909337),(75,38386973832966430800666649),(76,435612942922992388491075635754643746922518),(77,968373436358566035),(80,89464680084040120937947153),(81,122113314206227216470491165),(82,1031424932129742981),(83,140204713058463),(94,23690420328),(98,792315780617812745034083524637),(99,1396163717401862163),(101,70124818809623892112752776),(103,7140200496266264110435793509998621),(114,963870386419859607),(115,1121500773102297223),(116,9335137974922383892649),(124,12618036868861837647879),(125,5192923329040899386934448226099287),(127,5172640921854877449831331848855574),(128,1441187617906696221),(129,53174799185879753336284697128371142662),(130,8117553768722198667412),(132,619035913110464153746670846098),(134,1059710829103454884412294357021),(136,633901773859764864018856452264),(138,85838345315539249942134796),(141,1153060607593136293),(144,633901773859769365418655154240),(152,76473081297118850762317849),(154,1396163716931960851),(155,1062975421308903557),(158,1860180168674123855),(162,1540300897387798553),(170,11363487112520941248532),(171,58492522500080392654285608421251424285),(186,14906410433261427195945),(192,30830006760653594594369542),(198,8560329705974398263431),(209,89464680084053315413131272),(219,1585329197751574557),(220,38083487868852574695555102),(228,13577312605488242360365),(229,4575211414528572620828),(240,544992731194359816),(247,4868293345967529398097962876371080),(256,1441221704109383721),(265,756683909819277361),(269,140204713058461),(274,9187518997881305768086),(280,76775644847480476873769104),(284,1139537711398584407),(288,1072087508490764745174706987016),(299,2398355982998929981462),(304,76473782543651419736080556),(305,1148554809681158351),(306,574474000741979680196294533256),(309,1022421581367271574),(328,77077544414117043620905126),(335,124258908332187),(336,188029844250711),(338,122106193763030708173381685),(346,37478951172067865758367772),(349,34156250045217882449068076),(357,1720444882952609823),(362,106115691282591),(363,140200686117036),(366,15089828488003660734473),(367,1253496),(368,2039832),(370,105015642783903),(371,140200551833772),(374,8449437547608159715461),(378,1144019871287582878),(379,1040432130579177619),(381,9445881522747860443329),(384,38387564200831634563891248),(387,1720514706236170305),(388,9482495749231985631398),(390,1261030437598470149),(391,1261037035473543173),(396,9445872497404247736480),(405,1468220762757849127),(408,8191322758109539254407),(411,131947905556497),(415,224306412503116),(426,108313439338637),(429,257509664014224383754369138696),(434,1855536378965319711),(446,1585335794821341201),(454,131956429430928),(459,1139531116677685405),(461,2039894),(464,77380587629366378084737121),(476,2398346971949840908308),(478,14966907031),(489,1080943082923106385),(491,1017933926738911410),(510,247718871904206868),(511,1589822351347335190),(514,1783495277937418316),(521,1720444884026613847),(533,1855552871975321687),(560,1612398074985766950),(562,12987016795678822875185),(567,31435871731111196889522201),(570,38387564200851427920691238),(571,126459139006569),(573,131956831363177),(577,125351909728297),(601,3468379728163981434902),(602,3210026233039891406868),(613,3468379729265103708185),(616,131956831232041),(620,9445881516149313994911),(626,77380661420845722727334094),(636,9408979020804653916343),(637,1148557009375207608),(639,14906410399175895490589),(670,3449175),(684,544997681681367081),(686,31133160660864922755940356),(700,1441220604597764125),(704,1139547610426122409),(711,4685981958111478136912),(716,31433842382079911780335624),(717,218254266122244),(718,1153027619828392103),(719,213858904293420),(720,222652312633348),(721,224851335888900),(722,7748447747163028619411),(723,12655038445049581412407),(725,1544804498760589406),(726,11843318661460032880688),(727,141304224751680),(728,1783478785128718412),(732,3449113),(734,3514649),(735,3547417),(736,3416349),(738,3547423),(739,551308944065778174971501659423508327874564),(741,3350823),(744,1044961022799282309),(745,3547433),(747,106115154485396),(748,217707194990636),(750,1819489987679600669),(751,224854020571180),(753,2213847999418284015624),(756,227052842434582),(757,1400689309610598431),(760,3547447),(763,572010485164728342),(769,3547457),(771,3252551),(772,3318087),(773,1153061709319979213),(774,222657145061452),(775,217709342736460),(776,125352446599209),(777,1860034479222349855),(778,38387453493357689371549721),(779,1148557009375576286),(781,55617266207346330241761414),(783,75264155684703895750516887),(786,69824827285535),(790,3514721),(791,138001058799764),(793,3383655),(794,1616862092798517342),(795,1153058409173942441),(798,572010485298987070),(800,2515249074903823188994761794166790),(801,9408668240540568223894),(805,9408965508355497320620),(806,3481969),(808,136901480063109),(817,131956697145449),(818,3121473),(819,176473294159880),(820,4685968442362645954608),(821,227055460081686),(826,990907379897245829),(838,1148550411634647206),(858,100617462030484),(871,1144031963700273247),(896,1860056471602651158),(906,138551350829120),(920,131956697014313),(924,193520556818509),(936,16710811672),(939,194065480204308),(941,137454121869490),(942,16913301625),(943,100061396803607),(944,3383639),(945,3383607),(946,1265545583842869270),(947,154485544902678),(948,279253415144636436),(949,4685909874124731400214),(950,3416445),(951,1071984270166614182),(952,19647184611749197334495236),(954,4685909891716514758676),(957,100066161860671),(958,1153061709319905485),(959,3383679),(961,1148557009912430812),(962,3763541157889266212870),(963,983064),(964,140204712886465),(965,30575956024748621787736482106233266184),(966,140754603188444),(967,71939646596753318401589398),(971,8560329705973257527465),(972,3579091739246523285552),(973,2398346971949840908296),(976,210560839303216),(978,869295894897680544),(979,8523395679382683246727),(982,1153060609002873052),(984,3320765255823988736044),(985,101167217746067),(986,12349513875),(987,99515802632324),(991,9445602261634590703764),(992,3416373),(993,8781695141206178586793),(995,101167352160404),(996,1148557009912398008),(997,9408979025202364457129),(998,544992733879042096),(1001,170978420703292),(1002,1867901),(1003,1867956),(1004,12147925126),(1005,2064612),(1007,1153061709319880926),(1009,8560320698773063245988),(1010,828762948898160788),(1012,1441221704109449264),(1013,16980353230),(1014,4169428084752130891798),(1015,194072325898302),(1017,3514711),(1018,2810167),(1019,139100570427549),(1020,7010591510958058078358),(1021,86867257270295),(1022,3579091739246523301948),(1024,9408654724793481027741),(1026,2064437),(1027,138553766936629),(1028,1441187618913329169),(1030,1153058409375260853),(1033,1585329197751713809),(1034,1261030437330010129),(1037,101167352160420),(1040,34156213156237184156172336),(1041,34156139369260889183748144),(1042,1157562001888608368),(1043,79172421296209),(1044,136901480063140),(1045,1121500773102297238),(1046,9408961000907847622825),(1047,2287643984011888607240),(1048,2398355979149095649300),(1053,138555176222816),(1055,1720444884228038750),(1056,37783101318059662709833774),(1057,963857191877664901),(1058,8117346603139205333137),(1059,139103053660364),(1060,83572547723273),(1061,896317493198864519),(1062,1144046262788087982),(1063,8781695141208258961583),(1064,1153027619827204112),(1065,9445818439364641202336),(1066,106115691372716),(1070,126451958226985),(1072,436900847076171798),(1073,124806919266468),(1074,1022418282630906004),(1075,9445881521095975510191),(1076,1067447680156934276),(1078,8523224525002509566087),(1079,1076461478293684399),(1080,76473819184913246393303190),(1081,111225861386506744800010288),(1082,572004985794191385),(1085,1071984270167023814),(1086,9445881516150320775340),(1087,138548934615101),(1088,131949516365865),(1089,9445818439364708245664),(1090,1130533264211607716),(1093,11437373174605322436639),(1095,140754468831389),(1096,9445602261634724913297),(1097,101167217918085),(1100,1080994217999442085),(1101,77077581330138582339649705),(1104,1787959290313760772),(1105,140204713124045),(1106,13208440776058034642985),(1107,1720444883154198590),(1108,1837530776884428881),(1110,1261055728110739476),(1111,1441214007528095785),(1112,1396149973036507155),(1115,106115154485412),(1120,1153061709319430303),(1121,1823973793681547270),(1122,13208440776058035019846),(1123,1148557008100139198),(1125,869299193969549462),(1126,1867897),(1128,1396185707164459033),(1129,572008834085142576),(1130,136354743689336),(1131,1720444882952527919),(1132,140204713017537),(1133,74960485181075215837495444),(1134,9445881522747390484639),(1135,1148557009375445182),(1136,118209782145156),(1138,140754468380829),(1140,120960709066900),(1142,544992731194376212),(1143,31433842382078812268691464),(1145,990910128676315293),(1146,7932955736241568268447),(1147,1860034478551121945),(1148,138551350992960),(1149,140204713058524),(1151,1819489987478298665),(1152,8892375605650314944687),(1154,1148557009375445175),(1155,122060220711062),(1156,572008834085142588),(1158,1867862),(1159,1860056469454905366),(1160,1148550411030372524),(1161,106115154485405),(1162,136354475475031),(1164,9445872508951535820977),(1166,77078356174455570743861416),(1170,122609975935006),(1171,2064485),(1172,140204713124076),(1173,1585335794821480477),(1174,154487894032464),(1175,292768064666525718),(1176,4685864843627626627097),(1177,31132238211059700178690070),(1178,77380661434356521609445582),(1180,139653278580861),(1181,9445881521099398045855),(1182,101167217918109),(1184,1144046262788169902),(1186,1396151622303997977),(1187,436899747228540953),(1188,1441187618913361937),(1194,1540282755446136851),(1196,14093884491596093440062),(1197,1148550409084141728),(1198,1139548160047939757),(1199,8892375604550803300525),(1200,1153058409979633848),(1201,1153058409979617464),(1202,1148554810352246968),(1205,140204712665245),(1207,1153058409308528824),(1208,7121298998648018034833),(1209,563003285842878486),(1210,1540278906014588953),(1211,1126026915805282482),(1212,1261037034668236822),(1213,131404123218092),(1214,1148557009174118590),(1215,8560113501852780404871),(1218,9445881516149314142367),(1219,139105000063133),(1222,1819489987679658030),(1223,1121502422235496596),(1224,1148557009912316094),(1225,1080994217999245484),(1228,9335137996365948010660),(1229,126457663250599),(1231,824246153117745284),(1233,11437553330685716389913),(1234,111225344864159681416273961),(1235,170434436251703),(1236,4685968444013859700798),(1240,1585320401323089951),(1241,70126220762173494038659208),(1242,96720817879233314876301360),(1244,1139547611097530552),(1245,8523224525002509721750),(1247,125906363785385),(1248,1139547610493231285),(1249,1031424932129874068),(1250,29319956398883712532529156),(1251,38387195238940657437827097),(1255,99516138307731),(1256,140200551743647),(1257,1396163717401862169),(1258,1860034479021023257),(1259,8449626711987856973988),(1262,8523251547150365376681),(1263,1585336894333091871),(1265,1261030437329993745),(1270,7464798320405253595352206540283921),(1272,1148554810352271544),(1273,1148554809747972277),(1274,7121271975400583823526),(1281,4685909891719199383577),(1282,1441221704109490207),(1283,1720444884026400827),(1286,1148554810352263352),(1287,1153061709319807169),(1291,1153058409375260841),(1292,1139547611097137321),(1294,77380587534759446472704168),(1295,1153058409979240617),(1297,1153060609002799277),(1298,1540282755445891091),(1300,197366028484630),(1301,14942047361034562379782),(1303,9408884439712303276198),(1305,15054128499942889365598),(1307,13429788191944442781740),(1310,11437373169105750794247),(1312,1819524072808636460),(1313,1860056472676524126),(1315,33551012273072582468943916),(1316,1612345848116011055),(1317,123625283092460842499850244),(1322,8560329705973257527431),(1324,9335083949869669654692),(1325,1148550411634647238),(1330,1085497268072390852),(1331,11806335077677747380245),(1334,1819489987813892140),(1339,140204713058533),(1340,139104060465372),(1342,15237582615368918556697),(1343,140204713124060),(1344,6382978816356022435886),(1345,1153058409308233897),(1347,8892375605650314879142),(1348,140202699489439),(1351,9408979025202901713068),(1352,828761848916811924),(1353,4685896380920115945497),(1355,1148555357825917087),(1357,636378257774015576790543966358),(1358,7342632904285098229892),(1361,19647369056666438735020036),(1362,6789226075724599992467),(1363,1328615222764298316),(1365,1139547610493157502),(1367,34156213156237184156049425),(1370,1148557008569901247),(1371,1153061709319626942),(1374,111225344864159680141066285),(1378,1261055727171215367),(1382,1445703313302937625),(1383,3210026236889792905241),(1385,11843201538727361036295),(1386,1842034374364053553),(1392,125908712800453),(1393,2039904),(1394,983136),(1395,423386195406520339),(1398,1040433780786299047),(1401,67103020796430335752716433),(1402,1139536614974398628),(1408,12618144956902162227225),(1409,1697926882869567510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc2fd85b50205 0x11bc1948acf0bd2 0x1bd410781770186 0x1c84088880d0e0e) (w 0x1aac34880fb093e 0x1c8c3eb88e50796 0x1c7c38e8479003e 0x189c0ab40fb8daa)) (q (w 0x1fdc52186ab0bf6 0x1bd4410827906f2 0xf2c10786911262 0x1c9c390840b0986) (w 0x3ec013856f0afe 0x1c6c38e86d508f2 0x1f5c00f87230e3e 0x3ee00f8722804f))) (q (q (w 0xbfa013c027078e 0x2552081c2010bba 0x102c08185a10b4e 0xb450186d08207) (w 0x941868102805b 0x25c2fd85b501e2 0x1bd41618a7d0186 0x7c01686ab0d22)) (q (w 0xf2c11c880d11ca 0x1c6c2bf8027091e 0x14393402581f6 0xf2c11c80250e36) (w 0x1601380fb0afe 0xd1c55b82b7159d 0x1bd43c683eb07ee 0x1c9c390891d041e)))) (q (q (q (w 0x1407d86d50d22 0x3ea012c0270472 0x8e2012c0250796 0x9c07d802d8796) (w 0x40e1198a1c812f 0x83c34889310de9 0x49636a811d8e42 0x492081c1030796)) (q (w 0x25c1e5810304f2 0x9607d8005004a 0x63c30d86510f6d 0x9e411980e704d2) (w 0xb0c36840978472 0x14b43fb41038dca 0x47608e8726824b 0x9c15b80970206))) (q (q (w 0x40e08e86d4812f 0x289408ec5a300b1 0x17ec30087610c5a 0x1e2c1818043007e) (w 0x1c84398840b041e 0x1b5435586910e4e 0x25c081823304f2 0x15bc0138239024a)) (q (w 0x94002871b0796 0x16bc07d400581f6 0x4443834025800a 0x3ec01280050472) (w 0x9607d83cb004e 0x942bf81210059 0xf1c01380fb000a 0x83c279400581f6))))) (q (q (q (q (w 0x9e05782ec804b 0x11240ea84f90979 0x203441489291146 0x25e269887a805b) (w 0x652081c57f0741 0x44623584690072 0x9c2090c01f0e11 0xf1c39141258072)) (q (w 0x4fe2ce82688253 0x6ca0a1c5250e51 0x141a0a4c01500aa 0x2bb4238414b86da) (w 0x212436a41578886 0x103c264855a82cf 0x12e1f6804a82ff 0x64626e832f08d1))) (q (q (w 0x656078800d01dd 0x1d8c2dc88b10b46 0x10da0cec5fb0bfe 0x16d431380f100d6) (w 0x3c2035c0c313aa 0x22c412f81950046 0xdf431885f10b7e 0x177c0358409067e)) (q (w 0xac415482030bb2 0x30c4b982ff0606 0x14cc2c94023959a 0x1a32035c54f0a9a) (w 0xcfa01cca5b0072 0x77412c41a787be 0x177c31f84aa8353 0x6d62c58852835f)))) (q (q (q (w 0x26ca0ddc07f01c5 0x2a0dec2830926 0x62c0d8897f00a2 0x1152028c2f70502) (w 0xd9c19d41b1896e 0x15ac4be85948387 0x117c195845c83ab 0x77610788ee83b7)) (q (w 0x79e2f88673107d 0xf8c1ef84090f61 0x14641ec834683d3 0x236a0f6c443065e) (w 0x8cc176816b04e6 0xe5414f41f19386 0x14e43ad41f3939e 0x7c28d869e83ef))) (q (q (w 0x24e524809283fb 0x80e2a18665115d 0x10dc0ef82b903d1 0x77e18282ff0872) (w 0x60008aa712a9 0x25a0f4c3e30871 0x162c4b14097865e 0x12bc227420784fe)) (q (w 0x45a106c4950413 0x1e12041c07f0106 0x16c41c0421d86c6 0x133c27984f5094e) (w 0x182430386450c32 0x5dc0cd83630052 0x289409a81e30766 0xfc061800313a6)))))) (q (q (q (q (q (w 0x107c57040298086 0x26a427786688337 0x5dc51488a483c7 0x8864ea8364843f) (w 0x79e0bb81e704b9 0x89e40a837f1259 0x2992114c40b1525 0x10e2121cae1095e)) (q (w 0x37c1df42598eae 0x2f605e843884bb 0xe652d80390671 0x9f620882c90ab5) (w 0xbea140c5871231 0x108c30b42898aea 0x122404b428d89ae 0xa562b8877c812f))) (q (q (w 0x8ee11d80d904d9 0x14a2042c1070109 0x14e427241079606 0xa8e19088e88533) (w 0x1ab2168c1fb09cd 0xb4e3748693011e 0xba605980b91545 0x2ce05980b90b35)) (q (w 0x8cc12682670b49 0xbae0fd82708173 0xce2179c18f109e 0x9c41b682fb81b2) (w 0xa74004846d08d6 0x110c11983950a32 0xbf404f80b885fb 0x2e62218395053e)))) (q (q (q (w 0x5a414fc09f04a1 0x2e4119818f0382 0x114425882d085fb 0x14640e082490ac6) (w 0x204179827104da 0xdb405c823300fe 0x110c17e846b08da 0xc5e0b482508103)) (q (w 0xc5c0e082fb05e5 0x11b4235836d0102 0x110c00480b905fa 0x8241a340818466) (w 0xa7428c839315c2 0x119c19c803704e2 0x24044af81c10466 0x2a05cc4d30886))) (q (q (w 0xbee0c9820982d6 0xbec17ec5d10015 0x2e423682fb8326 0xbf205cc4430102) (w 0x11aa17ec00b02d6 0xbee040844305f6 0x5a418b839f08a5 0x21342b182e70a32)) (q (w 0x11b401b82f304e2 0x8cc22182fd0326 0xbec05c82fb0102 0x110c04082fc8173) (w 0x20419a8a548103 0x14fa040c4430172 0xa7425d84b705ce 0xc7c0d840b98686))))) (q (q (q (q (w 0x22ba0d8c16b068e 0xb6c071429d8cce 0x9cc134884b04da 0x2a9454e42db8466) (w 0xbce11980a504ee 0x267a17dc48b0e45 0x5a41728271006e 0x1d3217ec23302d6)) (q (w 0x122c3a5801f0a36 0xb6a18fc0810912 0x1caa16dc2730f6a 0xc7e0408489063e) (w 0xca600f851b0dc5 0x1234245820f0dc2 0xa8218fc31f0102 0x11cc29486550ec2))) (q (q (w 0x197c30189b50102 0x118c23982330a52 0x122c391831f0102 0x23e2150c7190102) (w 0xcae389831f8242 0xbcc24582db0542 0xd1a150c08108c6 0xa8c09b83d506ae)) (q (w 0xfe417e810a85b7 0xc6c05c83a908aa 0x7cc13881ed07b2 0xb6c00580d9139e) (w 0xcbc1c887d90a32 0x110c23182a1066a 0x42a05cc0810466 0xfdc1fc853f084e)))) (q (q (q (w 0xf641c8831b0752 0x175c1fd806a83db 0x55c29f810b0972 0xd1c1b88423084a) (w 0xefc1ec83c103da 0x122406c89cf03e6 0x146405c80810916 0x36622182330722)) (q (w 0xb42085c16b04a1 0x11c413883710ac2 0x7b60708193077e 0x362085c0af0215) (w 0x7b4085800b013e 0x8cc22183910a32 0x36605c80810912 0x7040ab818f05d5))) (q (q (w 0x1f32085c0b90466 0x1a0a0c7c7230426 0x7b636f87111012 0x180c0f6818f0e0d) (w 0x63c38941ed8cbe 0x63e0f685290e96 0x8cc0f983170215 0x1a4a0f6c443013e)) (q (w 0x59c07841f383fa 0x1842df81ef0d22 0xfc41fa843b0cbe 0xea41e68529087a) (w 0x944225816905f6 0x122c24484730466 0x15c058839501b2 0x2424681ed019a))))))) (q (q (q (q (q (q (w 0x27c2eb80070102 0x2629d8290800f 0x1c62030c233062d 0x36c32a877f060e) (w 0x42c0f8800b0a52 0x23e400380d908e6 0x63a066c0810916 0x10f41fa807910fe)) (q (w 0xdcc22583a9079a 0x139c4a082510682 0x2406681bf045e 0x1234245847308e2) (w 0x36405c80810912 0x23e422182330a32 0x64c10482508013 0x8cc00380610012))) (q (q (w 0xfdc1d4400984ee 0x7042708ae1068e 0x14d429b831702ae 0x8cc28c80b90012) (w 0x93404082fb0886 0xfdc2a640098466 0x1cbc43a869e80c3 0x51434740cd8a36)) (q (w 0x19543b080cd0e12 0x18436081458a52 0x2c06d834705f6 0x9440b584490e4e) (w 0x137c43784e104ee 0x8cc0ab810b0382 0x36405c808108e6 0x241c9850f000e)))) (q (q (q (w 0x7c28d86cc80c3 0x54c12841578d86 0x604158872482cf 0x68438c803f003e) (w 0x83c4578303034a 0x60419486d68303 0x197c30185d30e42 0x11640b381f30a52)) (q (w 0x122424684730466 0x55c18f80d90102 0x59e04082fb01b2 0x1c920c0c2fb0101) (w 0x68600f818f8a36 0x68436b81a30e55 0x6c4138817111f2 0x8401e83930682))) (q (q (w 0x364246816b06b2 0x4dc294865f0ba6 0x1c11980530016 0xc6c22184890012) (w 0x1c1a004c08108e6 0x5a44eb41a38bae 0x14c0698166834b 0x11c427382e704e2)) (q (w 0x20424482330326 0x1840df83410172 0x175c221831b034a 0x1a24012869a80c3) (w 0x13042df864d01e2 0x11c40d1865f0cb6 0xf405882670a52 0x60417280210012))))) (q (q (q (q (w 0xbb40b384a506b2 0x2c052816b026e 0x11cc11985d700c2 0x2e40408489091a) (w 0x110c18d81a5000e 0xb9c02981088013 0x8cc0df84e70a76 0x1a84066868e8043)) (q (w 0x1d4a012c8ed0d0e 0x1a7438986cb10ea 0x92457a80250e5a 0x2c406d886f04e6) (w 0x84148810b0382 0x2b4005819308e2 0x2404380af0152 0x122424584730466))) (q (q (w 0x1c06c80b90102 0xc6c0d283430682 0x5a445b40098886 0x7dc168402190aa) (w 0x155c3934025868e 0x18629486550efe 0x1d4c10787a10aad 0x137403086e10e96)) (q (w 0xadc010832b004a 0x122424684730466 0x64c23884c10012 0x122c06c80b90886) (w 0x106433440258102 0x1d4c365820f0592 0x2a639686e10e96 0x1c9c03082c902ad)))) (q (q (q (w 0x122423984c10152 0x2e42218471091a 0x14c040848b01b2 0x1861198193004a) (w 0x48435f81450e2d 0x36423980610e26 0x9cc02980810916 0x64c119802504d2)) (q (w 0x13740fb8346804b 0x2e40c98471004a 0x2622182330012 0x2413b80d310d9) (w 0x2940f840098466 0x122c004800b015e 0x2962003c0070102 0x2b84227400982d2))) (q (q (w 0xc34562859a804b 0x143429d889a80a7 0x20611e808480c3 0x1eb2016c56f0059) (w 0x30c1fe40858b0e 0x2a616681a8814b 0x2e642a827b13b9 0x1bd4066c0070dcd)) (q (w 0x36e061886081b3 0xec2084c27313e9 0x42e0618975043a 0x1662090c5210df5) (w 0x201c3784145808a 0x59e23e887282af 0x16d42df86310279 0x30c20581e68303)))))) (q (q (q (q (q (w 0x14e421085688327 0x696119826c8347 0x168446180b511d9 0x16fc186860309fe) (w 0x33a0d4c5290cbe 0x784020821502fe 0x167c2d088c30bc2 0x1fa445380a90bba)) (q (w 0x180c2f8877f0c5a 0xa9c15780bf016a 0x41c32f86550cba 0x6a4161852900ce) (w 0x23ca020c107017e 0x62c065406787f6 0x3bc16e80f28153 0xcfc45481e8816b))) (q (q (w 0x2fe51984090806 0x32e263817308bd 0x2fa067c2a9125d 0x18040bc862d033a) (w 0x30c102830304ae 0x5ce0618ad2820f 0x17ec300862d0279 0x10341ff89b0827b)) (q (w 0xe6131803882f3 0x21a20bfc2bf0b3d 0xd1414c419d83ae 0xce1b780328353) (w 0x720d8c58b0629 0x71452341bf8f5a 0x229c1658739086e 0x18b4502827d11ae)))) (q (q (q (w 0x195432e86030efe 0x75e16488d30cbe 0x1d720f3c5230dcd 0x12244af41e9803e) (w 0x218c3f141ed8886 0x1efc1d1831883df 0x4161f6810483e3 0x1b9a0f9c01f0e31)) (q (w 0x6d439041f78c5e 0x1aac0568118836b 0x18f407e83dd07ce 0x1c6c36787250ed6) (w 0xadc1e383c303e2 0x1b0405d895b0e4e 0x162c44181b105aa 0x1c8437a86910516))) (q (q (w 0x3f61e586e7036a 0x2a08cc41d0351 0x3f204ec0ab013a 0xa4c50c40ab8a46) (w 0x142c1b4834681fb 0x12b41f583f70a06 0x1424a80850502 0x1012042c39b0b16)) (q (w 0x3f404241a99142 0x2ae39080ab0e4a 0xa4c29286370e39 0x17ac46840fd8b16) (w 0x1c9407e80848363 0x126c4e040858a46 0x162c2fb83dd037e 0x189436040fd8516))))) (q (q (q (q (w 0xf9c43041b58276 0x3f439281b50d56 0xf1c38d840b0186 0x1c74002892681fb) (w 0x1bd41038a1f036b 0x3f6348858b01fa 0x1c9c27d89650fb5 0xa2c1e580ab01fa)) (q (w 0x1c841cd80850dce 0x2ae04489c4810b 0x23643c4889904a5 0x7c6212825c81fb) (w 0x6fa0fec9130dcd 0xe8c2c3827301d2 0x1c84373818f0bae 0x6fe00f872881d3))) (q (q (w 0x1bda074c51f01d1 0x26340ba42058786 0x187c11241758402 0x1c40286e6840f) (w 0x84e11c87188413 0xf2c1e180070412 0x148c41d40078dea 0x1e5c1dd82068413)) (q (w 0x157c13482078a2a 0x285c0c582831536 0x81c137421d8926 0x124c0c5828304d2) (w 0x84e1098590840f 0x92c1d181cf04c1 0xf1c2c882131522 0x285c0c582830612)))) (q (q (q (w 0x145428682d10682 0x81c0fd884d0f2e 0xf0c2498007043a 0x74c18580768427) (w 0x2a440b7407785ea 0x2c06a807f00ee 0x6b40d9802b00aa 0x285c0c58213002a)) (q (w 0x26ec16883731282 0x7ec42687970a2a 0x124c003821d040e 0x64026402b8506) (w 0x2a40d9800b0462 0x34407a80f701a6 0x26ec015805105ee 0x25041b987970a2a))) (q (q (w 0x8740fd82d1109a 0x81c249818b0506 0x6403982308057 0x3dc54e80a90366) (w 0x14417b80d101ea 0xb4c41840198316 0xf1c2c882390d26 0x7fc10382b7009b)) (q (w 0x62c2498a170612 0x8e41e3859080ab 0x1b404180550e12 0x1ad40b781bd00de) (w 0x38c11882f500fe 0x285c18480b11086 0x156103818b0926 0x93408b804d0e0d)))))))) (q (q (q (q (q (q (q (w 0x99454e80130022 0x15406a812d0256 0x285c0c581ff0612 0xdbc00c80b1056e) (w 0xdc1dd833906ce 0x462498283040e 0x4e14187b300f1 0x4c22087b3029d)) (q (w 0x35403b80b902de 0x540d681490016 0x62c14180190022 0xd9c1a08207142e) (w 0x124c1dd833906de 0x5e43604011806e 0xea41ee82090e32 0xce41a083250646))) (q (q (w 0x210c0ae80508027 0x93400986e6802b 0xbbc00a800b00fe 0x2c4008864b0f92) (w 0xdc1dd850d0a26 0x11ac3c7876f077a 0x62c103802b0f86 0x4624980070506)) (q (w 0x482009c187145d 0x15ec5414015800e 0x4600886f48033 0x177a015ca2500a5) (w 0x2d405f404d8562 0x1c0da890c80a3 0xa3c11c40118022 0x26e400380050796)))) (q (q (q (w 0x543818011091e 0x8e40a14015840a 0x123c40686e7000e 0x540088961050a) (w 0x14c003815680a7 0x441e1848f101a 0x20343738523002a 0x14e008848f002a)) (q (w 0x243202ac2331279 0x15fc392406d800e 0x1ce008805300df 0x15203bc23f03ce) (w 0x1ac202ac01504f2 0x2c441540798a42 0xf9c31e82b710c2 0x1dc373805500f2))) (q (q (w 0x1c036840b00e6 0x24e200ac01515c6 0x542748825000e 0x1e00880530aee) (w 0x94a008c237053d 0x1b9c00ac0ad0516 0x2a44432882c80a7 0x8640174055815a)) (q (w 0x1840c38013152e 0x154056815b1522 0x1c92009c28f0926 0x148c075823f0262) (w 0x2fc19b8214805f 0x167c2ef81df0bc2 0xae415f85bf0c62 0x1562de860105fe))))) (q (q (q (q (w 0x1a030c16303dd 0x3bc1dc819900aa 0x41a02ac0070186 0x1b605f85df057e) (w 0x2a4412685151059 0x1aca039c28f015a 0xacc154807300da 0x18c41478a0d00aa)) (q (w 0x1c06180ef0b7e 0x45400986b280ab 0x82c0e386c90d06 0x15415889490772) (w 0x16f42e086130c02 0xeac07785b70b6a 0xa3c50680070186 0xa3c50687208027))) (q (q (w 0x42d140558dce 0x18b42a180bf07c6 0x343b187610eda 0x17ec2fe860102e6) (w 0x82c25483050f36 0x66422c82b100aa 0x33a000c0070186 0x31c023400d8572)) (q (w 0x3c451e81950046 0x1b431885f10b7e 0x29b2011c0c3001a 0x28f401182bf0b8e) (w 0x17c42df80f1032a 0x30c006806d0c62 0x116400381990002 0xa3c50680130e42)))) (q (q (q (w 0x1b9c3e587250dce 0x1c9c2498707005e 0x72000c7270032 0x1532009c5830516) (w 0x119200cc53507d6 0x1d84085401d8fde 0x22bc10185fb07c6 0x3403682b10952)) (q (w 0x8e01f80c312e6 0xc014819f0269 0x1d84326857901de 0x180c2f885bf0ba6) (w 0x8c31886270c56 0x30c021803f008a 0x18c40364023841e 0x3c414e85bf0562))) (q (q (w 0x10aa011c00d0046 0x280c383402994fa 0x137421187de805f 0x11ac3d28110808b) (w 0x1561f385f6808f 0x145411a897b008d 0x54188898f039e 0x56145800704aa)) (q (w 0x1b9c3fb852d11c9 0x1b605686e6808f 0x1ce20183e110c1 0x17ec2da8a6701dd) (w 0x1b9c147806080ef 0x280c38c40618926 0x2b8c17080070786 0x1b9c1478a0d0e4e)))))) (q (q (q (q (q (w 0x1fe081800480f3 0x1c9439380390fa9 0xf0c38c807f005e 0x1e41708ae3000e) (w 0xbe04287070e42 0x27cc38380230da9 0x2b8c01786e708b2 0x1c9c00382e10186)) (q (w 0x8c24587d48047 0x1c1c11388508047 0x2b8c295852f0daa 0x5201cc2e1005e) (w 0x1b04355813b015a 0x189c49586e70e0e 0x8a415b803914fa 0x8c2058a030c4a))) (q (q (w 0x1c17080c315c6 0x5403087d4802b 0x228c42340158736 0x14cc00282630a96) (w 0xe6c57180010e4e 0x1c94393856f05c2 0x1c1cd8029002a 0x4a000cae305c2)) (q (w 0xa2c2c0858312de 0x1600083dd0dce 0x1192009c6150e0d 0x1c1c48789310c4e) (w 0xe6c061840b0026 0x2b8c1708007000a 0x29fc3934005805e 0xf743928005000f)))) (q (q (q (w 0xe6a000c0150002 0x3ac000823f0262 0x1fac3c4400585c2 0x629180008027) (w 0x1c9200ac0850e0d 0x1b9a000c0050002 0xd2c15d4005851e 0x5fa011c4f309ee)) (q (w 0xa2c37340298572 0xe620084ca805f 0x75a030c8930dcd 0x20ac37340798822) (w 0x20e11b86e680ff 0x68a054c5771309 0x56c37340ad85de 0x2e612586e6816b))) (q (q (w 0x1b9a05fc24f0dcd 0x94437340c784f2 0x34612986e6819f 0x1b9a04fc09f0dcd) (w 0x92437340af815e 0x38e14386e681a7 0x1b9a078c1610dcd 0x8cc37340f584ea)) (q (w 0x40e12386e681ef 0x1b9a083c2350dcd 0x5a4373410b82c6 0x4560b586e68223) (w 0x1b9a08bc81b0dcd 0x203437341219052 0x4c643186e6825b 0x1b9a04dc09b0dcd))))) (q (q (q (q (w 0x175c37341359196 0x50e47986e68277 0x1b9a073c0e70dcd 0x1f943734149931e) (w 0x55e47286e6829f 0x1b9a0adc9f30dcd 0x21c4373415d8cea 0x58e40086e682c3)) (q (w 0x1b9a0b4c9bf0dcd 0x1fdc373416b9382 0x4de09b86e682df 0x1b9a016c02d0dcd) (w 0x8437341798f6a 0x5fe3e386e68043 0x1b9a0cfc95f0dcd 0x9c37341ad862e))) (q (q (w 0x2600486e6804f 0x1b9a084c1090dcd 0x19c37341a5834a 0x6ce0f786e680cf) (w 0x1b9a008c0110dcd 0x3f437341b583da 0x14ec083851881fb 0x71e4228162837b)) (q (w 0xaa026c2a90099 0x17ec2ff87610b72 0xbfc0808a408057 0x102c306860f0056) (w 0x2b9a015c3e507c2 0x1764562859b1186 0x80418682bd1482 0x4f40c082ff0202)))) (q (q (q (w 0x2b9a015c40b0056 0x33448640898112 0x10441678474819b 0x606156892e827b) (w 0x4920e7c7510e59 0x2ad44634037806e 0x74e4708134824b 0x1ce433884130395)) (q (w 0xec443086270fe6 0x1fb420584c30cd6 0x17e1fc805e8397 0x75e00f83c10e31) (w 0x1b520efc6351189 0x16840ba418d831a 0x5a436a4175861e 0x24402185e282d3))) (q (q (w 0x2c06a81ba8123 0x1c620ddc0e700fe 0x13ec07e41e7878a 0x74e01081d281fb) (w 0x7b63c4835711b1 0xf4a085c10b0da9 0x8409a41ef904e 0x1c9428d82de826b)) (q (w 0x7ee16f81e7003e 0xb5c0e088670625 0xb7c00f81e683ff 0x3242f441e78e4a) (w 0x3361d580cc8193 0x2af2102c5330c15 0x101c2b687b10982 0x18b432684350802))))))) (q (q (q (q (q (q (w 0x197432d837906f6 0x1532103c529017a 0xd041214209910a 0x42607b81088417) (w 0x752065c47d0195 0x4e40e341d58002 0x71e24d86d48273 0x1b52109c2230da9)) (q (w 0x85c36a40b5816a 0x85e11586d4842b 0x1b5210cc22d0da9 0x125c36a421d8932) (w 0x89624686d48447 0x1b52113c4910da9 0xa4c36a42298506 0x38e07186d48457))) (q (q (w 0x1b52027c04f0da9 0x3c436a40498092 0x3d607a86d481e3 0x1b520c1c1830da9) (w 0x61c36a4185830a 0x62e0c586d4830f 0x1b520afc15f0da9 0x62436a416582ca)) (q (w 0x1600286d48313 0x65a0d5c1ab0da9 0x6640b641978332 0x8b60cc829682db) (w 0x15a117c199093d 0x42c22940578332 0x1ce42ae41998446 0x84c027807a8463)))) (q (q (q (w 0x137c0ea407b80b6 0x38c189423385e2 0x8de0d08718846b 0x1a4211cc06d01a1) (w 0x5942e8423d8ff6 0x24ca0b2c2250886 0x42c0a74225841e 0x8fe04f800a829f)) (q (w 0x27c2121c1c71371 0x5641ad4247838e 0x290418042498086 0x17f40ba424b841e) (w 0x5542f287c10b7a 0x11f412485a10496 0x640124155841e 0x12b42218489012e))) (q (q (w 0x52e1b3814a804b 0x8d406880b505ad 0xe8c2a5417581c6 0x38c06880b90a22) (w 0x89c0c38a868493 0x4e0228012844f 0x116111810b08ad 0x762125cae1095e)) (q (w 0x1760af805d0426 0x57e25c815f08a1 0x2fa08bc0b5022d 0x3840d240bf81e2) (w 0x45a070c0f50312 0x2b5419f411781ea 0x1ec41b1845c83b3 0x130427881c9069e))))) (q (q (q (q (w 0xadc15c82bf0ada 0x1720e4c3d10802 0x184470405d8972 0x3dc07a81170c86) (w 0x464102834680c3 0x65a08cc5750512 0x28dc27941f583ea 0x15b4260863b134a)) (q (w 0xc0c08082b70052 0x6f40e04029841e 0x73404982b4837b 0xa6c2b684c109e6) (w 0x121c4578303056e 0xb141034093841e 0x180c18182b70536 0xf5a0e6c5290cbe))) (q (q (w 0x44c4764205820e 0x180c18182e9039a 0x7d2089c5290cbe 0x37419840318062) (w 0xd4c2718346839b 0x1b409c804b130e 0x4e61fd853300ce 0x18cc21b81c90179)) (q (w 0x193432e862d0caa 0x76a0e4c5290cb6 0x28c30481c906f2 0x15b426081390d56) (w 0x18cc1d582b7057e 0x14cc4f6867d0caa 0x2514360865d0c5a 0x17c432d864d0e42)))) (q (q (q (w 0x28e294865f0c06 0x15b44e8895d1199 0x1ac25284f10982 0x14cc29380bd07ba) (w 0x1c84294865b0c9a 0x13b422e41398d82 0x2c41df83250272 0x2514051830304b6)) (q (w 0xe44390871f0d22 0x149c2ca86f50a3e 0x18cc32f85f10c06 0x11ec1e285290caa) (w 0x24944a286908273 0x17c437a85510272 0x11ec1e285290cbe 0x2a09cc7070e36))) (q (q (w 0x241a0e4c049009e 0x1f7c051836d134e 0x2514492871f126a 0x14a432f85f10dea) (w 0x147c0c7855108f6 0x1c6c1e281390d22 0x147c03040a38e0e 0x211c47d40618146)) (q (w 0x1c94051c295051a 0xd41df413980c2 0x35c00540359336 0x4e628d813883b7) (w 0x238407b80f5017d 0x7d61e08060817f 0x15d43c683a301f9 0x147c071818f0232)))))) (q (q (q (q (q (w 0x15d400940fd83ea 0x46601e81aa8027 0x1b020fac3c50d21 0x197c2f886f5128a) (w 0x702103c1f50a52 0x27c0408011016a 0x1ec09380748103 0x18b44f6867c80f7)) (q (w 0x14a432d864d0cba 0xf6c03d87210e36 0x264c1a3838903a2 0x57418e801b002e) (w 0x1ac040800b02ca 0x149c10382330f4e 0x14cc28f80fd0722 0x5e0c787070fd6))) (q (q (w 0x13c02d821300e1 0x35c1ba800b071a 0x734095812f13a2 0x81c19783bf09ba) (w 0x3f400b84dd03aa 0x63a00bc7070722 0x4e00b80fd0026 0x69400580af017d)) (q (w 0x62c07a80e10476 0x20c0c6800a802f 0x114c570853912ee 0x59408584430322) (w 0xf0400984730cc6 0xe4407e851f002e 0x135c01a81aa8027 0x144400585650092)))) (q (q (q (w 0x8e405c814d015e 0x2d4441817902ea 0x8642be891101c6 0x4c1e283910272) (w 0xb8c189401b8a3e 0x4e410c857d01c6 0x6e28f80130036 0x110c0da81870379)) (q (w 0x6c28f875d0d1a 0xf0400980a30722 0x180c32680288027 0x197c32d86ab088e) (w 0x8b4294816f121a 0x28c4408721078a 0x1bd439287070a66 0x147c00983ab0a4e))) (q (q (w 0x40408981b88037 0x32c049829b061a 0x16fc319864d0606 0x197c32a865b0c06) (w 0x1c7c2948559041e 0x241406688810e42 0x1c9438386910a66 0x154400d8255078a)) (q (w 0x1c92009c51f0026 0x4c1d5890d024a 0x4e1e0871b0a36 0x153200dcae111d1) (w 0x3bc04388e906a6 0x14cc05d82c10ece 0x108c20e834707ee 0x92c3ae40298026))))) (q (q (q (q (w 0x106c00b8060806b 0x82c30840178026 0xa40c7404990ba 0x12444040298dea) (w 0x1c1c00b80288093 0x154449281f50a3e 0x7b40c740178026 0x108c20e8347002e)) (q (w 0xa5401a40178026 0x108c20e8347002e 0x1c8200bc0130a3e 0x1c94307829506f2) (w 0x24ac18683e10166 0x50c04386ab11da 0x10d421b83dd0036 0x197c32e85bf0c5a))) (q (q (w 0xd1c1a484010a52 0x24345708551124a 0x7d428f83ab002e 0x1240098423083a) (w 0x108c20e8347002e 0x4c20d871b0026 0x12b453c89988027 0x5e23984770e4a)) (q (w 0x14c200dc76501dd 0xb943fc4029843a 0x126212819a806b 0xd2027c66d107d) (w 0x9ac137815f0306 0x9fc16c813e806b 0x144429b84b90382 0x16e2c1854b0a9e)))) (q (q (q (w 0x18604e82a30015 0xe443d381650015 0x145c018827080d7 0x4cc018c03304ba) (w 0x1c629281ae8067 0xca03dc2e50069 0x15ec014403381be 0x16b418240298456)) (q (w 0x20e15e87708103 0x24e380875f0d21 0x8f452185b512f1 0x1a44000871f0e42) (w 0x1640078a4a813b 0x16d4313824501e6 0x13c2d58a430f82 0x12cc05b808f055a))) (q (q (w 0x438f87210816 0x252007c7070d22 0x1a4404986f50b6a 0x19f4448809c809f) (w 0x9fc52186271026 0x1c84027840b0b06 0x1aac00780010e3e 0x1c6c39387230736)) (q (w 0x2642007c2df100a 0x30c3b482b70072 0x23743604039811e 0x8f2027c401081a) (w 0x1bd402784b31182 0x15bc34886ab0072 0xb7c391839b001e 0x1c8a007c8050e36))))))))) (q (q (q (q (q (q (q (w 0x56404840398736 0x1e640608082809f 0x5640ee40838ffa 0x55415285a10086) (w 0x11f43ba8ae70182 0xf1c00740438816 0x438f400f8e46 0x51c0f7858e811f)) (q (w 0x102c1fd85830632 0x1c9c1cd871b0e4a 0x246383808f0456 0x244383896b0e49) (w 0x1c8a048c723001e 0x64c37a4093811e 0x14c204ac71b0e4e 0x25413f805b045e))) (q (q (w 0x41fd858312d6 0x2441cd800f0e4a 0xf2c34880930e46 0x16e39087070e46) (w 0x72c36080b100f5 0x2abc33e805d10ea 0x1bd420584c3021e 0x2c40e5405d938e)) (q (w 0xadc16486c1006a 0x130c087805d03c6 0x8744e386f50816 0x1bd411485250e3a) (w 0xd6047871b138e 0x3c01a83fb000d 0x1c9402d87230736 0xaac03840358f0e)))) (q (q (q (w 0xb1c15e88af02ce 0x19a42fd864906f6 0x130c20587011042 0xfec003847d041e) (w 0x19cc032405d811e 0x3b404582411152 0x130c41080c10086 0x1c107847d0816)) (q (w 0x3c1fd808f00ba 0x16c01a87230736 0x1c843c3871b0e4a 0x1e2918723078e) (w 0x52007c2290a61 0x1c8c003803589d2 0x1fcc580871a8087 0xe402189a30bde))) (q (q (w 0x1dec54488de80b7 0x86c355405d856e 0x1c9414a805d0302 0x30c02180070e4e) (w 0x21f202dc05b0072 0x17620084091502 0x4a437a852300b5 0x1c0e3800f00b7)) (q (w 0x1c8c003806f0e46 0x2b84106400f8a46 0x259438e4065868e 0x15fc447406f8e4e) (w 0x1c600384ad0e46 0x224015804f0105 0xae20582ad0966 0x149438e80710d55))))) (q (q (q (q (w 0xe400780430056 0x3e3938ae5100a 0x2a41a382951009 0x3c2bb80ad05de) (w 0xae003872300b6 0x12cc355821b1009 0xac360823d081a 0x1c007803901d6)) (q (w 0x2af2003c78715ca 0x1e9c005400f838a 0xe600f873a8057 0x10e3a380130e51) (w 0x2bca027c2e511e9 0x3a437a405b884a 0x73400540718e0e 0xe4457082a30092))) (q (q (w 0x1c64009872680f7 0x22e1f181a68107 0xd1a003c51f000d 0x81202fc10500be) (w 0x66457081c1000e 0x110c0da8097044e 0x161c1244091800e 0x2560f386908127)) (q (w 0x1c00b83a7019d 0x24c38340178082 0x14544c386ab002e 0x266438d80450a1a) (w 0xf0425682230122 0x7c04180950216 0x1aa00bc0070e4a 0x110c22980490022)))) (q (q (q (w 0x1aac020847308f6 0x164c0d881570d82 0x4c08585270e36 0x1c17c801f0106) (w 0x61408c40458782 0x11cc0e081e1042a 0x2c1d281b30012 0x3440838087015e)) (q (w 0x38c00881310172 0x1c9400b80450e0e 0x5e00380950216 0x3840a78027047d) (w 0x1bd400380f701ea 0x5e39281f3002e 0x104116816f0d55 0x1c12a852705f2))) (q (q (w 0x7340ed83be8083 0x1fac09b814b084a 0xa042a487ad0a1a 0x217402087070b0e) (w 0x1c6c0d886c1004a 0xe441e084ad0e4e 0x20a012c0070026 0x19a020c01f0082)) (q (w 0xe5c1fd806d00f6 0x290a022c0070022 0xaa033c21f0352 0xae1c883210092) (w 0x1a4270837706e9 0x70405e832f084a 0x41c47483dd0fd6 0xe22034c007019e)))))) (q (q (q (q (q (w 0x1e9c0a08063084a 0x2c0ce867d007a 0x21c05789e303c2 0xac22a800900d2) (w 0x19c38f844315ea 0x11435581b7061a 0x195421783910022 0x6c4360865d0c5a)) (q (w 0x197c2df801f0106 0x2600388810a52 0x18402f80dd00b5 0x1c1fd806d0136) (w 0x35c02d83468023 0xc6c226802b0032 0x16c3d381da8033 0x14dc4b8402b884a))) (q (q (w 0x23a408180d312ee 0x1c7c00c802b0fd6 0x1aac0db830d00ce 0xb5433e81410022) (w 0x54c08881150142 0x1c1c0d886c10012 0x16fc2e9862d0106 0x197c32a865d0e42)) (q (w 0xe4400f85290082 0x2600380251102 0x25400483c10e35 0x2600b872503ce) (w 0x7ac1aa807502a1 0x2c02b81970136 0xcc01880370386 0xe44190804904ba)))) (q (q (q (w 0x3dc02782e501be 0x11840f84011800e 0x5c400888e90fd6 0x3dc1c881ad009e) (w 0x217429486550c66 0x34c0b04011800e 0xe8c104854d0222 0x1b0406f8011074a)) (q (w 0x12b403880e900f2 0x1c6c00f808309d2 0xf0429486f50e3e 0x240f380d910ba) (w 0x460038725002e 0x59c1bd800f035d 0x281c4d282010ab2 0x1dfc32f8603041e))) (q (q (w 0x14a432d864d0caa 0x2bc0e9400f8986 0x1c8400787070276 0x1c6c42e871f0022) (w 0x20c1e080d90dea 0x1c9400f84470012 0x1c92004c007002e 0x1c8c004c00903e6)) (q (w 0x16f41f2810c801f 0x4606188ad04b2 0x5a2004c0090f0d 0x5ac3834017800e) (w 0x1c7c38d86f5138e 0x87400b80070002 0x3c1e3839b0012 0x271c37a40198e4a))))) (q (q (q (q (w 0x1c1c00fc71f0e36 0x12544b1812d005e 0x1c1e380010afe 0xae0c98720804b) (w 0x2241868ac50239 0x290c35585b50c4e 0x1bd4063872102de 0x1c7c003840b0056)) (q (w 0x8440a240318002 0xf1c018871a8067 0xe6c0048019004a 0x1c9a00cc725001e) (w 0x874555402594ee 0x1e0a018c007000a 0x2adc54487eb096e 0x89415b877b1322))) (q (q (w 0x1c1a01bc56f04aa 0x1c842b78037141e 0xc401280c30e4e 0x1c9c01686f4804b) (w 0x9438f4031800e 0x2400c80010062 0x26007839b0e4a 0x14540cf400f8a36)) (q (w 0x3e00787228033 0xc3456280ab00a1 0x6b2012c92b036e 0x125400c800700da) (w 0x19200cc007001e 0x58c26c893b0a1a 0x3c2bb804b0032 0xe6c0074019800e)))) (q (q (q (w 0x7dc08381fe8063 0x1b402981110292 0x1c007857b005e 0xf6170800e806f) (w 0x1410e810b0365 0x97a020c007001e 0x30c0bb887f0fa6 0xf41e3801e808b)) (q (w 0x126018800f0002 0x23fc03e803f1455 0x24cc00d882f081a 0x5dc061877b0d82) (w 0xd2402e80da8037 0xf9c05481a3068e 0x11435582b7057e 0x25cc006801b0032))) (q (q (w 0x30c004854115c6 0x12401e87270aee 0x23c00780310082 0xac40114019801e) (w 0x189c32488af086a 0x83c0bb88f70bf6 0x1fb411282bf1082 0x134040401b8186)) (q (w 0x22a2011c4310116 0x8c1018823009a 0x25cc15f88410036 0x83c193800d044a) (w 0x1344390871b08de 0x3c0008009078e 0xc401e80c30082 0x3c000871f0032))))))) (q (q (q (q (q (q (w 0xd4007400d8dea 0x1543554019801a 0x1c1c01480530e4e 0xf4061800d0012) (w 0x1c007810b0062 0x26c406486268037 0x8c01988508047 0x15ec01b86ab07ce)) (q (w 0x11f43838727005e 0x240bb87210056 0xf4061800d001e 0x1c00d80190062) (w 0x3600780010e3e 0x1bd40068ae3001d 0x66036817e801b 0x2c403f401b800e))) (q (q (w 0x24241f382b710c2 0x102c00d887f0d56 0x1c642a0844700de 0x3c00680c70786) (w 0x13a400a80070012 0x18b4012401b801e 0x22bc2ff86010b72 0x1a44390887f0d56)) (q (w 0xc400b80190a82 0x3c1e580c70036 0x5e0038009001a 0x2c06a89470d81) (w 0x4d435580e707ce 0xb8438381fd0042 0x31c07b80270012 0xc400b8007001e)))) (q (q (q (w 0x260078ae3001a 0x2ba006c00701a1 0x1c07b400f800e 0x660038120802f) (w 0x56a001c0070005 0x1c0b5401b800e 0x8e003802c8043 0x5e2012c007008d)) (q (w 0x1c0bf4027800e 0xae00381088053 0x12016c007018d 0x1c0714005800e) (w 0xc600381ba805f 0x3d2019c00701e1 0x1c05a4035800e 0xf60038234806f))) (q (q (w 0x2352003c007022d 0x1c7201fc0090a36 0x2448640418012 0x3c019800c808b) (w 0x1d0a005c0270016 0x112019c0090342 0x1484023c72501f6 0x2a019c0450066)) (q (w 0x1c9201ac0350312 0xcc39080050486 0x12e29080408093 0xb8401940498092) (w 0x11412a801e809b 0xa60168028803f 0xe8c511816d0031 0x15fc37a8029001e))))) (q (q (q (q (w 0x7c39287210012 0xcc0008049009a 0x8c200cc04b0e0e 0x22403980a5011a) (w 0x245200fc6270186 0x32016c04503f6 0x214016400d806e 0x1c01540198032)) (q (w 0x7430a402b806a 0x64022840b1262 0x6fc3a2401d8586 0x3e2016c0090e86) (w 0x25640be866f0a7a 0x74383403788ea 0x794091401d809a 0x172c33980370b8a))) (q (q (w 0x16423a89590d82 0x189c15b82e50162 0x1c521826904da 0x1bd43558017006a) (w 0x102c0028041011e 0x741708725004a 0x1e02280190066 0x130c01882b70cd1)) (q (w 0x1bd4014871f001e 0x3ac0038707041e 0x102c1d5801d05c2 0xcc0008019008a) (w 0x7e408d40078096 0xc940d5803d0076 0x724072817107ba 0x4f44ef81df042e)))) (q (q (q (w 0x214438e867d023e 0x1c942c1800b004e 0xeac38086271026 0x95401781fb0816) (w 0x1c7c00482e10186 0xac37a400b8002 0x6402280470016 0x8bc010400b800e)) (q (w 0x2c02380010e4a 0x24003801909d2 0xe457240078096 0x1ccc2908007008a) (w 0xf04003c009000e 0xb2005c0090e52 0x1c00583ab078e 0xf1c003400b8a36))) (q (q (w 0x1474004800b0e86 0x1e00383c70e46 0x243a181e90085 0x28c3a9400b800e) (w 0x147400381cf0e96 0x2e39280fb0016 0x184c25a85fb14cd 0xa007c2c10442)) (q (w 0x12d42da807d032a 0x30c206800f0c26 0x3e43fa888a8007 0xe001840d02f6) (w 0x1da007c0091199 0x26200bc0c313aa 0x18c430185f10b7e 0x5cc32040198186)))))) (q (q (q (q (w 0x31415783b9003b 0x1641bc85df03b2 0xafc15c8019086e 0xf940618073002e) (w 0x31400e8010802f 0xf9400b84310812 0x2752008c0c300e6 0x10d43138019057e)) (q (w 0x91c0068a8e802f 0x1c9a002c009000a 0xe8c002400d800e 0x34392856f0f1a) (w 0x1600487d50066 0xb8401f82e10015 0x29c00186c08017 0x1bd44938009121a))) (q (q (w 0x1c6c00580150e3a 0x340078723011e 0x249a001c0090e42 0x3c39180030046) (w 0xe004800d0e3a 0x340948013046d 0x5a001c0030017 0x3fc35584010022)) (q (w 0x24340618725004a 0x14000871f0e3a 0x120c00240118012 0x8c37a40138012) (w 0x1c6c39187250022 0x3c006804d0006 0x1c8a007c0090faa 0x3c1e3872503ae)))) (q (q (q (w 0x1c52007c0090faa 0x3c38686a9004a 0x7a008c0090066 0x56002817711ee) (w 0x5420080ff0e29 0x1a3c061846f0022 0x1c5c00986f303f6 0x1c2c000870f0e1a)) (q (w 0x1140198003001e 0x460038009000a 0x1c5c00880230e29 0x2400780330e1a) (w 0x6a003c00b000e 0x400184e9045e 0x140048033000e 0x1a))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h36 h44 h58 h59 h64 h81 h94 h100 h106 h108 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1187,Z2382,Z3618⟩,⟨(R u65 Z441 65),Z1428,Z2658,Z3910⟩,⟨Z645,(R (R Z1630 u16 16) u64 64),Z2906,Z4062⟩,⟨(R Z962 u17 17),(R Z2033 u36 36),Z3302,(R Z962 u17 17)⟩⟩,⟨⟨Z87,Z1219,Z2424,Z3722⟩,⟨Z497,(R u85 Z1493 85),(R Z2697 u100 100),Z3939⟩,⟨(R Z747 u16 16),(R u106 Z1758 106),(R u58 (R u57 Z2951 57) 58),(R (R Z4110 u36 36) u100 100)⟩,⟨(R Z1011 u28 28),(R u108 (R u106 Z2154 106) 108),Z3325,(R Z1011 u28 28)⟩⟩,⟨⟨Z152,Z1305,(R u108 Z2480 108),Z3821⟩,⟨Z521,Z1559,Z2806,(R (R Z3969 u36 36) u100 100)⟩,⟨Z811,(R u101 Z1889 101),Z3158,Z4144⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u108 (R u106 Z2250 106) 108),Z3452,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z298 u69 69),Z1369,(R (R Z2618 u49 49) u59 59),Z3866⟩,⟨Z558,Z1588,Z2851,Z4031⟩,⟨Z923,(R u37 Z1961 37),Z3251,Z923⟩,⟨(R u21 Z1133 21),Z2333,Z3545,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1196,Z2387,Z3649⟩,⟨Z460,Z1432,Z2674,Z3922⟩,⟨(R Z666 u69 69),Z1641,Z2910,Z4069⟩,⟨Z970,(R Z2058 u100 100),Z3306,Z970⟩⟩,⟨⟨(R u1 Z104 1),Z1223,Z2428,Z3760⟩,⟨(R u106 Z501 106),Z1504,Z2768,Z3946⟩,⟨Z753,Z1785,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4125⟩,⟨Z1031,(R (R u106 Z2168 106) u122 122),Z3335,Z1031⟩⟩,⟨⟨Z173,Z1328,Z2580,Z3826⟩,⟨Z531,Z1563,Z2814,Z3977⟩,⟨Z820,Z1905,(R (R Z3206 u94 94) u122 122),Z4153⟩,⟨(R u21 Z1080 21),(R u108 (R u106 Z2262 106) 108),Z3505,(R u21 Z1080 21)⟩⟩,⟨⟨Z346,(R Z1389 u123 123),(R Z2641 u123 123),Z3880⟩,⟨Z564,Z1595,Z2859,Z4040⟩,⟨Z927,(R u101 Z1987 101),(R Z3260 u123 123),Z927⟩,⟨(R u21 Z1144 21),(R Z2354 u42 42),Z3572,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1201,Z2392,Z3666⟩,⟨Z473,Z1437,Z2680,(R (R Z3928 u36 36) u100 100)⟩,⟨Z677,(R Z1653 u94 94),(R u121 Z2941 121),Z4075⟩,⟨Z981,(R u121 (R u106 Z2093 106) 121),Z3314,Z981⟩⟩,⟨⟨(R u65 Z126 65),Z1232,Z2437,Z3764⟩,⟨Z512,Z1515,Z2792,Z3953⟩,⟨Z771,Z1809,(R (R Z3100 u122 122) u123 123),Z4132⟩,⟨Z1039,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3351,Z1039⟩⟩,⟨⟨Z181,(R (R Z1339 u94 94) u122 122),(R Z2589 u122 122),Z3832⟩,⟨Z544,Z1579,Z2837,Z4018⟩,⟨Z829,(R u101 Z1936 101),Z3211,Z4165⟩,⟨(R u85 Z1106 85),(R u37 Z2278 37),Z3512,(R u85 Z1106 85)⟩⟩,⟨⟨Z400,(R Z1393 u123 123),(R Z2646 u123 123),Z3885⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1599,(R Z2880 u64 64),Z4048⟩,⟨Z936,(R u101 Z1998 101),Z3292,Z936⟩,⟨(R u85 Z1159 85),(R u106 Z2366 106),Z3579,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1214,Z2401,Z3691⟩,⟨(R u106 Z489 106),Z1446,Z2688,Z3933⟩,⟨(R Z720 u94 94),(R Z1658 u94 94),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z4104 u36 36) u100 100)⟩,⟨Z989,(R u121 Z2106 121),Z3318,Z989⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3792⟩,⟨Z517,Z1554,Z2797,Z3963⟩,⟨Z805,(R (R Z1813 u97 97) u100 100),(R u121 Z3143 121),Z4138⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u108 Z2201 108),Z3434,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z284,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2594,Z3861⟩,⟨Z554,Z1584,Z2841,Z4025⟩,⟨Z897,(R u101 Z1941 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z897⟩,⟨(R Z1128 u94 94),(R u101 Z2322 101),Z3521,(R Z1128 u94 94)⟩⟩,⟨⟨Z404,Z1424,Z2651,Z3897⟩,⟨(R u108 Z609 108),Z1606,Z2886,Z4056⟩,⟨Z953,Z2019,Z3296,Z953⟩,⟨(R u85 Z1169 85),(R u106 Z2373 106),Z3613,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1190,Z2383,Z3619⟩,⟨(R u65 Z443 65),Z1429,Z2660,Z3914⟩,⟨Z647,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2907,Z4063⟩,⟨Z967,(R Z2034 u36 36),Z3303,Z967⟩⟩,⟨⟨(R u1 Z91 1),Z1220,Z2425,Z3746⟩,⟨(R u106 Z498 106),(R Z1496 u94 94),(R Z2699 u100 100),Z3940⟩,⟨(R Z749 u16 16),(R (R Z1761 u97 97) u100 100),(R u58 (R u57 Z2953 57) 58),(R (R Z4111 u36 36) u100 100)⟩,⟨(R Z1014 u28 28),(R u108 (R u106 Z2156 106) 108),Z3327,(R Z1014 u28 28)⟩⟩,⟨⟨Z155,(R u58 Z1307 58),(R u121 Z2516 121),Z3823⟩,⟨Z522,Z1560,Z2811,Z3971⟩,⟨Z814,(R u101 Z1891 101),(R (R Z3182 u61 61) u64 64),Z4145⟩,⟨Z1076,(R u108 (R u106 Z2252 106) 108),Z3465,Z1076⟩⟩,⟨⟨Z331,Z1372,Z2630,Z3868⟩,⟨Z560,Z1589,Z2852,Z4032⟩,⟨Z924,(R u37 Z1969 37),Z3252,Z924⟩,⟨(R u21 Z1140 21),Z2343,Z3564,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1197,Z2388,Z3651⟩,⟨Z462,Z1433,Z2675,Z3923⟩,⟨(R Z668 u69 69),Z1642,Z2911,Z4070⟩,⟨Z971,(R Z2059 u100 100),Z3308,Z971⟩⟩,⟨⟨(R u65 Z116 65),Z1225,Z2429,Z3761⟩,⟨(R u106 Z503 106),Z1511,(R Z2778 u53 53),(R (R Z3949 u36 36) u100 100)⟩,⟨Z756,(R (R Z1787 u33 33) u36 36),(R u108 Z3095 108),Z4129⟩,⟨Z1036,Z2170,Z3337,Z1036⟩⟩,⟨⟨Z175,(R (R Z1336 u94 94) u122 122),Z2583,Z3828⟩,⟨Z532,Z1569,Z2815,Z3978⟩,⟨Z823,(R u37 Z1907 37),(R (R Z3207 u94 94) u122 122),Z4162⟩,⟨(R u21 Z1081 21),(R u108 (R u106 Z2265 106) 108),Z3506,(R u21 Z1081 21)⟩⟩,⟨⟨Z372,(R Z1390 u123 123),(R Z2642 u123 123),Z3881⟩,⟨Z565,Z1596,Z2862,Z4041⟩,⟨Z929,(R u101 Z1995 101),(R Z3262 u123 123),Z929⟩,⟨(R u85 Z1156 85),(R u106 Z2361 106),Z3575,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1202,Z2394,Z3668⟩,⟨(R Z484 u42 42),Z1438,Z2682,Z3930⟩,⟨Z690,(R Z1654 u94 94),(R u121 Z2942 121),Z4076⟩,⟨Z982,(R u121 (R u106 Z2096 106) 121),Z3315,Z982⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1265 121),(R (R Z2456 u44 44) u64 64),Z3784⟩,⟨Z513,Z1516,Z2793,Z3957⟩,⟨Z775,Z1810,(R u121 Z3132 121),Z4133⟩,⟨Z1040,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3417,Z1040⟩⟩,⟨⟨Z184,(R (R Z1340 u94 94) u122 122),(R Z2591 u122 122),Z3854⟩,⟨Z546,Z1580,Z2838,Z4019⟩,⟨Z883,(R u101 Z1937 101),Z3231,Z4166⟩,⟨(R u85 Z1108 85),(R u101 Z2304 101),Z3515,(R u85 Z1108 85)⟩⟩,⟨⟨Z401,Z1421,Z2647,Z3886⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1600,(R Z2881 u64 64),Z4050⟩,⟨Z943,(R u101 Z2000 101),Z3293,Z943⟩,⟨(R u85 Z1166 85),(R u106 Z2367 106),Z3602,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1215,Z2414,Z3716⟩,⟨Z491,(R u21 Z1449 21),Z2691,Z3936⟩,⟨(R Z722 u94 94),(R u106 Z1755 106),(R u58 (R u57 Z2947 57) 58),(R (R Z4105 u36 36) u100 100)⟩,⟨Z995,(R u108 (R u106 Z2144 106) 108),Z3321,Z995⟩⟩,⟨⟨Z139,(R u121 Z1277 121),(R u108 Z2472 108),Z3810⟩,⟨Z518,Z1556,Z2798,Z3964⟩,⟨Z806,(R (R Z1814 u97 97) u100 100),(R u121 Z3144 121),Z4139⟩,⟨(R u85 Z1060 85),(R u108 Z2205 108),Z3436,(R u85 Z1060 85)⟩⟩,⟨⟨Z285,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2613,Z3862⟩,⟨Z555,Z1585,Z2842,Z4026⟩,⟨Z920,Z1958,(R (R Z3236 u59 59) u64 64),Z920⟩,⟨Z1129,Z2325,Z3522,Z1129⟩⟩,⟨⟨Z405,Z1425,Z2652,Z3900⟩,⟨Z612,Z1608,Z2889,Z4057⟩,⟨Z956,Z2025,Z3297,Z956⟩,⟨(R u85 Z1170 85),(R u106 Z2374 106),Z3614,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1191,Z2385,Z3620⟩,⟨Z455,Z1430,Z2662,Z3917⟩,⟨Z648,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2908,Z4064⟩,⟨Z968,Z2045,Z3304,Z968⟩⟩,⟨⟨(R u1 Z92 1),Z1221,Z2426,Z3756⟩,⟨Z499,Z1501,Z2753,Z3943⟩,⟨Z751,Z1765,(R u58 (R u57 Z2955 57) 58),(R (R Z4112 u36 36) u100 100)⟩,⟨(R Z1015 u28 28),(R u108 (R u106 Z2158 106) 108),Z3328,(R Z1015 u28 28)⟩⟩,⟨⟨Z158,(R (R Z1309 u25 25) u28 28),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3824⟩,⟨Z525,Z1561,Z2812,Z3972⟩,⟨Z815,(R u101 Z1895 101),Z3198,Z4146⟩,⟨(R u21 Z1078 21),(R u108 (R u106 Z2253 106) 108),Z3467,(R u21 Z1078 21)⟩⟩,⟨⟨Z334,Z1373,Z2636,Z3874⟩,⟨Z561,Z1591,(R Z2855 u117 117),Z4033⟩,⟨Z925,(R u37 Z1970 37),(R Z3258 u123 123),Z925⟩,⟨(R u21 Z1141 21),Z2344,Z3569,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1199,Z2389,Z3661⟩,⟨Z470,Z1434,Z2677,Z3924⟩,⟨(R Z669 u69 69),Z1650,(R u121 Z2939 121),Z4071⟩,⟨Z972,(R Z2062 u100 100),Z3309,Z972⟩⟩,⟨⟨(R u65 Z117 65),Z1226,Z2430,Z3762⟩,⟨(R u106 Z504 106),Z1512,Z2790,Z3951⟩,⟨Z762,(R (R Z1788 u33 33) u36 36),(R u108 Z3097 108),Z4130⟩,⟨Z1037,Z2188,Z3339,Z1037⟩⟩,⟨⟨Z178,(R (R Z1337 u94 94) u122 122),Z2586,Z3829⟩,⟨Z541,Z1571,(R Z2829 u53 53),Z3979⟩,⟨Z825,(R u37 Z1908 37),(R (R Z3209 u94 94) u122 122),Z4163⟩,⟨(R u21 Z1085 21),(R u108 (R Z2274 u100 100) 108),Z3509,(R u21 Z1085 21)⟩⟩,⟨⟨Z391,(R Z1391 u123 123),(R Z2644 u123 123),Z3882⟩,⟨Z567,Z1597,Z2869,Z4042⟩,⟨(R Z932 u81 81),(R u101 Z1996 101),(R Z3263 u123 123),(R Z932 u81 81)⟩,⟨(R u85 Z1157 85),(R u106 Z2362 106),Z3577,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1205,Z2395,Z3670⟩,⟨Z486,Z1441,Z2684,Z3931⟩,⟨(R Z697 u16 16),(R Z1655 u94 94),(R u121 Z2943 121),Z4077⟩,⟨(R Z983 u81 81),(R u121 (R u106 Z2100 106) 121),Z3316,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3787⟩,⟨Z515,Z1525,Z2794,Z3958⟩,⟨Z776,Z1811,(R u121 Z3137 121),Z4134⟩,⟨Z1041,(R (R Z2195 u44 44) u59 59),Z3432,Z1041⟩⟩,⟨⟨(R Z189 u100 100),Z1341,(R Z2592 u122 122),Z3858⟩,⟨Z550,Z1582,Z2839,(R (R Z4022 u36 36) u100 100)⟩,⟨Z894,(R u101 Z1938 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4167⟩,⟨(R u85 Z1109 85),(R u101 Z2310 101),Z3517,(R u85 Z1109 85)⟩⟩,⟨⟨Z402,Z1422,Z2648,Z3895⟩,⟨(R u108 Z598 108),Z1603,(R Z2884 u64 64),(R (R Z4053 u36 36) u100 100)⟩,⟨Z944,Z2009,Z3294,Z944⟩,⟨(R u85 Z1167 85),(R u106 Z2368 106),Z3608,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1216,Z2420,Z3719⟩,⟨(R u106 Z492 106),(R u85 Z1488 85),(R Z2694 u100 100),Z3937⟩,⟨(R Z723 u94 94),(R u106 Z1756 106),(R u58 (R u57 Z2948 57) 58),(R (R Z4106 u36 36) u100 100)⟩,⟨Z996,(R u106 Z2150 106),Z3322,Z996⟩⟩,⟨⟨Z141,(R u121 Z1280 121),(R u108 Z2474 108),Z3816⟩,⟨Z519,Z1557,(R Z2802 u117 117),Z3965⟩,⟨Z808,(R u37 Z1873 37),(R u121 Z3150 121),Z4140⟩,⟨(R u85 Z1062 85),Z2214,Z3437,(R u85 Z1062 85)⟩⟩,⟨⟨Z287,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2615 u49 49) u59 59),Z3863⟩,⟨Z556,Z1586,Z2849,Z4027⟩,⟨Z921,(R u37 Z1959 37),(R (R Z3237 u59 59) u61 61),Z921⟩,⟨(R u21 Z1130 21),Z2329,Z3524,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z411 1),Z1426,Z2654,(R (R Z3906 u36 36) u100 100)⟩,⟨Z618,(R (R Z1627 u16 16) u28 28),Z2896,Z4058⟩,⟨(R Z957 u17 17),Z2026,Z3299,(R Z957 u17 17)⟩,⟨(R u85 Z1171 85),Z2375,Z3615,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1193,Z2386,Z3645⟩,⟨Z459,Z1431,Z2665,Z3919⟩,⟨Z656,Z1638,Z2909,(R (R Z4067 u36 36) u100 100)⟩,⟨Z969,Z2051,Z3305,Z969⟩⟩,⟨⟨(R u1 Z103 1),Z1222,Z2427,Z3758⟩,⟨(R u106 Z500 106),Z1503,Z2767,Z3945⟩,⟨Z752,Z1782,Z3052,(R (R Z4113 u36 36) u100 100)⟩,⟨Z1020,(R u106 Z2161 106),Z3333,Z1020⟩⟩,⟨⟨(R Z164 u36 36),Z1322,Z2541,Z3825⟩,⟨Z528,Z1562,Z2813,Z3973⟩,⟨Z817,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3205 u122 122),Z4147⟩,⟨(R u21 Z1079 21),(R u108 (R u106 Z2261 106) 108),Z3501,(R u21 Z1079 21)⟩⟩,⟨⟨Z335,Z1375,Z2639,Z3875⟩,⟨Z563,Z1592,(R Z2856 u117 117),(R (R Z4038 u36 36) u100 100)⟩,⟨Z926,(R u101 Z1985 101),(R Z3259 u123 123),Z926⟩,⟨(R u21 Z1142 21),Z2345,Z3570,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1200,Z2390,Z3665⟩,⟨Z471,Z1435,Z2678,Z3925⟩,⟨Z671,Z1651,(R u121 Z2940 121),Z4072⟩,⟨Z980,(R Z2063 u100 100),Z3311,Z980⟩⟩,⟨⟨(R u65 Z118 65),Z1230,Z2435,Z3763⟩,⟨(R u106 Z505 106),Z1514,Z2791,Z3952⟩,⟨Z767,Z1808,(R u108 Z3098 108),Z4131⟩,⟨Z1038,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3341,Z1038⟩⟩,⟨⟨Z179,(R Z1338 u122 122),(R Z2588 u122 122),Z3830⟩,⟨Z543,Z1572,(R Z2832 u53 53),Z3980⟩,⟨Z826,(R u37 Z1913 37),(R (R Z3210 u94 94) u122 122),Z4164⟩,⟨(R u85 Z1103 85),Z2276,Z3510,(R u85 Z1103 85)⟩⟩,⟨⟨Z396,(R Z1392 u123 123),(R Z2645 u123 123),Z3883⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1598,Z2878,Z4046⟩,⟨(R Z934 u81 81),(R u101 Z1997 101),Z3291,(R Z934 u81 81)⟩,⟨(R u85 Z1158 85),Z2365,Z3578,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1213,Z2399,Z3689⟩,⟨Z488,Z1445,Z2686,Z3932⟩,⟨(R Z718 u94 94),(R Z1656 u94 94),(R u121 Z2944 121),Z4078⟩,⟨(R Z985 u81 81),(R u121 Z2102 121),Z3317,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3789⟩,⟨Z516,Z1553,Z2796,Z3960⟩,⟨Z804,(R (R Z1812 u97 97) u100 100),(R u121 Z3138 121),Z4137⟩,⟨(R u21 Z1044 21),(R (R Z2196 u41 41) u59 59),Z3433,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z1362 u25 25) u28 28),(R Z2593 u122 122),Z3860⟩,⟨Z551,Z1583,Z2840,Z4024⟩,⟨Z896,(R u101 Z1939 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z896⟩,⟨(R u85 Z1112 85),(R u101 Z2317 101),Z3519,(R u85 Z1112 85)⟩⟩,⟨⟨Z403,Z1423,Z2649,Z3896⟩,⟨(R u108 Z600 108),Z1605,(R Z2885 u64 64),Z4055⟩,⟨Z945,Z2011,Z3295,Z945⟩,⟨(R u85 Z1168 85),(R u106 Z2372 106),Z3610,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1217,Z2421,Z3721⟩,⟨(R u106 Z495 106),(R u85 Z1490 85),(R Z2696 u100 100),Z3938⟩,⟨Z724,Z1757,(R u58 (R u57 Z2950 57) 58),(R (R Z4107 u36 36) u100 100)⟩,⟨Z999,(R u106 Z2152 106),Z3323,Z999⟩⟩,⟨⟨Z149,Z1288,(R u108 Z2479 108),Z3817⟩,⟨Z520,Z1558,(R Z2804 u117 117),Z3966⟩,⟨Z809,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3155 u117 117),Z4141⟩,⟨(R u85 Z1066 85),(R Z2222 u123 123),Z3439,(R u85 Z1066 85)⟩⟩,⟨⟨Z288,(R (R Z1366 u28 28) u59 59),(R (R Z2616 u49 49) u59 59),Z3864⟩,⟨Z557,Z1587,Z2850,Z4030⟩,⟨Z922,(R u37 Z1960 37),Z3246,Z922⟩,⟨(R u21 Z1131 21),Z2332,Z3525,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z434 65),Z1427,Z2656,Z3909⟩,⟨Z621,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2897,Z4061⟩,⟨(R Z959 u17 17),Z2031,Z3301,(R Z959 u17 17)⟩,⟨Z1182,Z2379,Z3616,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
